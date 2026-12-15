/-
  Phase-2 Computable Bundle Fuel-Stability, Crate-Bundle Compatibility, 4-Field `LayoutOracle`
  Determinism, & Operand-Lowering Monotonicity Certificates
  (`Aeneas.IrisWP.CharonBundleStaticCerts`).

  Imports only `PolyMiniRust.{Resolve,HasRepr}`, `Proofs.PolyMiniRust.Proofs`,
  `Proofs.LLBC.Poly.ReprInversion`, and `Proofs.LLBC.AstLower` (zero Iris/HiRel imports) so it
  compiles in seconds and is shared by `CharonPlacePinCompat` and `CharonFunStaticWfInst`:
  - **Section 1**: Computable bounded-DAG `checkBundleFuelStable` (`Bool`) &
    `bundleFuelStable_raw_of_check` discharging 5-arg `MiniRust.Poly.resolvePoly?` fuel stability
    (`60 ≤ fuel`) via `by decide`.
  - **Section 2**: Computable `checkPinCrateBundleCompat` (`PinCrateBundleCompat`) and 4-field
    `OracleEntry` `checkBundleOracleDeterministic` (`BundleOracleDeterministic`).
  - **Section 3**: `checkPlaceOperandLowersAux_mono` & `operandLoad_inv_core`.
-/
import PolyMiniRust.Resolve
import PolyMiniRust.HasRepr
import Proofs.PolyMiniRust.Proofs
import Proofs.LLBC.Poly.ReprInversion
import Proofs.LLBC.Poly.ResolvePolyBeq
import Proofs.LLBC.AstLower
import LLBC.Import.Oracle

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.IrisWP

open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly

/-! ## Section 1: Computable Bounded-DAG `BundleFuelStable` Checker (`c1f2ac7` 5-arg `resolvePoly?`) -/

section BundleFuelStableChecker

/-- Simple non-recursive `PolyConst` check for key/const evaluation (`Bool`, `Int`, `Var`). -/
def checkKeyConstSimple : PolyConst → Bool
  | .Bool _ | .Int _ _ | .Var _ _ => true
  | _ => false

/-- Bounded-depth check on `PolyConst` ensuring `resolveConstInt?` is fuel-invariant above `d + 1`. -/
def checkPolyConstFuelDepth : Nat → PolyConst → Bool
  | 0, _ => false
  | _, .Bool _ | _, .Int _ _ | _, .Var _ _ | _, .PtrNoProvenance _ | _, .Unsupported _ => true
  | _, .FnPtr _ _ _ _ | _, .TraitFnPtr _ _ _ _ _ _ | _, .GlobalRef _ _ _
  | _, .VTablePtr _ _ _ _ _ | _, .TraitVTablePtr _ _ | _, .TypeId _ => true
  | _ + 1, .SizeOf _ | _ + 1, .AlignOf _ | _ + 1, .OffsetOf _ _ _ | _ + 1, .TraitConst _ _ =>
    false

theorem resolveConstInt?_fuel_stable_of_check (T : Type) [Target T] (bundle : PolyBundle)
    {d : Nat} {c : PolyConst} (hc : checkPolyConstFuelDepth d c = true)
    (env : MonoEnv) (f₁ f₂ : Nat) (hf₁ : 1 ≤ f₁) (hf₂ : 1 ≤ f₂) :
    resolveConstInt? T bundle env c f₁ = resolveConstInt? T bundle env c f₂ := by
  cases d with
  | zero => simp [checkPolyConstFuelDepth] at hc
  | succ _ =>
    obtain ⟨k₁, rfl⟩ : ∃ k₁, f₁ = k₁ + 1 := ⟨f₁ - 1, by omega⟩
    obtain ⟨k₂, rfl⟩ : ∃ k₂, f₂ = k₂ + 1 := ⟨f₂ - 1, by omega⟩
    cases c <;> try simp [checkPolyConstFuelDepth] at hc
    all_goals
      unfold resolveConstInt?
      rfl

mutual
  /-- Computable bounded-DAG check (`d ≤ 18`, `3 * 18 = 54 ≤ 60`) on `PolyTyId` guaranteeing
      fuel-invariance of `(resolvePoly? ...).toOption` for `fuel ≥ 3 * d`. -/
  def checkPolyTyFuelDepth (bundle : PolyBundle) (depth : Nat) (id : PolyTyId) : Bool :=
    match depth with
    | 0 => false
    | d + 1 =>
      match bundle.polyTypes[id]? with
      | none => true
      | some pdef =>
        match pdef with
        | .Int _ _ | .Bool | .Char | .RawByte | .Str | .FnDef none | .Never
        | .VTablePtr _ | .TypeVar _ _ | .Unsupported _ => true
        | .FnDef (some (.Fun fref)) =>
          fref.typeArgs.all (checkNominalKeyFuelDepth bundle d) &&
          fref.constArgs.all checkKeyConstSimple
        | .FnDef (some _) => false
        | .FnPtr _ inputs output? _ =>
          inputs.all (checkNominalKeyFuelDepth bundle d) &&
          match output? with
          | none => true
          | some o => checkNominalKeyFuelDepth bundle d o
        | .Ref _ pt => checkPolyTyFuelDepth bundle d pt
        | .Box pt alloc? =>
          checkPolyTyFuelDepth bundle d pt &&
          match alloc? with
          | none => true
          | some aid => checkPolyTyFuelDepth bundle d aid
        | .RawPtr _ pt | .PtrMetadata pt =>
          checkMetaKindFuelDepth bundle d pt && checkNominalKeyFuelDepth bundle d pt
        | .DynMetadata pt =>
          checkNominalKeyFuelDepth bundle d pt
        | .Array elem cnt =>
          checkPolyConstFuelDepth d cnt && checkPolyTyFuelDepth bundle d elem
        | .Slice elem => checkPolyTyFuelDepth bundle d elem
        | .Pattern base patOpt =>
          checkPolyTyFuelDepth bundle d base &&
          match patOpt, bundle.polyTypes[base]? with
          | some .PatternedPtrNonNull, some (.RawPtr _ pt) => checkNominalKeyFuelDepth bundle d pt
          | _, _ => true
        | .Adt declId tArgs cArgs trArgs =>
          match findAdt? bundle declId with
          | .error _ => true
          | .ok adt =>
            match adt.kind with
            | .Alias inner =>
              tArgs.all (checkPolyTyFuelDepth bundle d) &&
              cArgs.all (checkPolyConstFuelDepth d) &&
              trArgs.all (checkTraitRefFuelDepth bundle d) &&
              checkPolyTyFuelDepth bundle d inner
            | _ =>
              tArgs.all (checkNominalKeyFuelDepth bundle d) &&
              cArgs.all (checkPolyConstFuelDepth d) &&
              trArgs.all (checkTraitRefFuelDepth bundle d)
        | .TraitType trId assocId extraTys extraConsts extraTrs =>
          extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty &&
          (match bundle.traitRefs[trId]? with
           | none | some (.TraitImpl _ _ _ _ _) | some (.BuiltinOrAuto _ _ _ _ _ _) | some (.Unsupported _) => true
           | _ => false) &&
          checkTraitRefFuelDepth bundle d trId &&
          bundle.traitImpls.toList.all (fun timpl =>
            match timpl.types.find? (fun p => p.1 == assocId) with
            | some (_, assocPty) => checkPolyTyFuelDepth bundle d assocPty
            | none => true)
        | .DynTrait _ _ _ _ _ _ _ _ => false
  termination_by structural depth

  /-- Bounded-DAG check for `resolveMetaKind?` at `id`. -/
  def checkMetaKindFuelDepth (bundle : PolyBundle) (depth : Nat) (id : PolyTyId) : Bool :=
    match depth with
    | 0 => false
    | d + 1 =>
      match bundle.polyTypes[id]? with
      | none => true
      | some pdef =>
        match pdef with
        | .Slice _ | .Str | .DynTrait _ _ _ _ _ _ _ _ | .TypeVar _ _
        | .Int _ _ | .Bool | .Char | .RawByte | .Ref _ _ | .Box _ _ | .RawPtr _ _
        | .FnDef _ | .FnPtr _ _ _ _ | .Never | .Array _ _ | .PtrMetadata _
        | .DynMetadata _ | .VTablePtr _ | .Unsupported _ => true
        | .Pattern base _ => checkMetaKindFuelDepth bundle d base
        | .Adt declId tArgs cArgs trArgs =>
          match findAdt? bundle declId with
          | .error _ => true
          | .ok adt =>
            match adt.ptrMetadata with
            | some .None | some .Length | some (.VTable _) => true
            | some (.InheritFrom inner) =>
              tArgs.all (fun t => checkPolyTyFuelDepth bundle d t && checkMetaKindFuelDepth bundle d t) &&
              cArgs.all (checkPolyConstFuelDepth d) &&
              trArgs.all (checkTraitRefFuelDepth bundle d) &&
              checkMetaKindFuelDepth bundle d inner
            | none =>
              match adt.kind with
              | .Union _ | .Enum _ => true
              | .Alias inner =>
                tArgs.all (fun t => checkPolyTyFuelDepth bundle d t && checkMetaKindFuelDepth bundle d t) &&
                cArgs.all (checkPolyConstFuelDepth d) &&
                trArgs.all (checkTraitRefFuelDepth bundle d) &&
                checkMetaKindFuelDepth bundle d inner
              | .Struct fields =>
                match fields.getLast? with
                | none => true
                | some last =>
                  tArgs.all (fun t => checkPolyTyFuelDepth bundle d t && checkMetaKindFuelDepth bundle d t) &&
                  cArgs.all (checkPolyConstFuelDepth d) &&
                  trArgs.all (checkTraitRefFuelDepth bundle d) &&
                  checkMetaKindFuelDepth bundle d last
              | .Opaque =>
                if adt.isUnsafeCell || adt.isUnsafePinned then
                  match tArgs.head? with
                  | some inner => checkMetaKindFuelDepth bundle d inner
                  | none => true
                else true
        | .TraitType _ _ _ _ _ => false
  termination_by structural depth

  /-- Bounded-DAG check for `evalNominalTyKeyWithEnv?` & `evalNominalTyKey?` at `id`. -/
  def checkNominalKeyFuelDepth (bundle : PolyBundle) (depth : Nat) (id : PolyTyId) : Bool :=
    match depth with
    | 0 => false
    | d + 1 =>
      match bundle.polyTypes[id]? with
      | none => true
      | some pdef =>
        match pdef with
        | .Int _ _ | .Bool | .Char | .RawByte | .Str | .FnDef none | .Never
        | .VTablePtr _ | .TypeVar _ _ | .Unsupported _ => true
        | .FnDef (some (.Fun fref)) =>
          fref.typeArgs.all (checkNominalKeyFuelDepth bundle d) &&
          fref.constArgs.all checkKeyConstSimple
        | .FnDef (some _) => false
        | .FnPtr _ inputs output? _ =>
          inputs.all (checkNominalKeyFuelDepth bundle d) &&
          match output? with
          | none => true
          | some o => checkNominalKeyFuelDepth bundle d o
        | .Ref _ pt | .RawPtr _ pt | .Slice pt | .DynMetadata pt =>
          checkNominalKeyFuelDepth bundle d pt
        | .Box pt alloc? =>
          checkNominalKeyFuelDepth bundle d pt &&
          match alloc? with
          | none => true
          | some aid => checkNominalKeyFuelDepth bundle d aid
        | .Array elem cnt =>
          checkKeyConstSimple cnt && checkNominalKeyFuelDepth bundle d elem
        | .Pattern base patOpt =>
          checkNominalKeyFuelDepth bundle d base &&
          match patOpt, bundle.polyTypes[base]? with
          | some .PatternedPtrNonNull, some (.RawPtr _ pt) => checkNominalKeyFuelDepth bundle d pt
          | _, _ => true
        | .Adt declId tArgs cArgs _ =>
          (match findAdt? bundle declId with
           | .ok adt => !(adt.kind matches .Alias _)
           | .error _ => true) &&
          tArgs.all (checkNominalKeyFuelDepth bundle d) &&
          cArgs.all checkKeyConstSimple
        | _ => false
  termination_by structural depth

  /-- Bounded-DAG check for `resolveTraitRef?` and `evalTraitArgKey?` at `trId`. -/
  def checkTraitRefFuelDepth (bundle : PolyBundle) (depth : Nat) (trId : TraitRefId) : Bool :=
    match depth with
    | 0 => false
    | d + 1 =>
      match bundle.traitRefs[trId]? with
      | none => true
      | some trDef =>
        match trDef with
        | .Clause _ _ _ | .SelfId _ | .Unsupported _ => true
        | .BuiltinOrAuto _ isNoop _ assocTypes pointeeSelfTy? _ =>
          isNoop || (assocTypes.isEmpty && pointeeSelfTy?.isNone)
        | .TraitImpl _ _ tArgs cArgs trArgs =>
          tArgs.all (fun t => checkPolyTyFuelDepth bundle d t && checkNominalKeyFuelDepth bundle d t) &&
          cArgs.all (fun c => checkPolyConstFuelDepth d c && checkKeyConstSimple c) &&
          trArgs.all (checkTraitRefFuelDepth bundle d)
        | _ => false
  termination_by structural depth
end

/-- Top-level computable checker for `BundleFuelStable T bundle` at DAG depth `18` (`3 * 18 = 54 ≤ 60`). -/
def checkBundleFuelStable (bundle : PolyBundle) : Bool :=
  (List.range bundle.polyTypes.size).all (checkPolyTyFuelDepth bundle 18)

private theorem cbs_getPolyTy?_of_none {bundle : PolyBundle} {id : PolyTyId}
    (h : bundle.polyTypes[id]? = none) :
    ∃ msg, getPolyTy? bundle id = .error msg := by
  unfold getPolyTy?
  by_cases hlt : id < bundle.polyTypes.size
  · exfalso; rw [Array.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩] at h; cases h
  · simp [hlt, throw, throwThe, MonadExceptOf.throw]

private theorem cbs_getPolyTy?_of_some {bundle : PolyBundle} {id : PolyTyId} {d : PolyTyDef}
    (h : bundle.polyTypes[id]? = some d) :
    getPolyTy? bundle id = .ok d := by
  obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp h
  simp [getPolyTy?, hlt, hget, Pure.pure, Except.pure]

private theorem cbs_getTraitRefDef?_of_none {bundle : PolyBundle} {id : TraitRefId}
    (h : bundle.traitRefs[id]? = none) :
    ∃ msg, getTraitRefDef? bundle id = .error msg := by
  unfold getTraitRefDef?
  by_cases hlt : id < bundle.traitRefs.size
  · exfalso; rw [Array.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩] at h; cases h
  · simp [hlt, throw, throwThe, MonadExceptOf.throw]

private theorem cbs_getTraitRefDef?_of_some {bundle : PolyBundle} {id : TraitRefId} {d : PolyTraitRefDef}
    (h : bundle.traitRefs[id]? = some d) :
    getTraitRefDef? bundle id = .ok d := by
  obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp h
  simp [getTraitRefDef?, hlt, hget, Pure.pure, Except.pure]

private theorem cbs_forIn_eq {α β ε : Type} :
    ∀ (xs : List α) (acc : β) (f₁ f₂ : α → β → Except ε (ForInStep β)),
      (∀ x ∈ xs, ∀ b, f₁ x b = f₂ x b) →
      forIn xs acc f₁ = forIn xs acc f₂
  | [], _, _, _, _ => rfl
  | x :: xs, acc, f₁, f₂, hf => by
    simp only [List.forIn_cons]
    rw [hf x (.head _) acc]
    cases f₂ x acc with
    | error _ => rfl
    | ok st =>
      cases st with
      | done _ => rfl
      | yield b' =>
        simp only [bind, Except.bind]
        exact cbs_forIn_eq xs b' f₁ f₂ (fun y hy => hf y (.tail _ hy))

private theorem cbs_forIn_toOption_eq {α β ε : Type} :
    ∀ (xs : List α) (acc : β) (f₁ f₂ : α → β → Except ε (ForInStep β)),
      (∀ x ∈ xs, ∀ b, (f₁ x b).toOption = (f₂ x b).toOption) →
      (forIn xs acc f₁).toOption = (forIn xs acc f₂).toOption
  | [], _, _, _, _ => rfl
  | x :: xs, acc, f₁, f₂, hf => by
    simp only [List.forIn_cons]
    have hx := hf x (.head _) acc
    cases h1 : f₁ x acc <;> cases h2 : f₂ x acc
    · rfl
    · simp [h1, h2, Except.toOption] at hx
    · simp [h1, h2, Except.toOption] at hx
    · simp only [h1, h2, Except.toOption, Option.some.injEq] at hx
      subst hx
      rename_i st
      cases st with
      | done _ => rfl
      | yield b' =>
        simp only [bind, Except.bind]
        exact cbs_forIn_toOption_eq xs b' f₁ f₂ (fun y hy => hf y (.tail _ hy))

private theorem cbs_ok_bind {ε α β : Type} (a : α) (k : α → Except ε β) :
    (Except.ok a >>= k) = k a := rfl

private theorem cbs_bind_toOption_eq {ε α β : Type}
    {x₁ x₂ : Except ε α} {k₁ k₂ : α → Except ε β}
    (hx : x₁.toOption = x₂.toOption)
    (hk : ∀ a, x₁ = .ok a → x₂ = .ok a → (k₁ a).toOption = (k₂ a).toOption) :
    (x₁ >>= k₁).toOption = (x₂ >>= k₂).toOption := by
  cases h1 : x₁ <;> cases h2 : x₂
  · rfl
  · simp [h1, h2, Except.toOption] at hx
  · simp [h1, h2, Except.toOption] at hx
  · simp only [h1, h2, Except.toOption, Option.some.injEq] at hx
    subst hx
    simp only [bind, Except.bind]
    exact hk _ h1 h2

private theorem cbs_toOption_ok_eq {ε α : Type} {x₁ x₂ : Except ε α} {r : α}
    (h : x₁.toOption = x₂.toOption) (hok : x₁ = .ok r) :
    x₂ = .ok r := by
  rw [hok] at h
  cases h2 : x₂ with
  | error _ => simp [h2, Except.toOption] at h
  | ok r₂ =>
    simp only [h2, Except.toOption, Option.some.injEq] at h
    subst h; rfl

private theorem cbs_mapM_toOption_eq {α β ε : Type} :
    ∀ (xs : List α) (f₁ f₂ : α → Except ε β),
      (∀ x ∈ xs, (f₁ x).toOption = (f₂ x).toOption) →
      (xs.mapM f₁).toOption = (xs.mapM f₂).toOption
  | [], _, _, _ => rfl
  | x :: xs, f₁, f₂, hf => by
    simp only [List.mapM_cons]
    refine cbs_bind_toOption_eq (hf x (.head _)) fun y _ _ => ?_
    exact cbs_bind_toOption_eq (cbs_mapM_toOption_eq xs f₁ f₂ (fun z hz => hf z (.tail _ hz)))
      (fun _ _ _ => rfl)

private theorem cbs_mapM_eq {α β ε : Type} :
    ∀ (xs : List α) (f₁ f₂ : α → Except ε β),
      (∀ x ∈ xs, f₁ x = f₂ x) →
      xs.mapM f₁ = xs.mapM f₂
  | [], _, _, _ => rfl
  | x :: xs, f₁, f₂, hf => by
    simp only [List.mapM_cons]
    rw [hf x (.head _)]
    cases f₂ x with
    | error _ => rfl
    | ok y =>
      simp only [bind, Except.bind]
      rw [cbs_mapM_eq xs f₁ f₂ (fun z hz => hf z (.tail _ hz))]

private theorem cbs_findTraitImpl?_mem {bundle : PolyBundle} {implId : Nat} {timpl : PolyTraitImpl}
    (h : findTraitImpl? bundle implId = .ok timpl) :
    timpl ∈ bundle.traitImpls.toList := by
  unfold findTraitImpl? at h
  cases hf : bundle.traitImpls.find? (·.id == implId) with
  | none => rw [hf] at h; cases h
  | some ti =>
    rw [hf] at h; injection h with heq; subst heq
    exact Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hf)

private theorem cbs_mem_of_mem_zipIdx {α : Type} {x : α} {i : Nat} :
    ∀ {xs : List α} {k : Nat}, (x, i) ∈ xs.zipIdx k → x ∈ xs
  | [], _, h => by cases h
  | y :: ys, k, h => by
    rcases List.mem_cons.mp h with heq | htail
    · injection heq with h1 _; subst h1; exact .head _
    · exact .tail _ (cbs_mem_of_mem_zipIdx htail)

private theorem cbs_ite_toOption_eq {α : Type} (c : Bool) {t₁ t₂ e₁ e₂ : Except String α}
    (ht : t₁.toOption = t₂.toOption) (he : e₁.toOption = e₂.toOption) :
    (if c = true then t₁ else e₁).toOption = (if c = true then t₂ else e₂).toOption := by
  cases c <;> assumption

private theorem cbs_dite_none {α : Type} (P : Prop) [Decidable P] {t e : Except String α}
    (ht : t.toOption = none) (he : e.toOption = none) :
    (if P then t else e).toOption = none := by
  by_cases h : P
  · simpa [h] using ht
  · simpa [h] using he

private theorem cbs_bind_all_none {α β : Type} (m : Except String α) (f : α → Except String β)
    (hf : ∀ a, (f a).toOption = none) :
    (m >>= f).toOption = none := by
  cases m with
  | error _ => rfl
  | ok a => exact hf a

private theorem cbs_bind_same_toOption_eq {ε α β : Type}
    (x : Except ε α) {k₁ k₂ : α → Except ε β}
    (hk : ∀ a, (k₁ a).toOption = (k₂ a).toOption) :
    (x >>= k₁).toOption = (x >>= k₂).toOption := by
  cases x with
  | error _ => rfl
  | ok a => exact hk a

private theorem cbs_ite_cond_toOption_eq {α : Type} (c : Bool) {t₁ t₂ e₁ e₂ : Except String α}
    (ht : c = true → t₁.toOption = t₂.toOption) (he : e₁.toOption = e₂.toOption) :
    (if c = true then t₁ else e₁).toOption = (if c = true then t₂ else e₂).toOption := by
  cases c
  · exact he
  · exact ht rfl

private theorem cbs_resolvePoly_box_step {T : Type} [Target T]
    {bundle : PolyBundle} {env : MonoEnv} {id pt : PolyTyId} {alloc? : Option PolyTyId}
    {allowPo : Bool} {k₁ k₂ : Nat}
    (hget : bundle.polyTypes[id]? = some (.Box pt alloc?))
    (hpt : (MiniRust.Poly.resolvePoly? T bundle env pt true k₁).toOption =
      (MiniRust.Poly.resolvePoly? T bundle env pt true k₂).toOption)
    (halloc : ∀ aid, alloc? = some aid →
      (MiniRust.Poly.resolvePoly? T bundle env aid allowPo k₁).toOption =
        (MiniRust.Poly.resolvePoly? T bundle env aid allowPo k₂).toOption) :
    (MiniRust.Poly.resolvePoly? T bundle env id allowPo (k₁ + 1)).toOption =
    (MiniRust.Poly.resolvePoly? T bundle env id allowPo (k₂ + 1)).toOption := by
  unfold MiniRust.Poly.resolvePoly?
  rw [cbs_getPolyTy?_of_some hget]
  dsimp only [bind, Except.bind]
  cases alloc? with
  | none =>
    dsimp only
    exact cbs_bind_toOption_eq hpt (fun _ _ _ => rfl)
  | some allocId =>
    have ha := halloc allocId rfl
    clear halloc hget
    dsimp only
    cases hgp : getPolyTy? bundle allocId with
    | error _ =>
      dsimp only
      cases h1 : MiniRust.Poly.resolvePoly? T bundle env allocId allowPo k₁ <;>
      cases h2 : MiniRust.Poly.resolvePoly? T bundle env allocId allowPo k₂
      · rename_i e₁ e₂; dsimp only
        cases e₁.startsWith "LayoutOracle missing entry" <;>
        cases e₂.startsWith "LayoutOracle missing entry" <;> rfl
      · rw [h1, h2] at ha; cases ha
      · rw [h1, h2] at ha; cases ha
      · rw [h1, h2] at ha; injection ha with ha'; subst ha'
        dsimp only [Pure.pure, Except.pure]
        refine cbs_ite_toOption_eq _ rfl ?_
        refine cbs_ite_toOption_eq _ ?_ (cbs_bind_toOption_eq hpt (fun _ _ _ => rfl))
        exact cbs_ite_toOption_eq _ rfl (cbs_bind_toOption_eq hpt (fun _ _ _ => rfl))
    | ok pA =>
      by_cases hadtP : ∃ adtId tA cA trA, pA = .Adt adtId tA cA trA
      · rcases hadtP with ⟨adtId, tA, cA, trA, rfl⟩
        dsimp only
        cases findAdt? bundle adtId with
        | error _ =>
          dsimp only
          cases h1 : MiniRust.Poly.resolvePoly? T bundle env allocId allowPo k₁ <;>
          cases h2 : MiniRust.Poly.resolvePoly? T bundle env allocId allowPo k₂
          · rename_i e₁ e₂; dsimp only
            cases e₁.startsWith "LayoutOracle missing entry" <;>
            cases e₂.startsWith "LayoutOracle missing entry" <;> rfl
          · rw [h1, h2] at ha; cases ha
          · rw [h1, h2] at ha; cases ha
          · rw [h1, h2] at ha; injection ha with ha'; subst ha'
            dsimp only [Pure.pure, Except.pure]
            refine cbs_ite_toOption_eq _ rfl ?_
            refine cbs_ite_toOption_eq _ ?_ (cbs_bind_toOption_eq hpt (fun _ _ _ => rfl))
            exact cbs_ite_toOption_eq _ rfl (cbs_bind_toOption_eq hpt (fun _ _ _ => rfl))
        | ok aAdt =>
          dsimp only
          refine cbs_ite_toOption_eq _ rfl ?_
          cases h1 : MiniRust.Poly.resolvePoly? T bundle env allocId allowPo k₁ <;>
          cases h2 : MiniRust.Poly.resolvePoly? T bundle env allocId allowPo k₂
          · rename_i e₁ e₂; dsimp only
            cases e₁.startsWith "LayoutOracle missing entry" <;>
            cases e₂.startsWith "LayoutOracle missing entry" <;> rfl
          · rw [h1, h2] at ha; cases ha
          · rw [h1, h2] at ha; cases ha
          · rw [h1, h2] at ha; injection ha with ha'; subst ha'
            dsimp only [Pure.pure, Except.pure]
            refine cbs_ite_toOption_eq _ rfl ?_
            refine cbs_ite_toOption_eq _ ?_ (cbs_bind_toOption_eq hpt (fun _ _ _ => rfl))
            exact cbs_ite_toOption_eq _ rfl (cbs_bind_toOption_eq hpt (fun _ _ _ => rfl))
      · have hnot : ∀ adtId tA cA trA, pA ≠ .Adt adtId tA cA trA :=
          fun a b c d heq => hadtP ⟨a, b, c, d, heq⟩
        clear hadtP
        cases pA <;> try (exfalso; exact hnot _ _ _ _ rfl)
        all_goals
          clear hnot hgp
          dsimp only
          cases h1 : MiniRust.Poly.resolvePoly? T bundle env allocId allowPo k₁ <;>
          cases h2 : MiniRust.Poly.resolvePoly? T bundle env allocId allowPo k₂
          · rename_i e₁ e₂; dsimp only
            cases e₁.startsWith "LayoutOracle missing entry" <;>
            cases e₂.startsWith "LayoutOracle missing entry" <;> rfl
          · rw [h1, h2] at ha; cases ha
          · rw [h1, h2] at ha; cases ha
          · rw [h1, h2] at ha; injection ha with ha'; subst ha'
            dsimp only [Pure.pure, Except.pure]
            refine cbs_ite_toOption_eq _ rfl ?_
            refine cbs_ite_toOption_eq _ ?_ (cbs_bind_toOption_eq hpt (fun _ _ _ => rfl))
            exact cbs_ite_toOption_eq _ rfl (cbs_bind_toOption_eq hpt (fun _ _ _ => rfl))

private theorem cbs_resolveTraitRef_not_dyn {T : Type} [Target T]
    {bundle : PolyBundle} {d : Nat} {env : MonoEnv} {trId : TraitRefId} {f : Nat} {r : ResolvedTraitRef}
    (hnot : (match bundle.traitRefs[trId]? with
      | none | some (.TraitImpl _ _ _ _ _) | some (.BuiltinOrAuto _ _ _ _ _ _) | some (.Unsupported _) => true
      | _ => false) = true)
    (htrd : checkTraitRefFuelDepth bundle d trId = true)
    (hok : resolveTraitRef? T bundle env trId f = .ok r) :
    ∀ a b c d1 e g h i, r ≠ .Dyn a b c d1 e g h i := by
  intro a b c d1 e g h i hr
  subst hr
  cases d with
  | zero => simp [checkTraitRefFuelDepth] at htrd
  | succ d' =>
    cases f with
    | zero => unfold resolveTraitRef? at hok; cases hok
    | succ k =>
      unfold resolveTraitRef? at hok
      cases hget : bundle.traitRefs[trId]? with
      | none =>
        obtain ⟨msg, hmsg⟩ := cbs_getTraitRefDef?_of_none hget
        simp [hmsg, bind, Except.bind] at hok
      | some trDef =>
        rw [hget] at hnot
        rw [cbs_getTraitRefDef?_of_some hget] at hok
        dsimp only [bind, Except.bind] at hok
        cases trDef with
        | Clause _ _ _ | SelfId _ | Dyn _ _ _ | ParentClause _ _ _ _ _ | ItemClause _ _ _ _ _ _ _ _ _ =>
          cases hnot
        | Unsupported _ => cases hok
        | BuiltinOrAuto tid isNoop _ assocTypes pointeeSelfTy? isCopyClone =>
          cases isNoop with
          | true => cases hok
          | false =>
            unfold checkTraitRefFuelDepth at htrd
            rw [hget] at htrd
            simp only [Bool.false_or, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at htrd
            rcases htrd with ⟨rfl, rfl⟩
            cases hok
        | TraitImpl implId _ tArgs cArgs trArgs =>
          dsimp only at hok
          cases hfi : findTraitImpl? bundle implId with
          | error _ => rw [hfi] at hok; cases hok
          | ok timpl =>
            rw [hfi] at hok; dsimp only at hok
            cases hneg : timpl.isNegative with
            | true => rw [hneg] at hok; cases hok
            | false =>
              simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hok
              revert hok
              generalize (forIn tArgs ([] : List ResolvedTy) _ : Except String (List ResolvedTy)) = mT at *
              intro hok
              cases mT with
              | error _ => cases hok
              | ok rTys =>
                dsimp only at hok
                revert hok
                generalize (forIn cArgs ([] : List Int) _ : Except String (List Int)) = mC at *
                intro hok
                cases mC with
                | error _ => cases hok
                | ok mCs =>
                  dsimp only at hok
                  revert hok
                  generalize (forIn trArgs ([] : List ResolvedTraitRef) _ : Except String (List ResolvedTraitRef)) = mTr at *
                  intro hok
                  cases mTr with
                  | error _ => cases hok
                  | ok mTrs => cases hok

theorem checkFuelDepth_all_sound {T : Type} [Target T] (bundle : PolyBundle) :
    ∀ (d : Nat),
      (∀ id, checkPolyTyFuelDepth bundle d id = true →
        ∀ (f₁ f₂ : Nat), 3 * d ≤ f₁ → 3 * d ≤ f₂ →
        ∀ env allowPo,
          (MiniRust.Poly.resolvePoly? T bundle env id allowPo f₁).toOption =
          (MiniRust.Poly.resolvePoly? T bundle env id allowPo f₂).toOption) ∧
      (∀ id, checkMetaKindFuelDepth bundle d id = true →
        ∀ (f₁ f₂ : Nat), 3 * d ≤ f₁ → 3 * d ≤ f₂ →
        ∀ env,
          (resolveMetaKind? T bundle env id f₁).toOption =
          (resolveMetaKind? T bundle env id f₂).toOption) ∧
      (∀ id, checkNominalKeyFuelDepth bundle d id = true →
        ∀ (f₁ f₂ : Nat), 3 * d ≤ f₁ → 3 * d ≤ f₂ →
        ∀ kenv monoEnv?,
          (evalNominalTyKeyWithEnv? T bundle kenv monoEnv? id f₁).toOption =
          (evalNominalTyKeyWithEnv? T bundle kenv monoEnv? id f₂).toOption) ∧
      (∀ trId, checkTraitRefFuelDepth bundle d trId = true →
        ∀ (f₁ f₂ : Nat), 3 * d ≤ f₁ → 3 * d ≤ f₂ →
        (∀ env,
          (resolveTraitRef? T bundle env trId f₁).toOption =
          (resolveTraitRef? T bundle env trId f₂).toOption) ∧
        (∀ env,
          (evalTraitArgKey? T bundle env trId (f₁ + 1)).toOption =
          (evalTraitArgKey? T bundle env trId (f₂ + 1)).toOption))
  | 0 =>
    ⟨fun _ h => by simp [checkPolyTyFuelDepth] at h,
     fun _ h => by simp [checkMetaKindFuelDepth] at h,
     fun _ h => by simp [checkNominalKeyFuelDepth] at h,
     fun _ h => by simp [checkTraitRefFuelDepth] at h⟩
  | d + 1 => by
    obtain ⟨ihTy, ihMk, ihNk, ihTr⟩ := checkFuelDepth_all_sound (T := T) bundle d
    have ihNkTop : ∀ {id : PolyTyId}, checkNominalKeyFuelDepth bundle d id = true →
        ∀ (k₁ k₂ : Nat), 3 * d + 1 ≤ k₁ → 3 * d + 1 ≤ k₂ →
        ∀ env,
          (evalNominalTyKey? T bundle env id k₁).toOption =
          (evalNominalTyKey? T bundle env id k₂).toOption := by
      intro id hc k₁ k₂ hk₁ hk₂ env
      obtain ⟨j₁, rfl⟩ : ∃ j₁, k₁ = j₁ + 1 := ⟨k₁ - 1, by omega⟩
      obtain ⟨j₂, rfl⟩ : ∃ j₂, k₂ = j₂ + 1 := ⟨k₂ - 1, by omega⟩
      unfold evalNominalTyKey?
      exact ihNk id hc j₁ j₂ (by omega) (by omega) _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- 1. `resolvePoly?`
      intro id hc f₁ f₂ hf₁ hf₂ env allowPo
      obtain ⟨k₁, rfl⟩ : ∃ k₁, f₁ = k₁ + 1 := ⟨f₁ - 1, by omega⟩
      obtain ⟨k₂, rfl⟩ : ∃ k₂, f₂ = k₂ + 1 := ⟨f₂ - 1, by omega⟩
      unfold checkPolyTyFuelDepth at hc
      cases hget : bundle.polyTypes[id]? with
      | none =>
        unfold MiniRust.Poly.resolvePoly?
        obtain ⟨msg, hmsg⟩ := cbs_getPolyTy?_of_none hget
        simp [hmsg, bind, Except.bind, Except.toOption]
      | some pdef =>
        rw [hget] at hc
        cases pdef with
        | Int _ _ | Bool | Char | RawByte | Str | Never | VTablePtr _ | TypeVar _ _ | Unsupported _ =>
          unfold MiniRust.Poly.resolvePoly?
          rw [cbs_getPolyTy?_of_some hget]; rfl
        | DynTrait _ _ _ _ _ _ _ _ => cases hc
        | FnDef callee? =>
          cases callee? with
          | none =>
            unfold MiniRust.Poly.resolvePoly?
            rw [cbs_getPolyTy?_of_some hget]; rfl
          | some callee =>
            cases callee with
            | Trait _ _ _ _ _ _ | TraitConstInit _ _ | StaticInitAddr _ => cases hc
            | Fun fref =>
              dsimp only at hc
              simp only [Bool.and_eq_true] at hc
              obtain ⟨j₁, rfl⟩ : ∃ j₁, k₁ = j₁ + 1 := ⟨k₁ - 1, by omega⟩
              obtain ⟨j₂, rfl⟩ : ∃ j₂, k₂ = j₂ + 1 := ⟨k₂ - 1, by omega⟩
              unfold MiniRust.Poly.resolvePoly?
              simp only [cbs_getPolyTy?_of_some hget, cbs_ok_bind]
              refine cbs_bind_same_toOption_eq _ fun r => ?_
              obtain ⟨u₁, rfl⟩ : ∃ u₁, j₁ = u₁ + 1 := ⟨j₁ - 1, by omega⟩
              obtain ⟨u₂, rfl⟩ : ∃ u₂, j₂ = u₂ + 1 := ⟨j₂ - 1, by omega⟩
              refine cbs_bind_toOption_eq ?_ (fun _ _ _ => rfl)
              refine cbs_bind_toOption_eq
                (cbs_mapM_toOption_eq fref.typeArgs _ _ fun t ht =>
                  ihNk t ((List.all_eq_true.mp hc.1) t ht) (u₁ + 1) (u₂ + 1) (by omega) (by omega) _ _)
                fun tks _ _ => ?_
              refine cbs_bind_toOption_eq (congrArg Except.toOption ?_) (fun _ _ _ => rfl)
              refine cbs_mapM_eq fref.constArgs _ _ fun c hcm => ?_
              have hcs_c := (List.all_eq_true.mp hc.2) c hcm
              cases c <;> simp [checkKeyConstSimple] at hcs_c <;> rfl
        | FnPtr abi inputs output? boundRegions =>
          dsimp only at hc
          simp only [Bool.and_eq_true] at hc
          unfold MiniRust.Poly.resolvePoly?
          simp only [cbs_getPolyTy?_of_some hget, cbs_ok_bind]
          refine cbs_bind_same_toOption_eq _ fun r => ?_
          have hins :
              (inputs.mapM (evalNominalTyKey? T bundle env · k₁)).toOption =
              (inputs.mapM (evalNominalTyKey? T bundle env · k₂)).toOption :=
            cbs_mapM_toOption_eq inputs _ _ fun t ht =>
              ihNkTop ((List.all_eq_true.mp hc.1) t ht) k₁ k₂ (by omega) (by omega) env
          refine cbs_bind_toOption_eq hins fun inKeys _ _ => ?_
          cases output? with
          | none => rfl
          | some o =>
            dsimp only at hc ⊢
            exact cbs_bind_toOption_eq
              (cbs_bind_toOption_eq (ihNkTop hc.2 k₁ k₂ (by omega) (by omega) env) (fun _ _ _ => rfl))
              (fun _ _ _ => rfl)
        | Box pt alloc? =>
          dsimp only at hc
          simp only [Bool.and_eq_true] at hc
          exact cbs_resolvePoly_box_step hget (ihTy pt hc.1 k₁ k₂ (by omega) (by omega) env true)
            (fun aid haid => by subst haid; exact ihTy aid hc.2 k₁ k₂ (by omega) (by omega) env allowPo)
        | Ref mutbl pt =>
          unfold MiniRust.Poly.resolvePoly?
          rw [cbs_getPolyTy?_of_some hget]; dsimp only [bind, Except.bind] at hc ⊢
          exact cbs_bind_toOption_eq (ihTy pt hc k₁ k₂ (by omega) (by omega) env true) (fun _ _ _ => rfl)
        | RawPtr mutbl pt =>
          dsimp only at hc
          simp only [Bool.and_eq_true] at hc
          unfold MiniRust.Poly.resolvePoly?
          rw [cbs_getPolyTy?_of_some hget, cbs_ok_bind]; dsimp only
          refine cbs_bind_toOption_eq (ihMk pt hc.1 k₁ k₂ (by omega) (by omega) env) fun mk _ _ => ?_
          refine cbs_bind_same_toOption_eq _ fun r => ?_
          exact cbs_bind_toOption_eq (ihNkTop hc.2 k₁ k₂ (by omega) (by omega) env) (fun _ _ _ => rfl)
        | PtrMetadata pt =>
          dsimp only at hc
          simp only [Bool.and_eq_true] at hc
          unfold MiniRust.Poly.resolvePoly?
          rw [cbs_getPolyTy?_of_some hget, cbs_ok_bind]; dsimp only
          refine cbs_bind_toOption_eq (ihMk pt hc.1 k₁ k₂ (by omega) (by omega) env) fun mk _ _ => ?_
          refine cbs_bind_same_toOption_eq _ fun r => ?_
          exact cbs_bind_toOption_eq (ihNkTop hc.2 k₁ k₂ (by omega) (by omega) env) (fun _ _ _ => rfl)
        | DynMetadata pt =>
          dsimp only at hc
          unfold MiniRust.Poly.resolvePoly?
          simp only [cbs_getPolyTy?_of_some hget, cbs_ok_bind]
          refine cbs_bind_same_toOption_eq _ fun r => ?_
          exact cbs_bind_toOption_eq (ihNkTop hc k₁ k₂ (by omega) (by omega) env) (fun _ _ _ => rfl)
        | Slice elem =>
          unfold MiniRust.Poly.resolvePoly?
          rw [cbs_getPolyTy?_of_some hget]; dsimp only [bind, Except.bind] at hc ⊢
          exact cbs_bind_toOption_eq (ihTy elem hc k₁ k₂ (by omega) (by omega) env allowPo) (fun _ _ _ => rfl)
        | Array elem cnt =>
          unfold MiniRust.Poly.resolvePoly?
          rw [cbs_getPolyTy?_of_some hget]; dsimp only [bind, Except.bind] at hc ⊢
          simp only [Bool.and_eq_true] at hc
          refine cbs_bind_toOption_eq
            (congrArg Except.toOption (resolveConstInt?_fuel_stable_of_check T bundle hc.1 env k₁ k₂ (by omega) (by omega)))
            fun mCount _ _ => ?_
          by_cases hneg : mCount < 0
          · simp [hneg, throw, throwThe, MonadExceptOf.throw]
          · simp only [hneg, ↓reduceIte]
            exact cbs_bind_toOption_eq (ihTy elem hc.2 k₁ k₂ (by omega) (by omega) env (allowPo || mCount == 0))
              (fun _ _ _ => rfl)
        | Pattern base patOpt =>
          unfold MiniRust.Poly.resolvePoly?
          rw [cbs_getPolyTy?_of_some hget]; dsimp only [bind, Except.bind] at hc ⊢
          simp only [Bool.and_eq_true] at hc
          rcases hc with ⟨hc1, hc2⟩
          clear hget
          refine cbs_bind_toOption_eq (ihTy base hc1 k₁ k₂ (by omega) (by omega) env allowPo) fun r _ _ => ?_
          revert hc2
          cases patOpt with
          | none => intro _; rfl
          | some pat =>
            cases pat with
            | PatternedInt _ => intro _; rfl
            | PatternedPtrNonNull =>
              cases bundle.polyTypes[base]? with
              | none => intro _; rfl
              | some bdef =>
                cases bdef with
                | RawPtr _ pt =>
                  intro hc2
                  dsimp only at hc2 ⊢
                  rw [ihNkTop hc2 k₁ k₂ (by omega) (by omega) env]
                | _ => intro _; rfl
        | Adt declId tArgs cArgs trArgs =>
          dsimp only at hc
          unfold MiniRust.Poly.resolvePoly?
          rw [cbs_getPolyTy?_of_some hget]; dsimp only [bind, Except.bind]
          cases hadt : findAdt? bundle declId with
          | error _ => rfl
          | ok adt =>
            rw [hadt] at hc
            dsimp only at hc ⊢
            cases hk : adt.kind with
            | Alias inner =>
              rw [hk] at hc
              simp only [Bool.and_eq_true] at hc
              rcases hc with ⟨⟨⟨htA, hcA⟩, htrA⟩, hinner⟩
              refine cbs_bind_toOption_eq
                (cbs_forIn_toOption_eq tArgs.zipIdx [] _ _ fun ⟨t, idx⟩ hmem acc => ?_)
                fun rTys _ _ => ?_
              · have ht_mem := cbs_mem_of_mem_zipIdx hmem
                exact cbs_bind_toOption_eq
                  (ihTy t ((List.all_eq_true.mp htA) t ht_mem) k₁ k₂ (by omega) (by omega) env
                    (allowPo || !adtUsesTypeVarByValue bundle adt idx))
                  (fun _ _ _ => rfl)
              · have hcMap : cArgs.mapM (resolveConstInt? T bundle env · k₁) =
                    cArgs.mapM (resolveConstInt? T bundle env · k₂) :=
                  cbs_mapM_eq cArgs _ _ fun c hcm =>
                    resolveConstInt?_fuel_stable_of_check T bundle ((List.all_eq_true.mp hcA) c hcm)
                      env k₁ k₂ (by omega) (by omega)
                refine cbs_bind_toOption_eq (congrArg Except.toOption hcMap) fun mConsts _ _ => ?_
                have htrMap :
                    (trArgs.mapM (resolveTraitRef? T bundle env · k₁)).toOption =
                    (trArgs.mapM (resolveTraitRef? T bundle env · k₂)).toOption :=
                  cbs_mapM_toOption_eq trArgs _ _ fun tr htr =>
                    (ihTr tr ((List.all_eq_true.mp htrA) tr htr) k₁ k₂ (by omega) (by omega)).1 env
                refine cbs_bind_toOption_eq htrMap fun rTraits _ _ => ?_
                exact ihTy inner hinner k₁ k₂ (by omega) (by omega) _ allowPo
            | Struct fs | Union fs | Enum fs | Opaque =>
              rw [hk] at hc
              simp only [Bool.and_eq_true] at hc
              rcases hc with ⟨⟨htA, hcA⟩, htrA⟩
              dsimp only
              refine cbs_ite_toOption_eq _ rfl ?_
              have htKeys :
                  (tArgs.mapM (evalNominalTyKey? T bundle env · k₁)).toOption =
                  (tArgs.mapM (evalNominalTyKey? T bundle env · k₂)).toOption :=
                cbs_mapM_toOption_eq tArgs _ _ fun t ht =>
                  ihNkTop ((List.all_eq_true.mp htA) t ht) k₁ k₂ (by omega) (by omega) env
              refine cbs_bind_toOption_eq htKeys fun typeArgKeys _ _ => ?_
              have hcMap : cArgs.mapM (resolveConstInt? T bundle env · k₁) =
                  cArgs.mapM (resolveConstInt? T bundle env · k₂) :=
                cbs_mapM_eq cArgs _ _ fun c hcm =>
                  resolveConstInt?_fuel_stable_of_check T bundle ((List.all_eq_true.mp hcA) c hcm)
                    env k₁ k₂ (by omega) (by omega)
              refine cbs_bind_toOption_eq (congrArg Except.toOption hcMap) fun mConsts _ _ => ?_
              obtain ⟨j₁, rfl⟩ : ∃ j₁, k₁ = j₁ + 1 := ⟨k₁ - 1, by omega⟩
              obtain ⟨j₂, rfl⟩ : ∃ j₂, k₂ = j₂ + 1 := ⟨k₂ - 1, by omega⟩
              have htrKeys :
                  (trArgs.mapM (evalTraitArgKey? T bundle env · (j₁ + 1))).toOption =
                  (trArgs.mapM (evalTraitArgKey? T bundle env · (j₂ + 1))).toOption :=
                cbs_mapM_toOption_eq trArgs _ _ fun tr htr =>
                  (ihTr tr ((List.all_eq_true.mp htrA) tr htr) j₁ j₂ (by omega) (by omega)).2 env
              refine cbs_bind_toOption_eq htrKeys fun traitArgKeys _ _ => ?_
              cases bundle.oracle.lookup? declId typeArgKeys mConsts traitArgKeys with
              | some _ => rfl
              | none =>
                dsimp only
                refine Eq.trans (b := none) ?_ (Eq.symm ?_)
                all_goals
                  cases typeArgKeys.findSome? _ with
                  | some _ => rfl
                  | none =>
                    dsimp only [Pure.pure, Except.pure]
                    refine cbs_bind_all_none _ _ fun _ => cbs_dite_none _ ?_ rfl
                    first
                    | exact cbs_bind_all_none _ _ fun _ =>
                        cbs_bind_all_none _ _ fun _ =>
                          cbs_bind_all_none _ _ fun _ => rfl
                    | exact cbs_bind_all_none _ _ fun _ =>
                        cbs_bind_all_none _ _ fun _ => rfl
        | TraitType trId assocId extraTys extraConsts extraTrs =>
          unfold MiniRust.Poly.resolvePoly?
          rw [cbs_getPolyTy?_of_some hget]; dsimp only [bind, Except.bind] at hc ⊢
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
          rcases hc with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnotDyn⟩, htrd⟩, htimpls⟩
          refine cbs_bind_toOption_eq ((ihTr trId htrd k₁ k₂ (by omega) (by omega)).1 env) fun rRef hr1 _ => ?_
          cases rRef with
          | Builtin _ _ _ | UnsupportedDynAssocBound _ | NoopDestruct | UnknownDestruct => rfl
          | Dyn a b c d1 e g h i =>
            exact False.elim (cbs_resolveTraitRef_not_dyn hnotDyn htrd hr1 a b c d1 e g h i rfl)
          | Impl implId implTys implConsts implTrs =>
            dsimp only
            cases hfi : findTraitImpl? bundle implId with
            | error _ => rfl
            | ok timpl =>
              dsimp only
              cases hassoc : timpl.types.find? (fun p => p.1 == assocId) with
              | none => rfl
              | some pair =>
                rcases pair with ⟨_, assocPolyTy⟩
                have htimpl_mem := cbs_findTraitImpl?_mem hfi
                have htimpl_ok := (List.all_eq_true.mp htimpls) timpl htimpl_mem
                simp only [hassoc] at htimpl_ok
                dsimp only [List.forIn_nil, Pure.pure, Except.pure]
                exact ihTy assocPolyTy htimpl_ok k₁ k₂ (by omega) (by omega) _ allowPo
    · -- 2. `resolveMetaKind?`
      intro id hc f₁ f₂ hf₁ hf₂ env
      obtain ⟨k₁, rfl⟩ : ∃ k₁, f₁ = k₁ + 1 := ⟨f₁ - 1, by omega⟩
      obtain ⟨k₂, rfl⟩ : ∃ k₂, f₂ = k₂ + 1 := ⟨f₂ - 1, by omega⟩
      unfold checkMetaKindFuelDepth at hc
      unfold resolveMetaKind?
      cases hget : bundle.polyTypes[id]? with
      | none =>
        obtain ⟨msg, hmsg⟩ := cbs_getPolyTy?_of_none hget
        simp [hmsg, bind, Except.bind, Except.toOption]
      | some pdef =>
        rw [hget] at hc
        rw [cbs_getPolyTy?_of_some hget]
        dsimp only [bind, Except.bind] at hc ⊢
        cases pdef with
        | Slice _ | Str | DynTrait _ _ _ _ _ _ _ _ | TypeVar _ _ | Int _ _ | Bool | Char | RawByte
        | Ref _ _ | Box _ _ | RawPtr _ _ | FnDef _ | FnPtr _ _ _ _ | Never | Array _ _
        | PtrMetadata _ | DynMetadata _ | VTablePtr _ | Unsupported _ => rfl
        | TraitType _ _ _ _ _ => cases hc
        | Pattern base _ => exact ihMk base hc k₁ k₂ (by omega) (by omega) env
        | Adt declId tArgs cArgs trArgs =>
          dsimp only at hc ⊢
          cases hadt : findAdt? bundle declId with
          | error _ => rfl
          | ok adt =>
            rw [hadt] at hc
            dsimp only at hc ⊢
            have hunder : ∀ (inner : PolyTyId),
                (tArgs.all (fun t => checkPolyTyFuelDepth bundle d t && checkMetaKindFuelDepth bundle d t) &&
                 cArgs.all (checkPolyConstFuelDepth d) &&
                 trArgs.all (checkTraitRefFuelDepth bundle d) &&
                 checkMetaKindFuelDepth bundle d inner) = true →
                (do
                  match ← getPolyTy? bundle inner with
                  | .TypeVar 0 vid =>
                    match tArgs[vid]? with
                    | some argId => resolveMetaKind? T bundle env argId k₁
                    | none => throw s!"missing type arg {vid} while resolving pointer metadata"
                  | .Slice _ | .Str => return PointerMetaKind.ElementCount
                  | .DynTrait tid _ _ _ _ _ _ _ => return PointerMetaKind.VTablePointer ⟨mkName tid⟩
                  | _ =>
                    let mut rTys : List ResolvedTy := []
                    for t in tArgs do
                      match MiniRust.Poly.resolvePoly? T bundle env t true k₁ with
                      | .ok r => rTys := rTys ++ [r]
                      | .error _ =>
                        let mk ← resolveMetaKind? T bundle env t k₁
                        let pi := cutoffStubPointeeInfo mk true
                        rTys := rTys ++ [({ ty := MiniRust.Poly.unitTy, pointee := pi, isPointeeOnly := true } : ResolvedTy)]
                    let mut mConsts : List Int := []
                    for c in cArgs do
                      mConsts := mConsts ++ [← resolveConstInt? T bundle env c k₁]
                    let mut rTraits : List ResolvedTraitRef := []
                    for tr in trArgs do
                      rTraits := rTraits ++ [← resolveTraitRef? T bundle env tr k₁]
                    resolveMetaKind? T bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner k₁).toOption =
                (do
                  match ← getPolyTy? bundle inner with
                  | .TypeVar 0 vid =>
                    match tArgs[vid]? with
                    | some argId => resolveMetaKind? T bundle env argId k₂
                    | none => throw s!"missing type arg {vid} while resolving pointer metadata"
                  | .Slice _ | .Str => return PointerMetaKind.ElementCount
                  | .DynTrait tid _ _ _ _ _ _ _ => return PointerMetaKind.VTablePointer ⟨mkName tid⟩
                  | _ =>
                    let mut rTys : List ResolvedTy := []
                    for t in tArgs do
                      match MiniRust.Poly.resolvePoly? T bundle env t true k₂ with
                      | .ok r => rTys := rTys ++ [r]
                      | .error _ =>
                        let mk ← resolveMetaKind? T bundle env t k₂
                        let pi := cutoffStubPointeeInfo mk true
                        rTys := rTys ++ [({ ty := MiniRust.Poly.unitTy, pointee := pi, isPointeeOnly := true } : ResolvedTy)]
                    let mut mConsts : List Int := []
                    for c in cArgs do
                      mConsts := mConsts ++ [← resolveConstInt? T bundle env c k₂]
                    let mut rTraits : List ResolvedTraitRef := []
                    for tr in trArgs do
                      rTraits := rTraits ++ [← resolveTraitRef? T bundle env tr k₂]
                    resolveMetaKind? T bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner k₂).toOption := by
              intro inner hok
              simp only [Bool.and_eq_true] at hok
              rcases hok with ⟨⟨⟨htA, hcA⟩, htrA⟩, hinner⟩
              have hbody :
                  (do
                    let mut rTys : List ResolvedTy := []
                    for t in tArgs do
                      match MiniRust.Poly.resolvePoly? T bundle env t true k₁ with
                      | .ok r => rTys := rTys ++ [r]
                      | .error _ =>
                        let mk ← resolveMetaKind? T bundle env t k₁
                        let pi := cutoffStubPointeeInfo mk true
                        rTys := rTys ++ [({ ty := MiniRust.Poly.unitTy, pointee := pi, isPointeeOnly := true } : ResolvedTy)]
                    let mut mConsts : List Int := []
                    for c in cArgs do
                      mConsts := mConsts ++ [← resolveConstInt? T bundle env c k₁]
                    let mut rTraits : List ResolvedTraitRef := []
                    for tr in trArgs do
                      rTraits := rTraits ++ [← resolveTraitRef? T bundle env tr k₁]
                    resolveMetaKind? T bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner k₁).toOption =
                  (do
                    let mut rTys : List ResolvedTy := []
                    for t in tArgs do
                      match MiniRust.Poly.resolvePoly? T bundle env t true k₂ with
                      | .ok r => rTys := rTys ++ [r]
                      | .error _ =>
                        let mk ← resolveMetaKind? T bundle env t k₂
                        let pi := cutoffStubPointeeInfo mk true
                        rTys := rTys ++ [({ ty := MiniRust.Poly.unitTy, pointee := pi, isPointeeOnly := true } : ResolvedTy)]
                    let mut mConsts : List Int := []
                    for c in cArgs do
                      mConsts := mConsts ++ [← resolveConstInt? T bundle env c k₂]
                    let mut rTraits : List ResolvedTraitRef := []
                    for tr in trArgs do
                      rTraits := rTraits ++ [← resolveTraitRef? T bundle env tr k₂]
                    resolveMetaKind? T bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner k₂).toOption := by
                have hrt_eq :
                    (forIn tArgs ([] : List ResolvedTy) fun t acc =>
                      match MiniRust.Poly.resolvePoly? T bundle env t true k₁ with
                      | .ok r => (pure (ForInStep.yield (acc ++ [r])) : Except String (ForInStep (List ResolvedTy)))
                      | .error _ => do
                        let mk ← resolveMetaKind? T bundle env t k₁
                        let pi := cutoffStubPointeeInfo mk true
                        pure (ForInStep.yield (acc ++ [({ ty := MiniRust.Poly.unitTy, pointee := pi, isPointeeOnly := true } : ResolvedTy)]))).toOption =
                    (forIn tArgs ([] : List ResolvedTy) fun t acc =>
                      match MiniRust.Poly.resolvePoly? T bundle env t true k₂ with
                      | .ok r => (pure (ForInStep.yield (acc ++ [r])) : Except String (ForInStep (List ResolvedTy)))
                      | .error _ => do
                        let mk ← resolveMetaKind? T bundle env t k₂
                        let pi := cutoffStubPointeeInfo mk true
                        pure (ForInStep.yield (acc ++ [({ ty := MiniRust.Poly.unitTy, pointee := pi, isPointeeOnly := true } : ResolvedTy)]))).toOption := by
                  refine cbs_forIn_toOption_eq tArgs [] _ _ fun t ht acc => ?_
                  have htd := (List.all_eq_true.mp htA) t ht
                  simp only [Bool.and_eq_true] at htd
                  have ho := ihTy t htd.1 k₁ k₂ (by omega) (by omega) env true
                  have hm := ihMk t htd.2 k₁ k₂ (by omega) (by omega) env
                  cases h1 : MiniRust.Poly.resolvePoly? T bundle env t true k₁ <;>
                  cases h2 : MiniRust.Poly.resolvePoly? T bundle env t true k₂
                  · exact cbs_bind_toOption_eq hm (fun _ _ _ => rfl)
                  · simp [h1, h2, Except.toOption] at ho
                  · simp [h1, h2, Except.toOption] at ho
                  · simp only [h1, h2, Except.toOption, Option.some.injEq] at ho
                    subst ho; rfl
                refine cbs_bind_toOption_eq hrt_eq fun rTys _ _ => ?_
                have hforConsts :
                    (forIn cArgs ([] : List Int) fun c acc => do
                      let mc ← resolveConstInt? T bundle env c k₁
                      pure (ForInStep.yield (acc ++ [mc]))) =
                    (forIn cArgs ([] : List Int) fun c acc => do
                      let mc ← resolveConstInt? T bundle env c k₂
                      pure (ForInStep.yield (acc ++ [mc]))) := by
                  refine cbs_forIn_eq cArgs [] _ _ fun c hc acc => ?_
                  rw [resolveConstInt?_fuel_stable_of_check T bundle ((List.all_eq_true.mp hcA) c hc) env k₁ k₂ (by omega) (by omega)]
                refine cbs_bind_toOption_eq (congrArg Except.toOption hforConsts) fun mConsts _ _ => ?_
                have hforTrs :
                    (forIn trArgs ([] : List ResolvedTraitRef) fun tr acc => do
                      let rtr ← resolveTraitRef? T bundle env tr k₁
                      pure (ForInStep.yield (acc ++ [rtr]))).toOption =
                    (forIn trArgs ([] : List ResolvedTraitRef) fun tr acc => do
                      let rtr ← resolveTraitRef? T bundle env tr k₂
                      pure (ForInStep.yield (acc ++ [rtr]))).toOption := by
                  refine cbs_forIn_toOption_eq trArgs [] _ _ fun tr htr acc => ?_
                  exact cbs_bind_toOption_eq ((ihTr tr ((List.all_eq_true.mp htrA) tr htr) k₁ k₂ (by omega) (by omega)).1 env)
                    (fun _ _ _ => rfl)
                refine cbs_bind_toOption_eq hforTrs fun rTraits _ _ => ?_
                exact ihMk inner hinner k₁ k₂ (by omega) (by omega) _
              cases getPolyTy? bundle inner with
              | error _ => rfl
              | ok idef =>
                dsimp only [bind, Except.bind]
                cases idef with
                | TypeVar depth vid =>
                  cases depth with
                  | zero =>
                    cases hg : tArgs[vid]? with
                    | none => simp [hg]
                    | some argId =>
                      simp only [hg]
                      have hmem := List.mem_of_getElem? hg
                      have htd := (List.all_eq_true.mp htA) argId hmem
                      simp only [Bool.and_eq_true] at htd
                      exact ihMk argId htd.2 k₁ k₂ (by omega) (by omega) env
                  | succ _ => exact hbody
                | Slice _ | Str | DynTrait _ _ _ _ _ _ _ _ => rfl
                | _ => exact hbody
            cases hpm : adt.ptrMetadata with
            | some pm =>
              rw [hpm] at hc
              cases pm with
              | None | Length | VTable _ => rfl
              | InheritFrom inner => exact hunder inner hc
            | none =>
              rw [hpm] at hc; dsimp only at hc ⊢
              cases hk : adt.kind with
              | Union _ | Enum _ => rfl
              | Alias inner => rw [hk] at hc; dsimp only at hc ⊢; exact hunder inner hc
              | Struct fields =>
                rw [hk] at hc; dsimp only at hc ⊢
                cases hl : fields.getLast? with
                | none => rfl
                | some last => rw [hl] at hc; dsimp only at hc; exact hunder last hc
              | Opaque =>
                rw [hk] at hc; dsimp only at hc ⊢
                cases huc : (adt.isUnsafeCell || adt.isUnsafePinned)
                · rfl
                · rw [huc] at hc
                  cases ht0 : tArgs.head? with
                  | none => rfl
                  | some inner => rw [ht0] at hc; exact ihMk inner hc k₁ k₂ (by omega) (by omega) env
    · -- 3. `evalNominalTyKeyWithEnv?`
      intro id hc f₁ f₂ hf₁ hf₂ kenv monoEnv?
      obtain ⟨k₁, rfl⟩ : ∃ k₁, f₁ = k₁ + 1 := ⟨f₁ - 1, by omega⟩
      obtain ⟨k₂, rfl⟩ : ∃ k₂, f₂ = k₂ + 1 := ⟨f₂ - 1, by omega⟩
      unfold checkNominalKeyFuelDepth at hc
      unfold evalNominalTyKeyWithEnv?
      cases hget : bundle.polyTypes[id]? with
      | none =>
        obtain ⟨msg, hmsg⟩ := cbs_getPolyTy?_of_none hget
        simp [hmsg, bind, Except.bind, Except.toOption]
      | some pdef =>
        rw [hget] at hc
        rw [cbs_getPolyTy?_of_some hget]
        dsimp only [bind, Except.bind] at hc ⊢
        cases pdef with
        | Int _ _ | Bool | Char | RawByte | Str | Never | VTablePtr _ | TypeVar _ _ | Unsupported _ =>
          rfl
        | PtrMetadata _ | TraitType _ _ _ _ _ | DynTrait _ _ _ _ _ _ _ _ => cases hc
        | FnDef callee? =>
          cases callee? with
          | none => rfl
          | some callee =>
            cases callee with
            | Trait _ _ _ _ _ _ | TraitConstInit _ _ | StaticInitAddr _ => cases hc
            | Fun fref =>
              dsimp only at hc
              simp only [Bool.and_eq_true] at hc
              obtain ⟨j₁, rfl⟩ : ∃ j₁, k₁ = j₁ + 1 := ⟨k₁ - 1, by omega⟩
              obtain ⟨j₂, rfl⟩ : ∃ j₂, k₂ = j₂ + 1 := ⟨k₂ - 1, by omega⟩
              obtain ⟨u₁, rfl⟩ : ∃ u₁, j₁ = u₁ + 1 := ⟨j₁ - 1, by omega⟩
              obtain ⟨u₂, rfl⟩ : ∃ u₂, j₂ = u₂ + 1 := ⟨j₂ - 1, by omega⟩
              have htks :
                  (fref.typeArgs.mapM (evalNominalTyKeyWithEnv? T bundle kenv monoEnv? · (u₁ + 1))).toOption =
                  (fref.typeArgs.mapM (evalNominalTyKeyWithEnv? T bundle kenv monoEnv? · (u₂ + 1))).toOption :=
                cbs_mapM_toOption_eq fref.typeArgs _ _ fun t ht =>
                  ihNk t ((List.all_eq_true.mp hc.1) t ht) (u₁ + 1) (u₂ + 1) (by omega) (by omega) kenv monoEnv?
              refine cbs_bind_toOption_eq ?_ (fun _ _ _ => rfl)
              refine cbs_bind_toOption_eq htks fun tks _ _ => ?_
              refine cbs_bind_toOption_eq (congrArg Except.toOption ?_) (fun _ _ _ => rfl)
              refine cbs_mapM_eq fref.constArgs _ _ fun c hcm => ?_
              have hcs_c := (List.all_eq_true.mp hc.2) c hcm
              cases c <;> simp [checkKeyConstSimple] at hcs_c <;> rfl
        | FnPtr abi inputs output? boundRegions =>
          simp only [Bool.and_eq_true] at hc
          have hins :
              (inputs.mapM (evalNominalTyKeyWithEnv? T bundle kenv monoEnv? · k₁)).toOption =
              (inputs.mapM (evalNominalTyKeyWithEnv? T bundle kenv monoEnv? · k₂)).toOption :=
            cbs_mapM_toOption_eq inputs _ _ fun t ht =>
              ihNk t ((List.all_eq_true.mp hc.1) t ht) k₁ k₂ (by omega) (by omega) kenv monoEnv?
          refine cbs_bind_toOption_eq hins fun inKeys _ _ => ?_
          cases output? with
          | none => rfl
          | some o =>
            dsimp only at hc ⊢
            exact cbs_bind_toOption_eq
              (cbs_bind_toOption_eq (ihNk o hc.2 k₁ k₂ (by omega) (by omega) kenv monoEnv?) (fun _ _ _ => rfl))
              (fun _ _ _ => rfl)
        | Ref _ pt | RawPtr _ pt | Slice pt | DynMetadata pt =>
          exact cbs_bind_toOption_eq (ihNk pt hc k₁ k₂ (by omega) (by omega) kenv monoEnv?) (fun _ _ _ => rfl)
        | Box pt alloc? =>
          simp only [Bool.and_eq_true] at hc
          refine cbs_bind_toOption_eq (ihNk pt hc.1 k₁ k₂ (by omega) (by omega) kenv monoEnv?) fun pKey _ _ => ?_
          cases alloc? with
          | none => rfl
          | some aid =>
            dsimp only at hc ⊢
            exact cbs_bind_toOption_eq (ihNk aid hc.2 k₁ k₂ (by omega) (by omega) kenv monoEnv?) (fun _ _ _ => rfl)
        | Array elem cnt =>
          simp only [Bool.and_eq_true] at hc
          obtain ⟨j₁, rfl⟩ : ∃ j₁, k₁ = j₁ + 1 := ⟨k₁ - 1, by omega⟩
          obtain ⟨j₂, rfl⟩ : ∃ j₂, k₂ = j₂ + 1 := ⟨k₂ - 1, by omega⟩
          refine cbs_bind_toOption_eq (congrArg Except.toOption ?_) fun n _ _ => ?_
          · have h1 := hc.1
            cases cnt <;> simp [checkKeyConstSimple] at h1 <;> rfl
          · exact cbs_bind_toOption_eq (ihNk elem hc.2 (j₁ + 1) (j₂ + 1) (by omega) (by omega) kenv monoEnv?) (fun _ _ _ => rfl)
        | Pattern base patOpt =>
          dsimp only at hc ⊢
          simp only [Bool.and_eq_true] at hc
          rcases hc with ⟨hc1, hc2⟩
          cases patOpt with
          | none =>
            dsimp only
            exact cbs_bind_toOption_eq (ihNk base hc1 k₁ k₂ (by omega) (by omega) kenv monoEnv?) (fun _ _ _ => rfl)
          | some pat =>
            cases pat with
            | PatternedInt _ =>
              dsimp only
              exact cbs_bind_toOption_eq (ihNk base hc1 k₁ k₂ (by omega) (by omega) kenv monoEnv?) (fun _ _ _ => rfl)
            | PatternedPtrNonNull =>
              dsimp only at hc2 ⊢
              cases hbase : bundle.polyTypes[base]? with
              | none =>
                dsimp only
                exact cbs_bind_toOption_eq (ihNk base hc1 k₁ k₂ (by omega) (by omega) kenv monoEnv?) (fun _ _ _ => rfl)
              | some bdef =>
                rw [hbase] at hc2
                cases bdef with
                | RawPtr _ pt =>
                  dsimp only at hc2 ⊢
                  exact cbs_bind_toOption_eq (ihNk pt hc2 k₁ k₂ (by omega) (by omega) kenv monoEnv?) (fun _ _ _ => rfl)
                | _ =>
                  dsimp only
                  exact cbs_bind_toOption_eq (ihNk base hc1 k₁ k₂ (by omega) (by omega) kenv monoEnv?) (fun _ _ _ => rfl)
        | Adt declId tArgs cArgs trArgs =>
          dsimp only at hc ⊢
          simp only [Bool.and_eq_true] at hc
          rcases hc with ⟨⟨hnoAlias, htA⟩, hcA⟩
          cases hadt : findAdt? bundle declId with
          | error _ => rfl
          | ok adt =>
            rw [hadt] at hnoAlias
            dsimp only at hnoAlias ⊢
            obtain ⟨j₁, rfl⟩ : ∃ j₁, k₁ = j₁ + 1 := ⟨k₁ - 1, by omega⟩
            obtain ⟨j₂, rfl⟩ : ∃ j₂, k₂ = j₂ + 1 := ⟨k₂ - 1, by omega⟩
            have htKeys :
                (tArgs.mapM (evalNominalTyKeyWithEnv? T bundle kenv monoEnv? · (j₁ + 1))).toOption =
                (tArgs.mapM (evalNominalTyKeyWithEnv? T bundle kenv monoEnv? · (j₂ + 1))).toOption :=
              cbs_mapM_toOption_eq tArgs _ _ fun t ht =>
                ihNk t ((List.all_eq_true.mp htA) t ht) (j₁ + 1) (j₂ + 1) (by omega) (by omega) kenv monoEnv?
            refine cbs_bind_toOption_eq htKeys fun tKeys _ _ => ?_
            refine cbs_bind_toOption_eq (congrArg Except.toOption ?_) fun cs _ _ => ?_
            · refine cbs_mapM_eq cArgs _ _ fun c hcm => ?_
              have hcs_c := (List.all_eq_true.mp hcA) c hcm
              cases c <;> simp [checkKeyConstSimple] at hcs_c <;> rfl
            · cases hk : adt.kind with
              | Struct _ | Union _ | Enum _ | Opaque => rfl
              | Alias _ => rw [hk] at hnoAlias; simp at hnoAlias
    · -- 4. `resolveTraitRef?` & `evalTraitArgKey?`
      intro trId hc f₁ f₂ hf₁ hf₂
      obtain ⟨k₁, rfl⟩ : ∃ k₁, f₁ = k₁ + 1 := ⟨f₁ - 1, by omega⟩
      obtain ⟨k₂, rfl⟩ : ∃ k₂, f₂ = k₂ + 1 := ⟨f₂ - 1, by omega⟩
      obtain ⟨j₁, rfl⟩ : ∃ j₁, k₁ = j₁ + 1 := ⟨k₁ - 1, by omega⟩
      obtain ⟨j₂, rfl⟩ : ∃ j₂, k₂ = j₂ + 1 := ⟨k₂ - 1, by omega⟩
      unfold checkTraitRefFuelDepth at hc
      refine ⟨fun env => ?_, fun env => ?_⟩
      · unfold resolveTraitRef?
        cases hget : bundle.traitRefs[trId]? with
        | none =>
          obtain ⟨msg, hmsg⟩ := cbs_getTraitRefDef?_of_none hget
          simp [hmsg, bind, Except.bind, Except.toOption]
        | some trDef =>
          rw [hget] at hc
          rw [cbs_getTraitRefDef?_of_some hget]
          dsimp only [bind, Except.bind] at hc ⊢
          cases trDef with
          | Clause _ _ _ | SelfId _ | Unsupported _ => rfl
          | ParentClause _ _ _ _ _ | ItemClause _ _ _ _ _ _ _ _ _ | Dyn _ _ _ => cases hc
          | BuiltinOrAuto tid isNoop _ assocTypes pointeeSelfTy? isCopyClone =>
            cases isNoop with
            | true => rfl
            | false =>
              simp only [Bool.false_or, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hc
              rcases hc with ⟨rfl, rfl⟩
              rfl
          | TraitImpl implId _ tArgs cArgs trArgs =>
            simp only [Bool.and_eq_true] at hc
            rcases hc with ⟨⟨htA, hcA⟩, htrA⟩
            dsimp only
            cases hfi : findTraitImpl? bundle implId with
            | error _ => rfl
            | ok timpl =>
              dsimp only
              cases hneg : timpl.isNegative with
              | true => rfl
              | false =>
                have hforT :
                    (forIn tArgs ([] : List ResolvedTy) fun t acc => do
                      let rt ← MiniRust.Poly.resolvePoly? T bundle env t true (j₁ + 1)
                      pure (ForInStep.yield (acc ++ [rt]))).toOption =
                    (forIn tArgs ([] : List ResolvedTy) fun t acc => do
                      let rt ← MiniRust.Poly.resolvePoly? T bundle env t true (j₂ + 1)
                      pure (ForInStep.yield (acc ++ [rt]))).toOption := by
                  refine cbs_forIn_toOption_eq tArgs [] _ _ fun t ht acc => ?_
                  have htd := (List.all_eq_true.mp htA) t ht
                  simp only [Bool.and_eq_true] at htd
                  exact cbs_bind_toOption_eq (ihTy t htd.1 (j₁ + 1) (j₂ + 1) (by omega) (by omega) env true) (fun _ _ _ => rfl)
                refine cbs_bind_toOption_eq hforT fun rTys _ _ => ?_
                have hforC :
                    (forIn cArgs ([] : List Int) fun c acc => do
                      let mc ← resolveConstInt? T bundle env c (j₁ + 1)
                      pure (ForInStep.yield (acc ++ [mc]))) =
                    (forIn cArgs ([] : List Int) fun c acc => do
                      let mc ← resolveConstInt? T bundle env c (j₂ + 1)
                      pure (ForInStep.yield (acc ++ [mc]))) := by
                  refine cbs_forIn_eq cArgs [] _ _ fun c hc acc => ?_
                  have hcd := (List.all_eq_true.mp hcA) c hc
                  simp only [Bool.and_eq_true] at hcd
                  rw [resolveConstInt?_fuel_stable_of_check T bundle hcd.1 env (j₁ + 1) (j₂ + 1) (by omega) (by omega)]
                refine cbs_bind_toOption_eq (congrArg Except.toOption hforC) fun mConsts _ _ => ?_
                have hforTr :
                    (forIn trArgs ([] : List ResolvedTraitRef) fun tr acc => do
                      let rtr ← resolveTraitRef? T bundle env tr (j₁ + 1)
                      pure (ForInStep.yield (acc ++ [rtr]))).toOption =
                    (forIn trArgs ([] : List ResolvedTraitRef) fun tr acc => do
                      let rtr ← resolveTraitRef? T bundle env tr (j₂ + 1)
                      pure (ForInStep.yield (acc ++ [rtr]))).toOption := by
                  refine cbs_forIn_toOption_eq trArgs [] _ _ fun tr htr acc => ?_
                  exact cbs_bind_toOption_eq ((ihTr tr ((List.all_eq_true.mp htrA) tr htr) (j₁ + 1) (j₂ + 1) (by omega) (by omega)).1 env)
                    (fun _ _ _ => rfl)
                exact cbs_bind_toOption_eq hforTr (fun _ _ _ => rfl)
      · unfold evalTraitArgKey?
        cases hget : bundle.traitRefs[trId]? with
        | none =>
          obtain ⟨msg, hmsg⟩ := cbs_getTraitRefDef?_of_none hget
          change (Except.map (Option.map Prod.fst)
              (getTraitRefDef? bundle trId >>= _) : Except String (Option TraitArgKey)).toOption =
            (Except.map (Option.map Prod.fst)
              (getTraitRefDef? bundle trId >>= _) : Except String (Option TraitArgKey)).toOption
          simp [hmsg, bind, Except.bind, Except.map, Except.toOption]
        | some trDef =>
          rw [hget] at hc
          change (Except.map (Option.map Prod.fst)
              (getTraitRefDef? bundle trId >>= _) : Except String (Option TraitArgKey)).toOption =
            (Except.map (Option.map Prod.fst)
              (getTraitRefDef? bundle trId >>= _) : Except String (Option TraitArgKey)).toOption
          rw [cbs_getTraitRefDef?_of_some hget]
          dsimp only [bind, Except.bind] at hc ⊢
          cases trDef with
          | Clause _ _ _ | SelfId _ | Unsupported _ => rfl
          | ParentClause _ _ _ _ _ | ItemClause _ _ _ _ _ _ _ _ _ | Dyn _ _ _ => cases hc
          | BuiltinOrAuto tid isNoop _ assocTypes pointeeSelfTy? isCopyClone =>
            cases isNoop with
            | true => rfl
            | false =>
              simp only [Bool.false_or, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hc
              rcases hc with ⟨rfl, rfl⟩
              rfl
          | TraitImpl implId traitId tArgs cArgs trArgs =>
            simp only [Bool.and_eq_true] at hc
            rcases hc with ⟨⟨htA, hcA⟩, htrA⟩
            have hexMap : ∀ {α β : Type} (g : α → β) (m₁ m₂ : Except String α),
                m₁.toOption = m₂.toOption → (Except.map g m₁).toOption = (Except.map g m₂).toOption := by
              intro _ _ g m₁ m₂ hm
              cases m₁ <;> cases m₂ <;> simp [Except.toOption, Except.map] at hm ⊢
              rw [hm]
            apply hexMap
            dsimp only
            cases hfi : findTraitImpl? bundle implId with
            | error _ => rfl
            | ok timpl =>
              dsimp only
              cases hneg : timpl.isNegative with
              | true => rfl
              | false =>
                cases hign : bundle.isIgnoredClauseTrait traitId with
                | true => rfl
                | false =>
                  obtain ⟨u₁, rfl⟩ : ∃ u₁, j₁ = u₁ + 1 := ⟨j₁ - 1, by omega⟩
                  obtain ⟨u₂, rfl⟩ : ∃ u₂, j₂ = u₂ + 1 := ⟨j₂ - 1, by omega⟩
                  refine cbs_bind_toOption_eq
                    (cbs_mapM_toOption_eq tArgs _ _ fun t ht => by
                      have htd := (List.all_eq_true.mp htA) t ht
                      simp only [Bool.and_eq_true] at htd
                      exact ihNk t htd.2 (u₁ + 1) (u₂ + 1) (by omega) (by omega) _ _)
                    fun tyKeys _ _ => ?_
                  refine cbs_bind_toOption_eq (congrArg Except.toOption ?_) fun consts _ _ => ?_
                  · refine cbs_mapM_eq cArgs _ _ fun c hcm => ?_
                    have hcd := (List.all_eq_true.mp hcA) c hcm
                    simp only [Bool.and_eq_true] at hcd
                    have h2 := hcd.2
                    cases c <;> simp [checkKeyConstSimple] at h2 <;> rfl
                  · exact cbs_bind_toOption_eq
                      (cbs_mapM_toOption_eq trArgs _ _ fun tr htr =>
                        (ihTr tr ((List.all_eq_true.mp htrA) tr htr) (u₁ + 1) (u₂ + 1) (by omega) (by omega)).2 env)
                      (fun _ _ _ => rfl)

/-- Soundness of `checkBundleFuelStable`: a `true` result discharges 5-arg `resolvePoly?` fuel
    stability (`60 ≤ fuel`) for every `Target T` via pure kernel computation. -/
theorem bundleFuelStable_raw_of_check {T : Type} [Target T] {bundle : PolyBundle}
    (h : checkBundleFuelStable bundle = true) :
    ∀ (env : MonoEnv) (id : PolyTyId) (allowPo : Bool) (fuel : Nat) (r : ResolvedTy),
      60 ≤ fuel →
      MiniRust.Poly.resolvePoly? T bundle env id allowPo fuel = .ok r →
      MiniRust.Poly.resolvePoly? T bundle env id allowPo (fuel + 1) = .ok r := by
  intro env id allowPo fuel r hfuel hok
  by_cases hid : id < bundle.polyTypes.size
  · have hmem : id ∈ List.range bundle.polyTypes.size := List.mem_range.mpr hid
    have hc : checkPolyTyFuelDepth bundle 18 id = true :=
      (List.all_eq_true.mp h) id hmem
    have hopt :=
      (checkFuelDepth_all_sound (T := T) bundle 18).1 id hc
        fuel (fuel + 1) (by omega) (by omega) env allowPo
    exact cbs_toOption_ok_eq hopt hok
  · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have hnone : bundle.polyTypes[id]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hid)
    obtain ⟨msg, hmsg⟩ := cbs_getPolyTy?_of_none hnone
    unfold MiniRust.Poly.resolvePoly? at hok
    simp [hmsg, bind, Except.bind] at hok

end BundleFuelStableChecker

/-! ## Section 2: Computable `PinCrateBundleCompat` & 4-Field `BundleOracleDeterministic` -/

section CrateBundleAndOracleDeterminism

private def pinAll2Bool {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: xs, b :: ys => p a b && pinAll2Bool p xs ys
  | _, _ => false

private theorem pinAll2Bool_spec {α β : Type} (p : α → β → Bool) :
    ∀ (xs : List α) (ys : List β),
      pinAll2Bool p xs ys = true →
      xs.length = ys.length ∧
      ∀ (k : Nat) (x : α) (y : β), xs[k]? = some x → ys[k]? = some y → p x y = true
  | [], [], _ => ⟨rfl, fun _ _ _ hx _ => by cases hx⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    dsimp only [pinAll2Bool] at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hlen, hfn⟩ := pinAll2Bool_spec p xs ys h.2
    refine ⟨congrArg (· + 1) hlen, fun k x' y' hx hy => ?_⟩
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst hx hy; exact h.1
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hx hy
      exact hfn k' x' y' hx hy

/-- Computable per-`TypeDecl` structural alignment check between `krate` and `bundle`
    (permitting pruned ADTs with `findAdt? = .error _`). -/
def checkPinTypeDeclCompat (krate : MiniRust.LLBC.Crate) (opaqueAdts : List TypeDeclId)
    (ptrSize : Nat) (bundle : PolyBundle) (td : MiniRust.LLBC.TypeDecl) : Bool :=
  let isBoxDecl := td.isBox && td.generics.numTypes > 0
  let isNnDecl := Bool.or (isNonNullTypeDecl td) (isDynMetadataTypeDecl td) && td.generics.numTypes > 0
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
          (if Bool.or td.isUnsafeCell td.isUnsafePinned then true
           else pinAll2Bool (fun f fid => checkTyLowers krate ptrSize bundle f.ty fid) fs fieldIds)
        | _ => false
    | .Enum vs =>
      match findAdt? bundle td.id with
      | .error _ => true
      | .ok adt =>
        !adt.isBox && !adt.isUnsafeCell && !adt.isUnsafePinned &&
        match adt.kind with
        | .Enum pvs =>
          pvs.length == vs.length &&
          pinAll2Bool (fun vd pv =>
            pv.2.1 == vd.discriminant.value &&
            pv.2.2.length == vd.fields.length &&
            pinAll2Bool (fun f fid => checkTyLowers krate ptrSize bundle f.ty fid) vd.fields pv.2.2)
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
def checkPinCrateBundleCompat (krate : MiniRust.LLBC.Crate) (opaqueAdts : List TypeDeclId)
    (ptrSize : Nat) (bundle : PolyBundle) : Bool :=
  (List.range krate.typeDecls.size).all fun i =>
    match krate.typeDecls[i]? with
    | some (some td) => td.id == i && checkPinTypeDeclCompat krate opaqueAdts ptrSize bundle td
    | _ => true

/-- Prop-level crate-bundle structural compatibility certificate produced by
    `pinCrateBundleCompat_of_check`. -/
structure PinCrateBundleCompat (krate : MiniRust.LLBC.Crate) (opaqueAdts : List TypeDeclId)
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
      (Bool.or (isNonNullTypeDecl td) (isDynMetadataTypeDecl td) && decide (0 < td.generics.numTypes)) = false →
      td.kind = .Struct fs →
      findAdt? bundle td.id = .ok adt →
      adt.isBox = false ∧ adt.isUnsafeCell = td.isUnsafeCell ∧
      adt.isUnsafePinned = td.isUnsafePinned ∧
      ∃ fieldIds : List PolyTyId,
        adt.kind = .Struct fieldIds ∧ fieldIds.length = fs.length ∧
        (Bool.or td.isUnsafeCell td.isUnsafePinned = false →
          ∀ (k : Nat) (f : MiniRust.LLBC.FieldDecl) (fid : PolyTyId),
            fs[k]? = some f → fieldIds[k]? = some fid →
            TyLowers krate ptrSize bundle f.ty fid)
  enum_compat :
    ∀ (td : MiniRust.LLBC.TypeDecl) (vs : List MiniRust.LLBC.VariantDecl) (adt : PolyAdtDecl),
      _root_.MiniRust.LLBC.getTypeDecl? krate td.id = some td →
      (td.isBox && decide (0 < td.generics.numTypes)) = false →
      (Bool.or (isNonNullTypeDecl td) (isDynMetadataTypeDecl td) && decide (0 < td.generics.numTypes)) = false →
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
      (Bool.or (isNonNullTypeDecl td) (isDynMetadataTypeDecl td) && decide (0 < td.generics.numTypes)) = false →
      opaqueAdts.contains td.id = false →
      td.kind = .Alias inner →
      findAdt? bundle td.id = .ok adt →
      adt.isBox = false ∧
      ∃ innerId : PolyTyId, adt.kind = .Alias innerId ∧ TyLowers krate ptrSize bundle inner innerId

private theorem cbs_getTypeDecl?_some_lt {krate : MiniRust.LLBC.Crate} {id : TypeDeclId}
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

theorem pinCrateBundleCompat_of_check {krate : MiniRust.LLBC.Crate} {opaqueAdts : List TypeDeclId}
    {ptrSize : Nat} {bundle : PolyBundle}
    (h : checkPinCrateBundleCompat krate opaqueAdts ptrSize bundle = true) :
    PinCrateBundleCompat krate opaqueAdts ptrSize bundle := by
  have hall : ∀ i, i < krate.typeDecls.size →
      match krate.typeDecls[i]? with
      | some (some td) => td.id = i ∧ checkPinTypeDeclCompat krate opaqueAdts ptrSize bundle td = true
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
      checkPinTypeDeclCompat krate opaqueAdts ptrSize bundle td = true := by
    intro td hget
    obtain ⟨hlt, hk⟩ := cbs_getTypeDecl?_some_lt hget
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
    dsimp only [checkPinTypeDeclCompat] at hc
    simp only [hisBox, ↓reduceIte, hadt] at hc
    exact hc
  · intro td fs adt hget hnb hnnn hkind hadt
    have hc := htd hget
    dsimp only [checkPinTypeDeclCompat] at hc
    simp only [hnb, Bool.false_eq_true, ↓reduceIte, hnnn, hkind, hadt] at hc
    cases hkind_adt : adt.kind <;> simp only [hkind_adt, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hc <;> try exact False.elim (Bool.false_ne_true hc.2)
    · rename_i fieldIds
      refine ⟨hc.1.1.1, hc.1.1.2, hc.1.2, fieldIds, rfl, hc.2.1, fun hno k f fid hf hfid => ?_⟩
      simp only [hno, Bool.false_eq_true, ↓reduceIte] at hc
      exact (pinAll2Bool_spec _ fs fieldIds hc.2.2).2 k f fid hf hfid
  · intro td vs adt hget hnb hnnn hkind hadt
    have hc := htd hget
    dsimp only [checkPinTypeDeclCompat] at hc
    simp only [hnb, Bool.false_eq_true, ↓reduceIte, hnnn, hkind, hadt] at hc
    cases hkind_adt : adt.kind <;> simp only [hkind_adt, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hc <;> try exact False.elim (Bool.false_ne_true hc.2)
    · rename_i pvs
      refine ⟨hc.1.1.1, hc.1.1.2, hc.1.2, pvs, rfl, hc.2.1, fun k vd pv hvd hpv => ?_⟩
      have hrow := (pinAll2Bool_spec _ vs pvs hc.2.2).2 k vd pv hvd hpv
      simp only [Bool.and_eq_true, beq_iff_eq] at hrow
      exact ⟨hrow.1.1, hrow.1.2, fun j f fid hf hfid =>
        (pinAll2Bool_spec _ vd.fields pv.2.2 hrow.2).2 j f fid hf hfid⟩
  · intro td inner adt hget hnb hnnn hopq hkind hadt
    have hc := htd hget
    dsimp only [checkPinTypeDeclCompat] at hc
    simp only [hnb, Bool.false_eq_true, ↓reduceIte, hnnn, hkind, hopq, hadt] at hc
    cases hkind_adt : adt.kind <;> simp only [hkind_adt, Bool.and_eq_true, Bool.not_eq_true'] at hc <;>
      try exact False.elim (Bool.false_ne_true hc.2)
    · rename_i innerId
      exact ⟨hc.1, innerId, rfl, hc.2⟩

/-- Recognizes builtin tuple `PolyAdtDecl`s matching `SymTyAppCompat.structTuple`. -/
def isBuiltinTupleDecl (declId : Nat) (adt : PolyAdtDecl) : Bool :=
  Bool.or (Bool.or (adt.name.startsWith "Tuple") (adt.name == "()")) (declId == 0)

/-- Extracts the field `MiniRust.Ty` signature of a resolved struct/tuple `MiniRust.Ty`. -/
def monoTyFieldTysStruct? : _root_.MiniRust.Ty → Option (List _root_.MiniRust.Ty)
  | .Tuple sfs _ none => some (sfs.map (·.2))
  | _ => none

/-- Extracts per-discriminant variant field `MiniRust.Ty` lists from an `.Enum` `MiniRust.Ty`. -/
def monoTyVariantFieldTys? (bundle : PolyBundle) (declId : Nat) :
    _root_.MiniRust.Ty → Option (List (Int × List _root_.MiniRust.Ty))
  | .Enum vmap _ _ _ _ =>
    match findAdt? bundle declId with
    | .ok adt =>
      match adt.kind with
      | .Enum pvs =>
        some (pvs.map fun (_, d, _) =>
          match vmap.get d with
          | some var =>
            match var.ty with
            | .Tuple sfs _ none => (d, sfs.map (·.2))
            | t => (d, [t])
          | none => (d, []))
      | _ => none
    | .error _ => none
  | _ => none

/-- Extracts the resolved `PointeeInfo` for every direct `.TypeVar 0 vid` field of `adt` via
    `resolveNominalTyKey?` on `e.typeArgKeys[vid]?` (4-field `OracleEntry` in `c1f2ac7`). -/
def directFieldVarPointees (T : Type) [Target T] (bundle : PolyBundle) (e : OracleEntry) :
    List (Option PointeeInfo) :=
  match findAdt? bundle e.declId with
  | .error _ => []
  | .ok adt =>
    let fids : List PolyTyId :=
      match adt.kind with
      | .Struct fs => fs
      | .Enum pvs => pvs.flatMap (·.2.2)
      | _ => []
    fids.filterMap fun fid =>
      match (bundle.polyTypes[fid]? : Option PolyTyDef) with
      | some (PolyTyDef.TypeVar 0 vid) =>
        some ((e.typeArgKeys[vid]?).bind fun nk =>
          (resolveNominalTyKey? T bundle nk 64 true).map (·.pointee))
      | _ => none

/-- Computable 4-field `LayoutOracle` determinism & builtin-tuple well-formedness check (`by decide`). -/
def checkBundleOracleDeterministic (T : Type) [Target T] (bundle : PolyBundle) : Bool :=
  let tupleDeclsOk :=
    (List.range bundle.adts.size).all fun i =>
      match bundle.adts[i]? with
      | none => true
      | some adt =>
        (if isBuiltinTupleDecl adt.id adt then
          match adt.kind with
          | .Struct fields =>
            adt.numTypeVars == fields.length &&
            (fields.zipIdx).all fun (fid, idx) =>
              match bundle.polyTypes[fid]? with
              | some (.TypeVar d v) => d == 0 && v == idx
              | _ => false
          | _ => false
         else true)
  let polyAdtArityOk :=
    (List.range bundle.polyTypes.size).all fun pid =>
      match (bundle.polyTypes[pid]? : Option PolyTyDef) with
      | some (PolyTyDef.Adt declId tArgs _ _) =>
        match findAdt? bundle declId with
        | .ok adt =>
          if isBuiltinTupleDecl declId adt then tArgs.length == adt.numTypeVars else true
        | .error _ => true
      | _ => true
  let entriesOk :=
    bundle.oracle.entries.all fun e₁ =>
      if e₁.pointeeOnly then true
      else
        bundle.oracle.entries.all fun e₂ =>
          if e₂.pointeeOnly then true
          else
            let sameOut := e₁.monoTy == e₂.monoTy && e₁.pointeeInfo == e₂.pointeeInfo
            let sameKey :=
              e₁.declId == e₂.declId && e₁.typeArgKeys == e₂.typeArgKeys &&
              e₁.constArgs == e₂.constArgs &&
              normTraitArgKeys e₁.traitArgKeys == normTraitArgKeys e₂.traitArgKeys
            let bothTupleSameKey :=
              (match findAdt? bundle e₁.declId, findAdt? bundle e₂.declId with
               | .ok a₁, .ok a₂ =>
                 isBuiltinTupleDecl e₁.declId a₁ && isBuiltinTupleDecl e₂.declId a₂
               | _, _ => false) &&
              (monoTyFieldTysStruct? e₁.monoTy).isSome &&
              monoTyFieldTysStruct? e₁.monoTy == monoTyFieldTysStruct? e₂.monoTy &&
              directFieldVarPointees T bundle e₁ == directFieldVarPointees T bundle e₂
            let sameStructSig :=
              e₁.declId == e₂.declId && e₁.constArgs == e₂.constArgs &&
              (monoTyFieldTysStruct? e₁.monoTy).isSome &&
              monoTyFieldTysStruct? e₁.monoTy == monoTyFieldTysStruct? e₂.monoTy &&
              directFieldVarPointees T bundle e₁ == directFieldVarPointees T bundle e₂
            let sameEnumSig :=
              e₁.declId == e₂.declId && e₁.constArgs == e₂.constArgs &&
              (monoTyVariantFieldTys? bundle e₁.declId e₁.monoTy).isSome &&
              monoTyVariantFieldTys? bundle e₁.declId e₁.monoTy ==
                monoTyVariantFieldTys? bundle e₂.declId e₂.monoTy &&
              directFieldVarPointees T bundle e₁ == directFieldVarPointees T bundle e₂
            Bool.or (!sameKey) sameOut &&
            Bool.or (!bothTupleSameKey) sameOut &&
            Bool.or (!sameStructSig) sameOut &&
            Bool.or (!sameEnumSig) sameOut
  tupleDeclsOk && polyAdtArityOk && entriesOk

/-- Prop-level 4-field `LayoutOracle` determinism certificate produced by
    `bundleOracleDeterministic_of_check`. -/
structure BundleOracleDeterministic (T : Type) [Target T] (bundle : PolyBundle) : Prop where
  builtinTuple_fields :
    ∀ (declId : Nat) (adt : PolyAdtDecl) (fields : List PolyTyId),
      findAdt? bundle declId = .ok adt →
      isBuiltinTupleDecl declId adt = true →
      adt.kind = .Struct fields →
      adt.numTypeVars = fields.length ∧
      ∀ (i : Nat) (fid : PolyTyId), fields[i]? = some fid →
        bundle.polyTypes[fid]? = some (.TypeVar 0 i)
  builtinTuple_tArgs_len :
    ∀ (pid declId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst)
      (trArgs : List TraitRefId) (adt : PolyAdtDecl),
      getPolyTy? bundle pid = .ok (.Adt declId tArgs cArgs trArgs) →
      findAdt? bundle declId = .ok adt →
      isBuiltinTupleDecl declId adt = true →
      tArgs.length = adt.numTypeVars
  same_key_eq :
    ∀ {e₁ e₂ : OracleEntry},
      e₁ ∈ bundle.oracle.entries → e₂ ∈ bundle.oracle.entries →
      e₁.pointeeOnly = false → e₂.pointeeOnly = false →
      e₁.declId = e₂.declId → e₁.typeArgKeys = e₂.typeArgKeys →
      e₁.constArgs = e₂.constArgs →
      normTraitArgKeys e₁.traitArgKeys = normTraitArgKeys e₂.traitArgKeys →
      e₁.monoTy = e₂.monoTy ∧ e₁.pointeeInfo = e₂.pointeeInfo
  tuple_key_eq :
    ∀ {e₁ e₂ : OracleEntry} {a₁ a₂ : PolyAdtDecl} {ftys : List _root_.MiniRust.Ty},
      e₁ ∈ bundle.oracle.entries → e₂ ∈ bundle.oracle.entries →
      e₁.pointeeOnly = false → e₂.pointeeOnly = false →
      findAdt? bundle e₁.declId = .ok a₁ → findAdt? bundle e₂.declId = .ok a₂ →
      isBuiltinTupleDecl e₁.declId a₁ = true → isBuiltinTupleDecl e₂.declId a₂ = true →
      monoTyFieldTysStruct? e₁.monoTy = some ftys →
      monoTyFieldTysStruct? e₂.monoTy = some ftys →
      directFieldVarPointees T bundle e₁ = directFieldVarPointees T bundle e₂ →
      e₁.monoTy = e₂.monoTy ∧ e₁.pointeeInfo = e₂.pointeeInfo
  struct_sig_eq :
    ∀ {e₁ e₂ : OracleEntry} {ftys : List _root_.MiniRust.Ty},
      e₁ ∈ bundle.oracle.entries → e₂ ∈ bundle.oracle.entries →
      e₁.pointeeOnly = false → e₂.pointeeOnly = false →
      e₁.declId = e₂.declId → e₁.constArgs = e₂.constArgs →
      monoTyFieldTysStruct? e₁.monoTy = some ftys →
      monoTyFieldTysStruct? e₂.monoTy = some ftys →
      directFieldVarPointees T bundle e₁ = directFieldVarPointees T bundle e₂ →
      e₁.monoTy = e₂.monoTy ∧ e₁.pointeeInfo = e₂.pointeeInfo
  enum_sig_eq :
    ∀ {e₁ e₂ : OracleEntry} {vtys : List (Int × List _root_.MiniRust.Ty)},
      e₁ ∈ bundle.oracle.entries → e₂ ∈ bundle.oracle.entries →
      e₁.pointeeOnly = false → e₂.pointeeOnly = false →
      e₁.declId = e₂.declId → e₁.constArgs = e₂.constArgs →
      monoTyVariantFieldTys? bundle e₁.declId e₁.monoTy = some vtys →
      monoTyVariantFieldTys? bundle e₂.declId e₂.monoTy = some vtys →
      directFieldVarPointees T bundle e₁ = directFieldVarPointees T bundle e₂ →
      e₁.monoTy = e₂.monoTy ∧ e₁.pointeeInfo = e₂.pointeeInfo

/-- Every entry returned by 4-field `LayoutOracle.lookup?` is a member of `oracle.entries`
    matching `(declId, typeArgKeys, constArgs, normTraitArgKeys traitArgKeys)`. -/
theorem layoutOracle_lookup?_mem_and_keys {oracle : LayoutOracle}
    {declId : Nat} {typeArgKeys : List NominalTyKey} {constArgs : List Int}
    {traitArgKeys : List (Option TraitArgKey)} {e : OracleEntry}
    (h : oracle.lookup? declId typeArgKeys constArgs traitArgKeys = some e) :
    e ∈ oracle.entries ∧
    e.declId = declId ∧
    e.typeArgKeys = typeArgKeys ∧
    e.constArgs = constArgs ∧
    normTraitArgKeys e.traitArgKeys = normTraitArgKeys traitArgKeys := by
  unfold LayoutOracle.lookup? at h
  have hmem := List.mem_of_find?_eq_some h
  have hm := List.find?_some h
  unfold OracleEntry.matchesKey at hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  exact ⟨hmem, hm.1.1.1, hm.1.1.2, hm.1.2, hm.2⟩

private theorem cbs_findAdt?_mem {bundle : PolyBundle} {declId : Nat} {adt : PolyAdtDecl}
    (h : findAdt? bundle declId = .ok adt) :
    ∃ i, i < bundle.adts.size ∧ bundle.adts[i]? = some adt ∧ adt.id = declId := by
  unfold findAdt? at h
  cases hf : bundle.adts.find? (fun a => a.id == declId) with
  | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
  | some a =>
    simp only [hf, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hf_list : bundle.adts.toList.find? (fun x => x.id == declId) = some a := by
      simpa [Array.find?_toList] using hf
    have hmem : a ∈ bundle.adts.toList := List.mem_of_find?_eq_some hf_list
    have hid : a.id = declId := by
      simpa [beq_iff_eq] using List.find?_some hf_list
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    refine ⟨i, by simpa using hi, ?_, hid⟩
    rw [Array.getElem?_eq_getElem (by simpa using hi)]
    exact congrArg some hget

theorem bundleOracleDeterministic_of_check {T : Type} [Target T] {bundle : PolyBundle}
    (h : checkBundleOracleDeterministic T bundle = true) :
    BundleOracleDeterministic T bundle := by
  unfold checkBundleOracleDeterministic at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hTup, hArity⟩, hEnt⟩ := h
  have hPair : ∀ {e₁ e₂ : OracleEntry},
      e₁ ∈ bundle.oracle.entries → e₂ ∈ bundle.oracle.entries →
      e₁.pointeeOnly = false → e₂.pointeeOnly = false →
      let sameOut := e₁.monoTy == e₂.monoTy && e₁.pointeeInfo == e₂.pointeeInfo
      let sameKey :=
        e₁.declId == e₂.declId && e₁.typeArgKeys == e₂.typeArgKeys &&
        e₁.constArgs == e₂.constArgs &&
        normTraitArgKeys e₁.traitArgKeys == normTraitArgKeys e₂.traitArgKeys
      let bothTupleSameKey :=
        (match findAdt? bundle e₁.declId, findAdt? bundle e₂.declId with
         | .ok a₁, .ok a₂ =>
           isBuiltinTupleDecl e₁.declId a₁ && isBuiltinTupleDecl e₂.declId a₂
         | _, _ => false) &&
        (monoTyFieldTysStruct? e₁.monoTy).isSome &&
        monoTyFieldTysStruct? e₁.monoTy == monoTyFieldTysStruct? e₂.monoTy &&
        directFieldVarPointees T bundle e₁ == directFieldVarPointees T bundle e₂
      let sameStructSig :=
        e₁.declId == e₂.declId && e₁.constArgs == e₂.constArgs &&
        (monoTyFieldTysStruct? e₁.monoTy).isSome &&
        monoTyFieldTysStruct? e₁.monoTy == monoTyFieldTysStruct? e₂.monoTy &&
        directFieldVarPointees T bundle e₁ == directFieldVarPointees T bundle e₂
      let sameEnumSig :=
        e₁.declId == e₂.declId && e₁.constArgs == e₂.constArgs &&
        (monoTyVariantFieldTys? bundle e₁.declId e₁.monoTy).isSome &&
        monoTyVariantFieldTys? bundle e₁.declId e₁.monoTy ==
          monoTyVariantFieldTys? bundle e₂.declId e₂.monoTy &&
        directFieldVarPointees T bundle e₁ == directFieldVarPointees T bundle e₂
      (Bool.or (!sameKey) sameOut &&
       Bool.or (!bothTupleSameKey) sameOut &&
       Bool.or (!sameStructSig) sameOut &&
       Bool.or (!sameEnumSig) sameOut) = true := by
    intro e₁ e₂ hm₁ hm₂ hp₁ hp₂
    have h₁ := (List.all_eq_true.mp hEnt) e₁ hm₁
    simp only [hp₁, Bool.false_eq_true, ↓reduceIte] at h₁
    have h₂ := (List.all_eq_true.mp h₁) e₂ hm₂
    simp only [hp₂, Bool.false_eq_true, ↓reduceIte] at h₂
    exact h₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro declId adt fields hadt htup hkind
    obtain ⟨idx, hlt, hget, hid⟩ := cbs_findAdt?_mem hadt
    have hi := (List.all_eq_true.mp hTup) idx (List.mem_range.mpr hlt)
    rw [hget] at hi; dsimp only at hi; rw [hid] at hi
    simp only [htup, ↓reduceIte, hkind, Bool.and_eq_true, beq_iff_eq] at hi
    refine ⟨hi.1, fun k fid hfid => ?_⟩
    have hmem_z : (fid, k) ∈ fields.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simpa using hfid
    have hk := (List.all_eq_true.mp hi.2) (fid, k) hmem_z
    dsimp only at hk
    cases hpf : bundle.polyTypes[fid]? with
    | none => rw [hpf] at hk; cases hk
    | some pdef =>
      rw [hpf] at hk
      cases pdef <;> try cases hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      rcases hk with ⟨rfl, rfl⟩
      rfl
  · intro pid declId tArgs cArgs trArgs adt hgp hadt htup
    by_cases hlt : pid < bundle.polyTypes.size
    · have hp : bundle.polyTypes[pid]? = some (.Adt declId tArgs cArgs trArgs) := by
        unfold getPolyTy? at hgp
        simp only [hlt, ↓reduceDIte, Pure.pure, Except.pure, Except.ok.injEq] at hgp
        rw [Array.getElem?_eq_getElem hlt, hgp]
      have hi := (List.all_eq_true.mp hArity) pid (List.mem_range.mpr hlt)
      simp only [hp, hadt, htup, ↓reduceIte, beq_iff_eq] at hi
      exact hi
    · unfold getPolyTy? at hgp
      simp only [hlt, ↓reduceDIte] at hgp
      cases hgp
  · intro e₁ e₂ hm₁ hm₂ hp₁ hp₂ hd ht hc htr
    have hp := hPair hm₁ hm₂ hp₁ hp₂
    dsimp only at hp
    simp only [Bool.and_eq_true] at hp
    have h1 := hp.1.1.1
    have hsk : (e₁.declId == e₂.declId && e₁.typeArgKeys == e₂.typeArgKeys &&
        e₁.constArgs == e₂.constArgs &&
        normTraitArgKeys e₁.traitArgKeys == normTraitArgKeys e₂.traitArgKeys) = true := by
      simp [hd, ht, hc, htr]
    rw [hsk] at h1
    simpa [Bool.or, beq_iff_eq] using h1
  · intro e₁ e₂ a₁ a₂ ftys hm₁ hm₂ hp₁ hp₂ ha₁ ha₂ hbt₁ hbt₂ hs₁ hs₂ hdp
    have hp := hPair hm₁ hm₂ hp₁ hp₂
    dsimp only at hp
    simp only [Bool.and_eq_true] at hp
    have h2 := hp.1.1.2
    have htk : ((match findAdt? bundle e₁.declId, findAdt? bundle e₂.declId with
         | .ok a₁, .ok a₂ => isBuiltinTupleDecl e₁.declId a₁ && isBuiltinTupleDecl e₂.declId a₂
         | _, _ => false) &&
        (monoTyFieldTysStruct? e₁.monoTy).isSome &&
        monoTyFieldTysStruct? e₁.monoTy == monoTyFieldTysStruct? e₂.monoTy &&
        directFieldVarPointees T bundle e₁ == directFieldVarPointees T bundle e₂) = true := by
      rw [hs₁, hs₂]; simp [ha₁, ha₂, hbt₁, hbt₂, hdp]
    rw [htk] at h2
    simpa [Bool.or, beq_iff_eq] using h2
  · intro e₁ e₂ ftys hm₁ hm₂ hp₁ hp₂ hd hc hs₁ hs₂ hdp
    have hp := hPair hm₁ hm₂ hp₁ hp₂
    dsimp only at hp
    simp only [Bool.and_eq_true] at hp
    have h3 := hp.1.2
    have hss : (e₁.declId == e₂.declId && e₁.constArgs == e₂.constArgs &&
        (monoTyFieldTysStruct? e₁.monoTy).isSome &&
        monoTyFieldTysStruct? e₁.monoTy == monoTyFieldTysStruct? e₂.monoTy &&
        directFieldVarPointees T bundle e₁ == directFieldVarPointees T bundle e₂) = true := by
      rw [hs₁, hs₂]; simp [hd, hc, hdp]
    rw [hss] at h3
    simpa [Bool.or, beq_iff_eq] using h3
  · intro e₁ e₂ vtys hm₁ hm₂ hp₁ hp₂ hd hc hs₁ hs₂ hdp
    have hp := hPair hm₁ hm₂ hp₁ hp₂
    dsimp only at hp
    simp only [Bool.and_eq_true] at hp
    have h4 := hp.2
    have hes : (e₁.declId == e₂.declId && e₁.constArgs == e₂.constArgs &&
        (monoTyVariantFieldTys? bundle e₁.declId e₁.monoTy).isSome &&
        monoTyVariantFieldTys? bundle e₁.declId e₁.monoTy ==
          monoTyVariantFieldTys? bundle e₂.declId e₂.monoTy &&
        directFieldVarPointees T bundle e₁ == directFieldVarPointees T bundle e₂) = true := by
      rw [hs₁, hs₂]; simp [hd, hc, hdp]
    rw [hes] at h4
    simpa [Bool.or, beq_iff_eq] using h4

end CrateBundleAndOracleDeterminism

/-! ## Section 3: Fuel Monotonicity of `checkPlaceLowersAux` & `operandLoad_inv_core` -/

section OperandLoweringMonotonicity

private def cbsPackedSubOk (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
    (bundle : PolyBundle) (base : MiniRust.LLBC.Place) (elem : MiniRust.LLBC.ProjectionElem)
    (mp : PolyPlaceExpr) (fuel : Nat) : Bool :=
  match base.kind, elem, mp with
  | .Projection innerBase (.Subslice fromOp _ _), .Index idxOp false,
    .Index innerExpr (.BinOp (.Int .Add) fromVal idxVal) =>
    (placePackedMinAlignAny? krate innerBase).isSome &&
    checkPlaceLowersAux krate ptrSize bundle innerBase innerExpr fuel &&
    checkOperandLowersAux krate ptrSize bundle fromOp fromVal fuel &&
    checkOperandLowersAux krate ptrSize bundle idxOp idxVal fuel
  | _, _, _ => false

private theorem cbs_subslice_base_thin_mono {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {f₁ f₂ : Nat}
    (ihP : ∀ p mp, checkPlaceLowersAux krate ptrSize bundle p mp f₁ = true →
      checkPlaceLowersAux krate ptrSize bundle p mp f₂ = true)
    (ihO : ∀ op expr, checkOperandLowersAux krate ptrSize bundle op expr f₁ = true →
      checkOperandLowersAux krate ptrSize bundle op expr f₂ = true)
    (base : MiniRust.LLBC.Place) (fromOp : MiniRust.LLBC.Operand)
    (bty ety : MiniRust.LLBC.Ty) (nt ba : PolyValueExpr) :
    (match nt, ba with
      | PolyValueExpr.BinOp (.PtrOffset true) (.UnOp .GetThinPointer ba0)
          (.BinOp (.Int .Mul) fromVal (.SizeOf elemPolyId)),
        PolyValueExpr.AddrOf baseExpr basePtrTy =>
        polyExprEq ba0 ba &&
        checkPlaceLowersAux krate ptrSize bundle base baseExpr f₁ &&
        (match bundle.polyTypes[basePtrTy]? with
         | some (.RawPtr _ basePt) => checkTyLowers krate ptrSize bundle bty basePt
         | _ => false) &&
        checkOperandLowersAux krate ptrSize bundle fromOp fromVal f₁ &&
        checkTyLowers krate ptrSize bundle ety elemPolyId
      | _, _ => false) = true →
    (match nt, ba with
      | PolyValueExpr.BinOp (.PtrOffset true) (.UnOp .GetThinPointer ba0)
          (.BinOp (.Int .Mul) fromVal (.SizeOf elemPolyId)),
        PolyValueExpr.AddrOf baseExpr basePtrTy =>
        polyExprEq ba0 ba &&
        checkPlaceLowersAux krate ptrSize bundle base baseExpr f₂ &&
        (match bundle.polyTypes[basePtrTy]? with
         | some (.RawPtr _ basePt) => checkTyLowers krate ptrSize bundle bty basePt
         | _ => false) &&
        checkOperandLowersAux krate ptrSize bundle fromOp fromVal f₂ &&
        checkTyLowers krate ptrSize bundle ety elemPolyId
      | _, _ => false) = true := by
  intro hs
  cases nt <;> try cases hs
  rename_i b1 l1 r1; cases b1 <;> try cases hs
  rename_i inb; cases inb <;> try cases hs
  cases l1 <;> try cases hs
  rename_i u1 ba0; cases u1 <;> try cases hs
  cases r1 <;> try cases hs
  rename_i b2 fv sz; cases b2 <;> try cases hs
  rename_i i2; cases i2 <;> try cases hs
  cases sz <;> try cases hs
  cases ba <;> try cases hs
  simp only [Bool.and_eq_true] at hs ⊢
  exact ⟨⟨⟨⟨hs.1.1.1.1, ihP _ _ hs.1.1.1.2⟩, hs.1.1.2⟩, ihO _ _ hs.1.2⟩, hs.2⟩

private theorem cbs_subslice_body_mono
    {checkSub₁ checkSub₂ : PolyValueExpr → PolyValueExpr → Bool}
    (hSub : ∀ nt ba, checkSub₁ nt ba = true → checkSub₂ nt ba = true)
    {checkTo₁ checkTo₂ : PolyValueExpr → Bool}
    (hTo : ∀ e, checkTo₁ e = true → checkTo₂ e = true)
    (fromEnd : Bool)
    (checkPty : PolyTyId → Bool)
    (checkResPtr : PolyTyId → PolyTyId → Bool)
    (lenValOk : PolyValueExpr → PolyValueExpr → Bool)
    (pty : MiniRust.LLBC.Ty) (mp : PolyPlaceExpr) :
    (match pty, mp with
      | .Slice _, .Deref (.BinOp (.ConstructWidePointer resPtrTy false)
          newThin (.BinOp (.Int .Sub) endIdx fromVal2)) resPt =>
        match newThin with
        | .BinOp (.PtrOffset true) (.UnOp .GetThinPointer baseAddr)
            (.BinOp (.Int .Mul) fromVal (.SizeOf _)) =>
          checkSub₁ newThin baseAddr &&
          polyExprEq fromVal2 fromVal &&
          checkPty resPt &&
          checkResPtr resPtrTy resPt &&
          let lenOk : Bool :=
            if !fromEnd then checkTo₁ endIdx
            else match endIdx with
              | .BinOp (.Int .Sub) lenVal toVal =>
                checkTo₁ toVal && lenValOk lenVal baseAddr
              | _ => false
          lenOk
        | _ => false
      | .Slice _, _ => false
      | _, .Deref newThin resPt =>
        match newThin with
        | .BinOp (.PtrOffset true) (.UnOp .GetThinPointer baseAddr) _ =>
          checkSub₁ newThin baseAddr &&
          checkPty resPt
        | _ => false
      | _, _ => false) = true →
    (match pty, mp with
      | .Slice _, .Deref (.BinOp (.ConstructWidePointer resPtrTy false)
          newThin (.BinOp (.Int .Sub) endIdx fromVal2)) resPt =>
        match newThin with
        | .BinOp (.PtrOffset true) (.UnOp .GetThinPointer baseAddr)
            (.BinOp (.Int .Mul) fromVal (.SizeOf _)) =>
          checkSub₂ newThin baseAddr &&
          polyExprEq fromVal2 fromVal &&
          checkPty resPt &&
          checkResPtr resPtrTy resPt &&
          let lenOk : Bool :=
            if !fromEnd then checkTo₂ endIdx
            else match endIdx with
              | .BinOp (.Int .Sub) lenVal toVal =>
                checkTo₂ toVal && lenValOk lenVal baseAddr
              | _ => false
          lenOk
        | _ => false
      | .Slice _, _ => false
      | _, .Deref newThin resPt =>
        match newThin with
        | .BinOp (.PtrOffset true) (.UnOp .GetThinPointer baseAddr) _ =>
          checkSub₂ newThin baseAddr &&
          checkPty resPt
        | _ => false
      | _, _ => false) = true := by
  intro h
  cases mp with
  | Deref de resPt =>
    cases pty with
    | Slice _ =>
      cases de <;> try cases h
      rename_i db dnt dsub
      cases db <;> try cases h
      rename_i dty dwide; cases dwide <;> try cases h
      cases dsub <;> try cases h
      rename_i sb ei fv2; cases sb <;> try cases h
      rename_i si; cases si <;> try cases h
      cases dnt <;> try cases h
      rename_i nb nl nr; cases nb <;> try cases h
      rename_i ninb; cases ninb <;> try cases h
      cases nl <;> try cases h
      rename_i nu nba; cases nu <;> try cases h
      cases nr <;> try cases h
      rename_i mb mfv msz; cases mb <;> try cases h
      rename_i mi; cases mi <;> try cases h
      cases msz <;> try cases h
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨⟨⟨⟨hSub _ _ h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, ?_⟩
      have hlen := h.2
      cases fromEnd with
      | false => exact hTo _ hlen
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
        cases ei <;> try cases hlen
        rename_i eb elv etv; cases eb <;> try cases hlen
        rename_i ei2; cases ei2 <;> try cases hlen
        simp only [Bool.and_eq_true] at hlen ⊢
        exact ⟨hTo _ hlen.1, hlen.2⟩
    | _ =>
      cases de <;> try cases h
      rename_i b1 l1 r1; cases b1 <;> try cases h
      rename_i inb1; cases inb1 <;> try cases h
      cases l1 <;> try cases h
      rename_i u1 ba1; cases u1 <;> try cases h
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨hSub _ _ h.1, h.2⟩
  | _ =>
    cases pty <;> cases h

private theorem cbs_checkPlaceLowersAux_step {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {f₁ f₂ : Nat}
    (ihP : ∀ p mp, checkPlaceLowersAux krate ptrSize bundle p mp f₁ = true →
      checkPlaceLowersAux krate ptrSize bundle p mp f₂ = true)
    (ihO : ∀ op expr, checkOperandLowersAux krate ptrSize bundle op expr f₁ = true →
      checkOperandLowersAux krate ptrSize bundle op expr f₂ = true)
    (p : MiniRust.LLBC.Place) (mp : PolyPlaceExpr)
    (h : checkPlaceLowersAux krate ptrSize bundle p mp (f₁ + 1) = true) :
    checkPlaceLowersAux krate ptrSize bundle p mp (f₂ + 1) = true := by
  rw [checkPlaceLowersAux.eq_def] at h ⊢
  dsimp only at h ⊢
  cases hp : p.kind with
  | Local id1 => rw [hp] at h; cases mp <;> exact h
  | Global gid g => rw [hp] at h; cases mp <;> exact h
  | Projection base elem =>
    rw [hp] at h
    change (if cbsPackedSubOk krate ptrSize bundle base elem mp f₁ = true then true else _) = true at h
    show (if cbsPackedSubOk krate ptrSize bundle base elem mp f₂ = true then true else _) = true
    by_cases hps2 : cbsPackedSubOk krate ptrSize bundle base elem mp f₂ = true
    · simp only [hps2, ↓reduceIte]
    · have hps1 : cbsPackedSubOk krate ptrSize bundle base elem mp f₁ = false := by
        apply Bool.eq_false_iff.mpr; intro ht; apply hps2
        unfold cbsPackedSubOk at ht ⊢
        cases hbk : base.kind <;> rw [hbk] at ht
        · cases ht
        · cases ht
        · rename_i innerBase innerElem
          cases innerElem <;> try cases ht
          cases elem <;> try cases ht
          rename_i idxOp fe; cases fe <;> try cases ht
          cases mp <;> try cases ht
          rename_i innerExpr idxExpr; cases idxExpr <;> try cases ht
          rename_i bop fv iv; cases bop <;> try cases ht
          rename_i iop; cases iop <;> try cases ht
          simp only [Bool.and_eq_true] at ht ⊢
          exact ⟨⟨⟨ht.1.1.1, ihP _ _ ht.1.1.2⟩, ihO _ _ ht.1.2⟩, ihO _ _ ht.2⟩
      simp only [hps1, hps2, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases elem with
      | Deref =>
        cases mp <;> try cases h
        rename_i opExpr pt; cases opExpr <;> try cases h
        simp only [Bool.and_eq_true] at h ⊢; exact ⟨ihP _ _ h.1, h.2⟩
      | Field vid? fid =>
        cases vid? with
        | none =>
          cases fid with
          | zero =>
            by_cases hnn : isNonNullTy krate base.ty = true
            · simp only [hnn, ↓reduceIte] at h ⊢; exact ihP _ _ h
            · simp only [hnn, Bool.false_eq_true, ↓reduceIte] at h ⊢
              split
              · rename_i hbx
                simp only [hbx, ↓reduceIte] at h
                cases mp <;> try cases h
                rename_i e1 fieldTy; cases e1 <;> try cases h
                rename_i u1 e2; cases u1 <;> try cases h
                rename_i c1; cases c1 <;> try cases h
                cases e2 <;> try cases h
                rename_i u2 e3; cases u2 <;> try cases h
                cases e3 <;> try cases h
                simp only [Bool.and_eq_true] at h ⊢; exact ⟨⟨ihP _ _ h.1.1, h.1.2⟩, h.2⟩
              · rename_i hbx
                simp only [hbx] at h
                cases mp <;> try cases h
                rename_i baseExpr mfid; cases mfid with
                | zero => exact ihP _ _ h
                | succ _ => cases h
          | succ fid' =>
            cases fid' with
            | zero =>
              simp only [Nat.succ_eq_add_one, Nat.zero_add] at h ⊢
              split
              · rename_i hbx
                simp only [hbx, ↓reduceIte] at h
                cases mp <;> try cases h
                rename_i e1 fieldTy; cases e1 <;> try cases h
                rename_i u1 e2; cases u1 <;> try cases h
                rename_i c1; cases c1 <;> try cases h
                cases e2 <;> try cases h
                rename_i u2 e3; cases u2 <;> try cases h
                cases e3 <;> try cases h
                simp only [Bool.and_eq_true] at h ⊢; exact ⟨⟨ihP _ _ h.1.1, h.1.2⟩, h.2⟩
              · rename_i hbx
                simp only [hbx] at h
                cases mp <;> try cases h
                rename_i baseExpr mfid; cases mfid with
                | zero => cases h
                | succ m' =>
                  cases m' with
                  | zero => exact ihP _ _ h
                  | succ _ => cases h
            | succ _ =>
              cases mp <;> try cases h
              simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, ihP _ _ h.2⟩
        | some vid =>
          cases mp <;> try cases h
          rename_i dc mfid; cases dc <;> try cases h
          cases hbty : base.ty <;> rw [hbty] at h <;> try cases h
          simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, ihP _ _ h.2⟩
      | Index off fromEnd =>
        cases fromEnd with
        | false =>
          cases mp <;> try cases h
          simp only [Bool.and_eq_true] at h ⊢; exact ⟨ihP _ _ h.1, ihO _ _ h.2⟩
        | true =>
          cases mp <;> try cases h
          rename_i baseExpr subExpr; cases subExpr <;> try cases h
          rename_i bop lv ov; cases bop <;> try cases h
          rename_i iop; cases iop <;> try cases h
          simp only [Bool.and_eq_true] at h ⊢
          exact ⟨⟨ihP _ _ h.1.1, ihO _ _ h.1.2⟩, h.2⟩
      | Subslice fromOp toOp fromEnd =>
        dsimp only at h ⊢
        cases hbty : base.ty with
        | Array elemTy arrLen =>
          rw [hbty] at h
          exact cbs_subslice_body_mono
            (cbs_subslice_base_thin_mono ihP ihO base fromOp (.Array elemTy arrLen) elemTy)
            (ihO toOp) fromEnd
            (checkTyLowers krate ptrSize bundle p.ty)
            (fun resPtrTy resPt =>
              match bundle.polyTypes[resPtrTy]? with
              | some (.RawPtr _ rp) => rp == resPt
              | _ => false)
            (fun lenVal baseAddr =>
              match MiniRust.LLBC.Ty.Array elemTy arrLen, lenVal with
              | .Array _ len, .Constant pc usizeId =>
                isUsizePolyTy ptrSize bundle usizeId && checkConstLowers krate ptrSize bundle len pc
              | .Array _ _, _ => false
              | _, .UnOp .GetMetadata ba2 => polyExprEq ba2 baseAddr
              | _, _ => false)
            p.ty mp h
        | Slice elemTy =>
          rw [hbty] at h
          exact cbs_subslice_body_mono
            (cbs_subslice_base_thin_mono ihP ihO base fromOp (.Slice elemTy) elemTy)
            (ihO toOp) fromEnd
            (checkTyLowers krate ptrSize bundle p.ty)
            (fun resPtrTy resPt =>
              match bundle.polyTypes[resPtrTy]? with
              | some (.RawPtr _ rp) => rp == resPt
              | _ => false)
            (fun lenVal baseAddr =>
              match MiniRust.LLBC.Ty.Slice elemTy, lenVal with
              | .Array _ len, .Constant pc usizeId =>
                isUsizePolyTy ptrSize bundle usizeId && checkConstLowers krate ptrSize bundle len pc
              | .Array _ _, _ => false
              | _, .UnOp .GetMetadata ba2 => polyExprEq ba2 baseAddr
              | _, _ => false)
            p.ty mp h
        | _ =>
          rw [hbty] at h; cases h
      | Offset bytes inB =>
        cases mp <;> try cases h
        rename_i e1 resPt; cases e1 <;> try cases h
        rename_i b1 l1 bv; cases b1 <;> try cases h
        cases l1 <;> try cases h
        rename_i u1 a1; cases u1 <;> try cases h
        cases a1 <;> try cases h
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨⟨⟨⟨h.1.1.1.1, ihP _ _ h.1.1.1.2⟩, h.1.1.2⟩, ihO _ _ h.1.2⟩, h.2⟩
      | PtrMetadata => cases h

private theorem cbs_checkOperandLowersAux_step {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {f₁ f₂ : Nat}
    (ihP : ∀ p mp, checkPlaceLowersAux krate ptrSize bundle p mp f₁ = true →
      checkPlaceLowersAux krate ptrSize bundle p mp f₂ = true)
    (ihC : ∀ c expr, checkConstOperandLowers krate ptrSize bundle c expr f₁ = true →
      checkConstOperandLowers krate ptrSize bundle c expr f₂ = true)
    (op : MiniRust.LLBC.Operand) (expr : PolyValueExpr)
    (h : checkOperandLowersAux krate ptrSize bundle op expr (f₁ + 1) = true) :
    checkOperandLowersAux krate ptrSize bundle op expr (f₂ + 1) = true := by
  rw [checkOperandLowersAux.eq_def] at h ⊢
  cases op with
  | Copy p | Move p =>
    dsimp only at h ⊢
    cases hpk : packedSubsliceInfoAny? krate p with
    | some info =>
      rcases info with ⟨base, fromIdx, count⟩
      rw [hpk] at h
      dsimp only at h ⊢
      cases expr <;> try cases h
      simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
      refine ⟨h.1, fun ⟨e, idx⟩ hmem => ?_⟩
      have he := h.2 (e, idx) hmem
      cases e <;> try cases he
      rename_i pl1; cases pl1 <;> try cases he
      rename_i mBase c1; cases c1 <;> try cases he
      rename_i pc1 uid1; cases pc1 <;> try cases he
      simp only [Bool.and_eq_true] at he ⊢
      exact ⟨he.1, ihP _ _ he.2⟩
    | none =>
      rw [hpk] at h
      dsimp only at h ⊢
      cases hkind : p.kind with
      | Projection base pelem =>
        rw [hkind] at h
        cases pelem with
        | PtrMetadata =>
          cases expr with
          | UnOp uop ptrVal =>
            cases uop with
            | GetUserMetadata destPolyTy =>
              simp only [Bool.and_eq_true] at h ⊢
              refine ⟨h.1, ?_⟩
              cases ptrVal with
              | Load mBase =>
                have h2 := h.2; simp only [Bool.and_eq_true] at h2 ⊢
                exact ⟨ihP _ _ h2.1, h2.2⟩
              | UnOp uop2 inner2 =>
                cases uop2 <;> try cases h.2
                rename_i ck2; cases ck2 <;> try cases h.2
                cases inner2 <;> try cases h.2
                have h2 := h.2; simp only [Bool.and_eq_true] at h2 ⊢
                exact ⟨ihP _ _ h2.1, h2.2⟩
              | _ => cases h.2
            | _ => cases h
          | Load mp => exact ihP _ _ h
          | _ => cases h
        | _ =>
          cases expr <;> try cases h
          exact ihP _ _ h
      | _ =>
        rw [hkind] at h
        cases expr <;> try cases h
        exact ihP _ _ h
  | Const c =>
    exact ihC c expr h

private theorem cbs_checkConstOperandLowers_step {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {f₁ f₂ : Nat}
    (ihC : ∀ c expr, checkConstOperandLowers krate ptrSize bundle c expr f₁ = true →
      checkConstOperandLowers krate ptrSize bundle c expr f₂ = true)
    (c : MiniRust.LLBC.ConstExpr) (expr : PolyValueExpr)
    (h : checkConstOperandLowers krate ptrSize bundle c expr (f₁ + 1) = true) :
    checkConstOperandLowers krate ptrSize bundle c expr (f₂ + 1) = true := by
  rw [checkConstOperandLowers.eq_def] at h ⊢
  dsimp only at h ⊢
  cases hck : c.kind with
  | Char _ =>
    rw [hck] at h
    cases expr <;> try exact h
    rename_i u1 i1; cases u1 <;> try exact h
    rename_i ck1; cases ck1 <;> try exact h
    cases i1 <;> exact h
  | FnDef _ =>
    rw [hck] at h
    cases expr <;> try exact h
    rename_i es _; cases es <;> exact h
  | Repeat val cnt =>
    rw [hck] at h
    dsimp only at h ⊢
    cases hcnt : cnt.kind with
    | Integer iv =>
      rw [hcnt] at h
      cases expr with
      | Tuple elems tyId =>
        simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
        exact ⟨h.1, fun e he => ihC _ _ (h.2 e he)⟩
      | Repeat mv mCnt tyId =>
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨⟨ihC _ _ h.1.1, h.1.2⟩, h.2⟩
      | Constant _ _ => exact h
      | _ => cases h
    | _ =>
      rw [hcnt] at h
      cases expr with
      | Repeat mv mCnt tyId =>
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨⟨ihC _ _ h.1.1, h.1.2⟩, h.2⟩
      | Constant _ _ => exact h
      | _ => cases h
  | Adt vid? fields =>
    rw [hck] at h
    cases vid? with
    | some vid =>
      cases expr with
      | Variant adtId mvid dExpr tyId2 =>
        cases dExpr with
        | Tuple vals tyId1 =>
          cases hcty : c.ty <;> rw [hcty] at h <;> try cases h
          simp only [Bool.and_eq_true] at h ⊢
          rcases h with ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          clear hck h1
          induction fields generalizing vals with
          | nil => cases vals <;> exact h2
          | cons f0 fs0 ihF =>
            cases vals with
            | nil => exact h2
            | cons v0 vs0 =>
              replace h2 : (checkConstOperandLowers krate ptrSize bundle f0 v0 f₁ && _) = true := h2
              rw [Bool.and_eq_true] at h2
              show (checkConstOperandLowers krate ptrSize bundle f0 v0 f₂ && _) = true
              rw [Bool.and_eq_true]
              exact ⟨ihC f0 v0 h2.1, ihF vs0 h2.2⟩
        | _ => cases h
      | Constant _ _ => exact h
      | _ => cases h
    | none =>
      clear hck
      cases expr with
      | UnOp uop v =>
        dsimp only at h ⊢
        by_cases hnn : isNonNullTy krate c.ty = true
        · simp only [hnn, ↓reduceIte] at h ⊢
          cases fields with
          | nil => cases h
          | cons f fs =>
            cases fs with
            | nil =>
              cases uop <;> try cases h
              rename_i ck; cases ck <;> try cases h
              simp only [Bool.and_eq_true] at h ⊢
              exact ⟨h.1, ihC _ _ h.2⟩
            | cons _ _ => cases h
        · simp only [hnn, Bool.false_eq_true, ↓reduceIte] at h ⊢
          split
          · rename_i hbx
            simp only [hbx, ↓reduceIte] at h
            cases fields with
            | nil => cases h
            | cons f fs =>
              cases uop <;> try cases h
              rename_i ck; cases ck <;> try cases h
              simp only [Bool.and_eq_true] at h ⊢
              exact ⟨h.1, ihC _ _ h.2⟩
          · rename_i hbx
            simp only [hbx] at h
            cases h
      | Tuple vals tyId =>
        dsimp only at h ⊢
        by_cases hnn : isNonNullTy krate c.ty = true
        · simp only [hnn, ↓reduceIte] at h; cases h
        · simp only [hnn, Bool.false_eq_true, ↓reduceIte] at h ⊢
          split
          · rename_i hbx; simp only [hbx, ↓reduceIte] at h; cases h
          · rename_i hbx
            simp only [hbx, Bool.false_eq_true, ↓reduceIte] at h
            simp only [Bool.and_eq_true] at h ⊢
            rcases h with ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            clear h1
            induction fields generalizing vals with
            | nil => cases vals <;> exact h2
            | cons f0 fs0 ihF =>
              cases vals with
              | nil => exact h2
              | cons v0 vs0 =>
                replace h2 : (checkConstOperandLowers krate ptrSize bundle f0 v0 f₁ && _) = true := h2
                rw [Bool.and_eq_true] at h2
                show (checkConstOperandLowers krate ptrSize bundle f0 v0 f₂ && _) = true
                rw [Bool.and_eq_true]
                exact ⟨ihC f0 v0 h2.1, ihF vs0 h2.2⟩
      | _ =>
        dsimp only at h ⊢
        by_cases hnn : isNonNullTy krate c.ty = true
        · simp only [hnn, ↓reduceIte] at h
          cases fields with
          | nil => cases h
          | cons f fs => cases fs <;> cases h
        · simp only [hnn, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · cases fields <;> cases h
          · cases h
  | RawMemory bs rels =>
    rw [hck] at h
    cases expr <;> try exact h
    rename_i pl1; cases pl1 <;> try exact h
    rename_i _ ts1 cs1; cases ts1 <;> try exact h
    cases cs1 <;> exact h
  | _ =>
    rw [hck] at h
    cases expr <;> exact h

/-- Fuel monotonicity of `(checkPlaceLowersAux, checkOperandLowersAux, checkConstOperandLowers)`. -/
theorem checkPlaceOperandLowersAux_mono (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
    (bundle : PolyBundle) :
    ∀ (f₁ : Nat) {f₂ : Nat}, f₁ ≤ f₂ →
      (∀ p mp, checkPlaceLowersAux krate ptrSize bundle p mp f₁ = true →
        checkPlaceLowersAux krate ptrSize bundle p mp f₂ = true) ∧
      (∀ op expr, checkOperandLowersAux krate ptrSize bundle op expr f₁ = true →
        checkOperandLowersAux krate ptrSize bundle op expr f₂ = true) ∧
      (∀ c expr, checkConstOperandLowers krate ptrSize bundle c expr f₁ = true →
        checkConstOperandLowers krate ptrSize bundle c expr f₂ = true)
  | 0, _, _ =>
    ⟨fun _ _ h => by simp [checkPlaceLowersAux] at h,
     fun _ _ h => by simp [checkOperandLowersAux] at h,
     fun _ _ h => by simp [checkConstOperandLowers] at h⟩
  | f₁ + 1, 0, hle => absurd hle (Nat.not_le_of_gt (Nat.succ_pos f₁))
  | f₁ + 1, f₂ + 1, hle => by
    obtain ⟨ihP, ihO, ihC⟩ :=
      checkPlaceOperandLowersAux_mono krate ptrSize bundle f₁ (Nat.le_of_succ_le_succ hle)
    exact ⟨cbs_checkPlaceLowersAux_step ihP ihO,
           cbs_checkOperandLowersAux_step ihP ihC,
           cbs_checkConstOperandLowers_step ihC⟩

theorem checkPlaceLowersAux_mono {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {f₁ f₂ : Nat} (hle : f₁ ≤ f₂)
    {p : MiniRust.LLBC.Place} {mp : PolyPlaceExpr}
    (h : checkPlaceLowersAux krate ptrSize bundle p mp f₁ = true) :
    checkPlaceLowersAux krate ptrSize bundle p mp f₂ = true :=
  (checkPlaceOperandLowersAux_mono krate ptrSize bundle f₁ hle).1 p mp h

theorem checkOperandLowersAux_mono {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {f₁ f₂ : Nat} (hle : f₁ ≤ f₂)
    {op : MiniRust.LLBC.Operand} {expr : PolyValueExpr}
    (h : checkOperandLowersAux krate ptrSize bundle op expr f₁ = true) :
    checkOperandLowersAux krate ptrSize bundle op expr f₂ = true :=
  (checkPlaceOperandLowersAux_mono krate ptrSize bundle f₁ hle).2.1 op expr h

/-- Universal `CharonExprLoweringWf.operandLoad_inv` & `CharonEvalStaticWf.operandLoad_inv`:
    every non-`.PtrMetadata`, non-packed-subslice `.Copy pl` / `.Move pl` operand lowers to `.Load mmPl`. -/
theorem operandLoad_inv_core {T : Type} [Target T]
    {krate : MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {monoEnv : MonoEnv}
    {promotedSubs : List (Nat × GlobalName × _root_.MiniRust.Ty)}
    {localPolyTys : List (Nat × PolyTyId)}
    (pl : MiniRust.LLBC.Place) (isCopy : Bool) (mOp : PolyValueExpr) (mmOp : ValueExpr)
    (hnoMeta : ∀ base, pl.kind ≠ .Projection base .PtrMetadata)
    (hnoPack : packedSubsliceInfoAny? krate pl = none)
    (hop : OperandLowers krate ptrSize bundle (if isCopy then .Copy pl else .Move pl) mOp)
    (hvi : ValueInst T bundle prog tbl monoEnv promotedSubs localPolyTys mOp mmOp) :
    ∃ mPl mmPl,
      mOp = .Load mPl ∧
      mmOp = .Load mmPl ∧
      PlaceLowers krate ptrSize bundle pl mPl ∧
      PlaceInst T bundle prog tbl monoEnv promotedSubs localPolyTys mPl mmPl := by
  unfold OperandLowers checkOperandLowers at hop
  rw [checkOperandLowersAux.eq_def] at hop
  have hop' : checkPlaceLowersAux krate ptrSize bundle pl
      (match mOp with | .Load mp => mp | _ => .Local 0) 63 = true ∧
      ∃ mPl, mOp = .Load mPl := by
    cases isCopy <;> simp only [Bool.false_eq_true, ↓reduceIte, hnoPack] at hop
    all_goals
      cases hk : pl.kind with
      | Projection base elem =>
        rw [hk] at hop
        cases elem with
        | PtrMetadata => exact False.elim (hnoMeta base hk)
        | _ =>
          cases mOp <;> try cases hop
          exact ⟨hop, _, rfl⟩
      | _ =>
        rw [hk] at hop
        cases mOp <;> try cases hop
        exact ⟨hop, _, rfl⟩
  obtain ⟨hpl63, mPl, rfl⟩ := hop'
  have hpl : PlaceLowers krate ptrSize bundle pl mPl :=
    checkPlaceLowersAux_mono (by decide : 63 ≤ 64) hpl63
  cases hvi with
  | load _ mmPl hpi =>
    exact ⟨mPl, mmPl, rfl, rfl, hpl, hpi⟩

end OperandLoweringMonotonicity

end Aeneas.IrisWP
