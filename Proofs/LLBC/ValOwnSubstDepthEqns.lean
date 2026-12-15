import Proofs.LLBC.ValOwnSubstDepth

/-!
# Equation Lemmas, Monotonicity, and Regression Tests for `TyApp.evalAliasDepthLe`

Companion module to `Proofs/LLBC/ValOwnSubstDepth.lean` providing:
1. Per-constructor equation / simplification lemmas for `TyApp.evalAliasDepthLe` across all
   `PolyTyDef` and `PolyAdtKind` branches (`P3-1`).
2. Congruence (`evalAliasDepthLe_congr_adtC`) and monotonicity (`evalAliasDepthLe_mono`,
   `evalAliasDepthLe_mono_k`, `evalAliasDepthLe_mono_sf`) lemmas (`P3-1`).
3. A machine-checked negative regression theorem (`evalAliasDepthLe_boxRecursiveList_false`)
   confirming the documented `P2-A(c)` exclusion for `enum List<T> { Nil, Cons(T, Box<List<T>>) }`,
   alongside positive contrast theorems for `&List<T>` and `Pair<T>`.
-/

namespace LLBC

open _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly

/-! ## 1. Per-Constructor Equation Lemmas (`P3-1`) -/

section EvalAliasDepthEqns

theorem TyApp.evalAliasDepthLe_error (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat) {err : String}
    (hpty : getPolyTy? bundle id = .error err) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_polyWith]; unfold TyApp.evalAliasDepthLe; rw [hpty]

section LeafConstructors

theorem TyApp.evalAliasDepthLe_int (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat) {intTy : IntType} {isPtrSized : Bool}
    (hpty : getPolyTy? bundle id = .ok (.Int intTy isPtrSized)) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_polyWith]; unfold TyApp.evalAliasDepthLe; rw [hpty]

theorem TyApp.evalAliasDepthLe_bool (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat)
    (hpty : getPolyTy? bundle id = .ok .Bool) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_polyWith]; unfold TyApp.evalAliasDepthLe; rw [hpty]

theorem TyApp.evalAliasDepthLe_char (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat)
    (hpty : getPolyTy? bundle id = .ok .Char) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_polyWith]; unfold TyApp.evalAliasDepthLe; rw [hpty]

theorem TyApp.evalAliasDepthLe_rawByte (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat)
    (hpty : getPolyTy? bundle id = .ok .RawByte) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_polyWith]; unfold TyApp.evalAliasDepthLe; rw [hpty]

theorem TyApp.evalAliasDepthLe_str (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat)
    (hpty : getPolyTy? bundle id = .ok .Str) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_polyWith]; unfold TyApp.evalAliasDepthLe; rw [hpty]

theorem TyApp.evalAliasDepthLe_ref_immutable (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat) {inner : PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Ref .Immutable inner)) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_polyWith]; unfold TyApp.evalAliasDepthLe; rw [hpty]

theorem TyApp.evalAliasDepthLe_rawPtr (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat) {mutbl : Specr.Mutability} {pointee : PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.RawPtr mutbl pointee)) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_polyWith]; unfold TyApp.evalAliasDepthLe; rw [hpty]

theorem TyApp.evalAliasDepthLe_fnDef (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat) {callee? : Option PolyCallee}
    (hpty : getPolyTy? bundle id = .ok (.FnDef callee?)) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_polyWith]; unfold TyApp.evalAliasDepthLe; rw [hpty]

theorem TyApp.evalAliasDepthLe_fnPtr (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat)
    {abi : String} {inputs : List PolyTyId} {output? : Option PolyTyId} {boundRegions : Nat}
    (hpty : getPolyTy? bundle id = .ok (.FnPtr abi inputs output? boundRegions)) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_polyWith]; unfold TyApp.evalAliasDepthLe; rw [hpty]

theorem TyApp.evalAliasDepthLe_never (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat)
    (hpty : getPolyTy? bundle id = .ok .Never) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_polyWith]; unfold TyApp.evalAliasDepthLe; rw [hpty]

theorem TyApp.evalAliasDepthLe_slice (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat) {elem : PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Slice elem)) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_polyWith]; unfold TyApp.evalAliasDepthLe; rw [hpty]

theorem TyApp.evalAliasDepthLe_dynTrait (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat)
    {traitId : Nat} {assocTypes : List (Nat × Nat × List Nat × Option PolyTyId)}
    {isFreeze isUnpin : Bool} {assocTraitArgs : List (Option (List PolyTyId × List PolyConst))}
    {rawUnpin rawUnsafeUnpin : Bool} {autoTraitIds : List Nat}
    (hpty : getPolyTy? bundle id = .ok (.DynTrait traitId assocTypes isFreeze isUnpin assocTraitArgs
      rawUnpin rawUnsafeUnpin autoTraitIds)) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_polyWith]; unfold TyApp.evalAliasDepthLe; rw [hpty]

theorem TyApp.evalAliasDepthLe_ptrMetadata (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat) {pointee : PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.PtrMetadata pointee)) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_polyWith]; unfold TyApp.evalAliasDepthLe; rw [hpty]

theorem TyApp.evalAliasDepthLe_dynMetadata (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat) {pointee : PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.DynMetadata pointee)) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_polyWith]; unfold TyApp.evalAliasDepthLe; rw [hpty]

theorem TyApp.evalAliasDepthLe_vtablePtr (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat) {traitId : Nat}
    (hpty : getPolyTy? bundle id = .ok (.VTablePtr traitId)) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_polyWith]; unfold TyApp.evalAliasDepthLe; rw [hpty]

theorem TyApp.evalAliasDepthLe_unsupported (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat) {msg : String}
    (hpty : getPolyTy? bundle id = .ok (.Unsupported msg)) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_polyWith]; unfold TyApp.evalAliasDepthLe; rw [hpty]

end LeafConstructors

theorem TyApp.evalAliasDepthLe_ref_mutable (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat) {inner : PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Ref .Mutable inner)) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC sf =
      match sf with
      | 0 => false
      | sf' + 1 => TyApp.evalAliasDepthLe bundle (.poly inner tyApps cArgs trArgs) k adtC sf' := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
  rfl

theorem TyApp.evalAliasDepthLe_ref_mutable_zero (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) {inner : PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Ref .Mutable inner)) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC 0 = false :=
  TyApp.evalAliasDepthLe_ref_mutable bundle id tyApps cArgs trArgs k adtC 0 hpty

theorem TyApp.evalAliasDepthLe_ref_mutable_succ (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf' : Nat) {inner : PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Ref .Mutable inner)) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC (sf' + 1) =
      TyApp.evalAliasDepthLe bundle (.poly inner tyApps cArgs trArgs) k adtC sf' :=
  TyApp.evalAliasDepthLe_ref_mutable bundle id tyApps cArgs trArgs k adtC (sf' + 1) hpty

theorem TyApp.evalAliasDepthLe_box (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat) {inner : PolyTyId} {alloc : Option PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Box inner alloc)) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC sf =
      match sf with
      | 0 => false
      | sf' + 1 => TyApp.evalAliasDepthLe bundle (.poly inner tyApps cArgs trArgs) k adtC sf' := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
  rfl

theorem TyApp.evalAliasDepthLe_box_zero (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) {inner : PolyTyId} {alloc : Option PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Box inner alloc)) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC 0 = false :=
  TyApp.evalAliasDepthLe_box bundle id tyApps cArgs trArgs k adtC 0 hpty

theorem TyApp.evalAliasDepthLe_box_succ (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf' : Nat) {inner : PolyTyId} {alloc : Option PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Box inner alloc)) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC (sf' + 1) =
      TyApp.evalAliasDepthLe bundle (.poly inner tyApps cArgs trArgs) k adtC sf' :=
  TyApp.evalAliasDepthLe_box bundle id tyApps cArgs trArgs k adtC (sf' + 1) hpty

theorem TyApp.evalAliasDepthLe_array (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat) {elem : PolyTyId} {count : PolyConst}
    (hpty : getPolyTy? bundle id = .ok (.Array elem count)) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC sf =
      match sf with
      | 0 => false
      | sf' + 1 => TyApp.evalAliasDepthLe bundle (.poly elem tyApps cArgs trArgs) k adtC sf' := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
  rfl

theorem TyApp.evalAliasDepthLe_array_zero (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) {elem : PolyTyId} {count : PolyConst}
    (hpty : getPolyTy? bundle id = .ok (.Array elem count)) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC 0 = false :=
  TyApp.evalAliasDepthLe_array bundle id tyApps cArgs trArgs k adtC 0 hpty

theorem TyApp.evalAliasDepthLe_array_succ (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf' : Nat) {elem : PolyTyId} {count : PolyConst}
    (hpty : getPolyTy? bundle id = .ok (.Array elem count)) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC (sf' + 1) =
      TyApp.evalAliasDepthLe bundle (.poly elem tyApps cArgs trArgs) k adtC sf' :=
  TyApp.evalAliasDepthLe_array bundle id tyApps cArgs trArgs k adtC (sf' + 1) hpty

theorem TyApp.evalAliasDepthLe_pattern (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat) {baseId : PolyTyId} {pat : Option PrimPattern}
    (hpty : getPolyTy? bundle id = .ok (.Pattern baseId pat)) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC sf =
      match k with
      | 0 => false
      | k' + 1 => TyApp.evalAliasDepthLe bundle (.poly baseId tyApps cArgs trArgs) k' adtC sf := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
  rfl

theorem TyApp.evalAliasDepthLe_pattern_zero (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (adtC : Nat → Option Bool) (sf : Nat) {baseId : PolyTyId} {pat : Option PrimPattern}
    (hpty : getPolyTy? bundle id = .ok (.Pattern baseId pat)) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) 0 adtC sf = false :=
  TyApp.evalAliasDepthLe_pattern bundle id tyApps cArgs trArgs 0 adtC sf hpty

theorem TyApp.evalAliasDepthLe_pattern_succ (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k' : Nat) (adtC : Nat → Option Bool) (sf : Nat) {baseId : PolyTyId} {pat : Option PrimPattern}
    (hpty : getPolyTy? bundle id = .ok (.Pattern baseId pat)) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) (k' + 1) adtC sf =
      TyApp.evalAliasDepthLe bundle (.poly baseId tyApps cArgs trArgs) k' adtC sf :=
  TyApp.evalAliasDepthLe_pattern bundle id tyApps cArgs trArgs (k' + 1) adtC sf hpty

theorem TyApp.evalAliasDepthLe_typeVar_some (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat) {depth vid : Nat} {a : TyApp}
    (hpty : getPolyTy? bundle id = .ok (.TypeVar depth vid))
    (hd : (depth == 0) = true) (harg : tyApps[vid]? = some a) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC sf =
      TyApp.evalAliasDepthLe bundle a k adtC sf := by
  rw [TyApp.evalAliasDepthLe_typeVar bundle id tyApps cArgs trArgs k adtC sf depth vid hpty]
  simp [hd, harg]

theorem TyApp.evalAliasDepthLe_typeVar_none (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat) {depth vid : Nat}
    (hpty : getPolyTy? bundle id = .ok (.TypeVar depth vid))
    (hd : (depth == 0) = true) (harg : tyApps[vid]? = none) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_typeVar bundle id tyApps cArgs trArgs k adtC sf depth vid hpty]
  simp [hd, harg]

theorem TyApp.evalAliasDepthLe_typeVar_nonzero (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat) {depth vid : Nat}
    (hpty : getPolyTy? bundle id = .ok (.TypeVar depth vid))
    (hd : (depth == 0) = false) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC sf = true := by
  rw [TyApp.evalAliasDepthLe_typeVar bundle id tyApps cArgs trArgs k adtC sf depth vid hpty]
  simp [hd]

theorem TyApp.evalAliasDepthLe_traitType_zero (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (adtC : Nat → Option Bool) (sf : Nat) {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    (hpty : getPolyTy? bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs)) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) 0 adtC sf = false := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]

theorem TyApp.evalAliasDepthLe_traitType_error (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k' : Nat) (adtC : Nat → Option Bool) (sf : Nat) {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    {err : String}
    (hpty : getPolyTy? bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs))
    (hdef : getTraitRefDef? bundle trId = .error err) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) (k' + 1) adtC sf = true := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hdef]

theorem TyApp.evalAliasDepthLe_traitType_clause (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k' : Nat) (adtC : Nat → Option Bool) (sf : Nat) {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    {depth c traitId : Nat}
    (hpty : getPolyTy? bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs))
    (hdef : getTraitRefDef? bundle trId = .ok (.Clause depth c traitId)) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) (k' + 1) adtC sf =
      if depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty then
        match trArgs[c]? with
        | some (.clause _) => true
        | some (.concrete _ assocTys) =>
          match assocTys.find? (·.1 == assocId) with
          | some (_, a0) => TyApp.evalAliasDepthLe bundle a0 k' adtC sf
          | none => true
        | none => true
      else true := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hdef]
  rfl

theorem TyApp.evalAliasDepthLe_traitType_impl_error (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k' : Nat) (adtC : Nat → Option Bool) (sf : Nat) {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    {implId traitId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {err : String}
    (hpty : getPolyTy? bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs))
    (hdef : getTraitRefDef? bundle trId = .ok (.TraitImpl implId traitId tArgs cArgs' trArgs'))
    (hfi : findTraitImpl? bundle implId = .error err) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) (k' + 1) adtC sf = true := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hdef]; dsimp only; rw [hfi]

theorem TyApp.evalAliasDepthLe_traitType_impl_none (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k' : Nat) (adtC : Nat → Option Bool) (sf : Nat) {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    {implId traitId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {timpl : PolyTraitImpl}
    (hpty : getPolyTy? bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs))
    (hdef : getTraitRefDef? bundle trId = .ok (.TraitImpl implId traitId tArgs cArgs' trArgs'))
    (hfi : findTraitImpl? bundle implId = .ok timpl)
    (hf : timpl.types.find? (·.1 == assocId) = none) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) (k' + 1) adtC sf = true := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hdef]; dsimp only; rw [hfi]; dsimp only; rw [hf]

theorem TyApp.evalAliasDepthLe_traitType_impl_some (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k' : Nat) (adtC : Nat → Option Bool) (sf : Nat) {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    {implId traitId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {timpl : PolyTraitImpl} {aid : Nat} {assocPolyTy : PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs))
    (hdef : getTraitRefDef? bundle trId = .ok (.TraitImpl implId traitId tArgs cArgs' trArgs'))
    (hfi : findTraitImpl? bundle implId = .ok timpl)
    (hf : timpl.types.find? (·.1 == assocId) = some (aid, assocPolyTy)) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) (k' + 1) adtC sf =
      TyApp.evalAliasDepthLe bundle
        (.poly assocPolyTy ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs)
          [] ((trArgs' ++ extraTrs).map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
        k' adtC sf := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hdef]; dsimp only; rw [hfi]; dsimp only; rw [hf]

theorem TyApp.evalAliasDepthLe_traitType_other (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k' : Nat) (adtC : Nat → Option Bool) (sf : Nat) {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    {trd : PolyTraitRefDef}
    (hpty : getPolyTy? bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs))
    (hdef : getTraitRefDef? bundle trId = .ok trd)
    (hnclause : ∀ d c t, trd ≠ .Clause d c t)
    (hnimpl : ∀ i t ts cs trs, trd ≠ .TraitImpl i t ts cs trs) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) (k' + 1) adtC sf = true := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hdef]
  cases trd <;> first | exact absurd rfl (hnclause _ _ _) | exact absurd rfl (hnimpl _ _ _ _ _) | rfl

theorem TyApp.evalAliasDepthLe_adt_error (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {err : String}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? bundle declId = .error err) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC sf = true := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hadt]

theorem TyApp.evalAliasDepthLe_adt_alias_zero (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (adtC : Nat → Option Bool) (sf : Nat)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {inner : PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? bundle declId = .ok adt)
    (hkind : adt.kind = .Alias inner) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) 0 adtC sf = false := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only; rw [hkind]

theorem TyApp.evalAliasDepthLe_adt_alias_succ (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k' : Nat) (adtC : Nat → Option Bool) (sf : Nat)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {inner : PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? bundle declId = .ok adt)
    (hkind : adt.kind = .Alias inner) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) (k' + 1) adtC sf =
      TyApp.evalAliasDepthLe bundle
        (.poly inner (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs) []
          (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
        k' adtC sf := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only; rw [hkind]

theorem TyApp.evalAliasDepthLe_adt_contractive_zero (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hc : adtC declId = some true) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC 0 = false := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  cases hk : adt.kind with
  | Alias inner => exact absurd hk (hnotAlias inner)
  | Struct _ | Enum _ | Union _ | Opaque => dsimp only; rw [hc]

theorem TyApp.evalAliasDepthLe_adt_contractive_succ (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf' : Nat)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hc : adtC declId = some true) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC (sf' + 1) =
      (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs).all
        (fun s => TyApp.evalAliasDepthLe bundle s k adtC sf') := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  cases hk : adt.kind with
  | Alias inner => exact absurd hk (hnotAlias inner)
  | Struct _ | Enum _ | Union _ | Opaque => dsimp only; rw [hc]

theorem TyApp.evalAliasDepthLe_adt_nonContractive_zero (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (adtC : Nat → Option Bool) (sf : Nat)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hnc : adtC declId = some false) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) 0 adtC sf = false := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  cases hk : adt.kind with
  | Alias inner => exact absurd hk (hnotAlias inner)
  | Struct _ | Enum _ | Union _ | Opaque => dsimp only; rw [hnc]

theorem TyApp.evalAliasDepthLe_adt_nonContractive_succ (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k' : Nat) (adtC : Nat → Option Bool) (sf : Nat)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hnc : adtC declId = some false) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) (k' + 1) adtC sf =
      (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs).all
        (fun s => TyApp.evalAliasDepthLe bundle s k' adtC sf) := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  cases hk : adt.kind with
  | Alias inner => exact absurd hk (hnotAlias inner)
  | Struct _ | Enum _ | Union _ | Opaque => dsimp only; rw [hnc]

theorem TyApp.evalAliasDepthLe_adt_isBox_none (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hnone : adtC declId = none)
    (hbox : adt.isBox = true)
    (ht : tArgs[0]? = none) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC sf = true := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  cases hk : adt.kind with
  | Alias inner => exact absurd hk (hnotAlias inner)
  | Struct _ | Enum _ | Union _ | Opaque => dsimp only; rw [hnone]; simp [hbox, ht]

theorem TyApp.evalAliasDepthLe_adt_isBox_zero (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {inner : PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hnone : adtC declId = none)
    (hbox : adt.isBox = true)
    (ht : tArgs[0]? = some inner) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC 0 = false := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  cases hk : adt.kind with
  | Alias inner' => exact absurd hk (hnotAlias inner')
  | Struct _ | Enum _ | Union _ | Opaque => dsimp only; rw [hnone]; simp [hbox, ht]

theorem TyApp.evalAliasDepthLe_adt_isBox_succ (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf' : Nat)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {inner : PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hnone : adtC declId = none)
    (hbox : adt.isBox = true)
    (ht : tArgs[0]? = some inner) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC (sf' + 1) =
      TyApp.evalAliasDepthLe bundle (.poly inner tyApps cArgs trArgs) k adtC sf' := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  cases hk : adt.kind with
  | Alias inner' => exact absurd hk (hnotAlias inner')
  | Struct _ | Enum _ | Union _ | Opaque => dsimp only; rw [hnone]; simp [hbox, ht]

theorem TyApp.evalAliasDepthLe_adt_unsafeCellOrPinned (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hnone : adtC declId = none)
    (hbox : adt.isBox = false)
    (hucp : (adt.isUnsafeCell || adt.isUnsafePinned) = true) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC sf = true := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  cases hk : adt.kind with
  | Alias inner => exact absurd hk (hnotAlias inner)
  | Struct _ | Enum _ | Union _ | Opaque => dsimp only; rw [hnone]; simp [hbox, hucp]

theorem TyApp.evalAliasDepthLe_adt_struct_zero (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? bundle declId = .ok adt)
    (hkind : adt.kind = .Struct fields)
    (hnone : adtC declId = none)
    (hbox : adt.isBox = false)
    (hucp : (adt.isUnsafeCell || adt.isUnsafePinned) = false) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC 0 = false := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  rw [hkind]; dsimp only; rw [hnone]; simp [hbox, hucp]

theorem TyApp.evalAliasDepthLe_adt_struct_succ (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf' : Nat)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? bundle declId = .ok adt)
    (hkind : adt.kind = .Struct fields)
    (hnone : adtC declId = none)
    (hbox : adt.isBox = false)
    (hucp : (adt.isUnsafeCell || adt.isUnsafePinned) = false) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC (sf' + 1) =
      fields.all (fun fid =>
        TyApp.evalAliasDepthLe bundle
          (.poly fid (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs) []
            (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
          k adtC sf') := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  rw [hkind]; dsimp only; rw [hnone]; simp [hbox, hucp]

theorem TyApp.evalAliasDepthLe_adt_enum_zero (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? bundle declId = .ok adt)
    (hkind : adt.kind = .Enum variants)
    (hnone : adtC declId = none)
    (hbox : adt.isBox = false)
    (hucp : (adt.isUnsafeCell || adt.isUnsafePinned) = false) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC 0 = false := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  rw [hkind]; dsimp only; rw [hnone]; simp [hbox, hucp]

theorem TyApp.evalAliasDepthLe_adt_enum_succ (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf' : Nat)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? bundle declId = .ok adt)
    (hkind : adt.kind = .Enum variants)
    (hnone : adtC declId = none)
    (hbox : adt.isBox = false)
    (hucp : (adt.isUnsafeCell || adt.isUnsafePinned) = false) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC (sf' + 1) =
      variants.all (fun (_, _, vFields) =>
        vFields.all (fun fid =>
          TyApp.evalAliasDepthLe bundle
            (.poly fid (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs) []
              (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
            k adtC sf')) := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  rw [hkind]; dsimp only; rw [hnone]; simp [hbox, hucp]

theorem TyApp.evalAliasDepthLe_adt_union (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? bundle declId = .ok adt)
    (hkind : adt.kind = .Union fields)
    (hnone : adtC declId = none)
    (hbox : adt.isBox = false) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC sf = true := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  rw [hkind]; dsimp only; rw [hnone]; simp only [hbox, Bool.false_eq_true, ↓reduceIte]; split <;> rfl

theorem TyApp.evalAliasDepthLe_adt_opaque (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtC : Nat → Option Bool) (sf : Nat)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? bundle declId = .ok adt)
    (hkind : adt.kind = .Opaque)
    (hnone : adtC declId = none)
    (hbox : adt.isBox = false) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtC sf = true := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  rw [hkind]; dsimp only; rw [hnone]; simp only [hbox, Bool.false_eq_true, ↓reduceIte]; split <;> rfl

end EvalAliasDepthEqns

/-! ## 2. Congruence and Monotonicity (`P3-1`) -/

section EvalAliasDepthMono

theorem TyApp.evalAliasDepthLe_congr_adtC (bundle : PolyBundle)
    {f₁ f₂ : Nat → Option Bool} (hf : ∀ id, f₁ id = f₂ id) :
    ∀ (k structFuel : Nat) (t : TyApp),
      TyApp.evalAliasDepthLe bundle t k f₁ structFuel =
        TyApp.evalAliasDepthLe bundle t k f₂ structFuel
  | _, _, .base _ => by simp
  | _, _, .assoc _ _ => by simp
  | k, sf, .poly id tyApps cArgs trArgs
  | k, sf, .polyNoTrees id tyApps cArgs trArgs => by
    try rw [TyApp.evalAliasDepthLe_polyNoTrees, TyApp.evalAliasDepthLe_polyNoTrees]
    cases hpty : getPolyTy? bundle id with
    | error _ =>
      exact (TyApp.evalAliasDepthLe_error bundle true id _ _ _ _ _ _ hpty).trans
        (TyApp.evalAliasDepthLe_error bundle true id _ _ _ _ _ _ hpty).symm
    | ok pty =>
      cases pty with
      | Pattern baseId _ =>
        cases k with
        | zero =>
          rw [TyApp.evalAliasDepthLe_pattern_zero _ _ _ _ _ _ _ hpty,
            TyApp.evalAliasDepthLe_pattern_zero _ _ _ _ _ _ _ hpty]
        | succ k' =>
          rw [TyApp.evalAliasDepthLe_pattern_succ _ _ _ _ _ _ _ _ hpty,
            TyApp.evalAliasDepthLe_pattern_succ _ _ _ _ _ _ _ _ hpty]
          exact evalAliasDepthLe_congr_adtC bundle hf k' sf _
      | TypeVar depth vid =>
        rw [TyApp.evalAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty,
          TyApp.evalAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty]
        by_cases hd : (depth == 0) = true
        · simp only [hd, ↓reduceIte]
          cases harg : tyApps[vid]? with
          | none => rfl
          | some a =>
            have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
            exact evalAliasDepthLe_congr_adtC bundle hf k sf a
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        cases k with
        | zero =>
          rw [TyApp.evalAliasDepthLe_traitType_zero _ _ _ _ _ _ _ hpty,
            TyApp.evalAliasDepthLe_traitType_zero _ _ _ _ _ _ _ hpty]
        | succ k' =>
          cases hdef : getTraitRefDef? bundle trId with
          | error _ =>
            rw [TyApp.evalAliasDepthLe_traitType_error _ _ _ _ _ _ _ _ hpty hdef,
              TyApp.evalAliasDepthLe_traitType_error _ _ _ _ _ _ _ _ hpty hdef]
          | ok trd =>
            cases trd
            · rename_i implId traitId tArgs cArgs' trArgs'
              cases hfi : findTraitImpl? bundle implId with
              | error _ =>
                rw [TyApp.evalAliasDepthLe_traitType_impl_error _ _ _ _ _ _ _ _ hpty hdef hfi,
                  TyApp.evalAliasDepthLe_traitType_impl_error _ _ _ _ _ _ _ _ hpty hdef hfi]
              | ok timpl =>
                cases hft : timpl.types.find? (·.1 == assocId) with
                | none =>
                  rw [TyApp.evalAliasDepthLe_traitType_impl_none _ _ _ _ _ _ _ _ hpty hdef hfi hft,
                    TyApp.evalAliasDepthLe_traitType_impl_none _ _ _ _ _ _ _ _ hpty hdef hfi hft]
                | some p =>
                  rw [TyApp.evalAliasDepthLe_traitType_impl_some _ _ _ _ _ _ _ _ hpty hdef hfi hft,
                    TyApp.evalAliasDepthLe_traitType_impl_some _ _ _ _ _ _ _ _ hpty hdef hfi hft]
                  exact evalAliasDepthLe_congr_adtC bundle hf k' sf _
            · rename_i depth c traitId
              rw [TyApp.evalAliasDepthLe_traitType_clause _ _ _ _ _ _ _ _ hpty hdef,
                TyApp.evalAliasDepthLe_traitType_clause _ _ _ _ _ _ _ _ hpty hdef]
              split
              · cases trArgs[c]? with
                | none => rfl
                | some ta =>
                  cases ta with
                  | clause _ => rfl
                  | concrete _ assocTys =>
                    dsimp only
                    cases assocTys.find? (·.1 == assocId) with
                    | none => rfl
                    | some p => exact evalAliasDepthLe_congr_adtC bundle hf k' sf p.2
              · rfl
            all_goals
              rw [TyApp.evalAliasDepthLe_traitType_other _ _ _ _ _ _ _ _ hpty hdef (by intro _ _ _ h; cases h) (by intro _ _ _ _ _ h; cases h),
                TyApp.evalAliasDepthLe_traitType_other _ _ _ _ _ _ _ _ hpty hdef (by intro _ _ _ h; cases h) (by intro _ _ _ _ _ h; cases h)]
      | Array elem _ =>
        cases sf with
        | zero =>
          rw [TyApp.evalAliasDepthLe_array_zero _ _ _ _ _ _ _ hpty,
            TyApp.evalAliasDepthLe_array_zero _ _ _ _ _ _ _ hpty]
        | succ sf' =>
          rw [TyApp.evalAliasDepthLe_array_succ _ _ _ _ _ _ _ _ hpty,
            TyApp.evalAliasDepthLe_array_succ _ _ _ _ _ _ _ _ hpty]
          exact evalAliasDepthLe_congr_adtC bundle hf k sf' _
      | Ref mutbl inner =>
        cases mutbl with
        | Immutable =>
          exact (TyApp.evalAliasDepthLe_ref_immutable bundle true id _ _ _ _ _ _ hpty).trans
            (TyApp.evalAliasDepthLe_ref_immutable bundle true id _ _ _ _ _ _ hpty).symm
        | Mutable =>
          cases sf with
          | zero =>
            rw [TyApp.evalAliasDepthLe_ref_mutable_zero _ _ _ _ _ _ _ hpty,
              TyApp.evalAliasDepthLe_ref_mutable_zero _ _ _ _ _ _ _ hpty]
          | succ sf' =>
            rw [TyApp.evalAliasDepthLe_ref_mutable_succ _ _ _ _ _ _ _ _ hpty,
              TyApp.evalAliasDepthLe_ref_mutable_succ _ _ _ _ _ _ _ _ hpty]
            exact evalAliasDepthLe_congr_adtC bundle hf k sf' _
      | Box inner _ =>
        cases sf with
        | zero =>
          rw [TyApp.evalAliasDepthLe_box_zero _ _ _ _ _ _ _ hpty,
            TyApp.evalAliasDepthLe_box_zero _ _ _ _ _ _ _ hpty]
        | succ sf' =>
          rw [TyApp.evalAliasDepthLe_box_succ _ _ _ _ _ _ _ _ hpty,
            TyApp.evalAliasDepthLe_box_succ _ _ _ _ _ _ _ _ hpty]
          exact evalAliasDepthLe_congr_adtC bundle hf k sf' _
      | Adt declId tArgs _ trArgs' =>
        cases hadt : findAdt? bundle declId with
        | error _ =>
          rw [TyApp.evalAliasDepthLe_adt_error _ _ _ _ _ _ _ _ hpty hadt,
            TyApp.evalAliasDepthLe_adt_error _ _ _ _ _ _ _ _ hpty hadt]
        | ok adt =>
          cases hkind : adt.kind with
          | Alias inner =>
            cases k with
            | zero =>
              rw [TyApp.evalAliasDepthLe_adt_alias_zero _ _ _ _ _ _ _ hpty hadt hkind,
                TyApp.evalAliasDepthLe_adt_alias_zero _ _ _ _ _ _ _ hpty hadt hkind]
            | succ k' =>
              rw [TyApp.evalAliasDepthLe_adt_alias_succ _ _ _ _ _ _ _ _ hpty hadt hkind,
                TyApp.evalAliasDepthLe_adt_alias_succ _ _ _ _ _ _ _ _ hpty hadt hkind]
              exact evalAliasDepthLe_congr_adtC bundle hf k' sf _
          | Struct _ | Enum _ | Union _ | Opaque =>
            have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun _ h => by rw [hkind] at h; cases h
            have hf12 : f₁ declId = f₂ declId := hf declId
            cases hac : f₂ declId with
            | some b =>
              have hac1 : f₁ declId = some b := hf12.trans hac
              cases b with
              | true =>
                cases sf with
                | zero =>
                  rw [TyApp.evalAliasDepthLe_adt_contractive_zero _ _ _ _ _ _ _ hpty hadt hnotAlias hac1,
                    TyApp.evalAliasDepthLe_adt_contractive_zero _ _ _ _ _ _ _ hpty hadt hnotAlias hac]
                | succ sf' =>
                  rw [TyApp.evalAliasDepthLe_adt_contractive_succ _ _ _ _ _ _ _ _ hpty hadt hnotAlias hac1,
                    TyApp.evalAliasDepthLe_adt_contractive_succ _ _ _ _ _ _ _ _ hpty hadt hnotAlias hac]
                  congr 1; funext s
                  exact evalAliasDepthLe_congr_adtC bundle hf k sf' s
              | false =>
                cases k with
                | zero =>
                  rw [TyApp.evalAliasDepthLe_adt_nonContractive_zero _ _ _ _ _ _ _ hpty hadt hnotAlias hac1,
                    TyApp.evalAliasDepthLe_adt_nonContractive_zero _ _ _ _ _ _ _ hpty hadt hnotAlias hac]
                | succ k' =>
                  rw [TyApp.evalAliasDepthLe_adt_nonContractive_succ _ _ _ _ _ _ _ _ hpty hadt hnotAlias hac1,
                    TyApp.evalAliasDepthLe_adt_nonContractive_succ _ _ _ _ _ _ _ _ hpty hadt hnotAlias hac]
                  congr 1; funext s
                  exact evalAliasDepthLe_congr_adtC bundle hf k' sf s
            | none =>
              have hac1 : f₁ declId = none := hf12.trans hac
              by_cases hbox : adt.isBox
              · cases ht0 : tArgs[0]? with
                | none =>
                  rw [TyApp.evalAliasDepthLe_adt_isBox_none _ _ _ _ _ _ _ _ hpty hadt hnotAlias hac1 hbox ht0,
                    TyApp.evalAliasDepthLe_adt_isBox_none _ _ _ _ _ _ _ _ hpty hadt hnotAlias hac hbox ht0]
                | some inner =>
                  cases sf with
                  | zero =>
                    rw [TyApp.evalAliasDepthLe_adt_isBox_zero _ _ _ _ _ _ _ hpty hadt hnotAlias hac1 hbox ht0,
                      TyApp.evalAliasDepthLe_adt_isBox_zero _ _ _ _ _ _ _ hpty hadt hnotAlias hac hbox ht0]
                  | succ sf' =>
                    rw [TyApp.evalAliasDepthLe_adt_isBox_succ _ _ _ _ _ _ _ _ hpty hadt hnotAlias hac1 hbox ht0,
                      TyApp.evalAliasDepthLe_adt_isBox_succ _ _ _ _ _ _ _ _ hpty hadt hnotAlias hac hbox ht0]
                    exact evalAliasDepthLe_congr_adtC bundle hf k sf' _
              · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
                · rw [TyApp.evalAliasDepthLe_adt_unsafeCellOrPinned _ _ _ _ _ _ _ _ hpty hadt hnotAlias hac1 hboxf hucp,
                    TyApp.evalAliasDepthLe_adt_unsafeCellOrPinned _ _ _ _ _ _ _ _ hpty hadt hnotAlias hac hboxf hucp]
                · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                  cases hk2 : adt.kind with
                  | Alias inner => exact absurd hk2 (hnotAlias inner)
                  | Struct fields =>
                    cases sf with
                    | zero =>
                      rw [TyApp.evalAliasDepthLe_adt_struct_zero _ _ _ _ _ _ _ hpty hadt hk2 hac1 hboxf hucpf,
                        TyApp.evalAliasDepthLe_adt_struct_zero _ _ _ _ _ _ _ hpty hadt hk2 hac hboxf hucpf]
                    | succ sf' =>
                      rw [TyApp.evalAliasDepthLe_adt_struct_succ _ _ _ _ _ _ _ _ hpty hadt hk2 hac1 hboxf hucpf,
                        TyApp.evalAliasDepthLe_adt_struct_succ _ _ _ _ _ _ _ _ hpty hadt hk2 hac hboxf hucpf]
                      congr 1; funext fid
                      exact evalAliasDepthLe_congr_adtC bundle hf k sf' _
                  | Enum variants =>
                    cases sf with
                    | zero =>
                      rw [TyApp.evalAliasDepthLe_adt_enum_zero _ _ _ _ _ _ _ hpty hadt hk2 hac1 hboxf hucpf,
                        TyApp.evalAliasDepthLe_adt_enum_zero _ _ _ _ _ _ _ hpty hadt hk2 hac hboxf hucpf]
                    | succ sf' =>
                      rw [TyApp.evalAliasDepthLe_adt_enum_succ _ _ _ _ _ _ _ _ hpty hadt hk2 hac1 hboxf hucpf,
                        TyApp.evalAliasDepthLe_adt_enum_succ _ _ _ _ _ _ _ _ hpty hadt hk2 hac hboxf hucpf]
                      congr 1; funext ⟨_, _, vFields⟩; dsimp only
                      congr 1; funext fid
                      exact evalAliasDepthLe_congr_adtC bundle hf k sf' _
                  | Union fields =>
                    rw [TyApp.evalAliasDepthLe_adt_union _ _ _ _ _ _ _ _ hpty hadt hk2 hac1 hboxf,
                      TyApp.evalAliasDepthLe_adt_union _ _ _ _ _ _ _ _ hpty hadt hk2 hac hboxf]
                  | Opaque =>
                    rw [TyApp.evalAliasDepthLe_adt_opaque _ _ _ _ _ _ _ _ hpty hadt hk2 hac1 hboxf,
                      TyApp.evalAliasDepthLe_adt_opaque _ _ _ _ _ _ _ _ hpty hadt hk2 hac hboxf]
      | Int _ _ | Bool | Char | RawByte | Str | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _
      | Never | PtrMetadata _ | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
        unfold TyApp.evalAliasDepthLe; rw [hpty]
termination_by k sf t => (k, sf, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; change _ < _;
        (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.polyNoTrees.sizeOf_spec]); omega)

/-- Joint monotonicity of `TyApp.evalAliasDepthLe` in `(k, structFuel)`. -/
theorem TyApp.evalAliasDepthLe_mono (bundle : PolyBundle) (adtC : Nat → Option Bool) :
    ∀ (k₁ k₂ sf₁ sf₂ : Nat) (t : TyApp),
      k₁ ≤ k₂ →
      sf₁ ≤ sf₂ →
      TyApp.evalAliasDepthLe bundle t k₁ adtC sf₁ = true →
      TyApp.evalAliasDepthLe bundle t k₂ adtC sf₂ = true
  | _, _, _, _, .base _, _, _, _ => by simp
  | _, _, _, _, .assoc _ _, _, _, _ => by simp
  | k₁, k₂, sf₁, sf₂, .poly id tyApps cArgs trArgs, hleK, hleSf, h
  | k₁, k₂, sf₁, sf₂, .polyNoTrees id tyApps cArgs trArgs, hleK, hleSf, h => by
    try (rw [TyApp.evalAliasDepthLe_polyNoTrees] at h ⊢)
    cases hpty : getPolyTy? bundle id with
    | error _ => exact TyApp.evalAliasDepthLe_error bundle true id _ _ _ _ _ _ hpty
    | ok pty =>
      cases pty with
      | Pattern baseId _ =>
        cases k₁ with
        | zero => rw [TyApp.evalAliasDepthLe_pattern_zero _ _ _ _ _ _ _ hpty] at h; cases h
        | succ k₁' =>
          cases k₂ with
          | zero => omega
          | succ k₂' =>
            rw [TyApp.evalAliasDepthLe_pattern_succ _ _ _ _ _ _ _ _ hpty] at h ⊢
            exact evalAliasDepthLe_mono bundle adtC k₁' k₂' sf₁ sf₂ _ (by omega) hleSf h
      | TypeVar depth vid =>
        rw [TyApp.evalAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty] at h ⊢
        by_cases hd : (depth == 0) = true
        · simp only [hd, ↓reduceIte] at h ⊢
          cases harg : tyApps[vid]? with
          | none => rfl
          | some a =>
            have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
            simp only [harg] at h ⊢
            exact evalAliasDepthLe_mono bundle adtC k₁ k₂ sf₁ sf₂ a hleK hleSf h
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        cases k₁ with
        | zero => rw [TyApp.evalAliasDepthLe_traitType_zero _ _ _ _ _ _ _ hpty] at h; cases h
        | succ k₁' =>
          cases k₂ with
          | zero => omega
          | succ k₂' =>
            cases hdef : getTraitRefDef? bundle trId with
            | error _ => exact TyApp.evalAliasDepthLe_traitType_error _ _ _ _ _ _ _ _ hpty hdef
            | ok trd =>
              cases trd
              · rename_i implId traitId tArgs cArgs' trArgs'
                cases hfi : findTraitImpl? bundle implId with
                | error _ => exact TyApp.evalAliasDepthLe_traitType_impl_error _ _ _ _ _ _ _ _ hpty hdef hfi
                | ok timpl =>
                  cases hft : timpl.types.find? (·.1 == assocId) with
                  | none => exact TyApp.evalAliasDepthLe_traitType_impl_none _ _ _ _ _ _ _ _ hpty hdef hfi hft
                  | some p =>
                    rw [TyApp.evalAliasDepthLe_traitType_impl_some _ _ _ _ _ _ _ _ hpty hdef hfi hft] at h ⊢
                    exact evalAliasDepthLe_mono bundle adtC k₁' k₂' sf₁ sf₂ _ (by omega) hleSf h
              · rename_i depth c traitId
                rw [TyApp.evalAliasDepthLe_traitType_clause _ _ _ _ _ _ _ _ hpty hdef] at h ⊢
                by_cases hc : (depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty) = true
                · simp only [hc, ↓reduceIte] at h ⊢
                  cases hta : trArgs[c]? with
                  | none => rfl
                  | some ta =>
                    rw [hta] at h
                    cases ta with
                    | clause _ => rfl
                    | concrete _ assocTys =>
                      dsimp only at h ⊢
                      cases hf : assocTys.find? (·.1 == assocId) with
                      | none => rfl
                      | some p =>
                        rw [hf] at h
                        exact evalAliasDepthLe_mono bundle adtC k₁' k₂' sf₁ sf₂ p.2 (by omega) hleSf h
                · simp only [hc, Bool.false_eq_true, ↓reduceIte]
              all_goals
                exact TyApp.evalAliasDepthLe_traitType_other _ _ _ _ _ _ _ _ hpty hdef
                  (by intro _ _ _ he; cases he) (by intro _ _ _ _ _ he; cases he)
      | Array elem _ =>
        cases sf₁ with
        | zero => rw [TyApp.evalAliasDepthLe_array_zero _ _ _ _ _ _ _ hpty] at h; cases h
        | succ sf₁' =>
          cases sf₂ with
          | zero => omega
          | succ sf₂' =>
            rw [TyApp.evalAliasDepthLe_array_succ _ _ _ _ _ _ _ _ hpty] at h ⊢
            exact evalAliasDepthLe_mono bundle adtC k₁ k₂ sf₁' sf₂' _ hleK (by omega) h
      | Ref mutbl inner =>
        cases mutbl with
        | Immutable => exact TyApp.evalAliasDepthLe_ref_immutable bundle true id _ _ _ _ _ _ hpty
        | Mutable =>
          cases sf₁ with
          | zero => rw [TyApp.evalAliasDepthLe_ref_mutable_zero _ _ _ _ _ _ _ hpty] at h; cases h
          | succ sf₁' =>
            cases sf₂ with
            | zero => omega
            | succ sf₂' =>
              rw [TyApp.evalAliasDepthLe_ref_mutable_succ _ _ _ _ _ _ _ _ hpty] at h ⊢
              exact evalAliasDepthLe_mono bundle adtC k₁ k₂ sf₁' sf₂' _ hleK (by omega) h
      | Box inner _ =>
        cases sf₁ with
        | zero => rw [TyApp.evalAliasDepthLe_box_zero _ _ _ _ _ _ _ hpty] at h; cases h
        | succ sf₁' =>
          cases sf₂ with
          | zero => omega
          | succ sf₂' =>
            rw [TyApp.evalAliasDepthLe_box_succ _ _ _ _ _ _ _ _ hpty] at h ⊢
            exact evalAliasDepthLe_mono bundle adtC k₁ k₂ sf₁' sf₂' _ hleK (by omega) h
      | Adt declId tArgs _ trArgs' =>
        cases hadt : findAdt? bundle declId with
        | error _ => exact TyApp.evalAliasDepthLe_adt_error _ _ _ _ _ _ _ _ hpty hadt
        | ok adt =>
          cases hkind : adt.kind with
          | Alias inner =>
            cases k₁ with
            | zero => rw [TyApp.evalAliasDepthLe_adt_alias_zero _ _ _ _ _ _ _ hpty hadt hkind] at h; cases h
            | succ k₁' =>
              cases k₂ with
              | zero => omega
              | succ k₂' =>
                rw [TyApp.evalAliasDepthLe_adt_alias_succ _ _ _ _ _ _ _ _ hpty hadt hkind] at h ⊢
                exact evalAliasDepthLe_mono bundle adtC k₁' k₂' sf₁ sf₂ _ (by omega) hleSf h
          | Struct _ | Enum _ | Union _ | Opaque =>
            have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun _ hk => by rw [hkind] at hk; cases hk
            cases hac : adtC declId with
            | some b =>
              cases b with
              | true =>
                cases sf₁ with
                | zero => rw [TyApp.evalAliasDepthLe_adt_contractive_zero _ _ _ _ _ _ _ hpty hadt hnotAlias hac] at h; cases h
                | succ sf₁' =>
                  cases sf₂ with
                  | zero => omega
                  | succ sf₂' =>
                    rw [TyApp.evalAliasDepthLe_adt_contractive_succ _ _ _ _ _ _ _ _ hpty hadt hnotAlias hac] at h ⊢
                    rw [List.all_eq_true] at h ⊢
                    intro s hs
                    exact evalAliasDepthLe_mono bundle adtC k₁ k₂ sf₁' sf₂' s hleK (by omega) (h s hs)
              | false =>
                cases k₁ with
                | zero => rw [TyApp.evalAliasDepthLe_adt_nonContractive_zero _ _ _ _ _ _ _ hpty hadt hnotAlias hac] at h; cases h
                | succ k₁' =>
                  cases k₂ with
                  | zero => omega
                  | succ k₂' =>
                    rw [TyApp.evalAliasDepthLe_adt_nonContractive_succ _ _ _ _ _ _ _ _ hpty hadt hnotAlias hac] at h ⊢
                    rw [List.all_eq_true] at h ⊢
                    intro s hs
                    exact evalAliasDepthLe_mono bundle adtC k₁' k₂' sf₁ sf₂ s (by omega) hleSf (h s hs)
            | none =>
              by_cases hbox : adt.isBox
              · cases ht0 : tArgs[0]? with
                | none => exact TyApp.evalAliasDepthLe_adt_isBox_none _ _ _ _ _ _ _ _ hpty hadt hnotAlias hac hbox ht0
                | some inner =>
                  cases sf₁ with
                  | zero => rw [TyApp.evalAliasDepthLe_adt_isBox_zero _ _ _ _ _ _ _ hpty hadt hnotAlias hac hbox ht0] at h; cases h
                  | succ sf₁' =>
                    cases sf₂ with
                    | zero => omega
                    | succ sf₂' =>
                      rw [TyApp.evalAliasDepthLe_adt_isBox_succ _ _ _ _ _ _ _ _ hpty hadt hnotAlias hac hbox ht0] at h ⊢
                      exact evalAliasDepthLe_mono bundle adtC k₁ k₂ sf₁' sf₂' _ hleK (by omega) h
              · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
                · exact TyApp.evalAliasDepthLe_adt_unsafeCellOrPinned _ _ _ _ _ _ _ _ hpty hadt hnotAlias hac hboxf hucp
                · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                  cases hk2 : adt.kind with
                  | Alias inner => exact absurd hk2 (hnotAlias inner)
                  | Struct fields =>
                    cases sf₁ with
                    | zero => rw [TyApp.evalAliasDepthLe_adt_struct_zero _ _ _ _ _ _ _ hpty hadt hk2 hac hboxf hucpf] at h; cases h
                    | succ sf₁' =>
                      cases sf₂ with
                      | zero => omega
                      | succ sf₂' =>
                        rw [TyApp.evalAliasDepthLe_adt_struct_succ _ _ _ _ _ _ _ _ hpty hadt hk2 hac hboxf hucpf] at h ⊢
                        rw [List.all_eq_true] at h ⊢
                        intro fid hfid
                        exact evalAliasDepthLe_mono bundle adtC k₁ k₂ sf₁' sf₂' _ hleK (by omega) (h fid hfid)
                  | Enum variants =>
                    cases sf₁ with
                    | zero => rw [TyApp.evalAliasDepthLe_adt_enum_zero _ _ _ _ _ _ _ hpty hadt hk2 hac hboxf hucpf] at h; cases h
                    | succ sf₁' =>
                      cases sf₂ with
                      | zero => omega
                      | succ sf₂' =>
                        rw [TyApp.evalAliasDepthLe_adt_enum_succ _ _ _ _ _ _ _ _ hpty hadt hk2 hac hboxf hucpf] at h ⊢
                        rw [List.all_eq_true] at h ⊢
                        intro x hx; rw [List.all_eq_true]
                        intro fid hfid
                        exact evalAliasDepthLe_mono bundle adtC k₁ k₂ sf₁' sf₂' _ hleK (by omega) (List.all_eq_true.mp (h x hx) fid hfid)
                  | Union fields => exact TyApp.evalAliasDepthLe_adt_union _ _ _ _ _ _ _ _ hpty hadt hk2 hac hboxf
                  | Opaque => exact TyApp.evalAliasDepthLe_adt_opaque _ _ _ _ _ _ _ _ hpty hadt hk2 hac hboxf
      | Int _ _ | Bool | Char | RawByte | Str | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _
      | Never | PtrMetadata _ | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
        unfold TyApp.evalAliasDepthLe; rw [hpty]
termination_by k₁ _ sf₁ _ t => (k₁, sf₁, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; change _ < _;
        (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.polyNoTrees.sizeOf_spec]); omega)

theorem TyApp.evalAliasDepthLe_mono_k (bundle : PolyBundle) (adtC : Nat → Option Bool)
    (k₁ k₂ sf : Nat) (t : TyApp) (hle : k₁ ≤ k₂)
    (h : TyApp.evalAliasDepthLe bundle t k₁ adtC sf = true) :
    TyApp.evalAliasDepthLe bundle t k₂ adtC sf = true :=
  TyApp.evalAliasDepthLe_mono bundle adtC k₁ k₂ sf sf t hle (Nat.le_refl sf) h

theorem TyApp.evalAliasDepthLe_mono_sf (bundle : PolyBundle) (adtC : Nat → Option Bool)
    (k sf₁ sf₂ : Nat) (t : TyApp) (hle : sf₁ ≤ sf₂)
    (h : TyApp.evalAliasDepthLe bundle t k adtC sf₁ = true) :
    TyApp.evalAliasDepthLe bundle t k adtC sf₂ = true :=
  TyApp.evalAliasDepthLe_mono bundle adtC k k sf₁ sf₂ t (Nat.le_refl k) hle h

end EvalAliasDepthMono

/-! ## 3. Negative Regression for `P2-A(c)` and Positive Contrasts -/

section BoxRecursiveRegression

/-- Minimal `PolyBundle` witnessing the `P2-A(c)` exclusion:
    - `0`: `TypeVar 0 0` (`T`)
    - `1`: `Adt 0 [0] [] []` (`List<T>`)
    - `2`: `Box 1 none` (`Box<List<T>>`)
    - `3`: `Ref .Immutable 1` (`&List<T>`)
    - `4`: `Adt 1 [0] [] []` (`Pair<T>`, non-recursive struct `{ first: T, second: T }`) -/
def boxRecListBundle : PolyBundle :=
  { crateName := "box_rec_list_test"
    targetTriple := "x86_64-unknown-linux-gnu"
    targetPtrBytes := 8
    polyTypes := #[
      .TypeVar 0 0,
      .Adt 0 [0] [] [],
      .Box 1 none,
      .Ref .Immutable 1,
      .Adt 1 [0] [] []
    ]
    monoTypes := #[]
    traitRefs := #[]
    oracle := ⟨[]⟩
    adts := #[
      { id := 0
        name := "List"
        numTypeVars := 1
        numConstVars := 0
        numTraitClauses := 0
        isUnsafeCell := false
        isBox := false
        kind := .Enum [("Nil", 0, []), ("Cons", 1, [0, 2])] },
      { id := 1
        name := "Pair"
        numTypeVars := 1
        numConstVars := 0
        numTraitClauses := 0
        isUnsafeCell := false
        isBox := false
        kind := .Struct [0, 0] }
    ]
    traits := #[]
    traitImpls := #[]
    globals := #[]
    functions := #[]
    startFn := none }

private theorem boxRecListBundle_pty0 :
    getPolyTy? boxRecListBundle 0 = .ok (.TypeVar 0 0) := rfl

private theorem boxRecListBundle_pty1 :
    getPolyTy? boxRecListBundle 1 = .ok (.Adt 0 [0] [] []) := rfl

private theorem boxRecListBundle_pty2 :
    getPolyTy? boxRecListBundle 2 = .ok (.Box 1 none) := rfl

private theorem boxRecListBundle_pty3 :
    getPolyTy? boxRecListBundle 3 = .ok (.Ref .Immutable 1) := rfl

private theorem boxRecListBundle_pty4 :
    getPolyTy? boxRecListBundle 4 = .ok (.Adt 1 [0] [] []) := rfl

private theorem boxRecListBundle_adt0 :
    findAdt? boxRecListBundle 0 = .ok
      { id := 0, name := "List", numTypeVars := 1, numConstVars := 0, numTraitClauses := 0,
        isUnsafeCell := false, isBox := false, kind := .Enum [("Nil", 0, []), ("Cons", 1, [0, 2])] } := rfl

private theorem boxRecListBundle_adt1 :
    findAdt? boxRecListBundle 1 = .ok
      { id := 1, name := "Pair", numTypeVars := 1, numConstVars := 0, numTraitClauses := 0,
        isUnsafeCell := false, isBox := false, kind := .Struct [0, 0] } := rfl

private theorem evalAliasDepthLe_boxRecursiveList_gen :
    ∀ (sf k : Nat) (tArg : TyApp),
      TyApp.evalAliasDepthLe boxRecListBundle (.poly 1 [tArg] [] []) k (fun _ => none) sf = false
  | 0, _, _ =>
    TyApp.evalAliasDepthLe_adt_enum_zero boxRecListBundle 1 _ [] [] _ (fun _ => none)
      boxRecListBundle_pty1 boxRecListBundle_adt0 rfl rfl rfl rfl
  | 1, k, tArg => by
    rw [TyApp.evalAliasDepthLe_adt_enum_succ boxRecListBundle 1 [tArg] [] [] k (fun _ => none) 0
      boxRecListBundle_pty1 boxRecListBundle_adt0 rfl rfl rfl rfl]
    simp only [List.all_cons, List.all_nil, List.map_cons, List.map_nil, Bool.and_true, Bool.true_and]
    rw [TyApp.evalAliasDepthLe_box_zero boxRecListBundle 2 _ [] [] k (fun _ => none) boxRecListBundle_pty2]
    exact Bool.and_false _
  | sf'' + 2, k, tArg => by
    rw [TyApp.evalAliasDepthLe_adt_enum_succ boxRecListBundle 1 [tArg] [] [] k (fun _ => none) (sf'' + 1)
      boxRecListBundle_pty1 boxRecListBundle_adt0 rfl rfl rfl rfl]
    simp only [List.all_cons, List.all_nil, List.map_cons, List.map_nil, Bool.and_true, Bool.true_and]
    rw [TyApp.evalAliasDepthLe_box_succ boxRecListBundle 2 _ [] [] k (fun _ => none) sf'' boxRecListBundle_pty2]
    rw [evalAliasDepthLe_boxRecursiveList_gen sf'' k (.poly 0 [tArg] [] [])]
    exact Bool.and_false _

/-- Negative regression theorem (`P2-A(c)`): `TyApp.evalAliasDepthLe` returns `false` for all
    `k` and `sf` on `enum List<T> { Nil, Cons(T, Box<List<T>>) }` when `adtC` has no custom entry. -/
theorem evalAliasDepthLe_boxRecursiveList_false (k sf : Nat) :
    TyApp.evalAliasDepthLe boxRecListBundle (.poly 1 [.base 0] [] []) k (fun _ => none) sf = false :=
  evalAliasDepthLe_boxRecursiveList_gen sf k (.base 0)

/-- Positive contrast (`P3-1`): `&List<T>` (`Ref .Immutable`) evaluates to `true` for all
    `k` and `sf`, discharged directly via `TyApp.evalAliasDepthLe_ref_immutable`. -/
theorem evalAliasDepthLe_sharedRefList_true (k sf : Nat) :
    TyApp.evalAliasDepthLe boxRecListBundle (.poly 3 [.base 0] [] []) k (fun _ => none) sf = true :=
  TyApp.evalAliasDepthLe_ref_immutable boxRecListBundle true 3 [.base 0] [] [] k (fun _ => none) sf
    boxRecListBundle_pty3

/-- Positive contrast (`P3-1`): non-recursive `Pair<T>` evaluates to `true` for all `k` and
    `sf ≥ 1`, discharged via the per-constructor `evalAliasDepthLe` equation lemmas. -/
theorem evalAliasDepthLe_pairStruct_true (k sf' : Nat) :
    TyApp.evalAliasDepthLe boxRecListBundle (.poly 4 [.base 0] [] []) k (fun _ => none) (sf' + 1) = true := by
  rw [TyApp.evalAliasDepthLe_adt_struct_succ boxRecListBundle 4 [.base 0] [] [] k (fun _ => none) sf'
    boxRecListBundle_pty4 boxRecListBundle_adt1 rfl rfl rfl rfl]
  simp only [List.all_cons, List.all_nil, List.map_cons, List.map_nil, Bool.and_true]
  rw [TyApp.evalAliasDepthLe_typeVar_some boxRecListBundle 0 _ [] [] k (fun _ => none) sf'
    boxRecListBundle_pty0 rfl rfl]
  rw [TyApp.evalAliasDepthLe_typeVar_some boxRecListBundle 0 _ [] [] k (fun _ => none) sf'
    boxRecListBundle_pty0 rfl rfl]
  rw [TyApp.evalAliasDepthLe_base]

end BoxRecursiveRegression

end LLBC
