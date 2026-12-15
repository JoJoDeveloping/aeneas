import Proofs.LLBC.ValOwnFix

/-!
# Alias / Pattern / Structural Fuel Independence for `evalTyAppPreds`

Companion module to `Proofs/LLBC/ValOwnFix.lean` proving independence of
`concretizesApp`, `evalOwnNoAddr`, `evalOwnPlace`, `evalShrPlace`, and `evalStepFuel`
from `aliasFuel` whenever `TyApp.aliasDepthLe` bounds the alias/pattern/trait-projection/
non-contractive-ADT depth by `k ≤ af` (for arbitrary `{k structFuel : Nat}`).
-/

namespace LLBC

local stepindex Nat

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly

section AliasFuelIndependence

section Helpers

private theorem TyApp.aliasDepthLe_pattern_zero (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    {baseId : PolyTyId} {pat : Option PrimPattern}
    (hpty : getPolyTy? bundle id = .ok (.Pattern baseId pat)) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) 0 adtIsContractive? structFuel = false := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]

private theorem TyApp.aliasDepthLe_pattern_succ (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    {baseId : PolyTyId} {pat : Option PrimPattern}
    (hpty : getPolyTy? bundle id = .ok (.Pattern baseId pat)) (k' : Nat) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) (k' + 1) adtIsContractive? structFuel =
      TyApp.aliasDepthLe bundle (.poly baseId tyApps cArgs trArgs) k' adtIsContractive? structFuel := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]

private theorem TyApp.aliasDepthLe_typeVar_some (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) {depth vid : Nat}
    (hpty : getPolyTy? bundle id = .ok (.TypeVar depth vid))
    (hd : (depth == 0) = true) {a : TyApp} (harg : tyApps[vid]? = some a) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtIsContractive? structFuel =
      TyApp.aliasDepthLe bundle a k adtIsContractive? structFuel := by
  rw [TyApp.aliasDepthLe_typeVar bundle id tyApps cArgs trArgs k adtIsContractive? structFuel depth vid hpty]
  simp only [hd, ↓reduceIte, harg]

private theorem TyApp.aliasDepthLe_traitType_zero (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    (hpty : getPolyTy? bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs)) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) 0 adtIsContractive? structFuel = false := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]

private theorem TyApp.aliasDepthLe_traitType_resolve {T : Type} [Target T]
    (bundle : PolyBundle) (adtIsContractive? : Nat → Option Bool) (structFuel : Nat)
    (id : PolyTyId) (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    (nst : Bool) {k' : Nat} {a : TyApp}
    (hpty : getPolyTy? bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs))
    (hdepth : TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) (k' + 1) adtIsContractive? structFuel = true)
    (hres : resolveTraitTypeApp? T bundle rTys tyApps cArgs rTrs trArgs
      trId assocId extraTys extraConsts extraTrs nst = some a) :
    TyApp.aliasDepthLe bundle a k' adtIsContractive? structFuel = true := by
  unfold resolveTraitTypeApp? at hres
  conv at hdepth => lhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only
  cases hdef : getTraitRefDef? bundle trId with
  | error _ => rw [hdef] at hres; cases hres
  | ok trd =>
    rw [hdef] at hres hdepth
    cases trd
    · rename_i implId _ tArgs cArgs' trArgs'
      dsimp only at hres hdepth
      cases hfi : findTraitImpl? bundle implId with
      | error _ => rw [hfi] at hres; cases hres
      | ok timpl =>
        rw [hfi] at hres hdepth
        cases hct : resolveConstsAndTraits T bundle
            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
            (cArgs' ++ extraConsts) (trArgs' ++ extraTrs) 63 with
        | error _ => rw [hct] at hres; cases hres
        | ok cr =>
          rcases cr with ⟨mConsts', rTraits'⟩
          rw [hct] at hres
          dsimp only at hres hdepth
          cases hft : timpl.types.find? (·.1 == assocId) with
          | none => rw [hft] at hres; cases hres
          | some p =>
            rw [hft] at hres hdepth
            simp only [Option.some.injEq] at hres
            subst hres
            dsimp only at hdepth
            obtain ⟨hlen, hinv⟩ := resolveConstsAndTraits_traitRefs_inv hct
            have htr := buildTraitArgs_stripMeta_eq_synth (T := T) bundle
              { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
              tyApps cArgs trArgs (trArgs' ++ extraTrs) rTraits' 63 hlen hinv
            have hshape :
                (TyApp.polyWith nst p.2
                  ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                  mConsts'
                  (buildTraitArgs bundle tyApps cArgs trArgs (trArgs' ++ extraTrs) rTraits')).stripMeta =
                (TyApp.poly p.2
                  ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                  []
                  ((trArgs' ++ extraTrs).map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs))).stripMeta := by
              simp only [TyApp.stripMeta_polyWith, TyApp.stripMeta_poly, List.map_map] at htr ⊢
              rw [htr]
            rw [TyApp.aliasDepthLe_congr_shape bundle adtIsContractive? k' structFuel hshape]
            exact hdepth
    · rename_i depth c _
      dsimp only at hres hdepth
      by_cases hcond : (depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty) = true
      · simp only [hcond, ↓reduceIte] at hres hdepth
        cases hta : trArgs[c]? with
        | none => rw [hta] at hres; cases hres
        | some ta =>
          rw [hta] at hres hdepth
          cases ta with
          | clause c' =>
            simp only [Option.some.injEq] at hres
            subst hres
            exact TyApp.aliasDepthLe_assoc bundle c' assocId k' adtIsContractive? structFuel
          | concrete _ assocTys =>
            dsimp only at hres hdepth
            cases hf : assocTys.find? (·.1 == assocId) with
            | none => rw [hf] at hres; cases hres
            | some p =>
              rw [hf] at hres hdepth
              simp only [Option.map_some, Option.some.injEq] at hres
              subst hres
              rw [TyApp.aliasDepthLe_withNst]
              exact hdepth
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hres; cases hres
    all_goals (simp only at hres; cases hres)

private theorem TyApp.aliasDepthLe_array_zero (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    {elem : PolyTyId} {count : PolyConst}
    (hpty : getPolyTy? bundle id = .ok (.Array elem count)) (k : Nat) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtIsContractive? 0 = false := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]

private theorem TyApp.aliasDepthLe_array_succ (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    {elem : PolyTyId} {count : PolyConst}
    (hpty : getPolyTy? bundle id = .ok (.Array elem count)) (k sf' : Nat) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtIsContractive? (sf' + 1) =
      TyApp.aliasDepthLe bundle (.poly elem tyApps cArgs trArgs) k adtIsContractive? sf' := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]

private theorem TyApp.aliasDepthLe_adt_alias_zero (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    {declId : Nat} {tArgs : List PolyTyId} {cs : List PolyConst} {trs : List TraitRefId}
    {adt : PolyAdtDecl} {inner : PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cs trs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hkind : adt.kind = .Alias inner) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) 0 adtIsContractive? structFuel = false := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only; rw [hkind]

private theorem TyApp.aliasDepthLe_adt_alias_succ (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    {declId : Nat} {tArgs : List PolyTyId} {cs : List PolyConst} {trs : List TraitRefId}
    {adt : PolyAdtDecl} {inner : PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cs trs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hkind : adt.kind = .Alias inner) (k' : Nat) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) (k' + 1) adtIsContractive? structFuel =
      TyApp.aliasDepthLe bundle
        (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs trArgs) []
          (trs.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
        k' adtIsContractive? structFuel := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only; rw [hkind]

private theorem TyApp.aliasDepthLe_adt_nonContractive_zero (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    {declId : Nat} {tArgs : List PolyTyId} {cs : List PolyConst} {trs : List TraitRefId}
    {adt : PolyAdtDecl}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cs trs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hnc : adtIsContractive? declId = some false) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) 0 adtIsContractive? structFuel = false := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  cases hk : adt.kind with
  | Alias inner => exact absurd hk (hnotAlias inner)
  | Struct _ | Enum _ | Union _ | Opaque => dsimp only; rw [hnc]

private theorem TyApp.aliasDepthLe_adt_nonContractive_succ (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    {declId : Nat} {tArgs : List PolyTyId} {cs : List PolyConst} {trs : List TraitRefId}
    {adt : PolyAdtDecl}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cs trs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hnc : adtIsContractive? declId = some false) (k' : Nat) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) (k' + 1) adtIsContractive? structFuel =
      (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs).all
        (fun s => TyApp.aliasDepthLe bundle s k' adtIsContractive? structFuel) := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  cases hk : adt.kind with
  | Alias inner => exact absurd hk (hnotAlias inner)
  | Struct _ | Enum _ | Union _ | Opaque => dsimp only; rw [hnc]

private theorem TyApp.aliasDepthLe_adt_struct_zero (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    {declId : Nat} {tArgs : List PolyTyId} {cs : List PolyConst} {trs : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cs trs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hkind : adt.kind = .Struct fields)
    (hnone : adtIsContractive? declId = none)
    (hbox : adt.isBox = false)
    (hucp : (adt.isUnsafeCell || adt.isUnsafePinned) = false) (k : Nat) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtIsContractive? 0 = false := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  rw [hkind]; dsimp only; rw [hnone]; simp [hbox, hucp]

private theorem TyApp.aliasDepthLe_adt_struct_succ (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    {declId : Nat} {tArgs : List PolyTyId} {cs : List PolyConst} {trs : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cs trs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hkind : adt.kind = .Struct fields)
    (hnone : adtIsContractive? declId = none)
    (hbox : adt.isBox = false)
    (hucp : (adt.isUnsafeCell || adt.isUnsafePinned) = false) (k sf' : Nat) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtIsContractive? (sf' + 1) =
      fields.all (fun fid =>
        TyApp.aliasDepthLe bundle
          (.poly fid (tArgs.map fun tid => .poly tid tyApps cArgs trArgs) []
            (trs.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
          k adtIsContractive? sf') := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  rw [hkind]; dsimp only; rw [hnone]; simp [hbox, hucp]

private theorem TyApp.aliasDepthLe_adt_enum_zero (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    {declId : Nat} {tArgs : List PolyTyId} {cs : List PolyConst} {trs : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cs trs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hkind : adt.kind = .Enum variants)
    (hnone : adtIsContractive? declId = none)
    (hbox : adt.isBox = false)
    (hucp : (adt.isUnsafeCell || adt.isUnsafePinned) = false) (k : Nat) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtIsContractive? 0 = false := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  rw [hkind]; dsimp only; rw [hnone]; simp [hbox, hucp]

private theorem TyApp.aliasDepthLe_adt_enum_succ (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    {declId : Nat} {tArgs : List PolyTyId} {cs : List PolyConst} {trs : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cs trs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hkind : adt.kind = .Enum variants)
    (hnone : adtIsContractive? declId = none)
    (hbox : adt.isBox = false)
    (hucp : (adt.isUnsafeCell || adt.isUnsafePinned) = false) (k sf' : Nat) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtIsContractive? (sf' + 1) =
      variants.all (fun (_, _, vFields) =>
        vFields.all (fun fid =>
          TyApp.aliasDepthLe bundle
            (.poly fid (tArgs.map fun tid => .poly tid tyApps cArgs trArgs) []
              (trs.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
            k adtIsContractive? sf')) := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only
  rw [hkind]; dsimp only; rw [hnone]; simp [hbox, hucp]

private theorem TyApp.aliasDepthLe_adt_member_eq {T : Type} [Target T]
    (bundle : PolyBundle) (env : MonoEnv) (adt : PolyAdtDecl) (fid : PolyTyId)
    (tArgs : List PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (cArgs' : List PolyConst) (trArgs' : List TraitRefId)
    (mConsts' : List Int) (rTraits' : List ResolvedTraitRef)
    (k : Nat) (adtIsContractive? : Nat → Option Bool) (structFuel : Nat)
    (nst₁ nst₂ : Bool)
    (hct : resolveConstsAndTraits T bundle env cArgs' trArgs' 63 = .ok (mConsts', rTraits')) :
    TyApp.aliasDepthLe bundle
      (TyApp.polyWith nst₁ fid (mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs nst₂)
        mConsts' (buildTraitArgs bundle tyApps cArgs trArgs trArgs' rTraits'))
      k adtIsContractive? structFuel =
    TyApp.aliasDepthLe bundle
      (.poly fid (tArgs.map fun tid => .poly tid tyApps cArgs trArgs) []
        (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
      k adtIsContractive? structFuel := by
  obtain ⟨hlen, hinv⟩ := resolveConstsAndTraits_traitRefs_inv hct
  have htr := buildTraitArgs_stripMeta_eq_synth (T := T) bundle env tyApps cArgs trArgs
    trArgs' rTraits' 63 hlen hinv
  have hsub := TyApp.stripMeta_mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs nst₂
  apply TyApp.aliasDepthLe_congr_shape
  simp only [TyApp.stripMeta_polyWith, TyApp.stripMeta_poly, List.map_map] at htr hsub ⊢
  rw [hsub, htr]

private theorem TyApp.aliasDepthLe_adt_field_eq {T : Type} [Target T]
    (bundle : PolyBundle) (env : MonoEnv) (adt : PolyAdtDecl) (fid : PolyTyId)
    (tArgs : List PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (cArgs' : List PolyConst) (trArgs' : List TraitRefId)
    (mConsts' : List Int) (rTraits' : List ResolvedTraitRef)
    (k : Nat) (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) (nst : Bool)
    (hct : resolveConstsAndTraits T bundle env cArgs' trArgs' 63 = .ok (mConsts', rTraits')) :
    TyApp.aliasDepthLe bundle
      (.poly fid (mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs nst)
        mConsts' (buildTraitArgs bundle tyApps cArgs trArgs trArgs' rTraits'))
      k adtIsContractive? structFuel =
    TyApp.aliasDepthLe bundle
      (.poly fid (tArgs.map fun tid => .poly tid tyApps cArgs trArgs) []
        (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
      k adtIsContractive? structFuel :=
  TyApp.aliasDepthLe_adt_member_eq bundle env adt fid tArgs tyApps cArgs trArgs cArgs' trArgs'
    mConsts' rTraits' k adtIsContractive? structFuel true nst hct

private theorem TyApp.aliasDepthLe_mem_mkAdtSubApps (bundle : PolyBundle)
    (adt : PolyAdtDecl) (tArgs : List PolyTyId) (tyApps : List TyApp)
    (cArgs : List Int) (trArgs : List (TraitArg TyApp)) (k : Nat)
    (adtIsContractive? : Nat → Option Bool) (sf : Nat) (nst : Bool := true)
    (hall : ∀ s ∈ tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs,
      TyApp.aliasDepthLe bundle s k adtIsContractive? sf = true) :
    ∀ s ∈ mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs nst,
      TyApp.aliasDepthLe bundle s k adtIsContractive? sf = true := by
  intro s hs
  rw [List.mem_iff_getElem] at hs
  rcases hs with ⟨i, hi, rfl⟩
  have hi_t : i < tArgs.length := by simpa [mkAdtSubApps] using hi
  have hmem := hall (.poly tArgs[i] tyApps cArgs trArgs)
    (List.mem_map_of_mem (List.getElem_mem hi_t))
  simp only [mkAdtSubApps, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
    TyApp.aliasDepthLe_polyWith]
  exact hmem

end Helpers

section AliasFuelEq

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

mutual
  theorem concretizesPolyApp_aliasFuel_eq (κ : InstCtx T GF pc sem)
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp)) (v : LLBCVal) (mv : MrValue)
      {k structFuel af₁ af₂ : Nat}
      (hdepth : TyApp.aliasDepthLe pc.bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
      (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
      concretizesPolyApp κ nst id tyApps cArgs trArgs v mv af₁ =
        concretizesPolyApp κ nst id tyApps cArgs trArgs v mv af₂ := by
    unfold concretizesPolyApp
    cases TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ => rfl
    | ok rty =>
      cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => rfl
      | ok rTys =>
        cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => rfl
        | ok rTrs =>
          cases hpty : getPolyTy? pc.bundle id with
          | error _ => rfl
          | ok pty =>
            dsimp only
            rw [TyApp.aliasDepthLe_polyWith] at hdepth
            cases pty with
            | Pattern baseId _ =>
              dsimp only
              cases k with
              | zero =>
                rw [TyApp.aliasDepthLe_pattern_zero pc.bundle _ structFuel id tyApps cArgs trArgs hpty] at hdepth
                cases hdepth
              | succ k' =>
                rw [TyApp.aliasDepthLe_pattern_succ pc.bundle _ structFuel id tyApps cArgs trArgs hpty] at hdepth
                cases af₁ with
                | zero => omega
                | succ af₁' =>
                  cases af₂ with
                  | zero => omega
                  | succ af₂' =>
                    dsimp only
                    have ih := concretizesApp_aliasFuel_eq κ
                      (TyApp.polyWith nst baseId tyApps cArgs trArgs) v mv
                      (k := k') (structFuel := structFuel) (af₁ := af₁') (af₂ := af₂')
                      (by rw [TyApp.aliasDepthLe_polyWith]; exact hdepth) (by omega) (by omega)
                    rw [ih]
            | TypeVar depth vid =>
              dsimp only
              by_cases hd : (depth == 0) = true
              · simp only [hd, ↓reduceIte]
                cases harg : tyApps[vid]? with
                | none => rfl
                | some a =>
                  have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                    have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                    rw [TyApp.polyWith_sizeOf]; omega
                  rw [TyApp.aliasDepthLe_typeVar_some pc.bundle _ structFuel id tyApps cArgs trArgs k hpty hd harg] at hdepth
                  exact concretizesApp_aliasFuel_eq κ a v mv hdepth hle₁ hle₂
              · have hdf : (depth == 0) = false := Bool.eq_false_iff.mpr hd
                simp only [hdf, Bool.false_eq_true, ↓reduceIte]
            | TraitType trId assocId extraTys extraConsts extraTrs =>
              dsimp only
              cases k with
              | zero =>
                rw [TyApp.aliasDepthLe_traitType_zero pc.bundle _ structFuel id tyApps cArgs trArgs hpty] at hdepth
                cases hdepth
              | succ k' =>
                cases af₁ with
                | zero => omega
                | succ af₁' =>
                  cases af₂ with
                  | zero => omega
                  | succ af₂' =>
                    dsimp only
                    cases hresT : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                        trId assocId extraTys extraConsts extraTrs nst with
                    | none => rfl
                    | some a =>
                      dsimp only
                      have haDepth := TyApp.aliasDepthLe_traitType_resolve pc.bundle _ structFuel
                        id rTys tyApps cArgs rTrs trArgs nst hpty hdepth hresT
                      have ih := concretizesApp_aliasFuel_eq κ a v mv
                        (k := k') (structFuel := structFuel) (af₁ := af₁') (af₂ := af₂')
                        haDepth (by omega) (by omega)
                      rw [ih]
            | Array elem _ =>
              dsimp only
              cases structFuel with
              | zero =>
                rw [TyApp.aliasDepthLe_array_zero pc.bundle _ id tyApps cArgs trArgs hpty] at hdepth
                cases hdepth
              | succ sf' =>
                rw [TyApp.aliasDepthLe_array_succ pc.bundle _ id tyApps cArgs trArgs hpty] at hdepth
                cases rty.ty with
                | Array _ _ =>
                  cases v with
                  | array vs =>
                    cases mv with
                    | Tuple mvs =>
                      dsimp only
                      have hlist := concretizesList_aliasFuel_eq κ
                        (List.replicate vs.length (TyApp.polyWith nst elem tyApps cArgs trArgs)) vs mvs
                        (k := k) (structFuel := sf') (af₁ := af₁) (af₂ := af₂)
                        (fun u hu => by
                          rw [List.mem_replicate] at hu
                          rw [hu.2, TyApp.aliasDepthLe_polyWith]; exact hdepth)
                        hle₁ hle₂
                      rw [hlist]
                    | _ => rfl
                  | _ => rfl
                | _ => rfl
            | Adt declId tArgs cArgs' trArgs' =>
              dsimp only
              cases hadt : findAdt? pc.bundle declId with
              | error _ => rfl
              | ok adt =>
                cases hct : resolveConstsAndTraits T pc.bundle
                    { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
                | error _ => rfl
                | ok cr =>
                  rcases cr with ⟨mConsts', rTraits'⟩
                  dsimp only
                  by_cases hal : ∃ inner, adt.kind = .Alias inner
                  · rcases hal with ⟨inner, hkind⟩
                    simp only [hkind]
                    cases k with
                    | zero =>
                      rw [TyApp.aliasDepthLe_adt_alias_zero pc.bundle _ structFuel id tyApps cArgs trArgs hpty hadt hkind] at hdepth
                      cases hdepth
                    | succ k' =>
                      rw [TyApp.aliasDepthLe_adt_alias_succ pc.bundle _ structFuel id tyApps cArgs trArgs hpty hadt hkind] at hdepth
                      cases af₁ with
                      | zero => omega
                      | succ af₁' =>
                        cases af₂ with
                        | zero => omega
                        | succ af₂' =>
                          rw [← TyApp.aliasDepthLe_adt_member_eq pc.bundle
                            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                            adt inner tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                            k' (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel nst nst hct] at hdepth
                          have ih := concretizesApp_aliasFuel_eq κ
                            (TyApp.polyWith nst inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                              mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                            v mv (k := k') (structFuel := structFuel) (af₁ := af₁') (af₂ := af₂')
                            hdepth (by omega) (by omega)
                          dsimp only
                          rw [ih]
                  · have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun inner h => hal ⟨inner, h⟩
                    have hsome : ∀ (entry : SemAdtEntry T GF pc) (af₁ af₂ : Nat),
                        k ≤ af₁ → k ≤ af₂ → sem.adtEnv declId = some entry →
                        (match TyApp.resolveList? T pc κ
                            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true 64 with
                        | .ok rSub =>
                          if entry.isContractive then
                            iprop(□ entry.concretizesOfTys rSub mConsts' rty v mv ∗ val_valid T pc.env mv rty.ty)
                          else
                            match af₁ with
                            | 0 => iprop(⌜False⌝)
                            | af₁' + 1 =>
                              iprop(□ entry.concretizes
                                  ((rSub.zip (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)).map
                                    fun (r, s) => (r, fun v' mv' => concretizesApp κ s v' mv' af₁'))
                                  mConsts' rty v mv ∗
                                val_valid T pc.env mv rty.ty)
                        | .error _ => iprop(⌜False⌝)) =
                        (match TyApp.resolveList? T pc κ
                            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true 64 with
                        | .ok rSub =>
                          if entry.isContractive then
                            iprop(□ entry.concretizesOfTys rSub mConsts' rty v mv ∗ val_valid T pc.env mv rty.ty)
                          else
                            match af₂ with
                            | 0 => iprop(⌜False⌝)
                            | af₂' + 1 =>
                              iprop(□ entry.concretizes
                                  ((rSub.zip (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)).map
                                    fun (r, s) => (r, fun v' mv' => concretizesApp κ s v' mv' af₂'))
                                  mConsts' rty v mv ∗
                                val_valid T pc.env mv rty.ty)
                        | .error _ => iprop(⌜False⌝)) := by
                      intro entry af₁ af₂ hle₁ hle₂ he
                      cases TyApp.resolveList? T pc κ (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true 64 with
                      | error _ => rfl
                      | ok rSub =>
                        dsimp only
                        by_cases hc : entry.isContractive = true
                        · simp only [hc, ↓reduceIte]
                        · have hcf : entry.isContractive = false := Bool.eq_false_iff.mpr hc
                          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
                          have hnc : (fun id => (sem.adtEnv id).map (·.isContractive)) declId = some false := by
                            simp [he, hcf]
                          cases k with
                          | zero =>
                            rw [TyApp.aliasDepthLe_adt_nonContractive_zero pc.bundle _ structFuel id tyApps cArgs trArgs hpty hadt hnotAlias hnc] at hdepth
                            cases hdepth
                          | succ k' =>
                            rw [TyApp.aliasDepthLe_adt_nonContractive_succ pc.bundle _ structFuel id tyApps cArgs trArgs hpty hadt hnotAlias hnc] at hdepth
                            rw [List.all_eq_true] at hdepth
                            have hsubDepth := TyApp.aliasDepthLe_mem_mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs k' _ structFuel nst hdepth
                            cases af₁ with
                            | zero => omega
                            | succ af₁' =>
                              cases af₂ with
                              | zero => omega
                              | succ af₂' =>
                                dsimp only
                                have hmap :
                                    (rSub.zip (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)).map
                                      (fun x => (x.1, fun v' mv' => concretizesApp κ x.2 v' mv' af₁')) =
                                    (rSub.zip (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)).map
                                      (fun x => (x.1, fun v' mv' => concretizesApp κ x.2 v' mv' af₂')) := by
                                  apply List.map_congr_left
                                  intro p hp
                                  have hs : p.2 ∈ mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst :=
                                    (List.of_mem_zip hp).2
                                  congr 1; funext v' mv'
                                  exact concretizesApp_aliasFuel_eq κ p.2 v' mv'
                                    (k := k') (structFuel := structFuel) (af₁ := af₁') (af₂ := af₂')
                                    (hsubDepth p.2 hs) (by omega) (by omega)
                                rw [hmap]
                    cases hkind : adt.kind with
                    | Alias inner => exact absurd hkind (hnotAlias inner)
                    | Struct fields =>
                      dsimp only
                      cases he : sem.adtEnv declId with
                      | some entry => dsimp only; exact hsome entry af₁ af₂ hle₁ hle₂ he
                      | none =>
                        have hnone : (fun id => (sem.adtEnv id).map (·.isContractive)) declId = none := by simp [he]
                        by_cases hbox : adt.isBox
                        · simp only [hbox, ↓reduceIte]
                        · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                          simp only [hboxf, Bool.false_eq_true, ↓reduceIte]
                          by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
                          · simp only [hucp, ↓reduceIte]
                          · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                            simp only [hucpf, Bool.false_eq_true, ↓reduceIte]
                            cases structFuel with
                            | zero =>
                              rw [TyApp.aliasDepthLe_adt_struct_zero pc.bundle _ id tyApps cArgs trArgs hpty hadt hkind hnone hboxf hucpf] at hdepth
                              cases hdepth
                            | succ sf' =>
                              rw [TyApp.aliasDepthLe_adt_struct_succ pc.bundle _ id tyApps cArgs trArgs hpty hadt hkind hnone hboxf hucpf] at hdepth
                              rw [List.all_eq_true] at hdepth
                              cases rty.ty with
                              | Tuple _ _ tail =>
                                cases tail with
                                | some _ => rfl
                                | none =>
                                  cases v with
                                  | tuple vs =>
                                    cases mv with
                                    | Tuple mvs =>
                                      dsimp only
                                      have hlist := concretizesList_aliasFuel_eq κ
                                        (fields.map (fun fid => .poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                          mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))
                                        vs mvs (k := k) (structFuel := sf') (af₁ := af₁) (af₂ := af₂)
                                        (fun u hu => by
                                          simp only [List.mem_map] at hu
                                          rcases hu with ⟨fid, hfid, rfl⟩
                                          rw [TyApp.aliasDepthLe_adt_field_eq pc.bundle
                                            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                                            adt fid tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                                            k _ sf' nst hct]
                                          exact hdepth fid hfid)
                                        hle₁ hle₂
                                      rw [hlist]
                                    | _ => rfl
                                  | _ => rfl
                              | _ => rfl
                    | Enum variants =>
                      dsimp only
                      cases he : sem.adtEnv declId with
                      | some entry => dsimp only; exact hsome entry af₁ af₂ hle₁ hle₂ he
                      | none =>
                        have hnone : (fun id => (sem.adtEnv id).map (·.isContractive)) declId = none := by simp [he]
                        by_cases hbox : adt.isBox
                        · simp only [hbox, ↓reduceIte]
                        · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                          simp only [hboxf, Bool.false_eq_true, ↓reduceIte]
                          by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
                          · simp only [hucp, ↓reduceIte]
                          · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                            simp only [hucpf, Bool.false_eq_true, ↓reduceIte]
                            cases structFuel with
                            | zero =>
                              rw [TyApp.aliasDepthLe_adt_enum_zero pc.bundle _ id tyApps cArgs trArgs hpty hadt hkind hnone hboxf hucpf] at hdepth
                              cases hdepth
                            | succ sf' =>
                              rw [TyApp.aliasDepthLe_adt_enum_succ pc.bundle _ id tyApps cArgs trArgs hpty hadt hkind hnone hboxf hucpf] at hdepth
                              rw [List.all_eq_true] at hdepth
                              cases rty.ty with
                              | Enum vmap _ _ _ _ =>
                                cases v with
                                | variant d vs =>
                                  cases mv with
                                  | Variant d' mvBody =>
                                    cases mvBody with
                                    | Tuple mvs =>
                                      dsimp only
                                      by_cases hd : (d == d') = true
                                      · simp only [hd, ↓reduceIte]
                                        cases hfind : variants.find? (fun (_, vd, _) => vd == d) with
                                        | none => rfl
                                        | some var =>
                                          cases vmap.get d with
                                          | none => rfl
                                          | some _ =>
                                            have hmem := List.mem_of_find?_eq_some hfind
                                            have hvar := hdepth var hmem
                                            rw [List.all_eq_true] at hvar
                                            dsimp only
                                            have hlist := concretizesList_aliasFuel_eq κ
                                              (var.2.2.map (fun fid => .poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                                mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))
                                              vs mvs (k := k) (structFuel := sf') (af₁ := af₁) (af₂ := af₂)
                                              (fun u hu => by
                                                simp only [List.mem_map] at hu
                                                rcases hu with ⟨fid, hfid, rfl⟩
                                                rw [TyApp.aliasDepthLe_adt_field_eq pc.bundle
                                                  { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                                                  adt fid tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                                                  k _ sf' nst hct]
                                                exact hvar fid hfid)
                                              hle₁ hle₂
                                            rw [hlist]
                                      · have hdf : (d == d') = false := Bool.eq_false_iff.mpr hd
                                        simp only [hdf, Bool.false_eq_true, ↓reduceIte]
                                    | _ => rfl
                                  | _ => rfl
                                | _ => rfl
                              | _ => rfl
                    | Union _ | Opaque =>
                      dsimp only
                      cases he : sem.adtEnv declId with
                      | some entry => dsimp only; exact hsome entry af₁ af₂ hle₁ hle₂ he
                      | none => rfl
            | Ref mutbl _ =>
              cases mutbl with
              | Mutable => cases v <;> rfl
              | Immutable => rfl
            | Int _ _ | Bool | Char | Str | RawByte | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ | Never
            | PtrMetadata _ | Box _ _
            | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ => rfl
  termination_by (k, structFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  theorem concretizesApp_aliasFuel_eq (κ : InstCtx T GF pc sem)
      (t : TyApp) (v : LLBCVal) (mv : MrValue) {k structFuel af₁ af₂ : Nat}
      (hdepth : TyApp.aliasDepthLe pc.bundle t k (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
      (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
      concretizesApp κ t v mv af₁ = concretizesApp κ t v mv af₂ := by
    match t with
    | .base _ => unfold concretizesApp; rfl
    | .assoc _ _ => unfold concretizesApp; rfl
    | .poly id tyApps cArgs trArgs =>
      rw [concretizesApp_poly, concretizesApp_poly]
      exact concretizesPolyApp_aliasFuel_eq κ true id tyApps cArgs trArgs v mv hdepth hle₁ hle₂
    | .polyNoTrees id tyApps cArgs trArgs =>
      rw [concretizesApp_polyNoTrees, concretizesApp_polyNoTrees]
      exact concretizesPolyApp_aliasFuel_eq κ false id tyApps cArgs trArgs v mv hdepth hle₁ hle₂
  termination_by (k, structFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  theorem concretizesList_aliasFuel_eq (κ : InstCtx T GF pc sem)
      (ts : List TyApp) (vs : List LLBCVal) (mvs : List MrValue) {k structFuel af₁ af₂ : Nat}
      (hdepth : ∀ t ∈ ts, TyApp.aliasDepthLe pc.bundle t k (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
      (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
      concretizesList κ af₁ ts vs mvs = concretizesList κ af₂ ts vs mvs := by
    match ts with
    | [] =>
      cases vs with
      | nil => cases mvs <;> unfold concretizesList <;> rfl
      | cons _ _ => unfold concretizesList; rfl
    | t :: ts' =>
      cases vs with
      | nil => unfold concretizesList; rfl
      | cons v vs' =>
        cases mvs with
        | nil => unfold concretizesList; rfl
        | cons mv mvs' =>
          unfold concretizesList
          have ht := concretizesApp_aliasFuel_eq κ t v mv (k := k) (structFuel := structFuel)
            (hdepth t (by simp)) hle₁ hle₂
          have hts := concretizesList_aliasFuel_eq κ ts' vs' mvs' (k := k) (structFuel := structFuel)
            (fun u hu => hdepth u (List.mem_cons_of_mem _ hu)) hle₁ hle₂
          rw [ht, hts]
  termination_by (k, structFuel, sizeOf ts, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left
      change _ < _; simp_wf; omega
end

mutual
  theorem evalOwnNoAddrPoly_aliasFuel_eq (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (nst : Bool) (id : PolyTyId)
      (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
      (γt : LLBCThreadId) (v : LLBCVal) {k structFuel af₁ af₂ : Nat}
      (hdepth : TyApp.aliasDepthLe pc.bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
      (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
      evalOwnNoAddrPoly κ Φ nst id tyApps cArgs trArgs γt v af₁ =
        evalOwnNoAddrPoly κ Φ nst id tyApps cArgs trArgs γt v af₂ := by
    unfold evalOwnNoAddrPoly
    cases TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ => rfl
    | ok rty =>
      cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => rfl
      | ok rTys =>
        cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => rfl
        | ok rTrs =>
          cases hpty : getPolyTy? pc.bundle id with
          | error _ => rfl
          | ok pty =>
            dsimp only
            split
            · rfl
            · rw [TyApp.aliasDepthLe_polyWith] at hdepth
              cases pty with
              | Pattern baseId _ =>
                dsimp only
                cases k with
                | zero =>
                  rw [TyApp.aliasDepthLe_pattern_zero pc.bundle _ structFuel id tyApps cArgs trArgs hpty] at hdepth
                  cases hdepth
                | succ k' =>
                  rw [TyApp.aliasDepthLe_pattern_succ pc.bundle _ structFuel id tyApps cArgs trArgs hpty] at hdepth
                  cases af₁ with
                  | zero => omega
                  | succ af₁' =>
                    cases af₂ with
                    | zero => omega
                    | succ af₂' =>
                      exact evalOwnNoAddr_aliasFuel_eq κ Φ
                        (TyApp.polyWith nst baseId tyApps cArgs trArgs) γt v
                        (k := k') (structFuel := structFuel) (af₁ := af₁') (af₂ := af₂')
                        (by rw [TyApp.aliasDepthLe_polyWith]; exact hdepth) (by omega) (by omega)
              | TypeVar depth vid =>
                dsimp only
                by_cases hd : (depth == 0) = true
                · simp only [hd, ↓reduceIte]
                  cases harg : tyApps[vid]? with
                  | none => rfl
                  | some a =>
                    have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                      have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                      rw [TyApp.polyWith_sizeOf]; omega
                    rw [TyApp.aliasDepthLe_typeVar_some pc.bundle _ structFuel id tyApps cArgs trArgs k hpty hd harg] at hdepth
                    exact evalOwnNoAddr_aliasFuel_eq κ Φ a γt v hdepth hle₁ hle₂
                · have hdf : (depth == 0) = false := Bool.eq_false_iff.mpr hd
                  simp only [hdf, Bool.false_eq_true, ↓reduceIte]
              | TraitType trId assocId extraTys extraConsts extraTrs =>
                dsimp only
                cases k with
                | zero =>
                  rw [TyApp.aliasDepthLe_traitType_zero pc.bundle _ structFuel id tyApps cArgs trArgs hpty] at hdepth
                  cases hdepth
                | succ k' =>
                  cases af₁ with
                  | zero => omega
                  | succ af₁' =>
                    cases af₂ with
                    | zero => omega
                    | succ af₂' =>
                      dsimp only
                      cases hresT : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                          trId assocId extraTys extraConsts extraTrs nst with
                      | none => rfl
                      | some a =>
                        dsimp only
                        have haDepth := TyApp.aliasDepthLe_traitType_resolve pc.bundle _ structFuel
                          id rTys tyApps cArgs rTrs trArgs nst hpty hdepth hresT
                        have ih := evalOwnNoAddr_aliasFuel_eq κ Φ a γt v
                          (k := k') (structFuel := structFuel) (af₁ := af₁') (af₂ := af₂')
                          haDepth (by omega) (by omega)
                        rw [ih]
              | Array elem _ =>
                dsimp only
                cases structFuel with
                | zero =>
                  rw [TyApp.aliasDepthLe_array_zero pc.bundle _ id tyApps cArgs trArgs hpty] at hdepth
                  cases hdepth
                | succ sf' =>
                  rw [TyApp.aliasDepthLe_array_succ pc.bundle _ id tyApps cArgs trArgs hpty] at hdepth
                  cases rty.ty with
                  | Array _ _ =>
                    cases v with
                    | array vs =>
                      dsimp only
                      have hlist := evalOwnNoAddrList_aliasFuel_eq κ Φ
                        (List.replicate vs.length (TyApp.polyWith nst elem tyApps cArgs trArgs)) γt vs
                        (k := k) (structFuel := sf') (af₁ := af₁) (af₂ := af₂)
                        (fun u hu => by
                          rw [List.mem_replicate] at hu
                          rw [hu.2, TyApp.aliasDepthLe_polyWith]; exact hdepth)
                        hle₁ hle₂
                      rw [hlist]
                    | _ => rfl
                  | _ => rfl
              | Adt declId tArgs cArgs' trArgs' =>
                dsimp only
                cases hadt : findAdt? pc.bundle declId with
                | error _ => rfl
                | ok adt =>
                  cases hct : resolveConstsAndTraitsLocal T pc.bundle
                      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
                  | error _ => rfl
                  | ok cr =>
                    rcases cr with ⟨mConsts', rTraits'⟩
                    dsimp only
                    by_cases hal : ∃ inner, adt.kind = .Alias inner
                    · rcases hal with ⟨inner, hkind⟩
                      simp only [hkind]
                      cases k with
                      | zero =>
                        rw [TyApp.aliasDepthLe_adt_alias_zero pc.bundle _ structFuel id tyApps cArgs trArgs hpty hadt hkind] at hdepth
                        cases hdepth
                      | succ k' =>
                        rw [TyApp.aliasDepthLe_adt_alias_succ pc.bundle _ structFuel id tyApps cArgs trArgs hpty hadt hkind] at hdepth
                        cases af₁ with
                        | zero => omega
                        | succ af₁' =>
                          cases af₂ with
                          | zero => omega
                          | succ af₂' =>
                            rw [← TyApp.aliasDepthLe_adt_member_eq pc.bundle
                              { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                              adt inner tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                              k' (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel nst nst hct] at hdepth
                            exact congrArg (guardAliasResolve _) (evalOwnNoAddr_aliasFuel_eq κ Φ
                              (TyApp.polyWith nst inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                              γt v (k := k') (structFuel := structFuel) (af₁ := af₁') (af₂ := af₂')
                              hdepth (by omega) (by omega))
                    · have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun inner h => hal ⟨inner, h⟩
                      cases he : sem.adtEnv declId with
                      | some _ =>
                        cases hkind : adt.kind with
                        | Alias inner => exact absurd hkind (hnotAlias inner)
                        | _ => rfl
                      | none =>
                        have hnone : (fun id => (sem.adtEnv id).map (·.isContractive)) declId = none := by simp [he]
                        by_cases hbox : adt.isBox
                        · cases hkind : adt.kind with
                          | Alias inner => exact absurd hkind (hnotAlias inner)
                          | Struct _ | Enum _ => dsimp only; simp only [hbox, ↓reduceIte]
                          | Union _ | Opaque => rfl
                        · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                          by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
                          · cases hkind : adt.kind with
                            | Alias inner => exact absurd hkind (hnotAlias inner)
                            | Struct _ | Enum _ => dsimp only; simp only [hboxf, Bool.false_eq_true, ↓reduceIte, hucp]
                            | Union _ | Opaque => rfl
                          · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                            cases hkind : adt.kind with
                            | Alias inner => exact absurd hkind (hnotAlias inner)
                            | Union _ | Opaque => rfl
                            | Struct fields =>
                              dsimp only; simp only [hboxf, hucpf, Bool.false_eq_true, ↓reduceIte]
                              cases structFuel with
                              | zero =>
                                rw [TyApp.aliasDepthLe_adt_struct_zero pc.bundle _ id tyApps cArgs trArgs hpty hadt hkind hnone hboxf hucpf] at hdepth
                                cases hdepth
                              | succ sf' =>
                                rw [TyApp.aliasDepthLe_adt_struct_succ pc.bundle _ id tyApps cArgs trArgs hpty hadt hkind hnone hboxf hucpf] at hdepth
                                rw [List.all_eq_true] at hdepth
                                cases rty.ty with
                                | Tuple _ _ tail =>
                                  cases tail with
                                  | some _ => rfl
                                  | none =>
                                    cases v with
                                    | tuple vs =>
                                      dsimp only
                                      have hlist := evalOwnNoAddrList_aliasFuel_eq κ Φ
                                        (fields.map (fun fid => .poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                          mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))
                                        γt vs (k := k) (structFuel := sf') (af₁ := af₁) (af₂ := af₂)
                                        (fun u hu => by
                                          simp only [List.mem_map] at hu
                                          rcases hu with ⟨fid, hfid, rfl⟩
                                          rw [TyApp.aliasDepthLe_adt_field_eq pc.bundle
                                            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                                            adt fid tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                                            k _ sf' nst hct]
                                          exact hdepth fid hfid)
                                        hle₁ hle₂
                                      rw [hlist]
                                    | _ => rfl
                                | _ => rfl
                            | Enum variants =>
                              dsimp only; simp only [hboxf, hucpf, Bool.false_eq_true, ↓reduceIte]
                              cases structFuel with
                              | zero =>
                                rw [TyApp.aliasDepthLe_adt_enum_zero pc.bundle _ id tyApps cArgs trArgs hpty hadt hkind hnone hboxf hucpf] at hdepth
                                cases hdepth
                              | succ sf' =>
                                rw [TyApp.aliasDepthLe_adt_enum_succ pc.bundle _ id tyApps cArgs trArgs hpty hadt hkind hnone hboxf hucpf] at hdepth
                                rw [List.all_eq_true] at hdepth
                                cases rty.ty with
                                | Enum vmap _ _ _ _ =>
                                  cases v with
                                  | variant d vs =>
                                    dsimp only
                                    cases hfind : variants.find? (fun (_, vd, _) => vd == d) with
                                    | none => rfl
                                    | some var =>
                                      rcases var with ⟨vn, vd, vFields⟩
                                      cases vmap.get d with
                                      | none => rfl
                                      | some _ =>
                                        have hmem := List.mem_of_find?_eq_some hfind
                                        have hvar := hdepth (vn, vd, vFields) hmem
                                        rw [List.all_eq_true] at hvar
                                        dsimp only
                                        have hlist := evalOwnNoAddrList_aliasFuel_eq κ Φ
                                          (vFields.map (fun fid => .poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                            mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))
                                          γt vs (k := k) (structFuel := sf') (af₁ := af₁) (af₂ := af₂)
                                          (fun u hu => by
                                            simp only [List.mem_map] at hu
                                            rcases hu with ⟨fid, hfid, rfl⟩
                                            rw [TyApp.aliasDepthLe_adt_field_eq pc.bundle
                                              { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                                              adt fid tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                                              k _ sf' nst hct]
                                            exact hvar fid hfid)
                                          hle₁ hle₂
                                        rw [hlist]
                                  | _ => rfl
                                | _ => rfl
              | Ref mutbl _ =>
                cases mutbl with
                | Mutable => cases v <;> rfl
                | Immutable => rfl
              | Box _ _ => cases v <;> rfl
              | Int _ _ | Bool | Char | Str | RawByte | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ | Never
              | PtrMetadata _
              | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ => rfl
  termination_by (k, structFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  theorem evalOwnNoAddr_aliasFuel_eq (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (t : TyApp) (γt : LLBCThreadId) (v : LLBCVal)
      {k structFuel af₁ af₂ : Nat}
      (hdepth : TyApp.aliasDepthLe pc.bundle t k (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
      (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
      evalOwnNoAddr κ Φ t γt v af₁ = evalOwnNoAddr κ Φ t γt v af₂ := by
    match t with
    | .base _ => unfold evalOwnNoAddr; rfl
    | .assoc _ _ => unfold evalOwnNoAddr; rfl
    | .poly id tyApps cArgs trArgs =>
      rw [evalOwnNoAddr_poly (aliasFuel := af₁), evalOwnNoAddr_poly (aliasFuel := af₂)]
      exact evalOwnNoAddrPoly_aliasFuel_eq κ Φ true id tyApps cArgs trArgs γt v hdepth hle₁ hle₂
    | .polyNoTrees id tyApps cArgs trArgs =>
      rw [evalOwnNoAddr_polyNoTrees (aliasFuel := af₁), evalOwnNoAddr_polyNoTrees (aliasFuel := af₂)]
      exact evalOwnNoAddrPoly_aliasFuel_eq κ Φ false id tyApps cArgs trArgs γt v hdepth hle₁ hle₂
  termination_by (k, structFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  theorem evalOwnNoAddrList_aliasFuel_eq (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (ts : List TyApp) (γt : LLBCThreadId) (vs : List LLBCVal)
      {k structFuel af₁ af₂ : Nat}
      (hdepth : ∀ t ∈ ts, TyApp.aliasDepthLe pc.bundle t k (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
      (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
      evalOwnNoAddrList κ Φ ts γt vs af₁ = evalOwnNoAddrList κ Φ ts γt vs af₂ := by
    match ts with
    | [] =>
      cases vs <;> unfold evalOwnNoAddrList <;> rfl
    | t :: ts' =>
      cases vs with
      | nil => unfold evalOwnNoAddrList; rfl
      | cons v vs' =>
        unfold evalOwnNoAddrList
        have ht := evalOwnNoAddr_aliasFuel_eq κ Φ t γt v (k := k) (structFuel := structFuel)
          (hdepth t (by simp)) hle₁ hle₂
        have hts := evalOwnNoAddrList_aliasFuel_eq κ Φ ts' γt vs' (k := k) (structFuel := structFuel)
          (fun u hu => hdepth u (List.mem_cons_of_mem _ hu)) hle₁ hle₂
        rw [ht, hts]
  termination_by (k, structFuel, sizeOf ts, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left
      change _ < _; simp_wf; omega
end

mutual
  theorem evalOwnPlacePoly_aliasFuel_eq (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (nst : Bool) (id : PolyTyId)
      (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
      (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) {k structFuel af₁ af₂ : Nat}
      (hdepth : TyApp.aliasDepthLe pc.bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
      (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
      evalOwnPlacePoly κ Φ nst id tyApps cArgs trArgs γt p v af₁ =
        evalOwnPlacePoly κ Φ nst id tyApps cArgs trArgs γt p v af₂ := by
    unfold evalOwnPlacePoly
    cases TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ => rfl
    | ok rty =>
      cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => rfl
      | ok rTys =>
        cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => rfl
        | ok rTrs =>
          cases hpty : getPolyTy? pc.bundle id with
          | error _ => rfl
          | ok pty =>
            dsimp only
            split
            · rfl
            · have hdepthOrig := hdepth
              rw [TyApp.aliasDepthLe_polyWith] at hdepth
              cases pty with
              | Pattern baseId _ =>
                dsimp only
                cases k with
                | zero =>
                  rw [TyApp.aliasDepthLe_pattern_zero pc.bundle _ structFuel id tyApps cArgs trArgs hpty] at hdepth
                  cases hdepth
                | succ k' =>
                  rw [TyApp.aliasDepthLe_pattern_succ pc.bundle _ structFuel id tyApps cArgs trArgs hpty] at hdepth
                  cases af₁ with
                  | zero => omega
                  | succ af₁' =>
                    cases af₂ with
                    | zero => omega
                    | succ af₂' =>
                      have hconcr : ∀ mv,
                          concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv (af₁' + 1) =
                          concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv (af₂' + 1) :=
                        fun mv => concretizesApp_aliasFuel_eq κ
                          (TyApp.polyWith nst id tyApps cArgs trArgs) v mv hdepthOrig hle₁ hle₂
                      have hno := evalOwnNoAddr_aliasFuel_eq κ Φ
                        (TyApp.polyWith nst baseId tyApps cArgs trArgs) γt v
                        (k := k') (structFuel := structFuel) (af₁ := af₁') (af₂ := af₂')
                        (by rw [TyApp.aliasDepthLe_polyWith]; exact hdepth) (by omega) (by omega)
                      simp only [hconcr, hno]
              | TypeVar depth vid =>
                dsimp only
                by_cases hd : (depth == 0) = true
                · simp only [hd, ↓reduceIte]
                  cases harg : tyApps[vid]? with
                  | none => rfl
                  | some a =>
                    have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                      have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                      rw [TyApp.polyWith_sizeOf]; omega
                    rw [TyApp.aliasDepthLe_typeVar_some pc.bundle _ structFuel id tyApps cArgs trArgs k hpty hd harg] at hdepth
                    exact evalOwnPlace_aliasFuel_eq κ Φ a γt p v hdepth hle₁ hle₂
                · have hdf : (depth == 0) = false := Bool.eq_false_iff.mpr hd
                  simp only [hdf, Bool.false_eq_true, ↓reduceIte]
              | TraitType trId assocId extraTys extraConsts extraTrs =>
                dsimp only
                cases k with
                | zero =>
                  rw [TyApp.aliasDepthLe_traitType_zero pc.bundle _ structFuel id tyApps cArgs trArgs hpty] at hdepth
                  cases hdepth
                | succ k' =>
                  cases af₁ with
                  | zero => omega
                  | succ af₁' =>
                    cases af₂ with
                    | zero => omega
                    | succ af₂' =>
                      dsimp only
                      cases hresT : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                          trId assocId extraTys extraConsts extraTrs nst with
                      | none => rfl
                      | some a =>
                        dsimp only
                        have haDepth := TyApp.aliasDepthLe_traitType_resolve pc.bundle _ structFuel
                          id rTys tyApps cArgs rTrs trArgs nst hpty hdepth hresT
                        have ih := evalOwnPlace_aliasFuel_eq κ Φ a γt p v
                          (k := k') (structFuel := structFuel) (af₁ := af₁') (af₂ := af₂')
                          haDepth (by omega) (by omega)
                        rw [ih]
              | Array elem _ =>
                dsimp only
                cases structFuel with
                | zero =>
                  rw [TyApp.aliasDepthLe_array_zero pc.bundle _ id tyApps cArgs trArgs hpty] at hdepth
                  cases hdepth
                | succ sf' =>
                  rw [TyApp.aliasDepthLe_array_succ pc.bundle _ id tyApps cArgs trArgs hpty] at hdepth
                  cases rty.ty with
                  | Array mElem mCount =>
                    cases v with
                    | array vs =>
                      dsimp only
                      cases mElem.layout? T with
                      | none => rfl
                      | some lay =>
                        cases lay with
                        | Sized elemSz _ =>
                          by_cases hlen : (vs.length == mCount.toNat) = true
                          · simp only [hlen, ↓reduceIte]
                            have hlist := evalOwnPlaceArrayElems_aliasFuel_eq κ Φ
                              (TyApp.polyWith nst elem tyApps cArgs trArgs) p elemSz 0 γt vs
                              (k := k) (structFuel := sf') (af₁ := af₁) (af₂ := af₂)
                              (by rw [TyApp.aliasDepthLe_polyWith]; exact hdepth) hle₁ hle₂
                            rw [hlist]
                          · have hlenf : (vs.length == mCount.toNat) = false := Bool.eq_false_iff.mpr hlen
                            simp only [hlenf, Bool.false_eq_true, ↓reduceIte]
                        | _ => rfl
                    | _ => rfl
                  | _ => rfl
              | Adt declId tArgs cArgs' trArgs' =>
                dsimp only
                cases hadt : findAdt? pc.bundle declId with
                | error _ => rfl
                | ok adt =>
                  cases hct : resolveConstsAndTraitsLocal T pc.bundle
                      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
                  | error _ => rfl
                  | ok cr =>
                    rcases cr with ⟨mConsts', rTraits'⟩
                    dsimp only
                    by_cases hal : ∃ inner, adt.kind = .Alias inner
                    · rcases hal with ⟨inner, hkind⟩
                      simp only [hkind]
                      cases k with
                      | zero =>
                        rw [TyApp.aliasDepthLe_adt_alias_zero pc.bundle _ structFuel id tyApps cArgs trArgs hpty hadt hkind] at hdepth
                        cases hdepth
                      | succ k' =>
                        rw [TyApp.aliasDepthLe_adt_alias_succ pc.bundle _ structFuel id tyApps cArgs trArgs hpty hadt hkind] at hdepth
                        cases af₁ with
                        | zero => omega
                        | succ af₁' =>
                          cases af₂ with
                          | zero => omega
                          | succ af₂' =>
                            rw [← TyApp.aliasDepthLe_adt_member_eq pc.bundle
                              { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                              adt inner tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                              k' (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel nst nst hct] at hdepth
                            exact congrArg (guardAliasResolve _) (evalOwnPlace_aliasFuel_eq κ Φ
                              (TyApp.polyWith nst inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                              γt p v (k := k') (structFuel := structFuel) (af₁ := af₁') (af₂ := af₂')
                              hdepth (by omega) (by omega))
                    · have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun inner h => hal ⟨inner, h⟩
                      cases he : sem.adtEnv declId with
                      | some _ =>
                        cases hkind : adt.kind with
                        | Alias inner => exact absurd hkind (hnotAlias inner)
                        | _ => rfl
                      | none =>
                        have hnone : (fun id => (sem.adtEnv id).map (·.isContractive)) declId = none := by simp [he]
                        by_cases hbox : adt.isBox
                        · cases hkind : adt.kind with
                          | Alias inner => exact absurd hkind (hnotAlias inner)
                          | Struct _ | Enum _ => dsimp only; simp only [hbox, ↓reduceIte]
                          | Union _ | Opaque => rfl
                        · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                          by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
                          · cases hkind : adt.kind with
                            | Alias inner => exact absurd hkind (hnotAlias inner)
                            | Struct _ | Enum _ => dsimp only; simp only [hboxf, Bool.false_eq_true, ↓reduceIte, hucp]
                            | Union _ | Opaque => rfl
                          · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                            cases hkind : adt.kind with
                            | Alias inner => exact absurd hkind (hnotAlias inner)
                            | Union _ | Opaque => rfl
                            | Struct fields =>
                              dsimp only; simp only [hboxf, hucpf, Bool.false_eq_true, ↓reduceIte]
                              cases structFuel with
                              | zero =>
                                rw [TyApp.aliasDepthLe_adt_struct_zero pc.bundle _ id tyApps cArgs trArgs hpty hadt hkind hnone hboxf hucpf] at hdepth
                                cases hdepth
                              | succ sf' =>
                                rw [TyApp.aliasDepthLe_adt_struct_succ pc.bundle _ id tyApps cArgs trArgs hpty hadt hkind hnone hboxf hucpf] at hdepth
                                rw [List.all_eq_true] at hdepth
                                cases rty.ty with
                                | Tuple sizedFields head tail =>
                                  cases tail with
                                  | some _ => rfl
                                  | none =>
                                    cases v with
                                    | tuple vs =>
                                      dsimp only
                                      have hfDepth : ∀ u ∈ fields.map (fun fid => TyApp.poly fid
                                          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                          mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')),
                                          TyApp.aliasDepthLe pc.bundle u k
                                            (fun id => (sem.adtEnv id).map (·.isContractive)) sf' = true := by
                                        intro u hu
                                        simp only [List.mem_map] at hu
                                        rcases hu with ⟨fid, hfid, rfl⟩
                                        rw [TyApp.aliasDepthLe_adt_field_eq pc.bundle
                                          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                                          adt fid tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                                          k _ sf' nst hct]
                                        exact hdepth fid hfid
                                      split
                                      · split
                                        · have hfl := evalOwnPlaceFieldList_aliasFuel_eq κ Φ _ p sizedFields γt vs
                                            (k := k) (structFuel := sf') (af₁ := af₁) (af₂ := af₂) hfDepth hle₁ hle₂
                                          rw [hfl]
                                        · have hcl : ∀ mvs, concretizesList κ af₁ _ vs mvs = concretizesList κ af₂ _ vs mvs :=
                                            fun mvs => concretizesList_aliasFuel_eq κ _ vs mvs
                                              (k := k) (structFuel := sf') hfDepth hle₁ hle₂
                                          have hnl := evalOwnNoAddrList_aliasFuel_eq κ Φ _ γt vs
                                            (k := k) (structFuel := sf') hfDepth hle₁ hle₂
                                          simp only [hcl, hnl]
                                      · rfl
                                    | _ => rfl
                                | _ => rfl
                            | Enum variants =>
                              dsimp only; simp only [hboxf, hucpf, Bool.false_eq_true, ↓reduceIte]
                              cases structFuel with
                              | zero =>
                                rw [TyApp.aliasDepthLe_adt_enum_zero pc.bundle _ id tyApps cArgs trArgs hpty hadt hkind hnone hboxf hucpf] at hdepth
                                cases hdepth
                              | succ sf' =>
                                rw [TyApp.aliasDepthLe_adt_enum_succ pc.bundle _ id tyApps cArgs trArgs hpty hadt hkind hnone hboxf hucpf] at hdepth
                                rw [List.all_eq_true] at hdepth
                                cases rty.ty with
                                | Enum vmap _ _ size _ =>
                                  cases v with
                                  | variant d vs =>
                                    dsimp only
                                    cases hfind : variants.find? (fun (_, vd, _) => vd == d) with
                                    | none => rfl
                                    | some var =>
                                      rcases var with ⟨vn, vd, vFields⟩
                                      cases vmap.get d with
                                      | none => rfl
                                      | some rvar =>
                                        dsimp only
                                        cases rvar.ty with
                                        | Tuple vSized _ tail =>
                                          cases tail with
                                          | some _ => rfl
                                          | none =>
                                            have hmem := List.mem_of_find?_eq_some hfind
                                            have hvar := hdepth (vn, vd, vFields) hmem
                                            rw [List.all_eq_true] at hvar
                                            dsimp only
                                            have hfDepth : ∀ u ∈ vFields.map (fun fid => TyApp.poly fid
                                                (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                                mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')),
                                                TyApp.aliasDepthLe pc.bundle u k
                                                  (fun id => (sem.adtEnv id).map (·.isContractive)) sf' = true := by
                                              intro u hu
                                              simp only [List.mem_map] at hu
                                              rcases hu with ⟨fid, hfid, rfl⟩
                                              rw [TyApp.aliasDepthLe_adt_field_eq pc.bundle
                                                { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                                                adt fid tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                                                k _ sf' nst hct]
                                              exact hvar fid hfid
                                            split
                                            · split
                                              · have hfl := evalOwnPlaceFieldList_aliasFuel_eq κ Φ _ p vSized γt vs
                                                  (k := k) (structFuel := sf') (af₁ := af₁) (af₂ := af₂) hfDepth hle₁ hle₂
                                                rw [hfl]
                                              · have hcl : ∀ mvs, concretizesList κ af₁ _ vs mvs = concretizesList κ af₂ _ vs mvs :=
                                                  fun mvs => concretizesList_aliasFuel_eq κ _ vs mvs
                                                    (k := k) (structFuel := sf') hfDepth hle₁ hle₂
                                                have hnl := evalOwnNoAddrList_aliasFuel_eq κ Φ _ γt vs
                                                  (k := k) (structFuel := sf') hfDepth hle₁ hle₂
                                                simp only [hcl, hnl]
                                            · rfl
                                        | _ => rfl
                                  | _ => rfl
                                | _ => rfl
              | Ref mutbl _ =>
                cases mutbl with
                | Mutable => cases v <;> rfl
                | Immutable => rfl
              | Box _ _ => cases v <;> rfl
              | Int _ _ | Bool | Char | Str | RawByte | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ | Never
              | PtrMetadata _
              | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ => rfl
  termination_by (k, structFuel, 1, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  theorem evalOwnPlace_aliasFuel_eq (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
      {k structFuel af₁ af₂ : Nat}
      (hdepth : TyApp.aliasDepthLe pc.bundle t k (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
      (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
      evalOwnPlace κ Φ t γt p v af₁ = evalOwnPlace κ Φ t γt p v af₂ := by
    match t with
    | .base _ => unfold evalOwnPlace; rfl
    | .assoc _ _ => unfold evalOwnPlace; rfl
    | .poly id tyApps cArgs trArgs =>
      rw [evalOwnPlace_poly (aliasFuel := af₁), evalOwnPlace_poly (aliasFuel := af₂)]
      exact evalOwnPlacePoly_aliasFuel_eq κ Φ true id tyApps cArgs trArgs γt p v hdepth hle₁ hle₂
    | .polyNoTrees id tyApps cArgs trArgs =>
      rw [evalOwnPlace_polyNoTrees (aliasFuel := af₁), evalOwnPlace_polyNoTrees (aliasFuel := af₂)]
      exact evalOwnPlacePoly_aliasFuel_eq κ Φ false id tyApps cArgs trArgs γt p v hdepth hle₁ hle₂
  termination_by (k, structFuel, 1, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  theorem evalOwnPlaceFieldList_aliasFuel_eq (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (ts : List TyApp) (p : MrPlace) (fs : List (Offset × Ty))
      (γt : LLBCThreadId) (vs : List LLBCVal) {k structFuel af₁ af₂ : Nat}
      (hdepth : ∀ t ∈ ts, TyApp.aliasDepthLe pc.bundle t k (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
      (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
      evalOwnPlaceFieldList κ Φ ts p fs γt vs af₁ = evalOwnPlaceFieldList κ Φ ts p fs γt vs af₂ := by
    match ts with
    | [] => cases fs <;> cases vs <;> unfold evalOwnPlaceFieldList <;> rfl
    | t :: ts' =>
      cases fs with
      | nil => unfold evalOwnPlaceFieldList; rfl
      | cons f fs' =>
        cases vs with
        | nil => unfold evalOwnPlaceFieldList; rfl
        | cons v vs' =>
          unfold evalOwnPlaceFieldList
          have ht := evalOwnPlace_aliasFuel_eq κ Φ t γt (placeOffset p f.1) v
            (k := k) (structFuel := structFuel) (hdepth t (by simp)) hle₁ hle₂
          have hts := evalOwnPlaceFieldList_aliasFuel_eq κ Φ ts' p fs' γt vs'
            (k := k) (structFuel := structFuel) (fun u hu => hdepth u (List.mem_cons_of_mem _ hu)) hle₁ hle₂
          rw [ht, hts]
  termination_by (k, structFuel, 2, sizeOf ts, 2)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; simp_wf; omega)

  theorem evalOwnPlaceArrayElems_aliasFuel_eq (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (elemApp : TyApp) (p : MrPlace) (elemSz : Size)
      (idx : Nat) (γt : LLBCThreadId) (vs : List LLBCVal) {k structFuel af₁ af₂ : Nat}
      (hdepth : TyApp.aliasDepthLe pc.bundle elemApp k (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
      (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
      evalOwnPlaceArrayElems κ Φ elemApp p elemSz idx γt vs af₁ =
        evalOwnPlaceArrayElems κ Φ elemApp p elemSz idx γt vs af₂ := by
    match vs with
    | [] => unfold evalOwnPlaceArrayElems; rfl
    | v :: vs' =>
      unfold evalOwnPlaceArrayElems
      have ht := evalOwnPlace_aliasFuel_eq κ Φ elemApp γt (placeOffset p ⟨idx * elemSz.raw⟩) v
        (k := k) (structFuel := structFuel) hdepth hle₁ hle₂
      have hts := evalOwnPlaceArrayElems_aliasFuel_eq κ Φ elemApp p elemSz (idx + 1) γt vs'
        (k := k) (structFuel := structFuel) hdepth hle₁ hle₂
      rw [ht, hts]
  termination_by (k, structFuel, 2, sizeOf vs, 2)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; simp_wf; omega)
end

mutual
  theorem evalShrPlacePoly_aliasFuel_eq (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (nst : Bool) (id : PolyTyId)
      (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
      (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) {k structFuel af₁ af₂ : Nat}
      (hdepth : TyApp.aliasDepthLe pc.bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
      (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
      evalShrPlacePoly κ Φ nst id tyApps cArgs trArgs γt q p v af₁ =
        evalShrPlacePoly κ Φ nst id tyApps cArgs trArgs γt q p v af₂ := by
    unfold evalShrPlacePoly
    cases TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ => rfl
    | ok rty =>
      cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => rfl
      | ok rTys =>
        cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => rfl
        | ok rTrs =>
          cases hpty : getPolyTy? pc.bundle id with
          | error _ => rfl
          | ok pty =>
            dsimp only
            have hdepthOrig := hdepth
            rw [TyApp.aliasDepthLe_polyWith] at hdepth
            cases pty with
            | Pattern baseId _ =>
              dsimp only
              cases k with
              | zero =>
                rw [TyApp.aliasDepthLe_pattern_zero pc.bundle _ structFuel id tyApps cArgs trArgs hpty] at hdepth
                cases hdepth
              | succ _ =>
                cases af₁ with
                | zero => omega
                | succ af₁' =>
                  cases af₂ with
                  | zero => omega
                  | succ af₂' =>
                    have hconcr : ∀ mv,
                        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv (af₁' + 1) =
                        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv (af₂' + 1) :=
                      fun mv => concretizesApp_aliasFuel_eq κ
                        (TyApp.polyWith nst id tyApps cArgs trArgs) v mv hdepthOrig hle₁ hle₂
                    simp only [hconcr]
            | TypeVar depth vid =>
              dsimp only
              by_cases hd : (depth == 0) = true
              · simp only [hd, ↓reduceIte]
                cases harg : tyApps[vid]? with
                | none => rfl
                | some a =>
                  have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                    have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                    rw [TyApp.polyWith_sizeOf]; omega
                  rw [TyApp.aliasDepthLe_typeVar_some pc.bundle _ structFuel id tyApps cArgs trArgs k hpty hd harg] at hdepth
                  exact evalShrPlace_aliasFuel_eq κ Φ a γt q p v hdepth hle₁ hle₂
              · have hdf : (depth == 0) = false := Bool.eq_false_iff.mpr hd
                simp only [hdf, Bool.false_eq_true, ↓reduceIte]
            | TraitType trId assocId extraTys extraConsts extraTrs =>
              dsimp only
              cases k with
              | zero =>
                rw [TyApp.aliasDepthLe_traitType_zero pc.bundle _ structFuel id tyApps cArgs trArgs hpty] at hdepth
                cases hdepth
              | succ k' =>
                cases af₁ with
                | zero => omega
                | succ af₁' =>
                  cases af₂ with
                  | zero => omega
                  | succ af₂' =>
                    dsimp only
                    cases hresT : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                        trId assocId extraTys extraConsts extraTrs nst with
                    | none => rfl
                    | some a =>
                      dsimp only
                      have haDepth := TyApp.aliasDepthLe_traitType_resolve pc.bundle _ structFuel
                        id rTys tyApps cArgs rTrs trArgs nst hpty hdepth hresT
                      have ih := evalShrPlace_aliasFuel_eq κ Φ a γt q p v
                        (k := k') (structFuel := structFuel) (af₁ := af₁') (af₂ := af₂')
                        haDepth (by omega) (by omega)
                      rw [ih]
            | Array elem _ =>
              dsimp only
              cases structFuel with
              | zero =>
                rw [TyApp.aliasDepthLe_array_zero pc.bundle _ id tyApps cArgs trArgs hpty] at hdepth
                cases hdepth
              | succ sf' =>
                rw [TyApp.aliasDepthLe_array_succ pc.bundle _ id tyApps cArgs trArgs hpty] at hdepth
                cases rty.ty with
                | Array mElem mCount =>
                  cases v with
                  | array vs =>
                    dsimp only
                    cases mElem.layout? T with
                    | none => rfl
                    | some lay =>
                      cases lay with
                      | Sized elemSz _ =>
                        by_cases hlen : (vs.length == mCount.toNat) = true
                        · simp only [hlen, ↓reduceIte]
                          have hlist := evalShrPlaceArrayElems_aliasFuel_eq κ Φ
                            (TyApp.polyWith nst elem tyApps cArgs trArgs) q p elemSz 0 γt vs
                            (k := k) (structFuel := sf') (af₁ := af₁) (af₂ := af₂)
                            (by rw [TyApp.aliasDepthLe_polyWith]; exact hdepth) hle₁ hle₂
                          rw [hlist]
                        · have hlenf : (vs.length == mCount.toNat) = false := Bool.eq_false_iff.mpr hlen
                          simp only [hlenf, Bool.false_eq_true, ↓reduceIte]
                      | _ => rfl
                  | _ => rfl
                | _ => rfl
            | Adt declId tArgs cArgs' trArgs' =>
              dsimp only
              cases hadt : findAdt? pc.bundle declId with
              | error _ => rfl
              | ok adt =>
                cases hct : resolveConstsAndTraitsLocal T pc.bundle
                    { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
                | error _ => rfl
                | ok cr =>
                  rcases cr with ⟨mConsts', rTraits'⟩
                  dsimp only
                  by_cases hal : ∃ inner, adt.kind = .Alias inner
                  · rcases hal with ⟨inner, hkind⟩
                    simp only [hkind]
                    cases k with
                    | zero =>
                      rw [TyApp.aliasDepthLe_adt_alias_zero pc.bundle _ structFuel id tyApps cArgs trArgs hpty hadt hkind] at hdepth
                      cases hdepth
                    | succ k' =>
                      rw [TyApp.aliasDepthLe_adt_alias_succ pc.bundle _ structFuel id tyApps cArgs trArgs hpty hadt hkind] at hdepth
                      cases af₁ with
                      | zero => omega
                      | succ af₁' =>
                        cases af₂ with
                        | zero => omega
                        | succ af₂' =>
                          rw [← TyApp.aliasDepthLe_adt_member_eq pc.bundle
                            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                            adt inner tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                            k' (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel nst nst hct] at hdepth
                          exact congrArg (guardAliasResolve _) (evalShrPlace_aliasFuel_eq κ Φ
                            (TyApp.polyWith nst inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                              mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                            γt q p v (k := k') (structFuel := structFuel) (af₁ := af₁') (af₂ := af₂')
                            hdepth (by omega) (by omega))
                  · have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun inner h => hal ⟨inner, h⟩
                    cases he : sem.adtEnv declId with
                    | some _ =>
                      cases hkind : adt.kind with
                      | Alias inner => exact absurd hkind (hnotAlias inner)
                      | _ => rfl
                    | none =>
                      have hnone : (fun id => (sem.adtEnv id).map (·.isContractive)) declId = none := by simp [he]
                      by_cases hbox : adt.isBox
                      · cases hkind : adt.kind with
                        | Alias inner => exact absurd hkind (hnotAlias inner)
                        | Struct _ | Enum _ => dsimp only; simp only [hbox, ↓reduceIte]
                        | Union _ | Opaque => rfl
                      · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                        by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
                        · cases hkind : adt.kind with
                          | Alias inner => exact absurd hkind (hnotAlias inner)
                          | Struct _ | Enum _ => dsimp only; simp only [hboxf, Bool.false_eq_true, ↓reduceIte, hucp]
                          | Union _ | Opaque => rfl
                        · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                          cases hkind : adt.kind with
                          | Alias inner => exact absurd hkind (hnotAlias inner)
                          | Union _ | Opaque => rfl
                          | Struct fields =>
                            dsimp only; simp only [hboxf, hucpf, Bool.false_eq_true, ↓reduceIte]
                            cases structFuel with
                            | zero =>
                              rw [TyApp.aliasDepthLe_adt_struct_zero pc.bundle _ id tyApps cArgs trArgs hpty hadt hkind hnone hboxf hucpf] at hdepth
                              cases hdepth
                            | succ sf' =>
                              rw [TyApp.aliasDepthLe_adt_struct_succ pc.bundle _ id tyApps cArgs trArgs hpty hadt hkind hnone hboxf hucpf] at hdepth
                              rw [List.all_eq_true] at hdepth
                              cases rty.ty with
                              | Tuple sizedFields head tail =>
                                cases tail with
                                | some _ => rfl
                                | none =>
                                  cases v with
                                  | tuple vs =>
                                    dsimp only
                                    have hfDepth : ∀ u ∈ fields.map (fun fid => TyApp.poly fid
                                        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                        mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')),
                                        TyApp.aliasDepthLe pc.bundle u k
                                          (fun id => (sem.adtEnv id).map (·.isContractive)) sf' = true := by
                                      intro u hu
                                      simp only [List.mem_map] at hu
                                      rcases hu with ⟨fid, hfid, rfl⟩
                                      rw [TyApp.aliasDepthLe_adt_field_eq pc.bundle
                                        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                                        adt fid tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                                        k _ sf' nst hct]
                                      exact hdepth fid hfid
                                    split
                                    · split
                                      · have hfl := evalShrPlaceFieldList_aliasFuel_eq κ Φ _ q p sizedFields γt vs
                                          (k := k) (structFuel := sf') (af₁ := af₁) (af₂ := af₂) hfDepth hle₁ hle₂
                                        rw [hfl]
                                      · rfl
                                    · rfl
                                  | _ => rfl
                              | _ => rfl
                          | Enum variants =>
                            dsimp only; simp only [hboxf, hucpf, Bool.false_eq_true, ↓reduceIte]
                            cases structFuel with
                            | zero =>
                              rw [TyApp.aliasDepthLe_adt_enum_zero pc.bundle _ id tyApps cArgs trArgs hpty hadt hkind hnone hboxf hucpf] at hdepth
                              cases hdepth
                            | succ sf' =>
                              rw [TyApp.aliasDepthLe_adt_enum_succ pc.bundle _ id tyApps cArgs trArgs hpty hadt hkind hnone hboxf hucpf] at hdepth
                              rw [List.all_eq_true] at hdepth
                              cases rty.ty with
                              | Enum vmap _ _ size _ =>
                                cases v with
                                | variant d vs =>
                                  dsimp only
                                  cases hfind : variants.find? (fun (_, vd, _) => vd == d) with
                                  | none => rfl
                                  | some var =>
                                    rcases var with ⟨vn, vd, vFields⟩
                                    cases vmap.get d with
                                    | none => rfl
                                    | some rvar =>
                                      dsimp only
                                      cases rvar.ty with
                                      | Tuple vSized _ tail =>
                                        cases tail with
                                        | some _ => rfl
                                        | none =>
                                          have hmem := List.mem_of_find?_eq_some hfind
                                          have hvar := hdepth (vn, vd, vFields) hmem
                                          rw [List.all_eq_true] at hvar
                                          dsimp only
                                          have hfDepth : ∀ u ∈ vFields.map (fun fid => TyApp.poly fid
                                              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                              mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')),
                                              TyApp.aliasDepthLe pc.bundle u k
                                                (fun id => (sem.adtEnv id).map (·.isContractive)) sf' = true := by
                                            intro u hu
                                            simp only [List.mem_map] at hu
                                            rcases hu with ⟨fid, hfid, rfl⟩
                                            rw [TyApp.aliasDepthLe_adt_field_eq pc.bundle
                                              { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                                              adt fid tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                                              k _ sf' nst hct]
                                            exact hvar fid hfid
                                          split
                                          · split
                                            · have hfl := evalShrPlaceFieldList_aliasFuel_eq κ Φ _ q p vSized γt vs
                                                (k := k) (structFuel := sf') (af₁ := af₁) (af₂ := af₂) hfDepth hle₁ hle₂
                                              rw [hfl]
                                            · rfl
                                          · rfl
                                      | _ => rfl
                                | _ => rfl
                              | _ => rfl
            | Ref mutbl _ =>
              cases mutbl with
              | Mutable => cases v <;> rfl
              | Immutable => rfl
            | Box _ _ => cases v <;> rfl
            | Int _ _ | Bool | Char | Str | RawByte | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ | Never
            | PtrMetadata _
            | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ => rfl
  termination_by (k, structFuel, 1, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  theorem evalShrPlace_aliasFuel_eq (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (t : TyApp) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
      {k structFuel af₁ af₂ : Nat}
      (hdepth : TyApp.aliasDepthLe pc.bundle t k (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
      (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
      evalShrPlace κ Φ t γt q p v af₁ = evalShrPlace κ Φ t γt q p v af₂ := by
    match t with
    | .base _ => unfold evalShrPlace; rfl
    | .assoc _ _ => unfold evalShrPlace; rfl
    | .poly id tyApps cArgs trArgs =>
      rw [evalShrPlace_poly (aliasFuel := af₁), evalShrPlace_poly (aliasFuel := af₂)]
      exact evalShrPlacePoly_aliasFuel_eq κ Φ true id tyApps cArgs trArgs γt q p v hdepth hle₁ hle₂
    | .polyNoTrees id tyApps cArgs trArgs =>
      rw [evalShrPlace_polyNoTrees (aliasFuel := af₁), evalShrPlace_polyNoTrees (aliasFuel := af₂)]
      exact evalShrPlacePoly_aliasFuel_eq κ Φ false id tyApps cArgs trArgs γt q p v hdepth hle₁ hle₂
  termination_by (k, structFuel, 1, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  theorem evalShrPlaceFieldList_aliasFuel_eq (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (ts : List TyApp) (q : Qp) (p : MrPlace) (fs : List (Offset × Ty))
      (γt : LLBCThreadId) (vs : List LLBCVal) {k structFuel af₁ af₂ : Nat}
      (hdepth : ∀ t ∈ ts, TyApp.aliasDepthLe pc.bundle t k (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
      (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
      evalShrPlaceFieldList κ Φ ts q p fs γt vs af₁ = evalShrPlaceFieldList κ Φ ts q p fs γt vs af₂ := by
    match ts with
    | [] => cases fs <;> cases vs <;> unfold evalShrPlaceFieldList <;> rfl
    | t :: ts' =>
      cases fs with
      | nil => unfold evalShrPlaceFieldList; rfl
      | cons f fs' =>
        cases vs with
        | nil => unfold evalShrPlaceFieldList; rfl
        | cons v vs' =>
          unfold evalShrPlaceFieldList
          have ht := evalShrPlace_aliasFuel_eq κ Φ t γt q (placeOffset p f.1) v
            (k := k) (structFuel := structFuel) (hdepth t (by simp)) hle₁ hle₂
          have hts := evalShrPlaceFieldList_aliasFuel_eq κ Φ ts' q p fs' γt vs'
            (k := k) (structFuel := structFuel) (fun u hu => hdepth u (List.mem_cons_of_mem _ hu)) hle₁ hle₂
          rw [ht, hts]
  termination_by (k, structFuel, 2, sizeOf ts, 2)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; simp_wf; omega)

  theorem evalShrPlaceArrayElems_aliasFuel_eq (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF) (elemApp : TyApp) (q : Qp) (p : MrPlace) (elemSz : Size)
      (idx : Nat) (γt : LLBCThreadId) (vs : List LLBCVal) {k structFuel af₁ af₂ : Nat}
      (hdepth : TyApp.aliasDepthLe pc.bundle elemApp k (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
      (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
      evalShrPlaceArrayElems κ Φ elemApp q p elemSz idx γt vs af₁ =
        evalShrPlaceArrayElems κ Φ elemApp q p elemSz idx γt vs af₂ := by
    match vs with
    | [] => unfold evalShrPlaceArrayElems; rfl
    | v :: vs' =>
      unfold evalShrPlaceArrayElems
      have ht := evalShrPlace_aliasFuel_eq κ Φ elemApp γt q (placeOffset p ⟨idx * elemSz.raw⟩) v
        (k := k) (structFuel := structFuel) hdepth hle₁ hle₂
      have hts := evalShrPlaceArrayElems_aliasFuel_eq κ Φ elemApp q p elemSz (idx + 1) γt vs'
        (k := k) (structFuel := structFuel) hdepth hle₁ hle₂
      rw [ht, hts]
  termination_by (k, structFuel, 2, sizeOf vs, 2)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; simp_wf; omega)
end

/-- Variant of `evalStep` parameterized by `aliasFuel` (with `evalStepFuel κ Φ t 64 = evalStep κ Φ t`). -/
noncomputable def evalStepFuel (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) (t : TyApp) (af : Nat) : SemTyPreds GF where
  concretizes v mv := concretizesApp κ t v mv af
  ownNoAddr γt v := evalOwnNoAddr κ Φ t γt v af
  ownPlace γt p v := evalOwnPlace κ Φ t γt p v af
  shrPlace γt q p v := evalShrPlace κ Φ t γt q p v af

theorem evalStepFuel_64 (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) (t : TyApp) :
    evalStepFuel κ Φ t 64 = evalStep κ Φ t := rfl

/-- General fuel-independence theorem for `evalStepFuel` at any two fuel bounds `af₁, af₂ ≥ k`
    under `TyApp.aliasDepthLe pc.bundle t k _ structFuel = true`. -/
theorem evalStepFuel_eq_of_aliasDepthLe (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) {t : TyApp} {k structFuel : Nat}
    (hdepth : TyApp.aliasDepthLe pc.bundle t k (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    {af₁ af₂ : Nat} (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
    evalStepFuel κ Φ t af₁ = evalStepFuel κ Φ t af₂ := by
  have hc : (fun v mv => concretizesApp κ t v mv af₁) = (fun v mv => concretizesApp κ t v mv af₂) := by
    funext v mv; exact concretizesApp_aliasFuel_eq κ t v mv hdepth hle₁ hle₂
  have ho : (fun γt v => evalOwnNoAddr κ Φ t γt v af₁) = (fun γt v => evalOwnNoAddr κ Φ t γt v af₂) := by
    funext γt v; exact evalOwnNoAddr_aliasFuel_eq κ Φ t γt v hdepth hle₁ hle₂
  have hp : (fun γt p v => evalOwnPlace κ Φ t γt p v af₁) = (fun γt p v => evalOwnPlace κ Φ t γt p v af₂) := by
    funext γt p v; exact evalOwnPlace_aliasFuel_eq κ Φ t γt p v hdepth hle₁ hle₂
  have hs : (fun γt q p v => evalShrPlace κ Φ t γt q p v af₁) = (fun γt q p v => evalShrPlace κ Φ t γt q p v af₂) := by
    funext γt q p v; exact evalShrPlace_aliasFuel_eq κ Φ t γt q p v hdepth hle₁ hle₂
  simp only [evalStepFuel, hc, ho, hp, hs]

theorem evalStepFuel_eq_evalStep_of_aliasDepthLe (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) {t : TyApp} {k structFuel : Nat}
    (hdepth : TyApp.aliasDepthLe pc.bundle t k (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (af : Nat) (hk : k ≤ 64) (haf : k ≤ af) :
    evalStepFuel κ Φ t af = evalStep κ Φ t :=
  evalStepFuel_eq_of_aliasDepthLe κ Φ hdepth haf hk

theorem evalStepFuel_evalTyAppPreds_eq_of_aliasDepthLe (κ : InstCtx T GF pc sem)
    {t : TyApp} {k structFuel : Nat}
    (hdepth : TyApp.aliasDepthLe pc.bundle t k (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (af : Nat) (hk : k ≤ 64) (haf : k ≤ af) :
    evalStepFuel κ (evalTyAppPreds κ) t af = evalTyAppPreds κ t := by
  rw [evalStepFuel_eq_evalStep_of_aliasDepthLe κ (evalTyAppPreds κ) hdepth af hk haf,
    ← evalTyAppPreds_unfold]

theorem evalStepFuel_eq_of_noAlias (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) {t : TyApp}
    (hno : TyApp.aliasDepthLe pc.bundle t 0 (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (af : Nat) :
    evalStepFuel κ Φ t af = evalStep κ Φ t :=
  evalStepFuel_eq_evalStep_of_aliasDepthLe κ Φ hno af (Nat.zero_le 64) (Nat.zero_le af)

theorem evalStepFuel_evalTyAppPreds_eq_of_noAlias (κ : InstCtx T GF pc sem) {t : TyApp}
    (hno : TyApp.aliasDepthLe pc.bundle t 0 (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (af : Nat) :
    evalStepFuel κ (evalTyAppPreds κ) t af = evalTyAppPreds κ t :=
  evalStepFuel_evalTyAppPreds_eq_of_aliasDepthLe κ hno af (Nat.zero_le 64) (Nat.zero_le af)

end AliasFuelEq

end AliasFuelIndependence

end LLBC
