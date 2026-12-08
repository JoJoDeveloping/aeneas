import Proofs.LLBC.ValOwnFix

/-!
# Fuel Independence & Step-Indexed Substitution Transport for `evalTyAppPreds`

Implements:
- Section 1: Alias/Pattern Fuel Independence (`TyApp.aliasDepthLe`, `*_aliasFuel_eq`,
  `evalStepFuel`, `evalStepFuel_eq_of_noAlias`)
- Section 2: Step-Indexed Substitution Transport (`evalTyAppPreds_subst` and component
  bi-entailments `evalTyAppPreds_subst_ownNoAddr`, `evalTyAppPreds_subst_ownPlace`,
  `evalTyAppPreds_subst_shrPlace`)
- Section 3: Polymorphic `CallWP`-Ready Corollaries (`TyApp.ofPoly_subst`, `ownValPlace_subst`,
  `ownValNoAddr_subst`, `shrValPlace_subst`, and `*_of_noAlias` variants)
-/
namespace LLBC

local stepindex Nat

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly

/-! ## Section 1: Alias/Pattern Fuel Independence -/

section AliasFuelIndependence

/-- Computable upper bound check on how many `.Pattern`, `.TraitType`, and `.Adt (.Alias _)` steps can be
    encountered while normalizing `t` (following depth-0 `.TypeVar`s into `tyApps`). -/
def TyApp.aliasDepthLe (bundle : PolyBundle) (t : TyApp) (k : Nat) : Bool :=
  match t with
  | .base _ => true
  | .assoc _ _ => true
  | .stripTrees inner => aliasDepthLe bundle inner k
  | .poly id tyApps cArgs trArgs =>
    match getPolyTy? bundle id with
    | .ok (.Pattern baseId _) =>
      match k with
      | 0 => false
      | k' + 1 => aliasDepthLe bundle (.poly baseId tyApps cArgs trArgs) k'
    | .ok (.TypeVar depth vid) =>
      if depth == 0 then
        match harg : tyApps[vid]? with
        | some a =>
          have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
          aliasDepthLe bundle a k
        | none => true
      else true
    | .ok (.TraitType _ _ _ _ _) => false
    | .ok (.Adt declId tArgs _ _) =>
      match findAdt? bundle declId with
      | .ok adt =>
        match adt.kind with
        | .Alias inner =>
          match k with
          | 0 => false
          | k' + 1 =>
            aliasDepthLe bundle
              (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs trArgs) cArgs trArgs) k'
        | _ => true
      | .error _ => true
    | _ => true
termination_by (k, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; change _ < _; (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.stripTrees.sizeOf_spec]); omega)

/-- Erase all resolved const and trait arguments from a `TyApp`, preserving type-level shape. -/
def TyApp.stripConstsTraits : TyApp → TyApp
  | .base i => .base i
  | .assoc c a => .assoc c a
  | .stripTrees inner => stripConstsTraits inner
  | .poly id ts _ _ => .poly id (stripList ts) [] []
where
  stripList : List TyApp → List TyApp
    | [] => []
    | t :: ts => stripConstsTraits t :: stripList ts

theorem TyApp.stripConstsTraits_stripList_eq_map (ts : List TyApp) :
    TyApp.stripConstsTraits.stripList ts = ts.map TyApp.stripConstsTraits := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [TyApp.stripConstsTraits.stripList, ih]

@[simp] theorem TyApp.stripConstsTraits_poly (id : PolyTyId) (ts : List TyApp)
    (cs : List Int) (trs : List (TraitArg TyApp)) :
    TyApp.stripConstsTraits (.poly id ts cs trs) =
      .poly id (ts.map TyApp.stripConstsTraits) [] [] := by
  simp [TyApp.stripConstsTraits, TyApp.stripConstsTraits_stripList_eq_map]

private theorem TyApp.aliasDepthLe_pattern_zero (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    {baseId : PolyTyId} {pat : Option PrimPattern}
    (hpty : getPolyTy? bundle id = .ok (.Pattern baseId pat)) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) 0 = false := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]

private theorem TyApp.aliasDepthLe_pattern_succ (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    {baseId : PolyTyId} {pat : Option PrimPattern}
    (hpty : getPolyTy? bundle id = .ok (.Pattern baseId pat)) (k' : Nat) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) (k' + 1) =
      TyApp.aliasDepthLe bundle (.poly baseId tyApps cArgs trArgs) k' := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]

private theorem TyApp.aliasDepthLe_typeVar_some (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) {depth vid : Nat}
    (hpty : getPolyTy? bundle id = .ok (.TypeVar depth vid))
    (hd : (depth == 0) = true) {a : TyApp} (harg : tyApps[vid]? = some a) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) k =
      TyApp.aliasDepthLe bundle a k := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only; simp only [hd, ↓reduceIte]
  split <;> simp_all

private theorem TyApp.aliasDepthLe_typeVar_none (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) {depth vid : Nat}
    (hpty : getPolyTy? bundle id = .ok (.TypeVar depth vid))
    (hd : (depth == 0) = true) (harg : tyApps[vid]? = none) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) k = true := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only; simp only [hd, ↓reduceIte]
  split <;> simp_all

private theorem TyApp.aliasDepthLe_adt_alias_zero (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    {declId : Nat} {tArgs : List PolyTyId} {cs : List PolyConst} {trs : List TraitRefId}
    {adt : PolyAdtDecl} {inner : PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cs trs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hkind : adt.kind = .Alias inner) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) 0 = false := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only; rw [hkind]

private theorem TyApp.aliasDepthLe_adt_alias_succ (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    {declId : Nat} {tArgs : List PolyTyId} {cs : List PolyConst} {trs : List TraitRefId}
    {adt : PolyAdtDecl} {inner : PolyTyId}
    (hpty : getPolyTy? bundle id = .ok (.Adt declId tArgs cs trs))
    (hadt : findAdt? bundle declId = .ok adt)
    (hkind : adt.kind = .Alias inner) (k' : Nat) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) (k' + 1) =
      TyApp.aliasDepthLe bundle
        (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs trArgs) cArgs trArgs) k' := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only; rw [hkind]

theorem TyApp.aliasDepthLe_stripConstsTraits (bundle : PolyBundle) :
    ∀ (k : Nat) (t : TyApp),
      TyApp.aliasDepthLe bundle t k = TyApp.aliasDepthLe bundle t.stripConstsTraits k
  | _, .base _ => by unfold TyApp.aliasDepthLe; rfl
  | _, .assoc _ _ => by unfold TyApp.aliasDepthLe; rfl
  | k, .stripTrees inner => by
    conv => lhs; unfold TyApp.aliasDepthLe
    conv => rhs; unfold TyApp.stripConstsTraits
    exact aliasDepthLe_stripConstsTraits bundle k inner
  | k, .poly id tyApps cArgs trArgs => by
    rw [TyApp.stripConstsTraits_poly]
    cases hpty : getPolyTy? bundle id with
    | error _ => unfold TyApp.aliasDepthLe; rw [hpty]
    | ok pty =>
      cases pty with
      | Pattern baseId _ =>
        cases k with
        | zero =>
          rw [TyApp.aliasDepthLe_pattern_zero bundle id tyApps cArgs trArgs hpty,
            TyApp.aliasDepthLe_pattern_zero bundle id (tyApps.map TyApp.stripConstsTraits) [] [] hpty]
        | succ k' =>
          rw [TyApp.aliasDepthLe_pattern_succ bundle id tyApps cArgs trArgs hpty,
            TyApp.aliasDepthLe_pattern_succ bundle id (tyApps.map TyApp.stripConstsTraits) [] [] hpty]
          simpa [TyApp.stripConstsTraits_poly] using
            aliasDepthLe_stripConstsTraits bundle k' (.poly baseId tyApps cArgs trArgs)
      | TypeVar depth vid =>
        by_cases hd : (depth == 0) = true
        · cases harg : tyApps[vid]? with
          | none =>
            have harg' : (tyApps.map TyApp.stripConstsTraits)[vid]? = none := by simp [harg]
            rw [TyApp.aliasDepthLe_typeVar_none bundle id tyApps cArgs trArgs k hpty hd harg,
              TyApp.aliasDepthLe_typeVar_none bundle id (tyApps.map TyApp.stripConstsTraits) [] [] k hpty hd harg']
          | some a =>
            have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
            have harg' : (tyApps.map TyApp.stripConstsTraits)[vid]? = some a.stripConstsTraits := by
              simp [harg]
            rw [TyApp.aliasDepthLe_typeVar_some bundle id tyApps cArgs trArgs k hpty hd harg,
              TyApp.aliasDepthLe_typeVar_some bundle id (tyApps.map TyApp.stripConstsTraits) [] [] k hpty hd harg']
            exact aliasDepthLe_stripConstsTraits bundle k a
        · unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only
          have hdf : (depth == 0) = false := Bool.eq_false_iff.mpr hd
          simp only [hdf, Bool.false_eq_true, ↓reduceIte]
      | Adt declId tArgs _ _ =>
        cases hadt : findAdt? bundle declId with
        | error _ => unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only; rw [hadt]
        | ok adt =>
          cases hkind : adt.kind with
          | Alias inner =>
            cases k with
            | zero =>
              rw [TyApp.aliasDepthLe_adt_alias_zero bundle id tyApps cArgs trArgs hpty hadt hkind,
                TyApp.aliasDepthLe_adt_alias_zero bundle id (tyApps.map TyApp.stripConstsTraits) [] [] hpty hadt hkind]
            | succ k' =>
              rw [TyApp.aliasDepthLe_adt_alias_succ bundle id tyApps cArgs trArgs hpty hadt hkind,
                TyApp.aliasDepthLe_adt_alias_succ bundle id (tyApps.map TyApp.stripConstsTraits) [] [] hpty hadt hkind]
              have ih := aliasDepthLe_stripConstsTraits bundle k'
                (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs trArgs) cArgs trArgs)
              simpa [TyApp.stripConstsTraits_poly, List.map_map, Function.comp_def] using ih
          | Struct _ | Enum _ | Union _ | Opaque =>
            unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only; rw [hkind]
      | Int _ | Bool | Char | RawByte | FnDef | FnPtr | RawPtr _ | DynMetadata _ | VTablePtr _ | Never
      | PtrMetadata _ | Ref _ _ | Box _ _ | Array _ _ | TraitType _ _ _ _ _
      | Slice _ | DynTrait _ _ _ _ | Unsupported _ =>
        unfold TyApp.aliasDepthLe; rw [hpty]
termination_by k t => (k, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; change _ < _; (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.stripTrees.sizeOf_spec]); omega)

theorem TyApp.aliasDepthLe_irrel_consts_traits (bundle : PolyBundle)
    (id : PolyTyId) (tyApps : List TyApp) (cArgs₁ cArgs₂ : List Int)
    (trArgs₁ trArgs₂ : List (TraitArg TyApp)) (k : Nat) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs₁ trArgs₁) k =
      TyApp.aliasDepthLe bundle (.poly id tyApps cArgs₂ trArgs₂) k := by
  rw [TyApp.aliasDepthLe_stripConstsTraits bundle k (.poly id tyApps cArgs₁ trArgs₁),
    TyApp.aliasDepthLe_stripConstsTraits bundle k (.poly id tyApps cArgs₂ trArgs₂)]
  rfl

private theorem TyApp.aliasDepthLe_adt_consts_traits (bundle : PolyBundle)
    (inner : PolyTyId) (tArgs : List PolyTyId) (tyApps : List TyApp)
    (cArgs₁ cArgs₂ : List Int) (trArgs₁ trArgs₂ : List (TraitArg TyApp)) (k : Nat) :
    TyApp.aliasDepthLe bundle
      (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs₁ trArgs₁) cArgs₂ trArgs₂) k =
    TyApp.aliasDepthLe bundle
      (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs₁ trArgs₁) cArgs₁ trArgs₁) k := by
  rw [TyApp.aliasDepthLe_stripConstsTraits bundle k,
    TyApp.aliasDepthLe_stripConstsTraits bundle k
      (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs₁ trArgs₁) cArgs₁ trArgs₁)]
  simp only [TyApp.stripConstsTraits_poly, List.map_map, Function.comp_def]

private theorem stripConstsTraits_mkAdtSubApps (bundle : PolyBundle) (adt : PolyAdtDecl)
    (tArgs : List PolyTyId) (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp)) :
    (mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs).map TyApp.stripConstsTraits =
      (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs).map TyApp.stripConstsTraits := by
  apply List.ext_getElem
  · simp [mkAdtSubApps]
  · intro i _ _
    simp only [mkAdtSubApps, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    split <;> rfl

private theorem TyApp.aliasDepthLe_adt_mkAdtSubApps (bundle : PolyBundle)
    (adt : PolyAdtDecl) (inner : PolyTyId) (tArgs : List PolyTyId) (tyApps : List TyApp)
    (cArgs₁ cArgs₂ : List Int) (trArgs₁ trArgs₂ : List (TraitArg TyApp)) (k : Nat) :
    TyApp.aliasDepthLe bundle
      (.poly inner (mkAdtSubApps bundle adt tArgs tyApps cArgs₁ trArgs₁) cArgs₂ trArgs₂) k =
    TyApp.aliasDepthLe bundle
      (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs₁ trArgs₁) cArgs₁ trArgs₁) k := by
  rw [TyApp.aliasDepthLe_stripConstsTraits bundle k,
    TyApp.aliasDepthLe_stripConstsTraits bundle k
      (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs₁ trArgs₁) cArgs₁ trArgs₁)]
  simp only [TyApp.stripConstsTraits_poly, stripConstsTraits_mkAdtSubApps]

theorem TyApp.aliasDepthLe_mono (bundle : PolyBundle) :
    ∀ (k₁ k₂ : Nat) (t : TyApp),
      k₁ ≤ k₂ → TyApp.aliasDepthLe bundle t k₁ = true → TyApp.aliasDepthLe bundle t k₂ = true
  | _, _, .base _, _, _ => by unfold TyApp.aliasDepthLe; rfl
  | _, _, .assoc _ _, _, _ => by unfold TyApp.aliasDepthLe; rfl
  | k₁, k₂, .stripTrees inner, hle, h => by
    unfold TyApp.aliasDepthLe at h ⊢
    exact TyApp.aliasDepthLe_mono bundle k₁ k₂ inner hle h
  | k₁, k₂, .poly id tyApps cArgs trArgs, hle, h => by
    cases hpty : getPolyTy? bundle id with
    | error _ => unfold TyApp.aliasDepthLe; rw [hpty]
    | ok pty =>
      cases pty with
      | Pattern baseId _ =>
        cases k₁ with
        | zero =>
          rw [TyApp.aliasDepthLe_pattern_zero bundle id tyApps cArgs trArgs hpty] at h; cases h
        | succ k₁' =>
          cases k₂ with
          | zero => omega
          | succ k₂' =>
            rw [TyApp.aliasDepthLe_pattern_succ bundle id tyApps cArgs trArgs hpty] at h ⊢
            exact TyApp.aliasDepthLe_mono bundle k₁' k₂' (.poly baseId tyApps cArgs trArgs)
              (by omega) h
      | TypeVar depth vid =>
        by_cases hd : (depth == 0) = true
        · cases harg : tyApps[vid]? with
          | none =>
            rw [TyApp.aliasDepthLe_typeVar_none bundle id tyApps cArgs trArgs k₂ hpty hd harg]
          | some a =>
            have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
            rw [TyApp.aliasDepthLe_typeVar_some bundle id tyApps cArgs trArgs k₁ hpty hd harg] at h
            rw [TyApp.aliasDepthLe_typeVar_some bundle id tyApps cArgs trArgs k₂ hpty hd harg]
            exact TyApp.aliasDepthLe_mono bundle k₁ k₂ a hle h
        · unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only
          have hdf : (depth == 0) = false := Bool.eq_false_iff.mpr hd
          simp only [hdf, Bool.false_eq_true, ↓reduceIte]
      | TraitType _ _ _ _ _ =>
        unfold TyApp.aliasDepthLe at h; rw [hpty] at h; cases h
      | Adt declId tArgs _ _ =>
        cases hadt : findAdt? bundle declId with
        | error _ => unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only; rw [hadt]
        | ok adt =>
          cases hkind : adt.kind with
          | Alias inner =>
            cases k₁ with
            | zero =>
              rw [TyApp.aliasDepthLe_adt_alias_zero bundle id tyApps cArgs trArgs hpty hadt hkind] at h
              cases h
            | succ k₁' =>
              cases k₂ with
              | zero => omega
              | succ k₂' =>
                rw [TyApp.aliasDepthLe_adt_alias_succ bundle id tyApps cArgs trArgs hpty hadt hkind] at h ⊢
                exact TyApp.aliasDepthLe_mono bundle k₁' k₂'
                  (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs trArgs) cArgs trArgs)
                  (by omega) h
          | Struct _ | Enum _ | Union _ | Opaque =>
            unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only; rw [hadt]; dsimp only; rw [hkind]
      | Int _ | Bool | Char | RawByte | FnDef | FnPtr | RawPtr _ | DynMetadata _ | VTablePtr _ | Never
      | PtrMetadata _ | Ref _ _ | Box _ _ | Array _ _
      | Slice _ | DynTrait _ _ _ _ | Unsupported _ =>
        unfold TyApp.aliasDepthLe; rw [hpty]
termination_by k₁ _ t _ _ => (k₁, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; change _ < _; (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.stripTrees.sizeOf_spec]); omega)

section AliasFuelEq

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

theorem concretizesApp_aliasFuel_eq (κ : InstCtx T GF pc sem)
    (t : TyApp) (v : LLBCVal) (mv : MrValue) {k af₁ af₂ : Nat}
    (hdepth : TyApp.aliasDepthLe pc.bundle t k = true) (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
    concretizesApp κ t v mv af₁ = concretizesApp κ t v mv af₂ := by
  match t with
  | .base _ => unfold concretizesApp; rfl
  | .assoc _ _ => unfold concretizesApp; rfl
  | .stripTrees inner =>
    unfold TyApp.aliasDepthLe at hdepth
    unfold concretizesApp
    exact concretizesApp_aliasFuel_eq κ inner v mv hdepth hle₁ hle₂
  | .poly id tyApps cArgs trArgs =>
    unfold concretizesApp
    cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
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
            cases pty with
            | Pattern baseId _ =>
              dsimp only
              cases k with
              | zero =>
                rw [TyApp.aliasDepthLe_pattern_zero pc.bundle id tyApps cArgs trArgs hpty] at hdepth
                cases hdepth
              | succ k' =>
                rw [TyApp.aliasDepthLe_pattern_succ pc.bundle id tyApps cArgs trArgs hpty] at hdepth
                cases af₁ with
                | zero => omega
                | succ af₁' =>
                  cases af₂ with
                  | zero => omega
                  | succ af₂' =>
                    dsimp only
                    have ih := concretizesApp_aliasFuel_eq κ (.poly baseId tyApps cArgs trArgs) v mv
                      (k := k') (af₁ := af₁') (af₂ := af₂') hdepth (by omega) (by omega)
                    rw [ih]
            | TypeVar depth vid =>
              dsimp only
              by_cases hd : (depth == 0) = true
              · simp only [hd, ↓reduceIte]
                cases harg : tyApps[vid]? with
                | none => rfl
                | some a =>
                  have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                  rw [TyApp.aliasDepthLe_typeVar_some pc.bundle id tyApps cArgs trArgs k hpty hd harg] at hdepth
                  exact concretizesApp_aliasFuel_eq κ a v mv hdepth hle₁ hle₂
              · have hdf : (depth == 0) = false := Bool.eq_false_iff.mpr hd
                simp only [hdf, Bool.false_eq_true, ↓reduceIte]
            | TraitType _ _ _ _ _ =>
              unfold TyApp.aliasDepthLe at hdepth; rw [hpty] at hdepth; cases hdepth
            | Adt declId tArgs cArgs' trArgs' =>
              dsimp only
              split
              · rename_i adt mConsts' rTraits' hadt _
                cases hkind : adt.kind with
                | Alias inner =>
                  dsimp only
                  cases k with
                  | zero =>
                    rw [TyApp.aliasDepthLe_adt_alias_zero pc.bundle id tyApps cArgs trArgs hpty hadt hkind] at hdepth
                    cases hdepth
                  | succ k' =>
                    rw [TyApp.aliasDepthLe_adt_alias_succ pc.bundle id tyApps cArgs trArgs hpty hadt hkind] at hdepth
                    cases af₁ with
                    | zero => omega
                    | succ af₁' =>
                      cases af₂ with
                      | zero => omega
                      | succ af₂' =>
                        rw [← TyApp.aliasDepthLe_adt_mkAdtSubApps pc.bundle adt inner tArgs tyApps
                          cArgs mConsts' trArgs (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits') k'] at hdepth
                        have ih := concretizesApp_aliasFuel_eq κ
                          (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs)
                            mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                          v mv (k := k') (af₁ := af₁') (af₂ := af₂') hdepth (by omega) (by omega)
                        dsimp only
                        rw [ih]
                | Struct _ | Enum _ | Union _ | Opaque => rfl
              · rfl
            | Ref mutbl _ =>
              cases mutbl with
              | Mutable => cases v <;> rfl
              | Immutable => rfl
            | Int _ | Bool | Char | RawByte | FnDef | FnPtr | RawPtr _ | DynMetadata _ | VTablePtr _ | Never
            | PtrMetadata _ | Box _ _ | Array _ _
            | Slice _ | DynTrait _ _ _ _ | Unsupported _ => rfl
termination_by (k, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; change _ < _; (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.stripTrees.sizeOf_spec]); omega)

theorem evalOwnNoAddr_aliasFuel_eq (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) (t : TyApp) (γt : LLBCThreadId) (v : LLBCVal)
    {k af₁ af₂ : Nat}
    (hdepth : TyApp.aliasDepthLe pc.bundle t k = true) (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
    evalOwnNoAddr κ Φ t γt v af₁ = evalOwnNoAddr κ Φ t γt v af₂ := by
  match t with
  | .base _ => unfold evalOwnNoAddr; rfl
  | .assoc _ _ => unfold evalOwnNoAddr; rfl
  | .stripTrees inner =>
    unfold TyApp.aliasDepthLe at hdepth
    unfold evalOwnNoAddr
    exact evalOwnNoAddr_aliasFuel_eq κ Φ inner γt v hdepth hle₁ hle₂
  | .poly id tyApps cArgs trArgs =>
    unfold evalOwnNoAddr
    cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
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
            · cases pty with
              | Pattern baseId _ =>
                dsimp only
                cases k with
                | zero =>
                  rw [TyApp.aliasDepthLe_pattern_zero pc.bundle id tyApps cArgs trArgs hpty] at hdepth
                  cases hdepth
                | succ k' =>
                  rw [TyApp.aliasDepthLe_pattern_succ pc.bundle id tyApps cArgs trArgs hpty] at hdepth
                  cases af₁ with
                  | zero => omega
                  | succ af₁' =>
                    cases af₂ with
                    | zero => omega
                    | succ af₂' =>
                      exact evalOwnNoAddr_aliasFuel_eq κ Φ (.poly baseId tyApps cArgs trArgs) γt v
                        (k := k') (af₁ := af₁') (af₂ := af₂') hdepth (by omega) (by omega)
              | TypeVar depth vid =>
                dsimp only
                by_cases hd : (depth == 0) = true
                · simp only [hd, ↓reduceIte]
                  cases harg : tyApps[vid]? with
                  | none => rfl
                  | some a =>
                    have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                    rw [TyApp.aliasDepthLe_typeVar_some pc.bundle id tyApps cArgs trArgs k hpty hd harg] at hdepth
                    exact evalOwnNoAddr_aliasFuel_eq κ Φ a γt v hdepth hle₁ hle₂
                · have hdf : (depth == 0) = false := Bool.eq_false_iff.mpr hd
                  simp only [hdf, Bool.false_eq_true, ↓reduceIte]
              | TraitType _ _ _ _ _ =>
                unfold TyApp.aliasDepthLe at hdepth; rw [hpty] at hdepth; cases hdepth
              | Adt declId tArgs cArgs' trArgs' =>
                dsimp only
                cases hadt : findAdt? pc.bundle declId with
                | error _ => rfl
                | ok adt =>
                  cases resolveConstsAndTraitsLocal T pc.bundle
                      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
                  | error _ => rfl
                  | ok cr =>
                    rcases cr with ⟨mConsts', rTraits'⟩
                    dsimp only
                    cases hkind : adt.kind with
                    | Alias inner =>
                      dsimp only
                      cases k with
                      | zero =>
                        rw [TyApp.aliasDepthLe_adt_alias_zero pc.bundle id tyApps cArgs trArgs hpty hadt hkind] at hdepth
                        cases hdepth
                      | succ k' =>
                        rw [TyApp.aliasDepthLe_adt_alias_succ pc.bundle id tyApps cArgs trArgs hpty hadt hkind] at hdepth
                        cases af₁ with
                        | zero => omega
                        | succ af₁' =>
                          cases af₂ with
                          | zero => omega
                          | succ af₂' =>
                            rw [← TyApp.aliasDepthLe_adt_consts_traits pc.bundle inner tArgs tyApps
                              cArgs mConsts' trArgs (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits') k'] at hdepth
                            exact evalOwnNoAddr_aliasFuel_eq κ Φ
                              (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs trArgs)
                                mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                              γt v (k := k') (af₁ := af₁') (af₂ := af₂') hdepth (by omega) (by omega)
                    | Struct _ | Enum _ | Union _ | Opaque => rfl
              | Ref mutbl _ =>
                cases mutbl with
                | Mutable => cases v <;> rfl
                | Immutable => rfl
              | Box _ _ => cases v <;> rfl
              | Int _ | Bool | Char | RawByte | FnDef | FnPtr | RawPtr _ | DynMetadata _ | VTablePtr _ | Never
              | PtrMetadata _ | Array _ _
              | Slice _ | DynTrait _ _ _ _ | Unsupported _ => rfl
termination_by (k, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; change _ < _; (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.stripTrees.sizeOf_spec]); omega)

theorem evalOwnPlace_aliasFuel_eq (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    {k af₁ af₂ : Nat}
    (hdepth : TyApp.aliasDepthLe pc.bundle t k = true) (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
    evalOwnPlace κ Φ t γt p v af₁ = evalOwnPlace κ Φ t γt p v af₂ := by
  match t with
  | .base _ => unfold evalOwnPlace; rfl
  | .assoc _ _ => unfold evalOwnPlace; rfl
  | .stripTrees inner =>
    unfold TyApp.aliasDepthLe at hdepth
    unfold evalOwnPlace
    exact evalOwnPlace_aliasFuel_eq κ Φ inner γt p v hdepth hle₁ hle₂
  | .poly id tyApps cArgs trArgs =>
    unfold evalOwnPlace
    cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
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
            · cases pty with
              | Pattern baseId _ =>
                have hdepthOrig := hdepth
                dsimp only
                cases k with
                | zero =>
                  rw [TyApp.aliasDepthLe_pattern_zero pc.bundle id tyApps cArgs trArgs hpty] at hdepth
                  cases hdepth
                | succ k' =>
                  rw [TyApp.aliasDepthLe_pattern_succ pc.bundle id tyApps cArgs trArgs hpty] at hdepth
                  cases af₁ with
                  | zero => omega
                  | succ af₁' =>
                    cases af₂ with
                    | zero => omega
                    | succ af₂' =>
                      have hconcr : ∀ mv, concretizesApp κ (.poly id tyApps cArgs trArgs) v mv (af₁' + 1) =
                          concretizesApp κ (.poly id tyApps cArgs trArgs) v mv (af₂' + 1) :=
                        fun mv => concretizesApp_aliasFuel_eq κ (.poly id tyApps cArgs trArgs) v mv
                          hdepthOrig hle₁ hle₂
                      have hno := evalOwnNoAddr_aliasFuel_eq κ Φ (.poly baseId tyApps cArgs trArgs) γt v
                        (k := k') (af₁ := af₁') (af₂ := af₂') hdepth (by omega) (by omega)
                      simp only [hconcr, hno]
              | TypeVar depth vid =>
                dsimp only
                by_cases hd : (depth == 0) = true
                · simp only [hd, ↓reduceIte]
                  cases harg : tyApps[vid]? with
                  | none => rfl
                  | some a =>
                    have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                    rw [TyApp.aliasDepthLe_typeVar_some pc.bundle id tyApps cArgs trArgs k hpty hd harg] at hdepth
                    exact evalOwnPlace_aliasFuel_eq κ Φ a γt p v hdepth hle₁ hle₂
                · have hdf : (depth == 0) = false := Bool.eq_false_iff.mpr hd
                  simp only [hdf, Bool.false_eq_true, ↓reduceIte]
              | TraitType _ _ _ _ _ =>
                unfold TyApp.aliasDepthLe at hdepth; rw [hpty] at hdepth; cases hdepth
              | Adt declId tArgs cArgs' trArgs' =>
                dsimp only
                cases hadt : findAdt? pc.bundle declId with
                | error _ => rfl
                | ok adt =>
                  cases resolveConstsAndTraitsLocal T pc.bundle
                      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
                  | error _ => rfl
                  | ok cr =>
                    rcases cr with ⟨mConsts', rTraits'⟩
                    dsimp only
                    cases hkind : adt.kind with
                    | Alias inner =>
                      dsimp only
                      cases k with
                      | zero =>
                        rw [TyApp.aliasDepthLe_adt_alias_zero pc.bundle id tyApps cArgs trArgs hpty hadt hkind] at hdepth
                        cases hdepth
                      | succ k' =>
                        rw [TyApp.aliasDepthLe_adt_alias_succ pc.bundle id tyApps cArgs trArgs hpty hadt hkind] at hdepth
                        cases af₁ with
                        | zero => omega
                        | succ af₁' =>
                          cases af₂ with
                          | zero => omega
                          | succ af₂' =>
                            rw [← TyApp.aliasDepthLe_adt_consts_traits pc.bundle inner tArgs tyApps
                              cArgs mConsts' trArgs (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits') k'] at hdepth
                            exact evalOwnPlace_aliasFuel_eq κ Φ
                              (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs trArgs)
                                mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                              γt p v (k := k') (af₁ := af₁') (af₂ := af₂') hdepth (by omega) (by omega)
                    | Struct _ | Enum _ | Union _ | Opaque => rfl
              | Ref mutbl _ =>
                cases mutbl with
                | Mutable => cases v <;> rfl
                | Immutable => rfl
              | Box _ _ => cases v <;> rfl
              | Int _ | Bool | Char | RawByte | FnDef | FnPtr | RawPtr _ | DynMetadata _ | VTablePtr _ | Never
              | PtrMetadata _ | Array _ _
              | Slice _ | DynTrait _ _ _ _ | Unsupported _ => rfl
termination_by (k, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; change _ < _; (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.stripTrees.sizeOf_spec]); omega)

theorem evalShrPlace_aliasFuel_eq (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) (t : TyApp) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
    {k af₁ af₂ : Nat}
    (hdepth : TyApp.aliasDepthLe pc.bundle t k = true) (hle₁ : k ≤ af₁) (hle₂ : k ≤ af₂) :
    evalShrPlace κ Φ t γt q p v af₁ = evalShrPlace κ Φ t γt q p v af₂ := by
  match t with
  | .base _ => unfold evalShrPlace; rfl
  | .assoc _ _ => unfold evalShrPlace; rfl
  | .stripTrees inner =>
    unfold TyApp.aliasDepthLe at hdepth
    unfold evalShrPlace
    exact evalShrPlace_aliasFuel_eq κ Φ inner γt q p v hdepth hle₁ hle₂
  | .poly id tyApps cArgs trArgs =>
    unfold evalShrPlace
    cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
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
            cases pty with
            | Pattern baseId _ =>
              have hdepthOrig := hdepth
              dsimp only
              cases k with
              | zero =>
                rw [TyApp.aliasDepthLe_pattern_zero pc.bundle id tyApps cArgs trArgs hpty] at hdepth
                cases hdepth
              | succ k' =>
                cases af₁ with
                | zero => omega
                | succ af₁' =>
                  cases af₂ with
                  | zero => omega
                  | succ af₂' =>
                    have hconcr : ∀ mv, concretizesApp κ (.poly id tyApps cArgs trArgs) v mv (af₁' + 1) =
                        concretizesApp κ (.poly id tyApps cArgs trArgs) v mv (af₂' + 1) :=
                      fun mv => concretizesApp_aliasFuel_eq κ (.poly id tyApps cArgs trArgs) v mv
                        hdepthOrig hle₁ hle₂
                    simp only [hconcr]
            | TypeVar depth vid =>
              dsimp only
              by_cases hd : (depth == 0) = true
              · simp only [hd, ↓reduceIte]
                cases harg : tyApps[vid]? with
                | none => rfl
                | some a =>
                  have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                  rw [TyApp.aliasDepthLe_typeVar_some pc.bundle id tyApps cArgs trArgs k hpty hd harg] at hdepth
                  exact evalShrPlace_aliasFuel_eq κ Φ a γt q p v hdepth hle₁ hle₂
              · have hdf : (depth == 0) = false := Bool.eq_false_iff.mpr hd
                simp only [hdf, Bool.false_eq_true, ↓reduceIte]
            | TraitType _ _ _ _ _ =>
              unfold TyApp.aliasDepthLe at hdepth; rw [hpty] at hdepth; cases hdepth
            | Adt declId tArgs cArgs' trArgs' =>
              dsimp only
              cases hadt : findAdt? pc.bundle declId with
              | error _ => rfl
              | ok adt =>
                cases resolveConstsAndTraitsLocal T pc.bundle
                    { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
                | error _ => rfl
                | ok cr =>
                  rcases cr with ⟨mConsts', rTraits'⟩
                  dsimp only
                  cases hkind : adt.kind with
                  | Alias inner =>
                    dsimp only
                    cases k with
                    | zero =>
                      rw [TyApp.aliasDepthLe_adt_alias_zero pc.bundle id tyApps cArgs trArgs hpty hadt hkind] at hdepth
                      cases hdepth
                    | succ k' =>
                      rw [TyApp.aliasDepthLe_adt_alias_succ pc.bundle id tyApps cArgs trArgs hpty hadt hkind] at hdepth
                      cases af₁ with
                      | zero => omega
                      | succ af₁' =>
                        cases af₂ with
                        | zero => omega
                        | succ af₂' =>
                          rw [← TyApp.aliasDepthLe_adt_consts_traits pc.bundle inner tArgs tyApps
                            cArgs mConsts' trArgs (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits') k'] at hdepth
                          exact evalShrPlace_aliasFuel_eq κ Φ
                            (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs trArgs)
                              mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                            γt q p v (k := k') (af₁ := af₁') (af₂ := af₂') hdepth (by omega) (by omega)
                  | Struct _ | Enum _ | Union _ | Opaque => rfl
            | Ref mutbl _ =>
              cases mutbl with
              | Mutable => cases v <;> rfl
              | Immutable => rfl
            | Box _ _ => cases v <;> rfl
            | Int _ | Bool | Char | RawByte | FnDef | FnPtr | RawPtr _ | DynMetadata _ | VTablePtr _ | Never
            | PtrMetadata _ | Array _ _
            | Slice _ | DynTrait _ _ _ _ | Unsupported _ => rfl
termination_by (k, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; change _ < _; (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.stripTrees.sizeOf_spec]); omega)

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

theorem evalStepFuel_eq_of_noAlias (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF) {t : TyApp}
    (hno : TyApp.aliasDepthLe pc.bundle t 0 = true) (af : Nat) :
    evalStepFuel κ Φ t af = evalStep κ Φ t := by
  have hc : (fun v mv => concretizesApp κ t v mv af) = (fun v mv => concretizesApp κ t v mv 64) := by
    funext v mv; exact concretizesApp_aliasFuel_eq κ t v mv hno (Nat.zero_le _) (Nat.zero_le _)
  have ho : (fun γt v => evalOwnNoAddr κ Φ t γt v af) = (fun γt v => evalOwnNoAddr κ Φ t γt v 64) := by
    funext γt v; exact evalOwnNoAddr_aliasFuel_eq κ Φ t γt v hno (Nat.zero_le _) (Nat.zero_le _)
  have hp : (fun γt p v => evalOwnPlace κ Φ t γt p v af) = (fun γt p v => evalOwnPlace κ Φ t γt p v 64) := by
    funext γt p v; exact evalOwnPlace_aliasFuel_eq κ Φ t γt p v hno (Nat.zero_le _) (Nat.zero_le _)
  have hs : (fun γt q p v => evalShrPlace κ Φ t γt q p v af) = (fun γt q p v => evalShrPlace κ Φ t γt q p v 64) := by
    funext γt q p v; exact evalShrPlace_aliasFuel_eq κ Φ t γt q p v hno (Nat.zero_le _) (Nat.zero_le _)
  simp only [evalStepFuel, evalStep, hc, ho, hp, hs]

theorem evalStepFuel_evalTyAppPreds_eq_of_noAlias (κ : InstCtx T GF pc sem) {t : TyApp}
    (hno : TyApp.aliasDepthLe pc.bundle t 0 = true) (af : Nat) :
    evalStepFuel κ (evalTyAppPreds κ) t af = evalTyAppPreds κ t := by
  rw [evalStepFuel_eq_of_noAlias κ (evalTyAppPreds κ) hno af, ← evalTyAppPreds_unfold]

end AliasFuelEq

end AliasFuelIndependence

/-! ## Section 2: Step-Indexed Substitution Transport (`evalTyAppPreds_subst`) -/

section StepIndexedSubstitution

private theorem inBounds_map_poly_subst {xs : List PolyTyId} {ts : List TyApp} {cs : List Int}
    {trs : List (TraitArg TyApp)} {nt nb : Nat}
    (hbd : ∀ t ∈ ts, t.inBounds nt nb = true)
    (hbdTr : ∀ tr ∈ trs, TyApp.inBounds.inBoundsTraitArg nt nb tr = true) :
    ∀ x ∈ xs.map (fun tid => TyApp.poly tid ts cs trs), x.inBounds nt nb = true := by
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨tid, _, rfl⟩
  rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨hbd, hbdTr⟩

private theorem subst_map_poly_subst (tySub : List TyApp) (cSub : List Int)
    (trSub : List (TraitArg TyApp)) (assocSub : Nat → Nat → Option TyApp)
    (xs : List PolyTyId) (ts : List TyApp) (cs : List Int) (trs : List (TraitArg TyApp)) :
    (xs.map (fun tid => TyApp.poly tid ts cs trs)).map (TyApp.subst tySub cSub trSub assocSub) =
      xs.map (fun tid => TyApp.poly tid (ts.map (TyApp.subst tySub cSub trSub assocSub)) cs
        (trs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub))) := by
  simp only [List.map_map, Function.comp_def, TyApp.subst_poly]

private structure SubstCtx (T : Type) [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) {sem : SemCtx T GF pc} where
  κ_caller : InstCtx T GF pc sem
  κ_callee : InstCtx T GF pc sem
  tySub : List TyApp
  cSub : List Int
  trSub : List (TraitArg TyApp)
  assocSub : Nat → Nat → Option TyApp
  htyLen : κ_callee.tyArgs.length = tySub.length
  hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
    κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
    ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
      if I.resolvedTy.isPointeeOnly && !allowPo then
        throw s!"pointee-only base type arg {i} cannot be used by value"
      else Pure.pure I.resolvedTy
  htrLen : κ_callee.traitArgs.length = trSub.length
  htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
    κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
    TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef
  hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
    match assocSub c aid with
    | some a =>
      ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
        ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
          if I.resolvedTy.isPointeeOnly && !allowPo then
            throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
          else Pure.pure I.resolvedTy
    | none =>
      κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
        κ_caller.traitArgs[c]?.bind (·.assocSem aid)
  htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
    c < κ_callee.traitArgs.length → trSub[c]? = some ta →
    match ta with
    | .clause c' =>
      (assocSub c aid = some (.assoc c' aid)) ∨
      (assocSub c aid = none ∧
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c']?.bind (·.assocSem aid))
    | .concrete _ assocTys =>
      match (assocTys.find? (·.1 == aid)).map (·.2) with
      | some a => assocSub c aid = some a
      | none =>
        ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
          ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
            match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
            | some I => I.concretizes v mv
            | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
          (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
           else iprop(⌜False⌝)))
  htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
    c < κ_callee.traitArgs.length → trSub[c]? = some ta →
    match ta with
    | .concrete _ assocTys =>
      match (assocTys.find? (·.1 == aid)).map (·.2) with
      | none =>
        (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
          (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
          ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
            match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
            | some I => I.ownNoAddr γt v
            | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
          (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
           else iprop(⌜False⌝)))) ∧
        (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
          (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
          ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
            match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
            | some I => I.ownPlace γt p v
            | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
          (if isPureScalarTy rty.ty then
            iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
              concretizesResolvedTy T pc rty.ty v mv)
           else iprop(⌜False⌝)))) ∧
        (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
          ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
            match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
            | some I => I.shrPlace γt q p v
            | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
          (if isPureScalarTy rty.ty then
            iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
              concretizesResolvedTy T pc rty.ty v mv)
           else iprop(⌜False⌝))))
      | some _ => True
    | .clause _ => True

private structure SubstFuelPreds {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) (aliasFuel : Nat) : Prop where
  htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
    af ≤ max aliasFuel 64 →
    ctx.κ_callee.tyArgs[i]? = some I → ctx.tySub[i]? = some a →
    I.preds = evalStepFuel ctx.κ_caller (evalTyAppPreds ctx.κ_caller) a af
  hassocPreds : ∀ (c aid : Nat), c < ctx.κ_callee.traitArgs.length →
    match ctx.assocSub c aid with
    | some a =>
      ∃ I, ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
        (∀ (af : Nat), af ≤ max aliasFuel 64 →
          I.preds = evalStepFuel ctx.κ_caller (evalTyAppPreds ctx.κ_caller) a af)
    | none =>
      ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
        ctx.κ_caller.traitArgs[c]?.bind (·.assocSem aid)

section Helpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

omit [LLBCBaseGS GF] in
private theorem later_distLater_ownPlace_subst {n : Nat}
    {P₁ P₂ : SemTyPreds GF} (hdist : OFE.DistLater n P₁ P₂)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    iprop(▷ P₁.ownPlace γt p v) ≡{n}≡ iprop(▷ P₂.ownPlace γt p v) :=
  (BILaterContractive.toContractive (PROP := IProp GF)).distLater_dist fun m hm =>
    (SemTyPreds.dist_iff.mp (hdist m hm)).2.2.1 γt p v

omit [LLBCBaseGS GF] in
private theorem later_distLater_shrPlace_subst {n : Nat}
    {P₁ P₂ : SemTyPreds GF} (hdist : OFE.DistLater n P₁ P₂)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    iprop(▷ P₁.shrPlace γt q p v) ≡{n}≡ iprop(▷ P₂.shrPlace γt q p v) :=
  (BILaterContractive.toContractive (PROP := IProp GF)).distLater_dist fun m hm =>
    (SemTyPreds.dist_iff.mp (hdist m hm)).2.2.2 γt q p v

omit [LLBCBaseGS GF] in
private theorem later_distLater_ownNoAddr_subst {n : Nat}
    {P₁ P₂ : SemTyPreds GF} (hdist : OFE.DistLater n P₁ P₂)
    (γt : LLBCThreadId) (v : LLBCVal) :
    iprop(▷ P₁.ownNoAddr γt v) ≡{n}≡ iprop(▷ P₂.ownNoAddr γt v) :=
  (BILaterContractive.toContractive (PROP := IProp GF)).distLater_dist fun m hm =>
    (SemTyPreds.dist_iff.mp (hdist m hm)).2.1 γt v

private theorem SubstFuelPreds.to64 {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {ctx : SubstCtx T pc (sem := sem)} {aliasFuel : Nat}
    (hf : SubstFuelPreds ctx aliasFuel) : SubstFuelPreds ctx 64 where
  htyPreds i I a af haf := hf.htyPreds i I a af (by omega)
  hassocPreds c aid hc := by
    have hs := hf.hassocPreds c aid hc
    cases ha : ctx.assocSub c aid with
    | none => rw [ha] at hs; exact hs
    | some a =>
      rw [ha] at hs
      obtain ⟨I, hI, hp⟩ := hs
      exact ⟨I, hI, fun af haf => hp af (by omega)⟩

private theorem SubstFuelPreds.toPred {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {ctx : SubstCtx T pc (sem := sem)} {aliasFuel' : Nat}
    (hf : SubstFuelPreds ctx (aliasFuel' + 1)) : SubstFuelPreds ctx aliasFuel' where
  htyPreds i I a af haf := hf.htyPreds i I a af (by omega)
  hassocPreds c aid hc := by
    have hs := hf.hassocPreds c aid hc
    cases ha : ctx.assocSub c aid with
    | none => rw [ha] at hs; exact hs
    | some a =>
      rw [ha] at hs
      obtain ⟨I, hI, hp⟩ := hs
      exact ⟨I, hI, fun af haf => hp af (by omega)⟩

private theorem SubstFuelPreds.concretizesApp_subst {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) {aliasFuel : Nat}
    (hf : SubstFuelPreds ctx aliasFuel)
    (t : TyApp) (v : LLBCVal) (mv : MrValue)
    (hbd : t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) :
    concretizesApp ctx.κ_callee t v mv aliasFuel ⊣⊢@{IProp GF}
      concretizesApp ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) v mv aliasFuel :=
  LLBC.concretizesApp_subst pc ctx.κ_caller ctx.κ_callee ctx.tySub ctx.cSub ctx.trSub ctx.assocSub
    aliasFuel ctx.htyLen ctx.hty
    (fun i I a v' mv' af haf h1 h2 =>
      BIBase.BiEntails.of_eq (congrArg (fun P => P.concretizes v' mv') (hf.htyPreds i I a af haf h1 h2)))
    ctx.htrLen ctx.htr ctx.hassoc
    (fun c aid hc => by
      have hs := hf.hassocPreds c aid hc
      cases ha : ctx.assocSub c aid with
      | none => rw [ha] at hs; exact hs
      | some a =>
        rw [ha] at hs
        obtain ⟨I, hI, hp⟩ := hs
        exact ⟨I, hI, fun v' mv' af haf =>
          BIBase.BiEntails.of_eq (congrArg (fun P => P.concretizes v' mv') (hp af haf))⟩)
    ctx.htrAssoc t v mv hbd

private theorem SubstFuelPreds.concretizesList_subst {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) {aliasFuel : Nat}
    (hf : SubstFuelPreds ctx aliasFuel)
    (ts : List TyApp) (vs : List LLBCVal) (mvs : List MrValue)
    (hbd : ∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) :
    concretizesList ctx.κ_callee aliasFuel ts vs mvs ⊣⊢@{IProp GF}
      concretizesList ctx.κ_caller aliasFuel
        (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) vs mvs :=
  LLBC.concretizesList_subst pc ctx.κ_caller ctx.κ_callee ctx.tySub ctx.cSub ctx.trSub ctx.assocSub
    aliasFuel ctx.htyLen ctx.hty
    (fun i I a v' mv' af haf h1 h2 =>
      BIBase.BiEntails.of_eq (congrArg (fun P => P.concretizes v' mv') (hf.htyPreds i I a af haf h1 h2)))
    ctx.htrLen ctx.htr ctx.hassoc
    (fun c aid hc => by
      have hs := hf.hassocPreds c aid hc
      cases ha : ctx.assocSub c aid with
      | none => rw [ha] at hs; exact hs
      | some a =>
        rw [ha] at hs
        obtain ⟨I, hI, hp⟩ := hs
        exact ⟨I, hI, fun v' mv' af haf =>
          BIBase.BiEntails.of_eq (congrArg (fun P => P.concretizes v' mv') (hp af haf))⟩)
    ctx.htrAssoc ts vs mvs hbd

omit [LLBCBaseGS GF] in
private theorem customAdt_argPreds_fst_subst
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp)
    (f₁ f₂ : TyApp × ResolvedTy → ResolvedTy × SemTyPreds GF)
    (hf₁ : ∀ x, (f₁ x).1 = x.2) (hf₂ : ∀ x, (f₂ x).1 = x.2) :
    ∀ (subApps : List TyApp) (rSub : List ResolvedTy),
      ((subApps.zip rSub).map f₁).map (·.1) =
        (((subApps.map (TyApp.subst tySub cSub trSub assocSub)).zip rSub).map f₂).map (·.1)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: subApps', r :: rSub' => by
    simp only [List.map_cons, List.zip_cons_cons, hf₁ (a, r),
      hf₂ (a.subst tySub cSub trSub assocSub, r),
      customAdt_argPreds_fst_subst tySub cSub trSub assocSub f₁ f₂ hf₁ hf₂ subApps' rSub']

private theorem evalStep_customAdt_subst_dist {n : Nat}
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) (hf : SubstFuelPreds ctx 64)
    (hΦ : ∀ (t : TyApp), t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
        (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
    (entry : SemAdtEntry T GF pc)
    (subApps : List TyApp) (rSub : List ResolvedTy) (mConsts' : List Int) (rty : ResolvedTy)
    (hbd : ∀ a ∈ subApps, a.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) :
    entry.mkPreds ((subApps.zip rSub).map fun (a, r) =>
      (r, if entry.isContractive then
          { evalTyAppPreds ctx.κ_callee a with concretizes := concretizesApp ctx.κ_callee a }
        else
          { (evalTyAppPreds ctx.κ_callee a).later with concretizes := concretizesApp ctx.κ_callee a }))
      mConsts' rty ≡{n}≡
    entry.mkPreds (((subApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)).zip rSub).map fun (a, r) =>
      (r, if entry.isContractive then
          { evalTyAppPreds ctx.κ_caller a with concretizes := concretizesApp ctx.κ_caller a }
        else
          { (evalTyAppPreds ctx.κ_caller a).later with concretizes := concretizesApp ctx.κ_caller a }))
      mConsts' rty := by
  have hconcr : ∀ a, a.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      ∀ v mv, concretizesApp ctx.κ_callee a v mv 64 =
        concretizesApp ctx.κ_caller (a.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) v mv 64 :=
    fun a ha v mv => BIBase.BiEntails.to_eq (hf.concretizesApp_subst ctx a v mv ha)
  cases hc : entry.isContractive
  · have hfst := customAdt_argPreds_fst_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub
      (fun (a, r) => (r, if false then
          { evalTyAppPreds ctx.κ_callee a with concretizes := concretizesApp ctx.κ_callee a }
        else
          { (evalTyAppPreds ctx.κ_callee a).later with concretizes := concretizesApp ctx.κ_callee a }))
      (fun (a, r) => (r, if false then
          { evalTyAppPreds ctx.κ_caller a with concretizes := concretizesApp ctx.κ_caller a }
        else
          { (evalTyAppPreds ctx.κ_caller a).later with concretizes := concretizesApp ctx.κ_caller a }))
      (fun _ => rfl) (fun _ => rfl) subApps rSub
    refine entry.mkPreds_ne hfst ?_
    clear hfst
    induction subApps generalizing rSub with
    | nil => cases rSub <;> exact .nil
    | cons a subApps' ih =>
      cases rSub with
      | nil => exact .nil
      | cons r rSub' =>
        simp only [List.map_cons, List.zip_cons_cons, Bool.false_eq_true, ↓reduceIte]
        refine .cons ?_ (ih rSub' (fun x hx => hbd x (List.mem_cons_of_mem _ hx)))
        have ha_bd := hbd a (by simp)
        have hdist := hΦ a ha_bd
        rw [SemTyPreds.dist_iff]
        refine ⟨fun v mv => OFE.Dist.of_eq (hconcr a ha_bd v mv),
          fun γt v => later_distLater_ownNoAddr_subst hdist γt v,
          fun γt p v => later_distLater_ownPlace_subst hdist γt p v,
          fun γt q p v => later_distLater_shrPlace_subst hdist γt q p v⟩
  · have hfst := customAdt_argPreds_fst_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub
      (fun (a, r) => (r, if true then
          { evalTyAppPreds ctx.κ_callee a with concretizes := concretizesApp ctx.κ_callee a }
        else
          { (evalTyAppPreds ctx.κ_callee a).later with concretizes := concretizesApp ctx.κ_callee a }))
      (fun (a, r) => (r, if true then
          { evalTyAppPreds ctx.κ_caller a with concretizes := concretizesApp ctx.κ_caller a }
        else
          { (evalTyAppPreds ctx.κ_caller a).later with concretizes := concretizesApp ctx.κ_caller a }))
      (fun _ => rfl) (fun _ => rfl) subApps rSub
    refine entry.mkPreds_contractive hc hfst ?_
    clear hfst
    induction subApps generalizing rSub with
    | nil => cases rSub <;> exact .nil
    | cons a subApps' ih =>
      cases rSub with
      | nil => exact .nil
      | cons r rSub' =>
        simp only [List.map_cons, List.zip_cons_cons, ↓reduceIte]
        refine .cons ?_ (ih rSub' (fun x hx => hbd x (List.mem_cons_of_mem _ hx)))
        have ha_bd := hbd a (by simp)
        intro m hm
        have hdist := SemTyPreds.dist_iff.mp (hΦ a ha_bd m hm)
        rw [SemTyPreds.dist_iff]
        refine ⟨fun v mv => OFE.Dist.of_eq (hconcr a ha_bd v mv),
          hdist.2.1, hdist.2.2.1, hdist.2.2.2⟩

private noncomputable def evalOwnNoAddrAdtBody
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (fAlias : PolyTyId → List Int → List (TraitArg TyApp) → Nat → IProp GF)
    (fBox : TyApp → MrPlace → LLBCVal → IProp GF)
    (fList : List TyApp → List LLBCVal → IProp GF)
    (rty : ResolvedTy) (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (v : LLBCVal) (aliasFuel : Nat)
    (declId : Nat) (tArgs : List PolyTyId) (cArgs' : List PolyConst) (trArgs' : List TraitRefId) :
    IProp GF :=
  let monoEnv : MonoEnv := { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
  match findAdt? pc.bundle declId,
        resolveConstsAndTraitsLocal T pc.bundle monoEnv cArgs' trArgs' 63 with
  | .ok adt, .ok (mConsts', rTraits') =>
    let subApps := tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    match adt.kind with
    | .Alias inner =>
      match aliasFuel with
      | 0 => iprop(⌜False⌝)
      | af' + 1 => fAlias inner mConsts' subTrArgs af'
    | _ =>
      match sem.adtEnv declId with
      | some entry =>
        match TyApp.resolveList? T pc κ subApps true 64 with
        | .ok rSub =>
          let argPreds := (subApps.zip rSub).map fun (a, r) =>
            (r, if entry.isContractive then { Φ a with concretizes := concretizesApp κ a }
                else { (Φ a).later with concretizes := concretizesApp κ a })
          (entry.mkPreds argPreds mConsts' rty).ownNoAddr γt v
        | .error _ => iprop(⌜False⌝)
      | none =>
        if adt.isBox then
          match subApps[0]? with
          | some innerApp =>
            match v with
            | .box p' inner_v =>
              iprop(∃ (id : AllocId) (sz : Size) (al : Align),
                ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
                  p'.ptr.metadata = none ∧
                  p'.aligned = true ∧
                  0 < p'.ptr.thin_pointer.addr ∧
                  al.isAligned p'.ptr.thin_pointer.addr = true ∧
                  (match TyApp.resolve? T pc κ innerApp false 64 with
                   | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
                   | .error _ => False)⌝ ∗
                stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
                fBox innerApp p' inner_v)
            | _ => iprop(⌜False⌝)
          | none => iprop(⌜False⌝)
        else if adt.isUnsafeCell then
          match v, rty.ty.layout? T with
          | .unsafeCell cid bs, some (.Sized sz _) =>
            iprop(⌜bs.length = sz.bytesNat⌝ ∗ pcellAuth cid (some bs) ∗
              (∃ q_idle, pcellPark cid 1 q_idle))
          | _, _ => iprop(⌜False⌝)
        else
          match adt.kind with
          | .Struct fields =>
            match rty.ty, v with
            | .Tuple _ _ none, .tuple vs =>
              iprop(⌜vs.length = fields.length⌝ ∗
                fList (fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)) vs)
            | _, _ => iprop(⌜False⌝)
          | .Enum variants =>
            match rty.ty, v with
            | .Enum vmap _ _ _ _, .variant d vs =>
              match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
              | some (_, _, vFields), some _ =>
                iprop(⌜vs.length = vFields.length⌝ ∗
                  fList (vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)) vs)
              | _, _ => iprop(⌜False⌝)
            | _, _ => iprop(⌜False⌝)
          | .Union _ => iprop(∃ cs : List (List ByteVal), ⌜v = LLBCVal.union cs⌝)
          | .Opaque | .Alias _ => iprop(⌜False⌝)
  | _, _ => iprop(⌜False⌝)

private theorem evalOwnNoAddr_adt_subst_dist {n : Nat}
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) {aliasFuel : Nat}
    (hf : SubstFuelPreds ctx aliasFuel)
    (hΦ : ∀ (t : TyApp), t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
        (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
    (rty : ResolvedTy) (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (v : LLBCVal)
    (declId : Nat) (tArgs : List PolyTyId) (cArgs' : List PolyConst) (trArgs' : List TraitRefId)
    (hbd : ∀ a ∈ tyApps, a.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
    (hbdTr : ∀ tr ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length tr = true)
    (fAlias₁ fAlias₂ : PolyTyId → List Int → List (TraitArg TyApp) → Nat → IProp GF)
    (fBox₁ fBox₂ : TyApp → MrPlace → LLBCVal → IProp GF)
    (fList₁ fList₂ : List TyApp → List LLBCVal → IProp GF)
    (hAlias : ∀ inner mConsts' subTrArgs af', aliasFuel = af' + 1 →
      (∀ tr ∈ subTrArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length tr = true) →
      fAlias₁ inner mConsts' subTrArgs af' ≡{n}≡
        fAlias₂ inner mConsts' (subTrArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) af')
    (hBox : ∀ innerApp p' inner_v,
      innerApp.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      sizeOf inner_v < sizeOf v →
      fBox₁ innerApp p' inner_v ≡{n}≡ fBox₂ (innerApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) p' inner_v)
    (hList : ∀ ts vs,
      (∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) →
      sizeOf vs < sizeOf v →
      fList₁ ts vs ≡{n}≡ fList₂ (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) vs) :
    evalOwnNoAddrAdtBody ctx.κ_callee (evalTyAppPreds ctx.κ_callee) fAlias₁ fBox₁ fList₁
      rty rTys tyApps cArgs rTrs trArgs γt v aliasFuel declId tArgs cArgs' trArgs' ≡{n}≡
    evalOwnNoAddrAdtBody ctx.κ_caller (evalTyAppPreds ctx.κ_caller) fAlias₂ fBox₂ fList₂
      rty rTys (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
      cArgs rTrs (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
      γt v aliasFuel declId tArgs cArgs' trArgs' := by
  unfold evalOwnNoAddrAdtBody
  dsimp only
  cases findAdt? pc.bundle declId with
  | error _ => exact .rfl
  | ok adt =>
    cases resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
    | error _ => exact .rfl
    | ok cr =>
      rcases cr with ⟨mConsts', rTraits'⟩
      dsimp only
      have hsubBd := inBounds_map_poly_subst (xs := tArgs) (cs := cArgs) (trs := trArgs) hbd hbdTr
      have hsubTrBd := buildTraitArgs_inBounds (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hbd hbdTr
      have hsubEq := TyApp.resolveList?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
        (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)) true hsubBd
      rw [subst_map_poly_subst] at hsubEq
      by_cases hal : ∃ inner, adt.kind = .Alias inner
      · rcases hal with ⟨inner, hkind⟩
        simp only [hkind]
        cases aliasFuel with
        | zero => exact .rfl
        | succ af' =>
          rw [← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits']
          exact hAlias inner mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits') af' rfl hsubTrBd
      · have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun inner h => hal ⟨inner, h⟩
        have hmatch : ∀ {α : Type _} (x : PolyTyId → α) (y : α),
            (match adt.kind with | .Alias inner => x inner | _ => y) = y := by
          intro α x y
          cases hk : adt.kind with
          | Alias inner => exact absurd hk (hnotAlias inner)
          | _ => rfl
        rw [hmatch, hmatch]
        cases sem.adtEnv declId with
        | some entry =>
          rw [← hsubEq,
            ← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub tArgs tyApps cArgs trArgs]
          cases TyApp.resolveList? T pc ctx.κ_callee
              (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)) true 64 with
          | error _ => exact .rfl
          | ok rSub =>
            exact (SemTyPreds.dist_iff.mp
              (evalStep_customAdt_subst_dist ctx hf.to64 hΦ entry _ rSub mConsts' rty hsubBd)).2.1 γt v
        | none =>
          by_cases hbox : adt.isBox
          · simp only [hbox, ↓reduceIte]
            rw [← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub tArgs tyApps cArgs trArgs]
            conv => rhs; rw [List.getElem?_map]
            cases h0 : (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))[0]? with
            | none => dsimp only; exact .rfl
            | some innerApp =>
              dsimp only
              have hinnerBd := hsubBd innerApp (List.mem_of_getElem? h0)
              have hinnerEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                innerApp false hinnerBd
              cases v with
              | box p' inner_v =>
                dsimp only
                rw [hinnerEq]
                refine exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => ?_
                exact sep_ne.ne .rfl (sep_ne.ne .rfl
                  (hBox innerApp p' inner_v hinnerBd (by simp only [LLBCVal.box.sizeOf_spec]; omega)))
              | _ => exact .rfl
          · simp only [hbox, Bool.false_eq_true, ↓reduceIte]
            by_cases huc : adt.isUnsafeCell
            · simp only [huc, ↓reduceIte]; exact .rfl
            · simp only [huc, Bool.false_eq_true, ↓reduceIte]
              cases hkind : adt.kind with
              | Struct fields =>
                dsimp only
                cases rty.ty with
                | Tuple _ _ tail =>
                  cases tail with
                  | some _ => exact .rfl
                  | none =>
                    cases v with
                    | tuple vs =>
                      refine sep_ne.ne .rfl ?_
                      rw [← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub tArgs tyApps cArgs trArgs,
                        ← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                        ← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub fields
                          (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)) mConsts'
                          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                      exact hList _ vs (inBounds_map_poly_subst hsubBd hsubTrBd)
                        (by simp only [LLBCVal.tuple.sizeOf_spec]; omega)
                    | _ => exact .rfl
                | _ => exact .rfl
              | Enum variants =>
                dsimp only
                cases rty.ty with
                | Enum vmap _ _ _ _ =>
                  cases v with
                  | variant d vs =>
                    dsimp only
                    cases variants.find? (fun (_, vd, _) => vd == d) with
                    | none => exact .rfl
                    | some vf =>
                      rcases vf with ⟨_, _, vFields⟩
                      cases vmap.get d with
                      | none => exact .rfl
                      | some _ =>
                        refine sep_ne.ne .rfl ?_
                        rw [← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub tArgs tyApps cArgs trArgs,
                          ← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                          ← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub vFields
                            (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)) mConsts'
                            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                        exact hList _ vs (inBounds_map_poly_subst hsubBd hsubTrBd)
                          (by simp only [LLBCVal.variant.sizeOf_spec]; omega)
                  | _ => exact .rfl
                | _ => exact .rfl
              | Union _ | Opaque => exact .rfl
              | Alias inner => exact absurd hkind (hnotAlias inner)

private noncomputable def evalOwnPlaceAdtBody
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (fAlias : PolyTyId → List Int → List (TraitArg TyApp) → Nat → IProp GF)
    (fBox : TyApp → MrPlace → LLBCVal → IProp GF)
    (fFields : List TyApp → List (Offset × Ty) → List LLBCVal → IProp GF)
    (fList : List TyApp → List LLBCVal → IProp GF)
    (rty : ResolvedTy) (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat)
    (declId : Nat) (tArgs : List PolyTyId) (cArgs' : List PolyConst) (trArgs' : List TraitRefId) :
    IProp GF :=
  let monoEnv : MonoEnv := { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
  match findAdt? pc.bundle declId,
        resolveConstsAndTraitsLocal T pc.bundle monoEnv cArgs' trArgs' 63 with
  | .ok adt, .ok (mConsts', rTraits') =>
    let subApps := tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    match adt.kind with
    | .Alias inner =>
      match aliasFuel with
      | 0 => iprop(⌜False⌝)
      | af' + 1 => fAlias inner mConsts' subTrArgs af'
    | _ =>
      match sem.adtEnv declId with
      | some entry =>
        match TyApp.resolveList? T pc κ subApps true 64 with
        | .ok rSub =>
          let argPreds := (subApps.zip rSub).map fun (a, r) =>
            (r, if entry.isContractive then { Φ a with concretizes := concretizesApp κ a }
                else { (Φ a).later with concretizes := concretizesApp κ a })
          (entry.mkPreds argPreds mConsts' rty).ownPlace γt p v
        | .error _ => iprop(⌜False⌝)
      | none =>
        if adt.isBox then
          match subApps[0]? with
          | some innerApp =>
            match v with
            | .box p' inner_v =>
              iprop(∃ (id : AllocId) (sz : Size) (al : Align),
                ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
                  p'.ptr.metadata = none ∧
                  p'.aligned = true ∧
                  0 < p'.ptr.thin_pointer.addr ∧
                  al.isAligned p'.ptr.thin_pointer.addr = true ∧
                  (match TyApp.resolve? T pc κ innerApp false 64 with
                   | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
                   | .error _ => False)⌝ ∗
                live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
                stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
                fBox innerApp p' inner_v)
            | _ => iprop(⌜False⌝)
          | none => iprop(⌜False⌝)
        else if adt.isUnsafeCell then
          match v, rty.ty.layout? T with
          | .unsafeCell cid bs, some (.Sized sz _) =>
            iprop(⌜bs.length = sz.bytesNat⌝ ∗
              live_place_pts_raw T pc.env p (.own 1) bs rty.ty ∗
              pcellAuth cid (some bs) ∗
              (∃ q_idle, pcellPark cid 1 q_idle))
          | _, _ => iprop(⌜False⌝)
        else
          match adt.kind with
          | .Struct fields =>
            let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
            match rty.ty, v with
            | .Tuple sizedFields head none, .tuple vs =>
              if vs.length == sizedFields.length && vs.length == fieldApps.length then
                if tupleFieldsAligned T p sizedFields then
                  iprop(∃ id off, place_meta T p rty.ty id off ∗
                    fFields fieldApps sizedFields vs ∗
                    ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
                      ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
                        live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
                else
                  iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
                    live_place_pts T pc.env p (.own 1) (.Tuple mvs) rty.ty ∗
                    concretizesList κ 64 fieldApps vs mvs ∗
                    fList fieldApps vs)
              else iprop(⌜False⌝)
            | _, _ => iprop(⌜False⌝)
          | .Enum variants =>
            match rty.ty, v with
            | .Enum vmap _ _ size _, .variant d vs =>
              match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
              | some (_, _, vFields), some var =>
                let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                match var.ty with
                | .Tuple vSized _ none =>
                  if vs.length == vSized.length && vs.length == vFieldApps.length then
                    if intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
                       tupleFieldsAligned T p vSized then
                      iprop(∃ id off, place_meta T p rty.ty id off ∗
                        fFields vFieldApps vSized vs ∗
                        ([∗list] e ∈ var.tagger.entries,
                          ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
                            live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs) ∗
                        ([∗list] g ∈ complementGaps size
                            (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
                          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
                            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
                    else
                      iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
                        live_place_pts T pc.env p (.own 1) (.Variant d (.Tuple mvs)) rty.ty ∗
                        concretizesList κ 64 vFieldApps vs mvs ∗
                        fList vFieldApps vs)
                  else iprop(⌜False⌝)
                | _ => iprop(⌜False⌝)
              | _, _ => iprop(⌜False⌝)
            | _, _ => iprop(⌜False⌝)
          | .Union _ =>
            iprop(∃ cs : List (List ByteVal), ⌜v = LLBCVal.union cs⌝ ∗
              live_place_pts T pc.env p (.own 1) (.Union cs) rty.ty)
          | .Opaque | .Alias _ => iprop(⌜False⌝)
  | _, _ => iprop(⌜False⌝)

private theorem evalOwnPlace_adt_subst_dist {n : Nat}
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) {aliasFuel : Nat}
    (hf : SubstFuelPreds ctx aliasFuel)
    (hΦ : ∀ (t : TyApp), t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
        (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
    (rty : ResolvedTy) (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (declId : Nat) (tArgs : List PolyTyId) (cArgs' : List PolyConst) (trArgs' : List TraitRefId)
    (hbd : ∀ a ∈ tyApps, a.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
    (hbdTr : ∀ tr ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length tr = true)
    (fAlias₁ fAlias₂ : PolyTyId → List Int → List (TraitArg TyApp) → Nat → IProp GF)
    (fBox₁ fBox₂ : TyApp → MrPlace → LLBCVal → IProp GF)
    (fFields₁ fFields₂ : List TyApp → List (Offset × Ty) → List LLBCVal → IProp GF)
    (fList₁ fList₂ : List TyApp → List LLBCVal → IProp GF)
    (hAlias : ∀ inner mConsts' subTrArgs af', aliasFuel = af' + 1 →
      (∀ tr ∈ subTrArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length tr = true) →
      fAlias₁ inner mConsts' subTrArgs af' ≡{n}≡
        fAlias₂ inner mConsts' (subTrArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) af')
    (hBox : ∀ innerApp p' inner_v,
      innerApp.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      sizeOf inner_v < sizeOf v →
      fBox₁ innerApp p' inner_v ≡{n}≡ fBox₂ (innerApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) p' inner_v)
    (hFields : ∀ ts fs vs,
      (∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) →
      sizeOf vs < sizeOf v →
      fFields₁ ts fs vs ≡{n}≡ fFields₂ (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) fs vs)
    (hList : ∀ ts vs,
      (∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) →
      sizeOf vs < sizeOf v →
      fList₁ ts vs ≡{n}≡ fList₂ (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) vs) :
    evalOwnPlaceAdtBody ctx.κ_callee (evalTyAppPreds ctx.κ_callee) fAlias₁ fBox₁ fFields₁ fList₁
      rty rTys tyApps cArgs rTrs trArgs γt p v aliasFuel declId tArgs cArgs' trArgs' ≡{n}≡
    evalOwnPlaceAdtBody ctx.κ_caller (evalTyAppPreds ctx.κ_caller) fAlias₂ fBox₂ fFields₂ fList₂
      rty rTys (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
      cArgs rTrs (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
      γt p v aliasFuel declId tArgs cArgs' trArgs' := by
  unfold evalOwnPlaceAdtBody
  dsimp only
  cases findAdt? pc.bundle declId with
  | error _ => exact .rfl
  | ok adt =>
    cases resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
    | error _ => exact .rfl
    | ok cr =>
      rcases cr with ⟨mConsts', rTraits'⟩
      dsimp only
      have hsubBd := inBounds_map_poly_subst (xs := tArgs) (cs := cArgs) (trs := trArgs) hbd hbdTr
      have hsubTrBd := buildTraitArgs_inBounds (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hbd hbdTr
      have hsubEq := TyApp.resolveList?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
        (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)) true hsubBd
      rw [subst_map_poly_subst] at hsubEq
      by_cases hal : ∃ inner, adt.kind = .Alias inner
      · rcases hal with ⟨inner, hkind⟩
        simp only [hkind]
        cases aliasFuel with
        | zero => exact .rfl
        | succ af' =>
          rw [← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits']
          exact hAlias inner mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits') af' rfl hsubTrBd
      · have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun inner h => hal ⟨inner, h⟩
        have hmatch : ∀ {α : Type _} (x : PolyTyId → α) (y : α),
            (match adt.kind with | .Alias inner => x inner | _ => y) = y := by
          intro α x y
          cases hk : adt.kind with
          | Alias inner => exact absurd hk (hnotAlias inner)
          | _ => rfl
        rw [hmatch, hmatch]
        cases sem.adtEnv declId with
        | some entry =>
          rw [← hsubEq,
            ← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub tArgs tyApps cArgs trArgs]
          cases TyApp.resolveList? T pc ctx.κ_callee
              (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)) true 64 with
          | error _ => exact .rfl
          | ok rSub =>
            exact (SemTyPreds.dist_iff.mp
              (evalStep_customAdt_subst_dist ctx hf.to64 hΦ entry _ rSub mConsts' rty hsubBd)).2.2.1 γt p v
        | none =>
          by_cases hbox : adt.isBox
          · simp only [hbox, ↓reduceIte]
            rw [← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub tArgs tyApps cArgs trArgs]
            conv => rhs; rw [List.getElem?_map]
            cases h0 : (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))[0]? with
            | none => dsimp only; exact .rfl
            | some innerApp =>
              dsimp only
              have hinnerBd := hsubBd innerApp (List.mem_of_getElem? h0)
              have hinnerEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                innerApp false hinnerBd
              cases v with
              | box p' inner_v =>
                dsimp only
                rw [hinnerEq]
                refine exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => ?_
                exact sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl
                  (hBox innerApp p' inner_v hinnerBd (by simp only [LLBCVal.box.sizeOf_spec]; omega))))
              | _ => exact .rfl
          · simp only [hbox, Bool.false_eq_true, ↓reduceIte]
            by_cases huc : adt.isUnsafeCell
            · simp only [huc, ↓reduceIte]; exact .rfl
            · simp only [huc, Bool.false_eq_true, ↓reduceIte]
              cases hkind : adt.kind with
              | Struct fields =>
                dsimp only
                cases rty.ty with
                | Tuple sizedFields head tail =>
                  cases tail with
                  | some _ => exact .rfl
                  | none =>
                    cases v with
                    | tuple vs =>
                      dsimp only
                      rw [← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub tArgs tyApps cArgs trArgs,
                        ← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                        ← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub fields
                          (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)) mConsts'
                          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                      conv => rhs; rw [List.length_map]
                      by_cases hlen : (vs.length == sizedFields.length &&
                          vs.length == (fields.map (fun fid => TyApp.poly fid
                            (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))
                            mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length) = true
                      · simp only [hlen, ↓reduceIte]
                        by_cases hal : tupleFieldsAligned T p sizedFields = true
                        · simp only [hal, ↓reduceIte]
                          refine exists_ne fun _ => exists_ne fun _ =>
                            sep_ne.ne .rfl (sep_ne.ne ?_ .rfl)
                          exact hFields _ sizedFields vs (inBounds_map_poly_subst hsubBd hsubTrBd)
                            (by simp only [LLBCVal.tuple.sizeOf_spec]; omega)
                        · have half : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr hal
                          simp only [half, Bool.false_eq_true, ↓reduceIte]
                          refine exists_ne fun mvs => sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne ?_ ?_))
                          · exact OFE.Dist.of_eq (BIBase.BiEntails.to_eq
                              (hf.to64.concretizesList_subst ctx _ vs mvs (inBounds_map_poly_subst hsubBd hsubTrBd)))
                          · exact hList _ vs (inBounds_map_poly_subst hsubBd hsubTrBd)
                              (by simp only [LLBCVal.tuple.sizeOf_spec]; omega)
                      · have hlenf : (vs.length == sizedFields.length &&
                            vs.length == (fields.map (fun fid => TyApp.poly fid
                              (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))
                              mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length) = false :=
                          Bool.eq_false_iff.mpr hlen
                        simp only [hlenf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                    | _ => exact .rfl
                | _ => exact .rfl
              | Enum variants =>
                dsimp only
                cases rty.ty with
                | Enum vmap _ _ size _ =>
                  cases v with
                  | variant d vs =>
                    dsimp only
                    cases variants.find? (fun (_, vd, _) => vd == d) with
                    | none => exact .rfl
                    | some vf =>
                      rcases vf with ⟨_, _, vFields⟩
                      cases vmap.get d with
                      | none => exact .rfl
                      | some var =>
                        dsimp only
                        cases var.ty with
                        | Tuple vSized _ tail =>
                          cases tail with
                          | some _ => exact .rfl
                          | none =>
                            rw [← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub tArgs tyApps cArgs trArgs,
                              ← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                              ← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub vFields
                                (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)) mConsts'
                                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                            conv => rhs; rw [List.length_map]
                            by_cases hlen : (vs.length == vSized.length &&
                                vs.length == (vFields.map (fun fid => TyApp.poly fid
                                  (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))
                                  mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length) = true
                            · simp only [hlen, ↓reduceIte]
                              by_cases hok : (intervalsDisjoint (tupleFieldIntervals T vSized)
                                  (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized) = true
                              · simp only [hok, ↓reduceIte]
                                refine exists_ne fun _ => exists_ne fun _ =>
                                  sep_ne.ne .rfl (sep_ne.ne ?_ (sep_ne.ne .rfl .rfl))
                                exact hFields _ vSized vs (inBounds_map_poly_subst hsubBd hsubTrBd)
                                  (by simp only [LLBCVal.variant.sizeOf_spec]; omega)
                              · have hokf : (intervalsDisjoint (tupleFieldIntervals T vSized)
                                    (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized) = false :=
                                  Bool.eq_false_iff.mpr hok
                                simp only [hokf, Bool.false_eq_true, ↓reduceIte]
                                refine exists_ne fun mvs => sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne ?_ ?_))
                                · exact OFE.Dist.of_eq (BIBase.BiEntails.to_eq
                                    (hf.to64.concretizesList_subst ctx _ vs mvs (inBounds_map_poly_subst hsubBd hsubTrBd)))
                                · exact hList _ vs (inBounds_map_poly_subst hsubBd hsubTrBd)
                                    (by simp only [LLBCVal.variant.sizeOf_spec]; omega)
                            · have hlenf : (vs.length == vSized.length &&
                                  vs.length == (vFields.map (fun fid => TyApp.poly fid
                                    (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))
                                    mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length) = false :=
                                Bool.eq_false_iff.mpr hlen
                              simp only [hlenf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                        | _ => exact .rfl
                  | _ => exact .rfl
                | _ => exact .rfl
              | Union _ | Opaque => exact .rfl
              | Alias inner => exact absurd hkind (hnotAlias inner)

private noncomputable def evalShrPlaceAdtBody
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (fAlias : PolyTyId → List Int → List (TraitArg TyApp) → Nat → IProp GF)
    (fBox : TyApp → MrPlace → LLBCVal → IProp GF)
    (fFields : List TyApp → List (Offset × Ty) → List LLBCVal → IProp GF)
    (rty : ResolvedTy) (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
    (aliasFuel : Nat)
    (declId : Nat) (tArgs : List PolyTyId) (cArgs' : List PolyConst) (trArgs' : List TraitRefId) :
    IProp GF :=
  let monoEnv : MonoEnv := { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
  match findAdt? pc.bundle declId,
        resolveConstsAndTraitsLocal T pc.bundle monoEnv cArgs' trArgs' 63 with
  | .ok adt, .ok (mConsts', rTraits') =>
    let subApps := tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    match adt.kind with
    | .Alias inner =>
      match aliasFuel with
      | 0 => iprop(⌜False⌝)
      | af' + 1 => fAlias inner mConsts' subTrArgs af'
    | _ =>
      match sem.adtEnv declId with
      | some entry =>
        match TyApp.resolveList? T pc κ subApps true 64 with
        | .ok rSub =>
          let argPreds := (subApps.zip rSub).map fun (a, r) =>
            (r, if entry.isContractive then { Φ a with concretizes := concretizesApp κ a }
                else { (Φ a).later with concretizes := concretizesApp κ a })
          (entry.mkPreds argPreds mConsts' rty).shrPlace γt q p v
        | .error _ => iprop(⌜False⌝)
      | none =>
        if adt.isBox then
          match subApps[0]? with
          | some innerApp =>
            match v with
            | .box p' inner_v =>
              iprop(∃ (id : AllocId) (sz : Size) (al : Align),
                ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
                  p'.ptr.metadata = none ∧
                  p'.aligned = true ∧
                  0 < p'.ptr.thin_pointer.addr ∧
                  al.isAligned p'.ptr.thin_pointer.addr = true ∧
                  (match TyApp.resolve? T pc κ innerApp false 64 with
                   | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
                   | .error _ => False)⌝ ∗
                live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
                alloc_info (T := T) id .Heap p'.ptr.thin_pointer.addr sz al ∗
                (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own q) else emp) ∗
                fBox innerApp p' inner_v)
            | _ => iprop(⌜False⌝)
          | none => iprop(⌜False⌝)
        else if adt.isUnsafeCell then
          match v, rty.ty.layout? T with
          | .unsafeCellShr cid γ_sh, some (.Sized sz _) =>
            iprop(∃ id off kind ba asz aal,
              ⌜sz.bytesNat > 0 → asz.bytesNat > 0⌝ ∗
              place_meta T p rty.ty id off ∗
              alloc_info (T := T) id kind ba asz aal ∗
              (if h : asz.bytesNat > 0 then
                alloc_alive_nat T id kind asz (.own q) (qp_nat_inv asz.bytesNat h) sz.bytesNat
               else emp) ∗
              pcellInv (hlc := hlc) T id off sz.bytesNat cid γ_sh ∗
              CancelableInvariant.own γ_sh q)
          | _, _ => iprop(⌜False⌝)
        else
          match adt.kind with
          | .Struct fields =>
            let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
            match rty.ty, v with
            | .Tuple sizedFields head none, .tuple vs =>
              if vs.length == sizedFields.length && vs.length == fieldApps.length then
                if tupleFieldsAligned T p sizedFields then
                  iprop(∃ id off, place_meta T p rty.ty id off ∗
                    fFields fieldApps sizedFields vs ∗
                    ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
                      ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
                        live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q) padBs))
                else
                  iprop(⌜False⌝)
              else iprop(⌜False⌝)
            | _, _ => iprop(⌜False⌝)
          | .Enum variants =>
            match rty.ty, v with
            | .Enum vmap _ _ size _, .variant d vs =>
              match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
              | some (_, _, vFields), some var =>
                let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                match var.ty with
                | .Tuple vSized _ none =>
                  if vs.length == vSized.length && vs.length == vFieldApps.length then
                    if intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
                       tupleFieldsAligned T p vSized then
                      iprop(∃ id off, place_meta T p rty.ty id off ∗
                        fFields vFieldApps vSized vs ∗
                        ([∗list] e ∈ var.tagger.entries,
                          ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
                            live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own q) tagBs) ∗
                        ([∗list] g ∈ complementGaps size
                            (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
                          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
                            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q) padBs))
                    else
                      iprop(⌜False⌝)
                  else iprop(⌜False⌝)
                | _ => iprop(⌜False⌝)
              | _, _ => iprop(⌜False⌝)
            | _, _ => iprop(⌜False⌝)
          | .Union _ =>
            iprop(∃ cs : List (List ByteVal), ⌜v = LLBCVal.union cs⌝ ∗
              live_place_pts T pc.env p (.own q) (.Union cs) rty.ty)
          | .Opaque | .Alias _ => iprop(⌜False⌝)
  | _, _ => iprop(⌜False⌝)

private theorem evalShrPlace_adt_subst_dist {n : Nat}
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) {aliasFuel : Nat}
    (hf : SubstFuelPreds ctx aliasFuel)
    (hΦ : ∀ (t : TyApp), t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
        (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
    (rty : ResolvedTy) (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
    (declId : Nat) (tArgs : List PolyTyId) (cArgs' : List PolyConst) (trArgs' : List TraitRefId)
    (hbd : ∀ a ∈ tyApps, a.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
    (hbdTr : ∀ tr ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length tr = true)
    (fAlias₁ fAlias₂ : PolyTyId → List Int → List (TraitArg TyApp) → Nat → IProp GF)
    (fBox₁ fBox₂ : TyApp → MrPlace → LLBCVal → IProp GF)
    (fFields₁ fFields₂ : List TyApp → List (Offset × Ty) → List LLBCVal → IProp GF)
    (hAlias : ∀ inner mConsts' subTrArgs af', aliasFuel = af' + 1 →
      (∀ tr ∈ subTrArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length tr = true) →
      fAlias₁ inner mConsts' subTrArgs af' ≡{n}≡
        fAlias₂ inner mConsts' (subTrArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) af')
    (hBox : ∀ innerApp p' inner_v,
      innerApp.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      sizeOf inner_v < sizeOf v →
      fBox₁ innerApp p' inner_v ≡{n}≡ fBox₂ (innerApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) p' inner_v)
    (hFields : ∀ ts fs vs,
      (∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) →
      sizeOf vs < sizeOf v →
      fFields₁ ts fs vs ≡{n}≡ fFields₂ (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) fs vs) :
    evalShrPlaceAdtBody ctx.κ_callee (evalTyAppPreds ctx.κ_callee) fAlias₁ fBox₁ fFields₁
      rty rTys tyApps cArgs rTrs trArgs γt q p v aliasFuel declId tArgs cArgs' trArgs' ≡{n}≡
    evalShrPlaceAdtBody ctx.κ_caller (evalTyAppPreds ctx.κ_caller) fAlias₂ fBox₂ fFields₂
      rty rTys (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
      cArgs rTrs (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
      γt q p v aliasFuel declId tArgs cArgs' trArgs' := by
  unfold evalShrPlaceAdtBody
  dsimp only
  cases findAdt? pc.bundle declId with
  | error _ => exact .rfl
  | ok adt =>
    cases resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
    | error _ => exact .rfl
    | ok cr =>
      rcases cr with ⟨mConsts', rTraits'⟩
      dsimp only
      have hsubBd := inBounds_map_poly_subst (xs := tArgs) (cs := cArgs) (trs := trArgs) hbd hbdTr
      have hsubTrBd := buildTraitArgs_inBounds (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hbd hbdTr
      have hsubEq := TyApp.resolveList?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
        (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)) true hsubBd
      rw [subst_map_poly_subst] at hsubEq
      by_cases hal : ∃ inner, adt.kind = .Alias inner
      · rcases hal with ⟨inner, hkind⟩
        simp only [hkind]
        cases aliasFuel with
        | zero => exact .rfl
        | succ af' =>
          rw [← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits']
          exact hAlias inner mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits') af' rfl hsubTrBd
      · have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun inner h => hal ⟨inner, h⟩
        have hmatch : ∀ {α : Type _} (x : PolyTyId → α) (y : α),
            (match adt.kind with | .Alias inner => x inner | _ => y) = y := by
          intro α x y
          cases hk : adt.kind with
          | Alias inner => exact absurd hk (hnotAlias inner)
          | _ => rfl
        rw [hmatch, hmatch]
        cases sem.adtEnv declId with
        | some entry =>
          rw [← hsubEq,
            ← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub tArgs tyApps cArgs trArgs]
          cases TyApp.resolveList? T pc ctx.κ_callee
              (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)) true 64 with
          | error _ => exact .rfl
          | ok rSub =>
            exact (SemTyPreds.dist_iff.mp
              (evalStep_customAdt_subst_dist ctx hf.to64 hΦ entry _ rSub mConsts' rty hsubBd)).2.2.2 γt q p v
        | none =>
          by_cases hbox : adt.isBox
          · simp only [hbox, ↓reduceIte]
            rw [← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub tArgs tyApps cArgs trArgs]
            conv => rhs; rw [List.getElem?_map]
            cases h0 : (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))[0]? with
            | none => dsimp only; exact .rfl
            | some innerApp =>
              dsimp only
              have hinnerBd := hsubBd innerApp (List.mem_of_getElem? h0)
              have hinnerEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                innerApp false hinnerBd
              cases v with
              | box p' inner_v =>
                dsimp only
                rw [hinnerEq]
                refine exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => ?_
                exact sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl
                  (hBox innerApp p' inner_v hinnerBd (by simp only [LLBCVal.box.sizeOf_spec]; omega)))))
              | _ => exact .rfl
          · simp only [hbox, Bool.false_eq_true, ↓reduceIte]
            by_cases huc : adt.isUnsafeCell
            · simp only [huc, ↓reduceIte]; exact .rfl
            · simp only [huc, Bool.false_eq_true, ↓reduceIte]
              cases hkind : adt.kind with
              | Struct fields =>
                dsimp only
                cases rty.ty with
                | Tuple sizedFields head tail =>
                  cases tail with
                  | some _ => exact .rfl
                  | none =>
                    cases v with
                    | tuple vs =>
                      dsimp only
                      rw [← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub tArgs tyApps cArgs trArgs,
                        ← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                        ← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub fields
                          (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)) mConsts'
                          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                      conv => rhs; rw [List.length_map]
                      by_cases hlen : (vs.length == sizedFields.length &&
                          vs.length == (fields.map (fun fid => TyApp.poly fid
                            (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))
                            mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length) = true
                      · simp only [hlen, ↓reduceIte]
                        by_cases hal : tupleFieldsAligned T p sizedFields = true
                        · simp only [hal, ↓reduceIte]
                          refine exists_ne fun _ => exists_ne fun _ =>
                            sep_ne.ne .rfl (sep_ne.ne ?_ .rfl)
                          exact hFields _ sizedFields vs (inBounds_map_poly_subst hsubBd hsubTrBd)
                            (by simp only [LLBCVal.tuple.sizeOf_spec]; omega)
                        · have half : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr hal
                          simp only [half, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                      · have hlenf : (vs.length == sizedFields.length &&
                            vs.length == (fields.map (fun fid => TyApp.poly fid
                              (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))
                              mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length) = false :=
                          Bool.eq_false_iff.mpr hlen
                        simp only [hlenf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                    | _ => exact .rfl
                | _ => exact .rfl
              | Enum variants =>
                dsimp only
                cases rty.ty with
                | Enum vmap _ _ size _ =>
                  cases v with
                  | variant d vs =>
                    dsimp only
                    cases variants.find? (fun (_, vd, _) => vd == d) with
                    | none => exact .rfl
                    | some vf =>
                      rcases vf with ⟨_, _, vFields⟩
                      cases vmap.get d with
                      | none => exact .rfl
                      | some var =>
                        dsimp only
                        cases var.ty with
                        | Tuple vSized _ tail =>
                          cases tail with
                          | some _ => exact .rfl
                          | none =>
                            rw [← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub tArgs tyApps cArgs trArgs,
                              ← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                              ← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub vFields
                                (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)) mConsts'
                                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                            conv => rhs; rw [List.length_map]
                            by_cases hlen : (vs.length == vSized.length &&
                                vs.length == (vFields.map (fun fid => TyApp.poly fid
                                  (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))
                                  mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length) = true
                            · simp only [hlen, ↓reduceIte]
                              by_cases hok : (intervalsDisjoint (tupleFieldIntervals T vSized)
                                  (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized) = true
                              · simp only [hok, ↓reduceIte]
                                refine exists_ne fun _ => exists_ne fun _ =>
                                  sep_ne.ne .rfl (sep_ne.ne ?_ (sep_ne.ne .rfl .rfl))
                                exact hFields _ vSized vs (inBounds_map_poly_subst hsubBd hsubTrBd)
                                  (by simp only [LLBCVal.variant.sizeOf_spec]; omega)
                              · have hokf : (intervalsDisjoint (tupleFieldIntervals T vSized)
                                    (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized) = false :=
                                  Bool.eq_false_iff.mpr hok
                                simp only [hokf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                            · have hlenf : (vs.length == vSized.length &&
                                  vs.length == (vFields.map (fun fid => TyApp.poly fid
                                    (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))
                                    mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length) = false :=
                                Bool.eq_false_iff.mpr hlen
                              simp only [hlenf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                        | _ => exact .rfl
                  | _ => exact .rfl
                | _ => exact .rfl
              | Union _ | Opaque => exact .rfl
              | Alias inner => exact absurd hkind (hnotAlias inner)

end Helpers

section MutualSubst

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

mutual
  private theorem evalOwnNoAddr_subst_dist_aux {n : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel : Nat)
      (hf : SubstFuelPreds ctx aliasFuel)
      (hΦ : ∀ (t : TyApp), t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (t : TyApp) (γt : LLBCThreadId) (v : LLBCVal)
      (hbd : t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) :
      evalOwnNoAddr ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt v aliasFuel ≡{n}≡
        evalOwnNoAddr ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt v aliasFuel := by
    match t with
    | .base i =>
      have hi : i < ctx.κ_callee.tyArgs.length := by simpa [TyApp.inBounds] using hbd
      have hi' : i < ctx.tySub.length := by have := ctx.htyLen; omega
      have h1 : ctx.κ_callee.tyArgs[i]? = some ctx.κ_callee.tyArgs[i] := List.getElem?_eq_getElem hi
      have h2 : ctx.tySub[i]? = some ctx.tySub[i] := List.getElem?_eq_getElem hi'
      rw [TyApp.subst, h2, Option.getD_some]
      conv => lhs; unfold evalOwnNoAddr; rw [h1]; dsimp only
      exact OFE.Dist.of_eq (congrArg (fun P => P.ownNoAddr γt v)
        (hf.htyPreds i ctx.κ_callee.tyArgs[i] ctx.tySub[i] aliasFuel (Nat.le_max_left _ _) h1 h2))
    | .assoc c a =>
      have hc : c < ctx.κ_callee.traitArgs.length := by simpa [TyApp.inBounds] using hbd
      have hspec := hf.hassocPreds c a hc
      cases ha : ctx.assocSub c a with
      | some a' =>
        rw [ha] at hspec
        obtain ⟨I, hI, hp⟩ := hspec
        rw [TyApp.subst, ha, Option.getD_some]
        conv => lhs; unfold evalOwnNoAddr; rw [hI]; dsimp only
        exact OFE.Dist.of_eq (congrArg (fun P => P.ownNoAddr γt v) (hp aliasFuel (Nat.le_max_left _ _)))
      | none =>
        rw [ha] at hspec
        unfold TyApp.subst evalOwnNoAddr
        rw [ha, Option.getD_none, hspec]
    | .stripTrees inner =>
      rw [TyApp.subst_stripTrees]
      unfold evalOwnNoAddr
      exact evalOwnNoAddr_subst_dist_aux ctx aliasFuel hf hΦ inner γt v hbd
    | .poly id tyApps cArgs trArgs =>
      rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
      have hresEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
        (.poly id tyApps cArgs trArgs) false
        (by simpa [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] using hbd)
      have hlistEq := TyApp.resolveList?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
        tyApps true hbd.1
      have htrEq := TyApp.resolveTraitArgs?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub ctx.htrLen ctx.htr trArgs hbd.2
      rw [TyApp.subst_poly] at hresEq ⊢
      unfold evalOwnNoAddr
      rw [← hresEq, ← hlistEq, ← htrEq]
      cases hres : TyApp.resolve? T pc ctx.κ_callee (.poly id tyApps cArgs trArgs) false 64 with
      | error _ => exact .rfl
      | ok rty =>
        cases hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 with
        | error _ => exact .rfl
        | ok rTys =>
          cases htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs with
          | error _ => exact .rfl
          | ok rTrs =>
            cases hpty : getPolyTy? pc.bundle id with
            | error _ => exact .rfl
            | ok pty =>
              dsimp only
              split
              · exact .rfl
              · rename_i houter
                cases pty with
                | Int _ | Bool | Char | RawByte | FnDef | FnPtr | RawPtr _ | DynMetadata _ | VTablePtr _ | Never
                | Slice _ | DynTrait _ _ _ _ | Unsupported _ => exact .rfl
                | Ref mutbl inner =>
                  cases mutbl with
                  | Immutable => exact .rfl
                  | Mutable =>
                    cases v with
                    | borrowMut _ v_in =>
                      refine exists_ne fun p' => sep_ne.ne .rfl ?_
                      have ih := evalOwnPlace_subst_dist_aux ctx 64 hf.to64 hΦ
                        (.poly inner tyApps cArgs trArgs) γt p' v_in
                        (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                      simpa [TyApp.subst_poly] using ih
                    | borrowRes _ => exact .rfl
                    | _ => exact .rfl
                | PtrMetadata _ =>
                  refine exists_ne fun mv => ?_
                  have hconc := hf.to64.concretizesApp_subst ctx (.poly id tyApps cArgs trArgs) v mv
                    (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                  simpa [TyApp.subst_poly] using OFE.Dist.of_eq (BIBase.BiEntails.to_eq hconc)
                | Box inner _ =>
                  cases v with
                  | box p' inner_v =>
                    have hinnerBd : (TyApp.poly inner tyApps cArgs trArgs).inBounds
                        ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                      rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd
                    have hinnerEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                      (.poly inner tyApps cArgs trArgs) false hinnerBd
                    rw [TyApp.subst_poly] at hinnerEq
                    dsimp only
                    rw [hinnerEq]
                    refine exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => ?_
                    refine sep_ne.ne .rfl (sep_ne.ne .rfl ?_)
                    have ih := evalOwnPlace_subst_dist_aux ctx 64 hf.to64 hΦ
                      (.poly inner tyApps cArgs trArgs) γt p' inner_v hinnerBd
                    simpa [TyApp.subst_poly] using ih
                  | _ => exact .rfl
                | Array elem _ =>
                  dsimp only
                  cases rty.ty with
                  | Array _ mCount =>
                    cases v with
                    | array vs =>
                      dsimp only
                      refine sep_ne.ne .rfl ?_
                      have hrep : (List.replicate vs.length (TyApp.poly elem tyApps cArgs trArgs)).map
                          (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) =
                          List.replicate vs.length (TyApp.poly elem
                            (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                            (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) := by
                        simp [List.map_replicate, TyApp.subst_poly]
                      rw [← hrep]
                      exact evalOwnNoAddrList_subst_dist_aux ctx 64 hf.to64 hΦ
                        (List.replicate vs.length (.poly elem tyApps cArgs trArgs)) γt vs
                        (fun x hx => by
                          rw [List.mem_replicate] at hx
                          rw [hx.2, TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                    | _ => exact .rfl
                  | _ => exact .rfl
                | Pattern baseId _ =>
                  cases aliasFuel with
                  | zero => exact .rfl
                  | succ af' =>
                    have ih := evalOwnNoAddr_subst_dist_aux ctx af' hf.toPred hΦ
                      (.poly baseId tyApps cArgs trArgs) γt v
                      (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                    simpa [TyApp.subst_poly] using ih
                | TypeVar depth vid =>
                  by_cases hd : (depth == 0) = true
                  · simp only [hd, ↓reduceIte]
                    split
                    · rename_i a harg
                      have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                      split
                      · rename_i a' harg'
                        rw [List.getElem?_map, harg, Option.map_some, Option.some.injEq] at harg'
                        subst harg'
                        exact evalOwnNoAddr_subst_dist_aux ctx aliasFuel hf hΦ a γt v
                          (hbd.1 a (List.mem_of_getElem? harg))
                      · rename_i hnone
                        rw [List.getElem?_map, harg] at hnone; cases hnone
                    · rename_i hnone
                      split
                      · rename_i a' harg'
                        rw [List.getElem?_map, hnone] at harg'; cases harg'
                      · exact .rfl
                  · have hdf : (depth == 0) = false := Bool.eq_false_iff.mpr hd
                    simp only [hdf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                | TraitType trId assocId extraTys extraConsts extraTrs =>
                  dsimp only
                  cases aliasFuel with
                  | zero => exact .rfl
                  | succ af' =>
                    dsimp only
                    have hst := resolveTraitTypeApp?_subst (T := T) pc.bundle
                      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub
                      rTys tyApps cArgs rTrs trArgs trId assocId extraTys extraConsts extraTrs
                      (by have := ctx.htrLen; omega) hbd.2
                    dsimp only at hst
                    cases hL : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                        trId assocId extraTys extraConsts extraTrs with
                    | none => rw [hL] at hst; rw [hst]
                    | some a =>
                      rw [hL] at hst
                      have haBd : a.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true :=
                        resolveTraitTypeApp?_inBounds (T := T) pc.bundle hbd.1 hbd.2 hL
                      rcases hst with hR | ⟨c', rfl, hc', hmatch⟩
                      · rw [hR]; dsimp only
                        have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                          ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                          a false haBd
                        have ihA := evalOwnNoAddr_subst_dist_aux ctx af' hf.toPred hΦ a γt v haBd
                        rw [hresA]
                        exact sep_ne.ne .rfl ihA
                      · have hc'_tr : c' < ctx.trSub.length := by have := ctx.htrLen; omega
                        have hgetTr : ctx.trSub[c']? = some ctx.trSub[c'] :=
                          List.getElem?_eq_getElem hc'_tr
                        have htaSpec := ctx.htrAssoc c' ctx.trSub[c'] assocId hc' hgetTr
                        have htaPreds := ctx.htrAssocPreds c' ctx.trSub[c'] assocId hc' hgetTr
                        rw [hgetTr] at hmatch
                        cases htsub : ctx.trSub[c'] with
                        | clause c'' =>
                          rw [htsub] at hmatch htaSpec; dsimp only at hmatch; rw [hmatch]; dsimp only
                          rcases htaSpec with haEq | ⟨_, hbindEq⟩
                          · have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                              ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                              (.assoc c' assocId) false haBd
                            have ihA := evalOwnNoAddr_subst_dist_aux ctx af' hf.toPred hΦ
                              (.assoc c' assocId) γt v haBd
                            simp only [TyApp.subst, haEq, Option.getD_some] at hresA ihA
                            rw [hresA]
                            exact sep_ne.ne .rfl ihA
                          · have hresEq : (TyApp.resolve? T pc ctx.κ_callee (.assoc c' assocId) false 64 = .ok rty) ↔
                                (TyApp.resolve? T pc ctx.κ_caller (.assoc c'' assocId) false 64 = .ok rty) := by
                              unfold TyApp.resolve?; rw [hbindEq]
                              cases ctx.κ_caller.traitArgs[c'']?.bind (·.assocSem assocId) with
                              | none => simp [throw, throwThe, MonadExceptOf.throw]
                              | some _ => dsimp only; split <;> simp [throw, throwThe, MonadExceptOf.throw, Pure.pure, Except.pure]
                            have hownEq : evalOwnNoAddr ctx.κ_callee (evalTyAppPreds ctx.κ_callee) (.assoc c' assocId) γt v af' =
                                evalOwnNoAddr ctx.κ_caller (evalTyAppPreds ctx.κ_caller) (.assoc c'' assocId) γt v af' := by
                              unfold evalOwnNoAddr; rw [hbindEq]
                            rw [propext hresEq, hownEq]
                        | concrete _ assocTys' =>
                          rw [htsub] at hmatch htaSpec htaPreds; dsimp only at hmatch htaSpec htaPreds
                          cases hf_opt : (assocTys'.find? (·.1 == assocId)).map (·.2) with
                          | none =>
                            rw [hf_opt] at hmatch htaPreds; rw [hmatch]; dsimp only
                            dsimp only at htaPreds
                            unfold evalOwnNoAddr
                            exact OFE.Dist.of_eq (BIBase.BiEntails.to_eq (htaPreds.1 rty γt v
                              (by cases v <;> trivial)))
                          | some _ =>
                            rw [hf_opt] at hmatch htaSpec; rw [hmatch]; dsimp only
                            have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                              ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                              (.assoc c' assocId) false haBd
                            have ihA := evalOwnNoAddr_subst_dist_aux ctx af' hf.toPred hΦ
                              (.assoc c' assocId) γt v haBd
                            simp only [TyApp.subst, htaSpec, Option.getD_some] at hresA ihA
                            rw [hresA]
                            exact sep_ne.ne .rfl ihA
                | Adt declId tArgs cArgs' trArgs' =>
                  dsimp only
                  exact evalOwnNoAddr_adt_subst_dist ctx hf hΦ rty rTys tyApps cArgs rTrs trArgs γt v
                    declId tArgs cArgs' trArgs' hbd.1 hbd.2
                    (fun inner mConsts' subTrArgs af' => evalOwnNoAddr ctx.κ_callee (evalTyAppPreds ctx.κ_callee)
                      (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs trArgs) mConsts' subTrArgs) γt v af')
                    (fun inner mConsts' subTrArgs af' => evalOwnNoAddr ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
                      (.poly inner (tArgs.map fun tid => .poly tid (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) mConsts' subTrArgs) γt v af')
                    (fun innerApp p' inner_v => evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) innerApp γt p' inner_v 64)
                    (fun innerApp p' inner_v => evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) innerApp γt p' inner_v 64)
                    (fun ts vs => evalOwnNoAddrList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts γt vs 64)
                    (fun ts vs => evalOwnNoAddrList ctx.κ_caller (evalTyAppPreds ctx.κ_caller) ts γt vs 64)
                    (fun inner mConsts' subTrArgs af' haf hsubTrBd => by
                      subst haf
                      have hsubBd := inBounds_map_poly_subst (xs := tArgs) (cs := cArgs) (trs := trArgs) hbd.1 hbd.2
                      have ih := evalOwnNoAddr_subst_dist_aux ctx af' hf.toPred hΦ
                        (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs trArgs) mConsts' subTrArgs)
                        γt v (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact ⟨hsubBd, hsubTrBd⟩)
                      rw [TyApp.subst_poly, subst_map_poly_subst] at ih; exact ih)
                    (fun innerApp p' inner_v hinnerBd _ =>
                      evalOwnPlace_subst_dist_aux ctx 64 hf.to64 hΦ innerApp γt p' inner_v hinnerBd)
                    (fun ts vs hts _ => evalOwnNoAddrList_subst_dist_aux ctx 64 hf.to64 hΦ ts γt vs hts)
  termination_by (sizeOf v, aliasFuel, sizeOf t, 0)
  decreasing_by
    all_goals
      try simp only [LLBCVal.borrowMut.sizeOf_spec, LLBCVal.box.sizeOf_spec,
        LLBCVal.array.sizeOf_spec, TyApp.poly.sizeOf_spec, TyApp.stripTrees.sizeOf_spec]
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)

  private theorem evalOwnPlace_subst_dist_aux {n : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel : Nat)
      (hf : SubstFuelPreds ctx aliasFuel)
      (hΦ : ∀ (t : TyApp), t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
      (hbd : t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) :
      evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt p v aliasFuel ≡{n}≡
        evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt p v aliasFuel := by
    match t with
    | .base i =>
      have hi : i < ctx.κ_callee.tyArgs.length := by simpa [TyApp.inBounds] using hbd
      have hi' : i < ctx.tySub.length := by have := ctx.htyLen; omega
      have h1 : ctx.κ_callee.tyArgs[i]? = some ctx.κ_callee.tyArgs[i] := List.getElem?_eq_getElem hi
      have h2 : ctx.tySub[i]? = some ctx.tySub[i] := List.getElem?_eq_getElem hi'
      rw [TyApp.subst, h2, Option.getD_some]
      conv => lhs; unfold evalOwnPlace; rw [h1]; dsimp only
      exact OFE.Dist.of_eq (congrArg (fun P => P.ownPlace γt p v)
        (hf.htyPreds i ctx.κ_callee.tyArgs[i] ctx.tySub[i] aliasFuel (Nat.le_max_left _ _) h1 h2))
    | .assoc c a =>
      have hc : c < ctx.κ_callee.traitArgs.length := by simpa [TyApp.inBounds] using hbd
      have hspec := hf.hassocPreds c a hc
      cases ha : ctx.assocSub c a with
      | some a' =>
        rw [ha] at hspec
        obtain ⟨I, hI, hp⟩ := hspec
        rw [TyApp.subst, ha, Option.getD_some]
        conv => lhs; unfold evalOwnPlace; rw [hI]; dsimp only
        exact OFE.Dist.of_eq (congrArg (fun P => P.ownPlace γt p v) (hp aliasFuel (Nat.le_max_left _ _)))
      | none =>
        rw [ha] at hspec
        unfold TyApp.subst evalOwnPlace
        rw [ha, Option.getD_none, hspec]
    | .stripTrees inner =>
      rw [TyApp.subst_stripTrees]
      unfold evalOwnPlace
      exact evalOwnPlace_subst_dist_aux ctx aliasFuel hf hΦ inner γt p v hbd
    | .poly id tyApps cArgs trArgs =>
      rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
      have hresEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
        (.poly id tyApps cArgs trArgs) false
        (by simpa [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] using hbd)
      have hlistEq := TyApp.resolveList?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
        tyApps true hbd.1
      have htrEq := TyApp.resolveTraitArgs?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub ctx.htrLen ctx.htr trArgs hbd.2
      rw [TyApp.subst_poly] at hresEq ⊢
      unfold evalOwnPlace
      rw [← hresEq, ← hlistEq, ← htrEq]
      cases hres : TyApp.resolve? T pc ctx.κ_callee (.poly id tyApps cArgs trArgs) false 64 with
      | error _ => exact .rfl
      | ok rty =>
        cases hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 with
        | error _ => exact .rfl
        | ok rTys =>
          cases htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs with
          | error _ => exact .rfl
          | ok rTrs =>
            cases hpty : getPolyTy? pc.bundle id with
            | error _ => exact .rfl
            | ok pty =>
              dsimp only
              split
              · exact .rfl
              · rename_i houter
                cases pty with
                | Int _ | Bool | Char | RawByte | FnDef | FnPtr | RawPtr _ | DynMetadata _ | VTablePtr _ | Never
                | Slice _ | DynTrait _ _ _ _ | Unsupported _ => exact .rfl
                | PtrMetadata _ =>
                  refine exists_ne fun mv => sep_ne.ne .rfl ?_
                  have hconc := hf.to64.concretizesApp_subst ctx (.poly id tyApps cArgs trArgs) v mv
                    (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                  simpa [TyApp.subst_poly] using OFE.Dist.of_eq (BIBase.BiEntails.to_eq hconc)
                | Ref mutbl inner =>
                  cases mutbl with
                  | Immutable => exact .rfl
                  | Mutable =>
                    cases v with
                    | borrowMut _ v_in =>
                      refine exists_ne fun p' => sep_ne.ne .rfl (sep_ne.ne .rfl ?_)
                      have ih := evalOwnPlace_subst_dist_aux ctx 64 hf.to64 hΦ
                        (.poly inner tyApps cArgs trArgs) γt p' v_in
                        (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                      simpa [TyApp.subst_poly] using ih
                    | borrowRes _ => exact .rfl
                    | _ => exact .rfl
                | Box inner _ =>
                  cases v with
                  | box p' inner_v =>
                    have hinnerBd : (TyApp.poly inner tyApps cArgs trArgs).inBounds
                        ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                      rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd
                    have hinnerEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                      (.poly inner tyApps cArgs trArgs) false hinnerBd
                    rw [TyApp.subst_poly] at hinnerEq
                    dsimp only
                    rw [hinnerEq]
                    refine exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => ?_
                    refine sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl ?_))
                    have ih := evalOwnPlace_subst_dist_aux ctx 64 hf.to64 hΦ
                      (.poly inner tyApps cArgs trArgs) γt p' inner_v hinnerBd
                    simpa [TyApp.subst_poly] using ih
                  | _ => exact .rfl
                | Array elem _ =>
                  dsimp only
                  cases rty.ty with
                  | Array mElem mCount =>
                    cases v with
                    | array vs =>
                      dsimp only
                      cases mElem.layout? T with
                      | none => exact .rfl
                      | some lay =>
                        cases lay with
                        | Sized elemSz _ =>
                          by_cases hlen : (vs.length == mCount.toNat) = true
                          · simp only [hlen, ↓reduceIte]
                            refine exists_ne fun _ => exists_ne fun _ => sep_ne.ne .rfl ?_
                            have ih := evalOwnPlaceArrayElems_subst_dist_aux ctx 64 hf.to64 hΦ
                              (.poly elem tyApps cArgs trArgs) p elemSz 0 γt vs
                              (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                            simpa [TyApp.subst_poly] using ih
                          · have hlenf : (vs.length == mCount.toNat) = false := Bool.eq_false_iff.mpr hlen
                            simp only [hlenf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                        | _ => exact .rfl
                    | _ => exact .rfl
                  | _ => exact .rfl
                | Pattern baseId _ =>
                  cases aliasFuel with
                  | zero => exact .rfl
                  | succ af' =>
                    refine exists_ne fun mv => sep_ne.ne .rfl (sep_ne.ne ?_ ?_)
                    · have hconc := hf.concretizesApp_subst ctx (.poly id tyApps cArgs trArgs) v mv
                        (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                      simpa [TyApp.subst_poly] using OFE.Dist.of_eq (BIBase.BiEntails.to_eq hconc)
                    · have ih := evalOwnNoAddr_subst_dist_aux ctx af' hf.toPred hΦ
                        (.poly baseId tyApps cArgs trArgs) γt v
                        (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                      simpa [TyApp.subst_poly] using ih
                | TypeVar depth vid =>
                  by_cases hd : (depth == 0) = true
                  · simp only [hd, ↓reduceIte]
                    split
                    · rename_i a harg
                      have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                      split
                      · rename_i a' harg'
                        rw [List.getElem?_map, harg, Option.map_some, Option.some.injEq] at harg'
                        subst harg'
                        exact evalOwnPlace_subst_dist_aux ctx aliasFuel hf hΦ a γt p v
                          (hbd.1 a (List.mem_of_getElem? harg))
                      · rename_i hnone
                        rw [List.getElem?_map, harg] at hnone; cases hnone
                    · rename_i hnone
                      split
                      · rename_i a' harg'
                        rw [List.getElem?_map, hnone] at harg'; cases harg'
                      · exact .rfl
                  · have hdf : (depth == 0) = false := Bool.eq_false_iff.mpr hd
                    simp only [hdf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                | TraitType trId assocId extraTys extraConsts extraTrs =>
                  dsimp only
                  cases aliasFuel with
                  | zero => exact .rfl
                  | succ af' =>
                    dsimp only
                    have hst := resolveTraitTypeApp?_subst (T := T) pc.bundle
                      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub
                      rTys tyApps cArgs rTrs trArgs trId assocId extraTys extraConsts extraTrs
                      (by have := ctx.htrLen; omega) hbd.2
                    dsimp only at hst
                    cases hL : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                        trId assocId extraTys extraConsts extraTrs with
                    | none => rw [hL] at hst; rw [hst]
                    | some a =>
                      rw [hL] at hst
                      have haBd : a.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true :=
                        resolveTraitTypeApp?_inBounds (T := T) pc.bundle hbd.1 hbd.2 hL
                      rcases hst with hR | ⟨c', rfl, hc', hmatch⟩
                      · rw [hR]; dsimp only
                        have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                          ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                          a false haBd
                        have ihA := evalOwnPlace_subst_dist_aux ctx af' hf.toPred hΦ a γt p v haBd
                        rw [hresA]
                        exact sep_ne.ne .rfl ihA
                      · have hc'_tr : c' < ctx.trSub.length := by have := ctx.htrLen; omega
                        have hgetTr : ctx.trSub[c']? = some ctx.trSub[c'] :=
                          List.getElem?_eq_getElem hc'_tr
                        have htaSpec := ctx.htrAssoc c' ctx.trSub[c'] assocId hc' hgetTr
                        have htaPreds := ctx.htrAssocPreds c' ctx.trSub[c'] assocId hc' hgetTr
                        rw [hgetTr] at hmatch
                        cases htsub : ctx.trSub[c'] with
                        | clause c'' =>
                          rw [htsub] at hmatch htaSpec; dsimp only at hmatch; rw [hmatch]; dsimp only
                          rcases htaSpec with haEq | ⟨_, hbindEq⟩
                          · have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                              ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                              (.assoc c' assocId) false haBd
                            have ihA := evalOwnPlace_subst_dist_aux ctx af' hf.toPred hΦ
                              (.assoc c' assocId) γt p v haBd
                            simp only [TyApp.subst, haEq, Option.getD_some] at hresA ihA
                            rw [hresA]
                            exact sep_ne.ne .rfl ihA
                          · have hresEq : (TyApp.resolve? T pc ctx.κ_callee (.assoc c' assocId) false 64 = .ok rty) ↔
                                (TyApp.resolve? T pc ctx.κ_caller (.assoc c'' assocId) false 64 = .ok rty) := by
                              unfold TyApp.resolve?; rw [hbindEq]
                              cases ctx.κ_caller.traitArgs[c'']?.bind (·.assocSem assocId) with
                              | none => simp [throw, throwThe, MonadExceptOf.throw]
                              | some _ => dsimp only; split <;> simp [throw, throwThe, MonadExceptOf.throw, Pure.pure, Except.pure]
                            have hownEq : evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) (.assoc c' assocId) γt p v af' =
                                evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) (.assoc c'' assocId) γt p v af' := by
                              unfold evalOwnPlace; rw [hbindEq]
                            rw [propext hresEq, hownEq]
                        | concrete _ assocTys' =>
                          rw [htsub] at hmatch htaSpec htaPreds; dsimp only at hmatch htaSpec htaPreds
                          cases hf_opt : (assocTys'.find? (·.1 == assocId)).map (·.2) with
                          | none =>
                            rw [hf_opt] at hmatch htaPreds; rw [hmatch]; dsimp only
                            dsimp only at htaPreds
                            unfold evalOwnPlace
                            exact OFE.Dist.of_eq (BIBase.BiEntails.to_eq (htaPreds.2.1 rty γt p v
                              (by cases v <;> trivial)))
                          | some _ =>
                            rw [hf_opt] at hmatch htaSpec; rw [hmatch]; dsimp only
                            have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                              ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                              (.assoc c' assocId) false haBd
                            have ihA := evalOwnPlace_subst_dist_aux ctx af' hf.toPred hΦ
                              (.assoc c' assocId) γt p v haBd
                            simp only [TyApp.subst, htaSpec, Option.getD_some] at hresA ihA
                            rw [hresA]
                            exact sep_ne.ne .rfl ihA
                | Adt declId tArgs cArgs' trArgs' =>
                  dsimp only
                  exact evalOwnPlace_adt_subst_dist ctx hf hΦ rty rTys tyApps cArgs rTrs trArgs γt p v
                    declId tArgs cArgs' trArgs' hbd.1 hbd.2
                    (fun inner mConsts' subTrArgs af' => evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee)
                      (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs trArgs) mConsts' subTrArgs) γt p v af')
                    (fun inner mConsts' subTrArgs af' => evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
                      (.poly inner (tArgs.map fun tid => .poly tid (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) mConsts' subTrArgs) γt p v af')
                    (fun innerApp p' inner_v => evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) innerApp γt p' inner_v 64)
                    (fun innerApp p' inner_v => evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) innerApp γt p' inner_v 64)
                    (fun ts fs vs => evalOwnPlaceFieldList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts p fs γt vs 64)
                    (fun ts fs vs => evalOwnPlaceFieldList ctx.κ_caller (evalTyAppPreds ctx.κ_caller) ts p fs γt vs 64)
                    (fun ts vs => evalOwnNoAddrList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts γt vs 64)
                    (fun ts vs => evalOwnNoAddrList ctx.κ_caller (evalTyAppPreds ctx.κ_caller) ts γt vs 64)
                    (fun inner mConsts' subTrArgs af' haf hsubTrBd => by
                      subst haf
                      have hsubBd := inBounds_map_poly_subst (xs := tArgs) (cs := cArgs) (trs := trArgs) hbd.1 hbd.2
                      have ih := evalOwnPlace_subst_dist_aux ctx af' hf.toPred hΦ
                        (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs trArgs) mConsts' subTrArgs)
                        γt p v (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact ⟨hsubBd, hsubTrBd⟩)
                      rw [TyApp.subst_poly, subst_map_poly_subst] at ih; exact ih)
                    (fun innerApp p' inner_v hinnerBd _ =>
                      evalOwnPlace_subst_dist_aux ctx 64 hf.to64 hΦ innerApp γt p' inner_v hinnerBd)
                    (fun ts fs vs hts _ => evalOwnPlaceFieldList_subst_dist_aux ctx 64 hf.to64 hΦ ts p fs γt vs hts)
                    (fun ts vs hts _ => evalOwnNoAddrList_subst_dist_aux ctx 64 hf.to64 hΦ ts γt vs hts)
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      try simp only [LLBCVal.borrowMut.sizeOf_spec, LLBCVal.box.sizeOf_spec,
        LLBCVal.array.sizeOf_spec, TyApp.poly.sizeOf_spec, TyApp.stripTrees.sizeOf_spec]
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)

  private theorem evalShrPlace_subst_dist_aux {n : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel : Nat)
      (hf : SubstFuelPreds ctx aliasFuel)
      (hΦ : ∀ (t : TyApp), t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (t : TyApp) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
      (hbd : t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) :
      evalShrPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt q p v aliasFuel ≡{n}≡
        evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt q p v aliasFuel := by
    match t with
    | .base i =>
      have hi : i < ctx.κ_callee.tyArgs.length := by simpa [TyApp.inBounds] using hbd
      have hi' : i < ctx.tySub.length := by have := ctx.htyLen; omega
      have h1 : ctx.κ_callee.tyArgs[i]? = some ctx.κ_callee.tyArgs[i] := List.getElem?_eq_getElem hi
      have h2 : ctx.tySub[i]? = some ctx.tySub[i] := List.getElem?_eq_getElem hi'
      rw [TyApp.subst, h2, Option.getD_some]
      conv => lhs; unfold evalShrPlace; rw [h1]; dsimp only
      exact OFE.Dist.of_eq (congrArg (fun P => P.shrPlace γt q p v)
        (hf.htyPreds i ctx.κ_callee.tyArgs[i] ctx.tySub[i] aliasFuel (Nat.le_max_left _ _) h1 h2))
    | .assoc c a =>
      have hc : c < ctx.κ_callee.traitArgs.length := by simpa [TyApp.inBounds] using hbd
      have hspec := hf.hassocPreds c a hc
      cases ha : ctx.assocSub c a with
      | some a' =>
        rw [ha] at hspec
        obtain ⟨I, hI, hp⟩ := hspec
        rw [TyApp.subst, ha, Option.getD_some]
        conv => lhs; unfold evalShrPlace; rw [hI]; dsimp only
        exact OFE.Dist.of_eq (congrArg (fun P => P.shrPlace γt q p v) (hp aliasFuel (Nat.le_max_left _ _)))
      | none =>
        rw [ha] at hspec
        unfold TyApp.subst evalShrPlace
        rw [ha, Option.getD_none, hspec]
    | .stripTrees inner =>
      rw [TyApp.subst_stripTrees]
      unfold evalShrPlace
      exact evalShrPlace_subst_dist_aux ctx aliasFuel hf hΦ inner γt q p v hbd
    | .poly id tyApps cArgs trArgs =>
      rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
      have hresEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
        (.poly id tyApps cArgs trArgs) false
        (by simpa [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] using hbd)
      have hlistEq := TyApp.resolveList?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
        tyApps true hbd.1
      have htrEq := TyApp.resolveTraitArgs?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub ctx.htrLen ctx.htr trArgs hbd.2
      rw [TyApp.subst_poly] at hresEq ⊢
      unfold evalShrPlace
      rw [← hresEq, ← hlistEq, ← htrEq]
      cases hres : TyApp.resolve? T pc ctx.κ_callee (.poly id tyApps cArgs trArgs) false 64 with
      | error _ => exact .rfl
      | ok rty =>
        cases hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 with
        | error _ => exact .rfl
        | ok rTys =>
          cases htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs with
          | error _ => exact .rfl
          | ok rTrs =>
            cases hpty : getPolyTy? pc.bundle id with
            | error _ => exact .rfl
            | ok pty =>
              dsimp only
              cases pty with
              | Int _ | Bool | Char | RawByte | FnDef | FnPtr | RawPtr _ | DynMetadata _ | VTablePtr _ | Never
              | Slice _ | DynTrait _ _ _ _ | Unsupported _ => exact .rfl
              | PtrMetadata _ =>
                refine exists_ne fun mv => sep_ne.ne .rfl ?_
                have hconc := hf.to64.concretizesApp_subst ctx (.poly id tyApps cArgs trArgs) v mv
                  (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                simpa [TyApp.subst_poly] using OFE.Dist.of_eq (BIBase.BiEntails.to_eq hconc)
              | Ref mutbl inner =>
                cases mutbl with
                | Immutable => exact .rfl
                | Mutable =>
                  cases v with
                  | borrowMut _ v_in =>
                    refine exists_ne fun p' => sep_ne.ne .rfl (sep_ne.ne .rfl ?_)
                    have ih := evalShrPlace_subst_dist_aux ctx 64 hf.to64 hΦ
                      (.poly inner tyApps cArgs trArgs) γt q p' v_in
                      (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                    simpa [TyApp.subst_poly] using ih
                  | borrowRes _ => exact .rfl
                  | _ => exact .rfl
              | Box inner _ =>
                cases v with
                | box p' inner_v =>
                  have hinnerBd : (TyApp.poly inner tyApps cArgs trArgs).inBounds
                      ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                    rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd
                  have hinnerEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                    ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                    (.poly inner tyApps cArgs trArgs) false hinnerBd
                  rw [TyApp.subst_poly] at hinnerEq
                  dsimp only
                  rw [hinnerEq]
                  refine exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => ?_
                  refine sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl ?_)))
                  have ih := evalShrPlace_subst_dist_aux ctx 64 hf.to64 hΦ
                    (.poly inner tyApps cArgs trArgs) γt q p' inner_v hinnerBd
                  simpa [TyApp.subst_poly] using ih
                | _ => exact .rfl
              | Array elem _ =>
                dsimp only
                cases rty.ty with
                | Array mElem mCount =>
                  cases v with
                  | array vs =>
                    dsimp only
                    cases mElem.layout? T with
                    | none => exact .rfl
                    | some lay =>
                      cases lay with
                      | Sized elemSz _ =>
                        by_cases hlen : (vs.length == mCount.toNat) = true
                        · simp only [hlen, ↓reduceIte]
                          refine exists_ne fun _ => exists_ne fun _ => sep_ne.ne .rfl ?_
                          have ih := evalShrPlaceArrayElems_subst_dist_aux ctx 64 hf.to64 hΦ
                            (.poly elem tyApps cArgs trArgs) q p elemSz 0 γt vs
                            (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                          simpa [TyApp.subst_poly] using ih
                        · have hlenf : (vs.length == mCount.toNat) = false := Bool.eq_false_iff.mpr hlen
                          simp only [hlenf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                      | _ => exact .rfl
                  | _ => exact .rfl
                | _ => exact .rfl
              | Pattern _ _ =>
                cases aliasFuel with
                | zero => exact .rfl
                | succ af' =>
                  refine exists_ne fun mv => sep_ne.ne .rfl ?_
                  have hconc := hf.concretizesApp_subst ctx (.poly id tyApps cArgs trArgs) v mv
                    (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                  simpa [TyApp.subst_poly] using OFE.Dist.of_eq (BIBase.BiEntails.to_eq hconc)
              | TypeVar depth vid =>
                by_cases hd : (depth == 0) = true
                · simp only [hd, ↓reduceIte]
                  split
                  · rename_i a harg
                    have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                    split
                    · rename_i a' harg'
                      rw [List.getElem?_map, harg, Option.map_some, Option.some.injEq] at harg'
                      subst harg'
                      exact evalShrPlace_subst_dist_aux ctx aliasFuel hf hΦ a γt q p v
                        (hbd.1 a (List.mem_of_getElem? harg))
                    · rename_i hnone
                      rw [List.getElem?_map, harg] at hnone; cases hnone
                  · rename_i hnone
                    split
                    · rename_i a' harg'
                      rw [List.getElem?_map, hnone] at harg'; cases harg'
                    · exact .rfl
                · have hdf : (depth == 0) = false := Bool.eq_false_iff.mpr hd
                  simp only [hdf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
              | TraitType trId assocId extraTys extraConsts extraTrs =>
                dsimp only
                cases aliasFuel with
                | zero => exact .rfl
                | succ af' =>
                  dsimp only
                  have hst := resolveTraitTypeApp?_subst (T := T) pc.bundle
                    ctx.tySub ctx.cSub ctx.trSub ctx.assocSub
                    rTys tyApps cArgs rTrs trArgs trId assocId extraTys extraConsts extraTrs
                    (by have := ctx.htrLen; omega) hbd.2
                  dsimp only at hst
                  cases hL : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                      trId assocId extraTys extraConsts extraTrs with
                  | none => rw [hL] at hst; rw [hst]
                  | some a =>
                    rw [hL] at hst
                    have haBd : a.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true :=
                      resolveTraitTypeApp?_inBounds (T := T) pc.bundle hbd.1 hbd.2 hL
                    rcases hst with hR | ⟨c', rfl, hc', hmatch⟩
                    · rw [hR]; dsimp only
                      have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                        a false haBd
                      have ihA := evalShrPlace_subst_dist_aux ctx af' hf.toPred hΦ a γt q p v haBd
                      rw [hresA]
                      exact sep_ne.ne .rfl ihA
                    · have hc'_tr : c' < ctx.trSub.length := by have := ctx.htrLen; omega
                      have hgetTr : ctx.trSub[c']? = some ctx.trSub[c'] :=
                        List.getElem?_eq_getElem hc'_tr
                      have htaSpec := ctx.htrAssoc c' ctx.trSub[c'] assocId hc' hgetTr
                      have htaPreds := ctx.htrAssocPreds c' ctx.trSub[c'] assocId hc' hgetTr
                      rw [hgetTr] at hmatch
                      cases htsub : ctx.trSub[c'] with
                      | clause c'' =>
                        rw [htsub] at hmatch htaSpec; dsimp only at hmatch; rw [hmatch]; dsimp only
                        rcases htaSpec with haEq | ⟨_, hbindEq⟩
                        · have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                            ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                            (.assoc c' assocId) false haBd
                          have ihA := evalShrPlace_subst_dist_aux ctx af' hf.toPred hΦ
                            (.assoc c' assocId) γt q p v haBd
                          simp only [TyApp.subst, haEq, Option.getD_some] at hresA ihA
                          rw [hresA]
                          exact sep_ne.ne .rfl ihA
                        · have hresEq : (TyApp.resolve? T pc ctx.κ_callee (.assoc c' assocId) false 64 = .ok rty) ↔
                              (TyApp.resolve? T pc ctx.κ_caller (.assoc c'' assocId) false 64 = .ok rty) := by
                            unfold TyApp.resolve?; rw [hbindEq]
                            cases ctx.κ_caller.traitArgs[c'']?.bind (·.assocSem assocId) with
                            | none => simp [throw, throwThe, MonadExceptOf.throw]
                            | some _ => dsimp only; split <;> simp [throw, throwThe, MonadExceptOf.throw, Pure.pure, Except.pure]
                          have hshrEq : evalShrPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) (.assoc c' assocId) γt q p v af' =
                              evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) (.assoc c'' assocId) γt q p v af' := by
                            unfold evalShrPlace; rw [hbindEq]
                          rw [propext hresEq, hshrEq]
                      | concrete _ assocTys' =>
                        rw [htsub] at hmatch htaSpec htaPreds; dsimp only at hmatch htaSpec htaPreds
                        cases hf_opt : (assocTys'.find? (·.1 == assocId)).map (·.2) with
                        | none =>
                          rw [hf_opt] at hmatch htaPreds; rw [hmatch]; dsimp only
                          dsimp only at htaPreds
                          unfold evalShrPlace
                          exact OFE.Dist.of_eq (BIBase.BiEntails.to_eq (htaPreds.2.2 rty γt q p v))
                        | some _ =>
                          rw [hf_opt] at hmatch htaSpec; rw [hmatch]; dsimp only
                          have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                            ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                            (.assoc c' assocId) false haBd
                          have ihA := evalShrPlace_subst_dist_aux ctx af' hf.toPred hΦ
                            (.assoc c' assocId) γt q p v haBd
                          simp only [TyApp.subst, htaSpec, Option.getD_some] at hresA ihA
                          rw [hresA]
                          exact sep_ne.ne .rfl ihA
              | Adt declId tArgs cArgs' trArgs' =>
                dsimp only
                exact evalShrPlace_adt_subst_dist ctx hf hΦ rty rTys tyApps cArgs rTrs trArgs γt q p v
                  declId tArgs cArgs' trArgs' hbd.1 hbd.2
                  (fun inner mConsts' subTrArgs af' => evalShrPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee)
                    (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs trArgs) mConsts' subTrArgs) γt q p v af')
                  (fun inner mConsts' subTrArgs af' => evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
                    (.poly inner (tArgs.map fun tid => .poly tid (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                      (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) mConsts' subTrArgs) γt q p v af')
                  (fun innerApp p' inner_v => evalShrPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) innerApp γt q p' inner_v 64)
                  (fun innerApp p' inner_v => evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) innerApp γt q p' inner_v 64)
                  (fun ts fs vs => evalShrPlaceFieldList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts q p fs γt vs 64)
                  (fun ts fs vs => evalShrPlaceFieldList ctx.κ_caller (evalTyAppPreds ctx.κ_caller) ts q p fs γt vs 64)
                  (fun inner mConsts' subTrArgs af' haf hsubTrBd => by
                    subst haf
                    have hsubBd := inBounds_map_poly_subst (xs := tArgs) (cs := cArgs) (trs := trArgs) hbd.1 hbd.2
                    have ih := evalShrPlace_subst_dist_aux ctx af' hf.toPred hΦ
                      (.poly inner (tArgs.map fun tid => .poly tid tyApps cArgs trArgs) mConsts' subTrArgs)
                      γt q p v (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact ⟨hsubBd, hsubTrBd⟩)
                    rw [TyApp.subst_poly, subst_map_poly_subst] at ih; exact ih)
                  (fun innerApp p' inner_v hinnerBd _ =>
                    evalShrPlace_subst_dist_aux ctx 64 hf.to64 hΦ innerApp γt q p' inner_v hinnerBd)
                  (fun ts fs vs hts _ => evalShrPlaceFieldList_subst_dist_aux ctx 64 hf.to64 hΦ ts q p fs γt vs hts)
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      try simp only [LLBCVal.borrowMut.sizeOf_spec, LLBCVal.box.sizeOf_spec,
        LLBCVal.array.sizeOf_spec, TyApp.poly.sizeOf_spec, TyApp.stripTrees.sizeOf_spec]
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)

  private theorem evalOwnNoAddrList_subst_dist_aux {n : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel : Nat)
      (hf : SubstFuelPreds ctx aliasFuel)
      (hΦ : ∀ (t : TyApp), t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (ts : List TyApp) (γt : LLBCThreadId) (vs : List LLBCVal)
      (hbd : ∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) :
      evalOwnNoAddrList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts γt vs aliasFuel ≡{n}≡
        evalOwnNoAddrList ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) γt vs aliasFuel := by
    cases ts with
    | nil => cases vs <;> unfold evalOwnNoAddrList <;> exact .rfl
    | cons t ts' =>
      cases vs with
      | nil => unfold evalOwnNoAddrList; exact .rfl
      | cons v vs' =>
        simp only [List.map_cons, evalOwnNoAddrList]
        exact sep_ne.ne
          (evalOwnNoAddr_subst_dist_aux ctx aliasFuel hf hΦ t γt v (hbd t (by simp)))
          (evalOwnNoAddrList_subst_dist_aux ctx aliasFuel hf hΦ ts' γt vs'
            (fun y hy => hbd y (List.mem_cons_of_mem _ hy)))
  termination_by (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  private theorem evalOwnPlaceFieldList_subst_dist_aux {n : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel : Nat)
      (hf : SubstFuelPreds ctx aliasFuel)
      (hΦ : ∀ (t : TyApp), t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (ts : List TyApp) (p : MrPlace) (fs : List (Offset × Ty)) (γt : LLBCThreadId) (vs : List LLBCVal)
      (hbd : ∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) :
      evalOwnPlaceFieldList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts p fs γt vs aliasFuel ≡{n}≡
        evalOwnPlaceFieldList ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) p fs γt vs aliasFuel := by
    cases ts with
    | nil => cases fs <;> cases vs <;> unfold evalOwnPlaceFieldList <;> exact .rfl
    | cons t ts' =>
      cases fs with
      | nil => unfold evalOwnPlaceFieldList; exact .rfl
      | cons f fs' =>
        cases vs with
        | nil => unfold evalOwnPlaceFieldList; exact .rfl
        | cons v vs' =>
          simp only [List.map_cons, evalOwnPlaceFieldList]
          exact sep_ne.ne
            (evalOwnPlace_subst_dist_aux ctx aliasFuel hf hΦ t γt (placeOffset p f.1) v (hbd t (by simp)))
            (evalOwnPlaceFieldList_subst_dist_aux ctx aliasFuel hf hΦ ts' p fs' γt vs'
              (fun y hy => hbd y (List.mem_cons_of_mem _ hy)))
  termination_by (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  private theorem evalShrPlaceFieldList_subst_dist_aux {n : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel : Nat)
      (hf : SubstFuelPreds ctx aliasFuel)
      (hΦ : ∀ (t : TyApp), t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (ts : List TyApp) (q : Qp) (p : MrPlace) (fs : List (Offset × Ty)) (γt : LLBCThreadId) (vs : List LLBCVal)
      (hbd : ∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) :
      evalShrPlaceFieldList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts q p fs γt vs aliasFuel ≡{n}≡
        evalShrPlaceFieldList ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) q p fs γt vs aliasFuel := by
    cases ts with
    | nil => cases fs <;> cases vs <;> unfold evalShrPlaceFieldList <;> exact .rfl
    | cons t ts' =>
      cases fs with
      | nil => unfold evalShrPlaceFieldList; exact .rfl
      | cons f fs' =>
        cases vs with
        | nil => unfold evalShrPlaceFieldList; exact .rfl
        | cons v vs' =>
          simp only [List.map_cons, evalShrPlaceFieldList]
          exact sep_ne.ne
            (evalShrPlace_subst_dist_aux ctx aliasFuel hf hΦ t γt q (placeOffset p f.1) v (hbd t (by simp)))
            (evalShrPlaceFieldList_subst_dist_aux ctx aliasFuel hf hΦ ts' q p fs' γt vs'
              (fun y hy => hbd y (List.mem_cons_of_mem _ hy)))
  termination_by (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  private theorem evalOwnPlaceArrayElems_subst_dist_aux {n : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel : Nat)
      (hf : SubstFuelPreds ctx aliasFuel)
      (hΦ : ∀ (t : TyApp), t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (elemApp : TyApp) (p : MrPlace) (elemSz : Size) (idx : Nat) (γt : LLBCThreadId) (vs : List LLBCVal)
      (hbd : elemApp.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) :
      evalOwnPlaceArrayElems ctx.κ_callee (evalTyAppPreds ctx.κ_callee) elemApp p elemSz idx γt vs aliasFuel ≡{n}≡
        evalOwnPlaceArrayElems ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (elemApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) p elemSz idx γt vs aliasFuel := by
    cases vs with
    | nil => unfold evalOwnPlaceArrayElems; exact .rfl
    | cons v vs' =>
      unfold evalOwnPlaceArrayElems
      exact sep_ne.ne
        (evalOwnPlace_subst_dist_aux ctx aliasFuel hf hΦ elemApp γt (placeOffset p ⟨idx * elemSz.raw⟩) v hbd)
        (evalOwnPlaceArrayElems_subst_dist_aux ctx aliasFuel hf hΦ elemApp p elemSz (idx + 1) γt vs' hbd)
  termination_by (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  private theorem evalShrPlaceArrayElems_subst_dist_aux {n : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel : Nat)
      (hf : SubstFuelPreds ctx aliasFuel)
      (hΦ : ∀ (t : TyApp), t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (elemApp : TyApp) (q : Qp) (p : MrPlace) (elemSz : Size) (idx : Nat) (γt : LLBCThreadId) (vs : List LLBCVal)
      (hbd : elemApp.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) :
      evalShrPlaceArrayElems ctx.κ_callee (evalTyAppPreds ctx.κ_callee) elemApp q p elemSz idx γt vs aliasFuel ≡{n}≡
        evalShrPlaceArrayElems ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (elemApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) q p elemSz idx γt vs aliasFuel := by
    cases vs with
    | nil => unfold evalShrPlaceArrayElems; exact .rfl
    | cons v vs' =>
      unfold evalShrPlaceArrayElems
      exact sep_ne.ne
        (evalShrPlace_subst_dist_aux ctx aliasFuel hf hΦ elemApp γt q (placeOffset p ⟨idx * elemSz.raw⟩) v hbd)
        (evalShrPlaceArrayElems_subst_dist_aux ctx aliasFuel hf hΦ elemApp q p elemSz (idx + 1) γt vs' hbd)
  termination_by (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega
end

private theorem evalTyAppPreds_subst_dist_ctx
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) (hf : SubstFuelPreds ctx 64) :
    ∀ (n : Nat) (t : TyApp),
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      evalTyAppPreds ctx.κ_callee t ≡{n}≡
        evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) := by
  intro n
  refine Nat.strongRecOn n fun n ih => by
    intro t hbd
    have hΦ : ∀ (u : TyApp), u.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee u)
          (evalTyAppPreds ctx.κ_caller (u.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) :=
      fun u hu m hm => ih m hm u hu
    rw [evalTyAppPreds_unfold ctx.κ_callee t,
      evalTyAppPreds_unfold ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)]
    rw [SemTyPreds.dist_iff]
    refine ⟨fun v mv => ?_, fun γt v => ?_, fun γt p v => ?_, fun γt q p v => ?_⟩
    · exact OFE.Dist.of_eq (BIBase.BiEntails.to_eq (hf.concretizesApp_subst ctx t v mv hbd))
    · exact evalOwnNoAddr_subst_dist_aux ctx 64 hf hΦ t γt v hbd
    · exact evalOwnPlace_subst_dist_aux ctx 64 hf hΦ t γt p v hbd
    · exact evalShrPlace_subst_dist_aux ctx 64 hf hΦ t γt q p v hbd

theorem evalOwnNoAddr_subst_dist {n : Nat}
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (aliasFuel : Nat)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
        if I.resolvedTy.isPointeeOnly && !allowPo then
          throw s!"pointee-only base type arg {i} cannot be used by value"
        else Pure.pure I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      af ≤ max aliasFuel 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
            if I.resolvedTy.isPointeeOnly && !allowPo then
              throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
            else Pure.pure I.resolvedTy
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (af : Nat), af ≤ max aliasFuel 64 →
            I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a => assocSub c aid = some a
        | none =>
          ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
             else iprop(⌜False⌝))))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝))))
        | some _ => True
      | .clause _ => True)
    (hΦ : ∀ (t : TyApp), t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true →
      OFE.DistLater n (evalTyAppPreds κ_callee t)
        (evalTyAppPreds κ_caller (t.subst tySub cSub trSub assocSub)))
    (t : TyApp) (γt : LLBCThreadId) (v : LLBCVal)
    (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true) :
    evalOwnNoAddr κ_callee (evalTyAppPreds κ_callee) t γt v aliasFuel ≡{n}≡
      evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller)
        (t.subst tySub cSub trSub assocSub) γt v aliasFuel :=
  evalOwnNoAddr_subst_dist_aux
    ⟨κ_caller, κ_callee, tySub, cSub, trSub, assocSub, htyLen, hty, htrLen, htr, hassoc, htrAssoc, htrAssocPreds⟩
    aliasFuel ⟨htyPreds, hassocPreds⟩ hΦ t γt v hbd

theorem evalOwnPlace_subst_dist {n : Nat}
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (aliasFuel : Nat)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
        if I.resolvedTy.isPointeeOnly && !allowPo then
          throw s!"pointee-only base type arg {i} cannot be used by value"
        else Pure.pure I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      af ≤ max aliasFuel 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
            if I.resolvedTy.isPointeeOnly && !allowPo then
              throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
            else Pure.pure I.resolvedTy
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (af : Nat), af ≤ max aliasFuel 64 →
            I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a => assocSub c aid = some a
        | none =>
          ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
             else iprop(⌜False⌝))))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝))))
        | some _ => True
      | .clause _ => True)
    (hΦ : ∀ (t : TyApp), t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true →
      OFE.DistLater n (evalTyAppPreds κ_callee t)
        (evalTyAppPreds κ_caller (t.subst tySub cSub trSub assocSub)))
    (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true) :
    evalOwnPlace κ_callee (evalTyAppPreds κ_callee) t γt p v aliasFuel ≡{n}≡
      evalOwnPlace κ_caller (evalTyAppPreds κ_caller)
        (t.subst tySub cSub trSub assocSub) γt p v aliasFuel :=
  evalOwnPlace_subst_dist_aux
    ⟨κ_caller, κ_callee, tySub, cSub, trSub, assocSub, htyLen, hty, htrLen, htr, hassoc, htrAssoc, htrAssocPreds⟩
    aliasFuel ⟨htyPreds, hassocPreds⟩ hΦ t γt p v hbd

theorem evalShrPlace_subst_dist {n : Nat}
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (aliasFuel : Nat)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
        if I.resolvedTy.isPointeeOnly && !allowPo then
          throw s!"pointee-only base type arg {i} cannot be used by value"
        else Pure.pure I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      af ≤ max aliasFuel 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
            if I.resolvedTy.isPointeeOnly && !allowPo then
              throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
            else Pure.pure I.resolvedTy
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (af : Nat), af ≤ max aliasFuel 64 →
            I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a => assocSub c aid = some a
        | none =>
          ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
             else iprop(⌜False⌝))))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝))))
        | some _ => True
      | .clause _ => True)
    (hΦ : ∀ (t : TyApp), t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true →
      OFE.DistLater n (evalTyAppPreds κ_callee t)
        (evalTyAppPreds κ_caller (t.subst tySub cSub trSub assocSub)))
    (t : TyApp) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
    (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true) :
    evalShrPlace κ_callee (evalTyAppPreds κ_callee) t γt q p v aliasFuel ≡{n}≡
      evalShrPlace κ_caller (evalTyAppPreds κ_caller)
        (t.subst tySub cSub trSub assocSub) γt q p v aliasFuel :=
  evalShrPlace_subst_dist_aux
    ⟨κ_caller, κ_callee, tySub, cSub, trSub, assocSub, htyLen, hty, htrLen, htr, hassoc, htrAssoc, htrAssocPreds⟩
    aliasFuel ⟨htyPreds, hassocPreds⟩ hΦ t γt q p v hbd

theorem evalTyAppPreds_subst
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
        if I.resolvedTy.isPointeeOnly && !allowPo then
          throw s!"pointee-only base type arg {i} cannot be used by value"
        else Pure.pure I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      af ≤ 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
            if I.resolvedTy.isPointeeOnly && !allowPo then
              throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
            else Pure.pure I.resolvedTy
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (af : Nat), af ≤ 64 →
            I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a => assocSub c aid = some a
        | none =>
          ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
             else iprop(⌜False⌝))))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝))))
        | some _ => True
      | .clause _ => True)
    (t : TyApp)
    (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true) :
    evalTyAppPreds κ_callee t =
      evalTyAppPreds κ_caller (t.subst tySub cSub trSub assocSub) :=
  OFE.eq_dist.mpr fun n =>
    evalTyAppPreds_subst_dist_ctx
      ⟨κ_caller, κ_callee, tySub, cSub, trSub, assocSub, htyLen, hty, htrLen, htr, hassoc, htrAssoc, htrAssocPreds⟩
      ⟨by simpa using htyPreds, by simpa using hassocPreds⟩ n t hbd

theorem evalTyAppPreds_subst_ownNoAddr
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
        if I.resolvedTy.isPointeeOnly && !allowPo then
          throw s!"pointee-only base type arg {i} cannot be used by value"
        else Pure.pure I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      af ≤ 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
            if I.resolvedTy.isPointeeOnly && !allowPo then
              throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
            else Pure.pure I.resolvedTy
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (af : Nat), af ≤ 64 →
            I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a => assocSub c aid = some a
        | none =>
          ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
             else iprop(⌜False⌝))))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝))))
        | some _ => True
      | .clause _ => True)
    (t : TyApp) (γt : LLBCThreadId) (v : LLBCVal)
    (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true) :
    (evalTyAppPreds κ_callee t).ownNoAddr γt v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller (t.subst tySub cSub trSub assocSub)).ownNoAddr γt v :=
  BIBase.BiEntails.of_eq
    (congrArg (fun P => P.ownNoAddr γt v)
      (evalTyAppPreds_subst pc κ_caller κ_callee tySub cSub trSub assocSub
        htyLen hty htyPreds htrLen htr hassoc hassocPreds htrAssoc htrAssocPreds t hbd))

theorem evalTyAppPreds_subst_ownPlace
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
        if I.resolvedTy.isPointeeOnly && !allowPo then
          throw s!"pointee-only base type arg {i} cannot be used by value"
        else Pure.pure I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      af ≤ 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
            if I.resolvedTy.isPointeeOnly && !allowPo then
              throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
            else Pure.pure I.resolvedTy
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (af : Nat), af ≤ 64 →
            I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a => assocSub c aid = some a
        | none =>
          ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
             else iprop(⌜False⌝))))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝))))
        | some _ => True
      | .clause _ => True)
    (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true) :
    (evalTyAppPreds κ_callee t).ownPlace γt p v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller (t.subst tySub cSub trSub assocSub)).ownPlace γt p v :=
  BIBase.BiEntails.of_eq
    (congrArg (fun P => P.ownPlace γt p v)
      (evalTyAppPreds_subst pc κ_caller κ_callee tySub cSub trSub assocSub
        htyLen hty htyPreds htrLen htr hassoc hassocPreds htrAssoc htrAssocPreds t hbd))

theorem evalTyAppPreds_subst_shrPlace
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
        if I.resolvedTy.isPointeeOnly && !allowPo then
          throw s!"pointee-only base type arg {i} cannot be used by value"
        else Pure.pure I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      af ≤ 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
            if I.resolvedTy.isPointeeOnly && !allowPo then
              throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
            else Pure.pure I.resolvedTy
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (af : Nat), af ≤ 64 →
            I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a => assocSub c aid = some a
        | none =>
          ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
             else iprop(⌜False⌝))))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝))))
        | some _ => True
      | .clause _ => True)
    (t : TyApp) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
    (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true) :
    (evalTyAppPreds κ_callee t).shrPlace γt q p v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller (t.subst tySub cSub trSub assocSub)).shrPlace γt q p v :=
  BIBase.BiEntails.of_eq
    (congrArg (fun P => P.shrPlace γt q p v)
      (evalTyAppPreds_subst pc κ_caller κ_callee tySub cSub trSub assocSub
        htyLen hty htyPreds htrLen htr hassoc hassocPreds htrAssoc htrAssocPreds t hbd))

end MutualSubst

end StepIndexedSubstitution

/-! ## Section 3: Polymorphic `CallWP`-Ready Corollaries -/

section CallWPCorollaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

theorem TyApp.ofPoly_subst {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (pty : PolyTyId) :
    (TyApp.ofPoly κ_callee pty).subst tySub cSub trSub assocSub =
      .poly pty tySub κ_callee.constArgs trSub := by
  unfold TyApp.ofPoly
  rw [TyApp.subst_poly]
  congr 1
  · apply List.ext_getElem
    · simp [htyLen]
    · intro i h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, TyApp.subst]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  · apply List.ext_getElem
    · simp [htrLen]
    · intro c h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, TyApp.substTraitArg_clause]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem ownValPlace_subst
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
        if I.resolvedTy.isPointeeOnly && !allowPo then
          throw s!"pointee-only base type arg {i} cannot be used by value"
        else Pure.pure I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      af ≤ 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
            if I.resolvedTy.isPointeeOnly && !allowPo then
              throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
            else Pure.pure I.resolvedTy
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (af : Nat), af ≤ 64 →
            I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a => assocSub c aid = some a
        | none =>
          ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
             else iprop(⌜False⌝))))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝))))
        | some _ => True
      | .clause _ => True)
    (pty : PolyTyId) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    ownValPlace κ_callee γt p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty tySub κ_callee.constArgs trSub)).ownPlace
        γt p v := by
  unfold ownValPlace
  have heq := evalTyAppPreds_subst_ownPlace pc κ_caller κ_callee tySub cSub trSub assocSub
    htyLen hty htyPreds htrLen htr hassoc hassocPreds htrAssoc htrAssocPreds
    (TyApp.ofPoly κ_callee pty) γt p v (TyApp.inBounds_ofPoly κ_callee pty)
  rwa [TyApp.ofPoly_subst κ_callee tySub cSub trSub assocSub htyLen htrLen pty] at heq

theorem ownValNoAddr_subst
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
        if I.resolvedTy.isPointeeOnly && !allowPo then
          throw s!"pointee-only base type arg {i} cannot be used by value"
        else Pure.pure I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      af ≤ 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
            if I.resolvedTy.isPointeeOnly && !allowPo then
              throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
            else Pure.pure I.resolvedTy
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (af : Nat), af ≤ 64 →
            I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a => assocSub c aid = some a
        | none =>
          ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
             else iprop(⌜False⌝))))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝))))
        | some _ => True
      | .clause _ => True)
    (pty : PolyTyId) (γt : LLBCThreadId) (v : LLBCVal) :
    ownValNoAddr κ_callee γt pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty tySub κ_callee.constArgs trSub)).ownNoAddr
        γt v := by
  unfold ownValNoAddr
  have heq := evalTyAppPreds_subst_ownNoAddr pc κ_caller κ_callee tySub cSub trSub assocSub
    htyLen hty htyPreds htrLen htr hassoc hassocPreds htrAssoc htrAssocPreds
    (TyApp.ofPoly κ_callee pty) γt v (TyApp.inBounds_ofPoly κ_callee pty)
  rwa [TyApp.ofPoly_subst κ_callee tySub cSub trSub assocSub htyLen htrLen pty] at heq

theorem shrValPlace_subst
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
        if I.resolvedTy.isPointeeOnly && !allowPo then
          throw s!"pointee-only base type arg {i} cannot be used by value"
        else Pure.pure I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      af ≤ 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
            if I.resolvedTy.isPointeeOnly && !allowPo then
              throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
            else Pure.pure I.resolvedTy
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (af : Nat), af ≤ 64 →
            I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a => assocSub c aid = some a
        | none =>
          ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
             else iprop(⌜False⌝))))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝))))
        | some _ => True
      | .clause _ => True)
    (pty : PolyTyId) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    shrValPlace κ_callee γt q p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty tySub κ_callee.constArgs trSub)).shrPlace
        γt q p v := by
  unfold shrValPlace
  have heq := evalTyAppPreds_subst_shrPlace pc κ_caller κ_callee tySub cSub trSub assocSub
    htyLen hty htyPreds htrLen htr hassoc hassocPreds htrAssoc htrAssocPreds
    (TyApp.ofPoly κ_callee pty) γt q p v (TyApp.inBounds_ofPoly κ_callee pty)
  rwa [TyApp.ofPoly_subst κ_callee tySub cSub trSub assocSub htyLen htrLen pty] at heq

private theorem noAlias_preds_lift
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (assocSub : Nat → Nat → Option TyApp)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalTyAppPreds κ_caller a)
    (htyNoAlias : ∀ a ∈ tySub, TyApp.aliasDepthLe pc.bundle a 0 = true)
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocNoAlias : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a → TyApp.aliasDepthLe pc.bundle a 0 = true) :
    (∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      af ≤ 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af) ∧
    (∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (af : Nat), af ≤ 64 →
            I.preds = evalStepFuel κ_caller (evalTyAppPreds κ_caller) a af)
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid)) := by
  refine ⟨?_, ?_⟩
  · intro i I a af _ h1 h2
    rw [htyPreds i I a h1 h2,
      evalStepFuel_evalTyAppPreds_eq_of_noAlias κ_caller (htyNoAlias a (List.mem_of_getElem? h2)) af]
  · intro c aid hc
    have hs := hassocPreds c aid hc
    cases ha : assocSub c aid with
    | none => rw [ha] at hs; exact hs
    | some a =>
      rw [ha] at hs
      obtain ⟨I, hI, hp⟩ := hs
      refine ⟨I, hI, fun af _ => ?_⟩
      rw [hp, evalStepFuel_evalTyAppPreds_eq_of_noAlias κ_caller (hassocNoAlias c aid a hc ha) af]

theorem evalTyAppPreds_subst_of_noAlias
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
        if I.resolvedTy.isPointeeOnly && !allowPo then
          throw s!"pointee-only base type arg {i} cannot be used by value"
        else Pure.pure I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalTyAppPreds κ_caller a)
    (htyNoAlias : ∀ a ∈ tySub, TyApp.aliasDepthLe pc.bundle a 0 = true)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
            if I.resolvedTy.isPointeeOnly && !allowPo then
              throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
            else Pure.pure I.resolvedTy
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocNoAlias : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a → TyApp.aliasDepthLe pc.bundle a 0 = true)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a => assocSub c aid = some a
        | none =>
          ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
             else iprop(⌜False⌝))))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝))))
        | some _ => True
      | .clause _ => True)
    (t : TyApp)
    (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true) :
    evalTyAppPreds κ_callee t =
      evalTyAppPreds κ_caller (t.subst tySub cSub trSub assocSub) := by
  obtain ⟨hty', hassoc'⟩ := noAlias_preds_lift pc κ_caller κ_callee tySub assocSub
    htyPreds htyNoAlias hassocPreds hassocNoAlias
  exact evalTyAppPreds_subst pc κ_caller κ_callee tySub cSub trSub assocSub
    htyLen hty hty' htrLen htr hassoc hassoc' htrAssoc htrAssocPreds t hbd

theorem ownValPlace_subst_of_noAlias
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
        if I.resolvedTy.isPointeeOnly && !allowPo then
          throw s!"pointee-only base type arg {i} cannot be used by value"
        else Pure.pure I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalTyAppPreds κ_caller a)
    (htyNoAlias : ∀ a ∈ tySub, TyApp.aliasDepthLe pc.bundle a 0 = true)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
            if I.resolvedTy.isPointeeOnly && !allowPo then
              throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
            else Pure.pure I.resolvedTy
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocNoAlias : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a → TyApp.aliasDepthLe pc.bundle a 0 = true)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a => assocSub c aid = some a
        | none =>
          ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
             else iprop(⌜False⌝))))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝))))
        | some _ => True
      | .clause _ => True)
    (pty : PolyTyId) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    ownValPlace κ_callee γt p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty tySub κ_callee.constArgs trSub)).ownPlace
        γt p v := by
  obtain ⟨hty', hassoc'⟩ := noAlias_preds_lift pc κ_caller κ_callee tySub assocSub
    htyPreds htyNoAlias hassocPreds hassocNoAlias
  exact ownValPlace_subst pc κ_caller κ_callee tySub cSub trSub assocSub
    htyLen hty hty' htrLen htr hassoc hassoc' htrAssoc htrAssocPreds pty γt p v

theorem ownValNoAddr_subst_of_noAlias
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
        if I.resolvedTy.isPointeeOnly && !allowPo then
          throw s!"pointee-only base type arg {i} cannot be used by value"
        else Pure.pure I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalTyAppPreds κ_caller a)
    (htyNoAlias : ∀ a ∈ tySub, TyApp.aliasDepthLe pc.bundle a 0 = true)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
            if I.resolvedTy.isPointeeOnly && !allowPo then
              throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
            else Pure.pure I.resolvedTy
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocNoAlias : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a → TyApp.aliasDepthLe pc.bundle a 0 = true)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a => assocSub c aid = some a
        | none =>
          ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
             else iprop(⌜False⌝))))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝))))
        | some _ => True
      | .clause _ => True)
    (pty : PolyTyId) (γt : LLBCThreadId) (v : LLBCVal) :
    ownValNoAddr κ_callee γt pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty tySub κ_callee.constArgs trSub)).ownNoAddr
        γt v := by
  obtain ⟨hty', hassoc'⟩ := noAlias_preds_lift pc κ_caller κ_callee tySub assocSub
    htyPreds htyNoAlias hassocPreds hassocNoAlias
  exact ownValNoAddr_subst pc κ_caller κ_callee tySub cSub trSub assocSub
    htyLen hty hty' htrLen htr hassoc hassoc' htrAssoc htrAssocPreds pty γt v

theorem shrValPlace_subst_of_noAlias
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
        if I.resolvedTy.isPointeeOnly && !allowPo then
          throw s!"pointee-only base type arg {i} cannot be used by value"
        else Pure.pure I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalTyAppPreds κ_caller a)
    (htyNoAlias : ∀ a ∈ tySub, TyApp.aliasDepthLe pc.bundle a 0 = true)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
            if I.resolvedTy.isPointeeOnly && !allowPo then
              throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
            else Pure.pure I.resolvedTy
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocNoAlias : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a → TyApp.aliasDepthLe pc.bundle a 0 = true)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a => assocSub c aid = some a
        | none =>
          ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
             else iprop(⌜False⌝))))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then
              iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                concretizesResolvedTy T pc rty.ty v mv)
             else iprop(⌜False⌝))))
        | some _ => True
      | .clause _ => True)
    (pty : PolyTyId) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    shrValPlace κ_callee γt q p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty tySub κ_callee.constArgs trSub)).shrPlace
        γt q p v := by
  obtain ⟨hty', hassoc'⟩ := noAlias_preds_lift pc κ_caller κ_callee tySub assocSub
    htyPreds htyNoAlias hassocPreds hassocNoAlias
  exact shrValPlace_subst pc κ_caller κ_callee tySub cSub trSub assocSub
    htyLen hty hty' htrLen htr hassoc hassoc' htrAssoc htrAssocPreds pty γt q p v

end CallWPCorollaries

end LLBC
