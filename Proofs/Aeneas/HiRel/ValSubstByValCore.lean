/-
  Per-Value Generic Substitution over `HiInstCtx` & `SemCtx.empty` (`Aeneas.HiRel.ValSubstByVal`).

  Bridges and extends `Proofs.LLBC.ValOwnSubst` (`ownValPlace_subst`, `shrValPlace_subst`,
  `ownValNoAddr_subst`, `concretizesPoly_subst`) to `HiInstCtx` (`SemCtx.empty`) by inducting
  structurally on `(sizeOf v, aliasFuel, sizeOf t)`:
  - Section 1: Value-guided alias-depth bound `TyApp.valAliasDepthLe` (stopping at finite runtime
      values so transparent `Box`-recursive ADTs such as `enum List<T> { Nil, Cons(T, Box<List<T>>) }`
      pass with `k = kMax = 0`), `stripMeta` congruence, `evalAliasDepthLe` bridge, and
      positive regression over `LLBC.boxRecListBundle`.
  - Section 2: `SemTyPredsEquiv`, `HiTyArgAgree`, `HiInstCtx.instCallee` composition helpers,
      `ValSubstCtx` / `HiSubstCtx`, and `SemTyInterp` agreement lemmas.
  - Section 3: Per-value `concretizesApp_subst_of_val` and `concretizes_subst_of_val`.
  - Section 4: Per-value `evalOwnNoAddr` / `evalOwnPlace` / `evalShrPlace` substitution over
      `SemCtx.empty`.
  - Section 5: Public `HiInstCtx` & `InstCtx` corollaries (`ownValPlace_subst_of_val`,
      `shrValPlace_subst_of_val`, `ownValNoAddr_subst_of_val`, `concretizes_subst_of_val`,
      no-alias specializations, and `HiSubstCtx` wrappers).
-/
import Proofs.Aeneas.HiRel.HiTyRelDefs
import Proofs.LLBC.ValOwnSubst
import Proofs.LLBC.ValOwnAliasFuel

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.HiRel

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC _root_.LLBC.Poly

/-! ## Section 1: Value-Guided Alias-Depth Bound (`TyApp.valAliasDepthLe`) -/

section ValAliasDepthSection

mutual
  /-- Value-guided syntactic alias-depth bound for `evalTyAppPreds` over `SemCtx.empty`.
      Unlike `TyApp.evalAliasDepthLe` (which decrements `structFuel` inside `Box` and `&mut`
      and therefore returns `false` on `Box`-recursive ADTs like `List<T>`), `valAliasDepthLe`
      follows the finite runtime value `v : LLBCVal` and resets the alias budget to `kMax`
      whenever crossing `.Ref .Mutable`, `.Box`, or `adt.isBox`. -/
  def valAliasDepthLe (bundle : PolyBundle) (t : TyApp) (k kMax : Nat) (v : LLBCVal) : Bool :=
    match t with
    | .base _ => true
    | .assoc _ _ => true
    | .poly id tyApps cArgs trArgs
    | .polyNoTrees id tyApps cArgs trArgs =>
      match getPolyTy? bundle id with
      | .ok (.Pattern baseId _) =>
        match k with
        | 0 => false
        | k' + 1 => valAliasDepthLe bundle (.poly baseId tyApps cArgs trArgs) k' kMax v
      | .ok (.TypeVar depth vid) =>
        if depth == 0 then
          match harg : tyApps[vid]? with
          | some a =>
            have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
            valAliasDepthLe bundle a k kMax v
          | none => true
        else true
      | .ok (.TraitType trId assocId extraTys extraConsts extraTrs) =>
        match k with
        | 0 => false
        | k' + 1 =>
          match getTraitRefDef? bundle trId with
          | .ok (.Clause depth c _) =>
            if depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty then
              match trArgs[c]? with
              | some (.clause _) => true
              | some (.concrete _ assocTys) =>
                match assocTys.find? (·.1 == assocId) with
                | some (_, a0) => valAliasDepthLe bundle a0 k' kMax v
                | none => true
              | none => true
            else true
          | .ok (.TraitImpl implId _ tArgs _ trArgs') =>
            match findTraitImpl? bundle implId with
            | .ok timpl =>
              match timpl.types.find? (·.1 == assocId) with
              | some (_, assocPolyTy) =>
                let subTrs := (trArgs' ++ extraTrs).map
                  (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)
                valAliasDepthLe bundle
                  (.poly assocPolyTy ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                    [] subTrs)
                  k' kMax v
              | none => true
            | .error _ => true
          | _ => true
      | .ok (.Array elem _) =>
        match v with
        | .array vs => valAliasDepthLeRep bundle (.poly elem tyApps cArgs trArgs) k kMax vs
        | _ => true
      | .ok (.Ref .Mutable inner) =>
        match v with
        | .borrowMut _ v_in => valAliasDepthLe bundle (.poly inner tyApps cArgs trArgs) kMax kMax v_in
        | _ => true
      | .ok (.Box inner _) =>
        match v with
        | .box _ inner_v => valAliasDepthLe bundle (.poly inner tyApps cArgs trArgs) kMax kMax inner_v
        | _ => true
      | .ok (.Adt declId tArgs _ trArgs') =>
        match findAdt? bundle declId with
        | .ok adt =>
          let subApps := tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)
          let subTrs := trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)
          match adt.kind with
          | .Alias inner =>
            match k with
            | 0 => false
            | k' + 1 => valAliasDepthLe bundle (.poly inner subApps [] subTrs) k' kMax v
          | _ =>
            if adt.isBox then
              match tArgs[0]?, v with
              | some inner, .box _ inner_v =>
                valAliasDepthLe bundle (.poly inner tyApps cArgs trArgs) kMax kMax inner_v
              | _, _ => true
            else if adt.isUnsafeCell || adt.isUnsafePinned then true
            else
              match adt.kind with
              | .Struct fields =>
                match v with
                | .tuple vs =>
                  if vs.length == fields.length then
                    valAliasDepthLeZip bundle (fields.map fun fid => .poly fid subApps [] subTrs) k kMax vs
                  else true
                | _ => true
              | .Enum variants =>
                match v with
                | .variant d vs =>
                  match variants.find? (fun (_, vd, _) => vd == d) with
                  | some (_, _, vFields) =>
                    if vs.length == vFields.length then
                      valAliasDepthLeZip bundle (vFields.map fun fid => .poly fid subApps [] subTrs) k kMax vs
                    else true
                  | none => true
                | _ => true
              | _ => true
        | .error _ => true
      | _ => true
  termination_by (sizeOf v, k, sizeOf t, 0)
  decreasing_by
    all_goals
      try simp only [LLBCVal.array.sizeOf_spec, LLBCVal.borrowMut.sizeOf_spec,
        LLBCVal.box.sizeOf_spec, LLBCVal.tuple.sizeOf_spec, LLBCVal.variant.sizeOf_spec]
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _;
          (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.polyNoTrees.sizeOf_spec]); omega)

  /-- Element-wise `valAliasDepthLe` across array elements `vs`. -/
  def valAliasDepthLeRep (bundle : PolyBundle) (elemApp : TyApp) (k kMax : Nat) :
      List LLBCVal → Bool
    | [] => true
    | v :: vs => valAliasDepthLe bundle elemApp k kMax v && valAliasDepthLeRep bundle elemApp k kMax vs
  termination_by vs => (sizeOf vs, k, 0, 1)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  /-- Field-wise `valAliasDepthLe` across aligned field type/value lists. -/
  def valAliasDepthLeZip (bundle : PolyBundle) :
      List TyApp → Nat → Nat → List LLBCVal → Bool
    | [], _, _, [] => true
    | t :: ts, k, kMax, v :: vs =>
      valAliasDepthLe bundle t k kMax v && valAliasDepthLeZip bundle ts k kMax vs
    | _, _, _, _ => true
  termination_by _ k _ vs => (sizeOf vs, k, 0, 1)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega
end

@[simp] theorem valAliasDepthLe_base (bundle : PolyBundle) (i k kMax : Nat) (v : LLBCVal) :
    valAliasDepthLe bundle (.base i) k kMax v = true := by
  unfold valAliasDepthLe; rfl

@[simp] theorem valAliasDepthLe_assoc (bundle : PolyBundle) (c aid k kMax : Nat) (v : LLBCVal) :
    valAliasDepthLe bundle (.assoc c aid) k kMax v = true := by
  unfold valAliasDepthLe; rfl

theorem valAliasDepthLe_polyNoTrees (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k kMax : Nat) (v : LLBCVal) :
    valAliasDepthLe bundle (.polyNoTrees id tyApps cArgs trArgs) k kMax v =
      valAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k kMax v := by
  unfold valAliasDepthLe; rfl

theorem valAliasDepthLe_polyWith (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k kMax : Nat) (v : LLBCVal) :
    valAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k kMax v =
      valAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k kMax v := by
  cases nst
  · exact valAliasDepthLe_polyNoTrees bundle id tyApps cArgs trArgs k kMax v
  · rfl

@[simp] theorem valAliasDepthLe_withNst (bundle : PolyBundle) (nst : Bool) (t : TyApp)
    (k kMax : Nat) (v : LLBCVal) :
    valAliasDepthLe bundle (t.withNst nst) k kMax v =
      valAliasDepthLe bundle t k kMax v := by
  cases t with
  | base _ | assoc _ _ => cases nst <;> rfl
  | poly id ts cs trs | polyNoTrees id ts cs trs =>
    cases nst <;> simp [TyApp.withNst, valAliasDepthLe_polyNoTrees]

theorem valAliasDepthLe_typeVar (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k kMax : Nat) (v : LLBCVal) (depth vid : Nat)
    (hpty : getPolyTy? bundle id = .ok (.TypeVar depth vid)) :
    valAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k kMax v =
      if depth == 0 then
        match tyApps[vid]? with
        | some a => valAliasDepthLe bundle a k kMax v
        | none => true
      else true := by
  conv => lhs; unfold valAliasDepthLe; rw [hpty]
  dsimp only; split
  · split <;> rename_i harg <;> simp [harg]
  · rfl

theorem valAliasDepthLeRep_iff_all (bundle : PolyBundle) (elemApp : TyApp) (k kMax : Nat) :
    ∀ (vs : List LLBCVal),
      valAliasDepthLeRep bundle elemApp k kMax vs = true ↔
        ∀ v ∈ vs, valAliasDepthLe bundle elemApp k kMax v = true
  | [] => by simp [valAliasDepthLeRep]
  | v :: vs => by
    simp only [valAliasDepthLeRep, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp,
      valAliasDepthLeRep_iff_all bundle elemApp k kMax vs]

theorem valAliasDepthLeZip_cons (bundle : PolyBundle) (t : TyApp) (ts : List TyApp)
    (k kMax : Nat) (v : LLBCVal) (vs : List LLBCVal) :
    valAliasDepthLeZip bundle (t :: ts) k kMax (v :: vs) =
      (valAliasDepthLe bundle t k kMax v && valAliasDepthLeZip bundle ts k kMax vs) := by
  conv => lhs; unfold valAliasDepthLeZip

theorem valAliasDepthLeZip_iff_all (bundle : PolyBundle) :
    ∀ (ts : List TyApp) (vs : List LLBCVal) (k kMax : Nat),
      ts.length = vs.length →
      (valAliasDepthLeZip bundle ts k kMax vs = true ↔
        ∀ (i : Nat) (hi : i < ts.length) (hvi : i < vs.length),
          valAliasDepthLe bundle (ts[i]'hi) k kMax (vs[i]'hvi) = true)
  | [], [], _, _, _ => by
    unfold valAliasDepthLeZip
    simp
  | t :: ts, v :: vs, k, _, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [valAliasDepthLeZip_cons, Bool.and_eq_true, valAliasDepthLeZip_iff_all bundle ts vs k _ hlen]
    constructor
    · rintro ⟨ht, hts⟩ i hi hvi
      cases i with
      | zero => exact ht
      | succ i' => exact hts i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hvi)
    · intro h
      refine ⟨h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), fun i hi hvi => ?_⟩
      exact h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hvi)
  | [], _ :: _, _, _, hlen => by cases hlen
  | _ :: _, [], _, _, hlen => by cases hlen

private theorem synthTraitArgForDepth_stripMeta_local (bundle : PolyBundle)
    (tyApps : List TyApp) (cArgs cArgs' : List Int) (trArgs : List (TraitArg TyApp)) :
    ∀ (fuel : Nat) (trId : TraitRefId),
      TyApp.stripMeta.stripMetaTraitArg
          (synthTraitArgForDepth fuel bundle tyApps cArgs trArgs trId) =
        TyApp.stripMeta.stripMetaTraitArg
          (synthTraitArgForDepth fuel bundle (tyApps.map TyApp.stripMeta) cArgs'
            (trArgs.map TyApp.stripMeta.stripMetaTraitArg) trId)
  | fuel, trId => by
    unfold synthTraitArgForDepth
    cases getTraitRefDef? bundle trId with
    | error _ => rfl
    | ok trd =>
      cases trd with
      | Clause depth c _ =>
        by_cases hd : depth = 0
        · subst hd; simp only [List.getElem?_map]
          cases trArgs[c]? with
          | none => simp
          | some ta => cases ta <;> simp
        · simp [hd]
      | TraitImpl implId _ tArgs _ trRefs =>
        dsimp only
        cases findTraitImpl? bundle implId with
        | error _ => rfl
        | ok timpl =>
          simp only [TyApp.stripMetaTraitArg_concrete, List.map_map, Function.comp_def,
            TyApp.stripMeta_poly]
          congr 1
          refine List.map_congr_left fun ⟨aid, pty⟩ _ => ?_
          dsimp only; congr 1
          cases fuel with
          | zero => simp [List.map_map, Function.comp_def]
          | succ fuel' =>
            simp only [List.map_map, Function.comp_def, TyApp.stripMeta_idem,
              TyApp.stripMetaTraitArg_idem]
            congr 1
            exact List.map_congr_left fun subId _ =>
              synthTraitArgForDepth_stripMeta_local bundle tyApps cArgs cArgs' trArgs fuel' subId
      | _ => rfl

mutual
  theorem valAliasDepthLe_stripMeta (bundle : PolyBundle) (kMax : Nat) :
      ∀ (v : LLBCVal) (k : Nat) (t : TyApp),
        valAliasDepthLe bundle t k kMax v =
          valAliasDepthLe bundle t.stripMeta k kMax v
    | _, _, .base _ => by unfold valAliasDepthLe; rfl
    | _, _, .assoc _ _ => by unfold valAliasDepthLe; rfl
    | v, k, .poly id tyApps cArgs trArgs
    | v, k, .polyNoTrees id tyApps cArgs trArgs => by
      first
      | rw [TyApp.stripMeta_poly]
      | (rw [valAliasDepthLe_polyNoTrees, TyApp.stripMeta_polyNoTrees])
      cases hpty : getPolyTy? bundle id with
      | error _ => unfold valAliasDepthLe; rw [hpty]
      | ok pty =>
        cases pty with
        | Pattern baseId _ =>
          cases k with
          | zero =>
            conv => lhs; unfold valAliasDepthLe; rw [hpty]
            conv => rhs; unfold valAliasDepthLe; rw [hpty]
          | succ k' =>
            conv => lhs; unfold valAliasDepthLe; rw [hpty]
            conv => rhs; unfold valAliasDepthLe; rw [hpty]
            simpa [TyApp.stripMeta_poly] using
              valAliasDepthLe_stripMeta bundle kMax v k' (.poly baseId tyApps cArgs trArgs)
        | TypeVar depth vid =>
          rw [valAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty,
            valAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty]
          by_cases hd : (depth == 0) = true
          · simp only [hd, ↓reduceIte, List.getElem?_map]
            cases harg : tyApps[vid]? with
            | none => rfl
            | some a =>
              have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
              exact valAliasDepthLe_stripMeta bundle kMax v k a
          · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        | TraitType trId assocId extraTys extraConsts extraTrs =>
          cases k with
          | zero =>
            conv => lhs; unfold valAliasDepthLe; rw [hpty]
            conv => rhs; unfold valAliasDepthLe; rw [hpty]
          | succ k' =>
            conv => lhs; unfold valAliasDepthLe; rw [hpty]; dsimp only
            conv => rhs; unfold valAliasDepthLe; rw [hpty]; dsimp only
            cases getTraitRefDef? bundle trId with
            | error _ => rfl
            | ok trd =>
              cases trd with
              | Clause depth c _ =>
                by_cases hc : (depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty) = true
                · simp only [hc, ↓reduceIte, List.getElem?_map]
                  cases trArgs[c]? with
                  | none => rfl
                  | some ta =>
                    cases ta with
                    | clause _ => rfl
                    | concrete _ assocTys =>
                      simp only [Option.map_some, TyApp.stripMetaTraitArg_concrete]
                      have hfind : ∀ (xs : List (Nat × TyApp)),
                          (xs.map (fun (aid, a) => (aid, TyApp.stripMeta a))).find? (·.1 == assocId) =
                          (xs.find? (·.1 == assocId)).map (fun (aid, a) => (aid, TyApp.stripMeta a)) := by
                        intro xs; induction xs with
                        | nil => rfl
                        | cons p rest ih =>
                          rcases p with ⟨aid, a⟩; simp only [List.map_cons, List.find?_cons]
                          cases (aid == assocId); exact ih; rfl
                      rw [hfind assocTys]
                      cases assocTys.find? (·.1 == assocId) with
                      | none => rfl
                      | some p => exact valAliasDepthLe_stripMeta bundle kMax v k' p.2
                · simp only [hc, Bool.false_eq_true, ↓reduceIte]
              | TraitImpl implId _ tArgs _ trArgs' =>
                dsimp only
                cases findTraitImpl? bundle implId with
                | error _ => rfl
                | ok timpl =>
                  dsimp only
                  cases timpl.types.find? (·.1 == assocId) with
                  | none => rfl
                  | some p =>
                    dsimp only
                    have h1 := valAliasDepthLe_stripMeta bundle kMax v k'
                      (.poly p.2 ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                        [] ((trArgs' ++ extraTrs).map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
                    have h2 := valAliasDepthLe_stripMeta bundle kMax v k'
                      (.poly p.2 ((tArgs ++ extraTys).map fun tid =>
                          TyApp.poly tid (tyApps.map TyApp.stripMeta) [] (trArgs.map TyApp.stripMeta.stripMetaTraitArg))
                        [] ((trArgs' ++ extraTrs).map
                          (synthTraitArgForDepth 16 bundle (tyApps.map TyApp.stripMeta) []
                            (trArgs.map TyApp.stripMeta.stripMetaTraitArg))))
                    rw [h1, h2]
                    congr 1
                    simp only [TyApp.stripMeta_poly, List.map_map, Function.comp_def,
                      TyApp.stripMeta_idem, TyApp.stripMetaTraitArg_idem]
                    congr 1
                    exact List.map_congr_left fun trId _ =>
                      synthTraitArgForDepth_stripMeta_local bundle tyApps cArgs [] trArgs 16 trId
              | _ => rfl
        | Array elem _ =>
          conv => lhs; unfold valAliasDepthLe; rw [hpty]
          conv => rhs; unfold valAliasDepthLe; rw [hpty]
          cases v with
          | array vs =>
            simpa [TyApp.stripMeta_poly] using
              valAliasDepthLeRep_stripMeta bundle kMax k (.poly elem tyApps cArgs trArgs) vs
          | _ => rfl
        | Ref mutbl inner =>
          cases mutbl with
          | Immutable =>
            conv => lhs; unfold valAliasDepthLe; rw [hpty]
            conv => rhs; unfold valAliasDepthLe; rw [hpty]
          | Mutable =>
            conv => lhs; unfold valAliasDepthLe; rw [hpty]
            conv => rhs; unfold valAliasDepthLe; rw [hpty]
            cases v with
            | borrowMut _ v_in =>
              simpa [TyApp.stripMeta_poly] using
                valAliasDepthLe_stripMeta bundle kMax v_in kMax (.poly inner tyApps cArgs trArgs)
            | _ => rfl
        | Box inner _ =>
          conv => lhs; unfold valAliasDepthLe; rw [hpty]
          conv => rhs; unfold valAliasDepthLe; rw [hpty]
          cases v with
          | box _ inner_v =>
            simpa [TyApp.stripMeta_poly] using
              valAliasDepthLe_stripMeta bundle kMax inner_v kMax (.poly inner tyApps cArgs trArgs)
          | _ => rfl
        | Adt declId tArgs _ trArgs' =>
          conv => lhs; unfold valAliasDepthLe; rw [hpty]; dsimp only
          conv => rhs; unfold valAliasDepthLe; rw [hpty]; dsimp only
          cases findAdt? bundle declId with
          | error _ => rfl
          | ok adt =>
            dsimp only
            cases adt.kind with
            | Alias inner =>
              cases k with
              | zero => rfl
              | succ k' =>
                dsimp only
                have h1 := valAliasDepthLe_stripMeta bundle kMax v k'
                  (.poly inner (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                    [] (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
                have h2 := valAliasDepthLe_stripMeta bundle kMax v k'
                  (.poly inner (tArgs.map fun tid =>
                      TyApp.poly tid (tyApps.map TyApp.stripMeta) [] (trArgs.map TyApp.stripMeta.stripMetaTraitArg))
                    [] (trArgs'.map
                      (synthTraitArgForDepth 16 bundle (tyApps.map TyApp.stripMeta) []
                        (trArgs.map TyApp.stripMeta.stripMetaTraitArg))))
                rw [h1, h2]
                congr 1
                simp only [TyApp.stripMeta_poly, List.map_map, Function.comp_def,
                  TyApp.stripMeta_idem, TyApp.stripMetaTraitArg_idem]
                congr 1
                exact List.map_congr_left fun trId _ =>
                  synthTraitArgForDepth_stripMeta_local bundle tyApps cArgs [] trArgs 16 trId
            | Struct fields =>
              dsimp only
              by_cases hbox : adt.isBox
              · simp only [hbox, ↓reduceIte]
                cases tArgs[0]? with
                | none => rfl
                | some inner =>
                  cases v with
                  | box _ inner_v =>
                    dsimp only
                    simpa [TyApp.stripMeta_poly] using
                      valAliasDepthLe_stripMeta bundle kMax inner_v kMax (.poly inner tyApps cArgs trArgs)
                  | _ => rfl
              · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                simp only [hboxf, Bool.false_eq_true, ↓reduceIte]
                by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
                · simp only [hucp, ↓reduceIte]
                · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                  simp only [hucpf, Bool.false_eq_true, ↓reduceIte]
                  cases v with
                  | tuple vs =>
                    dsimp only
                    split
                    · refine valAliasDepthLeZip_stripMeta bundle kMax k _ _ vs (fun i h1 h2 => ?_)
                        (by simp only [List.length_map])
                      simp only [List.getElem_map, TyApp.stripMeta_poly, List.map_map,
                        Function.comp_def, TyApp.stripMeta_idem, TyApp.stripMetaTraitArg_idem]
                      congr 1
                      exact List.map_congr_left fun trId _ =>
                        synthTraitArgForDepth_stripMeta_local bundle tyApps cArgs [] trArgs 16 trId
                    · rfl
                  | _ => rfl
            | Enum variants =>
              dsimp only
              by_cases hbox : adt.isBox
              · simp only [hbox, ↓reduceIte]
                cases tArgs[0]? with
                | none => rfl
                | some inner =>
                  cases v with
                  | box _ inner_v =>
                    dsimp only
                    simpa [TyApp.stripMeta_poly] using
                      valAliasDepthLe_stripMeta bundle kMax inner_v kMax (.poly inner tyApps cArgs trArgs)
                  | _ => rfl
              · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                simp only [hboxf, Bool.false_eq_true, ↓reduceIte]
                by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
                · simp only [hucp, ↓reduceIte]
                · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                  simp only [hucpf, Bool.false_eq_true, ↓reduceIte]
                  cases v with
                  | variant d vs =>
                    dsimp only
                    cases variants.find? (fun (_, vd, _) => vd == d) with
                    | none => rfl
                    | some var =>
                      dsimp only
                      split
                      · refine valAliasDepthLeZip_stripMeta bundle kMax k _ _ vs (fun i h1 h2 => ?_)
                          (by simp only [List.length_map])
                        simp only [List.getElem_map, TyApp.stripMeta_poly, List.map_map,
                          Function.comp_def, TyApp.stripMeta_idem, TyApp.stripMetaTraitArg_idem]
                        congr 1
                        exact List.map_congr_left fun trId _ =>
                          synthTraitArgForDepth_stripMeta_local bundle tyApps cArgs [] trArgs 16 trId
                      · rfl
                  | _ => rfl
            | Union _ | Opaque =>
              dsimp only
              by_cases hbox : adt.isBox
              · simp only [hbox, ↓reduceIte]
                cases tArgs[0]? with
                | none => rfl
                | some inner =>
                  cases v with
                  | box _ inner_v =>
                    dsimp only
                    simpa [TyApp.stripMeta_poly] using
                      valAliasDepthLe_stripMeta bundle kMax inner_v kMax (.poly inner tyApps cArgs trArgs)
                  | _ => rfl
              · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                simp only [hboxf, Bool.false_eq_true, ↓reduceIte]
        | Int _ _ | Bool | Char | RawByte | Str | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _
        | Never | PtrMetadata _ | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
          conv => lhs; unfold valAliasDepthLe; rw [hpty]
          conv => rhs; unfold valAliasDepthLe; rw [hpty]
  termination_by v k t => (sizeOf v, k, sizeOf t, 0)
  decreasing_by
    all_goals
      try simp only [LLBCVal.array.sizeOf_spec, LLBCVal.borrowMut.sizeOf_spec,
        LLBCVal.box.sizeOf_spec, LLBCVal.tuple.sizeOf_spec, LLBCVal.variant.sizeOf_spec]
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _;
          (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.polyNoTrees.sizeOf_spec]); omega)

  theorem valAliasDepthLeRep_stripMeta (bundle : PolyBundle) (kMax : Nat) :
      ∀ (k : Nat) (elemApp : TyApp) (vs : List LLBCVal),
        valAliasDepthLeRep bundle elemApp k kMax vs =
          valAliasDepthLeRep bundle elemApp.stripMeta k kMax vs
    | _, _, [] => by unfold valAliasDepthLeRep; rfl
    | k, elemApp, v :: vs => by
      unfold valAliasDepthLeRep
      rw [valAliasDepthLe_stripMeta bundle kMax v k elemApp,
        valAliasDepthLeRep_stripMeta bundle kMax k elemApp vs]
  termination_by k _ vs => (sizeOf vs, k, 0, 1)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  theorem valAliasDepthLeZip_stripMeta (bundle : PolyBundle) (kMax : Nat) :
      ∀ (k : Nat) (ts₁ ts₂ : List TyApp) (vs : List LLBCVal),
        (∀ (i : Nat) (h1 : i < ts₁.length) (h2 : i < ts₂.length),
          (ts₁[i]'h1).stripMeta = (ts₂[i]'h2).stripMeta) →
        ts₁.length = ts₂.length →
        valAliasDepthLeZip bundle ts₁ k kMax vs =
          valAliasDepthLeZip bundle ts₂ k kMax vs
    | _, [], [], [], _, _ => by unfold valAliasDepthLeZip; rfl
    | _, [], [], _ :: _, _, _ => by unfold valAliasDepthLeZip; rfl
    | _, _ :: _, _ :: _, [], _, _ => by unfold valAliasDepthLeZip; rfl
    | k, t₁ :: ts₁, t₂ :: ts₂, v :: vs, hstrip, hlen => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      unfold valAliasDepthLeZip
      have hhd : t₁.stripMeta = t₂.stripMeta := hstrip 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have h1 := valAliasDepthLe_stripMeta bundle kMax v k t₁
      have h2 := valAliasDepthLe_stripMeta bundle kMax v k t₂
      rw [h1, hhd, ← h2]
      have htl := valAliasDepthLeZip_stripMeta bundle kMax k ts₁ ts₂ vs
        (fun i h1' h2' => hstrip (i + 1) (Nat.succ_lt_succ h1') (Nat.succ_lt_succ h2')) hlen
      rw [htl]
    | _, [], _ :: _, _, _, hlen => by simp at hlen
    | _, _ :: _, [], _, _, hlen => by simp at hlen
  termination_by k _ _ vs => (sizeOf vs, k, 0, 1)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega
end

theorem valAliasDepthLe_congr_shape (bundle : PolyBundle) (k kMax : Nat) (v : LLBCVal)
    {t₁ t₂ : TyApp} (h : t₁.stripMeta = t₂.stripMeta) :
    valAliasDepthLe bundle t₁ k kMax v = valAliasDepthLe bundle t₂ k kMax v := by
  rw [valAliasDepthLe_stripMeta, h, ← valAliasDepthLe_stripMeta]

theorem valAliasDepthLe_adt_member_eq {T : Type} [Target T]
    (bundle : PolyBundle) (env : MonoEnv) (adt : PolyAdtDecl) (fid : PolyTyId)
    (tArgs : List PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (cArgs' : List PolyConst) (trArgs' : List TraitRefId)
    (mConsts' : List Int) (rTraits' : List ResolvedTraitRef)
    (k kMax : Nat) (v : LLBCVal) (nst₁ nst₂ : Bool)
    (hct : resolveConstsAndTraits T bundle env cArgs' trArgs' 63 = .ok (mConsts', rTraits')) :
    valAliasDepthLe bundle
      (TyApp.polyWith nst₁ fid (mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs nst₂)
        mConsts' (buildTraitArgs bundle tyApps cArgs trArgs trArgs' rTraits'))
      k kMax v =
    valAliasDepthLe bundle
      (.poly fid (tArgs.map fun tid => .poly tid tyApps cArgs trArgs) []
        (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
      k kMax v := by
  obtain ⟨hlen, hinv⟩ := resolveConstsAndTraits_traitRefs_inv hct
  have htr := buildTraitArgs_stripMeta_eq_synth (T := T) bundle env tyApps cArgs trArgs
    trArgs' rTraits' 63 hlen hinv
  have hsub := TyApp.stripMeta_mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs nst₂
  apply valAliasDepthLe_congr_shape
  simp only [TyApp.stripMeta_polyWith, TyApp.stripMeta_poly, List.map_map] at htr hsub ⊢
  rw [hsub, htr]

mutual
  /-- Monotonicity of `valAliasDepthLe` in `(k, kMax)`. -/
  theorem valAliasDepthLe_mono (bundle : PolyBundle) :
      ∀ (v : LLBCVal) (k₁ k₂ kMax₁ kMax₂ : Nat) (t : TyApp),
        k₁ ≤ k₂ → kMax₁ ≤ kMax₂ →
        valAliasDepthLe bundle t k₁ kMax₁ v = true →
        valAliasDepthLe bundle t k₂ kMax₂ v = true
    | _, _, _, _, _, .base _, _, _, _ => by simp
    | _, _, _, _, _, .assoc _ _, _, _, _ => by simp
    | v, k₁, k₂, kMax₁, kMax₂, .poly id tyApps cArgs trArgs, hleK, hleM, h
    | v, k₁, k₂, kMax₁, kMax₂, .polyNoTrees id tyApps cArgs trArgs, hleK, hleM, h => by
      try rw [valAliasDepthLe_polyNoTrees] at h ⊢
      cases hpty : getPolyTy? bundle id with
      | error _ => unfold valAliasDepthLe; rw [hpty]
      | ok pty =>
        cases pty with
        | Pattern baseId _ =>
          cases k₁ with
          | zero => unfold valAliasDepthLe at h; rw [hpty] at h; cases h
          | succ k₁' =>
            cases k₂ with
            | zero => omega
            | succ k₂' =>
              unfold valAliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
              exact valAliasDepthLe_mono bundle v k₁' k₂' kMax₁ kMax₂ _ (by omega) hleM h
        | TypeVar depth vid =>
          rw [valAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty] at h ⊢
          by_cases hd : (depth == 0) = true
          · simp only [hd, ↓reduceIte] at h ⊢
            cases harg : tyApps[vid]? with
            | none => rfl
            | some a =>
              rw [harg] at h
              have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
              exact valAliasDepthLe_mono bundle v k₁ k₂ kMax₁ kMax₂ a hleK hleM h
          · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        | TraitType trId assocId extraTys extraConsts extraTrs =>
          cases k₁ with
          | zero => unfold valAliasDepthLe at h; rw [hpty] at h; cases h
          | succ k₁' =>
            cases k₂ with
            | zero => omega
            | succ k₂' =>
              unfold valAliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
              cases hdef : getTraitRefDef? bundle trId with
              | error _ => rfl
              | ok trd =>
                rw [hdef] at h
                cases trd with
                | Clause depth c _ =>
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
                          rw [hf] at h; dsimp only at h ⊢
                          exact valAliasDepthLe_mono bundle v k₁' k₂' kMax₁ kMax₂ p.2 (by omega) hleM h
                  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
                | TraitImpl implId _ tArgs _ trArgs' =>
                  dsimp only at h ⊢
                  cases hfi : findTraitImpl? bundle implId with
                  | error _ => rfl
                  | ok timpl =>
                    rw [hfi] at h; dsimp only at h ⊢
                    cases hf : timpl.types.find? (·.1 == assocId) with
                    | none => rfl
                    | some _ =>
                      rw [hf] at h; dsimp only at h ⊢
                      exact valAliasDepthLe_mono bundle v k₁' k₂' kMax₁ kMax₂ _ (by omega) hleM h
                | _ => rfl
        | Array elem _ =>
          unfold valAliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
          cases hv : v with
          | array vs =>
            rw [hv] at h; dsimp only at h
            exact valAliasDepthLeRep_mono bundle vs k₁ k₂ kMax₁ kMax₂ _ hleK hleM h
          | _ => rfl
        | Ref mutbl inner =>
          cases mutbl with
          | Immutable => unfold valAliasDepthLe; rw [hpty]
          | Mutable =>
            unfold valAliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
            cases hv : v with
            | borrowMut _ v_in =>
              rw [hv] at h; dsimp only at h ⊢
              exact valAliasDepthLe_mono bundle v_in kMax₁ kMax₂ kMax₁ kMax₂ _ hleM hleM h
            | _ => rfl
        | Box inner _ =>
          unfold valAliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
          cases hv : v with
          | box _ inner_v =>
            rw [hv] at h; dsimp only at h ⊢
            exact valAliasDepthLe_mono bundle inner_v kMax₁ kMax₂ kMax₁ kMax₂ _ hleM hleM h
          | _ => rfl
        | Adt declId tArgs _ trArgs' =>
          unfold valAliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
          cases hadt : findAdt? bundle declId with
          | error _ => rfl
          | ok adt =>
            rw [hadt] at h; dsimp only at h ⊢
            cases hk2 : adt.kind with
            | Alias inner =>
              rw [hk2] at h
              cases k₁ with
              | zero => cases h
              | succ k₁' =>
                cases k₂ with
                | zero => omega
                | succ k₂' =>
                  dsimp only at h ⊢
                  exact valAliasDepthLe_mono bundle v k₁' k₂' kMax₁ kMax₂ _ (by omega) hleM h
            | Struct fields =>
              rw [hk2] at h; dsimp only at h ⊢
              by_cases hbox : adt.isBox
              · simp only [hbox, ↓reduceIte] at h ⊢
                cases ht0 : tArgs[0]? with
                | none => rfl
                | some inner =>
                  rw [ht0] at h
                  cases hv : v with
                  | box _ inner_v =>
                    rw [hv] at h; dsimp only at h ⊢
                    exact valAliasDepthLe_mono bundle inner_v kMax₁ kMax₂ kMax₁ kMax₂ _ hleM hleM h
                  | _ => rfl
              · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                simp only [hboxf, Bool.false_eq_true, ↓reduceIte] at h ⊢
                by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
                · simp only [hucp, ↓reduceIte]
                · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                  simp only [hucpf, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases hv : v with
                  | tuple vs =>
                    rw [hv] at h; dsimp only at h ⊢
                    by_cases hlen : (vs.length == fields.length) = true
                    · simp only [hlen, ↓reduceIte] at h ⊢
                      exact valAliasDepthLeZip_mono bundle vs k₁ k₂ kMax₁ kMax₂ _ hleK hleM h
                    · have hlenf : (vs.length == fields.length) = false := Bool.eq_false_iff.mpr hlen
                      simp only [hlenf, Bool.false_eq_true, ↓reduceIte]
                  | _ => rfl
            | Enum variants =>
              rw [hk2] at h; dsimp only at h ⊢
              by_cases hbox : adt.isBox
              · simp only [hbox, ↓reduceIte] at h ⊢
                cases ht0 : tArgs[0]? with
                | none => rfl
                | some inner =>
                  rw [ht0] at h
                  cases hv : v with
                  | box _ inner_v =>
                    rw [hv] at h; dsimp only at h ⊢
                    exact valAliasDepthLe_mono bundle inner_v kMax₁ kMax₂ kMax₁ kMax₂ _ hleM hleM h
                  | _ => rfl
              · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                simp only [hboxf, Bool.false_eq_true, ↓reduceIte] at h ⊢
                by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
                · simp only [hucp, ↓reduceIte]
                · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                  simp only [hucpf, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases hv : v with
                  | variant d vs =>
                    rw [hv] at h; dsimp only at h ⊢
                    cases hfind : variants.find? (fun (_, vd, _) => vd == d) with
                    | none => rfl
                    | some var =>
                      rw [hfind] at h; dsimp only at h ⊢
                      by_cases hlen : (vs.length == var.2.2.length) = true
                      · simp only [hlen, ↓reduceIte] at h ⊢
                        exact valAliasDepthLeZip_mono bundle vs k₁ k₂ kMax₁ kMax₂ _ hleK hleM h
                      · have hlenf : (vs.length == var.2.2.length) = false := Bool.eq_false_iff.mpr hlen
                        simp only [hlenf, Bool.false_eq_true, ↓reduceIte]
                  | _ => rfl
            | Union _ | Opaque =>
              rw [hk2] at h; dsimp only at h ⊢
              by_cases hbox : adt.isBox
              · simp only [hbox, ↓reduceIte] at h ⊢
                cases ht0 : tArgs[0]? with
                | none => rfl
                | some inner =>
                  rw [ht0] at h
                  cases hv : v with
                  | box _ inner_v =>
                    rw [hv] at h; dsimp only at h ⊢
                    exact valAliasDepthLe_mono bundle inner_v kMax₁ kMax₂ kMax₁ kMax₂ _ hleM hleM h
                  | _ => rfl
              · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                simp only [hboxf, Bool.false_eq_true, ↓reduceIte]
                split <;> rfl
        | Int _ _ | Bool | Char | RawByte | Str | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _
        | Never | PtrMetadata _ | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
          unfold valAliasDepthLe; rw [hpty]
  termination_by v k₁ _ _ _ t => (sizeOf v, k₁, sizeOf t, 0)
  decreasing_by
    all_goals
      (try rw [hv])
      try simp only [LLBCVal.array.sizeOf_spec, LLBCVal.borrowMut.sizeOf_spec,
        LLBCVal.box.sizeOf_spec, LLBCVal.tuple.sizeOf_spec, LLBCVal.variant.sizeOf_spec]
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _;
          (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.polyNoTrees.sizeOf_spec]); omega)

  theorem valAliasDepthLeRep_mono (bundle : PolyBundle) :
      ∀ (vs : List LLBCVal) (k₁ k₂ kMax₁ kMax₂ : Nat) (elemApp : TyApp),
        k₁ ≤ k₂ → kMax₁ ≤ kMax₂ →
        valAliasDepthLeRep bundle elemApp k₁ kMax₁ vs = true →
        valAliasDepthLeRep bundle elemApp k₂ kMax₂ vs = true
    | [], _, _, _, _, _, _, _, _ => by unfold valAliasDepthLeRep; rfl
    | v :: vs, k₁, k₂, kMax₁, kMax₂, elemApp, hleK, hleM, h => by
      simp only [valAliasDepthLeRep, Bool.and_eq_true] at h ⊢
      exact ⟨valAliasDepthLe_mono bundle v k₁ k₂ kMax₁ kMax₂ elemApp hleK hleM h.1,
        valAliasDepthLeRep_mono bundle vs k₁ k₂ kMax₁ kMax₂ elemApp hleK hleM h.2⟩
  termination_by vs k₁ _ _ _ _ => (sizeOf vs, k₁, 0, 1)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  theorem valAliasDepthLeZip_mono (bundle : PolyBundle) :
      ∀ (vs : List LLBCVal) (k₁ k₂ kMax₁ kMax₂ : Nat) (ts : List TyApp),
        k₁ ≤ k₂ → kMax₁ ≤ kMax₂ →
        valAliasDepthLeZip bundle ts k₁ kMax₁ vs = true →
        valAliasDepthLeZip bundle ts k₂ kMax₂ vs = true
    | [], _, _, _, _, [], _, _, _ => by unfold valAliasDepthLeZip; rfl
    | [], _, _, _, _, _ :: _, _, _, _ => by unfold valAliasDepthLeZip; rfl
    | _ :: _, _, _, _, _, [], _, _, _ => by unfold valAliasDepthLeZip; rfl
    | v :: vs, k₁, k₂, kMax₁, kMax₂, t :: ts, hleK, hleM, h => by
      simp only [valAliasDepthLeZip, Bool.and_eq_true] at h ⊢
      exact ⟨valAliasDepthLe_mono bundle v k₁ k₂ kMax₁ kMax₂ t hleK hleM h.1,
        valAliasDepthLeZip_mono bundle vs k₁ k₂ kMax₁ kMax₂ ts hleK hleM h.2⟩
  termination_by vs k₁ _ _ _ _ => (sizeOf vs, k₁, 0, 1)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega
end

private theorem evalAliasDepthLe_mono_k_local (bundle : PolyBundle) :
    ∀ (k₁ k₂ sf : Nat) (t : TyApp),
      k₁ ≤ k₂ →
      TyApp.evalAliasDepthLe bundle t k₁ (fun _ => none) sf = true →
      TyApp.evalAliasDepthLe bundle t k₂ (fun _ => none) sf = true
  | _, _, _, .base _, _, _ => by simp
  | _, _, _, .assoc _ _, _, _ => by simp
  | k₁, k₂, sf, .poly id tyApps cArgs trArgs, hle, h
  | k₁, k₂, sf, .polyNoTrees id tyApps cArgs trArgs, hle, h => by
    try rw [TyApp.evalAliasDepthLe_polyNoTrees] at h ⊢
    cases hpty : getPolyTy? bundle id with
    | error _ => unfold TyApp.evalAliasDepthLe; rw [hpty]
    | ok pty =>
      cases pty with
      | Pattern baseId _ =>
        cases k₁ with
        | zero => unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; cases h
        | succ k₁' =>
          cases k₂ with
          | zero => omega
          | succ k₂' =>
            unfold TyApp.evalAliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
            exact evalAliasDepthLe_mono_k_local bundle k₁' k₂' sf _ (by omega) h
      | TypeVar depth vid =>
        rw [TyApp.evalAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty] at h ⊢
        by_cases hd : (depth == 0) = true
        · simp only [hd, ↓reduceIte] at h ⊢
          cases harg : tyApps[vid]? with
          | none => rfl
          | some a =>
            rw [harg] at h
            have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
            exact evalAliasDepthLe_mono_k_local bundle k₁ k₂ sf a hle h
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        cases k₁ with
        | zero => unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; cases h
        | succ k₁' =>
          cases k₂ with
          | zero => omega
          | succ k₂' =>
            unfold TyApp.evalAliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
            cases hdef : getTraitRefDef? bundle trId with
            | error _ => rfl
            | ok trd =>
              rw [hdef] at h
              cases trd with
              | Clause depth c _ =>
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
                        rw [hf] at h; dsimp only at h ⊢
                        exact evalAliasDepthLe_mono_k_local bundle k₁' k₂' sf p.2 (by omega) h
                · simp only [hc, Bool.false_eq_true, ↓reduceIte]
              | TraitImpl implId _ tArgs _ trArgs' =>
                dsimp only at h ⊢
                cases hfi : findTraitImpl? bundle implId with
                | error _ => rfl
                | ok timpl =>
                  rw [hfi] at h; dsimp only at h ⊢
                  cases hf : timpl.types.find? (·.1 == assocId) with
                  | none => rfl
                  | some _ =>
                    rw [hf] at h; dsimp only at h ⊢
                    exact evalAliasDepthLe_mono_k_local bundle k₁' k₂' sf _ (by omega) h
              | _ => rfl
      | Array elem _ =>
        cases sf with
        | zero => unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; cases h
        | succ sf' =>
          unfold TyApp.evalAliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
          exact evalAliasDepthLe_mono_k_local bundle k₁ k₂ sf' _ hle h
      | Ref mutbl elem =>
        cases mutbl with
        | Immutable => unfold TyApp.evalAliasDepthLe; rw [hpty]
        | Mutable =>
          cases sf with
          | zero => unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; cases h
          | succ sf' =>
            unfold TyApp.evalAliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
            exact evalAliasDepthLe_mono_k_local bundle k₁ k₂ sf' _ hle h
      | Box elem _ =>
        cases sf with
        | zero => unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; cases h
        | succ sf' =>
          unfold TyApp.evalAliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
          exact evalAliasDepthLe_mono_k_local bundle k₁ k₂ sf' _ hle h
      | Adt declId tArgs _ trArgs' =>
        unfold TyApp.evalAliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
        cases hadt : findAdt? bundle declId with
        | error _ => rfl
        | ok adt =>
          rw [hadt] at h; dsimp only at h ⊢
          cases hk2 : adt.kind with
          | Alias inner =>
            rw [hk2] at h
            cases k₁ with
            | zero => cases h
            | succ k₁' =>
              cases k₂ with
              | zero => omega
              | succ k₂' =>
                dsimp only at h ⊢
                exact evalAliasDepthLe_mono_k_local bundle k₁' k₂' sf _ (by omega) h
          | Struct fields =>
            rw [hk2] at h; dsimp only at h ⊢
            by_cases hbox : adt.isBox
            · simp only [hbox, ↓reduceIte] at h ⊢
              cases ht0 : tArgs[0]? with
              | none => rfl
              | some inner =>
                rw [ht0] at h; dsimp only at h ⊢
                cases sf with
                | zero => cases h
                | succ sf' =>
                  dsimp only at h ⊢
                  exact evalAliasDepthLe_mono_k_local bundle k₁ k₂ sf' _ hle h
            · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
              simp only [hboxf, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
              · simp only [hucp, ↓reduceIte]
              · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                simp only [hucpf, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases sf with
                | zero => cases h
                | succ sf' =>
                  dsimp only at h ⊢
                  rw [List.all_eq_true] at h ⊢
                  intro fid hfid
                  exact evalAliasDepthLe_mono_k_local bundle k₁ k₂ sf' _ hle (h fid hfid)
          | Enum variants =>
            rw [hk2] at h; dsimp only at h ⊢
            by_cases hbox : adt.isBox
            · simp only [hbox, ↓reduceIte] at h ⊢
              cases ht0 : tArgs[0]? with
              | none => rfl
              | some inner =>
                rw [ht0] at h; dsimp only at h ⊢
                cases sf with
                | zero => cases h
                | succ sf' =>
                  dsimp only at h ⊢
                  exact evalAliasDepthLe_mono_k_local bundle k₁ k₂ sf' _ hle h
            · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
              simp only [hboxf, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
              · simp only [hucp, ↓reduceIte]
              · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                simp only [hucpf, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases sf with
                | zero => cases h
                | succ sf' =>
                  dsimp only at h ⊢
                  rw [List.all_eq_true] at h ⊢
                  intro var hvar
                  rw [List.all_eq_true]
                  intro fid hfid
                  exact evalAliasDepthLe_mono_k_local bundle k₁ k₂ sf' _ hle
                    (List.all_eq_true.mp (h var hvar) fid hfid)
          | Union _ | Opaque =>
            rw [hk2] at h; dsimp only at h ⊢
            by_cases hbox : adt.isBox
            · simp only [hbox, ↓reduceIte] at h ⊢
              cases ht0 : tArgs[0]? with
              | none => rfl
              | some inner =>
                rw [ht0] at h; dsimp only at h ⊢
                cases sf with
                | zero => cases h
                | succ sf' =>
                  dsimp only at h ⊢
                  exact evalAliasDepthLe_mono_k_local bundle k₁ k₂ sf' _ hle h
            · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
              simp only [hboxf, Bool.false_eq_true, ↓reduceIte]
              split <;> rfl
      | Int _ _ | Bool | Char | RawByte | Str | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _
      | Never | PtrMetadata _ | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
        unfold TyApp.evalAliasDepthLe; rw [hpty]
termination_by k₁ _ sf t _ _ => (k₁, sf, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; change _ < _;
        (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.polyNoTrees.sizeOf_spec]); omega)

/-- Static `TyApp.evalAliasDepthLe` implies `valAliasDepthLe` uniformly for all `v : LLBCVal`. -/
theorem valAliasDepthLe_of_evalAliasDepthLe (bundle : PolyBundle) :
    ∀ (k sf : Nat) (t : TyApp) (kMax : Nat) (v : LLBCVal),
      k ≤ kMax →
      TyApp.evalAliasDepthLe bundle t k (fun _ => none) sf = true →
      valAliasDepthLe bundle t k kMax v = true
  | _, _, .base _, _, _, _, _ => by simp
  | _, _, .assoc _ _, _, _, _, _ => by simp
  | k, sf, .poly id tyApps cArgs trArgs, kMax, v, hle, h
  | k, sf, .polyNoTrees id tyApps cArgs trArgs, kMax, v, hle, h => by
    try rw [TyApp.evalAliasDepthLe_polyNoTrees] at h
    try rw [valAliasDepthLe_polyNoTrees]
    cases hpty : getPolyTy? bundle id with
    | error _ => unfold valAliasDepthLe; rw [hpty]
    | ok pty =>
      cases pty with
      | Pattern baseId _ =>
        cases k with
        | zero => unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; cases h
        | succ k' =>
          unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; dsimp only at h
          unfold valAliasDepthLe; rw [hpty]; dsimp only
          exact valAliasDepthLe_of_evalAliasDepthLe bundle k' sf _ kMax v (by omega) h
      | TypeVar depth vid =>
        rw [TyApp.evalAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty] at h
        rw [valAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty]
        by_cases hd : (depth == 0) = true
        · simp only [hd, ↓reduceIte] at h ⊢
          cases harg : tyApps[vid]? with
          | none => rfl
          | some a =>
            rw [harg] at h
            have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
            exact valAliasDepthLe_of_evalAliasDepthLe bundle k sf a kMax v hle h
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        cases k with
        | zero => unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; cases h
        | succ k' =>
          unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; dsimp only at h
          unfold valAliasDepthLe; rw [hpty]; dsimp only
          cases hdef : getTraitRefDef? bundle trId with
          | error _ => rfl
          | ok trd =>
            rw [hdef] at h
            cases trd with
            | Clause depth c _ =>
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
                      exact valAliasDepthLe_of_evalAliasDepthLe bundle k' sf p.2 kMax v (by omega) h
              · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            | TraitImpl implId _ tArgs _ trArgs' =>
              dsimp only at h ⊢
              cases hfi : findTraitImpl? bundle implId with
              | error _ => rfl
              | ok timpl =>
                rw [hfi] at h; dsimp only at h ⊢
                cases hf : timpl.types.find? (·.1 == assocId) with
                | none => rfl
                | some _ =>
                  rw [hf] at h
                  exact valAliasDepthLe_of_evalAliasDepthLe bundle k' sf _ kMax v (by omega) h
            | _ => rfl
      | Array elem _ =>
        cases sf with
        | zero => unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; cases h
        | succ sf' =>
          unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; dsimp only at h
          unfold valAliasDepthLe; rw [hpty]; dsimp only
          cases v with
          | array vs =>
            rw [valAliasDepthLeRep_iff_all]
            intro v_i _
            exact valAliasDepthLe_of_evalAliasDepthLe bundle k sf' _ kMax v_i hle h
          | _ => rfl
      | Ref mutbl inner =>
        cases mutbl with
        | Immutable => unfold valAliasDepthLe; rw [hpty]
        | Mutable =>
          cases sf with
          | zero => unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; cases h
          | succ sf' =>
            unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; dsimp only at h
            unfold valAliasDepthLe; rw [hpty]; dsimp only
            cases v with
            | borrowMut _ v_in =>
              have hmono := evalAliasDepthLe_mono_k_local bundle k kMax sf'
                (.poly inner tyApps cArgs trArgs) hle h
              exact valAliasDepthLe_of_evalAliasDepthLe bundle kMax sf' _ kMax v_in (Nat.le_refl _) hmono
            | _ => rfl
      | Box inner _ =>
        cases sf with
        | zero => unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; cases h
        | succ sf' =>
          unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; dsimp only at h
          unfold valAliasDepthLe; rw [hpty]; dsimp only
          cases v with
          | box _ inner_v =>
            have hmono := evalAliasDepthLe_mono_k_local bundle k kMax sf'
              (.poly inner tyApps cArgs trArgs) hle h
            exact valAliasDepthLe_of_evalAliasDepthLe bundle kMax sf' _ kMax inner_v (Nat.le_refl _) hmono
          | _ => rfl
      | Adt declId tArgs _ trArgs' =>
        unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; dsimp only at h
        unfold valAliasDepthLe; rw [hpty]; dsimp only
        cases hadt : findAdt? bundle declId with
        | error _ => rfl
        | ok adt =>
          rw [hadt] at h; dsimp only at h ⊢
          cases hk2 : adt.kind with
          | Alias inner =>
            rw [hk2] at h
            cases k with
            | zero => cases h
            | succ k' =>
              dsimp only at h ⊢
              exact valAliasDepthLe_of_evalAliasDepthLe bundle k' sf _ kMax v (by omega) h
          | Struct fields =>
            rw [hk2] at h; dsimp only at h ⊢
            by_cases hbox : adt.isBox
            · simp only [hbox, ↓reduceIte] at h ⊢
              cases ht0 : tArgs[0]? with
              | none => rfl
              | some inner =>
                rw [ht0] at h; dsimp only at h ⊢
                cases sf with
                | zero => cases h
                | succ sf' =>
                  dsimp only at h
                  cases v with
                  | box _ inner_v =>
                    have hmono := evalAliasDepthLe_mono_k_local bundle k kMax sf'
                      (.poly inner tyApps cArgs trArgs) hle h
                    exact valAliasDepthLe_of_evalAliasDepthLe bundle kMax sf' _ kMax inner_v (Nat.le_refl _) hmono
                  | _ => rfl
            · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
              simp only [hboxf, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
              · simp only [hucp, ↓reduceIte]
              · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                simp only [hucpf, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases sf with
                | zero => cases h
                | succ sf' =>
                  dsimp only at h
                  rw [List.all_eq_true] at h
                  cases v with
                  | tuple vs =>
                    dsimp only
                    split
                    · rename_i hlen
                      have hlen' : (fields.map fun fid => TyApp.poly fid
                          (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs) []
                          (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs))).length = vs.length := by
                        simp [beq_iff_eq.mp hlen]
                      rw [valAliasDepthLeZip_iff_all bundle _ vs k kMax hlen']
                      intro i hi hvi
                      simp only [List.getElem_map]
                      exact valAliasDepthLe_of_evalAliasDepthLe bundle k sf' _ kMax (vs[i]'hvi) hle
                        (h (fields[i]'(by simpa using hi)) (List.getElem_mem _))
                    · rfl
                  | _ => rfl
          | Enum variants =>
            rw [hk2] at h; dsimp only at h ⊢
            by_cases hbox : adt.isBox
            · simp only [hbox, ↓reduceIte] at h ⊢
              cases ht0 : tArgs[0]? with
              | none => rfl
              | some inner =>
                rw [ht0] at h; dsimp only at h ⊢
                cases sf with
                | zero => cases h
                | succ sf' =>
                  dsimp only at h
                  cases v with
                  | box _ inner_v =>
                    have hmono := evalAliasDepthLe_mono_k_local bundle k kMax sf'
                      (.poly inner tyApps cArgs trArgs) hle h
                    exact valAliasDepthLe_of_evalAliasDepthLe bundle kMax sf' _ kMax inner_v (Nat.le_refl _) hmono
                  | _ => rfl
            · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
              simp only [hboxf, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
              · simp only [hucp, ↓reduceIte]
              · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                simp only [hucpf, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases sf with
                | zero => cases h
                | succ sf' =>
                  dsimp only at h
                  rw [List.all_eq_true] at h
                  cases v with
                  | variant d vs =>
                    dsimp only
                    cases hfind : variants.find? (fun (_, vd, _) => vd == d) with
                    | none => rfl
                    | some var =>
                      rcases var with ⟨vn, vd, vFields⟩
                      have hvar := List.all_eq_true.mp (h (vn, vd, vFields) (List.mem_of_find?_eq_some hfind))
                      dsimp only at hvar ⊢
                      split
                      · rename_i hlen
                        have hlen' : (vFields.map fun fid => TyApp.poly fid
                            (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs) []
                            (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs))).length = vs.length := by
                          simp [beq_iff_eq.mp hlen]
                        rw [valAliasDepthLeZip_iff_all bundle _ vs k kMax hlen']
                        intro i hi hvi
                        simp only [List.getElem_map]
                        exact valAliasDepthLe_of_evalAliasDepthLe bundle k sf' _ kMax (vs[i]'hvi) hle
                          (hvar (vFields[i]'(by simpa using hi)) (List.getElem_mem _))
                      · rfl
                  | _ => rfl
          | Union _ | Opaque =>
            rw [hk2] at h; dsimp only at h ⊢
            by_cases hbox : adt.isBox
            · simp only [hbox, ↓reduceIte] at h ⊢
              cases ht0 : tArgs[0]? with
              | none => rfl
              | some inner =>
                rw [ht0] at h; dsimp only at h ⊢
                cases sf with
                | zero => cases h
                | succ sf' =>
                  dsimp only at h
                  cases v with
                  | box _ inner_v =>
                    have hmono := evalAliasDepthLe_mono_k_local bundle k kMax sf'
                      (.poly inner tyApps cArgs trArgs) hle h
                    exact valAliasDepthLe_of_evalAliasDepthLe bundle kMax sf' _ kMax inner_v (Nat.le_refl _) hmono
                  | _ => rfl
            · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
              simp only [hboxf, Bool.false_eq_true, ↓reduceIte]
              split <;> rfl
      | Int _ _ | Bool | Char | RawByte | Str | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _
      | Never | PtrMetadata _ | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
        unfold valAliasDepthLe; rw [hpty]
termination_by k sf t _ _ => (sf, k, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; change _ < _;
        (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.polyNoTrees.sizeOf_spec]); omega)

/-- Minimal `PolyBundle` for `enum List<T> { Nil, Cons(T, Box<List<T>>) }` (`P1-5` regression). -/
def boxRecListBundle : PolyBundle :=
  { crateName := "box_rec_list_test"
    targetTriple := "x86_64-unknown-linux-gnu"
    targetPtrBytes := 8
    polyTypes := #[
      .TypeVar 0 0,
      .Adt 0 [0] [] [],
      .Box 1 none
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
        kind := .Enum [("Nil", 0, []), ("Cons", 1, [0, 2])] }
    ]
    traits := #[]
    traitImpls := #[]
    globals := #[]
    functions := #[]
    startFn := none }

private theorem valAliasDepthLe_boxRecursiveList_gen :
    ∀ (n : Nat) (v : LLBCVal) (tArg : TyApp),
      sizeOf v ≤ n →
      (∀ u, valAliasDepthLe boxRecListBundle tArg 0 0 u = true) →
      valAliasDepthLe boxRecListBundle (.poly 1 [tArg] [] []) 0 0 v = true := by
  intro n
  induction n with
  | zero =>
    intro v _ hsz _
    have h0 : 0 < sizeOf v := by cases v <;> simp <;> omega
    omega
  | succ n ih =>
    intro v tArg hsz htArg
    unfold valAliasDepthLe
    have hpty1 : getPolyTy? boxRecListBundle 1 = .ok (.Adt 0 [0] [] []) := rfl
    have hadt0 : findAdt? boxRecListBundle 0 =
        .ok { id := 0, name := "List", numTypeVars := 1, numConstVars := 0, numTraitClauses := 0,
              isUnsafeCell := false, isBox := false, kind := .Enum [("Nil", 0, []), ("Cons", 1, [0, 2])] } := rfl
    rw [hpty1]; dsimp only
    rw [hadt0]; dsimp only
    cases v with
    | variant d vs =>
      by_cases hd0 : d == 0
      · have hd0' : d = 0 := beq_iff_eq.mp hd0
        subst hd0'
        cases vs with
        | nil => simp; unfold valAliasDepthLeZip; rfl
        | cons _ _ => simp
      · by_cases hd1 : d == 1
        · have hd1' : d = 1 := beq_iff_eq.mp hd1
          subst hd1'
          cases vs with
          | nil => simp
          | cons v0 rest =>
            cases rest with
            | nil => simp
            | cons v1 rest2 =>
              cases rest2 with
              | cons _ _ => simp
              | nil =>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_self, List.find?,
                  Int.reduceBEq, beq_self_eq_true, List.length_cons, List.length_nil, Nat.zero_add,
                  List.map_cons, List.map_nil]
                rw [valAliasDepthLeZip_cons]
                have h0 : valAliasDepthLe boxRecListBundle
                    (.poly 0 [.poly 0 [tArg] [] []] [] []) 0 0 v0 = true := by
                  have hpty0 : getPolyTy? boxRecListBundle 0 = .ok (.TypeVar 0 0) := rfl
                  rw [valAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty0]
                  simp only [beq_self_eq_true, ↓reduceIte, List.getElem?_cons_zero]
                  rw [valAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty0]
                  exact htArg v0
                rw [h0, Bool.true_and, valAliasDepthLeZip_cons]
                have h2 : valAliasDepthLe boxRecListBundle
                    (.poly 2 [.poly 0 [tArg] [] []] [] []) 0 0 v1 = true := by
                  have hpty2 : getPolyTy? boxRecListBundle 2 = .ok (.Box 1 none) := rfl
                  unfold valAliasDepthLe; rw [hpty2]; dsimp only
                  cases v1 with
                  | box _ iv =>
                    have hiv : sizeOf iv ≤ n := by
                      simp only [LLBCVal.variant.sizeOf_spec, List.cons.sizeOf_spec,
                        LLBCVal.box.sizeOf_spec] at hsz
                      omega
                    refine ih iv (.poly 0 [tArg] [] []) hiv (fun u => ?_)
                    have hpty0 : getPolyTy? boxRecListBundle 0 = .ok (.TypeVar 0 0) := rfl
                    rw [valAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty0]
                    exact htArg u
                  | _ => rfl
                rw [h2, Bool.true_and]
                unfold valAliasDepthLeZip; rfl
        · have hd0' : (0 == d) = false := by
            cases h0 : ((0 : Int) == d)
            · rfl
            · exact absurd (beq_iff_eq.mp h0).symm (fun h => hd0 (beq_iff_eq.mpr h))
          have hd1' : (1 == d) = false := by
            cases h1 : ((1 : Int) == d)
            · rfl
            · exact absurd (beq_iff_eq.mp h1).symm (fun h => hd1 (beq_iff_eq.mpr h))
          have hfind : [("Nil", (0 : Int), ([] : List PolyTyId)), ("Cons", 1, [0, 2])].find?
              (fun (_, vd, _) => vd == d) = none := by
            simp [List.find?, hd0', hd1']
          dsimp only
          rw [hfind]
          rfl
    | _ => rfl

/-- Positive regression for `enum List<T> { Nil, Cons(T, Box<List<T>>) }`:
    contrasting with `LLBC.evalAliasDepthLe_boxRecursiveList_false`, `valAliasDepthLe` evaluates to
    `true` for every finite `v : LLBCVal` at `k = kMax = 0`. -/
theorem valAliasDepthLe_boxRecursiveList_true (v : LLBCVal) :
    valAliasDepthLe boxRecListBundle (.poly 1 [.base 0] [] []) 0 0 v = true :=
  valAliasDepthLe_boxRecursiveList_gen (sizeOf v) v (.base 0) (Nat.le_refl _) (fun _ => by simp)

end ValAliasDepthSection

/-! ## Section 2: `SemTyPredsEquiv`, `HiInstCtx.instCallee`, `ValSubstCtx`, & `HiSubstCtx` -/

section HiInstCtxAndSubstDefs

section PredsEquiv

/-- Pointwise Iris bi-entailment equivalence between two `SemTyPreds GF` carriers. -/
structure SemTyPredsEquiv {GF : BundledGFunctors} (P Q : SemTyPreds GF) : Prop where
  concretizes_iff : ∀ v mv, P.concretizes v mv ⊣⊢@{IProp GF} Q.concretizes v mv
  ownNoAddr_iff   : ∀ γt v, P.ownNoAddr γt v ⊣⊢@{IProp GF} Q.ownNoAddr γt v
  ownPlace_iff    : ∀ γt p v, P.ownPlace γt p v ⊣⊢@{IProp GF} Q.ownPlace γt p v
  shrPlace_iff    : ∀ γt q p v, P.shrPlace γt q p v ⊣⊢@{IProp GF} Q.shrPlace γt q p v

namespace SemTyPredsEquiv

variable {GF : BundledGFunctors}

theorem rfl (P : SemTyPreds GF) : SemTyPredsEquiv P P where
  concretizes_iff _ _ := BIBase.BiEntails.rfl
  ownNoAddr_iff _ _ := BIBase.BiEntails.rfl
  ownPlace_iff _ _ _ := BIBase.BiEntails.rfl
  shrPlace_iff _ _ _ _ := BIBase.BiEntails.rfl

theorem symm {P Q : SemTyPreds GF} (h : SemTyPredsEquiv P Q) : SemTyPredsEquiv Q P where
  concretizes_iff v mv := (h.concretizes_iff v mv).symm
  ownNoAddr_iff γt v := (h.ownNoAddr_iff γt v).symm
  ownPlace_iff γt p v := (h.ownPlace_iff γt p v).symm
  shrPlace_iff γt q p v := (h.shrPlace_iff γt q p v).symm

theorem trans {P Q R : SemTyPreds GF} (h₁ : SemTyPredsEquiv P Q) (h₂ : SemTyPredsEquiv Q R) :
    SemTyPredsEquiv P R where
  concretizes_iff v mv := (h₁.concretizes_iff v mv).trans (h₂.concretizes_iff v mv)
  ownNoAddr_iff γt v := (h₁.ownNoAddr_iff γt v).trans (h₂.ownNoAddr_iff γt v)
  ownPlace_iff γt p v := (h₁.ownPlace_iff γt p v).trans (h₂.ownPlace_iff γt p v)
  shrPlace_iff γt q p v := (h₁.shrPlace_iff γt q p v).trans (h₂.shrPlace_iff γt q p v)

theorem of_eq {P Q : SemTyPreds GF} (h : P = Q) : SemTyPredsEquiv P Q := by
  subst h; exact rfl P

end SemTyPredsEquiv

end PredsEquiv

section HiInstCtxHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Construct a callee `HiInstCtx` from evaluated callee type arguments, const arguments,
    and trait-clause witnesses (`M15`/`M16`/`StmtSoundCall*` generic call boundary helper). -/
def HiInstCtx.instCallee (hκ : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc))
    (constArgs' : List Int)
    (traitArgs' : List (HiTraitClauseSpec T GF Eff pc)) :
    HiInstCtx T GF Eff pc :=
  hκ.instantiate hiTyArgs' constArgs' traitArgs'

@[simp] theorem HiInstCtx.instCallee_hiTyArgs (hκ : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc)) (constArgs' : List Int)
    (traitArgs' : List (HiTraitClauseSpec T GF Eff pc)) :
    (hκ.instCallee hiTyArgs' constArgs' traitArgs').hiTyArgs = hiTyArgs' := rfl

@[simp] theorem HiInstCtx.instCallee_constArgs (hκ : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc)) (constArgs' : List Int)
    (traitArgs' : List (HiTraitClauseSpec T GF Eff pc)) :
    (hκ.instCallee hiTyArgs' constArgs' traitArgs').constArgs = constArgs' := rfl

@[simp] theorem HiInstCtx.instCallee_traitArgs (hκ : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc)) (constArgs' : List Int)
    (traitArgs' : List (HiTraitClauseSpec T GF Eff pc)) :
    (hκ.instCallee hiTyArgs' constArgs' traitArgs').traitArgs = traitArgs' := rfl

@[simp] theorem HiInstCtx.toInstCtx_instCallee (hκ : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc)) (constArgs' : List Int)
    (traitArgs' : List (HiTraitClauseSpec T GF Eff pc)) :
    (hκ.instCallee hiTyArgs' constArgs' traitArgs').toInstCtx =
      hκ.toInstCtx.instantiate (hiTyArgs'.map (·.semInterp)) constArgs'
        (traitArgs'.map (·.clauseSpec)) := rfl

@[simp] theorem HiInstCtx.instCallee_getTy? (hκ : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc)) (constArgs' : List Int)
    (traitArgs' : List (HiTraitClauseSpec T GF Eff pc)) (i : Nat) :
    (hκ.instCallee hiTyArgs' constArgs' traitArgs').getTy? i = hiTyArgs'[i]? := rfl

@[simp] theorem HiInstCtx.instCallee_getTrait? (hκ : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc)) (constArgs' : List Int)
    (traitArgs' : List (HiTraitClauseSpec T GF Eff pc)) (c : Nat) :
    (hκ.instCallee hiTyArgs' constArgs' traitArgs').getTrait? c = traitArgs'[c]? := rfl

@[simp] theorem HiInstCtx.instCallee_getAssoc? (hκ : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc)) (constArgs' : List Int)
    (traitArgs' : List (HiTraitClauseSpec T GF Eff pc)) (c aid : Nat) :
    (hκ.instCallee hiTyArgs' constArgs' traitArgs').getAssoc? c aid =
      traitArgs'[c]?.bind (·.assocHi aid) := rfl

/-- Semantic agreement witness between a callee `HiTyRel` (`H`) and a caller syntactic `TyApp` (`a`)
    evaluated under `hκ_caller.toInstCtx` (over `SemCtx.empty`). -/
structure HiTyArgAgree (pc : ProgCtx T) (hκ_caller : HiInstCtx T GF Eff pc)
    (kArg : Nat) (H : HiTyRel T GF Eff pc) (a : TyApp) : Prop where
  resolve_eq : ∀ allowPo,
    (TyApp.resolve? T pc hκ_caller.toInstCtx a allowPo 64).toOption =
      if H.semInterp.resolvedTy.isPointeeOnly && !allowPo then none
      else some H.semInterp.resolvedTy
  preds_equiv : SemTyPredsEquiv H.semInterp.preds (evalTyAppPreds hκ_caller.toInstCtx a)
  aliasDepth_ok : TyApp.aliasDepthLe pc.bundle a kArg (fun _ => none) 64 = true

theorem HiTyArgAgree.of_eq {hκ_caller : HiInstCtx T GF Eff pc} {kArg : Nat}
    {H : HiTyRel T GF Eff pc} {a : TyApp}
    (hres : ∀ allowPo, (TyApp.resolve? T pc hκ_caller.toInstCtx a allowPo 64).toOption =
      if H.semInterp.resolvedTy.isPointeeOnly && !allowPo then none
      else some H.semInterp.resolvedTy)
    (hpreds : H.semInterp.preds = evalTyAppPreds hκ_caller.toInstCtx a)
    (hdepth : TyApp.aliasDepthLe pc.bundle a kArg (fun _ => none) 64 = true) :
    HiTyArgAgree pc hκ_caller kArg H a where
  resolve_eq := hres
  preds_equiv := SemTyPredsEquiv.of_eq hpreds
  aliasDepth_ok := hdepth

theorem HiTyArgAgree.evalStepFuel_equiv {hκ_caller : HiInstCtx T GF Eff pc} {kArg : Nat}
    {H : HiTyRel T GF Eff pc} {a : TyApp} (h : HiTyArgAgree pc hκ_caller kArg H a)
    (hk : kArg ≤ 64) {af : Nat} (haf : kArg ≤ af) :
    SemTyPredsEquiv H.semInterp.preds
      (evalStepFuel hκ_caller.toInstCtx (evalTyAppPreds hκ_caller.toInstCtx) a af) := by
  have heq := evalStepFuel_evalTyAppPreds_eq_of_aliasDepthLe hκ_caller.toInstCtx h.aliasDepth_ok af hk haf
  rw [heq]
  exact h.preds_equiv

theorem HiTyArgAgree.concretizes_iff {hκ_caller : HiInstCtx T GF Eff pc} {kArg : Nat}
    {H : HiTyRel T GF Eff pc} {a : TyApp} (h : HiTyArgAgree pc hκ_caller kArg H a)
    (v : LLBCVal) (mv : MrValue) :
    H.semInterp.concretizes v mv ⊣⊢@{IProp GF}
      (evalTyAppPreds hκ_caller.toInstCtx a).concretizes v mv :=
  h.preds_equiv.concretizes_iff v mv

theorem HiTyArgAgree.ownNoAddr_iff {hκ_caller : HiInstCtx T GF Eff pc} {kArg : Nat}
    {H : HiTyRel T GF Eff pc} {a : TyApp} (h : HiTyArgAgree pc hκ_caller kArg H a)
    (γt : LLBCThreadId) (v : LLBCVal) :
    H.semInterp.ownNoAddr γt v ⊣⊢@{IProp GF}
      (evalTyAppPreds hκ_caller.toInstCtx a).ownNoAddr γt v :=
  h.preds_equiv.ownNoAddr_iff γt v

theorem HiTyArgAgree.ownPlace_iff {hκ_caller : HiInstCtx T GF Eff pc} {kArg : Nat}
    {H : HiTyRel T GF Eff pc} {a : TyApp} (h : HiTyArgAgree pc hκ_caller kArg H a)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    H.semInterp.ownPlace γt p v ⊣⊢@{IProp GF}
      (evalTyAppPreds hκ_caller.toInstCtx a).ownPlace γt p v :=
  h.preds_equiv.ownPlace_iff γt p v

theorem HiTyArgAgree.shrPlace_iff {hκ_caller : HiInstCtx T GF Eff pc} {kArg : Nat}
    {H : HiTyRel T GF Eff pc} {a : TyApp} (h : HiTyArgAgree pc hκ_caller kArg H a)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    H.semInterp.shrPlace γt q p v ⊣⊢@{IProp GF}
      (evalTyAppPreds hκ_caller.toInstCtx a).shrPlace γt q p v :=
  h.preds_equiv.shrPlace_iff γt q p v

/-- If two `HiTyRel` interpretations agree on `semInterp.preds` via `SemTyPredsEquiv`,
    their underlying Layer-3 `ownPlace` / `shrPlace` predicates agree cleanly. -/
theorem HiTyRel.semInterp_ownPlace_iff_of_equiv {H₁ H₂ : HiTyRel T GF Eff pc}
    (heqv : SemTyPredsEquiv H₁.semInterp.preds H₂.semInterp.preds)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    H₁.semInterp.ownPlace γt p v ⊣⊢@{IProp GF} H₂.semInterp.ownPlace γt p v :=
  heqv.ownPlace_iff γt p v

theorem HiTyRel.semInterp_shrPlace_iff_of_equiv {H₁ H₂ : HiTyRel T GF Eff pc}
    (heqv : SemTyPredsEquiv H₁.semInterp.preds H₂.semInterp.preds)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    H₁.semInterp.shrPlace γt q p v ⊣⊢@{IProp GF} H₂.semInterp.shrPlace γt q p v :=
  heqv.shrPlace_iff γt q p v

end HiInstCtxHelpers

section ValSubstCtxDefs

/-- Substitution context over `SemCtx.empty` relating caller/callee `InstCtx`s via
    `tySub`, `cSub`, `trSub`, and `assocSub`. -/
structure ValSubstCtx (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] (pc : ProgCtx T) where
  κ_caller : InstCtx T GF pc SemCtx.empty
  κ_callee : InstCtx T GF pc SemCtx.empty
  tySub : List TyApp
  cSub : List Int
  trSub : List (TraitArg TyApp)
  assocSub : Nat → Nat → Option TyApp := fun _ _ => none
  htyLen : κ_callee.tyArgs.length = tySub.length
  hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
    κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
    ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
      if I.resolvedTy.isPointeeOnly && !allowPo then none
      else some I.resolvedTy
  htrLen : κ_callee.traitArgs.length = trSub.length
  htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
    κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
    TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef
  hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
    match assocSub c aid with
    | some a =>
      ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
        ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
          if I.resolvedTy.isPointeeOnly && !allowPo then none
          else some I.resolvedTy
    | none =>
      match trSub[c]? with
      | some (.clause c') =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c']?.bind (·.assocSem aid)
      | _ => True

/-- Fuel-indexed semantic predicate agreement for `ValSubstCtx` over `kArg ≤ af ≤ 64`,
    using pointwise bi-entailment `SemTyPredsEquiv`. -/
structure ValSubstFuelPreds {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) (kArg : Nat) : Prop where
  htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
    kArg ≤ af → af ≤ 64 →
    ctx.κ_callee.tyArgs[i]? = some I → ctx.tySub[i]? = some a →
    SemTyPredsEquiv I.preds (evalStepFuel ctx.κ_caller (evalTyAppPreds ctx.κ_caller) a af)
  hassocPreds : ∀ (c aid : Nat), c < ctx.κ_callee.traitArgs.length →
    match ctx.assocSub c aid with
    | some a =>
      ∃ I, ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
        (∀ (af : Nat), kArg ≤ af → af ≤ 64 →
          SemTyPredsEquiv I.preds (evalStepFuel ctx.κ_caller (evalTyAppPreds ctx.κ_caller) a af))
    | none =>
      match ctx.trSub[c]? with
      | some (.clause c') =>
        ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          ctx.κ_caller.traitArgs[c']?.bind (·.assocSem aid)
      | _ => True
  htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
    c < ctx.κ_callee.traitArgs.length → ctx.trSub[c]? = some ta →
    match ta with
    | .clause c' =>
      (ctx.assocSub c aid = some (.assoc c' aid)) ∨
      (ctx.assocSub c aid = none ∧
        ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          ctx.κ_caller.traitArgs[c']?.bind (·.assocSem aid))
    | .concrete r assocTys =>
      match (assocTys.find? (·.1 == aid)).map (·.2) with
      | some a =>
        ctx.assocSub c aid = some a ∧
        (∀ (nst : Bool),
          (TyApp.resolve? T pc ctx.κ_caller (a.withNst nst) false 64).toOption.map
              (fun r_a => (r_a.ty, r_a.pointee)) =
            (TyApp.resolve? T pc ctx.κ_caller a false 64).toOption.map
              (fun r_a => (r_a.ty, r_a.pointee))) ∧
        (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
          kArg ≤ af → af ≤ 64 →
          (concretizesApp ctx.κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
           concretizesApp ctx.κ_caller a v mv af))
      | none =>
        (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
          TyApp.resolve? T pc ctx.κ_callee (.assoc c aid) false 64 = .ok rty →
          ((match ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
            | some I => I.concretizes v mv
            | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
           (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
            else iprop(⌜False⌝)))) ∧
        (∀ (rty : ResolvedTy),
          isPureScalarTy rty.ty = true →
          ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
              (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
              r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
           (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
              60 ≤ fuel ∧
              r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
              (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                  (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                   if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                | _ => (dynAssocs, assocArgKeys)
               lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
              resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
              r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
           (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
              60 ≤ fuel ∧
              r = .Impl implId implTys implConsts implTrs ∧
              findTraitImpl? pc.bundle implId = .ok timpl ∧
              timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
              MiniRust.Poly.resolvePoly? T pc.bundle
                { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                assocPolyTy false fuel = .ok r0 ∧
              r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
          ∃ r_a, TyApp.resolve? T pc ctx.κ_callee (.assoc c aid) false 64 = .ok r_a ∧
            r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee)
  htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
    c < ctx.κ_callee.traitArgs.length → ctx.trSub[c]? = some ta →
    match ta with
    | .concrete _ assocTys =>
      match (assocTys.find? (·.1 == aid)).map (·.2) with
      | some a =>
        (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
          kArg ≤ af → af ≤ 64 →
          (evalOwnNoAddr ctx.κ_caller (evalTyAppPreds ctx.κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
           evalOwnNoAddr ctx.κ_caller (evalTyAppPreds ctx.κ_caller) a γt v af)) ∧
        (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
          kArg ≤ af → af ≤ 64 →
          (evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
           evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) a γt p v af)) ∧
        (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
          kArg ≤ af → af ≤ 64 →
          (evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
           evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) a γt q p v af))
      | none =>
        (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
          (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
          TyApp.resolve? T pc ctx.κ_callee (.assoc c aid) false 64 = .ok rty →
          ((match ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
            | some I => I.ownNoAddr γt v
            | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
           (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
            else iprop(⌜False⌝)))) ∧
        (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
          (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
          TyApp.resolve? T pc ctx.κ_callee (.assoc c aid) false 64 = .ok rty →
          ((match ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
            | some I => I.ownPlace γt p v
            | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
           (if isPureScalarTy rty.ty then
             iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
               concretizesResolvedTy T pc rty.ty v mv)
            else iprop(⌜False⌝)))) ∧
        (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
          TyApp.resolve? T pc ctx.κ_callee (.assoc c aid) false 64 = .ok rty →
          ((match ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
            | some I => I.shrPlace γt q p v
            | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
           (if isPureScalarTy rty.ty then
             iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
               concretizesResolvedTy T pc rty.ty v mv)
            else iprop(⌜False⌝))))
    | .clause _ => True

/-- Bundled Layer-2 substitution witness linking `hκ_caller` and `hκ_callee : HiInstCtx`
    with `kArg ≤ 64`. -/
structure HiSubstCtx (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (hκ_caller hκ_callee : HiInstCtx T GF Eff pc) (kArg : Nat) where
  tySub : List TyApp
  cSub : List Int
  trSub : List (TraitArg TyApp)
  assocSub : Nat → Nat → Option TyApp := fun _ _ => none
  hkArg : kArg ≤ 64
  htyLen : hκ_callee.hiTyArgs.length = tySub.length
  hty : ∀ (i : Nat) (H : HiTyRel T GF Eff pc) (a : TyApp),
    hκ_callee.hiTyArgs[i]? = some H → tySub[i]? = some a →
    ∀ allowPo, (TyApp.resolve? T pc hκ_caller.toInstCtx a allowPo 64).toOption =
      if H.semInterp.resolvedTy.isPointeeOnly && !allowPo then none
      else some H.semInterp.resolvedTy
  htyPreds : ∀ (i : Nat) (H : HiTyRel T GF Eff pc) (a : TyApp) (af : Nat),
    kArg ≤ af → af ≤ 64 →
    hκ_callee.hiTyArgs[i]? = some H → tySub[i]? = some a →
    SemTyPredsEquiv H.semInterp.preds
      (evalStepFuel hκ_caller.toInstCtx (evalTyAppPreds hκ_caller.toInstCtx) a af)
  htrLen : hκ_callee.traitArgs.length = trSub.length
  htr : ∀ (c : Nat) (s : HiTraitClauseSpec T GF Eff pc) (ta : TraitArg TyApp),
    hκ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
    TraitArg.resolve? hκ_caller.toInstCtx ta = Pure.pure s.resolvedRef
  hassoc : ∀ (c aid : Nat), c < hκ_callee.traitArgs.length →
    match assocSub c aid with
    | some a =>
      ∃ H, hκ_callee.traitArgs[c]?.bind (·.assocHi aid) = some H ∧
        ∀ allowPo, (TyApp.resolve? T pc hκ_caller.toInstCtx a allowPo 64).toOption =
          if H.semInterp.resolvedTy.isPointeeOnly && !allowPo then none
          else some H.semInterp.resolvedTy
    | none =>
      match trSub[c]? with
      | some (.clause c') =>
        hκ_callee.toInstCtx.traitArgs[c]?.bind (·.assocSem aid) =
          hκ_caller.toInstCtx.traitArgs[c']?.bind (·.assocSem aid)
      | _ => True
  hassocPreds : ∀ (c aid : Nat), c < hκ_callee.traitArgs.length →
    match assocSub c aid with
    | some a =>
      ∃ H, hκ_callee.traitArgs[c]?.bind (·.assocHi aid) = some H ∧
        (∀ (af : Nat), kArg ≤ af → af ≤ 64 →
          SemTyPredsEquiv H.semInterp.preds
            (evalStepFuel hκ_caller.toInstCtx (evalTyAppPreds hκ_caller.toInstCtx) a af))
    | none =>
      match trSub[c]? with
      | some (.clause c') =>
        hκ_callee.toInstCtx.traitArgs[c]?.bind (·.assocSem aid) =
          hκ_caller.toInstCtx.traitArgs[c']?.bind (·.assocSem aid)
      | _ => True
  htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
    c < hκ_callee.traitArgs.length → trSub[c]? = some ta →
    match ta with
    | .clause c' =>
      (assocSub c aid = some (.assoc c' aid)) ∨
      (assocSub c aid = none ∧
        hκ_callee.toInstCtx.traitArgs[c]?.bind (·.assocSem aid) =
          hκ_caller.toInstCtx.traitArgs[c']?.bind (·.assocSem aid))
    | .concrete r assocTys =>
      match (assocTys.find? (·.1 == aid)).map (·.2) with
      | some a =>
        assocSub c aid = some a ∧
        (∀ (nst : Bool),
          (TyApp.resolve? T pc hκ_caller.toInstCtx (a.withNst nst) false 64).toOption.map
              (fun r_a => (r_a.ty, r_a.pointee)) =
            (TyApp.resolve? T pc hκ_caller.toInstCtx a false 64).toOption.map
              (fun r_a => (r_a.ty, r_a.pointee))) ∧
        (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
          kArg ≤ af → af ≤ 64 →
          (concretizesApp hκ_caller.toInstCtx (a.withNst nst) v mv af ⊣⊢@{IProp GF}
           concretizesApp hκ_caller.toInstCtx a v mv af))
      | none =>
        (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
          TyApp.resolve? T pc hκ_callee.toInstCtx (.assoc c aid) false 64 = .ok rty →
          ((match hκ_callee.toInstCtx.traitArgs[c]?.bind (·.assocSem aid) with
            | some I => I.concretizes v mv
            | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
           (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
            else iprop(⌜False⌝)))) ∧
        (∀ (rty : ResolvedTy),
          isPureScalarTy rty.ty = true →
          ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
              (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
              r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
           (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
              60 ≤ fuel ∧
              r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
              (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                  (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                   if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                | _ => (dynAssocs, assocArgKeys)
               lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
              resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
              r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
           (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
              60 ≤ fuel ∧
              r = .Impl implId implTys implConsts implTrs ∧
              findTraitImpl? pc.bundle implId = .ok timpl ∧
              timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
              MiniRust.Poly.resolvePoly? T pc.bundle
                { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                assocPolyTy false fuel = .ok r0 ∧
              r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
          ∃ r_a, TyApp.resolve? T pc hκ_callee.toInstCtx (.assoc c aid) false 64 = .ok r_a ∧
            r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee)
  htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
    c < hκ_callee.traitArgs.length → trSub[c]? = some ta →
    match ta with
    | .concrete _ assocTys =>
      match (assocTys.find? (·.1 == aid)).map (·.2) with
      | some a =>
        (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
          kArg ≤ af → af ≤ 64 →
          (evalOwnNoAddr hκ_caller.toInstCtx (evalTyAppPreds hκ_caller.toInstCtx)
             (a.withNst nst) γt v af ⊣⊢@{IProp GF}
           evalOwnNoAddr hκ_caller.toInstCtx (evalTyAppPreds hκ_caller.toInstCtx) a γt v af)) ∧
        (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
          kArg ≤ af → af ≤ 64 →
          (evalOwnPlace hκ_caller.toInstCtx (evalTyAppPreds hκ_caller.toInstCtx)
             (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
           evalOwnPlace hκ_caller.toInstCtx (evalTyAppPreds hκ_caller.toInstCtx) a γt p v af)) ∧
        (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
          kArg ≤ af → af ≤ 64 →
          (evalShrPlace hκ_caller.toInstCtx (evalTyAppPreds hκ_caller.toInstCtx)
             (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
           evalShrPlace hκ_caller.toInstCtx (evalTyAppPreds hκ_caller.toInstCtx) a γt q p v af))
      | none =>
        (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
          (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
          TyApp.resolve? T pc hκ_callee.toInstCtx (.assoc c aid) false 64 = .ok rty →
          ((match hκ_callee.toInstCtx.traitArgs[c]?.bind (·.assocSem aid) with
            | some I => I.ownNoAddr γt v
            | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
           (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
            else iprop(⌜False⌝)))) ∧
        (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
          (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
          TyApp.resolve? T pc hκ_callee.toInstCtx (.assoc c aid) false 64 = .ok rty →
          ((match hκ_callee.toInstCtx.traitArgs[c]?.bind (·.assocSem aid) with
            | some I => I.ownPlace γt p v
            | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
           (if isPureScalarTy rty.ty then
             iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
               concretizesResolvedTy T pc rty.ty v mv)
            else iprop(⌜False⌝)))) ∧
        (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
          TyApp.resolve? T pc hκ_callee.toInstCtx (.assoc c aid) false 64 = .ok rty →
          ((match hκ_callee.toInstCtx.traitArgs[c]?.bind (·.assocSem aid) with
            | some I => I.shrPlace γt q p v
            | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
           (if isPureScalarTy rty.ty then
             iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
               concretizesResolvedTy T pc rty.ty v mv)
            else iprop(⌜False⌝))))
    | .clause _ => True

/-- Lower a `HiSubstCtx` to Layer-3 `ValSubstCtx` over `SemCtx.empty`. -/
def HiSubstCtx.toValSubstCtx {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {hκ_caller hκ_callee : HiInstCtx T GF Eff pc} {kArg : Nat}
    (hs : HiSubstCtx T GF Eff pc hκ_caller hκ_callee kArg) : ValSubstCtx T GF pc where
  κ_caller := hκ_caller.toInstCtx
  κ_callee := hκ_callee.toInstCtx
  tySub := hs.tySub
  cSub := hs.cSub
  trSub := hs.trSub
  assocSub := hs.assocSub
  htyLen := by simpa using hs.htyLen
  hty i I a hI ha allowPo := by
    simp only [HiInstCtx.toInstCtx_tyArgs_getElem?, Option.map_eq_some_iff] at hI
    rcases hI with ⟨H, hH, rfl⟩
    exact hs.hty i H a hH ha allowPo
  htrLen := by simpa using hs.htrLen
  htr c s ta hs' hta := by
    simp only [HiInstCtx.toInstCtx_traitArgs_getElem?, Option.map_eq_some_iff] at hs'
    rcases hs' with ⟨S, hS, rfl⟩
    exact hs.htr c S ta hS hta
  hassoc c aid hc := by
    simp only [HiInstCtx.toInstCtx_traitArgs_length] at hc
    have ha := hs.hassoc c aid hc
    cases has : hs.assocSub c aid with
    | none => rw [has] at ha; exact ha
    | some a =>
      rw [has] at ha
      obtain ⟨H, hH, hres⟩ := ha
      refine ⟨H.semInterp, ?_, hres⟩
      simp only [HiInstCtx.toInstCtx_assocSem_getElem?, hH, Option.map_some]

/-- Extract `ValSubstFuelPreds` from a `HiSubstCtx`. -/
theorem HiSubstCtx.toValSubstFuelPreds {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {hκ_caller hκ_callee : HiInstCtx T GF Eff pc} {kArg : Nat}
    (hs : HiSubstCtx T GF Eff pc hκ_caller hκ_callee kArg) :
    ValSubstFuelPreds hs.toValSubstCtx kArg where
  htyPreds i I a af hlo hhi hI ha := by
    simp only [HiSubstCtx.toValSubstCtx, HiInstCtx.toInstCtx_tyArgs_getElem?,
      Option.map_eq_some_iff] at hI
    rcases hI with ⟨H, hH, rfl⟩
    exact hs.htyPreds i H a af hlo hhi hH ha
  hassocPreds c aid hc := by
    simp only [HiSubstCtx.toValSubstCtx, HiInstCtx.toInstCtx_traitArgs_length] at hc
    have ha := hs.hassocPreds c aid hc
    simp only [HiSubstCtx.toValSubstCtx]
    cases has : hs.assocSub c aid with
    | none => simp only [has] at ha ⊢; exact ha
    | some a =>
      simp only [has] at ha ⊢
      obtain ⟨H, hH, hpred⟩ := ha
      refine ⟨H.semInterp, ?_, hpred⟩
      simp only [HiInstCtx.toInstCtx_assocSem_getElem?, hH, Option.map_some]
  htrAssoc c ta aid hc hta := by
    simp only [HiSubstCtx.toValSubstCtx, HiInstCtx.toInstCtx_traitArgs_length] at hc
    exact hs.htrAssoc c ta aid hc hta
  htrAssocPreds c ta aid hc hta := by
    simp only [HiSubstCtx.toValSubstCtx, HiInstCtx.toInstCtx_traitArgs_length] at hc
    exact hs.htrAssocPreds c ta aid hc hta

/-- Convenience builder for trait-free `HiSubstCtx` (`trSub = []`, `traitArgs = []`) directly from
    pointwise `HiTyArgAgree` witnesses. -/
def HiSubstCtx.of_agree_noTraits {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} (pc : ProgCtx T)
    (hκ_caller : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc)) (constArgs' : List Int)
    (tySub : List TyApp) (kArg : Nat) (hk : kArg ≤ 64)
    (hlen : hiTyArgs'.length = tySub.length)
    (hagree : ∀ (i : Nat) (H : HiTyRel T GF Eff pc) (a : TyApp),
      hiTyArgs'[i]? = some H → tySub[i]? = some a →
      HiTyArgAgree pc hκ_caller kArg H a) :
    HiSubstCtx T GF Eff pc hκ_caller (hκ_caller.instCallee hiTyArgs' constArgs' []) kArg where
  tySub := tySub
  cSub := constArgs'
  trSub := []
  assocSub := fun _ _ => none
  hkArg := hk
  htyLen := hlen
  hty i H a hH ha := (hagree i H a hH ha).resolve_eq
  htyPreds i H a af hlo _ hH ha := (hagree i H a hH ha).evalStepFuel_equiv hk hlo
  htrLen := rfl
  htr c _ _ hc := by simp at hc
  hassoc c _ hc := by simp at hc
  hassocPreds c _ hc := by simp at hc
  htrAssoc c _ _ hc := by simp at hc
  htrAssocPreds c _ _ hc := by simp at hc

end ValSubstCtxDefs

end HiInstCtxAndSubstDefs

/-! ## Section 3: Per-Value Substitution for `concretizesApp` (`concretizes_subst_of_val`) -/

section ConcretizesSubstByVal

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

theorem except_bind_ok_val {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

omit [LLBCBaseGS GF] in
theorem bi_rfl {P : IProp GF} : P ⊣⊢@{IProp GF} P :=
  BIBase.BiEntails.rfl

theorem semCtx_empty_adtEnv {pc : ProgCtx T} (id : Nat) :
    (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv id = none := rfl

omit [LLBCBaseGS GF] in
theorem guardAliasResolve_biEntails {ok₁ ok₂ : Prop} (hok : ok₁ ↔ ok₂)
    {P₁ P₂ : IProp GF} (hP : P₁ ⊣⊢@{IProp GF} P₂) :
    guardAliasResolve ok₁ P₁ ⊣⊢@{IProp GF} guardAliasResolve ok₂ P₂ := by
  by_cases h1 : ok₁
  · have h2 : ok₂ := hok.mp h1
    rw [guardAliasResolve_true h1, guardAliasResolve_true h2]
    exact hP
  · have h2 : ¬ ok₂ := fun h => h1 (hok.mpr h)
    rw [guardAliasResolve_false h1, guardAliasResolve_false h2]
    exact BIBase.BiEntails.rfl

omit [LLBCBaseGS GF] in
theorem exists_biEntails {α : Sort _} {Φ₁ Φ₂ : α → IProp GF}
    (h : ∀ x, Φ₁ x ⊣⊢@{IProp GF} Φ₂ x) :
    (iprop(∃ x, Φ₁ x) : IProp GF) ⊣⊢@{IProp GF} iprop(∃ x, Φ₂ x) := by
  isplit
  · iintro ⟨%x, H⟩; iexists x; iapply (h x).mp; iexact H
  · iintro ⟨%x, H⟩; iexists x; iapply (h x).mpr; iexact H

omit [LLBCBaseGS GF] in
theorem pure_sep_biEntails {φ₁ φ₂ : Prop} (hφ : φ₁ ↔ φ₂) {P₁ P₂ : IProp GF}
    (hP : P₁ ⊣⊢@{IProp GF} P₂) :
    iprop(⌜φ₁⌝ ∗ P₁) ⊣⊢@{IProp GF} iprop(⌜φ₂⌝ ∗ P₂) :=
  Iris.BI.sep_congr (BIBase.BiEntails.of_eq (congrArg (fun p => (iprop(⌜p⌝) : IProp GF)) (propext hφ))) hP

omit [LLBCBaseGS GF] in
theorem pure_sep_biEntails_ctx {φ : Prop} {P₁ P₂ : IProp GF}
    (h : φ → (P₁ ⊣⊢@{IProp GF} P₂)) :
    iprop(⌜φ⌝ ∗ P₁) ⊣⊢@{IProp GF} iprop(⌜φ⌝ ∗ P₂) := by
  by_cases hφ : φ
  · exact pure_sep_biEntails Iff.rfl (h hφ)
  · isplit <;> (iintro ⟨%hp, _⟩; exact absurd hp hφ)

theorem inBounds_map_poly_val {xs : List PolyTyId} {ts : List TyApp} {cs : List Int}
    {trs : List (TraitArg TyApp)} {nt nb : Nat}
    (hbd : ∀ t ∈ ts, t.inBounds nt nb = true)
    (hbdTr : ∀ tr ∈ trs, TyApp.inBounds.inBoundsTraitArg nt nb tr = true) :
    ∀ x ∈ xs.map (fun tid => TyApp.poly tid ts cs trs), x.inBounds nt nb = true := by
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨tid, _, rfl⟩
  rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨hbd, hbdTr⟩

theorem assocCovered_map_poly_val {trSub : List (TraitArg TyApp)}
    {assocSub : Nat → Nat → Option TyApp} {xs : List PolyTyId} {ts : List TyApp}
    {cs : List Int} {trs : List (TraitArg TyApp)}
    (hcov : ∀ t ∈ ts, t.AssocCovered trSub assocSub)
    (hcovTr : ∀ tr ∈ trs, TyApp.AssocCovered.AssocCoveredTraitArg trSub assocSub tr) :
    ∀ x ∈ xs.map (fun tid => TyApp.poly tid ts cs trs), x.AssocCovered trSub assocSub := by
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨tid, _, rfl⟩
  rw [TyApp.assocCovered_poly]
  exact ⟨hcov, hcovTr⟩

theorem concreteAssocsPolyRoot_map_poly_val {xs : List PolyTyId} {ts : List TyApp}
    {cs : List Int} {trs : List (TraitArg TyApp)}
    (hconc : ∀ t ∈ ts, t.ConcreteAssocsPolyRoot)
    (hconcTr : ∀ tr ∈ trs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr) :
    ∀ x ∈ xs.map (fun tid => TyApp.poly tid ts cs trs), x.ConcreteAssocsPolyRoot := by
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨tid, _, rfl⟩
  rw [TyApp.concreteAssocsPolyRoot_poly]
  exact ⟨hconc, hconcTr⟩

theorem subst_map_poly_val (tySub : List TyApp) (cSub : List Int)
    (trSub : List (TraitArg TyApp)) (assocSub : Nat → Nat → Option TyApp)
    (xs : List PolyTyId) (ts : List TyApp) (cs : List Int) (trs : List (TraitArg TyApp)) :
    (xs.map (fun tid => TyApp.poly tid ts cs trs)).map (TyApp.subst tySub cSub trSub assocSub) =
      xs.map (fun tid => TyApp.poly tid (ts.map (TyApp.subst tySub cSub trSub assocSub)) cs
        (trs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub))) := by
  simp only [List.map_map, Function.comp_def, TyApp.subst_poly]

theorem has_resolve_eq_iff_toOption_val
    {pc : ProgCtx T} {sem : SemCtx T GF pc} {κ₁ κ₂ : InstCtx T GF pc sem}
    {t₁ t₂ : TyApp} {ty : Ty} {po : PointeeInfo}
    (h : (TyApp.resolve? T pc κ₁ t₁ false 64).toOption.map (fun r => (r.ty, r.pointee)) =
         (TyApp.resolve? T pc κ₂ t₂ false 64).toOption.map (fun r => (r.ty, r.pointee))) :
    (∃ r_a, TyApp.resolve? T pc κ₁ t₁ false 64 = .ok r_a ∧ r_a.ty = ty ∧ r_a.pointee = po) ↔
    (∃ r_a, TyApp.resolve? T pc κ₂ t₂ false 64 = .ok r_a ∧ r_a.ty = ty ∧ r_a.pointee = po) := by
  cases h1 : TyApp.resolve? T pc κ₁ t₁ false 64 <;>
  cases h2 : TyApp.resolve? T pc κ₂ t₂ false 64 <;>
  simp only [h1, h2, Except.toOption, Option.map_none, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at h
  · constructor <;> rintro ⟨_, hx, _⟩ <;> cases hx
  · cases h
  · cases h
  · constructor <;> rintro ⟨_, hx, hty, hpo⟩ <;> simp only [Except.ok.injEq] at hx <;> subst hx
    · exact ⟨_, rfl, by rw [← h.1, hty], by rw [← h.2, hpo]⟩
    · exact ⟨_, rfl, by rw [h.1, hty], by rw [h.2, hpo]⟩

theorem resolve_ok_iff_of_toOption_eq {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {κ₁ κ₂ : InstCtx T GF pc sem} {t₁ t₂ : TyApp} {rty : ResolvedTy}
    (h : (TyApp.resolve? T pc κ₁ t₁ false 64).toOption =
         (TyApp.resolve? T pc κ₂ t₂ false 64).toOption) :
    (TyApp.resolve? T pc κ₁ t₁ false 64 = .ok rty) ↔
      (TyApp.resolve? T pc κ₂ t₂ false 64 = .ok rty) := by
  cases h1 : TyApp.resolve? T pc κ₁ t₁ false 64 <;>
  cases h2 : TyApp.resolve? T pc κ₂ t₂ false 64 <;>
  simp [h1, h2, Except.toOption] at h ⊢
  · simp [h]

theorem traitTypeApp_subst_biEntails
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
    (aliasFuel kCallee kMax : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (v : LLBCVal)
    (Pred : InstCtx T GF pc SemCtx.empty → TyApp → Nat → IProp GF)
    (PureProp : ResolvedTy → IProp GF)
    (hbd : (∀ x ∈ tyApps, x.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) ∧
           (∀ x ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length x = true))
    (hcov : (∀ t ∈ tyApps, t.AssocCovered ctx.trSub ctx.assocSub) ∧
            (∀ tr ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr))
    (hconc : (∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot) ∧
             (∀ tr ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr))
    (hdepth : valAliasDepthLe pc.bundle (.poly id tyApps cArgs trArgs) kCallee kMax v = true)
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs = .ok rTrs)
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    (hpty : getPolyTy? pc.bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs))
    (hih : ∀ (af' kC' : Nat), af' < aliasFuel → kC' + kArg ≤ af' → af' ≤ 64 →
      ∀ (t : TyApp),
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub →
      t.ConcreteAssocsPolyRoot →
      valAliasDepthLe pc.bundle t kC' kMax v = true →
      Pred ctx.κ_callee t af' ⊣⊢@{IProp GF}
        Pred ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) af')
    (hnst : ∀ (c' : Nat) (r : ResolvedTraitRef) (assocTys : List (Nat × TyApp))
      (a : TyApp) (af' : Nat),
      c' < ctx.κ_callee.traitArgs.length →
      ctx.trSub[c']? = some (.concrete r assocTys) →
      (assocTys.find? (·.1 == assocId)).map (·.2) = some a →
      kArg ≤ af' → af' ≤ 64 →
      Pred ctx.κ_caller (a.withNst nst) af' ⊣⊢@{IProp GF} Pred ctx.κ_caller a af')
    (hnone : ∀ (c' : Nat) (r : ResolvedTraitRef) (assocTys : List (Nat × TyApp)) (r_a : ResolvedTy),
      c' < ctx.κ_callee.traitArgs.length →
      ctx.trSub[c']? = some (.concrete r assocTys) →
      (assocTys.find? (·.1 == assocId)).map (·.2) = none →
      TyApp.resolve? T pc ctx.κ_callee (.assoc c' assocId) false 64 = .ok r_a →
      (Pred ctx.κ_callee (.assoc c' assocId) (aliasFuel - 1) ⊣⊢@{IProp GF}
        (if isPureScalarTy r_a.ty then PureProp r_a else iprop(⌜False⌝))) ∧
      (r_a.ty = rty.ty → PureProp r_a = PureProp rty)) :
    (match aliasFuel with
     | 0 => iprop(⌜False⌝)
     | aliasFuel' + 1 =>
       match resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
               trId assocId extraTys extraConsts extraTrs nst with
       | some a =>
         iprop(⌜∃ r_a, TyApp.resolve? T pc ctx.κ_callee a false 64 = .ok r_a ∧
                 r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee⌝ ∗
           Pred ctx.κ_callee a aliasFuel')
       | none =>
         if isPureScalarTy rty.ty then PureProp rty else iprop(⌜False⌝)) ⊣⊢@{IProp GF}
    (match aliasFuel with
     | 0 => iprop(⌜False⌝)
     | aliasFuel' + 1 =>
       match resolveTraitTypeApp? T pc.bundle rTys
           (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
           cArgs rTrs
           (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
           trId assocId extraTys extraConsts extraTrs nst with
       | some a =>
         iprop(⌜∃ r_a, TyApp.resolve? T pc ctx.κ_caller a false 64 = .ok r_a ∧
                 r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee⌝ ∗
           Pred ctx.κ_caller a aliasFuel')
       | none =>
         if isPureScalarTy rty.ty then PureProp rty else iprop(⌜False⌝)) := by
  cases hkC : kCallee with
  | zero =>
    unfold valAliasDepthLe at hdepth
    rw [hpty, hkC] at hdepth; cases hdepth
  | succ kCallee' =>
    unfold valAliasDepthLe at hdepth
    rw [hpty, hkC] at hdepth; dsimp only at hdepth
    cases aliasFuel with
    | zero => omega
    | succ af' =>
      dsimp only
      unfold resolveTraitTypeApp?
      cases hdef : getTraitRefDef? pc.bundle trId with
      | error _ => dsimp only; exact bi_rfl
      | ok trd =>
        cases trd with
        | Clause depth c traitId =>
          dsimp only
          by_cases hcond :
              (depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty) = true
          · simp only [hcond, ↓reduceIte, List.getElem?_map]
            rw [hdef] at hdepth; dsimp only at hdepth; simp only [hcond, ↓reduceIte] at hdepth
            cases hta : trArgs[c]? with
            | none => exact bi_rfl
            | some ta =>
              rw [hta] at hdepth
              cases ta with
              | clause c' =>
                have hc' : c' < ctx.κ_callee.traitArgs.length := by
                  simpa [TyApp.inBoundsTraitArg_clause] using
                    hbd.2 (.clause c') (List.mem_of_getElem? hta)
                have hc'_tr : c' < ctx.trSub.length := by have := ctx.htrLen; omega
                have hgetTr : ctx.trSub[c']? = some ctx.trSub[c'] :=
                  List.getElem?_eq_getElem hc'_tr
                have htaSpec := hf.htrAssoc c' ctx.trSub[c'] assocId hc' hgetTr
                rw [Option.map_some, TyApp.substTraitArg_clause, hgetTr, Option.getD_some]
                cases hsubc : ctx.trSub[c'] with
                | clause c'' =>
                  rw [hsubc] at htaSpec; dsimp only
                  have haCov : TyApp.AssocCovered ctx.trSub ctx.assocSub (.assoc c' assocId) := by
                    rw [TyApp.assocCovered_assoc]
                    rcases htaSpec with haEq | ⟨_, _⟩
                    · left; simp [haEq]
                    · right; exact ⟨c'', by simp [hgetTr, hsubc]⟩
                  have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                    ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                    ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc (.assoc c' assocId) false
                    (by simpa [TyApp.inBounds] using hc') haCov
                  have hsubA : (.assoc c' assocId : TyApp).subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub =
                      .assoc c'' assocId := by
                    rcases htaSpec with haEq | ⟨haNone, _⟩
                    · simp [TyApp.subst, haEq]
                    · simp [TyApp.subst, haNone, hgetTr, hsubc]
                  rw [hsubA] at hresA
                  have ihA := hih af' kCallee' (by omega) (by omega) (by omega)
                    (.assoc c' assocId) (by simpa [TyApp.inBounds] using hc') haCov trivial
                    (valAliasDepthLe_assoc _ _ _ _ _ _)
                  rw [hsubA] at ihA
                  exact pure_sep_biEntails (has_resolve_eq_iff_toOption_val (by rw [hresA])) ihA
                | concrete r assocTys' =>
                  rw [hsubc] at htaSpec; dsimp only at htaSpec ⊢
                  cases hf2 : assocTys'.find? (·.1 == assocId) with
                  | some p2 =>
                    simp only [hf2, Option.map_some] at htaSpec ⊢
                    have haCov : TyApp.AssocCovered ctx.trSub ctx.assocSub (.assoc c' assocId) := by
                      rw [TyApp.assocCovered_assoc]; left; simp [htaSpec.1]
                    have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                      ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc (.assoc c' assocId) false
                      (by simpa [TyApp.inBounds] using hc') haCov
                    have hsubA : (.assoc c' assocId : TyApp).subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub = p2.2 := by
                      simp [TyApp.subst, htaSpec.1]
                    rw [hsubA] at hresA
                    have hresNst := has_resolve_eq_iff_toOption_val (pc := pc) (κ₁ := ctx.κ_callee)
                      (κ₂ := ctx.κ_caller) (t₁ := .assoc c' assocId) (t₂ := p2.2.withNst nst) (ty := rty.ty)
                      (po := rty.pointee) (by
                        have hw := htaSpec.2.1 nst
                        calc (TyApp.resolve? T pc ctx.κ_callee (.assoc c' assocId) false 64).toOption.map
                               (fun r => (r.ty, r.pointee))
                            = (TyApp.resolve? T pc ctx.κ_caller p2.2 false 64).toOption.map
                               (fun r => (r.ty, r.pointee)) := congrArg (Option.map _) hresA
                          _ = (TyApp.resolve? T pc ctx.κ_caller (p2.2.withNst nst) false 64).toOption.map
                               (fun r => (r.ty, r.pointee)) := hw.symm)
                    have ihA := hih af' kCallee' (by omega) (by omega) (by omega)
                      (.assoc c' assocId) (by simpa [TyApp.inBounds] using hc') haCov trivial
                      (valAliasDepthLe_assoc _ _ _ _ _ _)
                    rw [hsubA] at ihA
                    have hnstPred := hnst c' r assocTys' p2.2 af' hc' (by rw [hgetTr, hsubc])
                      (by simp [hf2]) (by omega) (by omega)
                    exact pure_sep_biEntails hresNst (ihA.trans hnstPred.symm)
                  | none =>
                    simp only [hf2, Option.map_none] at htaSpec ⊢
                    refine ⟨?_, ?_⟩
                    · iintro ⟨%ha, Hc⟩
                      rcases ha with ⟨r_a, ha, hty_eq, _⟩
                      have ⟨h1, hpeq⟩ := hnone c' r assocTys' r_a hc' (by rw [hgetTr, hsubc])
                        (by simp [hf2]) ha
                      rw [Nat.add_sub_cancel] at h1
                      by_cases hps : isPureScalarTy rty.ty = true
                      · have hps0 : isPureScalarTy r_a.ty = true := by rw [hty_eq]; exact hps
                        simp only [hps, ↓reduceIte]
                        simp only [hps0, ↓reduceIte, hpeq hty_eq] at h1
                        iapply h1.mp; iexact Hc
                      · have hpf : isPureScalarTy rty.ty = false := Bool.eq_false_iff.mpr hps
                        have hpf0 : isPureScalarTy r_a.ty = false := by rw [hty_eq]; exact hpf
                        simp only [hpf, hpf0, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                        iapply h1.mp; iexact Hc
                    · by_cases hps : isPureScalarTy rty.ty = true
                      · simp only [hps, ↓reduceIte]
                        have hnd : depth = 0 := by
                          simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.1.1
                        have hex1 : extraTys = [] := by
                          cases extraTys with | nil => rfl | cons _ _ => simp at hcond
                        have hex2 : extraConsts = [] := by
                          cases extraConsts with | nil => rfl | cons _ _ => simp at hcond
                        have hex3 : extraTrs = [] := by
                          cases extraTrs with | nil => rfl | cons _ _ => simp at hcond
                        subst hnd hex1 hex2 hex3
                        have hresPoly : MiniRust.Poly.resolvePoly? T pc.bundle
                            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                            id false 64 = .ok rty := by
                          have hrp := hres
                          rw [TyApp.resolve?_polyWith pc ctx.κ_callee] at hrp
                          obtain ⟨rTys', hlist', hrest0⟩ := except_bind_ok_val hrp
                          obtain ⟨rTrs', htrs', hpoly'⟩ := except_bind_ok_val hrest0
                          rw [hlist] at hlist'; cases hlist'
                          rw [htrs] at htrs'; cases htrs'
                          exact hpoly'
                        have htrC : rTrs[c]? = some r := by
                          have hta_res : TraitArg.resolve? ctx.κ_callee (.clause c') = .ok r := by
                            unfold TraitArg.resolve?
                            have hsk : ctx.κ_callee.traitArgs[c']? = some ctx.κ_callee.traitArgs[c'] :=
                              List.getElem?_eq_getElem hc'
                            have htrSpec := ctx.htr c' ctx.κ_callee.traitArgs[c'] (.concrete r assocTys') hsk
                              (by rw [hgetTr, hsubc])
                            unfold TraitArg.resolve? at htrSpec
                            simp only [Pure.pure, Except.pure, Except.ok.injEq] at htrSpec
                            simp [hsk, Pure.pure, Except.pure, htrSpec]
                          have hgetRes : ∀ (xs : List (TraitArg TyApp)) (rs : List ResolvedTraitRef)
                              (idx : Nat) (ta0 : TraitArg TyApp) (r0 : ResolvedTraitRef),
                              TyApp.resolveTraitArgs? T pc ctx.κ_callee xs = .ok rs →
                              xs[idx]? = some ta0 → TraitArg.resolve? ctx.κ_callee ta0 = .ok r0 →
                              rs[idx]? = some r0 := by
                            intro xs; induction xs with
                            | nil => intro rs idx _ _ _ hx _; cases hx
                            | cons x xs ih =>
                              intro rs idx ta0 r0 hx hidx hres0
                              unfold TyApp.resolveTraitArgs? at hx
                              obtain ⟨r1, hr1, hr2⟩ := except_bind_ok_val hx
                              obtain ⟨rs1, hrs1, hr3⟩ := except_bind_ok_val hr2
                              simp only [Pure.pure, Except.pure, Except.ok.injEq] at hr3; subst hr3
                              cases idx with
                              | zero =>
                                simp only [List.getElem?_cons_zero, Option.some.injEq] at hidx; subst hidx
                                rw [hr1] at hres0; cases hres0; rfl
                              | succ idx' => exact ih rs1 idx' ta0 r0 hrs1 hidx hres0
                          exact hgetRes trArgs rTrs c (.clause c') r htrs hta hta_res
                        have hinv := resolvePoly?_traitType_clause_inv pc.bundle hpty hdef htrC hresPoly
                        obtain ⟨r_a, ha, hty_eq, hpt_eq⟩ := htaSpec.2 rty hps hinv
                        have ⟨h1, hpeq⟩ := hnone c' r assocTys' r_a hc' (by rw [hgetTr, hsubc])
                          (by simp [hf2]) ha
                        rw [Nat.add_sub_cancel] at h1
                        have hps0 : isPureScalarTy r_a.ty = true := by rw [hty_eq]; exact hps
                        iintro Hrhs
                        isplitr
                        · ipureintro; exact ⟨r_a, ha, hty_eq, hpt_eq⟩
                        · iapply h1.mpr
                          simp only [hps0, ↓reduceIte, hpeq hty_eq]
                          iexact Hrhs
                      · have hpf : isPureScalarTy rty.ty = false := Bool.eq_false_iff.mpr hps
                        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
                        iintro %h; cases h
              | concrete r assocTys =>
                simp only [Option.map_some, TyApp.substTraitArg_concrete]
                have hfind : ∀ (xs : List (Nat × TyApp)),
                    (xs.map (fun (aid, a) => (aid, TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub a))).find? (·.1 == assocId) =
                    (xs.find? (·.1 == assocId)).map (fun (aid, a) => (aid, TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub a)) := by
                  intro xs; induction xs with
                  | nil => rfl
                  | cons p rest ih =>
                    rcases p with ⟨aid, a⟩; simp only [List.map_cons, List.find?_cons]
                    cases (aid == assocId); exact ih; rfl
                rw [hfind assocTys]
                cases hf_find : assocTys.find? (·.1 == assocId) with
                | none => simp only [Option.map_none]; exact bi_rfl
                | some p =>
                  rcases p with ⟨aid0, a0⟩
                  simp only [Option.map_some, hf_find] at hdepth ⊢
                  have hc := hconc.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                  rw [TyApp.concreteAssocsPolyRootTraitArg_concrete] at hc
                  obtain ⟨hp0, hcRoot⟩ := hc (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                  dsimp only at hp0 hcRoot
                  have hsubNst : (a0.withNst nst).subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub =
                      (a0.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub).withNst nst := by
                    rcases hp0 with ⟨id0, ts0, cs0, trs0, hp0 | hp0⟩ <;> (rw [hp0]; cases nst <;> simp)
                  have hcov0 := hcov.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                  rw [TyApp.assocCoveredTraitArg_concrete] at hcov0
                  have haCov0 : TyApp.AssocCovered ctx.trSub ctx.assocSub (a0.withNst nst) := by
                    rw [TyApp.assocCovered_withNst]
                    exact hcov0 (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                  have haBd0 : (a0.withNst nst).inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                    have hbc := hbd.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                    rw [TyApp.inBoundsTraitArg_concrete, List.all_eq_true] at hbc
                    rw [TyApp.inBounds_withNst]
                    exact hbc (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                  have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                    ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                    ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc (a0.withNst nst) false haBd0 haCov0
                  have ihA := hih af' kCallee' (by omega) (by omega) (by omega)
                    (a0.withNst nst) haBd0 haCov0
                    (by rw [TyApp.concreteAssocsPolyRoot_withNst]; exact hcRoot)
                    (by rw [valAliasDepthLe_withNst]; exact hdepth)
                  rw [hsubNst] at hresA ihA
                  exact pure_sep_biEntails (has_resolve_eq_iff_toOption_val (by rw [hresA])) ihA
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact bi_rfl
        | TraitImpl implId _ tArgs cArgs' trArgs' =>
          dsimp only
          rw [hdef] at hdepth; dsimp only at hdepth
          cases hfi : findTraitImpl? pc.bundle implId with
          | error _ => exact bi_rfl
          | ok timpl =>
            rw [hfi] at hdepth; dsimp only at hdepth
            cases hct : resolveConstsAndTraits T pc.bundle
                { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                (cArgs' ++ extraConsts) (trArgs' ++ extraTrs) 63 with
            | error _ => exact bi_rfl
            | ok pr =>
              rcases pr with ⟨mConsts', rTraits'⟩; dsimp only
              cases hf_impl : timpl.types.find? (·.1 == assocId) with
              | none => exact bi_rfl
              | some p =>
                rcases p with ⟨fst, assocPolyTy⟩
                rw [hf_impl] at hdepth; dsimp only at hdepth ⊢
                let body := TyApp.polyWith nst assocPolyTy
                  ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                  mConsts'
                  (buildTraitArgs pc.bundle tyApps cArgs trArgs (trArgs' ++ extraTrs) rTraits')
                have haBd : body.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                  rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
                  refine ⟨fun x hx => ?_, buildTraitArgs_inBounds hbd.1 hbd.2⟩
                  simp only [List.mem_map] at hx; rcases hx with ⟨tid, _, rfl⟩
                  rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
                  exact hbd
                have haCov : body.AssocCovered ctx.trSub ctx.assocSub := by
                  rw [TyApp.assocCovered_polyWith]
                  refine ⟨fun x hx => ?_, buildTraitArgs_assocCovered hcov.1 hcov.2⟩
                  simp only [List.mem_map] at hx; rcases hx with ⟨tid, _, rfl⟩
                  rw [TyApp.assocCovered_poly]; exact hcov
                have haConc : body.ConcreteAssocsPolyRoot := by
                  rw [TyApp.concreteAssocsPolyRoot_polyWith]
                  refine ⟨fun x hx => ?_, buildTraitArgs_concreteAssocsPolyRoot hconc.1 hconc.2⟩
                  simp only [List.mem_map] at hx; rcases hx with ⟨tid, _, rfl⟩
                  rw [TyApp.concreteAssocsPolyRoot_poly]; exact hconc
                have hctInv := resolveConstsAndTraits_traitRefs_inv hct
                have haDepth : valAliasDepthLe pc.bundle body kCallee' kMax v = true := by
                  have hbt := buildTraitArgs_stripMeta_eq_synth pc.bundle
                    { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                    tyApps cArgs trArgs (trArgs' ++ extraTrs) rTraits' 63 hctInv.1 hctInv.2
                  have hshape : (TyApp.poly assocPolyTy
                      ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs) []
                      ((trArgs' ++ extraTrs).map (synthTraitArgForDepth 16 pc.bundle tyApps cArgs trArgs))).stripMeta =
                      body.stripMeta := by
                    simp only [body, TyApp.stripMeta_poly, TyApp.stripMeta_polyWith,
                      List.map_map, Function.comp_def, hbt]
                  rw [← valAliasDepthLe_congr_shape pc.bundle kCallee' kMax v hshape]
                  exact hdepth
                have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                  ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                  ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc body false haBd haCov
                have ihA := hih af' kCallee' (by omega) (by omega) (by omega)
                  body haBd haCov haConc haDepth
                have hbodySub : body.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub =
                    TyApp.polyWith nst assocPolyTy
                      ((tArgs ++ extraTys).map fun tid => TyApp.poly tid
                        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
                      mConsts'
                      (buildTraitArgs pc.bundle
                        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
                        (trArgs' ++ extraTrs) rTraits') := by
                  simp only [body, TyApp.subst_polyWith, TyApp.subst_poly, List.map_map,
                    Function.comp_def, buildTraitArgs_subst]
                rw [hbodySub] at hresA ihA
                exact pure_sep_biEntails (has_resolve_eq_iff_toOption_val (by rw [hresA])) ihA
        | _ => dsimp only; exact bi_rfl

private theorem concretizesPolyApp_subst_of_val_traitType
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
    (aliasFuel kCallee kMax : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (v : LLBCVal) (mv : MrValue)
    (hbd : (∀ x ∈ tyApps, x.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) ∧
           (∀ x ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length x = true))
    (hcov : (∀ t ∈ tyApps, t.AssocCovered ctx.trSub ctx.assocSub) ∧
            (∀ tr ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr))
    (hconc : (∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot) ∧
             (∀ tr ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr))
    (hdepth : valAliasDepthLe pc.bundle (.poly id tyApps cArgs trArgs) kCallee kMax v = true)
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 = .ok rty)
    (hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 = .ok rTys)
    (hlist2 : TyApp.resolveList? T pc ctx.κ_caller (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs = .ok rTrs)
    (htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) = .ok rTrs)
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    (hpty : getPolyTy? pc.bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs))
    (ihApp : ∀ (af' kC' : Nat), af' < aliasFuel → kC' + kArg ≤ af' → af' ≤ 64 →
      ∀ (t : TyApp),
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub →
      t.ConcreteAssocsPolyRoot →
      valAliasDepthLe pc.bundle t kC' kMax v = true →
      concretizesApp ctx.κ_callee t v mv af' ⊣⊢@{IProp GF}
        concretizesApp ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) v mv af') :
    concretizesPolyApp ctx.κ_callee nst id tyApps cArgs trArgs v mv aliasFuel ⊣⊢@{IProp GF}
      concretizesPolyApp ctx.κ_caller nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) v mv aliasFuel := by
  unfold concretizesPolyApp
  rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty]
  dsimp only
  refine traitTypeApp_subst_biEntails ctx hf aliasFuel kCallee kMax hk haf64
    nst id tyApps cArgs trArgs v
    (fun κ a af' => concretizesApp κ a v mv af')
    (fun r => concretizesResolvedTy T pc r.ty v mv)
    hbd hcov hconc hdepth hres hlist htrs hpty ihApp
    (fun c' r assocTys a af' hc' htr' hfind hlo hhi => by
      have hspec := hf.htrAssoc c' (.concrete r assocTys) assocId hc' htr'
      simp only [hfind] at hspec
      exact hspec.2.2 nst v mv af' hlo hhi)
    (fun c' r assocTys r_a hc' htr' hfind ha => by
      have hspec := hf.htrAssoc c' (.concrete r assocTys) assocId hc' htr'
      simp only [hfind] at hspec
      refine ⟨?_, fun hty => by rw [hty]⟩
      unfold concretizesApp
      exact hspec.1 r_a v mv ha)

private theorem concretizesPolyApp_subst_of_val_adt
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc)
    (aliasFuel kCallee kMax kArg : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (v : LLBCVal) (mv : MrValue)
    (hbd : (∀ x ∈ tyApps, x.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) ∧
           (∀ x ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length x = true))
    (hcov : (∀ t ∈ tyApps, t.AssocCovered ctx.trSub ctx.assocSub) ∧
            (∀ tr ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr))
    (hconc : (∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot) ∧
             (∀ tr ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr))
    (hdepth : valAliasDepthLe pc.bundle (.poly id tyApps cArgs trArgs) kCallee kMax v = true)
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 = .ok rty)
    (hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 = .ok rTys)
    (hlist2 : TyApp.resolveList? T pc ctx.κ_caller (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs = .ok rTrs)
    (htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) = .ok rTrs)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    (hpty : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (ihApp : ∀ (af' kC' : Nat), af' < aliasFuel → kC' + kArg ≤ af' → af' ≤ 64 →
      ∀ (t : TyApp),
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub →
      t.ConcreteAssocsPolyRoot →
      valAliasDepthLe pc.bundle t kC' kMax v = true →
      concretizesApp ctx.κ_callee t v mv af' ⊣⊢@{IProp GF}
        concretizesApp ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) v mv af')
    (ihList : ∀ (ts : List TyApp) (vs' : List LLBCVal) (mvs' : List MrValue),
      sizeOf vs' < sizeOf v →
      (∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) →
      (∀ t ∈ ts, t.AssocCovered ctx.trSub ctx.assocSub) →
      (∀ t ∈ ts, t.ConcreteAssocsPolyRoot) →
      ts.length = vs'.length →
      (∀ (i : Nat) (hi : i < ts.length) (hvi : i < vs'.length),
        valAliasDepthLe pc.bundle (ts[i]'hi) kCallee kMax (vs'[i]'hvi) = true) →
      concretizesList ctx.κ_callee aliasFuel ts vs' mvs' ⊣⊢@{IProp GF}
        concretizesList ctx.κ_caller aliasFuel
          (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) vs' mvs') :
    concretizesPolyApp ctx.κ_callee nst id tyApps cArgs trArgs v mv aliasFuel ⊣⊢@{IProp GF}
      concretizesPolyApp ctx.κ_caller nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) v mv aliasFuel := by
  unfold concretizesPolyApp
  rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty]
  dsimp only
  cases hadt : findAdt? pc.bundle declId with
  | error _ => exact bi_rfl
  | ok adt =>
    unfold valAliasDepthLe at hdepth
    rw [hpty] at hdepth; dsimp only at hdepth
    rw [hadt] at hdepth; dsimp only at hdepth
    cases hct : resolveConstsAndTraits T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
    | error _ => exact bi_rfl
    | ok pr =>
      rcases pr with ⟨mConsts', rTraits'⟩; dsimp only
      have hsubBd := mkAdtSubApps_inBounds (cArgs := cArgs) pc.bundle adt tArgs hbd.1 hbd.2 nst
      have hsubTrBd := buildTraitArgs_inBounds (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hbd.1 hbd.2
      have hsubCov := mkAdtSubApps_assocCovered (cArgs := cArgs) pc.bundle adt tArgs hcov.1 hcov.2 nst
      have hsubTrCov := buildTraitArgs_assocCovered (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hcov.1 hcov.2
      have hsubConc := mkAdtSubApps_concreteAssocsPolyRoot (cArgs := cArgs) pc.bundle adt tArgs hconc.1 hconc.2 nst
      have hsubTrConc := buildTraitArgs_concreteAssocsPolyRoot (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hconc.1 hconc.2
      have hct' : resolveConstsAndTraitsLocal T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
          .ok (mConsts', rTraits') := hct
      cases hkind : adt.kind with
      | Alias inner =>
        rw [hkind] at hdepth; dsimp only at hdepth
        cases hkC : kCallee with
        | zero => rw [hkC] at hdepth; cases hdepth
        | succ kCallee' =>
          rw [hkC] at hdepth; dsimp only at hdepth
          cases aliasFuel with
          | zero => omega
          | succ af' =>
            dsimp only
            let subBody := TyApp.polyWith nst inner
              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
              mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')
            have hbodyBd : subBody.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
              rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
              exact ⟨hsubBd, hsubTrBd⟩
            have hbodyCov : subBody.AssocCovered ctx.trSub ctx.assocSub := by
              rw [TyApp.assocCovered_polyWith]; exact ⟨hsubCov, hsubTrCov⟩
            have hbodyConc : subBody.ConcreteAssocsPolyRoot := by
              rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact ⟨hsubConc, hsubTrConc⟩
            have hbodyDepth : valAliasDepthLe pc.bundle subBody kCallee' kMax v = true := by
              rw [valAliasDepthLe_adt_member_eq pc.bundle
                { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                adt inner tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                kCallee' kMax v nst nst hct']
              exact hdepth
            have hresInner := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
              ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
              ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc subBody false hbodyBd hbodyCov
            have ih := ihApp af' kCallee' (by omega) (by omega) (by omega)
              subBody hbodyBd hbodyCov hbodyConc hbodyDepth
            simp only [subBody, TyApp.subst_polyWith, mkAdtSubApps_subst, buildTraitArgs_subst]
              at hresInner ih ⊢
            exact pure_sep_biEntails (resolve_ok_iff_of_toOption_eq hresInner) ih
      | Struct fields =>
        rw [hkind] at hdepth; dsimp only at hdepth ⊢
        by_cases hbox : adt.isBox = true
        · simp only [hbox, ↓reduceIte]; exact bi_rfl
        · have hboxF : adt.isBox = false := Bool.eq_false_iff.mpr hbox
          simp only [hboxF, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
          by_cases hcell : (adt.isUnsafeCell || adt.isUnsafePinned) = true
          · simp only [hcell, ↓reduceIte]; exact bi_rfl
          · have hcellF : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hcell
            simp only [hcellF, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
            cases rty.ty with
            | Tuple _ _ unsized =>
              cases unsized with
              | some _ => exact bi_rfl
              | none =>
                cases hv : v with
                | tuple vs =>
                  cases mv with
                  | Tuple mvs =>
                    dsimp only
                    rw [semCtx_empty_adtEnv]
                    dsimp only
                    rw [hv] at hdepth; dsimp only at hdepth
                    by_cases hlen : vs.length = fields.length
                    · have hlenB : (vs.length == fields.length) = true := beq_iff_eq.mpr hlen
                      simp only [hlenB, ↓reduceIte] at hdepth
                      have hlen' : (fields.map (fun fid => TyApp.poly fid
                          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length = vs.length := by
                        simp [hlen]
                      have hlenZ : (fields.map (fun fid => TyApp.poly fid
                          (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs) []
                          (trArgs'.map (synthTraitArgForDepth 16 pc.bundle tyApps cArgs trArgs)))).length = vs.length := by
                        simp [hlen]
                      rw [valAliasDepthLeZip_iff_all pc.bundle _ vs kCallee kMax hlenZ] at hdepth
                      refine Iris.BI.sep_congr bi_rfl (Iris.BI.sep_congr ?_ bi_rfl)
                      rw [← mkAdtSubApps_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle adt tArgs tyApps cArgs trArgs nst,
                        ← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                        ← subst_map_poly_val ctx.tySub ctx.cSub ctx.trSub ctx.assocSub fields
                          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                      exact ihList _ vs mvs (by rw [hv]; simp [LLBCVal.tuple.sizeOf_spec])
                        (inBounds_map_poly_val hsubBd hsubTrBd)
                        (assocCovered_map_poly_val hsubCov hsubTrCov)
                        (concreteAssocsPolyRoot_map_poly_val hsubConc hsubTrConc)
                        hlen' (fun i hi hvi => by
                          have hiF : i < fields.length := by simpa using hi
                          have hadtEq := valAliasDepthLe_adt_member_eq pc.bundle
                            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                            adt (fields[i]'hiF) tArgs tyApps cArgs trArgs cArgs' trArgs'
                            mConsts' rTraits' kCallee kMax (vs[i]'hvi) true nst hct'
                          simp only [TyApp.polyWith, ↓reduceIte] at hadtEq
                          simp only [List.getElem_map]
                          rw [hadtEq]
                          have hz := hdepth i (by simpa using hiF) hvi
                          simp only [List.getElem_map] at hz
                          exact hz)
                    · isplit <;> (iintro ⟨⟨%h1, _⟩, _⟩; exact absurd h1 hlen)
                  | _ => rw [semCtx_empty_adtEnv]; exact bi_rfl
                | _ => rw [semCtx_empty_adtEnv]; exact bi_rfl
            | _ => rw [semCtx_empty_adtEnv]; exact bi_rfl
      | Enum variants =>
        rw [hkind] at hdepth; dsimp only at hdepth ⊢
        by_cases hbox : adt.isBox = true
        · simp only [hbox, ↓reduceIte]; exact bi_rfl
        · have hboxF : adt.isBox = false := Bool.eq_false_iff.mpr hbox
          simp only [hboxF, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
          by_cases hcell : (adt.isUnsafeCell || adt.isUnsafePinned) = true
          · simp only [hcell, ↓reduceIte]; exact bi_rfl
          · have hcellF : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hcell
            simp only [hcellF, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
            cases rty.ty with
            | Enum vmap _ _ _ _ =>
              cases hv : v with
              | variant d vs =>
                cases mv with
                | Variant _ mvp =>
                  cases mvp with
                  | Tuple mvs =>
                    dsimp only
                    rw [semCtx_empty_adtEnv]
                    dsimp only
                    rw [hv] at hdepth; dsimp only at hdepth
                    split
                    · cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
                      | none => exact bi_rfl
                      | some vf =>
                        rcases vf with ⟨va, vd, vFields⟩
                        cases vmap.get d with
                        | none => exact bi_rfl
                        | some _ =>
                          rw [hvf] at hdepth; dsimp only at hdepth
                          by_cases hlen : vs.length = vFields.length
                          · have hlenB : (vs.length == vFields.length) = true := beq_iff_eq.mpr hlen
                            simp only [hlenB, ↓reduceIte] at hdepth
                            have hlen' : (vFields.map (fun fid => TyApp.poly fid
                                (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length = vs.length := by
                              simp [hlen]
                            have hlenZ : (vFields.map (fun fid => TyApp.poly fid
                                (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs) []
                                (trArgs'.map (synthTraitArgForDepth 16 pc.bundle tyApps cArgs trArgs)))).length = vs.length := by
                              simp [hlen]
                            rw [valAliasDepthLeZip_iff_all pc.bundle _ vs kCallee kMax hlenZ] at hdepth
                            refine Iris.BI.sep_congr bi_rfl (Iris.BI.sep_congr ?_ bi_rfl)
                            rw [← mkAdtSubApps_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle adt tArgs tyApps cArgs trArgs nst,
                              ← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                              ← subst_map_poly_val ctx.tySub ctx.cSub ctx.trSub ctx.assocSub vFields
                                (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                            exact ihList _ vs mvs (by rw [hv]; simp [LLBCVal.variant.sizeOf_spec]; omega)
                              (inBounds_map_poly_val hsubBd hsubTrBd)
                              (assocCovered_map_poly_val hsubCov hsubTrCov)
                              (concreteAssocsPolyRoot_map_poly_val hsubConc hsubTrConc)
                              hlen' (fun i hi hvi => by
                                have hiF : i < vFields.length := by simpa using hi
                                have hadtEq := valAliasDepthLe_adt_member_eq pc.bundle
                                  { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                                  adt (vFields[i]'hiF) tArgs tyApps cArgs trArgs cArgs' trArgs'
                                  mConsts' rTraits' kCallee kMax (vs[i]'hvi) true nst hct'
                                simp only [TyApp.polyWith, ↓reduceIte] at hadtEq
                                simp only [List.getElem_map]
                                rw [hadtEq]
                                have hz := hdepth i (by simpa using hiF) hvi
                                simp only [List.getElem_map] at hz
                                exact hz)
                          · isplit <;> (iintro ⟨⟨%h1, _⟩, _⟩; exact absurd h1 hlen)
                    · exact bi_rfl
                  | _ => rw [semCtx_empty_adtEnv]; exact bi_rfl
                | _ => rw [semCtx_empty_adtEnv]; exact bi_rfl
              | _ => rw [semCtx_empty_adtEnv]; exact bi_rfl
            | _ => rw [semCtx_empty_adtEnv]; exact bi_rfl
      | Union _ | Opaque =>
        dsimp only
        by_cases hbox : adt.isBox = true
        · simp only [hbox, ↓reduceIte]; exact bi_rfl
        · have hboxF : adt.isBox = false := Bool.eq_false_iff.mpr hbox
          simp only [hboxF, Bool.false_eq_true, ↓reduceIte]
          by_cases hcell : (adt.isUnsafeCell || adt.isUnsafePinned) = true
          · simp only [hcell, ↓reduceIte]; exact bi_rfl
          · have hcellF : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hcell
            simp only [hcellF, Bool.false_eq_true, ↓reduceIte]; rw [semCtx_empty_adtEnv]; exact bi_rfl

mutual
  private theorem concretizesPolyApp_subst_of_val_aux
      {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
      (aliasFuel kCallee kMax : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp)) (v : LLBCVal) (mv : MrValue)
      (hbd : (TyApp.polyWith nst id tyApps cArgs trArgs).inBounds
        ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : (TyApp.polyWith nst id tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub)
      (hconc : (TyApp.polyWith nst id tyApps cArgs trArgs).ConcreteAssocsPolyRoot)
      (hdepth : valAliasDepthLe pc.bundle (TyApp.polyWith nst id tyApps cArgs trArgs) kCallee kMax v = true) :
      concretizesPolyApp ctx.κ_callee nst id tyApps cArgs trArgs v mv aliasFuel ⊣⊢@{IProp GF}
        concretizesPolyApp ctx.κ_caller nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) v mv aliasFuel := by
    rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
    rw [TyApp.assocCovered_polyWith] at hcov
    rw [TyApp.concreteAssocsPolyRoot_polyWith] at hconc
    rw [valAliasDepthLe_polyWith] at hdepth
    have hresEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
      (TyApp.polyWith nst id tyApps cArgs trArgs) false
      (by simpa [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] using hbd)
      (by rw [TyApp.assocCovered_polyWith]; exact hcov)
    have hlistEq := TyApp.resolveList?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
      tyApps true hbd.1 hcov.1
    have htrEq := TyApp.resolveTraitArgs?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub ctx.htrLen ctx.htr trArgs hbd.2
    rw [TyApp.subst_polyWith] at hresEq
    unfold concretizesPolyApp
    cases hres : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ =>
      cases hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 with
      | error _ => exact bi_rfl
      | ok _ => rw [hres, hres2] at hresEq; simp [Except.toOption] at hresEq
    | ok rty =>
      cases hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 with
      | error _ => rw [hres, hres2] at hresEq; simp [Except.toOption] at hresEq
      | ok rty' =>
        rw [hres, hres2] at hresEq
        simp only [Except.toOption, Option.some.injEq] at hresEq; subst hresEq
        cases hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 with
        | error _ =>
          cases hlist2 : TyApp.resolveList? T pc ctx.κ_caller
              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 with
          | error _ => exact bi_rfl
          | ok _ => rw [hlist, hlist2] at hlistEq; simp [Except.toOption] at hlistEq
        | ok rTys =>
          cases hlist2 : TyApp.resolveList? T pc ctx.κ_caller
              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 with
          | error _ => rw [hlist, hlist2] at hlistEq; simp [Except.toOption] at hlistEq
          | ok rTys' =>
            rw [hlist, hlist2] at hlistEq
            simp only [Except.toOption, Option.some.injEq] at hlistEq; subst hlistEq
            cases htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs with
            | error _ =>
              cases htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) with
              | error _ => exact bi_rfl
              | ok _ => rw [htrs, htrs2] at htrEq; simp [Except.toOption] at htrEq
            | ok rTrs =>
              cases htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) with
              | error _ => rw [htrs, htrs2] at htrEq; simp [Except.toOption] at htrEq
              | ok rTrs' =>
                rw [htrs, htrs2] at htrEq
                simp only [Except.toOption, Option.some.injEq] at htrEq; subst htrEq
                cases hpty : getPolyTy? pc.bundle id with
                | error _ => exact bi_rfl
                | ok pty =>
                  dsimp only
                  cases pty with
                  | Int _ _ | Bool | Char | RawByte | Str | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ | Never
                  | Box _ _ | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
                    dsimp only; exact bi_rfl
                  | Ref mutbl _ =>
                    cases mutbl with
                    | Mutable => cases v <;> dsimp only <;> exact bi_rfl
                    | Immutable => dsimp only; exact bi_rfl
                  | PtrMetadata _ =>
                    cases rty.ty with
                    | PatternedPrim inner _ => cases inner <;> dsimp only <;> exact bi_rfl
                    | _ => dsimp only; exact bi_rfl
                  | Array elem _ =>
                    dsimp only
                    cases rty.ty with
                    | Array _ _ =>
                      cases hv : v with
                      | array vs =>
                        cases mv with
                        | Tuple mvs =>
                          dsimp only
                          rw [hv] at hdepth
                          unfold valAliasDepthLe at hdepth; rw [hpty] at hdepth; dsimp only at hdepth
                          rw [valAliasDepthLeRep_iff_all] at hdepth
                          refine Iris.BI.sep_congr bi_rfl ?_
                          have hrep : (List.replicate vs.length (TyApp.polyWith nst elem tyApps cArgs trArgs)).map
                              (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) =
                              List.replicate vs.length (TyApp.polyWith nst elem
                                (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                                (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) := by
                            simp [List.map_replicate, TyApp.subst_polyWith]
                          rw [← hrep]
                          exact concretizesList_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64
                            (List.replicate vs.length (TyApp.polyWith nst elem tyApps cArgs trArgs)) vs mvs
                            (fun x hx => by
                              rw [List.mem_replicate] at hx
                              rw [hx.2, TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
                              exact hbd)
                            (fun x hx => by
                              rw [List.mem_replicate] at hx
                              rw [hx.2, TyApp.assocCovered_polyWith]; exact hcov)
                            (fun x hx => by
                              rw [List.mem_replicate] at hx
                              rw [hx.2, TyApp.concreteAssocsPolyRoot_polyWith]; exact hconc)
                            (fun i hi hvi => by
                              simp only [List.getElem_replicate, valAliasDepthLe_polyWith]
                              exact hdepth _ (List.getElem_mem hvi))
                        | _ => exact bi_rfl
                      | _ => exact bi_rfl
                    | _ => exact bi_rfl
                  | Pattern base _ =>
                    dsimp only
                    cases hkC : kCallee with
                    | zero =>
                      unfold valAliasDepthLe at hdepth
                      rw [hpty, hkC] at hdepth; cases hdepth
                    | succ kCallee' =>
                      unfold valAliasDepthLe at hdepth
                      rw [hpty, hkC] at hdepth; dsimp only at hdepth
                      cases aliasFuel with
                      | zero => omega
                      | succ af' =>
                        dsimp only
                        refine Iris.BI.sep_congr ?_ bi_rfl
                        have ih := concretizesApp_subst_of_val_aux ctx hf af' kCallee' kMax
                          (by omega) (by omega)
                          (TyApp.polyWith nst base tyApps cArgs trArgs) v mv
                          (by rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                          (by rw [TyApp.assocCovered_polyWith]; exact hcov)
                          (by rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact hconc)
                          (by rw [valAliasDepthLe_polyWith]; exact hdepth)
                        simpa [TyApp.subst_polyWith] using ih
                  | TypeVar depth vid =>
                    dsimp only
                    split
                    · rename_i hd
                      split
                      · rename_i a harg
                        have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                          have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                          rw [TyApp.polyWith_sizeOf]; omega
                        rw [valAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty] at hdepth
                        simp only [hd, ↓reduceIte, harg] at hdepth
                        split
                        · rename_i a' harg'
                          rw [List.getElem?_map, harg, Option.map_some, Option.some.injEq] at harg'; subst harg'
                          exact concretizesApp_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 a v mv
                            (hbd.1 a (List.mem_of_getElem? harg))
                            (hcov.1 a (List.mem_of_getElem? harg))
                            (hconc.1 a (List.mem_of_getElem? harg))
                            hdepth
                        · rename_i hnone; rw [List.getElem?_map, harg] at hnone; cases hnone
                      · rename_i hnone
                        split
                        · rename_i a' harg'; rw [List.getElem?_map, hnone] at harg'; cases harg'
                        · exact bi_rfl
                    · exact bi_rfl
                  | TraitType trId assocId extraTys extraConsts extraTrs =>
                    have hgoal := concretizesPolyApp_subst_of_val_traitType ctx hf
                      aliasFuel kCallee kMax hk haf64 nst id tyApps cArgs trArgs v mv
                      hbd hcov hconc hdepth hres hres2 hlist hlist2 htrs htrs2 hpty
                      (fun af' kC' hlt hkc haf' t' htBd htCov htConc htDepth =>
                        concretizesApp_subst_of_val_aux ctx hf af' kC' kMax hkc haf' t' v mv
                          htBd htCov htConc htDepth)
                    unfold concretizesPolyApp at hgoal
                    rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty] at hgoal
                    exact hgoal
                  | Adt declId tArgs cArgs' trArgs' =>
                    have hgoal := concretizesPolyApp_subst_of_val_adt ctx
                      aliasFuel kCallee kMax kArg hk haf64 nst id tyApps cArgs trArgs v mv
                      hbd hcov hconc hdepth hres hres2 hlist hlist2 htrs htrs2 hpty
                      (fun af' kC' hlt hkc haf' t' htBd htCov htConc htDepth =>
                        concretizesApp_subst_of_val_aux ctx hf af' kC' kMax hkc haf' t' v mv
                          htBd htCov htConc htDepth)
                      (fun ts vs' mvs' _ htsBd htsCov htsConc _ htsDepth =>
                        concretizesList_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 ts vs' mvs'
                          htsBd htsCov htsConc htsDepth)
                    unfold concretizesPolyApp at hgoal
                    rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty] at hgoal
                    exact hgoal
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      (try rw [hv])
      try simp only [LLBCVal.array.sizeOf_spec]
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)

  theorem concretizesApp_subst_of_val_aux
      {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
      (aliasFuel kCallee kMax : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
      (t : TyApp) (v : LLBCVal) (mv : MrValue)
      (hbd : t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : t.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : t.ConcreteAssocsPolyRoot)
      (hdepth : valAliasDepthLe pc.bundle t kCallee kMax v = true) :
      concretizesApp ctx.κ_callee t v mv aliasFuel ⊣⊢@{IProp GF}
        concretizesApp ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) v mv aliasFuel := by
    match t with
    | .base i =>
      have hi : i < ctx.κ_callee.tyArgs.length := by simpa [TyApp.inBounds] using hbd
      have hi' : i < ctx.tySub.length := by have := ctx.htyLen; omega
      have h1 : ctx.κ_callee.tyArgs[i]? = some ctx.κ_callee.tyArgs[i] := List.getElem?_eq_getElem hi
      have h2 : ctx.tySub[i]? = some ctx.tySub[i] := List.getElem?_eq_getElem hi'
      rw [TyApp.subst, h2, Option.getD_some]
      conv => lhs; unfold concretizesApp; rw [h1]; dsimp only
      exact (hf.htyPreds i ctx.κ_callee.tyArgs[i] ctx.tySub[i] aliasFuel (by omega) haf64 h1 h2).concretizes_iff v mv
    | .assoc c a =>
      have hc : c < ctx.κ_callee.traitArgs.length := by simpa [TyApp.inBounds] using hbd
      have hcov' : ctx.assocSub c a ≠ none ∨ (∃ c', ctx.trSub[c]? = some (.clause c')) := by
        simpa [TyApp.assocCovered_assoc] using hcov
      have hspec := hf.hassocPreds c a hc
      unfold TyApp.subst
      cases ha : ctx.assocSub c a with
      | some a' =>
        rw [ha] at hspec
        obtain ⟨I, hI, heqv⟩ := hspec
        dsimp only
        conv => lhs; unfold concretizesApp; rw [hI]; dsimp only
        exact (heqv aliasFuel (by omega) haf64).concretizes_iff v mv
      | none =>
        rw [ha] at hspec hcov'
        rcases hcov' with hne | ⟨c', hc'⟩
        · exact absurd rfl hne
        · rw [hc'] at hspec ⊢
          dsimp only
          unfold concretizesApp
          rw [hspec]
          exact bi_rfl
    | .poly id tyApps cArgs trArgs =>
      rw [TyApp.subst_poly, concretizesApp_poly, concretizesApp_poly]
      exact concretizesPolyApp_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64
        true id tyApps cArgs trArgs v mv hbd hcov hconc hdepth
    | .polyNoTrees id tyApps cArgs trArgs =>
      rw [TyApp.subst_polyNoTrees, concretizesApp_polyNoTrees, concretizesApp_polyNoTrees]
      exact concretizesPolyApp_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64
        false id tyApps cArgs trArgs v mv hbd hcov hconc hdepth
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  theorem concretizesList_subst_of_val_aux
      {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
      (aliasFuel kCallee kMax : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
      (ts : List TyApp) (vs : List LLBCVal) (mvs : List MrValue)
      (hbd : ∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : ∀ t ∈ ts, t.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : ∀ t ∈ ts, t.ConcreteAssocsPolyRoot)
      (hdepth : ∀ (i : Nat) (hi : i < ts.length) (hvi : i < vs.length),
        valAliasDepthLe pc.bundle (ts[i]'hi) kCallee kMax (vs[i]'hvi) = true) :
      concretizesList ctx.κ_callee aliasFuel ts vs mvs ⊣⊢@{IProp GF}
        concretizesList ctx.κ_caller aliasFuel
          (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) vs mvs := by
    cases ts with
    | nil => cases vs <;> cases mvs <;> unfold concretizesList <;> exact bi_rfl
    | cons t ts' =>
      cases hvs : vs with
      | nil => unfold concretizesList; exact bi_rfl
      | cons v vs' =>
        cases mvs with
        | nil => unfold concretizesList; exact bi_rfl
        | cons mv mvs' =>
          simp only [List.map_cons, concretizesList]
          refine Iris.BI.sep_congr ?_ ?_
          · exact concretizesApp_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 t v mv
              (hbd t (by simp)) (hcov t (by simp)) (hconc t (by simp))
              (by simpa [hvs] using hdepth 0 (Nat.zero_lt_succ _) (by rw [hvs]; exact Nat.zero_lt_succ _))
          · exact concretizesList_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 ts' vs' mvs'
              (fun y hy => hbd y (List.mem_cons_of_mem _ hy))
              (fun y hy => hcov y (List.mem_cons_of_mem _ hy))
              (fun y hy => hconc y (List.mem_cons_of_mem _ hy))
              (fun i hi hvi => by
                simpa [hvs] using hdepth (i + 1) (Nat.succ_lt_succ hi)
                  (by rw [hvs]; exact Nat.succ_lt_succ hvi))
  termination_by (sizeOf vs, aliasFuel, 0, 0)
  decreasing_by
    all_goals
      (try rw [hvs])
      apply Prod.Lex.left; simp_wf; omega
end

theorem concretizesApp_subst_of_val
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
    (kCallee kMax : Nat) (hk : kCallee + kArg ≤ 64)
    (t : TyApp) (v : LLBCVal) (mv : MrValue)
    (hbd : t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
    (hcov : t.AssocCovered ctx.trSub ctx.assocSub)
    (hconc : t.ConcreteAssocsPolyRoot)
    (hdepth : valAliasDepthLe pc.bundle t kCallee kMax v = true) :
    concretizesApp ctx.κ_callee t v mv 64 ⊣⊢@{IProp GF}
      concretizesApp ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) v mv 64 :=
  concretizesApp_subst_of_val_aux ctx hf 64 kCallee kMax hk (Nat.le_refl 64)
    t v mv hbd hcov hconc hdepth

theorem concretizesPoly_subst_of_val
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
    (kCallee kMax : Nat) (hk : kCallee + kArg ≤ 64)
    (pty : PolyTyId) (v : LLBCVal) (mv : MrValue)
    (hdepth : valAliasDepthLe pc.bundle (TyApp.ofPoly ctx.κ_callee pty) kCallee kMax v = true) :
    concretizesPoly ctx.κ_callee pty v mv ⊣⊢@{IProp GF}
      concretizesApp ctx.κ_caller
        (.poly pty ctx.tySub ctx.κ_callee.constArgs ctx.trSub) v mv 64 := by
  have heq := concretizesApp_subst_of_val ctx hf kCallee kMax hk
    (TyApp.ofPoly ctx.κ_callee pty) v mv
    (TyApp.inBounds_ofPoly ctx.κ_callee pty)
    (TyApp.assocCovered_ofPoly ctx.κ_callee pty ctx.trSub ctx.assocSub)
    (TyApp.concreteAssocsPolyRoot_ofPoly ctx.κ_callee pty)
    hdepth
  rw [TyApp.ofPoly_subst ctx.κ_callee ctx.tySub ctx.cSub ctx.trSub ctx.assocSub
    ctx.htyLen ctx.htrLen pty] at heq
  unfold concretizesPoly
  exact heq

end ConcretizesSubstByVal

end Aeneas.HiRel
