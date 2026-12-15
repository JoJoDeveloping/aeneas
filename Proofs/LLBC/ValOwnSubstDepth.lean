import Proofs.LLBC.ValOwnAliasFuel

/-!
# Extended Alias-Depth Bound for `evalTyAppPreds` (`LLBC/ValOwnSubstDepth.lean`)

`TyApp.evalAliasDepthLe` extends `TyApp.aliasDepthLe` across `.Ref .Mutable`, `.Box`,
`adt.isBox`, and contractive `sem.adtEnv` entries, where `evalOwnNoAddr` / `evalOwnPlace` /
`evalShrPlace` reset `aliasFuel` to `64`. Consumed by the substitution transport in
`ValOwnSubstCore.lean`.
-/
namespace LLBC

local stepindex Nat

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly

/-! ## Extended Depth Bound for `evalTyAppPreds` (`TyApp.evalAliasDepthLe`) -/

section EvalAliasDepthSection

/-- Extended syntactic alias-depth and structural-fuel bound for `evalTyAppPreds`
    (`evalOwnNoAddr`, `evalOwnPlace`, `evalShrPlace`). Extends `TyApp.aliasDepthLe` by also
    recursing (via `structFuel`) into `.Ref .Mutable`, `.Box`, `adt.isBox`, and contractive
    custom `sem.adtEnv` entries where the `eval*` interpretations reset `aliasFuel` to `64`.

    **Known scope exclusion:** Because every pointer/field-crossing arm decrements `structFuel`
    and returns `false` at `structFuel = 0`, `evalAliasDepthLe` returns `false` (for all `k`
    and `structFuel`) on callee signature types containing a generic ADT that recurses through
    `Box` or `&mut` without a custom `sem.adtEnv` entry (e.g. `enum List<T> { Nil, Cons(T, Box<List<T>>) }`
    in `fn list_nth_mut<T>(l: &mut List<T>, ...)`). Shared references `&List<T>`, raw pointers,
    and concrete `List<u32>` passed as a caller type argument (`TyApp.aliasDepthLe`) are supported. -/
def TyApp.evalAliasDepthLe (bundle : PolyBundle) (t : TyApp) (k : Nat)
    (adtIsContractive? : Nat → Option Bool := fun _ => none)
    (structFuel : Nat := 64) : Bool :=
  match t with
  | .base _ => true
  | .assoc _ _ => true
  | .poly id tyApps cArgs trArgs
  | .polyNoTrees id tyApps cArgs trArgs =>
    match getPolyTy? bundle id with
    | .ok (.Pattern baseId _) =>
      match k with
      | 0 => false
      | k' + 1 => evalAliasDepthLe bundle (.poly baseId tyApps cArgs trArgs) k' adtIsContractive? structFuel
    | .ok (.TypeVar depth vid) =>
      if depth == 0 then
        match harg : tyApps[vid]? with
        | some a =>
          have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
          evalAliasDepthLe bundle a k adtIsContractive? structFuel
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
              | some (_, a0) => evalAliasDepthLe bundle a0 k' adtIsContractive? structFuel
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
              evalAliasDepthLe bundle
                (.poly assocPolyTy ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                  [] subTrs)
                k' adtIsContractive? structFuel
            | none => true
          | .error _ => true
        | _ => true
    | .ok (.Array elem _) =>
      match structFuel with
      | 0 => false
      | sf' + 1 =>
        evalAliasDepthLe bundle (.poly elem tyApps cArgs trArgs) k adtIsContractive? sf'
    | .ok (.Ref .Mutable inner) =>
      match structFuel with
      | 0 => false
      | sf' + 1 =>
        evalAliasDepthLe bundle (.poly inner tyApps cArgs trArgs) k adtIsContractive? sf'
    | .ok (.Box inner _) =>
      match structFuel with
      | 0 => false
      | sf' + 1 =>
        evalAliasDepthLe bundle (.poly inner tyApps cArgs trArgs) k adtIsContractive? sf'
    | .ok (.Adt declId tArgs _ trArgs') =>
      match findAdt? bundle declId with
      | .ok adt =>
        let subApps := tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)
        let subTrs := trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)
        match adt.kind with
        | .Alias inner =>
          match k with
          | 0 => false
          | k' + 1 =>
            evalAliasDepthLe bundle (.poly inner subApps [] subTrs) k' adtIsContractive? structFuel
        | _ =>
          match adtIsContractive? declId with
          | some true =>
            match structFuel with
            | 0 => false
            | sf' + 1 =>
              subApps.all (fun s => evalAliasDepthLe bundle s k adtIsContractive? sf')
          | some false =>
            match k with
            | 0 => false
            | k' + 1 =>
              subApps.all (fun s => evalAliasDepthLe bundle s k' adtIsContractive? structFuel)
          | none =>
            if adt.isBox then
              match tArgs[0]? with
              | some inner =>
                match structFuel with
                | 0 => false
                | sf' + 1 =>
                  evalAliasDepthLe bundle (.poly inner tyApps cArgs trArgs) k adtIsContractive? sf'
              | none => true
            else if adt.isUnsafeCell || adt.isUnsafePinned then true
            else
              match adt.kind with
              | .Struct fields =>
                match structFuel with
                | 0 => false
                | sf' + 1 =>
                  fields.all (fun fid =>
                    evalAliasDepthLe bundle (.poly fid subApps [] subTrs) k adtIsContractive? sf')
              | .Enum variants =>
                match structFuel with
                | 0 => false
                | sf' + 1 =>
                  variants.all (fun (_, _, vFields) =>
                    vFields.all (fun fid =>
                      evalAliasDepthLe bundle (.poly fid subApps [] subTrs) k adtIsContractive? sf'))
              | _ => true
      | .error _ => true
    | _ => true
termination_by (k, structFuel, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; change _ < _;
        (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.polyNoTrees.sizeOf_spec]); omega)

@[simp] theorem TyApp.evalAliasDepthLe_base (bundle : PolyBundle) (i k : Nat)
    (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) :
    TyApp.evalAliasDepthLe bundle (.base i) k adtIsContractive? structFuel = true := by
  unfold TyApp.evalAliasDepthLe; rfl

@[simp] theorem TyApp.evalAliasDepthLe_assoc (bundle : PolyBundle) (c aid k : Nat)
    (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) :
    TyApp.evalAliasDepthLe bundle (.assoc c aid) k adtIsContractive? structFuel = true := by
  unfold TyApp.evalAliasDepthLe; rfl

theorem TyApp.evalAliasDepthLe_typeVar (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtIsContractive? : Nat → Option Bool) (structFuel : Nat)
    (depth vid : Nat) (hpty : getPolyTy? bundle id = .ok (.TypeVar depth vid)) :
    TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtIsContractive? structFuel =
      if depth == 0 then
        match tyApps[vid]? with
        | some a => TyApp.evalAliasDepthLe bundle a k adtIsContractive? structFuel
        | none => true
      else true := by
  conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
  dsimp only; split
  · split <;> rename_i harg <;> simp [harg]
  · rfl

theorem TyApp.evalAliasDepthLe_polyNoTrees (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) :
    TyApp.evalAliasDepthLe bundle (.polyNoTrees id tyApps cArgs trArgs) k adtIsContractive? structFuel =
      TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtIsContractive? structFuel := by
  unfold TyApp.evalAliasDepthLe; rfl

theorem TyApp.evalAliasDepthLe_polyWith (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) :
    TyApp.evalAliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtIsContractive? structFuel =
      TyApp.evalAliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtIsContractive? structFuel := by
  cases nst
  · exact TyApp.evalAliasDepthLe_polyNoTrees bundle id tyApps cArgs trArgs k adtIsContractive? structFuel
  · rfl

@[simp] theorem TyApp.evalAliasDepthLe_withNst (bundle : PolyBundle) (nst : Bool) (t : TyApp)
    (k : Nat) (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) :
    TyApp.evalAliasDepthLe bundle (t.withNst nst) k adtIsContractive? structFuel =
      TyApp.evalAliasDepthLe bundle t k adtIsContractive? structFuel := by
  cases t with
  | base _ | assoc _ _ => cases nst <;> rfl
  | poly id ts cs trs | polyNoTrees id ts cs trs =>
    cases nst <;> simp [TyApp.withNst, TyApp.evalAliasDepthLe_polyNoTrees]

theorem TyApp.evalAliasDepthLe_implies_aliasDepthLe (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) :
    ∀ (k structFuel : Nat) (t : TyApp),
      TyApp.evalAliasDepthLe bundle t k adtIsContractive? structFuel = true →
      TyApp.aliasDepthLe bundle t k adtIsContractive? structFuel = true
  | _, _, .base _, _ => by simp
  | _, _, .assoc _ _, _ => by simp
  | k, sf, .poly id tyApps cArgs trArgs, h
  | k, sf, .polyNoTrees id tyApps cArgs trArgs, h => by
    try rw [TyApp.evalAliasDepthLe_polyNoTrees] at h
    try rw [TyApp.aliasDepthLe_polyNoTrees]
    cases hpty : getPolyTy? bundle id with
    | error _ => unfold TyApp.aliasDepthLe; rw [hpty]
    | ok pty =>
      cases pty with
      | Pattern baseId _ =>
        cases k with
        | zero => unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; cases h
        | succ k' =>
          unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; dsimp only at h
          unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only
          exact evalAliasDepthLe_implies_aliasDepthLe bundle adtIsContractive? k' sf _ h
      | TypeVar depth vid =>
        rw [TyApp.evalAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty] at h
        rw [TyApp.aliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty]
        by_cases hd : (depth == 0) = true
        · simp only [hd, ↓reduceIte] at h ⊢
          cases harg : tyApps[vid]? with
          | none => rfl
          | some a =>
            rw [harg] at h
            have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
            exact evalAliasDepthLe_implies_aliasDepthLe bundle adtIsContractive? k sf a h
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        cases k with
        | zero => unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; cases h
        | succ k' =>
          unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; dsimp only at h
          unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only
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
                      exact evalAliasDepthLe_implies_aliasDepthLe bundle adtIsContractive? k' sf p.2 h
              · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            | TraitImpl implId _ tArgs _ trArgs' =>
              dsimp only at h ⊢
              cases hfi : findTraitImpl? bundle implId with
              | error _ => rfl
              | ok timpl =>
                rw [hfi] at h; dsimp only at h ⊢
                cases hf : timpl.types.find? (·.1 == assocId) with
                | none => rfl
                | some p =>
                  rw [hf] at h
                  exact evalAliasDepthLe_implies_aliasDepthLe bundle adtIsContractive? k' sf _ h
            | _ => rfl
      | Array elem _ =>
        cases sf with
        | zero => unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; cases h
        | succ sf' =>
          unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; dsimp only at h
          unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only
          exact evalAliasDepthLe_implies_aliasDepthLe bundle adtIsContractive? k sf' _ h
      | Adt declId tArgs _ trArgs' =>
        unfold TyApp.evalAliasDepthLe at h; rw [hpty] at h; dsimp only at h
        unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only
        cases hadt : findAdt? bundle declId with
        | error _ => rfl
        | ok adt =>
          rw [hadt] at h; dsimp only at h ⊢
          cases hkind : adt.kind with
          | Alias inner =>
            rw [hkind] at h
            cases k with
            | zero => cases h
            | succ k' =>
              dsimp only at h ⊢
              exact evalAliasDepthLe_implies_aliasDepthLe bundle adtIsContractive? k' sf _ h
          | Struct fields =>
            rw [hkind] at h; dsimp only at h ⊢
            cases hac : adtIsContractive? declId with
            | some b =>
              rw [hac] at h
              cases b with
              | true => rfl
              | false =>
                cases k with
                | zero => cases h
                | succ k' =>
                  dsimp only at h ⊢
                  rw [List.all_eq_true] at h ⊢
                  intro s hs
                  exact evalAliasDepthLe_implies_aliasDepthLe bundle adtIsContractive? k' sf s (h s hs)
            | none =>
              rw [hac] at h; dsimp only at h ⊢
              by_cases hbox : adt.isBox
              · simp [hbox]
              · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
                · simp [hboxf, hucp]
                · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                  simp only [hboxf, Bool.false_eq_true, ↓reduceIte, hucpf] at h
                  have hucf : adt.isUnsafeCell = false := (Bool.or_eq_false_iff.mp hucpf).1
                  have hupf : adt.isUnsafePinned = false := (Bool.or_eq_false_iff.mp hucpf).2
                  simp only [hboxf, hucf, hupf, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                  cases sf with
                  | zero => cases h
                  | succ sf' =>
                    dsimp only at h ⊢
                    rw [List.all_eq_true] at h ⊢
                    intro fid hfid
                    exact evalAliasDepthLe_implies_aliasDepthLe bundle adtIsContractive? k sf' _ (h fid hfid)
          | Enum variants =>
            rw [hkind] at h; dsimp only at h ⊢
            cases hac : adtIsContractive? declId with
            | some b =>
              rw [hac] at h
              cases b with
              | true => rfl
              | false =>
                cases k with
                | zero => cases h
                | succ k' =>
                  dsimp only at h ⊢
                  rw [List.all_eq_true] at h ⊢
                  intro s hs
                  exact evalAliasDepthLe_implies_aliasDepthLe bundle adtIsContractive? k' sf s (h s hs)
            | none =>
              rw [hac] at h; dsimp only at h ⊢
              by_cases hbox : adt.isBox
              · simp [hbox]
              · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
                · simp [hboxf, hucp]
                · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                  simp only [hboxf, Bool.false_eq_true, ↓reduceIte, hucpf] at h
                  have hucf : adt.isUnsafeCell = false := (Bool.or_eq_false_iff.mp hucpf).1
                  have hupf : adt.isUnsafePinned = false := (Bool.or_eq_false_iff.mp hucpf).2
                  simp only [hboxf, hucf, hupf, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                  cases sf with
                  | zero => cases h
                  | succ sf' =>
                    dsimp only at h ⊢
                    rw [List.all_eq_true] at h ⊢
                    intro var hvar
                    rcases var with ⟨vn, vd, vFields⟩
                    rw [List.all_eq_true]
                    intro fid hfid
                    have hvar' := List.all_eq_true.mp (h (vn, vd, vFields) hvar) fid hfid
                    exact evalAliasDepthLe_implies_aliasDepthLe bundle adtIsContractive? k sf' _ hvar'
          | Union _ | Opaque =>
            rw [hkind] at h; dsimp only at h ⊢
            cases hac : adtIsContractive? declId with
            | some b =>
              rw [hac] at h
              cases b with
              | true => rfl
              | false =>
                cases k with
                | zero => cases h
                | succ k' =>
                  dsimp only at h ⊢
                  rw [List.all_eq_true] at h ⊢
                  intro s hs
                  exact evalAliasDepthLe_implies_aliasDepthLe bundle adtIsContractive? k' sf s (h s hs)
            | none => dsimp only; split <;> rfl
      | Int _ _ | Bool | Char | RawByte | Str | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ | Never
      | PtrMetadata _ | Ref _ _ | Box _ _
      | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
        unfold TyApp.aliasDepthLe; rw [hpty]
termination_by k sf t _ => (k, sf, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; change _ < _;
        (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.polyNoTrees.sizeOf_spec]); omega)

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

theorem TyApp.evalAliasDepthLe_stripMeta (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) :
    ∀ (k structFuel : Nat) (t : TyApp),
      TyApp.evalAliasDepthLe bundle t k adtIsContractive? structFuel =
        TyApp.evalAliasDepthLe bundle t.stripMeta k adtIsContractive? structFuel
  | _, _, .base _ => by unfold TyApp.evalAliasDepthLe; rfl
  | _, _, .assoc _ _ => by unfold TyApp.evalAliasDepthLe; rfl
  | k, sf, .poly id tyApps cArgs trArgs
  | k, sf, .polyNoTrees id tyApps cArgs trArgs => by
    first
    | rw [TyApp.stripMeta_poly]
    | (rw [TyApp.evalAliasDepthLe_polyNoTrees, TyApp.stripMeta_polyNoTrees])
    cases hpty : getPolyTy? bundle id with
    | error _ => unfold TyApp.evalAliasDepthLe; rw [hpty]
    | ok pty =>
      cases pty with
      | Pattern baseId _ =>
        cases k with
        | zero =>
          conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
        | succ k' =>
          conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
          simpa [TyApp.stripMeta_poly] using
            evalAliasDepthLe_stripMeta bundle adtIsContractive? k' sf (.poly baseId tyApps cArgs trArgs)
      | TypeVar depth vid =>
        rw [TyApp.evalAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty,
          TyApp.evalAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty]
        by_cases hd : (depth == 0) = true
        · simp only [hd, ↓reduceIte, List.getElem?_map]
          cases harg : tyApps[vid]? with
          | none => rfl
          | some a =>
            have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
            exact evalAliasDepthLe_stripMeta bundle adtIsContractive? k sf a
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        cases k with
        | zero =>
          conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
        | succ k' =>
          conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only
          conv => rhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only
          cases getTraitRefDef? bundle trId with
          | error _ => rfl
          | ok trd =>
            cases trd with
            | Clause depth c _ =>
              by_cases hc : (depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty) = true
              · simp only [hc, ↓reduceIte, List.getElem?_map]
                cases hta : trArgs[c]? with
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
                    | some p => exact evalAliasDepthLe_stripMeta bundle adtIsContractive? k' sf p.2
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
                  have h1 := evalAliasDepthLe_stripMeta bundle adtIsContractive? k' sf
                    (.poly p.2 ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                      [] ((trArgs' ++ extraTrs).map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
                  have h2 := evalAliasDepthLe_stripMeta bundle adtIsContractive? k' sf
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
        cases sf with
        | zero =>
          conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
        | succ sf' =>
          conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
          simpa [TyApp.stripMeta_poly] using
            evalAliasDepthLe_stripMeta bundle adtIsContractive? k sf' (.poly elem tyApps cArgs trArgs)
      | Ref mutbl inner =>
        cases mutbl with
        | Immutable =>
          conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
        | Mutable =>
          cases sf with
          | zero =>
            conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
            conv => rhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
          | succ sf' =>
            conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
            conv => rhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
            simpa [TyApp.stripMeta_poly] using
              evalAliasDepthLe_stripMeta bundle adtIsContractive? k sf' (.poly inner tyApps cArgs trArgs)
      | Box inner _ =>
        cases sf with
        | zero =>
          conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
        | succ sf' =>
          conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
          simpa [TyApp.stripMeta_poly] using
            evalAliasDepthLe_stripMeta bundle adtIsContractive? k sf' (.poly inner tyApps cArgs trArgs)
      | Adt declId tArgs _ trArgs' =>
        conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only
        conv => rhs; unfold TyApp.evalAliasDepthLe; rw [hpty]; dsimp only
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
              have h1 := evalAliasDepthLe_stripMeta bundle adtIsContractive? k' sf
                (.poly inner (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                  [] (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
              have h2 := evalAliasDepthLe_stripMeta bundle adtIsContractive? k' sf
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
            cases adtIsContractive? declId with
            | some b =>
              cases b with
              | true =>
                cases sf with
                | zero => rfl
                | succ sf' =>
                  dsimp only; simp only [List.all_map]
                  congr 1; funext tid; dsimp only [Function.comp_def]
                  simpa [TyApp.stripMeta_poly] using
                    evalAliasDepthLe_stripMeta bundle adtIsContractive? k sf' (.poly tid tyApps cArgs trArgs)
              | false =>
                cases k with
                | zero => rfl
                | succ k' =>
                  dsimp only; simp only [List.all_map]
                  congr 1; funext tid; dsimp only [Function.comp_def]
                  simpa [TyApp.stripMeta_poly] using
                    evalAliasDepthLe_stripMeta bundle adtIsContractive? k' sf (.poly tid tyApps cArgs trArgs)
            | none =>
              dsimp only
              by_cases hbox : adt.isBox
              · simp only [hbox, ↓reduceIte]
                cases tArgs[0]? with
                | none => rfl
                | some inner =>
                  cases sf with
                  | zero => rfl
                  | succ sf' =>
                    dsimp only
                    simpa [TyApp.stripMeta_poly] using
                      evalAliasDepthLe_stripMeta bundle adtIsContractive? k sf' (.poly inner tyApps cArgs trArgs)
              · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                simp only [hboxf, Bool.false_eq_true, ↓reduceIte]
                by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
                · simp only [hucp, ↓reduceIte]
                · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                  simp only [hucpf, Bool.false_eq_true, ↓reduceIte]
                  cases sf with
                  | zero => rfl
                  | succ sf' =>
                    dsimp only
                    congr 1; funext fid
                    have h1 := evalAliasDepthLe_stripMeta bundle adtIsContractive? k sf'
                      (.poly fid (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                        [] (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
                    have h2 := evalAliasDepthLe_stripMeta bundle adtIsContractive? k sf'
                      (.poly fid (tArgs.map fun tid =>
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
          | Enum variants =>
            dsimp only
            cases adtIsContractive? declId with
            | some b =>
              cases b with
              | true =>
                cases sf with
                | zero => rfl
                | succ sf' =>
                  dsimp only; simp only [List.all_map]
                  congr 1; funext tid; dsimp only [Function.comp_def]
                  simpa [TyApp.stripMeta_poly] using
                    evalAliasDepthLe_stripMeta bundle adtIsContractive? k sf' (.poly tid tyApps cArgs trArgs)
              | false =>
                cases k with
                | zero => rfl
                | succ k' =>
                  dsimp only; simp only [List.all_map]
                  congr 1; funext tid; dsimp only [Function.comp_def]
                  simpa [TyApp.stripMeta_poly] using
                    evalAliasDepthLe_stripMeta bundle adtIsContractive? k' sf (.poly tid tyApps cArgs trArgs)
            | none =>
              dsimp only
              by_cases hbox : adt.isBox
              · simp only [hbox, ↓reduceIte]
                cases tArgs[0]? with
                | none => rfl
                | some inner =>
                  cases sf with
                  | zero => rfl
                  | succ sf' =>
                    dsimp only
                    simpa [TyApp.stripMeta_poly] using
                      evalAliasDepthLe_stripMeta bundle adtIsContractive? k sf' (.poly inner tyApps cArgs trArgs)
              · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                simp only [hboxf, Bool.false_eq_true, ↓reduceIte]
                by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
                · simp only [hucp, ↓reduceIte]
                · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
                  simp only [hucpf, Bool.false_eq_true, ↓reduceIte]
                  cases sf with
                  | zero => rfl
                  | succ sf' =>
                    dsimp only
                    congr 1; funext x; rcases x with ⟨_, _, vFields⟩; dsimp only
                    congr 1; funext fid
                    have h1 := evalAliasDepthLe_stripMeta bundle adtIsContractive? k sf'
                      (.poly fid (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                        [] (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
                    have h2 := evalAliasDepthLe_stripMeta bundle adtIsContractive? k sf'
                      (.poly fid (tArgs.map fun tid =>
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
          | Union _ | Opaque =>
            dsimp only
            cases adtIsContractive? declId with
            | some b =>
              cases b with
              | true =>
                cases sf with
                | zero => rfl
                | succ sf' =>
                  dsimp only; simp only [List.all_map]
                  congr 1; funext tid; dsimp only [Function.comp_def]
                  simpa [TyApp.stripMeta_poly] using
                    evalAliasDepthLe_stripMeta bundle adtIsContractive? k sf' (.poly tid tyApps cArgs trArgs)
              | false =>
                cases k with
                | zero => rfl
                | succ k' =>
                  dsimp only; simp only [List.all_map]
                  congr 1; funext tid; dsimp only [Function.comp_def]
                  simpa [TyApp.stripMeta_poly] using
                    evalAliasDepthLe_stripMeta bundle adtIsContractive? k' sf (.poly tid tyApps cArgs trArgs)
            | none =>
              dsimp only
              by_cases hbox : adt.isBox
              · simp only [hbox, ↓reduceIte]
                cases tArgs[0]? with
                | none => rfl
                | some inner =>
                  cases sf with
                  | zero => rfl
                  | succ sf' =>
                    dsimp only
                    simpa [TyApp.stripMeta_poly] using
                      evalAliasDepthLe_stripMeta bundle adtIsContractive? k sf' (.poly inner tyApps cArgs trArgs)
              · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                simp only [hboxf, Bool.false_eq_true, ↓reduceIte]
      | Int _ _ | Bool | Char | RawByte | Str | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ | Never
      | PtrMetadata _
      | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
        conv => lhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
        conv => rhs; unfold TyApp.evalAliasDepthLe; rw [hpty]
termination_by k sf t => (k, sf, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; change _ < _;
        (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.polyNoTrees.sizeOf_spec]); omega)

theorem TyApp.evalAliasDepthLe_congr_shape (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) (k structFuel : Nat)
    {t₁ t₂ : TyApp} (h : t₁.stripMeta = t₂.stripMeta) :
    TyApp.evalAliasDepthLe bundle t₁ k adtIsContractive? structFuel =
      TyApp.evalAliasDepthLe bundle t₂ k adtIsContractive? structFuel := by
  rw [TyApp.evalAliasDepthLe_stripMeta, h, ← TyApp.evalAliasDepthLe_stripMeta]

theorem TyApp.evalAliasDepthLe_adt_member_eq {T : Type} [Target T]
    (bundle : PolyBundle) (env : MonoEnv) (adt : PolyAdtDecl) (fid : PolyTyId)
    (tArgs : List PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (cArgs' : List PolyConst) (trArgs' : List TraitRefId)
    (mConsts' : List Int) (rTraits' : List ResolvedTraitRef)
    (k : Nat) (adtIsContractive? : Nat → Option Bool) (structFuel : Nat)
    (nst₁ nst₂ : Bool)
    (hct : resolveConstsAndTraits T bundle env cArgs' trArgs' 63 = .ok (mConsts', rTraits')) :
    TyApp.evalAliasDepthLe bundle
      (TyApp.polyWith nst₁ fid (mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs nst₂)
        mConsts' (buildTraitArgs bundle tyApps cArgs trArgs trArgs' rTraits'))
      k adtIsContractive? structFuel =
    TyApp.evalAliasDepthLe bundle
      (.poly fid (tArgs.map fun tid => .poly tid tyApps cArgs trArgs) []
        (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
      k adtIsContractive? structFuel := by
  obtain ⟨hlen, hinv⟩ := resolveConstsAndTraits_traitRefs_inv hct
  have htr := buildTraitArgs_stripMeta_eq_synth (T := T) bundle env tyApps cArgs trArgs
    trArgs' rTraits' 63 hlen hinv
  have hsub := TyApp.stripMeta_mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs nst₂
  apply TyApp.evalAliasDepthLe_congr_shape
  simp only [TyApp.stripMeta_polyWith, TyApp.stripMeta_poly, List.map_map] at htr hsub ⊢
  rw [hsub, htr]

theorem TyApp.evalAliasDepthLe_mem_mkAdtSubApps (bundle : PolyBundle)
    (adt : PolyAdtDecl) (tArgs : List PolyTyId) (tyApps : List TyApp)
    (cArgs : List Int) (trArgs : List (TraitArg TyApp)) (k : Nat)
    (adtIsContractive? : Nat → Option Bool) (sf : Nat) (nst : Bool := true)
    (hall : ∀ s ∈ tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs,
      TyApp.evalAliasDepthLe bundle s k adtIsContractive? sf = true) :
    ∀ s ∈ mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs nst,
      TyApp.evalAliasDepthLe bundle s k adtIsContractive? sf = true := by
  intro s hs
  rw [List.mem_iff_getElem] at hs
  rcases hs with ⟨i, hi, rfl⟩
  have hi_t : i < tArgs.length := by simpa [mkAdtSubApps] using hi
  have hmem := hall (.poly tArgs[i] tyApps cArgs trArgs)
    (List.mem_map_of_mem (List.getElem_mem hi_t))
  simp only [mkAdtSubApps, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
    TyApp.evalAliasDepthLe_polyWith]
  exact hmem

end EvalAliasDepthSection

end LLBC
