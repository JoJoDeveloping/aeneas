/-
  Zero-Step Share/Unshare Predicates (`LLBC/ValShareSteps.lean`).

  `ValShare` share/unshare are step-indexed (`|={E}[∅]▷=>^[n] |={E}=> …`), and no WP-level rule
  eliminates `step_fupdN`. The plain-fupd forms of the share/unshare-based rules (in `Reorg`,
  `ExprValWP`, and `CallWP`) therefore require the step count to be `0`. This module provides the
  context-level predicate `InstCtx.ShareStepsZero` (every semantic interpretation reachable from the
  instantiation context has zero share/unshare steps) and the lemmas deriving
  `shareStepsApp`/`unshareStepsApp`/`shareStepsPoly`/`unshareStepsPoly = 0` from it.
  Split out of `Reorg.lean` so that `CallWP` can state `buildCalleeInstCtx_shareStepsZero`.
-/
import Proofs.LLBC.ValShare

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly

/-! ## Section 0: Zero-Step Predicates (`InstCtx.ShareStepsZero`) & Step-Indexed Helpers -/

section ShareStepsZero

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Every semantic interpretation reachable from `κ` (via `.base` type arguments or `.assoc`
    associated-type interpretations) has `shareSteps v = 0` and `unshareSteps v = 0` for all `v`. -/
def InstCtx.ShareStepsZero (κ : InstCtx T GF pc sem) : Prop :=
  (∀ (i : Nat) (I : SemTyInterp T GF pc), κ.tyArgs[i]? = some I →
    ∀ v, I.shareSteps v = 0 ∧ I.unshareSteps v = 0) ∧
  (∀ (c a : Nat) (I : SemTyInterp T GF pc),
    (κ.traitArgs[c]?.bind (fun s => s.assocSem a)) = some I →
    ∀ v, I.shareSteps v = 0 ∧ I.unshareSteps v = 0)

/-- The empty instantiation context vacuously satisfies `InstCtx.ShareStepsZero`. -/
theorem InstCtx.empty_shareStepsZero :
    (InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := sem)).ShareStepsZero := by
  refine ⟨fun i I h => ?_, fun c a I h => ?_⟩ <;> simp [InstCtx.empty] at h

mutual
  private theorem shareStepsPolyApp_eq_zero (κ : InstCtx T GF pc sem) (hz : κ.ShareStepsZero)
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp)) (v : LLBCVal) (aliasFuel : Nat) :
      shareStepsPolyApp κ nst id tyApps cArgs trArgs v aliasFuel = 0 := by
    rw [shareStepsPolyApp.eq_def]
    cases TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ => rfl
    | ok rty =>
      cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => rfl
      | ok rTys =>
        cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => rfl
        | ok rTrs =>
          cases getPolyTy? pc.bundle id with
          | error _ => rfl
          | ok pty =>
            dsimp only
            cases pty with
            | Ref m inner =>
              cases m with
              | Immutable => rfl
              | Mutable =>
                cases hv : v with
                | borrowMut _ v_in =>
                  have _hlt : sizeOf v_in < sizeOf v := by
                    rw [hv]; simp only [LLBCVal.borrowMut.sizeOf_spec]; omega
                  exact shareStepsApp_eq_zero_of_shareStepsZero κ hz
                    (.poly inner tyApps cArgs trArgs) v_in 64
                | _ => rfl
            | Box inner _ =>
              cases hv : v with
              | box _ inner_v =>
                have _hlt : sizeOf inner_v < sizeOf v := by
                  rw [hv]; simp only [LLBCVal.box.sizeOf_spec]; omega
                exact shareStepsApp_eq_zero_of_shareStepsZero κ hz
                  (.poly inner tyApps cArgs trArgs) inner_v 64
              | _ => rfl
            | Array elem _ =>
              dsimp only
              cases rty.ty with
              | Array mElem mCount =>
                cases hv : v with
                | array vs =>
                  dsimp only
                  cases mElem.layout? T with
                  | none => rfl
                  | some lay =>
                    cases lay with
                    | Sized _ _ =>
                      dsimp only
                      split
                      · have _hlt : sizeOf vs < sizeOf v := by
                          rw [hv]; simp only [LLBCVal.array.sizeOf_spec]; omega
                        exact shareStepsArray_eq_zero κ hz
                          (TyApp.polyWith nst elem tyApps cArgs trArgs) vs aliasFuel
                      · rfl
                    | _ => rfl
                | _ => rfl
              | _ => rfl
            | TypeVar depth vid =>
              dsimp only
              split
              · cases harg : tyApps[vid]? with
                | none => rfl
                | some a =>
                  have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                    have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                    rw [TyApp.polyWith_sizeOf]; omega
                  exact shareStepsApp_eq_zero_of_shareStepsZero κ hz a v aliasFuel
              · rfl
            | TraitType trId assocId extraTys extraConsts extraTrs =>
              cases haf : aliasFuel with
              | zero => rfl
              | succ af' =>
                dsimp only
                cases resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                        trId assocId extraTys extraConsts extraTrs nst with
                | none => rfl
                | some a =>
                  have _ha : af' < aliasFuel := by rw [haf]; exact Nat.lt_succ_self af'
                  exact shareStepsApp_eq_zero_of_shareStepsZero κ hz a v af'
            | Adt declId tArgs cArgs' trArgs' =>
              dsimp only
              split
              · rename_i adt mConsts' rTraits' _ _
                split
                · rename_i inner _
                  cases haf : aliasFuel with
                  | zero => rfl
                  | succ af' =>
                    have _ha : af' < aliasFuel := by rw [haf]; exact Nat.lt_succ_self af'
                    exact shareStepsApp_eq_zero_of_shareStepsZero κ hz
                      (TyApp.polyWith nst inner
                        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                        mConsts'
                        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                      v af'
                · rename_i _ h_not_alias
                  split
                  · rfl
                  · split
                    · cases tArgs[0]? with
                      | none => rfl
                      | some inner =>
                        cases hv : v with
                        | box _ inner_v =>
                          have _hlt : sizeOf inner_v < sizeOf v := by
                            rw [hv]; simp only [LLBCVal.box.sizeOf_spec]; omega
                          exact shareStepsApp_eq_zero_of_shareStepsZero κ hz
                            (.poly inner tyApps cArgs trArgs) inner_v 64
                        | _ => rfl
                    · split
                      · rfl
                      · cases hkind : adt.kind with
                        | Alias inner => exact False.elim (h_not_alias inner hkind)
                        | Struct fields =>
                          dsimp only
                          cases rty.ty with
                          | Tuple sizedFields _ tail =>
                            cases tail with
                            | some _ => rfl
                            | none =>
                              cases hv : v with
                              | tuple vs =>
                                dsimp only
                                split
                                · have _hlt : sizeOf vs < sizeOf v := by
                                    rw [hv]; simp only [LLBCVal.tuple.sizeOf_spec]; omega
                                  exact shareStepsFieldList_eq_zero κ hz
                                    (fields.map fun fid => .poly fid
                                      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                      mConsts'
                                      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                                    vs aliasFuel
                                · rfl
                              | _ => rfl
                          | _ => rfl
                        | Enum variants =>
                          dsimp only
                          cases rty.ty with
                          | Enum vmap _ _ _ _ =>
                            cases hv : v with
                            | variant d vs =>
                              dsimp only
                              cases variants.find? (fun (_, vd, _) => vd == d) with
                              | none => rfl
                              | some vd =>
                                cases vmap.get d with
                                | none => rfl
                                | some var =>
                                  dsimp only
                                  cases var.ty with
                                  | Tuple vSized _ tail =>
                                    cases tail with
                                    | some _ => rfl
                                    | none =>
                                      dsimp only
                                      split
                                      · have _hlt : sizeOf vs < sizeOf v := by
                                          rw [hv]; simp only [LLBCVal.variant.sizeOf_spec]; omega
                                        exact shareStepsFieldList_eq_zero κ hz
                                          (vd.2.2.map fun fid => .poly fid
                                            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                            mConsts'
                                            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                                          vs aliasFuel
                                      · rfl
                                  | _ => rfl
                            | _ => rfl
                          | _ => rfl
                        | Union _ | Opaque => rfl
              · rfl
            | _ => rfl
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; first
          | assumption
          | (simp only [LLBCVal.borrowMut.sizeOf_spec]; omega)
          | (simp only [LLBCVal.box.sizeOf_spec]; omega)
          | (simp only [LLBCVal.array.sizeOf_spec]; omega)
          | (simp only [LLBCVal.tuple.sizeOf_spec]; omega)
          | (simp only [LLBCVal.variant.sizeOf_spec]; omega))
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  /-- If `κ.ShareStepsZero`, then `shareStepsApp κ t v aliasFuel = 0` for all `t`, `v`, `aliasFuel`. -/
  theorem shareStepsApp_eq_zero_of_shareStepsZero (κ : InstCtx T GF pc sem) (hz : κ.ShareStepsZero)
      (t : TyApp) (v : LLBCVal) (aliasFuel : Nat := 64) :
      shareStepsApp κ t v aliasFuel = 0 := by
    cases t with
    | base i =>
      rw [shareStepsApp.eq_def]; dsimp only
      cases hget : κ.tyArgs[i]? with
      | none => rfl
      | some I => exact (hz.1 i I hget v).1
    | assoc c a =>
      rw [shareStepsApp.eq_def]; dsimp only
      cases hget : κ.traitArgs[c]?.bind (·.assocSem a) with
      | none => rfl
      | some I => exact (hz.2 c a I hget v).1
    | poly id tyApps cArgs trArgs =>
      rw [shareStepsApp.eq_def]; dsimp only
      exact shareStepsPolyApp_eq_zero κ hz true id tyApps cArgs trArgs v aliasFuel
    | polyNoTrees id tyApps cArgs trArgs =>
      rw [shareStepsApp.eq_def]; dsimp only
      exact shareStepsPolyApp_eq_zero κ hz false id tyApps cArgs trArgs v aliasFuel
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  private theorem shareStepsArray_eq_zero (κ : InstCtx T GF pc sem) (hz : κ.ShareStepsZero)
      (elemApp : TyApp) : ∀ (vs : List LLBCVal) (aliasFuel : Nat),
      shareStepsArray κ elemApp vs aliasFuel = 0
    | [], _ => by rw [shareStepsArray.eq_def]
    | v :: vs, aliasFuel => by
      rw [shareStepsArray.eq_def]; dsimp only
      rw [shareStepsApp_eq_zero_of_shareStepsZero κ hz elemApp v aliasFuel,
          shareStepsArray_eq_zero κ hz elemApp vs aliasFuel]
  termination_by vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  private theorem shareStepsFieldList_eq_zero (κ : InstCtx T GF pc sem) (hz : κ.ShareStepsZero) :
      ∀ (ts : List TyApp) (vs : List LLBCVal) (aliasFuel : Nat),
      shareStepsFieldList κ ts vs aliasFuel = 0
    | t :: ts, v :: vs, aliasFuel => by
      rw [shareStepsFieldList.eq_def]; dsimp only
      rw [shareStepsApp_eq_zero_of_shareStepsZero κ hz t v aliasFuel,
          shareStepsFieldList_eq_zero κ hz ts vs aliasFuel]
    | [], _, _ => by simp only [shareStepsFieldList.eq_def]
    | _ :: _, [], _ => by simp only [shareStepsFieldList.eq_def]
  termination_by _ vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega
end

/-- If `κ.ShareStepsZero`, then `shareStepsPoly κ pty v = 0` for all `pty`, `v`. -/
theorem shareStepsPoly_eq_zero_of_shareStepsZero (κ : InstCtx T GF pc sem) (hz : κ.ShareStepsZero)
    (pty : PolyTyId) (v : LLBCVal) :
    shareStepsPoly κ pty v = 0 :=
  shareStepsApp_eq_zero_of_shareStepsZero κ hz (TyApp.ofPoly κ pty) v 64

mutual
  private theorem unshareStepsPolyApp_eq_zero (κ : InstCtx T GF pc sem) (hz : κ.ShareStepsZero)
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp)) (v : LLBCVal) (aliasFuel : Nat) :
      unshareStepsPolyApp κ nst id tyApps cArgs trArgs v aliasFuel = 0 := by
    rw [unshareStepsPolyApp.eq_def]
    cases TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ => rfl
    | ok rty =>
      cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => rfl
      | ok rTys =>
        cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => rfl
        | ok rTrs =>
          cases getPolyTy? pc.bundle id with
          | error _ => rfl
          | ok pty =>
            dsimp only
            cases pty with
            | Ref m inner =>
              cases m with
              | Immutable => rfl
              | Mutable =>
                cases hv : v with
                | borrowMut _ v_in =>
                  have _hlt : sizeOf v_in < sizeOf v := by
                    rw [hv]; simp only [LLBCVal.borrowMut.sizeOf_spec]; omega
                  exact unshareStepsApp_eq_zero_of_shareStepsZero κ hz
                    (.poly inner tyApps cArgs trArgs) v_in 64
                | _ => rfl
            | Box inner _ =>
              cases hv : v with
              | box _ inner_v =>
                have _hlt : sizeOf inner_v < sizeOf v := by
                  rw [hv]; simp only [LLBCVal.box.sizeOf_spec]; omega
                exact unshareStepsApp_eq_zero_of_shareStepsZero κ hz
                  (.poly inner tyApps cArgs trArgs) inner_v 64
              | _ => rfl
            | Array elem _ =>
              dsimp only
              cases rty.ty with
              | Array mElem mCount =>
                cases hv : v with
                | array vs =>
                  dsimp only
                  cases mElem.layout? T with
                  | none => rfl
                  | some lay =>
                    cases lay with
                    | Sized _ _ =>
                      dsimp only
                      split
                      · have _hlt : sizeOf vs < sizeOf v := by
                          rw [hv]; simp only [LLBCVal.array.sizeOf_spec]; omega
                        exact unshareStepsArray_eq_zero κ hz
                          (TyApp.polyWith nst elem tyApps cArgs trArgs) vs aliasFuel
                      · rfl
                    | _ => rfl
                | _ => rfl
              | _ => rfl
            | TypeVar depth vid =>
              dsimp only
              split
              · cases harg : tyApps[vid]? with
                | none => rfl
                | some a =>
                  have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                    have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                    rw [TyApp.polyWith_sizeOf]; omega
                  exact unshareStepsApp_eq_zero_of_shareStepsZero κ hz a v aliasFuel
              · rfl
            | TraitType trId assocId extraTys extraConsts extraTrs =>
              cases haf : aliasFuel with
              | zero => rfl
              | succ af' =>
                dsimp only
                cases resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                        trId assocId extraTys extraConsts extraTrs nst with
                | none => rfl
                | some a =>
                  have _ha : af' < aliasFuel := by rw [haf]; exact Nat.lt_succ_self af'
                  exact unshareStepsApp_eq_zero_of_shareStepsZero κ hz a v af'
            | Adt declId tArgs cArgs' trArgs' =>
              dsimp only
              split
              · rename_i adt mConsts' rTraits' _ _
                split
                · rename_i inner _
                  cases haf : aliasFuel with
                  | zero => rfl
                  | succ af' =>
                    have _ha : af' < aliasFuel := by rw [haf]; exact Nat.lt_succ_self af'
                    exact unshareStepsApp_eq_zero_of_shareStepsZero κ hz
                      (TyApp.polyWith nst inner
                        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                        mConsts'
                        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                      v af'
                · rename_i _ h_not_alias
                  split
                  · rfl
                  · split
                    · cases tArgs[0]? with
                      | none => rfl
                      | some inner =>
                        cases hv : v with
                        | box _ inner_v =>
                          have _hlt : sizeOf inner_v < sizeOf v := by
                            rw [hv]; simp only [LLBCVal.box.sizeOf_spec]; omega
                          exact unshareStepsApp_eq_zero_of_shareStepsZero κ hz
                            (.poly inner tyApps cArgs trArgs) inner_v 64
                        | _ => rfl
                    · split
                      · rfl
                      · cases hkind : adt.kind with
                        | Alias inner => exact False.elim (h_not_alias inner hkind)
                        | Struct fields =>
                          dsimp only
                          cases rty.ty with
                          | Tuple sizedFields _ tail =>
                            cases tail with
                            | some _ => rfl
                            | none =>
                              cases hv : v with
                              | tuple vs =>
                                dsimp only
                                split
                                · have _hlt : sizeOf vs < sizeOf v := by
                                    rw [hv]; simp only [LLBCVal.tuple.sizeOf_spec]; omega
                                  exact unshareStepsFieldList_eq_zero κ hz
                                    (fields.map fun fid => .poly fid
                                      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                      mConsts'
                                      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                                    vs aliasFuel
                                · rfl
                              | _ => rfl
                          | _ => rfl
                        | Enum variants =>
                          dsimp only
                          cases rty.ty with
                          | Enum vmap _ _ _ _ =>
                            cases hv : v with
                            | variant d vs =>
                              dsimp only
                              cases variants.find? (fun (_, vd, _) => vd == d) with
                              | none => rfl
                              | some vd =>
                                cases vmap.get d with
                                | none => rfl
                                | some var =>
                                  dsimp only
                                  cases var.ty with
                                  | Tuple vSized _ tail =>
                                    cases tail with
                                    | some _ => rfl
                                    | none =>
                                      dsimp only
                                      split
                                      · have _hlt : sizeOf vs < sizeOf v := by
                                          rw [hv]; simp only [LLBCVal.variant.sizeOf_spec]; omega
                                        exact unshareStepsFieldList_eq_zero κ hz
                                          (vd.2.2.map fun fid => .poly fid
                                            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                            mConsts'
                                            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                                          vs aliasFuel
                                      · rfl
                                  | _ => rfl
                            | _ => rfl
                          | _ => rfl
                        | Union _ | Opaque => rfl
              · rfl
            | _ => rfl
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; first
          | assumption
          | (simp only [LLBCVal.borrowMut.sizeOf_spec]; omega)
          | (simp only [LLBCVal.box.sizeOf_spec]; omega)
          | (simp only [LLBCVal.array.sizeOf_spec]; omega)
          | (simp only [LLBCVal.tuple.sizeOf_spec]; omega)
          | (simp only [LLBCVal.variant.sizeOf_spec]; omega))
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  /-- If `κ.ShareStepsZero`, then `unshareStepsApp κ t v aliasFuel = 0` for all `t`, `v`,
      `aliasFuel`. -/
  theorem unshareStepsApp_eq_zero_of_shareStepsZero (κ : InstCtx T GF pc sem) (hz : κ.ShareStepsZero)
      (t : TyApp) (v : LLBCVal) (aliasFuel : Nat := 64) :
      unshareStepsApp κ t v aliasFuel = 0 := by
    cases t with
    | base i =>
      rw [unshareStepsApp.eq_def]; dsimp only
      cases hget : κ.tyArgs[i]? with
      | none => rfl
      | some I => exact (hz.1 i I hget v).2
    | assoc c a =>
      rw [unshareStepsApp.eq_def]; dsimp only
      cases hget : κ.traitArgs[c]?.bind (·.assocSem a) with
      | none => rfl
      | some I => exact (hz.2 c a I hget v).2
    | poly id tyApps cArgs trArgs =>
      rw [unshareStepsApp.eq_def]; dsimp only
      exact unshareStepsPolyApp_eq_zero κ hz true id tyApps cArgs trArgs v aliasFuel
    | polyNoTrees id tyApps cArgs trArgs =>
      rw [unshareStepsApp.eq_def]; dsimp only
      exact unshareStepsPolyApp_eq_zero κ hz false id tyApps cArgs trArgs v aliasFuel
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  private theorem unshareStepsArray_eq_zero (κ : InstCtx T GF pc sem) (hz : κ.ShareStepsZero)
      (elemApp : TyApp) : ∀ (vs : List LLBCVal) (aliasFuel : Nat),
      unshareStepsArray κ elemApp vs aliasFuel = 0
    | [], _ => by rw [unshareStepsArray.eq_def]
    | v :: vs, aliasFuel => by
      rw [unshareStepsArray.eq_def]; dsimp only
      rw [unshareStepsApp_eq_zero_of_shareStepsZero κ hz elemApp v aliasFuel,
          unshareStepsArray_eq_zero κ hz elemApp vs aliasFuel]
  termination_by vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  private theorem unshareStepsFieldList_eq_zero (κ : InstCtx T GF pc sem) (hz : κ.ShareStepsZero) :
      ∀ (ts : List TyApp) (vs : List LLBCVal) (aliasFuel : Nat),
      unshareStepsFieldList κ ts vs aliasFuel = 0
    | t :: ts, v :: vs, aliasFuel => by
      rw [unshareStepsFieldList.eq_def]; dsimp only
      rw [unshareStepsApp_eq_zero_of_shareStepsZero κ hz t v aliasFuel,
          unshareStepsFieldList_eq_zero κ hz ts vs aliasFuel]
    | [], _, _ => by simp only [unshareStepsFieldList.eq_def]
    | _ :: _, [], _ => by simp only [unshareStepsFieldList.eq_def]
  termination_by _ vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega
end

/-- If `κ.ShareStepsZero`, then `unshareStepsPoly κ pty v = 0` for all `pty`, `v`. -/
theorem unshareStepsPoly_eq_zero_of_shareStepsZero (κ : InstCtx T GF pc sem) (hz : κ.ShareStepsZero)
    (pty : PolyTyId) (v : LLBCVal) :
    unshareStepsPoly κ pty v = 0 :=
  unshareStepsApp_eq_zero_of_shareStepsZero κ hz (TyApp.ofPoly κ pty) v 64

/-- Construct `InstCtx.ShareStepsZero` from element-wise membership conditions on
    `κ.tyArgs` and `κ.traitArgs`. -/
theorem InstCtx.shareStepsZero_of_forall (κ : InstCtx T GF pc sem)
    (hty : ∀ I ∈ κ.tyArgs, ∀ v, I.shareSteps v = 0 ∧ I.unshareSteps v = 0)
    (htr : ∀ s ∈ κ.traitArgs, ∀ a I, s.assocSem a = some I →
      ∀ v, I.shareSteps v = 0 ∧ I.unshareSteps v = 0) :
    κ.ShareStepsZero := by
  refine ⟨fun i I h => hty I (List.mem_of_getElem? h), fun c a I h => ?_⟩
  cases hc : κ.traitArgs[c]? with
  | none => simp [hc] at h
  | some s =>
    simp [hc] at h
    exact htr s (List.mem_of_getElem? hc) a I h

/-- Construct `InstCtx.ShareStepsZero` for an `InstCtx.mk` literal `{ tyArgs, constArgs, traitArgs }`. -/
theorem InstCtx.shareStepsZero_mk
    (tyArgs : List (SemTyInterp T GF pc))
    (constArgs : List Int)
    (traitArgs : List (TraitClauseSpec T GF pc))
    (hty : ∀ I ∈ tyArgs, ∀ v, I.shareSteps v = 0 ∧ I.unshareSteps v = 0)
    (htr : ∀ s ∈ traitArgs, ∀ a I, s.assocSem a = some I →
      ∀ v, I.shareSteps v = 0 ∧ I.unshareSteps v = 0) :
    (InstCtx.mk tyArgs constArgs traitArgs : InstCtx T GF pc sem).ShareStepsZero :=
  InstCtx.shareStepsZero_of_forall ⟨tyArgs, constArgs, traitArgs⟩ hty htr

@[simp] theorem evalTyAppSem_shareSteps_eq_zero
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem) (hz : κ.ShareStepsZero)
    {t : TyApp} {rty : ResolvedTy}
    (htr : TyApp.TraitRefsWf T pc.env.prog t)
    (hnc : TyAppNoCycleStubs t)
    (hres : TyApp.resolve? T pc κ t false 64 = .ok rty)
    (hShareable : ShareableApp κ t)
    (v : LLBCVal) :
    (evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ htr hnc hres hShareable).shareSteps v = 0 := by
  rw [evalTyAppSem_shareSteps]
  exact shareStepsApp_eq_zero_of_shareStepsZero κ hz t v 64

@[simp] theorem evalTyAppSem_unshareSteps_eq_zero
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem) (hz : κ.ShareStepsZero)
    {t : TyApp} {rty : ResolvedTy}
    (htr : TyApp.TraitRefsWf T pc.env.prog t)
    (hnc : TyAppNoCycleStubs t)
    (hres : TyApp.resolve? T pc κ t false 64 = .ok rty)
    (hShareable : ShareableApp κ t)
    (v_sh : LLBCVal) :
    (evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ htr hnc hres hShareable).unshareSteps v_sh = 0 := by
  rw [evalTyAppSem_unshareSteps]
  exact unshareStepsApp_eq_zero_of_shareStepsZero κ hz t v_sh 64

@[simp] theorem evalPolyTySem_shareSteps_eq_zero
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem) (hz : κ.ShareStepsZero)
    {pty : PolyTyId} {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hShareable : ShareablePoly κ pty)
    (v : LLBCVal) :
    (evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ hres hShareable).shareSteps v = 0 := by
  rw [evalPolyTySem_shareSteps]
  exact shareStepsPoly_eq_zero_of_shareStepsZero κ hz pty v

@[simp] theorem evalPolyTySem_unshareSteps_eq_zero
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem) (hz : κ.ShareStepsZero)
    {pty : PolyTyId} {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hShareable : ShareablePoly κ pty)
    (v_sh : LLBCVal) :
    (evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ hres hShareable).unshareSteps v_sh = 0 := by
  rw [evalPolyTySem_unshareSteps]
  exact unshareStepsPoly_eq_zero_of_shareStepsZero κ hz pty v_sh

end ShareStepsZero

end LLBC
