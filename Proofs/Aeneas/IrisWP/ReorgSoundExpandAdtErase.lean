/-
  Phase-2 Wave-3B Region-Erasure, Fuel-Monotonicity, & Static-Loan Uniqueness Helpers
  (`Aeneas.IrisWP.ReorgSoundExpandAdtErase`, Milestone `M49a`).

  Companion to `ReorgSoundExpandAdtTargetCore` (`≤ 3,450` LoC, `0` `sorry`s, `0` banned tokens):
  1. **Fuel Monotonicity (`[P1-B107-4]`)**:
     `symTy_ofLLBCTy?_fuel_mono` (all 6 mutually recursive definitions in `Syntax.lean`),
     `structAdtFields?_fuel_mono`, `enumAdtVariantFields?_fuel_mono`,
     `structFieldSymTys?_of_structAdtFields?`, `enumVariantFieldSymTys?_of_enumAdtVariantFields?`.
  2. **Region-Erasure & `substGenerics` Congruence (`[P1-B107-3]`, `[P1-B107-5]`, `[P1-B123-2]`)**:
     `eraseAllRegions_eq_eraseSlotTy`, `substGenerics_eqUpToErasedRegions_congr`,
     `ovsStripPatternsCore_eqUpToErasedRegions_cases`, and `structAdtFields?_to_enumAdtVariantFields?`.
  3. **Single-Type-Per-Static-Loan Unification (`[P1-B107-2]`, `[P1-B123-3]`)**:
     `EvalSymValTuplePerFieldExt` & `evalSymValTuple_of_perFieldExt_of_statUniq` over upstream
     `SymValEnv.StatTypeUniq` (`OwnStateCore.lean:816`).
-/
import Proofs.Aeneas.IrisWP.ReorgSoundExpandAdtCore
import Proofs.Aeneas.IrisWP.OwnValReorgAux

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl TraitRef VariantDecl FieldDecl)
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section ExpandAdtEraseAndStatUniqSec

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-! ## Section 1: Fuel Monotonicity for `SymTy.ofLLBCTy?`, `structAdtFields?`, & `enumAdtVariantFields?` -/

private theorem obind_some_of_eq {α β : Type} {x₁ x₂ : Option α} {f₁ f₂ : α → Option β} {y : β}
    (hx : ∀ a, x₁ = some a → x₂ = some a)
    (hf : ∀ a, x₁ = some a → f₁ a = some y → f₂ a = some y)
    (h : (x₁ >>= f₁) = some y) :
    (x₂ >>= f₂) = some y := by
  obtain ⟨a, ha1, ha2⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨a, hx a ha1, hf a ha1 ha2⟩

private theorem omap_some_of_eq {α β : Type} {x₁ x₂ : Option α} {f : α → β} {y : β}
    (hx : ∀ a, x₁ = some a → x₂ = some a) (h : Option.map f x₁ = some y) :
    Option.map f x₂ = some y := by
  obtain ⟨a, ha1, ha2⟩ := Option.map_eq_some_iff.mp h
  exact Option.map_eq_some_iff.mpr ⟨a, hx a ha1, ha2⟩

mutual
  theorem symTy_ofLLBCTy?_fuel_mono (krateEnv : Crate) :
      ∀ (f₁ f₂ : Nat) (ty : MiniRust.LLBC.Reg.Ty) (regDepth : Nat) (r : SymTy),
        f₁ ≤ f₂ →
        SymTy.ofLLBCTy? krateEnv f₁ ty regDepth = some r →
        SymTy.ofLLBCTy? krateEnv f₂ ty regDepth = some r
    | _, _, .Scalar _, _, _, _, h => by simpa [SymTy.ofLLBCTy?.eq_def] using h
    | f₁, f₂, .Array elem len, regDepth, r, hle, h => by
      rw [SymTy.ofLLBCTy?.eq_def] at h ⊢; dsimp only at h ⊢
      exact obind_some_of_eq (fun _ ha => ha)
        (fun _ _ h1 => obind_some_of_eq (fun el hel => symTy_ofLLBCTy?_fuel_mono krateEnv f₁ f₂ elem regDepth el hle hel)
          (fun _ _ h2 => h2) h1) h
    | f₁, f₂, .Slice elem, regDepth, r, hle, h => by
      rw [SymTy.ofLLBCTy?.eq_def] at h ⊢; dsimp only at h ⊢
      exact omap_some_of_eq (fun el hel => symTy_ofLLBCTy?_fuel_mono krateEnv f₁ f₂ elem regDepth el hle hel) h
    | f₁, f₂, .Adt ⟨id, ⟨ts, cs, trs, rs⟩, b⟩, regDepth, r, hle, h => by
      rw [SymTy.ofLLBCTy?.eq_def] at h ⊢; dsimp only at h ⊢
      cases htup : b with
      | some bt =>
        cases bt with
        | Tuple _ =>
          simp only [htup, ↓reduceIte] at h ⊢
          exact omap_some_of_eq (fun ts' hts => symTy_ofLLBCTyList?_fuel_mono krateEnv f₁ f₂ ts regDepth ts' hle hts) h
        | Str => simp only [htup, ↓reduceIte] at h ⊢; exact h
        | Box =>
          simp only [htup, ↓reduceIte] at h ⊢
          cases ts with
          | nil => exact h
          | cons pt _ => exact omap_some_of_eq (fun pt' hpt => symTy_ofLLBCTy?_fuel_mono krateEnv f₁ f₂ pt regDepth pt' hle hpt) h
        | Other name =>
          have hns : (some (BuiltinTy.Other name) == some BuiltinTy.Str) = false := rfl
          simp only [htup, hns, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hbx : ((some (BuiltinTy.Other name) == some BuiltinTy.Box) || ((krateEnv.typeDecls[id]?).join.map fun td => td.itemMeta.langItem == some "OwnedBox").getD false) = true
          · rw [if_pos hbx] at h ⊢
            cases ts with
            | nil => exact h
            | cons pt _ => exact omap_some_of_eq (fun pt' hpt => symTy_ofLLBCTy?_fuel_mono krateEnv f₁ f₂ pt regDepth pt' hle hpt) h
          · rw [if_neg hbx] at h ⊢
            cases hk : ((krateEnv.typeDecls[id]?).join).map TypeDecl.kind with
            | none =>
              simp only [hk] at h ⊢
              exact obind_some_of_eq (fun ts' hts => symTy_ofLLBCTyList?_fuel_mono krateEnv f₁ f₂ ts regDepth ts' hle hts)
                (fun _ _ h1 => obind_some_of_eq (fun _ hcs => hcs)
                  (fun _ _ h2 => obind_some_of_eq (fun trs' htrs => symTraitRef_ofLLBCTraitRefList?_fuel_mono krateEnv f₁ f₂ trs regDepth trs' hle htrs)
                    (fun _ _ h3 => h3) h2) h1) h
            | some k => cases k with
              | Alias inner =>
                simp only [hk] at h ⊢
                cases f₁ with
                | zero => cases h
                | succ f₁' =>
                  cases f₂ with
                  | zero => omega
                  | succ f₂' =>
                    exact symTy_ofLLBCTy?_fuel_mono krateEnv f₁' f₂' (substLLBCTy ⟨ts, cs, trs, rs⟩ inner) regDepth r (by omega) h
              | _ =>
                simp only [hk] at h ⊢
                exact obind_some_of_eq (fun ts' hts => symTy_ofLLBCTyList?_fuel_mono krateEnv f₁ f₂ ts regDepth ts' hle hts)
                  (fun _ _ h1 => obind_some_of_eq (fun _ hcs => hcs)
                    (fun _ _ h2 => obind_some_of_eq (fun trs' htrs => symTraitRef_ofLLBCTraitRefList?_fuel_mono krateEnv f₁ f₂ trs regDepth trs' hle htrs)
                      (fun _ _ h3 => h3) h2) h1) h
      | none =>
        have hns : (none == some BuiltinTy.Str) = false := rfl
        simp only [htup, hns, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hbx : ((none == some BuiltinTy.Box) || ((krateEnv.typeDecls[id]?).join.map fun td => td.itemMeta.langItem == some "OwnedBox").getD false) = true
        · rw [if_pos hbx] at h ⊢
          cases ts with
          | nil => exact h
          | cons pt _ => exact omap_some_of_eq (fun pt' hpt => symTy_ofLLBCTy?_fuel_mono krateEnv f₁ f₂ pt regDepth pt' hle hpt) h
        · rw [if_neg hbx] at h ⊢
          cases hk : ((krateEnv.typeDecls[id]?).join).map TypeDecl.kind with
          | none =>
            simp only [hk] at h ⊢
            exact obind_some_of_eq (fun ts' hts => symTy_ofLLBCTyList?_fuel_mono krateEnv f₁ f₂ ts regDepth ts' hle hts)
              (fun _ _ h1 => obind_some_of_eq (fun _ hcs => hcs)
                (fun _ _ h2 => obind_some_of_eq (fun trs' htrs => symTraitRef_ofLLBCTraitRefList?_fuel_mono krateEnv f₁ f₂ trs regDepth trs' hle htrs)
                  (fun _ _ h3 => h3) h2) h1) h
          | some k => cases k with
            | Alias inner =>
              simp only [hk] at h ⊢
              cases f₁ with
              | zero => cases h
              | succ f₁' =>
                cases f₂ with
                | zero => omega
                | succ f₂' =>
                  exact symTy_ofLLBCTy?_fuel_mono krateEnv f₁' f₂' (substLLBCTy ⟨ts, cs, trs, rs⟩ inner) regDepth r (by omega) h
            | _ =>
              simp only [hk] at h ⊢
              exact obind_some_of_eq (fun ts' hts => symTy_ofLLBCTyList?_fuel_mono krateEnv f₁ f₂ ts regDepth ts' hle hts)
                (fun _ _ h1 => obind_some_of_eq (fun _ hcs => hcs)
                  (fun _ _ h2 => obind_some_of_eq (fun trs' htrs => symTraitRef_ofLLBCTraitRefList?_fuel_mono krateEnv f₁ f₂ trs regDepth trs' hle htrs)
                    (fun _ _ h3 => h3) h2) h1) h
    | f₁, f₂, .Ref pointee _ _, regDepth, r, hle, h => by
      rw [SymTy.ofLLBCTy?.eq_def] at h ⊢; dsimp only at h ⊢
      exact omap_some_of_eq (fun p hp => symTy_ofLLBCTy?_fuel_mono krateEnv f₁ f₂ pointee regDepth p hle hp) h
    | f₁, f₂, .RawPtr pointee _, regDepth, r, hle, h => by
      rw [SymTy.ofLLBCTy?.eq_def] at h ⊢; dsimp only at h ⊢
      exact omap_some_of_eq (fun p hp => symTy_ofLLBCTy?_fuel_mono krateEnv f₁ f₂ pointee regDepth p hle hp) h
    | _, _, .FnDef _, _, _, _, h => by simpa [SymTy.ofLLBCTy?.eq_def] using h
    | f₁, f₂, .FnPtr _ _ _ inputs output? _ _, regDepth, r, hle, h => by
      rw [SymTy.ofLLBCTy?.eq_def] at h ⊢; dsimp only at h ⊢
      exact obind_some_of_eq (fun ins hi => symTy_ofLLBCTyList?_fuel_mono krateEnv f₁ f₂ inputs _ ins hle hi)
        (fun _ _ h1 => obind_some_of_eq (fun out ho => symTy_ofLLBCOptTy?_fuel_mono krateEnv f₁ f₂ output? _ out hle ho)
          (fun _ _ h2 => h2) h1) h
    | f₁, f₂, .Pattern base _, regDepth, r, hle, h => by
      rw [SymTy.ofLLBCTy?.eq_def] at h ⊢; dsimp only at h ⊢
      exact omap_some_of_eq (fun b hb => symTy_ofLLBCTy?_fuel_mono krateEnv f₁ f₂ base regDepth b hle hb) h
    | _, _, .Never, _, _, _, h => by simpa [SymTy.ofLLBCTy?.eq_def] using h
    | _, _, .TypeVar _, _, _, _, h => by simpa [SymTy.ofLLBCTy?.eq_def] using h
    | f₁, f₂, .TraitType tr _ _, regDepth, r, hle, h => by
      rw [SymTy.ofLLBCTy?.eq_def] at h ⊢; dsimp only at h ⊢
      exact omap_some_of_eq (fun tr' ht => symTraitRef_ofLLBCTraitRef?_fuel_mono krateEnv f₁ f₂ tr regDepth tr' hle ht) h
    | _, _, .DynTrait _ _ _ _, _, _, _, h => by rw [SymTy.ofLLBCTy?.eq_def] at h; cases h
    | _, _, .PtrMetadata _, _, _, _, h => by rw [SymTy.ofLLBCTy?.eq_def] at h; cases h
    | _, _, .Error _, _, _, _, h => by rw [SymTy.ofLLBCTy?.eq_def] at h; cases h
  termination_by f₁ _ ty => (f₁, sizeOf ty, 0)

  theorem symTy_ofLLBCOptTy?_fuel_mono (krateEnv : Crate) :
      ∀ (f₁ f₂ : Nat) (o : Option MiniRust.LLBC.Reg.Ty) (regDepth : Nat) (r : SymTy),
        f₁ ≤ f₂ →
        SymTy.ofLLBCOptTy? krateEnv f₁ o regDepth = some r →
        SymTy.ofLLBCOptTy? krateEnv f₂ o regDepth = some r
    | _, _, none, _, _, _, h => by simpa [SymTy.ofLLBCOptTy?.eq_def] using h
    | f₁, f₂, some o, regDepth, r, hle, h => by
      rw [SymTy.ofLLBCOptTy?.eq_def] at h ⊢
      exact symTy_ofLLBCTy?_fuel_mono krateEnv f₁ f₂ o regDepth r hle h
  termination_by f₁ _ o => (f₁, sizeOf o, 1)

  theorem symTy_ofLLBCTyList?_fuel_mono (krateEnv : Crate) :
      ∀ (f₁ f₂ : Nat) (tys : List MiniRust.LLBC.Reg.Ty) (regDepth : Nat) (r : List SymTy),
        f₁ ≤ f₂ →
        SymTy.ofLLBCTyList? krateEnv f₁ tys regDepth = some r →
        SymTy.ofLLBCTyList? krateEnv f₂ tys regDepth = some r
    | _, _, [], _, _, _, h => by simpa [SymTy.ofLLBCTyList?.eq_def] using h
    | f₁, f₂, t :: ts, regDepth, r, hle, h => by
      rw [SymTy.ofLLBCTyList?.eq_def] at h ⊢; dsimp only at h ⊢
      exact obind_some_of_eq (fun t' ht => symTy_ofLLBCTy?_fuel_mono krateEnv f₁ f₂ t regDepth t' hle ht)
        (fun _ _ h1 => obind_some_of_eq (fun ts' hts => symTy_ofLLBCTyList?_fuel_mono krateEnv f₁ f₂ ts regDepth ts' hle hts)
          (fun _ _ h2 => h2) h1) h
  termination_by f₁ _ tys => (f₁, sizeOf tys, 1)

  theorem symTraitRef_ofLLBCTraitRef?_fuel_mono (krateEnv : Crate) :
      ∀ (f₁ f₂ : Nat) (tr : TraitRef) (regDepth : Nat) (r : SymTraitRef),
        f₁ ≤ f₂ →
        SymTraitRef.ofLLBCTraitRef? krateEnv f₁ tr regDepth = some r →
        SymTraitRef.ofLLBCTraitRef? krateEnv f₂ tr regDepth = some r
    | _, _, ⟨.Clause _, _, _⟩, _, _, _, h => by simpa [SymTraitRef.ofLLBCTraitRef?.eq_def] using h
    | f₁, f₂, ⟨.ParentClause base _, _, _⟩, regDepth, r, hle, h => by
      rw [SymTraitRef.ofLLBCTraitRef?.eq_def] at h ⊢; dsimp only at h ⊢
      exact omap_some_of_eq (fun b hb => symTraitRef_ofLLBCTraitRef?_fuel_mono krateEnv f₁ f₂ base regDepth b hle hb) h
    | f₁, f₂, ⟨.ItemClause base _ _ _, _, _⟩, regDepth, r, hle, h => by
      rw [SymTraitRef.ofLLBCTraitRef?.eq_def] at h ⊢; dsimp only at h ⊢
      exact omap_some_of_eq (fun b hb => symTraitRef_ofLLBCTraitRef?_fuel_mono krateEnv f₁ f₂ base regDepth b hle hb) h
    | f₁, f₂, ⟨.TraitImpl ⟨_, ⟨ts, _, trs, _⟩⟩, _, _⟩, regDepth, r, hle, h => by
      rw [SymTraitRef.ofLLBCTraitRef?.eq_def] at h ⊢; dsimp only at h ⊢
      exact obind_some_of_eq (fun ts' hts => symTy_ofLLBCTyList?_fuel_mono krateEnv f₁ f₂ ts regDepth ts' hle hts)
        (fun _ _ h1 => obind_some_of_eq (fun _ hcs => hcs)
          (fun _ _ h2 => obind_some_of_eq (fun trs' htrs => symTraitRef_ofLLBCTraitRefList?_fuel_mono krateEnv f₁ f₂ trs regDepth trs' hle htrs)
            (fun _ _ h3 => h3) h2) h1) h
    | f₁, f₂, ⟨.BuiltinOrAuto _ _ assocTypes _, _, _⟩, regDepth, r, hle, h => by
      rw [SymTraitRef.ofLLBCTraitRef?.eq_def] at h ⊢; dsimp only at h ⊢
      exact omap_some_of_eq (fun a' ha => symTraitRef_ofLLBCAssocTyList?_fuel_mono krateEnv f₁ f₂ assocTypes regDepth a' hle ha) h
    | _, _, ⟨.SelfId, _, _⟩, _, _, _, h => by simpa [SymTraitRef.ofLLBCTraitRef?.eq_def] using h
    | _, _, ⟨.Dyn, _, _⟩, _, _, _, h => by rw [SymTraitRef.ofLLBCTraitRef?.eq_def] at h; cases h
    | _, _, ⟨.Unknown _, _, _⟩, _, _, _, h => by rw [SymTraitRef.ofLLBCTraitRef?.eq_def] at h; cases h
  termination_by f₁ _ tr => (f₁, sizeOf tr, 0)

  theorem symTraitRef_ofLLBCTraitRefList?_fuel_mono (krateEnv : Crate) :
      ∀ (f₁ f₂ : Nat) (trs : List TraitRef) (regDepth : Nat) (r : List SymTraitRef),
        f₁ ≤ f₂ →
        SymTraitRef.ofLLBCTraitRefList? krateEnv f₁ trs regDepth = some r →
        SymTraitRef.ofLLBCTraitRefList? krateEnv f₂ trs regDepth = some r
    | _, _, [], _, _, _, h => by simpa [SymTraitRef.ofLLBCTraitRefList?.eq_def] using h
    | f₁, f₂, tr :: rest, regDepth, r, hle, h => by
      rw [SymTraitRef.ofLLBCTraitRefList?.eq_def] at h ⊢; dsimp only at h ⊢
      exact obind_some_of_eq (fun tr' ht => symTraitRef_ofLLBCTraitRef?_fuel_mono krateEnv f₁ f₂ tr regDepth tr' hle ht)
        (fun _ _ h1 => obind_some_of_eq (fun rest' hr => symTraitRef_ofLLBCTraitRefList?_fuel_mono krateEnv f₁ f₂ rest regDepth rest' hle hr)
          (fun _ _ h2 => h2) h1) h
  termination_by f₁ _ trs => (f₁, sizeOf trs, 1)

  theorem symTraitRef_ofLLBCAssocTyList?_fuel_mono (krateEnv : Crate) :
      ∀ (f₁ f₂ : Nat) (assocTypes : List (AssocTypeId × MiniRust.LLBC.Reg.Ty)) (regDepth : Nat) (r : List (AssocTypeId × SymTy)),
        f₁ ≤ f₂ →
        SymTraitRef.ofLLBCAssocTyList? krateEnv f₁ assocTypes regDepth = some r →
        SymTraitRef.ofLLBCAssocTyList? krateEnv f₂ assocTypes regDepth = some r
    | _, _, [], _, _, _, h => by simpa [SymTraitRef.ofLLBCAssocTyList?.eq_def] using h
    | f₁, f₂, (_, ty) :: rest, regDepth, r, hle, h => by
      rw [SymTraitRef.ofLLBCAssocTyList?.eq_def] at h ⊢; dsimp only at h ⊢
      exact obind_some_of_eq (fun ty' ht => symTy_ofLLBCTy?_fuel_mono krateEnv f₁ f₂ ty regDepth ty' hle ht)
        (fun _ _ h1 => obind_some_of_eq (fun rest' hr => symTraitRef_ofLLBCAssocTyList?_fuel_mono krateEnv f₁ f₂ rest regDepth rest' hle hr)
          (fun _ _ h2 => h2) h1) h
  termination_by f₁ _ assocTypes => (f₁, sizeOf assocTypes, 1)
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem structAdtFields?_fuel_mono {krateEnv : Crate} {opaqueAdts : List TypeDeclId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {res : Option (VariantId × Int) × List SymTy} {f₁ f₂ : Nat} (hle : f₁ ≤ f₂)
    (h : structAdtFields? krateEnv opaqueAdts id rs ts cs trs f₁ = some res) :
    structAdtFields? krateEnv opaqueAdts id rs ts cs trs f₂ = some res := by
  dsimp only [structAdtFields?] at h ⊢
  split at h; · cases h
  · rename_i h_op0; rw [if_neg h_op0]
    cases htd : (krateEnv.typeDecls[id]?).join with
    | none => simp only [Bind.bind, Option.bind, htd] at h; cases h
    | some td =>
      simp only [Bind.bind, Option.bind, htd] at h ⊢
      split at h; · cases h
      · rename_i h_op; rw [if_neg h_op]
        split at h; · cases h
        · rename_i h_len; rw [if_neg h_len]
          cases hk : td.kind with
          | Struct fields =>
            simp only [hk] at h ⊢
            split at h; · cases h
            rename_i raw₁ hraw₁
            dsimp only at h
            split at h; · cases h
            rename_i hns₁
            simp only [Pure.pure] at h
            split
            · exfalso
              rename_i hraw₂
              clear htd hk h res hns₁
              induction fields generalizing raw₁ with
              | nil => cases hraw₁; cases hraw₂
              | cons f fs ih =>
                change Option.bind (SymTy.ofLLBCTy? krateEnv f₁ (substLLBCConstsSym cs f.ty))
                  (fun y => Option.bind _ (fun ys => some (y :: ys))) = some raw₁ at hraw₁
                change Option.bind (SymTy.ofLLBCTy? krateEnv f₂ (substLLBCConstsSym cs f.ty))
                  (fun y => Option.bind _ (fun ys => some (y :: ys))) = none at hraw₂
                cases hy₁ : SymTy.ofLLBCTy? krateEnv f₁ (substLLBCConstsSym cs f.ty) with
                | none => rw [hy₁] at hraw₁; cases hraw₁
                | some y =>
                  rw [hy₁] at hraw₁
                  rw [symTy_ofLLBCTy?_fuel_mono krateEnv f₁ f₂ _ 0 y hle hy₁] at hraw₂
                  dsimp only [Option.bind] at hraw₁ hraw₂
                  split at hraw₁; · cases hraw₁
                  rename_i ys₁ hys₁
                  split at hraw₂
                  · rename_i hys₂; exact ih ys₁ hys₁ hys₂
                  · cases hraw₂
            · rename_i raw₂ hraw₂
              have heq_raw : raw₁ = raw₂ := by
                clear htd hk h res hns₁
                induction fields generalizing raw₁ raw₂ with
                | nil => cases hraw₁; cases hraw₂; rfl
                | cons f fs ih =>
                  change Option.bind (SymTy.ofLLBCTy? krateEnv f₁ (substLLBCConstsSym cs f.ty))
                    (fun y => Option.bind _ (fun ys => some (y :: ys))) = some raw₁ at hraw₁
                  change Option.bind (SymTy.ofLLBCTy? krateEnv f₂ (substLLBCConstsSym cs f.ty))
                    (fun y => Option.bind _ (fun ys => some (y :: ys))) = some raw₂ at hraw₂
                  cases hy₁ : SymTy.ofLLBCTy? krateEnv f₁ (substLLBCConstsSym cs f.ty) with
                  | none => rw [hy₁] at hraw₁; cases hraw₁
                  | some y =>
                    rw [hy₁] at hraw₁
                    rw [symTy_ofLLBCTy?_fuel_mono krateEnv f₁ f₂ _ 0 y hle hy₁] at hraw₂
                    dsimp only [Option.bind] at hraw₁ hraw₂
                    split at hraw₁; · cases hraw₁
                    rename_i ys₁ hys₁
                    split at hraw₂; · cases hraw₂
                    rename_i ys₂ hys₂
                    cases hraw₁; cases hraw₂; exact congrArg (y :: ·) (ih ys₁ hys₁ ys₂ hys₂)
              subst heq_raw
              dsimp only; rw [if_neg hns₁]; exact h
          | Enum vs =>
            simp only [hk] at h ⊢
            cases vs with | nil => cases h | cons vd tl => cases tl with
            | cons _ _ => cases h
            | nil =>
              dsimp only at h ⊢
              split at h; · cases h
              rename_i raw₁ hraw₁
              dsimp only at h
              split at h; · cases h
              rename_i hns₁
              simp only [Pure.pure] at h
              split
              · exfalso
                rename_i hraw₂
                clear htd hk h res hns₁
                generalize vd.fields = vfs at hraw₁ hraw₂
                induction vfs generalizing raw₁ with
                | nil => cases hraw₁; cases hraw₂
                | cons f fs ih =>
                  change Option.bind (SymTy.ofLLBCTy? krateEnv f₁ (substLLBCConstsSym cs f.ty))
                    (fun y => Option.bind _ (fun ys => some (y :: ys))) = some raw₁ at hraw₁
                  change Option.bind (SymTy.ofLLBCTy? krateEnv f₂ (substLLBCConstsSym cs f.ty))
                    (fun y => Option.bind _ (fun ys => some (y :: ys))) = none at hraw₂
                  cases hy₁ : SymTy.ofLLBCTy? krateEnv f₁ (substLLBCConstsSym cs f.ty) with
                  | none => rw [hy₁] at hraw₁; cases hraw₁
                  | some y =>
                    rw [hy₁] at hraw₁
                    rw [symTy_ofLLBCTy?_fuel_mono krateEnv f₁ f₂ _ 0 y hle hy₁] at hraw₂
                    dsimp only [Option.bind] at hraw₁ hraw₂
                    split at hraw₁; · cases hraw₁
                    rename_i ys₁ hys₁
                    split at hraw₂
                    · rename_i hys₂; exact ih ys₁ hys₁ hys₂
                    · cases hraw₂
              · rename_i raw₂ hraw₂
                have heq_raw : raw₁ = raw₂ := by
                  clear htd hk h res hns₁
                  generalize vd.fields = vfs at hraw₁ hraw₂
                  induction vfs generalizing raw₁ raw₂ with
                  | nil => cases hraw₁; cases hraw₂; rfl
                  | cons f fs ih =>
                    change Option.bind (SymTy.ofLLBCTy? krateEnv f₁ (substLLBCConstsSym cs f.ty))
                      (fun y => Option.bind _ (fun ys => some (y :: ys))) = some raw₁ at hraw₁
                    change Option.bind (SymTy.ofLLBCTy? krateEnv f₂ (substLLBCConstsSym cs f.ty))
                      (fun y => Option.bind _ (fun ys => some (y :: ys))) = some raw₂ at hraw₂
                    cases hy₁ : SymTy.ofLLBCTy? krateEnv f₁ (substLLBCConstsSym cs f.ty) with
                    | none => rw [hy₁] at hraw₁; cases hraw₁
                    | some y =>
                      rw [hy₁] at hraw₁
                      rw [symTy_ofLLBCTy?_fuel_mono krateEnv f₁ f₂ _ 0 y hle hy₁] at hraw₂
                      dsimp only [Option.bind] at hraw₁ hraw₂
                      split at hraw₁; · cases hraw₁
                      rename_i ys₁ hys₁
                      split at hraw₂; · cases hraw₂
                      rename_i ys₂ hys₂
                      cases hraw₁; cases hraw₂; exact congrArg (y :: ·) (ih ys₁ ys₂ hys₁ hys₂)
                subst heq_raw
                dsimp only; rw [if_neg hns₁]; exact h
          | _ => simp only [hk] at h; cases h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem enumAdtVariantFields?_fuel_mono {krateEnv : Crate} {opaqueAdts : List TypeDeclId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {vid : VariantId} {disc? : Option Int} {res : VariantDecl × List SymTy} {f₁ f₂ : Nat} (hle : f₁ ≤ f₂)
    (h : enumAdtVariantFields? krateEnv opaqueAdts id rs ts cs trs vid disc? f₁ = some res) :
    enumAdtVariantFields? krateEnv opaqueAdts id rs ts cs trs vid disc? f₂ = some res := by
  dsimp only [enumAdtVariantFields?] at h ⊢
  split at h; · cases h
  · rename_i h_op0; rw [if_neg h_op0]
    cases htd : (krateEnv.typeDecls[id]?).join with
    | none => simp only [Bind.bind, Option.bind, htd] at h; cases h
    | some td =>
      simp only [Bind.bind, Option.bind, htd] at h ⊢
      split at h; · cases h
      · rename_i h_op; rw [if_neg h_op]
        split at h; · cases h
        · rename_i h_len; rw [if_neg h_len]
          cases hk : td.kind with
          | Enum vs =>
            simp only [hk] at h ⊢
            cases hvid : vs[vid]? with
            | none => simp only [hvid, Bind.bind, Option.bind] at h; cases h
            | some vd =>
              simp only [hvid, Bind.bind, Option.bind] at h ⊢
              cases disc? with
              | none =>
                exact obind_some_of_eq (fun raw hraw =>
                  symTy_ofLLBCTyList?_fuel_mono krateEnv f₁ f₂ _ 0 raw hle hraw) (fun _ _ hp => hp) h
              | some d =>
                dsimp only at h ⊢; split at h; · cases h
                · rw [if_neg ‹_›]
                  exact obind_some_of_eq (fun raw hraw =>
                    symTy_ofLLBCTyList?_fuel_mono krateEnv f₁ f₂ _ 0 raw hle hraw) (fun _ _ hp => hp) h
          | _ => rw [hk] at h; cases h

/-! ## Section 2: `eraseAllRegions`, `substGenerics`, & Strip-Patterns Congruence -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem erase_attach_map_snd {α β γ : Type _} (f : β → γ) (xs : List (α × β)) :
    (xs.attach.map fun ⟨p, _⟩ => (p.1, f p.2)) = xs.map fun p => (p.1, f p.2) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]; exact congrArg _ ih

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
mutual
  private theorem symTraitRef_eraseAllRegions_idem (tr : SymTraitRef) :
      (tr.substRegion (fun _ => .erased)).substRegion (fun _ => .erased) = tr.substRegion (fun _ => .erased) := by
    cases tr with
    | clause _ | selfId => simp [SymTraitRef.substRegion]
    | parentClause b _ | itemClause b _ _ => simp [SymTraitRef.substRegion, symTraitRef_eraseAllRegions_idem b]
    | traitImpl id rs ts cs trs =>
      simp only [SymTraitRef.substRegion, List.map_map, Function.comp_def,
        List.map_attach_eq_pmap, List.pmap_eq_map]
      congr 1
      · exact List.map_congr_left fun t ht =>
          have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := by
            have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt id rs ts cs trs t ht
            simp only [SymTraitRef.traitImpl.sizeOf_spec] at this ⊢; omega
          symTy_eraseAllRegions_idem t
      · exact List.map_congr_left fun r hr =>
          have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := by
            have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt id rs ts cs trs r hr
            simp only [SymTraitRef.traitImpl.sizeOf_spec] at this ⊢; omega
          symTraitRef_eraseAllRegions_idem r
    | builtinOrAuto tid assocTys =>
      simp only [SymTraitRef.substRegion, erase_attach_map_snd, List.map_map, Function.comp_def]; congr 1
      exact List.map_congr_left fun (p : AssocTypeId × SymTy) hp =>
        have : sizeOf p.2 < sizeOf (SymTraitRef.builtinOrAuto tid assocTys) := by
          have := @SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt tid assocTys p.1 p.2 hp
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at this ⊢; omega
        Prod.ext rfl (symTy_eraseAllRegions_idem p.2)
  termination_by sizeOf tr
  decreasing_by all_goals (simp_wf; try simp only [SymTraitRef.traitImpl.sizeOf_spec, SymTraitRef.builtinOrAuto.sizeOf_spec] at *; try omega)

  private theorem symTy_eraseAllRegions_idem (t : SymTy) :
      t.eraseAllRegions.eraseAllRegions = t.eraseAllRegions := by
    cases t with
    | scalar _ | typeVar _ | never => simp [SymTy.eraseAllRegions, SymTy.substRegion]
    | fnDef _ _ => simp [SymTy.eraseAllRegions, SymTy.substRegion, List.map_map, Function.comp_def]
    | tuple elems =>
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, List.map_attach_eq_pmap, List.pmap_eq_map,
        List.map_map, Function.comp_def]
      exact congrArg SymTy.tuple (List.map_congr_left fun e he =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        symTy_eraseAllRegions_idem e)
    | array e _ | slice e | box e | ref _ e _ | rawPtr e _ | pattern e _ =>
      simp only [SymTy.eraseAllRegions, SymTy.substRegion]
      congr 1; exact symTy_eraseAllRegions_idem e
    | adt id rs ts cs trs =>
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, List.map_attach_eq_pmap, List.pmap_eq_map,
        List.map_map, Function.comp_def]
      congr 1
      · exact List.map_congr_left fun e he =>
          have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
          symTy_eraseAllRegions_idem e
      · exact List.map_congr_left fun r hr =>
          have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
          symTraitRef_eraseAllRegions_idem r
    | fnPtr inputs output =>
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, List.map_attach_eq_pmap, List.pmap_eq_map,
        List.map_map, Function.comp_def]
      exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun e he =>
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        symTy_eraseAllRegions_idem e)) (symTy_eraseAllRegions_idem output)
    | traitType tr _ =>
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, symTraitRef_eraseAllRegions_idem tr]
  termination_by sizeOf t
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
mutual
  private theorem symTraitRef_eraseAllRegions_substGenerics (rs : List RegionVar) (ts : List SymTy)
      (trs : List SymTraitRef) (tr : SymTraitRef) :
      (tr.substGenerics (rs.map fun _ => .erased) (ts.map SymTy.eraseAllRegions)
        (trs.map (SymTraitRef.substRegion (fun _ => .erased)))).substRegion (fun _ => .erased) =
        (tr.substGenerics rs ts trs).substRegion (fun _ => .erased) := by
    cases tr with
    | clause cid =>
      simp only [SymTraitRef.substGenerics, List.getElem?_map]
      cases trs[cid]? <;> simp [SymTraitRef.substRegion, symTraitRef_eraseAllRegions_idem]
    | selfId => simp [SymTraitRef.substGenerics, SymTraitRef.substRegion]
    | parentClause b _ | itemClause b _ _ =>
      simp [SymTraitRef.substGenerics, SymTraitRef.substRegion, symTraitRef_eraseAllRegions_substGenerics rs ts trs b]
    | traitImpl id rs' ts' cs' trs' =>
      simp only [SymTraitRef.substGenerics, SymTraitRef.substRegion, List.map_attach_eq_pmap,
        List.pmap_eq_map, List.map_map, Function.comp_def]; congr 1
      · exact List.map_congr_left fun t ht =>
          have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs' ts' cs' trs') := by
            have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt id rs' ts' cs' trs' t ht
            simp only [SymTraitRef.traitImpl.sizeOf_spec] at this ⊢; omega
          symTy_eraseAllRegions_substGenerics rs ts trs t
      · exact List.map_congr_left fun r hr =>
          have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs' ts' cs' trs') := by
            have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt id rs' ts' cs' trs' r hr
            simp only [SymTraitRef.traitImpl.sizeOf_spec] at this ⊢; omega
          symTraitRef_eraseAllRegions_substGenerics rs ts trs r
    | builtinOrAuto tid assocTys =>
      simp only [SymTraitRef.substGenerics, SymTraitRef.substRegion, erase_attach_map_snd, List.map_map, Function.comp_def]; congr 1
      exact List.map_congr_left fun (p : AssocTypeId × SymTy) hp =>
        have : sizeOf p.2 < sizeOf (SymTraitRef.builtinOrAuto tid assocTys) := by
          have := @SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt tid assocTys p.1 p.2 hp
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at this ⊢; omega
        Prod.ext rfl (symTy_eraseAllRegions_substGenerics rs ts trs p.2)
  termination_by sizeOf tr
  decreasing_by all_goals (simp_wf; try simp only [SymTraitRef.traitImpl.sizeOf_spec, SymTraitRef.builtinOrAuto.sizeOf_spec] at *; try omega)

  private theorem symTy_eraseAllRegions_substGenerics (rs : List RegionVar) (ts : List SymTy)
      (trs : List SymTraitRef) (t : SymTy) :
      (t.substGenerics (rs.map fun _ => .erased) (ts.map SymTy.eraseAllRegions)
        (trs.map (SymTraitRef.substRegion (fun _ => .erased)))).eraseAllRegions =
        (t.substGenerics rs ts trs).eraseAllRegions := by
    cases t with
    | scalar _ | fnDef _ _ | never => simp [SymTy.substGenerics, SymTy.eraseAllRegions, SymTy.substRegion]
    | typeVar vid =>
      simp only [SymTy.substGenerics, List.getElem?_map]
      cases ts[vid]? with
      | none => simp [SymTy.eraseAllRegions, SymTy.substRegion]
      | some v => exact symTy_eraseAllRegions_idem v
    | tuple elems =>
      simp only [SymTy.substGenerics, SymTy.eraseAllRegions, SymTy.substRegion,
        List.map_attach_eq_pmap, List.pmap_eq_map, List.map_map, Function.comp_def]
      exact congrArg SymTy.tuple (List.map_congr_left fun e he =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        symTy_eraseAllRegions_substGenerics rs ts trs e)
    | array e _ | slice e | box e | ref _ e _ | rawPtr e _ | pattern e _ =>
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.substGenerics]
      congr 1; exact symTy_eraseAllRegions_substGenerics rs ts trs e
    | fnPtr inputs output =>
      simp only [SymTy.substGenerics, SymTy.eraseAllRegions, SymTy.substRegion,
        List.map_attach_eq_pmap, List.pmap_eq_map, List.map_map, Function.comp_def]
      exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun e he =>
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        symTy_eraseAllRegions_substGenerics rs ts trs e)) (symTy_eraseAllRegions_substGenerics rs ts trs output)
    | adt id rs' ts' cs' trs' =>
      simp only [SymTy.substGenerics, SymTy.eraseAllRegions, SymTy.substRegion,
        List.map_attach_eq_pmap, List.pmap_eq_map, List.map_map, Function.comp_def]; congr 1
      · exact List.map_congr_left fun e he =>
          have : sizeOf e < sizeOf (SymTy.adt id rs' ts' cs' trs') := SymTy.mem_adt_types_sizeOf_lt he
          symTy_eraseAllRegions_substGenerics rs ts trs e
      · exact List.map_congr_left fun r hr =>
          have : sizeOf r < sizeOf (SymTy.adt id rs' ts' cs' trs') := SymTy.mem_adt_traitRefs_sizeOf_lt hr
          symTraitRef_eraseAllRegions_substGenerics rs ts trs r
    | traitType tr _ =>
      simp only [SymTy.substGenerics, SymTy.eraseAllRegions, SymTy.substRegion,
        symTraitRef_eraseAllRegions_substGenerics rs ts trs tr]
  termination_by sizeOf t
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem substGenerics_eqUpToErasedRegions_of_adt_eq {id : TypeDeclId}
    {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {cs : List Int} {trs₁ trs₂ : List SymTraitRef}
    (heq : (SymTy.adt id rs₁ ts₁ cs trs₁).eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true)
    (t : SymTy) :
    (t.substGenerics rs₁ ts₁ trs₁).eqUpToErasedRegions (t.substGenerics rs₂ ts₂ trs₂) = true := by
  have he := (eqUpToErasedRegions_iff _ _).mp heq
  simp only [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion, List.map_attach_eq_pmap, List.pmap_eq_map,
    SymTy.adt.injEq] at he
  rcases he with ⟨_, hrs, hts, _, htrs⟩
  have hts' : ts₁.map SymTy.eraseAllRegions = ts₂.map SymTy.eraseAllRegions := hts
  rw [eqUpToErasedRegions_iff, EqUpToRegions,
      ← symTy_eraseAllRegions_substGenerics rs₁ ts₁ trs₁ t,
      ← symTy_eraseAllRegions_substGenerics rs₂ ts₂ trs₂ t,
      hrs, hts', htrs]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
mutual
  private theorem symTraitRef_eraseSlotRegions_eraseAllRegions (tr : SymTraitRef) :
      (tr.substRegion fun _ => .erased).eraseSlotRegions = tr.eraseSlotRegions := by
    cases tr with
    | clause _ | selfId => simp [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions]
    | parentClause b _ | itemClause b _ _ =>
      simp [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions, symTraitRef_eraseSlotRegions_eraseAllRegions b]
    | traitImpl id rs ts cs trs =>
      simp only [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions, List.map_attach_eq_pmap,
        List.pmap_eq_map, List.map_map, Function.comp_def]
      congr 1
      · exact List.map_congr_left fun t ht =>
          have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := by
            have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt id rs ts cs trs t ht
            simp only [SymTraitRef.traitImpl.sizeOf_spec] at this ⊢; omega
          symTy_eraseSlotTy_eraseAllRegions t
      · exact List.map_congr_left fun r hr =>
          have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := by
            have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt id rs ts cs trs r hr
            simp only [SymTraitRef.traitImpl.sizeOf_spec] at this ⊢; omega
          symTraitRef_eraseSlotRegions_eraseAllRegions r
    | builtinOrAuto tid assocTys =>
      simp only [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions, erase_attach_map_snd,
        List.map_attach_eq_pmap, List.pmap_eq_map, List.map_map, Function.comp_def]
      congr 1
      exact List.map_congr_left fun (p : AssocTypeId × SymTy) hp =>
        have : sizeOf p.2 < sizeOf (SymTraitRef.builtinOrAuto tid assocTys) := by
          have := @SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt tid assocTys p.1 p.2 hp
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at this ⊢; omega
        Prod.ext rfl (symTy_eraseSlotTy_eraseAllRegions p.2)
  termination_by sizeOf tr
  decreasing_by all_goals (simp_wf; try simp only [SymTraitRef.traitImpl.sizeOf_spec, SymTraitRef.builtinOrAuto.sizeOf_spec] at *; try omega)

  private theorem symTy_eraseSlotTy_eraseAllRegions (t : SymTy) :
      t.eraseAllRegions.eraseSlotTy = t.eraseSlotTy := by
    cases t with
    | scalar _ | typeVar _ | never => simp [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.eraseSlotTy]
    | fnDef _ _ => simp [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.eraseSlotTy, List.map_map, Function.comp_def]
    | tuple elems =>
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.eraseSlotTy, List.map_attach_eq_pmap,
        List.pmap_eq_map, List.map_map, Function.comp_def]
      exact congrArg SymTy.tuple (List.map_congr_left fun e he =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        symTy_eraseSlotTy_eraseAllRegions e)
    | array e _ | slice e | box e | ref _ e _ | rawPtr e _ | pattern e _ =>
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.eraseSlotTy]
      try (congr 1; exact symTy_eraseSlotTy_eraseAllRegions e)
      try exact symTy_eraseSlotTy_eraseAllRegions e
    | adt id rs ts cs trs =>
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.eraseSlotTy, List.map_attach_eq_pmap,
        List.pmap_eq_map, List.map_map, Function.comp_def]
      congr 1
      · exact List.map_congr_left fun e he =>
          have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
          symTy_eraseSlotTy_eraseAllRegions e
      · exact List.map_congr_left fun r hr =>
          have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
          symTraitRef_eraseSlotRegions_eraseAllRegions r
    | fnPtr inputs output =>
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.eraseSlotTy, List.map_attach_eq_pmap,
        List.pmap_eq_map, List.map_map, Function.comp_def]
      exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun e he =>
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        symTy_eraseSlotTy_eraseAllRegions e)) (symTy_eraseSlotTy_eraseAllRegions output)
    | traitType tr _ =>
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.eraseSlotTy,
        symTraitRef_eraseSlotRegions_eraseAllRegions tr]
  termination_by sizeOf t
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem symTy_eraseSlotTy_of_eqUpToErasedRegions {t₁ t₂ : SymTy}
    (h : t₁.eqUpToErasedRegions t₂ = true) : t₁.eraseSlotTy = t₂.eraseSlotTy := by
  have he := (eqUpToErasedRegions_iff t₁ t₂).mp h
  rw [← symTy_eraseSlotTy_eraseAllRegions t₁, ← symTy_eraseSlotTy_eraseAllRegions t₂, he]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovsStripPatternsCore_eqUpToErasedRegions_sym_inv {τ₁ τ₂ : SymTy}
    (heq : (ovsStripPatternsCore τ₁).eqUpToErasedRegions (ovsStripPatternsCore τ₂) = true) :
    (ovsStripPatternsCore (.pattern τ₁ .NotNull)).eqUpToErasedRegions (ovsStripPatternsCore τ₂) = true :=
  heq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eqUpToErasedRegions_stripPatterns_cong {τ₁ τ₂ : SymTy}
    (h : τ₁.eqUpToErasedRegions τ₂ = true) :
    (ovsStripPatternsCore τ₁).eqUpToErasedRegions (ovsStripPatternsCore τ₂) = true := by
  induction τ₁ generalizing τ₂ with
  | pattern b₁ _ ih =>
    cases τ₂ with
    | pattern b₂ _ =>
      have he := (eqUpToErasedRegions_iff _ _).mp h
      simp only [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion, SymTy.pattern.injEq] at he
      dsimp only [ovsStripPatternsCore]
      exact ih ((eqUpToErasedRegions_iff b₁ b₂).mpr he.1)
    | _ =>
      have he := (eqUpToErasedRegions_iff _ _).mp h
      simp [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at he
  | _ =>
    cases τ₂ with
    | pattern _ _ =>
      have he := (eqUpToErasedRegions_iff _ _).mp h
      simp [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at he
    | _ => exact h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem structFieldSymTys?_eq_of_structAdtFields?_mono {krateEnv : Crate} {opaqueAdts : List TypeDeclId}
    {id : TypeDeclId} {rs rs' : List RegionVar} {ts ts' : List SymTy} {cs : List Int} {trs trs' : List SymTraitRef}
    {fieldTys fTys' : List SymTy} {aliasFuel : Nat} (hle : 16 ≤ aliasFuel)
    (heq : (SymTy.adt id rs ts cs trs).eqUpToErasedRegions (.adt id rs' ts' cs trs') = true)
    (hadt : structAdtFields? krateEnv opaqueAdts id rs ts cs trs aliasFuel = some (none, fieldTys))
    (h16 : structFieldSymTys? krateEnv id rs' ts' cs trs' = some fTys') :
    structFieldSymTys? krateEnv id rs ts cs trs = some fieldTys ∧
    fTys'.length = fieldTys.length ∧
    ∀ i (h1 : i < fieldTys.length) (h2 : i < fTys'.length),
      fieldTys[i].eqUpToErasedRegions fTys'[i] = true := by
  have hadt0 := hadt
  dsimp only [structAdtFields?] at hadt
  split at hadt; · cases hadt
  · dsimp only [Bind.bind, Option.bind] at hadt
    cases htd : (krateEnv.typeDecls[id]?).join with
    | none => rw [htd] at hadt; cases hadt
    | some td =>
      rw [htd] at hadt; dsimp only at hadt
      split at hadt; · cases hadt
      · split at hadt; · cases hadt
        · cases hk : td.kind with
          | Enum vs =>
            rw [hk] at hadt; cases vs with | nil => cases hadt | cons vd tl => cases tl with
            | cons _ _ => cases hadt | nil => dsimp only at hadt; split at hadt; cases hadt; dsimp only at hadt; split at hadt <;> cases hadt
          | Struct fields =>
            rw [hk] at hadt; dsimp only at hadt
            split at hadt; · cases hadt
            rename_i rawTys hraw
            dsimp only at hadt; split at hadt; · cases hadt
            rename_i hns
            simp only [Pure.pure, Option.some.injEq, Prod.mk.injEq] at hadt
            rcases hadt with ⟨_, hft⟩
            dsimp only [structFieldSymTys?] at h16 ⊢
            simp only [htd, hk] at h16 ⊢
            cases hraw16 : SymTy.ofLLBCTyList? krateEnv 16 (fields.map fun f => substLLBCConstsSym cs f.ty) 0 with
            | none => rw [hraw16] at h16; cases h16
            | some raw16 =>
              rw [hraw16] at h16; simp only [Option.some.injEq] at h16
              have hmono := symTy_ofLLBCTyList?_fuel_mono krateEnv 16 aliasFuel _ 0 raw16 hle hraw16
              have hraw_fl : SymTy.ofLLBCTyList? krateEnv aliasFuel (fields.map fun f => substLLBCConstsSym cs f.ty) 0 = some rawTys := by
                clear htd hk h16 hadt0 heq hmono hraw16 hns hft
                induction fields generalizing rawTys with
                | nil => cases hraw; rw [SymTy.ofLLBCTyList?.eq_def]; rfl
                | cons f fs ih =>
                  rw [List.map_cons, SymTy.ofLLBCTyList?.eq_def]; dsimp only
                  change Option.bind (SymTy.ofLLBCTy? krateEnv aliasFuel (substLLBCConstsSym cs f.ty))
                    (fun y => Option.bind _ (fun ys => some (y :: ys))) = some rawTys at hraw
                  cases hy : SymTy.ofLLBCTy? krateEnv aliasFuel (substLLBCConstsSym cs f.ty) with
                  | none => rw [hy] at hraw; cases hraw
                  | some y =>
                    rw [hy] at hraw; dsimp only [Option.bind] at hraw
                    split at hraw; · cases hraw
                    rename_i ys hys; cases hraw; simp [ih ys hys, Pure.pure]
              have hraw_eq : raw16 = rawTys := Option.some.inj (hmono.symm.trans hraw_fl)
              subst hraw_eq; subst hft; subst h16
              refine ⟨by simp [hraw16], by simp, fun i h1 h2 => ?_⟩
              simp only [List.getElem_map]
              exact substGenerics_eqUpToErasedRegions_of_adt_eq heq _
          | _ => rw [hk] at hadt; cases hadt

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem erase_stripPatterns_ne_slice_of_eq {t₁ t₂ : SymTy}
    (heq : t₁.eqUpToErasedRegions t₂ = true) :
    (match t₁.stripPatterns with | .slice _ => true | _ => false) =
    (match t₂.stripPatterns with | .slice _ => true | _ => false) := by
  have hc : (ovsStripPatternsCore t₁).eqUpToErasedRegions (ovsStripPatternsCore t₂) = true :=
    eqUpToErasedRegions_stripPatterns_cong heq
  have hst : ∀ t : SymTy, t.stripPatterns = ovsStripPatternsCore t := fun t => by
    induction t with
    | pattern b _ ih => exact ih
    | _ => rfl
  rw [hst t₁, hst t₂]
  cases h1 : ovsStripPatternsCore t₁ <;> cases h2 : ovsStripPatternsCore t₂ <;>
    simp [h1, h2] at hc ⊢ <;>
    exact False.elim (by have := (eqUpToErasedRegions_iff _ _).mp hc; simp [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at this)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem expandAdt_struct_fields_erase {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (id : TypeDeclId) (rs₁ : List RegionVar) (ts₁ : List SymTy) (cs : List Int) (trs₁ : List SymTraitRef)
    (rs₂ : List RegionVar) (ts₂ : List SymTy) (trs₂ : List SymTraitRef) (fieldTys₁ : List SymTy)
    (heq : (SymTy.adt id rs₁ ts₁ cs trs₁).eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true)
    (hadt₁ : structAdtFields? krate opaqueAdts id rs₁ ts₁ cs trs₁ ctx.aliasFuel = some (none, fieldTys₁)) :
    ∃ fieldTys₂,
      structAdtFields? krate opaqueAdts id rs₂ ts₂ cs trs₂ ctx.aliasFuel = some (none, fieldTys₂) ∧
      fieldTys₁.length = fieldTys₂.length ∧
      ∀ i (h1 : i < fieldTys₁.length) (h2 : i < fieldTys₂.length),
        fieldTys₁[i].eqUpToErasedRegions fieldTys₂[i] = true ∧
        ctx.carrier fieldTys₁[i] = ctx.carrier fieldTys₂[i] := by
  have he_inf := (eqUpToErasedRegions_iff (.adt id rs₁ ts₁ cs trs₁) (.adt id rs₂ ts₂ cs trs₂)).mp heq
  simp only [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion, List.map_attach_eq_pmap, List.pmap_eq_map,
    SymTy.adt.injEq] at he_inf
  rcases he_inf with ⟨_, hrs_e, hts_e, _, htrs_e⟩
  have hrs_len : rs₂.length = rs₁.length := by simpa using congrArg List.length hrs_e.symm
  have hts_len : ts₂.length = ts₁.length := by simpa using congrArg List.length hts_e.symm
  have htrs_len : trs₂.length = trs₁.length := by simpa using congrArg List.length htrs_e.symm
  have hadt' := hadt₁
  dsimp only [structAdtFields?] at hadt' ⊢
  cases hop : opaqueAdts.contains id <;> simp only [hop, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hadt' ⊢
  · cases htd : (krate.typeDecls[id]?).join with
    | none => simp only [Bind.bind, Option.bind, htd] at hadt'; cases hadt'
    | some td =>
      simp only [Bind.bind, Option.bind, htd] at hadt' ⊢
      split at hadt'; · cases hadt'
      · rw [if_neg ‹_›]
        split at hadt'; · cases hadt'
        · rename_i h_len_ok
          rw [hrs_len, hts_len, htrs_len]; simp only [Bool.false_eq_true, ↓reduceIte, h_len_ok]
          cases hk : td.kind with
          | Struct fields =>
            simp only [hk] at hadt' ⊢
            split at hadt'; · cases hadt'
            rename_i rawTys hraw
            dsimp only at hadt'; split at hadt'; · cases hadt'
            rename_i hns
            simp only [Pure.pure] at hadt'; rcases hadt' with ⟨_, rfl⟩
            have hns₂ : ((rawTys.map (SymTy.substGenerics rs₂ ts₂ trs₂)).any
                fun ft => match ft.stripPatterns with | .slice _ => true | _ => false) = false := by
              rw [List.any_eq_false]; intro ft hft
              obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hft
              rw [← erase_stripPatterns_ne_slice_of_eq (substGenerics_eqUpToErasedRegions_of_adt_eq heq t)]
              have h1 := List.any_eq_false.mp (Bool.eq_false_iff.mpr hns) (t.substGenerics rs₁ ts₁ trs₁) (List.mem_map.mpr ⟨t, ht, rfl⟩)
              exact h1
            rw [hraw]; dsimp only
            refine ⟨List.map (SymTy.substGenerics rs₂ ts₂ trs₂) rawTys, ?_, by simp, fun i h1 h2 => ?_⟩
            · split
              · exfalso; rename_i hc
                obtain ⟨ft, hft, hftm⟩ := List.any_eq_true.mp hc
                have h2 := List.any_eq_false.mp hns₂ ft hft
                cases hs : ft.stripPatterns <;> simp [hs] at hftm h2
              · rfl
            simp only [List.getElem_map]
            have hi : i < rawTys.length := by simpa using h1
            have heqi := substGenerics_eqUpToErasedRegions_of_adt_eq heq rawTys[i]
            exact ⟨heqi, ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_of_eqUpToErasedRegions heqi)⟩
          | Enum vs =>
            simp only [hk] at hadt'; cases vs with | nil => cases hadt' | cons vd tl => cases tl with
            | cons _ _ => cases hadt' | nil => dsimp only at hadt'; split at hadt'; cases hadt'; dsimp only at hadt'; split at hadt' <;> cases hadt'
          | Union _ | Opaque | Alias _ | Error _ => simp only [hk] at hadt'; cases hadt'
  · cases hadt'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem expandAdt_enum_fields_erase {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (id : TypeDeclId) (rs₁ : List RegionVar) (ts₁ : List SymTy) (cs : List Int) (trs₁ : List SymTraitRef)
    (rs₂ : List RegionVar) (ts₂ : List SymTy) (trs₂ : List SymTraitRef)
    (vid : VariantId) (disc : Int) (vd : VariantDecl) (fieldTys₁ : List SymTy)
    (heq : (SymTy.adt id rs₁ ts₁ cs trs₁).eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true)
    (hvd₁ : enumAdtVariantFields? krate opaqueAdts id rs₁ ts₁ cs trs₁ vid (some disc) ctx.aliasFuel = some (vd, fieldTys₁)) :
    ∃ fieldTys₂,
      enumAdtVariantFields? krate opaqueAdts id rs₂ ts₂ cs trs₂ vid (some disc) ctx.aliasFuel = some (vd, fieldTys₂) ∧
      fieldTys₁.length = fieldTys₂.length ∧
      ∀ i (h1 : i < fieldTys₁.length) (h2 : i < fieldTys₂.length),
        fieldTys₁[i].eqUpToErasedRegions fieldTys₂[i] = true ∧
        ctx.carrier fieldTys₁[i] = ctx.carrier fieldTys₂[i] := by
  have he_inf := (eqUpToErasedRegions_iff (.adt id rs₁ ts₁ cs trs₁) (.adt id rs₂ ts₂ cs trs₂)).mp heq
  simp only [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion, List.map_attach_eq_pmap, List.pmap_eq_map,
    SymTy.adt.injEq] at he_inf
  rcases he_inf with ⟨_, hrs_e, hts_e, _, htrs_e⟩
  have hrs_len : rs₂.length = rs₁.length := by simpa using congrArg List.length hrs_e.symm
  have hts_len : ts₂.length = ts₁.length := by simpa using congrArg List.length hts_e.symm
  have htrs_len : trs₂.length = trs₁.length := by simpa using congrArg List.length htrs_e.symm
  have hvd' := hvd₁
  dsimp only [enumAdtVariantFields?] at hvd' ⊢
  cases hop : opaqueAdts.contains id <;> simp only [hop, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hvd' ⊢
  · cases htd : (krate.typeDecls[id]?).join with
    | none => simp only [Bind.bind, Option.bind, htd] at hvd'; cases hvd'
    | some td =>
      simp only [Bind.bind, Option.bind, htd] at hvd' ⊢
      split at hvd'; · cases hvd'
      · rw [if_neg ‹_›]
        split at hvd'; · cases hvd'
        · rename_i h_len_ok
          rw [hrs_len, hts_len, htrs_len]; simp only [Bool.false_eq_true, ↓reduceIte, h_len_ok]
          cases hk : td.kind with
            | Enum vs =>
              rw [hk] at hvd'; dsimp only at hvd' ⊢
              cases hvid : vs[vid]? with
              | none => rw [hvid] at hvd'; cases hvd'
              | some vd' =>
                rw [hvid] at hvd'; dsimp only at hvd' ⊢; split at hvd'; · cases hvd'
                rename_i hd_ok; rw [ite_eq_right fun h => absurd h hd_ok]
                cases hraw : SymTy.ofLLBCTyList? krate ctx.aliasFuel (vd'.fields.map (semSubstLLBCConsts cs ∘ FieldDecl.ty)) 0 with
                | none => rw [hraw] at hvd'; cases hvd'
                | some rawTys =>
                  rw [hraw] at hvd'; dsimp only at hvd' ⊢
                  simp only [Pure.pure, Option.some.injEq, Prod.mk.injEq] at hvd'
                  rcases hvd' with ⟨rfl, rfl⟩
                  refine ⟨_, rfl, by simp, fun i h1 h2 => ?_⟩
                  simp only [List.getElem_map]
                  have hi : i < rawTys.length := by simpa using h1
                  have heqi := substGenerics_eqUpToErasedRegions_of_adt_eq heq rawTys[i]
                  exact ⟨heqi, ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_of_eqUpToErasedRegions heqi)⟩
            | _ => rw [hk] at hvd'; cases hvd'
  · cases hvd'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Bridge `structAdtFields?` (`some (some (vid, disc), fieldTys)`) to `enumAdtVariantFields?`
    for any `aliasFuel` (`[P1-B123-2]`). -/
theorem structAdtFields?_to_enumAdtVariantFields?
    {krateEnv : Crate} {opaqueAdts : List TypeDeclId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
    {trs : List SymTraitRef} {vid : VariantId} {disc : Int} {fieldTys : List SymTy}
    {aliasFuel : Nat}
    (hf : structAdtFields? krateEnv opaqueAdts id rs ts cs trs aliasFuel = some (some (vid, disc), fieldTys)) :
    ∃ vd, enumAdtVariantFields? krateEnv opaqueAdts id rs ts cs trs vid (some disc) aliasFuel = some (vd, fieldTys) := by
  dsimp only [structAdtFields?] at hf
  split at hf
  · cases hf
  · rename_i hop_false
    cases htd : (krateEnv.typeDecls[id]?).join with
    | none => simp only [Bind.bind, Option.bind, htd] at hf; cases hf
    | some td =>
      simp only [Bind.bind, Option.bind, htd] at hf
      split at hf
      · cases hf
      · rename_i hpack_false
        split at hf
        · cases hf
        · rename_i hlen_false
          cases hkind : td.kind with
        | Enum vs =>
          rw [hkind] at hf
          cases vs with
          | nil => cases hf
          | cons vd tl =>
            cases tl with
            | cons _ _ => cases hf
            | nil =>
              dsimp only at hf
              split at hf
              · cases hf
              · rename_i rawTys hraw
                dsimp only at hf
                split at hf
                · cases hf
                · rename_i hns; simp only [Pure.pure, Option.some.injEq, Prod.mk.injEq] at hf
                  rcases hf with ⟨⟨rfl, rfl⟩, rfl⟩
                  have hlist : SymTy.ofLLBCTyList? krateEnv aliasFuel
                      (vd.fields.map (semSubstLLBCConsts cs ∘ FieldDecl.ty)) 0 = some rawTys := by
                    clear htd hkind hpack_false hlen_false hop_false hns
                    generalize vd.fields = vfs at hraw ⊢
                    induction vfs generalizing rawTys with
                    | nil => cases hraw; rw [SymTy.ofLLBCTyList?.eq_def]; rfl
                    | cons f fs ih =>
                      rw [List.map_cons, SymTy.ofLLBCTyList?.eq_def]; dsimp only [Function.comp_def]
                      change Option.bind (SymTy.ofLLBCTy? krateEnv aliasFuel (semSubstLLBCConsts cs f.ty))
                        (fun y => Option.bind _ (fun ys => some (y :: ys))) = some rawTys at hraw
                      cases hy : SymTy.ofLLBCTy? krateEnv aliasFuel (semSubstLLBCConsts cs f.ty) with
                      | none => rw [hy] at hraw; cases hraw
                      | some y =>
                        rw [hy] at hraw; dsimp only [Option.bind] at hraw
                        split at hraw
                        · cases hraw
                        · rename_i ys hys; cases hraw
                          rw [show (fun x : FieldDecl => semSubstLLBCConsts cs x.ty) =
                              (semSubstLLBCConsts cs ∘ FieldDecl.ty) from rfl, ih ys hys]; rfl
                  refine ⟨vd, ?_⟩
                  dsimp only [enumAdtVariantFields?]
                  rw [ite_eq_right fun h => absurd h hop_false]
                  simp only [Bind.bind, Option.bind, htd]
                  have hsem_eq : semIsOpaqueOrPackedAdt td = isReorgOpaqueOrPackedAdt td := rfl
                  rw [hsem_eq, ite_eq_right fun h => absurd h hpack_false]
                  rw [ite_eq_right fun h => absurd h hlen_false]
                  rw [hkind]; dsimp only
                  simp [Pure.pure, hlist]
        | Struct _ =>
          rw [hkind] at hf; dsimp only at hf; split at hf
          · cases hf
          · dsimp only at hf; split at hf <;> cases hf
        | Union _ | Opaque | Alias _ | Error _ => rw [hkind] at hf; cases hf

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem enumVariantFieldSymTys?_eq_of_enumAdtVariantFields?_mono {krateEnv : Crate} {opaqueAdts : List TypeDeclId}
    {id : TypeDeclId} {vid : VariantId} {disc : Int} {rs rs' : List RegionVar} {ts ts' : List SymTy}
    {cs : List Int} {trs trs' : List SymTraitRef} {vd : VariantDecl} {fieldTys vTys' : List SymTy}
    {aliasFuel : Nat} (hle : 16 ≤ aliasFuel)
    (heq : (SymTy.adt id rs ts cs trs).eqUpToErasedRegions (.adt id rs' ts' cs trs') = true)
    (hen : enumAdtVariantFields? krateEnv opaqueAdts id rs ts cs trs vid (some disc) aliasFuel = some (vd, fieldTys))
    (h16 : enumVariantFieldSymTys? krateEnv id vid disc rs' ts' cs trs' = some vTys') :
    enumVariantFieldSymTys? krateEnv id vid disc rs ts cs trs = some fieldTys ∧
    vTys'.length = fieldTys.length ∧
    ∀ i (h1 : i < fieldTys.length) (h2 : i < vTys'.length),
      fieldTys[i].eqUpToErasedRegions vTys'[i] = true := by
  dsimp only [enumAdtVariantFields?] at hen
  split at hen; · cases hen
  · dsimp only [Bind.bind, Option.bind] at hen
    cases htd : (krateEnv.typeDecls[id]?).join with
    | none => rw [htd] at hen; cases hen
    | some td =>
      rw [htd] at hen; dsimp only at hen
      split at hen; · cases hen
      · split at hen; · cases hen
        · cases hk : td.kind with
          | Enum vs =>
            rw [hk] at hen; dsimp only at hen
            cases hvid : vs[vid]? with
            | none => rw [hvid] at hen; cases hen
            | some vd' =>
              rw [hvid] at hen; dsimp only at hen; split at hen; · cases hen
              rename_i hd_ok
              have hdisc_b : (vd'.discriminant.value == disc) = true := by simpa [bne] using hd_ok
              split at hen; · cases hen
              rename_i rawTys hraw
              simp only [Pure.pure, Option.some.injEq, Prod.mk.injEq] at hen
              rcases hen with ⟨hvd_eq, hft⟩; subst vd'
              dsimp only [enumVariantFieldSymTys?] at h16 ⊢
              simp only [htd, hk, hvid] at h16 ⊢
              simp only [hdisc_b, ↓reduceIte] at h16 ⊢
              cases hraw16 : SymTy.ofLLBCTyList? krateEnv 16 (vd.fields.map fun f => substLLBCConstsSym cs f.ty) 0 with
              | none => rw [hraw16] at h16; cases h16
              | some raw16 =>
                rw [hraw16] at h16; simp only [Option.some.injEq] at h16
                have hmono := symTy_ofLLBCTyList?_fuel_mono krateEnv 16 aliasFuel _ 0 raw16 hle hraw16
                have hsub : (vd.fields.map (semSubstLLBCConsts cs ∘ FieldDecl.ty)) =
                    (vd.fields.map fun f => substLLBCConstsSym cs f.ty) := rfl
                rw [← hsub, hraw] at hmono; cases hmono
                subst hft; subst h16
                refine ⟨by simp [hraw16], by simp, fun i h1 h2 => ?_⟩
                simp only [List.getElem_map]
                exact substGenerics_eqUpToErasedRegions_of_adt_eq heq _
          | _ => rw [hk] at hen; cases hen

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eqUpToErasedRegions_array_inv {el₁ el₂ : SymTy} {n₁ n₂ : Nat}
    (h : (SymTy.array el₁ n₁).eqUpToErasedRegions (.array el₂ n₂) = true) :
    el₁.eqUpToErasedRegions el₂ = true ∧ n₁ = n₂ := by
  have he := (eqUpToErasedRegions_iff _ _).mp h
  simp only [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion, SymTy.array.injEq] at he
  exact ⟨(eqUpToErasedRegions_iff el₁ el₂).mpr he.1, he.2⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eqUpToErasedRegions_slice_inv {el₁ el₂ : SymTy}
    (h : (SymTy.slice el₁).eqUpToErasedRegions (.slice el₂) = true) :
    el₁.eqUpToErasedRegions el₂ = true := by
  have he := (eqUpToErasedRegions_iff _ _).mp h
  simp only [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion, SymTy.slice.injEq] at he
  exact (eqUpToErasedRegions_iff el₁ el₂).mpr he

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eqUpToErasedRegions_box_inv {i₁ i₂ : SymTy}
    (h : (SymTy.box i₁).eqUpToErasedRegions (.box i₂) = true) :
    i₁.eqUpToErasedRegions i₂ = true := by
  have he := (eqUpToErasedRegions_iff _ _).mp h
  simp only [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion, SymTy.box.injEq] at he
  exact (eqUpToErasedRegions_iff i₁ i₂).mpr he

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eqUpToErasedRegions_tuple_inv {ts₁ ts₂ : List SymTy}
    (h : (SymTy.tuple ts₁).eqUpToErasedRegions (.tuple ts₂) = true) :
    ts₁.length = ts₂.length ∧
    ∀ i (h1 : i < ts₁.length) (h2 : i < ts₂.length), ts₁[i].eqUpToErasedRegions ts₂[i] = true := by
  have he := (eqUpToErasedRegions_iff _ _).mp h
  simp only [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion, List.map_attach_eq_pmap,
    List.pmap_eq_map, SymTy.tuple.injEq] at he
  have hlen : ts₁.length = ts₂.length := by have := congrArg List.length he; simpa using this
  refine ⟨hlen, fun i h1 h2 => ?_⟩
  have hget := congrArg (fun l : List SymTy => l[i]?) he
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.map_some, Option.some.injEq] at hget
  exact (eqUpToErasedRegions_iff ts₁[i] ts₂[i]).mpr hget

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eqUpToErasedRegions_adt_inv {id₁ id₂ : TypeDeclId}
    {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {cs₁ cs₂ : List Int} {trs₁ trs₂ : List SymTraitRef}
    (h : (SymTy.adt id₁ rs₁ ts₁ cs₁ trs₁).eqUpToErasedRegions (.adt id₂ rs₂ ts₂ cs₂ trs₂) = true) :
    id₁ = id₂ ∧ cs₁ = cs₂ ∧ (SymTy.adt id₁ rs₁ ts₁ cs₁ trs₁).eqUpToErasedRegions (.adt id₁ rs₂ ts₂ cs₁ trs₂) = true := by
  have he := (eqUpToErasedRegions_iff _ _).mp h
  simp only [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion, SymTy.adt.injEq] at he
  rcases he with ⟨rfl, _, _, rfl, _⟩
  exact ⟨rfl, rfl, h⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eqUpToErasedRegions_fnDef_inv {fp₁ fp₂ : FnPtr} {rs₁ rs₂ : List RegionVar}
    (h : (SymTy.fnDef fp₁ rs₁).eqUpToErasedRegions (.fnDef fp₂ rs₂) = true) :
    fp₁ = fp₂ := by
  have he := (eqUpToErasedRegions_iff _ _).mp h
  simp only [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion, SymTy.fnDef.injEq] at he
  exact he.1

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eqUpToErasedRegions_scalar_inv {s₁ s₂ : ScalarTy}
    (h : (SymTy.scalar s₁).eqUpToErasedRegions (.scalar s₂) = true) :
    s₁ = s₂ := by
  have he := (eqUpToErasedRegions_iff _ _).mp h
  simp only [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion, SymTy.scalar.injEq] at he
  exact he

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem structFieldSymTys?_eqUpToErasedRegions {krateEnv : Crate}
    {id : TypeDeclId} {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {cs : List Int} {trs₁ trs₂ : List SymTraitRef}
    (heq : (SymTy.adt id rs₁ ts₁ cs trs₁).eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true) :
    match structFieldSymTys? krateEnv id rs₁ ts₁ cs trs₁, structFieldSymTys? krateEnv id rs₂ ts₂ cs trs₂ with
    | none, none => True
    | some f₁, some f₂ =>
      f₁.length = f₂.length ∧ ∀ i (h1 : i < f₁.length) (h2 : i < f₂.length), f₁[i].eqUpToErasedRegions f₂[i] = true
    | _, _ => False := by
  dsimp only [structFieldSymTys?]
  cases (krateEnv.typeDecls[id]?).join with
  | none => simp
  | some td =>
    dsimp only; cases td.kind with
    | Struct fields =>
      dsimp only
      cases SymTy.ofLLBCTyList? krateEnv 16 (fields.map fun f => substLLBCConstsSym cs f.ty) 0 with
      | none => simp
      | some raw =>
        refine ⟨by simp, fun i h1 h2 => ?_⟩
        simp only [List.getElem_map]
        exact substGenerics_eqUpToErasedRegions_of_adt_eq heq _
    | _ => simp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem enumVariantFieldSymTys?_eqUpToErasedRegions {krateEnv : Crate}
    {id : TypeDeclId} {vid : VariantId} {disc : Int}
    {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {cs : List Int} {trs₁ trs₂ : List SymTraitRef}
    (heq : (SymTy.adt id rs₁ ts₁ cs trs₁).eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true) :
    match enumVariantFieldSymTys? krateEnv id vid disc rs₁ ts₁ cs trs₁,
          enumVariantFieldSymTys? krateEnv id vid disc rs₂ ts₂ cs trs₂ with
    | none, none => True
    | some v₁, some v₂ =>
      v₁.length = v₂.length ∧ ∀ i (h1 : i < v₁.length) (h2 : i < v₂.length), v₁[i].eqUpToErasedRegions v₂[i] = true
    | _, _ => False := by
  dsimp only [enumVariantFieldSymTys?]
  cases (krateEnv.typeDecls[id]?).join with
  | none => simp
  | some td =>
    dsimp only; cases td.kind with
    | Enum vs =>
      dsimp only; cases vs[vid]? with
      | none => simp
      | some vd =>
        dsimp only; by_cases hd : (vd.discriminant.value == disc) = true
        · simp only [hd, ↓reduceIte]
          cases SymTy.ofLLBCTyList? krateEnv 16 (vd.fields.map fun f => substLLBCConstsSym cs f.ty) 0 with
          | none => trivial
          | some raw =>
            dsimp only
            refine ⟨by simp, fun i h1 h2 => ?_⟩
            simp only [List.getElem_map]
            exact substGenerics_eqUpToErasedRegions_of_adt_eq heq _
        · simp [hd]
    | _ => simp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem evalSymVal_sym_eqUpToErasedRegions_of_ne_slice {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals : SymValEnv ctx} {σ : SymId} {τ_old : SymTy} (hns : ∀ el, τ_old ≠ .slice el) :
    ∀ {τ_sub : SymTy} {a_sub : ctx.carrier τ_sub},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals (.sym σ τ_old) τ_sub a_sub →
      (ovsStripPatternsCore τ_old).eqUpToErasedRegions (ovsStripPatternsCore τ_sub) = true
  | .pattern _ _, _, .pattern hb _ => by
    dsimp only [ovsStripPatternsCore]; exact evalSymVal_sym_eqUpToErasedRegions_of_ne_slice hns hb
  | .pattern _ _, _, .sym _ he _
  | .scalar _, _, .sym _ he _ | .tuple _, _, .sym _ he _ | .array _ _, _, .sym _ he _
  | .slice _, _, .sym _ he _ | .adt _ _ _ _ _, _, .sym _ he _ | .box _, _, .sym _ he _
  | .ref _ _ _, _, .sym _ he _ | .rawPtr _ _, _, .sym _ he _ | .fnDef _ _, _, .sym _ he _
  | .fnPtr _ _, _, .sym _ he _ | .typeVar _, _, .sym _ he _ | .traitType _ _, _, .sym _ he _
  | .never, _, .sym _ he _ => eqUpToErasedRegions_stripPatterns_cong he
  | .array _ _, _, .symSliceAsArray _ _ _ => absurd rfl (hns _)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem evalSymVal_symB_eqUpToErasedRegions_of_ne_slice {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals : SymValEnv ctx} {σ : SymId} {τ_old : SymTy} (hns : ∀ el, τ_old ≠ .slice el) :
    ∀ {τ_sub : SymTy} {a_sub : ctx.carrier τ_sub},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals (.symB σ τ_old) τ_sub a_sub →
      (ovsStripPatternsCore τ_old).eqUpToErasedRegions (ovsStripPatternsCore τ_sub) = true
  | .pattern _ _, _, .pattern hb _ => by
    dsimp only [ovsStripPatternsCore]; exact evalSymVal_symB_eqUpToErasedRegions_of_ne_slice hns hb
  | .pattern _ _, _, .symB _ he _
  | .scalar _, _, .symB _ he _ | .tuple _, _, .symB _ he _ | .array _ _, _, .symB _ he _
  | .slice _, _, .symB _ he _ | .adt _ _ _ _ _, _, .symB _ he _ | .box _, _, .symB _ he _
  | .ref _ _ _, _, .symB _ he _ | .rawPtr _ _, _, .symB _ he _ | .fnDef _ _, _, .symB _ he _
  | .fnPtr _ _, _, .symB _ he _ | .typeVar _, _, .symB _ he _ | .traitType _ _, _, .symB _ he _
  | .never, _, .symB _ he _ => eqUpToErasedRegions_stripPatterns_cong he
  | .array _ _, _, .symBSliceAsArray _ _ _ => absurd rfl (hns _)

/-! ## Section 3: `SymValEnv.StatTypeUniq` & Arbitrary-Multi-Borrow `.symB` Union (`[P1-B107-2]`) -/

/-- Per-field ghost static-loan `EvalSymVal` bundle for multi-field `.symB` reconstruction. -/
def EvalSymValTuplePerFieldExt {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (vals : SymValEnv sc.ctx) :
    (vs : List SymVal) → (τs : List SymTy) → rightProdType (τs.map sc.ctx.carrier) → Prop
  | [], [], _ => True
  | [v], [τ], a =>
    ∃ extShr : Std.ExtTreeMap LLBC.Loan SymTy compare,
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) vals v τ a
  | v₁ :: v₂ :: vs, τ₁ :: τ₂ :: τs, (a₁, a_tl) =>
    (∃ extShr : Std.ExtTreeMap LLBC.Loan SymTy compare,
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) vals v₁ τ₁ a₁) ∧
    EvalSymValTuplePerFieldExt sc vals (v₂ :: vs) (τ₂ :: τs) a_tl
  | _, _, _ => False

private noncomputable def pruneGhostExt {ctx : PolyTyCtx Eff krate fd} (vals : SymValEnv ctx)
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) : Std.ExtTreeMap LLBC.Loan SymTy compare :=
  letI := Classical.propDecidable
  ext.toList.foldl (fun acc p => if decide (∃ a, vals.stat p.1 p.2 = some a) then acc.insert p.1 p.2 else acc) ∅

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem foldl_cond_insert_pres_or_mem (p : LLBC.Loan × SymTy → Bool) :
    ∀ (xs : List (LLBC.Loan × SymTy)) (init : Std.ExtTreeMap LLBC.Loan SymTy compare) (ℓ : LLBC.Loan) (ty : SymTy),
      (∀ kv ∈ xs, kv.1 = ℓ → p kv = true → kv.2 = ty) →
      (init[ℓ]? = some ty ∨ ((ℓ, ty) ∈ xs ∧ p (ℓ, ty) = true)) →
      (xs.foldl (fun acc kv => if p kv then acc.insert kv.1 kv.2 else acc) init)[ℓ]? = some ty
  | [], init, ℓ, ty, _, hor => by
    rcases hor with hi | ⟨hm, _⟩
    · exact hi
    · cases hm
  | kv :: xs, init, ℓ, ty, hval, hor => by
    simp only [List.foldl_cons]
    refine foldl_cond_insert_pres_or_mem p xs _ ℓ ty (fun z hz => hval z (.tail _ hz)) ?_
    cases hpk : p kv with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hor with hi | ⟨hm, hpt⟩
      · exact Or.inl hi
      · rcases List.mem_cons.mp hm with rfl | htl
        · rw [hpt] at hpk; cases hpk
        · exact Or.inr ⟨htl, hpt⟩
    | true =>
      simp only [↓reduceIte]
      by_cases hk : kv.1 = ℓ
      · have hkv : kv.2 = ty := hval kv (.head _) hk hpk
        left; rw [hk, hkv]; simp [Std.ReflCmp.compare_self]
      · have hne : ℓ ≠ kv.1 := fun h => hk h.symm
        have hins : (init.insert kv.1 kv.2)[ℓ]? = init[ℓ]? := by
          simp only [Std.ExtTreeMap.getElem?_insert]
          split
          · rename_i hc; exact absurd (Std.LawfulEqCmp.eq_of_compare hc) hk
          · rfl
        rcases hor with hi | ⟨hm, hpt⟩
        · exact Or.inl (hins.trans hi)
        · rcases List.mem_cons.mp hm with rfl | htl
          · exact absurd rfl hk
          · exact Or.inr ⟨htl, hpt⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem foldl_cond_insert_getElem?_spec (p : LLBC.Loan × SymTy → Bool) (P : LLBC.Loan → SymTy → Prop)
    (hp_sound : ∀ kv, p kv = true → P kv.1 kv.2) :
    ∀ (xs : List (LLBC.Loan × SymTy)) (init : Std.ExtTreeMap LLBC.Loan SymTy compare),
      (∀ ℓ ty, init[ℓ]? = some ty → P ℓ ty) →
      ∀ ℓ ty, (xs.foldl (fun acc kv => if p kv then acc.insert kv.1 kv.2 else acc) init)[ℓ]? = some ty → P ℓ ty
  | [], init, hi, ℓ, ty, h => hi ℓ ty h
  | kv :: xs, init, hi, ℓ, ty, h => by
    simp only [List.foldl_cons] at h
    refine foldl_cond_insert_getElem?_spec p P hp_sound xs _ (fun ℓ' ty' h' => ?_) ℓ ty h
    cases hpk : p kv with
    | false => simp only [hpk, Bool.false_eq_true, ↓reduceIte] at h'; exact hi ℓ' ty' h'
    | true =>
      simp only [hpk, ↓reduceIte, Std.ExtTreeMap.getElem?_insert] at h'
      split at h'
      · rename_i hc; cases h'; rw [← Std.LawfulEqCmp.eq_of_compare hc]; exact hp_sound kv hpk
      · exact hi ℓ' ty' h'

private theorem stat_eq_of_val_ne_none {ctx : PolyTyCtx Eff krate fd} {vals : SymValEnv ctx}
    (huniq : vals.StatTypeUniq) {ℓ : LLBC.Loan} {τ₁ τ₂ : SymTy}
    (h1 : ∃ a, vals.stat ℓ τ₁ = some a) (h2 : ∃ a, vals.stat ℓ τ₂ = some a) : τ₁ = τ₂ :=
  huniq ℓ τ₁ τ₂ (by rcases h1 with ⟨a, ha⟩; simp [ha]) (by rcases h2 with ⟨a, ha⟩; simp [ha])

private theorem pruneGhostExt_sound {ctx : PolyTyCtx Eff krate fd} (vals : SymValEnv ctx)
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) {ℓ : LLBC.Loan} {ty : SymTy}
    (h : (pruneGhostExt vals ext)[ℓ]? = some ty) :
    ∃ a, vals.stat ℓ ty = some a := by
  classical
  dsimp only [pruneGhostExt] at h
  refine foldl_cond_insert_getElem?_spec
    (fun kv => decide (∃ a, vals.stat kv.1 kv.2 = some a))
    (fun k v => ∃ a, vals.stat k v = some a)
    (fun kv hk => decide_eq_true_eq.mp hk) ext.toList ∅ (fun _ _ h0 => by simp at h0) ℓ ty (by
      simpa using h)

private theorem pruneGhostExt_mem {ctx : PolyTyCtx Eff krate fd} (vals : SymValEnv ctx)
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) {ℓ : LLBC.Loan} {ty : SymTy} {a : ctx.carrier ty}
    (hex : ext[ℓ]? = some ty) (hst : vals.stat ℓ ty = some a) :
    (pruneGhostExt vals ext)[ℓ]? = some ty := by
  classical
  dsimp only [pruneGhostExt]
  have hp := foldl_cond_insert_pres_or_mem
    (fun kv => decide (∃ a, vals.stat kv.1 kv.2 = some a))
    ext.toList ∅ ℓ ty
    (fun kv hmem hk _ => by
      have hm := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
      rw [hk, hex] at hm; exact Option.some.inj hm.symm)
    (Or.inr ⟨Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hex, decide_eq_true ⟨a, hst⟩⟩)
  simpa using hp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem symState_empty_withGhostStaticLoans_getStaticLoan?
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) (ℓ : LLBC.Loan) :
    (SymState.empty.withGhostStaticLoans ext).getStaticLoan? ℓ = ext[ℓ]? := by
  cases h : ext[ℓ]? with
  | none =>
    exact SymState.withGhostStaticLoans_getStaticLoan?_none SymState.empty ext rfl h
  | some ty =>
    exact SymState.withGhostStaticLoans_getStaticLoan?_of_mem SymState.empty ext rfl h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
mutual
  private theorem evalSymVal_empty_withGhostStaticLoans_mono {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {vals : SymValEnv ctx} {ext₁ ext₂ : Std.ExtTreeMap LLBC.Loan SymTy compare}
      (hmono : ∀ (ℓ : LLBC.Loan) (ty : SymTy), ext₁[ℓ]? = some ty → (∃ a, vals.stat ℓ ty = some a) → ext₂[ℓ]? = some ty) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans ext₁) vals v τ a →
        EvalSymVal krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans ext₂) vals v τ a
    | _, _, _, .bool b => .bool b
    | _, _, _, .uint uty n u hu => .uint uty n u hu
    | _, _, _, .sint ity n i hi => .sint ity n i hi
    | _, _, _, .char c => .char c
    | _, _, _, .fnDef h1 h2 => .fnDef h1 h2
    | _, _, _, .boxDerefPtr h1 h2 => .boxDerefPtr h1 h2
    | _, _, _, .sym h1 h2 h3 => .sym h1 h2 h3
    | _, _, _, .symB h1 h2 h3 => .symB h1 h2 h3
    | _, _, _, .symSliceAsArray h1 h2 h3 => .symSliceAsArray h1 h2 h3
    | _, _, _, .symBSliceAsArray h1 h2 h3 => .symBSliceAsArray h1 h2 h3
    | _, _, _, .box h => .box (evalSymVal_empty_withGhostStaticLoans_mono hmono h)
    | _, _, _, .borrowMut h => .borrowMut (evalSymVal_empty_withGhostStaticLoans_mono hmono h)
    | _, _, _, .borrowShrStatic h1 h2 h3 h4 => .borrowShrStatic h1 h2 h3 h4
    | _, _, _, .borrowShrDynStatic hstat hng hget heq hc => by
      rw [symState_empty_withGhostStaticLoans_getStaticLoan?] at hstat
      refine .borrowShrDynStatic ?_ hng hget heq hc
      rw [symState_empty_withGhostStaticLoans_getStaticLoan?]
      exact hmono _ _ hstat ⟨_, hget⟩
    | _, _, _, .borrowShrLocal (t_loan := t_l) _ ht hr _ => by
      exfalso; cases t_l with
      | symHole h => cases h <;> simp [SymReadTarget.read?, SymHole.read?, SymState.withGhostStaticLoans, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
      | absHole _ _ _ => simp [SymReadTarget.read?, SymState.withGhostStaticLoans, SymState.findAbs?, SymState.empty] at hr
      | staticLoan _ _ | global _ _ => cases ht
    | _, _, _, .borrowRes (t_loan := t_l) _ ht hr _ => by
      exfalso; cases t_l with
      | symHole h => cases h <;> simp [SymReadTarget.read?, SymHole.read?, SymState.withGhostStaticLoans, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
      | absHole _ _ _ => simp [SymReadTarget.read?, SymState.withGhostStaticLoans, SymState.findAbs?, SymState.empty] at hr
      | staticLoan _ _ | global _ _ => cases ht
    | _, _, _, .loanShr h => .loanShr (evalSymVal_empty_withGhostStaticLoans_mono hmono h)
    | _, _, _, .array h1 h2 h => .array h1 h2 (evalSymValList_empty_withGhostStaticLoans_mono hmono h)
    | _, _, _, .slice h1 h => .slice h1 (evalSymValList_empty_withGhostStaticLoans_mono hmono h)
    | _, _, _, .arrayAsSlice h1 h => .arrayAsSlice h1 (evalSymValList_empty_withGhostStaticLoans_mono hmono h)
    | _, _, _, .sliceAsArray h1 h2 h => .sliceAsArray h1 h2 (evalSymValList_empty_withGhostStaticLoans_mono hmono h)
    | _, _, _, .tuple h1 h2 h3 => .tuple (evalSymValTuple_empty_withGhostStaticLoans_mono hmono h1) h2 h3
    | _, _, _, .pattern h1 h2 => .pattern (evalSymVal_empty_withGhostStaticLoans_mono hmono h1) h2
    | _, _, _, .structAdt h1 h2 h3 => .structAdt h1 (evalSymValTuple_empty_withGhostStaticLoans_mono hmono h2) h3
    | _, _, _, .enumAdt h1 h2 h3 => .enumAdt h1 (evalSymValTuple_empty_withGhostStaticLoans_mono hmono h2) h3

  private theorem evalSymValList_empty_withGhostStaticLoans_mono {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {vals : SymValEnv ctx} {ext₁ ext₂ : Std.ExtTreeMap LLBC.Loan SymTy compare}
      (hmono : ∀ (ℓ : LLBC.Loan) (ty : SymTy), ext₁[ℓ]? = some ty → (∃ a, vals.stat ℓ ty = some a) → ext₂[ℓ]? = some ty) :
      ∀ {es : List SymVal} {el : SymTy} {as' : List (ctx.carrier el)},
        EvalSymValList krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans ext₁) vals es el as' →
        EvalSymValList krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans ext₂) vals es el as'
    | _, _, _, .nil el => .nil el
    | _, _, _, .cons h1 h2 => .cons (evalSymVal_empty_withGhostStaticLoans_mono hmono h1) (evalSymValList_empty_withGhostStaticLoans_mono hmono h2)

  private theorem evalSymValTuple_empty_withGhostStaticLoans_mono {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {vals : SymValEnv ctx} {ext₁ ext₂ : Std.ExtTreeMap LLBC.Loan SymTy compare}
      (hmono : ∀ (ℓ : LLBC.Loan) (ty : SymTy), ext₁[ℓ]? = some ty → (∃ a, vals.stat ℓ ty = some a) → ext₂[ℓ]? = some ty) :
      ∀ {fs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans ext₁) vals fs τs tup →
        EvalSymValTuple krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans ext₂) vals fs τs tup
    | _, _, _, .nil => .nil
    | _, _, _, .single h => .single (evalSymVal_empty_withGhostStaticLoans_mono hmono h)
    | _, _, _, .cons h1 h2 => .cons (evalSymVal_empty_withGhostStaticLoans_mono hmono h1) (evalSymValTuple_empty_withGhostStaticLoans_mono hmono h2)
end

private theorem mergePrunedGhostExt_exists {ctx : PolyTyCtx Eff krate fd} {vals : SymValEnv ctx}
    (huniq : vals.StatTypeUniq) (ext₁ ext₂ : Std.ExtTreeMap LLBC.Loan SymTy compare) :
    ∃ ext : Std.ExtTreeMap LLBC.Loan SymTy compare,
      (∀ (ℓ : LLBC.Loan) (ty : SymTy), (pruneGhostExt vals ext₁)[ℓ]? = some ty → ext[ℓ]? = some ty) ∧
      (∀ (ℓ : LLBC.Loan) (ty : SymTy), (pruneGhostExt vals ext₂)[ℓ]? = some ty → ext[ℓ]? = some ty) := by
  let p₁ := pruneGhostExt vals ext₁
  let p₂ := pruneGhostExt vals ext₂
  let merged := p₁.toList.foldl (fun acc kv => if (fun _ => true) kv then acc.insert kv.1 kv.2 else acc) p₂
  refine ⟨merged, fun ℓ ty h1 => ?_, fun ℓ ty h2 => ?_⟩
  · exact foldl_cond_insert_pres_or_mem (fun _ => true) p₁.toList p₂ ℓ ty
      (fun kv hmem hk _ => by
        have hm := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
        rw [hk, h1] at hm; exact Option.some.inj hm.symm)
      (Or.inr ⟨Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr h1, rfl⟩)
  · exact foldl_cond_insert_pres_or_mem (fun _ => true) p₁.toList p₂ ℓ ty
      (fun kv hmem hk _ => by
        have hm := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
        rw [hk] at hm
        exact stat_eq_of_val_ne_none huniq (pruneGhostExt_sound vals ext₁ hm) (pruneGhostExt_sound vals ext₂ h2))
      (Or.inl h2)

theorem evalSymValTuple_of_perFieldExt_of_statUniq {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) {vals : SymValEnv sc.ctx}
    (huniq : vals.StatTypeUniq) :
    ∀ (vs : List SymVal) (τs : List SymTy) (tup : rightProdType (τs.map sc.ctx.carrier)),
      vs.length = τs.length →
      EvalSymValTuplePerFieldExt sc vals vs τs tup →
      ∃ extShr : Std.ExtTreeMap LLBC.Loan SymTy compare,
        EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) vals vs τs tup
  | [], [], _, _, _ => ⟨∅, .nil⟩
  | [v], [τ], a, _, ⟨ext, hev⟩ => ⟨ext, .single hev⟩
  | v₁ :: v₂ :: vs, τ₁ :: τ₂ :: τs, (a₁, a_tl), hlen, ⟨⟨ext₁, hev₁⟩, htl⟩ => by
    obtain ⟨ext₂, hev₂⟩ := evalSymValTuple_of_perFieldExt_of_statUniq sc huniq (v₂ :: vs) (τ₂ :: τs) a_tl (Nat.succ.inj hlen) htl
    obtain ⟨ext, h1, h2⟩ := mergePrunedGhostExt_exists huniq ext₁ ext₂
    have hev₁' := evalSymVal_empty_withGhostStaticLoans_mono (fun ℓ ty hx ⟨a, ha⟩ => h1 ℓ ty (pruneGhostExt_mem vals ext₁ hx ha)) hev₁
    have hev₂' := evalSymValTuple_empty_withGhostStaticLoans_mono (fun ℓ ty hx ⟨a, ha⟩ => h2 ℓ ty (pruneGhostExt_mem vals ext₂ hx ha)) hev₂
    exact ⟨ext, .cons hev₁' hev₂'⟩
  | [], _ :: _, _, hlen, _ | _ :: _, [], _, hlen, _ => by cases hlen
  | [_], _ :: _ :: _, _, hlen, _ | _ :: _ :: _, [_], _, hlen, _ => by simp at hlen

end ExpandAdtEraseAndStatUniqSec

end Aeneas.IrisWP

