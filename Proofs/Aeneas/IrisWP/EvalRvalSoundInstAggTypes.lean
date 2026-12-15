/-
  Phase-2 Aggregate/Repeat Type Compatibility & Entry Resolution
  (`Aeneas.IrisWP.EvalRvalSoundInstAggTypes`, Milestone `M58` Part 2 / Instantiation Bridge).

  Target module path: `Proofs.Aeneas.IrisWP.EvalRvalSoundInstAggTypes`
  Provides:
  - `symTy_eqUpToRegions_{iff_regionShapeEq, refl, symm, trans, tuple_right, adt_right}`
  - `ers_inst_{structFieldSymTys, enumVariantFieldSymTys}_eqUpToRegions`
  - `ers_inst_destTy_compat` & `ers_inst_strip_{tuple, unit_tuple, struct, enum, array}_compat`
  - `ers_inst_enum_disc_eq`
  - `#5` (`ers_inst_pendingEntry_operandTy_resolves`) & `#6` (`ers_inst_repeatEntry_operandTy_resolves`)
-/
import Proofs.Aeneas.IrisWP.EvalRvalSoundInstCore
import Proofs.Aeneas.IrisWP.OwnStatePlaceHole
import Proofs.LLBC.ValOwnHoles
import Proofs.LLBC.LivePlaceAlgebra
import Proofs.LLBC.ExprValWP
import Proofs.LLBC.AstTactics
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.ITree.Tactics

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_getTypeDecl?_some_lt {krate : MiniRust.LLBC.Crate} {id : TypeDeclId}
    {td : MiniRust.LLBC.TypeDecl} (h : _root_.MiniRust.LLBC.getTypeDecl? krate id = some td) :
    id < krate.typeDecls.size ∧ krate.typeDecls[id]? = some (some td) := by
  unfold _root_.MiniRust.LLBC.getTypeDecl? at h
  by_cases hlt : id < krate.typeDecls.size
  · simp only [Array.getElem?_eq_getElem hlt, Option.join_some] at h
    exact ⟨hlt, by simp [Array.getElem?_eq_getElem hlt, h]⟩
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h; simp at h

private theorem ers_inst_tyLowers_adt_def
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    {tref : MiniRust.LLBC.TypeDeclRef} {tyId : PolyTyId}
    (hnb_tref : isNonNullRef krate tref = false)
    (hnb_box : isLoweredBoxTy krate (.Adt tref) = false)
    (hnb_dm : isDynMetadataTy krate (.Adt tref) = false)
    (hnotStr : tref.builtin ≠ some .Str)
    (hty : TyLowers ctx.krate ctx.ptrSize pc.bundle (.Adt tref) tyId)
    (hkrate : ctx.krate = krate) :
    ∃ tArgs cArgs trArgs,
      pc.bundle.polyTypes[tyId]? = some (.Adt tref.id tArgs cArgs trArgs) := by
  have hty' : checkTyLowersAux krate ctx.ptrSize pc.bundle (.Adt tref) tyId 64 = true := by
    rw [← hkrate]; exact hty
  unfold checkTyLowersAux at hty'
  cases hget : pc.bundle.polyTypes[tyId]? with
  | none => rw [hget] at hty'; simp at hty'
  | some def_ =>
    rw [hget] at hty'; dsimp only at hty'
    have hbox_f := hnb_box
    unfold isLoweredBoxTy at hbox_f; dsimp only at hbox_f
    have hnn_f : isNonNullRef krate tref = false := hnb_tref
    have hdm_f := hnb_dm
    unfold isDynMetadataTy at hdm_f; dsimp only at hdm_f
    have hstr_f : (tref.builtin == some _root_.MiniRust.LLBC.BuiltinTy.Str) = false := by
      cases hb : tref.builtin with
      | none => rfl
      | some b => cases b <;> first | rfl | exact False.elim (hnotStr hb)
    simp only [hbox_f, Bool.false_eq_true, ↓reduceIte, hnn_f, hdm_f, hstr_f] at hty'
    cases def_ with
    | Adt did tArgs cArgs trArgs =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hty'
      obtain rfl : tref.id = did := hty'.1.1.1
      exact ⟨tArgs, cArgs, trArgs, rfl⟩
    | _ => simp at hty'


/-! ## Section 1: `eqUpToRegions` Helpers, `Compat` Stripping, & Entry Type Resolution (`#5`, `#6`) -/

section EntryTypeResolution

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem eqUpToRegions_tuple_nil_nil : (SymTy.tuple []).eqUpToRegions (.tuple []) = true := by cbv

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem eqUpToRegions_tuple_nil_cons (b : SymTy) (ys : List SymTy) :
    (SymTy.tuple []).eqUpToRegions (.tuple (b :: ys)) = false := by cbv

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem eqUpToRegions_tuple_cons_nil (a : SymTy) (xs : List SymTy) :
    (SymTy.tuple (a :: xs)).eqUpToRegions (.tuple []) = false := by cbv

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem eqUpToRegions_tuple_cons (a b : SymTy) (xs ys : List SymTy) :
    (SymTy.tuple (a :: xs)).eqUpToRegions (.tuple (b :: ys)) =
      (a.eqUpToRegions b && (SymTy.tuple xs).eqUpToRegions (.tuple ys)) := by cbv

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem eqUpToRegions_traitList_nil_nil :
    (SymTraitRef.traitImpl 0 [] [] [] []).eqUpToRegions (.traitImpl 0 [] [] [] []) = true := by cbv

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem eqUpToRegions_traitList_nil_cons (b : SymTraitRef) (ys : List SymTraitRef) :
    (SymTraitRef.traitImpl 0 [] [] [] []).eqUpToRegions (.traitImpl 0 [] [] [] (b :: ys)) = false := by cbv

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem eqUpToRegions_traitList_cons_nil (a : SymTraitRef) (xs : List SymTraitRef) :
    (SymTraitRef.traitImpl 0 [] [] [] (a :: xs)).eqUpToRegions (.traitImpl 0 [] [] [] []) = false := by cbv

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem eqUpToRegions_traitList_cons (a b : SymTraitRef) (xs ys : List SymTraitRef) :
    (SymTraitRef.traitImpl 0 [] [] [] (a :: xs)).eqUpToRegions (.traitImpl 0 [] [] [] (b :: ys)) =
      (a.eqUpToRegions b && (SymTraitRef.traitImpl 0 [] [] [] xs).eqUpToRegions (.traitImpl 0 [] [] [] ys)) := by cbv

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem eqUpToRegions_assocList_nil_nil :
    (SymTraitRef.builtinOrAuto 0 []).eqUpToRegions (.builtinOrAuto 0 []) = true := by cbv

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem eqUpToRegions_assocList_nil_cons (b : AssocTypeId × SymTy) (ys : List (AssocTypeId × SymTy)) :
    (SymTraitRef.builtinOrAuto 0 []).eqUpToRegions (.builtinOrAuto 0 (b :: ys)) = false := by cbv

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem eqUpToRegions_assocList_cons_nil (a : AssocTypeId × SymTy) (xs : List (AssocTypeId × SymTy)) :
    (SymTraitRef.builtinOrAuto 0 (a :: xs)).eqUpToRegions (.builtinOrAuto 0 []) = false := by cbv

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem eqUpToRegions_assocList_cons (a b : AssocTypeId × SymTy) (xs ys : List (AssocTypeId × SymTy)) :
    (SymTraitRef.builtinOrAuto 0 (a :: xs)).eqUpToRegions (.builtinOrAuto 0 (b :: ys)) =
      ((a.1 == b.1) && a.2.eqUpToRegions b.2 &&
        (SymTraitRef.builtinOrAuto 0 xs).eqUpToRegions (.builtinOrAuto 0 ys)) := by cbv

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem eqUpToRegions_adt_eq (id₁ id₂ : TypeDeclId) (rs₁ rs₂ : List RegionVar)
    (ts₁ ts₂ : List SymTy) (cs₁ cs₂ : List Int) (trs₁ trs₂ : List SymTraitRef) :
    (SymTy.adt id₁ rs₁ ts₁ cs₁ trs₁).eqUpToRegions (.adt id₂ rs₂ ts₂ cs₂ trs₂) =
      ((id₁ == id₂) && (cs₁ == cs₂) &&
        (SymTy.tuple ts₁).eqUpToRegions (.tuple ts₂) &&
        (SymTraitRef.traitImpl 0 [] [] [] trs₁).eqUpToRegions (.traitImpl 0 [] [] [] trs₂)) := by cbv

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem eqUpToRegions_fnPtr_eq (in₁ in₂ : List SymTy) (o₁ o₂ : SymTy) :
    (SymTy.fnPtr in₁ o₁).eqUpToRegions (.fnPtr in₂ o₂) =
      ((SymTy.tuple in₁).eqUpToRegions (.tuple in₂) && o₁.eqUpToRegions o₂) := by cbv

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem eqUpToRegions_traitImpl_eq (id₁ id₂ : TraitImplId) (rs₁ rs₂ : List RegionVar)
    (ts₁ ts₂ : List SymTy) (cs₁ cs₂ : List Int) (trs₁ trs₂ : List SymTraitRef) :
    (SymTraitRef.traitImpl id₁ rs₁ ts₁ cs₁ trs₁).eqUpToRegions (.traitImpl id₂ rs₂ ts₂ cs₂ trs₂) =
      ((id₁ == id₂) && (cs₁ == cs₂) &&
        (SymTy.tuple ts₁).eqUpToRegions (.tuple ts₂) &&
        (SymTraitRef.traitImpl 0 [] [] [] trs₁).eqUpToRegions (.traitImpl 0 [] [] [] trs₂)) := by cbv

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_attach_map_eq {α β : Type} (xs : List α) (f : α → β)
    (g : {x : α // x ∈ xs} → β) (h : ∀ p, g p = f p.1) :
    xs.attach.map g = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.map_cons, List.map_cons, List.map_map]
    exact congr (congrArg List.cons (h ⟨x, .head _⟩))
      (ih (fun p => g ⟨p.1, .tail _ p.2⟩) (fun p => h _))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeErase_scalar (s : ScalarTy) : ophShapeErase (.scalar s) = .scalar s := by
  rw [ophShapeErase.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeErase_tuple (es : List SymTy) :
    ophShapeErase (.tuple es) = .tuple (es.map ophShapeErase) := by
  rw [ophShapeErase.eq_def]; dsimp only; rw [ers_attach_map_eq _ ophShapeErase _ (fun _ => rfl)]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeErase_array (e : SymTy) (l : Nat) :
    ophShapeErase (.array e l) = .array (ophShapeErase e) l := by
  rw [ophShapeErase.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeErase_slice (e : SymTy) : ophShapeErase (.slice e) = .slice (ophShapeErase e) := by
  rw [ophShapeErase.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeErase_adt (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) :
    ophShapeErase (.adt id rs ts cs trs) = .adt id [] (ts.map ophShapeErase) cs (trs.map ophShapeEraseTr) := by
  rw [ophShapeErase.eq_def]; dsimp only
  rw [ers_attach_map_eq _ ophShapeErase _ (fun _ => rfl), ers_attach_map_eq _ ophShapeEraseTr _ (fun _ => rfl)]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeErase_box (e : SymTy) : ophShapeErase (.box e) = .box (ophShapeErase e) := by
  rw [ophShapeErase.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeErase_ref (r : RegionVar) (e : SymTy) (k : RefKind) :
    ophShapeErase (.ref r e k) = .ref .erased (ophShapeErase e) k := by
  rw [ophShapeErase.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeErase_rawPtr (e : SymTy) (k : RefKind) :
    ophShapeErase (.rawPtr e k) = .rawPtr (ophShapeErase e) k := by
  rw [ophShapeErase.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeErase_pattern (b : SymTy) (p : TypePattern) :
    ophShapeErase (.pattern b p) = .pattern (ophShapeErase b) p := by
  rw [ophShapeErase.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeErase_fnDef (f : FnPtr) (r : List RegionVar) :
    ophShapeErase (.fnDef f r) = .fnDef f [] := by
  rw [ophShapeErase.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeErase_fnPtr (ins : List SymTy) (o : SymTy) :
    ophShapeErase (.fnPtr ins o) = .fnPtr (ins.map ophShapeErase) (ophShapeErase o) := by
  rw [ophShapeErase.eq_def]; dsimp only; rw [ers_attach_map_eq _ ophShapeErase _ (fun _ => rfl)]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeErase_typeVar (v : TypeVarId) : ophShapeErase (.typeVar v) = .typeVar v := by
  rw [ophShapeErase.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeErase_traitType (tr : SymTraitRef) (a : AssocTypeId) :
    ophShapeErase (.traitType tr a) = .traitType (ophShapeEraseTr tr) a := by
  rw [ophShapeErase.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeErase_never : ophShapeErase .never = .never := by
  rw [ophShapeErase.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeEraseTr_clause (c : TraitClauseId) : ophShapeEraseTr (.clause c) = .clause c := by
  rw [ophShapeEraseTr.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeEraseTr_parentClause (b : SymTraitRef) (c : TraitClauseId) :
    ophShapeEraseTr (.parentClause b c) = .parentClause (ophShapeEraseTr b) c := by
  rw [ophShapeEraseTr.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeEraseTr_itemClause (b : SymTraitRef) (a : AssocTypeId) (c : TraitClauseId) :
    ophShapeEraseTr (.itemClause b a c) = .itemClause (ophShapeEraseTr b) a c := by
  rw [ophShapeEraseTr.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeEraseTr_traitImpl (id : TraitImplId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) :
    ophShapeEraseTr (.traitImpl id rs ts cs trs) = .traitImpl id [] (ts.map ophShapeErase) cs (trs.map ophShapeEraseTr) := by
  rw [ophShapeEraseTr.eq_def]; dsimp only
  rw [ers_attach_map_eq _ ophShapeErase _ (fun _ => rfl), ers_attach_map_eq _ ophShapeEraseTr _ (fun _ => rfl)]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeEraseTr_builtinOrAuto (t : TraitDeclId) (assocTys : List (AssocTypeId × SymTy)) :
    ophShapeEraseTr (.builtinOrAuto t assocTys) = .builtinOrAuto t (assocTys.map fun p => (p.1, ophShapeErase p.2)) := by
  rw [ophShapeEraseTr.eq_def]; dsimp only
  rw [ers_attach_map_eq assocTys (fun p => (p.1, ophShapeErase p.2)) _ (fun ⟨_, _⟩ => rfl)]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ophShapeEraseTr_selfId : ophShapeEraseTr .selfId = .selfId := by
  rw [ophShapeEraseTr.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem eqUpToRegions_builtinOrAuto_eq (t₁ t₂ : TraitDeclId)
    (as₁ as₂ : List (AssocTypeId × SymTy)) :
    (SymTraitRef.builtinOrAuto t₁ as₁).eqUpToRegions (.builtinOrAuto t₂ as₂) =
      ((t₁ == t₂) && (SymTraitRef.builtinOrAuto 0 as₁).eqUpToRegions (.builtinOrAuto 0 as₂)) := by
  conv => lhs; rw [SymTraitRef.eqUpToRegions.eq_def]
  conv => rhs; rhs; rw [SymTraitRef.eqUpToRegions.eq_def]
  simp only [beq_self_eq_true, Bool.true_and]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_eqUpToRegions_ty_step
    (τ₁ τ₂ : SymTy)
    (htys : ∀ x₁ x₂ : SymTy, sizeOf x₁ < sizeOf τ₁ →
      (x₁.eqUpToRegions x₂ = true → ophShapeErase x₁ = ophShapeErase x₂) ∧
      (ophShapeErase x₁ = ophShapeErase x₂ → x₁.eqUpToRegions x₂ = true))
    (htrs : ∀ tr₁ tr₂ : SymTraitRef, sizeOf tr₁ < sizeOf τ₁ →
      (tr₁.eqUpToRegions tr₂ = true → ophShapeEraseTr tr₁ = ophShapeEraseTr tr₂) ∧
      (ophShapeEraseTr tr₁ = ophShapeEraseTr tr₂ → tr₁.eqUpToRegions tr₂ = true))
    (htsl : ∀ ts₁ ts₂ : List SymTy, sizeOf ts₁ ≤ sizeOf τ₁ →
      ((SymTy.tuple ts₁).eqUpToRegions (.tuple ts₂) = true → ts₁.map ophShapeErase = ts₂.map ophShapeErase) ∧
      (ts₁.map ophShapeErase = ts₂.map ophShapeErase → (SymTy.tuple ts₁).eqUpToRegions (.tuple ts₂) = true))
    (hrsl : ∀ rs₁ rs₂ : List SymTraitRef, sizeOf rs₁ < sizeOf τ₁ →
      ((SymTraitRef.traitImpl 0 [] [] [] rs₁).eqUpToRegions (.traitImpl 0 [] [] [] rs₂) = true →
        rs₁.map ophShapeEraseTr = rs₂.map ophShapeEraseTr) ∧
      (rs₁.map ophShapeEraseTr = rs₂.map ophShapeEraseTr →
        (SymTraitRef.traitImpl 0 [] [] [] rs₁).eqUpToRegions (.traitImpl 0 [] [] [] rs₂) = true)) :
    (τ₁.eqUpToRegions τ₂ = true → ophShapeErase τ₁ = ophShapeErase τ₂) ∧
    (ophShapeErase τ₁ = ophShapeErase τ₂ → τ₁.eqUpToRegions τ₂ = true) := by
  cases τ₁ with
  | scalar s1 =>
    cases τ₂ with
    | scalar s2 =>
      constructor
      · intro h
        rw [show (SymTy.scalar s1).eqUpToRegions (.scalar s2) = (s1 == s2) from by cbv] at h
        have hse : s1 = s2 := by
          cases s1 with
          | Bool => cases s2 <;> first | rfl | exact False.elim (Bool.false_ne_true h)
          | Char => cases s2 <;> first | rfl | exact False.elim (Bool.false_ne_true h)
          | Integer a => cases s2 with
            | Integer b =>
              have : a = b := by
                cases a with
                | Signed x => cases b with
                  | Signed y => cases x <;> cases y <;> first | rfl | (exfalso; revert h; decide)
                  | Unsigned _ => cases h
                | Unsigned x => cases b with
                  | Unsigned y => cases x <;> cases y <;> first | rfl | (exfalso; revert h; decide)
                  | Signed _ => cases h
              subst this; rfl
            | _ => cases h
          | Float a => cases s2 with
            | Float b =>
              have hab : (a == b) = true := h
              rw [beq_iff_eq] at hab; subst hab; rfl
            | _ => cases h
        subst hse; rfl
      · intro h
        simp only [ophShapeErase_scalar] at h
        injection h with hs; subst hs
        rw [show (SymTy.scalar s1).eqUpToRegions (.scalar s1) = (s1 == s1) from by cbv]
        cases s1 with
        | Bool | Char => rfl
        | Integer a => cases a with
          | Signed x => cases x <;> rfl
          | Unsigned x => cases x <;> rfl
        | Float a => exact beq_self_eq_true a
    | _ =>
      constructor
      · intro h; rw [SymTy.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeErase_scalar, ophShapeErase_tuple, ophShapeErase_array, ophShapeErase_slice,
          ophShapeErase_adt, ophShapeErase_box, ophShapeErase_ref, ophShapeErase_rawPtr,
          ophShapeErase_pattern, ophShapeErase_fnDef, ophShapeErase_fnPtr, ophShapeErase_typeVar,
          ophShapeErase_traitType, ophShapeErase_never] at h
        cases h
  | tuple es1 =>
    cases τ₂ with
    | tuple es2 =>
      have h0_iff := htsl es1 es2 (by simp only [SymTy.tuple.sizeOf_spec]; omega)
      constructor
      · intro h; rw [ophShapeErase_tuple, ophShapeErase_tuple, h0_iff.1 h]
      · intro h; simp only [ophShapeErase_tuple] at h; injection h with h0; exact h0_iff.2 h0
    | _ =>
      constructor
      · intro h; rw [SymTy.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeErase_scalar, ophShapeErase_tuple, ophShapeErase_array, ophShapeErase_slice,
          ophShapeErase_adt, ophShapeErase_box, ophShapeErase_ref, ophShapeErase_rawPtr,
          ophShapeErase_pattern, ophShapeErase_fnDef, ophShapeErase_fnPtr, ophShapeErase_typeVar,
          ophShapeErase_traitType, ophShapeErase_never] at h
        cases h
  | array e1 l1 =>
    cases τ₂ with
    | array e2 l2 =>
      have he := htys e1 e2 (by simp only [SymTy.array.sizeOf_spec]; omega)
      constructor
      · intro h
        rw [show (SymTy.array e1 l1).eqUpToRegions (.array e2 l2) = (e1.eqUpToRegions e2 && (l1 == l2)) from by cbv,
            Bool.and_eq_true, beq_iff_eq] at h
        rw [ophShapeErase_array, ophShapeErase_array, he.1 h.1, h.2]
      · intro h
        simp only [ophShapeErase_array] at h; injection h with h1 h2
        rw [show (SymTy.array e1 l1).eqUpToRegions (.array e2 l2) = (e1.eqUpToRegions e2 && (l1 == l2)) from by cbv,
            Bool.and_eq_true, beq_iff_eq]
        exact ⟨he.2 h1, h2⟩
    | _ =>
      constructor
      · intro h; rw [SymTy.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeErase_scalar, ophShapeErase_tuple, ophShapeErase_array, ophShapeErase_slice,
          ophShapeErase_adt, ophShapeErase_box, ophShapeErase_ref, ophShapeErase_rawPtr,
          ophShapeErase_pattern, ophShapeErase_fnDef, ophShapeErase_fnPtr, ophShapeErase_typeVar,
          ophShapeErase_traitType, ophShapeErase_never] at h
        cases h
  | slice e1 =>
    cases τ₂ with
    | slice e2 =>
      have he := htys e1 e2 (by simp only [SymTy.slice.sizeOf_spec]; omega)
      constructor
      · intro h
        rw [show (SymTy.slice e1).eqUpToRegions (.slice e2) = e1.eqUpToRegions e2 from by cbv] at h
        rw [ophShapeErase_slice, ophShapeErase_slice, he.1 h]
      · intro h
        simp only [ophShapeErase_slice] at h; injection h with h1
        rw [show (SymTy.slice e1).eqUpToRegions (.slice e2) = e1.eqUpToRegions e2 from by cbv]
        exact he.2 h1
    | _ =>
      constructor
      · intro h; rw [SymTy.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeErase_scalar, ophShapeErase_tuple, ophShapeErase_array, ophShapeErase_slice,
          ophShapeErase_adt, ophShapeErase_box, ophShapeErase_ref, ophShapeErase_rawPtr,
          ophShapeErase_pattern, ophShapeErase_fnDef, ophShapeErase_fnPtr, ophShapeErase_typeVar,
          ophShapeErase_traitType, ophShapeErase_never] at h
        cases h
  | adt id1 rs1 ts1 cs1 trs1 =>
    cases τ₂ with
    | adt id2 rs2 ts2 cs2 trs2 =>
      have hts' := htsl ts1 ts2 (by simp only [SymTy.adt.sizeOf_spec]; omega)
      have hrs' := hrsl trs1 trs2 (by simp only [SymTy.adt.sizeOf_spec]; omega)
      constructor
      · intro h
        rw [eqUpToRegions_adt_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
        rcases h with ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩
        rw [ophShapeErase_adt, ophShapeErase_adt, hts'.1 h1, hrs'.1 h2]
      · intro h
        simp only [ophShapeErase_adt] at h
        injection h with hi _ h1 hc h2; subst hi hc
        rw [eqUpToRegions_adt_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
        exact ⟨⟨⟨rfl, rfl⟩, hts'.2 h1⟩, hrs'.2 h2⟩
    | _ =>
      constructor
      · intro h; rw [SymTy.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeErase_scalar, ophShapeErase_tuple, ophShapeErase_array, ophShapeErase_slice,
          ophShapeErase_adt, ophShapeErase_box, ophShapeErase_ref, ophShapeErase_rawPtr,
          ophShapeErase_pattern, ophShapeErase_fnDef, ophShapeErase_fnPtr, ophShapeErase_typeVar,
          ophShapeErase_traitType, ophShapeErase_never] at h
        cases h
  | box e1 =>
    cases τ₂ with
    | box e2 =>
      have he := htys e1 e2 (by simp only [SymTy.box.sizeOf_spec]; omega)
      constructor
      · intro h
        rw [show (SymTy.box e1).eqUpToRegions (.box e2) = e1.eqUpToRegions e2 from by cbv] at h
        rw [ophShapeErase_box, ophShapeErase_box, he.1 h]
      · intro h
        simp only [ophShapeErase_box] at h; injection h with h1
        rw [show (SymTy.box e1).eqUpToRegions (.box e2) = e1.eqUpToRegions e2 from by cbv]; exact he.2 h1
    | _ =>
      constructor
      · intro h; rw [SymTy.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeErase_scalar, ophShapeErase_tuple, ophShapeErase_array, ophShapeErase_slice,
          ophShapeErase_adt, ophShapeErase_box, ophShapeErase_ref, ophShapeErase_rawPtr,
          ophShapeErase_pattern, ophShapeErase_fnDef, ophShapeErase_fnPtr, ophShapeErase_typeVar,
          ophShapeErase_traitType, ophShapeErase_never] at h
        cases h
  | ref r1 e1 k1 =>
    cases τ₂ with
    | ref r2 e2 k2 =>
      have he := htys e1 e2 (by simp only [SymTy.ref.sizeOf_spec]; omega)
      constructor
      · intro h
        rw [show (SymTy.ref r1 e1 k1).eqUpToRegions (.ref r2 e2 k2) = ((k1 == k2) && e1.eqUpToRegions e2) from by cbv,
            Bool.and_eq_true] at h
        have hk : k1 = k2 := by cases k1 <;> cases k2 <;> first | rfl | exact False.elim (Bool.false_ne_true h.1)
        rw [ophShapeErase_ref, ophShapeErase_ref, he.1 h.2, hk]
      · intro h
        simp only [ophShapeErase_ref] at h; injection h with _ h1 h2
        rw [show (SymTy.ref r1 e1 k1).eqUpToRegions (.ref r2 e2 k2) = ((k1 == k2) && e1.eqUpToRegions e2) from by cbv,
            Bool.and_eq_true]
        refine ⟨by subst h2; cases k1 <;> rfl, he.2 h1⟩
    | _ =>
      constructor
      · intro h; rw [SymTy.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeErase_scalar, ophShapeErase_tuple, ophShapeErase_array, ophShapeErase_slice,
          ophShapeErase_adt, ophShapeErase_box, ophShapeErase_ref, ophShapeErase_rawPtr,
          ophShapeErase_pattern, ophShapeErase_fnDef, ophShapeErase_fnPtr, ophShapeErase_typeVar,
          ophShapeErase_traitType, ophShapeErase_never] at h
        cases h
  | rawPtr e1 k1 =>
    cases τ₂ with
    | rawPtr e2 k2 =>
      have he := htys e1 e2 (by simp only [SymTy.rawPtr.sizeOf_spec]; omega)
      constructor
      · intro h
        rw [show (SymTy.rawPtr e1 k1).eqUpToRegions (.rawPtr e2 k2) = ((k1 == k2) && e1.eqUpToRegions e2) from by cbv,
            Bool.and_eq_true] at h
        have hk : k1 = k2 := by cases k1 <;> cases k2 <;> first | rfl | exact False.elim (Bool.false_ne_true h.1)
        rw [ophShapeErase_rawPtr, ophShapeErase_rawPtr, he.1 h.2, hk]
      · intro h
        simp only [ophShapeErase_rawPtr] at h; injection h with h1 h2
        rw [show (SymTy.rawPtr e1 k1).eqUpToRegions (.rawPtr e2 k2) = ((k1 == k2) && e1.eqUpToRegions e2) from by cbv,
            Bool.and_eq_true]
        refine ⟨by subst h2; cases k1 <;> rfl, he.2 h1⟩
    | _ =>
      constructor
      · intro h; rw [SymTy.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeErase_scalar, ophShapeErase_tuple, ophShapeErase_array, ophShapeErase_slice,
          ophShapeErase_adt, ophShapeErase_box, ophShapeErase_ref, ophShapeErase_rawPtr,
          ophShapeErase_pattern, ophShapeErase_fnDef, ophShapeErase_fnPtr, ophShapeErase_typeVar,
          ophShapeErase_traitType, ophShapeErase_never] at h
        cases h
  | pattern b1 p1 =>
    cases τ₂ with
    | pattern b2 p2 =>
      have hb := htys b1 b2 (by simp only [SymTy.pattern.sizeOf_spec]; omega)
      constructor
      · intro h
        rw [show (SymTy.pattern b1 p1).eqUpToRegions (.pattern b2 p2) = (b1.eqUpToRegions b2 && (p1 == p2)) from by cbv,
            Bool.and_eq_true, beq_iff_eq] at h
        rw [ophShapeErase_pattern, ophShapeErase_pattern, hb.1 h.1, h.2]
      · intro h
        simp only [ophShapeErase_pattern] at h; injection h with h1 h2
        rw [show (SymTy.pattern b1 p1).eqUpToRegions (.pattern b2 p2) = (b1.eqUpToRegions b2 && (p1 == p2)) from by cbv,
            Bool.and_eq_true, beq_iff_eq]
        exact ⟨hb.2 h1, h2⟩
    | _ =>
      constructor
      · intro h; rw [SymTy.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeErase_scalar, ophShapeErase_tuple, ophShapeErase_array, ophShapeErase_slice,
          ophShapeErase_adt, ophShapeErase_box, ophShapeErase_ref, ophShapeErase_rawPtr,
          ophShapeErase_pattern, ophShapeErase_fnDef, ophShapeErase_fnPtr, ophShapeErase_typeVar,
          ophShapeErase_traitType, ophShapeErase_never] at h
        cases h
  | fnDef f1 r1 =>
    cases τ₂ with
    | fnDef f2 r2 =>
      constructor
      · intro h
        rw [show (SymTy.fnDef f1 r1).eqUpToRegions (.fnDef f2 r2) = (f1 == f2) from by cbv, beq_iff_eq] at h
        rw [ophShapeErase_fnDef, ophShapeErase_fnDef, h]
      · intro h
        simp only [ophShapeErase_fnDef] at h; injection h with h1; subst h1
        rw [show (SymTy.fnDef f1 r1).eqUpToRegions (.fnDef f1 r2) = (f1 == f1) from by cbv, beq_iff_eq]
    | _ =>
      constructor
      · intro h; rw [SymTy.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeErase_scalar, ophShapeErase_tuple, ophShapeErase_array, ophShapeErase_slice,
          ophShapeErase_adt, ophShapeErase_box, ophShapeErase_ref, ophShapeErase_rawPtr,
          ophShapeErase_pattern, ophShapeErase_fnDef, ophShapeErase_fnPtr, ophShapeErase_typeVar,
          ophShapeErase_traitType, ophShapeErase_never] at h
        cases h
  | fnPtr in1 o1 =>
    cases τ₂ with
    | fnPtr in2 o2 =>
      have hin := htsl in1 in2 (by simp only [SymTy.fnPtr.sizeOf_spec]; omega)
      have ho := htys o1 o2 (by simp only [SymTy.fnPtr.sizeOf_spec]; omega)
      constructor
      · intro h
        rw [eqUpToRegions_fnPtr_eq, Bool.and_eq_true] at h
        rw [ophShapeErase_fnPtr, ophShapeErase_fnPtr, hin.1 h.1, ho.1 h.2]
      · intro h
        simp only [ophShapeErase_fnPtr] at h; injection h with h1 h2
        rw [eqUpToRegions_fnPtr_eq, Bool.and_eq_true]; exact ⟨hin.2 h1, ho.2 h2⟩
    | _ =>
      constructor
      · intro h; rw [SymTy.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeErase_scalar, ophShapeErase_tuple, ophShapeErase_array, ophShapeErase_slice,
          ophShapeErase_adt, ophShapeErase_box, ophShapeErase_ref, ophShapeErase_rawPtr,
          ophShapeErase_pattern, ophShapeErase_fnDef, ophShapeErase_fnPtr, ophShapeErase_typeVar,
          ophShapeErase_traitType, ophShapeErase_never] at h
        cases h
  | typeVar v1 =>
    cases τ₂ with
    | typeVar v2 =>
      constructor
      · intro h
        rw [show (SymTy.typeVar v1).eqUpToRegions (.typeVar v2) = (v1 == v2) from by cbv, beq_iff_eq] at h
        rw [ophShapeErase_typeVar, ophShapeErase_typeVar, h]
      · intro h
        simp only [ophShapeErase_typeVar] at h; injection h with h1; subst h1
        rw [show (SymTy.typeVar v1).eqUpToRegions (.typeVar v1) = (v1 == v1) from by cbv, beq_iff_eq]
    | _ =>
      constructor
      · intro h; rw [SymTy.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeErase_scalar, ophShapeErase_tuple, ophShapeErase_array, ophShapeErase_slice,
          ophShapeErase_adt, ophShapeErase_box, ophShapeErase_ref, ophShapeErase_rawPtr,
          ophShapeErase_pattern, ophShapeErase_fnDef, ophShapeErase_fnPtr, ophShapeErase_typeVar,
          ophShapeErase_traitType, ophShapeErase_never] at h
        cases h
  | traitType tr1 a1 =>
    cases τ₂ with
    | traitType tr2 a2 =>
      have htr' := htrs tr1 tr2 (by simp only [SymTy.traitType.sizeOf_spec]; omega)
      constructor
      · intro h
        rw [show (SymTy.traitType tr1 a1).eqUpToRegions (.traitType tr2 a2) = (tr1.eqUpToRegions tr2 && (a1 == a2)) from by cbv,
            Bool.and_eq_true, beq_iff_eq] at h
        rw [ophShapeErase_traitType, ophShapeErase_traitType, htr'.1 h.1, h.2]
      · intro h
        simp only [ophShapeErase_traitType] at h; injection h with h1 h2
        rw [show (SymTy.traitType tr1 a1).eqUpToRegions (.traitType tr2 a2) = (tr1.eqUpToRegions tr2 && (a1 == a2)) from by cbv,
            Bool.and_eq_true, beq_iff_eq]
        exact ⟨htr'.2 h1, h2⟩
    | _ =>
      constructor
      · intro h; rw [SymTy.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeErase_scalar, ophShapeErase_tuple, ophShapeErase_array, ophShapeErase_slice,
          ophShapeErase_adt, ophShapeErase_box, ophShapeErase_ref, ophShapeErase_rawPtr,
          ophShapeErase_pattern, ophShapeErase_fnDef, ophShapeErase_fnPtr, ophShapeErase_typeVar,
          ophShapeErase_traitType, ophShapeErase_never] at h
        cases h
  | never =>
    cases τ₂ with
    | never =>
      exact ⟨fun _ => rfl, fun _ => by rw [show (SymTy.never).eqUpToRegions .never = true from by cbv]⟩
    | _ =>
      constructor
      · intro h; rw [SymTy.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeErase_scalar, ophShapeErase_tuple, ophShapeErase_array, ophShapeErase_slice,
          ophShapeErase_adt, ophShapeErase_box, ophShapeErase_ref, ophShapeErase_rawPtr,
          ophShapeErase_pattern, ophShapeErase_fnDef, ophShapeErase_fnPtr, ophShapeErase_typeVar,
          ophShapeErase_traitType, ophShapeErase_never] at h
        cases h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_eqUpToRegions_tr_step
    (tr₁ tr₂ : SymTraitRef)
    (htrs : ∀ x₁ x₂ : SymTraitRef, sizeOf x₁ < sizeOf tr₁ →
      (x₁.eqUpToRegions x₂ = true → ophShapeEraseTr x₁ = ophShapeEraseTr x₂) ∧
      (ophShapeEraseTr x₁ = ophShapeEraseTr x₂ → x₁.eqUpToRegions x₂ = true))
    (htsl : ∀ ts₁ ts₂ : List SymTy, sizeOf ts₁ < sizeOf tr₁ →
      ((SymTy.tuple ts₁).eqUpToRegions (.tuple ts₂) = true → ts₁.map ophShapeErase = ts₂.map ophShapeErase) ∧
      (ts₁.map ophShapeErase = ts₂.map ophShapeErase → (SymTy.tuple ts₁).eqUpToRegions (.tuple ts₂) = true))
    (hrsl : ∀ rs₁ rs₂ : List SymTraitRef, sizeOf rs₁ ≤ sizeOf tr₁ →
      ((SymTraitRef.traitImpl 0 [] [] [] rs₁).eqUpToRegions (.traitImpl 0 [] [] [] rs₂) = true →
        rs₁.map ophShapeEraseTr = rs₂.map ophShapeEraseTr) ∧
      (rs₁.map ophShapeEraseTr = rs₂.map ophShapeEraseTr →
        (SymTraitRef.traitImpl 0 [] [] [] rs₁).eqUpToRegions (.traitImpl 0 [] [] [] rs₂) = true))
    (hasl : ∀ as₁ as₂ : List (AssocTypeId × SymTy), sizeOf as₁ ≤ sizeOf tr₁ →
      ((SymTraitRef.builtinOrAuto 0 as₁).eqUpToRegions (.builtinOrAuto 0 as₂) = true →
        as₁.map (fun p => (p.1, ophShapeErase p.2)) = as₂.map (fun p => (p.1, ophShapeErase p.2))) ∧
      (as₁.map (fun p => (p.1, ophShapeErase p.2)) = as₂.map (fun p => (p.1, ophShapeErase p.2)) →
        (SymTraitRef.builtinOrAuto 0 as₁).eqUpToRegions (.builtinOrAuto 0 as₂) = true)) :
    (tr₁.eqUpToRegions tr₂ = true → ophShapeEraseTr tr₁ = ophShapeEraseTr tr₂) ∧
    (ophShapeEraseTr tr₁ = ophShapeEraseTr tr₂ → tr₁.eqUpToRegions tr₂ = true) := by
  cases tr₁ with
  | clause c1 =>
    cases tr₂ with
    | clause c2 =>
      constructor
      · intro h
        rw [show (SymTraitRef.clause c1).eqUpToRegions (.clause c2) = (c1 == c2) from by cbv, beq_iff_eq] at h
        rw [ophShapeEraseTr_clause, ophShapeEraseTr_clause, h]
      · intro h
        simp only [ophShapeEraseTr_clause] at h; injection h with h1; subst h1
        rw [show (SymTraitRef.clause c1).eqUpToRegions (.clause c1) = (c1 == c1) from by cbv, beq_iff_eq]
    | _ =>
      constructor
      · intro h; rw [SymTraitRef.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeEraseTr_clause, ophShapeEraseTr_parentClause, ophShapeEraseTr_itemClause,
          ophShapeEraseTr_traitImpl, ophShapeEraseTr_builtinOrAuto, ophShapeEraseTr_selfId] at h
        cases h
  | parentClause b1 c1 =>
    cases tr₂ with
    | parentClause b2 c2 =>
      have hb := htrs b1 b2 (by simp only [SymTraitRef.parentClause.sizeOf_spec]; omega)
      constructor
      · intro h
        rw [show (SymTraitRef.parentClause b1 c1).eqUpToRegions (.parentClause b2 c2) = (b1.eqUpToRegions b2 && (c1 == c2)) from by cbv,
            Bool.and_eq_true, beq_iff_eq] at h
        rw [ophShapeEraseTr_parentClause, ophShapeEraseTr_parentClause, hb.1 h.1, h.2]
      · intro h
        simp only [ophShapeEraseTr_parentClause] at h; injection h with h1 h2
        rw [show (SymTraitRef.parentClause b1 c1).eqUpToRegions (.parentClause b2 c2) = (b1.eqUpToRegions b2 && (c1 == c2)) from by cbv,
            Bool.and_eq_true, beq_iff_eq]
        exact ⟨hb.2 h1, h2⟩
    | _ =>
      constructor
      · intro h; rw [SymTraitRef.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeEraseTr_clause, ophShapeEraseTr_parentClause, ophShapeEraseTr_itemClause,
          ophShapeEraseTr_traitImpl, ophShapeEraseTr_builtinOrAuto, ophShapeEraseTr_selfId] at h
        cases h
  | itemClause b1 a1 c1 =>
    cases tr₂ with
    | itemClause b2 a2 c2 =>
      have hb := htrs b1 b2 (by simp only [SymTraitRef.itemClause.sizeOf_spec]; omega)
      constructor
      · intro h
        rw [show (SymTraitRef.itemClause b1 a1 c1).eqUpToRegions (.itemClause b2 a2 c2) =
            (b1.eqUpToRegions b2 && (a1 == a2) && (c1 == c2)) from by cbv,
            Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
        rw [ophShapeEraseTr_itemClause, ophShapeEraseTr_itemClause, hb.1 h.1.1, h.1.2, h.2]
      · intro h
        simp only [ophShapeEraseTr_itemClause] at h; injection h with h1 h2 h3
        rw [show (SymTraitRef.itemClause b1 a1 c1).eqUpToRegions (.itemClause b2 a2 c2) =
            (b1.eqUpToRegions b2 && (a1 == a2) && (c1 == c2)) from by cbv,
            Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
        exact ⟨⟨hb.2 h1, h2⟩, h3⟩
    | _ =>
      constructor
      · intro h; rw [SymTraitRef.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeEraseTr_clause, ophShapeEraseTr_parentClause, ophShapeEraseTr_itemClause,
          ophShapeEraseTr_traitImpl, ophShapeEraseTr_builtinOrAuto, ophShapeEraseTr_selfId] at h
        cases h
  | traitImpl id1 rs1 ts1 cs1 trs1 =>
    cases tr₂ with
    | traitImpl id2 rs2 ts2 cs2 trs2 =>
      have hts' := htsl ts1 ts2 (by simp only [SymTraitRef.traitImpl.sizeOf_spec]; omega)
      have hrs' := hrsl trs1 trs2 (by simp only [SymTraitRef.traitImpl.sizeOf_spec]; omega)
      constructor
      · intro h
        rw [eqUpToRegions_traitImpl_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
        rcases h with ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩
        rw [ophShapeEraseTr_traitImpl, ophShapeEraseTr_traitImpl, hts'.1 h1, hrs'.1 h2]
      · intro h
        simp only [ophShapeEraseTr_traitImpl] at h
        injection h with hi _ h1 hc h2; subst hi hc
        rw [eqUpToRegions_traitImpl_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
        exact ⟨⟨⟨rfl, rfl⟩, hts'.2 h1⟩, hrs'.2 h2⟩
    | _ =>
      constructor
      · intro h; rw [SymTraitRef.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeEraseTr_clause, ophShapeEraseTr_parentClause, ophShapeEraseTr_itemClause,
          ophShapeEraseTr_traitImpl, ophShapeEraseTr_builtinOrAuto, ophShapeEraseTr_selfId] at h
        cases h
  | builtinOrAuto t1 as1 =>
    cases tr₂ with
    | builtinOrAuto t2 as2 =>
      have has' := hasl as1 as2 (by simp only [SymTraitRef.builtinOrAuto.sizeOf_spec]; omega)
      constructor
      · intro h
        rw [eqUpToRegions_builtinOrAuto_eq, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, h1⟩
        rw [ophShapeEraseTr_builtinOrAuto, ophShapeEraseTr_builtinOrAuto, has'.1 h1]
      · intro h
        simp only [ophShapeEraseTr_builtinOrAuto] at h
        injection h with ht h1; subst ht
        rw [eqUpToRegions_builtinOrAuto_eq, Bool.and_eq_true, beq_iff_eq]
        exact ⟨rfl, has'.2 h1⟩
    | _ =>
      constructor
      · intro h; rw [SymTraitRef.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeEraseTr_clause, ophShapeEraseTr_parentClause, ophShapeEraseTr_itemClause,
          ophShapeEraseTr_traitImpl, ophShapeEraseTr_builtinOrAuto, ophShapeEraseTr_selfId] at h
        cases h
  | selfId =>
    cases tr₂ with
    | selfId =>
      exact ⟨fun _ => rfl, fun _ => by rw [show (SymTraitRef.selfId).eqUpToRegions .selfId = true from by cbv]⟩
    | _ =>
      constructor
      · intro h; rw [SymTraitRef.eqUpToRegions.eq_def] at h; dsimp only at h; cases h
      · intro h
        simp only [ophShapeEraseTr_clause, ophShapeEraseTr_parentClause, ophShapeEraseTr_itemClause,
          ophShapeEraseTr_traitImpl, ophShapeEraseTr_builtinOrAuto, ophShapeEraseTr_selfId] at h
        cases h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_eqUpToRegions_to_shapeEq_aux (n : Nat) :
    (∀ τ₁ τ₂ : SymTy, sizeOf τ₁ ≤ n →
      (τ₁.eqUpToRegions τ₂ = true → ophShapeErase τ₁ = ophShapeErase τ₂) ∧
      (ophShapeErase τ₁ = ophShapeErase τ₂ → τ₁.eqUpToRegions τ₂ = true)) ∧
    (∀ tr₁ tr₂ : SymTraitRef, sizeOf tr₁ ≤ n →
      (tr₁.eqUpToRegions tr₂ = true → ophShapeEraseTr tr₁ = ophShapeEraseTr tr₂) ∧
      (ophShapeEraseTr tr₁ = ophShapeEraseTr tr₂ → tr₁.eqUpToRegions tr₂ = true)) ∧
    (∀ ts₁ ts₂ : List SymTy, sizeOf ts₁ ≤ n →
      ((SymTy.tuple ts₁).eqUpToRegions (.tuple ts₂) = true → ts₁.map ophShapeErase = ts₂.map ophShapeErase) ∧
      (ts₁.map ophShapeErase = ts₂.map ophShapeErase → (SymTy.tuple ts₁).eqUpToRegions (.tuple ts₂) = true)) ∧
    (∀ rs₁ rs₂ : List SymTraitRef, sizeOf rs₁ ≤ n →
      ((SymTraitRef.traitImpl 0 [] [] [] rs₁).eqUpToRegions (.traitImpl 0 [] [] [] rs₂) = true →
        rs₁.map ophShapeEraseTr = rs₂.map ophShapeEraseTr) ∧
      (rs₁.map ophShapeEraseTr = rs₂.map ophShapeEraseTr →
        (SymTraitRef.traitImpl 0 [] [] [] rs₁).eqUpToRegions (.traitImpl 0 [] [] [] rs₂) = true)) ∧
    (∀ as₁ as₂ : List (AssocTypeId × SymTy), sizeOf as₁ ≤ n →
      ((SymTraitRef.builtinOrAuto 0 as₁).eqUpToRegions (.builtinOrAuto 0 as₂) = true →
        as₁.map (fun p => (p.1, ophShapeErase p.2)) = as₂.map (fun p => (p.1, ophShapeErase p.2))) ∧
      (as₁.map (fun p => (p.1, ophShapeErase p.2)) = as₂.map (fun p => (p.1, ophShapeErase p.2)) →
        (SymTraitRef.builtinOrAuto 0 as₁).eqUpToRegions (.builtinOrAuto 0 as₂) = true)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hts : ∀ ts₁ ts₂ : List SymTy, sizeOf ts₁ ≤ n →
        ((SymTy.tuple ts₁).eqUpToRegions (.tuple ts₂) = true → ts₁.map ophShapeErase = ts₂.map ophShapeErase) ∧
        (ts₁.map ophShapeErase = ts₂.map ophShapeErase → (SymTy.tuple ts₁).eqUpToRegions (.tuple ts₂) = true) := by
      intro ts₁ ts₂ hsz
      cases ts₁ with
      | nil =>
        cases ts₂ with
        | nil => exact ⟨fun _ => rfl, fun _ => eqUpToRegions_tuple_nil_nil⟩
        | cons b ys =>
          exact ⟨fun h => by { rw [eqUpToRegions_tuple_nil_cons] at h; cases h }, fun h => by cases h⟩
      | cons a xs =>
        cases ts₂ with
        | nil =>
          exact ⟨fun h => by { rw [eqUpToRegions_tuple_cons_nil] at h; cases h }, fun h => by cases h⟩
        | cons b ys =>
          have ha := (ih (sizeOf a) (by simp only [List.cons.sizeOf_spec] at hsz ⊢; omega)).1 a b (Nat.le_refl _)
          have hxs := (ih (sizeOf xs) (by simp only [List.cons.sizeOf_spec] at hsz ⊢; omega)).2.2.1 xs ys (Nat.le_refl _)
          constructor
          · intro h
            rw [eqUpToRegions_tuple_cons, Bool.and_eq_true] at h
            simp only [List.map_cons, ha.1 h.1, hxs.1 h.2]
          · intro h
            simp only [List.map_cons, List.cons.injEq] at h
            rw [eqUpToRegions_tuple_cons, Bool.and_eq_true]
            exact ⟨ha.2 h.1, hxs.2 h.2⟩
    have hrs : ∀ rs₁ rs₂ : List SymTraitRef, sizeOf rs₁ ≤ n →
        ((SymTraitRef.traitImpl 0 [] [] [] rs₁).eqUpToRegions (.traitImpl 0 [] [] [] rs₂) = true →
          rs₁.map ophShapeEraseTr = rs₂.map ophShapeEraseTr) ∧
        (rs₁.map ophShapeEraseTr = rs₂.map ophShapeEraseTr →
          (SymTraitRef.traitImpl 0 [] [] [] rs₁).eqUpToRegions (.traitImpl 0 [] [] [] rs₂) = true) := by
      intro rs₁ rs₂ hsz
      cases rs₁ with
      | nil =>
        cases rs₂ with
        | nil => exact ⟨fun _ => rfl, fun _ => eqUpToRegions_traitList_nil_nil⟩
        | cons b ys =>
          exact ⟨fun h => by { rw [eqUpToRegions_traitList_nil_cons] at h; cases h }, fun h => by cases h⟩
      | cons a xs =>
        cases rs₂ with
        | nil =>
          exact ⟨fun h => by { rw [eqUpToRegions_traitList_cons_nil] at h; cases h }, fun h => by cases h⟩
        | cons b ys =>
          have ha := (ih (sizeOf a) (by simp only [List.cons.sizeOf_spec] at hsz ⊢; omega)).2.1 a b (Nat.le_refl _)
          have hxs := (ih (sizeOf xs) (by simp only [List.cons.sizeOf_spec] at hsz ⊢; omega)).2.2.2.1 xs ys (Nat.le_refl _)
          constructor
          · intro h
            rw [eqUpToRegions_traitList_cons, Bool.and_eq_true] at h
            simp only [List.map_cons, ha.1 h.1, hxs.1 h.2]
          · intro h
            simp only [List.map_cons, List.cons.injEq] at h
            rw [eqUpToRegions_traitList_cons, Bool.and_eq_true]
            exact ⟨ha.2 h.1, hxs.2 h.2⟩
    have has : ∀ as₁ as₂ : List (AssocTypeId × SymTy), sizeOf as₁ ≤ n →
        ((SymTraitRef.builtinOrAuto 0 as₁).eqUpToRegions (.builtinOrAuto 0 as₂) = true →
          as₁.map (fun p => (p.1, ophShapeErase p.2)) = as₂.map (fun p => (p.1, ophShapeErase p.2))) ∧
        (as₁.map (fun p => (p.1, ophShapeErase p.2)) = as₂.map (fun p => (p.1, ophShapeErase p.2)) →
          (SymTraitRef.builtinOrAuto 0 as₁).eqUpToRegions (.builtinOrAuto 0 as₂) = true) := by
      intro as₁ as₂ hsz
      cases as₁ with
      | nil =>
        cases as₂ with
        | nil => exact ⟨fun _ => rfl, fun _ => eqUpToRegions_assocList_nil_nil⟩
        | cons b ys =>
          exact ⟨fun h => by { rw [eqUpToRegions_assocList_nil_cons] at h; cases h }, fun h => by cases h⟩
      | cons a xs =>
        cases as₂ with
        | nil =>
          exact ⟨fun h => by { rw [eqUpToRegions_assocList_cons_nil] at h; cases h }, fun h => by cases h⟩
        | cons b ys =>
          have ha := (ih (sizeOf a.2) (by
            rcases a with ⟨a1, a2⟩
            simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at hsz ⊢; omega)).1 a.2 b.2 (Nat.le_refl _)
          have hxs := (ih (sizeOf xs) (by simp only [List.cons.sizeOf_spec] at hsz ⊢; omega)).2.2.2.2 xs ys (Nat.le_refl _)
          constructor
          · intro h
            rw [eqUpToRegions_assocList_cons, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h
            simp only [List.map_cons, List.cons.injEq]
            exact ⟨Prod.ext h.1.1 (ha.1 h.1.2), hxs.1 h.2⟩
          · intro h
            simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
            rw [eqUpToRegions_assocList_cons, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq]
            exact ⟨⟨h.1.1, ha.2 h.1.2⟩, hxs.2 h.2⟩
    have hty : ∀ τ₁ τ₂ : SymTy, sizeOf τ₁ ≤ n →
        (τ₁.eqUpToRegions τ₂ = true → ophShapeErase τ₁ = ophShapeErase τ₂) ∧
        (ophShapeErase τ₁ = ophShapeErase τ₂ → τ₁.eqUpToRegions τ₂ = true) := by
      intro τ₁ τ₂ hsz
      exact ers_eqUpToRegions_ty_step τ₁ τ₂
        (fun x₁ x₂ hlt => (ih (sizeOf x₁) (by omega)).1 x₁ x₂ (Nat.le_refl _))
        (fun x₁ x₂ hlt => (ih (sizeOf x₁) (by omega)).2.1 x₁ x₂ (Nat.le_refl _))
        (fun xs₁ xs₂ hle => hts xs₁ xs₂ (by omega))
        (fun rs₁ rs₂ hlt => (ih (sizeOf rs₁) (by omega)).2.2.2.1 rs₁ rs₂ (Nat.le_refl _))
    have htr : ∀ tr₁ tr₂ : SymTraitRef, sizeOf tr₁ ≤ n →
        (tr₁.eqUpToRegions tr₂ = true → ophShapeEraseTr tr₁ = ophShapeEraseTr tr₂) ∧
        (ophShapeEraseTr tr₁ = ophShapeEraseTr tr₂ → tr₁.eqUpToRegions tr₂ = true) := by
      intro tr₁ tr₂ hsz
      exact ers_eqUpToRegions_tr_step tr₁ tr₂
        (fun x₁ x₂ hlt => (ih (sizeOf x₁) (by omega)).2.1 x₁ x₂ (Nat.le_refl _))
        (fun ts₁ ts₂ hlt => (ih (sizeOf ts₁) (by omega)).2.2.1 ts₁ ts₂ (Nat.le_refl _))
        (fun rs₁ rs₂ hle => hrs rs₁ rs₂ (by omega))
        (fun as₁ as₂ hle => has as₁ as₂ (by omega))
    exact ⟨hty, htr, hts, hrs, has⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem symTy_eqUpToRegions_iff_regionShapeEq {τ₁ τ₂ : SymTy} :
    τ₁.eqUpToRegions τ₂ = true ↔ RegionShapeEq τ₁ τ₂ :=
  let h := (ers_eqUpToRegions_to_shapeEq_aux (sizeOf τ₁)).1 τ₁ τ₂ (Nat.le_refl _)
  ⟨h.1, h.2⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem symTy_eqUpToRegions_refl (τ : SymTy) : τ.eqUpToRegions τ = true :=
  symTy_eqUpToRegions_iff_regionShapeEq.mpr (RegionShapeEq.refl τ)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem symTy_eqUpToRegions_symm {τ₁ τ₂ : SymTy} (h : τ₁.eqUpToRegions τ₂ = true) :
    τ₂.eqUpToRegions τ₁ = true :=
  symTy_eqUpToRegions_iff_regionShapeEq.mpr
    (RegionShapeEq.symm (symTy_eqUpToRegions_iff_regionShapeEq.mp h))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem symTy_eqUpToRegions_trans {τ₁ τ₂ τ₃ : SymTy}
    (h12 : τ₁.eqUpToRegions τ₂ = true) (h23 : τ₂.eqUpToRegions τ₃ = true) :
    τ₁.eqUpToRegions τ₃ = true :=
  symTy_eqUpToRegions_iff_regionShapeEq.mpr
    (RegionShapeEq.trans (symTy_eqUpToRegions_iff_regionShapeEq.mp h12)
      (symTy_eqUpToRegions_iff_regionShapeEq.mp h23))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem symTy_eqUpToRegions_tuple_right {ts : List SymTy} {τ : SymTy}
    (h : (SymTy.tuple ts).eqUpToRegions τ = true) :
    ∃ ts', τ = .tuple ts' ∧ ts.length = ts'.length ∧
      ∀ (k : Nat) (a b : SymTy), ts[k]? = some a → ts'[k]? = some b → a.eqUpToRegions b = true := by
  have hs := symTy_eqUpToRegions_iff_regionShapeEq.mp h
  cases τ with
  | tuple ts' =>
    unfold RegionShapeEq at hs
    conv at hs => lhs; rw [ophShapeErase.eq_def]
    conv at hs => rhs; rw [ophShapeErase.eq_def]
    dsimp only at hs
    rw [ers_attach_map_eq ts ophShapeErase _ (fun _ => rfl),
        ers_attach_map_eq ts' ophShapeErase _ (fun _ => rfl)] at hs
    injection hs with hmap
    refine ⟨ts', rfl, by simpa using congrArg List.length hmap, fun k a b ha hb => ?_⟩
    have hg := congrArg (·[k]?) hmap
    simp only [List.getElem?_map, ha, hb, Option.map_some, Option.some.injEq] at hg
    exact symTy_eqUpToRegions_iff_regionShapeEq.mpr hg
  | _ =>
    unfold RegionShapeEq at hs
    conv at hs => lhs; rw [ophShapeErase.eq_def]
    conv at hs => rhs; rw [ophShapeErase.eq_def]
    dsimp only at hs; cases hs

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem symTy_eqUpToRegions_adt_right
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {τ : SymTy} (h : (SymTy.adt id rs ts cs trs).eqUpToRegions τ = true) :
    ∃ rs' ts' trs', τ = .adt id rs' ts' cs trs' ∧
      ts.map ophShapeErase = ts'.map ophShapeErase ∧
      trs.map ophShapeEraseTr = trs'.map ophShapeEraseTr := by
  have hs := symTy_eqUpToRegions_iff_regionShapeEq.mp h
  cases τ with
  | adt id' rs' ts' cs' trs' =>
    unfold RegionShapeEq at hs
    conv at hs => lhs; rw [ophShapeErase.eq_def]
    conv at hs => rhs; rw [ophShapeErase.eq_def]
    dsimp only at hs
    rw [ers_attach_map_eq ts ophShapeErase _ (fun _ => rfl),
        ers_attach_map_eq ts' ophShapeErase _ (fun _ => rfl),
        ers_attach_map_eq trs ophShapeEraseTr _ (fun _ => rfl),
        ers_attach_map_eq trs' ophShapeEraseTr _ (fun _ => rfl)] at hs
    injection hs with hi _ hts hc htrs; subst hi hc
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_inst_oph_map_eq_getElem? {α β : Type} {f : α → β} {xs₁ xs₂ : List α}
    (h : xs₁.map f = xs₂.map f) (i : Nat) :
    (xs₁[i]?).map f = (xs₂[i]?).map f := by
  have := congrArg (·[i]?) h
  simpa [List.getElem?_map] using this

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_inst_congr2 {α β γ : Type} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ := congr (congrArg f ha) hb

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
mutual
  private theorem ers_inst_substGenerics_shape
      {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {trs₁ trs₂ : List SymTraitRef}
      (hts : ts₁.map ophShapeErase = ts₂.map ophShapeErase)
      (htrs : trs₁.map ophShapeEraseTr = trs₂.map ophShapeEraseTr) :
      ∀ (τ : SymTy),
        ophShapeErase (SymTy.substGenerics rs₁ ts₁ trs₁ τ) =
          ophShapeErase (SymTy.substGenerics rs₂ ts₂ trs₂ τ)
    | .scalar s => by rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def]
    | .fnDef fp regs => by
      rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def]
      rw [ophShapeErase_fnDef, ophShapeErase_fnDef]
    | .typeVar vid => by
      simp only [SymTy.substGenerics]
      have hg := ers_inst_oph_map_eq_getElem? hts vid
      cases h1 : ts₁[vid]? <;> cases h2 : ts₂[vid]? <;> simp_all
    | .never => by rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def]
    | .array elem len => by
      simp only [SymTy.substGenerics]
      rw [ophShapeErase_array, ophShapeErase_array]
      exact congrArg (SymTy.array · len) (ers_inst_substGenerics_shape hts htrs elem)
    | .slice elem => by
      simp only [SymTy.substGenerics]
      rw [ophShapeErase_slice, ophShapeErase_slice]
      exact congrArg SymTy.slice (ers_inst_substGenerics_shape hts htrs elem)
    | .box inner => by
      simp only [SymTy.substGenerics]
      rw [ophShapeErase_box, ophShapeErase_box]
      exact congrArg SymTy.box (ers_inst_substGenerics_shape hts htrs inner)
    | .ref ρ inner rk => by
      simp only [SymTy.substGenerics]
      rw [ophShapeErase_ref, ophShapeErase_ref]
      exact congrArg (SymTy.ref .erased · rk) (ers_inst_substGenerics_shape hts htrs inner)
    | .rawPtr inner pk => by
      simp only [SymTy.substGenerics]
      rw [ophShapeErase_rawPtr, ophShapeErase_rawPtr]
      exact congrArg (SymTy.rawPtr · pk) (ers_inst_substGenerics_shape hts htrs inner)
    | .pattern base pat => by
      simp only [SymTy.substGenerics]
      rw [ophShapeErase_pattern, ophShapeErase_pattern]
      exact congrArg (SymTy.pattern · pat) (ers_inst_substGenerics_shape hts htrs base)
    | .tuple elems => by
      rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def]
      dsimp only
      rw [ophShapeErase_tuple, ophShapeErase_tuple,
          ers_attach_map_eq _ (SymTy.substGenerics rs₁ ts₁ trs₁) _ (fun _ => rfl),
          ers_attach_map_eq _ (SymTy.substGenerics rs₂ ts₂ trs₂) _ (fun _ => rfl)]
      exact congrArg SymTy.tuple (ers_inst_substGenericsList_shape hts htrs elems)
    | .fnPtr ins out => by
      rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def]
      dsimp only
      rw [ophShapeErase_fnPtr, ophShapeErase_fnPtr,
          ers_attach_map_eq _ (SymTy.substGenerics rs₁ ts₁ trs₁) _ (fun _ => rfl),
          ers_attach_map_eq _ (SymTy.substGenerics rs₂ ts₂ trs₂) _ (fun _ => rfl)]
      exact ers_inst_congr2 SymTy.fnPtr (ers_inst_substGenericsList_shape hts htrs ins)
        (ers_inst_substGenerics_shape hts htrs out)
    | .traitType tr aid => by
      simp only [SymTy.substGenerics]
      rw [ophShapeErase_traitType, ophShapeErase_traitType]
      exact congrArg (SymTy.traitType · aid) (ers_inst_substGenericsTr_shape hts htrs tr)
    | .adt id rs ts cs trs => by
      rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def]
      dsimp only
      rw [ophShapeErase_adt, ophShapeErase_adt,
          ers_attach_map_eq _ (SymTy.substGenerics rs₁ ts₁ trs₁) _ (fun _ => rfl),
          ers_attach_map_eq _ (SymTy.substGenerics rs₂ ts₂ trs₂) _ (fun _ => rfl),
          ers_attach_map_eq _ (SymTraitRef.substGenerics rs₁ ts₁ trs₁) _ (fun _ => rfl),
          ers_attach_map_eq _ (SymTraitRef.substGenerics rs₂ ts₂ trs₂) _ (fun _ => rfl),
          ers_inst_substGenericsList_shape hts htrs ts,
          ers_inst_substGenericsTrList_shape hts htrs trs]

  private theorem ers_inst_substGenericsList_shape
      {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {trs₁ trs₂ : List SymTraitRef}
      (hts : ts₁.map ophShapeErase = ts₂.map ophShapeErase)
      (htrs : trs₁.map ophShapeEraseTr = trs₂.map ophShapeEraseTr) :
      ∀ (xs : List SymTy),
        (xs.map (SymTy.substGenerics rs₁ ts₁ trs₁)).map ophShapeErase =
        (xs.map (SymTy.substGenerics rs₂ ts₂ trs₂)).map ophShapeErase
    | [] => rfl
    | x :: xs => by
      simp only [List.map_cons]
      exact ers_inst_congr2 List.cons (ers_inst_substGenerics_shape hts htrs x)
        (ers_inst_substGenericsList_shape hts htrs xs)

  private theorem ers_inst_substGenericsTr_shape
      {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {trs₁ trs₂ : List SymTraitRef}
      (hts : ts₁.map ophShapeErase = ts₂.map ophShapeErase)
      (htrs : trs₁.map ophShapeEraseTr = trs₂.map ophShapeEraseTr) :
      ∀ (tr : SymTraitRef),
        ophShapeEraseTr (SymTraitRef.substGenerics rs₁ ts₁ trs₁ tr) =
          ophShapeEraseTr (SymTraitRef.substGenerics rs₂ ts₂ trs₂ tr)
    | .clause cid => by
      simp only [SymTraitRef.substGenerics]
      have hg := ers_inst_oph_map_eq_getElem? htrs cid
      cases h1 : trs₁[cid]? <;> cases h2 : trs₂[cid]? <;> simp_all
    | .parentClause base cid => by
      simp only [SymTraitRef.substGenerics]
      rw [ophShapeEraseTr_parentClause, ophShapeEraseTr_parentClause]
      exact congrArg (SymTraitRef.parentClause · cid) (ers_inst_substGenericsTr_shape hts htrs base)
    | .itemClause base aid cid => by
      simp only [SymTraitRef.substGenerics]
      rw [ophShapeEraseTr_itemClause, ophShapeEraseTr_itemClause]
      exact congrArg (SymTraitRef.itemClause · aid cid) (ers_inst_substGenericsTr_shape hts htrs base)
    | .selfId => by rw [SymTraitRef.substGenerics.eq_def, SymTraitRef.substGenerics.eq_def]
    | .traitImpl implId rs ts cs trs => by
      rw [SymTraitRef.substGenerics.eq_def, SymTraitRef.substGenerics.eq_def]
      dsimp only
      rw [ophShapeEraseTr_traitImpl, ophShapeEraseTr_traitImpl,
          ers_attach_map_eq _ (SymTy.substGenerics rs₁ ts₁ trs₁) _ (fun _ => rfl),
          ers_attach_map_eq _ (SymTy.substGenerics rs₂ ts₂ trs₂) _ (fun _ => rfl),
          ers_attach_map_eq _ (SymTraitRef.substGenerics rs₁ ts₁ trs₁) _ (fun _ => rfl),
          ers_attach_map_eq _ (SymTraitRef.substGenerics rs₂ ts₂ trs₂) _ (fun _ => rfl),
          ers_inst_substGenericsList_shape hts htrs ts,
          ers_inst_substGenericsTrList_shape hts htrs trs]
    | .builtinOrAuto tid assocTys => by
      rw [SymTraitRef.substGenerics.eq_def, SymTraitRef.substGenerics.eq_def]
      dsimp only
      rw [ophShapeEraseTr_builtinOrAuto, ophShapeEraseTr_builtinOrAuto,
          ers_attach_map_eq assocTys (fun (p : AssocTypeId × SymTy) => (p.1, SymTy.substGenerics rs₁ ts₁ trs₁ p.2)) _ (fun ⟨(_, _), _⟩ => rfl),
          ers_attach_map_eq assocTys (fun (p : AssocTypeId × SymTy) => (p.1, SymTy.substGenerics rs₂ ts₂ trs₂ p.2)) _ (fun ⟨(_, _), _⟩ => rfl)]
      exact congrArg (SymTraitRef.builtinOrAuto tid) (ers_inst_substGenericsAssoc_shape hts htrs assocTys)

  private theorem ers_inst_substGenericsTrList_shape
      {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {trs₁ trs₂ : List SymTraitRef}
      (hts : ts₁.map ophShapeErase = ts₂.map ophShapeErase)
      (htrs : trs₁.map ophShapeEraseTr = trs₂.map ophShapeEraseTr) :
      ∀ (xs : List SymTraitRef),
        (xs.map (SymTraitRef.substGenerics rs₁ ts₁ trs₁)).map ophShapeEraseTr =
        (xs.map (SymTraitRef.substGenerics rs₂ ts₂ trs₂)).map ophShapeEraseTr
    | [] => rfl
    | x :: xs => by
      simp only [List.map_cons]
      exact ers_inst_congr2 List.cons (ers_inst_substGenericsTr_shape hts htrs x)
        (ers_inst_substGenericsTrList_shape hts htrs xs)

  private theorem ers_inst_substGenericsAssoc_shape
      {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {trs₁ trs₂ : List SymTraitRef}
      (hts : ts₁.map ophShapeErase = ts₂.map ophShapeErase)
      (htrs : trs₁.map ophShapeEraseTr = trs₂.map ophShapeEraseTr) :
      ∀ (xs : List (AssocTypeId × SymTy)),
        (xs.map (fun p => (p.1, SymTy.substGenerics rs₁ ts₁ trs₁ p.2))).map (fun p => (p.1, ophShapeErase p.2)) =
        (xs.map (fun p => (p.1, SymTy.substGenerics rs₂ ts₂ trs₂ p.2))).map (fun p => (p.1, ophShapeErase p.2))
    | [] => rfl
    | ⟨a, x⟩ :: xs => by
      simp only [List.map_cons]
      exact ers_inst_congr2 List.cons (congrArg (a, ·) (ers_inst_substGenerics_shape hts htrs x))
        (ers_inst_substGenericsAssoc_shape hts htrs xs)
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_inst_structFieldSymTys_eqUpToRegions
    {krate : Crate} {id : TypeDeclId} {rs₁ rs₂ : List RegionVar}
    {ts₁ ts₂ : List SymTy} {cs : List Int} {trs₁ trs₂ : List SymTraitRef} {fTys₁ : List SymTy}
    (hts : ts₁.map ophShapeErase = ts₂.map ophShapeErase)
    (htrs : trs₁.map ophShapeEraseTr = trs₂.map ophShapeEraseTr)
    (h₁ : structFieldSymTys? krate id rs₁ ts₁ cs trs₁ = some fTys₁) :
    ∃ fTys₂, structFieldSymTys? krate id rs₂ ts₂ cs trs₂ = some fTys₂ ∧
      fTys₁.length = fTys₂.length ∧
      ∀ (k : Nat) (a b : SymTy), fTys₁[k]? = some a → fTys₂[k]? = some b → a.eqUpToRegions b = true := by
  unfold structFieldSymTys? at h₁ ⊢
  cases htd : (krate.typeDecls[id]?).join with
  | none => simp [htd] at h₁
  | some td =>
    simp only [htd] at h₁ ⊢
    cases hk : td.kind with
    | Struct fields =>
      simp only [hk] at h₁ ⊢
      cases hraw : SymTy.ofLLBCTyList? krate 16 (fields.map fun f => substLLBCConstsSym cs f.ty) 0 with
      | none => simp [hraw] at h₁
      | some rawTys =>
        simp only [hraw, Option.some.injEq] at h₁
        subst h₁
        refine ⟨rawTys.map (SymTy.substGenerics rs₂ ts₂ trs₂), rfl, by simp, fun k a b ha hb => ?_⟩
        have hmap : (rawTys.map (SymTy.substGenerics rs₁ ts₁ trs₁)).map ophShapeErase =
            (rawTys.map (SymTy.substGenerics rs₂ ts₂ trs₂)).map ophShapeErase :=
          ers_inst_substGenericsList_shape hts htrs rawTys
        have hg := congrArg (·[k]?) hmap
        simp only [List.getElem?_map, ha, hb, Option.map_some, Option.some.injEq] at hg
        exact symTy_eqUpToRegions_iff_regionShapeEq.mpr hg
    | _ => simp [hk] at h₁

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_inst_enumVariantFieldSymTys_eqUpToRegions
    {krate : Crate} {id : TypeDeclId} {vid : VariantId} {disc : Int}
    {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {cs : List Int} {trs₁ trs₂ : List SymTraitRef}
    {vTys₁ : List SymTy}
    (hts : ts₁.map ophShapeErase = ts₂.map ophShapeErase)
    (htrs : trs₁.map ophShapeEraseTr = trs₂.map ophShapeEraseTr)
    (h₁ : enumVariantFieldSymTys? krate id vid disc rs₁ ts₁ cs trs₁ = some vTys₁) :
    ∃ vTys₂, enumVariantFieldSymTys? krate id vid disc rs₂ ts₂ cs trs₂ = some vTys₂ ∧
      vTys₁.length = vTys₂.length ∧
      ∀ (k : Nat) (a b : SymTy), vTys₁[k]? = some a → vTys₂[k]? = some b → a.eqUpToRegions b = true := by
  unfold enumVariantFieldSymTys? at h₁ ⊢
  cases htd : (krate.typeDecls[id]?).join with
  | none => simp [htd] at h₁
  | some td =>
    simp only [htd] at h₁ ⊢
    cases hk : td.kind with
    | Enum variants =>
      simp only [hk] at h₁ ⊢
      cases hv : variants[vid]? with
      | none => simp [hv] at h₁
      | some vd =>
        simp only [hv] at h₁ ⊢
        split at h₁ <;> try cases h₁
        rename_i heq_d
        simp only [heq_d, ↓reduceIte]
        cases hraw : SymTy.ofLLBCTyList? krate 16 (vd.fields.map fun f => substLLBCConstsSym cs f.ty) 0 with
        | none => simp [hraw] at h₁
        | some rawTys =>
          simp only [hraw, Option.some.injEq] at h₁
          subst h₁
          refine ⟨rawTys.map (SymTy.substGenerics rs₂ ts₂ trs₂), rfl, by simp, fun k a b ha hb => ?_⟩
          have hmap : (rawTys.map (SymTy.substGenerics rs₁ ts₁ trs₁)).map ophShapeErase =
              (rawTys.map (SymTy.substGenerics rs₂ ts₂ trs₂)).map ophShapeErase :=
            ers_inst_substGenericsList_shape hts htrs rawTys
          have hg := congrArg (·[k]?) hmap
          simp only [List.getElem?_map, ha, hb, Option.map_some, Option.some.injEq] at hg
          exact symTy_eqUpToRegions_iff_regionShapeEq.mpr hg
    | _ => simp [hk] at h₁

theorem ers_inst_destTy_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {destTy : MiniRust.LLBC.Ty} {tyId : PolyTyId} {mTy : _root_.MiniRust.Ty} {τ_agg : SymTy}
    (htyl : TyLowers ctx.krate ctx.ptrSize pc.bundle destTy tyId)
    (hres : resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId = .ok mTy)
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy τ_agg) :
    ∃ (τ_dest : SymTy) (rty : ResolvedTy),
      τ_agg.eqUpToRegions τ_dest = true ∧
      SymTyAppCompat sc.env τ_dest (TyApp.ofPoly ctx.κ tyId) ∧
      TyApp.TraitRefsWf T pc.env.prog (TyApp.ofPoly ctx.κ tyId) ∧
      TyAppNoCycleStubs (TyApp.ofPoly ctx.κ tyId) ∧
      TyApp.resolve? T pc ctx.κ (TyApp.ofPoly ctx.κ tyId) false 64 = .ok rty ∧
      rty.ty = mTy ∧ rty.ty.Wf T pc.env.prog := by
  rcases hdest with ⟨τ_dest, hof, heq⟩
  have hcomp := hwf.exprWf.tyLowers_compat destTy tyId τ_dest htyl hof
  obtain ⟨rty, htr, hnc, hres_r, hty_wf⟩ := hwf.exprWf.compat_resolves_wf τ_dest (TyApp.ofPoly ctx.κ tyId) hcomp
  have hr' : MiniRust.Poly.resolvePoly? T pc.bundle ctx.κ.monoEnv tyId false 64 = .ok rty := by
    have h0 := hres_r
    rw [TyApp.resolve?_ofPoly pc ctx.κ tyId false 64] at h0
    exact h0
  have hmty : rty.ty = mTy := by
    unfold resolvePolyTy? at hres
    rw [hr'] at hres
    exact Except.ok.inj hres
  exact ⟨τ_dest, rty, heq, hcomp, htr, hnc, hres_r, hmty, hty_wf⟩

theorem ers_inst_strip_tuple_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {τs : List SymTy} {t : TyApp} (hne : τs ≠ [])
    (hcomp : SymTyAppCompat sc.env (.tuple τs) t) :
    ∃ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt fields mConsts' rTraits'
        sizedFields head,
      let t_core := TyApp.poly id tyApps cArgs trArgs
      SymTyAppCompat sc.env (.tuple τs) t_core ∧
      TyApp.TraitRefsWf T pc.env.prog t_core ∧ TyAppNoCycleStubs t_core ∧
      TyApp.resolve? T pc ctx.κ t_core false 64 = .ok rty ∧
      (∀ rty₀, TyApp.resolve? T pc ctx.κ t false 64 = .ok rty₀ → rty.ty = rty₀.ty) ∧
      TyApp.resolveList? T pc ctx.κ tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc ctx.κ trArgs = .ok rTrs ∧
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') ∧
      findAdt? pc.bundle declId = .ok adt ∧
      adt.kind = .Struct fields ∧
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') ∧
      (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none ∧
      adt.isBox = false ∧ (adt.isUnsafeCell || adt.isUnsafePinned) = false ∧
      rty.ty = .Tuple sizedFields head none ∧ rty.pointee.layout.isSized = true ∧
      rty.ty.Wf T pc.env.prog ∧ NonPackedTy T rty.ty = true ∧
      τs.length = sizedFields.length ∧ τs.length = fields.length ∧
      (let fieldApps := fields.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
       (∀ (k : Nat) (f : Offset × _root_.MiniRust.Ty) τᵢ ti, sizedFields[k]? = some f → τs[k]? = some τᵢ → fieldApps[k]? = some ti →
         SymTyAppCompat sc.env τᵢ ti ∧
         ∃ rty_i subSz subAl,
           TyApp.resolve? T pc ctx.κ ti false 64 = .ok rty_i ∧
           rty_i.ty = f.2 ∧ f.2.layout? T = some (LayoutStrategy.Sized subSz subAl))) := by
  have hκ := hwf.hκ
  have hrec : ∀ {τ' : SymTy} {t' : TyApp}, SymTyAppCompat sc.env τ' t' → τ' = .tuple τs →
      ∃ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt fields mConsts' rTraits'
          sizedFields head,
        let t_core := TyApp.poly id tyApps cArgs trArgs
        SymTyAppCompat sc.env (.tuple τs) t_core ∧
        TyApp.TraitRefsWf T pc.env.prog t_core ∧ TyAppNoCycleStubs t_core ∧
        TyApp.resolve? T pc ctx.κ t_core false 64 = .ok rty ∧
        (∀ rty₀, TyApp.resolve? T pc ctx.κ t' false 64 = .ok rty₀ → rty.ty = rty₀.ty) ∧
        TyApp.resolveList? T pc ctx.κ tyApps true 64 = .ok rTys ∧
        TyApp.resolveTraitArgs? T pc ctx.κ trArgs = .ok rTrs ∧
        getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') ∧
        findAdt? pc.bundle declId = .ok adt ∧
        adt.kind = .Struct fields ∧
        resolveConstsAndTraitsLocal T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
          .ok (mConsts', rTraits') ∧
        (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none ∧
        adt.isBox = false ∧ (adt.isUnsafeCell || adt.isUnsafePinned) = false ∧
        rty.ty = .Tuple sizedFields head none ∧ rty.pointee.layout.isSized = true ∧
        rty.ty.Wf T pc.env.prog ∧ NonPackedTy T rty.ty = true ∧
        τs.length = sizedFields.length ∧ τs.length = fields.length ∧
        (let fieldApps := fields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
         (∀ (k : Nat) (f : Offset × _root_.MiniRust.Ty) τᵢ ti, sizedFields[k]? = some f → τs[k]? = some τᵢ → fieldApps[k]? = some ti →
           SymTyAppCompat sc.env τᵢ ti ∧
           ∃ rty_i subSz subAl,
             TyApp.resolve? T pc ctx.κ ti false 64 = .ok rty_i ∧
             rty_i.ty = f.2 ∧ f.2.layout? T = some (LayoutStrategy.Sized subSz subAl))) := by
    intro τ' t' hc; induction hc with
    | @typeVar _ _ _ _ _ _ _ rty_w _ _ hr_w _ _ _ _ hr_a _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, fields, mConsts', rTraits', sizedFields, head, rest⟩
      refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, fields, mConsts', rTraits', sizedFields, head, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1,
        fun rty₀ h0 => ?_, rest.2.2.2.2.2⟩
      rw [hκ] at hr_w hr_a
      rw [hr_w] at h0; cases h0
      exact rest.2.2.2.2.1 rty_w hr_a
    | @adtAlias _ _ _ _ _ rty_w _ _ _ _ _ _ _ _ _ _ hr_w _ _ _ _ _ _ hr_a _ _ _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, fields, mConsts', rTraits', sizedFields, head, rest⟩
      refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, fields, mConsts', rTraits', sizedFields, head, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1,
        fun rty₀ h0 => ?_, rest.2.2.2.2.2⟩
      rw [hκ] at hr_w hr_a
      rw [hr_w] at h0; cases h0
      exact rest.2.2.2.2.1 rty_w hr_a
    | @patternPoly _ _ _ _ _ _ _ rty_w rty_b _ _ hr_w _ _ _ hr_b hty_eq _ _ _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, fields, mConsts', rTraits', sizedFields, head, rest⟩
      refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, fields, mConsts', rTraits', sizedFields, head, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1,
        fun rty₀ h0 => ?_, rest.2.2.2.2.2⟩
      rw [hκ] at hr_w hr_b
      rw [hr_w] at h0; cases h0
      exact (rest.2.2.2.2.1 rty_b hr_b).trans hty_eq
    | @structTuple _ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt fields
        mConsts' rTraits' sizedFields head hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
        htup hnp hlen_sf hlen_f hlay_fn hf_comp =>
      intro heq; cases heq
      let t_core := TyApp.poly id tyApps cArgs trArgs
      have hc_self : SymTyAppCompat sc.env (.tuple τs) t_core :=
        .structTuple hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup hnp hlen_sf hlen_f hlay_fn hf_comp
      obtain ⟨rty_w, htr_w, hnc_w, hres_w, hwf_w⟩ := hwf.exprWf.compat_resolves_wf (.tuple τs) t_core hc_self
      rw [hκ] at hres hrl htrs hres_w
      rw [hres] at hres_w; cases hres_w
      have hsz_core : rty.pointee.layout.isSized = true := by
        have rty_wf := TyApp.resolve?_wf pc ctx.κ htr_w hres
        have hl := rty_wf.layout_eq
        rw [htup] at hl
        have ht_lay : (_root_.MiniRust.Ty.Tuple sizedFields head none).layout? T =
            some (.Sized head.headSizeAndAlign.1 head.headSizeAndAlign.2) := rfl
        rw [ht_lay, Option.some.injEq] at hl
        rw [← hl]; simp [LayoutStrategy.isSized]
      let fieldApps := fields.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
      refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, fields, mConsts', rTraits', sizedFields, head, hc_self, htr_w, hnc_w, hres, ?_,
        hrl, htrs, hgp, hadt, hkind, hct, hnone, hnotBox, hnotUC, htup, hsz_core, hwf_w, hnp,
        hlen_sf, hlen_f, ?_⟩
      · intro rty₀ hr₀; rw [hres] at hr₀; cases hr₀; rfl
      · intro k f τᵢ ti hsf hτ hfa
        rcases f with ⟨off, fty⟩
        have hcomp_i : SymTyAppCompat sc.env τᵢ ti := hf_comp k τᵢ ti hτ hfa
        obtain ⟨rty_i, _, _, hres_i, hty_i, hlay_i, _⟩ := hlay_fn k ti off fty hfa hsf
        rw [hκ] at hres_i
        exact ⟨hcomp_i, rty_i, _, _, hres_i, hty_i, hlay_i⟩
    | @hiResolved τ₀ _ _ _ _ hleaf hsh _ _ _ _ _ _ _ _ =>
      intro heq; subst heq
      have htu : ∃ τs', τ₀ = .tuple τs' ∧ τs'.map ophShapeErase = τs.map ophShapeErase := by
        cases τ₀ <;> unfold RegionShapeEq at hsh <;> simp only [ophShapeErase_scalar, ophShapeErase_tuple,
          ophShapeErase_array, ophShapeErase_slice, ophShapeErase_adt, ophShapeErase_box,
          ophShapeErase_ref, ophShapeErase_rawPtr, ophShapeErase_pattern, ophShapeErase_fnDef,
          ophShapeErase_fnPtr, ophShapeErase_typeVar, ophShapeErase_traitType, ophShapeErase_never] at hsh <;>
          try cases hsh
        exact ⟨_, rfl, by injection hsh⟩
      rcases htu with ⟨τs', rfl, hmap⟩
      cases τs' with
      | nil => cases τs with | nil => exact absurd rfl hne | cons _ _ => simp at hmap
      | cons _ _ => simp [SymTyIsLeafOrOpaque] at hleaf
    | _ => intro heq; cases heq
  exact hrec hcomp rfl

theorem ers_inst_unit_tuple_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {t : TyApp} (hcomp : SymTyAppCompat sc.env (.tuple []) t) :
    (∃ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt mConsts' rTraits' head,
      let t_core := TyApp.poly id tyApps cArgs trArgs
      SymTyAppCompat sc.env (.tuple []) t_core ∧
      TyApp.TraitRefsWf T pc.env.prog t_core ∧ TyAppNoCycleStubs t_core ∧
      TyApp.resolve? T pc ctx.κ t_core false 64 = .ok rty ∧
      (∀ rty₀, TyApp.resolve? T pc ctx.κ t false 64 = .ok rty₀ → rty.ty = rty₀.ty) ∧
      TyApp.resolveList? T pc ctx.κ tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc ctx.κ trArgs = .ok rTrs ∧
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') ∧
      findAdt? pc.bundle declId = .ok adt ∧
      adt.kind = .Struct [] ∧
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') ∧
      (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none ∧
      adt.isBox = false ∧ (adt.isUnsafeCell || adt.isUnsafePinned) = false ∧
      rty.ty = .Tuple [] head none ∧ rty.pointee.layout.isSized = true ∧
      rty.ty.Wf T pc.env.prog ∧ NonPackedTy T rty.ty = true) ∨
    (∃ (H : HiTyRel T GF Eff pc), sc.env.resolve? (.tuple []) = some H ∧
      H.semInterp.resolvedTy.pointee.layout.isSized = true ∧
      (∀ rty₀, TyApp.resolve? T pc ctx.κ t false 64 = .ok rty₀ → rty₀.ty = H.semInterp.resolvedTy.ty)) := by
  have hκ := hwf.hκ
  have hrec : ∀ {τ' : SymTy} {t' : TyApp}, SymTyAppCompat sc.env τ' t' → τ' = .tuple [] →
      (∃ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt mConsts' rTraits' head,
        let t_core := TyApp.poly id tyApps cArgs trArgs
        SymTyAppCompat sc.env (.tuple []) t_core ∧
        TyApp.TraitRefsWf T pc.env.prog t_core ∧ TyAppNoCycleStubs t_core ∧
        TyApp.resolve? T pc ctx.κ t_core false 64 = .ok rty ∧
        (∀ rty₀, TyApp.resolve? T pc ctx.κ t' false 64 = .ok rty₀ → rty.ty = rty₀.ty) ∧
        TyApp.resolveList? T pc ctx.κ tyApps true 64 = .ok rTys ∧
        TyApp.resolveTraitArgs? T pc ctx.κ trArgs = .ok rTrs ∧
        getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') ∧
        findAdt? pc.bundle declId = .ok adt ∧
        adt.kind = .Struct [] ∧
        resolveConstsAndTraitsLocal T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
          .ok (mConsts', rTraits') ∧
        (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none ∧
        adt.isBox = false ∧ (adt.isUnsafeCell || adt.isUnsafePinned) = false ∧
        rty.ty = .Tuple [] head none ∧ rty.pointee.layout.isSized = true ∧
        rty.ty.Wf T pc.env.prog ∧ NonPackedTy T rty.ty = true) ∨
      (∃ (H : HiTyRel T GF Eff pc), sc.env.resolve? (.tuple []) = some H ∧
        H.semInterp.resolvedTy.pointee.layout.isSized = true ∧
        (∀ rty₀, TyApp.resolve? T pc ctx.κ t' false 64 = .ok rty₀ → rty₀.ty = H.semInterp.resolvedTy.ty)) := by
    intro τ' t' hc; induction hc with
    | @typeVar _ _ _ _ _ _ _ rty_w _ _ hr_w _ _ _ _ hr_a _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, mConsts', rTraits', head, rest⟩ | ⟨H, hresH, hszH, htyH⟩
      · refine Or.inl ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
          adt, mConsts', rTraits', head, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1,
          fun rty₀ h0 => ?_, rest.2.2.2.2.2⟩
        rw [hκ] at hr_w hr_a; rw [hr_w] at h0; cases h0; exact rest.2.2.2.2.1 rty_w hr_a
      · refine Or.inr ⟨H, hresH, hszH, fun rty₀ h0 => ?_⟩
        rw [hκ] at hr_w hr_a; rw [hr_w] at h0; cases h0; exact htyH rty_w hr_a
    | @adtAlias _ _ _ _ _ rty_w _ _ _ _ _ _ _ _ _ _ hr_w _ _ _ _ _ _ hr_a _ _ _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, mConsts', rTraits', head, rest⟩ | ⟨H, hresH, hszH, htyH⟩
      · refine Or.inl ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
          adt, mConsts', rTraits', head, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1,
          fun rty₀ h0 => ?_, rest.2.2.2.2.2⟩
        rw [hκ] at hr_w hr_a; rw [hr_w] at h0; cases h0; exact rest.2.2.2.2.1 rty_w hr_a
      · refine Or.inr ⟨H, hresH, hszH, fun rty₀ h0 => ?_⟩
        rw [hκ] at hr_w hr_a; rw [hr_w] at h0; cases h0; exact htyH rty_w hr_a
    | @patternPoly _ _ _ _ _ _ _ rty_w rty_b _ _ hr_w _ _ _ hr_b hty_eq _ _ _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, mConsts', rTraits', head, rest⟩ | ⟨H, hresH, hszH, htyH⟩
      · refine Or.inl ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
          adt, mConsts', rTraits', head, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1,
          fun rty₀ h0 => ?_, rest.2.2.2.2.2⟩
        rw [hκ] at hr_w hr_b; rw [hr_w] at h0; cases h0; exact (rest.2.2.2.2.1 rty_b hr_b).trans hty_eq
      · refine Or.inr ⟨H, hresH, hszH, fun rty₀ h0 => ?_⟩
        rw [hκ] at hr_w hr_b; rw [hr_w] at h0; cases h0; exact hty_eq.symm.trans (htyH rty_b hr_b)
    | @structTuple _ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt fields
        mConsts' rTraits' sizedFields head hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
        htup hnp hlen_sf hlen_f hlay_fn hf_comp =>
      intro heq; cases heq
      have hsf0 : sizedFields = [] := by cases sizedFields with | nil => rfl | cons _ _ => cases hlen_sf
      have hf0 : fields = [] := by cases fields with | nil => rfl | cons _ _ => cases hlen_f
      subst hsf0; subst hf0
      let t_core := TyApp.poly id tyApps cArgs trArgs
      have hc_self : SymTyAppCompat sc.env (.tuple []) t_core :=
        .structTuple hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup hnp hlen_sf hlen_f hlay_fn hf_comp
      obtain ⟨rty_w, htr_w, hnc_w, hres_w, hwf_w⟩ := hwf.exprWf.compat_resolves_wf (.tuple []) t_core hc_self
      rw [hκ] at hres hrl htrs; rw [hres] at hres_w; cases hres_w
      have hsz_core : rty.pointee.layout.isSized = true := by
        have rty_wf := TyApp.resolve?_wf pc ctx.κ htr_w hres
        have hl := rty_wf.layout_eq; rw [htup] at hl
        have ht_lay : (_root_.MiniRust.Ty.Tuple [] head none).layout? T =
            some (.Sized head.headSizeAndAlign.1 head.headSizeAndAlign.2) := rfl
        rw [ht_lay, Option.some.injEq] at hl; rw [← hl]; simp [LayoutStrategy.isSized]
      refine Or.inl ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, mConsts', rTraits', head, hc_self, htr_w, hnc_w, hres,
        (fun rty₀ hr₀ => by rw [hres] at hr₀; cases hr₀; rfl),
        hrl, htrs, hgp, hadt, hkind, hct, hnone, hnotBox, hnotUC, htup, hsz_core, hwf_w, hnp⟩
    | @hiResolved τ₀ _ t₀ H rty_hi hleaf hsh hresH hszH hres_hi hty_hi _ _ _ _ =>
      intro heq; subst heq
      have htu : ∃ τs', τ₀ = .tuple τs' ∧ τs'.map ophShapeErase = [] := by
        cases τ₀ <;> unfold RegionShapeEq at hsh <;> simp only [ophShapeErase_scalar, ophShapeErase_tuple,
          ophShapeErase_array, ophShapeErase_slice, ophShapeErase_adt, ophShapeErase_box,
          ophShapeErase_ref, ophShapeErase_rawPtr, ophShapeErase_pattern, ophShapeErase_fnDef,
          ophShapeErase_fnPtr, ophShapeErase_typeVar, ophShapeErase_traitType, ophShapeErase_never] at hsh <;>
          try cases hsh
        exact ⟨_, rfl, by injection hsh⟩
      rcases htu with ⟨τs', rfl, hmap⟩
      cases τs' with
      | nil =>
        refine Or.inr ⟨H, hresH, hszH, fun rty₀ hr₀ => ?_⟩
        rw [hκ] at hres_hi; rw [hres_hi] at hr₀; cases hr₀; exact hty_hi
      | cons _ _ => simp at hmap
    | _ => intro heq; cases heq
  exact hrec hcomp rfl

theorem ers_inst_strip_struct_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {id_s : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {fTys : List SymTy} {t : TyApp}
    (hstruct : structFieldSymTys? krate id_s rs ts cs trs = some fTys)
    (hcomp : SymTyAppCompat sc.env (.adt id_s rs ts cs trs) t) :
    ∃ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt fields mConsts' rTraits'
        sizedFields head,
      let t_core := TyApp.poly id tyApps cArgs trArgs
      SymTyAppCompat sc.env (.adt id_s rs ts cs trs) t_core ∧
      TyApp.TraitRefsWf T pc.env.prog t_core ∧ TyAppNoCycleStubs t_core ∧
      TyApp.resolve? T pc ctx.κ t_core false 64 = .ok rty ∧
      (∀ rty₀, TyApp.resolve? T pc ctx.κ t false 64 = .ok rty₀ → rty.ty = rty₀.ty) ∧
      TyApp.resolveList? T pc ctx.κ tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc ctx.κ trArgs = .ok rTrs ∧
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') ∧
      findAdt? pc.bundle declId = .ok adt ∧
      adt.kind = .Struct fields ∧
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') ∧
      (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none ∧
      adt.isBox = false ∧ (adt.isUnsafeCell || adt.isUnsafePinned) = false ∧
      rty.ty = .Tuple sizedFields head none ∧ rty.pointee.layout.isSized = true ∧
      rty.ty.Wf T pc.env.prog ∧ NonPackedTy T rty.ty = true ∧
      fTys.length = sizedFields.length ∧ fTys.length = fields.length ∧
      (let fieldApps := fields.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
       (∀ (k : Nat) (f : Offset × _root_.MiniRust.Ty) τᵢ ti, sizedFields[k]? = some f → fTys[k]? = some τᵢ → fieldApps[k]? = some ti →
         SymTyAppCompat sc.env τᵢ ti ∧
         ∃ rty_i subSz subAl,
           TyApp.resolve? T pc ctx.κ ti false 64 = .ok rty_i ∧
           rty_i.ty = f.2 ∧ f.2.layout? T = some (LayoutStrategy.Sized subSz subAl))) := by
  have hκ := hwf.hκ
  have henvK := hwf.henvKrate
  have hrec : ∀ {τ' : SymTy} {t' : TyApp}, SymTyAppCompat sc.env τ' t' →
      τ' = .adt id_s rs ts cs trs →
      ∃ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt fields mConsts' rTraits'
          sizedFields head,
        let t_core := TyApp.poly id tyApps cArgs trArgs
        SymTyAppCompat sc.env (.adt id_s rs ts cs trs) t_core ∧
        TyApp.TraitRefsWf T pc.env.prog t_core ∧ TyAppNoCycleStubs t_core ∧
        TyApp.resolve? T pc ctx.κ t_core false 64 = .ok rty ∧
        (∀ rty₀, TyApp.resolve? T pc ctx.κ t' false 64 = .ok rty₀ → rty.ty = rty₀.ty) ∧
        TyApp.resolveList? T pc ctx.κ tyApps true 64 = .ok rTys ∧
        TyApp.resolveTraitArgs? T pc ctx.κ trArgs = .ok rTrs ∧
        getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') ∧
        findAdt? pc.bundle declId = .ok adt ∧
        adt.kind = .Struct fields ∧
        resolveConstsAndTraitsLocal T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
          .ok (mConsts', rTraits') ∧
        (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none ∧
        adt.isBox = false ∧ (adt.isUnsafeCell || adt.isUnsafePinned) = false ∧
        rty.ty = .Tuple sizedFields head none ∧ rty.pointee.layout.isSized = true ∧
        rty.ty.Wf T pc.env.prog ∧ NonPackedTy T rty.ty = true ∧
        fTys.length = sizedFields.length ∧ fTys.length = fields.length ∧
        (let fieldApps := fields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
         (∀ (k : Nat) (f : Offset × _root_.MiniRust.Ty) τᵢ ti, sizedFields[k]? = some f → fTys[k]? = some τᵢ → fieldApps[k]? = some ti →
           SymTyAppCompat sc.env τᵢ ti ∧
           ∃ rty_i subSz subAl,
             TyApp.resolve? T pc ctx.κ ti false 64 = .ok rty_i ∧
             rty_i.ty = f.2 ∧ f.2.layout? T = some (LayoutStrategy.Sized subSz subAl))) := by
    intro τ' t' hc; induction hc with
    | @typeVar _ _ _ _ _ _ _ rty_w _ _ hr_w _ _ _ _ hr_a _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, fields, mConsts', rTraits', sizedFields, head, rest⟩
      refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, fields, mConsts', rTraits', sizedFields, head, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1,
        fun rty₀ h0 => ?_, rest.2.2.2.2.2⟩
      rw [hκ] at hr_w hr_a; rw [hr_w] at h0; cases h0; exact rest.2.2.2.2.1 rty_w hr_a
    | @adtAlias _ _ _ _ _ rty_w _ _ _ _ _ _ _ _ _ _ hr_w _ _ _ _ _ _ hr_a _ _ _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, fields, mConsts', rTraits', sizedFields, head, rest⟩
      refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, fields, mConsts', rTraits', sizedFields, head, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1,
        fun rty₀ h0 => ?_, rest.2.2.2.2.2⟩
      rw [hκ] at hr_w hr_a; rw [hr_w] at h0; cases h0; exact rest.2.2.2.2.1 rty_w hr_a
    | @patternPoly _ _ _ _ _ _ _ rty_w rty_b _ _ hr_w _ _ _ hr_b hty_eq _ _ _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, fields, mConsts', rTraits', sizedFields, head, rest⟩
      refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, fields, mConsts', rTraits', sizedFields, head, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1,
        fun rty₀ h0 => ?_, rest.2.2.2.2.2⟩
      rw [hκ] at hr_w hr_b; rw [hr_w] at h0; cases h0; exact (rest.2.2.2.2.1 rty_b hr_b).trans hty_eq
    | @structAdt _ _ _ _ _ fTys_w id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt fields
        mConsts' rTraits' sizedFields head hst_w hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
        htup hnp hlen_sf hlen_f hno_enum hlay_fn hf_comp =>
      intro heq; cases heq
      rw [henvK] at hst_w; rw [hstruct] at hst_w; cases hst_w
      let t_core := TyApp.poly id tyApps cArgs trArgs
      have hc_self : SymTyAppCompat sc.env (.adt id_s rs ts cs trs) t_core :=
        .structAdt (by rw [henvK]; exact hstruct) hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
          htup hnp hlen_sf hlen_f hno_enum hlay_fn hf_comp
      obtain ⟨rty_w, htr_w, hnc_w, hres_w, hwf_w⟩ := hwf.exprWf.compat_resolves_wf _ t_core hc_self
      rw [hκ] at hres hrl htrs; rw [hres] at hres_w; cases hres_w
      have hsz_core : rty.pointee.layout.isSized = true := by
        have rty_wf := TyApp.resolve?_wf pc ctx.κ htr_w hres
        have hl := rty_wf.layout_eq; rw [htup] at hl
        have ht_lay : (_root_.MiniRust.Ty.Tuple sizedFields head none).layout? T =
            some (.Sized head.headSizeAndAlign.1 head.headSizeAndAlign.2) := rfl
        rw [ht_lay, Option.some.injEq] at hl; rw [← hl]; simp [LayoutStrategy.isSized]
      refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, fields, mConsts', rTraits', sizedFields, head, hc_self, htr_w, hnc_w, hres,
        (fun rty₀ hr₀ => by rw [hres] at hr₀; cases hr₀; rfl),
        hrl, htrs, hgp, hadt, hkind, hct, hnone, hnotBox, hnotUC, htup, hsz_core, hwf_w, hnp,
        hlen_sf, hlen_f, fun k ⟨off, fty⟩ τᵢ ti hsf hτ hfa => ?_⟩
      obtain ⟨rty_i, _, _, hres_i, hty_i, hlay_i, _⟩ := hlay_fn k ti off fty hfa hsf
      rw [hκ] at hres_i
      exact ⟨hf_comp k τᵢ ti hτ hfa, rty_i, _, _, hres_i, hty_i, hlay_i⟩
    | @enumAdt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hno_struct _ _ _ =>
      intro heq; cases heq; rw [henvK] at hno_struct; rw [hstruct] at hno_struct; cases hno_struct
    | @unsafeCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hno_struct _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro heq; cases heq; rw [henvK] at hno_struct; rw [hstruct] at hno_struct; cases hno_struct
    | @hiResolved τ₀ _ _ _ _ hleaf hsh _ _ _ _ _ _ _ _ =>
      intro heq; subst heq
      have had : ∃ rs₀ ts₀ trs₀, τ₀ = .adt id_s rs₀ ts₀ cs trs₀ ∧
          ts₀.map ophShapeErase = ts.map ophShapeErase ∧
          trs₀.map ophShapeEraseTr = trs.map ophShapeEraseTr := by
        cases τ₀ <;> unfold RegionShapeEq at hsh <;> simp only [ophShapeErase_scalar, ophShapeErase_tuple,
          ophShapeErase_array, ophShapeErase_slice, ophShapeErase_adt, ophShapeErase_box,
          ophShapeErase_ref, ophShapeErase_rawPtr, ophShapeErase_pattern, ophShapeErase_fnDef,
          ophShapeErase_fnPtr, ophShapeErase_typeVar, ophShapeErase_traitType, ophShapeErase_never] at hsh <;>
          try cases hsh
        injection hsh with hi _ hts hc htrs; subst hi hc
        exact ⟨_, _, _, rfl, hts, htrs⟩
      rcases had with ⟨rs₀, ts₀, trs₀, rfl, hts, htrs⟩
      obtain ⟨fTys₀, hst₀, _⟩ := ers_inst_structFieldSymTys_eqUpToRegions hts.symm htrs.symm hstruct
      have hnone := hleaf.1; rw [henvK, hst₀] at hnone; cases hnone
    | _ => intro heq; cases heq
  exact hrec hcomp rfl

theorem ers_inst_strip_enum_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {id_s : TypeDeclId} {vid : VariantId} {disc : Int}
    {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {vTys : List SymTy} {t : TyApp}
    (henum : enumVariantFieldSymTys? krate id_s vid disc rs ts cs trs = some vTys)
    (hcomp : SymTyAppCompat sc.env (.adt id_s rs ts cs trs) t) :
    ∃ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt variants
        mConsts' rTraits' vmap dt disc_m size align vName vFields var vSized vHead,
      let t_core := TyApp.poly id tyApps cArgs trArgs
      SymTyAppCompat sc.env (.adt id_s rs ts cs trs) t_core ∧
      TyApp.TraitRefsWf T pc.env.prog t_core ∧ TyAppNoCycleStubs t_core ∧
      TyApp.resolve? T pc ctx.κ t_core false 64 = .ok rty ∧
      (∀ rty₀, TyApp.resolve? T pc ctx.κ t false 64 = .ok rty₀ → rty.ty = rty₀.ty) ∧
      TyApp.resolveList? T pc ctx.κ tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc ctx.κ trArgs = .ok rTrs ∧
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') ∧
      findAdt? pc.bundle declId = .ok adt ∧
      adt.kind = .Enum variants ∧
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') ∧
      (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none ∧
      adt.isBox = false ∧ (adt.isUnsafeCell || adt.isUnsafePinned) = false ∧
      rty.ty = .Enum vmap dt disc_m size align ∧ rty.pointee.layout.isSized = true ∧
      rty.ty.Wf T pc.env.prog ∧ NonPackedTy T rty.ty = true ∧
      variants.find? (fun (_, vd, _) => vd == disc) = some (vName, disc, vFields) ∧
      vmap.get disc = some var ∧ var.ty = .Tuple vSized vHead none ∧
      vTys.length = vSized.length ∧ vTys.length = vFields.length ∧
      (let vFieldApps := vFields.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
       (∀ (k : Nat) (f : Offset × _root_.MiniRust.Ty) τᵢ ti, vSized[k]? = some f → vTys[k]? = some τᵢ → vFieldApps[k]? = some ti →
         SymTyAppCompat sc.env τᵢ ti ∧
         ∃ rty_i subSz subAl,
           TyApp.resolve? T pc ctx.κ ti false 64 = .ok rty_i ∧
           rty_i.ty = f.2 ∧ f.2.layout? T = some (LayoutStrategy.Sized subSz subAl))) := by
  have hκ := hwf.hκ
  have henvK := hwf.henvKrate
  have hrec : ∀ {τ' : SymTy} {t' : TyApp}, SymTyAppCompat sc.env τ' t' →
      τ' = .adt id_s rs ts cs trs →
      ∃ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt variants
          mConsts' rTraits' vmap dt disc_m size align vName vFields var vSized vHead,
        let t_core := TyApp.poly id tyApps cArgs trArgs
        SymTyAppCompat sc.env (.adt id_s rs ts cs trs) t_core ∧
        TyApp.TraitRefsWf T pc.env.prog t_core ∧ TyAppNoCycleStubs t_core ∧
        TyApp.resolve? T pc ctx.κ t_core false 64 = .ok rty ∧
        (∀ rty₀, TyApp.resolve? T pc ctx.κ t' false 64 = .ok rty₀ → rty.ty = rty₀.ty) ∧
        TyApp.resolveList? T pc ctx.κ tyApps true 64 = .ok rTys ∧
        TyApp.resolveTraitArgs? T pc ctx.κ trArgs = .ok rTrs ∧
        getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') ∧
        findAdt? pc.bundle declId = .ok adt ∧
        adt.kind = .Enum variants ∧
        resolveConstsAndTraitsLocal T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
          .ok (mConsts', rTraits') ∧
        (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none ∧
        adt.isBox = false ∧ (adt.isUnsafeCell || adt.isUnsafePinned) = false ∧
        rty.ty = .Enum vmap dt disc_m size align ∧ rty.pointee.layout.isSized = true ∧
        rty.ty.Wf T pc.env.prog ∧ NonPackedTy T rty.ty = true ∧
        variants.find? (fun (_, vd, _) => vd == disc) = some (vName, disc, vFields) ∧
        vmap.get disc = some var ∧ var.ty = .Tuple vSized vHead none ∧
        vTys.length = vSized.length ∧ vTys.length = vFields.length ∧
        (let vFieldApps := vFields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
         (∀ (k : Nat) (f : Offset × _root_.MiniRust.Ty) τᵢ ti, vSized[k]? = some f → vTys[k]? = some τᵢ → vFieldApps[k]? = some ti →
           SymTyAppCompat sc.env τᵢ ti ∧
           ∃ rty_i subSz subAl,
             TyApp.resolve? T pc ctx.κ ti false 64 = .ok rty_i ∧
             rty_i.ty = f.2 ∧ f.2.layout? T = some (LayoutStrategy.Sized subSz subAl))) := by
    intro τ' t' hc; induction hc with
    | @typeVar _ _ _ _ _ _ _ rty_w _ _ hr_w _ _ _ _ hr_a _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, variants, mConsts', rTraits', vmap, dt, disc_m, size, align, vName, vFields, var, vSized, vHead, rest⟩
      refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, variants, mConsts', rTraits', vmap, dt, disc_m, size, align, vName, vFields, var, vSized, vHead,
        rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, (fun rty₀ h0 => by
          rw [hκ] at hr_w hr_a; rw [hr_w] at h0; cases h0; exact rest.2.2.2.2.1 rty_w hr_a),
        rest.2.2.2.2.2⟩
    | @adtAlias _ _ _ _ _ rty_w _ _ _ _ _ _ _ _ _ _ hr_w _ _ _ _ _ _ hr_a _ _ _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, variants, mConsts', rTraits', vmap, dt, disc_m, size, align, vName, vFields, var, vSized, vHead, rest⟩
      refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, variants, mConsts', rTraits', vmap, dt, disc_m, size, align, vName, vFields, var, vSized, vHead,
        rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, (fun rty₀ h0 => by
          rw [hκ] at hr_w hr_a; rw [hr_w] at h0; cases h0; exact rest.2.2.2.2.1 rty_w hr_a),
        rest.2.2.2.2.2⟩
    | @patternPoly _ _ _ _ _ _ _ rty_w rty_b _ _ hr_w _ _ _ hr_b hty_eq _ _ _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, variants, mConsts', rTraits', vmap, dt, disc_m, size, align, vName, vFields, var, vSized, vHead, rest⟩
      refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, variants, mConsts', rTraits', vmap, dt, disc_m, size, align, vName, vFields, var, vSized, vHead,
        rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, (fun rty₀ h0 => by
          rw [hκ] at hr_w hr_b; rw [hr_w] at h0; cases h0; exact (rest.2.2.2.2.1 rty_b hr_b).trans hty_eq),
        rest.2.2.2.2.2⟩
    | @structAdt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hno_enum _ _ =>
      intro heq; cases heq; have h1 := hno_enum vid disc; rw [henvK, henum] at h1; cases h1
    | @enumAdt _ _ _ _ _ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt variants
        mConsts' rTraits' vmap dt disc_m size align hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
        hen_ty hnp hno_struct hv_meta hv_lay hv_comp =>
      intro heq; cases heq
      let t_core := TyApp.poly id tyApps cArgs trArgs
      have hc_self : SymTyAppCompat sc.env (.adt id_s rs ts cs trs) t_core :=
        .enumAdt hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC hen_ty hnp hno_struct hv_meta hv_lay hv_comp
      obtain ⟨rty_w, htr_w, hnc_w, hres_w, hwf_w⟩ := hwf.exprWf.compat_resolves_wf _ t_core hc_self
      rw [hκ] at hres hrl htrs; rw [hres] at hres_w; cases hres_w
      have hsz_core : rty.pointee.layout.isSized = true := by
        have rty_wf := TyApp.resolve?_wf pc ctx.κ htr_w hres
        have hl := rty_wf.layout_eq; rw [hen_ty] at hl
        have he_lay : (_root_.MiniRust.Ty.Enum vmap dt disc_m size align).layout? T = some (.Sized size align) := rfl
        rw [he_lay, Option.some.injEq] at hl; rw [← hl]; simp [LayoutStrategy.isSized]
      obtain ⟨vName, vFields, var, vSized, vHead, hvf, hvm, hvty, hlen1, hlen2⟩ :=
        hv_meta vid disc vTys (by rw [henvK]; exact henum)
      refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, variants, mConsts', rTraits', vmap, dt, disc_m, size, align, vName, vFields, var, vSized, vHead,
        hc_self, htr_w, hnc_w, hres, (fun rty₀ hr₀ => by rw [hres] at hr₀; cases hr₀; rfl),
        hrl, htrs, hgp, hadt, hkind, hct, hnone, hnotBox, hnotUC, hen_ty, hsz_core, hwf_w, hnp,
        hvf, hvm, hvty, hlen1, hlen2, fun k ⟨off, fty⟩ τᵢ ti hvs hτ hfa => ?_⟩
      obtain ⟨rty_i, _, _, hres_i, hty_i, hlay_i, _⟩ :=
        hv_lay vid disc vTys vName vFields var vSized vHead (by rw [henvK]; exact henum) hvf hvm hvty k ti off fty hfa hvs
      rw [hκ] at hres_i
      exact ⟨hv_comp vid disc vTys vName vFields var vSized vHead (by rw [henvK]; exact henum) hvf hvm hvty k τᵢ ti hτ hfa,
        rty_i, _, _, hres_i, hty_i, hlay_i⟩
    | @unsafeCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hno_enum _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro heq; cases heq; have h1 := hno_enum vid disc; rw [henvK, henum] at h1; cases h1
    | @hiResolved τ₀ _ _ _ _ hleaf hsh _ _ _ _ _ _ _ _ =>
      intro heq; subst heq
      have had : ∃ rs₀ ts₀ trs₀, τ₀ = .adt id_s rs₀ ts₀ cs trs₀ ∧
          ts₀.map ophShapeErase = ts.map ophShapeErase ∧
          trs₀.map ophShapeEraseTr = trs.map ophShapeEraseTr := by
        cases τ₀ <;> unfold RegionShapeEq at hsh <;> simp only [ophShapeErase_scalar, ophShapeErase_tuple,
          ophShapeErase_array, ophShapeErase_slice, ophShapeErase_adt, ophShapeErase_box,
          ophShapeErase_ref, ophShapeErase_rawPtr, ophShapeErase_pattern, ophShapeErase_fnDef,
          ophShapeErase_fnPtr, ophShapeErase_typeVar, ophShapeErase_traitType, ophShapeErase_never] at hsh <;>
          try cases hsh
        injection hsh with hi _ hts hc htrs; subst hi hc
        exact ⟨_, _, _, rfl, hts, htrs⟩
      rcases had with ⟨rs₀, ts₀, trs₀, rfl, hts, htrs⟩
      obtain ⟨vTys₀, he₀, _⟩ := ers_inst_enumVariantFieldSymTys_eqUpToRegions hts.symm htrs.symm henum
      have hnone := hleaf.2 vid disc; rw [henvK, he₀] at hnone; cases hnone
    | _ => intro heq; cases heq
  exact hrec hcomp rfl

theorem ers_inst_strip_array_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {elemTy : SymTy} {len : Nat} {t : TyApp}
    (hcomp : SymTyAppCompat sc.env (.array elemTy len) t) :
    ∃ id tyApps cArgs trArgs rty rty_el rTys rTrs elem count mElem mCount arrSz elemSz elemAl,
      let t_core := TyApp.poly id tyApps cArgs trArgs
      let elemApp := TyApp.poly elem tyApps cArgs trArgs
      SymTyAppCompat sc.env (.array elemTy len) t_core ∧
      TyApp.TraitRefsWf T pc.env.prog t_core ∧ TyAppNoCycleStubs t_core ∧
      TyApp.resolve? T pc ctx.κ t_core false 64 = .ok rty ∧
      (∀ rty₀, TyApp.resolve? T pc ctx.κ t false 64 = .ok rty₀ → rty.ty = rty₀.ty) ∧
      TyApp.resolveList? T pc ctx.κ tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc ctx.κ trArgs = .ok rTrs ∧
      getPolyTy? pc.bundle id = .ok (.Array elem count) ∧
      rty.ty = .Array mElem mCount ∧ rty.pointee.layout.isSized = true ∧
      rty.ty.Wf T pc.env.prog ∧
      rty.ty.layout? T = some (.Sized arrSz elemAl) ∧
      mElem.layout? T = some (.Sized elemSz elemAl) ∧
      elemAl.isAligned elemSz.bytes = true ∧
      len * elemSz.raw ≤ arrSz.raw ∧ len = mCount.toNat ∧
      TyApp.resolve? T pc ctx.κ elemApp false 64 = .ok rty_el ∧
      rty_el.ty = mElem ∧ rty_el.pointee.layout.isSized = true ∧
      TyApp.TraitRefsWf T pc.env.prog elemApp ∧ TyAppNoCycleStubs elemApp ∧
      SymTyAppCompat sc.env elemTy elemApp := by
  have hκ := hwf.hκ
  have hrec : ∀ {τ' : SymTy} {t' : TyApp}, SymTyAppCompat sc.env τ' t' → τ' = .array elemTy len →
      ∃ id tyApps cArgs trArgs rty rty_el rTys rTrs elem count mElem mCount arrSz elemSz elemAl,
        let t_core := TyApp.poly id tyApps cArgs trArgs
        let elemApp := TyApp.poly elem tyApps cArgs trArgs
        SymTyAppCompat sc.env (.array elemTy len) t_core ∧
        TyApp.TraitRefsWf T pc.env.prog t_core ∧ TyAppNoCycleStubs t_core ∧
        TyApp.resolve? T pc ctx.κ t_core false 64 = .ok rty ∧
        (∀ rty₀, TyApp.resolve? T pc ctx.κ t' false 64 = .ok rty₀ → rty.ty = rty₀.ty) ∧
        TyApp.resolveList? T pc ctx.κ tyApps true 64 = .ok rTys ∧
        TyApp.resolveTraitArgs? T pc ctx.κ trArgs = .ok rTrs ∧
        getPolyTy? pc.bundle id = .ok (.Array elem count) ∧
        rty.ty = .Array mElem mCount ∧ rty.pointee.layout.isSized = true ∧
        rty.ty.Wf T pc.env.prog ∧
        rty.ty.layout? T = some (.Sized arrSz elemAl) ∧
        mElem.layout? T = some (.Sized elemSz elemAl) ∧
        elemAl.isAligned elemSz.bytes = true ∧
        len * elemSz.raw ≤ arrSz.raw ∧ len = mCount.toNat ∧
        TyApp.resolve? T pc ctx.κ elemApp false 64 = .ok rty_el ∧
        rty_el.ty = mElem ∧ rty_el.pointee.layout.isSized = true ∧
        TyApp.TraitRefsWf T pc.env.prog elemApp ∧ TyAppNoCycleStubs elemApp ∧
        SymTyAppCompat sc.env elemTy elemApp := by
    intro τ' t' hc; induction hc with
    | @typeVar _ _ _ _ _ _ _ rty_w _ _ hr_w _ _ _ _ hr_a _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rty_el, rTys, rTrs, elem, count, mElem, mCount,
        arrSz, elemSz, elemAl, rest⟩
      refine ⟨id, tyApps, cArgs, trArgs, rty, rty_el, rTys, rTrs, elem, count, mElem, mCount,
        arrSz, elemSz, elemAl, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, (fun rty₀ h0 => by
          rw [hκ] at hr_w hr_a; rw [hr_w] at h0; cases h0; exact rest.2.2.2.2.1 rty_w hr_a),
        rest.2.2.2.2.2⟩
    | @adtAlias _ _ _ _ _ rty_w _ _ _ _ _ _ _ _ _ _ hr_w _ _ _ _ _ _ hr_a _ _ _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rty_el, rTys, rTrs, elem, count, mElem, mCount,
        arrSz, elemSz, elemAl, rest⟩
      refine ⟨id, tyApps, cArgs, trArgs, rty, rty_el, rTys, rTrs, elem, count, mElem, mCount,
        arrSz, elemSz, elemAl, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, (fun rty₀ h0 => by
          rw [hκ] at hr_w hr_a; rw [hr_w] at h0; cases h0; exact rest.2.2.2.2.1 rty_w hr_a),
        rest.2.2.2.2.2⟩
    | @patternPoly _ _ _ _ _ _ _ rty_w rty_b _ _ hr_w _ _ _ hr_b hty_eq _ _ _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rty_el, rTys, rTrs, elem, count, mElem, mCount,
        arrSz, elemSz, elemAl, rest⟩
      refine ⟨id, tyApps, cArgs, trArgs, rty, rty_el, rTys, rTrs, elem, count, mElem, mCount,
        arrSz, elemSz, elemAl, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, (fun rty₀ h0 => by
          rw [hκ] at hr_w hr_b; rw [hr_w] at h0; cases h0; exact (rest.2.2.2.2.1 rty_b hr_b).trans hty_eq),
        rest.2.2.2.2.2⟩
    | @array _ _ id tyApps cArgs trArgs rty rty_el rTys rTrs elem count mElem mCount arrSz elemSz elemAl
        hres hrl htrs hgp harr hlay_a hlay_e hal hmul hres_el hty_el hlen_eq hc_el =>
      intro heq; cases heq
      let t_core := TyApp.poly id tyApps cArgs trArgs
      let elemApp := TyApp.poly elem tyApps cArgs trArgs
      have hc_self : SymTyAppCompat sc.env (.array elemTy len) t_core :=
        .array hres hrl htrs hgp harr hlay_a hlay_e hal hmul hres_el hty_el hlen_eq hc_el
      obtain ⟨rty_w, htr_w, hnc_w, hres_w, hwf_w⟩ := hwf.exprWf.compat_resolves_wf _ t_core hc_self
      obtain ⟨rty_ew, htr_ew, hnc_ew, hres_ew, _⟩ := hwf.exprWf.compat_resolves_wf _ elemApp hc_el
      rw [hκ] at hres hrl htrs hres_el
      rw [hres] at hres_w; cases hres_w
      rw [hres_el] at hres_ew; cases hres_ew
      have hsz_core : rty.pointee.layout.isSized = true := by
        have rty_wf := TyApp.resolve?_wf pc ctx.κ htr_w hres
        have hl := rty_wf.layout_eq; rw [hlay_a, Option.some.injEq] at hl; rw [← hl]; simp [LayoutStrategy.isSized]
      have hsz_el : rty_el.pointee.layout.isSized = true := by
        have rty_ewf := TyApp.resolve?_wf pc ctx.κ htr_ew hres_el
        have hl := rty_ewf.layout_eq; rw [hty_el, hlay_e, Option.some.injEq] at hl; rw [← hl]; simp [LayoutStrategy.isSized]
      exact ⟨id, tyApps, cArgs, trArgs, rty, rty_el, rTys, rTrs, elem, count, mElem, mCount,
        arrSz, elemSz, elemAl, hc_self, htr_w, hnc_w, hres,
        (fun rty₀ hr₀ => by rw [hres] at hr₀; cases hr₀; rfl),
        hrl, htrs, hgp, harr, hsz_core, hwf_w, hlay_a, hlay_e, hal, hmul, hlen_eq,
        hres_el, hty_el, hsz_el, htr_ew, hnc_ew, hc_el⟩
    | @hiResolved τ₀ _ _ _ _ hleaf hsh _ _ _ _ _ _ _ _ =>
      intro heq; subst heq
      cases τ₀ <;> unfold RegionShapeEq at hsh <;> simp only [ophShapeErase_scalar, ophShapeErase_tuple,
        ophShapeErase_array, ophShapeErase_slice, ophShapeErase_adt, ophShapeErase_box,
        ophShapeErase_ref, ophShapeErase_rawPtr, ophShapeErase_pattern, ophShapeErase_fnDef,
        ophShapeErase_fnPtr, ophShapeErase_typeVar, ophShapeErase_traitType, ophShapeErase_never] at hsh <;>
        try cases hsh
      simp [SymTyIsLeafOrOpaque] at hleaf
    | _ => intro heq; cases heq
  exact hrec hcomp rfl

theorem ers_inst_enum_disc_eq
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (hcompat : CrateBundleCompat krate sc.opaqueAdts ctx.ptrSize pc.bundle)
    {id : TypeDeclId} {vid : VariantId} {vd : VariantDecl}
    {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {τs : List SymTy} {disc : Int}
    {destTy : MiniRust.LLBC.Ty} {tyId : PolyTyId}
    {variants : SpecMap Int Variant} {dt : IntType} {d : Discriminator} {sz : Size} {al : Align}
    (henum : enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid none sc.ctx.aliasFuel = some (vd, τs))
    (hdisc : variantDiscriminant? pc.bundle id vid = .ok disc)
    (htyl : TyLowers ctx.krate ctx.ptrSize pc.bundle destTy tyId)
    (hres : resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId = .ok (.Enum variants dt d sz al))
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.adt id rs ts cs trs)) :
    vd.discriminant.value = disc := by
  have hkrate := hwf.hkrate
  have henum0 := henum
  unfold enumAdtVariantFields? at henum
  simp only [bind, Option.bind, pure, Option.pure] at henum
  split at henum <;> try cases henum
  cases htd : (krate.typeDecls[id]?).join <;> simp [htd] at henum
  rename_i td
  split at henum <;> try cases henum
  rename_i hn_opaq
  split at henum <;> try cases henum
  rename_i hn_gen
  cases hkind : td.kind <;> simp [hkind] at henum
  rename_i vs
  cases hv : vs[vid]? <;> simp [hv] at henum
  have hvd_eq : _ = vd := by
    cases hm : SymTy.ofLLBCTyList? krate sc.ctx.aliasFuel _ 0 <;> simp [hm] at henum
    exact henum.1
  rcases hdest with ⟨τ_dest, hof, heq_reg⟩
  obtain ⟨rs', ts', trs', rfl, hts_m, htrs_m⟩ := symTy_eqUpToRegions_adt_right heq_reg
  simp only [Option.map_eq_some_iff] at hof
  rcases hof with ⟨τ₀, hof₀, hsub⟩
  obtain ⟨_, ts₀, _, rfl, _, hmap_ts⟩ := substRegion_eq_adt hsub
  have hts_len : ts₀.length = ts'.length := by simpa using congrArg List.length hmap_ts
  have hts'_len : ts'.length = ts.length := by
    have := congrArg List.length hts_m; simp only [List.length_map] at this; exact this.symm
  have htd_len : ts.length = td.generics.numTypes := by
    by_contra hne; simp [hne] at hn_gen
  have hget_td : _root_.MiniRust.LLBC.getTypeDecl? krate id = some td := htd
  have htd_id : td.id = id := by
    obtain ⟨_, hk⟩ := ers_getTypeDecl?_some_lt hget_td
    exact hcompat.typeDecl_id_eq id td hk
  have hnbox : td.isBox = false := by
    by_contra hbt
    have hb1 : (td.isBox == true) = true := by simp [hbt]
    have hsm : semIsOpaqueOrPackedAdt td = true := by
      unfold TypeDecl.isBox at hb1
      simp only [beq_iff_eq] at hb1
      simp [semIsOpaqueOrPackedAdt, hb1]
    simp [hsm] at hn_opaq
  have hnb_d : (td.isBox && decide (0 < td.generics.numTypes)) = false := by simp [hnbox]
  have hdest_adt : ∃ tref, destTy = .Adt tref ∧ tref.id = id ∧ tref.generics.types.length = td.generics.numTypes ∧
      tref.builtin ≠ some .Str := by
    cases destTy with
    | Adt tref =>
      by_cases hbt : (match tref.builtin with | some (.Tuple _) => true | _ => false) = true
      · cases hb : tref.builtin <;> simp [hb] at hbt
        simp [SymTy.ofLLBCTy?, hb] at hof₀
      · have hbt_str : (tref.builtin == some .Str) = false := by
          cases hb : tref.builtin <;> try rfl
          simp [SymTy.ofLLBCTy?, hb] at hof₀
        have hnotStr : tref.builtin ≠ some .Str := fun heq => by rw [heq] at hbt_str; cases hbt_str
        have hof1 := hof₀; unfold SymTy.ofLLBCTy? at hof1
        simp only [hbt, Bool.false_eq_true, ↓reduceIte, hbt_str] at hof1
        split at hof1
        · cases tref.generics.types with | nil => simp at hof1 | cons _ _ => simp at hof1
        · simp only [bind, Option.bind, pure, Option.pure] at hof1
          cases htd_r : (krate.typeDecls[tref.id]?).join <;> simp [htd_r] at hof1
          · cases hm_t : SymTy.ofLLBCTyList? krate sc.ctx.aliasFuel tref.generics.types 0 <;> simp [hm_t] at hof1
            cases hm_c : mapMOption constIntVal? tref.generics.constGenerics <;> simp [hm_c] at hof1
            cases hm_tr : SymTraitRef.ofLLBCTraitRefList? krate sc.ctx.aliasFuel tref.generics.traitRefs 0 <;> simp [hm_tr] at hof1
            obtain ⟨rfl, _, hts_eq, _⟩ := hof1
            exact ⟨tref, rfl, rfl, by
              have hl := SymTy.ofLLBCTyList?_length hm_t
              rw [hts_eq, hts_len, hts'_len, htd_len] at hl; exact hl, hnotStr⟩
          · rename_i td'
            cases hk' : td'.kind <;> simp [hk'] at hof1 <;>
              cases hm_t : SymTy.ofLLBCTyList? krate sc.ctx.aliasFuel tref.generics.types 0 <;> simp [hm_t] at hof1 <;>
              cases hm_c : mapMOption constIntVal? tref.generics.constGenerics <;> simp [hm_c] at hof1 <;>
              cases hm_tr : SymTraitRef.ofLLBCTraitRefList? krate sc.ctx.aliasFuel tref.generics.traitRefs 0 <;> simp [hm_tr] at hof1 <;>
              obtain ⟨rfl, _, hts_eq, _⟩ := hof1 <;>
              exact ⟨tref, rfl, rfl, by
                have hl := SymTy.ofLLBCTyList?_length hm_t
                rw [hts_eq, hts_len, hts'_len, htd_len] at hl; exact hl, hnotStr⟩
    | Scalar _ | Never | TypeVar _ | Array _ _ | Slice _ | Ref _ _ _ | RawPtr _ _ | Pattern _ _
    | FnDef _ | FnPtr _ _ _ _ _ _ _ | TraitType _ _ _ | DynTrait _ _ _ _ | PtrMetadata _ | Error _ =>
      simp [SymTy.ofLLBCTy?] at hof₀
      first | (cases hof₀) | (split at hof₀ <;> cases hof₀) |
        (cases h1 : SymTy.ofLLBCTy? _ _ _ _ <;> simp [h1] at hof₀) |
        (cases h1 : SymTy.ofLLBCTyList? _ _ _ _ <;> simp [h1] at hof₀) |
        (cases h1 : SymTraitRef.ofLLBCTraitRef? _ _ _ _ <;> simp [h1] at hof₀)
  rcases hdest_adt with ⟨tref, rfl, rfl, hlen_tr, hnotStr⟩
  have hnnn_d : ((isNonNullTypeDecl td || isDynMetadataTypeDecl td) &&
      decide (0 < td.generics.numTypes)) = false := by
    by_cases hnt0 : 0 < td.generics.numTypes
    · have hhead : tref.generics.types.head?.isSome = true := by
        cases hgt : tref.generics.types with
        | nil => rw [hgt] at hlen_tr; simp at hlen_tr; omega
        | cons _ _ => rfl
      have hty' : checkTyLowersAux krate ctx.ptrSize pc.bundle (.Adt tref) tyId 64 = true := by
        rw [← hkrate]; exact htyl
      unfold checkTyLowersAux at hty'
      cases hget : pc.bundle.polyTypes[tyId]? with
      | none => rw [hget] at hty'; simp at hty'
      | some def_ =>
        rw [hget] at hty'; dsimp only at hty'
        have hbox_f : (((tref.builtin == some .Box) ||
            ((_root_.MiniRust.LLBC.getTypeDecl? krate tref.id).map isBoxTypeDecl |>.getD false)) &&
            tref.generics.types.head?.isSome) = false := by
          by_contra hbx
          have hbx_t : (((tref.builtin == some .Box) ||
              ((_root_.MiniRust.LLBC.getTypeDecl? krate tref.id).map isBoxTypeDecl |>.getD false)) &&
              tref.generics.types.head?.isSome) = true := by
            cases h_v : ((tref.builtin == some .Box) ||
                ((_root_.MiniRust.LLBC.getTypeDecl? krate tref.id).map isBoxTypeDecl |>.getD false)) &&
                tref.generics.types.head?.isSome <;> simp_all
          simp only [hbx_t, ↓reduceIte] at hty'
          cases def_ with
          | Box ptId allocId? =>
            unfold resolvePolyTy? MiniRust.Poly.resolvePoly? getPolyTy? at hres
            obtain ⟨hlt, heq_g⟩ := Array.getElem?_eq_some_iff.mp hget
            simp [hlt, heq_g, bind, Except.bind, pure, Except.pure] at hres
            split at hres <;> simp at hres
            cases hres
          | _ => simp at hty'
        simp only [hbox_f, Bool.false_eq_true, ↓reduceIte] at hty'
        have h1 : isNonNullTypeDecl td = false := by
          by_contra h1t
          have hnn : isNonNullRef krate tref = true := by
            have h1t' : isNonNullTypeDecl td = true := by cases h_b : isNonNullTypeDecl td <;> simp_all
            simp [isNonNullRef, hget_td, h1t', hhead]
          simp only [hnn, ↓reduceIte] at hty'
          cases def_ with
          | Pattern rawPtrId pat? =>
            cases pat? with
            | some p =>
              cases p <;> simp at hty'
              cases hgp2 : pc.bundle.polyTypes[rawPtrId]? <;> simp [hgp2] at hty'
              rename_i def2; cases def2 with
              | RawPtr p =>
                unfold resolvePolyTy? MiniRust.Poly.resolvePoly? getPolyTy? at hres
                obtain ⟨hlt, heq_g⟩ := Array.getElem?_eq_some_iff.mp hget
                simp only [hlt, ↓reduceDIte, heq_g, bind, Except.bind] at hres
                split at hres <;> try cases hres
                split at hres <;> try cases hres
                cases hres
              | _ => simp at hty'
            | none => simp at hty'
          | _ => simp at hty'
        have h2 : isDynMetadataTypeDecl td = false := by
          by_contra h2t
          have hdm : isDynMetadataRef krate tref = true := by
            have h2t' : isDynMetadataTypeDecl td = true := by cases h_b : isDynMetadataTypeDecl td <;> simp_all
            simp [isDynMetadataRef, hget_td, h2t', hhead]
          have hnn_f : isNonNullRef krate tref = false := by simp [isNonNullRef, hget_td, h1]
          simp only [hnn_f, Bool.false_eq_true, ↓reduceIte, hdm] at hty'
          cases def_ with
          | DynMetadata ptId =>
            unfold resolvePolyTy? MiniRust.Poly.resolvePoly? getPolyTy? at hres
            obtain ⟨hlt, heq_g⟩ := Array.getElem?_eq_some_iff.mp hget
            simp [hlt, heq_g, bind, Except.bind, pure, Except.pure] at hres
            split at hres <;> cases hres
          | _ => simp at hty'
        simp [h1, h2]
    · simp [hnt0]
  unfold variantDiscriminant? at hdisc
  simp only [bind, Except.bind, pure, Except.pure] at hdisc
  cases hadt : findAdt? pc.bundle tref.id with
  | error _ => rw [hadt] at hdisc; cases hdisc
  | ok adt =>
    rw [hadt] at hdisc; dsimp only at hdisc
    obtain ⟨_, _, _, pvs, hkind_a, _, hrow⟩ :=
      hcompat.enum_compat td vs adt (htd_id.symm ▸ hget_td) hnb_d hnnn_d hkind (htd_id.symm ▸ hadt)
    rw [hkind_a] at hdisc
    cases hpv : pvs[vid]? with
    | none => rw [hpv] at hdisc; cases hdisc
    | some pv =>
      rw [hpv] at hdisc; simp only [Except.ok.injEq] at hdisc
      have hp_eq := (hrow vid _ pv hv hpv).1
      have := hvd_eq.symm
      rw [this, ← hp_eq, hdisc]

theorem ers_inst_pendingEntry_operandTy_resolves
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (hcompat : CrateBundleCompat krate sc.opaqueAdts ctx.ptrSize pc.bundle)
    (hno : NoAliasDecls krate)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env : SymExecEnv sc.ctx}
    {s₀ s₁ : SymId} {Ω₀ : SymState} {ops : List MiniRust.LLBC.Operand}
    {vals : List PolyValueExpr} {mElems : List ValueExpr}
    {vs : List SymVal} {τs : List SymTy} {triples : List (PendingEntry T)}
    {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × rightProdType (τs.map sc.ctx.carrier))}
    {destTy : MiniRust.LLBC.Ty} {tyId : PolyTyId} {mTy : _root_.MiniRust.Ty} {τ_agg : SymTy}
    (_hops : EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω₀ ops vs τs Ω it_ops)
    (_hlow : checkOperandListLowers ctx.krate ctx.ptrSize pc.bundle ops vals = true)
    (_hinst : ValueListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv vals mElems)
    (htyl : TyLowers ctx.krate ctx.ptrSize pc.bundle destTy tyId)
    (hres : resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId = .ok mTy)
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy τ_agg)
    (hcase :
      ((τ_agg = .tuple τs ∧ ∃ fields head uf, mTy = .Tuple fields head uf) ∨
       (∃ id rs ts cs trs, τ_agg = .adt id rs ts cs trs ∧
         structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (none, τs) ∧
         ∃ fields head uf, mTy = .Tuple fields head uf) ∨
       (∃ id vid vd rs ts cs trs disc variants dt d sz al var fields head,
         τ_agg = .adt id rs ts cs trs ∧
         enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid none sc.ctx.aliasFuel = some (vd, τs) ∧
         mTy = .Enum variants dt d sz al ∧
         variantDiscriminant? pc.bundle id vid = .ok disc ∧
         variants.get disc = some var ∧
         var.ty = .Tuple fields head none) ∨
       (∃ elemTy len elemMr, τ_agg = .array elemTy len ∧ τs = List.replicate len elemTy ∧
         mTy = .Array elemMr (Int.ofNat len))))
    (_hvs : triples.map Prod.fst = vs) (hτs : triples.map (fun e => e.2.1) = τs)
    (_hlen : triples.length = ops.length) :
    CharonSimInvPending sc ci TermPost extPin fr Ω triples env extHook ⊢@{IProp GF}
      ⌜(∀ fields head uf,
          ((τ_agg = .tuple τs ∧ mTy = .Tuple fields head uf) ∨
           (∃ id rs ts cs trs, τ_agg = .adt id rs ts cs trs ∧
             structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (none, τs) ∧
             mTy = .Tuple fields head uf)) → uf = none) ∧
       (∀ fields head,
          ((τ_agg = .tuple τs ∧ mTy = .Tuple fields head none) ∨
           (∃ id rs ts cs trs, τ_agg = .adt id rs ts cs trs ∧
             structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (none, τs) ∧
             mTy = .Tuple fields head none) ∨
           (∃ id vid vd rs ts cs trs disc variants dt d sz al var,
             τ_agg = .adt id rs ts cs trs ∧
             enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid none sc.ctx.aliasFuel = some (vd, τs) ∧
             mTy = .Enum variants dt d sz al ∧
             variantDiscriminant? pc.bundle id vid = .ok disc ∧
             variants.get disc = some var ∧
             var.ty = .Tuple fields head none)) →
          ∀ k f ty_mr, fields[k]? = some f → (triples.map (fun e => e.2.2.2))[k]? = some ty_mr → f.2 = ty_mr) ∧
       (∀ elemTy len elemMr,
          τ_agg = .array elemTy len → τs = List.replicate len elemTy →
          mTy = .Array elemMr (Int.ofNat len) →
          ∀ ty_mr ∈ triples.map (fun e => e.2.2.2), elemMr = ty_mr)⌝ ∗
      CharonSimInvPending sc ci TermPost extPin fr Ω triples env extHook := by
  iintro Hsim
  icases (CharonSimInvPending_extract_entry_types $$ Hsim) with ⟨%hall, Hsim⟩
  isplitr
  · ipureintro
    obtain ⟨τ_dest, rty, heq_reg, hcomp, _, _, hres_r, hmty, _⟩ := ers_inst_destTy_compat hwf htyl hres hdest
    refine ⟨?_, ?_, ?_⟩
    · intro fields head uf hbr
      rcases hbr with ⟨rfl, rfl⟩ | ⟨id, rs, ts, cs, trs, rfl, hst, rfl⟩
      · obtain ⟨τs', rfl, _⟩ := symTy_eqUpToRegions_tuple_right heq_reg
        cases τs' with
        | nil =>
          rcases ers_inst_unit_tuple_compat hwf hcomp with
            ⟨_, _, _, _, rty_c, _, _, _, _, _, _, _, _, _, _, _, _, _, hres_c, hty_c, _, _, _, htup_c, _⟩ |
            ⟨H, hresH, _, htyH⟩
          · have heq := (hty_c rty hres_r).symm.trans htup_c
            rw [hmty] at heq; injection heq with _ _ huf; exact huf
          · have htu_unit : sc.env.resolve? (.tuple []) = some (unitHiTyRel pc) := by
              dsimp only [HiTypeEnv.resolve?]; rw [resolveSymHiTyRel?_unit]
            rw [htu_unit, Option.some.injEq] at hresH; subst hresH
            have heq := (htyH rty hres_r).symm.trans hmty
            rw [unitHiTyRel_resolvedTy] at heq
            injection heq with _ _ huf; exact huf.symm
        | cons _ _ =>
          obtain ⟨_, _, _, _, rty_c, _, _, _, _, _, _, _, _, _, _, _, _, _, hres_c, hty_c,
            _, _, _, _, _, _, _, _, _, htup_c, _⟩ := ers_inst_strip_tuple_compat hwf (by simp) hcomp
          have heq := (hty_c rty hres_r).symm.trans htup_c
          rw [hmty] at heq; injection heq with _ _ huf; exact huf
      · have hst' := ers_inst_structAdtFields_to_structFieldSymTys hno hst
        obtain ⟨rs', ts', trs', rfl, hts_m, htrs_m⟩ := symTy_eqUpToRegions_adt_right heq_reg
        obtain ⟨fTys', hst'_f, _⟩ := ers_inst_structFieldSymTys_eqUpToRegions hts_m htrs_m hst'
        obtain ⟨_, _, _, _, rty_c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hty_c,
          _, _, _, _, _, _, _, _, _, htup_c, _⟩ := ers_inst_strip_struct_compat hwf hst'_f hcomp
        have heq := (hty_c rty hres_r).symm.trans htup_c
        rw [hmty] at heq; injection heq with _ _ huf; exact huf
    · intro fields head hbr k f ty_mr hfk htk
      simp only [List.getElem?_map] at htk
      cases htr_k : triples[k]? with
      | none => simp [htr_k] at htk
      | some e_k =>
        simp only [htr_k, Option.map_some, Option.some.injEq] at htk
        subst htk
        have hmem := List.mem_of_getElem? htr_k
        obtain ⟨τ_i, t_i, rty_i, heq_i, hcomp_i, _, _, hres_i, hty_i, _⟩ := hall e_k hmem
        have hτk : τs[k]? = some e_k.2.1 := by
          have := congrArg (·[k]?) hτs
          simpa [List.getElem?_map, htr_k] using this
        rcases hbr with ⟨rfl, rfl⟩ | ⟨id, rs, ts, cs, trs, rfl, hst, rfl⟩ |
            ⟨id, vid, vd, rs, ts, cs, trs, disc, variants, dt, d, sz, al, var, rfl, henum, rfl, hvdisc, hvget, hvty⟩
        · obtain ⟨τs', rfl, hlen_eq, hreg_k⟩ := symTy_eqUpToRegions_tuple_right heq_reg
          cases τs' with
          | nil =>
            rcases ers_inst_unit_tuple_compat hwf hcomp with
              ⟨_, _, _, _, rty_c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hty_c,
                _, _, _, _, _, _, _, _, _, htup_c, _⟩ |
              ⟨H, hresH, _, htyH⟩
            · have heq := (hty_c rty hres_r).symm.trans htup_c
              rw [hmty] at heq; injection heq with hsf _; rw [← hsf] at hfk; cases hfk
            · have htu_unit : sc.env.resolve? (.tuple []) = some (unitHiTyRel pc) := by
                dsimp only [HiTypeEnv.resolve?]; rw [resolveSymHiTyRel?_unit]
              rw [htu_unit, Option.some.injEq] at hresH; subst hresH
              have heq := (htyH rty hres_r).symm.trans hmty
              rw [unitHiTyRel_resolvedTy] at heq; injection heq with hsf _
              rw [hsf] at hfk; cases hfk
          | cons _ _ =>
            obtain ⟨_, _, _, _, rty_c, _, _, _, _, _, _, _, _, _, _, _, sizedFields, _, _, _, _, _, hty_c,
              _, _, _, _, _, _, _, _, _, htup_c, _, _, _, hlen1, hlen2, hf_fn⟩ :=
              ers_inst_strip_tuple_compat hwf (by simp) hcomp
            have heq := (hty_c rty hres_r).symm.trans htup_c
            rw [hmty] at heq; injection heq with hsf _; subst hsf
            have hk_lt : k < fields.length := List.getElem?_eq_some_iff.mp hfk |>.1
            have hk_τ' : k < (_ :: _ : List SymTy).length := by omega
            obtain ⟨τ'_k, hτ'_k⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_τ', rfl⟩
            have hk_fa : k < (fields.length) := hk_lt
            simp only [List.length_map] at hlen2
            obtain ⟨ti, hfa_k⟩ : ∃ ti, (List.map _ _)[k]? = some ti := by
              rw [List.getElem?_eq_some_iff]; exact ⟨by simp; omega, rfl⟩
            obtain ⟨hcomp_f, rty_f, _, _, hres_f, hty_f, _⟩ := hf_fn k f τ'_k ti hfk hτ'_k hfa_k
            have hreg_tot := symTy_eqUpToRegions_trans heq_i (hreg_k k e_k.2.1 τ'_k hτk hτ'_k)
            have hty_eq := (hwf.exprWf.compat_eqUpToRegions hreg_tot hcomp_i hcomp_f hres_i hres_f).1
            rw [hty_i, hty_f] at hty_eq; exact hty_eq.symm
        · have hst' := ers_inst_structAdtFields_to_structFieldSymTys hno hst
          obtain ⟨rs', ts', trs', rfl, hts_m, htrs_m⟩ := symTy_eqUpToRegions_adt_right heq_reg
          obtain ⟨fTys', hst'_f, hlen_f, hreg_k⟩ := ers_inst_structFieldSymTys_eqUpToRegions hts_m htrs_m hst'
          obtain ⟨_, _, _, _, rty_c, _, _, _, _, _, _, _, _, _, _, _, sizedFields, _, _, _, _, _, hty_c,
            _, _, _, _, _, _, _, _, _, htup_c, _, _, _, hlen1, hlen2, hf_fn⟩ :=
            ers_inst_strip_struct_compat hwf hst'_f hcomp
          have heq := (hty_c rty hres_r).symm.trans htup_c
          rw [hmty] at heq; injection heq with hsf _; subst hsf
          have hk_lt : k < fields.length := List.getElem?_eq_some_iff.mp hfk |>.1
          obtain ⟨τ'_k, hτ'_k⟩ := List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩
          obtain ⟨ti, hfa_k⟩ : ∃ ti, (List.map _ _)[k]? = some ti := by
            rw [List.getElem?_eq_some_iff]; exact ⟨by simp; omega, rfl⟩
          obtain ⟨hcomp_f, rty_f, _, _, hres_f, hty_f, _⟩ := hf_fn k f τ'_k ti hfk hτ'_k hfa_k
          have hreg_tot := symTy_eqUpToRegions_trans heq_i (hreg_k k e_k.2.1 τ'_k hτk hτ'_k)
          have hty_eq := (hwf.exprWf.compat_eqUpToRegions hreg_tot hcomp_i hcomp_f hres_i hres_f).1
          rw [hty_i, hty_f] at hty_eq; exact hty_eq.symm
        · have hvd_d := ers_inst_enum_disc_eq hwf hcompat henum hvdisc htyl hres hdest
          have henum' := ers_inst_enumAdtVariantFields_to_enumVariantFieldSymTys hno henum hvd_d
          obtain ⟨rs', ts', trs', rfl, hts_m, htrs_m⟩ := symTy_eqUpToRegions_adt_right heq_reg
          obtain ⟨vTys', henum'_f, hlen_v, hreg_k⟩ := ers_inst_enumVariantFieldSymTys_eqUpToRegions hts_m htrs_m henum'
          obtain ⟨_, _, _, _, rty_c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hty_c,
            _, _, _, _, _, _, _, _, _, hen_c, _, _, _, _, hvm_c, hvty_c, hlen1, hlen2, hf_fn⟩ :=
            ers_inst_strip_enum_compat hwf henum'_f hcomp
          have heq := (hty_c rty hres_r).symm.trans hen_c
          rw [hmty] at heq; injection heq with hvmap _ _ _ _; subst hvmap
          rw [hvget] at hvm_c; cases hvm_c
          rw [hvty] at hvty_c; injection hvty_c with hvs _; subst hvs
          have hk_lt : k < fields.length := List.getElem?_eq_some_iff.mp hfk |>.1
          obtain ⟨τ'_k, hτ'_k⟩ := List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩
          obtain ⟨ti, hfa_k⟩ : ∃ ti, (List.map _ _)[k]? = some ti := by
            rw [List.getElem?_eq_some_iff]; exact ⟨by simp; omega, rfl⟩
          obtain ⟨hcomp_f, rty_f, _, _, hres_f, hty_f, _⟩ := hf_fn k f τ'_k ti hfk hτ'_k hfa_k
          have hreg_tot := symTy_eqUpToRegions_trans heq_i (hreg_k k e_k.2.1 τ'_k hτk hτ'_k)
          have hty_eq := (hwf.exprWf.compat_eqUpToRegions hreg_tot hcomp_i hcomp_f hres_i hres_f).1
          rw [hty_i, hty_f] at hty_eq; exact hty_eq.symm
    · intro elemTy len elemMr rfl hτs_rep rfl ty_mr hmem
      simp only [List.mem_map] at hmem
      rcases hmem with ⟨e_k, he_mem, rfl⟩
      obtain ⟨τ_i, t_i, rty_i, heq_i, hcomp_i, _, _, hres_i, hty_i, _⟩ := hall e_k he_mem
      have he_τ : e_k.2.1 = elemTy := by
        have hm : e_k.2.1 ∈ triples.map (fun e => e.2.1) := List.mem_map_of_mem he_mem
        rw [hτs, hτs_rep] at hm
        exact (List.mem_replicate.mp hm).2
      obtain ⟨elemTy', rfl, helem_reg⟩ := symTy_eqUpToRegions_array_right heq_reg
      obtain ⟨_, _, _, _, rty_c, _, _, _, _, _, mElem, _, _, _, _, _, _, _, _, hty_c,
        _, _, _, _, harr_c, _, _, _, _, _, _, _, hres_el, hty_el, _, _, _, hc_el⟩ :=
        ers_inst_strip_array_compat hwf hcomp
      have heq := (hty_c rty hres_r).symm.trans harr_c
      rw [hmty] at heq; injection heq with hm_eq _; subst hm_eq
      have hreg_tot := symTy_eqUpToRegions_trans heq_i (he_τ ▸ helem_reg)
      have hty_eq := (hwf.exprWf.compat_eqUpToRegions hreg_tot hcomp_i hc_el hres_i hres_el).1
      rw [hty_i, hty_el] at hty_eq; exact hty_eq.symm
  · iexact Hsim

theorem ers_inst_repeatEntry_operandTy_resolves
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env : SymExecEnv sc.ctx}
    {s₀ s_op s₁ : SymId} {Ω₀ : SymState} {op : MiniRust.LLBC.Operand}
    {v : SymVal} {elemTy : SymTy} {n : Nat} {vs : List SymVal}
    {upd : SymValEnv sc.ctx → SymValEnv sc.ctx}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier elemTy)}
    {mOps : List PolyValueExpr} {mElems : List ValueExpr}
    {triples : List (PendingEntry T)}
    {destTy : MiniRust.LLBC.Ty} {tyId : PolyTyId} {elemMr : _root_.MiniRust.Ty}
    (_hop : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_op Ω₀ op v elemTy Ω it_op)
    (_hcopy : (n = 1 ∧ vs = [v] ∧ upd = id ∧ s_op ≤ s₁) ∨
      (elemTy.isCopyable krate sc.opaqueAdts sc.ctx = true ∧ op.isNonMoving = true ∧
        ∃ newSyms, RefreshCopyValListRange krate sc.ctx Ω s_op s₁ (List.replicate n v) vs newSyms upd))
    (_hmOps_len : mOps.length = n)
    (_hmOps_low : ∀ mOp ∈ mOps, OperandLowers ctx.krate ctx.ptrSize pc.bundle op mOp)
    (_hmElems : ValueListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOps mElems)
    (htyl : TyLowers ctx.krate ctx.ptrSize pc.bundle destTy tyId)
    (hres : resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId = .ok (.Array elemMr (Int.ofNat n)))
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.array elemTy n))
    (_hvs : triples.map Prod.fst = vs) (hτs : triples.map (fun e => e.2.1) = List.replicate n elemTy)
    (_hlen : triples.length = n) :
    CharonSimInvPending sc ci TermPost extPin fr Ω triples env extHook ⊢@{IProp GF}
      ⌜∀ ty_mr ∈ triples.map (fun e => e.2.2.2), elemMr = ty_mr⌝ ∗
      CharonSimInvPending sc ci TermPost extPin fr Ω triples env extHook := by
  iintro Hsim
  icases (CharonSimInvPending_extract_entry_types $$ Hsim) with ⟨%hall, Hsim⟩
  isplitr
  · ipureintro
    obtain ⟨τ_dest, rty, heq_reg, hcomp, _, _, hres_r, hmty, _⟩ := ers_inst_destTy_compat hwf htyl hres hdest
    obtain ⟨elemTy', rfl, helem_reg⟩ := symTy_eqUpToRegions_array_right heq_reg
    obtain ⟨_, _, _, _, rty_c, _, _, _, _, _, mElem, _, _, _, _, _, _, _, _, hty_c,
      _, _, _, _, harr_c, _, _, _, _, _, _, _, hres_el, hty_el, _, _, _, hc_el⟩ :=
      ers_inst_strip_array_compat hwf hcomp
    have heq := (hty_c rty hres_r).symm.trans harr_c
    rw [hmty] at heq; injection heq with hm_eq _; subst hm_eq
    intro ty_mr hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨e_k, he_mem, rfl⟩
    obtain ⟨τ_i, t_i, rty_i, heq_i, hcomp_i, _, _, hres_i, hty_i, _⟩ := hall e_k he_mem
    have he_τ : e_k.2.1 = elemTy := by
      have hm : e_k.2.1 ∈ triples.map (fun e => e.2.1) := List.mem_map_of_mem he_mem
      rw [hτs] at hm; exact (List.mem_replicate.mp hm).2
    have hreg_tot := symTy_eqUpToRegions_trans heq_i (he_τ ▸ helem_reg)
    have hty_eq := (hwf.exprWf.compat_eqUpToRegions hreg_tot hcomp_i hc_el hres_i hres_el).1
    rw [hty_i, hty_el] at hty_eq; exact hty_eq.symm
  · iexact Hsim

end EntryTypeResolution


end Aeneas.IrisWP
