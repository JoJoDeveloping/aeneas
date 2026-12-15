/-
  Concrete `slotRes` Core (`CharonSlotResWit`), Wire/Borrow-Mut Pointee Predicates, &
  `SymBLeafCoherent` (`Aeneas.IrisWP.OwnStateSlotResCore`).

  Imports ONLY `OwnStateDagCombinators` (zero edits to `OwnStateAbsBase`, `OwnStateSpecs`,
  or any `OwnStateDag*` module); imported by `OwnStateSlotRes` (`≤ 2,100` LoC each).
-/
import Proofs.Aeneas.IrisWP.OwnStateDagCombinators

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Region-Erasure Helpers & Canonical Wire / Pointee Predicates -/

section SlotResCoreDefs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

theorem oss_map_attach_eq {α β : Type _} (xs : List α) (f : α → β) :
    (xs.attach.map fun ⟨x, _⟩ => f x) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, ih]

theorem oss_map_attach_snd_eq {α β γ : Type _} (xs : List (α × β)) (f : β → γ) :
    (xs.attach.map fun ⟨⟨a, b⟩, _⟩ => (a, f b)) = xs.map fun (a, b) => (a, f b) := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, ih]

mutual
  private theorem oss_eraseSlotRegions_idem (tr : SymTraitRef) :
      tr.eraseSlotRegions.eraseSlotRegions = tr.eraseSlotRegions := by
    cases tr with
    | clause _ | selfId => simp [SymTraitRef.eraseSlotRegions]
    | parentClause b _ | itemClause b _ _ => simp [SymTraitRef.eraseSlotRegions, oss_eraseSlotRegions_idem b]
    | traitImpl id rs ts cs trs =>
      simp only [SymTraitRef.eraseSlotRegions, oss_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTraitRef.traitImpl id (rs.map fun _ => .erased) x cs)
        (List.map_congr_left fun t ht => have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt id rs ts cs trs t ht; oss_eraseSlotTy_idem t))
        (List.map_congr_left fun r hr => have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt id rs ts cs trs r hr; oss_eraseSlotRegions_idem r)
    | builtinOrAuto tid assocTys =>
      simp only [SymTraitRef.eraseSlotRegions, oss_map_attach_snd_eq, List.map_map, Function.comp_def]; congr 1
      refine List.map_congr_left fun ⟨a, t⟩ ht => ?_
      have h1 := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
      have : sizeOf t < 1 + tid + sizeOf assocTys := by simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h1; exact h1
      exact Prod.ext rfl (oss_eraseSlotTy_idem t)
  termination_by sizeOf tr

  theorem oss_eraseSlotTy_idem (t : SymTy) : t.eraseSlotTy.eraseSlotTy = t.eraseSlotTy := by
    cases t with
    | scalar _ | fnDef _ _ | typeVar _ | never => simp [SymTy.eraseSlotTy]
    | tuple elems =>
      simp only [SymTy.eraseSlotTy, oss_map_attach_eq, List.map_map, Function.comp_def]; congr 1
      exact List.map_congr_left fun e he => have := SymTy.mem_tuple_sizeOf_lt he; oss_eraseSlotTy_idem e
    | array e _ | slice e | box e | ref _ e _ | rawPtr e _ | pattern e _ =>
      simp [SymTy.eraseSlotTy, oss_eraseSlotTy_idem e]
    | fnPtr inputs output =>
      simp only [SymTy.eraseSlotTy, oss_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun e he =>
        have := @SymTy.mem_fnPtr_inputs_sizeOf_lt inputs output e he; oss_eraseSlotTy_idem e)) (oss_eraseSlotTy_idem output)
    | adt id rs ts cs trs =>
      simp only [SymTy.eraseSlotTy, oss_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTy.adt id (rs.map fun _ => .erased) x cs)
        (List.map_congr_left fun e he => have := @SymTy.mem_adt_types_sizeOf_lt id rs ts cs trs e he; oss_eraseSlotTy_idem e))
        (List.map_congr_left fun r hr => have := @SymTy.mem_adt_traitRefs_sizeOf_lt id rs ts cs trs r hr; oss_eraseSlotRegions_idem r)
    | traitType tr _ => simp [SymTy.eraseSlotTy, oss_eraseSlotRegions_idem tr]
  termination_by sizeOf t
end

private theorem oss_attach_any_eq {α : Type _} (xs : List α) (f : α → Bool) :
    (xs.attach.any fun ⟨x, _⟩ => f x) = xs.any f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.any_cons, List.any_cons, List.any_map]
    exact congrArg (f x || ·) ih

private theorem oss_tuple_nil_eq :
    SymTy.eqUpToRegions (.tuple []) (.tuple []) = true := by
  have h : SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inr ⟨[], []⟩)))) = true := by
    conv => lhs; unfold SymTraitRef.eqUpToRegions._mutual
  rw [SymTy.eqUpToRegions.eq_def]; with_unfolding_all exact h

private theorem oss_tuple_cons_eq (t₁ t₂ : SymTy) (ts₁ ts₂ : List SymTy) :
    SymTy.eqUpToRegions (.tuple (t₁ :: ts₁)) (.tuple (t₂ :: ts₂)) =
      (t₁.eqUpToRegions t₂ && SymTy.eqUpToRegions (.tuple ts₁) (.tuple ts₂)) := by
  have h : SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inr ⟨t₁ :: ts₁, t₂ :: ts₂⟩)))) =
      (t₁.eqUpToRegions t₂ && SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inr ⟨ts₁, ts₂⟩))))) := by
    conv => lhs; unfold SymTraitRef.eqUpToRegions._mutual
    with_unfolding_all rfl
  rw [SymTy.eqUpToRegions.eq_def (.tuple (t₁ :: ts₁)), SymTy.eqUpToRegions.eq_def (.tuple ts₁)]
  with_unfolding_all exact h

private theorem oss_tr_cons_eq (r₁ r₂ : SymTraitRef) (rs₁ rs₂ : List SymTraitRef) :
    SymTraitRef.eqUpToRegions (.traitImpl 0 [] [] [] (r₁ :: rs₁)) (.traitImpl 0 [] [] [] (r₂ :: rs₂)) =
      (r₁.eqUpToRegions r₂ && SymTraitRef.eqUpToRegions (.traitImpl 0 [] [] [] rs₁) (.traitImpl 0 [] [] [] rs₂)) := by
  have h : SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inl ⟨r₁ :: rs₁, r₂ :: rs₂⟩)))) =
      (r₁.eqUpToRegions r₂ && SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inl ⟨rs₁, rs₂⟩))))) := by
    conv => lhs; unfold SymTraitRef.eqUpToRegions._mutual
    with_unfolding_all rfl
  have h0 := oss_tuple_nil_eq; rw [SymTy.eqUpToRegions.eq_def] at h0
  rw [SymTraitRef.eqUpToRegions.eq_def (.traitImpl 0 [] [] [] (r₁ :: rs₁)),
      SymTraitRef.eqUpToRegions.eq_def (.traitImpl 0 [] [] [] rs₁)]
  simp only [beq_self_eq_true, Bool.true_and, h0]; with_unfolding_all exact h

private theorem oss_assoc_cons_eq (a₁ a₂ : AssocTypeId) (t₁ t₂ : SymTy) (ps₁ ps₂ : List (AssocTypeId × SymTy)) :
    SymTraitRef.eqUpToRegions (.builtinOrAuto 0 ((a₁, t₁) :: ps₁)) (.builtinOrAuto 0 ((a₂, t₂) :: ps₂)) =
      ((a₁ == a₂) && t₁.eqUpToRegions t₂ && SymTraitRef.eqUpToRegions (.builtinOrAuto 0 ps₁) (.builtinOrAuto 0 ps₂)) := by
  have h : SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inl ⟨(a₁, t₁) :: ps₁, (a₂, t₂) :: ps₂⟩)) =
      ((a₁ == a₂) && t₁.eqUpToRegions t₂ && SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inl ⟨ps₁, ps₂⟩))) := by
    conv => lhs; unfold SymTraitRef.eqUpToRegions._mutual
    with_unfolding_all rfl
  rw [SymTraitRef.eqUpToRegions.eq_def (.builtinOrAuto 0 ((a₁, t₁) :: ps₁)),
      SymTraitRef.eqUpToRegions.eq_def (.builtinOrAuto 0 ps₁)]
  simp only [beq_self_eq_true, Bool.true_and] at h ⊢
  with_unfolding_all exact h

private theorem oss_adt_eqUpToRegions {i₁ i₂ : TypeDeclId} {r₁ r₂ : List RegionVar}
    {ts₁ ts₂ : List SymTy} {c₁ c₂ : List Int} {trs₁ trs₂ : List SymTraitRef}
    (h : SymTy.eqUpToRegions (.adt i₁ r₁ ts₁ c₁ trs₁) (.adt i₂ r₂ ts₂ c₂ trs₂) = true) :
    SymTy.eqUpToRegions (.tuple ts₁) (.tuple ts₂) = true ∧
      SymTraitRef.eqUpToRegions (.traitImpl 0 [] [] [] trs₁) (.traitImpl 0 [] [] [] trs₂) = true := by
  have h0 := oss_tuple_nil_eq; rw [SymTy.eqUpToRegions.eq_def] at h0
  have h1 : SymTy.eqUpToRegions (.adt i₁ r₁ ts₁ c₁ trs₁) (.adt i₂ r₂ ts₂ c₂ trs₂) =
      ((i₁ == i₂) && (c₁ == c₂) && SymTy.eqUpToRegions (.tuple ts₁) (.tuple ts₂) &&
        SymTraitRef.eqUpToRegions (.traitImpl 0 [] [] [] trs₁) (.traitImpl 0 [] [] [] trs₂)) := by
    rw [SymTy.eqUpToRegions.eq_def (.adt i₁ r₁ ts₁ c₁ trs₁),
        SymTy.eqUpToRegions.eq_def (.tuple ts₁),
        SymTraitRef.eqUpToRegions.eq_def (.traitImpl 0 [] [] [] trs₁)]
    simp only [beq_self_eq_true, Bool.true_and, h0]
  rw [h1] at h; simp only [Bool.and_eq_true] at h; exact ⟨h.1.2, h.2⟩

private theorem oss_traitImpl_eqUpToRegions {i₁ i₂ : TraitImplId} {r₁ r₂ : List RegionVar}
    {ts₁ ts₂ : List SymTy} {c₁ c₂ : List Int} {trs₁ trs₂ : List SymTraitRef}
    (h : SymTraitRef.eqUpToRegions (.traitImpl i₁ r₁ ts₁ c₁ trs₁) (.traitImpl i₂ r₂ ts₂ c₂ trs₂) = true) :
    SymTy.eqUpToRegions (.tuple ts₁) (.tuple ts₂) = true ∧
      SymTraitRef.eqUpToRegions (.traitImpl 0 [] [] [] trs₁) (.traitImpl 0 [] [] [] trs₂) = true := by
  have h0 := oss_tuple_nil_eq; rw [SymTy.eqUpToRegions.eq_def] at h0
  have h1 : SymTraitRef.eqUpToRegions (.traitImpl i₁ r₁ ts₁ c₁ trs₁) (.traitImpl i₂ r₂ ts₂ c₂ trs₂) =
      ((i₁ == i₂) && (c₁ == c₂) && SymTy.eqUpToRegions (.tuple ts₁) (.tuple ts₂) &&
        SymTraitRef.eqUpToRegions (.traitImpl 0 [] [] [] trs₁) (.traitImpl 0 [] [] [] trs₂)) := by
    rw [SymTraitRef.eqUpToRegions.eq_def (.traitImpl i₁ r₁ ts₁ c₁ trs₁),
        SymTy.eqUpToRegions.eq_def (.tuple ts₁),
        SymTraitRef.eqUpToRegions.eq_def (.traitImpl 0 [] [] [] trs₁)]
    simp only [beq_self_eq_true, Bool.true_and, h0]
  rw [h1] at h; simp only [Bool.and_eq_true] at h; exact ⟨h.1.2, h.2⟩

private theorem oss_builtinOrAuto_eqUpToRegions {t₁ t₂ : TraitDeclId}
    {as₁ as₂ : List (AssocTypeId × SymTy)}
    (h : SymTraitRef.eqUpToRegions (.builtinOrAuto t₁ as₁) (.builtinOrAuto t₂ as₂) = true) :
    SymTraitRef.eqUpToRegions (.builtinOrAuto 0 as₁) (.builtinOrAuto 0 as₂) = true := by
  have h1 : SymTraitRef.eqUpToRegions (.builtinOrAuto t₁ as₁) (.builtinOrAuto t₂ as₂) =
      ((t₁ == t₂) && SymTraitRef.eqUpToRegions (.builtinOrAuto 0 as₁) (.builtinOrAuto 0 as₂)) := by
    rw [SymTraitRef.eqUpToRegions.eq_def (.builtinOrAuto t₁ as₁),
        SymTraitRef.eqUpToRegions.eq_def (.builtinOrAuto 0 as₁)]
    simp only [beq_self_eq_true, Bool.true_and]
  rw [h1] at h; simp only [Bool.and_eq_true] at h; exact h.2

mutual
  private theorem oss_tr_hasBorrows_eq :
      ∀ (tr₁ tr₂ : SymTraitRef),
        tr₁.eqUpToRegions tr₂ = true → tr₁.eraseSlotRegions = tr₂.eraseSlotRegions →
        tr₁.hasBorrows = tr₂.hasBorrows
    | .clause _, tr₂, heq, _ | .selfId, tr₂, heq, _ => by
      cases tr₂ <;> first | (rw [SymTraitRef.eqUpToRegions.eq_def] at heq; cases heq) | simp [SymTraitRef.hasBorrows]
    | .parentClause b₁ _, tr₂, heq, her => by
      cases tr₂ with
      | parentClause b₂ _ =>
        rw [SymTraitRef.eqUpToRegions.eq_def, Bool.and_eq_true] at heq
        simp only [SymTraitRef.eraseSlotRegions, SymTraitRef.parentClause.injEq] at her
        simp only [SymTraitRef.hasBorrows]; exact oss_tr_hasBorrows_eq b₁ b₂ heq.1 her.1
      | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at heq; cases heq
    | .itemClause b₁ _ _, tr₂, heq, her => by
      cases tr₂ with
      | itemClause b₂ _ _ =>
        rw [SymTraitRef.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true] at heq
        simp only [SymTraitRef.eraseSlotRegions, SymTraitRef.itemClause.injEq] at her
        simp only [SymTraitRef.hasBorrows]; exact oss_tr_hasBorrows_eq b₁ b₂ heq.1.1 her.1
      | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at heq; cases heq
    | .traitImpl _ rs₁ ts₁ _ trs₁, tr₂, heq, her => by
      cases tr₂ with
      | traitImpl _ rs₂ ts₂ _ trs₂ =>
        obtain ⟨hts_eq, htrs_eq⟩ := oss_traitImpl_eqUpToRegions heq
        simp only [SymTraitRef.eraseSlotRegions, oss_map_attach_eq, SymTraitRef.traitImpl.injEq] at her
        have hrs : rs₁.isEmpty = rs₂.isEmpty := by simpa using congrArg List.isEmpty her.2.1
        simp only [SymTraitRef.hasBorrows, oss_attach_any_eq, hrs,
          oss_tyList_hasBorrows_eq ts₁ ts₂ hts_eq her.2.2.1,
          oss_trList_hasBorrows_eq trs₁ trs₂ htrs_eq her.2.2.2.2]
      | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at heq; cases heq
    | .builtinOrAuto _ as₁, tr₂, heq, her => by
      cases tr₂ with
      | builtinOrAuto _ as₂ =>
        have has_eq := oss_builtinOrAuto_eqUpToRegions heq
        simp only [SymTraitRef.eraseSlotRegions, oss_map_attach_snd_eq, SymTraitRef.builtinOrAuto.injEq] at her
        have h1 : (as₁.attach.any fun ⟨⟨_, t⟩, _⟩ => t.hasBorrows) = as₁.any (fun p => p.2.hasBorrows) :=
          oss_attach_any_eq as₁ (fun p => p.2.hasBorrows)
        have h2 : (as₂.attach.any fun ⟨⟨_, t⟩, _⟩ => t.hasBorrows) = as₂.any (fun p => p.2.hasBorrows) :=
          oss_attach_any_eq as₂ (fun p => p.2.hasBorrows)
        simp only [SymTraitRef.hasBorrows, h1, h2]
        exact oss_assocList_hasBorrows_eq as₁ as₂ has_eq her.2
      | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at heq; cases heq
  termination_by tr₁ => (sizeOf tr₁, 0)

  theorem oss_ty_hasBorrows_eq :
      ∀ (t₁ t₂ : SymTy),
        t₁.eqUpToRegions t₂ = true → t₁.eraseSlotTy = t₂.eraseSlotTy →
        t₁.hasBorrows = t₂.hasBorrows
    | .scalar _, t₂, heq, _ | .rawPtr _ _, t₂, heq, _ | .fnDef _ _, t₂, heq, _
    | .fnPtr _ _, t₂, heq, _ | .typeVar _, t₂, heq, _ | .never, t₂, heq, _
    | .ref _ _ _, t₂, heq, _ => by
      cases t₂ <;> first | (rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq) | simp [SymTy.hasBorrows]
    | .array e₁ _, t₂, heq, her => by
      cases t₂ with
      | array e₂ _ =>
        rw [SymTy.eqUpToRegions.eq_def, Bool.and_eq_true] at heq
        simp only [SymTy.eraseSlotTy, SymTy.array.injEq] at her
        simp only [SymTy.hasBorrows]; exact oss_ty_hasBorrows_eq e₁ e₂ heq.1 her.1
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | .slice e₁, t₂, heq, her => by
      cases t₂ with
      | slice e₂ =>
        rw [SymTy.eqUpToRegions.eq_def] at heq
        simp only [SymTy.eraseSlotTy, SymTy.slice.injEq] at her
        simp only [SymTy.hasBorrows]; exact oss_ty_hasBorrows_eq e₁ e₂ heq her
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | .box e₁, t₂, heq, her => by
      cases t₂ with
      | box e₂ =>
        rw [SymTy.eqUpToRegions.eq_def] at heq
        simp only [SymTy.eraseSlotTy, SymTy.box.injEq] at her
        simp only [SymTy.hasBorrows]; exact oss_ty_hasBorrows_eq e₁ e₂ heq her
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | .pattern e₁ _, t₂, heq, her => by
      cases t₂ with
      | pattern e₂ _ =>
        rw [SymTy.eqUpToRegions.eq_def, Bool.and_eq_true] at heq
        simp only [SymTy.eraseSlotTy, SymTy.pattern.injEq] at her
        simp only [SymTy.hasBorrows]; exact oss_ty_hasBorrows_eq e₁ e₂ heq.1 her.1
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | .tuple es₁, t₂, heq, her => by
      cases t₂ with
      | tuple es₂ =>
        simp only [SymTy.eraseSlotTy, oss_map_attach_eq, SymTy.tuple.injEq] at her
        simp only [SymTy.hasBorrows, oss_attach_any_eq]
        exact oss_tyList_hasBorrows_eq es₁ es₂ heq her
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | .adt _ rs₁ ts₁ _ trs₁, t₂, heq, her => by
      cases t₂ with
      | adt _ rs₂ ts₂ _ trs₂ =>
        obtain ⟨hts_eq, htrs_eq⟩ := oss_adt_eqUpToRegions heq
        simp only [SymTy.eraseSlotTy, oss_map_attach_eq, SymTy.adt.injEq] at her
        have hrs : rs₁.isEmpty = rs₂.isEmpty := by simpa using congrArg List.isEmpty her.2.1
        simp only [SymTy.hasBorrows, oss_attach_any_eq, hrs,
          oss_tyList_hasBorrows_eq ts₁ ts₂ hts_eq her.2.2.1,
          oss_trList_hasBorrows_eq trs₁ trs₂ htrs_eq her.2.2.2.2]
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | .traitType tr₁ _, t₂, heq, her => by
      cases t₂ with
      | traitType tr₂ _ =>
        rw [SymTy.eqUpToRegions.eq_def, Bool.and_eq_true] at heq
        simp only [SymTy.eraseSlotTy, SymTy.traitType.injEq] at her
        simp only [SymTy.hasBorrows]; exact oss_tr_hasBorrows_eq tr₁ tr₂ heq.1 her.1
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  termination_by t₁ => (sizeOf t₁, 0)

  private theorem oss_tyList_hasBorrows_eq :
      ∀ (ts₁ ts₂ : List SymTy),
        SymTy.eqUpToRegions (.tuple ts₁) (.tuple ts₂) = true →
        ts₁.map SymTy.eraseSlotTy = ts₂.map SymTy.eraseSlotTy →
        ts₁.any SymTy.hasBorrows = ts₂.any SymTy.hasBorrows
    | [], [], _, _ => rfl
    | _ :: _, [], _, her | [], _ :: _, _, her => by simp at her
    | t₁ :: ts₁, t₂ :: ts₂, heq, her => by
      rw [oss_tuple_cons_eq, Bool.and_eq_true] at heq
      simp only [List.map_cons, List.cons.injEq] at her
      simp only [List.any_cons, oss_ty_hasBorrows_eq t₁ t₂ heq.1 her.1,
        oss_tyList_hasBorrows_eq ts₁ ts₂ heq.2 her.2]
  termination_by ts₁ => (sizeOf ts₁, 1)

  private theorem oss_trList_hasBorrows_eq :
      ∀ (rs₁ rs₂ : List SymTraitRef),
        SymTraitRef.eqUpToRegions (.traitImpl 0 [] [] [] rs₁) (.traitImpl 0 [] [] [] rs₂) = true →
        rs₁.map SymTraitRef.eraseSlotRegions = rs₂.map SymTraitRef.eraseSlotRegions →
        rs₁.any SymTraitRef.hasBorrows = rs₂.any SymTraitRef.hasBorrows
    | [], [], _, _ => rfl
    | _ :: _, [], _, her | [], _ :: _, _, her => by simp at her
    | r₁ :: rs₁, r₂ :: rs₂, heq, her => by
      rw [oss_tr_cons_eq, Bool.and_eq_true] at heq
      simp only [List.map_cons, List.cons.injEq] at her
      simp only [List.any_cons, oss_tr_hasBorrows_eq r₁ r₂ heq.1 her.1,
        oss_trList_hasBorrows_eq rs₁ rs₂ heq.2 her.2]
  termination_by rs₁ => (sizeOf rs₁, 1)

  private theorem oss_assocList_hasBorrows_eq :
      ∀ (as₁ as₂ : List (AssocTypeId × SymTy)),
        SymTraitRef.eqUpToRegions (.builtinOrAuto 0 as₁) (.builtinOrAuto 0 as₂) = true →
        as₁.map (fun (a, b) => (a, b.eraseSlotTy)) = as₂.map (fun (a, b) => (a, b.eraseSlotTy)) →
        as₁.any (fun p => p.2.hasBorrows) = as₂.any (fun p => p.2.hasBorrows)
    | [], [], _, _ => rfl
    | _ :: _, [], _, her | [], _ :: _, _, her => by simp at her
    | (a₁, t₁) :: as₁, (a₂, t₂) :: as₂, heq, her => by
      rw [oss_assoc_cons_eq] at heq; simp only [Bool.and_eq_true] at heq
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at her
      have : sizeOf t₁ < sizeOf ((a₁, t₁) :: as₁) := by simp_wf; omega
      simp only [List.any_cons, oss_ty_hasBorrows_eq t₁ t₂ heq.1.2 her.1.2,
        oss_assocList_hasBorrows_eq as₁ as₂ heq.2 her.2]
  termination_by as₁ => (sizeOf as₁, 1)
end

def ossIsSliceOrArray (τ : SymTy) : Bool :=
  match ovsStripPatternsCore τ with
  | .slice _ => true
  | .array elem _ => !elem.hasBorrows
  | _ => false

theorem ossIsSliceOrArray_of_eqUpToRegions_eraseSlotTy :
    ∀ (τ₁ τ₂ : SymTy),
      τ₁.eqUpToRegions τ₂ = true → τ₁.eraseSlotTy = τ₂.eraseSlotTy →
      ossIsSliceOrArray τ₁ = ossIsSliceOrArray τ₂
  | .pattern b₁ _, τ₂, heq, her => by
    cases τ₂ with
    | pattern b₂ _ =>
      rw [SymTy.eqUpToRegions.eq_def, Bool.and_eq_true] at heq
      simp only [SymTy.eraseSlotTy, SymTy.pattern.injEq] at her
      exact ossIsSliceOrArray_of_eqUpToRegions_eraseSlotTy b₁ b₂ heq.1 her.1
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | .slice _, τ₂, heq, _ => by
    cases τ₂ with
    | slice _ => rfl
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | .array e₁ _, τ₂, heq, her => by
    cases τ₂ with
    | array e₂ _ =>
      rw [SymTy.eqUpToRegions.eq_def, Bool.and_eq_true] at heq
      simp only [SymTy.eraseSlotTy, SymTy.array.injEq] at her
      simp [ossIsSliceOrArray, ovsStripPatternsCore, oss_ty_hasBorrows_eq e₁ e₂ heq.1 her.1]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | .scalar _, τ₂, heq, _ | .box _, τ₂, heq, _ | .tuple _, τ₂, heq, _
  | .adt _ _ _ _ _, τ₂, heq, _ | .ref _ _ _, τ₂, heq, _ | .rawPtr _ _, τ₂, heq, _
  | .fnDef _ _, τ₂, heq, _ | .fnPtr _ _, τ₂, heq, _ | .typeVar _, τ₂, heq, _
  | .traitType _ _, τ₂, heq, _ | .never, τ₂, heq, _ => by
    cases τ₂ <;> first | (rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq) | rfl

/-- Single wire-leaf ownership for `.loanInner o r` and `.proj σ r`, optionally pinning the
    inner leaf `MrPlace` to `p_pin?` and threading the physical outer loan `ℓ_outer` into
    `ownNestedMutTargetValCore`. Matches `OwnPipeLeafSlot` (`OwnStateSpecs.lean:L1796`). -/
noncomputable def OwnWireLeafRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (p_pin? : Option MrPlace) (ticket : MrPlace → IProp GF)
    (innerU τ_slot : SymTy) (a_slot : ctx.carrier τ_slot) (ℓ_outer : LLBC.Loan := 0) : IProp GF :=
  if !innerU.hasBorrows then
    match hres_U : env.resolve? innerU with
    | some H_U =>
      if he : τ_slot.eraseSlotTy = innerU.eraseSlotTy then
        let a_u : ctx.carrier innerU := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
        iprop(∃ (p_inner : MrPlace) (v_inner : LLBCVal) (a_hi : H_U.HiTy),
          ⌜p_inner.aligned = true ∧ (∀ p₀, p_pin? = some p₀ → p_inner = p₀) ∧
            bridge.rel innerU H_U hres_U a_u a_hi⌝ ∗
          H_U.ownHiPlace γt p_inner a_hi v_inner ∗ PlaceInboundsFor H_U p_inner ∗ ticket p_inner)
      else iprop(⌜False⌝)
    | none => iprop(⌜False⌝)
  else
    if he : τ_slot.eraseSlotTy = innerU.eraseSlotTy then
      let a_u : ctx.carrier innerU := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
      iprop(∃ (p_inner : MrPlace) (H_pt : HiTyRel T GF Eff pc) (mv_pt : MrValue) (ty_pt : _root_.MiniRust.Ty),
        ⌜p_inner.aligned = true ∧ (∀ p₀, p_pin? = some p₀ → p_inner = p₀) ∧
          H_pt.semInterp.resolvedTy.ty = ty_pt⌝ ∗
        liveOwnedPointeePts pc p_inner mv_pt ty_pt ∗ PlaceInboundsFor H_pt p_inner ∗
        ticket p_inner ∗
        ownNestedMutTargetValCore env ctx bridge opaqueSpec shrPool subTicket γt ℓ_outer 32 innerU a_u mv_pt ty_pt (fun _ => 0))
    else iprop(⌜False⌝)

theorem OwnWireLeafRes_eraseSlotTy_congr {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (p_pin? : Option MrPlace) (ticket : MrPlace → IProp GF)
    (innerU : SymTy) {τ₁ τ₂ : SymTy} (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (a₁ : ctx.carrier τ₁) (ℓ_outer : LLBC.Loan := 0) :
    OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket p_pin? ticket innerU τ₁ a₁ ℓ_outer ⊢@{IProp GF}
      OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket p_pin? ticket innerU τ₂
        (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) ℓ_outer := by
  unfold OwnWireLeafRes
  by_cases hnb : innerU.hasBorrows = false
  · simp only [hnb, Bool.not_false, ↓reduceIte]
    split
    · by_cases he1 : τ₁.eraseSlotTy = innerU.eraseSlotTy
      · have he2 : τ₂.eraseSlotTy = innerU.eraseSlotTy := her.symm.trans he1
        simp only [he1, he2, ↓reduceDIte]
        have hcast : cast (ctx.carrier_eq_of_eraseSlotTy_eq he2) (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) =
            cast (ctx.carrier_eq_of_eraseSlotTy_eq he1) a₁ := by
          apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
        rw [hcast]
      · have hne2 : τ₂.eraseSlotTy ≠ innerU.eraseSlotTy := fun h => he1 (her.trans h)
        simp only [he1, hne2, ↓reduceDIte]; exact .rfl
    · exact .rfl
  · have hbt : innerU.hasBorrows = true := by cases h : innerU.hasBorrows <;> simp_all
    simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases he1 : τ₁.eraseSlotTy = innerU.eraseSlotTy
    · have he2 : τ₂.eraseSlotTy = innerU.eraseSlotTy := her.symm.trans he1
      simp only [he1, he2, ↓reduceDIte]
      have hcast : cast (ctx.carrier_eq_of_eraseSlotTy_eq he2) (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) =
          cast (ctx.carrier_eq_of_eraseSlotTy_eq he1) a₁ := by
        apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
      rw [hcast]
    · have hne2 : τ₂.eraseSlotTy ≠ innerU.eraseSlotTy := fun h => he1 (her.trans h)
      simp only [he1, hne2, ↓reduceDIte]; exact .rfl

theorem OwnWireLeafRes_to_OwnPipeLeafSlot {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (p_pin? : Option MrPlace) (ticket : MrPlace → IProp GF)
    (innerU τ_slot : SymTy) (a_slot : ctx.carrier τ_slot) (ℓ_outer : LLBC.Loan := 0) :
    OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket p_pin? ticket innerU τ_slot a_slot ℓ_outer ⊢@{IProp GF}
      OwnPipeLeafSlot env ctx bridge γt ticket innerU τ_slot a_slot opaqueSpec shrPool subTicket ℓ_outer := by
  unfold OwnWireLeafRes OwnPipeLeafSlot
  by_cases hnb : innerU.hasBorrows = false
  · simp only [hnb, Bool.not_false, ↓reduceIte]
    split
    · rename_i H_U hres
      by_cases he : τ_slot.eraseSlotTy = innerU.eraseSlotTy
      · simp only [he, ↓reduceDIte]; split <;> rename_i hres'
        · rw [hres] at hres'; cases hres'
          iintro ⟨%p_in, %v_in, %a_hi, %⟨hal, _, hrel⟩, Hown, #Hinb, Htk⟩
          iexists p_in, v_in, a_hi; isplitr; · ipureintro; exact ⟨hal, hrel⟩
          iframe Hown Hinb Htk
        · rw [hres] at hres'; cases hres'
      · simp only [he, ↓reduceDIte]; split <;> exact .rfl
    · rename_i hres; split <;> rename_i hres'
      · rw [hres] at hres'; cases hres'
      · exact .rfl
  · have hbt : innerU.hasBorrows = true := by cases h : innerU.hasBorrows <;> simp_all
    simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases he : τ_slot.eraseSlotTy = innerU.eraseSlotTy
    · simp only [he, ↓reduceDIte]
      iintro ⟨%p_in, %H_pt, %mv_pt, %ty_pt, %⟨hal, _, hty⟩, Hpts, #Hinb, Htk, Hnest⟩
      iexists p_in, H_pt, mv_pt, ty_pt; isplitr; · ipureintro; exact ⟨hal, hty⟩
      iframe Hpts Hinb Htk Hnest
    · simp only [he, ↓reduceDIte]; exact .rfl

theorem OwnPipeLeafSlot_to_OwnWireLeafRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (p_pin? : Option MrPlace) (ticket ticket' : MrPlace → IProp GF)
    (innerU τ_slot : SymTy) (a_slot : ctx.carrier τ_slot)
    (htk : ∀ p, ticket p ⊢@{IProp GF} ⌜∀ p₀, p_pin? = some p₀ → p = p₀⌝ ∗ ticket' p)
    (ℓ_outer : LLBC.Loan := 0) :
    OwnPipeLeafSlot env ctx bridge γt ticket innerU τ_slot a_slot opaqueSpec shrPool subTicket ℓ_outer ⊢@{IProp GF}
      OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket p_pin? ticket' innerU τ_slot a_slot ℓ_outer := by
  unfold OwnPipeLeafSlot OwnWireLeafRes
  by_cases hnb : innerU.hasBorrows = false
  · simp only [hnb, Bool.not_false, ↓reduceIte]
    split
    · rename_i H_U hres
      by_cases he : τ_slot.eraseSlotTy = innerU.eraseSlotTy
      · simp only [he, ↓reduceDIte]; split <;> rename_i hres'
        · rw [hres] at hres'; cases hres'
          iintro ⟨%p_in, %v_in, %a_hi, %⟨hal, hrel⟩, Hown, #Hinb, Htk⟩
          icases htk p_in $$ Htk with ⟨%hpin, Htk'⟩
          iexists p_in, v_in, a_hi; isplitr; · ipureintro; exact ⟨hal, hpin, hrel⟩
          iframe Hown Hinb Htk'
        · rw [hres] at hres'; cases hres'
      · simp only [he, ↓reduceDIte]; split <;> exact .rfl
    · rename_i hres; split <;> rename_i hres'
      · rw [hres] at hres'; cases hres'
      · exact .rfl
  · have hbt : innerU.hasBorrows = true := by cases h : innerU.hasBorrows <;> simp_all
    simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases he : τ_slot.eraseSlotTy = innerU.eraseSlotTy
    · simp only [he, ↓reduceDIte]
      iintro ⟨%p_in, %H_pt, %mv_pt, %ty_pt, %⟨hal, hty⟩, Hpts, #Hinb, Htk, Hnest⟩
      icases htk p_in $$ Htk with ⟨%hpin, Htk'⟩
      iexists p_in, H_pt, mv_pt, ty_pt; isplitr; · ipureintro; exact ⟨hal, hpin, hty⟩
      iframe Hpts Hinb Htk' Hnest
    · simp only [he, ↓reduceDIte]; exact .rfl

/-- Combine an `OwnWireLeafRes` (for borrow-free `innerU` pinned at `p₀`) with persistent
    `(L ℓ ↦addr p₀)` to obtain `LoanMutSlotPayload (.loan ℓ) innerU a_u`. -/
theorem OwnWireLeafRes_to_LoanMutSlotPayload_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF) (ticket : MrPlace → IProp GF)
    (ℓ : LLBC.Loan) (p₀ : MrPlace) (innerU τ_slot : SymTy) (a_slot : ctx.carrier τ_slot)
    {H_U : HiTyRel T GF Eff pc} (hnb : innerU.hasBorrows = false) (hres : env.resolve? innerU = some H_U)
    (he : τ_slot.eraseSlotTy = innerU.eraseSlotTy)
    (hU : match ovsStripPatternsCore innerU with | .slice _ => U (L ℓ) = none | _ => True)
    (ℓ_outer : LLBC.Loan := 0) :
    ((L ℓ) ↦addr p₀) -∗
    OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket (some p₀) ticket innerU τ_slot a_slot ℓ_outer -∗
      LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) innerU
        (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot) := by
  unfold OwnWireLeafRes; simp only [hnb, Bool.not_false, ↓reduceIte]
  split <;> rename_i h'
  · rw [hres] at h'; cases h'; simp only [he, ↓reduceDIte]
    iintro #Haddr ⟨%p_in, %v_in, %a_hi, %⟨_, hpin, hrel⟩, Hown, _, _⟩
    have hpeq : p_in = p₀ := hpin p₀ rfl; subst hpeq
    iapply (LoanMutSlotPayload_of_hiLoanMutTok env ctx bridge L γt slotRes U ℓ innerU
      (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot) hres a_hi hrel hU)
    iapply (hiLoanMutTok_of_ownHiPlace H_U γt (L ℓ) p_in a_hi v_in) $$ Haddr Hown
  · rw [hres] at h'; cases h'

/-- Static type-level count of inner mutable-borrow leaf slots at region `r` inside `orig : SymTy`
    (per-element count for `.slice`), resolving transparent struct and single-variant enum ADTs. -/
def wireLeafCount (krate : Crate) (r : RegionVar) : (fuel : Nat := 32) → SymTy → Nat
  | 0, _ => 0
  | fuel' + 1, .pattern base _ | fuel' + 1, .box base => wireLeafCount krate r (fuel' + 1) base
  | fuel' + 1, .ref ρ inner .Mut => if ρ == r then 1 else wireLeafCount krate r (fuel' + 1) inner
  | fuel' + 1, .tuple elems =>
    (elems.attach.map fun ⟨e, he⟩ => have : sizeOf e < sizeOf elems := list_mem_sizeOf_lt he; wireLeafCount krate r (fuel' + 1) e).sum
  | fuel' + 1, .array elem len => len * wireLeafCount krate r (fuel' + 1) elem
  | fuel' + 1, .slice elem => wireLeafCount krate r (fuel' + 1) elem
  | fuel' + 1, .adt id rs ts cs trs =>
    match structFieldSymTys? krate id rs ts cs trs with
    | some fieldTys => (fieldTys.map (wireLeafCount krate r fuel')).sum
    | none =>
      match (krate.typeDecls[id]?).join with
      | some td =>
        match td.kind with
        | .Enum [_] =>
          match enumAdtVariantFields? krate [] id rs ts cs trs 0 none with
          | some (_, vFieldTys) => (vFieldTys.map (wireLeafCount krate r fuel')).sum
          | none => 0
        | _ => 0
      | none => 0
  | _, _ => 0
termination_by fuel t => (fuel, sizeOf t)
decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

mutual
  noncomputable def OwnWireOrigAtTuple {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
      (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
      (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
      (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan) (r : RegionVar) (fuel : Nat) :
      Nat → List SymTy → List (Σ τ : SymTy, ctx.carrier τ) → List MrPlace → IProp GF × Nat × List MrPlace
    | idx, [], [], ps => (iprop(emp), idx, ps)
    | idx, eᵢ :: es', ⟨τᵢ, aᵢ⟩ :: vs', ps =>
      let (P₁, idx₁, ps₁) := OwnWireOrigAtStep env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel idx eᵢ ps τᵢ aᵢ
      let (P₂, idx₂, ps₂) := OwnWireOrigAtTuple env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel idx₁ es' vs' ps₁
      (iprop(P₁ ∗ P₂), idx₂, ps₂)
    | idx, _, _, ps => (iprop(⌜False⌝), idx, ps)
  termination_by _ es _ _ => (fuel, 1, sizeOf es)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.right; apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.right; omega)

  noncomputable def OwnWireOrigAtSeq {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
      (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
      (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
      (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan)
      (r : RegionVar) (fuel : Nat) (elem elem_er : SymTy) :
      Nat → List (ctx.carrier elem_er) → List MrPlace → IProp GF × Nat × List MrPlace
    | idx, [], ps => (iprop(emp), idx, ps)
    | idx, x :: xs', ps =>
      let (P₁, idx₁, ps₁) := OwnWireOrigAtStep env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel idx elem ps elem_er x
      let (P₂, idx₂, ps₂) := OwnWireOrigAtSeq env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel elem elem_er idx₁ xs' ps₁
      (iprop(P₁ ∗ P₂), idx₂, ps₂)
  termination_by _ xs _ => (fuel, 2, xs.length)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.right; apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.right; omega)

  /-- Cursor-threading wire-slot ownership stepper for `(ty_orig, r)` paired with `(τ_er, a_er)`,
      threading leaf index `baseIdx` and `pins` across `.ref`, `.tuple`, `.array`, `.slice`,
      and transparent `.adt`s (`extractProjAdtMutSlotsAt`). -/
  noncomputable def OwnWireOrigAtStep {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
      (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
      (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
      (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan) (r : RegionVar) :
      Nat → Nat → SymTy → List MrPlace → (τ_er : SymTy) → ctx.carrier τ_er → IProp GF × Nat × List MrPlace
    | 0, idx, _, pins, _, _ => (iprop(⌜False⌝), idx, pins)
    | fuel' + 1, idx, ty_orig, pins, τ_er, a_er =>
      match ty_orig with
      | .pattern base _ | .box base =>
        OwnWireOrigAtStep env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel' idx base pins τ_er a_er
      | .ref ρ innerU .Mut =>
        if ρ == r then
          (OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket pins.head? (ticket idx) innerU τ_er a_er ℓ_outer, idx + 1, pins.tail)
        else
          OwnWireOrigAtStep env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel' idx innerU pins τ_er a_er
      | .tuple elems =>
        match elems.filter (fun e => (e.giveBackSlotTy? [r]).isSome) with
        | [] => (iprop(emp), idx, pins)
        | [e₀] => OwnWireOrigAtStep env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel' idx e₀ pins τ_er a_er
        | e₁ :: e₂ :: es =>
          match τ_er with
          | .tuple ts =>
            if _ : ts.length = (e₁ :: e₂ :: es).length then
              OwnWireOrigAtTuple env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel' idx
                (e₁ :: e₂ :: es) (unpackRightProd ctx ts (cast (ctx.carrier_tuple ts) a_er)) pins
            else (iprop(⌜False⌝), idx, pins)
          | _ => (iprop(⌜False⌝), idx, pins)
      | .array elem len =>
        match τ_er with
        | .array elem_er len' =>
          let xs := cast (ctx.carrier_array elem_er len') a_er
          if len == len' && xs.length == len then
            OwnWireOrigAtSeq env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel' elem elem_er idx xs pins
          else (iprop(⌜False⌝), idx, pins)
        | _ => (iprop(⌜False⌝), idx, pins)
      | .slice elem =>
        match τ_er with
        | .slice elem_er =>
          OwnWireOrigAtSeq env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel' elem elem_er idx
            (cast (ctx.carrier_slice elem_er) a_er) pins
        | _ => (iprop(⌜False⌝), idx, pins)
      | .adt id rs ts cs trs =>
        match opaqueSpec.ownProjSlot? ctx γt r id rs ts cs trs τ_er a_er [] with
        | some P_op => (P_op, idx, pins)
        | none =>
          if he : τ_er = (SymTy.adt id rs ts cs trs).eraseSlotTy then
            let a_orig : ctx.carrier (.adt id rs ts cs trs) :=
              cast (ctx.carrier_eq_of_eraseSlotTy_eq (by rw [he]; exact oss_eraseSlotTy_idem _)) a_er
            match extractProjAdtMutSlotsAt env.krate ctx r 32 (.adt id rs ts cs trs) a_orig with
            | some extracted =>
              (iprop([∗list] j ↦ p ∈ extracted,
                OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket (pins[j]?) (ticket (idx + j)) p.1 p.1 p.2 ℓ_outer),
               idx + extracted.length, pins.drop extracted.length)
            | none => (iprop(⌜False⌝), idx, pins)
          else
            match structFieldSymTys? env.krate id rs ts cs trs with
            | some fieldTys =>
              match fieldTys.filter (fun ty => (ty.giveBackSlotTy? [r]).isSome) with
              | [ty_f] =>
                OwnWireOrigAtStep env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel' idx ty_f pins τ_er a_er
              | _ => (iprop(⌜False⌝), idx, pins)
            | none => (iprop(⌜False⌝), idx, pins)
      | _ => (iprop(emp), idx, pins)
  termination_by fuel _ _ _ _ _ => (fuel, 0, 0)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

/-- Canonical wire-slot ownership for `(ty_orig, r)` paired with `τ_er`, `pins`, leaf-indexed
    `ticket : Nat → MrPlace → IProp GF`, and outer physical loan `ℓ_outer`. -/
noncomputable def OwnWireOrigAt {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan) (r : RegionVar)
    (fuel : Nat) (ty_orig : SymTy) (pins : List MrPlace) (τ_er : SymTy) (a_er : ctx.carrier τ_er) : IProp GF :=
  (OwnWireOrigAtStep env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel 0 ty_orig pins τ_er a_er).1

theorem OwnWireOrigAt_ref_self_to_OwnPipeLeafSlot {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan) (r : RegionVar)
    (fuel' : Nat) (innerU : SymTy) (pins : List MrPlace) (τ_er : SymTy) (a_er : ctx.carrier τ_er) :
    OwnWireOrigAt env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
        (fuel' + 1) (.ref r innerU .Mut) pins τ_er a_er ⊢@{IProp GF}
      OwnPipeLeafSlot env ctx bridge γt (ticket 0) innerU τ_er a_er opaqueSpec shrPool subTicket ℓ_outer := by
  unfold OwnWireOrigAt; rw [OwnWireOrigAtStep.eq_def]; simp only [beq_self_eq_true, ↓reduceIte]
  exact OwnWireLeafRes_to_OwnPipeLeafSlot env ctx bridge opaqueSpec γt shrPool subTicket pins.head? (ticket 0) innerU τ_er a_er ℓ_outer

theorem OwnWireOrigAt_adt_opaque {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan) (r : RegionVar)
    (fuel' : Nat) (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy)
    (cs : List Int) (trs : List SymTraitRef) (pins : List MrPlace)
    (τ_er : SymTy) (a_er : ctx.carrier τ_er) {P_op : IProp GF}
    (hop : opaqueSpec.ownProjSlot? ctx γt r id rs ts cs trs τ_er a_er [] = some P_op) :
    OwnWireOrigAt env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
      (fuel' + 1) (.adt id rs ts cs trs) pins τ_er a_er = P_op := by
  unfold OwnWireOrigAt; rw [OwnWireOrigAtStep.eq_def]; simp [hop]

theorem OwnWireOrigAt_adt_to_OwnPipeLeafSlots {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan) (r : RegionVar)
    (fuel' : Nat) (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy)
    (cs : List Int) (trs : List SymTraitRef) (pins : List MrPlace)
    (a_orig : ctx.carrier (.adt id rs ts cs trs)) {extracted : List (Σ t : SymTy, ctx.carrier t)}
    (hext : extractProjAdtMutSlotsAt env.krate ctx r 32 (.adt id rs ts cs trs) a_orig = some extracted)
    (hop : opaqueSpec.ownProjSlot? ctx γt r id rs ts cs trs
      ((SymTy.adt id rs ts cs trs).eraseSlotTy)
      (cast (ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem _).symm) a_orig) [] = none := by rfl) :
    let τ_er := (SymTy.adt id rs ts cs trs).eraseSlotTy
    let a_er : ctx.carrier τ_er := cast (ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem _).symm) a_orig
    OwnWireOrigAt env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
        (fuel' + 1) (.adt id rs ts cs trs) pins τ_er a_er ⊢@{IProp GF}
      [∗list] j ↦ p ∈ extracted, OwnPipeLeafSlot env ctx bridge γt (ticket j) p.1 p.1 p.2 opaqueSpec shrPool subTicket ℓ_outer := by
  intro τ_er a_er; unfold OwnWireOrigAt; rw [OwnWireOrigAtStep.eq_def]; dsimp only [τ_er, a_er]; rw [hop]; simp only [↓reduceDIte]
  have hcast : cast (ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem (.adt id rs ts cs trs)))
      (cast (ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem (.adt id rs ts cs trs)).symm) a_orig) = a_orig := by
    apply eq_of_heq; exact (cast_heq _ _).trans (cast_heq _ _)
  rw [hcast, hext]; dsimp only; apply BigSepL.bigSepL_mono; intro j p _; rw [Nat.zero_add]
  exact OwnWireLeafRes_to_OwnPipeLeafSlot env ctx bridge opaqueSpec γt shrPool subTicket (pins[j]?) (ticket j) p.1 p.1 p.2 ℓ_outer

noncomputable def OwnWireSlotResBody {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan)
    (orig? : Option (RegionVar × SymTy)) (pins : List MrPlace) (τ_er : SymTy) (a_er : ctx.carrier τ_er) : IProp GF :=
  match orig? with
  | some (r, ty_orig) => OwnWireOrigAt env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r (symTyFuelSize ty_orig + 1) ty_orig pins τ_er a_er
  | none =>
    if !τ_er.hasBorrows then
      match env.resolve? τ_er with
      | some _ => OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket pins.head? (ticket 0) τ_er τ_er a_er ℓ_outer
      | none => match τ_er with | .tuple [] => iprop(emp) | _ => iprop(⌜False⌝)
    else iprop(⌜False⌝)

/-- Erasure-canonical wire slot predicate (`τ_slot` wrapped via `τ_slot.eraseSlotTy`). -/
noncomputable def OwnWireSlotRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan)
    (orig? : Option (RegionVar × SymTy)) (pins : List MrPlace) (τ_slot : SymTy) (a_slot : ctx.carrier τ_slot) : IProp GF :=
  OwnWireSlotResBody env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer orig? pins
    τ_slot.eraseSlotTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem τ_slot).symm) a_slot)

omit [LLBCBaseGS GF] in
private theorem oss_sigma_pred_eq {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (F : (e : SymTy) → ctx.carrier e → IProp GF)
    {e₁ e₂ : SymTy} (he : e₁ = e₂) {a₁ : ctx.carrier e₁} {a₂ : ctx.carrier e₂}
    (ha : HEq a₁ a₂) : F e₁ a₁ = F e₂ a₂ := by subst he; rw [eq_of_heq ha]

theorem OwnWireSlotRes_eraseSlotTy_congr {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan)
    (orig? : Option (RegionVar × SymTy)) (pins : List MrPlace)
    {τ₁ τ₂ : SymTy} (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy) (a₁ : ctx.carrier τ₁) :
    OwnWireSlotRes env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer orig? pins τ₁ a₁ ⊢@{IProp GF}
      OwnWireSlotRes env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer orig? pins τ₂
        (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) := by
  unfold OwnWireSlotRes
  have hcast : HEq (cast (ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem τ₁).symm) a₁)
      (cast (ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem τ₂).symm) (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁)) :=
    (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
  rw [oss_sigma_pred_eq ctx (OwnWireSlotResBody env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer orig? pins) her hcast]

/-- Outer-place + nested-pointee ownership for borrow-bearing `.loan ℓ` (`env.resolve? τ = none`),
    preserving exact un-erased inner region variables on `ty_orig` and delegating directly to
    `OwnStateSpecs.ownNestedMutTargetValCore`. -/
noncomputable def OwnBorrowMutPointeePlace {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (ticket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ℓ : LLBC.Loan) (ty_orig τ : SymTy) (a_l1 : ctx.carrier τ) : IProp GF :=
  if he : τ.eraseSlotTy = ty_orig.eraseSlotTy then
    let a_orig : ctx.carrier ty_orig := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_l1
    iprop(∃ (p_out : MrPlace) (mv_in : MrValue) (ty_mr : _root_.MiniRust.Ty) (pt : PointeeInfo),
      ⌜p_out.aligned = true ∧ ty_mr.layout? T = some pt.layout⌝ ∗
      ((L ℓ) ↦addr p_out) ∗ liveOwnedPointeePts pc p_out mv_in ty_mr ∗
      PlaceInboundsForTy T ty_mr p_out ∗
      ownNestedMutTargetValCore env ctx bridge opaqueSpec shrPool ticket γt (L ℓ) 32 ty_orig a_orig mv_in ty_mr (fun _ => 0))
  else iprop(⌜False⌝)

theorem OwnBorrowMutPointeePlace_congr_L {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (ticket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    {ℓ₁ ℓ₂ : LLBC.Loan} (ty_orig τ : SymTy) (a_l1 : ctx.carrier τ) (hL : L₁ ℓ₁ = L₂ ℓ₂) :
    OwnBorrowMutPointeePlace env ctx bridge opaqueSpec L₁ γt shrPool ticket ℓ₁ ty_orig τ a_l1 =
      OwnBorrowMutPointeePlace env ctx bridge opaqueSpec L₂ γt shrPool ticket ℓ₂ ty_orig τ a_l1 := by
  unfold OwnBorrowMutPointeePlace; simp only [hL]

theorem OwnBorrowMutPointeePlace_eraseSlotTy_congr {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (ticket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ℓ : LLBC.Loan) (ty_orig : SymTy) {τ₁ τ₂ : SymTy} (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy) (a₁ : ctx.carrier τ₁) :
    OwnBorrowMutPointeePlace env ctx bridge opaqueSpec L γt shrPool ticket ℓ ty_orig τ₁ a₁ ⊢@{IProp GF}
      OwnBorrowMutPointeePlace env ctx bridge opaqueSpec L γt shrPool ticket ℓ ty_orig τ₂
        (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) := by
  unfold OwnBorrowMutPointeePlace
  by_cases he1 : τ₁.eraseSlotTy = ty_orig.eraseSlotTy
  · have he2 : τ₂.eraseSlotTy = ty_orig.eraseSlotTy := her.symm.trans he1
    simp only [he1, he2, ↓reduceDIte]
    have hcast : cast (ctx.carrier_eq_of_eraseSlotTy_eq he2) (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) =
        cast (ctx.carrier_eq_of_eraseSlotTy_eq he1) a₁ := by
      apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
    rw [hcast]
  · have hne2 : τ₂.eraseSlotTy ≠ ty_orig.eraseSlotTy := fun h => he1 (her.trans h)
    simp only [he1, hne2, ↓reduceDIte]; exact .rfl

/-- Unpack `OwnBorrowMutPointeePlace` into `OwnMutBindPlace` (`OwnStateSpecs.lean:L1566`). -/
theorem OwnBorrowMutPointeePlace_to_OwnMutBindPlace {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (ticket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (H_in : HiTyRel T GF Eff pc) (ℓ : LLBC.Loan) (ty_orig τ : SymTy) (a_l1 : ctx.carrier τ)
    (hres : env.resolve? ty_orig = none) :
    OwnBorrowMutPointeePlace env ctx bridge opaqueSpec L γt shrPool ticket ℓ ty_orig τ a_l1 ⊢@{IProp GF}
      ∃ (p_out : MrPlace) (ty_mr : _root_.MiniRust.Ty) (pt : PointeeInfo),
        ⌜p_out.aligned = true ∧ ty_mr.layout? T = some pt.layout⌝ ∗
        OwnMutBindPlace env ctx bridge γt
          { innerTy := ty_orig, H_in := H_in, place := p_out, loan := L ℓ, ty_mr := ty_mr }
          τ a_l1 shrPool ticket opaqueSpec := by
  unfold OwnBorrowMutPointeePlace OwnMutBindPlace; dsimp only
  by_cases he : τ.eraseSlotTy = ty_orig.eraseSlotTy
  · simp only [he, ↓reduceDIte]
    iintro ⟨%p_out, %mv_in, %ty_mr, %pt, %⟨hal, hlay⟩, #Haddr, Hpts, #Hinb, Hcore⟩
    iexists p_out, ty_mr, pt; isplitr; · ipureintro; exact ⟨hal, hlay⟩
    split <;> rename_i h'
    · rw [hres] at h'; cases h'
    · iexists mv_in; isplitr; · ipureintro; exact hal
      iframe Haddr Hpts Hinb Hcore
  · simp only [he, ↓reduceDIte]; iintro %hf; exact False.elim hf

/-- Re-pack `OwnMutBindPlace` (`env.resolve? b.innerTy = none`) back into `OwnBorrowMutPointeePlace`. -/
theorem OwnMutBindPlace_to_OwnBorrowMutPointeePlace {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (ticket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (b : MutPlaceBind T GF Eff pc) (ℓ : LLBC.Loan) (pt : PointeeInfo)
    (τ : SymTy) (a_l1 : ctx.carrier τ)
    (hres : env.resolve? b.innerTy = none) (hloan : b.loan = L ℓ) (hlay : b.ty_mr.layout? T = some pt.layout) :
    OwnMutBindPlace env ctx bridge γt b τ a_l1 shrPool ticket opaqueSpec ⊢@{IProp GF}
      OwnBorrowMutPointeePlace env ctx bridge opaqueSpec L γt shrPool ticket ℓ b.innerTy τ a_l1 := by
  unfold OwnMutBindPlace OwnBorrowMutPointeePlace
  split <;> rename_i h'
  · rw [hres] at h'; cases h'
  · by_cases he : τ.eraseSlotTy = b.innerTy.eraseSlotTy
    · simp only [he, ↓reduceDIte, hloan]
      iintro ⟨%mv_in, %hal, #Haddr, Hpts, #Hinb, Hcore⟩
      iexists b.place, mv_in, b.ty_mr, pt; isplitr; · ipureintro; exact ⟨hal, hlay⟩
      iframe Haddr Hpts Hinb Hcore
    · simp only [he, ↓reduceDIte]; exact .rfl

end SlotResCoreDefs


/-! ## Section 2: `CharonLoanResKind`, `CharonSlotResWit`, Default Instantiation, & State Transitions -/

section CharonSlotResWitSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Resolution payload mode for borrow-bearing `.loan ℓ` entries (`env.resolve? τ = none`):
    - `none`: `emp`,
    - `full ty_orig`: full `OwnBorrowMutPointeePlace` (`ownNestedMutTargetValCore`),
    - `nestedShell ℓ_in ty_mr pt`: outer `&mut (&mut _)` shell holding ONLY `(L ℓ ↦addr p_out)`,
      `PlaceInboundsForTy T ty_mr p_out`, `(L ℓ_in ↦addr p_in)`, and `live_place_pts ... (.Ptr p_in.ptr) ty_mr`
      (leaving inner payload ownership in `AnonMutPayloads` or `A_in`). -/
inductive CharonLoanResKind where
  | none
  | full (ty_orig : SymTy)
  | nestedShell (ℓ_in : LLBC.Loan) (ty_mr : _root_.MiniRust.Ty) (pt : PointeeInfo)

namespace CharonLoanResKind

def ofOrig? : Option SymTy → CharonLoanResKind
  | some ty_orig => .full ty_orig
  | _root_.Option.none => .none

def toOrig? : CharonLoanResKind → Option SymTy
  | .full ty_orig => some ty_orig
  | _ => _root_.Option.none

def mapLoan (f : LLBC.Loan → LLBC.Loan) : CharonLoanResKind → CharonLoanResKind
  | .nestedShell ℓ_in ty_mr pt => .nestedShell (f ℓ_in) ty_mr pt
  | k => k

@[simp] theorem ofOrig?_none : ofOrig? _root_.Option.none = .none := rfl
@[simp] theorem ofOrig?_some (ty_orig : SymTy) : ofOrig? (some ty_orig) = .full ty_orig := rfl
@[simp] theorem toOrig?_none : toOrig? .none = _root_.Option.none := rfl
@[simp] theorem toOrig?_full (ty_orig : SymTy) : toOrig? (.full ty_orig) = some ty_orig := rfl
@[simp] theorem toOrig?_nestedShell (ℓ_in : LLBC.Loan) (ty_mr : _root_.MiniRust.Ty) (pt : PointeeInfo) :
    toOrig? (.nestedShell ℓ_in ty_mr pt) = _root_.Option.none := rfl
@[simp] theorem mapLoan_id (k : CharonLoanResKind) : k.mapLoan id = k := by cases k <;> rfl

/-- Iris interpretation for borrow-bearing `.loan ℓ` (`env.resolve? τ = none`, `ossIsSliceOrArray τ = false`)
    dispatched by `CharonLoanResKind`. -/
noncomputable def interp {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (loanTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ℓ : LLBC.Loan) (kind : CharonLoanResKind) (τ : SymTy) (a : ctx.carrier τ) : IProp GF :=
  match kind with
  | .none => iprop(emp)
  | .full ty_orig =>
    OwnBorrowMutPointeePlace env ctx bridge opaqueSpec L γt shrPool loanTicket ℓ ty_orig τ a
  | .nestedShell ℓ_in ty_mr pt =>
    iprop(∃ p_out : MrPlace,
      ⌜p_out.aligned = true ∧ ty_mr.layout? T = some pt.layout⌝ ∗
      ((L ℓ) ↦addr p_out) ∗ PlaceInboundsForTy T ty_mr p_out ∗
      (∃ p_in : MrPlace, ((L ℓ_in) ↦addr p_in) ∗
        live_place_pts T pc.env p_out (.own 1) (.Ptr p_in.ptr) ty_mr))

theorem interp_congr_L {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (loanTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    {ℓ₁ ℓ₂ : LLBC.Loan} {kind : CharonLoanResKind} {ren : LLBC.Loan → LLBC.Loan}
    (τ : SymTy) (a : ctx.carrier τ)
    (hL : ∀ ty_orig, kind = .full ty_orig → L₁ ℓ₁ = L₂ ℓ₂)
    (hL_sh : ∀ ℓ_in ty_mr pt, kind = .nestedShell ℓ_in ty_mr pt → L₁ ℓ₁ = L₂ ℓ₂ ∧ L₁ ℓ_in = L₂ (ren ℓ_in)) :
    interp env ctx bridge opaqueSpec L₁ γt shrPool loanTicket ℓ₁ kind τ a =
      interp env ctx bridge opaqueSpec L₂ γt shrPool loanTicket ℓ₂ (kind.mapLoan ren) τ a := by
  cases kind with
  | none => rfl
  | full ty_orig =>
    exact OwnBorrowMutPointeePlace_congr_L env ctx bridge opaqueSpec γt shrPool loanTicket ty_orig τ a (hL ty_orig rfl)
  | nestedShell ℓ_in ty_mr pt =>
    obtain ⟨h1, h2⟩ := hL_sh ℓ_in ty_mr pt rfl
    dsimp only [interp, mapLoan]; rw [h1, h2]

theorem interp_eraseSlotTy_congr {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (loanTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ℓ : LLBC.Loan) (kind : CharonLoanResKind)
    {τ₁ τ₂ : SymTy} (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy) (a₁ : ctx.carrier τ₁) :
    interp env ctx bridge opaqueSpec L γt shrPool loanTicket ℓ kind τ₁ a₁ ⊢@{IProp GF}
      interp env ctx bridge opaqueSpec L γt shrPool loanTicket ℓ kind τ₂
        (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) := by
  cases kind with
  | none => exact .rfl
  | full ty_orig =>
    exact OwnBorrowMutPointeePlace_eraseSlotTy_congr env ctx bridge opaqueSpec L γt shrPool loanTicket ℓ ty_orig her a₁
  | nestedShell _ _ _ => exact .rfl

end CharonLoanResKind

/-- Default concrete `SlotResMap` for `CharonSlotResWit` (reused at `init_empty` instead of `emp`). -/
noncomputable def charonDefaultSlotRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (placePin : BackSlotKey → List MrPlace) (wireOrig? : BackSlotKey → Option (RegionVar × SymTy))
    (loanOrig? : LLBC.Loan → Option SymTy)
    (shrPoolOf : BackSlotKey → RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicketOf : BackSlotKey → RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticketOf : BackSlotKey → Nat → MrPlace → IProp GF)
    (loanTicketOf : LLBC.Loan → RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (outerToPipeRes : LLBC.Loan → RegionVar → (τ : SymTy) → ctx.carrier τ → IProp GF)
    (wireOuterLoanOf : BackSlotKey → LLBC.Loan := fun _ => 0)
    (loanKind? : LLBC.Loan → CharonLoanResKind := fun ℓ => CharonLoanResKind.ofOrig? (loanOrig? ℓ)) :
    SlotResMap ctx GF := fun k τ a =>
  match k with
  | .edge _ _ _ => iprop(emp)
  | .outerToPipe o r => outerToPipeRes o r τ a
  | .loan ℓ =>
    match env.resolve? τ with
    | some _ => iprop(emp)
    | none =>
      if ossIsSliceOrArray τ then iprop(emp)
      else CharonLoanResKind.interp env ctx bridge opaqueSpec L γt (shrPoolOf (.loan ℓ)) (loanTicketOf ℓ) ℓ (loanKind? ℓ) τ a
  | .loanInner o r =>
    OwnWireSlotRes env ctx bridge opaqueSpec γt (shrPoolOf (.loanInner o r))
      (subTicketOf (.loanInner o r)) (ticketOf (.loanInner o r)) (wireOuterLoanOf (.loanInner o r))
      (wireOrig? (.loanInner o r)) (placePin (.loanInner o r)) τ a
  | .proj σ r =>
    OwnWireSlotRes env ctx bridge opaqueSpec γt (shrPoolOf (.proj σ r))
      (subTicketOf (.proj σ r)) (ticketOf (.proj σ r)) (wireOuterLoanOf (.proj σ r))
      (wireOrig? (.proj σ r)) (placePin (.proj σ r)) τ a

/-- Witness bundle characterizing `slotRes : SlotResMap ctx GF` across all 5 `BackSlotKey` shapes. -/
structure CharonSlotResWit {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) : Type 2 where
  placePin        : BackSlotKey → List MrPlace
  wireOrig?       : BackSlotKey → Option (RegionVar × SymTy)
  loanOrig?       : LLBC.Loan → Option SymTy
  loanResKind     : LLBC.Loan → CharonLoanResKind := fun ℓ => CharonLoanResKind.ofOrig? (loanOrig? ℓ)
  loanSupp        : List LLBC.Loan := []
  loanSuppComplete : ∀ ℓ, loanResKind ℓ ≠ .none →
    ℓ ∈ loanSupp ∧ ∀ ℓ_in ty_mr pt, loanResKind ℓ = .nestedShell ℓ_in ty_mr pt → ℓ_in ∈ loanSupp :=
    by intro ℓ h; exact False.elim (h rfl)
  wireOuterLoanOf : BackSlotKey → LLBC.Loan := fun _ => 0
  opaqueSpec      : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty
  shrPoolOf       : BackSlotKey → RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ _ => []
  subTicketOf     : BackSlotKey → RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ _ => iprop(emp)
  ticketOf        : BackSlotKey → Nat → MrPlace → IProp GF := fun _ _ _ => iprop(emp)
  loanTicketOf    : LLBC.Loan → RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ _ => iprop(emp)
  edge_emp        : ∀ p c i τ a, slotRes (.edge p c i) τ a ⊣⊢@{IProp GF} iprop(emp)
  loan_some_emp   : ∀ ℓ τ H, env.resolve? τ = some H → ∀ a, slotRes (.loan ℓ) τ a ⊣⊢@{IProp GF} iprop(emp)
  loan_none_equiv : ∀ ℓ τ a, env.resolve? τ = none → ossIsSliceOrArray τ = false →
    slotRes (.loan ℓ) τ a ⊣⊢@{IProp GF}
      CharonLoanResKind.interp env ctx bridge opaqueSpec L γt (shrPoolOf (.loan ℓ)) (loanTicketOf ℓ)
        ℓ (loanResKind ℓ) τ a
  loan_slice_emp : ∀ ℓ τ a, env.resolve? τ = none → ossIsSliceOrArray τ = true → slotRes (.loan ℓ) τ a ⊣⊢@{IProp GF} iprop(emp)
  wire_equiv : ∀ o r τ a, slotRes (.loanInner o r) τ a ⊣⊢@{IProp GF}
    OwnWireSlotRes env ctx bridge opaqueSpec γt (shrPoolOf (.loanInner o r))
      (subTicketOf (.loanInner o r)) (ticketOf (.loanInner o r)) (wireOuterLoanOf (.loanInner o r))
      (wireOrig? (.loanInner o r)) (placePin (.loanInner o r)) τ a
  proj_equiv : ∀ σ r τ a, slotRes (.proj σ r) τ a ⊣⊢@{IProp GF}
    OwnWireSlotRes env ctx bridge opaqueSpec γt (shrPoolOf (.proj σ r))
      (subTicketOf (.proj σ r)) (ticketOf (.proj σ r)) (wireOuterLoanOf (.proj σ r))
      (wireOrig? (.proj σ r)) (placePin (.proj σ r)) τ a
  outerToPipe_erased : ∀ o r τ₁ τ₂ (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy) (a₁ : ctx.carrier τ₁),
    slotRes (.outerToPipe o r) τ₁ a₁ ⊢@{IProp GF} slotRes (.outerToPipe o r) τ₂ (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁)

/-- Clean `SlotResEraseCoherent` derived directly from `CharonSlotResWit`. -/
theorem CharonSlotResWit.slotResEraseCoherent {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (hEnv : HiEnvEraseCoherent env ctx bridge)
    (U : LLBC.Loan → Option Nat) (activeLoan : LLBC.Loan → Prop) :
    SlotResEraseCoherent ctx slotRes L U activeLoan := by
  refine ⟨fun k τ₁ τ₂ _ heq her a₁ => ?_, fun ℓ e₁ e₂ len _ _ _ hnb a₁ a₂ _ _ _ => ?_⟩
  · cases k with
    | edge p c i => exact (w.edge_emp p c i τ₁ a₁).1.trans (w.edge_emp p c i τ₂ _).2
    | outerToPipe o r => exact w.outerToPipe_erased o r τ₁ τ₂ her a₁
    | loanInner o r =>
      exact (w.wire_equiv o r τ₁ a₁).1.trans ((OwnWireSlotRes_eraseSlotTy_congr env ctx bridge w.opaqueSpec γt
        (w.shrPoolOf (.loanInner o r)) (w.subTicketOf (.loanInner o r)) (w.ticketOf (.loanInner o r))
        (w.wireOuterLoanOf (.loanInner o r)) (w.wireOrig? (.loanInner o r)) (w.placePin (.loanInner o r)) her a₁).trans
        (w.wire_equiv o r τ₂ _).2)
    | proj σ r =>
      exact (w.proj_equiv σ r τ₁ a₁).1.trans ((OwnWireSlotRes_eraseSlotTy_congr env ctx bridge w.opaqueSpec γt
        (w.shrPoolOf (.proj σ r)) (w.subTicketOf (.proj σ r)) (w.ticketOf (.proj σ r))
        (w.wireOuterLoanOf (.proj σ r)) (w.wireOrig? (.proj σ r)) (w.placePin (.proj σ r)) her a₁).trans
        (w.proj_equiv σ r τ₂ _).2)
    | loan ℓ =>
      have heq' := heq ℓ rfl; have hres_eq := (hEnv heq' her).1
      have hso_eq := ossIsSliceOrArray_of_eqUpToRegions_eraseSlotTy τ₁ τ₂ heq' her
      cases hr1 : env.resolve? τ₁ with
      | some H₁ => exact (w.loan_some_emp ℓ τ₁ H₁ hr1 a₁).1.trans (w.loan_some_emp ℓ τ₂ H₁ (hres_eq ▸ hr1) _).2
      | none =>
        have hr2 : env.resolve? τ₂ = none := hres_eq ▸ hr1
        cases hs1 : ossIsSliceOrArray τ₁ with
        | true => exact (w.loan_slice_emp ℓ τ₁ a₁ hr1 hs1).1.trans (w.loan_slice_emp ℓ τ₂ _ hr2 (hso_eq ▸ hs1)).2
        | false =>
          refine (w.loan_none_equiv ℓ τ₁ a₁ hr1 hs1).1.trans (.trans ?_ (w.loan_none_equiv ℓ τ₂ _ hr2 (hso_eq ▸ hs1)).2)
          exact CharonLoanResKind.interp_eraseSlotTy_congr env ctx bridge w.opaqueSpec L γt
            (w.shrPoolOf (.loan ℓ)) (w.loanTicketOf ℓ) ℓ (w.loanResKind ℓ) her a₁
  · have hpre : slotRes (.loan ℓ) (.slice e₁) a₁ ⊢@{IProp GF} iprop(emp) := by
      cases hr1 : env.resolve? (.slice e₁) with
      | some H₁ => exact (w.loan_some_emp ℓ (.slice e₁) H₁ hr1 a₁).1
      | none => exact (w.loan_slice_emp ℓ (.slice e₁) a₁ hr1 rfl).1
    have hpost : iprop(emp) ⊢@{IProp GF} slotRes (.loan ℓ) (.array e₂ len) a₂ := by
      cases hr2 : env.resolve? (.array e₂ len) with
      | some H₂ => exact (w.loan_some_emp ℓ (.array e₂ len) H₂ hr2 a₂).2
      | none =>
        exact (w.loan_slice_emp ℓ (.array e₂ len) a₂ hr2
          (by simp [ossIsSliceOrArray, ovsStripPatternsCore, hnb])).2
    exact hpre.trans hpost

private def ossEmptyPins : BackSlotKey → List MrPlace := fun _ => []
private def ossEmptyWireOrig? : BackSlotKey → Option (RegionVar × SymTy) := fun _ => none
private def ossEmptyLoanOrig? : LLBC.Loan → Option SymTy := fun _ => none
private def ossEmptyWireOuterLoanOf : BackSlotKey → LLBC.Loan := fun _ => 0
private def ossEmptyShrPoolOf : BackSlotKey → RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ _ => []
private def ossEmptySubTicketOf : BackSlotKey → RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ _ => iprop(emp)
private def ossEmptyTicketOf : BackSlotKey → Nat → MrPlace → IProp GF := fun _ _ _ => iprop(emp)
private def ossEmptyLoanTicketOf : LLBC.Loan → RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ _ => iprop(emp)
private def ossEmptyOuterToPipeRes {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
    LLBC.Loan → RegionVar → (τ : SymTy) → ctx.carrier τ → IProp GF := fun _ _ _ _ => iprop(emp)

/-- Default empty `CharonSlotResWit` for `charonDefaultSlotRes` (`init_empty`). -/
noncomputable def charonDefaultSlotRes_wit {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) :
    CharonSlotResWit env ctx bridge L γt
      (charonDefaultSlotRes env ctx bridge OpaqueBorrowAdtSpec.empty L γt
        ossEmptyPins ossEmptyWireOrig? ossEmptyLoanOrig? ossEmptyShrPoolOf ossEmptySubTicketOf
        ossEmptyTicketOf ossEmptyLoanTicketOf (ossEmptyOuterToPipeRes ctx) ossEmptyWireOuterLoanOf) where
  placePin := ossEmptyPins; wireOrig? := ossEmptyWireOrig?; loanOrig? := ossEmptyLoanOrig?
  wireOuterLoanOf := ossEmptyWireOuterLoanOf; opaqueSpec := OpaqueBorrowAdtSpec.empty
  shrPoolOf := ossEmptyShrPoolOf; subTicketOf := ossEmptySubTicketOf
  ticketOf := ossEmptyTicketOf; loanTicketOf := ossEmptyLoanTicketOf
  edge_emp := fun _ _ _ _ _ => ⟨.rfl, .rfl⟩
  loan_some_emp := fun _ _ _ hr _ => by dsimp only [charonDefaultSlotRes]; rw [hr]; exact ⟨.rfl, .rfl⟩
  loan_none_equiv := fun _ _ _ hnone hns => by
    dsimp only [charonDefaultSlotRes]; rw [hnone]; dsimp only; rw [hns]
    simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨.rfl, .rfl⟩
  loan_slice_emp := fun _ _ _ hnone hs => by
    dsimp only [charonDefaultSlotRes]; rw [hnone]; dsimp only; rw [hs]; simp only [↓reduceIte]; exact ⟨.rfl, .rfl⟩
  wire_equiv := fun _ _ _ _ => ⟨.rfl, .rfl⟩
  proj_equiv := fun _ _ _ _ => ⟨.rfl, .rfl⟩
  outerToPipe_erased := fun _ _ _ _ _ _ => .rfl

/-- Empty-state `CharonSlotResWit` + `SlotResEraseCoherent` (`init_empty`). -/
theorem charonDefaultSlotRes_wit_and_coh {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (hEnv : HiEnvEraseCoherent env ctx bridge) (U : LLBC.Loan → Option Nat) (activeLoan : LLBC.Loan → Prop) :
    let sr := charonDefaultSlotRes env ctx bridge OpaqueBorrowAdtSpec.empty L γt
      ossEmptyPins ossEmptyWireOrig? ossEmptyLoanOrig? ossEmptyShrPoolOf ossEmptySubTicketOf
      ossEmptyTicketOf ossEmptyLoanTicketOf (ossEmptyOuterToPipeRes ctx) ossEmptyWireOuterLoanOf
    ∃ _w : CharonSlotResWit env ctx bridge L γt sr, SlotResEraseCoherent ctx sr L U activeLoan :=
  ⟨charonDefaultSlotRes_wit env ctx bridge L γt,
   (charonDefaultSlotRes_wit env ctx bridge L γt).slotResEraseCoherent hEnv U activeLoan⟩

/-- Transport `CharonSlotResWit` from `L` to `L'` on the exact same `slotRes` during `evacuateFreshLoan`
    (`L' ℓ_ghost = L ℓ_new`, `L' ℓ = L ℓ` for `ℓ ≠ ℓ_ghost`, `ℓ_ghost ∉ w.loanSupp`), simultaneously
    evacuating `ℓ_new` from all `.nestedShell` inner loans (`w'.loanResKind ℓ ≠ .nestedShell ℓ_new _ _`). -/
def CharonSlotResWit.evacLoan {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L L' : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes)
    (ℓ_ghost ℓ_new : LLBC.Loan)
    (hL_ghost : L' ℓ_ghost = L ℓ_new) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L ℓ)
    (hnot_supp : ℓ_ghost ∉ w.loanSupp) :
    CharonSlotResWit env ctx bridge L' γt slotRes :=
  let ren := fun x : LLBC.Loan => if x == ℓ_new then ℓ_ghost else x
  { w with
    loanResKind := fun ℓ => (w.loanResKind ℓ).mapLoan ren
    loanSupp := ℓ_ghost :: w.loanSupp
    loanSuppComplete := fun ℓ hne => by
      have hw_ne : w.loanResKind ℓ ≠ .none := fun h0 => hne (by simp [h0, CharonLoanResKind.mapLoan])
      have ⟨hm1, hm2⟩ := w.loanSuppComplete ℓ hw_ne
      refine ⟨.tail _ hm1, fun ℓ_in ty_mr pt hk => ?_⟩
      cases hwk : w.loanResKind ℓ with
      | none | full _ => simp [hwk, CharonLoanResKind.mapLoan] at hk
      | nestedShell ℓ₀ ty₀ pt₀ =>
        simp only [hwk, CharonLoanResKind.mapLoan] at hk
        obtain ⟨rfl, _, _⟩ := CharonLoanResKind.nestedShell.inj hk
        dsimp only [ren]
        split
        · exact .head _
        · exact .tail _ (hm2 ℓ₀ ty₀ pt₀ hwk)
    loan_none_equiv := fun ℓ τ a hnone hns => by
      have h0 := w.loan_none_equiv ℓ τ a hnone hns
      rw [← CharonLoanResKind.interp_congr_L env ctx bridge w.opaqueSpec γt
        (w.shrPoolOf (.loan ℓ)) (w.loanTicketOf ℓ) (L₁ := L) (L₂ := L') (ℓ₁ := ℓ) (ℓ₂ := ℓ)
        (kind := w.loanResKind ℓ) (ren := ren) τ a
        (fun ty_orig hk => by
          have ⟨hm1, _⟩ := w.loanSuppComplete ℓ (by simp [hk])
          exact (hL_ne ℓ fun heq => hnot_supp (heq ▸ hm1)).symm)
        (fun ℓ_in ty_mr pt hk => by
          have ⟨hm1, hm2⟩ := w.loanSuppComplete ℓ (by simp [hk])
          refine ⟨(hL_ne ℓ fun heq => hnot_supp (heq ▸ hm1)).symm, ?_⟩
          have hm_in := hm2 ℓ_in ty_mr pt hk
          dsimp only [ren]
          by_cases hn : ℓ_in = ℓ_new
          · subst hn; simp [hL_ghost]
          · simp only [beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte]
            exact (hL_ne ℓ_in fun heq => hnot_supp (heq ▸ hm_in)).symm)]
      exact h0 }

theorem CharonSlotResWit.evacLoan_no_nestedShell_new {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L L' : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes)
    (ℓ_ghost ℓ_new : LLBC.Loan) (hne_gn : ℓ_ghost ≠ ℓ_new)
    (hL_ghost : L' ℓ_ghost = L ℓ_new) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L ℓ)
    (hnot_supp : ℓ_ghost ∉ w.loanSupp) :
    ∀ ℓ ty_mr pt, (w.evacLoan ℓ_ghost ℓ_new hL_ghost hL_ne hnot_supp).loanResKind ℓ ≠
      .nestedShell ℓ_new ty_mr pt := by
  intro ℓ ty_mr pt hk
  dsimp only [CharonSlotResWit.evacLoan] at hk
  cases hwk : w.loanResKind ℓ with
  | none | full _ => simp [hwk, CharonLoanResKind.mapLoan] at hk
  | nestedShell ℓ₀ _ _ =>
    simp only [hwk, CharonLoanResKind.mapLoan] at hk
    obtain ⟨heq, _, _⟩ := CharonLoanResKind.nestedShell.inj hk
    by_cases hn : ℓ₀ = ℓ_new <;> simp [hn, hne_gn] at heq

/-- Transport `CharonSlotResWit` from `L` to `L'` on the exact same `slotRes` whenever `L'` agrees
    with `L` on all loans `ℓ` (and nested inner loans `ℓ_in` in `.nestedShell`) in `w.loanResKind`. -/
def CharonSlotResWit.congr_L {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L L' : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes)
    (hL : ∀ ℓ ty_orig, w.loanResKind ℓ = .full ty_orig → L' ℓ = L ℓ)
    (hL_sh : ∀ ℓ ℓ_in ty_mr pt, w.loanResKind ℓ = .nestedShell ℓ_in ty_mr pt →
      L' ℓ = L ℓ ∧ L' ℓ_in = L ℓ_in) :
    CharonSlotResWit env ctx bridge L' γt slotRes :=
  { w with
    loan_none_equiv := fun ℓ τ a hnone hns => by
      have h0 := w.loan_none_equiv ℓ τ a hnone hns
      have heq := CharonLoanResKind.interp_congr_L env ctx bridge w.opaqueSpec γt
        (w.shrPoolOf (.loan ℓ)) (w.loanTicketOf ℓ) (L₁ := L') (L₂ := L) (ren := id)
        τ a (fun ty_orig hk => hL ℓ ty_orig hk) (fun ℓ_in ty_mr pt hk => hL_sh ℓ ℓ_in ty_mr pt hk)
      rw [CharonLoanResKind.mapLoan_id] at heq
      rw [heq]; exact h0 }

/-- Update `slotRes` at a single borrow-bearing `.loan ℓ₀` key with an explicit `CharonLoanResKind`. -/
noncomputable def SlotResMap.setLoanKind {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (ℓ₀ : LLBC.Loan) (kind : CharonLoanResKind)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (loanTk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp)) :
    SlotResMap ctx GF := fun k τ a =>
  match k with
  | .loan ℓ =>
    if ℓ == ℓ₀ then
      match env.resolve? τ with
      | some _ => iprop(emp)
      | none =>
        if ossIsSliceOrArray τ then iprop(emp)
        else CharonLoanResKind.interp env ctx bridge opaqueSpec L γt shrPool loanTk ℓ kind τ a
    else slotRes (.loan ℓ) τ a
  | k => slotRes k τ a

/-- Update `slotRes` at a single borrow-bearing `.loan ℓ₀` key while leaving all other keys untouched. -/
noncomputable def SlotResMap.setLoanOrig {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (ℓ₀ : LLBC.Loan) (ty_orig? : Option SymTy)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (loanTk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp)) :
    SlotResMap ctx GF :=
  SlotResMap.setLoanKind env ctx bridge opaqueSpec L γt slotRes ℓ₀ (CharonLoanResKind.ofOrig? ty_orig?) shrPool loanTk

/-- Update `CharonSlotResWit` when setting `loanResKind ℓ₀` via `SlotResMap.setLoanKind`. -/
noncomputable def CharonSlotResWit.setLoanKind {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (ℓ₀ : LLBC.Loan) (kind : CharonLoanResKind)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (loanTk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp)) :
    CharonSlotResWit env ctx bridge L γt
      (SlotResMap.setLoanKind env ctx bridge w.opaqueSpec L γt slotRes ℓ₀ kind shrPool loanTk) where
  placePin := w.placePin; wireOrig? := w.wireOrig?; wireOuterLoanOf := w.wireOuterLoanOf
  loanOrig? := fun ℓ => if ℓ == ℓ₀ then kind.toOrig? else w.loanOrig? ℓ
  loanResKind := fun ℓ => if ℓ == ℓ₀ then kind else w.loanResKind ℓ
  loanSupp := ℓ₀ :: (match kind with | .nestedShell ℓ_in _ _ => [ℓ_in] | _ => []) ++ w.loanSupp
  loanSuppComplete := fun ℓ hne => by
    by_cases h : ℓ = ℓ₀
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨.head _, fun ℓ_in ty_mr pt hk => ?_⟩
      subst hk; simp
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      have ⟨hm1, hm2⟩ := w.loanSuppComplete ℓ hne
      exact ⟨.tail _ (List.mem_append_right _ hm1), fun ℓ_in ty_mr pt hk => .tail _ (List.mem_append_right _ (hm2 ℓ_in ty_mr pt hk))⟩
  opaqueSpec := w.opaqueSpec; subTicketOf := w.subTicketOf; ticketOf := w.ticketOf
  shrPoolOf := fun k => if k == .loan ℓ₀ then shrPool else w.shrPoolOf k
  loanTicketOf := fun ℓ => if ℓ == ℓ₀ then loanTk else w.loanTicketOf ℓ
  edge_emp := w.edge_emp; outerToPipe_erased := w.outerToPipe_erased
  loan_some_emp := fun ℓ τ H hr a => by
    dsimp only [SlotResMap.setLoanKind]
    by_cases h : ℓ = ℓ₀
    · subst h; simp [hr]
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]; exact w.loan_some_emp ℓ τ H hr a
  loan_none_equiv := fun ℓ τ a hnone hns => by
    dsimp only [SlotResMap.setLoanKind]
    by_cases h : ℓ = ℓ₀
    · subst h; simp [hnone, hns]
    · have hk : (BackSlotKey.loan ℓ == BackSlotKey.loan ℓ₀) = false :=
        Bool.eq_false_iff.mpr fun hc => h (BackSlotKey.loan.inj (beq_iff_eq.mp hc))
      simp only [beq_false_of_ne h, hk, Bool.false_eq_true, ↓reduceIte]; exact w.loan_none_equiv ℓ τ a hnone hns
  loan_slice_emp := fun ℓ τ a hnone hs => by
    dsimp only [SlotResMap.setLoanKind]
    by_cases h : ℓ = ℓ₀
    · subst h; simp [hnone, hs]
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]; exact w.loan_slice_emp ℓ τ a hnone hs
  wire_equiv := fun o r τ a => by dsimp only [SlotResMap.setLoanKind]; simpa using w.wire_equiv o r τ a
  proj_equiv := fun σ r τ a => by dsimp only [SlotResMap.setLoanKind]; simpa using w.proj_equiv σ r τ a

/-- Update `CharonSlotResWit` when setting or clearing `loanOrig? ℓ₀` via `SlotResMap.setLoanOrig`. -/
noncomputable def CharonSlotResWit.setLoanOrig {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (ℓ₀ : LLBC.Loan) (ty_orig? : Option SymTy)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (loanTk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp)) :
    CharonSlotResWit env ctx bridge L γt
      (SlotResMap.setLoanOrig env ctx bridge w.opaqueSpec L γt slotRes ℓ₀ ty_orig? shrPool loanTk) :=
  w.setLoanKind ℓ₀ (CharonLoanResKind.ofOrig? ty_orig?) shrPool loanTk

private def ossIsWireOrProjKey : BackSlotKey → Bool | .loanInner _ _ | .proj _ _ => true | _ => false

/-- Update `slotRes` at a single wire/projector key `k₀` (`.loanInner o r` or `.proj σ r`). -/
noncomputable def SlotResMap.setWirePin {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (k₀ : BackSlotKey)
    (pins : List MrPlace) (orig? : Option (RegionVar × SymTy)) (ℓ_outer : LLBC.Loan := 0)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (subTk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp))
    (tk : Nat → MrPlace → IProp GF := fun _ _ => iprop(emp)) : SlotResMap ctx GF := fun k τ a =>
  if ossIsWireOrProjKey k && k == k₀ then
    OwnWireSlotRes env ctx bridge opaqueSpec γt shrPool subTk tk ℓ_outer orig? pins τ a
  else slotRes k τ a

/-- Update `CharonSlotResWit` when minting or retargeting wire/projector pins via `SlotResMap.setWirePin`. -/
noncomputable def CharonSlotResWit.setWirePin {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes)
    (k₀ : BackSlotKey) (pins : List MrPlace) (orig? : Option (RegionVar × SymTy)) (ℓ_outer : LLBC.Loan := 0)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (subTk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp))
    (tk : Nat → MrPlace → IProp GF := fun _ _ => iprop(emp)) :
    CharonSlotResWit env ctx bridge L γt
      (SlotResMap.setWirePin env ctx bridge w.opaqueSpec γt slotRes k₀ pins orig? ℓ_outer shrPool subTk tk) where
  placePin := fun k => if ossIsWireOrProjKey k && k == k₀ then pins else w.placePin k
  wireOrig? := fun k => if ossIsWireOrProjKey k && k == k₀ then orig? else w.wireOrig? k
  loanOrig? := w.loanOrig?; loanResKind := w.loanResKind; opaqueSpec := w.opaqueSpec; loanTicketOf := w.loanTicketOf
  loanSupp := w.loanSupp; loanSuppComplete := w.loanSuppComplete
  wireOuterLoanOf := fun k => if ossIsWireOrProjKey k && k == k₀ then ℓ_outer else w.wireOuterLoanOf k
  shrPoolOf := fun k => if ossIsWireOrProjKey k && k == k₀ then shrPool else w.shrPoolOf k
  subTicketOf := fun k => if ossIsWireOrProjKey k && k == k₀ then subTk else w.subTicketOf k
  ticketOf := fun k => if ossIsWireOrProjKey k && k == k₀ then tk else w.ticketOf k
  edge_emp := w.edge_emp; loan_some_emp := w.loan_some_emp; loan_none_equiv := w.loan_none_equiv
  loan_slice_emp := w.loan_slice_emp; outerToPipe_erased := w.outerToPipe_erased
  wire_equiv := fun o r τ a => by
    dsimp only [SlotResMap.setWirePin, ossIsWireOrProjKey]
    by_cases h : (BackSlotKey.loanInner o r == k₀) = true
    · simp [h]
    · simp only [Bool.true_and, Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; exact w.wire_equiv o r τ a
  proj_equiv := fun σ r τ a => by
    dsimp only [SlotResMap.setWirePin, ossIsWireOrProjKey]
    by_cases h : (BackSlotKey.proj σ r == k₀) = true
    · simp [h]
    · simp only [Bool.true_and, Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; exact w.proj_equiv σ r τ a

private def CharonSlotResWit.precompKey {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes)
    (remap : BackSlotKey → BackSlotKey) (swLoan swInv : LLBC.Loan → LLBC.Loan)
    (hsw_inv : ∀ ℓ, swLoan (swInv ℓ) = ℓ)
    (hsw_inv₂ : ∀ ℓ, swInv (swLoan ℓ) = ℓ)
    (heq : ∀ k τ a, slotRes' k τ a = slotRes (remap k) τ a)
    (hedge : ∀ p c i, remap (.edge p c i) = .edge p c i)
    (hloan : ∀ ℓ, remap (.loan ℓ) = .loan (swLoan ℓ))
    (hwire : ∀ o r, ∃ o', remap (.loanInner o r) = .loanInner o' r)
    (hproj : ∀ σ r, (∃ σ', remap (.proj σ r) = .proj σ' r) ∨ (∃ o', remap (.proj σ r) = .loanInner o' r))
    (hpipe : ∀ o r, ∃ o', remap (.outerToPipe o r) = .outerToPipe o' r) :
    CharonSlotResWit env ctx bridge (fun ℓ => L (swLoan ℓ)) γt slotRes' where
  placePin := fun k => w.placePin (remap k)
  wireOrig? := fun k => w.wireOrig? (remap k)
  loanOrig? := fun ℓ => w.loanOrig? (swLoan ℓ)
  loanResKind := fun ℓ => (w.loanResKind (swLoan ℓ)).mapLoan swInv
  loanSupp := w.loanSupp.map swInv
  loanSuppComplete := fun ℓ hne => by
    have hw_ne : w.loanResKind (swLoan ℓ) ≠ .none := fun h0 => hne (by simp [h0, CharonLoanResKind.mapLoan])
    have ⟨hm1, hm2⟩ := w.loanSuppComplete (swLoan ℓ) hw_ne
    refine ⟨List.mem_map.mpr ⟨swLoan ℓ, hm1, hsw_inv₂ ℓ⟩, fun ℓ_in ty_mr pt hk => ?_⟩
    cases hwk : w.loanResKind (swLoan ℓ) with
    | none | full _ => simp [hwk, CharonLoanResKind.mapLoan] at hk
    | nestedShell ℓ₀ ty₀ pt₀ =>
      simp only [hwk, CharonLoanResKind.mapLoan] at hk
      obtain ⟨rfl, _, _⟩ := CharonLoanResKind.nestedShell.inj hk
      exact List.mem_map_of_mem (hm2 ℓ₀ ty₀ pt₀ hwk)
  wireOuterLoanOf := fun k => w.wireOuterLoanOf (remap k)
  opaqueSpec := w.opaqueSpec
  shrPoolOf := fun k => w.shrPoolOf (remap k)
  subTicketOf := fun k => w.subTicketOf (remap k)
  ticketOf := fun k => w.ticketOf (remap k)
  loanTicketOf := fun ℓ => w.loanTicketOf (swLoan ℓ)
  edge_emp := fun p c i τ a => by rw [heq, hedge]; exact w.edge_emp p c i τ a
  loan_some_emp := fun ℓ τ H hr a => by rw [heq, hloan]; exact w.loan_some_emp (swLoan ℓ) τ H hr a
  loan_none_equiv := fun ℓ τ a hnone hns => by
    rw [heq, hloan]; have h0 := w.loan_none_equiv (swLoan ℓ) τ a hnone hns
    rw [← CharonLoanResKind.interp_congr_L env ctx bridge w.opaqueSpec γt
      (w.shrPoolOf (.loan (swLoan ℓ))) (w.loanTicketOf (swLoan ℓ)) (L₁ := L) (L₂ := fun x => L (swLoan x))
      (ℓ₁ := swLoan ℓ) (ℓ₂ := ℓ) (kind := w.loanResKind (swLoan ℓ)) (ren := swInv)
      τ a (fun _ _ => rfl) (fun ℓ_in _ _ _ => ⟨rfl, by rw [hsw_inv ℓ_in]⟩)]
    exact h0
  loan_slice_emp := fun ℓ τ a hnone hs => by rw [heq, hloan]; exact w.loan_slice_emp (swLoan ℓ) τ a hnone hs
  wire_equiv := fun o r τ a => by obtain ⟨o', ho⟩ := hwire o r; rw [heq]; simp only [ho]; exact w.wire_equiv o' r τ a
  proj_equiv := fun σ r τ a => by
    rw [heq]; rcases hproj σ r with ⟨σ', hσ⟩ | ⟨o', ho⟩
    · simp only [hσ]; exact w.proj_equiv σ' r τ a
    · simp only [ho]; exact w.wire_equiv o' r τ a
  outerToPipe_erased := fun o r τ₁ τ₂ her a₁ => by
    obtain ⟨o', ho⟩ := hpipe o r; rw [heq, heq, ho]; exact w.outerToPipe_erased o' r τ₁ τ₂ her a₁

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_swapLoan_invol (ℓ₁ ℓ₂ x : LLBC.Loan) :
    let sw := fun ℓ : LLBC.Loan => if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ
    sw (sw x) = x := by
  dsimp only
  by_cases h1 : x = ℓ₁
  · subst h1; simp only [beq_self_eq_true, ↓reduceIte]
    by_cases h2 : ℓ₂ = x <;> simp [h2]
  · by_cases h2 : x = ℓ₂
    · subst h2; simp [beq_false_of_ne h1]
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

/-- Transport `CharonSlotResWit` across `slotRes.precomp (BackSlotKey.swapLoan ℓ₁ ℓ₂)`. -/
def CharonSlotResWit.swapLoan {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (ℓ₁ ℓ₂ : LLBC.Loan) :
    let sw := fun ℓ : LLBC.Loan => if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ
    CharonSlotResWit env ctx bridge (fun ℓ => L (sw ℓ)) γt (slotRes.precomp (BackSlotKey.swapLoan ℓ₁ ℓ₂)) :=
  let sw := fun ℓ : LLBC.Loan => if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ
  w.precompKey (BackSlotKey.swapLoan ℓ₁ ℓ₂) sw sw (oss_swapLoan_invol ℓ₁ ℓ₂) (oss_swapLoan_invol ℓ₁ ℓ₂)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => ⟨_, rfl⟩) (fun _ _ => Or.inl ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)

/-- Transport `CharonSlotResWit` across `slotRes.precomp (BackSlotKey.swapLoanKeepInner ℓ₁ ℓ₂)`. -/
def CharonSlotResWit.swapLoanKeepInner {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (ℓ₁ ℓ₂ : LLBC.Loan) :
    let sw := fun ℓ : LLBC.Loan => if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ
    CharonSlotResWit env ctx bridge (fun ℓ => L (sw ℓ)) γt (slotRes.precomp (BackSlotKey.swapLoanKeepInner ℓ₁ ℓ₂)) :=
  let sw := fun ℓ : LLBC.Loan => if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ
  w.precompKey (BackSlotKey.swapLoanKeepInner ℓ₁ ℓ₂) sw sw (oss_swapLoan_invol ℓ₁ ℓ₂) (oss_swapLoan_invol ℓ₁ ℓ₂)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => ⟨_, rfl⟩) (fun _ _ => Or.inl ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)

/-- Transport `CharonSlotResWit` across `slotRes.precomp (BackSlotKey.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂)`. -/
def CharonSlotResWit.swapLoanInnerAndOuterPipeOnly {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (ℓ₁ ℓ₂ : LLBC.Loan) :
    CharonSlotResWit env ctx bridge L γt (slotRes.precomp (BackSlotKey.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂)) :=
  w.precompKey (BackSlotKey.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂) id id (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => ⟨_, rfl⟩) (fun _ _ => Or.inl ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)

/-- Transport `CharonSlotResWit` across `slotRes.precomp (BackSlotKey.swapSym σ_new σ_old)`. -/
def CharonSlotResWit.swapSym {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (σ_new σ_old : SymId) :
    CharonSlotResWit env ctx bridge L γt (slotRes.precomp (BackSlotKey.swapSym σ_new σ_old)) :=
  w.precompKey (BackSlotKey.swapSym σ_new σ_old) id id (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => ⟨_, rfl⟩) (fun _ _ => Or.inl ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)

/-- Post-`endAbsDag` `SlotResMap` shape (reducible alias definitionally equal to
    `OwnStateDagEnd.dagEnd_slotRes'`). -/
noncomputable abbrev ossEndAbsSlotRes {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (slotRes : SlotResMap ctx GF) (innerOrigin : LLBC.Loan → LLBC.Loan)
    (outSyms : List (LLBC.Loan × SymId × SymTy)) : SlotResMap ctx GF := fun k τ a =>
  match k with
  | .proj σ r =>
    match outSyms.find? (fun os => os.2.2.hasBorrows && (os.2.1 == σ)) with
    | some os => slotRes (.loanInner (innerOrigin os.1) r) τ a
    | none => slotRes (.proj σ r) τ a
  | _ => slotRes k τ a

/-- Transport `CharonSlotResWit` across `dagEnd_slotRes' slotRes innerOrigin outSyms`
    (or any `slotRes'` definitionally/propositionally equal to `ossEndAbsSlotRes`). -/
def CharonSlotResWit.endAbsDag {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes)
    (innerOrigin : LLBC.Loan → LLBC.Loan) (outSyms : List (LLBC.Loan × SymId × SymTy))
    (slotRes' : SlotResMap ctx GF := ossEndAbsSlotRes slotRes innerOrigin outSyms)
    (hslot : slotRes' = ossEndAbsSlotRes slotRes innerOrigin outSyms := by rfl) :
    CharonSlotResWit env ctx bridge L γt slotRes' :=
  let remap : BackSlotKey → BackSlotKey := fun k =>
    match k with
    | .proj σ r =>
      match outSyms.find? (fun os => os.2.2.hasBorrows && (os.2.1 == σ)) with
      | some os => .loanInner (innerOrigin os.1) r
      | none => .proj σ r
    | _ => k
  w.precompKey remap id id (fun _ => rfl) (fun _ => rfl)
    (fun k _ _ => by rw [hslot]; cases k with | proj σ r => dsimp only [ossEndAbsSlotRes, remap]; cases outSyms.find? _ <;> rfl | _ => rfl)
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => ⟨_, rfl⟩)
    (fun σ r => by
      dsimp only [remap]
      cases outSyms.find? _ with
      | none => exact Or.inl ⟨_, rfl⟩
      | some _ => exact Or.inr ⟨_, rfl⟩)
    (fun _ _ => ⟨_, rfl⟩)

/-- Partial left-inverse of an injective origin permutation `sw : LLBC.Loan → LLBC.Loan`. -/
private noncomputable def ossInvLoan (sw : LLBC.Loan → LLBC.Loan) (o' : LLBC.Loan) : Option LLBC.Loan :=
  open Classical in if h : ∃ o, sw o = o' then some (Classical.choose h) else none

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ossInvLoan_apply {sw : LLBC.Loan → LLBC.Loan} (hinj : Function.Injective sw) (o : LLBC.Loan) :
    ossInvLoan sw (sw o) = some o := by
  have hex : ∃ x, sw x = sw o := ⟨o, rfl⟩
  unfold ossInvLoan; simp only [hex, ↓reduceDIte, Option.some.injEq]; exact hinj (Classical.choose_spec hex)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_absKeys_shape (A : RegionAbs) :
    ∀ p ∈ absInKeys A ++ absOutKeys A,
      (∃ ℓ, p.1 = .loan ℓ ∧ A.containsLoan ℓ = true) ∨ (∃ σ r, p.1 = .proj σ r) := by
  intro p hp; simp only [absInKeys, absOutKeys, List.mem_append, List.mem_flatMap] at hp
  rcases hp with ⟨e, he, hpe⟩ | ⟨e, he, hpe⟩
  · cases e with
    | loanMut ℓ _ =>
      simp only [absInKeysOfEntry, List.mem_cons, List.not_mem_nil, _root_.or_false] at hpe; subst hpe
      exact Or.inl ⟨ℓ, rfl, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan]⟩⟩
    | projLoans σ _ _ =>
      simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨r, _, _, _, rfl⟩; exact Or.inr ⟨σ, r, rfl⟩
    | symProj σ _ _ isLoan =>
      cases isLoan <;> simp only [absInKeysOfEntry, List.not_mem_nil, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨r, _, _, _, rfl⟩; exact Or.inr ⟨σ, r, rfl⟩
    | _ => simp [absInKeysOfEntry] at hpe
  · cases e with
    | borrowMut ℓ _ =>
      simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList] at hpe; rcases hpe with ⟨_, _, rfl⟩
      exact Or.inl ⟨ℓ, rfl, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan]⟩⟩
    | projBorrows σ _ _ =>
      simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨r, _, _, _, rfl⟩; exact Or.inr ⟨σ, r, rfl⟩
    | symProj σ _ _ isLoan =>
      cases isLoan <;> simp only [absOutKeysOfEntry, List.not_mem_nil, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨r, _, _, _, rfl⟩; exact Or.inr ⟨σ, r, rfl⟩
    | _ => simp [absOutKeysOfEntry] at hpe

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_bigSepL_mono_mem {α : Type _} {Φ Ψ : α → IProp GF} {xs : List α}
    (h : ∀ x ∈ xs, Φ x ⊢@{IProp GF} Ψ x) : ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs, Ψ x) := by
  apply BigSepL.bigSepL_mono; intro _ x hx; exact h x (List.mem_of_getElem? hx)

/-- Transport `InterpAbsDag` across `SlotResMap.setLoanKind` for any fresh/unreferenced loan `ℓ₀`
    (`∀ A ∈ Ω.abs, A.containsLoan ℓ₀ = false`). -/
theorem InterpAbsDag_setLoanKind_wit {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (ℓ₀ : LLBC.Loan) (kind : CharonLoanResKind)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (loanTk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp))
    (hfr_abs : ∀ A ∈ Ω.abs, A.containsLoan ℓ₀ = false) :
    let sr' := SlotResMap.setLoanKind env ctx bridge w.opaqueSpec L γt slotRes ℓ₀ kind shrPool loanTk
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ⌜∃ w' : CharonSlotResWit env ctx bridge L γt sr',
        w'.loanResKind ℓ₀ = kind ∧ (∀ ℓ, ℓ ≠ ℓ₀ → w'.loanResKind ℓ = w.loanResKind ℓ) ∧
        w'.loanOrig? ℓ₀ = kind.toOrig? ∧ (∀ ℓ, ℓ ≠ ℓ₀ → w'.loanOrig? ℓ = w.loanOrig? ℓ) ∧
        w'.placePin = w.placePin ∧ w'.wireOrig? = w.wireOrig?⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt sr' U ectx edges F_abs Ω env_exec := by
  intro sr'; let w' := w.setLoanKind ℓ₀ kind shrPool loanTk
  unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, _, hfr, hio, hwire_u, hret_u⟩, Hlist⟩
  isplitr
  · ipureintro; exact ⟨w', by dsimp only [w', CharonSlotResWit.setLoanKind]; simp,
      fun ℓ hne => by dsimp only [w', CharonSlotResWit.setLoanKind]; simp [hne],
      by dsimp only [w', CharonSlotResWit.setLoanKind]; simp,
      fun ℓ hne => by dsimp only [w', CharonSlotResWit.setLoanKind]; simp [hne], rfl, rfl⟩
  isplitr
  · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh, hmut, w'.slotResEraseCoherent hEnv U (· ∈ Ω.allLoans), hfr, hio, hwire_u, hret_u⟩
  iapply (oss_bigSepL_mono_mem fun A hA =>
    (OwnAbsDagEntry_congr_slotRes (slotRes₁ := slotRes) (slotRes₂ := sr') fun p hp a => by
      have hne : p.1 ≠ .loan ℓ₀ := fun hEq => by
        simp only [List.mem_append] at hp; rcases hp with ((hp1 | hp2) | hp3) | hp4
        · rcases oss_absKeys_shape A p (List.mem_append_left _ hp1) with ⟨ℓ, hk, hcl⟩ | ⟨_, _, hk⟩
          · rw [hEq] at hk; injection hk with hℓ; subst hℓ; rw [hfr_abs A hA] at hcl; cases hcl
          · rw [hEq] at hk; cases hk
        · simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at hp2
          rcases hp2 with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hEq
        · rcases oss_absKeys_shape A p (List.mem_append_right _ hp3) with ⟨ℓ, hk, hcl⟩ | ⟨_, _, hk⟩
          · rw [hEq] at hk; injection hk with hℓ; subst hℓ; rw [hfr_abs A hA] at hcl; cases hcl
          · rw [hEq] at hk; cases hk
        · simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp4
          rcases hp4 with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hEq
      have hsr_eq : slotRes p.1 p.2 a = sr' p.1 p.2 a := by
        cases hk : p.1 with
        | loan ℓ => have hℓ : ℓ ≠ ℓ₀ := fun h => hne (hk ▸ h ▸ rfl); dsimp only [sr', SlotResMap.setLoanKind]; simp [hℓ]
        | _ => rfl
      rw [hsr_eq]; exact .rfl).1)
  iexact Hlist

/-- Transport `InterpAbsDag` across `SlotResMap.setLoanOrig` for any fresh/unreferenced loan `ℓ₀`
    (`∀ A ∈ Ω.abs, A.containsLoan ℓ₀ = false`). -/
theorem InterpAbsDag_setLoanOrig_wit {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (ℓ₀ : LLBC.Loan) (ty_orig? : Option SymTy)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (loanTk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp))
    (hfr_abs : ∀ A ∈ Ω.abs, A.containsLoan ℓ₀ = false) :
    let sr' := SlotResMap.setLoanOrig env ctx bridge w.opaqueSpec L γt slotRes ℓ₀ ty_orig? shrPool loanTk
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ⌜∃ w' : CharonSlotResWit env ctx bridge L γt sr',
        w'.loanOrig? ℓ₀ = ty_orig? ∧ (∀ ℓ, ℓ ≠ ℓ₀ → w'.loanOrig? ℓ = w.loanOrig? ℓ) ∧
        w'.placePin = w.placePin ∧ w'.wireOrig? = w.wireOrig?⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt sr' U ectx edges F_abs Ω env_exec := by
  intro sr'; dsimp only [sr', SlotResMap.setLoanOrig]
  refine (InterpAbsDag_setLoanKind_wit w ℓ₀ (CharonLoanResKind.ofOrig? ty_orig?) shrPool loanTk hfr_abs).trans ?_
  iintro ⟨%⟨w', _, _, h1, h2, h3, h4⟩, H⟩
  isplitr
  · ipureintro; refine ⟨w', ?_, h2, h3, h4⟩
    rw [h1]; cases ty_orig? <;> rfl
  · iexact H

/-- Transport `InterpAbsDag` across `SlotResMap.setWirePin` for any fresh/unreferenced wire key `k₀`. -/
theorem InterpAbsDag_setWirePin_wit {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (w : CharonSlotResWit env ctx bridge L γt slotRes)
    (k₀ : BackSlotKey) (pins : List MrPlace) (orig? : Option (RegionVar × SymTy)) (ℓ_outer : LLBC.Loan := 0)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (subTk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp))
    (tk : Nat → MrPlace → IProp GF := fun _ _ => iprop(emp)) (hwk : ossIsWireOrProjKey k₀ = true)
    (hfr_k : ∀ A ∈ Ω.abs, ∀ τ, (k₀, τ) ∉ absInKeys A ++ ectx.inWiresOf A.id ++ absOutKeys A ++ ectx.outWiresOf A.id) :
    let sr' := SlotResMap.setWirePin env ctx bridge w.opaqueSpec γt slotRes k₀ pins orig? ℓ_outer shrPool subTk tk
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ⌜∃ w' : CharonSlotResWit env ctx bridge L γt sr',
        w'.loanOrig? = w.loanOrig? ∧ w'.placePin k₀ = pins ∧ w'.wireOrig? k₀ = orig? ∧
        w'.wireOuterLoanOf k₀ = ℓ_outer ∧
        (∀ k, k ≠ k₀ → w'.placePin k = w.placePin k ∧ w'.wireOrig? k = w.wireOrig? k ∧
          w'.wireOuterLoanOf k = w.wireOuterLoanOf k)⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt sr' U ectx edges F_abs Ω env_exec := by
  intro sr'; let w' := w.setWirePin k₀ pins orig? ℓ_outer shrPool subTk tk
  unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, _, hfr, hio, hwire_u, hret_u⟩, Hlist⟩
  isplitr
  · ipureintro; exact ⟨w', rfl, by dsimp only [w', CharonSlotResWit.setWirePin]; simp [hwk],
      by dsimp only [w', CharonSlotResWit.setWirePin]; simp [hwk], by dsimp only [w', CharonSlotResWit.setWirePin]; simp [hwk],
      fun k hne => by dsimp only [w', CharonSlotResWit.setWirePin]; simp [hne]⟩
  isplitr
  · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh, hmut, w'.slotResEraseCoherent hEnv U (· ∈ Ω.allLoans), hfr, hio, hwire_u, hret_u⟩
  iapply (oss_bigSepL_mono_mem fun A hA =>
    (OwnAbsDagEntry_congr_slotRes (slotRes₁ := slotRes) (slotRes₂ := sr') fun p hp a => by
      have hne : p.1 ≠ k₀ := fun hEq => hfr_k A hA p.2 (by rw [← hEq]; exact hp)
      have hsr_eq : slotRes p.1 p.2 a = sr' p.1 p.2 a := by dsimp only [sr', SlotResMap.setWirePin]; simp [hne]
      rw [hsr_eq]; exact .rfl).1)
  iexact Hlist

private noncomputable def ossInvSlotResMap {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (loanMap : LLBC.Loan → Option LLBC.Loan)
    (sw : LLBC.Loan → LLBC.Loan) : SlotResMap ctx GF := fun k τ a =>
  match k with
  | .edge _ _ _ => iprop(emp)
  | .proj σ r => slotRes (.proj σ r) τ a
  | .loan k => match loanMap k with | some k₀ => slotRes (.loan k₀) τ a | none => iprop(emp)
  | .loanInner o' r =>
    match ossInvLoan sw o' with
    | some o => slotRes (.loanInner o r) τ a
    | none => OwnWireSlotRes env ctx bridge opaqueSpec γt (fun _ => []) (fun _ _ _ _ => iprop(emp)) (fun _ _ => iprop(emp)) 0 none [] τ a
  | .outerToPipe o' r => match ossInvLoan sw o' with | some o => slotRes (.outerToPipe o r) τ a | none => iprop(emp)

private noncomputable def ossInvSlotResWit {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L L' : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes)
    (loanMap : LLBC.Loan → Option LLBC.Loan) (sw renLoan : LLBC.Loan → LLBC.Loan)
    (supp' : List LLBC.Loan)
    (hsupp' : ∀ k k₀, loanMap k = some k₀ → w.loanResKind k₀ ≠ .none →
      k ∈ supp' ∧ ∀ ℓ_in ty_mr pt, w.loanResKind k₀ = .nestedShell ℓ_in ty_mr pt → renLoan ℓ_in ∈ supp')
    (hL_map : ∀ k k₀, loanMap k = some k₀ → L' k = L k₀)
    (hL_ren : ∀ k k₀ ℓ_in ty_mr pt, loanMap k = some k₀ →
      w.loanResKind k₀ = .nestedShell ℓ_in ty_mr pt → L' (renLoan ℓ_in) = L ℓ_in) :
    CharonSlotResWit env ctx bridge L' γt
      (ossInvSlotResMap env ctx bridge w.opaqueSpec γt slotRes loanMap sw) where
  placePin := fun | .loanInner o' r => (match ossInvLoan sw o' with | some o => w.placePin (.loanInner o r) | none => []) | k => w.placePin k
  wireOrig? := fun | .loanInner o' r => (match ossInvLoan sw o' with | some o => w.wireOrig? (.loanInner o r) | none => none) | k => w.wireOrig? k
  loanOrig? := fun k => (loanMap k).bind w.loanOrig?
  loanResKind := fun k => match loanMap k with | some k₀ => (w.loanResKind k₀).mapLoan renLoan | none => .none
  loanSupp := supp'
  loanSuppComplete := fun k hne => by
    cases hlm : loanMap k with
    | none => simp [hlm] at hne
    | some k₀ =>
      simp only [hlm] at hne ⊢
      have hw_ne : w.loanResKind k₀ ≠ .none := fun h0 => hne (by simp [h0, CharonLoanResKind.mapLoan])
      have ⟨hs1, hs2⟩ := hsupp' k k₀ hlm hw_ne
      refine ⟨hs1, fun ℓ_in ty_mr pt hk => ?_⟩
      cases hwk : w.loanResKind k₀ with
      | none | full _ => simp [hwk, CharonLoanResKind.mapLoan] at hk
      | nestedShell ℓ₀ ty₀ pt₀ =>
        simp only [hwk, CharonLoanResKind.mapLoan] at hk
        obtain ⟨rfl, _, _⟩ := CharonLoanResKind.nestedShell.inj hk
        exact hs2 ℓ₀ ty₀ pt₀ hwk
  wireOuterLoanOf := fun | .loanInner o' r => (match ossInvLoan sw o' with | some o => w.wireOuterLoanOf (.loanInner o r) | none => 0) | k => w.wireOuterLoanOf k
  opaqueSpec := w.opaqueSpec
  shrPoolOf := fun
    | .loan k => (match loanMap k with | some k₀ => w.shrPoolOf (.loan k₀) | none => (fun _ => []))
    | .loanInner o' r => (match ossInvLoan sw o' with | some o => w.shrPoolOf (.loanInner o r) | none => (fun _ => []))
    | k => w.shrPoolOf k
  subTicketOf := fun | .loanInner o' r => (match ossInvLoan sw o' with | some o => w.subTicketOf (.loanInner o r) | none => (fun _ _ _ _ => iprop(emp))) | k => w.subTicketOf k
  ticketOf := fun | .loanInner o' r => (match ossInvLoan sw o' with | some o => w.ticketOf (.loanInner o r) | none => (fun _ _ => iprop(emp))) | k => w.ticketOf k
  loanTicketOf := fun k => match loanMap k with | some k₀ => w.loanTicketOf k₀ | none => (fun _ _ _ _ => iprop(emp))
  edge_emp := fun _ _ _ _ _ => ⟨.rfl, .rfl⟩
  loan_some_emp := fun k τ H hr a => by
    dsimp only [ossInvSlotResMap]; cases loanMap k with | none => exact ⟨.rfl, .rfl⟩ | some k₀ => exact w.loan_some_emp k₀ τ H hr a
  loan_none_equiv := fun k τ a hnone hns => by
    dsimp only [ossInvSlotResMap]
    cases hlm : loanMap k with
    | none => simp [CharonLoanResKind.interp]
    | some k₀ =>
      dsimp only
      have h0 := w.loan_none_equiv k₀ τ a hnone hns
      rw [← CharonLoanResKind.interp_congr_L env ctx bridge w.opaqueSpec γt
        (w.shrPoolOf (.loan k₀)) (w.loanTicketOf k₀) (L₁ := L) (L₂ := L')
        (ℓ₁ := k₀) (ℓ₂ := k) (kind := w.loanResKind k₀) (ren := renLoan) τ a
        (fun _ _ => (hL_map k k₀ hlm).symm)
        (fun ℓ_in ty_mr pt hk => ⟨(hL_map k k₀ hlm).symm, (hL_ren k k₀ ℓ_in ty_mr pt hlm hk).symm⟩)]
      exact h0
  loan_slice_emp := fun k τ a hnone hs => by
    dsimp only [ossInvSlotResMap]; cases loanMap k with | none => exact ⟨.rfl, .rfl⟩ | some k₀ => exact w.loan_slice_emp k₀ τ a hnone hs
  wire_equiv := fun o' r τ a => by
    dsimp only [ossInvSlotResMap]
    cases ossInvLoan sw o' with
    | none => exact ⟨.rfl, .rfl⟩
    | some o => exact w.wire_equiv o r τ a
  proj_equiv := w.proj_equiv
  outerToPipe_erased := fun o' r τ₁ τ₂ her a₁ => by
    dsimp only [ossInvSlotResMap]
    cases ossInvLoan sw o' with
    | none => exact .rfl
    | some o => exact w.outerToPipe_erased o r τ₁ τ₂ her a₁

private theorem oss_dagEntries_congr_invMap {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes slotRes₁ : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx ectx' : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {F_abs : AbsId → List AbsEntryFrac} {env_exec : SymExecEnv ctx}
    {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc}
    {loanMap : LLBC.Loan → Option LLBC.Loan} {sw : LLBC.Loan → LLBC.Loan}
    (hsw_inj : Function.Injective sw)
    (hproj₁ : ∀ σ r, slotRes₁ (.proj σ r) = slotRes (.proj σ r))
    (hwire₁ : ∀ o r, slotRes₁ (.loanInner (sw o) r) = slotRes (.loanInner o r) ∧
      slotRes₁ (.outerToPipe (sw o) r) = slotRes (.outerToPipe o r))
    (hectx_eq : ∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
      ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
      ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
      ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ)))
    {absList : List RegionAbs}
    (hloan_abs : ∀ A ∈ absList, ∀ ℓ, A.containsLoan ℓ = true → ∀ τ a,
      slotRes₁ (.loan ℓ) τ a = ossInvSlotResMap env ctx bridge opaqueSpec γt slotRes loanMap sw (.loan ℓ) τ a) :
    ([∗list] A ∈ absList, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₁ U ectx' env_exec edges A (F_abs A.id)) ⊢@{IProp GF}
      ([∗list] A ∈ absList, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt
        (ossInvSlotResMap env ctx bridge opaqueSpec γt slotRes loanMap sw) U ectx' env_exec edges A (F_abs A.id)) := by
  refine oss_bigSepL_mono_mem fun A hA => (OwnAbsDagEntry_congr_slotRes fun p hp a => ?_).1
  have heq_p : slotRes₁ p.1 p.2 a = ossInvSlotResMap env ctx bridge opaqueSpec γt slotRes loanMap sw p.1 p.2 a := by
    simp only [List.mem_append] at hp; rcases hp with ((hp1 | hp2) | hp3) | hp4
    · rcases oss_absKeys_shape A p (List.mem_append_left _ hp1) with ⟨ℓ, hk, hcl⟩ | ⟨σ, r, hk⟩
      · rw [hk]; exact hloan_abs A hA ℓ hcl p.2 a
      · rw [hk]; exact congrFun (congrFun (hproj₁ σ r) p.2) a
    · simp only [EdgeResCtx.inWiresOf, (hectx_eq A.id).1, (hectx_eq A.id).2.2.1, List.mem_append, List.mem_map] at hp2
      rcases hp2 with ⟨_, ⟨⟨o, r, τ⟩, _, rfl⟩, rfl⟩ | ⟨_, ⟨⟨o, r, τ⟩, _, rfl⟩, rfl⟩ <;>
        (dsimp only [ossInvSlotResMap]; rw [ossInvLoan_apply hsw_inj o])
      · exact congrFun (congrFun (hwire₁ o r).1 τ) a
      · exact congrFun (congrFun (hwire₁ o r).2 τ) a
    · rcases oss_absKeys_shape A p (List.mem_append_right _ hp3) with ⟨ℓ, hk, hcl⟩ | ⟨σ, r, hk⟩
      · rw [hk]; exact hloan_abs A hA ℓ hcl p.2 a
      · rw [hk]; exact congrFun (congrFun (hproj₁ σ r) p.2) a
    · simp only [EdgeResCtx.outWiresOf, (hectx_eq A.id).2.1, (hectx_eq A.id).2.2.2, List.mem_append, List.mem_map] at hp4
      rcases hp4 with ⟨_, ⟨⟨o, r, τ⟩, _, rfl⟩, rfl⟩ | ⟨_, ⟨⟨o, r, τ⟩, _, rfl⟩, rfl⟩ <;>
        (dsimp only [ossInvSlotResMap]; rw [ossInvLoan_apply hsw_inj o])
      · exact congrFun (congrFun (hwire₁ o r).1 τ) a
      · exact congrFun (congrFun (hwire₁ o r).2 τ) a
  rw [heq_p]; exact .rfl

/-- `CharonSlotResWit`-preserving wrapper around `InterpAbsDag_mintFreshLoan`. -/
theorem InterpAbsDag_mintFreshLoan_wit {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ∃ (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF),
        ⌜(∀ ℓ, slotRes' (.loan ℓ) = slotRes (.loan ℓ)) ∧
         (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧
         (let env' := env_exec.mintFreshLoan liveLoans ℓ_fresh
          env'.innerOrigin ℓ_fresh = ℓ_fresh ∧ ℓ_fresh ∈ env'.usedOrigins ∧
          (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
          (∀ x ∈ liveLoans, x ≠ ℓ_fresh → env'.innerOrigin x ≠ ℓ_fresh) ∧
          (∀ x, x ≠ ℓ_fresh → env_exec.innerOrigin x ≠ ℓ_fresh → env'.innerOrigin x = env_exec.innerOrigin x)) ∧
         (∀ A ∈ Ω.abs,
           (∀ r τ, (ℓ_fresh, r, τ) ∉ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id) ∧
           (∀ r, .loanInner ℓ_fresh r ∉ ectx'.retiredWires A.id) ∧ (∀ r, .outerToPipe ℓ_fresh r ∉ ectx'.retiredWires A.id) ∧
           (∀ o ∈ env_exec.usedOrigins, o ≠ ℓ_fresh →
             ((∀ r τ, (o, r, τ) ∉ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id) →
               ∀ r τ, (o, r, τ) ∉ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id) ∧
             ((∀ r, .loanInner o r ∉ ectx.retiredWires A.id) → ∀ r, .loanInner o r ∉ ectx'.retiredWires A.id) ∧
             ((∀ r, .outerToPipe o r ∉ ectx.retiredWires A.id) → ∀ r, .outerToPipe o r ∉ ectx'.retiredWires A.id))) ∧
         (∃ (sw : LLBC.Loan → LLBC.Loan) (w' : CharonSlotResWit env ctx bridge L γt slotRes'),
           Function.Injective sw ∧
           (∀ x ∈ Ω.allLoans, x ≠ ℓ_fresh → sw (env_exec.innerOrigin x) = (env_exec.mintFreshLoan liveLoans ℓ_fresh).innerOrigin x) ∧
           (∀ o r, slotRes' (.loanInner (sw o) r) = slotRes (.loanInner o r) ∧
             slotRes' (.outerToPipe (sw o) r) = slotRes (.outerToPipe o r)) ∧
           (∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
           w'.loanOrig? = w.loanOrig? ∧
           w'.loanResKind = w.loanResKind ∧
           (∀ σ r, w'.placePin (.proj σ r) = w.placePin (.proj σ r) ∧
             w'.wireOrig? (.proj σ r) = w.wireOrig? (.proj σ r) ∧
             w'.wireOuterLoanOf (.proj σ r) = w.wireOuterLoanOf (.proj σ r)) ∧
           (∀ o r, w'.placePin (.loanInner (sw o) r) = w.placePin (.loanInner o r) ∧
             w'.wireOrig? (.loanInner (sw o) r) = w.wireOrig? (.loanInner o r) ∧
             w'.wireOuterLoanOf (.loanInner (sw o) r) = w.wireOuterLoanOf (.loanInner o r))) ∧
          ectx'.edgeRes = ectx.edgeRes ∧ ectx'.consumers = ectx.consumers ∧
          (ectx.spWireInv ⊢@{IProp GF} ectx'.spWireInv)⌝ ∗
        InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' edges F_abs Ω
          (env_exec.mintFreshLoan liveLoans ℓ_fresh) := by
  refine (InterpAbsDag_mintFreshLoan liveLoans ℓ_fresh).trans ?_
  iintro ⟨%slotRes₁, %ectx', %⟨hloan₁, hproj₁, _, hio_post, habs_post, ⟨sw, hsw_inj, hsw_io, hwire₁, hectx_eq⟩, hedge_eq, hcons_eq, hsp⟩, Hdag₁⟩
  let slotRes' := ossInvSlotResMap env ctx bridge w.opaqueSpec γt slotRes some sw
  let w' : CharonSlotResWit env ctx bridge L γt slotRes' := ossInvSlotResWit w some sw id w.loanSupp
    (fun k _ h hne => by cases h; exact w.loanSuppComplete k hne)
    (fun _ _ h => congrArg L (Option.some.inj h))
    (fun _ _ _ _ _ _ _ => rfl)
  iexists slotRes', ectx'; irevert Hdag₁; unfold InterpAbsDag
  iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, _, hfr, hio, hwire_u, hret_u⟩, Hlist⟩
  isplitr
  · ipureintro
    refine ⟨fun _ => rfl, fun _ _ => rfl, hio_post, habs_post,
      ⟨sw, w', hsw_inj, hsw_io, fun o r => ?_, hectx_eq, rfl,
        by funext ℓ; dsimp only [w', ossInvSlotResWit]; simp,
        fun _ _ => ⟨rfl, rfl, rfl⟩, fun o r => ?_⟩,
      hedge_eq, hcons_eq, hsp⟩
    · exact ⟨funext fun τ => funext fun a => by dsimp only [slotRes', ossInvSlotResMap]; rw [ossInvLoan_apply hsw_inj o],
        funext fun τ => funext fun a => by dsimp only [slotRes', ossInvSlotResMap]; rw [ossInvLoan_apply hsw_inj o]⟩
    · dsimp only [w', ossInvSlotResWit]; rw [ossInvLoan_apply hsw_inj o]; exact ⟨rfl, rfl, rfl⟩
  isplitr
  · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh, hmut, w'.slotResEraseCoherent hEnv U (· ∈ Ω.allLoans), hfr, hio, hwire_u, hret_u⟩
  iapply (oss_dagEntries_congr_invMap (opaqueSpec := w.opaqueSpec) (loanMap := some)
    hsw_inj hproj₁ hwire₁ hectx_eq fun _ _ ℓ _ τ a => congrFun (congrFun (hloan₁ ℓ) τ) a)
  iexact Hlist

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_substLoan_abs_containsLoan_rev {ℓ_new ℓ_old ℓ : LLBC.Loan} {A : RegionAbs}
    (hcl : (A.substLoan ℓ_new ℓ_old).containsLoan ℓ = true) :
    ∃ ℓ₀, A.containsLoan ℓ₀ = true ∧ ℓ = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
  have hval : ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).containsLoan ℓ = true →
      ∃ ℓ₀, v.containsLoan ℓ₀ = true ∧ ℓ = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
    intro v; induction v using SymVal.ind with
    | loanMut ℓ₀ _ | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
      intro h; simp only [SymVal.substLoan, SymVal.containsLoan] at h; exact ⟨ℓ₀, by simp [SymVal.containsLoan], beq_iff_eq.mp h⟩
    | borrowMut ℓ₀ _ ih | loanShr ℓ₀ _ ih =>
      intro h; simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_true] at h
      rcases h with heq | hs
      · exact ⟨ℓ₀, by simp [SymVal.containsLoan], beq_iff_eq.mp heq⟩
      · obtain ⟨ℓ₁, h1, he⟩ := ih hs; exact ⟨ℓ₁, by simp [SymVal.containsLoan, h1], he⟩
    | box _ ih =>
      intro h; obtain ⟨ℓ₀, h0, he⟩ := ih (by simpa [SymVal.substLoan, SymVal.containsLoan] using h)
      exact ⟨ℓ₀, by simpa [SymVal.containsLoan] using h0, he⟩
    | tuple _ ih | variant _ _ _ _ ih | array _ _ ih | slice _ _ ih =>
      intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsLoan,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h
      rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩; obtain ⟨ℓ₀, h0, he⟩ := ih f hf hc
      exact ⟨ℓ₀, by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h0⟩, he⟩
    | _ => intro h; simp [SymVal.substLoan, SymVal.containsLoan] at h
  simp only [RegionAbs.containsLoan, RegionAbs.substLoan, List.any_eq_true, List.mem_map] at hcl
  rcases hcl with ⟨_, ⟨e, he, rfl⟩, hce⟩
  cases e with
  | loanMut ℓ₀ _ | borrowShr ℓ₀ _ =>
    simp only [AbsProjEntry.substLoan, AbsProjEntry.containsLoan] at hce
    exact ⟨ℓ₀, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan]⟩, beq_iff_eq.mp hce⟩
  | borrowMut ℓ₀ v | loanShr ℓ₀ v =>
    simp only [AbsProjEntry.substLoan, AbsProjEntry.containsLoan, Bool.or_eq_true] at hce
    rcases hce with heq | hv
    · exact ⟨ℓ₀, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan]⟩, beq_iff_eq.mp heq⟩
    · obtain ⟨ℓ₁, h1, heq⟩ := hval v hv
      exact ⟨ℓ₁, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan, h1]⟩, heq⟩
  | _ => simp [AbsProjEntry.substLoan, AbsProjEntry.containsLoan] at hce

/-- `CharonSlotResWit`-preserving wrapper around `InterpAbsDag_renameLoanKey`. -/
theorem InterpAbsDag_renameLoanKey_wit {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (w : CharonSlotResWit env ctx bridge L γt slotRes)
    (liveLoans : List LLBC.Loan) (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new) (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hnot_static : Ω.getStaticLoan? ℓ_old = none)
    (hno_sh_new : ∀ ℓ ty_mr pt, w.loanResKind ℓ ≠ .nestedShell ℓ_new ty_mr pt) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ∃ (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF) (sw_tot : LLBC.Loan → LLBC.Loan),
        ⌜let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
         Function.Injective sw_tot ∧
         (∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan (ren ℓ)) = slotRes (.loan ℓ)) ∧
         (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧
         (∀ o r, slotRes' (.loanInner (sw_tot o) r) = slotRes (.loanInner o r) ∧
           slotRes' (.outerToPipe (sw_tot o) r) = slotRes (.outerToPipe o r)) ∧
         (∀ x ∈ Ω.allLoans, sw_tot (env_exec.innerOrigin x) =
           (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old).innerOrigin (ren x)) ∧
         (∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
           ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
           ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
           ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw_tot o, r, τ))) ∧
         (∃ w' : CharonSlotResWit env ctx bridge L' γt slotRes',
           (∀ ℓ, ℓ ≠ ℓ_new → w'.loanOrig? (ren ℓ) = w.loanOrig? ℓ) ∧
           (∀ σ r, w'.placePin (.proj σ r) = w.placePin (.proj σ r) ∧
             w'.wireOrig? (.proj σ r) = w.wireOrig? (.proj σ r) ∧
             w'.wireOuterLoanOf (.proj σ r) = w.wireOuterLoanOf (.proj σ r)) ∧
           (∀ o r, w'.placePin (.loanInner (sw_tot o) r) = w.placePin (.loanInner o r) ∧
             w'.wireOrig? (.loanInner (sw_tot o) r) = w.wireOrig? (.loanInner o r) ∧
             w'.wireOuterLoanOf (.loanInner (sw_tot o) r) = w.wireOuterLoanOf (.loanInner o r)) ∧
           (∀ ℓ, ℓ ≠ ℓ_new → w'.loanResKind (ren ℓ) = (w.loanResKind ℓ).mapLoan ren)) ∧
          ectx'.edgeRes = ectx.edgeRes ∧ ectx'.consumers = ectx.consumers⌝ ∗
        InterpAbsDag env ctx bridge MSpecs L' Γ Γ_symB S γt slotRes' U ectx' edges F_abs
          (Ω.substLoan ℓ_new ℓ_old) (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old) := by
  refine (InterpAbsDag_renameLoanKey liveLoans ℓ_new ℓ_old hfresh hL_new hL_ne hnot_static).trans ?_
  iintro ⟨%slotRes₁, %ectx', %sw_tot, %⟨hsw_inj, hloan₁, hproj₁, _, hwire₁, hio_tot, hectx_eq, hedge_eq, hcons_eq⟩, Hdag₁⟩
  let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
  let loanMap : LLBC.Loan → Option LLBC.Loan := fun k => if k == ℓ_new then some ℓ_old else if k == ℓ_old then none else some k
  let slotRes' := ossInvSlotResMap env ctx bridge w.opaqueSpec γt slotRes loanMap sw_tot
  let w' : CharonSlotResWit env ctx bridge L' γt slotRes' :=
    ossInvSlotResWit w loanMap sw_tot ren (ℓ_new :: w.loanSupp.map ren)
      (fun k k₀ hlm hw_ne => by
        have ⟨hm1, hm2⟩ := w.loanSuppComplete k₀ hw_ne
        dsimp only [loanMap] at hlm
        refine ⟨?_, fun ℓ_in ty_mr pt hk => .tail _ (List.mem_map_of_mem (hm2 ℓ_in ty_mr pt hk))⟩
        by_cases hn : k = ℓ_new
        · subst hn; exact .head _
        · simp only [beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte] at hlm
          by_cases ho : k = ℓ_old
          · subst ho; simp at hlm
          · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlm
            subst hlm
            have hren_k : ren k = k := by simp [ren, ho]
            exact .tail _ (hren_k ▸ List.mem_map_of_mem hm1))
      (fun k k₀ hlm => by
        dsimp only [loanMap] at hlm
        by_cases hn : k = ℓ_new
        · subst hn; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlm; subst hlm; exact hL_new
        · simp only [beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte] at hlm
          by_cases ho : k = ℓ_old
          · subst ho; simp at hlm
          · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlm
            subst hlm; exact hL_ne _ hn)
      (fun k k₀ ℓ_in ty_mr pt _ hwk => by
        have hne_in : ℓ_in ≠ ℓ_new := fun heq => hno_sh_new k₀ ty_mr pt (heq ▸ hwk)
        dsimp only [ren]; exact osib_substLoan_loan_eq hL_new hL_ne hne_in)
  iexists slotRes', ectx', sw_tot; irevert Hdag₁; unfold InterpAbsDag
  iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, _, hfr, hio, hwire_u, hret_u⟩, Hlist⟩
  isplitr
  · ipureintro; intro ren₀
    refine ⟨hsw_inj, fun ℓ hne => ?_, fun _ _ => rfl, fun o r => ?_, hio_tot, hectx_eq,
      ⟨w', fun ℓ hne => ?_, fun _ _ => ⟨rfl, rfl, rfl⟩, fun o r => ?_, fun ℓ hne => ?_⟩, hedge_eq, hcons_eq⟩
    · funext τ a; dsimp only [slotRes', ossInvSlotResMap, loanMap, ren₀]
      by_cases ho : ℓ = ℓ_old
      · subst ho; simp
      · simp [beq_false_of_ne ho, beq_false_of_ne hne]
    · exact ⟨funext fun τ => funext fun a => by dsimp only [slotRes', ossInvSlotResMap]; rw [ossInvLoan_apply hsw_inj o],
        funext fun τ => funext fun a => by dsimp only [slotRes', ossInvSlotResMap]; rw [ossInvLoan_apply hsw_inj o]⟩
    · dsimp only [w', ossInvSlotResWit, loanMap, ren₀]
      by_cases ho : ℓ = ℓ_old
      · subst ho; simp
      · simp [beq_false_of_ne ho, beq_false_of_ne hne]
    · dsimp only [w', ossInvSlotResWit]; rw [ossInvLoan_apply hsw_inj o]; exact ⟨rfl, rfl, rfl⟩
    · dsimp only [w', ossInvSlotResWit, loanMap, ren₀, ren]
      by_cases ho : ℓ = ℓ_old
      · subst ho; simp
      · simp [beq_false_of_ne ho, beq_false_of_ne hne]
  isplitr
  · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh, hmut,
      w'.slotResEraseCoherent hEnv U (· ∈ (Ω.substLoan ℓ_new ℓ_old).allLoans), hfr, hio, hwire_u, hret_u⟩
  iapply (oss_dagEntries_congr_invMap (opaqueSpec := w.opaqueSpec) (loanMap := loanMap)
    hsw_inj hproj₁ hwire₁ hectx_eq fun A' hA' ℓ hcl τ a => by
    simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A₀, hA₀, rfl⟩
    obtain ⟨ℓ₀, hcl₀, rfl⟩ := oss_substLoan_abs_containsLoan_rev hcl
    have hne₀ : ℓ₀ ≠ ℓ_new := fun h => hfresh (Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, h ▸ hcl₀⟩)))
    rw [congrFun (congrFun (hloan₁ ℓ₀ (Or.inl hne₀)) τ) a]; dsimp only [ossInvSlotResMap, loanMap]
    by_cases ho : ℓ₀ = ℓ_old
    · subst ho; simp
    · simp [beq_false_of_ne ho, beq_false_of_ne hne₀])
  iexact Hlist

/-- `CharonSlotResWit`-preserving wrapper around `InterpAbsDag_renameSymBKey`. -/
theorem InterpAbsDag_renameSymBKey_wit {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new) :
    let sr' := slotRes.precomp (BackSlotKey.swapSym σ_new σ_old)
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ⌜∃ w' : CharonSlotResWit env ctx bridge L γt sr',
        w'.loanOrig? = w.loanOrig? ∧
        (∀ o r, w'.placePin (.loanInner o r) = w.placePin (.loanInner o r)) ∧
        (∀ σ r, w'.placePin (.proj σ r) = w.placePin ((BackSlotKey.proj σ r).swapSym σ_new σ_old)) ∧
        w'.loanResKind = w.loanResKind⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt sr' U ectx edges F_abs
        (Ω.substSymB σ_new σ_old) (env_exec.renameSymBKey σ_new σ_old) := by
  intro sr'; refine (InterpAbsDag_renameSymBKey σ_new σ_old hfresh).trans ?_
  iintro Hdag; isplitr
  · ipureintro; exact ⟨w.swapSym σ_new σ_old, rfl, fun _ _ => rfl, fun _ _ => rfl, funext fun _ => CharonLoanResKind.mapLoan_id _⟩
  iexact Hdag

/-! ### Silent Kernel Sanity Canaries (`private example`) -/

private example (t : SymTy) : t.eraseSlotTy.eraseSlotTy = t.eraseSlotTy := oss_eraseSlotTy_idem t
private example (krate : Crate) (r : RegionVar) (elem : SymTy) : wireLeafCount krate r 1 (.array (.ref r elem .Mut) 4) = 4 := by
  unfold wireLeafCount; dsimp only; unfold wireLeafCount; simp only [beq_self_eq_true, ↓reduceIte, Nat.mul_one]
private example {krate : Crate} {fd : FunDecl} (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (hEnv : HiEnvEraseCoherent env ctx bridge) (U : LLBC.Loan → Option Nat) (activeLoan : LLBC.Loan → Prop) :
    let sr := charonDefaultSlotRes env ctx bridge OpaqueBorrowAdtSpec.empty L γt ossEmptyPins ossEmptyWireOrig? ossEmptyLoanOrig? ossEmptyShrPoolOf ossEmptySubTicketOf ossEmptyTicketOf ossEmptyLoanTicketOf (ossEmptyOuterToPipeRes ctx) ossEmptyWireOuterLoanOf
    ∃ _w : CharonSlotResWit env ctx bridge L γt sr, SlotResEraseCoherent ctx sr L U activeLoan := charonDefaultSlotRes_wit_and_coh env ctx bridge L γt hEnv U activeLoan

end CharonSlotResWitSection

/-! ## Section 3: Pure Symbolic-State, `ExtTreeMap`, `substSymB`, & Empty-Ghost Lifting Helpers -/

section SlotResPureAndEvalHelpers

variable {Eff : _root_.ITree.Effect.{0}}

theorem oss_pairwise_perm_eq {α : Type _} {R : α → α → Prop} (hasym : ∀ a b, R a b → ¬ R b a) :
    ∀ {xs ys : List α}, xs.Pairwise R → ys.Pairwise R → xs.Perm ys → xs = ys
  | [], _, _, _, hp => hp.nil_eq
  | _ :: _, [], _, _, hp => (hp.symm.nil_eq).symm
  | x :: xs, y :: ys, hpx, hpy, hp => by
    rw [List.pairwise_cons] at hpx hpy
    have hxy : x = y := by
      rcases List.mem_cons.mp (hp.subset (.head _)) with h | hmy
      · exact h
      · rcases List.mem_cons.mp (hp.symm.subset (.head _)) with h | hmx
        · exact h.symm
        · exact False.elim (hasym x y (hpx.1 y hmx) (hpy.1 x hmy))
    subst hxy; exact congrArg (x :: ·) (oss_pairwise_perm_eq hasym hpx.2 hpy.2 hp.cons_inv)

theorem oss_extTreeMap_insert_none_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (m : Std.ExtTreeMap α β cmp) {k : α} (v : β) (hnone : m[k]? = none) :
    (m.insert k v).toList.Perm ((k, v) :: m.toList) := by
  have hnotin : (k, v) ∉ m.toList := by rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, hnone]; intro h; cases h
  apply cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup (m.insert k v)) (List.nodup_cons.mpr ⟨hnotin, cntExtTreeMap_toList_nodup m⟩)
  intro ⟨k', v'⟩; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert, List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
  by_cases heq : k = k'
  · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte, hnone, Option.some.injEq, Prod.mk.injEq, _root_.true_and, reduceCtorEq, _root_.or_false]; exact ⟨Eq.symm, Eq.symm⟩
  · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h); simp [hc, Prod.mk.injEq, Ne.symm heq]

theorem oss_extTreeMap_map_toList_eq {α β γ : Type} [DecidableEq α] [DecidableEq γ]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (m : Std.ExtTreeMap α β cmp) (f : β → γ) :
    (m.map (fun _ v => f v)).toList = m.toList.map fun p => (p.1, f p.2) :=
  oss_pairwise_perm_eq (fun _ _ hlt hba => by rw [Std.OrientedCmp.gt_of_lt hlt] at hba; cases hba)
    (m.map (fun _ v => f v)).ordered_keys_toList (List.pairwise_map.mpr m.ordered_keys_toList) (cntExtTreeMap_map_toList_perm m f)

private theorem oss_extTreeMap_erase_toList_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (m : Std.ExtTreeMap α β cmp) (k : α) :
    (m.erase k).toList = m.toList.filter (fun p => !(p.1 == k)) := by
  refine oss_pairwise_perm_eq (fun _ _ hlt hba => by rw [Std.OrientedCmp.gt_of_lt hlt] at hba; cases hba)
    (m.erase k).ordered_keys_toList (m.ordered_keys_toList.filter _) ?_
  apply cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup (m.erase k)) ((cntExtTreeMap_toList_nodup m).filter _)
  intro ⟨k', v'⟩; rw [List.mem_filter, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  by_cases heq : k' = k; · subst heq; simp [Std.ReflCmp.compare_self]
  · simp [heq, Ne.symm heq]

private theorem oss_extTreeMap_insert_none_filter_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (m : Std.ExtTreeMap α β cmp) {k : α} (v : β) (hnone : m[k]? = none) :
    (m.insert k v).toList.filter (fun p => !(p.1 == k)) = m.toList := by
  rw [← oss_extTreeMap_erase_toList_eq (m.insert k v) k]; congr 1
  apply Std.ExtTreeMap.ext_getElem?; intro k'; rw [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert]
  by_cases heq : k = k'; · subst heq; simp [Std.ReflCmp.compare_self, hnone]
  · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h); simp [hc]

private theorem oss_findSome?_congr {α β : Type _} {f g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.findSome? f = xs.findSome? g
  | [], _ => rfl | x :: xs, h => by simp only [List.findSome?_cons, h x (.head _)]; cases g x with | some _ => rfl | none => exact oss_findSome?_congr fun y hy => h y (.tail _ hy)

private theorem oss_findSome?_filter_of_none {α β : Type _} (p : α → Bool) (f : α → Option β) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = false → f x = none) → xs.findSome? f = (xs.filter p).findSome? f
  | [], _ => rfl
  | x :: xs, h => by
    cases hp : p x with
    | false => rw [List.filter_cons_of_neg (by rw [hp]; decide), List.findSome?_cons, h x (.head _) hp]; exact oss_findSome?_filter_of_none p f xs fun y hy => h y (.tail _ hy)
    | true => rw [List.filter_cons_of_pos hp, List.findSome?_cons, List.findSome?_cons]; cases f x with | some _ => rfl | none => exact oss_findSome?_filter_of_none p f xs fun y hy => h y (.tail _ hy)

mutual
  private theorem oss_findLoanShrInVal?_eq_none_of_not_contains (ℓ : LLBC.Loan) (v : SymVal) (h : v.containsLoanShr ℓ = false) : findLoanShrInVal? ℓ v = none := by
    rw [findLoanShrInVal?.eq_def]; cases v with
    | loanShr ℓ' snap => simp only [SymVal.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h; simp [beq_false_of_ne h.1.symm, oss_findLoanShrInVal?_eq_none_of_not_contains ℓ snap h.2]
    | borrowMut _ inner | box inner => simp only [SymVal.containsLoanShr] at h; simp [oss_findLoanShrInVal?_eq_none_of_not_contains ℓ inner h]
    | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs => rw [SymVal.containsLoanShr] at h; simp [oss_findLoanShrInList?_eq_none_of_not_contains ℓ fs (osib_containsLoanShr_list_false h)]
    | _ => rfl
  termination_by sizeOf v

  private theorem oss_findLoanShrInList?_eq_none_of_not_contains (ℓ : LLBC.Loan) (xs : List SymVal) (h : ∀ x ∈ xs, x.containsLoanShr ℓ = false) : findLoanShrInList? ℓ xs = none := by
    rw [findLoanShrInList?.eq_def]; cases xs with | nil => rfl | cons x rest => simp [oss_findLoanShrInVal?_eq_none_of_not_contains ℓ x (h x (.head _)), oss_findLoanShrInList?_eq_none_of_not_contains ℓ rest fun y hy => h y (.tail _ hy)]
  termination_by sizeOf xs
end

private theorem oss_extract?_not_loanShr_of_not_contains {C : SymValCtx} {root snap : SymVal} {ℓ : LLBC.Loan}
    (hno : root.containsLoanShr ℓ = false) (hex : C.extract? root = some (.loanShr ℓ snap)) : False := by
  have hplug := SymValCtx.extract?_eq_some_iff.mp hex; subst hplug; clear hex
  induction C with
  | hole => simp [SymValCtx.plug, SymVal.containsLoanShr] at hno
  | box _ ih | borrowMut _ _ ih => simp only [SymValCtx.plug, SymVal.containsLoanShr] at hno; exact ih hno
  | loanShr _ _ ih => simp only [SymValCtx.plug, SymVal.containsLoanShr, Bool.or_eq_false_iff] at hno; exact ih hno.2
  | tuple _ C _ ih | variant _ _ _ _ C _ ih | array _ _ C _ ih | slice _ _ C _ ih =>
    simp only [SymValCtx.plug] at hno; rw [SymVal.containsLoanShr] at hno; exact ih (osib_containsLoanShr_list_false hno (C.plug (.loanShr ℓ snap)) (by simp))

private theorem oss_findLoanShr?_setAnon_eq {Ω : SymState} {u : LLBC.Unnamed} {v_sym : SymVal}
    (hnone : Ω.getAnon? u = none) (hno : ∀ ℓ, v_sym.containsLoanShr ℓ = false) (ℓ : LLBC.Loan) :
    findLoanShr? (Ω.setAnon u v_sym) ℓ = findLoanShr? Ω ℓ := by
  unfold findLoanShr?; have hloc : (Ω.setAnon u v_sym).locals = Ω.locals := rfl; have hgl : ∀ x, (Ω.setAnon u v_sym).getLocal? x = Ω.getLocal? x := fun _ => rfl; simp only [hloc, hgl]
  cases Ω.locals.toList.findSome? _ with
  | some _ => rfl
  | none =>
    let fa₂ : LLBC.Unnamed × SymVal → Option SymReadTarget := fun (u', _) => match (Ω.setAnon u v_sym).getAnon? u' with | some v' => (findLoanShrInVal? ℓ v').map fun C => .symHole (.anonHole u' C) | none => none
    let fa₁ : LLBC.Unnamed × SymVal → Option SymReadTarget := fun (u', _) => match Ω.getAnon? u' with | some v' => (findLoanShrInVal? ℓ v').map fun C => .symHole (.anonHole u' C) | none => none
    have han : (Ω.setAnon u v_sym).anons.toList.findSome? fa₂ = Ω.anons.toList.findSome? fa₁ := by
      rw [oss_findSome?_filter_of_none (fun p : LLBC.Unnamed × SymVal => !(p.1 == u)) fa₂ (Ω.setAnon u v_sym).anons.toList fun ⟨u', _⟩ _ hp => by
        have heq : u' = u := by simpa using hp
        subst heq; dsimp only [fa₂]
        simp [SymState.getAnon?_setAnon_self, oss_findLoanShrInVal?_eq_none_of_not_contains ℓ v_sym (hno ℓ)]]
      change ((Ω.anons.insert u v_sym).toList.filter (fun p => !(p.1 == u))).findSome? fa₂ = _
      rw [oss_extTreeMap_insert_none_filter_eq Ω.anons v_sym hnone]; refine oss_findSome?_congr fun ⟨u', v'⟩ hmem => ?_
      have hne : u ≠ u' := fun h => by subst h; have := (Ω.getAnon?_eq_some_iff_mem_toList u v').mpr hmem; rw [hnone] at this; cases this
      dsimp only [fa₂, fa₁]; simp only [SymState.getAnon?_setAnon_ne Ω v_sym hne]
    change (match (Ω.setAnon u v_sym).anons.toList.findSome? fa₂ with | some t => some t | none => _) = (match Ω.anons.toList.findSome? fa₁ with | some t => some t | none => _); rw [han]; rfl

mutual
  private theorem oss_EvalSymVal_congr_loanShr {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} {Ω₁ Ω₂ : SymState} {Γ : SymValEnv ctx}
      (hstat_eq : ∀ ℓ, Ω₂.getStaticLoan? ℓ = Ω₁.getStaticLoan? ℓ)
      (hpres : ∀ ℓ t snap, findLoanShr? Ω₁ ℓ = some t → t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ snap) → findLoanShr? Ω₂ ℓ = some t ∧ t.read? Ω₂ = some (.loanShr ℓ snap)) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ}, EvalSymVal krate opaqueAdts ctx sglob Ω₁ Γ v τ a → EvalSymVal krate opaqueAdts ctx sglob Ω₂ Γ v τ a
    | _, _, _, .bool b => .bool b | _, _, _, .uint uty n u hu => .uint uty n u hu | _, _, _, .sint ity n i hi => .sint ity n i hi | _, _, _, .char c => .char c
    | _, _, _, .fnDef hfp heq => .fnDef hfp heq | _, _, _, .boxDerefPtr heqTy heq => .boxDerefPtr heqTy heq | _, _, _, .sym hget heqTy heq => .sym hget heqTy heq
    | _, _, _, .symB hget heqTy heq => .symB hget heqTy heq | _, _, _, .symSliceAsArray hget heqTy heq => .symSliceAsArray hget heqTy heq | _, _, _, .symBSliceAsArray hget heqTy heq => .symBSliceAsArray hget heqTy heq
    | _, _, _, .box h => .box (oss_EvalSymVal_congr_loanShr hstat_eq hpres h) | _, _, _, .borrowMut h => .borrowMut (oss_EvalSymVal_congr_loanShr hstat_eq hpres h)
    | _, _, _, .borrowShrLocal hf ht hr hs => let ⟨hf₂, hr₂⟩ := hpres _ _ _ hf ht hr; .borrowShrLocal hf₂ ht hr₂ (oss_EvalSymVal_congr_loanShr hstat_eq hpres hs)
    | _, _, _, .borrowRes hf ht hr hs => let ⟨hf₂, hr₂⟩ := hpres _ _ _ hf ht hr; .borrowRes hf₂ ht hr₂ (oss_EvalSymVal_congr_loanShr hstat_eq hpres hs)
    | _, _, _, .borrowShrStatic hsglob hloan heqTy heq => .borrowShrStatic hsglob hloan heqTy heq | _, _, _, .borrowShrDynStatic hstat hnotGlob hget heqTy heq => .borrowShrDynStatic (by rw [hstat_eq]; exact hstat) hnotGlob hget heqTy heq
    | _, _, _, .loanShr h => .loanShr (oss_EvalSymVal_congr_loanShr hstat_eq hpres h) | _, _, _, .array heqTy hlen helems => .array heqTy hlen (oss_EvalSymValList_congr_loanShr hstat_eq hpres helems)
    | _, _, _, .slice heqTy helems => .slice heqTy (oss_EvalSymValList_congr_loanShr hstat_eq hpres helems) | _, _, _, .arrayAsSlice heqTy helems => .arrayAsSlice heqTy (oss_EvalSymValList_congr_loanShr hstat_eq hpres helems)
    | _, _, _, .sliceAsArray heqTy hlen helems => .sliceAsArray heqTy hlen (oss_EvalSymValList_congr_loanShr hstat_eq hpres helems) | _, _, _, .tuple htup heq ha => .tuple (oss_EvalSymValTuple_congr_loanShr hstat_eq hpres htup) heq ha
    | _, _, _, .pattern hb heq => .pattern (oss_EvalSymVal_congr_loanShr hstat_eq hpres hb) heq | _, _, _, .structAdt hf htup hp => .structAdt hf (oss_EvalSymValTuple_congr_loanShr hstat_eq hpres htup) hp
    | _, _, _, .enumAdt hf htup hp => .enumAdt hf (oss_EvalSymValTuple_congr_loanShr hstat_eq hpres htup) hp

  private theorem oss_EvalSymValList_congr_loanShr {krate : Crate} {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} {Ω₁ Ω₂ : SymState} {Γ : SymValEnv ctx}
      (hstat_eq : ∀ ℓ, Ω₂.getStaticLoan? ℓ = Ω₁.getStaticLoan? ℓ) (hpres : ∀ ℓ t snap, findLoanShr? Ω₁ ℓ = some t → t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ snap) → findLoanShr? Ω₂ ℓ = some t ∧ t.read? Ω₂ = some (.loanShr ℓ snap)) :
      ∀ {es : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)}, EvalSymValList krate opaqueAdts ctx sglob Ω₁ Γ es elemTy as' → EvalSymValList krate opaqueAdts ctx sglob Ω₂ Γ es elemTy as'
    | _, _, _, .nil elemTy => .nil elemTy | _, _, _, .cons hhd htl => .cons (oss_EvalSymVal_congr_loanShr hstat_eq hpres hhd) (oss_EvalSymValList_congr_loanShr hstat_eq hpres htl)

  private theorem oss_EvalSymValTuple_congr_loanShr {krate : Crate} {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} {Ω₁ Ω₂ : SymState} {Γ : SymValEnv ctx}
      (hstat_eq : ∀ ℓ, Ω₂.getStaticLoan? ℓ = Ω₁.getStaticLoan? ℓ) (hpres : ∀ ℓ t snap, findLoanShr? Ω₁ ℓ = some t → t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ snap) → findLoanShr? Ω₂ ℓ = some t ∧ t.read? Ω₂ = some (.loanShr ℓ snap)) :
      ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)}, EvalSymValTuple krate opaqueAdts ctx sglob Ω₁ Γ vs τs tup → EvalSymValTuple krate opaqueAdts ctx sglob Ω₂ Γ vs τs tup
    | _, _, _, .nil => .nil | _, _, _, .single ha => .single (oss_EvalSymVal_congr_loanShr hstat_eq hpres ha) | _, _, _, .cons hhd htl => .cons (oss_EvalSymVal_congr_loanShr hstat_eq hpres hhd) (oss_EvalSymValTuple_congr_loanShr hstat_eq hpres htl)
end

theorem oss_evalSymVal_setAnon_iff {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValEnv ctx} {u : LLBC.Unnamed} {v_sym : SymVal}
    (hnone : Ω.getAnon? u = none) (hno_shr : ∀ ℓ, v_sym.containsLoanShr ℓ = false) {w : SymVal} {τ : SymTy} {a : ctx.carrier τ} :
    EvalSymVal krate opaqueAdts ctx sglob (Ω.setAnon u v_sym) Γ w τ a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω Γ w τ a := by
  constructor <;> intro hev
  · refine oss_EvalSymVal_congr_loanShr (Ω₁ := Ω.setAnon u v_sym) (Ω₂ := Ω) (fun _ => rfl) (fun ℓ t snap hf ht hr => ⟨(oss_findLoanShr?_setAnon_eq hnone hno_shr ℓ).symm.trans hf, ?_⟩) hev
    cases t with
    | symHole sh => cases sh with | localHole _ _ => exact hr | anonHole u' _ =>
      by_cases hu : u = u'
      · subst hu; simp only [SymReadTarget.read?, SymHole.read?, SymState.getAnon?_setAnon_self] at hr; exact False.elim (oss_extract?_not_loanShr_of_not_contains (hno_shr ℓ) hr)
      · simpa [SymReadTarget.read?, SymHole.read?, SymState.getAnon?_setAnon_ne Ω v_sym hu] using hr
    | absHole _ _ _ => exact hr | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
  · refine oss_EvalSymVal_congr_loanShr (Ω₁ := Ω) (Ω₂ := Ω.setAnon u v_sym) (fun _ => rfl) (fun ℓ t snap hf ht hr => ⟨(oss_findLoanShr?_setAnon_eq hnone hno_shr ℓ).trans hf, ?_⟩) hev
    cases t with
    | symHole sh => cases sh with | localHole _ _ => exact hr | anonHole u' _ =>
      have hne : u ≠ u' := fun heq => by subst heq; simp [SymReadTarget.read?, SymHole.read?, hnone] at hr
      simpa [SymReadTarget.read?, SymHole.read?, SymState.getAnon?_setAnon_ne Ω v_sym hne] using hr
    | absHole _ _ _ => exact hr | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

theorem oss_containsSym_list_false {σ : SymId} {xs : List SymVal}
    (h : (xs.attach.any fun ⟨f, _⟩ => f.containsSym σ) = false) : ∀ f ∈ xs, f.containsSym σ = false := fun f hf =>
  Bool.eq_false_iff.mpr fun ht => by rw [List.any_eq_false] at h; exact absurd ht (by simpa using h ⟨f, hf⟩ (List.mem_attach _ _))

theorem oss_map_attach_substSymB (σ_new σ_old : SymId) (xs : List SymVal) :
    (xs.attach.map fun ⟨x, _⟩ => x.substSymB σ_new σ_old) = xs.map (SymVal.substSymB σ_new σ_old) :=
  oss_map_attach_eq xs (SymVal.substSymB σ_new σ_old)

private def ossReadTargetSubstSymB (σ_new σ_old : SymId) : SymReadTarget → SymReadTarget
  | .symHole (.localHole x C) => .symHole (.localHole x (C.substSymB σ_new σ_old))
  | .symHole (.anonHole u C) => .symHole (.anonHole u (C.substSymB σ_new σ_old))
  | .absHole aid idx C => .absHole aid idx (C.substSymB σ_new σ_old)
  | t => t

mutual
  private theorem oss_findLoanShrInVal?_substSymB (σ_new σ_old : SymId) (ℓ : LLBC.Loan) (v : SymVal) :
      findLoanShrInVal? ℓ (v.substSymB σ_new σ_old) = (findLoanShrInVal? ℓ v).map (SymValCtx.substSymB σ_new σ_old) := by
    rw [findLoanShrInVal?.eq_def, SymVal.substSymB.eq_def]
    cases v with
    | loanShr ℓ' snap =>
      rw [findLoanShrInVal?.eq_def]; dsimp only
      by_cases h : (ℓ' == ℓ) = true
      · simp [h, SymValCtx.substSymB]
      · simp [Bool.eq_false_iff.mpr h, oss_findLoanShrInVal?_substSymB σ_new σ_old ℓ snap, Option.map_map, Function.comp_def, SymValCtx.substSymB]
    | borrowMut _ inner | box inner =>
      rw [findLoanShrInVal?.eq_def]
      simp [oss_findLoanShrInVal?_substSymB σ_new σ_old ℓ inner, Option.map_map, Function.comp_def, SymValCtx.substSymB]
    | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
      rw [findLoanShrInVal?.eq_def]; simp only [oss_map_attach_substSymB]
      simp [oss_findLoanShrInList?_substSymB σ_new σ_old ℓ fs, Option.map_map, Function.comp_def, SymValCtx.substSymB]
    | symB _ _ => rw [findLoanShrInVal?.eq_def]; rfl
    | _ => rw [findLoanShrInVal?.eq_def]; rfl
  termination_by sizeOf v

  private theorem oss_findLoanShrInList?_substSymB (σ_new σ_old : SymId) (ℓ : LLBC.Loan) (xs : List SymVal) :
      findLoanShrInList? ℓ (xs.map (SymVal.substSymB σ_new σ_old)) =
        (findLoanShrInList? ℓ xs).map fun (pre, C, post) =>
          (pre.map (SymVal.substSymB σ_new σ_old), C.substSymB σ_new σ_old, post.map (SymVal.substSymB σ_new σ_old)) := by
    rw [findLoanShrInList?.eq_def]
    cases xs with
    | nil => rw [findLoanShrInList?.eq_def]; rfl
    | cons x rest =>
      rw [findLoanShrInList?.eq_def]; simp only [List.map_cons, oss_findLoanShrInVal?_substSymB σ_new σ_old ℓ x]
      cases findLoanShrInVal? ℓ x with
      | some _ => rfl
      | none => simp [oss_findLoanShrInList?_substSymB σ_new σ_old ℓ rest, Option.map_map, Function.comp_def]
  termination_by sizeOf xs
end

private theorem oss_findLoanShr?_substSymB (σ_new σ_old : SymId) (Ω : SymState) (ℓ : LLBC.Loan) :
    findLoanShr? (Ω.substSymB σ_new σ_old) ℓ = (findLoanShr? Ω ℓ).map (ossReadTargetSubstSymB σ_new σ_old) := by
  have hfm : ∀ {α α' β β' : Type _} (xs : List α) (g : α → α') (f₁ : α → Option β) (f₂ : α' → Option β') (h : β → β'),
      (∀ x ∈ xs, f₂ (g x) = (f₁ x).map h) → (xs.map g).findSome? f₂ = (xs.findSome? f₁).map h := by
    intro _ _ _ _ xs g f₁ f₂ h hfg; induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.findSome?_cons]; rw [hfg x (.head _)]
      cases f₁ x with | some _ => rfl | none => exact ih fun y hy => hfg y (.tail _ hy)
  have hmatch : ∀ {o₁ o₂ r₁ r₂ : Option SymReadTarget},
      o₂ = o₁.map (ossReadTargetSubstSymB σ_new σ_old) →
      r₂ = r₁.map (ossReadTargetSubstSymB σ_new σ_old) →
      (match o₂ with | some t => some t | none => r₂) =
        (match o₁ with | some t => some t | none => r₁).map (ossReadTargetSubstSymB σ_new σ_old) := by
    intro o₁ _ _ _ ho hr; subst ho hr; cases o₁ <;> rfl
  have hloc_map : (Ω.substSymB σ_new σ_old).locals = Ω.locals.map (fun _ s => s.substSymB σ_new σ_old) := rfl
  have han_map : (Ω.substSymB σ_new σ_old).anons = Ω.anons.map (fun _ v => v.substSymB σ_new σ_old) := rfl
  have habs_map : (Ω.substSymB σ_new σ_old).abs = Ω.abs.map (RegionAbs.substSymB σ_new σ_old) := rfl
  unfold findLoanShr?
  refine hmatch ?_ (hmatch ?_ (hmatch ?_ ?_))
  · rw [hloc_map, oss_extTreeMap_map_toList_eq Ω.locals (LocalSlot.substSymB σ_new σ_old)]
    apply hfm; intro ⟨x, _⟩ _
    simp only [SymState.substSymB_getLocal?]
    cases Ω.getLocal? x with
    | none => rfl
    | some s => cases s with | dead _ => rfl | live v => simp [LocalSlot.substSymB, oss_findLoanShrInVal?_substSymB, Option.map_map, Function.comp_def, ossReadTargetSubstSymB]
  · rw [han_map, oss_extTreeMap_map_toList_eq Ω.anons (SymVal.substSymB σ_new σ_old)]
    apply hfm; intro ⟨u, _⟩ _
    simp only [SymState.substSymB_getAnon?]
    cases Ω.getAnon? u with
    | none => rfl
    | some v => simp [oss_findLoanShrInVal?_substSymB, Option.map_map, Function.comp_def, ossReadTargetSubstSymB]
  · rw [habs_map]; apply hfm; intro A _
    have hid : (A.substSymB σ_new σ_old).id = A.id := rfl
    rw [hid, SymState.findAbs?_substSymB]
    cases Ω.findAbs? A.id with
    | none => rfl
    | some A' =>
      dsimp only [RegionAbs.substSymB, Option.map_some]; generalize A'.entries = es; generalize (0 : Nat) = idx
      induction es generalizing idx with
      | nil => rfl
      | cons e rest ih =>
        cases e with
        | loanMut _ _ | borrowShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => exact ih (idx + 1)
        | borrowMut ℓ₀ v₀ =>
          rw [List.map_cons]
          conv => lhs; arg 2; whnf
          conv => rhs; arg 2; arg 2; whnf
          dsimp only [AbsProjEntry.substSymB, AbsProjEntry.val?, Option.bind]
          have h_eq := oss_findLoanShrInVal?_substSymB σ_new σ_old ℓ (.borrowMut ℓ₀ v₀)
          rw [SymVal.substSymB.eq_def] at h_eq
          rw [h_eq]
          cases findLoanShrInVal? ℓ (.borrowMut ℓ₀ v₀) with | some _ => rfl | none => exact ih (idx + 1)
        | loanShr ℓ₀ v₀ =>
          rw [List.map_cons]
          conv => lhs; arg 2; whnf
          conv => rhs; arg 2; arg 2; whnf
          dsimp only [AbsProjEntry.substSymB, AbsProjEntry.val?, Option.bind]
          have h_eq := oss_findLoanShrInVal?_substSymB σ_new σ_old ℓ (.loanShr ℓ₀ v₀)
          rw [SymVal.substSymB.eq_def] at h_eq
          rw [h_eq]
          cases findLoanShrInVal? ℓ (.loanShr ℓ₀ v₀) with | some _ => rfl | none => exact ih (idx + 1)
  · simp [SymState.substSymB_getStaticLoan?, Option.map_map, Function.comp_def, ossReadTargetSubstSymB]

private theorem oss_readTarget_read?_substSymB (σ_new σ_old : SymId) (Ω : SymState)
    {t : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hr : t.read? Ω = some (.loanShr ℓ snap)) :
    (ossReadTargetSubstSymB σ_new σ_old t).isHoleTarget = true ∧
      (ossReadTargetSubstSymB σ_new σ_old t).read? (Ω.substSymB σ_new σ_old) = some (.loanShr ℓ (snap.substSymB σ_new σ_old)) := by
  have hex_step : ∀ {C : SymValCtx} {root : SymVal}, C.extract? root = some (.loanShr ℓ snap) →
      (C.substSymB σ_new σ_old).extract? (root.substSymB σ_new σ_old) = some (.loanShr ℓ (snap.substSymB σ_new σ_old)) := fun hc => by
    rw [SymValCtx.extract?_eq_some_iff.mp hc, SymValCtx.substSymB_plug, SymValCtx.extract?_plug, SymVal.substSymB.eq_def]
  cases t with
  | symHole sh =>
    cases sh with
    | localHole x C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
      rename_i s; cases s <;> simp only at hr <;> try contradiction
      exact ⟨rfl, by simp [ossReadTargetSubstSymB, SymReadTarget.read?, SymHole.read?, SymState.substSymB_getLocal?, hx, LocalSlot.substSymB, hex_step hr]⟩
    | anonHole u C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      exact ⟨rfl, by simp [ossReadTargetSubstSymB, SymReadTarget.read?, SymHole.read?, SymState.substSymB_getAnon?, hu, hex_step hr]⟩
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
    have hev : (e.substSymB σ_new σ_old).val? = some (v.substSymB σ_new σ_old) := by
      cases e with
      | borrowMut ℓ₀ v₀ | loanShr ℓ₀ v₀ =>
        simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
        rw [SymVal.substSymB.eq_def]; rfl
      | _ => simp [AbsProjEntry.val?] at hv
    exact ⟨rfl, by simp [ossReadTargetSubstSymB, SymReadTarget.read?, SymState.findAbs?_substSymB, hfa, RegionAbs.substSymB, he, hev, hex_step hex]⟩
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

private theorem oss_readTarget_read?_symFresh {Ω : SymState} {σ_new : SymId}
    (hfresh : Ω.SymFresh σ_new) {t : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hr : t.read? Ω = some (.loanShr ℓ snap)) : snap.containsSym σ_new = false := by
  have hex_sub : ∀ {C : SymValCtx} {root : SymVal}, C.extract? root = some (.loanShr ℓ snap) →
      root.containsSym σ_new = false → snap.containsSym σ_new = false := by
    intro C root hc hroot; have hp := SymValCtx.extract?_eq_some_iff.mp hc; subst hp; clear hc
    induction C with
    | hole => simpa [SymValCtx.plug, SymVal.containsSym] using hroot
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih (by simpa [SymValCtx.plug, SymVal.containsSym] using hroot)
    | tuple _ C _ ih | variant _ _ _ _ C _ ih | array _ _ C _ ih | slice _ _ C _ ih =>
      simp only [SymValCtx.plug] at hroot; rw [SymVal.containsSym] at hroot
      exact ih (oss_containsSym_list_false hroot (C.plug (.loanShr ℓ snap)) (by simp))
  cases t with
  | symHole sh =>
    cases sh with
    | localHole x _ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
      rename_i s; cases s <;> simp only at hr <;> try contradiction
      exact hex_sub hr (Bool.eq_false_iff.mpr fun hc => hfresh (Or.inl ⟨x, _, hx, hc⟩))
    | anonHole u _ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      exact hex_sub hr (Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inl ⟨u, _, hu, hc⟩)))
  | absHole aid idx _ =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
    refine hex_sub hex (Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)))
    cases e with
    | borrowMut ℓ₀ v₀ | loanShr ℓ₀ v₀ =>
      simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
      simpa [AbsProjEntry.containsSym, SymVal.containsSym] using hc
    | _ => simp [AbsProjEntry.val?] at hv
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

private theorem oss_readTarget_read?_symBTy {Ω : SymState} {σ₀ : SymId} {τ₀ : SymTy}
    {t : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hr : t.read? Ω = some (.loanShr ℓ snap))
    (hs : symValContainsSymBTy σ₀ τ₀ snap) :
    SymStateContainsEnvSymBTy Ω σ₀ τ₀ := by
  have hplug : ∀ {C : SymValCtx} {v : SymVal},
      symValContainsSymBTy σ₀ τ₀ v → symValContainsSymBTy σ₀ τ₀ (C.plug v) := by
    intro C v hv; induction C with
    | hole => exact hv
    | box _ ih => exact .box ih
    | borrowMut _ _ ih => exact .borrowMut ih
    | loanShr _ _ ih => exact .loanShr ih
    | tuple _ inner _ ih => exact .tuple (f := inner.plug v) (by simp) ih
    | variant _ _ _ _ inner _ ih => exact .variant (f := inner.plug v) (by simp) ih
    | array _ _ inner _ ih => exact .array (e := inner.plug v) (by simp) ih
    | slice _ _ inner _ ih => exact .slice (e := inner.plug v) (by simp) ih
  cases t with
  | symHole sh => cases sh with
    | localHole x C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
      rename_i s; cases s <;> simp only at hr <;> try contradiction
      rename_i v; rw [SymValCtx.extract?_eq_some_iff.mp hr] at hx
      exact Or.inl ⟨x, C.plug (.loanShr ℓ snap), hx, hplug (.loanShr hs)⟩
    | anonHole u C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      rw [SymValCtx.extract?_eq_some_iff.mp hr] at hu
      exact Or.inr (Or.inl ⟨u, C.plug (.loanShr ℓ snap), hu, hplug (.loanShr hs)⟩)
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
    have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hfa
    have he_mem : e ∈ A.entries := List.mem_of_getElem? he
    have hvr : symValContainsSymBTy σ₀ τ₀ v := by rw [SymValCtx.extract?_eq_some_iff.mp hex]; exact hplug (.loanShr hs)
    cases e with
    | borrowMut ℓ' _ =>
      simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
      cases hvr with | borrowMut hvr' => exact Or.inr (Or.inr ⟨A, hA, Or.inl ⟨ℓ', _, he_mem, hvr'⟩⟩)
    | loanShr ℓ' _ =>
      simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
      cases hvr with | loanShr hvr' => exact Or.inr (Or.inr ⟨A, hA, Or.inr ⟨ℓ', _, he_mem, hvr'⟩⟩)
    | _ => simp [AbsProjEntry.val?] at hv
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

mutual
  theorem oss_EvalSymVal_substSymB {krate : Crate} {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {Γ₁ Γ₂ : SymValEnv ctx} (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new)
      (hvals_new : ∀ τ', SymStateContainsEnvSymBTy Ω σ_old τ' → Γ₂ σ_new τ' = Γ₁ σ_old τ')
      (hvals_arr : ∀ el len a', SymStateContainsEnvSymBTy Ω σ_old (.slice el) →
        Γ₁ σ_old (.array el len) = some a' → Γ₂ σ_new (.array el len) = some a')
      (hvals_ne : ∀ σ, σ ≠ σ_new → Γ₂ σ = Γ₁ σ) (hstat_vals : Γ₂.stat = Γ₁.stat) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ}, EvalSymVal krate opaqueAdts ctx sglob Ω Γ₁ v τ a →
        v.containsSym σ_new = false →
        (∀ τ₀, symValContainsSymBTy σ_old τ₀ v → SymStateContainsEnvSymBTy Ω σ_old τ₀) →
        EvalSymVal krate opaqueAdts ctx sglob (Ω.substSymB σ_new σ_old) Γ₂ (v.substSymB σ_new σ_old) τ a
    | _, _, _, .bool b, _, _ => by rw [SymVal.substSymB.eq_def]; exact .bool b
    | _, _, _, .uint uty n u hu, _, _ => by rw [SymVal.substSymB.eq_def]; exact .uint uty n u hu
    | _, _, _, .sint ity n i hi, _, _ => by rw [SymVal.substSymB.eq_def]; exact .sint ity n i hi
    | _, _, _, .char c, _, _ => by rw [SymVal.substSymB.eq_def]; exact .char c
    | _, _, _, .fnDef hfp heq, _, _ => by rw [SymVal.substSymB.eq_def]; exact .fnDef hfp heq
    | _, _, _, .boxDerefPtr heqTy heq, _, _ => by rw [SymVal.substSymB.eq_def]; exact .boxDerefPtr heqTy heq
    | _, _, _, .sym (σ := σ) hget heqTy heq, hfr, _ => by
      have hne : σ ≠ σ_new := fun h => by subst h; simp [SymVal.containsSym] at hfr
      rw [SymVal.substSymB.eq_def]; exact .sym (by rw [congrFun (hvals_ne σ hne)]; exact hget) heqTy heq
    | _, _, _, .symB (σ := σ) (τ' := τ') hget heqTy heq, hfr, hcov => by
      have hne : σ ≠ σ_new := fun h => by subst h; simp [SymVal.containsSym] at hfr
      rw [SymVal.substSymB.eq_def]; by_cases ho : σ = σ_old
      · subst ho; simp only [beq_self_eq_true, ↓reduceIte]
        exact .symB (by rw [hvals_new τ' (hcov τ' .symB)]; exact hget) heqTy heq
      · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte]
        exact .symB (by rw [congrFun (hvals_ne σ hne)]; exact hget) heqTy heq
    | _, _, _, .symSliceAsArray (σ := σ) hget heqTy heq, hfr, _ => by
      have hne : σ ≠ σ_new := fun h => by subst h; simp [SymVal.containsSym] at hfr
      rw [SymVal.substSymB.eq_def]; exact .symSliceAsArray (by rw [congrFun (hvals_ne σ hne)]; exact hget) heqTy heq
    | _, _, _, .symBSliceAsArray (σ := σ) (elemTy' := el) (len := len) hget heqTy heq, hfr, hcov => by
      have hne : σ ≠ σ_new := fun h => by subst h; simp [SymVal.containsSym] at hfr
      rw [SymVal.substSymB.eq_def]; by_cases ho : σ = σ_old
      · subst ho; simp only [beq_self_eq_true, ↓reduceIte]
        exact .symBSliceAsArray (hvals_arr el len _ (hcov (.slice el) .symB) hget) heqTy heq
      · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte]
        exact .symBSliceAsArray (by rw [congrFun (hvals_ne σ hne)]; exact hget) heqTy heq
    | _, _, _, .box hinner, hfr, hcov => by rw [SymVal.substSymB.eq_def]; exact .box (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals hinner (by simpa [SymVal.containsSym] using hfr) fun τ₀ hs => hcov τ₀ (.box hs))
    | _, _, _, .borrowMut hinner, hfr, hcov => by rw [SymVal.substSymB.eq_def]; exact .borrowMut (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals hinner (by simpa [SymVal.containsSym] using hfr) fun τ₀ hs => hcov τ₀ (.borrowMut hs))
    | _, _, _, .borrowShrLocal hfind ht hread hsnap, _, _ => by
      rw [SymVal.substSymB.eq_def]; obtain ⟨ht', hread'⟩ := oss_readTarget_read?_substSymB σ_new σ_old Ω ht hread
      exact .borrowShrLocal (by rw [oss_findLoanShr?_substSymB, hfind]; rfl) ht' hread'
        (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals hsnap
          (oss_readTarget_read?_symFresh hfresh ht hread) fun τ₀ hs => oss_readTarget_read?_symBTy ht hread hs)
    | _, _, _, .borrowRes hfind ht hread hsnap, _, _ => by
      rw [SymVal.substSymB.eq_def]; obtain ⟨ht', hread'⟩ := oss_readTarget_read?_substSymB σ_new σ_old Ω ht hread
      exact .borrowRes (by rw [oss_findLoanShr?_substSymB, hfind]; rfl) ht' hread'
        (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals hsnap
          (oss_readTarget_read?_symFresh hfresh ht hread) fun τ₀ hs => oss_readTarget_read?_symBTy ht hread hs)
    | _, _, _, .borrowShrStatic hsglob hloan heqTy heq, _, _ => by rw [SymVal.substSymB.eq_def]; exact .borrowShrStatic hsglob hloan heqTy heq
    | _, _, _, .borrowShrDynStatic hstat hnotGlob hget heqTy heq, _, _ => by rw [SymVal.substSymB.eq_def]; exact .borrowShrDynStatic (by rw [SymState.substSymB_getStaticLoan?]; exact hstat) hnotGlob (by rw [hstat_vals]; exact hget) heqTy heq
    | _, _, _, .loanShr hsnap, hfr, hcov => by rw [SymVal.substSymB.eq_def]; exact .loanShr (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals hsnap (by simpa [SymVal.containsSym] using hfr) fun τ₀ hs => hcov τ₀ (.loanShr hs))
    | _, _, _, .array heqTy hlen helems, hfr, hcov => by rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_substSymB]; exact .array heqTy (by simp [hlen]) (oss_EvalSymValList_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals helems (oss_containsSym_list_false hfr) fun e he τ₀ hs => hcov τ₀ (.array he hs))
    | _, _, _, .slice heqTy helems, hfr, hcov => by rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_substSymB]; exact .slice heqTy (oss_EvalSymValList_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals helems (oss_containsSym_list_false hfr) fun e he τ₀ hs => hcov τ₀ (.slice he hs))
    | _, _, _, .arrayAsSlice heqTy helems, hfr, hcov => by rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_substSymB]; exact .arrayAsSlice heqTy (oss_EvalSymValList_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals helems (oss_containsSym_list_false hfr) fun e he τ₀ hs => hcov τ₀ (.array he hs))
    | _, _, _, .sliceAsArray heqTy hlen helems, hfr, hcov => by rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_substSymB]; exact .sliceAsArray heqTy (by simp [hlen]) (oss_EvalSymValList_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals helems (oss_containsSym_list_false hfr) fun e he τ₀ hs => hcov τ₀ (.slice he hs))
    | _, _, _, .tuple htup heq ha, hfr, hcov => by rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_substSymB]; exact .tuple (oss_EvalSymValTuple_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals htup (oss_containsSym_list_false hfr) fun v hv τ₀ hs => hcov τ₀ (.tuple hv hs)) heq ha
    | _, _, _, .pattern hbase heq, hfr, hcov => .pattern (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals hbase hfr hcov) heq
    | _, _, _, .structAdt hfields htup hpack, hfr, hcov => by rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_substSymB]; exact .structAdt hfields (oss_EvalSymValTuple_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals htup (oss_containsSym_list_false hfr) fun v hv τ₀ hs => hcov τ₀ (.tuple hv hs)) hpack
    | _, _, _, .enumAdt hfields htup hpack, hfr, hcov => by rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_substSymB]; exact .enumAdt hfields (oss_EvalSymValTuple_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals htup (oss_containsSym_list_false hfr) fun v hv τ₀ hs => hcov τ₀ (.variant hv hs)) hpack

  theorem oss_EvalSymValList_substSymB {krate : Crate} {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new)
      (hvals_new : ∀ τ', SymStateContainsEnvSymBTy Ω σ_old τ' → Γ₂ σ_new τ' = Γ₁ σ_old τ')
      (hvals_arr : ∀ el len a', SymStateContainsEnvSymBTy Ω σ_old (.slice el) →
        Γ₁ σ_old (.array el len) = some a' → Γ₂ σ_new (.array el len) = some a')
      (hvals_ne : ∀ σ, σ ≠ σ_new → Γ₂ σ = Γ₁ σ) (hstat_vals : Γ₂.stat = Γ₁.stat) :
      ∀ {es : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)},
        EvalSymValList krate opaqueAdts ctx sglob Ω Γ₁ es elemTy as' →
        (∀ e ∈ es, e.containsSym σ_new = false) →
        (∀ e ∈ es, ∀ τ₀, symValContainsSymBTy σ_old τ₀ e → SymStateContainsEnvSymBTy Ω σ_old τ₀) →
        EvalSymValList krate opaqueAdts ctx sglob (Ω.substSymB σ_new σ_old) Γ₂ (es.map (SymVal.substSymB σ_new σ_old)) elemTy as'
    | _, _, _, .nil elemTy, _, _ => .nil elemTy
    | _, _, _, .cons hhd htl, hfr, hcov =>
      .cons (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals hhd (hfr _ (.head _)) (hcov _ (.head _)))
        (oss_EvalSymValList_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals htl (fun g hg => hfr g (.tail _ hg)) (fun g hg => hcov g (.tail _ hg)))

  theorem oss_EvalSymValTuple_substSymB {krate : Crate} {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new)
      (hvals_new : ∀ τ', SymStateContainsEnvSymBTy Ω σ_old τ' → Γ₂ σ_new τ' = Γ₁ σ_old τ')
      (hvals_arr : ∀ el len a', SymStateContainsEnvSymBTy Ω σ_old (.slice el) →
        Γ₁ σ_old (.array el len) = some a' → Γ₂ σ_new (.array el len) = some a')
      (hvals_ne : ∀ σ, σ ≠ σ_new → Γ₂ σ = Γ₁ σ) (hstat_vals : Γ₂.stat = Γ₁.stat) :
      ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ₁ vs τs tup →
        (∀ v ∈ vs, v.containsSym σ_new = false) →
        (∀ v ∈ vs, ∀ τ₀, symValContainsSymBTy σ_old τ₀ v → SymStateContainsEnvSymBTy Ω σ_old τ₀) →
        EvalSymValTuple krate opaqueAdts ctx sglob (Ω.substSymB σ_new σ_old) Γ₂ (vs.map (SymVal.substSymB σ_new σ_old)) τs tup
    | _, _, _, .nil, _, _ => .nil
    | _, _, _, .single ha, hfr, hcov => .single (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals ha (hfr _ (.head _)) (hcov _ (.head _)))
    | _, _, _, .cons hhd htl, hfr, hcov =>
      .cons (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals hhd (hfr _ (.head _)) (hcov _ (.head _)))
        (oss_EvalSymValTuple_substSymB σ_new σ_old hfresh hvals_new hvals_arr hvals_ne hstat_vals htl (fun g hg => hfr g (.tail _ hg)) (fun g hg => hcov g (.tail _ hg)))
end

theorem oss_containsSymB_false_of_containsSym {σ : SymId} :
    ∀ v : SymVal, v.containsSym σ = false → v.containsSymB σ = false := by
  intro v h; induction v using SymVal.ind with
  | symB _ _ => simpa [SymVal.containsSym, SymVal.containsSymB] using h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymVal.containsSym, SymVal.containsSymB] using ih (by simpa [SymVal.containsSym] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.containsSym, List.any_eq_false] at h; rw [SymVal.containsSymB, List.any_eq_false]
    intro ⟨f, hf⟩ _; dsimp only at *
    exact Bool.eq_false_iff.mp (ih f hf (Bool.eq_false_iff.mpr (h ⟨f, hf⟩ (List.mem_attach _ _))))
  | _ => simp [SymVal.containsSymB]

private theorem oss_foldl_insert_ext_eq {cmp : LLBC.Loan → LLBC.Loan → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (base : Std.ExtTreeMap LLBC.Loan SymTy cmp) :
    ∀ (ps : List (LLBC.Loan × SymTy)) (ℓ : LLBC.Loan),
      (∀ p ∈ ps, ∀ q ∈ ps, q.1 = p.1 → q.2 = p.2) →
      (ps.foldl (fun (m : Std.ExtTreeMap LLBC.Loan SymTy cmp) p => m.insert p.1 p.2) base)[ℓ]? =
        match ps.find? (fun p => p.1 == ℓ) with | some p => some p.2 | none => base[ℓ]?
  | [], _, _ => rfl
  | (k, v) :: ps, ℓ, hfn => by
    dsimp only [List.foldl_cons, List.find?_cons]
    have hps : ∀ p ∈ ps, ∀ q ∈ ps, q.1 = p.1 → q.2 = p.2 := fun p hp q hq => hfn p (.tail _ hp) q (.tail _ hq)
    rw [oss_foldl_insert_ext_eq (base.insert k v) ps ℓ hps]
    by_cases hkl : k = ℓ
    · subst hkl; simp only [beq_self_eq_true]
      cases hf : ps.find? (fun p => p.1 == k) with
      | none => simp [Std.ReflCmp.compare_self]
      | some p =>
        have hp := List.mem_of_find?_eq_some hf
        have hfb := List.find?_some hf
        have hpeq : (k, v).1 = p.1 := (beq_iff_eq.mp hfb).symm
        exact congrArg some (hfn p (.tail _ hp) (k, v) (.head _) hpeq).symm
    · have hbf : (k == ℓ) = false := beq_false_of_ne hkl
      simp only [hbf]
      cases ps.find? (fun p => p.1 == ℓ) with
      | some _ => rfl
      | none =>
        have hnc : ¬ (cmp k ℓ = .eq) := fun h => hkl (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
        simp [Std.ExtTreeMap.getElem?_insert, hnc]

private theorem oss_foldl_if_not_contains_eq {cmp : LLBC.Loan → LLBC.Loan → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (f : LLBC.Loan → Option SymTy)
    (base : Std.ExtTreeMap LLBC.Loan SymTy cmp) :
    ∀ (xs : List LLBC.Loan) (ℓ : LLBC.Loan),
      (xs.foldl (fun (m : Std.ExtTreeMap LLBC.Loan SymTy cmp) k =>
        if m.contains k then m else match f k with | some ty => m.insert k ty | none => m) base)[ℓ]? =
        if base.contains ℓ then base[ℓ]?
        else if ℓ ∈ xs then (f ℓ <|> none)
        else base[ℓ]?
  | [], ℓ => by simp only [List.foldl_nil, List.not_mem_nil, ↓reduceIte]; split <;> rfl
  | x :: xs, ℓ => by
    dsimp only [List.foldl_cons, List.mem_cons]
    cases hbase : base.contains x with
    | true =>
      simp only [↓reduceIte]
      rw [oss_foldl_if_not_contains_eq f base xs ℓ]
      cases hbℓ : base.contains ℓ with
      | true => simp
      | false =>
        have hne : ℓ ≠ x := fun h => by subst h; rw [hbase] at hbℓ; cases hbℓ
        simp [hne]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hfx : f x with
      | none =>
        rw [oss_foldl_if_not_contains_eq f base xs ℓ]
        cases hbℓ : base.contains ℓ with
        | true => simp
        | false =>
          by_cases hxℓ : ℓ = x
          · subst hxℓ
            have hbg : base[ℓ]? = none := by
              cases hg : base[ℓ]? with
              | none => rfl
              | some v =>
                have hc : base.contains ℓ = true :=
                  Std.ExtTreeMap.mem_iff_contains.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [hg]))
                rw [hbℓ] at hc; cases hc
            by_cases hm : ℓ ∈ xs <;> simp [hm, hfx, hbg]
          · simp [hxℓ]
      | some ty =>
        dsimp only
        rw [oss_foldl_if_not_contains_eq f (base.insert x ty) xs ℓ]
        cases hbℓ : base.contains ℓ with
        | true =>
          have hb' : (base.insert x ty).contains ℓ = true := by
            rw [Std.ExtTreeMap.contains_insert]; simp [hbℓ]
          have hne : ℓ ≠ x := fun h => by subst h; rw [hbase] at hbℓ; cases hbℓ
          have hnc : ¬ (cmp x ℓ = .eq) := fun h => hne (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
          simp [hb', Std.ExtTreeMap.getElem?_insert, hnc]
        | false =>
          by_cases hxℓ : ℓ = x
          · subst hxℓ
            have hc : (base.insert ℓ ty).contains ℓ = true := by simp
            simp [hc, Std.ReflCmp.compare_self, hfx]
          · have hc : (base.insert x ty).contains ℓ = false := by
              rw [Std.ExtTreeMap.contains_insert, hbℓ]
              simp [mt Std.LawfulEqCmp.eq_of_compare (Ne.symm hxℓ)]
            have hnc : ¬ (cmp x ℓ = .eq) := fun h => hxℓ (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
            simp [hc, hxℓ, Std.ExtTreeMap.getElem?_insert, hnc]

private theorem oss_mem_shrBorrowsInVal_of_symValContainsBorrowShrTy {ℓ : LLBC.Loan} {ty_b : SymTy} :
    ∀ {v : SymVal}, symValContainsBorrowShrTy ℓ ty_b v → ℓ ∈ shrBorrowsInVal v := by
  intro v h; induction h with
  | borrowShr => simp only [shrBorrowsInVal, collectInVal]; exact .head _
  | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [shrBorrowsInVal] using ih
  | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
    simp only [shrBorrowsInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice,
      List.mem_flatMap]
    exact ⟨_, hm, ih⟩

private def ossEmptyGhostHasLocalSnap {krate : Crate} (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (extShr₀ : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (vals₀ : SymValEnv ctx) (ℓ : LLBC.Loan) (τ : SymTy) (a : ctx.carrier τ) : Prop :=
  ∃ t snap, findLoanShr? Ω ℓ = some t ∧ t.isHoleTarget = true ∧
    t.read? Ω = some (.loanShr ℓ snap) ∧
    EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans extShr₀) vals₀ snap τ a

private noncomputable def ossEmptyGhostLocalTy? {krate : Crate} (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (extShr₀ : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (vals₀ : SymValEnv ctx) (ℓ : LLBC.Loan) : Option SymTy :=
  open Classical in
  if h : ∃ (τ : SymTy) (a : ctx.carrier τ),
      ossEmptyGhostHasLocalSnap opaqueAdts ctx sglob Ω extShr₀ vals₀ ℓ τ a
  then some (Classical.choose h) else none

private noncomputable def ossEmptyGhostLocalVal? {krate : Crate} (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (extShr₀ : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (vals₀ : SymValEnv ctx) (ℓ : LLBC.Loan) (τ : SymTy) : Option (ctx.carrier τ) :=
  open Classical in
  match ossEmptyGhostLocalTy? opaqueAdts ctx sglob Ω extShr₀ vals₀ ℓ with
  | some ty_s =>
    if h : ∃ a_s : ctx.carrier ty_s,
        ossEmptyGhostHasLocalSnap opaqueAdts ctx sglob Ω extShr₀ vals₀ ℓ ty_s a_s then
      if hτ : ty_s = τ then some (cast (congrArg ctx.carrier hτ) (Classical.choose h)) else none
    else none
  | none => none

/-- Pure-ghost `SymValEnv` re-materializing local `.loanShr` snapshots as `.stat` entries while
    preserving `vals₀.sym` identically (`ossEmptyGhostVals_sym`). -/
noncomputable def ossEmptyGhostVals {krate : Crate} (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (extShr₀ : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (vals₀ : SymValEnv ctx) : SymValEnv ctx :=
  open Classical in
  { vals₀ with
    stat := fun ℓ τ =>
      match (Ω.withGhostStaticLoans extShr₀).getStaticLoan? ℓ with
      | some ty_g => if ty_g = τ then vals₀.stat ℓ τ else none
      | none => ossEmptyGhostLocalVal? opaqueAdts ctx sglob Ω extShr₀ vals₀ ℓ τ }

theorem ossEmptyGhostVals_sym {krate : Crate} (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (extShr₀ : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (vals₀ : SymValEnv ctx) (s : SymId) (τ : SymTy) :
    ossEmptyGhostVals opaqueAdts ctx sglob Ω extShr₀ vals₀ s τ = vals₀ s τ := rfl

theorem ossEmptyGhostVals_statTypeUniq {krate : Crate} (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (extShr₀ : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (vals₀ : SymValEnv ctx) :
    (ossEmptyGhostVals opaqueAdts ctx sglob Ω extShr₀ vals₀).StatTypeUniq := by
  intro ℓ τ₁ τ₂ h₁ h₂
  dsimp only [ossEmptyGhostVals] at h₁ h₂
  cases hst : (Ω.withGhostStaticLoans extShr₀).getStaticLoan? ℓ with
  | some ty_g =>
    rw [hst] at h₁ h₂; dsimp only at h₁ h₂
    by_cases he1 : ty_g = τ₁
    · by_cases he2 : ty_g = τ₂
      · exact he1.symm.trans he2
      · simp [he2] at h₂
    · simp [he1] at h₁
  | none =>
    rw [hst] at h₁ h₂; dsimp only [ossEmptyGhostLocalVal?] at h₁ h₂
    cases hlt : ossEmptyGhostLocalTy? opaqueAdts ctx sglob Ω extShr₀ vals₀ ℓ with
    | none => rw [hlt] at h₁; exact absurd rfl h₁
    | some ty_s =>
      rw [hlt] at h₁ h₂; dsimp only at h₁ h₂
      split at h₁
      · rename_i hex
        simp only [hex, ↓reduceDIte] at h₂
        by_cases he1 : ty_s = τ₁
        · by_cases he2 : ty_s = τ₂
          · exact he1.symm.trans he2
          · simp [he2] at h₂
        · simp [he1] at h₁
      · exact absurd rfl h₁

private theorem oss_hasLoans_list_false {fs : List SymVal}
    (h : (fs.attach.any fun ⟨f, _⟩ => f.hasLoans) = false) :
    ∀ f ∈ fs, f.hasLoans = false := fun f hf =>
  Bool.eq_false_iff.mpr ((List.any_eq_false.mp h) ⟨f, hf⟩ (List.mem_attach _ _))

private theorem oss_containsBorrowRes_list_false {fs : List SymVal}
    (h : ∀ ℓ, (fs.attach.any fun ⟨f, _⟩ => f.containsBorrowRes ℓ) = false) :
    ∀ f ∈ fs, ∀ ℓ, f.containsBorrowRes ℓ = false := fun f hf ℓ =>
  Bool.eq_false_iff.mpr ((List.any_eq_false.mp (h ℓ)) ⟨f, hf⟩ (List.mem_attach _ _))

mutual
  private theorem oss_evalSymVal_lift_empty_ghost {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {vals₀ : SymValEnv ctx}
      (extShr₀ ext₁ extShr : Std.ExtTreeMap LLBC.Loan SymTy compare) (shrDom : List LLBC.Loan)
      (hshr_det : ∀ ℓ snap (τ₁ τ₂ : SymTy) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂) t,
        findLoanShr? Ω ℓ = some t → t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans extShr₀) vals₀ snap τ₁ a₁ →
        EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans extShr₀) vals₀ snap τ₂ a₂ →
        τ₁.eqUpToRegions τ₂ = true ∧ HEq a₁ a₂)
      (hdisj_stat : ∀ ℓ t snap, findLoanShr? Ω ℓ = some t → t.isHoleTarget = true →
        t.read? Ω = some (.loanShr ℓ snap) →
        (Ω.withGhostStaticLoans extShr₀).getStaticLoan? ℓ = none ∧
        ∀ gid entry, sglob gid = some entry → entry.loanId ≠ ℓ)
      (hext₁ : ∀ ℓ, ext₁[ℓ]? = (Ω.withGhostStaticLoans extShr₀).getStaticLoan? ℓ)
      (hgetEmpty : ∀ ℓ, (SymState.empty.withGhostStaticLoans extShr).getStaticLoan? ℓ = extShr[ℓ]?)
      (hextShr : ∀ ℓ, extShr[ℓ]? =
        if ext₁.contains ℓ then ext₁[ℓ]?
        else if ℓ ∈ shrDom then (ossEmptyGhostLocalTy? opaqueAdts ctx sglob Ω extShr₀ vals₀ ℓ <|> none)
        else ext₁[ℓ]?) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans extShr₀) vals₀ v τ a →
        (∀ ℓ ty_b, symValContainsBorrowShrTy ℓ ty_b v → ℓ ∈ shrDom) →
        v.hasLoans = false →
        (∀ ℓ, v.containsBorrowRes ℓ = false) →
        EvalSymVal krate opaqueAdts ctx sglob (SymState.empty.withGhostStaticLoans extShr)
          (ossEmptyGhostVals opaqueAdts ctx sglob Ω extShr₀ vals₀) v τ a
    | _, _, _, .bool b, _, _, _ => .bool b
    | _, _, _, .uint uty n u hu, _, _, _ => .uint uty n u hu
    | _, _, _, .sint ity n i hi, _, _, _ => .sint ity n i hi
    | _, _, _, .char c, _, _, _ => .char c
    | _, _, _, .fnDef hfp heq, _, _, _ => .fnDef hfp heq
    | _, _, _, .boxDerefPtr heqTy heq, _, _, _ => .boxDerefPtr heqTy heq
    | _, _, _, .sym hget heqTy heq, _, _, _ => .sym (by rw [ossEmptyGhostVals_sym]; exact hget) heqTy heq
    | _, _, _, .symB hget heqTy heq, _, _, _ => .symB (by rw [ossEmptyGhostVals_sym]; exact hget) heqTy heq
    | _, _, _, .symSliceAsArray hget heqTy heq, _, _, _ => .symSliceAsArray (by rw [ossEmptyGhostVals_sym]; exact hget) heqTy heq
    | _, _, _, .symBSliceAsArray hget heqTy heq, _, _, _ => .symBSliceAsArray (by rw [ossEmptyGhostVals_sym]; exact hget) heqTy heq
    | _, _, _, .loanShr _, _, hnl, _ => by simp [SymVal.hasLoans] at hnl
    | _, _, _, .borrowRes (ℓ := ℓ) _ _ _ _, _, _, hres => by have := hres ℓ; simp [SymVal.containsBorrowRes] at this
    | _, _, _, .borrowShrStatic hsglob hloan heqTy heq, _, _, _ => .borrowShrStatic hsglob hloan heqTy heq
    | _, _, _, .borrowShrDynStatic (ℓ := ℓ) (ty_s := ty_s) (a' := a') hst hnot hget heqTy heq, _, _, _ => by
      have hst_some : ((Ω.withGhostStaticLoans extShr₀).getStaticLoan? ℓ).isSome = true := by rw [hst]; rfl
      have hc1 : ext₁.contains ℓ = true := by
        rw [← Std.ExtTreeMap.mem_iff_contains, Std.ExtTreeMap.mem_iff_isSome_getElem?, hext₁, hst_some]
      have hext_s : (SymState.empty.withGhostStaticLoans extShr).getStaticLoan? ℓ = some ty_s := by
        rw [hgetEmpty, hextShr, hc1]; simp [hext₁, hst]
      have hget' : (ossEmptyGhostVals opaqueAdts ctx sglob Ω extShr₀ vals₀).stat ℓ ty_s = some a' := by
        dsimp only [ossEmptyGhostVals]; rw [hst]; simp [hget]
      exact .borrowShrDynStatic hext_s hnot hget' heqTy heq
    | _, _, _, .borrowShrLocal (ℓ := ℓ) (ρ := ρ) (ty_b := ty_b) (τ := ty_snap) (a := a_snap) hfind ht hread hsnap, hsub, _, _ => by
      have hloc : ossEmptyGhostHasLocalSnap opaqueAdts ctx sglob Ω extShr₀ vals₀ ℓ ty_snap a_snap :=
        ⟨_, _, (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω extShr₀ ℓ ht).mp hfind,
          ht, (SymState.withGhostStaticLoans_readTarget_read? Ω extShr₀ ht).symm.trans hread, hsnap⟩
      obtain ⟨t₀, snap₀, hfind₀, ht₀, hread₀, hsnap₀⟩ := hloc
      obtain ⟨hnone_s, hnot_glob⟩ := hdisj_stat ℓ t₀ snap₀ hfind₀ ht₀ hread₀
      have he1_none : ext₁[ℓ]? = none := by rw [hext₁]; exact hnone_s
      have hc1_false : ext₁.contains ℓ = false := by
        cases hc : ext₁.contains ℓ with
        | false => rfl
        | true =>
          have hm := Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (Std.ExtTreeMap.mem_iff_contains.mpr hc)
          rw [he1_none] at hm; cases hm
      have hmem_ℓ : ℓ ∈ shrDom := hsub ℓ ty_b .borrowShr
      have hex_lt : ∃ τ_w a_w, ossEmptyGhostHasLocalSnap opaqueAdts ctx sglob Ω extShr₀ vals₀ ℓ τ_w a_w :=
        ⟨ty_snap, a_snap, t₀, snap₀, hfind₀, ht₀, hread₀, hsnap₀⟩
      let ty_s := Classical.choose hex_lt
      have hlt_eq : ossEmptyGhostLocalTy? opaqueAdts ctx sglob Ω extShr₀ vals₀ ℓ = some ty_s := by
        dsimp only [ossEmptyGhostLocalTy?, ty_s]; simp [hex_lt]
      obtain ⟨a_s, t₁, snap₁, hfind₁, ht₁, hread₁, hsnap₁⟩ := Classical.choose_spec hex_lt
      have hext_s : (SymState.empty.withGhostStaticLoans extShr).getStaticLoan? ℓ = some ty_s := by
        rw [hgetEmpty, hextShr, hc1_false, hlt_eq]; simp only [Bool.false_eq_true, ↓reduceIte, hmem_ℓ]; rfl
      have ht_eq1 : t₀ = t₁ := Option.some.inj (hfind₀.symm.trans hfind₁)
      subst ht_eq1
      have hsnap_eq1 : snap₀ = snap₁ := by cases hread₀.symm.trans hread₁; rfl
      subst hsnap_eq1
      have hcompat_ℓ := hshr_det ℓ snap₀ ty_s ty_snap a_s a_snap t₀ hfind₀ ht₀ hread₀ hsnap₁ hsnap₀
      have hex_a : ∃ a_s' : ctx.carrier ty_s,
          ossEmptyGhostHasLocalSnap opaqueAdts ctx sglob Ω extShr₀ vals₀ ℓ ty_s a_s' :=
        ⟨a_s, t₀, snap₀, hfind₀, ht₁, hread₀, hsnap₁⟩
      let a' : ctx.carrier ty_s := Classical.choose hex_a
      have ha'_get : (ossEmptyGhostVals opaqueAdts ctx sglob Ω extShr₀ vals₀).stat ℓ ty_s = some a' := by
        dsimp only [ossEmptyGhostVals, ossEmptyGhostLocalVal?, a']
        rw [hnone_s, hlt_eq]; dsimp only
        simp only [hex_a, ↓reduceDIte, cast_eq]
      obtain ⟨t₂, snap₂, hfind₂, _, hread₂, hsnap₂⟩ := Classical.choose_spec hex_a
      have ht_eq2 : t₀ = t₂ := Option.some.inj (hfind₀.symm.trans hfind₂)
      subst ht_eq2
      have hsnap_eq2 : snap₀ = snap₂ := by cases hread₀.symm.trans hread₂; rfl
      subst hsnap_eq2
      have hc2 := hshr_det ℓ snap₀ ty_s ty_snap a' a_snap t₀ hfind₀ ht₀ hread₀ hsnap₂ hsnap₀
      have hcar : ctx.carrier ty_s = ctx.carrier ty_snap := type_eq_of_heq hc2.2
      have hret_eq :
          cast ((ctx.carrier_ref ρ ty_snap .Shared).trans hcar.symm).symm a' =
            cast (ctx.carrier_ref ρ ty_snap .Shared).symm a_snap :=
        eq_of_heq ((cast_heq _ _).trans (hc2.2.trans (cast_heq _ _).symm))
      rw [← hret_eq]
      exact .borrowShrDynStatic hext_s hnot_glob ha'_get hcompat_ℓ.1 hcar
    | _, _, _, .box hinner, hsub, hnl, hres =>
      .box (oss_evalSymVal_lift_empty_ghost extShr₀ ext₁ extShr shrDom hshr_det hdisj_stat hext₁ hgetEmpty hextShr
        hinner (fun ℓ ty_b h => hsub ℓ ty_b (.box h)) (by simpa [SymVal.hasLoans] using hnl)
        (fun ℓ => by have h0 := hres ℓ; rw [SymVal.containsBorrowRes.eq_def] at h0; exact h0))
    | _, _, _, .borrowMut hinner, hsub, hnl, hres =>
      .borrowMut (oss_evalSymVal_lift_empty_ghost extShr₀ ext₁ extShr shrDom hshr_det hdisj_stat hext₁ hgetEmpty hextShr
        hinner (fun ℓ ty_b h => hsub ℓ ty_b (.borrowMut h)) (by simpa [SymVal.hasLoans] using hnl)
        (fun ℓ => by have h0 := hres ℓ; rw [SymVal.containsBorrowRes.eq_def] at h0; exact h0))
    | _, _, _, .array heqTy hlen helems, hsub, hnl, hres => by
      rw [SymVal.hasLoans] at hnl
      exact .array heqTy hlen (oss_evalSymValList_lift_empty_ghost extShr₀ ext₁ extShr shrDom hshr_det hdisj_stat
        hext₁ hgetEmpty hextShr helems (fun e he ℓ ty_b h => hsub ℓ ty_b (.array he h))
        (oss_hasLoans_list_false hnl) (oss_containsBorrowRes_list_false fun ℓ => by have h0 := hres ℓ; rw [SymVal.containsBorrowRes.eq_def] at h0; exact h0))
    | _, _, _, .slice heqTy helems, hsub, hnl, hres => by
      rw [SymVal.hasLoans] at hnl
      exact .slice heqTy (oss_evalSymValList_lift_empty_ghost extShr₀ ext₁ extShr shrDom hshr_det hdisj_stat
        hext₁ hgetEmpty hextShr helems (fun e he ℓ ty_b h => hsub ℓ ty_b (.slice he h))
        (oss_hasLoans_list_false hnl) (oss_containsBorrowRes_list_false fun ℓ => by have h0 := hres ℓ; rw [SymVal.containsBorrowRes.eq_def] at h0; exact h0))
    | _, _, _, .arrayAsSlice heqTy helems, hsub, hnl, hres => by
      rw [SymVal.hasLoans] at hnl
      exact .arrayAsSlice heqTy (oss_evalSymValList_lift_empty_ghost extShr₀ ext₁ extShr shrDom hshr_det hdisj_stat
        hext₁ hgetEmpty hextShr helems (fun e he ℓ ty_b h => hsub ℓ ty_b (.array he h))
        (oss_hasLoans_list_false hnl) (oss_containsBorrowRes_list_false fun ℓ => by have h0 := hres ℓ; rw [SymVal.containsBorrowRes.eq_def] at h0; exact h0))
    | _, _, _, .sliceAsArray heqTy hlen helems, hsub, hnl, hres => by
      rw [SymVal.hasLoans] at hnl
      exact .sliceAsArray heqTy hlen (oss_evalSymValList_lift_empty_ghost extShr₀ ext₁ extShr shrDom hshr_det hdisj_stat
        hext₁ hgetEmpty hextShr helems (fun e he ℓ ty_b h => hsub ℓ ty_b (.slice he h))
        (oss_hasLoans_list_false hnl) (oss_containsBorrowRes_list_false fun ℓ => by have h0 := hres ℓ; rw [SymVal.containsBorrowRes.eq_def] at h0; exact h0))
    | _, _, _, .tuple htup heq ha, hsub, hnl, hres => by
      rw [SymVal.hasLoans] at hnl
      exact .tuple (oss_evalSymValTuple_lift_empty_ghost extShr₀ ext₁ extShr shrDom hshr_det hdisj_stat
        hext₁ hgetEmpty hextShr htup (fun e he ℓ ty_b h => hsub ℓ ty_b (.tuple he h))
        (oss_hasLoans_list_false hnl) (oss_containsBorrowRes_list_false fun ℓ => by have h0 := hres ℓ; rw [SymVal.containsBorrowRes.eq_def] at h0; exact h0)) heq ha
    | _, _, _, .structAdt hfields htup hpack, hsub, hnl, hres => by
      rw [SymVal.hasLoans] at hnl
      exact .structAdt hfields (oss_evalSymValTuple_lift_empty_ghost extShr₀ ext₁ extShr shrDom hshr_det hdisj_stat
        hext₁ hgetEmpty hextShr htup (fun e he ℓ ty_b h => hsub ℓ ty_b (.tuple he h))
        (oss_hasLoans_list_false hnl) (oss_containsBorrowRes_list_false fun ℓ => by have h0 := hres ℓ; rw [SymVal.containsBorrowRes.eq_def] at h0; exact h0)) hpack
    | _, _, _, .enumAdt hfields htup hpack, hsub, hnl, hres => by
      rw [SymVal.hasLoans] at hnl
      exact .enumAdt hfields (oss_evalSymValTuple_lift_empty_ghost extShr₀ ext₁ extShr shrDom hshr_det hdisj_stat
        hext₁ hgetEmpty hextShr htup (fun e he ℓ ty_b h => hsub ℓ ty_b (.variant he h))
        (oss_hasLoans_list_false hnl) (oss_containsBorrowRes_list_false fun ℓ => by have h0 := hres ℓ; rw [SymVal.containsBorrowRes.eq_def] at h0; exact h0)) hpack
    | _, _, _, .pattern hbase heq, hsub, hnl, hres =>
      .pattern (oss_evalSymVal_lift_empty_ghost extShr₀ ext₁ extShr shrDom hshr_det hdisj_stat
        hext₁ hgetEmpty hextShr hbase hsub hnl hres) heq

  private theorem oss_evalSymValList_lift_empty_ghost {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {vals₀ : SymValEnv ctx}
      (extShr₀ ext₁ extShr : Std.ExtTreeMap LLBC.Loan SymTy compare) (shrDom : List LLBC.Loan)
      (hshr_det : ∀ ℓ snap (τ₁ τ₂ : SymTy) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂) t,
        findLoanShr? Ω ℓ = some t → t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans extShr₀) vals₀ snap τ₁ a₁ →
        EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans extShr₀) vals₀ snap τ₂ a₂ →
        τ₁.eqUpToRegions τ₂ = true ∧ HEq a₁ a₂)
      (hdisj_stat : ∀ ℓ t snap, findLoanShr? Ω ℓ = some t → t.isHoleTarget = true →
        t.read? Ω = some (.loanShr ℓ snap) →
        (Ω.withGhostStaticLoans extShr₀).getStaticLoan? ℓ = none ∧
        ∀ gid entry, sglob gid = some entry → entry.loanId ≠ ℓ)
      (hext₁ : ∀ ℓ, ext₁[ℓ]? = (Ω.withGhostStaticLoans extShr₀).getStaticLoan? ℓ)
      (hgetEmpty : ∀ ℓ, (SymState.empty.withGhostStaticLoans extShr).getStaticLoan? ℓ = extShr[ℓ]?)
      (hextShr : ∀ ℓ, extShr[ℓ]? =
        if ext₁.contains ℓ then ext₁[ℓ]?
        else if ℓ ∈ shrDom then (ossEmptyGhostLocalTy? opaqueAdts ctx sglob Ω extShr₀ vals₀ ℓ <|> none)
        else ext₁[ℓ]?) :
      ∀ {es : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)},
        EvalSymValList krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans extShr₀) vals₀ es elemTy as' →
        (∀ e ∈ es, ∀ ℓ ty_b, symValContainsBorrowShrTy ℓ ty_b e → ℓ ∈ shrDom) →
        (∀ e ∈ es, e.hasLoans = false) →
        (∀ e ∈ es, ∀ ℓ, e.containsBorrowRes ℓ = false) →
        EvalSymValList krate opaqueAdts ctx sglob (SymState.empty.withGhostStaticLoans extShr)
          (ossEmptyGhostVals opaqueAdts ctx sglob Ω extShr₀ vals₀) es elemTy as'
    | _, _, _, .nil elemTy, _, _, _ => .nil elemTy
    | _, _, _, .cons hhd htl, hsub, hnl, hres =>
      .cons
        (oss_evalSymVal_lift_empty_ghost extShr₀ ext₁ extShr shrDom hshr_det hdisj_stat hext₁ hgetEmpty hextShr
          hhd (hsub _ (.head _)) (hnl _ (.head _)) (hres _ (.head _)))
        (oss_evalSymValList_lift_empty_ghost extShr₀ ext₁ extShr shrDom hshr_det hdisj_stat hext₁ hgetEmpty hextShr
          htl (fun g hg => hsub g (.tail _ hg)) (fun g hg => hnl g (.tail _ hg)) (fun g hg => hres g (.tail _ hg)))

  private theorem oss_evalSymValTuple_lift_empty_ghost {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {vals₀ : SymValEnv ctx}
      (extShr₀ ext₁ extShr : Std.ExtTreeMap LLBC.Loan SymTy compare) (shrDom : List LLBC.Loan)
      (hshr_det : ∀ ℓ snap (τ₁ τ₂ : SymTy) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂) t,
        findLoanShr? Ω ℓ = some t → t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans extShr₀) vals₀ snap τ₁ a₁ →
        EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans extShr₀) vals₀ snap τ₂ a₂ →
        τ₁.eqUpToRegions τ₂ = true ∧ HEq a₁ a₂)
      (hdisj_stat : ∀ ℓ t snap, findLoanShr? Ω ℓ = some t → t.isHoleTarget = true →
        t.read? Ω = some (.loanShr ℓ snap) →
        (Ω.withGhostStaticLoans extShr₀).getStaticLoan? ℓ = none ∧
        ∀ gid entry, sglob gid = some entry → entry.loanId ≠ ℓ)
      (hext₁ : ∀ ℓ, ext₁[ℓ]? = (Ω.withGhostStaticLoans extShr₀).getStaticLoan? ℓ)
      (hgetEmpty : ∀ ℓ, (SymState.empty.withGhostStaticLoans extShr).getStaticLoan? ℓ = extShr[ℓ]?)
      (hextShr : ∀ ℓ, extShr[ℓ]? =
        if ext₁.contains ℓ then ext₁[ℓ]?
        else if ℓ ∈ shrDom then (ossEmptyGhostLocalTy? opaqueAdts ctx sglob Ω extShr₀ vals₀ ℓ <|> none)
        else ext₁[ℓ]?) :
      ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans extShr₀) vals₀ vs τs tup →
        (∀ v ∈ vs, ∀ ℓ ty_b, symValContainsBorrowShrTy ℓ ty_b v → ℓ ∈ shrDom) →
        (∀ v ∈ vs, v.hasLoans = false) →
        (∀ v ∈ vs, ∀ ℓ, v.containsBorrowRes ℓ = false) →
        EvalSymValTuple krate opaqueAdts ctx sglob (SymState.empty.withGhostStaticLoans extShr)
          (ossEmptyGhostVals opaqueAdts ctx sglob Ω extShr₀ vals₀) vs τs tup
    | _, _, _, .nil, _, _, _ => .nil
    | _, _, _, .single ha, hsub, hnl, hres =>
      .single (oss_evalSymVal_lift_empty_ghost extShr₀ ext₁ extShr shrDom hshr_det hdisj_stat hext₁ hgetEmpty hextShr
        ha (hsub _ (.head _)) (hnl _ (.head _)) (hres _ (.head _)))
    | _, _, _, .cons hhd htl, hsub, hnl, hres =>
      .cons
        (oss_evalSymVal_lift_empty_ghost extShr₀ ext₁ extShr shrDom hshr_det hdisj_stat hext₁ hgetEmpty hextShr
          hhd (hsub _ (.head _)) (hnl _ (.head _)) (hres _ (.head _)))
        (oss_evalSymValTuple_lift_empty_ghost extShr₀ ext₁ extShr shrDom hshr_det hdisj_stat hext₁ hgetEmpty hextShr
          htl (fun g hg => hsub g (.tail _ hg)) (fun g hg => hnl g (.tail _ hg)) (fun g hg => hres g (.tail _ hg)))
end

/-- Lift `EvalSymVal` from `(Ω.withGhostStaticLoans extShr₀, vals₀)` to
    `(SymState.empty.withGhostStaticLoans extShr, ossEmptyGhostVals opaqueAdts ctx sglob Ω extShr₀ vals₀)`
    when `v₀` has no loans or `.borrowRes` and local `.loanShr` definitions are compatible. -/
theorem oss_evalSymVal_to_empty_ghost_vals {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals₀ : SymValEnv ctx}
    (extShr₀ : Std.ExtTreeMap LLBC.Loan SymTy compare)
    {v₀ : SymVal} {τ₀ : SymTy} {a₀ : ctx.carrier τ₀}
    (heval : EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans extShr₀) vals₀ v₀ τ₀ a₀)
    (hno_loans : v₀.hasLoans = false)
    (hno_res : ∀ ℓ, v₀.containsBorrowRes ℓ = false)
    (hshr_det : ∀ ℓ snap (τ₁ τ₂ : SymTy) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂) t,
      findLoanShr? Ω ℓ = some t → t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans extShr₀) vals₀ snap τ₁ a₁ →
      EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans extShr₀) vals₀ snap τ₂ a₂ →
      τ₁.eqUpToRegions τ₂ = true ∧ HEq a₁ a₂)
    (hdisj_stat : ∀ ℓ t snap, findLoanShr? Ω ℓ = some t → t.isHoleTarget = true →
      t.read? Ω = some (.loanShr ℓ snap) →
      (Ω.withGhostStaticLoans extShr₀).getStaticLoan? ℓ = none ∧
      ∀ gid entry, sglob gid = some entry → entry.loanId ≠ ℓ) :
    ∃ extShr : Std.ExtTreeMap LLBC.Loan SymTy compare,
      EvalSymVal krate opaqueAdts ctx sglob (SymState.empty.withGhostStaticLoans extShr)
        (ossEmptyGhostVals opaqueAdts ctx sglob Ω extShr₀ vals₀) v₀ τ₀ a₀ := by
  let ext₁ : Std.ExtTreeMap LLBC.Loan SymTy compare :=
    Ω.staticLoans.toList.foldl (fun m p => m.insert p.1 p.2) extShr₀
  let extShr : Std.ExtTreeMap LLBC.Loan SymTy compare :=
    (shrBorrowsInVal v₀).foldl (fun m ℓ =>
      if m.contains ℓ then m else match ossEmptyGhostLocalTy? opaqueAdts ctx sglob Ω extShr₀ vals₀ ℓ with | some ty => m.insert ℓ ty | none => m) ext₁
  have hext₁ : ∀ ℓ, ext₁[ℓ]? = (Ω.withGhostStaticLoans extShr₀).getStaticLoan? ℓ := fun ℓ => by
    dsimp only [ext₁]
    rw [oss_foldl_insert_ext_eq extShr₀ Ω.staticLoans.toList ℓ (fun p hp q hq heq => by
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some] at hp hq
      rw [heq] at hq; rw [hq] at hp; exact Option.some.inj hp)]
    cases hst : Ω.getStaticLoan? ℓ with
    | some ty =>
      have hm : (ℓ, ty) ∈ Ω.staticLoans.toList := (Ω.getStaticLoan?_eq_some_iff_mem_toList ℓ ty).mp hst
      have hf : (Ω.staticLoans.toList.find? (fun p => p.1 == ℓ)) = some (ℓ, ty) := by
        cases h0 : Ω.staticLoans.toList.find? (fun p => p.1 == ℓ) with
        | none => exact absurd (List.find?_eq_none.mp h0 (ℓ, ty) hm) (by simp)
        | some q =>
          rcases q with ⟨qk, qv⟩
          have hq := List.mem_of_find?_eq_some h0
          have hfb := List.find?_some h0
          have hqk : qk = ℓ := beq_iff_eq.mp hfb
          subst hqk
          rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some] at hq
          change Ω.getStaticLoan? qk = some qv at hq; rw [hst] at hq; cases hq; rfl
      rw [hf]; exact (SymState.withGhostStaticLoans_getStaticLoan?_preserved Ω extShr₀ hst).symm
    | none =>
      have hf : (Ω.staticLoans.toList.find? (fun p => p.1 == ℓ)) = none :=
        List.find?_eq_none.mpr fun q hq => by
          intro heq; have hqk := beq_iff_eq.mp heq
          rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, hqk] at hq
          change Ω.getStaticLoan? ℓ = some q.2 at hq; rw [hst] at hq; cases hq
      rw [hf]; dsimp only
      by_cases hx : extShr₀[ℓ]? = none
      · rw [hx]; exact (SymState.withGhostStaticLoans_getStaticLoan?_none Ω extShr₀ hst hx).symm
      · obtain ⟨ty, hty⟩ := Option.ne_none_iff_exists'.mp hx
        rw [hty]; exact (SymState.withGhostStaticLoans_getStaticLoan?_of_mem Ω extShr₀ hst hty).symm
  have hgetEmpty : ∀ ℓ, (SymState.empty.withGhostStaticLoans extShr).getStaticLoan? ℓ = extShr[ℓ]? := fun ℓ => by
    by_cases hx : extShr[ℓ]? = none
    · rw [hx]; exact SymState.withGhostStaticLoans_getStaticLoan?_none SymState.empty extShr rfl hx
    · obtain ⟨ty, hty⟩ := Option.ne_none_iff_exists'.mp hx
      rw [hty]; exact SymState.withGhostStaticLoans_getStaticLoan?_of_mem SymState.empty extShr rfl hty
  have hextShr : ∀ ℓ, extShr[ℓ]? =
      if ext₁.contains ℓ then ext₁[ℓ]?
      else if ℓ ∈ shrBorrowsInVal v₀ then (ossEmptyGhostLocalTy? opaqueAdts ctx sglob Ω extShr₀ vals₀ ℓ <|> none) else ext₁[ℓ]? := fun ℓ =>
    oss_foldl_if_not_contains_eq (ossEmptyGhostLocalTy? opaqueAdts ctx sglob Ω extShr₀ vals₀) ext₁ (shrBorrowsInVal v₀) ℓ
  exact ⟨extShr, oss_evalSymVal_lift_empty_ghost extShr₀ ext₁ extShr (shrBorrowsInVal v₀) hshr_det hdisj_stat
    hext₁ hgetEmpty hextShr heval (fun _ _ h => oss_mem_shrBorrowsInVal_of_symValContainsBorrowShrTy h) hno_loans hno_res⟩

/-- Lift `EvalSymVal` from `(Ω.withGhostStaticLoans extShr₀, vals₀)` to
    `(SymState.empty.withGhostStaticLoans extShr, vals')` (`vals'.sym = vals₀.sym`)
    when `v₀` has no loans or `.borrowRes` and local `.loanShr` definitions are compatible. -/
theorem oss_evalSymVal_to_empty_ghost {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals₀ : SymValEnv ctx}
    (extShr₀ : Std.ExtTreeMap LLBC.Loan SymTy compare)
    {v₀ : SymVal} {τ₀ : SymTy} {a₀ : ctx.carrier τ₀}
    (heval : EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans extShr₀) vals₀ v₀ τ₀ a₀)
    (hno_loans : v₀.hasLoans = false)
    (hno_res : ∀ ℓ, v₀.containsBorrowRes ℓ = false)
    (hshr_det : ∀ ℓ snap (τ₁ τ₂ : SymTy) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂) t,
      findLoanShr? Ω ℓ = some t → t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans extShr₀) vals₀ snap τ₁ a₁ →
      EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans extShr₀) vals₀ snap τ₂ a₂ →
      τ₁.eqUpToRegions τ₂ = true ∧ HEq a₁ a₂)
    (hdisj_stat : ∀ ℓ t snap, findLoanShr? Ω ℓ = some t → t.isHoleTarget = true →
      t.read? Ω = some (.loanShr ℓ snap) →
      (Ω.withGhostStaticLoans extShr₀).getStaticLoan? ℓ = none ∧
      ∀ gid entry, sglob gid = some entry → entry.loanId ≠ ℓ) :
    ∃ (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare) (vals' : SymValEnv ctx),
      (∀ s τ, vals' s τ = vals₀ s τ) ∧
      EvalSymVal krate opaqueAdts ctx sglob (SymState.empty.withGhostStaticLoans extShr) vals' v₀ τ₀ a₀ :=
  let ⟨extShr, hev⟩ := oss_evalSymVal_to_empty_ghost_vals extShr₀ heval hno_loans hno_res hshr_det hdisj_stat
  ⟨extShr, ossEmptyGhostVals opaqueAdts ctx sglob Ω extShr₀ vals₀, fun _ _ => rfl, hev⟩

end SlotResPureAndEvalHelpers

end Aeneas.IrisWP
