/-
  Wave-3B Pre-Pack & ADT Projection-Split DAG Combinators (`Aeneas.IrisWP.OwnStateDagPrePack`, Phase-2 `[P1-1]`).

  Companion module layered cleanly on `OwnStateDagEndCore` (`0` edits to existing Seam-2
  modules), exposing zero-unfold `InterpAbsDag` lifting theorems for:
  1. `InterpAbsDag_partialApplyKey_{removeLoanMut,updateNested}` & `LoanMutSlotPayload_mutLoan_compat`
     (`ReorgOneWithEnv.endMutLoanAbs` for `M48`, including unsized `.slice` → `.array`).
  2. `InterpAbsDag_prePackBoxBacks` (`ReorgOneWithEnv.expandSymBBox` for `M49`).
  3. `InterpAbsDag_prePackTupleBacks` & `InterpAbsDag_prePackTupleBacks_single`
     (`ReorgOneWithEnv.expandSymBTuple` for `M49`).
  4. `InterpAbsDag_prePackAdtBacks` (`ReorgOneWithEnv.expandSymBStruct` for `M49` &
     `SymEval.switchEnumSym` / `ExpandSymEnum.expandSymB` for `M60`, `vid? = none | some vid`),
     with `[P1-1]` dropping the unused `(SymTy.tuple fieldTys).containsRegion ρ = true` conjunct.
  5. `InterpAbsDag_splitProjAdt_{projLoans,projBorrows}` & `InterpAbsDag_splitProjAdtBackWrap`
     (`StateRelStepWithEnv.splitProjAdt` for `M55`).
-/
import Proofs.Aeneas.IrisWP.OwnStateDagEndCore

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

/-! ## Section 1: Pure `SlotValMap` / `SymTy` / `SymExecEnv` & Entry Adapters -/

section DagPrePackPureAndAdapters

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagPre_giveBackSlotTy?_none_of_hasBorrows_false (r : RegionVar) :
    ∀ ty : SymTy, ty.hasBorrows = false → ty.giveBackSlotTy? [r] = none
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _
  | .typeVar _, _ | .never, _ | .traitType _ _, _ | .ref _ _ .Shared, _ => by simp [SymTy.giveBackSlotTy?]
  | .ref _ _ .Mut, hb => by simp [SymTy.hasBorrows] at hb
  | .box inner, hb | .pattern inner _, hb => by
    simpa [SymTy.giveBackSlotTy?] using dagPre_giveBackSlotTy?_none_of_hasBorrows_false r inner (by simpa [SymTy.hasBorrows] using hb)
  | .array elem _, hb | .slice elem, hb => by
    simp [SymTy.giveBackSlotTy?, dagPre_giveBackSlotTy?_none_of_hasBorrows_false r elem (by simpa [SymTy.hasBorrows] using hb)]
  | .tuple elems, hb => by
    rw [SymTy.giveBackSlotTy?.eq_def]; simp only [combineTupleBackTys]
    rw [List.filterMap_eq_nil_iff.mpr fun ⟨e, he⟩ _ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      dagPre_giveBackSlotTy?_none_of_hasBorrows_false r e (by
        simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, _root_.true_implies, Bool.not_eq_true] at hb
        exact hb ⟨e, he⟩)]
  | .adt id rs ts cs trs, hb => by
    rw [SymTy.giveBackSlotTy?.eq_def]
    simp only [SymTy.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff, List.any_eq_false, List.mem_attach, _root_.true_implies, Bool.not_eq_true] at hb
    have hts' : (ts.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) = [] := List.filterMap_eq_nil_iff.mpr fun ⟨e, he⟩ _ =>
      have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
      dagPre_giveBackSlotTy?_none_of_hasBorrows_false r e (hb.1.2 ⟨e, he⟩)
    simp [hb.1.1, hts']
termination_by ty => sizeOf ty

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagPre_giveBackSlotTy?_imp_containsRegion (r : RegionVar) :
    ∀ ty : SymTy, (ty.giveBackSlotTy? [r]).isSome = true → ty.containsRegion r = true ∧ ty.hasBorrows = true
  | .scalar _, h | .rawPtr _ _, h | .fnDef _ _, h | .fnPtr _ _, h
  | .typeVar _, h | .never, h | .traitType _ _, h | .ref _ _ .Shared, h => by simp [SymTy.giveBackSlotTy?] at h
  | .ref ρ inner .Mut, h => by
    rw [SymTy.giveBackSlotTy?.eq_def] at h
    by_cases hρ : ρ = r
    · subst hρ; simp [SymTy.containsRegion, SymTy.allRegions, SymTy.hasBorrows]
    · simp only [show ([r].contains ρ) = false from by simp [hρ], Bool.false_eq_true, ↓reduceIte] at h
      have ih := dagPre_giveBackSlotTy?_imp_containsRegion r inner h
      simp [SymTy.containsRegion, SymTy.allRegions, SymTy.hasBorrows, show r ∈ inner.allRegions from by simpa [SymTy.containsRegion] using ih.1]
  | .box inner, h | .pattern inner _, h => by
    have ih := dagPre_giveBackSlotTy?_imp_containsRegion r inner (by simpa [SymTy.giveBackSlotTy?] using h)
    simp [SymTy.containsRegion, SymTy.allRegions, SymTy.hasBorrows, ih.2, show r ∈ inner.allRegions from by simpa [SymTy.containsRegion] using ih.1]
  | .array elem _, h | .slice elem, h => by
    rw [SymTy.giveBackSlotTy?.eq_def] at h; simp only [Option.isSome_map] at h
    have ih := dagPre_giveBackSlotTy?_imp_containsRegion r elem h
    simp [SymTy.containsRegion, SymTy.allRegions, SymTy.hasBorrows, ih.2, show r ∈ elem.allRegions from by simpa [SymTy.containsRegion] using ih.1]
  | .tuple elems, h => by
    rw [SymTy.giveBackSlotTy?.eq_def] at h
    obtain ⟨e, he, hes⟩ : ∃ e ∈ elems, (e.giveBackSlotTy? [r]).isSome = true := Classical.byContradiction fun hno => by
      simp only [not_exists, not_and, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hno
      simp [combineTupleBackTys] at h; rw [List.filterMap_eq_nil_iff.mpr hno] at h; cases h
    have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    have ih := dagPre_giveBackSlotTy?_imp_containsRegion r e hes
    refine ⟨?_, ?_⟩
    · simp only [SymTy.containsRegion, List.contains_iff_mem]; rw [SymTy.allRegions.eq_def]; simp only [List.mem_flatMap, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨e, he, by simpa [SymTy.containsRegion, List.contains_iff_mem] using ih.1⟩
    · simp only [SymTy.hasBorrows, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, ih.2⟩
  | .adt id rs ts cs trs, h => by
    have hhb : (SymTy.adt id rs ts cs trs).hasBorrows = true := by
      cases h0 : (SymTy.adt id rs ts cs trs).hasBorrows with | true => rfl | false => rw [dagPre_giveBackSlotTy?_none_of_hasBorrows_false r _ h0] at h; cases h
    rw [SymTy.giveBackSlotTy?.eq_def] at h; dsimp only at h; split at h
    · rename_i hor; refine ⟨?_, hhb⟩
      simp only [Bool.or_eq_true, List.any_eq_true, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq, Bool.not_eq_true'] at hor
      simp only [SymTy.containsRegion, List.contains_iff_mem]; rw [SymTy.allRegions.eq_def]
      simp only [List.mem_append, List.mem_flatMap, List.mem_attach, _root_.true_and, Subtype.exists]
      rcases hor with ⟨ρ, hρ, rfl⟩ | hts_ne
      · exact Or.inl (Or.inl hρ)
      · obtain ⟨e, he, hes⟩ : ∃ e ∈ ts, (e.giveBackSlotTy? [r]).isSome = true := Classical.byContradiction fun hno => by
          simp only [not_exists, not_and, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hno
          simp at hts_ne; rcases hts_ne with ⟨x, hx, hne⟩; exact hne (hno x hx)
        have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        have ih := dagPre_giveBackSlotTy?_imp_containsRegion r e hes
        exact Or.inl (Or.inr ⟨e, he, by simpa [SymTy.containsRegion, List.contains_iff_mem] using ih.1⟩)
    · cases h
termination_by ty => sizeOf ty

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagPre_unpackRightProd_map_fst (ctx : PolyTyCtx Eff krate fd) :
    ∀ (ts : List SymTy) (tup : rightProdType (ts.map ctx.carrier)), (unpackRightProd ctx ts tup).map Sigma.fst = ts
  | [], _ => rfl | [_], _ => rfl | _ :: t₂ :: ts, (_, tl) => congrArg (_ :: ·) (dagPre_unpackRightProd_map_fst ctx (t₂ :: ts) tl)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagPre_rightProdOfTypedList?_some (ctx : PolyTyCtx Eff krate fd) :
    ∀ (ts : List SymTy) (vals : List (Σ τ : SymTy, ctx.carrier τ)), vals.map Sigma.fst = ts →
      ∃ tup : rightProdType (ts.map ctx.carrier), rightProdOfTypedList? ctx ts vals = some tup
  | [], [], _ => ⟨(), rfl⟩
  | [τ], [⟨τ', a⟩], h => by simp only [List.map_cons, List.cons.injEq] at h; obtain ⟨rfl, _⟩ := h; exact ⟨a, by simp [rightProdOfTypedList?]⟩
  | τ₁ :: τ₂ :: ts, ⟨τ₁', a₁⟩ :: v₂ :: vals, h => by
    simp only [List.map_cons] at h; injection h with h1 htl; subst h1
    obtain ⟨tl, hrt⟩ := dagPre_rightProdOfTypedList?_some ctx (τ₂ :: ts) (v₂ :: vals) htl; exact ⟨(a₁, tl), by simp [rightProdOfTypedList?, hrt]⟩
  | [], _ :: _, h | _ :: _, [], h | [_], _ :: _ :: _, h | _ :: _ :: _, [_], h => by simp only [List.map_cons, List.map_nil] at h; cases h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_map_attach_eq {α β : Type _} (xs : List α) (f : α → β) :
    (xs.attach.map fun ⟨x, _⟩ => f x) = xs.map f := by
  induction xs with | nil => rfl | cons x xs ih => simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_map_attach_snd_eq {α β γ : Type _} (xs : List (α × β)) (f : β → γ) :
    (xs.attach.map fun ⟨⟨a, b⟩, _⟩ => (a, f b)) = xs.map fun (a, b) => (a, f b) := by
  induction xs with | nil => rfl | cons _ xs ih => simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
mutual
  private theorem dagPre_eraseSlotRegions_idem (tr : SymTraitRef) :
      tr.eraseSlotRegions.eraseSlotRegions = tr.eraseSlotRegions := by
    cases tr with
    | clause _ | selfId => simp [SymTraitRef.eraseSlotRegions]
    | parentClause b _ | itemClause b _ _ => simp [SymTraitRef.eraseSlotRegions, dagPre_eraseSlotRegions_idem b]
    | traitImpl id rs ts cs trs =>
      simp only [SymTraitRef.eraseSlotRegions, dagPre_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTraitRef.traitImpl id (rs.map fun _ => .erased) x cs)
        (List.map_congr_left fun t ht => have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt id rs ts cs trs t ht; dagPre_eraseSlotTy_idem t))
        (List.map_congr_left fun r hr => have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt id rs ts cs trs r hr; dagPre_eraseSlotRegions_idem r)
    | builtinOrAuto tid assocTys =>
      simp only [SymTraitRef.eraseSlotRegions, dagPre_map_attach_snd_eq, List.map_map, Function.comp_def]; congr 1
      refine List.map_congr_left fun ⟨a, t⟩ ht => ?_
      have h1 := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
      have : sizeOf t < 1 + tid + sizeOf assocTys := by simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h1; exact h1
      exact Prod.ext rfl (dagPre_eraseSlotTy_idem t)
  termination_by sizeOf tr

  private theorem dagPre_eraseSlotTy_idem (t : SymTy) : t.eraseSlotTy.eraseSlotTy = t.eraseSlotTy := by
    cases t with
    | scalar _ | fnDef _ _ | typeVar _ | never => simp [SymTy.eraseSlotTy]
    | tuple elems =>
      simp only [SymTy.eraseSlotTy, dagPre_map_attach_eq, List.map_map, Function.comp_def]; congr 1
      exact List.map_congr_left fun e he => have := SymTy.mem_tuple_sizeOf_lt he; dagPre_eraseSlotTy_idem e
    | array e _ | slice e | box e | ref _ e _ | rawPtr e _ | pattern e _ => simp [SymTy.eraseSlotTy, dagPre_eraseSlotTy_idem e]
    | fnPtr inputs output =>
      simp only [SymTy.eraseSlotTy, dagPre_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun e he => have := @SymTy.mem_fnPtr_inputs_sizeOf_lt inputs output e he; dagPre_eraseSlotTy_idem e)) (dagPre_eraseSlotTy_idem output)
    | adt id rs ts cs trs =>
      simp only [SymTy.eraseSlotTy, dagPre_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTy.adt id (rs.map fun _ => .erased) x cs)
        (List.map_congr_left fun e he => have := @SymTy.mem_adt_types_sizeOf_lt id rs ts cs trs e he; dagPre_eraseSlotTy_idem e))
        (List.map_congr_left fun r hr => have := @SymTy.mem_adt_traitRefs_sizeOf_lt id rs ts cs trs r hr; dagPre_eraseSlotRegions_idem r)
    | traitType tr _ => simp [SymTy.eraseSlotTy, dagPre_eraseSlotRegions_idem tr]
  termination_by sizeOf t
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagPre_adt_giveBackSlotTy?_eraseSlotTy {id : TypeDeclId} {rs : List RegionVar}
    {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef} {r : RegionVar} {slotTy : SymTy}
    (h : (SymTy.adt id rs ts cs trs).giveBackSlotTy? [r] = some slotTy) :
    (SymTy.adt id rs ts cs trs).eraseSlotTy = slotTy.eraseSlotTy := by
  rw [SymTy.giveBackSlotTy?] at h; dsimp only at h
  split at h
  · cases h
    have h1 : (SymTy.adt id rs ts cs trs).eraseSlotTy =
        SymTy.adt id (rs.map fun _ => .erased) (ts.attach.map fun x => x.1.eraseSlotTy) cs (trs.attach.map fun x => x.1.eraseSlotRegions) := by rw [SymTy.eraseSlotTy]
    rw [← h1]; exact (dagPre_eraseSlotTy_idem (.adt id rs ts cs trs)).symm
  · simp at h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagPre_mergeGiveBackSlot?_some_refMut (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) (fuel : Nat) (ρ' : RegionVar) (inner : SymTy)
    (a_orig : ctx.carrier (.ref ρ' inner .Mut)) (slotTy : SymTy) (a_slot : ctx.carrier slotTy)
    (hρ : ρ' = r) (her : slotTy.eraseSlotTy = (SymTy.ref ρ' inner .Mut).eraseSlotTy) :
    ∃ a_upd : ctx.carrier (.ref ρ' inner .Mut), mergeGiveBackSlot? ctx r (fuel + 1) (.ref ρ' inner .Mut) a_orig slotTy a_slot = some a_upd := by
  subst hρ; exact ⟨cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a_slot, by simp [mergeGiveBackSlot?, her]⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagPre_preMapBack_foldl_eq (ctx : PolyTyCtx Eff krate fd)
    (P : RegionAbs → Bool) (f : RegionAbs → SlotValMap ctx → SlotValMap ctx) :
    ∀ (xs : List RegionAbs) (env : SymExecEnv ctx),
      (xs.map RegionAbs.id).Nodup →
      let env' := xs.foldl (fun envAcc A => if P A then envAcc.preMapBack A.id (f A) else envAcc) env
      env'.vals = env.vals ∧
      env'.innerOrigin = env.innerOrigin ∧
      env'.usedOrigins = env.usedOrigins ∧
      ∀ aid, env'.backs aid =
        match xs.find? (fun A => P A && A.id == aid) with
        | some A => fun m => env.backs A.id (f A m)
        | none => env.backs aid
  | [], env, _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | A :: xs, env, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    let env₁ := if P A then env.preMapBack A.id (f A) else env
    have ih := dagPre_preMapBack_foldl_eq ctx P f xs env₁ hnd.2
    have hv : env₁.vals = env.vals := by dsimp [env₁]; split <;> rfl
    have hio : env₁.innerOrigin = env.innerOrigin := by dsimp [env₁]; split <;> rfl
    have hu : env₁.usedOrigins = env.usedOrigins := by dsimp [env₁]; split <;> rfl
    refine ⟨ih.1.trans hv, ih.2.1.trans hio, ih.2.2.1.trans hu, fun aid => ?_⟩
    rw [List.foldl_cons]; dsimp [env₁] at ih; rw [ih.2.2.2 aid, List.find?_cons]
    by_cases hPA : P A = true
    · simp only [hPA, Bool.true_and, ↓reduceIte]
      by_cases hAid : A.id = aid
      · subst hAid
        have hfn : xs.find? (fun B => P B && B.id == A.id) = none := List.find?_eq_none.mpr fun B hB hb => by
          simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact hnd.1 (hb.2 ▸ List.mem_map_of_mem hB)
        simp only [beq_self_eq_true, hfn, SymExecEnv.preMapBack, SymExecEnv.insertBack, ↓reduceIte]
      · simp only [beq_false_of_ne hAid]
        cases hfd : xs.find? (fun B => P B && B.id == aid) with
        | none => funext x; simp [SymExecEnv.preMapBack, SymExecEnv.insertBack, Ne.symm hAid]
        | some B =>
          have hBp := List.find?_some hfd; simp only [Bool.and_eq_true, beq_iff_eq] at hBp
          have hBA : B.id ≠ A.id := fun h => hnd.1 (h ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hfd))
          simp [SymExecEnv.preMapBack, SymExecEnv.insertBack, hBA]
    · simp only [Bool.eq_false_iff.mpr hPA, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_foldl_preMapBack_if_neg (ctx : PolyTyCtx Eff krate fd)
    (P : RegionAbs → List RegionVar) (f : RegionAbs → SlotValMap ctx → SlotValMap ctx) :
    ∀ (xs : List RegionAbs) (env : SymExecEnv ctx),
      xs.foldl (fun envAcc A => if !(P A).isEmpty then envAcc.preMapBack A.id (f A) else envAcc) env =
      xs.foldl (fun envAcc A => if (P A).isEmpty then envAcc else envAcc.preMapBack A.id (f A)) env
  | [], _ => rfl
  | B :: Bs, e => by simp only [List.foldl_cons]; cases (P B).isEmpty <;> exact dagPre_foldl_preMapBack_if_neg ctx P f Bs _

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagPre_allLoans_subset_of_projOnly (Ω Ω' : SymState) (f : RegionAbs → RegionAbs)
    (hloc : Ω'.locals = Ω.locals) (hanon : Ω'.anons = Ω.anons) (hstat : Ω'.staticLoans = Ω.staticLoans) (habs : Ω'.abs = Ω.abs.map f)
    (hsub : ∀ A ∈ Ω.abs, ∀ e ∈ (f A).entries, e ∈ A.entries ∨ ∀ ℓ, e.containsLoan ℓ = false) :
    ∀ ℓ ∈ Ω'.allLoans, ℓ ∈ Ω.allLoans := by
  intro ℓ hℓ; rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
  rcases hℓ with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | hst | ⟨A', hA', hAc⟩
  · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
  · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
  · exact Or.inr (Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, hstat] using hst)))
  · rw [habs, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; rw [RegionAbs.containsLoan, List.any_eq_true] at hAc; rcases hAc with ⟨e, he, hce⟩
    rcases hsub A hA e he with heA | hnl
    · exact Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, heA, hce⟩⟩))
    · rw [hnl ℓ] at hce; cases hce

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagPre_allLoans_subset_of_updateAbsEntries (Ω : SymState) (aid : AbsId) (es' : List AbsProjEntry)
    (hsub : ∀ A ∈ Ω.abs, A.id = aid → ∀ e ∈ es', e ∈ A.entries ∨ ∀ ℓ, e.containsLoan ℓ = false) :
    ∀ ℓ ∈ (Ω.updateAbsEntries aid es').allLoans, ℓ ∈ Ω.allLoans :=
  dagPre_allLoans_subset_of_projOnly Ω (Ω.updateAbsEntries aid es') (fun A => if A.id == aid then { A with entries := es' } else A) rfl rfl rfl rfl
    (fun A hA e he => by by_cases hid : A.id = aid; · { simp only [beq_iff_eq.mpr hid, ↓reduceIte] at he; exact hsub A hA hid e he }; · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at he; exact Or.inl he)

/-- Synchronized `AbsEntryFrac` list across entry-wise `.projLoans` expansion (`rewriteEntry`). -/
def dagPre_syncFracList (rewriteEntry : AbsProjEntry → List AbsProjEntry) (isReplaced : AbsProjEntry → Bool) :
    List AbsProjEntry → List AbsEntryFrac → List AbsEntryFrac
  | [], _ | _, [] => []
  | e :: es, f :: fs => (if isReplaced e then (rewriteEntry e).map (fun _ => .none) else [f]) ++ dagPre_syncFracList rewriteEntry isReplaced es fs

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagPre_syncFracList_len (rewriteEntry : AbsProjEntry → List AbsProjEntry) (isReplaced : AbsProjEntry → Bool)
    (hkeep : ∀ e, isReplaced e = false → rewriteEntry e = [e]) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac), es.length = fs.length → (es.flatMap rewriteEntry).length = (dagPre_syncFracList rewriteEntry isReplaced es fs).length
  | [], [], _ => rfl | [], _ :: _, h | _ :: _, [], h => by simp at h
  | e :: es, f :: fs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen; have ih := dagPre_syncFracList_len rewriteEntry isReplaced hkeep es fs hlen
    simp only [List.flatMap_cons, dagPre_syncFracList, List.length_append]
    by_cases hr : isReplaced e = true
    · simp only [hr, ↓reduceIte, List.length_map]; rw [ih]
    · have hrf := Bool.eq_false_iff.mpr hr; simp only [hrf, Bool.false_eq_true, ↓reduceIte, hkeep e hrf, List.length_singleton]; omega

theorem dagPre_preMap_fupd {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx ectx' : EdgeResCtx ctx GF} {env_exec env_new : SymExecEnv ctx} {edges edges' : List (HandoffEdge ctx GF)}
    {A A' : RegionAbs} {fs fs' : List AbsEntryFrac} (f : SlotValMap ctx → SlotValMap ctx) (P : IProp GF)
    (_hid : A'.id = A.id) (hlen' : A'.entries.length = fs'.length) (hback : env_new.backs A'.id = fun m => env_exec.backs A.id (f m))
    (hpre : ∀ m_in : SlotValMap ctx, P -∗ InterpAbsInEntries env ctx bridge L γt slotRes' U m_in A'.entries -∗
      WireSlotBag env ctx bridge L γt slotRes' U (ectx'.inWiresOf A'.id) m_in -∗ ([∗list] pid ∈ A'.parents, ectx'.edgeRes pid A'.id m_in) -∗ ([∗list] p ∈ edgesExtraIn edges' A'.id, p.2 m_in) -∗
      |={⊤}=> InterpAbsInEntries env ctx bridge L γt slotRes U (f m_in) A.entries ∗ WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) (f m_in) ∗
        ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id (f m_in)) ∗ ([∗list] p ∈ edgesExtraIn edges A.id, p.2 (f m_in)))
    (hdom : ∀ m_out : SlotValMap ctx, OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out → OutputKeyDom A' (ectx'.outWiresOf A'.id) (ectx'.retiredWires A'.id) m_out)
    (hout : ∀ m_out, InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ⊢@{IProp GF} InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes' U m_out A'.entries fs')
    (hwout : ∀ m_out, WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) m_out ⊢@{IProp GF} WireSlotBag env ctx bridge L γt slotRes' U (ectx'.outWiresOf A'.id) m_out)
    (hcons : ∀ m_out, ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) ⊢@{IProp GF} ([∗list] cid ∈ ectx'.consumers A'.id, ectx'.edgeRes A'.id cid m_out))
    (hexOut : ∀ m_out, ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m_out) ⊢@{IProp GF} ([∗list] p ∈ edgesExtraOut edges' A'.id, p.2 m_out)) :
    P -∗ OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env_new edges' A' fs' := by
  unfold OwnAbsDagEntry InterpAbsDagWand; iintro HP ⟨%held, Hh, %_, Hwand⟩
  let held' : IProp GF := iprop(P ∗ held); iexists held'
  isplitl [HP Hh]; · { dsimp only [held']; iframe HP Hh }
  isplitr; · { ipureintro; exact hlen' }
  iintro %m_in %TermPost %Ψ ⟨HP', Hh'⟩ Hpool Hin Hwin Hpar HexIn Hwp; irevert Hwp; rw [hback]; iintro Hwp
  imod (hpre m_in) $$ HP' Hin Hwin Hpar HexIn with ⟨Hin0, Hwin0, Hpar0, HexIn0⟩
  imod Hwand $$ %(f m_in) %TermPost %Ψ Hh' Hpool Hin0 Hwin0 Hpar0 HexIn0 Hwp with ⟨%m_out, %hdom0, Hpool', Hout, Hwout, Hcons0, HexOut0, Hψ⟩
  imodintro; iexists m_out; isplitr; · { ipureintro; exact hdom m_out hdom0 }; iframe Hpool' Hψ
  isplitl [Hout]; · { iapply hout; iexact Hout }; isplitl [Hwout]; · { iapply hwout; iexact Hwout }
  isplitl [Hcons0]; · { iapply hcons; iexact Hcons0 }; · iapply hexOut; iexact HexOut0

theorem dagPre_postMap {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx ectx' : EdgeResCtx ctx GF} {env_exec env_new : SymExecEnv ctx} {edges edges' : List (HandoffEdge ctx GF)}
    {A A' : RegionAbs} {fs fs' : List AbsEntryFrac} (g : SlotValMap ctx → SlotValMap ctx) (P : IProp GF)
    (_hid : A'.id = A.id) (hlen' : A'.entries.length = fs'.length) (hback : env_new.backs A'.id = fun m => do let m_out ← env_exec.backs A.id m; pure (g m_out))
    (hin : ∀ m_in, InterpAbsInEntries env ctx bridge L γt slotRes' U m_in A'.entries ⊢@{IProp GF} InterpAbsInEntries env ctx bridge L γt slotRes U m_in A.entries)
    (hwin : ∀ m_in, WireSlotBag env ctx bridge L γt slotRes' U (ectx'.inWiresOf A'.id) m_in ⊢@{IProp GF} WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) m_in)
    (hpar : ∀ m_in, ([∗list] pid ∈ A'.parents, ectx'.edgeRes pid A'.id m_in) ⊢@{IProp GF} ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id m_in))
    (hexIn : ∀ m_in, ([∗list] p ∈ edgesExtraIn edges' A'.id, p.2 m_in) ⊢@{IProp GF} ([∗list] p ∈ edgesExtraIn edges A.id, p.2 m_in))
    (hdom : ∀ m_out : SlotValMap ctx, OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out → OutputKeyDom A' (ectx'.outWiresOf A'.id) (ectx'.retiredWires A'.id) (g m_out))
    (hpost : ∀ m_out : SlotValMap ctx, P -∗ InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs -∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) m_out -∗ ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) -∗ ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m_out) -∗
      |={⊤}=> InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes' U (g m_out) A'.entries fs' ∗ WireSlotBag env ctx bridge L γt slotRes' U (ectx'.outWiresOf A'.id) (g m_out) ∗
        ([∗list] cid ∈ ectx'.consumers A'.id, ectx'.edgeRes A'.id cid (g m_out)) ∗ ([∗list] p ∈ edgesExtraOut edges' A'.id, p.2 (g m_out))) :
    P -∗ OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env_new edges' A' fs' := by
  unfold OwnAbsDagEntry InterpAbsDagWand; iintro HP ⟨%held, Hh, %_, Hwand⟩
  let held' : IProp GF := iprop(P ∗ held); iexists held'
  isplitl [HP Hh]; · { dsimp only [held']; iframe HP Hh }
  isplitr; · { ipureintro; exact hlen' }
  iintro %m_in %TermPost %Ψ ⟨HP', Hh'⟩ Hpool Hin Hwin Hpar HexIn Hwp
  ihave Hin0 := hin m_in $$ Hin; ihave Hwin0 := hwin m_in $$ Hwin; ihave Hpar0 := hpar m_in $$ Hpar; ihave HexIn0 := hexIn m_in $$ HexIn
  irevert Hwp; rw [hback, Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
  imod Hwand $$ %m_in %TermPost %(fun m_out => Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (pure (g m_out)) Ψ)
    Hh' Hpool Hin0 Hwin0 Hpar0 HexIn0 Hwp with ⟨%m_out, %hdom0, Hpool', Hout, Hwout, Hcons0, HexOut0, Hwp_pure⟩
  irevert Hwp_pure; dsimp only; rw [Aeneas.ITree.wpWith_pure]; iintro Hfupd_ψ; imod Hfupd_ψ with Hψ
  imod (hpost m_out) $$ HP' Hout Hwout Hcons0 HexOut0 with ⟨Hout', Hwout', Hcons', HexOut'⟩
  imodintro; iexists (g m_out); isplitr; · { ipureintro; exact hdom m_out hdom0 }; iframe Hpool' Hout' Hwout' Hcons' HexOut' Hψ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_wf_of_abs_id_parents {ctx : PolyTyCtx Eff krate fd} {Ω Ω' : SymState} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {used₀ : List LLBC.Loan} (hwf_c : EdgeResCtxWF Ω ectx) (hwf_e : HandoffEdgesWF Ω edges)
    (hwire_u : ∀ A ∈ Ω.abs, ∀ o r τ, (o, r, τ) ∈ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id → o ∈ used₀)
    (hret_u : ∀ A ∈ Ω.abs, ∀ k ∈ ectx.retiredWires A.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ used₀)
    (hf : ∃ f : RegionAbs → RegionAbs, Ω'.abs = Ω.abs.map f ∧ ∀ A ∈ Ω.abs, (f A).id = A.id ∧ (f A).parents = A.parents) :
    EdgeResCtxWF Ω' ectx ∧ HandoffEdgesWF Ω' edges ∧ (∀ aid, Ω'.AbsIdFresh aid ↔ Ω.AbsIdFresh aid) ∧
    (∀ A ∈ Ω'.abs, ∀ o r τ, (o, r, τ) ∈ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id → o ∈ used₀) ∧
    (∀ A ∈ Ω'.abs, ∀ k ∈ ectx.retiredWires A.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ used₀) := by
  rcases hf with ⟨f, hΩ', hfp⟩
  have hids : Ω'.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id := by rw [hΩ', List.map_map]; exact List.map_congr_left fun A hA => (hfp A hA).1
  have hmem_to : ∀ P ∈ Ω'.abs, ∃ Q ∈ Ω.abs, Q.id = P.id ∧ Q.parents = P.parents := fun P hP => by rw [hΩ', List.mem_map] at hP; rcases hP with ⟨Q, hQ, rfl⟩; exact ⟨Q, hQ, (hfp Q hQ).1.symm, (hfp Q hQ).2.symm⟩
  have hmem_from : ∀ Q ∈ Ω.abs, ∃ P ∈ Ω'.abs, P.id = Q.id ∧ P.parents = Q.parents := fun Q hQ => ⟨f Q, hΩ' ▸ List.mem_map_of_mem hQ, hfp Q hQ⟩
  have hflat_eq : ∀ (g : AbsId → List (BackSlotKey × SymTy)), (Ω'.abs.flatMap fun B => g B.id) = Ω.abs.flatMap fun B => g B.id := fun g => by
    rw [hΩ', List.flatMap_map]
    have hrec : ∀ xs : List RegionAbs, (∀ A ∈ xs, (f A).id = A.id) → (xs.flatMap fun B => g (f B).id) = xs.flatMap fun B => g B.id := fun xs hxs => by
      induction xs with | nil => rfl | cons B Bs ih => simp only [List.flatMap_cons, hxs B (.head _)]; exact congrArg (_ ++ ·) (ih fun X hX => hxs X (.tail _ hX))
    exact hrec Ω.abs fun A hA => (hfp A hA).1
  have hfr_iff : ∀ aid, Ω'.AbsIdFresh aid ↔ Ω.AbsIdFresh aid := fun aid =>
    ⟨fun h ⟨Q, hQ, hqid⟩ => let ⟨P, hP, hpid, _⟩ := hmem_from Q hQ; h ⟨P, hP, hpid.trans hqid⟩, fun h ⟨P, hP, hpid⟩ => let ⟨Q, hQ, hqid, _⟩ := hmem_to P hP; h ⟨Q, hQ, hqid.trans hpid⟩⟩
  have hwf_c' : EdgeResCtxWF Ω' ectx := by
    refine ⟨hids ▸ hwf_c.1, hwf_c.2.1, fun P hP => ?_, fun P hP k hk => ?_, (hflat_eq ectx.inWiresOf).symm ▸ hwf_c.2.2.2.2.1, (hflat_eq ectx.outWiresOf).symm ▸ hwf_c.2.2.2.2.2.1,
      fun A hA B hB p₁ hp₁ p₂ hp₂ heq => ?_, fun aid haid => hwf_c.2.2.2.2.2.2.2 aid ((hfr_iff aid).mp haid)⟩
    · obtain ⟨Q, hQ, hqid, _⟩ := hmem_to P hP; have ⟨hnd, hiff⟩ := hwf_c.2.2.1 Q hQ; rw [← hqid]; refine ⟨hnd, fun cid => (hiff cid).trans ⟨?_, ?_⟩⟩
      · rintro ⟨C₀, hC₀, hcid, hmem⟩; obtain ⟨C, hC, hidc, hparc⟩ := hmem_from C₀ hC₀; exact ⟨C, hC, hidc.trans hcid, hparc ▸ hmem⟩
      · rintro ⟨C, hC, hcid, hmem⟩; obtain ⟨C₀, hC₀, hidc, hparc⟩ := hmem_to C hC; exact ⟨C₀, hC₀, hidc.trans hcid, hparc ▸ hmem⟩
    · obtain ⟨Q, hQ, hqid, _⟩ := hmem_to P hP; obtain ⟨hk_t, hk_in, hk_out⟩ := hwf_c.2.2.2.1 Q hQ k (hqid ▸ hk); refine ⟨hk_t, fun B hB => ?_, fun B hB => ?_⟩
      · obtain ⟨B₀, hB₀, hidb, _⟩ := hmem_to B hB; rw [← hidb]; exact hk_in B₀ hB₀
      · obtain ⟨B₀, hB₀, hidb, _⟩ := hmem_to B hB; rw [← hidb]; exact hk_out B₀ hB₀
    · obtain ⟨A₀, hA₀, hida, _⟩ := hmem_to A hA; obtain ⟨B₀, hB₀, hidb, _⟩ := hmem_to B hB; exact hwf_c.2.2.2.2.2.2.1 A₀ hA₀ B₀ hB₀ p₁ (hida ▸ hp₁) p₂ (hidb ▸ hp₂) heq
  have hwf_e' : HandoffEdgesWF Ω' edges := fun e he => by
    obtain ⟨hs, ⟨P, hP, hp⟩, ⟨C, hC, hc, hmem⟩⟩ := hwf_e e he; obtain ⟨P', hP', hidp, _⟩ := hmem_from P hP; obtain ⟨C', hC', hidc, hparc⟩ := hmem_from C hC
    exact ⟨hs, ⟨P', hP', hidp.trans hp⟩, ⟨C', hC', hidc.trans hc, hparc ▸ hmem⟩⟩
  refine ⟨hwf_c', hwf_e', hfr_iff, fun A hA o r τ hm => ?_, fun A hA k hk o r hko => ?_⟩
  · obtain ⟨Q, hQ, hqid, _⟩ := hmem_to A hA; exact hwire_u Q hQ o r τ (hqid ▸ hm)
  · obtain ⟨Q, hQ, hqid, _⟩ := hmem_to A hA; exact hret_u Q hQ k (hqid ▸ hk) o r hko

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_find?_self :
    ∀ (xs : List RegionAbs) (A : RegionAbs),
      (xs.map RegionAbs.id).Nodup → A ∈ xs → xs.find? (fun B => B.id == A.id) = some A
  | [], _, _, hA => by cases hA
  | B :: Bs, A, hnd, hA => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hA with rfl | htl
    · simp
    · have hne : B.id ≠ A.id := fun h => hnd.1 (h ▸ List.mem_map_of_mem htl)
      simp [beq_false_of_ne hne, dagPre_find?_self Bs A hnd.2 htl]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_entryRegs_nodup (P : AbsProjEntry → Option (List RegionVar)) (σ : SymId) :
    ∀ es : List AbsProjEntry,
      (∀ e rs, P e = some rs → e ∈ es → e.symId? = some σ ∧ e.isActiveLoan = true ∧ rs = e.regions ∧ rs.Nodup) →
      es.Pairwise (fun e₁ e₂ => e₁.isActiveLoan = true → e₂.isActiveLoan = true →
        e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions) →
      (es.flatMap fun e => (P e).getD []).Nodup
  | [], _, _ => .nil
  | e :: es, hP, hpw => by
    rw [List.pairwise_cons] at hpw
    have ih := dagPre_entryRegs_nodup P σ es (fun x rs hx hm => hP x rs hx (.tail _ hm)) hpw.2
    simp only [List.flatMap_cons]
    cases hPe : P e with
    | none => simpa using ih
    | some rs =>
      obtain ⟨hsym, hact, rfl, hnd_rs⟩ := hP e rs hPe (.head _)
      dsimp only [Option.getD]
      refine List.nodup_append.mpr ⟨hnd_rs, ih, fun r hr1 r' hr2 heq => ?_⟩
      subst heq; rw [List.mem_flatMap] at hr2; rcases hr2 with ⟨e₂, he₂, hr₂⟩
      cases hPe₂ : P e₂ with
      | none => rw [hPe₂] at hr₂; simp at hr₂
      | some rs₂ =>
        obtain ⟨hsym₂, hact₂, rfl, _⟩ := hP e₂ rs₂ hPe₂ (.tail _ he₂)
        rw [hPe₂] at hr₂; dsimp only [Option.getD] at hr₂
        exact hpw.1 e₂ he₂ hact hact₂ hsym hsym₂ hr1 hr₂

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_filterMap_giveBack_filter_contains {α : Type} (t : SymTy) (f : RegionVar → SymTy → α) :
    ∀ R : List RegionVar, ((R.filter (t.containsRegion ·)).filterMap fun r => (t.giveBackSlotTy? [r]).map (f r)) = R.filterMap fun r => (t.giveBackSlotTy? [r]).map (f r)
  | [] => rfl
  | r :: rs => by
    simp only [List.filter_cons, List.filterMap_cons]
    by_cases hc : t.containsRegion r = true
    · simp only [hc, ↓reduceIte, List.filterMap_cons]; cases t.giveBackSlotTy? [r] <;> simp [dagPre_filterMap_giveBack_filter_contains t f rs]
    · have hcf : t.containsRegion r = false := Bool.eq_false_iff.mpr hc
      have hnone : t.giveBackSlotTy? [r] = none := by
        cases hgb : t.giveBackSlotTy? [r] with | none => rfl | some s => have := (dagPre_giveBackSlotTy?_imp_containsRegion r t (by simp [hgb])).1; rw [this] at hcf; cases hcf
      simp [hcf, hnone, dagPre_filterMap_giveBack_filter_contains t f rs]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_flatMap_filterMap_swap {α β γ : Type} (f : α → β → Option γ) :
    ∀ (xs : List α) (ys : List β), (xs.flatMap fun x => ys.filterMap (f x)).Perm (ys.flatMap fun y => xs.filterMap (fun x => f x y))
  | [], ys => by simp
  | x :: xs, ys => by
    simp only [List.flatMap_cons]; refine (List.Perm.append_left _ (dagPre_flatMap_filterMap_swap f xs ys)).trans ?_
    induction ys with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.filterMap_cons, List.flatMap_cons] at ihy ⊢
      cases hxy : f x y with
      | none => dsimp only; exact (List.Perm.append_left _ List.perm_append_comm).trans (by rw [← List.append_assoc]; exact List.perm_append_comm.trans (List.Perm.append_left _ ihy))
      | some z =>
        dsimp only; have hstep : (z :: ys.filterMap (f x) ++ (List.filterMap (fun x₀ => f x₀ y) xs ++ ys.flatMap (fun y₀ => List.filterMap (fun x₀ => f x₀ y₀) xs))).Perm
            (z :: (List.filterMap (fun x₀ => f x₀ y) xs ++ (ys.filterMap (f x) ++ ys.flatMap (fun y₀ => List.filterMap (fun x₀ => f x₀ y₀) xs)))) :=
          .cons z ((List.Perm.append_left _ List.perm_append_comm).trans (by rw [← List.append_assoc]; exact List.perm_append_comm))
        exact hstep.trans (List.Perm.cons z (List.Perm.append_left _ ihy))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_filterMap_expandProj_keys (isLoan : Bool) (fs : List (SymId × SymTy)) (R : List RegionVar) :
    ((fs.filterMap fun (σᵢ, tᵢ) => let Rᵢ := R.filter (tᵢ.containsRegion ·); if tᵢ.hasBorrows && !Rᵢ.isEmpty then
        some (if isLoan then AbsProjEntry.projLoans σᵢ tᵢ Rᵢ else .projBorrows σᵢ tᵢ Rᵢ) else none).flatMap (if isLoan then absInKeysOfEntry else absOutKeysOfEntry)) =
      fs.flatMap fun (σᵢ, tᵢ) => R.filterMap fun r => (tᵢ.giveBackSlotTy? [r]).map fun sTy => (.proj σᵢ r, sTy) := by
  induction fs with
  | nil => rfl
  | cons p fs ih =>
    rcases p with ⟨σᵢ, tᵢ⟩; simp only [List.filterMap_cons, List.flatMap_cons]
    by_cases hgo : (tᵢ.hasBorrows && !(R.filter (tᵢ.containsRegion ·)).isEmpty) = true
    · simp only [hgo, ↓reduceIte]
      have hhead : (if isLoan then absInKeysOfEntry else absOutKeysOfEntry) (if isLoan then AbsProjEntry.projLoans σᵢ tᵢ (R.filter (tᵢ.containsRegion ·)) else .projBorrows σᵢ tᵢ (R.filter (tᵢ.containsRegion ·))) =
          R.filterMap fun r => (tᵢ.giveBackSlotTy? [r]).map fun sTy => (.proj σᵢ r, sTy) := by
        cases isLoan <;> simpa [absInKeysOfEntry, absOutKeysOfEntry] using dagPre_filterMap_giveBack_filter_contains tᵢ (fun r sTy => (BackSlotKey.proj σᵢ r, sTy)) R
      simp only [List.flatMap_cons, hhead, ih]
    · have hgf : (tᵢ.hasBorrows && !(R.filter (tᵢ.containsRegion ·)).isEmpty) = false := Bool.eq_false_iff.mpr hgo
      simp only [hgf, Bool.false_eq_true, ↓reduceIte]
      have hnone : R.filterMap (fun r => (tᵢ.giveBackSlotTy? [r]).map fun sTy => (BackSlotKey.proj σᵢ r, sTy)) = [] := List.filterMap_eq_nil_iff.mpr fun r hr => by
        simp only [Option.map_eq_none_iff]; cases hgb : tᵢ.giveBackSlotTy? [r] with
        | none => rfl
        | some s =>
          have ⟨hc, hb⟩ := dagPre_giveBackSlotTy?_imp_containsRegion r tᵢ (by simp [hgb])
          have hmem : r ∈ R.filter (tᵢ.containsRegion ·) := List.mem_filter.mpr ⟨hr, hc⟩
          have hne : !(R.filter (tᵢ.containsRegion ·)).isEmpty = true := by cases hem : (R.filter (tᵢ.containsRegion ·)) with | nil => rw [hem] at hmem; cases hmem | cons _ _ => rfl
          simp [hb] at hgf; rw [hgf r hr] at hc; cases hc
      rw [hnone, List.nil_append, ih]

private theorem dagPre_extract_wf {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac} {Ω : SymState} {env_exec : SymExecEnv ctx} :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ⌜EdgeResCtxWF Ω ectx ∧ HandoffEdgesWF Ω edges ∧ HiEnvEraseCoherent env ctx bridge ∧ ProjSlotTyCoherent Ω ∧
       MutLoanSlotTyCoherent env L U Ω ∧ SlotResEraseCoherent ctx slotRes L U (· ∈ Ω.allLoans) ∧
       (∀ aid', Ω.AbsIdFresh aid' → env_exec.backs aid' = fun _ => pure (SlotValMap.empty ctx)) ∧
       (∀ ℓ ∈ Ω.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) ∧
       (∀ B ∈ Ω.abs, ∀ o r τ, (o, r, τ) ∈ ectx.innerIn B.id ++ ectx.innerOut B.id ++ ectx.outerPipeIn B.id ++ ectx.outerPipeOut B.id → o ∈ env_exec.usedOrigins) ∧
       (∀ B ∈ Ω.abs, ∀ k ∈ ectx.retiredWires B.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env_exec.usedOrigins)⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec := by
  unfold InterpAbsDag; iintro ⟨%hwf, Hlist⟩; isplitr; · { ipureintro; exact hwf }; isplitr; · { ipureintro; exact hwf }; iexact Hlist

private theorem dagPre_extract_sr {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac} {Ω : SymState} {env_exec : SymExecEnv ctx} :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ⌜SlotResEraseCoherent ctx slotRes L U (· ∈ Ω.allLoans)⌝ ∗ InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec := by
  unfold InterpAbsDag; iintro ⟨%hwf, Hlist⟩; isplitr; · { ipureintro; exact hwf.2.2.2.2.2.1 }; isplitr; · { ipureintro; exact hwf }; iexact Hlist

end DagPrePackPureAndAdapters

/-! ## Section 2: `partialApplyKey` Combinators (`ReorgOneWithEnv.endMutLoanAbs` for `M48`) -/

section PartialApplyKeySection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Transport a `LoanMutSlotPayload` across `τ₂ → ty` compatibility (including unsized `.slice` →
    `.array` via `SlotResEntry_mutLoan_compat`), yielding aligned `a₂ : ctx.carrier ty` and
    `SlotCarrierBridgeRel env ctx bridge ty a₂`. -/
theorem LoanMutSlotPayload_mutLoan_compat {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {activeLoan : LLBC.Loan → Prop}
    (hEnv : HiEnvEraseCoherent env ctx bridge) (hRes : SlotResEraseCoherent ctx slotRes L U activeLoan) {ℓ : LLBC.Loan} {τ₂ ty : SymTy} {a₁ : ctx.carrier τ₂}
    (hcompat : (τ₂.eqUpToRegions ty = true ∧ τ₂.eraseSlotTy = ty.eraseSlotTy) ∨
      (∃ e₁ e₂ len, τ₂ = .slice e₁ ∧ ty = .array e₂ len ∧ e₁.eqUpToRegions e₂ = true ∧ e₁.eraseSlotTy = e₂.eraseSlotTy ∧
        e₂.hasBorrows = false ∧ U (L ℓ) = some len ∧ (∀ H_elem, env.resolve? e₂ = some H_elem → (_root_.MiniRust.Ty.Array H_elem.semInterp.resolvedTy.ty (Int.ofNat len)).Wf T pc.env.prog)))
    (hact : activeLoan ℓ := by trivial) (hrel₁ : SlotCarrierBridgeRel env ctx bridge τ₂ a₁) :
    LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) τ₂ a₁ ⊢@{IProp GF}
      ∃ a₂ : ctx.carrier ty, ⌜((SlotValMap.empty ctx).insert (.loan ℓ) τ₂ a₁).getTyped? (.loan ℓ) ty = some a₂ ∧ SlotCarrierBridgeRel env ctx bridge ty a₂⌝ ∗
        LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty a₂ := by
  have h1 : LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) τ₂ a₁ ⊢@{IProp GF}
      SlotResEntry env ctx bridge L γt slotRes U (.loan ℓ) τ₂ ((SlotValMap.empty ctx).insert (.loan ℓ) τ₂ a₁) := by
    iintro Hp; unfold SlotResEntry; iexists a₁; isplitr; · { ipureintro; exact ⟨SlotValMap.getTyped?_insert_self _ _ _ _, hrel₁⟩ }; iexact Hp
  refine h1.trans ((SlotResEntry_mutLoan_compat hEnv hRes hcompat hact).trans (by unfold SlotResEntry; exact .rfl))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_updateAbsEntries_remove_mem {Ω : SymState} {aid : AbsId} {A : RegionAbs} {pre suf : List AbsProjEntry} {e_rm : AbsProjEntry}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hes : A.entries = pre ++ [e_rm] ++ suf) :
    ∀ B ∈ (Ω.updateAbsEntries aid (pre ++ suf)).abs, ∀ e ∈ B.entries, ∃ C ∈ Ω.abs, e ∈ C.entries := by
  intro B hB e he; simp only [SymState.updateAbsEntries, List.mem_map] at hB; rcases hB with ⟨C, hC, rfl⟩
  by_cases hid : C.id = aid
  · have hCA := dagEnd_findAbs?_eq_of_mem_unique hA huniq hC hid; subst hCA; simp only [beq_iff_eq.mpr hid, ↓reduceIte] at he
    exact ⟨C, hC, by rw [hes]; exact (List.mem_append.mp he).elim (fun h => List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)⟩
  · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at he; exact ⟨C, hC, he⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_projSlotTyCoherent_removeEntry {Ω : SymState} {aid : AbsId} {A : RegionAbs} {pre suf : List AbsProjEntry} {e_rm : AbsProjEntry}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hes : A.entries = pre ++ [e_rm] ++ suf) (hcoh : ProjSlotTyCoherent Ω) :
    ProjSlotTyCoherent (Ω.updateAbsEntries aid (pre ++ suf)) := by
  have hsub := dagPre_updateAbsEntries_remove_mem hA huniq hes
  have hmem : ∀ σ r τ, SymStateProjTyAt (Ω.updateAbsEntries aid (pre ++ suf)) σ r τ → SymStateProjTyAt Ω σ r τ := fun σ r τ hp => by
    rcases hp with ⟨B, hB, e, he, hm⟩ | ⟨hb, hreg⟩
    · obtain ⟨C, hC, heC⟩ := hsub B hB e he; exact Or.inl ⟨C, hC, e, heC, hm⟩
    · refine Or.inr ⟨?_, hreg⟩; rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, e, he, hsub'⟩
      · exact Or.inl ⟨x, v, hx, hv⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
      · obtain ⟨C, hC, heC⟩ := hsub B hB e he; exact Or.inr (Or.inr ⟨C, hC, e, heC, hsub'⟩)
  intro σ r τ₁ τ₂ h1 h2; exact hcoh σ r τ₁ τ₂ (hmem σ r τ₁ h1) (hmem σ r τ₂ h2)

private theorem dagPre_mutLoanCoherent_removeEntry {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {Ω : SymState} {aid : AbsId} {A : RegionAbs} {pre suf : List AbsProjEntry} {e_rm : AbsProjEntry}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hes : A.entries = pre ++ [e_rm] ++ suf) (hmut : MutLoanSlotTyCoherent env L U Ω) :
    MutLoanSlotTyCoherent env L U (Ω.updateAbsEntries aid (pre ++ suf)) := by
  have hsub := dagPre_updateAbsEntries_remove_mem hA huniq hes
  have hhas : ∀ ℓ ty, hasLoanMutAt (Ω.updateAbsEntries aid (pre ++ suf)) ℓ ty → hasLoanMutAt Ω ℓ ty := fun ℓ ty hl => by
    rcases hl with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, e, he, hsub'⟩
    · exact Or.inl ⟨x, v, hx, hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
    · obtain ⟨C, hC, heC⟩ := hsub B hB e he; exact Or.inr (Or.inr ⟨C, hC, e, heC, hsub'⟩)
  intro A₁ hA₁ e₁ he₁ ℓ v he hv; obtain ⟨A₁', hA₁', he₁'⟩ := hsub A₁ hA₁ e₁ he₁
  obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut A₁' hA₁' e₁ he₁' ℓ v he hv
  refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty (hhas ℓ ty hty)⟩
  unfold loanMutEraseTyCompat at hcomp ⊢; simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
  exact ⟨hcomp.1, fun A₂ hA₂ e₂ he₂ => let ⟨A₂', hA₂', he₂'⟩ := hsub A₂ hA₂ e₂ he₂; hcomp.2 A₂' hA₂' e₂ he₂'⟩

/-- Feed `LoanMutSlotPayload` into `aid`, removing `.loanMut ℓ ty` at `idx` (`ReorgOneWithEnv.endMutLoanAbs`). -/
theorem InterpAbsDag_partialApplyKey_removeLoanMut {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac} {Ω : SymState} {env_exec : SymExecEnv ctx}
    {aid : AbsId} {idx : Nat} {A : RegionAbs} {pre suf : List AbsProjEntry} {ℓ : LLBC.Loan} {ty : SymTy} (a : ctx.carrier ty)
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hes : A.entries = pre ++ [.loanMut ℓ ty] ++ suf) (hlen : pre.length = idx)
    (hne_pre_suf : ∀ p ∈ (pre ++ suf).flatMap absInKeysOfEntry, p.1 ≠ .loan ℓ) (hrel_a : SlotCarrierBridgeRel env ctx bridge ty a) :
    LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty a -∗ InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges (fun bid => if bid == aid then dagEndDropAt idx (F_abs aid) else F_abs bid)
      (Ω.updateAbsEntries aid (pre ++ suf)) (env_exec.partialApplyKey aid (.loan ℓ) ty a) := by
  have hAid : A.id = aid := dagEnd_findAbs?_id hA; have hAmem : A ∈ Ω.abs := dagEnd_findAbs?_mem hA
  let m_fix : SlotValMap ctx := (SlotValMap.empty ctx).insert (.loan ℓ) ty a
  have hmap_eq : ∀ m : SlotValMap ctx, m.insert (.loan ℓ) ty a = m_fix.union m := fun m => by
    funext k; by_cases hk : k = .loan ℓ; · { subst hk; simp [m_fix, SlotValMap.insert, SlotValMap.union] }; · simp [m_fix, SlotValMap.insert, SlotValMap.union, beq_false_of_ne hk, SlotValMap.empty]
  have hback_eq : ∀ bid, (env_exec.partialApplyMap A.id m_fix).backs bid = (env_exec.partialApplyKey aid (.loan ℓ) ty a).backs bid := fun bid => by
    dsimp only [SymExecEnv.partialApplyMap, SymExecEnv.partialApplyKey, SymExecEnv.insertBack]; rw [hAid]
    by_cases h : bid = aid; · { subst h; simp only [beq_self_eq_true, ↓reduceIte]; funext m; rw [hmap_eq m] }; · simp [beq_false_of_ne h]
  have hnone_ps : ∀ p ∈ (pre ++ suf).flatMap absInKeysOfEntry, m_fix p.1 = none := fun p hp => by simp [m_fix, SlotValMap.insert, beq_false_of_ne (hne_pre_suf p hp), SlotValMap.empty]
  have hnone_w : ∀ p ∈ ectx.inWiresOf A.id, m_fix p.1 = none := fun p hp => by simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at hp; rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> rfl
  have hnone_e : ∀ p c k, m_fix (.edge p c k) = none := fun _ _ _ => rfl
  iintro Hpay Hdag
  icases dagPre_extract_wf $$ Hdag with ⟨%⟨hwf_c, hwf_e, _, hcoh, hmut, _, _, hio, _, _⟩, Hdag⟩
  icases (InterpAbsDag_focus_abs_update_F hA huniq) $$ Hdag with ⟨HA, Hclose⟩
  have hfix_ent : LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty a ⊢@{IProp GF} InterpAbsInEntry env ctx bridge L γt slotRes U m_fix (.loanMut ℓ ty) := by
    iintro Hp; dsimp only [InterpAbsInEntry]; unfold SlotResEntry; iexists a; isplitr; · { ipureintro; exact ⟨SlotValMap.getTyped?_insert_self _ _ _ _, hrel_a⟩ }; iexact Hp
  ihave Hent_fix := hfix_ent $$ Hpay
  ihave HA_pa := dagEnd_partialApplyMap m_fix hes rfl hwf_c.2.1 (fun e he => (hwf_e e he).1) hnone_ps hnone_w hnone_e $$ Hent_fix HA
  let A' : RegionAbs := { A with entries := pre ++ suf }; have hA'_eq : A' = { A with entries := pre ++ suf } := rfl
  have hcoh' := dagPre_projSlotTyCoherent_removeEntry hA huniq hes hcoh; have hmut' := dagPre_mutLoanCoherent_removeEntry hA huniq hes hmut
  have hupd_eq : Ω.updateAbsEntries aid (pre ++ suf) = Ω.updateAbs aid (fun _ => A') := by
    dsimp only [SymState.updateAbsEntries, SymState.updateAbs]; congr 1; refine List.map_congr_left fun B hB => ?_
    by_cases hid : B.id = aid; · { simp only [dagEnd_findAbs?_eq_of_mem_unique hA huniq hB hid, A'] }; · simp [beq_false_of_ne hid]
  have hsub_ent : ∀ e ∈ A'.entries, e ∈ A.entries := fun e he => by
    dsimp only [A'] at he; rw [hes]; rcases List.mem_append.mp he with h1 | h2; · { exact List.mem_append_left _ (List.mem_append_left _ h1) }; · exact List.mem_append_right _ h2
  have hloans_sub : ∀ ℓ' ∈ loansInAbs A', ℓ' ∈ Ω.allLoans := fun ℓ' hℓ' => by
    rw [mem_loansInAbs_iff] at hℓ'; rw [mem_allLoans_iff_containsLoan]; simp only [RegionAbs.containsLoan, List.any_eq_true] at hℓ'; rcases hℓ' with ⟨e, he, hce⟩
    exact Or.inr (Or.inr (Or.inr ⟨A, hAmem, List.any_eq_true.mpr ⟨e, hsub_ent e he, hce⟩⟩))
  have hio' : ∀ ℓ' ∈ (Ω.updateAbs aid (fun _ => A')).allLoans, (env_exec.partialApplyKey aid (.loan ℓ) ty a).innerOrigin ℓ' ∈ (env_exec.partialApplyKey aid (.loan ℓ) ty a).usedOrigins := fun ℓ' hℓ' => by
    apply hio ℓ'
    have hsub_all := dagPre_allLoans_subset_of_updateAbsEntries Ω aid (pre ++ suf) fun B hB hid e he => by have hBA := dagEnd_findAbs?_eq_of_mem_unique hA huniq hB hid; subst hBA; exact Or.inl (hsub_ent e he)
    exact hsub_all ℓ' (hupd_eq ▸ hℓ')
  irevert HA_pa; rw [hlen, ← hA'_eq]; iintro HA_pa
  ihave HA_fin := (OwnAbsDagEntry_congr_back (ectx := ectx) (hback_eq A'.id)) $$ HA_pa
  rw [hupd_eq]
  ihave Hfin := Hclose $$ %A' %(dagEndDropAt idx (F_abs aid)) %(env_exec.partialApplyKey aid (.loan ℓ) ty a)
    %⟨hAid, rfl, hupd_eq ▸ hcoh', hupd_eq ▸ hmut', hloans_sub, hio', (fun _ h => h), fun bid hne => by simp [SymExecEnv.partialApplyKey, SymExecEnv.insertBack]; exact fun h => absurd h hne⟩
    HA_fin
  iexact Hfin

/-- Feed `env_exec.partialApplyKey aid (.loan ℓ) ty a` into `aid` for nested `C ≠ .hole` (`endMutLoanAbs`). -/
theorem InterpAbsDag_partialApplyKey_updateNested {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac} {Ω : SymState} {env_exec : SymExecEnv ctx}
    {aid : AbsId} {idx : Nat} {A : RegionAbs} {e_old e_new : AbsProjEntry} {ℓ : LLBC.Loan} {ty : SymTy} (a : ctx.carrier ty)
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hget : A.entries[idx]? = some e_old)
    (hnot_in : ∀ p ∈ absInKeys A, p.1 ≠ .loan ℓ) (hin_eq : absInKeysOfEntry e_new = absInKeysOfEntry e_old)
    (hout_eq : absOutKeysOfEntry e_new = absOutKeysOfEntry e_old) (hloans_new : ∀ ℓ', e_new.containsLoan ℓ' = true → ℓ' ∈ Ω.allLoans)
    (hcoh' : ProjSlotTyCoherent (Ω.updateAbsEntries aid (A.entries.set idx e_new))) (hmut' : MutLoanSlotTyCoherent env L U (Ω.updateAbsEntries aid (A.entries.set idx e_new))) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs (Ω.updateAbsEntries aid (A.entries.set idx e_new)) (env_exec.partialApplyKey aid (.loan ℓ) ty a) := by
  have hAid : A.id = aid := dagEnd_findAbs?_id hA; have hAmem : A ∈ Ω.abs := dagEnd_findAbs?_mem hA
  have hlt : idx < A.entries.length := Classical.byContradiction fun hnot => by rw [List.getElem?_eq_none (Nat.le_of_not_lt hnot)] at hget; cases hget
  have hsplit : A.entries = A.entries.take idx ++ [e_old] ++ A.entries.drop (idx + 1) := by
    have h1 := List.take_append_drop idx A.entries; have ⟨_, hg⟩ := List.getElem_of_getElem? hget
    have h2 : A.entries.drop idx = e_old :: A.entries.drop (idx + 1) := by rw [List.drop_eq_getElem_cons hlt, hg]
    rw [h2] at h1; simpa [List.append_assoc] using h1.symm
  have hsplit_set : A.entries.set idx e_new = A.entries.take idx ++ [e_new] ++ A.entries.drop (idx + 1) := by
    have hset : ∀ {α : Type} (xs : List α) (i : Nat) (x : α), i < xs.length → xs.set i x = xs.take i ++ [x] ++ xs.drop (i + 1) := fun xs i x hi => by
      induction xs generalizing i with
      | nil => cases hi
      | cons y ys ih => cases i with
        | zero => rfl
        | succ j => simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append, ih j (Nat.lt_of_succ_lt_succ hi)]
    exact hset A.entries idx e_new hlt
  let A' : RegionAbs := { A with entries := A.entries.set idx e_new }
  have hupd_eq : Ω.updateAbsEntries aid (A.entries.set idx e_new) = Ω.updateAbs aid (fun _ => A') := by
    dsimp only [SymState.updateAbsEntries, SymState.updateAbs]; congr 1; refine List.map_congr_left fun B hB => ?_
    by_cases hid : B.id = aid; · { simp only [dagEnd_findAbs?_eq_of_mem_unique hA huniq hB hid, A'] }; · simp [beq_false_of_ne hid]
  have hlen_eq : A'.entries.length = A.entries.length := by simp [A']
  have h_in_keys : absInKeys A' = absInKeys A := by dsimp only [absInKeys, A']; rw [hsplit_set]; (conv => rhs; rw [hsplit]); simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hin_eq]
  have h_out_keys : absOutKeys A' = absOutKeys A := by dsimp only [absOutKeys, A']; rw [hsplit_set]; (conv => rhs; rw [hsplit]); simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hout_eq]
  iintro Hdag; icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF_len, Hdag⟩
  icases dagPre_extract_wf $$ Hdag with ⟨%⟨hwf_c, hwf_e, _, _, _, _, _, hio, _, _⟩, Hdag⟩
  icases (InterpAbsDag_focus_abs_update_F hA huniq) $$ Hdag with ⟨HA, Hclose⟩
  have hback_aid : (env_exec.partialApplyKey aid (.loan ℓ) ty a).backs A'.id = fun m => env_exec.backs A.id (m.insert (.loan ℓ) ty a) := by
    dsimp only [SymExecEnv.partialApplyKey, SymExecEnv.insertBack, A']; rw [hAid]; simp
  have hlenA : A.entries.length = (F_abs aid).length := by have := hF_len A hAmem; rwa [hAid] at this
  have hstep : iprop(emp) -∗ OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs aid) -∗
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx (env_exec.partialApplyKey aid (.loan ℓ) ty a) edges A' (F_abs aid) := by
    refine dagPre_preMap_fupd (fun m => m.insert (.loan ℓ) ty a) iprop(emp) rfl (hlen_eq.trans hlenA) hback_aid
      (fun m_in => ?_) (fun m_out hdom => ?_) (fun m_out => ?_) (fun _ => .rfl) (fun _ => .rfl) (fun _ => .rfl)
    · iintro _ Hin Hwin Hpar HexIn; imodintro
      isplitl [Hin]
      · have hmap_in : ∀ p ∈ absInKeys A, (m_in.insert (.loan ℓ) ty a) p.1 = m_in p.1 := fun p hp => by simp [SlotValMap.insert, beq_false_of_ne (hnot_in p hp)]
        have h1 := (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (U := U) (m_in.insert (.loan ℓ) ty a) A.entries).2
        change WireSlotBag env ctx bridge L γt slotRes U (absInKeys A) (m_in.insert (.loan ℓ) ty a) ⊢@{IProp GF} _ at h1
        iapply h1
        iapply (WireSlotBag_congr_map fun p hp => (hmap_in p hp).symm).1
        rw [← h_in_keys]
        dsimp only [absInKeys]
        iapply (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (U := U) m_in A'.entries).1; iexact Hin
      isplitl [Hwin]
      · have hmap_w : ∀ p ∈ ectx.inWiresOf A.id, (m_in.insert (.loan ℓ) ty a) p.1 = m_in p.1 := fun p hp => by simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at hp; rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> rfl
        iapply (WireSlotBag_congr_map fun p hp => (hmap_w p hp).symm).1; iexact Hwin
      isplitl [Hpar]
      · dsimp only [A']; iapply (dagEnd_bigSepL_mono fun pid _ => hwf_c.2.1 pid A.id m_in (m_in.insert (.loan ℓ) ty a) fun _ _ hk => hk); iexact Hpar
      · dsimp only [A']; iapply (dagEnd_bigSepL_mono (Φ := fun q : AbsId × (SlotValMap ctx → IProp GF) => q.2 m_in) (Ψ := fun q : AbsId × (SlotValMap ctx → IProp GF) => q.2 (m_in.insert (.loan ℓ) ty a)) fun q hq => by simp only [edgesExtraIn, List.mem_map, List.mem_filter] at hq; rcases hq with ⟨e, ⟨he, _⟩, rfl⟩; exact (hwf_e e he).1 m_in (m_in.insert (.loan ℓ) ty a) fun _ _ hk => hk); iexact HexIn
    · exact OutputKeyDom_mono (A := A) (A' := A') rfl (fun k hk => by simp only [List.map_append, List.mem_append] at hk ⊢; rcases hk with (ha | hw) | hr; · { exact Or.inl (Or.inl (h_out_keys ▸ ha)) }; · { exact Or.inl (Or.inr hw) }; · exact Or.inr hr) hdom
    · refine (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A.entries (F_abs aid) hlenA).1.trans ?_
      refine .trans ?_ (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A'.entries (F_abs aid) (hlen_eq.trans hlenA)).2
      rw [show A'.entries.flatMap absOutKeysOfEntry = absOutKeys A' from rfl, h_out_keys]; exact .rfl
  ihave HA' := hstep $$ [] HA; · itrivial
  have hloans_sub : ∀ ℓ' ∈ loansInAbs A', ℓ' ∈ Ω.allLoans := fun ℓ' hℓ' => by
    rw [mem_loansInAbs_iff] at hℓ'; simp only [A', RegionAbs.containsLoan, hsplit_set, List.any_append, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hℓ'
    rcases hℓ' with (hpre | hnew) | hsuf
    · rw [List.any_eq_true] at hpre; rcases hpre with ⟨e, he, hce⟩
      exact (mem_allLoans_iff_containsLoan Ω ℓ').mpr (Or.inr (Or.inr (Or.inr ⟨A, hAmem, List.any_eq_true.mpr ⟨e, by rw [hsplit]; exact List.mem_append_left _ (List.mem_append_left _ he), hce⟩⟩)))
    · exact hloans_new ℓ' hnew
    · rw [List.any_eq_true] at hsuf; rcases hsuf with ⟨e, he, hce⟩
      exact (mem_allLoans_iff_containsLoan Ω ℓ').mpr (Or.inr (Or.inr (Or.inr ⟨A, hAmem, List.any_eq_true.mpr ⟨e, by rw [hsplit]; exact List.mem_append_right _ he, hce⟩⟩)))
  have hio' : ∀ ℓ' ∈ (Ω.updateAbs aid (fun _ => A')).allLoans, (env_exec.partialApplyKey aid (.loan ℓ) ty a).innerOrigin ℓ' ∈ (env_exec.partialApplyKey aid (.loan ℓ) ty a).usedOrigins := fun ℓ' hℓ' => by
    apply hio ℓ'; rw [mem_allLoans_iff_containsLoan] at hℓ' ⊢; rcases hℓ' with h1 | h2 | h3 | ⟨B, hB, hc⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · simp only [SymState.updateAbs, List.mem_map] at hB; rcases hB with ⟨C, hC, rfl⟩
      by_cases hid : C.id = aid
      · simp only [beq_iff_eq.mpr hid, ↓reduceIte] at hc; exact (mem_allLoans_iff_containsLoan Ω ℓ').mp (hloans_sub ℓ' ((mem_loansInAbs_iff ℓ' A').mpr hc))
      · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hc; exact Or.inr (Or.inr (Or.inr ⟨C, hC, hc⟩))
  have hfeq : (fun id => if id == aid then F_abs aid else F_abs id) = F_abs := by funext id; by_cases h : id = aid <;> simp [h]
  ihave Hfin := Hclose $$ %A' %(F_abs aid) %(env_exec.partialApplyKey aid (.loan ℓ) ty a)
    %⟨hAid, rfl, hupd_eq ▸ hcoh', hupd_eq ▸ hmut', hloans_sub, hio', (fun _ h => h), fun bid hne => by simp [SymExecEnv.partialApplyKey, SymExecEnv.insertBack]; exact fun h => absurd h hne⟩
    HA'
  rw [hupd_eq]
  have hcongr : InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges
        (fun id => if id == aid then F_abs aid else F_abs id) (Ω.updateAbs aid (fun _ => A')) (env_exec.partialApplyKey aid (.loan ℓ) ty a) ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs (Ω.updateAbs aid (fun _ => A')) (env_exec.partialApplyKey aid (.loan ℓ) ty a) := by
    rw [hfeq]
  iapply hcongr; iexact Hfin

end PartialApplyKeySection

section ProjLoanExpandLiftSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem dagPre_projLoanExpand_lift {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes slotRes' : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac} {Ω₁ : SymState} {env_exec env_base : SymExecEnv ctx}
    (σ : SymId) (entryRegs : AbsProjEntry → List RegionVar) (stepM : RegionAbs → SlotValMap ctx → SlotValMap ctx)
    (rewriteEntries : List AbsProjEntry → List AbsProjEntry) (rewrE : AbsProjEntry → List AbsProjEntry)
    (isRep : AbsProjEntry → Bool) (P_of : AbsId → RegionVar → IProp GF)
    (hbase : env_base.innerOrigin = env_exec.innerOrigin ∧ env_base.usedOrigins = env_exec.usedOrigins ∧ env_base.backs = env_exec.backs)
    (hrewr_eq : ∀ A ∈ Ω₁.abs, rewriteEntries A.entries = A.entries.flatMap rewrE)
    (hkeep_rewr : ∀ e, isRep e = false → rewrE e = [e])
    (hrep_clean : ∀ e, isRep e = true → (∀ e' ∈ rewrE e, ∀ ℓ, e'.containsLoan ℓ = false) ∧ (rewrE e).flatMap absOutKeysOfEntry = [] ∧ absOutKeysOfEntry e = [])
    (hstep_empty : ∀ A, A.entries.flatMap entryRegs = [] → ∀ m, stepM A m = m)
    (hstep_pres_ne : ∀ A k, (∀ r, k ≠ .proj σ r) → ∀ m, stepM A m k = m k)
    (hnonrep_noσ : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, isRep e = false → ∀ p ∈ absInKeysOfEntry e, ∀ r, p.1 ≠ .proj σ r)
    (hslot_orig : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, ∀ p ∈ absInKeysOfEntry e ++ absOutKeysOfEntry e, ∀ a, slotRes' p.1 p.2 a ⊣⊢@{IProp GF} slotRes p.1 p.2 a)
    (hslot_wire : ∀ p, (∀ s r, p ≠ .proj s r) → ∀ τ a, slotRes' p τ a = slotRes p τ a)
    (hcoh' : ProjSlotTyCoherent { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := rewriteEntries A.entries } })
    (hmut' : MutLoanSlotTyCoherent env L U { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := rewriteEntries A.entries } })
    (hsr' : SlotResEraseCoherent ctx slotRes' L U (· ∈ ({ Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := rewriteEntries A.entries } } : SymState).allLoans))
    (hrep_step : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, isRep e = true → ∀ m_in : SlotValMap ctx,
      ([∗list] r ∈ entryRegs e, P_of A.id r) -∗ InterpAbsInEntries env ctx bridge L γt slotRes' U m_in (rewrE e) -∗
      |={⊤}=> InterpAbsInEntry env ctx bridge L γt slotRes U (stepM A m_in) e) :
    let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := rewriteEntries A.entries } }
    let env' := Ω₁.abs.foldl (fun envAcc A => if !(A.entries.flatMap entryRegs).isEmpty then envAcc.preMapBack A.id (stepM A) else envAcc) env_base
    ([∗list] A ∈ Ω₁.abs, [∗list] r ∈ A.entries.flatMap entryRegs, P_of A.id r) -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω₁ env_exec -∗
    ∃ F_abs' : AbsId → List AbsEntryFrac, ⌜∀ A ∈ Ω'.abs, A.entries.length = (F_abs' A.id).length⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx edges F_abs' Ω' env' := by
  intro Ω' env'
  let F_abs' : AbsId → List AbsEntryFrac := fun aid =>
    match Ω₁.abs.find? (fun A => A.id == aid) with | some A => dagPre_syncFracList rewrE isRep A.entries (F_abs A.id) | none => F_abs aid
  iintro HP Hdag
  icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF_len, Hdag⟩
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, _, _, _, hfr, hio, hwire_u, hret_u⟩, Hlist⟩
  have h_env_pres := dagPre_preMapBack_foldl_eq ctx (fun A => !(A.entries.flatMap entryRegs).isEmpty) stepM Ω₁.abs env_base hwf_c.1
  have henv'_eq : env' = Ω₁.abs.foldl (fun envAcc A => if !(A.entries.flatMap entryRegs).isEmpty then envAcc.preMapBack A.id (stepM A) else envAcc) env_base := rfl
  rw [← henv'_eq] at h_env_pres
  have hwf_pack := dagPre_wf_of_abs_id_parents (Ω' := Ω') hwf_c hwf_e hwire_u hret_u ⟨fun A => { A with entries := rewriteEntries A.entries }, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  have hloans_sub : ∀ ℓ ∈ Ω'.allLoans, ℓ ∈ Ω₁.allLoans :=
    dagPre_allLoans_subset_of_projOnly Ω₁ Ω' (fun A => { A with entries := rewriteEntries A.entries }) rfl rfl rfl rfl fun A hA e he => by
      rw [hrewr_eq A hA, List.mem_flatMap] at he; rcases he with ⟨e₀, he₀, hes⟩
      by_cases hr : isRep e₀ = true
      · exact Or.inr ((hrep_clean e₀ hr).1 e hes)
      · have hrf := Bool.eq_false_iff.mpr hr; rw [hkeep_rewr e₀ hrf, List.mem_singleton] at hes; subst hes; exact Or.inl he₀
  have hfr' : ∀ aid, Ω'.AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty ctx) := fun aid haid => by
    have haid₁ : Ω₁.AbsIdFresh aid := (hwf_pack.2.2.1 aid).mp haid
    rw [h_env_pres.2.2.2 aid, hbase.2.2]
    cases hfd : Ω₁.abs.find? (fun A => !(A.entries.flatMap entryRegs).isEmpty && A.id == aid) with
    | none => exact hfr aid haid₁
    | some A => have hApar := List.find?_some hfd; simp only [Bool.and_eq_true, beq_iff_eq] at hApar; exact absurd ⟨A, List.mem_of_find?_eq_some hfd, hApar.2⟩ haid₁
  have hio' : ∀ ℓ ∈ Ω'.allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins := fun ℓ hℓ => by rw [h_env_pres.2.1, h_env_pres.2.2.1, hbase.1, hbase.2.1]; exact hio ℓ (hloans_sub ℓ hℓ)
  have hwire_u' : ∀ A ∈ Ω'.abs, ∀ o r τ, (o, r, τ) ∈ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id → o ∈ env'.usedOrigins :=
    fun A hA o r τ hm => by rw [h_env_pres.2.2.1, hbase.2.1]; exact hwf_pack.2.2.2.1 A hA o r τ hm
  have hret_u' : ∀ A ∈ Ω'.abs, ∀ k ∈ ectx.retiredWires A.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins :=
    fun A hA k hk o r hko => by rw [h_env_pres.2.2.1, hbase.2.1]; exact hwf_pack.2.2.2.2 A hA k hk o r hko
  have hlen_all : ∀ A ∈ Ω'.abs, A.entries.length = (F_abs' A.id).length := fun A' hA' => by
    simp only [Ω', List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
    dsimp [F_abs']; rw [dagPre_find?_self Ω₁.abs A hwf_c.1 hA, hrewr_eq A hA]
    exact dagPre_syncFracList_len rewrE isRep hkeep_rewr A.entries (F_abs A.id) (hF_len A hA)
  iexists F_abs'; isplitr; · ipureintro; exact hlen_all
  isplitr; · ipureintro; exact ⟨hwf_pack.1, hwf_pack.2.1, hEnv, hcoh', hmut', hsr', hfr', hio', hwire_u', hret_u'⟩
  dsimp [Ω']; rw [BigSepL.bigSepL_map]
  ihave Hboth := (dagEnd_bigSepL_sep Ω₁.abs (fun A => [∗list] r ∈ A.entries.flatMap entryRegs, P_of A.id r)
    (fun A => OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs A.id))).1 $$ [HP Hlist]
  · isplitl [HP]; · { iexact HP }; · iexact Hlist
  have hmono : ∀ A ∈ Ω₁.abs, (([∗list] r ∈ A.entries.flatMap entryRegs, P_of A.id r) ∗ OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs A.id)) ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx env' edges { A with entries := rewriteEntries A.entries } (F_abs' A.id) := by
    intro A hA; have hlen_A' : (rewriteEntries A.entries).length = (F_abs' A.id).length := hlen_all { A with entries := rewriteEntries A.entries } (List.mem_map_of_mem hA)
    have hback_A : env'.backs A.id = fun m => env_exec.backs A.id (stepM A m) := by
      rw [h_env_pres.2.2.2 A.id, hbase.2.2]
      by_cases hne_r : (!(A.entries.flatMap entryRegs).isEmpty) = true
      · have hfd : Ω₁.abs.find? (fun B => !(B.entries.flatMap entryRegs).isEmpty && B.id == A.id) = some A := by
          have haux : ∀ xs : List RegionAbs, (xs.map RegionAbs.id).Nodup → A ∈ xs → xs.find? (fun B => !(B.entries.flatMap entryRegs).isEmpty && B.id == A.id) = some A := fun xs => by
            induction xs with
            | nil => intro _ h; cases h
            | cons B Bs ih =>
              intro hnd hmem; rw [List.map_cons, List.nodup_cons] at hnd; rcases List.mem_cons.mp hmem with rfl | htl
              · rw [List.find?_cons]; rw [show (!(A.entries.flatMap entryRegs).isEmpty && A.id == A.id) = true by simp [hne_r]]
              · have hne : B.id ≠ A.id := fun h => hnd.1 (h ▸ List.mem_map_of_mem htl); simp [beq_false_of_ne hne, ih hnd.2 htl]
          exact haux Ω₁.abs hwf_c.1 hA
        rw [hfd]
      · have hem_r : A.entries.flatMap entryRegs = [] := by cases h : (A.entries.flatMap entryRegs).isEmpty with | false => simp [h] at hne_r | true => exact List.isEmpty_iff.mp h
        have hfd : Ω₁.abs.find? (fun B => !(B.entries.flatMap entryRegs).isEmpty && B.id == A.id) = none := List.find?_eq_none.mpr fun B hB hb => by
          simp only [Bool.and_eq_true, beq_iff_eq] at hb; have hBA := hwf_c.abs_unique hB hA hb.2; subst hBA; simp [hem_r] at hb
        rw [hfd]; congr 1; funext m; rw [hstep_empty A hem_r m]
    have hout_eq_keys : absOutKeys { A with entries := rewriteEntries A.entries } = absOutKeys A := by
      dsimp [absOutKeys]; rw [hrewr_eq A hA]
      have hflat : ∀ es : List AbsProjEntry, (es.flatMap rewrE).flatMap absOutKeysOfEntry = es.flatMap absOutKeysOfEntry := fun es => by
        induction es with
        | nil => rfl
        | cons e es ih =>
          simp only [List.flatMap_cons, List.flatMap_append]; have hhd : (rewrE e).flatMap absOutKeysOfEntry = absOutKeysOfEntry e := by
            by_cases hr : isRep e = true
            · have hc := hrep_clean e hr; rw [hc.2.1, hc.2.2]
            · rw [hkeep_rewr e (Bool.eq_false_iff.mpr hr)]; simp
          rw [hhd, ih]
      exact hflat A.entries
    have hwand : ([∗list] r ∈ A.entries.flatMap entryRegs, P_of A.id r) -∗
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs A.id) -∗
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx env' edges { A with entries := rewriteEntries A.entries } (F_abs' A.id) := by
      refine dagPre_preMap_fupd (A := A) (A' := { A with entries := rewriteEntries A.entries }) (slotRes := slotRes) (slotRes' := slotRes')
        (ectx := ectx) (ectx' := ectx) (edges := edges) (edges' := edges) (env_exec := env_exec) (env_new := env') (fs := F_abs A.id) (fs' := F_abs' A.id)
        (stepM A) ([∗list] r ∈ A.entries.flatMap entryRegs, P_of A.id r) rfl hlen_A' hback_A
        (fun m_in => ?_) (fun m_out hdom => ?_) (fun m_out => ?_) (fun m_out => ?_) (fun _ => .rfl) (fun _ => .rfl)
      · iintro HP_A' Hin Hwin Hpar HexIn
        have hstep_entries : ∀ (es : List AbsProjEntry), (∀ e ∈ es, e ∈ A.entries) →
            ([∗list] r ∈ es.flatMap entryRegs, P_of A.id r) -∗ InterpAbsInEntries env ctx bridge L γt slotRes' U m_in (es.flatMap rewrE) -∗
            |={⊤}=> InterpAbsInEntries env ctx bridge L γt slotRes U (stepM A m_in) es := by
          intro es hes_sub; induction es with
          | nil => iintro _ _; imodintro; unfold InterpAbsInEntries; iapply (BigSepL.bigSepL_nil (PROP := IProp GF) (Φ := fun _ => InterpAbsInEntry env ctx bridge L γt slotRes U (stepM A m_in))).2; itrivial
          | cons e es ih =>
            rw [List.flatMap_cons, List.flatMap_cons]; have hsub_tl : ∀ x ∈ es, x ∈ A.entries := fun x hx => hes_sub x (.tail _ hx)
            iintro HP_all Hin_all
            icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ HP_all with ⟨HP_hd, HP_tl⟩
            have h_app : InterpAbsInEntries env ctx bridge L γt slotRes' U m_in (rewrE e ++ es.flatMap rewrE) ⊢@{IProp GF}
                InterpAbsInEntries env ctx bridge L γt slotRes' U m_in (rewrE e) ∗ InterpAbsInEntries env ctx bridge L γt slotRes' U m_in (es.flatMap rewrE) :=
              (BigSepL.bigSepL_append (PROP := IProp GF) (Φ := fun _ => InterpAbsInEntry env ctx bridge L γt slotRes' U m_in)).1
            icases h_app $$ Hin_all with ⟨Hhd, Htl⟩
            have h_cons : InterpAbsInEntry env ctx bridge L γt slotRes U (stepM A m_in) e ∗ InterpAbsInEntries env ctx bridge L γt slotRes U (stepM A m_in) es ⊢@{IProp GF}
                InterpAbsInEntries env ctx bridge L γt slotRes U (stepM A m_in) (e :: es) :=
              (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ => InterpAbsInEntry env ctx bridge L γt slotRes U (stepM A m_in))).2
            have heA := hes_sub e (.head _)
            by_cases hr : isRep e = true
            · imod (hrep_step A hA e heA hr m_in) $$ HP_hd Hhd with Hhd'
              imod (ih hsub_tl) $$ HP_tl Htl with Htl'
              imodintro; iapply h_cons; iframe Hhd' Htl'
            · have hrf := Bool.eq_false_iff.mpr hr; irevert Hhd; rw [hkeep_rewr e hrf]; iintro Hhd
              have h_sing : InterpAbsInEntries env ctx bridge L γt slotRes' U m_in [e] ⊢@{IProp GF} InterpAbsInEntry env ctx bridge L γt slotRes' U m_in e :=
                (BigSepL.bigSepL_singleton (PROP := IProp GF) (Φ := fun _ => InterpAbsInEntry env ctx bridge L γt slotRes' U m_in)).1
              ihave Hhd1 := h_sing $$ Hhd
              have hin_sing : ∀ (sr : SlotResMap ctx GF) m, InterpAbsInEntry env ctx bridge L γt sr U m e ⊣⊢@{IProp GF} WireSlotBag env ctx bridge L γt sr U (absInKeysOfEntry e) m := fun sr m => by
                have h1 := InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt sr (U := U) m [e]
                unfold InterpAbsInEntries at h1; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1
                exact (BigSepL.bigSepL_singleton (PROP := IProp GF)).symm.trans h1
              imod (ih hsub_tl) $$ HP_tl Htl with Htl'; imodintro; iapply h_cons
              isplitl [Hhd1 HP_hd]
              · iapply (hin_sing slotRes (stepM A m_in)).2
                iapply (WireSlotBag_congr_slotRes env ctx bridge L γt (absInKeysOfEntry e) (stepM A m_in) (fun p hp a => hslot_orig A hA e heA p (List.mem_append_left _ hp) a)).1
                iapply (WireSlotBag_congr_map fun p hp => (hstep_pres_ne A p.1 (hnonrep_noσ A hA e heA hrf p hp) m_in).symm).1
                iapply (hin_sing slotRes' m_in).1; iexact Hhd1
              · iexact Htl'
        irevert Hin; rw [hrewr_eq A hA]; iintro Hin; imod (hstep_entries A.entries (fun _ h => h)) $$ HP_A' Hin with Hin'; imodintro
        isplitl [Hin']; · iexact Hin'
        isplitl [Hwin]
        · have hw_in : ∀ p ∈ ectx.inWiresOf A.id, ∀ a, slotRes' p.1 p.2 a ⊣⊢@{IProp GF} slotRes p.1 p.2 a := fun p hp a => by
            rw [hslot_wire p.1 fun s r hc => by simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at hp; rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hc]; exact .rfl
          iapply (WireSlotBag_congr_slotRes env ctx bridge L γt (ectx.inWiresOf A.id) (stepM A m_in) hw_in).1
          iapply (WireSlotBag_congr_map fun p hp => (hstep_pres_ne A p.1 (fun r hc => by
            simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at hp; rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hc) m_in).symm).1; iexact Hwin
        isplitl [Hpar]
        · iapply (dagEnd_bigSepL_mono fun pid _ => hwf_c.2.1 pid A.id m_in (stepM A m_in) fun k v hk => by rwa [hstep_pres_ne A (.edge pid A.id k) (fun _ h => by cases h)]); iexact Hpar
        · iapply (dagEnd_bigSepL_mono (Φ := fun q : AbsId × (SlotValMap ctx → IProp GF) => q.2 m_in) (Ψ := fun q : AbsId × (SlotValMap ctx → IProp GF) => q.2 (stepM A m_in)) fun q hq => by
            simp only [edgesExtraIn, List.mem_map, List.mem_filter] at hq; rcases hq with ⟨e, ⟨he, _⟩, rfl⟩
            exact (hwf_e e he).1 m_in (stepM A m_in) fun k v hk => by rwa [hstep_pres_ne A (.edge e.prodId e.consId k) (fun _ h => by cases h)]); iexact HexIn
      · exact OutputKeyDom_mono (A := A) (A' := { A with entries := rewriteEntries A.entries }) rfl
          (fun k hk => by simp only [List.map_append, List.mem_append] at hk ⊢; rcases hk with (ha | hw) | hr; · { exact Or.inl (Or.inl (hout_eq_keys ▸ ha)) }; · { exact Or.inl (Or.inr hw) }; · exact Or.inr hr) hdom
      · refine (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A.entries (F_abs A.id) (hF_len A hA)).1.trans ?_
        refine .trans ?_ (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes' m_out (rewriteEntries A.entries) (F_abs' A.id) hlen_A').2
        rw [show (rewriteEntries A.entries).flatMap absOutKeysOfEntry = absOutKeys A from hout_eq_keys]
        refine (WireSlotBag_congr_slotRes env ctx bridge L γt (absOutKeys A) m_out fun p hp a => ?_).1
        rw [absOutKeys, List.mem_flatMap] at hp; rcases hp with ⟨e, he, hpe⟩; exact (hslot_orig A hA e he p (List.mem_append_right _ hpe) a).symm
      · have hw_out : ∀ p ∈ ectx.outWiresOf A.id, ∀ a, slotRes p.1 p.2 a ⊣⊢@{IProp GF} slotRes' p.1 p.2 a := fun p hp a => by
          rw [hslot_wire p.1 fun s r hc => by simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp; rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hc]; exact .rfl
        exact (WireSlotBag_congr_slotRes env ctx bridge L γt (ectx.outWiresOf A.id) m_out hw_out).1
    iintro ⟨HP_A, HA⟩; ihave Hfin := hwand $$ HP_A HA; iexact Hfin
  iapply (dagEnd_bigSepL_mono hmono); iexact Hboth

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_slot_orig_of_fresh {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {slotRes slotRes' : SlotResMap ctx GF} {syms : List SymId}
    (hfresh : ∀ s ∈ syms, Ω.SymFresh s) (hslot_pres : ∀ p, (∀ s ∈ syms, ∀ r, p ≠ .proj s r) → ∀ τ a, slotRes' p τ a = slotRes p τ a) :
    ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ p ∈ absInKeysOfEntry e ++ absOutKeysOfEntry e, ∀ a, slotRes' p.1 p.2 a ⊣⊢@{IProp GF} slotRes p.1 p.2 a := by
  intro A hA e he p hp a
  have hnot : ∀ s ∈ syms, e.containsSym s = false := fun s hs => by
    cases hc : e.containsSym s with | false => rfl | true => exact absurd (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)) (hfresh s hs)
  cases e with
  | projLoans s _ _ =>
    have hne : ∀ s₀ ∈ syms, s ≠ s₀ := fun s₀ hs₀ heq => by subst heq; have hc := hnot s hs₀; simp [AbsProjEntry.containsSym] at hc
    rcases List.mem_append.mp hp with hi | ho
    · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hi; rcases hi with ⟨r, _, _, _, heq⟩
      rw [← congrArg Prod.fst heq, hslot_pres (.proj s r) fun s₀ hs₀ r₀ hc => hne s₀ hs₀ (by cases hc; rfl)]; exact .rfl
    · simp [absOutKeysOfEntry] at ho
  | projBorrows s _ _ =>
    have hne : ∀ s₀ ∈ syms, s ≠ s₀ := fun s₀ hs₀ heq => by subst heq; have hc := hnot s hs₀; simp [AbsProjEntry.containsSym] at hc
    rcases List.mem_append.mp hp with hi | ho
    · simp [absInKeysOfEntry] at hi
    · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at ho; rcases ho with ⟨r, _, _, _, heq⟩
      rw [← congrArg Prod.fst heq, hslot_pres (.proj s r) fun s₀ hs₀ r₀ hc => hne s₀ hs₀ (by cases hc; rfl)]; exact .rfl
  | symProj s _ _ isL =>
    have hne : ∀ s₀ ∈ syms, s ≠ s₀ := fun s₀ hs₀ heq => by subst heq; have hc := hnot s hs₀; simp [AbsProjEntry.containsSym] at hc
    rcases List.mem_append.mp hp with hi | ho <;> cases isL
    · simp [absInKeysOfEntry] at hi
    · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hi; rcases hi with ⟨r, _, _, _, heq⟩
      rw [← congrArg Prod.fst heq, hslot_pres (.proj s r) fun s₀ hs₀ r₀ hc => hne s₀ hs₀ (by cases hc; rfl)]; exact .rfl
    · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at ho; rcases ho with ⟨r, _, _, _, heq⟩
      rw [← congrArg Prod.fst heq, hslot_pres (.proj s r) fun s₀ hs₀ r₀ hc => hne s₀ hs₀ (by cases hc; rfl)]; exact .rfl
    · simp [absOutKeysOfEntry] at ho
  | loanMut _ _ =>
    simp only [absInKeysOfEntry, absOutKeysOfEntry, List.append_nil, List.mem_singleton] at hp
    rcases p with ⟨k, τ⟩; cases hp; rw [hslot_pres (.loan _) fun _ _ _ h => by cases h]; exact .rfl
  | borrowMut _ _ =>
    simp only [absInKeysOfEntry, absOutKeysOfEntry, List.nil_append, List.mem_map, Option.mem_toList] at hp
    rcases hp with ⟨_, _, heq⟩; rcases p with ⟨k, τ⟩; cases heq; rw [hslot_pres (.loan _) fun _ _ _ h => by cases h]; exact .rfl
  | loanShr _ _ | borrowShr _ _ => simp [absInKeysOfEntry, absOutKeysOfEntry] at hp

omit [LLBCBaseGS GF] in
private theorem dagPre_bigSepL_emp_emp {α β : Type} (xs : List α) (f : α → List β) :
    iprop(emp) ⊢@{IProp GF} [∗list] x ∈ xs, [∗list] _y ∈ f x, iprop(emp) := by
  have hnil_r : ∀ bs : List β, iprop(emp) ⊢@{IProp GF} [∗list] _y ∈ bs, iprop(emp) := fun bs => by
    induction bs with | nil => exact .rfl | cons _ _ ih => iintro _; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2; isplitr; · { itrivial }; · exact ih
  induction xs with
  | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
  | cons x xs ih => iintro _; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2; isplitr; · { exact hnil_r (f x) }; · exact ih

end ProjLoanExpandLiftSection

/-! ## Section 3: `prePackBoxBacks` Combinator (`ReorgOneWithEnv.expandSymBBox` for `M49`) -/

section PrePackBoxSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private def dagPre_boxRegsOf (σ : SymId) (A : RegionAbs) : List RegionVar :=
  A.entries.flatMap fun | .projLoans σ₀ (.box _) R => if σ₀ == σ then R else [] | _ => []

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_boxRegs_nodup_of_entries (σ : SymId) (es : List AbsProjEntry) (hnd : ∀ bt R, .projLoans σ (.box bt) R ∈ es → R.Nodup)
    (hpw : es.Pairwise fun e₁ e₂ => e₁.isActiveLoan = true → e₂.isActiveLoan = true → e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions) :
    (es.flatMap fun | .projLoans σ₀ (.box _) R => if σ₀ == σ then R else [] | _ => []).Nodup := by
  let P : AbsProjEntry → Option (List RegionVar) := fun | .projLoans σ₀ (.box _) R => if σ₀ == σ then some R else none | _ => none
  have hmap : (es.flatMap fun e => (P e).getD []) = (es.flatMap fun | .projLoans σ₀ (.box _) R => if σ₀ == σ then R else [] | _ => []) := by
    congr 1; funext e; cases e with | projLoans σ₀ ty₀ R => (cases ty₀ with | box _ => dsimp [P]; split <;> rfl | _ => rfl) | _ => rfl
  rw [← hmap]; refine dagPre_entryRegs_nodup P σ es (fun e rs hPe he => ?_) hpw
  cases e with
  | projLoans σ₀ ty₀ R => cases ty₀ with
    | box bt =>
      dsimp [P] at hPe
      by_cases hσ : σ₀ = σ
      · subst hσ; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hPe; subst hPe; exact ⟨rfl, rfl, rfl, hnd bt R he⟩
      · simp [beq_false_of_ne hσ] at hPe
    | _ => simp [P] at hPe
  | _ => simp [P] at hPe

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_boxStep_pres_ne {ctx : PolyTyCtx Eff krate fd} (σ σ' : SymId) (innerTy : SymTy) (k : BackSlotKey) :
    ∀ (rs : List RegionVar) (m : SlotValMap ctx), (∀ r ∈ rs, k ≠ .proj σ r) →
      (rs.foldl (fun acc r => match innerTy.giveBackSlotTy? [r] with
        | some ty_r => (match acc.getTyped? (.proj σ' r) ty_r with | some a => acc.insert (.proj σ r) ty_r a | none => acc) | none => acc) m) k = m k
  | [], m, _ => rfl
  | r :: rs, m, hk => by
    simp only [List.foldl_cons]; rw [dagPre_boxStep_pres_ne σ σ' innerTy k rs _ fun r' hr' => hk r' (.tail _ hr')]
    cases innerTy.giveBackSlotTy? [r] with
    | none => rfl | some ty_r => dsimp only; cases m.getTyped? (.proj σ' r) ty_r <;> simp [SlotValMap.insert, beq_false_of_ne (hk r (.head _))]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_boxStep_hit {ctx : PolyTyCtx Eff krate fd} (σ σ' : SymId) (innerTy : SymTy) (hne : σ ≠ σ')
    {r : RegionVar} {ty_r : SymTy} {a : ctx.carrier ty_r} (hgb : innerTy.giveBackSlotTy? [r] = some ty_r) :
    ∀ (rs : List RegionVar) (m : SlotValMap ctx), rs.Nodup → r ∈ rs → m.getTyped? (.proj σ' r) ty_r = some a →
      (rs.foldl (fun acc r₀ => match innerTy.giveBackSlotTy? [r₀] with
        | some ty₀ => (match acc.getTyped? (.proj σ' r₀) ty₀ with | some a₀ => acc.insert (.proj σ r₀) ty₀ a₀ | none => acc) | none => acc) m).getTyped? (.proj σ r) ty_r = some a
  | [], _, _, hr, _ => by cases hr
  | r₀ :: rs, m, hnd, hr, hm => by
    rw [List.nodup_cons] at hnd; simp only [List.foldl_cons]
    have hm_after : ∀ r', m.getTyped? (.proj σ' r') ty_r = (match innerTy.giveBackSlotTy? [r₀] with
        | some ty₀ => (match m.getTyped? (.proj σ' r₀) ty₀ with | some a₀ => m.insert (.proj σ r₀) ty₀ a₀ | none => m) | none => m).getTyped? (.proj σ' r') ty_r := fun r' => by
      cases innerTy.giveBackSlotTy? [r₀] with
      | none => rfl
      | some ty₀ => dsimp only; cases m.getTyped? (.proj σ' r₀) ty₀ with
        | none => rfl
        | some a₀ =>
          have hne_key : (BackSlotKey.proj σ' r' : BackSlotKey) ≠ .proj σ r₀ := fun h => hne (by cases h; rfl)
          exact (SlotValMap.getTyped?_congr (by simp [SlotValMap.insert, beq_false_of_ne hne_key])).symm
    rcases List.mem_cons.mp hr with rfl | htl
    · rw [SlotValMap.getTyped?_congr (dagPre_boxStep_pres_ne σ σ' innerTy (.proj σ r) rs _ fun r' hr' heq => hnd.1 (by cases heq; exact hr'))]; simp only [hgb, hm, SlotValMap.getTyped?_insert_self]
    · exact dagPre_boxStep_hit σ σ' innerTy hne hgb rs _ hnd.2 htl (by rw [← hm_after]; exact hm)

private theorem dagPre_interpIn_projLoans_nil {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} (m : SlotValMap ctx) (σ : SymId) (ty : SymTy) :
    InterpAbsInEntry env ctx bridge L γt slotRes U m (.projLoans σ ty []) ⊣⊢@{IProp GF} iprop(emp) := by
  unfold InterpAbsInEntry; exact BigSepL.bigSepL_nil

private theorem dagPre_interpIn_projLoans_cons {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} (m : SlotValMap ctx) (σ : SymId) (ty : SymTy) (r : RegionVar) (rs : List RegionVar) :
    InterpAbsInEntry env ctx bridge L γt slotRes U m (.projLoans σ ty (r :: rs)) ⊣⊢@{IProp GF}
      (match ty.giveBackSlotTy? [r] with
       | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m
       | none => iprop(emp)) ∗ InterpAbsInEntry env ctx bridge L γt slotRes U m (.projLoans σ ty rs) := by
  unfold InterpAbsInEntry; exact BigSepL.bigSepL_cons

/-- Transport `InterpAbsDag` across `ReorgOneWithEnv.expandSymBBox`. -/
theorem InterpAbsDag_prePackBoxBacks {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac} {Ω₁ : SymState} {env_exec : SymExecEnv ctx}
    (σ σ' : SymId) (innerTy : SymTy) (a_in : ctx.carrier innerTy) (hfresh : Ω₁.SymFresh σ')
    (halign : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans) ∧
      ∀ ρ ∈ e.regions, innerTy.containsRegion ρ = true ∧ (match e.ty? with | some ty₀ => ty₀.giveBackSlotTy? [ρ] = innerTy.giveBackSlotTy? [ρ] | none => True))
    (hR_nd : ∀ A ∈ Ω₁.abs, ∀ bt R, .projLoans σ (.box bt) R ∈ A.entries → R.Nodup)
    (hproj_disj : ∀ A ∈ Ω₁.abs, A.entries.Pairwise fun e₁ e₂ => e₁.isActiveLoan = true → e₂.isActiveLoan = true → e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions)
    (hcoh' : ProjSlotTyCoherent { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymBoxInEntries σ σ' innerTy A.entries } })
    (hmut' : MutLoanSlotTyCoherent env L U { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymBoxInEntries σ σ' innerTy A.entries } }) :
    let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymBoxInEntries σ σ' innerTy A.entries } }
    let env' := prePackBoxBacks ctx Ω₁.abs σ σ' innerTy (env_exec.insertVal σ' innerTy a_in)
    let slotRes' : SlotResMap ctx GF := slotRes.precomp fun | .proj s r => if s == σ' then .proj σ r else .proj s r | k => k
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω₁ env_exec ⊢@{IProp GF}
      ∃ F_abs' : AbsId → List AbsEntryFrac,
        ⌜(∀ A ∈ Ω'.abs, A.entries.length = (F_abs' A.id).length) ∧ (∀ k, (∀ r, k ≠ .proj σ' r) → slotRes' k = slotRes k)⌝ ∗
        InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx edges F_abs' Ω' env' := by
  intro Ω' env' slotRes'
  let entryRegs : AbsProjEntry → List RegionVar := fun | .projLoans σ₀ (.box _) R => if σ₀ == σ then R else [] | _ => []
  let rewrE : AbsProjEntry → List AbsProjEntry := fun e => expandSymBoxInEntries σ σ' innerTy [e]
  let isRep : AbsProjEntry → Bool := fun | .projLoans σ₀ (.box _) _ => σ₀ == σ | _ => false
  let stepM (A : RegionAbs) (m : SlotValMap ctx) : SlotValMap ctx := (A.entries.flatMap entryRegs).foldl (fun acc r =>
    match innerTy.giveBackSlotTy? [r] with | some ty_r => (match acc.getTyped? (.proj σ' r) ty_r with | some a => acc.insert (.proj σ r) ty_r a | none => acc) | none => acc) m
  let mapK : BackSlotKey → BackSlotKey := fun | .proj s r => if s == σ' then .proj σ r else .proj s r | k => k
  have hnot_σ' : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.containsSym σ' = false := fun A hA e he => by
    cases hc : e.containsSym σ' with | false => rfl | true => exact absurd (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)) hfresh
  have hslot_k_ne : ∀ k, (∀ r, k ≠ .proj σ' r) → slotRes' k = slotRes k := fun k hk => by
    funext τ a; dsimp [slotRes', SlotResMap.precomp, mapK]
    cases k with | proj s r => have hne : s ≠ σ' := fun h => hk r (by subst h; rfl); simp [beq_false_of_ne hne] | _ => rfl
  have hslot_σ' : ∀ r, σ ≠ σ' → slotRes' (.proj σ' r) = slotRes (.proj σ r) := fun r _ => by funext τ a; dsimp [slotRes', SlotResMap.precomp, mapK]; simp
  have hslot_orig := dagPre_slot_orig_of_fresh (ctx := ctx) (Ω := Ω₁) (slotRes := slotRes) (slotRes' := slotRes')
    (syms := [σ']) (fun s hs => by simp at hs; subst hs; exact hfresh) (fun p hp τ a => by rw [hslot_k_ne p fun r h => hp σ' (by simp) r h])
  have hrewr_eq : ∀ es : List AbsProjEntry, expandSymBoxInEntries σ σ' innerTy es = es.flatMap rewrE := fun es => by
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases e with
      | projLoans _ ty _ => cases ty <;> simp [expandSymBoxInEntries, rewrE]
      | _ => simp [expandSymBoxInEntries, rewrE]
  iintro Hdag
  icases dagPre_extract_sr $$ Hdag with ⟨%hsr, Hdag⟩
  have hloans_sub : ∀ ℓ ∈ Ω'.allLoans, ℓ ∈ Ω₁.allLoans := dagPre_allLoans_subset_of_projOnly Ω₁ Ω' _ rfl rfl rfl rfl fun A _ e he => by
    rw [hrewr_eq, List.mem_flatMap] at he; rcases he with ⟨e₀, he₀, hes⟩
    cases e₀ with
    | projLoans σ₀ ty₀ R =>
      cases ty₀ with
      | box _ =>
        by_cases hσ : σ₀ = σ
        · subst hσ; simp only [rewrE, expandSymBoxInEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil, beq_self_eq_true, ↓reduceIte] at hes
          (split at hes <;> simp at hes); subst hes; exact Or.inr (fun _ => rfl)
        · simp only [rewrE, expandSymBoxInEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil, beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hes; subst hes; exact Or.inl he₀
      | _ => simp only [rewrE, expandSymBoxInEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton] at hes; subst hes; exact Or.inl he₀
    | _ => simp only [rewrE, expandSymBoxInEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton] at hes; subst hes; exact Or.inl he₀
  have hsr' : SlotResEraseCoherent ctx slotRes' L U (· ∈ Ω'.allLoans) :=
    (hsr.mono_active hloans_sub).precomp mapK (fun ℓ hℓ => ⟨ℓ, hℓ, rfl, rfl⟩)
      (fun k ℓ' hk => by cases k with | proj _ _ => simp [mapK] at hk; split at hk <;> cases hk | loan _ => simp [mapK] at hk; exact ⟨_, rfl⟩ | _ => simp [mapK] at hk)
  have hlift := dagPre_projLoanExpand_lift (env := env) (ctx := ctx) (bridge := bridge) (MSpecs := MSpecs)
    (L := L) (Γ := Γ) (Γ_symB := Γ_symB) (S := S) (γt := γt) (slotRes := slotRes) (slotRes' := slotRes')
    (U := U) (ectx := ectx) (edges := edges) (F_abs := F_abs) (Ω₁ := Ω₁) (env_exec := env_exec)
    (env_base := env_exec.insertVal σ' innerTy a_in) σ entryRegs stepM (expandSymBoxInEntries σ σ' innerTy)
    rewrE isRep (fun _ _ => iprop(emp)) ⟨rfl, rfl, rfl⟩ (fun _ _ => hrewr_eq _)
    (fun e hf => by cases e with | projLoans _ ty _ => (cases ty with | box _ => simp only [isRep] at hf; simp only [rewrE, expandSymBoxInEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [hf]; rfl | _ => rfl) | _ => rfl)
    (fun e hr => by cases e with
      | projLoans σ₀ ty₀ R =>
        cases ty₀ with
        | box _ =>
          simp only [isRep] at hr
          exact ⟨fun e' he' ℓ => by simp only [rewrE, expandSymBoxInEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil, hr, ↓reduceIte] at he'; (split at he' <;> simp at he'); subst he'; rfl,
            by simp only [rewrE, expandSymBoxInEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil, hr, ↓reduceIte]; split <;> simp [absOutKeysOfEntry], rfl⟩
        | _ => simp [isRep] at hr
      | _ => simp [isRep] at hr)
    (fun A hem m => by dsimp [stepM]; rw [hem]; rfl) (fun A k hk m => by dsimp [stepM]; exact dagPre_boxStep_pres_ne σ σ' innerTy k _ m fun r _ => hk r)
    (fun A hA e he hrf p hp r heq => by cases e with
      | projLoans s _ _ =>
        simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hp; rcases hp with ⟨r₁, _, _, _, hpeq⟩
        have hs : s = σ := by have := (congrArg Prod.fst hpeq).trans heq; cases this; rfl
        subst hs; obtain ⟨⟨_, hty, _⟩, _⟩ := halign A hA _ he rfl rfl; cases hty; simp [isRep] at hrf
      | symProj s _ _ isL =>
        cases isL
        · simp [absInKeysOfEntry] at hp
        · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hp; rcases hp with ⟨r₁, _, _, _, hpeq⟩
          have hs : s = σ := by have := (congrArg Prod.fst hpeq).trans heq; cases this; rfl
          subst hs; obtain ⟨⟨_, _, hk⟩, _⟩ := halign A hA _ he rfl rfl; cases hk
      | loanMut _ _ => simp [absInKeysOfEntry] at hp; rw [hp] at heq; cases heq
      | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | projBorrows _ _ _ => simp [absInKeysOfEntry] at hp)
    hslot_orig (fun p hp τ a => by rw [hslot_k_ne p fun r h => hp σ' r h]) hcoh' hmut' hsr'
    (fun A hA e heA hr m_in => by
      iintro _ Hhd; cases e with
      | projLoans σ₀ ty₀ R =>
        cases ty₀ with
        | box bt =>
          have hσeq : σ₀ = σ := by simp only [isRep] at hr; exact beq_iff_eq.mp hr
          subst σ₀
          have hσ_ne : σ ≠ σ' := fun heq => by subst heq; have hc := hnot_σ' A hA _ heA; simp [AbsProjEntry.containsSym] at hc
          have hregs_nd : (A.entries.flatMap entryRegs).Nodup := dagPre_boxRegs_nodup_of_entries σ A.entries (hR_nd A hA) (hproj_disj A hA)
          have hhal := halign A hA (.projLoans σ (.box bt) R) heA rfl rfl
          have hR_sub : ∀ r ∈ R, r ∈ A.entries.flatMap entryRegs := fun r hrR => List.mem_flatMap.mpr ⟨.projLoans σ (.box bt) R, heA, by simp [entryRegs, hrR]⟩
          have hfilt : R.filter (innerTy.containsRegion ·) = R := List.filter_eq_self.mpr fun r hrR => (hhal.2 r hrR).1
          irevert Hhd; simp only [rewrE, expandSymBoxInEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil, beq_self_eq_true, hfilt, ↓reduceIte]; iintro Hhd; imodintro
          by_cases hgo : (innerTy.hasBorrows && !R.isEmpty) = true
          · irevert Hhd; simp only [hgo, ↓reduceIte]; iintro Hhd
            have h_sing : InterpAbsInEntries env ctx bridge L γt slotRes' U m_in [.projLoans σ' innerTy R] ⊢@{IProp GF}
                InterpAbsInEntry env ctx bridge L γt slotRes' U m_in (.projLoans σ' innerTy R) :=
              (BigSepL.bigSepL_singleton (PROP := IProp GF) (Φ := fun _ => InterpAbsInEntry env ctx bridge L γt slotRes' U m_in)).1
            ihave Hhd1 := h_sing $$ Hhd
            have hrec : ∀ (Rs : List RegionVar), (∀ ρ ∈ Rs, innerTy.containsRegion ρ = true ∧ (SymTy.box bt).giveBackSlotTy? [ρ] = innerTy.giveBackSlotTy? [ρ]) →
                (∀ r ∈ Rs, r ∈ A.entries.flatMap entryRegs) →
                InterpAbsInEntry env ctx bridge L γt slotRes' U m_in (.projLoans σ' innerTy Rs) -∗
                InterpAbsInEntry env ctx bridge L γt slotRes U (stepM A m_in) (.projLoans σ (.box bt) Rs) := by
              intro Rs hRs1 hRs2; induction Rs with
              | nil => iintro _; iapply (dagPre_interpIn_projLoans_nil _ σ (.box bt)).2; itrivial
              | cons r rs_tl ihr =>
                iintro Hc
                icases (dagPre_interpIn_projLoans_cons m_in σ' innerTy r rs_tl).1 $$ Hc with ⟨Hr, Hrs⟩
                iapply (dagPre_interpIn_projLoans_cons (stepM A m_in) σ (.box bt) r rs_tl).2
                rw [(hRs1 r (.head _)).2]; isplitl [Hr]
                · cases hgb : innerTy.giveBackSlotTy? [r] with
                  | none => itrivial
                  | some ty_r =>
                    irevert Hr; dsimp; unfold SlotResEntry; iintro ⟨%a, %⟨hg, hrel⟩, Hpay⟩; iexists a
                    isplitr; · { ipureintro; exact ⟨dagPre_boxStep_hit σ σ' innerTy hσ_ne hgb (A.entries.flatMap entryRegs) m_in hregs_nd (hRs2 r (.head _)) hg, hrel⟩ }
                    irevert Hpay; unfold LoanMutSlotPayload; iintro Hpay; rw [← hslot_σ' r hσ_ne]; iexact Hpay
                · iapply (ihr (fun r' hr' => hRs1 r' (.tail _ hr')) (fun r' hr' => hRs2 r' (.tail _ hr'))); iexact Hrs
            iapply (hrec R (fun ρ hρ => hhal.2 ρ hρ) hR_sub); iexact Hhd1
          · have hgof := Bool.eq_false_iff.mpr hgo
            have hrec_nil : ∀ (Rs : List RegionVar), (∀ ρ ∈ Rs, (SymTy.box bt).giveBackSlotTy? [ρ] = none) →
                iprop(emp) ⊢@{IProp GF} InterpAbsInEntry env ctx bridge L γt slotRes U (stepM A m_in) (.projLoans σ (.box bt) Rs) := by
              intro Rs hnone; induction Rs with
              | nil => iintro _; iapply (dagPre_interpIn_projLoans_nil _ σ (.box bt)).2; itrivial
              | cons r rs_tl ihr => iintro _; iapply (dagPre_interpIn_projLoans_cons (stepM A m_in) σ (.box bt) r rs_tl).2; rw [hnone r (.head _)]; isplitr; · { itrivial }; · iapply (ihr fun r' hr' => hnone r' (.tail _ hr')); itrivial
            iapply (hrec_nil R fun r hrR => by
              have hgb_none : innerTy.giveBackSlotTy? [r] = none := by
                cases hb : innerTy.hasBorrows with
                | false => exact dagPre_giveBackSlotTy?_none_of_hasBorrows_false r innerTy hb
                | true => cases R with | nil => cases hrR | cons _ _ => simp [hb] at hgof
              rw [(hhal.2 r hrR).2, hgb_none]); itrivial
        | _ => simp [isRep] at hr
      | _ => simp [isRep] at hr)
  icases hlift $$ [] Hdag with ⟨%F_abs', %hlen_all, Hdag'⟩
  · iapply (dagPre_bigSepL_emp_emp Ω₁.abs (fun A => A.entries.flatMap entryRegs)); itrivial
  have henv_eq : Ω₁.abs.foldl (fun envAcc A => if !(A.entries.flatMap entryRegs).isEmpty then envAcc.preMapBack A.id (stepM A) else envAcc)
      (env_exec.insertVal σ' innerTy a_in) = env' :=
    dagPre_foldl_preMapBack_if_neg ctx (fun A => A.entries.flatMap entryRegs) stepM Ω₁.abs (env_exec.insertVal σ' innerTy a_in)
  irevert Hdag'; rw [henv_eq]; iintro Hdag'
  iexists F_abs'; isplitr; · { ipureintro; exact ⟨hlen_all, hslot_k_ne⟩ }; dsimp only [Ω']; iexact Hdag'

end PrePackBoxSection

/-! ## Section 4: `prePackTupleBacks` Combinator (`ReorgOneWithEnv.expandSymBTuple` for `M49`) -/

section PrePackTupleSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Active field slot keys `(BackSlotKey.proj σᵢ r, sTy)` for tuple expansion at region `r`. -/
def dagPre_tupleActiveKeys (r : RegionVar) : List (SymId × SymTy) → List (BackSlotKey × SymTy)
  | [] => []
  | (σ_f, ty_f) :: rest => match ty_f.giveBackSlotTy? [r] with | some slotTy => (.proj σ_f r, slotTy) :: dagPre_tupleActiveKeys r rest | none => dagPre_tupleActiveKeys r rest

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_tupleActiveKeys_eq_filterMap (r : RegionVar) :
    ∀ fs : List (SymId × SymTy), dagPre_tupleActiveKeys r fs = fs.filterMap fun p => (p.2.giveBackSlotTy? [r]).map fun sTy => (.proj p.1 r, sTy)
  | [] => rfl
  | (_, ty_f) :: rest => by simp only [dagPre_tupleActiveKeys, List.filterMap_cons, dagPre_tupleActiveKeys_eq_filterMap r rest]; cases ty_f.giveBackSlotTy? [r] <;> rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
def dagPre_tupleRegsOf (σ : SymId) (A : RegionAbs) : List RegionVar :=
  A.entries.flatMap fun | .projLoans σ₀ (.tuple _) R => if σ₀ == σ then R else [] | _ => []

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_zip_map_snd {α β : Type} : ∀ (xs : List α) (ys : List β), xs.length = ys.length → (xs.zip ys).map Prod.snd = ys
  | [], [], _ => rfl | _ :: xs, _ :: ys, h => by simp only [List.length_cons, Nat.succ.injEq] at h; simp [List.zip_cons_cons, dagPre_zip_map_snd xs ys h]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_tupleRegs_nodup_of_entries (σ : SymId) (es : List AbsProjEntry)
    (hnd : ∀ ts' R, .projLoans σ (.tuple ts') R ∈ es → R.Nodup)
    (hpw : es.Pairwise fun e₁ e₂ => e₁.isActiveLoan = true → e₂.isActiveLoan = true → e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions) :
    (es.flatMap fun | .projLoans σ₀ (.tuple _) R => if σ₀ == σ then R else [] | _ => []).Nodup := by
  let P : AbsProjEntry → Option (List RegionVar) := fun | .projLoans σ₀ (.tuple _) R => if σ₀ == σ then some R else none | _ => none
  have hmap : (es.flatMap fun e => (P e).getD []) = (es.flatMap fun | .projLoans σ₀ (.tuple _) R => if σ₀ == σ then R else [] | _ => []) := by
    congr 1; funext e; cases e with | projLoans σ₀ ty₀ R => (cases ty₀ with | tuple _ => dsimp [P]; split <;> rfl | _ => rfl) | _ => rfl
  rw [← hmap]; refine dagPre_entryRegs_nodup P σ es (fun e rs hPe he => ?_) hpw
  cases e with
  | projLoans σ₀ ty₀ R =>
    cases ty₀ with
    | tuple ts' =>
      dsimp [P] at hPe; by_cases hσ : σ₀ = σ
      · subst hσ; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hPe; subst hPe; exact ⟨rfl, rfl, rfl, hnd ts' R he⟩
      · simp [beq_false_of_ne hσ] at hPe
    | _ => simp [P] at hPe
  | _ => simp [P] at hPe

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_collectActiveProjSlots?_map_fst (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) (m : SlotValMap ctx) :
    ∀ (fs : List (SymId × SymTy)) (vals : List (Σ τ : SymTy, ctx.carrier τ)),
      collectActiveProjSlots? ctx r m fs = some vals → vals.map Sigma.fst = (fs.map Prod.snd).filterMap (·.giveBackSlotTy? [r])
  | [], [], _ => rfl | [], _ :: _, h => by simp [collectActiveProjSlots?] at h
  | (σ_f, ty_f) :: rest, vals, h => by
    simp only [collectActiveProjSlots?, bind, Option.bind] at h
    cases hc : collectActiveProjSlots? ctx r m rest <;> rw [hc] at h <;> try cases h
    rename_i tl; have ih := dagPre_collectActiveProjSlots?_map_fst ctx r m rest tl hc; dsimp at h
    cases hgb : ty_f.giveBackSlotTy? [r] with
    | none => rw [hgb] at h; cases h; simpa [List.filterMap_cons, hgb] using ih
    | some slotTy => rw [hgb] at h; dsimp at h; cases hg : m.getTyped? (.proj σ_f r) slotTy <;> rw [hg] at h <;> dsimp at h <;> cases h; simp [hgb, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_filterMap_attach_eq {α β : Type} (xs : List α) (f : α → Option β) : (xs.attach.filterMap fun ⟨x, _⟩ => f x) = xs.filterMap f := by
  induction xs with | nil => rfl | cons x xs ih => simp only [List.attach_cons, List.filterMap_cons]; cases f x <;> simp [List.filterMap_map, Function.comp_def, ih]

theorem dagPre_collectActiveProjSlots?_of_wireBag {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    (m : SlotValMap ctx) (r : RegionVar) :
    ∀ (fs : List (SymId × SymTy)), WireSlotBag env ctx bridge L γt slotRes U (dagPre_tupleActiveKeys r fs) m ⊢@{IProp GF}
      ∃ vals : List (Σ τ : SymTy, ctx.carrier τ),
        ⌜collectActiveProjSlots? ctx r m fs = some vals ∧ vals.map Sigma.fst = (fs.map Prod.snd).filterMap (·.giveBackSlotTy? [r])⌝ ∗
        WireSlotBag env ctx bridge L γt slotRes U (dagPre_tupleActiveKeys r fs) m
  | [] => by iintro H; iexists []; isplitr; · { ipureintro; exact ⟨rfl, rfl⟩ }; · iexact H
  | (σ_f, ty_f) :: rest => by
    dsimp [dagPre_tupleActiveKeys]; cases hgb : ty_f.giveBackSlotTy? [r] with
    | none =>
      iintro H; icases dagPre_collectActiveProjSlots?_of_wireBag m r rest $$ H with ⟨%vals, %⟨hc, hfst⟩, Htl⟩
      iexists vals; isplitr; · { ipureintro; exact ⟨by simp [collectActiveProjSlots?, hc, hgb], by simp [hgb, hfst]⟩ }; · iexact Htl
    | some slotTy =>
      iintro H; icases (WireSlotBag_cons env ctx bridge L γt slotRes (.proj σ_f r, slotTy) _ m).1 $$ H with ⟨Hhd, Htl⟩
      icases dagPre_collectActiveProjSlots?_of_wireBag m r rest $$ Htl with ⟨%vals, %⟨hc, hfst⟩, Htl'⟩
      irevert Hhd; unfold SlotResEntry; iintro ⟨%a, %⟨hg, hrel⟩, Hpay⟩; iexists (⟨slotTy, a⟩ :: vals)
      isplitr; · { ipureintro; exact ⟨by simp [collectActiveProjSlots?, hc, hgb, hg], by simp [hgb, hfst]⟩ }
      · iapply (WireSlotBag_cons env ctx bridge L γt slotRes (.proj σ_f r, slotTy) _ m).2
        isplitr [Htl']; · { unfold SlotResEntry; iexists a; isplitr; · { ipureintro; exact ⟨hg, hrel⟩ }; iexact Hpay }; · iexact Htl'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_packActiveProjTuple_pres_ne (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (r : RegionVar)
    (fs : List (SymId × SymTy)) (_origVals : List (Σ τ : SymTy, ctx.carrier τ)) (m : SlotValMap ctx) (k : BackSlotKey) (hk : k ≠ .proj σ r) :
    packActiveProjTuple ctx σ r fs _origVals m k = m k := by
  dsimp [packActiveProjTuple]; cases collectActiveProjSlots? ctx r m fs with
  | none => rfl | some vals => cases vals with
    | nil => rfl | cons p₁ ps => cases ps with
      | nil => simp [SlotValMap.insert, beq_false_of_ne hk]
      | cons p₂ rest => dsimp; cases rightProdOfTypedList? ctx ((p₁ :: p₂ :: rest).map Sigma.fst) (p₁ :: p₂ :: rest) <;> simp [SlotValMap.insert, beq_false_of_ne hk]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_packTupleStep_pres_ne (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (fs : List (SymId × SymTy))
    (origVals : List (Σ τ : SymTy, ctx.carrier τ)) (k : BackSlotKey) :
    ∀ (rs : List RegionVar) (m : SlotValMap ctx), (∀ r ∈ rs, k ≠ .proj σ r) →
      (rs.foldl (fun acc r => packActiveProjTuple ctx σ r fs origVals acc) m) k = m k
  | [], _, _ => rfl | r :: rs, m, hk => by
    simp only [List.foldl_cons]
    rw [dagPre_packTupleStep_pres_ne ctx σ fs origVals k rs _ fun r' hr' => hk r' (.tail _ hr'),
      dagPre_packActiveProjTuple_pres_ne ctx σ r fs origVals m k (hk r (.head _))]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_packActiveProjTuple_hit (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (r : RegionVar) (fs : List (SymId × SymTy))
    (origVals : List (Σ τ : SymTy, ctx.carrier τ)) (elemTys : List SymTy) (hfs_snd : fs.map Prod.snd = elemTys)
    (m : SlotValMap ctx) (slotTy : SymTy) (vals : List (Σ τ : SymTy, ctx.carrier τ))
    (hcol : collectActiveProjSlots? ctx r m fs = some vals) (hgb : (SymTy.tuple elemTys).giveBackSlotTy? [r] = some slotTy) :
    ∃ a_pack : ctx.carrier slotTy, packActiveProjTuple ctx σ r fs origVals m (.proj σ r) = some ⟨slotTy, a_pack⟩ ∧
      (packActiveProjTuple ctx σ r fs origVals m).getTyped? (.proj σ r) slotTy = some a_pack ∧
      (∀ (v₁ : Σ τ : SymTy, ctx.carrier τ), vals = [v₁] → v₁.1 = slotTy ∧ HEq v₁.2 a_pack) := by
  have hfst := dagPre_collectActiveProjSlots?_map_fst ctx r m fs vals hcol; rw [hfs_snd] at hfst
  rw [SymTy.giveBackSlotTy?, dagPre_filterMap_attach_eq, ← hfst] at hgb
  cases vals with
  | nil => simp [combineTupleBackTys] at hgb
  | cons p₁ ps => cases ps with
    | nil =>
      simp only [List.map_cons, List.map_nil, combineTupleBackTys, Option.some.injEq] at hgb
      rcases p₁ with ⟨τ₁, a₁⟩; dsimp at hgb; subst hgb
      exact ⟨a₁, by simp [packActiveProjTuple, hcol, SlotValMap.insert], by simp [packActiveProjTuple, hcol, SlotValMap.getTyped?_insert_self], fun _ hv => by cases hv; exact ⟨rfl, HEq.rfl⟩⟩
    | cons p₂ rest =>
      rcases p₁ with ⟨τ₁, a₁⟩
      simp only [List.map_cons, combineTupleBackTys, Option.some.injEq] at hgb
      let ts := (⟨τ₁, a₁⟩ :: p₂ :: rest).map Sigma.fst
      obtain ⟨tup, htup⟩ := dagPre_rightProdOfTypedList?_some ctx ts (⟨τ₁, a₁⟩ :: p₂ :: rest) rfl; subst hgb
      refine ⟨cast (ctx.carrier_tuple ts).symm tup, ?_, ?_, fun _ h => by cases h⟩
      · simp [packActiveProjTuple, hcol, ts, htup, SlotValMap.insert]
      · dsimp only [packActiveProjTuple, ts]; rw [hcol]; dsimp only; rw [htup]; dsimp only
        exact SlotValMap.getTyped?_insert_self _ _ _ _

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_collectActiveProjSlots?_congr (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) (m₁ m₂ : SlotValMap ctx) :
    ∀ fs : List (SymId × SymTy), (∀ p ∈ fs, m₁ (.proj p.1 r) = m₂ (.proj p.1 r)) → collectActiveProjSlots? ctx r m₁ fs = collectActiveProjSlots? ctx r m₂ fs
  | [], _ => rfl
  | (σ_f, ty_f) :: rest, hm => by
    simp only [collectActiveProjSlots?, bind, Option.bind]; rw [dagPre_collectActiveProjSlots?_congr ctx r m₁ m₂ rest fun p hp => hm p (.tail _ hp)]
    cases collectActiveProjSlots? ctx r m₂ rest with | none => rfl | some _ => dsimp; cases ty_f.giveBackSlotTy? [r] with | none => rfl | some _ => dsimp only; rw [SlotValMap.getTyped?_congr (hm _ (.head _))]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_packActiveProjTuple_congr (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (r : RegionVar)
    (fs : List (SymId × SymTy)) (origVals : List (Σ τ : SymTy, ctx.carrier τ)) (m₁ m₂ : SlotValMap ctx)
    (hcol : collectActiveProjSlots? ctx r m₁ fs = collectActiveProjSlots? ctx r m₂ fs) (hm : m₁ (.proj σ r) = m₂ (.proj σ r)) :
    packActiveProjTuple ctx σ r fs origVals m₁ (.proj σ r) = packActiveProjTuple ctx σ r fs origVals m₂ (.proj σ r) := by
  dsimp only [packActiveProjTuple]; rw [hcol]
  cases collectActiveProjSlots? ctx r m₂ fs with
  | none => exact hm | some vs => cases vs with
    | nil => exact hm | cons p₁ ps => cases ps with
      | nil => simp [SlotValMap.insert]
      | cons p₂ rest => dsimp; cases rightProdOfTypedList? ctx ((p₁ :: p₂ :: rest).map Sigma.fst) (p₁ :: p₂ :: rest) <;> simp [hm, SlotValMap.insert]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_packTupleStep_hit (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (fs : List (SymId × SymTy))
    (origVals : List (Σ τ : SymTy, ctx.carrier τ)) (elemTys : List SymTy) (hfs_snd : fs.map Prod.snd = elemTys)
    (hnot_mem : ∀ p ∈ fs, p.1 ≠ σ) {r : RegionVar} {slotTy : SymTy} {vals : List (Σ τ : SymTy, ctx.carrier τ)}
    (rs : List RegionVar) (m : SlotValMap ctx) (hnd : rs.Nodup) (hr : r ∈ rs)
    (hcol : collectActiveProjSlots? ctx r m fs = some vals) (hgb : (SymTy.tuple elemTys).giveBackSlotTy? [r] = some slotTy) :
    ∃ a_pack : ctx.carrier slotTy, packActiveProjTuple ctx σ r fs origVals m (.proj σ r) = some ⟨slotTy, a_pack⟩ ∧
      (rs.foldl (fun acc r₀ => packActiveProjTuple ctx σ r₀ fs origVals acc) m).getTyped? (.proj σ r) slotTy = some a_pack ∧
      (∀ (v₁ : Σ τ : SymTy, ctx.carrier τ), vals = [v₁] → v₁.1 = slotTy ∧ HEq v₁.2 a_pack) := by
  induction rs generalizing m with
  | nil => cases hr
  | cons r₀ rs ih =>
    rw [List.nodup_cons] at hnd; simp only [List.foldl_cons]; rcases List.mem_cons.mp hr with rfl | htl
    · obtain ⟨a_pack, hpk, hgt, hsing⟩ := dagPre_packActiveProjTuple_hit ctx σ r fs origVals elemTys hfs_snd m slotTy vals hcol hgb
      refine ⟨a_pack, hpk, ?_, hsing⟩; rw [SlotValMap.getTyped?_congr (dagPre_packTupleStep_pres_ne ctx σ fs origVals (.proj σ r) rs _ fun r' hr' heq => hnd.1 (by cases heq; exact hr'))]; exact hgt
    · have hcongr : collectActiveProjSlots? ctx r (packActiveProjTuple ctx σ r₀ fs origVals m) fs = collectActiveProjSlots? ctx r m fs :=
        dagPre_collectActiveProjSlots?_congr ctx r _ m fs fun p hp => dagPre_packActiveProjTuple_pres_ne ctx σ r₀ fs origVals m (.proj p.1 r) fun heq => hnot_mem p hp (by cases heq; rfl)
      obtain ⟨a_pack, hpk, hgt, hsing⟩ := ih (packActiveProjTuple ctx σ r₀ fs origVals m) hnd.2 htl (hcongr.trans hcol)
      refine ⟨a_pack, ?_, hgt, hsing⟩
      have hpk' : packActiveProjTuple ctx σ r fs origVals (packActiveProjTuple ctx σ r₀ fs origVals m) (.proj σ r) =
          packActiveProjTuple ctx σ r fs origVals m (.proj σ r) :=
        dagPre_packActiveProjTuple_congr ctx σ r fs origVals _ m hcongr
          (dagPre_packActiveProjTuple_pres_ne ctx σ r₀ fs origVals m (.proj σ r) fun heq => hnd.1 (by cases heq; exact htl))
      exact hpk'.symm.trans hpk

/-- Transport `InterpAbsDag` across `ReorgOneWithEnv.expandSymBTuple`. -/
theorem InterpAbsDag_prePackTupleBacks {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac} {Ω₁ : SymState} {env_exec : SymExecEnv ctx}
    (σ : SymId) (σs : List SymId) (elemTys : List SymTy) (origTup : rightProdType (elemTys.map ctx.carrier)) (Γ' : SymValEnv ctx)
    (P_of : AbsId → RegionVar → IProp GF) (hlen_σ : σs.length = elemTys.length) (hfresh : ∀ s ∈ σs, Ω₁.SymFresh s)
    (halign : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans) ∧
      ∀ ρ ∈ e.regions, (SymTy.tuple elemTys).containsRegion ρ = true ∧ (match e.ty? with | some ty₀ => ty₀.giveBackSlotTy? [ρ] = (SymTy.tuple elemTys).giveBackSlotTy? [ρ] | none => True))
    (hR_nd : ∀ A ∈ Ω₁.abs, ∀ ts' R, .projLoans σ (.tuple ts') R ∈ A.entries → R.Nodup)
    (hproj_disj : ∀ A ∈ Ω₁.abs, A.entries.Pairwise fun e₁ e₂ => e₁.isActiveLoan = true → e₂.isActiveLoan = true → e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions)
    (hcoh' : ProjSlotTyCoherent { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } })
    (hmut' : MutLoanSlotTyCoherent env L U { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } })
    (hsr' : SlotResEraseCoherent ctx slotRes' L U (· ∈ ({ Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } } : SymState).allLoans))
    (hslot_pres : ∀ p, (∀ s ∈ σs, ∀ r, p ≠ .proj s r) → ∀ τ a, slotRes' p τ a = slotRes p τ a)
    (hpack_res : ∀ A ∈ Ω₁.abs, ∀ r ∈ dagPre_tupleRegsOf σ A, ∀ (m : SlotValMap ctx) (slotTy : SymTy) (a_pack : ctx.carrier slotTy),
        (SymTy.tuple elemTys).giveBackSlotTy? [r] = some slotTy →
        packActiveProjTuple ctx σ r (σs.zip elemTys) (unpackRightProd ctx elemTys origTup) m (.proj σ r) = some ⟨slotTy, a_pack⟩ →
        WireSlotBag env ctx bridge L γt slotRes' U (dagPre_tupleActiveKeys r (σs.zip elemTys)) m -∗ P_of A.id r -∗
        |={⊤}=> ⌜SlotCarrierBridgeRel env ctx bridge slotTy a_pack⌝ ∗ slotRes (.proj σ r) slotTy a_pack) :
    let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } }
    let env' := prePackTupleBacks ctx Ω₁.abs σ σs elemTys origTup (env_exec.withVals (fun _ => Γ'))
    ([∗list] A ∈ Ω₁.abs, [∗list] r ∈ dagPre_tupleRegsOf σ A, P_of A.id r) -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω₁ env_exec -∗
    ∃ F_abs' : AbsId → List AbsEntryFrac, ⌜∀ A ∈ Ω'.abs, A.entries.length = (F_abs' A.id).length⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx edges F_abs' Ω' env' := by
  intro Ω' env'
  let entryRegs : AbsProjEntry → List RegionVar := fun | .projLoans σ₀ (.tuple _) R => if σ₀ == σ then R else [] | _ => []
  let rewrE : AbsProjEntry → List AbsProjEntry := fun e => expandSymTupleInEntries σ σs elemTys [e]
  let isRep : AbsProjEntry → Bool := fun | .projLoans σ₀ (.tuple _) _ => σ₀ == σ | _ => false
  let origVals := unpackRightProd ctx elemTys origTup
  let stepM (A : RegionAbs) (m : SlotValMap ctx) : SlotValMap ctx := (A.entries.flatMap entryRegs).foldl (fun acc r => packActiveProjTuple ctx σ r (σs.zip elemTys) origVals acc) m
  have hnot_σs : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, ∀ s ∈ σs, e.containsSym s = false := fun A hA e he s hs => by
    cases hc : e.containsSym s with | false => rfl | true => exact absurd (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)) (hfresh s hs)
  have hslot_orig := dagPre_slot_orig_of_fresh (ctx := ctx) (Ω := Ω₁) (slotRes := slotRes) (slotRes' := slotRes') (syms := σs) hfresh hslot_pres
  have hexp_eq : ∀ es : List AbsProjEntry, expandSymTupleInEntries σ σs elemTys es = es.flatMap rewrE := fun es => by
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases e with
      | projLoans _ ty _ => cases ty <;> simp [expandSymTupleInEntries, rewrE]
      | _ => simp [expandSymTupleInEntries, rewrE]
  have hfs_snd : (σs.zip elemTys).map Prod.snd = elemTys := dagPre_zip_map_snd σs elemTys hlen_σ
  have henv_eq : Ω₁.abs.foldl (fun envAcc A => if !(A.entries.flatMap entryRegs).isEmpty then envAcc.preMapBack A.id (stepM A) else envAcc)
      (env_exec.withVals (fun _ => Γ')) = env' :=
    dagPre_foldl_preMapBack_if_neg ctx (fun A => A.entries.flatMap entryRegs) stepM Ω₁.abs (env_exec.withVals (fun _ => Γ'))
  rw [← henv_eq]
  exact dagPre_projLoanExpand_lift (env := env) (ctx := ctx) (bridge := bridge) (MSpecs := MSpecs)
    (L := L) (Γ := Γ) (Γ_symB := Γ_symB) (S := S) (γt := γt) (slotRes := slotRes) (slotRes' := slotRes')
    (U := U) (ectx := ectx) (edges := edges) (F_abs := F_abs) (Ω₁ := Ω₁) (env_exec := env_exec)
    (env_base := env_exec.withVals (fun _ => Γ')) σ entryRegs stepM (expandSymTupleInEntries σ σs elemTys)
    rewrE isRep P_of ⟨rfl, rfl, rfl⟩ (fun _ _ => hexp_eq _)
    (fun e hf => by cases e with | projLoans _ ty _ => (cases ty with | tuple _ => simp only [isRep] at hf; simp only [rewrE, expandSymTupleInEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [hf]; rfl | _ => rfl) | _ => rfl)
    (fun e hr => by cases e with
      | projLoans σ₀ ty₀ R =>
        cases ty₀ with
        | tuple _ =>
          simp only [isRep] at hr
          refine ⟨fun e' he' ℓ => by simp only [rewrE, expandSymTupleInEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil, hr, ↓reduceIte, List.mem_filterMap] at he'; rcases he' with ⟨⟨_, _⟩, _, hs⟩; (split at hs <;> cases hs); rfl, ?_, rfl⟩
          simp only [rewrE, expandSymTupleInEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil, hr, ↓reduceIte]; rw [List.flatMap_eq_nil_iff]; intro e' he'
          simp only [List.mem_filterMap] at he'; rcases he' with ⟨⟨_, _⟩, _, hs⟩; (split at hs <;> cases hs); rfl
        | _ => simp [isRep] at hr
      | _ => simp [isRep] at hr)
    (fun A hem m => by dsimp [stepM]; rw [hem]; rfl) (fun A k hk m => by dsimp [stepM]; exact dagPre_packTupleStep_pres_ne ctx σ (σs.zip elemTys) origVals k _ m fun r _ => hk r)
    (fun A hA e he hrf p hp r heq => by cases e with
      | projLoans s _ _ =>
        simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hp; rcases hp with ⟨r₁, _, _, _, hpeq⟩
        have hs : s = σ := by have := (congrArg Prod.fst hpeq).trans heq; cases this; rfl
        subst hs; obtain ⟨⟨_, hty, _⟩, _⟩ := halign A hA _ he rfl rfl; cases hty; simp [isRep] at hrf
      | symProj s _ _ isL =>
        cases isL
        · simp [absInKeysOfEntry] at hp
        · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hp; rcases hp with ⟨r₁, _, _, _, hpeq⟩
          have hs : s = σ := by have := (congrArg Prod.fst hpeq).trans heq; cases this; rfl
          subst hs; obtain ⟨⟨_, _, hk⟩, _⟩ := halign A hA _ he rfl rfl; cases hk
      | loanMut _ _ => simp [absInKeysOfEntry] at hp; rw [hp] at heq; cases heq
      | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | projBorrows _ _ _ => simp [absInKeysOfEntry] at hp)
    hslot_orig (fun p hp => hslot_pres p fun s _ r h => hp s r h) hcoh' hmut' hsr'
    (fun A hA e heA hr m_in => by
      iintro HP_hd Hhd; cases e with
      | projLoans σ₀ ty₀ R => cases ty₀ with
        | tuple ts' =>
          have hσeq : σ₀ = σ := by simp only [isRep] at hr; exact beq_iff_eq.mp hr
          subst σ₀
          have hnot_mem : ∀ q ∈ σs.zip elemTys, q.1 ≠ σ := fun q hq heq => by
            have hc := hnot_σs A hA (.projLoans σ (.tuple ts') R) heA q.1 (List.of_mem_zip hq).1; rw [heq] at hc; simp [AbsProjEntry.containsSym] at hc
          have hregs_nd : (A.entries.flatMap entryRegs).Nodup := dagPre_tupleRegs_nodup_of_entries σ A.entries (hR_nd A hA) (hproj_disj A hA)
          have hhal := halign A hA (.projLoans σ (.tuple ts') R) heA rfl rfl
          have hR_sub : ∀ r ∈ R, r ∈ A.entries.flatMap entryRegs := fun r hrR => List.mem_flatMap.mpr ⟨.projLoans σ (.tuple ts') R, heA, by simp [entryRegs, hrR]⟩
          have hbag0 : InterpAbsInEntries env ctx bridge L γt slotRes' U m_in (rewrE (.projLoans σ (.tuple ts') R)) ⊢@{IProp GF}
              WireSlotBag env ctx bridge L γt slotRes' U (R.flatMap fun r => dagPre_tupleActiveKeys r (σs.zip elemTys)) m_in := by
            refine (InterpAbsInEntries_equiv_wireSlotBag ..).1.trans ?_
            have hkeys_eq : (rewrE (.projLoans σ (.tuple ts') R)).flatMap absInKeysOfEntry =
                (σs.zip elemTys).flatMap fun (σᵢ, tᵢ) => R.filterMap fun r => (tᵢ.giveBackSlotTy? [r]).map fun sTy => (.proj σᵢ r, sTy) := by
              simpa [rewrE, expandSymTupleInEntries] using dagPre_filterMap_expandProj_keys true (σs.zip elemTys) R
            rw [hkeys_eq]
            change WireSlotBag env ctx bridge L γt slotRes' U ((σs.zip elemTys).flatMap fun x => R.filterMap fun r => (x.2.giveBackSlotTy? [r]).map fun sTy => (.proj x.1 r, sTy)) m_in ⊢@{IProp GF} _
            simp only [dagPre_tupleActiveKeys_eq_filterMap]
            exact dagEnd_wireSlotBag_perm env ctx bridge L γt slotRes' (U := U) (dagPre_flatMap_filterMap_swap (fun x r => (x.2.giveBackSlotTy? [r]).map fun sTy => (BackSlotKey.proj x.1 r, sTy)) (σs.zip elemTys) R) m_in
          ihave Hbag := hbag0 $$ Hhd; have hEntry_eq : entryRegs (.projLoans σ (.tuple ts') R) = R := by simp [entryRegs]
          irevert HP_hd; rw [hEntry_eq]; iintro HP_hd
          have hrec : ∀ (Rs : List RegionVar), (∀ ρ ∈ Rs, (SymTy.tuple elemTys).containsRegion ρ = true ∧ (SymTy.tuple ts').giveBackSlotTy? [ρ] = (SymTy.tuple elemTys).giveBackSlotTy? [ρ]) →
              (∀ r ∈ Rs, r ∈ A.entries.flatMap entryRegs) → ([∗list] r ∈ Rs, P_of A.id r) -∗
              WireSlotBag env ctx bridge L γt slotRes' U (Rs.flatMap fun r => dagPre_tupleActiveKeys r (σs.zip elemTys)) m_in -∗
              |={⊤}=> InterpAbsInEntry env ctx bridge L γt slotRes U (stepM A m_in) (.projLoans σ (.tuple ts') Rs) := by
            intro Rs hRs1 hRs2; induction Rs with
            | nil => iintro _ _; imodintro; iapply (dagPre_interpIn_projLoans_nil (stepM A m_in) σ (.tuple ts')).2; itrivial
            | cons r rs_tl ihr =>
              iintro HPrs HbagR
              irevert HbagR; rw [List.flatMap_cons]; iintro HbagR
              icases (WireSlotBag_append env ctx bridge L γt slotRes' (dagPre_tupleActiveKeys r (σs.zip elemTys)) _ m_in).1 $$ HbagR with ⟨Hr_bag, Hrs_bag⟩
              icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ HPrs with ⟨HPr, HPrs'⟩
              icases dagPre_collectActiveProjSlots?_of_wireBag m_in r (σs.zip elemTys) $$ Hr_bag with ⟨%vals, %⟨hcol, _⟩, Hr_bag⟩
              imod (ihr (fun r' hr' => hRs1 r' (.tail _ hr')) (fun r' hr' => hRs2 r' (.tail _ hr'))) $$ HPrs' Hrs_bag with Htl
              cases hgb : (SymTy.tuple elemTys).giveBackSlotTy? [r] with
              | none =>
                imodintro; iapply (dagPre_interpIn_projLoans_cons (stepM A m_in) σ (.tuple ts') r rs_tl).2; rw [(hRs1 r (.head _)).2, hgb]
                isplitl [Hr_bag HPr]; · { itrivial }; · iexact Htl
              | some slotTy =>
                obtain ⟨a_pack, hpk, hgt, _⟩ := dagPre_packTupleStep_hit ctx σ (σs.zip elemTys) origVals elemTys hfs_snd hnot_mem (A.entries.flatMap entryRegs) m_in hregs_nd (hRs2 r (.head _)) hcol hgb
                imod (hpack_res A hA r (hRs2 r (.head _)) m_in slotTy a_pack hgb hpk) $$ Hr_bag HPr with ⟨%hrel_pk, Hslot_pk⟩
                imodintro; iapply (dagPre_interpIn_projLoans_cons (stepM A m_in) σ (.tuple ts') r rs_tl).2; rw [(hRs1 r (.head _)).2, hgb]
                isplitl [Hslot_pk]; · { unfold SlotResEntry; iexists a_pack; isplitr; · { ipureintro; exact ⟨hgt, hrel_pk⟩ }; unfold LoanMutSlotPayload; iexact Hslot_pk }; · iexact Htl
          ihave Hres := hrec R hhal.2 hR_sub $$ HP_hd Hbag; iexact Hres
        | _ => simp [isRep] at hr
      | _ => simp [isRep] at hr)

private theorem dagPre_singleActiveTupleSlot_extract {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    (σ : SymId) (σs : List SymId) (r : RegionVar) (m : SlotValMap ctx) (slotTy : SymTy) (a_pack : ctx.carrier slotTy) :
    ∀ (fs : List (SymId × SymTy)) (τ₁ : SymTy) (a₁ : ctx.carrier τ₁), (∀ p ∈ fs, p.1 ∈ σs) → collectActiveProjSlots? ctx r m fs = some [⟨τ₁, a₁⟩] →
      τ₁ = slotTy → HEq a₁ a_pack → WireSlotBag env ctx bridge L γt
        (slotRes.precomp fun | .proj s r₀ => if σs.contains s then .proj σ r₀ else .proj s r₀ | k => k) U (dagPre_tupleActiveKeys r fs) m ⊢@{IProp GF}
        ⌜SlotCarrierBridgeRel env ctx bridge slotTy a_pack⌝ ∗ slotRes (.proj σ r) slotTy a_pack
  | [], _, _, _, hcol, _, _ => by simp [collectActiveProjSlots?] at hcol
  | (σ_f, ty_f) :: rest, τ₁, a₁, hmem, hcol, hτ, hheq => by
    subst τ₁; have ha_eq : a₁ = a_pack := eq_of_heq hheq; subst a₁
    dsimp [dagPre_tupleActiveKeys]; simp only [collectActiveProjSlots?, bind, Option.bind] at hcol
    cases hc : collectActiveProjSlots? ctx r m rest with
    | none => rw [hc] at hcol; cases hcol
    | some tl =>
      rw [hc] at hcol
      cases hgb : ty_f.giveBackSlotTy? [r] with
      | none => rw [hgb] at hcol; dsimp at hcol; cases hcol; exact dagPre_singleActiveTupleSlot_extract σ σs r m slotTy a_pack rest slotTy a_pack (fun p hp => hmem p (.tail _ hp)) hc rfl HEq.rfl
      | some slotTy₀ =>
        rw [hgb] at hcol; dsimp at hcol
        cases hg : m.getTyped? (.proj σ_f r) slotTy₀ with
        | none => rw [hg] at hcol; cases hcol
        | some a' =>
          rw [hg] at hcol; dsimp at hcol; cases hcol
          have hσf := List.contains_iff_mem.mpr (hmem _ (.head _))
          iintro Hbag; icases (WireSlotBag_cons env ctx bridge L γt _ (.proj σ_f r, slotTy) _ m).1 $$ Hbag with ⟨Hhd, _⟩
          irevert Hhd; unfold SlotResEntry; iintro ⟨%a'', %hpure, Hpay'⟩; obtain ⟨hg', hrel'⟩ := hpure
          have h := Option.some.inj (hg'.symm.trans hg); subst a''
          isplitr; · { ipureintro; exact hrel' }
          irevert Hpay'; dsimp [LoanMutSlotPayload, SlotResMap.precomp]; simp only [hσf, ↓reduceIte]; iintro Hpay'; iexact Hpay'

/-- Automatic `≤ 1`-active-field corollary of `InterpAbsDag_prePackTupleBacks`. -/
theorem InterpAbsDag_prePackTupleBacks_single {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac} {Ω₁ : SymState} {env_exec : SymExecEnv ctx}
    (σ : SymId) (σs : List SymId) (elemTys : List SymTy) (origTup : rightProdType (elemTys.map ctx.carrier)) (Γ' : SymValEnv ctx)
    (hlen_σ : σs.length = elemTys.length) (hfresh : ∀ s ∈ σs, Ω₁.SymFresh s) (hsingle : ∀ r, (elemTys.filterMap (·.giveBackSlotTy? [r])).length ≤ 1)
    (halign : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans) ∧
      ∀ ρ ∈ e.regions, (SymTy.tuple elemTys).containsRegion ρ = true ∧ (match e.ty? with | some ty₀ => ty₀.giveBackSlotTy? [ρ] = (SymTy.tuple elemTys).giveBackSlotTy? [ρ] | none => True))
    (hR_nd : ∀ A ∈ Ω₁.abs, ∀ ts' R, .projLoans σ (.tuple ts') R ∈ A.entries → R.Nodup)
    (hproj_disj : ∀ A ∈ Ω₁.abs, A.entries.Pairwise fun e₁ e₂ => e₁.isActiveLoan = true → e₂.isActiveLoan = true → e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions)
    (hcoh' : ProjSlotTyCoherent { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } })
    (hmut' : MutLoanSlotTyCoherent env L U { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } }) :
    let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } }
    let env' := prePackTupleBacks ctx Ω₁.abs σ σs elemTys origTup (env_exec.withVals (fun _ => Γ'))
    let slotRes' : SlotResMap ctx GF := slotRes.precomp fun | .proj s r => if σs.contains s then .proj σ r else .proj s r | k => k
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω₁ env_exec ⊢@{IProp GF}
      ∃ F_abs' : AbsId → List AbsEntryFrac,
        ⌜(∀ A ∈ Ω'.abs, A.entries.length = (F_abs' A.id).length) ∧ (∀ k, (∀ s ∈ σs, ∀ r, k ≠ .proj s r) → slotRes' k = slotRes k)⌝ ∗
        InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx edges F_abs' Ω' env' := by
  intro Ω' env' slotRes'
  let mapK : BackSlotKey → BackSlotKey := fun | .proj s r => if σs.contains s then .proj σ r else .proj s r | k => k
  let rewrE : AbsProjEntry → List AbsProjEntry := fun e => expandSymTupleInEntries σ σs elemTys [e]
  have hexp_eq : ∀ es : List AbsProjEntry, expandSymTupleInEntries σ σs elemTys es = es.flatMap rewrE := fun es => by
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases e with
      | projLoans _ ty _ => cases ty <;> simp [expandSymTupleInEntries, rewrE]
      | _ => simp [expandSymTupleInEntries, rewrE]
  have hslot_k_ne : ∀ k, (∀ s ∈ σs, ∀ r, k ≠ .proj s r) → slotRes' k = slotRes k := fun k hk => by
    funext τ a; dsimp [slotRes', SlotResMap.precomp, mapK]
    cases k with
    | proj s r => have hns : s ∉ σs := fun hs => hk s hs r rfl; simp [hns]
    | _ => rfl
  iintro Hdag
  icases dagPre_extract_sr $$ Hdag with ⟨%hsr, Hdag⟩
  have hloans_sub : ∀ ℓ ∈ Ω'.allLoans, ℓ ∈ Ω₁.allLoans := dagPre_allLoans_subset_of_projOnly Ω₁ Ω' _ rfl rfl rfl rfl fun A _ e he => by
    rw [hexp_eq, List.mem_flatMap] at he; rcases he with ⟨e₀, he₀, hes⟩; cases e₀ with
    | projLoans σ₀ ty₀ R =>
      cases ty₀ with
      | tuple _ =>
        by_cases hσ : σ₀ = σ
        · subst hσ; simp only [rewrE, expandSymTupleInEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil, beq_self_eq_true, ↓reduceIte, List.mem_filterMap] at hes
          rcases hes with ⟨⟨_, _⟩, _, hs⟩; (split at hs <;> cases hs); exact Or.inr (fun _ => rfl)
        · simp only [rewrE, expandSymTupleInEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil, beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hes; subst hes; exact Or.inl he₀
      | _ => simp only [rewrE, expandSymTupleInEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton] at hes; subst hes; exact Or.inl he₀
    | _ => simp only [rewrE, expandSymTupleInEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton] at hes; subst hes; exact Or.inl he₀
  have hsr' : SlotResEraseCoherent ctx slotRes' L U (· ∈ Ω'.allLoans) :=
    (hsr.mono_active hloans_sub).precomp mapK (fun ℓ hℓ => ⟨ℓ, hℓ, rfl, rfl⟩)
      (fun k ℓ' hk => by cases k with | proj _ _ => simp [mapK] at hk; split at hk <;> cases hk | loan _ => simp [mapK] at hk; exact ⟨_, rfl⟩ | _ => simp [mapK] at hk)
  have hfs_snd : (σs.zip elemTys).map Prod.snd = elemTys := dagPre_zip_map_snd σs elemTys hlen_σ
  have hpack_res : ∀ A ∈ Ω₁.abs, ∀ r ∈ dagPre_tupleRegsOf σ A, ∀ (m : SlotValMap ctx) (slotTy : SymTy) (a_pack : ctx.carrier slotTy),
      (SymTy.tuple elemTys).giveBackSlotTy? [r] = some slotTy → packActiveProjTuple ctx σ r (σs.zip elemTys) (unpackRightProd ctx elemTys origTup) m (.proj σ r) = some ⟨slotTy, a_pack⟩ →
      WireSlotBag env ctx bridge L γt slotRes' U (dagPre_tupleActiveKeys r (σs.zip elemTys)) m -∗ iprop(emp) -∗ |={⊤}=> ⌜SlotCarrierBridgeRel env ctx bridge slotTy a_pack⌝ ∗ slotRes (.proj σ r) slotTy a_pack := by
    intro A _ r _ m slotTy a_pack hgb hpk; iintro Hbag _
    icases dagPre_collectActiveProjSlots?_of_wireBag m r (σs.zip elemTys) $$ Hbag with ⟨%vals, %⟨hcol, hfst⟩, Hbag⟩; rw [hfs_snd] at hfst
    obtain ⟨a_pack', hpk', _, hsing⟩ := dagPre_packActiveProjTuple_hit ctx σ r (σs.zip elemTys) (unpackRightProd ctx elemTys origTup) elemTys hfs_snd m slotTy vals hcol hgb
    have ha_eq := Option.some.inj (hpk.symm.trans hpk'); cases ha_eq
    have hlen_le : vals.length ≤ 1 := by have := hsingle r; rw [← List.length_map (f := Sigma.fst), hfst]; exact this
    cases vals with
    | nil => rw [SymTy.giveBackSlotTy?, dagPre_filterMap_attach_eq, ← hfst] at hgb; simp [combineTupleBackTys] at hgb
    | cons p₁ ps => cases ps with | cons _ _ => simp at hlen_le | nil =>
      rcases p₁ with ⟨τ₁, a₁⟩; obtain ⟨hτ, ha⟩ := hsing ⟨τ₁, a₁⟩ rfl; imodintro
      iapply (dagPre_singleActiveTupleSlot_extract σ σs r m slotTy a_pack (σs.zip elemTys) τ₁ a₁ (fun p hp => (List.of_mem_zip hp).1) hcol hτ ha); iexact Hbag
  icases InterpAbsDag_prePackTupleBacks σ σs elemTys origTup Γ' (fun _ _ => iprop(emp)) hlen_σ hfresh halign hR_nd hproj_disj hcoh' hmut' hsr'
      (fun p hp τ a => by rw [hslot_k_ne p hp]) hpack_res $$ [] Hdag with ⟨%F_abs', %hlen_all, Hdag'⟩
  · iapply (dagPre_bigSepL_emp_emp Ω₁.abs (dagPre_tupleRegsOf σ)); itrivial
  iexists F_abs'; isplitr; · { ipureintro; exact ⟨hlen_all, hslot_k_ne⟩ }; dsimp only [Ω', env']; iexact Hdag'

end PrePackTupleSection

/-! ## Section 5: `prePackAdtBacks` Combinator (`expandSymBStruct` for `M49` & `switchEnumSym` for `M60`) -/

section PrePackAdtSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Active region variables on `.projLoans σ₀ ty R` matching `(σ, adtTy)` in `prePackAdtBacks`. -/
def dagPre_adtRegsOf (σ : SymId) (adtTy : SymTy) (A : RegionAbs) : List RegionVar :=
  A.entries.flatMap fun | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions adtTy then R else [] | _ => []

/-- Active field slot keys `(BackSlotKey.proj σᵢ r, sTy)` for ADT expansion at region `r`. -/
abbrev dagPre_adtActiveKeys (r : RegionVar) (fields : List (SymId × SymTy)) : List (BackSlotKey × SymTy) := dagPre_tupleActiveKeys r fields

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_adtRegs_nodup_of_entries (σ : SymId) (adtTy : SymTy) (es : List AbsProjEntry) (hnd : ∀ ty R, .projLoans σ ty R ∈ es → R.Nodup)
    (hpw : es.Pairwise fun e₁ e₂ => e₁.isActiveLoan = true → e₂.isActiveLoan = true → e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions) :
    (es.flatMap fun | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions adtTy then R else [] | _ => []).Nodup := by
  let P : AbsProjEntry → Option (List RegionVar) := fun | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions adtTy then some R else none | _ => none
  have hmap : (es.flatMap fun e => (P e).getD []) = (es.flatMap fun | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions adtTy then R else [] | _ => []) := by
    congr 1; funext e; cases e with | projLoans _ _ _ => dsimp [P]; split <;> rfl | _ => rfl
  rw [← hmap]; refine dagPre_entryRegs_nodup P σ es (fun e rs hPe he => ?_) hpw
  cases e with
  | projLoans σ₀ ty₀ R =>
    dsimp [P] at hPe
    by_cases hc : (σ₀ == σ && ty₀.eqUpToErasedRegions adtTy) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hPe; subst hPe
      simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨rfl, _⟩ := hc; exact ⟨rfl, rfl, rfl, hnd ty₀ R he⟩
    · simp [Bool.eq_false_iff.mpr hc] at hPe
  | _ => simp [P] at hPe

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_collectAdtUpdFields?_congr (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) (m₁ m₂ : SlotValMap ctx) :
    ∀ ps : List ((SymId × SymTy) × (Σ τ : SymTy, ctx.carrier τ)), (∀ p ∈ ps, m₁ (.proj p.1.1 r) = m₂ (.proj p.1.1 r)) →
      collectAdtUpdFields? ctx r m₁ ps = collectAdtUpdFields? ctx r m₂ ps
  | [], _ => rfl
  | ((σ_f, ty_f), ⟨_, _⟩) :: rest, hm => by
    simp only [collectAdtUpdFields?, bind, Option.bind]; rw [dagPre_collectAdtUpdFields?_congr ctx r m₁ m₂ rest fun p hp => hm p (.tail _ hp)]
    cases collectAdtUpdFields? ctx r m₂ rest with | none => rfl | some _ => dsimp; split; · { cases ty_f.giveBackSlotTy? [r] <;> simp [SlotValMap.getTyped?_congr (hm _ (.head _))] }; · rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private def dagPre_packAdtOne {ctx : PolyTyCtx Eff krate fd} (σ : SymId) (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy)
    (cs : List Int) (trs : List SymTraitRef) (vid? : Option VariantId) (fieldTys : List SymTy)
    (origVals : List (Σ τ : SymTy, ctx.carrier τ)) (fields : List (SymId × SymTy)) (acc : SlotValMap ctx) (r : RegionVar) : SlotValMap ctx :=
  let adtTy : SymTy := .adt id rs ts cs trs
  match adtTy.giveBackSlotTy? [r] with
  | none => acc | some slotAdtTy => match collectAdtUpdFields? ctx r acc (fields.zip origVals) with
    | none => acc | some updVals => match rightProdOfTypedList? ctx fieldTys updVals with
      | none => acc | some tup' => match (match vid? with | none => ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup' | some vid => ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup') with
        | some a_new => if he : adtTy.eraseSlotTy = slotAdtTy.eraseSlotTy then acc.insert (.proj σ r) slotAdtTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_new) else acc
        | none => acc

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_packAdtOne_pres_ne (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy)
    (cs : List Int) (trs : List SymTraitRef) (vid? : Option VariantId) (fieldTys : List SymTy) (origVals : List (Σ τ : SymTy, ctx.carrier τ))
    (fields : List (SymId × SymTy)) (r : RegionVar) (acc : SlotValMap ctx) (k : BackSlotKey) (hk : k ≠ .proj σ r) :
    dagPre_packAdtOne σ id rs ts cs trs vid? fieldTys origVals fields acc r k = acc k := by
  dsimp [dagPre_packAdtOne]
  cases (SymTy.adt id rs ts cs trs).giveBackSlotTy? [r] with | none => rfl | some slotAdtTy =>
    dsimp; cases collectAdtUpdFields? ctx r acc (fields.zip origVals) with | none => rfl | some updVals =>
      dsimp; cases rightProdOfTypedList? ctx fieldTys updVals with | none => rfl | some tup' =>
        dsimp; cases (match vid? with | none => ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup' | some vid => ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup') with
        | none => rfl | some a_new => dsimp; split <;> simp [SlotValMap.insert, beq_false_of_ne hk]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_packAdtStep_pres_ne (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy)
    (cs : List Int) (trs : List SymTraitRef) (vid? : Option VariantId) (fieldTys : List SymTy) (origVals : List (Σ τ : SymTy, ctx.carrier τ))
    (fields : List (SymId × SymTy)) (k : BackSlotKey) :
    ∀ (regs : List RegionVar) (m : SlotValMap ctx), (∀ r ∈ regs, k ≠ .proj σ r) →
      (regs.foldl (dagPre_packAdtOne σ id rs ts cs trs vid? fieldTys origVals fields) m) k = m k
  | [], _, _ => rfl | r :: regs, m, hk => by
    simp only [List.foldl_cons]
    rw [dagPre_packAdtStep_pres_ne ctx σ id rs ts cs trs vid? fieldTys origVals fields k regs _ fun r' hr' => hk r' (.tail _ hr'),
      dagPre_packAdtOne_pres_ne ctx σ id rs ts cs trs vid? fieldTys origVals fields r m k (hk r (.head _))]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_packAdtStep_hit (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy)
    (cs : List Int) (trs : List SymTraitRef) (vid? : Option VariantId) (fieldTys : List SymTy) (origVals : List (Σ τ : SymTy, ctx.carrier τ))
    (fields : List (SymId × SymTy)) (hnot_mem : ∀ p ∈ fields, p.1 ≠ σ) {r : RegionVar} {slotAdtTy : SymTy}
    {updVals : List (Σ τ : SymTy, ctx.carrier τ)} {tup' : rightProdType (fieldTys.map ctx.carrier)} {a_new : ctx.carrier (.adt id rs ts cs trs)}
    (regs : List RegionVar) (m : SlotValMap ctx) (hnd : regs.Nodup) (hr : r ∈ regs)
    (hgb : (SymTy.adt id rs ts cs trs).giveBackSlotTy? [r] = some slotAdtTy)
    (hcol : collectAdtUpdFields? ctx r m (fields.zip origVals) = some updVals)
    (hrp : rightProdOfTypedList? ctx fieldTys updVals = some tup')
    (hpk : (match vid? with | none => ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup' | some vid => ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup') = some a_new) :
    (regs.foldl (dagPre_packAdtOne σ id rs ts cs trs vid? fieldTys origVals fields) m).getTyped? (.proj σ r) slotAdtTy =
      some (cast (ctx.carrier_eq_of_eraseSlotTy_eq (dagPre_adt_giveBackSlotTy?_eraseSlotTy hgb)) a_new) := by
  induction regs generalizing m with
  | nil => cases hr
  | cons r₀ regs ih =>
    rw [List.nodup_cons] at hnd; simp only [List.foldl_cons]; rcases List.mem_cons.mp hr with rfl | htl
    · rw [SlotValMap.getTyped?_congr (dagPre_packAdtStep_pres_ne ctx σ id rs ts cs trs vid? fieldTys origVals fields (.proj σ r) regs _ fun r' hr' heq => hnd.1 (by cases heq; exact hr'))]
      dsimp [dagPre_packAdtOne]; simp only [hgb, hcol, hrp, hpk]; rw [dite_eq_left_of_eq_true (eq_true (dagPre_adt_giveBackSlotTy?_eraseSlotTy hgb)), SlotValMap.getTyped?_insert_self]
    · have hcongr : collectAdtUpdFields? ctx r _ (fields.zip origVals) = collectAdtUpdFields? ctx r m (fields.zip origVals) :=
        dagPre_collectAdtUpdFields?_congr ctx r _ m (fields.zip origVals) fun p hp =>
          dagPre_packAdtOne_pres_ne ctx σ id rs ts cs trs vid? fieldTys origVals fields r₀ m (.proj p.1.1 r) fun heq => hnot_mem p.1 (List.of_mem_zip hp).1 (by cases heq; rfl)
      exact ih _ hnd.2 htl (hcongr.trans hcol)

/-- Transport `InterpAbsDag` across `prePackAdtBacks` (`[P1-1]` without unused `(SymTy.tuple fieldTys).containsRegion ρ`). -/
theorem InterpAbsDag_prePackAdtBacks {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac} {Ω₁ : SymState} {env_exec : SymExecEnv ctx}
    (σ : SymId) (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (vid? : Option VariantId) (fieldTys : List SymTy) (origTup : rightProdType (fieldTys.map ctx.carrier)) (fields : List (SymId × SymTy))
    (Γ' : SymValEnv ctx) (rewriteEntries : List AbsProjEntry → List AbsProjEntry) (P_of : AbsId → RegionVar → IProp GF)
    (hrewr_eq : ∀ A ∈ Ω₁.abs, rewriteEntries A.entries = A.entries.flatMap fun
      | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions (.adt id rs ts cs trs) then
          fields.filterMap fun (σ_f, ty_f) => let R_f := R.filter (ty_f.containsRegion ·); if ty_f.hasBorrows && !R_f.isEmpty then some (.projLoans σ_f ty_f R_f) else none
        else [.projLoans σ₀ ty R] | e => [e])
    (hfresh : ∀ p ∈ fields, Ω₁.SymFresh p.1)
    (halign : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∃ ty₀, e.ty? = some ty₀ ∧ ty₀.eqUpToErasedRegions (.adt id rs ts cs trs) = true ∧ e.kind = .projLoans) ∧
      ∀ ρ ∈ e.regions, (match e.ty? with | some ty₀ => ty₀.giveBackSlotTy? [ρ] = (SymTy.adt id rs ts cs trs).giveBackSlotTy? [ρ] | none => True))
    (hR_nd : ∀ A ∈ Ω₁.abs, ∀ ty R, .projLoans σ ty R ∈ A.entries → R.Nodup)
    (hproj_disj : ∀ A ∈ Ω₁.abs, A.entries.Pairwise fun e₁ e₂ => e₁.isActiveLoan = true → e₂.isActiveLoan = true → e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions)
    (hcoh' : ProjSlotTyCoherent { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := rewriteEntries A.entries } })
    (hmut' : MutLoanSlotTyCoherent env L U { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := rewriteEntries A.entries } })
    (hsr' : SlotResEraseCoherent ctx slotRes' L U (· ∈ ({ Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := rewriteEntries A.entries } } : SymState).allLoans))
    (hslot_pres : ∀ p, (∀ q ∈ fields, ∀ r, p ≠ .proj q.1 r) → ∀ τ a, slotRes' p τ a = slotRes p τ a)
    (hpack_res : ∀ A ∈ Ω₁.abs, ∀ r ∈ dagPre_adtRegsOf σ (.adt id rs ts cs trs) A, ∀ (m : SlotValMap ctx) (slotAdtTy : SymTy)
        (hgb : (SymTy.adt id rs ts cs trs).giveBackSlotTy? [r] = some slotAdtTy),
        WireSlotBag env ctx bridge L γt slotRes' U (dagPre_adtActiveKeys r fields) m -∗ P_of A.id r -∗ |={⊤}=>
          ∃ (updVals : List (Σ τ : SymTy, ctx.carrier τ)) (tup' : rightProdType (fieldTys.map ctx.carrier)) (a_new : ctx.carrier (.adt id rs ts cs trs)),
            ⌜collectAdtUpdFields? ctx r m (fields.zip (unpackRightProd ctx fieldTys origTup)) = some updVals ∧
             rightProdOfTypedList? ctx fieldTys updVals = some tup' ∧
             (match vid? with | none => ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup' | some vid => ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup') = some a_new ∧
             SlotCarrierBridgeRel env ctx bridge slotAdtTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq (dagPre_adt_giveBackSlotTy?_eraseSlotTy hgb)) a_new)⌝ ∗
            slotRes (.proj σ r) slotAdtTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq (dagPre_adt_giveBackSlotTy?_eraseSlotTy hgb)) a_new)) :
    let adtTy : SymTy := .adt id rs ts cs trs
    let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := rewriteEntries A.entries } }
    let env' := prePackAdtBacks ctx Ω₁.abs σ id rs ts cs trs vid? fieldTys origTup fields (env_exec.withVals (fun _ => Γ'))
    ([∗list] A ∈ Ω₁.abs, [∗list] r ∈ dagPre_adtRegsOf σ adtTy A, P_of A.id r) -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω₁ env_exec -∗
    ∃ F_abs' : AbsId → List AbsEntryFrac, ⌜∀ A ∈ Ω'.abs, A.entries.length = (F_abs' A.id).length⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx edges F_abs' Ω' env' := by
  intro adtTy Ω' env'
  let entryRegs : AbsProjEntry → List RegionVar := fun | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions adtTy then R else [] | _ => []
  let isRep : AbsProjEntry → Bool := fun | .projLoans σ₀ ty _ => σ₀ == σ && ty.eqUpToErasedRegions adtTy | _ => false
  let rewrE : AbsProjEntry → List AbsProjEntry := fun
    | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions adtTy then
        fields.filterMap fun (σ_f, ty_f) => let R_f := R.filter (ty_f.containsRegion ·); if ty_f.hasBorrows && !R_f.isEmpty then some (.projLoans σ_f ty_f R_f) else none
      else [.projLoans σ₀ ty R] | e => [e]
  let origVals := unpackRightProd ctx fieldTys origTup
  let stepM (A : RegionAbs) (m : SlotValMap ctx) : SlotValMap ctx := (A.entries.flatMap entryRegs).foldl (dagPre_packAdtOne σ id rs ts cs trs vid? fieldTys origVals fields) m
  have hnot_σs : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, ∀ q ∈ fields, e.containsSym q.1 = false := fun A hA e he q hq => by
    cases hc : e.containsSym q.1 with | false => rfl | true => exact absurd (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)) (hfresh q hq)
  have hslot_orig := dagPre_slot_orig_of_fresh (ctx := ctx) (Ω := Ω₁) (slotRes := slotRes) (slotRes' := slotRes')
    (syms := fields.map Prod.fst) (fun s hs => by rcases List.mem_map.mp hs with ⟨q, hq, rfl⟩; exact hfresh q hq)
    (fun p hp => hslot_pres p fun q hq r => hp q.1 (List.mem_map_of_mem hq) r)
  have henv_eq : Ω₁.abs.foldl (fun envAcc A => if !(A.entries.flatMap entryRegs).isEmpty then envAcc.preMapBack A.id (stepM A) else envAcc)
      (env_exec.withVals (fun _ => Γ')) = env' :=
    dagPre_foldl_preMapBack_if_neg ctx (fun A => A.entries.flatMap entryRegs) stepM Ω₁.abs (env_exec.withVals (fun _ => Γ'))
  rw [← henv_eq]
  exact dagPre_projLoanExpand_lift (env := env) (ctx := ctx) (bridge := bridge) (MSpecs := MSpecs)
    (L := L) (Γ := Γ) (Γ_symB := Γ_symB) (S := S) (γt := γt) (slotRes := slotRes) (slotRes' := slotRes')
    (U := U) (ectx := ectx) (edges := edges) (F_abs := F_abs) (Ω₁ := Ω₁) (env_exec := env_exec)
    (env_base := env_exec.withVals (fun _ => Γ')) σ entryRegs stepM rewriteEntries rewrE isRep P_of ⟨rfl, rfl, rfl⟩ hrewr_eq
    (fun e hf => by cases e with | projLoans σ₀ ty₀ R => have hf' : isRep (.projLoans σ₀ ty₀ R) = false := hf; dsimp only [isRep] at hf'; dsimp only [rewrE]; rw [hf']; rfl | _ => rfl)
    (fun e hr => by cases e with
      | projLoans σ₀ ty₀ R =>
        simp only [isRep] at hr
        refine ⟨fun e' he' ℓ => by simp only [rewrE, hr, ↓reduceIte, List.mem_filterMap] at he'; rcases he' with ⟨⟨_, _⟩, _, hs⟩; (split at hs <;> cases hs); rfl, ?_, rfl⟩
        simp only [rewrE, hr, ↓reduceIte]; rw [List.flatMap_eq_nil_iff]; intro e' he'
        simp only [List.mem_filterMap] at he'; rcases he' with ⟨⟨_, _⟩, _, hs⟩; (split at hs <;> cases hs); rfl
      | _ => simp [isRep] at hr)
    (fun A hem m => by dsimp [stepM]; rw [hem]; rfl) (fun A k hk m => by dsimp [stepM]; exact dagPre_packAdtStep_pres_ne ctx σ id rs ts cs trs vid? fieldTys origVals fields k _ m fun r _ => hk r)
    (fun A hA e he hrf p hp r heq => by cases e with
      | projLoans s _ _ =>
        simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hp; rcases hp with ⟨r₁, _, _, _, hpeq⟩
        have hs : s = σ := by have := (congrArg Prod.fst hpeq).trans heq; cases this; rfl
        subst hs; obtain ⟨⟨ty₁, hty₁, heq₁, _⟩, _⟩ := halign A hA _ he rfl rfl; cases hty₁; dsimp only [isRep, adtTy] at hrf; simp [heq₁] at hrf
      | symProj s _ _ isL =>
        cases isL
        · simp [absInKeysOfEntry] at hp
        · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hp; rcases hp with ⟨r₁, _, _, _, hpeq⟩
          have hs : s = σ := by have := (congrArg Prod.fst hpeq).trans heq; cases this; rfl
          subst hs; obtain ⟨⟨_, _, _, hk⟩, _⟩ := halign A hA _ he rfl rfl; cases hk
      | loanMut _ _ => simp [absInKeysOfEntry] at hp; rw [hp] at heq; cases heq
      | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | projBorrows _ _ _ => simp [absInKeysOfEntry] at hp)
    hslot_orig (fun p hp => hslot_pres p fun q _ r h => hp q.1 r h) hcoh' hmut' hsr'
    (fun A hA e heA hr m_in => by
      iintro HP_hd Hhd; cases e with
      | projLoans σ₀ ty₀ R =>
        simp only [isRep, Bool.and_eq_true] at hr; rcases hr with ⟨hσ₀, hty_eq⟩
        have hσ_eq := beq_iff_eq.mp hσ₀; subst σ₀
        have hnot_mem : ∀ q ∈ fields, q.1 ≠ σ := fun q hq heq => by have hc := hnot_σs A hA (.projLoans σ ty₀ R) heA q hq; rw [heq] at hc; simp [AbsProjEntry.containsSym] at hc
        have hregs_nd : (A.entries.flatMap entryRegs).Nodup := dagPre_adtRegs_nodup_of_entries σ adtTy A.entries (hR_nd A hA) (hproj_disj A hA)
        have hhal := halign A hA (.projLoans σ ty₀ R) heA rfl rfl
        have hR_sub : ∀ r ∈ R, r ∈ A.entries.flatMap entryRegs := fun r hrR => List.mem_flatMap.mpr ⟨.projLoans σ ty₀ R, heA, by simp [entryRegs, hty_eq, hrR]⟩
        have hbag0 : InterpAbsInEntries env ctx bridge L γt slotRes' U m_in (rewrE (.projLoans σ ty₀ R)) ⊢@{IProp GF}
            WireSlotBag env ctx bridge L γt slotRes' U (R.flatMap fun r => dagPre_adtActiveKeys r fields) m_in := by
          refine (InterpAbsInEntries_equiv_wireSlotBag ..).1.trans ?_
          have hkeys_eq : (rewrE (.projLoans σ ty₀ R)).flatMap absInKeysOfEntry =
              fields.flatMap fun (σ_f, ty_f) => R.filterMap fun r => (ty_f.giveBackSlotTy? [r]).map fun sTy => (.proj σ_f r, sTy) := by
            simpa [rewrE, hty_eq] using dagPre_filterMap_expandProj_keys true fields R
          rw [hkeys_eq]
          change WireSlotBag env ctx bridge L γt slotRes' U (fields.flatMap fun x => R.filterMap fun r => (x.2.giveBackSlotTy? [r]).map fun sTy => (.proj x.1 r, sTy)) m_in ⊢@{IProp GF} _
          simp only [dagPre_adtActiveKeys, dagPre_tupleActiveKeys_eq_filterMap]
          exact dagEnd_wireSlotBag_perm env ctx bridge L γt slotRes' (U := U) (dagPre_flatMap_filterMap_swap (fun x r => (x.2.giveBackSlotTy? [r]).map fun sTy => (BackSlotKey.proj x.1 r, sTy)) fields R) m_in
        ihave Hbag := hbag0 $$ Hhd; have hEntry_eq : entryRegs (.projLoans σ ty₀ R) = R := by simp [entryRegs, hty_eq]
        irevert HP_hd; rw [hEntry_eq]; iintro HP_hd
        have hrec : ∀ (Rs : List RegionVar), (∀ ρ ∈ Rs, ty₀.giveBackSlotTy? [ρ] = (SymTy.adt id rs ts cs trs).giveBackSlotTy? [ρ]) →
            (∀ r ∈ Rs, r ∈ A.entries.flatMap entryRegs) → ([∗list] r ∈ Rs, P_of A.id r) -∗
            WireSlotBag env ctx bridge L γt slotRes' U (Rs.flatMap fun r => dagPre_adtActiveKeys r fields) m_in -∗
            |={⊤}=> InterpAbsInEntry env ctx bridge L γt slotRes U (stepM A m_in) (.projLoans σ ty₀ Rs) := by
          intro Rs hRs1 hRs2; induction Rs with
          | nil => iintro _ _; imodintro; iapply (dagPre_interpIn_projLoans_nil (stepM A m_in) σ ty₀).2; itrivial
          | cons r rs_tl ihr =>
            iintro HPrs HbagR; irevert HbagR; rw [List.flatMap_cons]; iintro HbagR
            icases (WireSlotBag_append env ctx bridge L γt slotRes' (dagPre_adtActiveKeys r fields) _ m_in).1 $$ HbagR with ⟨Hr_bag, Hrs_bag⟩
            icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ HPrs with ⟨HPr, HPrs'⟩
            imod (ihr (fun r' hr' => hRs1 r' (.tail _ hr')) (fun r' hr' => hRs2 r' (.tail _ hr'))) $$ HPrs' Hrs_bag with Htl
            cases hgb : (SymTy.adt id rs ts cs trs).giveBackSlotTy? [r] with
            | none =>
              imodintro; iapply (dagPre_interpIn_projLoans_cons (stepM A m_in) σ ty₀ r rs_tl).2; rw [hRs1 r (.head _), hgb]
              isplitl [Hr_bag HPr]; · { itrivial }; · iexact Htl
            | some slotAdtTy =>
              imod (hpack_res A hA r (hRs2 r (.head _)) m_in slotAdtTy hgb) $$ Hr_bag HPr with ⟨%updVals, %tup', %a_new, %⟨hcol, hrp, hpk, hrel_adt⟩, Hslot_adt⟩
              have hgt := dagPre_packAdtStep_hit ctx σ id rs ts cs trs vid? fieldTys origVals fields hnot_mem (A.entries.flatMap entryRegs) m_in hregs_nd (hRs2 r (.head _)) hgb hcol hrp hpk
              imodintro; iapply (dagPre_interpIn_projLoans_cons (stepM A m_in) σ ty₀ r rs_tl).2; rw [hRs1 r (.head _), hgb]
              isplitl [Hslot_adt]; · { unfold SlotResEntry; iexists _; isplitr; · { ipureintro; exact ⟨hgt, hrel_adt⟩ }; unfold LoanMutSlotPayload; iexact Hslot_adt }; · iexact Htl
        ihave Hres := hrec R hhal.2 hR_sub $$ HP_hd Hbag; iexact Hres
      | _ => simp [isRep] at hr)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_expandSymStructInEntries_cons (σ : SymId) (σs : List SymId) (fieldTys : List SymTy)
    (e : AbsProjEntry) (es : List AbsProjEntry) :
    expandSymStructInEntries σ σs fieldTys (e :: es) =
      (match e with
       | .projLoans σ' (.adt _ _ _ _ _) R =>
         if σ' == σ then (σs.zip fieldTys).filterMap (fun (σ_f, ty_f) => let R_f := R.filter (ty_f.containsRegion ·); if ty_f.hasBorrows && !R_f.isEmpty then some (.projLoans σ_f ty_f R_f) else none) else [e]
       | _ => [e]) ++ expandSymStructInEntries σ σs fieldTys es := by
  simp only [expandSymStructInEntries, List.flatMap_cons]
  cases e with | projLoans _ ty _ => cases ty <;> rfl | _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagPre_expandSymStructInEntries_rewr_eq (σ : SymId) (σs : List SymId) (fieldTys : List SymTy)
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) (es : List AbsProjEntry)
    (htys_eq : ∀ id' rs' ts' cs' trs' R, .projLoans σ (.adt id' rs' ts' cs' trs') R ∈ es →
      (SymTy.adt id' rs' ts' cs' trs').eqUpToErasedRegions (.adt id rs ts cs trs) = true) :
    expandSymStructInEntries σ σs fieldTys es = es.flatMap fun
      | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions (.adt id rs ts cs trs) then
          (σs.zip fieldTys).filterMap fun (σ_f, ty_f) => let R_f := R.filter (ty_f.containsRegion ·); if ty_f.hasBorrows && !R_f.isEmpty then some (.projLoans σ_f ty_f R_f) else none
        else [.projLoans σ₀ ty R] | e => [e] := by
  have hf_nonadt : ∀ (t : SymTy), (∀ a b c d e, t ≠ .adt a b c d e) → t.eqUpToErasedRegions (.adt id rs ts cs trs) = false := fun t ht =>
    Bool.eq_false_iff.mpr fun h => by
      have heq := beq_iff_eq.mp h
      cases t with | adt _ _ _ _ _ => exact ht _ _ _ _ _ rfl | _ => simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ih' := ih fun id' rs' ts' cs' trs' R hm => htys_eq id' rs' ts' cs' trs' R (.tail _ hm)
    rw [dagPre_expandSymStructInEntries_cons, ih', List.flatMap_cons]
    cases e with
    | projLoans σ₀ ty₀ R =>
      (cases ty₀ with
      | adt id' rs' ts' cs' trs' =>
        dsimp only; by_cases hσ : σ₀ = σ
        · subst hσ; simp [htys_eq id' rs' ts' cs' trs' R (.head _)]
        · simp [beq_false_of_ne hσ]
      | _ => dsimp only; rw [hf_nonadt _ (by intro _ _ _ _ _ h; cases h)]; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte])
    | _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagPre_expandEnumAbsEntries_rewr_eq (σ : SymId) (adtTy : SymTy) (fields : List (SymId × SymTy)) (es : List AbsProjEntry)
    (hno_bor : ∀ ty R isL, (.projBorrows σ ty R ∈ es ∨ .symProj σ ty R isL ∈ es) → ty.eqUpToErasedRegions adtTy = false) :
    expandEnumAbsEntries σ adtTy fields es = es.flatMap fun
      | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions adtTy then
          fields.filterMap fun (σ_f, ty_f) => let R_f := R.filter (ty_f.containsRegion ·); if ty_f.hasBorrows && !R_f.isEmpty then some (.projLoans σ_f ty_f R_f) else none
        else [.projLoans σ₀ ty R] | e => [e] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ih' := ih fun ty R isL hm => hno_bor ty R isL (hm.elim (Or.inl ∘ .tail _) (Or.inr ∘ .tail _))
    cases e with
    | projLoans _ _ _ => simp only [expandEnumAbsEntries, List.flatMap_cons, ih']; split <;> rfl
    | projBorrows σ₀ ty₀ R =>
      simp only [expandEnumAbsEntries, List.flatMap_cons, ih']
      by_cases hσ : σ₀ = σ
      · subst hσ; simp [hno_bor ty₀ R true (Or.inl (.head _))]
      · simp [beq_false_of_ne hσ]
    | symProj σ₀ ty₀ R isL =>
      simp only [expandEnumAbsEntries, List.flatMap_cons, ih']
      by_cases hσ : σ₀ = σ
      · subst hσ; simp [hno_bor ty₀ R isL (Or.inr (.head _))]
      · simp [beq_false_of_ne hσ]
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
      simp only [expandEnumAbsEntries, List.flatMap_cons, ih']; rfl

end PrePackAdtSection


/-! ## Section 6: `splitProjAdt` Combinators (`StateRelStepWithEnv.splitProjAdt` for `M55`) -/

section SplitProjAdtSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_countP_eq_one_filterMap {α β : Type} (p : α → Bool) (f : α → Option β) (hp : ∀ x, (f x).isSome = true → p x = true) :
    ∀ xs : List α, xs.countP p = 1 → ∃ x₀, xs.find? p = some x₀ ∧ xs.filterMap f = (f x₀).toList
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.countP_cons, List.find?_cons, List.filterMap_cons] at h ⊢; cases hx : p x with
    | true =>
      rw [hx] at h; dsimp at h; have h0 : xs.countP p = 0 := by omega
      have hnil : xs.filterMap f = [] := List.filterMap_eq_nil_iff.mpr fun y hy => by
        cases hf : f y with | none => rfl | some _ => have := List.countP_pos_iff.mpr ⟨y, hy, hp y (by simp [hf])⟩; omega
      exact ⟨x, rfl, by cases f x <;> simp [hnil]⟩
    | false =>
      rw [hx] at h; dsimp at h
      have hfx : f x = none := by cases h0 : f x with | none => rfl | some _ => have := hp x (by simp [h0]); rw [this] at hx; cases hx
      obtain ⟨x₀, hfd, hfm⟩ := dagPre_countP_eq_one_filterMap p f hp xs h; exact ⟨x₀, hfd, by simp [hfx, hfm]⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_splitProj_wireKeys_perm (isLoan : Bool) (σ : SymId) (rs : List RegionVar) (fieldTys : List SymTy)
    (hcnt : rs.all (fun r => fieldTys.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true) :
    ((splitProjEntriesForTys isLoan σ rs fieldTys).flatMap (if isLoan then absInKeysOfEntry else absOutKeysOfEntry)).Perm
      (rs.filterMap fun r => match fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) with
        | some ty_f => (ty_f.giveBackSlotTy? [r]).map fun fSlotTy => (.proj σ r, fSlotTy) | none => none) := by
  have h1 : ((splitProjEntriesForTys isLoan σ rs fieldTys).flatMap (if isLoan then absInKeysOfEntry else absOutKeysOfEntry)) =
      (fieldTys.map (σ, ·)).flatMap (fun p => rs.filterMap fun r => (p.2.giveBackSlotTy? [r]).map fun sTy => (.proj p.1 r, sTy)) := by
    simpa [splitProjEntriesForTys, List.filterMap_map, Function.comp_def] using dagPre_filterMap_expandProj_keys isLoan (fieldTys.map (σ, ·)) rs
  rw [h1]; refine (dagPre_flatMap_filterMap_swap (fun (σᵢ, tᵢ) r => (tᵢ.giveBackSlotTy? [r]).map fun sTy => (BackSlotKey.proj σᵢ r, sTy)) (fieldTys.map (σ, ·)) rs).trans ?_; clear h1
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq, List.flatMap_cons, List.filterMap_cons] at hcnt ⊢
    obtain ⟨ty_f, hfd, hfm⟩ := dagPre_countP_eq_one_filterMap (fun ty => ty.hasBorrows && ty.containsRegion r) (fun ty => (ty.giveBackSlotTy? [r]).map fun sTy => (BackSlotKey.proj σ r, sTy))
      (fun ty h => by cases hgb : ty.giveBackSlotTy? [r] with | none => simp [hgb] at h | some _ => have ⟨hc, hb⟩ := dagPre_giveBackSlotTy?_imp_containsRegion r ty (by simp [hgb]); simp [hb, hc]) fieldTys hcnt.1
    have hmap_fm : (fieldTys.map (σ, ·)).filterMap (fun x => (x.2.giveBackSlotTy? [r]).map fun sTy => (BackSlotKey.proj x.1 r, sTy)) =
        ((ty_f.giveBackSlotTy? [r]).map fun fSlotTy => (BackSlotKey.proj σ r, fSlotTy)).toList := by simpa [List.filterMap_map, Function.comp_def] using hfm
    rw [hmap_fm, hfd]; dsimp only; have ih' := ih (List.all_eq_true.mpr fun r' hr' => beq_iff_eq.mp (List.all_eq_true.mp hcnt.2 r' hr')); simp only [List.filterMap_map] at ih' ⊢; cases ty_f.giveBackSlotTy? [r] <;> simp [ih']

private theorem dagPre_splitProj_focus_meta {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {env_exec : SymExecEnv ctx} {aid : AbsId} {A : RegionAbs}
    {e : AbsProjEntry} {pre suf repl : List AbsProjEntry} (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hes : A.entries = pre ++ [e] ++ suf) (hno_loan_repl : ∀ e' ∈ repl, ∀ ℓ, e'.containsLoan ℓ = false)
    (hio : ∀ ℓ ∈ Ω.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) :
    let A' : RegionAbs := { A with entries := pre ++ repl ++ suf }
    Ω.updateAbsEntries aid (pre ++ repl ++ suf) = Ω.updateAbs aid (fun _ => A') ∧
    (∀ ℓ ∈ loansInAbs A', ℓ ∈ Ω.allLoans) ∧ (∀ ℓ ∈ (Ω.updateAbs aid (fun _ => A')).allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) := by
  have hAmem := dagEnd_findAbs?_mem hA; let A' : RegionAbs := { A with entries := pre ++ repl ++ suf }
  have hupd_eq : Ω.updateAbsEntries aid (pre ++ repl ++ suf) = Ω.updateAbs aid (fun _ => A') := by
    dsimp [SymState.updateAbsEntries, SymState.updateAbs]; congr 1; refine List.map_congr_left fun B hB => ?_
    by_cases hid : B.id = aid
    · simp only [dagEnd_findAbs?_eq_of_mem_unique hA huniq hB hid, A']
    · simp [beq_false_of_ne hid]
  have hloans_sub : ∀ ℓ ∈ loansInAbs A', ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
    rw [mem_loansInAbs_iff] at hℓ; simp only [A', RegionAbs.containsLoan, List.any_append, Bool.or_eq_true] at hℓ
    rcases hℓ with (h1 | h2) | h3
    · rw [List.any_eq_true] at h1; rcases h1 with ⟨x, hx, hcx⟩; exact (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hAmem, List.any_eq_true.mpr ⟨x, by rw [hes]; exact List.mem_append_left _ (List.mem_append_left _ hx), hcx⟩⟩)))
    · rw [List.any_eq_true] at h2; rcases h2 with ⟨x, hx, hcx⟩; rw [hno_loan_repl x hx ℓ] at hcx; cases hcx
    · rw [List.any_eq_true] at h3; rcases h3 with ⟨x, hx, hcx⟩; exact (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hAmem, List.any_eq_true.mpr ⟨x, by rw [hes]; exact List.mem_append_right _ hx, hcx⟩⟩)))
  have hall_sub := dagPre_allLoans_subset_of_updateAbsEntries Ω aid (pre ++ repl ++ suf) fun B hB hid x hx => by
    have hBA := dagEnd_findAbs?_eq_of_mem_unique hA huniq hB hid; subst hBA
    rcases List.mem_append.mp hx with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact Or.inl (by rw [hes]; exact List.mem_append_left _ (List.mem_append_left _ h1))
      · exact Or.inr (hno_loan_repl x h2)
    · exact Or.inl (by rw [hes]; exact List.mem_append_right _ h3)
  exact ⟨hupd_eq, hloans_sub, fun ℓ hℓ => hio ℓ (hall_sub ℓ (hupd_eq ▸ hℓ))⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_find?_of_countP_pos {α : Type} (p : α → Bool) : ∀ xs : List α, 0 < xs.countP p → ∃ x, xs.find? p = some x
  | [], h => by simp at h | x :: xs, h => by simp only [List.countP_cons, List.find?_cons] at h ⊢; cases hx : p x with | true => exact ⟨x, rfl⟩ | false => rw [hx] at h; exact dagPre_find?_of_countP_pos p xs h

private def dagPre_splitAdtLoanOne {ctx : PolyTyCtx Eff krate fd} (σ : SymId) (id : TypeDeclId) (rsArgs : List RegionVar) (tsArgs : List SymTy)
    (csArgs : List Int) (trsArgs : List SymTraitRef) (fieldTys : List SymTy)
    (a_orig : ctx.carrier (.adt id rsArgs tsArgs csArgs trsArgs)) (origVals : List (Σ τ : SymTy, ctx.carrier τ))
    (accM : SlotValMap ctx) (r : RegionVar) : SlotValMap ctx :=
  let adtTy : SymTy := .adt id rsArgs tsArgs csArgs trsArgs
  match fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r), adtTy.giveBackSlotTy? [r] with
  | some ty_f, some adtSlotTy => match ty_f.giveBackSlotTy? [r] with
    | none =>
      if he : adtTy.eraseSlotTy = adtSlotTy.eraseSlotTy then
        accM.insert (.proj σ r) adtSlotTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_orig)
      else accM
    | some fSlotTy => match accM.getTyped? (.proj σ r) fSlotTy with
      | none => accM | some a_field => match splitProjAdtMergeFields? ctx r a_field (fieldTys.zip origVals) with
        | none => accM | some updVals => match rightProdOfTypedList? ctx fieldTys updVals with
          | none => accM | some tup' => match ctx.adtCodec.packStruct? id rsArgs tsArgs csArgs trsArgs fieldTys tup' with
            | none => accM | some a_new => if he : adtTy.eraseSlotTy = adtSlotTy.eraseSlotTy then accM.insert (.proj σ r) adtSlotTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_new) else accM
  | _, _ => accM

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_splitAdtLoanOne_pres_ne (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (id : TypeDeclId) (rsArgs : List RegionVar)
    (tsArgs : List SymTy) (csArgs : List Int) (trsArgs : List SymTraitRef) (fieldTys : List SymTy)
    (a_orig : ctx.carrier (.adt id rsArgs tsArgs csArgs trsArgs)) (origVals : List (Σ τ : SymTy, ctx.carrier τ))
    (r : RegionVar) (accM : SlotValMap ctx) (k : BackSlotKey) (hk : k ≠ .proj σ r) :
    dagPre_splitAdtLoanOne σ id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals accM r k = accM k := by
  dsimp [dagPre_splitAdtLoanOne]
  cases fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) with | none => rfl | some ty_f =>
    cases (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r] with | none => rfl | some adtSlotTy =>
      dsimp; cases ty_f.giveBackSlotTy? [r] with
      | none => dsimp; split <;> simp [SlotValMap.insert, beq_false_of_ne hk]
      | some fSlotTy =>
        dsimp; cases accM.getTyped? (.proj σ r) fSlotTy with | none => rfl | some a_field =>
          dsimp; cases splitProjAdtMergeFields? ctx r a_field (fieldTys.zip origVals) with | none => rfl | some updVals =>
            dsimp; cases rightProdOfTypedList? ctx fieldTys updVals with | none => rfl | some tup' =>
              dsimp; cases ctx.adtCodec.packStruct? id rsArgs tsArgs csArgs trsArgs fieldTys tup' with
              | none => rfl | some a_new => dsimp; split <;> simp [SlotValMap.insert, beq_false_of_ne hk]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_splitProjLoanStep_pres_ne (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (id : TypeDeclId) (rsArgs : List RegionVar)
    (tsArgs : List SymTy) (csArgs : List Int) (trsArgs : List SymTraitRef) (fieldTys : List SymTy)
    (a_orig : ctx.carrier (.adt id rsArgs tsArgs csArgs trsArgs)) (origVals : List (Σ τ : SymTy, ctx.carrier τ))
    (k : BackSlotKey) : ∀ (rs : List RegionVar) (m : SlotValMap ctx), (∀ r ∈ rs, k ≠ .proj σ r) →
      (rs.foldl (dagPre_splitAdtLoanOne σ id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals) m) k = m k
  | [], _, _ => rfl | r :: rs, m, hk => by
    simp only [List.foldl_cons]; rw [dagPre_splitProjLoanStep_pres_ne ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals k rs _ fun r' hr' => hk r' (.tail _ hr'),
      dagPre_splitAdtLoanOne_pres_ne ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals r m k (hk r (.head _))]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_splitProjLoanStep_hit (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (id : TypeDeclId) (rsArgs : List RegionVar)
    (tsArgs : List SymTy) (csArgs : List Int) (trsArgs : List SymTraitRef) (fieldTys : List SymTy)
    (a_orig : ctx.carrier (.adt id rsArgs tsArgs csArgs trsArgs)) (origVals : List (Σ τ : SymTy, ctx.carrier τ))
    {r : RegionVar} {ty_f fSlotTy adtSlotTy : SymTy} {a_field : ctx.carrier fSlotTy} {updVals : List (Σ τ : SymTy, ctx.carrier τ)}
    {tup' : rightProdType (fieldTys.map ctx.carrier)} {a_new : ctx.carrier (.adt id rsArgs tsArgs csArgs trsArgs)}
    (rs : List RegionVar) (m : SlotValMap ctx) (hnd : rs.Nodup) (hr : r ∈ rs)
    (hfd : fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ty_f) (hgf : ty_f.giveBackSlotTy? [r] = some fSlotTy)
    (hga : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r] = some adtSlotTy) (hget : m.getTyped? (.proj σ r) fSlotTy = some a_field)
    (hmg : splitProjAdtMergeFields? ctx r a_field (fieldTys.zip origVals) = some updVals) (hrp : rightProdOfTypedList? ctx fieldTys updVals = some tup')
    (hpk : ctx.adtCodec.packStruct? id rsArgs tsArgs csArgs trsArgs fieldTys tup' = some a_new) :
    (rs.foldl (dagPre_splitAdtLoanOne σ id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals) m).getTyped? (.proj σ r) adtSlotTy =
      some (cast (ctx.carrier_eq_of_eraseSlotTy_eq (dagPre_adt_giveBackSlotTy?_eraseSlotTy hga)) a_new) := by
  induction rs generalizing m with
  | nil => cases hr
  | cons r₀ rs ih =>
    rw [List.nodup_cons] at hnd; simp only [List.foldl_cons]; rcases List.mem_cons.mp hr with rfl | htl
    · rw [SlotValMap.getTyped?_congr (dagPre_splitProjLoanStep_pres_ne ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals (.proj σ r) rs _ fun r' hr' heq => hnd.1 (by cases heq; exact hr'))]
      dsimp [dagPre_splitAdtLoanOne]; simp only [hfd, hga, hgf, hget, hmg, hrp, hpk]; rw [dite_eq_left_of_eq_true (eq_true (dagPre_adt_giveBackSlotTy?_eraseSlotTy hga)), SlotValMap.getTyped?_insert_self]
    · have hne : (.proj σ r : BackSlotKey) ≠ .proj σ r₀ := fun heq => hnd.1 (by cases heq; exact htl)
      exact ih _ hnd.2 htl (by rw [SlotValMap.getTyped?_congr (dagPre_splitAdtLoanOne_pres_ne ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals r₀ m (.proj σ r) hne)]; exact hget)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_splitProjLoanStep_hit_none (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (id : TypeDeclId) (rsArgs : List RegionVar)
    (tsArgs : List SymTy) (csArgs : List Int) (trsArgs : List SymTraitRef) (fieldTys : List SymTy)
    (a_orig : ctx.carrier (.adt id rsArgs tsArgs csArgs trsArgs)) (origVals : List (Σ τ : SymTy, ctx.carrier τ))
    {r : RegionVar} {ty_f adtSlotTy : SymTy}
    (rs : List RegionVar) (m : SlotValMap ctx) (hnd : rs.Nodup) (hr : r ∈ rs)
    (hfd : fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ty_f) (hgf : ty_f.giveBackSlotTy? [r] = none)
    (hga : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r] = some adtSlotTy) :
    (rs.foldl (dagPre_splitAdtLoanOne σ id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals) m).getTyped? (.proj σ r) adtSlotTy =
      some (cast (ctx.carrier_eq_of_eraseSlotTy_eq (dagPre_adt_giveBackSlotTy?_eraseSlotTy hga)) a_orig) := by
  induction rs generalizing m with
  | nil => cases hr
  | cons r₀ rs ih =>
    rw [List.nodup_cons] at hnd; simp only [List.foldl_cons]; rcases List.mem_cons.mp hr with rfl | htl
    · rw [SlotValMap.getTyped?_congr (dagPre_splitProjLoanStep_pres_ne ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals (.proj σ r) rs _ fun r' hr' heq => hnd.1 (by cases heq; exact hr'))]
      dsimp [dagPre_splitAdtLoanOne]; simp only [hfd, hga, hgf]; rw [dite_eq_left_of_eq_true (eq_true (dagPre_adt_giveBackSlotTy?_eraseSlotTy hga)), SlotValMap.getTyped?_insert_self]
    · exact ih _ hnd.2 htl

/-- Transport `InterpAbsDag` across `splitProjAdt` on `.projLoans σ (.adt ...) rs` (`M55`). -/
theorem InterpAbsDag_splitProjAdt_projLoans {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {F_abs : AbsId → List AbsEntryFrac} {Ω : SymState} {env_exec : SymExecEnv ctx}
    {aid : AbsId} {idx : Nat} {A : RegionAbs} {pre suf repl : List AbsProjEntry} {opaqueAdts : List TypeDeclId}
    {σ : SymId} {id : TypeDeclId} {rsArgs : List RegionVar} {tsArgs : List SymTy} {csArgs : List Int} {trsArgs : List SymTraitRef}
    {rs : List RegionVar} {fieldTys : List SymTy} {a_orig : ctx.carrier (.adt id rsArgs tsArgs csArgs trsArgs)}
    {origTup : rightProdType (fieldTys.map ctx.carrier)}
    (P_of : RegionVar → IProp GF) (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hes : A.entries = pre ++ [.projLoans σ (.adt id rsArgs tsArgs csArgs trsArgs) rs] ++ suf) (hlen : pre.length = idx)
    (hsplit : splitProjAdtEntry? krate opaqueAdts 16 (.projLoans σ (.adt id rsArgs tsArgs csArgs trsArgs) rs) = some repl)
    (hfields : _root_.Aeneas.Sym.structFieldSymTys? krate opaqueAdts 16 id rsArgs tsArgs csArgs trsArgs = some fieldTys)
    (hval_orig : env_exec.vals σ (.adt id rsArgs tsArgs csArgs trsArgs) = some a_orig)
    (hunpack : ctx.adtCodec.unpackStruct? id rsArgs tsArgs csArgs trsArgs fieldTys a_orig = some origTup)
    (hR_nd : rs.Nodup) (hne_in : ∀ r ∈ rs, ∀ p ∈ (pre ++ suf).flatMap absInKeysOfEntry, p.1 ≠ .proj σ r)
    (hcoh' : ProjSlotTyCoherent (Ω.updateAbsEntries aid (pre ++ repl ++ suf)))
    (hmut' : MutLoanSlotTyCoherent env L U (Ω.updateAbsEntries aid (pre ++ repl ++ suf)))
    (hnone_res : ∀ r ∈ rs, ∀ ty_f adtSlotTy, fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ty_f →
      ty_f.giveBackSlotTy? [r] = none → ∀ (hgb : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r] = some adtSlotTy),
        P_of r -∗
        |={⊤}=>
          ⌜SlotCarrierBridgeRel env ctx bridge adtSlotTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq (dagPre_adt_giveBackSlotTy?_eraseSlotTy hgb)) a_orig)⌝ ∗
            slotRes (.proj σ r) adtSlotTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq (dagPre_adt_giveBackSlotTy?_eraseSlotTy hgb)) a_orig))
    (hpack_res : ∀ r ∈ rs, ∀ ty_f fSlotTy adtSlotTy, fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ty_f →
      ty_f.giveBackSlotTy? [r] = some fSlotTy → ∀ (hgb : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r] = some adtSlotTy) (a_field : ctx.carrier fSlotTy),
        SlotCarrierBridgeRel env ctx bridge fSlotTy a_field → slotRes (.proj σ r) fSlotTy a_field -∗ P_of r -∗
        |={⊤}=>
          ∃ (updVals : List (Σ τ : SymTy, ctx.carrier τ)) (tup' : rightProdType (fieldTys.map ctx.carrier)) (a_new : ctx.carrier (.adt id rsArgs tsArgs csArgs trsArgs)),
            ⌜splitProjAdtMergeFields? ctx r a_field (fieldTys.zip (unpackRightProd ctx fieldTys origTup)) = some updVals ∧
             rightProdOfTypedList? ctx fieldTys updVals = some tup' ∧ ctx.adtCodec.packStruct? id rsArgs tsArgs csArgs trsArgs fieldTys tup' = some a_new ∧
             SlotCarrierBridgeRel env ctx bridge adtSlotTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq (dagPre_adt_giveBackSlotTy?_eraseSlotTy hgb)) a_new)⌝ ∗
            slotRes (.proj σ r) adtSlotTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq (dagPre_adt_giveBackSlotTy?_eraseSlotTy hgb)) a_new)) :
    let adtTy : SymTy := .adt id rsArgs tsArgs csArgs trsArgs
    let f_loan : SlotValMap ctx → SlotValMap ctx := fun m_in => rs.foldl (dagPre_splitAdtLoanOne σ id rsArgs tsArgs csArgs trsArgs fieldTys a_orig (unpackRightProd ctx fieldTys origTup)) m_in
    let fs' := (F_abs aid).take idx ++ repl.map (fun _ => AbsEntryFrac.none) ++ (F_abs aid).drop (idx + 1)
    ([∗list] r ∈ rs, P_of r) -∗ InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec -∗
    ⌜splitProjAdtBackWrap krate opaqueAdts ctx aid (.projLoans σ adtTy rs) env_exec = pure (env_exec.preMapBack aid f_loan)⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges (fun bid => if bid == aid then fs' else F_abs bid) (Ω.updateAbsEntries aid (pre ++ repl ++ suf)) (env_exec.preMapBack aid f_loan) := by
  intro adtTy f_loan fs'
  have hAid := dagEnd_findAbs?_id hA; have hAmem := dagEnd_findAbs?_mem hA
  have hback_wrap : splitProjAdtBackWrap krate opaqueAdts ctx aid (.projLoans σ adtTy rs) env_exec = pure (env_exec.preMapBack aid f_loan) := by
    simp only [splitProjAdtBackWrap, adtTy, hfields, hval_orig, hunpack]; rfl
  have hcnt : rs.all (fun r => fieldTys.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true := by
    have hsp := hsplit; dsimp [splitProjAdtEntry?, adtTy] at hsp; rw [hfields] at hsp; dsimp at hsp; split at hsp; · { assumption }; · cases hsp
  have hrepl : repl = splitProjEntriesForTys true σ rs fieldTys := by
    have hsp := hsplit; dsimp [splitProjAdtEntry?, adtTy] at hsp; rw [hfields] at hsp; dsimp at hsp; simp only [hcnt, ↓reduceIte] at hsp; exact (Option.some.inj hsp).symm
  subst hrepl
  have hno_loan_repl : ∀ e' ∈ splitProjEntriesForTys true σ rs fieldTys, ∀ ℓ, e'.containsLoan ℓ = false := fun e' he' ℓ => by
    simp only [splitProjEntriesForTys, List.mem_filterMap] at he'; rcases he' with ⟨_, _, hs⟩; (split at hs <;> cases hs); rfl
  have hout_repl : (splitProjEntriesForTys true σ rs fieldTys).flatMap absOutKeysOfEntry = [] := List.flatMap_eq_nil_iff.mpr fun e' he' => by
    simp only [splitProjEntriesForTys, List.mem_filterMap] at he'; rcases he' with ⟨_, _, hs⟩; (split at hs <;> cases hs); rfl
  let A' : RegionAbs := { A with entries := pre ++ splitProjEntriesForTys true σ rs fieldTys ++ suf }
  iintro HP Hdag; isplitr; · { ipureintro; exact hback_wrap }
  icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF_len, Hdag⟩
  icases dagPre_extract_wf $$ Hdag with ⟨%⟨hwf_c, hwf_e, _, hcoh, hmut, _, _, hio, _, _⟩, Hdag⟩
  icases (InterpAbsDag_focus_abs_update_F hA huniq) $$ Hdag with ⟨HA, Hclose⟩
  have hlenA : A.entries.length = (F_abs aid).length := by have := hF_len A hAmem; rwa [hAid] at this
  have hlen_fs' : A'.entries.length = fs'.length := by
    have hle : idx + 1 ≤ (F_abs aid).length := by rw [← hlenA, hes, ← hlen]; simp only [List.length_append, List.length_singleton]; omega
    simp only [A', fs', List.length_append, List.length_take, List.length_map, List.length_drop, Nat.min_eq_left (Nat.le_of_lt (Nat.lt_of_succ_le hle))]
    have : A.entries.length = pre.length + 1 + suf.length := by rw [hes]; simp only [List.length_append, List.length_singleton]
    rw [hlenA, hlen] at this; omega
  have hback_aid : (env_exec.preMapBack aid f_loan).backs A'.id = fun m => env_exec.backs A.id (f_loan m) := by dsimp [SymExecEnv.preMapBack, SymExecEnv.insertBack, A']; rw [hAid]; simp
  have hf_pres : ∀ k, (∀ r ∈ rs, k ≠ .proj σ r) → ∀ m, f_loan m k = m k := fun k hk m => dagPre_splitProjLoanStep_pres_ne ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys a_orig _ k rs m hk
  have hstep : ([∗list] r ∈ rs, P_of r) -∗ OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs aid) -∗
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx (env_exec.preMapBack aid f_loan) edges A' fs' := by
    refine dagPre_preMap_fupd (A := A) (A' := A') (slotRes := slotRes) (slotRes' := slotRes) (ectx := ectx) (ectx' := ectx) (edges := edges) (edges' := edges)
      (env_exec := env_exec) (fs := F_abs aid) (fs' := fs') (env_new := env_exec.preMapBack aid f_loan)
      f_loan ([∗list] r ∈ rs, P_of r) rfl hlen_fs' hback_aid (fun m_in => ?_) (fun m_out hdom => ?_) (fun m_out => ?_) (fun _ => .rfl) (fun _ => .rfl) (fun _ => .rfl)
    · iintro HP_rs Hin Hwin Hpar HexIn
      ihave Hin_bag := (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (U := U) m_in A'.entries).1 $$ Hin
      irevert Hin_bag; dsimp [A']; simp only [List.flatMap_append]; iintro Hin_bag
      icases (WireSlotBag_append ..).1 $$ Hin_bag with ⟨Hpre_rep, Hsuf_bag⟩; icases (WireSlotBag_append ..).1 $$ Hpre_rep with ⟨Hpre_bag, Hrep_bag⟩
      ihave Hrep_p := dagEnd_wireSlotBag_perm env ctx bridge L γt slotRes (U := U) (by simpa only [↓reduceIte] using dagPre_splitProj_wireKeys_perm true σ rs fieldTys hcnt) m_in $$ Hrep_bag
      have hcnt_all : ∀ r ∈ rs, fieldTys.countP (fun ty => ty.hasBorrows && ty.containsRegion r) = 1 := fun r hr => beq_iff_eq.mp (List.all_eq_true.mp hcnt r hr)
      have hmid_step : ∀ (rs_suf : List RegionVar), (∀ r ∈ rs_suf, r ∈ rs) → ([∗list] r ∈ rs_suf, P_of r) -∗
          WireSlotBag env ctx bridge L γt slotRes U (rs_suf.filterMap fun r => match fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) with
            | some ty_f => (ty_f.giveBackSlotTy? [r]).map fun fSlotTy => (.proj σ r, fSlotTy) | none => none) m_in -∗
          |={⊤}=> InterpAbsInEntry env ctx bridge L γt slotRes U (f_loan m_in) (.projLoans σ adtTy rs_suf) := by
        intro rs_suf hsub; induction rs_suf with
        | nil => iintro _ _; imodintro; iapply (dagPre_interpIn_projLoans_nil (f_loan m_in) σ adtTy).2; itrivial
        | cons r rs_tl ih =>
          iintro HP_all Hbag_all; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ HP_all with ⟨HPr, HPrs⟩
          have hr_mem := hsub r (.head _); obtain ⟨ty_f, hfd⟩ := dagPre_find?_of_countP_pos (fun ty => ty.hasBorrows && ty.containsRegion r) fieldTys (by rw [hcnt_all r hr_mem]; omega)
          irevert Hbag_all; simp only [List.filterMap_cons, hfd]; cases hgf : ty_f.giveBackSlotTy? [r] with
          | none =>
            simp only [Option.map_none]; iintro Hbag_all
            cases hga : adtTy.giveBackSlotTy? [r] with
            | none =>
              imod (ih (fun r' hr' => hsub r' (.tail _ hr'))) $$ HPrs Hbag_all with Htl
              imodintro; iapply (dagPre_interpIn_projLoans_cons (f_loan m_in) σ adtTy r rs_tl).2; rw [hga]; isplitl [HPr]; · { itrivial }; · iexact Htl
            | some adtSlotTy =>
              imod (hnone_res r hr_mem ty_f adtSlotTy hfd hgf hga) $$ HPr with ⟨%hrel_adt, Hslot_adt⟩
              have hgt := dagPre_splitProjLoanStep_hit_none ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys a_orig (unpackRightProd ctx fieldTys origTup) rs m_in hR_nd hr_mem hfd hgf hga
              imod (ih (fun r' hr' => hsub r' (.tail _ hr'))) $$ HPrs Hbag_all with Htl
              imodintro; iapply (dagPre_interpIn_projLoans_cons (f_loan m_in) σ adtTy r rs_tl).2; rw [hga]; isplitl [Hslot_adt]; · { unfold SlotResEntry; iexists _; isplitr; · { ipureintro; exact ⟨hgt, hrel_adt⟩ }; unfold LoanMutSlotPayload; iexact Hslot_adt }; · iexact Htl
          | some fSlotTy =>
            simp only [Option.map_some]; iintro Hbag_all
            icases (WireSlotBag_cons env ctx bridge L γt slotRes (.proj σ r, fSlotTy) _ m_in).1 $$ Hbag_all with ⟨Hr_ent, Hbag_tl⟩
            irevert Hr_ent; unfold SlotResEntry; unfold LoanMutSlotPayload; iintro ⟨%a_field, %⟨hget, hrel_f⟩, Hpay_f⟩
            cases hga : adtTy.giveBackSlotTy? [r] with
            | none => imod (ih (fun r' hr' => hsub r' (.tail _ hr'))) $$ HPrs Hbag_tl with Htl; imodintro; iapply (dagPre_interpIn_projLoans_cons (f_loan m_in) σ adtTy r rs_tl).2; rw [hga]; isplitl [Hpay_f HPr]; · { itrivial }; · iexact Htl
            | some adtSlotTy =>
              imod (hpack_res r hr_mem ty_f fSlotTy adtSlotTy hfd hgf hga a_field hrel_f) $$ Hpay_f HPr with ⟨%updVals, %tup', %a_new, %⟨hmg, hrp, hpk, hrel_adt⟩, Hslot_adt⟩
              have hgt := dagPre_splitProjLoanStep_hit ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys a_orig (unpackRightProd ctx fieldTys origTup) rs m_in hR_nd hr_mem hfd hgf hga hget hmg hrp hpk
              imod (ih (fun r' hr' => hsub r' (.tail _ hr'))) $$ HPrs Hbag_tl with Htl
              imodintro; iapply (dagPre_interpIn_projLoans_cons (f_loan m_in) σ adtTy r rs_tl).2; rw [hga]; isplitl [Hslot_adt]; · { unfold SlotResEntry; iexists _; isplitr; · { ipureintro; exact ⟨hgt, hrel_adt⟩ }; unfold LoanMutSlotPayload; iexact Hslot_adt }; · iexact Htl
      imod (hmid_step rs (fun _ h => h)) $$ HP_rs Hrep_p with Hmid_out; imodintro
      isplitl [Hpre_bag Hmid_out Hsuf_bag]
      · iapply (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (U := U) (f_loan m_in) _).2
        rw [hes]; simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        iapply (WireSlotBag_append ..).2; isplitr [Hsuf_bag]
        · iapply (WireSlotBag_append ..).2; isplitl [Hpre_bag]
          · iapply (WireSlotBag_congr_map (U := U) fun p hp => (hf_pres p.1 (fun r hr => hne_in r hr p (by rw [List.flatMap_append]; exact List.mem_append_left _ hp)) m_in).symm).1; iexact Hpre_bag
          · have h1 := InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (U := U) (f_loan m_in) [.projLoans σ adtTy rs]
            unfold InterpAbsInEntries at h1; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1
            iapply h1.1; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF) (Φ := fun _ e => InterpAbsInEntry env ctx bridge L γt slotRes U (f_loan m_in) e)).2
            iexact Hmid_out
        · iapply (WireSlotBag_congr_map (U := U) fun p hp => (hf_pres p.1 (fun r hr => hne_in r hr p (by rw [List.flatMap_append]; exact List.mem_append_right _ hp)) m_in).symm).1; iexact Hsuf_bag
      isplitl [Hwin]
      · iapply (WireSlotBag_congr_map fun p hp => (hf_pres p.1 (fun r _ hc => by simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at hp; rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hc) m_in).symm).1; iexact Hwin
      isplitl [Hpar]
      · iapply (dagEnd_bigSepL_mono fun pid _ => hwf_c.2.1 pid A.id m_in (f_loan m_in) fun k v hk => by rwa [hf_pres (.edge pid A.id k) (fun _ _ h => by cases h)]); iexact Hpar
      · iapply (dagEnd_bigSepL_mono (Φ := fun q : AbsId × (SlotValMap ctx → IProp GF) => q.2 m_in) (Ψ := fun q : AbsId × (SlotValMap ctx → IProp GF) => q.2 (f_loan m_in)) fun q hq => by simp only [edgesExtraIn, List.mem_map, List.mem_filter] at hq; rcases hq with ⟨e, ⟨he, _⟩, rfl⟩; exact (hwf_e e he).1 m_in (f_loan m_in) fun k v hk => by rwa [hf_pres (.edge e.prodId e.consId k) (fun _ _ h => by cases h)]); iexact HexIn
    · have hout_eq : absOutKeys A' = absOutKeys A := by dsimp [absOutKeys, A']; rw [hes]; simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, absOutKeysOfEntry, hout_repl, List.append_nil]
      exact OutputKeyDom_mono (A := A) (A' := A') rfl (fun k hk => by simp only [List.map_append, List.mem_append] at hk ⊢; rcases hk with (ha | hw) | hr; · { exact Or.inl (Or.inl (hout_eq ▸ ha)) }; · { exact Or.inl (Or.inr hw) }; · exact Or.inr hr) hdom
    · refine (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A.entries (F_abs aid) hlenA).1.trans ?_
      refine .trans ?_ (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A'.entries fs' hlen_fs').2
      have hout_eq : A'.entries.flatMap absOutKeysOfEntry = A.entries.flatMap absOutKeysOfEntry := by dsimp [A']; rw [hes]; simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, absOutKeysOfEntry, hout_repl, List.append_nil]
      rw [hout_eq]
  ihave HA' := hstep $$ HP HA; obtain ⟨hupd_eq, hloans_sub, hio'⟩ := dagPre_splitProj_focus_meta hA huniq hes hno_loan_repl hio; rw [hupd_eq]
  ihave Hfin := Hclose $$ %A' %fs' %(env_exec.preMapBack aid f_loan)
    %⟨hAid, rfl, hupd_eq ▸ hcoh', hupd_eq ▸ hmut', hloans_sub, hio', (fun _ h => h), fun bid hne => by simp [SymExecEnv.preMapBack, SymExecEnv.insertBack]; exact fun h => absurd h hne⟩
    HA'
  iexact Hfin

private def dagPre_splitAdtBorrowOne {ctx : PolyTyCtx Eff krate fd} (σ : SymId) (id : TypeDeclId) (rsArgs : List RegionVar) (tsArgs : List SymTy)
    (csArgs : List Int) (trsArgs : List SymTraitRef) (fieldTys : List SymTy) (m_out accM : SlotValMap ctx) (r : RegionVar) : SlotValMap ctx :=
  let adtTy : SymTy := .adt id rsArgs tsArgs csArgs trsArgs
  match fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r), adtTy.giveBackSlotTy? [r] with
  | some ty_f, some adtSlotTy => match ty_f.giveBackSlotTy? [r] with
    | none => accM | some fSlotTy => match m_out.getTyped? (.proj σ r) adtSlotTy with
      | none => accM | some a_adt => if he : adtSlotTy.eraseSlotTy = adtTy.eraseSlotTy then
          match ctx.adtCodec.unpackStruct? id rsArgs tsArgs csArgs trsArgs fieldTys (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_adt) with
          | none => accM | some tup => match splitProjAdtExtractField? ctx r fSlotTy (fieldTys.zip (unpackRightProd ctx fieldTys tup)) with
            | none => accM | some a_field => accM.insert (.proj σ r) fSlotTy a_field
        else accM
  | _, _ => accM

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_splitAdtBorrowOne_pres_ne (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (id : TypeDeclId) (rsArgs : List RegionVar)
    (tsArgs : List SymTy) (csArgs : List Int) (trsArgs : List SymTraitRef) (fieldTys : List SymTy) (m_out accM : SlotValMap ctx)
    (r : RegionVar) (k : BackSlotKey) (hk : k ≠ .proj σ r) :
    dagPre_splitAdtBorrowOne σ id rsArgs tsArgs csArgs trsArgs fieldTys m_out accM r k = accM k := by
  dsimp [dagPre_splitAdtBorrowOne]
  cases fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) with | none => rfl | some ty_f =>
    cases (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r] with | none => rfl | some adtSlotTy =>
      dsimp; cases ty_f.giveBackSlotTy? [r] with | none => rfl | some fSlotTy =>
        dsimp; cases m_out.getTyped? (.proj σ r) adtSlotTy with | none => rfl | some a_adt =>
          dsimp; split
          · cases ctx.adtCodec.unpackStruct? id rsArgs tsArgs csArgs trsArgs fieldTys (cast (ctx.carrier_eq_of_eraseSlotTy_eq ‹_›) a_adt) with | none => rfl | some tup =>
              dsimp; cases splitProjAdtExtractField? ctx r fSlotTy (fieldTys.zip (unpackRightProd ctx fieldTys tup)) with
              | none => rfl | some a_field => simp [SlotValMap.insert, beq_false_of_ne hk]
          · rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_splitProjBorrowStep_pres_ne (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (id : TypeDeclId) (rsArgs : List RegionVar)
    (tsArgs : List SymTy) (csArgs : List Int) (trsArgs : List SymTraitRef) (fieldTys : List SymTy) (m_out : SlotValMap ctx) (k : BackSlotKey) :
    ∀ (rs : List RegionVar) (m : SlotValMap ctx), (∀ r ∈ rs, k ≠ .proj σ r) →
      (rs.foldl (dagPre_splitAdtBorrowOne σ id rsArgs tsArgs csArgs trsArgs fieldTys m_out) m) k = m k
  | [], _, _ => rfl | r :: rs, m, hk => by
    simp only [List.foldl_cons]; rw [dagPre_splitProjBorrowStep_pres_ne ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys m_out k rs _ fun r' hr' => hk r' (.tail _ hr'),
      dagPre_splitAdtBorrowOne_pres_ne ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys m_out m r k (hk r (.head _))]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_eraseProjStep_pres_ne (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (k : BackSlotKey) :
    ∀ (rs : List RegionVar) (m : SlotValMap ctx), (∀ r ∈ rs, k ≠ .proj σ r) → (rs.foldl (fun acc r => acc.erase (.proj σ r)) m) k = m k
  | [], _, _ => rfl | r :: rs, m, hk => by
    simp only [List.foldl_cons]; rw [dagPre_eraseProjStep_pres_ne ctx σ k rs _ fun r' hr' => hk r' (.tail _ hr')]
    simp [SlotValMap.erase, beq_false_of_ne (hk r (.head _))]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_splitProjBorrowStep_hit (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (id : TypeDeclId) (rsArgs : List RegionVar)
    (tsArgs : List SymTy) (csArgs : List Int) (trsArgs : List SymTraitRef) (fieldTys : List SymTy) {r : RegionVar} {ty_f fSlotTy adtSlotTy : SymTy}
    {a_adt : ctx.carrier adtSlotTy} {tup : rightProdType (fieldTys.map ctx.carrier)} {a_field : ctx.carrier fSlotTy}
    (rs : List RegionVar) (m_out m_init : SlotValMap ctx) (hnd : rs.Nodup) (hr : r ∈ rs)
    (hfd : fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ty_f) (hgf : ty_f.giveBackSlotTy? [r] = some fSlotTy)
    (hga : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r] = some adtSlotTy) (hget : m_out.getTyped? (.proj σ r) adtSlotTy = some a_adt)
    (hunp : ctx.adtCodec.unpackStruct? id rsArgs tsArgs csArgs trsArgs fieldTys (cast (ctx.carrier_eq_of_eraseSlotTy_eq (dagPre_adt_giveBackSlotTy?_eraseSlotTy hga).symm) a_adt) = some tup)
    (hext : splitProjAdtExtractField? ctx r fSlotTy (fieldTys.zip (unpackRightProd ctx fieldTys tup)) = some a_field) :
    (rs.foldl (dagPre_splitAdtBorrowOne σ id rsArgs tsArgs csArgs trsArgs fieldTys m_out) m_init).getTyped? (.proj σ r) fSlotTy = some a_field := by
  induction rs generalizing m_init with
  | nil => cases hr
  | cons r₀ rs ih =>
    rw [List.nodup_cons] at hnd; simp only [List.foldl_cons]; rcases List.mem_cons.mp hr with rfl | htl
    · rw [SlotValMap.getTyped?_congr (dagPre_splitProjBorrowStep_pres_ne ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys m_out (.proj σ r) rs _ fun r' hr' heq => hnd.1 (by cases heq; exact hr'))]
      dsimp [dagPre_splitAdtBorrowOne]; simp only [hfd, hga, hgf, hget]; rw [dite_eq_left_of_eq_true (eq_true (dagPre_adt_giveBackSlotTy?_eraseSlotTy hga).symm)]; simp only [hunp, hext, SlotValMap.getTyped?_insert_self]
    · exact ih _ hnd.2 htl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagPre_splitProjBorrowStep_dom (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (id : TypeDeclId) (rsArgs : List RegionVar)
    (tsArgs : List SymTy) (csArgs : List Int) (trsArgs : List SymTraitRef) (fieldTys : List SymTy) (m_out : SlotValMap ctx) (k : BackSlotKey) :
    ∀ (rs : List RegionVar) (m : SlotValMap ctx), (∀ r, k = .proj σ r → m k = none) →
      ((rs.foldl (dagPre_splitAdtBorrowOne σ id rsArgs tsArgs csArgs trsArgs fieldTys m_out) m) k).isSome = true →
      ((∀ r, k ≠ .proj σ r) ∧ (m k).isSome = true) ∨ (∃ r ∈ rs, ∃ ty_f fSlotTy, k = .proj σ r ∧ fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ty_f ∧ ty_f.giveBackSlotTy? [r] = some fSlotTy)
  | [], m, hk, hs => by
    by_cases hne : ∀ r, k ≠ .proj σ r
    · exact Or.inl ⟨hne, hs⟩
    · rcases Classical.byContradiction (p := ∃ r, k = .proj σ r) fun h => hne fun r hr => h ⟨r, hr⟩ with ⟨r, hr⟩; dsimp at hs; rw [hk r hr] at hs; cases hs
  | r₀ :: rs, m, hk, hs => by
    simp only [List.foldl_cons] at hs; by_cases hne : k = .proj σ r₀
    · subst hne; by_cases hex : ∃ ty_f fSlotTy, fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r₀) = some ty_f ∧ ty_f.giveBackSlotTy? [r₀] = some fSlotTy
      · obtain ⟨ty_f, fSlotTy, h1, h2⟩ := hex; exact Or.inr ⟨r₀, .head _, ty_f, fSlotTy, rfl, h1, h2⟩
      · have hnone : dagPre_splitAdtBorrowOne σ id rsArgs tsArgs csArgs trsArgs fieldTys m_out m r₀ (.proj σ r₀) = none := by
          dsimp [dagPre_splitAdtBorrowOne]; cases h1 : fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r₀) with
          | none => exact hk r₀ rfl
          | some ty_f =>
            cases hga : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r₀] with
            | none => exact hk r₀ rfl
            | some _ => cases h2 : ty_f.giveBackSlotTy? [r₀] with
              | none => dsimp only; rw [h2]; exact hk r₀ rfl
              | some fSlotTy => exact absurd ⟨ty_f, fSlotTy, h1, h2⟩ hex
        rcases dagPre_splitProjBorrowStep_dom ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys m_out (.proj σ r₀) rs _ (fun r' heq => by cases heq; exact hnone) hs with ⟨hne', _⟩ | ⟨r, hr, ty_f, fSlotTy, heq, h1, h2⟩
        · exact absurd rfl (hne' r₀)
        · exact Or.inr ⟨r, .tail _ hr, ty_f, fSlotTy, heq, h1, h2⟩
    · rcases dagPre_splitProjBorrowStep_dom ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys m_out k rs _ (fun r heq => by rw [dagPre_splitAdtBorrowOne_pres_ne ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys m_out m r₀ k hne]; exact hk r heq) hs with ⟨hne', hms⟩ | ⟨r, hr, ty_f, fSlotTy, heq, h1, h2⟩
      · rw [dagPre_splitAdtBorrowOne_pres_ne ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys m_out m r₀ k hne] at hms; exact Or.inl ⟨hne', hms⟩
      · exact Or.inr ⟨r, .tail _ hr, ty_f, fSlotTy, heq, h1, h2⟩

/-- Transport `InterpAbsDag` across `splitProjAdt` on `.projBorrows σ (.adt ...) rs` (`M55`). -/
theorem InterpAbsDag_splitProjAdt_projBorrows {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {F_abs : AbsId → List AbsEntryFrac} {Ω : SymState} {env_exec : SymExecEnv ctx}
    {aid : AbsId} {idx : Nat} {A : RegionAbs} {pre suf repl : List AbsProjEntry} {opaqueAdts : List TypeDeclId}
    {σ : SymId} {id : TypeDeclId} {rsArgs : List RegionVar} {tsArgs : List SymTy} {csArgs : List Int} {trsArgs : List SymTraitRef}
    {rs : List RegionVar} {fieldTys : List SymTy} (P_of : RegionVar → IProp GF) (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hes : A.entries = pre ++ [.projBorrows σ (.adt id rsArgs tsArgs csArgs trsArgs) rs] ++ suf) (hlen : pre.length = idx)
    (hsplit : splitProjAdtEntry? krate opaqueAdts 16 (.projBorrows σ (.adt id rsArgs tsArgs csArgs trsArgs) rs) = some repl)
    (hfields : _root_.Aeneas.Sym.structFieldSymTys? krate opaqueAdts 16 id rsArgs tsArgs csArgs trsArgs = some fieldTys)
    (hR_nd : rs.Nodup) (hne_out : ∀ r ∈ rs, ∀ p ∈ (pre ++ suf).flatMap absOutKeysOfEntry, p.1 ≠ .proj σ r)
    (hgb_borrows : ∀ r ∈ rs, ∀ ty_f, fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ty_f →
      (ty_f.giveBackSlotTy? [r]).isSome = true → ((SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r]).isSome = true)
    (hcoh' : ProjSlotTyCoherent (Ω.updateAbsEntries aid (pre ++ repl ++ suf))) (hmut' : MutLoanSlotTyCoherent env L U (Ω.updateAbsEntries aid (pre ++ repl ++ suf)))
    (hunpack_res : ∀ r ∈ rs, ∀ ty_f fSlotTy adtSlotTy, fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ty_f →
      ty_f.giveBackSlotTy? [r] = some fSlotTy → ∀ (hgb : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r] = some adtSlotTy) (a_adt : ctx.carrier adtSlotTy),
        SlotCarrierBridgeRel env ctx bridge adtSlotTy a_adt → slotRes (.proj σ r) adtSlotTy a_adt -∗ P_of r -∗
        |={⊤}=> ∃ (tup : rightProdType (fieldTys.map ctx.carrier)) (a_field : ctx.carrier fSlotTy),
          ⌜ctx.adtCodec.unpackStruct? id rsArgs tsArgs csArgs trsArgs fieldTys (cast (ctx.carrier_eq_of_eraseSlotTy_eq (dagPre_adt_giveBackSlotTy?_eraseSlotTy hgb).symm) a_adt) = some tup ∧
           splitProjAdtExtractField? ctx r fSlotTy (fieldTys.zip (unpackRightProd ctx fieldTys tup)) = some a_field ∧
           SlotCarrierBridgeRel env ctx bridge fSlotTy a_field⌝ ∗ slotRes (.proj σ r) fSlotTy a_field) :
    let adtTy : SymTy := .adt id rsArgs tsArgs csArgs trsArgs
    let g_bor : SlotValMap ctx → SlotValMap ctx := fun m_out =>
      let m_clean := rs.foldl (fun accM r => accM.erase (.proj σ r)) m_out
      rs.foldl (dagPre_splitAdtBorrowOne σ id rsArgs tsArgs csArgs trsArgs fieldTys m_out) m_clean
    let fs' := (F_abs aid).take idx ++ repl.map (fun _ => AbsEntryFrac.none) ++ (F_abs aid).drop (idx + 1)
    ([∗list] r ∈ rs, P_of r) -∗ InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec -∗
    ⌜splitProjAdtBackWrap krate opaqueAdts ctx aid (.projBorrows σ adtTy rs) env_exec = pure (env_exec.postMapBack aid g_bor)⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges (fun bid => if bid == aid then fs' else F_abs bid) (Ω.updateAbsEntries aid (pre ++ repl ++ suf)) (env_exec.postMapBack aid g_bor) := by
  intro adtTy g_bor fs'
  have hAid := dagEnd_findAbs?_id hA; have hAmem := dagEnd_findAbs?_mem hA
  have hback_wrap : splitProjAdtBackWrap krate opaqueAdts ctx aid (.projBorrows σ adtTy rs) env_exec = pure (env_exec.postMapBack aid g_bor) := by
    simp only [splitProjAdtBackWrap, adtTy, hfields]; rfl
  have hcnt : rs.all (fun r => fieldTys.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true := by
    have hsp := hsplit; dsimp [splitProjAdtEntry?, adtTy] at hsp; rw [hfields] at hsp; dsimp at hsp; split at hsp; · { assumption }; · cases hsp
  have hrepl : repl = splitProjEntriesForTys false σ rs fieldTys := by
    have hsp := hsplit; dsimp [splitProjAdtEntry?, adtTy] at hsp; rw [hfields] at hsp; dsimp at hsp; simp only [hcnt, ↓reduceIte] at hsp; exact (Option.some.inj hsp).symm
  subst hrepl
  have hno_loan_repl : ∀ e' ∈ splitProjEntriesForTys false σ rs fieldTys, ∀ ℓ, e'.containsLoan ℓ = false := fun e' he' ℓ => by
    simp only [splitProjEntriesForTys, List.mem_filterMap] at he'; rcases he' with ⟨_, _, hs⟩; (split at hs <;> cases hs); rfl
  have hin_repl : (splitProjEntriesForTys false σ rs fieldTys).flatMap absInKeysOfEntry = [] := List.flatMap_eq_nil_iff.mpr fun e' he' => by
    simp only [splitProjEntriesForTys, List.mem_filterMap] at he'; rcases he' with ⟨_, _, hs⟩; (split at hs <;> cases hs); rfl
  let A' : RegionAbs := { A with entries := pre ++ splitProjEntriesForTys false σ rs fieldTys ++ suf }
  iintro HP Hdag; isplitr; · { ipureintro; exact hback_wrap }
  icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF_len, Hdag⟩
  icases dagPre_extract_wf $$ Hdag with ⟨%⟨hwf_c, hwf_e, _, hcoh, hmut, _, _, hio, _, _⟩, Hdag⟩
  icases (InterpAbsDag_focus_abs_update_F hA huniq) $$ Hdag with ⟨HA, Hclose⟩
  have hlenA : A.entries.length = (F_abs aid).length := by have := hF_len A hAmem; rwa [hAid] at this
  have hlen_fs' : A'.entries.length = fs'.length := by
    have hle : idx + 1 ≤ (F_abs aid).length := by rw [← hlenA, hes, ← hlen]; simp only [List.length_append, List.length_singleton]; omega
    simp only [A', fs', List.length_append, List.length_take, List.length_map, List.length_drop, Nat.min_eq_left (Nat.le_of_lt (Nat.lt_of_succ_le hle))]
    have : A.entries.length = pre.length + 1 + suf.length := by rw [hes]; simp only [List.length_append, List.length_singleton]
    rw [hlenA, hlen] at this; omega
  have hback_aid : (env_exec.postMapBack aid g_bor).backs A'.id = fun m => (do let m_out ← env_exec.backs A.id m; pure (g_bor m_out)) := by dsimp [SymExecEnv.postMapBack, SymExecEnv.insertBack, A']; rw [hAid]; simp
  have hg_pres : ∀ k, (∀ r ∈ rs, k ≠ .proj σ r) → ∀ m, g_bor m k = m k := fun k hk m => by
    dsimp [g_bor]; rw [dagPre_splitProjBorrowStep_pres_ne ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys m k rs _ hk, dagPre_eraseProjStep_pres_ne ctx σ k rs m hk]
  have herase_none : ∀ (rs_e : List RegionVar) (m : SlotValMap ctx) r, r ∈ rs_e →
      (rs_e.foldl (fun (acc : SlotValMap ctx) r₀ => acc.erase (.proj σ r₀)) m) (.proj σ r) = none := fun rs_e => by
    induction rs_e with
    | nil => intro _ _ hr; cases hr
    | cons r₀ rs_tl ih =>
      intro m r hr; simp only [List.foldl_cons]; rcases List.mem_cons.mp hr with rfl | htl
      · by_cases hmem : r ∈ rs_tl
        · exact ih _ r hmem
        · rw [dagPre_eraseProjStep_pres_ne ctx σ (.proj σ r) rs_tl _ fun r' hr' heq => hmem (by cases heq; exact hr')]; simp [SlotValMap.erase]
      · exact ih _ r htl
  have hstep : ([∗list] r ∈ rs, P_of r) -∗ OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs aid) -∗
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx (env_exec.postMapBack aid g_bor) edges A' fs' := by
    refine dagPre_postMap (A := A) (A' := A') (slotRes := slotRes) (slotRes' := slotRes) (ectx := ectx) (ectx' := ectx) (edges := edges) (edges' := edges)
      (env_exec := env_exec) (env_new := env_exec.postMapBack aid g_bor) (fs := F_abs aid) (fs' := fs')
      g_bor ([∗list] r ∈ rs, P_of r) rfl hlen_fs' hback_aid (fun m_in => ?_) (fun _ => .rfl) (fun _ => .rfl) (fun _ => .rfl) (fun m_out hdom => ?_) (fun m_out => ?_)
    · have hin_eq : A.entries.flatMap absInKeysOfEntry = A'.entries.flatMap absInKeysOfEntry := by dsimp [A']; rw [hes]; simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, absInKeysOfEntry, hin_repl, List.append_nil]
      refine (InterpAbsInEntries_equiv_wireSlotBag ..).1.trans ?_; rw [← hin_eq]; exact (InterpAbsInEntries_equiv_wireSlotBag ..).2
    · refine ⟨fun p c k hs => by rw [hg_pres (.edge p c k) (fun _ _ h => by cases h)] at hs; exact hdom.1 p c k hs, fun k hk hs => ?_⟩
      by_cases hnot : ∀ r ∈ rs, k ≠ .proj σ r
      · rw [hg_pres k hnot] at hs; have hmem := hdom.2 k hk hs; simp only [List.map_append, List.mem_append, List.mem_map] at hmem ⊢
        rcases hmem with (⟨p, hp, hpe⟩ | hw) | hr
        · left; left; have hmem_a : p ∈ pre.flatMap absOutKeysOfEntry ++ absOutKeysOfEntry (.projBorrows σ adtTy rs) ++ suf.flatMap absOutKeysOfEntry := by simpa [absOutKeys, hes, List.flatMap_append] using hp
          rcases List.mem_append.mp hmem_a with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact ⟨p, by dsimp [A', absOutKeys]; simp only [List.flatMap_append]; exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h1))), hpe⟩
            · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at h2; rcases h2 with ⟨r, hr, _, _, hpeq⟩; rw [← hpeq] at hpe; exact absurd hpe.symm (hnot r hr)
          · exact ⟨p, by dsimp [A', absOutKeys]; simp only [List.flatMap_append]; exact List.mem_append.mpr (Or.inr h3), hpe⟩
        · left; right; exact hw
        · right; exact hr
      · obtain ⟨r₀, hr₀, rfl⟩ := Classical.byContradiction (p := ∃ r ∈ rs, k = .proj σ r) fun h => hnot fun r hr heq => h ⟨r, hr, heq⟩
        rcases dagPre_splitProjBorrowStep_dom ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys m_out (.proj σ r₀) rs _ (fun r' heq => by cases heq; exact herase_none rs m_out r₀ hr₀) hs with ⟨hne', _⟩ | ⟨r, hr, ty_f, fSlotTy, heq, h1, h2⟩
        · exact absurd rfl (hne' r₀)
        · have hmem_perm : (.proj σ r, fSlotTy) ∈ (splitProjEntriesForTys false σ rs fieldTys).flatMap absOutKeysOfEntry :=
            (dagPre_splitProj_wireKeys_perm false σ rs fieldTys hcnt).symm.subset (List.mem_filterMap.mpr ⟨r, hr, by simp [h1, h2]⟩)
          simp only [List.mem_map, List.mem_append]; left
          exact ⟨(.proj σ r, fSlotTy), Or.inl (by dsimp [A', absOutKeys]; simp only [List.flatMap_append]; exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hmem_perm)))), heq.symm⟩
    · iintro HP_rs Hout Hwout Hcons HexOut
      ihave Hout_bag := (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes (U := U) m_out _ _ hlenA).1 $$ Hout
      irevert Hout_bag; rw [hes]; simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]; iintro Hout_bag
      icases (WireSlotBag_append ..).1 $$ Hout_bag with ⟨Hpre_rep, Hsuf_bag⟩; icases (WireSlotBag_append ..).1 $$ Hpre_rep with ⟨Hpre_bag, Hrep_bag⟩
      have hcnt_all : ∀ r ∈ rs, fieldTys.countP (fun ty => ty.hasBorrows && ty.containsRegion r) = 1 := fun r hr => beq_iff_eq.mp (List.all_eq_true.mp hcnt r hr)
      have heq_cons : ∀ r rs_tl, absOutKeysOfEntry (.projBorrows σ adtTy (r :: rs_tl)) =
          ((adtTy.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)).toList ++ absOutKeysOfEntry (.projBorrows σ adtTy rs_tl) := fun r rs_tl => by
        dsimp only [absOutKeysOfEntry]; rw [List.filterMap_cons]; cases adtTy.giveBackSlotTy? [r] <;> rfl
      have hmid_step : ∀ (rs_suf : List RegionVar), (∀ r ∈ rs_suf, r ∈ rs) → ([∗list] r ∈ rs_suf, P_of r) -∗
          WireSlotBag env ctx bridge L γt slotRes U (absOutKeysOfEntry (.projBorrows σ adtTy rs_suf)) m_out -∗
          |={⊤}=> WireSlotBag env ctx bridge L γt slotRes U (rs_suf.filterMap fun r => match fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) with
            | some ty_f => (ty_f.giveBackSlotTy? [r]).map fun fSlotTy => (.proj σ r, fSlotTy) | none => none) (g_bor m_out) := by
        intro rs_suf hsub; induction rs_suf with
        | nil => iintro _ _; imodintro; rw [List.filterMap_nil, WireSlotBag_nil]; itrivial
        | cons r rs_tl ih =>
          iintro HP_all Hbag_all; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ HP_all with ⟨HPr, HPrs⟩
          have hr_mem := hsub r (.head _); obtain ⟨ty_f, hfd⟩ := dagPre_find?_of_countP_pos (fun ty => ty.hasBorrows && ty.containsRegion r) fieldTys (by rw [hcnt_all r hr_mem]; omega)
          simp only [List.filterMap_cons, hfd]; irevert Hbag_all; rw [heq_cons r rs_tl]; iintro Hbag_all
          cases hgf : ty_f.giveBackSlotTy? [r] with
          | none =>
            simp only [Option.map_none, Option.toList]; cases hga : adtTy.giveBackSlotTy? [r] with
            | none => irevert Hbag_all; simp only [Option.map_none, List.nil_append]; iintro Hbag_all; imod (ih (fun r' hr' => hsub r' (.tail _ hr'))) $$ HPrs Hbag_all with Htl; imodintro; iexact Htl
            | some adtSlotTy =>
              irevert Hbag_all; simp only [Option.map_some, List.singleton_append]; iintro Hbag_all
              icases (WireSlotBag_cons env ctx bridge L γt slotRes (.proj σ r, adtSlotTy) _ m_out).1 $$ Hbag_all with ⟨_, Hbag_tl⟩
              imod (ih (fun r' hr' => hsub r' (.tail _ hr'))) $$ HPrs Hbag_tl with Htl; imodintro; iexact Htl
          | some fSlotTy =>
            simp only [Option.map_some, Option.toList]
            obtain ⟨adtSlotTy, hga⟩ := Option.isSome_iff_exists.mp (hgb_borrows r hr_mem ty_f hfd (by simp [hgf]))
            irevert Hbag_all; simp only [show adtTy.giveBackSlotTy? [r] = some adtSlotTy from hga, Option.map_some, List.singleton_append]; iintro Hbag_all
            icases (WireSlotBag_cons env ctx bridge L γt slotRes (.proj σ r, adtSlotTy) _ m_out).1 $$ Hbag_all with ⟨Hr_ent, Hbag_tl⟩
            irevert Hr_ent; unfold SlotResEntry; dsimp [LoanMutSlotPayload]; iintro ⟨%a_adt, %⟨hget, hrel_adt⟩, Hpay_adt⟩
            imod (hunpack_res r hr_mem ty_f fSlotTy adtSlotTy hfd hgf hga a_adt hrel_adt) $$ Hpay_adt HPr with ⟨%tup, %a_field, %⟨hunp, hext, hrel_f⟩, Hslot_f⟩
            have hgt := dagPre_splitProjBorrowStep_hit ctx σ id rsArgs tsArgs csArgs trsArgs fieldTys rs m_out (rs.foldl (fun accM r => accM.erase (.proj σ r)) m_out) hR_nd hr_mem hfd hgf hga hget hunp hext
            imod (ih (fun r' hr' => hsub r' (.tail _ hr'))) $$ HPrs Hbag_tl with Htl
            imodintro; iapply (WireSlotBag_cons env ctx bridge L γt slotRes (.proj σ r, fSlotTy) _ (g_bor m_out)).2
            isplitl [Hslot_f]; · { unfold SlotResEntry; iexists a_field; isplitr; · { ipureintro; exact ⟨hgt, hrel_f⟩ }; dsimp [LoanMutSlotPayload]; iexact Hslot_f }; · iexact Htl
      imod (hmid_step rs (fun _ h => h)) $$ HP_rs Hrep_bag with Hrep_out; imodintro
      isplitl [Hpre_bag Hrep_out Hsuf_bag]
      · iapply (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes (U := U) (g_bor m_out) A'.entries fs' hlen_fs').2
        dsimp [A']; simp only [List.flatMap_append]
        iapply (WireSlotBag_append ..).2; isplitr [Hsuf_bag]
        · iapply (WireSlotBag_append ..).2; isplitl [Hpre_bag]
          · iapply (WireSlotBag_congr_map (U := U) fun p hp => (hg_pres p.1 (fun r hr => hne_out r hr p (by simp only [List.flatMap_append]; exact List.mem_append_left _ hp)) m_out).symm).1; iexact Hpre_bag
          · iapply (dagEnd_wireSlotBag_perm env ctx bridge L γt slotRes (U := U) (by simpa only [Bool.false_eq_true, ↓reduceIte] using (dagPre_splitProj_wireKeys_perm false σ rs fieldTys hcnt).symm) (g_bor m_out)); iexact Hrep_out
        · iapply (WireSlotBag_congr_map (U := U) fun p hp => (hg_pres p.1 (fun r hr => hne_out r hr p (by simp only [List.flatMap_append]; exact List.mem_append_right _ hp)) m_out).symm).1; iexact Hsuf_bag
      isplitl [Hwout]
      · iapply (WireSlotBag_congr_map (U := U) fun p hp => (hg_pres p.1 (fun r _ hc => by simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp; rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hc) m_out).symm).1; iexact Hwout
      isplitl [Hcons]
      · iapply (dagEnd_bigSepL_mono fun cid _ => hwf_c.2.1 A.id cid m_out (g_bor m_out) fun k v hk => by rwa [hg_pres (.edge A.id cid k) (fun _ _ h => by cases h)]); iexact Hcons
      · iapply (dagEnd_bigSepL_mono (Φ := fun q : AbsId × (SlotValMap ctx → IProp GF) => q.2 m_out) (Ψ := fun q : AbsId × (SlotValMap ctx → IProp GF) => q.2 (g_bor m_out)) fun q hq => by simp only [edgesExtraOut, List.mem_map, List.mem_filter] at hq; rcases hq with ⟨e, ⟨he, _⟩, rfl⟩; exact (hwf_e e he).1 m_out (g_bor m_out) fun k v hk => by rwa [hg_pres (.edge e.prodId e.consId k) (fun _ _ h => by cases h)]); iexact HexOut
  ihave HA' := hstep $$ HP HA; obtain ⟨hupd_eq, hloans_sub, hio'⟩ := dagPre_splitProj_focus_meta hA huniq hes hno_loan_repl hio; rw [hupd_eq]
  ihave Hfin := Hclose $$ %A' %fs' %(env_exec.postMapBack aid g_bor)
    %⟨hAid, rfl, hupd_eq ▸ hcoh', hupd_eq ▸ hmut', hloans_sub, hio', (fun _ h => h), fun bid hne => by simp [SymExecEnv.postMapBack, SymExecEnv.insertBack]; exact fun h => absurd h hne⟩
    HA'
  iexact Hfin

/-- Unified `splitProjAdtBackWrap` lifting theorem for `StateRelStepWithEnv.splitProjAdt` (`M55`). -/
theorem InterpAbsDag_splitProjAdtBackWrap {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {F_abs : AbsId → List AbsEntryFrac} {Ω : SymState} {env_exec : SymExecEnv ctx}
    {aid : AbsId} {idx : Nat} {A : RegionAbs} {e : AbsProjEntry} {pre suf repl : List AbsProjEntry} {opaqueAdts : List TypeDeclId}
    (P_of : RegionVar → IProp GF) (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
    (hsplit : splitProjAdtEntry? krate opaqueAdts 16 e = some repl) (hR_nd : e.regions.Nodup)
    (hcoh' : ProjSlotTyCoherent (Ω.updateAbsEntries aid (pre ++ repl ++ suf))) (hmut' : MutLoanSlotTyCoherent env L U (Ω.updateAbsEntries aid (pre ++ repl ++ suf)))
    (hloans_case : ∀ σ id rsArgs tsArgs csArgs trsArgs rs, e = .projLoans σ (.adt id rsArgs tsArgs csArgs trsArgs) rs →
      ∃ (fieldTys : List SymTy) (a_orig : ctx.carrier (.adt id rsArgs tsArgs csArgs trsArgs)) (origTup : rightProdType (fieldTys.map ctx.carrier)),
        _root_.Aeneas.Sym.structFieldSymTys? krate opaqueAdts 16 id rsArgs tsArgs csArgs trsArgs = some fieldTys ∧ env_exec.vals σ (.adt id rsArgs tsArgs csArgs trsArgs) = some a_orig ∧
        ctx.adtCodec.unpackStruct? id rsArgs tsArgs csArgs trsArgs fieldTys a_orig = some origTup ∧ (∀ r ∈ rs, ∀ p ∈ (pre ++ suf).flatMap absInKeysOfEntry, p.1 ≠ .proj σ r) ∧
        (∀ r ∈ rs, ∀ ty_f adtSlotTy, fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ty_f → ty_f.giveBackSlotTy? [r] = none →
          ∀ (hgb : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r] = some adtSlotTy),
            P_of r -∗
            |={⊤}=>
              ⌜SlotCarrierBridgeRel env ctx bridge adtSlotTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq (dagPre_adt_giveBackSlotTy?_eraseSlotTy hgb)) a_orig)⌝ ∗
                slotRes (.proj σ r) adtSlotTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq (dagPre_adt_giveBackSlotTy?_eraseSlotTy hgb)) a_orig)) ∧
        (∀ r ∈ rs, ∀ ty_f fSlotTy adtSlotTy, fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ty_f → ty_f.giveBackSlotTy? [r] = some fSlotTy →
          ∀ (hgb : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r] = some adtSlotTy) (a_field : ctx.carrier fSlotTy),
            SlotCarrierBridgeRel env ctx bridge fSlotTy a_field → slotRes (.proj σ r) fSlotTy a_field -∗ P_of r -∗
            |={⊤}=>
              ∃ (updVals : List (Σ τ : SymTy, ctx.carrier τ)) (tup' : rightProdType (fieldTys.map ctx.carrier)) (a_new : ctx.carrier (.adt id rsArgs tsArgs csArgs trsArgs)),
                ⌜splitProjAdtMergeFields? ctx r a_field (fieldTys.zip (unpackRightProd ctx fieldTys origTup)) = some updVals ∧ rightProdOfTypedList? ctx fieldTys updVals = some tup' ∧
                 ctx.adtCodec.packStruct? id rsArgs tsArgs csArgs trsArgs fieldTys tup' = some a_new ∧
                 SlotCarrierBridgeRel env ctx bridge adtSlotTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq (dagPre_adt_giveBackSlotTy?_eraseSlotTy hgb)) a_new)⌝ ∗
                slotRes (.proj σ r) adtSlotTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq (dagPre_adt_giveBackSlotTy?_eraseSlotTy hgb)) a_new)))
    (hborrows_case : ∀ σ id rsArgs tsArgs csArgs trsArgs rs, e = .projBorrows σ (.adt id rsArgs tsArgs csArgs trsArgs) rs →
      ∃ fieldTys : List SymTy, _root_.Aeneas.Sym.structFieldSymTys? krate opaqueAdts 16 id rsArgs tsArgs csArgs trsArgs = some fieldTys ∧
        (∀ r ∈ rs, ∀ p ∈ (pre ++ suf).flatMap absOutKeysOfEntry, p.1 ≠ .proj σ r) ∧
        (∀ r ∈ rs, ∀ ty_f, fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ty_f → (ty_f.giveBackSlotTy? [r]).isSome = true → ((SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r]).isSome = true) ∧
        (∀ r ∈ rs, ∀ ty_f fSlotTy adtSlotTy, fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ty_f → ty_f.giveBackSlotTy? [r] = some fSlotTy →
          ∀ (hgb : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r] = some adtSlotTy) (a_adt : ctx.carrier adtSlotTy),
            SlotCarrierBridgeRel env ctx bridge adtSlotTy a_adt → slotRes (.proj σ r) adtSlotTy a_adt -∗ P_of r -∗
            |={⊤}=> ∃ (tup : rightProdType (fieldTys.map ctx.carrier)) (a_field : ctx.carrier fSlotTy),
              ⌜ctx.adtCodec.unpackStruct? id rsArgs tsArgs csArgs trsArgs fieldTys (cast (ctx.carrier_eq_of_eraseSlotTy_eq (dagPre_adt_giveBackSlotTy?_eraseSlotTy hgb).symm) a_adt) = some tup ∧
               splitProjAdtExtractField? ctx r fSlotTy (fieldTys.zip (unpackRightProd ctx fieldTys tup)) = some a_field ∧
               SlotCarrierBridgeRel env ctx bridge fSlotTy a_field⌝ ∗ slotRes (.proj σ r) fSlotTy a_field)) :
    let fs' := (F_abs aid).take idx ++ repl.map (fun _ => AbsEntryFrac.none) ++ (F_abs aid).drop (idx + 1)
    ([∗list] r ∈ e.regions, P_of r) -∗ InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec -∗
    ∃ env' : SymExecEnv ctx, ⌜splitProjAdtBackWrap krate opaqueAdts ctx aid e env_exec = pure env'⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges (fun bid => if bid == aid then fs' else F_abs bid) (Ω.updateAbsEntries aid (pre ++ repl ++ suf)) env' := by
  cases e with
  | projLoans σ ty rs => cases ty with
    | adt id rsArgs tsArgs csArgs trsArgs =>
      obtain ⟨fieldTys, a_orig, origTup, hfields, hval_orig, hunpack, hne_in, hnone_res, hpack⟩ := hloans_case σ id rsArgs tsArgs csArgs trsArgs rs rfl
      intro fs'; iintro HP Hdag; irevert HP; dsimp [AbsProjEntry.regions]; iintro HP
      icases InterpAbsDag_splitProjAdt_projLoans P_of hA huniq hes hlen hsplit hfields hval_orig hunpack hR_nd hne_in hcoh' hmut' hnone_res hpack $$ HP Hdag with ⟨%hbw, Hdag'⟩
      iexists _; isplitr; · { ipureintro; exact hbw }; · iexact Hdag'
    | _ => simp [splitProjAdtEntry?] at hsplit
  | projBorrows σ ty rs => cases ty with
    | adt id rsArgs tsArgs csArgs trsArgs =>
      obtain ⟨fieldTys, hfields, hne_out, hgb_borrows, hunpack⟩ := hborrows_case σ id rsArgs tsArgs csArgs trsArgs rs rfl
      intro fs'; iintro HP Hdag; irevert HP; dsimp [AbsProjEntry.regions]; iintro HP
      icases InterpAbsDag_splitProjAdt_projBorrows P_of hA huniq hes hlen hsplit hfields hR_nd hne_out hgb_borrows hcoh' hmut' hunpack $$ HP Hdag with ⟨%hbw, Hdag'⟩
      iexists _; isplitr; · { ipureintro; exact hbw }; · iexact Hdag'
    | _ => simp [splitProjAdtEntry?] at hsplit
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | symProj _ _ _ _ => simp [splitProjAdtEntry?] at hsplit

end SplitProjAdtSection

/-! ## Section 7: Kernel Sanity Canaries (`0` banned tokens) -/

section SilentCanaries
example : @Aeneas.IrisWP.InterpAbsDag_partialApplyKey_removeLoanMut = @Aeneas.IrisWP.InterpAbsDag_partialApplyKey_removeLoanMut := rfl
example : @Aeneas.IrisWP.InterpAbsDag_prePackBoxBacks = @Aeneas.IrisWP.InterpAbsDag_prePackBoxBacks := rfl
example : @Aeneas.IrisWP.InterpAbsDag_prePackTupleBacks_single = @Aeneas.IrisWP.InterpAbsDag_prePackTupleBacks_single := rfl
example : @Aeneas.IrisWP.InterpAbsDag_prePackAdtBacks = @Aeneas.IrisWP.InterpAbsDag_prePackAdtBacks := rfl
example : @Aeneas.IrisWP.InterpAbsDag_splitProjAdtBackWrap = @Aeneas.IrisWP.InterpAbsDag_splitProjAdtBackWrap := rfl
end SilentCanaries

end Aeneas.IrisWP