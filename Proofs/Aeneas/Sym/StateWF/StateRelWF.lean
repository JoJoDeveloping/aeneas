import Proofs.Aeneas.Sym.StateWF.StateRelWFSteps

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym

open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg

/-! ## Section 3: `StateRel`, `ExpandSymEnum`, & `JoinBranches` Preservation -/

section StateRelAndJoinPreservation

/-! ### 3.1 `StateRel` & `runStateRelTrace?` Preservation -/

theorem PartialStateWF.stateRel {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} (hwf : PartialStateWF krate Ω)
    (hrel : StateRel krate opaqueAdts Ω Ω') : PartialStateWF krate Ω' := by
  induction hrel with
  | nil _ => exact hwf
  | cons _ hstep _ ih => exact ih (hwf.stateRelStep hstep)
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hwf)

theorem CountingWF.stateRel {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} (hc : CountingWF ext Ω)
    (hrel : StateRel krate opaqueAdts Ω Ω') : CountingWF ext Ω' := by
  induction hrel with
  | nil _ => exact hc
  | cons _ hstep _ ih => exact ih (hc.stateRelStep hstep)
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hc)

theorem StateWF.stateRel {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} (hwf : StateWF krate opaqueAdts ext Ω)
    (hrel : StateRel krate opaqueAdts Ω Ω') : StateWF krate opaqueAdts ext Ω' :=
  ⟨hwf.partialWF.stateRel hrel, hwf.countingWF.stateRel hrel⟩

theorem StateWF.of_runStateRelTrace? {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {steps : List StateRelStep}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (htrace : runStateRelTrace? krate opaqueAdts Ω steps = some Ω') :
    StateWF krate opaqueAdts ext Ω' :=
  hwf.stateRel (runStateRelTrace?_sound htrace)

/-! ### 3.2 `ExpandSymEnum` Preservation (`expandSym` unconditional; `expandSymB` under `ExpandSymBAligned`) -/

private theorem srelWF_mkSym_props (krate : Crate) (σ : SymId) (ty : SymTy) :
    ValWF krate false (.mkSym σ ty) false ∧
    (SymVal.mkSym σ ty).isLoanShr = false ∧
    symsInVal (.mkSym σ ty) = [σ] ∧
    mutLoansInVal (.mkSym σ ty) = [] ∧
    shrLoansInVal (.mkSym σ ty) = [] ∧
    mutBorrowsInVal (.mkSym σ ty) = [] ∧
    shrBorrowsInVal (.mkSym σ ty) = [] ∧
    resBorrowsInVal (.mkSym σ ty) = [] ∧
    (∀ σ' ρ, (SymVal.mkSym σ ty).countSymBRegion σ' ρ =
      if σ' = σ ∧ ρ ≠ .erased ∧ ty.hasBorrows = true ∧ ty.containsRegion ρ = true then 1 else 0) := by
  dsimp only [SymVal.mkSym]
  cases hb : ty.hasBorrows
  · simp [ValWF, SymVal.wf, SymVal.isLoanShr, srelWF_symsInVal_sym, srelWF_mutLoansInVal_sym,
      srelWF_shrLoansInVal_sym, srelWF_mutBorrowsInVal_sym, SymVal.countSymBRegion]
    exact ⟨by rw [shrBorrowsInVal, collectInVal.eq_def], by rw [resBorrowsInVal, collectInVal.eq_def]⟩
  · simp only [↓reduceIte, ValWF, SymVal.wf, hb, SymVal.isLoanShr, srelWF_symsInVal_symB, srelWF_mutLoansInVal_symB,
      srelWF_shrLoansInVal_symB, srelWF_mutBorrowsInVal_symB, true_and]
    refine ⟨by rw [shrBorrowsInVal, collectInVal.eq_def], by rw [resBorrowsInVal, collectInVal.eq_def], fun σ' ρ => ?_⟩
    rw [SymVal.countSymBRegion.eq_def]
    by_cases hs : σ' = σ
    · subst hs; simp only [beq_self_eq_true, Bool.true_and, true_and]
      by_cases hne : ρ = .erased <;> by_cases hc : ty.containsRegion ρ = true <;> simp [hne, hc]
    · simp [hs, beq_false_of_ne (Ne.symm hs)]

private theorem srelWF_variant_mkSym_props (krate : Crate) (tyId : TypeDeclId) (vid : VariantId) (disc : Int)
    (fields : List (SymId × SymTy))
    (hshape : variantShapeOk krate tyId vid disc fields.length = true) :
    let w := SymVal.variant tyId vid disc (fields.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f)
    ValWF krate false w false ∧ w.isLoanShr = false ∧
    symsInVal w = fields.map Prod.fst ∧
    mutLoansInVal w = [] ∧ shrLoansInVal w = [] ∧
    mutBorrowsInVal w = [] ∧ shrBorrowsInVal w = [] ∧ resBorrowsInVal w = [] ∧
    (∀ σ' ρ, w.countSymBRegion σ' ρ =
      (fields.map fun (σ_f, ty_f) =>
        if σ' = σ_f ∧ ρ ≠ .erased ∧ ty_f.hasBorrows = true ∧ ty_f.containsRegion ρ = true then 1 else 0).sum) := by
  intro w
  let vs := fields.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f
  have hmem : ∀ v ∈ vs, ValWF krate false v false ∧ mutLoansInVal v = [] ∧ shrLoansInVal v = [] ∧
      mutBorrowsInVal v = [] ∧ shrBorrowsInVal v = [] ∧ resBorrowsInVal v = [] := fun v hv => by
    obtain ⟨⟨σ, ty⟩, _, rfl⟩ := List.mem_map.mp hv
    have hp := srelWF_mkSym_props krate σ ty
    exact ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1⟩
  have hsyms : ∀ fs : List (SymId × SymTy),
      symsInVal (.variant tyId vid disc (fs.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f)) = fs.map Prod.fst := fun fs => by
    rw [symsInVal, collectInVal_variant]
    induction fs with
    | nil => rfl
    | cons p ps ihp =>
      have hp := (srelWF_mkSym_props krate p.1 p.2).2.2.1; rw [symsInVal] at hp
      simp only [List.map_cons, List.flatMap_cons, hp, List.singleton_append]
      exact congrArg (p.1 :: ·) ihp
  refine ⟨(ValWF.variant_iff _ _ _ _).mpr ⟨by simpa [vs] using hshape, fun v hv => (hmem v hv).1⟩, rfl, hsyms fields, ?_, ?_, ?_, ?_, ?_, fun σ' ρ => ?_⟩
  · rw [mutLoansInVal, collectInVal_variant]; exact List.flatMap_eq_nil_iff.mpr fun v hv => (hmem v hv).2.1
  · rw [shrLoansInVal, collectInVal_variant]; exact List.flatMap_eq_nil_iff.mpr fun v hv => (hmem v hv).2.2.1
  · rw [mutBorrowsInVal, collectInVal_variant]; exact List.flatMap_eq_nil_iff.mpr fun v hv => (hmem v hv).2.2.2.1
  · rw [shrBorrowsInVal, collectInVal_variant]; exact List.flatMap_eq_nil_iff.mpr fun v hv => (hmem v hv).2.2.2.2.1
  · rw [resBorrowsInVal, collectInVal_variant]; exact List.flatMap_eq_nil_iff.mpr fun v hv => (hmem v hv).2.2.2.2.2
  · dsimp only [w]; rw [SymVal.countSymBRegion.eq_def]
    have hatt : ∀ (l : List SymVal) (f : (x : SymVal) → x ∈ l → Nat), (∀ x h, f x h = SymVal.countSymBRegion σ' ρ x) →
        (l.attach.map fun ⟨x, hx⟩ => f x hx) = l.map (SymVal.countSymBRegion σ' ρ) := fun l => by
      induction l with
      | nil => intro _ _; rfl
      | cons a tl iha =>
        intro f hf; rw [List.attach_cons, List.map_cons, List.map_cons, List.map_map]
        exact congr (congrArg List.cons (hf a (.head _))) (iha (fun x hx => f x (.tail _ hx)) (fun x hx => hf x (.tail _ hx)))
    refine (congrArg List.sum (hatt _ _ (fun _ _ => rfl))).trans ?_
    simp only [List.map_map, Function.comp_def]
    congr 1; apply List.map_congr_left; rintro ⟨σ_f, ty_f⟩ _
    exact (srelWF_mkSym_props krate σ_f ty_f).2.2.2.2.2.2.2.2 σ' ρ

private theorem srelWF_list_take_set_eq {α : Type} :
    ∀ (xs : List α) (idx : Nat) (e y : α),
      xs[idx]? = some e → xs = xs.take idx ++ [e] ++ xs.drop (idx + 1) ∧ xs.set idx y = xs.take idx ++ [y] ++ xs.drop (idx + 1)
  | [], _, _, _, h => by simp at h
  | _ :: xs, 0, _, _, h => by simp at h; subst h; simp
  | a :: xs, idx + 1, e, y, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨h1, h2⟩ := srelWF_list_take_set_eq xs idx e y h
    exact ⟨by simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]; exact congrArg (a :: ·) h1,
      by simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]; exact congrArg (a :: ·) h2⟩

private theorem srelWF_absHole_nonTop_decomp {Ω Ω' : SymState} {aid : AbsId} {idx : Nat} {C : SymValCtx}
    {v_old w : SymVal}
    (hread : (SymLoanTarget.absHole aid idx C).read? Ω = some v_old)
    (hnonHole : C ≠ .hole)
    (hrep : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω w = some Ω') :
    ∃ A e pre suf e' v_root,
      Ω.findAbs? aid = some A ∧ A.entries[idx]? = some e ∧
      A.entries = pre ++ [e] ++ suf ∧ e.loanVal? = some v_root ∧
      C.extract? v_root = some v_old ∧
      ((∃ ℓ₀ v₀ C₀, e = .borrowMut ℓ₀ v₀ ∧ C = .borrowMut ℓ₀ C₀ ∧ C₀.extract? v₀ = some v_old ∧
          e' = .borrowMut ℓ₀ (C₀.plug w)) ∨
       (∃ ℓ₀ snap₀ C₀, e = .loanShr ℓ₀ snap₀ ∧ C = .loanShr ℓ₀ C₀ ∧ C₀.extract? snap₀ = some v_old ∧
          e' = .loanShr ℓ₀ (C₀.plug w))) ∧
      Ω' = Ω.updateAbsEntries aid (pre ++ [e'] ++ suf) := by
  simp only [SymLoanTarget.read?] at hread
  cases hfa : Ω.findAbs? aid with
  | none => simp [hfa] at hread
  | some A =>
    simp only [hfa] at hread
    cases he : A.entries[idx]? with
    | none => simp [he] at hread
    | some e =>
      simp only [he, Option.bind_eq_some_iff] at hread
      rcases hread with ⟨v_root, hv, hex⟩
      simp only [SymLoanTarget.replaceWithVal?, hfa, he, hv, hex, Option.isSome_some, ↓reduceIte] at hrep
      cases C with
      | hole => exact absurd rfl hnonHole
      | borrowMut ℓ₁ C₀ =>
        cases e <;> simp only [AbsProjEntry.loanVal?] at hv <;> try contradiction
        rename_i ℓ₀ v₀; injection hv with hv'; subst hv'
        by_cases hℓ : ℓ₁ = ℓ₀
        · subst hℓ; simp only [SymValCtx.extract?, beq_self_eq_true, ↓reduceIte] at hex
          simp only [SymValCtx.plug, Option.map_eq_some_iff] at hrep
          rcases hrep with ⟨e', he', rfl⟩
          simp only [Option.some.injEq] at he'; subst he'
          obtain ⟨hes, hset⟩ := srelWF_list_take_set_eq A.entries idx (.borrowMut ℓ₁ v₀) (.borrowMut ℓ₁ (C₀.plug w)) he
          exact ⟨A, .borrowMut ℓ₁ v₀, A.entries.take idx, A.entries.drop (idx + 1), .borrowMut ℓ₁ (C₀.plug w),
            .borrowMut ℓ₁ v₀, rfl, he, hes, rfl, by simp [SymValCtx.extract?, hex], Or.inl ⟨ℓ₁, v₀, C₀, rfl, rfl, hex, rfl⟩, by rw [hset]⟩
        · simp [SymValCtx.extract?, beq_false_of_ne hℓ] at hex
      | loanShr ℓ₁ C₀ =>
        cases e <;> simp only [AbsProjEntry.loanVal?] at hv <;> try contradiction
        rename_i ℓ₀ snap₀; injection hv with hv'; subst hv'
        by_cases hℓ : ℓ₁ = ℓ₀
        · subst hℓ; simp only [SymValCtx.extract?, beq_self_eq_true, ↓reduceIte] at hex
          simp only [SymValCtx.plug, Option.map_eq_some_iff] at hrep
          rcases hrep with ⟨e', he', rfl⟩
          simp only [Option.some.injEq] at he'; subst he'
          obtain ⟨hes, hset⟩ := srelWF_list_take_set_eq A.entries idx (.loanShr ℓ₁ snap₀) (.loanShr ℓ₁ (C₀.plug w)) he
          exact ⟨A, .loanShr ℓ₁ snap₀, A.entries.take idx, A.entries.drop (idx + 1), .loanShr ℓ₁ (C₀.plug w),
            .loanShr ℓ₁ snap₀, rfl, he, hes, rfl, by simp [SymValCtx.extract?, hex], Or.inr ⟨ℓ₁, snap₀, C₀, rfl, rfl, hex, rfl⟩, by rw [hset]⟩
        · simp [SymValCtx.extract?, beq_false_of_ne hℓ] at hex
      | box _ | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ | slice _ _ _ =>
        cases e <;> simp only [AbsProjEntry.loanVal?] at hv <;> contradiction

private theorem srelWF_partialStateWF_replaceWithVal?_nonTop {krate : Crate}
    {Ω Ω' : SymState} {t : SymLoanTarget} {σ_old : SymId} {ty_old : SymTy}
    {isSymB : Bool} {w : SymVal}
    (hwf : PartialStateWF krate Ω)
    (hread : t.read? Ω = some (if isSymB then .symB σ_old ty_old else .sym σ_old ty_old))
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : t.isNonTopAbsHole = true)
    (hrep : t.replaceWithVal? Ω w = some Ω')
    (hwWF : ValWF krate false w false) (hnotLS : w.isLoanShr = false)
    (hnoLB : mutLoansInVal w = [] ∧ shrLoansInVal w = [] ∧ mutBorrowsInVal w = [] ∧
      shrBorrowsInVal w = [] ∧ resBorrowsInVal w = [])
    (hsymsNodup : (symsInVal w).Nodup)
    (hfresh : ∀ σ' ∈ symsInVal w, Ω.SymFresh σ') :
    PartialStateWF krate Ω' := by
  let v_old := if isSymB then SymVal.symB σ_old ty_old else .sym σ_old ty_old
  have hv_empty : mutLoansInVal v_old = [] ∧ shrLoansInVal v_old = [] ∧ mutBorrowsInVal v_old = [] ∧
      shrBorrowsInVal v_old = [] ∧ resBorrowsInVal v_old = [] := by
    cases isSymB <;> simp [v_old, srelWF_mutLoansInVal_sym, srelWF_shrLoansInVal_sym, srelWF_mutBorrowsInVal_sym,
      srelWF_mutLoansInVal_symB, srelWF_shrLoansInVal_symB, srelWF_mutBorrowsInVal_symB]
    · exact ⟨by rw [shrBorrowsInVal, collectInVal.eq_def], by rw [resBorrowsInVal, collectInVal.eq_def]⟩
    · exact ⟨by rw [shrBorrowsInVal, collectInVal.eq_def], by rw [resBorrowsInVal, collectInVal.eq_def]⟩
  have hsyms_w : ∀ σ', (symsInVal w).count σ' ≤ (symsInVal v_old).count σ' ∨
      (¬ Ω.containsValSym σ' ∧ (symsInVal w).count σ' ≤ 1) := fun σ' => by
    by_cases hm : σ' ∈ symsInVal w
    · exact Or.inr ⟨srelWF_not_containsValSym_of_symFresh (hfresh σ' hm), (nodup_iff_count_le_one _).mp hsymsNodup σ'⟩
    · exact Or.inl (by simp [List.count_eq_zero.mpr hm])
  cases t with
  | symHole h =>
    refine PartialStateWF_write?_hole hwf hread hrep (hwWF.mono id (fun h => by cases h)) (Or.inr hnotLS) hsyms_w
      (fun ℓ => Or.inl (by simp [hnoLB.1])) (fun ℓ => Or.inl (by simp [hnoLB.2.1]))
      (fun ℓ => Or.inl (by simp [hnoLB.2.2.1]))
      (fun ℓ hc => by exfalso; rw [← mem_shrLoansInVal_iff, hnoLB.2.1] at hc; cases hc)
      (fun ℓ hor => by exfalso; rcases hor with hc | hc; rw [← mem_mutLoansInVal_iff, hnoLB.1] at hc; cases hc; rw [← mem_mutBorrowsInVal_iff, hnoLB.2.2.1] at hc; cases hc)
      (fun ℓ hc => by exfalso; rw [← mem_resBorrowsInVal_iff, hnoLB.2.2.2.2] at hc; cases hc)
  | absHole aid idx C =>
    have hneHole : C ≠ .hole := SymLoanTarget.isNonTopAbsHole_iff.mp hnonHole aid idx C rfl
    obtain ⟨A, e, pre, suf, e', v_root, hfa, he, hes, _, _, hcases, rfl⟩ := srelWF_absHole_nonTop_decomp hread hneHole hrep
    have hu := huniq aid rfl
    have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hfa
    have hAWF := hwf.absWF A hA_mem
    have heWF := hAWF.entriesWF e (hes ▸ by simp)
    have hsub_counts : (∀ ℓ, (mutLoansInAbsEntry e').count ℓ = (mutLoansInAbsEntry e).count ℓ) ∧
        (∀ ℓ, (mutBorrowsInAbsEntry e').count ℓ = (mutBorrowsInAbsEntry e).count ℓ) ∧
        (∀ ℓ, (shrLoansInAbsEntry e').count ℓ = (shrLoansInAbsEntry e).count ℓ) ∧
        (∀ ℓ, (shrBorrowsInAbsEntry e').count ℓ = (shrBorrowsInAbsEntry e).count ℓ) ∧
        (∀ ℓ, (resBorrowsInAbsEntry e').count ℓ = (resBorrowsInAbsEntry e).count ℓ) ∧
        AbsEntryWF krate e' ∧
        (∀ σ', (valSymsInAbsEntry e').count σ' + (symsInVal v_old).count σ' =
          (valSymsInAbsEntry e).count σ' + (symsInVal w).count σ') := by
      have hcPlug : ∀ (C₀ : SymValCtx) (v₀ : SymVal), C₀.extract? v₀ = some v_old →
          (∀ ℓ, (mutLoansInVal (C₀.plug w)).count ℓ = (mutLoansInVal v₀).count ℓ) ∧
          (∀ ℓ, (mutBorrowsInVal (C₀.plug w)).count ℓ = (mutBorrowsInVal v₀).count ℓ) ∧
          (∀ ℓ, (shrLoansInVal (C₀.plug w)).count ℓ = (shrLoansInVal v₀).count ℓ) ∧
          (∀ ℓ, (shrBorrowsInVal (C₀.plug w)).count ℓ = (shrBorrowsInVal v₀).count ℓ) ∧
          (∀ ℓ, (resBorrowsInVal (C₀.plug w)).count ℓ = (resBorrowsInVal v₀).count ℓ) ∧
          ∀ σ', (symsInVal (C₀.plug w)).count σ' + (symsInVal v_old).count σ' =
            (symsInVal v₀).count σ' + (symsInVal w).count σ' := fun C₀ v₀ hex₀ => by
        rw [SymValCtx.extract?_eq_some_iff] at hex₀; subst hex₀
        refine ⟨fun ℓ => by have h1 := count_mutLoansInVal_plug C₀ w ℓ; have h2 := count_mutLoansInVal_plug C₀ v_old ℓ; rw [hnoLB.1] at h1; rw [hv_empty.1] at h2; omega,
          fun ℓ => by have h1 := count_mutBorrowsInVal_plug C₀ w ℓ; have h2 := count_mutBorrowsInVal_plug C₀ v_old ℓ; rw [hnoLB.2.2.1] at h1; rw [hv_empty.2.2.1] at h2; omega,
          fun ℓ => by have h1 := count_shrLoansInVal_plug C₀ w ℓ; have h2 := count_shrLoansInVal_plug C₀ v_old ℓ; rw [hnoLB.2.1] at h1; rw [hv_empty.2.1] at h2; omega,
          fun ℓ => by have h1 := count_shrBorrowsInVal_plug C₀ w ℓ; have h2 := count_shrBorrowsInVal_plug C₀ v_old ℓ; rw [hnoLB.2.2.2.1] at h1; rw [hv_empty.2.2.2.1] at h2; omega,
          fun ℓ => by have h1 := count_resBorrowsInVal_plug C₀ w ℓ; have h2 := count_resBorrowsInVal_plug C₀ v_old ℓ; rw [hnoLB.2.2.2.2] at h1; rw [hv_empty.2.2.2.2] at h2; omega,
          fun σ' => by have h1 := count_symsInVal_plug C₀ w σ'; have h2 := count_symsInVal_plug C₀ v_old σ'; omega⟩
      rcases hcases with ⟨ℓ₀, v₀, C₀, rfl, rfl, hex₀, rfl⟩ | ⟨ℓ₀, snap₀, C₀, rfl, rfl, hex₀, rfl⟩
      · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcPlug C₀ v₀ hex₀
        rw [SymValCtx.extract?_eq_some_iff] at hex₀; subst hex₀
        exact ⟨c1, fun ℓ => by simp only [mutBorrowsInAbsEntry, List.count_cons, c2 ℓ], c3, c4, c5,
          ValWF_plug heWF (hwWF.mono (fun _ => rfl) id) (Or.inr hnotLS), fun σ' => by simp [valSymsInAbsEntry, c6 σ']⟩
      · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcPlug C₀ snap₀ hex₀
        rw [SymValCtx.extract?_eq_some_iff] at hex₀; subst hex₀
        have ⟨hns₀, hwf₀⟩ := (AbsEntryWF.loanShr_iff krate ℓ₀ (C₀.plug v_old)).mp heWF
        have hns' : (C₀.plug w).isLoanShr = false := by
          cases C₀ <;> simp [SymValCtx.plug, SymVal.isLoanShr] at hns₀ ⊢
          exact hnotLS
        exact ⟨c1, c2, fun ℓ => by simp only [shrLoansInAbsEntry, List.count_cons, c3 ℓ], c4, c5,
          (AbsEntryWF.loanShr_iff krate ℓ₀ (C₀.plug w)).mpr ⟨hns', ValWF_plug hwf₀ hwWF (Or.inr hnotLS)⟩,
          fun σ' => by simp [valSymsInAbsEntry, c6 σ']⟩
    obtain ⟨eML, eMB, eSL, _, _, he'WF, heSym⟩ := hsub_counts
    have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa hu
    have hpΩ' := cntPerm_updateAbsEntries_of_findAbs? (pre ++ [e'] ++ suf) hfa hu
    have hiff_eq : ∀ (P : AbsProjEntry → Bool) (g : AbsProjEntry → List Nat) (ℓ : Nat),
        (∀ x, ℓ ∈ g x ↔ P x = true) → (g e').count ℓ = (g e).count ℓ → P e' = P e := fun P g ℓ hiff heq => by
      apply Bool.eq_iff_iff.mpr; rw [← hiff e', ← hiff e, ← List.count_pos_iff, ← List.count_pos_iff, heq]
    have hsub_any : ∀ (P : AbsProjEntry → Bool) (g : AbsProjEntry → List Nat) (ℓ : Nat),
        (∀ x, ℓ ∈ g x ↔ P x = true) → (g e').count ℓ = (g e).count ℓ →
        (∃ B ∈ (Ω.updateAbsEntries aid (pre ++ [e'] ++ suf)).abs, B.entries.any P = true) →
        ∃ B ∈ Ω.abs, B.entries.any P = true := fun P g ℓ hiff heq ⟨B, hB, hBc⟩ => by
      rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
      · simp only [List.any_eq_true] at hBc; obtain ⟨x, hx, hPx⟩ := hBc
        rw [List.mem_append, List.mem_append, List.mem_singleton] at hx
        rcases hx with (h1 | rfl) | h2
        · exact ⟨A, hA_mem, List.any_eq_true.mpr ⟨x, hes ▸ List.mem_append_left _ (List.mem_append_left _ h1), hPx⟩⟩
        · exact ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, hes ▸ by simp, (hiff_eq P g ℓ hiff heq).symm.trans hPx⟩⟩
        · exact ⟨A, hA_mem, List.any_eq_true.mpr ⟨x, hes ▸ List.mem_append_right _ h2, hPx⟩⟩
      · exact ⟨B, hpΩ.symm.subset (.tail _ hBrem), hBc⟩
    have hflat_eq : ∀ (g : AbsProjEntry → List Nat) (a : Nat), (g e').count a = (g e).count a →
        ((Ω.updateAbsEntries aid (pre ++ [e'] ++ suf)).abs.flatMap (fun B => B.entries.flatMap g)).count a =
        (Ω.abs.flatMap (fun B => B.entries.flatMap g)).count a := fun g a heq => by
      rw [(cntPerm_flatMap hpΩ' (fun B => B.entries.flatMap g)).count_eq a,
        (cntPerm_flatMap hpΩ (fun B => B.entries.flatMap g)).count_eq a]
      simp only [List.flatMap_cons, List.count_append, hes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]; omega
    have hle_abs_sym : ∀ σ',
        ((Ω.updateAbsEntries aid (pre ++ [e'] ++ suf)).abs.flatMap valSymsInAbs).count σ' ≤
        (Ω.abs.flatMap valSymsInAbs).count σ' ∨
        (¬ Ω.containsValSym σ' ∧ ((Ω.updateAbsEntries aid (pre ++ [e'] ++ suf)).abs.flatMap valSymsInAbs).count σ' ≤ 1) := fun σ' => by
      have hbal : ((Ω.updateAbsEntries aid (pre ++ [e'] ++ suf)).abs.flatMap valSymsInAbs).count σ' + (symsInVal v_old).count σ' =
          (Ω.abs.flatMap valSymsInAbs).count σ' + (symsInVal w).count σ' := by
        rw [(cntPerm_flatMap hpΩ' valSymsInAbs).count_eq σ', (cntPerm_flatMap hpΩ valSymsInAbs).count_eq σ']
        simp only [List.flatMap_cons, List.count_append]
        have h1 : (valSymsInAbs { A with entries := pre ++ [e'] ++ suf }).count σ' + (symsInVal v_old).count σ' =
            (valSymsInAbs A).count σ' + (symsInVal w).count σ' := by
          simp only [valSymsInAbs, hes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
          have := heSym σ'; omega
        omega
      rcases hsyms_w σ' with hle | ⟨hnf, hle⟩
      · exact Or.inl (by omega)
      · have hz0 : (Ω.abs.flatMap valSymsInAbs).count σ' = 0 := by
          have := srelWF_allValSyms_count_zero_of_not_containsValSym hnf
          rw [SymState.count_allValSyms_eq] at this; dsimp only [SymState.absCountValSym] at this; rw [← count_flatMap_eq_sum] at this; omega
        exact Or.inr ⟨hnf, by omega⟩
    have hnoMix' : (Ω.updateAbsEntries aid (pre ++ [e'] ++ suf)).NoMixedLoans :=
      srelWF_noMixedLoans_of_sub hwf.noMixedLoans
        (fun ℓ h => h.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (fun h3 => h3.elim (Or.inr ∘ Or.inr ∘ Or.inl)
          (fun h4 => Or.inr (Or.inr (Or.inr (hsub_any _ shrLoansInAbsEntry ℓ (mem_shrLoansInAbsEntry_iff ℓ) (eSL ℓ) h4)))))))
        (fun ℓ h => h.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl)
          (fun h3 => Or.inr (Or.inr (hsub_any _ mutLoansInAbsEntry ℓ (mem_mutLoansInAbsEntry_iff ℓ) (eML ℓ) h3)))))
        (fun ℓ h => h.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl)
          (fun h3 => Or.inr (Or.inr (hsub_any _ mutBorrowsInAbsEntry ℓ (mem_mutBorrowsInAbsEntry_iff ℓ) (eMB ℓ) h3)))))
    exact
      { localsWF := hwf.localsWF, anonsWF := hwf.anonsWF
        absWF := fun B hB => by
          rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
          · exact hAWF.withEntries fun x hx => by
              rw [List.mem_append, List.mem_append, List.mem_singleton] at hx
              rcases hx with (h1 | rfl) | h2
              · exact hAWF.entriesWF x (hes ▸ List.mem_append_left _ (List.mem_append_left _ h1))
              · exact he'WF
              · exact hAWF.entriesWF x (hes ▸ List.mem_append_right _ h2)
          · exact hwf.absWF B (hpΩ.symm.subset (.tail _ hBrem))
        allUniqueAbs := hwf.allUniqueAbs.updateAbsEntries aid _
        parentsWF := hwf.parentsWF.updateAbsEntries aid _
        noMixedLoans := hnoMix'
        staticLoansWF := srelWF_staticLoansWF_of_sub (Pr := fun _ => False) hwf.staticLoansWF hnoMix'
          (fun _ => rfl) (fun _ hr => Or.inl hr) (fun _ _ _ hf => hf)
        uniqueSym := by
          rw [SymState.UniqueSym, nodup_iff_count_le_one]; intro σ'
          rw [SymState.count_allValSyms_eq]
          have huni := (nodup_iff_count_le_one Ω.allValSyms).mp hwf.uniqueSym σ'
          rw [SymState.count_allValSyms_eq] at huni
          simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
          dsimp only [SymState.absCountValSym] at huni ⊢
          rw [← count_flatMap_eq_sum] at huni; rw [← count_flatMap_eq_sum]
          rcases hle_abs_sym σ' with hle | ⟨hnf, hle⟩
          · omega
          · have hz := srelWF_allValSyms_count_zero_of_not_containsValSym hnf
            rw [SymState.count_allValSyms_eq] at hz
            dsimp only [SymState.absCountValSym] at hz; rw [← count_flatMap_eq_sum] at hz
            omega
        uniqueLoanDefs := srelWF_uniqueLoanDefs_of_le hwf.uniqueLoanDefs fun ℓ => by
          rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq]
          have h1 := hflat_eq mutLoansInAbsEntry ℓ (eML ℓ); have h2 := hflat_eq shrLoansInAbsEntry ℓ (eSL ℓ)
          simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
          change List.count ℓ (List.flatMap mutLoansInAbs _) = List.count ℓ (List.flatMap mutLoansInAbs _) at h1
          change List.count ℓ (List.flatMap shrLoansInAbs _) = List.count ℓ (List.flatMap shrLoansInAbs _) at h2
          rw [h1, h2]; exact Nat.le_refl _
        uniqueBorrowMut := srelWF_uniqueBorrowMut_of_le hwf.uniqueBorrowMut fun ℓ => by
          rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
          have h1 := hflat_eq mutBorrowsInAbsEntry ℓ (eMB ℓ)
          simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
          change List.count ℓ (List.flatMap mutBorrowsInAbs _) = List.count ℓ (List.flatMap mutBorrowsInAbs _) at h1
          rw [h1] }

private theorem srelWF_expandEnumAbsEntries_flatMap_eq (σ : SymId) (adtTy : SymTy) (fields : List (SymId × SymTy))
    (g : AbsProjEntry → List Nat)
    (hg0 : ∀ σ_f ty_f R_f isL, g (.projLoans σ_f ty_f R_f) = [] ∧ g (.projBorrows σ_f ty_f R_f) = [] ∧ g (.symProj σ_f ty_f R_f isL) = []) :
    ∀ es, (expandEnumAbsEntries σ adtTy fields es).flatMap g = es.flatMap g
  | [] => rfl
  | e :: es => by
    have ih := srelWF_expandEnumAbsEntries_flatMap_eq σ adtTy fields g hg0 es
    cases e with
    | projLoans _ _ _ =>
      simp only [expandEnumAbsEntries, List.flatMap_cons]
      split
      · rw [List.flatMap_append, ih, List.flatMap_eq_nil_iff.mpr (fun x hx => by
          simp only [List.mem_filterMap] at hx; rcases hx with ⟨⟨_, _⟩, _, htx⟩
          split at htx <;> first | contradiction | (injection htx with hx'; subst hx'; exact (hg0 _ _ _ true).1)), (hg0 _ _ _ true).1]
      · rw [List.flatMap_cons, ih]
    | projBorrows _ _ _ =>
      simp only [expandEnumAbsEntries, List.flatMap_cons]
      split
      · rw [List.flatMap_append, ih, List.flatMap_eq_nil_iff.mpr (fun x hx => by
          simp only [List.mem_filterMap] at hx; rcases hx with ⟨⟨_, _⟩, _, htx⟩
          split at htx <;> first | contradiction | (injection htx with hx'; subst hx'; exact (hg0 _ _ _ true).2.1)), (hg0 _ _ _ true).2.1]
      · rw [List.flatMap_cons, ih]
    | symProj _ _ _ _ =>
      simp only [expandEnumAbsEntries, List.flatMap_cons]
      split
      · rw [List.flatMap_append, ih, List.flatMap_eq_nil_iff.mpr (fun x hx => by
          simp only [List.mem_filterMap] at hx; rcases hx with ⟨⟨_, _⟩, _, htx⟩
          split at htx <;> first | contradiction | (injection htx with hx'; subst hx'; exact (hg0 _ _ _ _).2.2)), (hg0 _ _ _ _).2.2]
      · rw [List.flatMap_cons, ih]
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
      simp only [expandEnumAbsEntries, List.flatMap_cons]; rw [ih]

private theorem srelWF_expandEnumAbsEntries_any (σ : SymId) (adtTy : SymTy) (fields : List (SymId × SymTy))
    (P : AbsProjEntry → Bool)
    (hP : ∀ σ_f ty_f R_f isL, P (.projLoans σ_f ty_f R_f) = false ∧ P (.projBorrows σ_f ty_f R_f) = false ∧ P (.symProj σ_f ty_f R_f isL) = false)
    (es : List AbsProjEntry) (hany : (expandEnumAbsEntries σ adtTy fields es).any P = true) :
    es.any P = true := by
  simp only [List.any_eq_true] at hany ⊢; obtain ⟨x, hx, hPx⟩ := hany
  induction es with
  | nil => simp [expandEnumAbsEntries] at hx
  | cons e es ih =>
    cases e with
    | projLoans _ _ _ =>
      simp only [expandEnumAbsEntries] at hx
      split at hx
      · rcases List.mem_append.mp hx with h1 | h2
        · simp only [List.mem_filterMap] at h1; rcases h1 with ⟨⟨_, _⟩, _, htx⟩
          split at htx <;> first | contradiction | (injection htx with hx'; subst hx'; rw [(hP _ _ _ true).1] at hPx; cases hPx)
        · obtain ⟨y, hy, hPy⟩ := ih h2; exact ⟨y, .tail _ hy, hPy⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨_, .head _, hPx⟩
        · obtain ⟨y, hy, hPy⟩ := ih hx'; exact ⟨y, .tail _ hy, hPy⟩
    | projBorrows _ _ _ =>
      simp only [expandEnumAbsEntries] at hx
      split at hx
      · rcases List.mem_append.mp hx with h1 | h2
        · simp only [List.mem_filterMap] at h1; rcases h1 with ⟨⟨_, _⟩, _, htx⟩
          split at htx <;> first | contradiction | (injection htx with hx'; subst hx'; rw [(hP _ _ _ true).2.1] at hPx; cases hPx)
        · obtain ⟨y, hy, hPy⟩ := ih h2; exact ⟨y, .tail _ hy, hPy⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨_, .head _, hPx⟩
        · obtain ⟨y, hy, hPy⟩ := ih hx'; exact ⟨y, .tail _ hy, hPy⟩
    | symProj _ _ _ _ =>
      simp only [expandEnumAbsEntries] at hx
      split at hx
      · rcases List.mem_append.mp hx with h1 | h2
        · simp only [List.mem_filterMap] at h1; rcases h1 with ⟨⟨_, _⟩, _, htx⟩
          split at htx <;> first | contradiction | (injection htx with hx'; subst hx'; rw [(hP _ _ _ _).2.2] at hPx; cases hPx)
        · obtain ⟨y, hy, hPy⟩ := ih h2; exact ⟨y, .tail _ hy, hPy⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨_, .head _, hPx⟩
        · obtain ⟨y, hy, hPy⟩ := ih hx'; exact ⟨y, .tail _ hy, hPy⟩
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
      simp only [expandEnumAbsEntries] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨_, .head _, hPx⟩
      · obtain ⟨y, hy, hPy⟩ := ih hx'; exact ⟨y, .tail _ hy, hPy⟩

private theorem srelWF_partialStateWF_expandEnumAbs {krate : Crate} {Ω : SymState}
    (hwf : PartialStateWF krate Ω) (σ : SymId) (adtTy : SymTy) (fields : List (SymId × SymTy)) :
    PartialStateWF krate (expandEnumAbs Ω σ adtTy fields) := by
  have hent := srelWF_expandEnumAbsEntries_flatMap_eq σ adtTy fields
  have hmem := srelWF_expandEnumAbsEntries_any σ adtTy fields
  dsimp only [expandEnumAbs]
  refine srelWF_partialStateWF_of_abs_shrink hwf rfl rfl rfl
    (fun B hB => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
      have hAWF := hwf.absWF A hA
      refine hAWF.withEntries fun e he => ?_
      have hrec : ∀ es, (∀ x ∈ es, AbsEntryWF krate x) →
          ∀ x ∈ expandEnumAbsEntries σ adtTy fields es, AbsEntryWF krate x := by
        intro es hes x hx; induction es with
        | nil => simp [expandEnumAbsEntries] at hx
        | cons hd tl ih =>
          cases hd with
          | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
            simp only [expandEnumAbsEntries] at hx
            split at hx
            · rcases List.mem_append.mp hx with h1 | h2
              · simp only [List.mem_filterMap] at h1; rcases h1 with ⟨⟨_, _⟩, _, htx⟩
                split at htx <;> first | contradiction | (rename_i hcond; simp only [Bool.and_eq_true] at hcond; injection htx with hx'; subst hx'; simp [AbsEntryWF, hcond.1])
              · exact ih (fun y hy => hes y (.tail _ hy)) h2
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact hes _ (.head _)
              · exact ih (fun y hy => hes y (.tail _ hy)) hx'
          | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
            simp only [expandEnumAbsEntries] at hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hes _ (.head _)
            · exact ih (fun y hy => hes y (.tail _ hy)) hx'
      exact hrec A.entries hAWF.entriesWF e he)
    (hwf.allUniqueAbs.of_abs_map_id_eq (by simp [List.map_map, Function.comp_def]))
    (hwf.parentsWF.of_map_abs (fun _ => rfl) (fun _ => rfl))
    (fun ℓ ⟨B, hB, hBc⟩ => by
      dsimp only [expandEnumAbs] at hB
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
      exact ⟨A, hA, hmem _ (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩) A.entries (by simpa [RegionAbs.containsLoanShr] using hBc)⟩)
    (fun ℓ ⟨B, hB, hBc⟩ => by
      dsimp only [expandEnumAbs] at hB
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
      exact ⟨A, hA, hmem _ (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩) A.entries (by simpa [RegionAbs.containsLoanMut] using hBc)⟩)
    (fun ℓ ⟨B, hB, hBc⟩ => by
      dsimp only [expandEnumAbs] at hB
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
      exact ⟨A, hA, hmem _ (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩) A.entries (by simpa [RegionAbs.containsBorrowMut] using hBc)⟩)
    (fun σ' => by simp only [List.flatMap_map, valSymsInAbs]; rw [show (Ω.abs.flatMap (fun A => (expandEnumAbsEntries σ adtTy fields A.entries).flatMap valSymsInAbsEntry)) = Ω.abs.flatMap (fun A => A.entries.flatMap valSymsInAbsEntry) from by congr 1; funext A; exact hent valSymsInAbsEntry (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩) A.entries]; exact Nat.le_refl _)
    (fun ℓ => by simp only [List.flatMap_map, mutLoansInAbs]; rw [show (Ω.abs.flatMap (fun A => (expandEnumAbsEntries σ adtTy fields A.entries).flatMap mutLoansInAbsEntry)) = Ω.abs.flatMap (fun A => A.entries.flatMap mutLoansInAbsEntry) from by congr 1; funext A; exact hent mutLoansInAbsEntry (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩) A.entries]; exact Nat.le_refl _)
    (fun ℓ => by simp only [List.flatMap_map, shrLoansInAbs]; rw [show (Ω.abs.flatMap (fun A => (expandEnumAbsEntries σ adtTy fields A.entries).flatMap shrLoansInAbsEntry)) = Ω.abs.flatMap (fun A => A.entries.flatMap shrLoansInAbsEntry) from by congr 1; funext A; exact hent shrLoansInAbsEntry (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩) A.entries]; exact Nat.le_refl _)
    (fun ℓ => by simp only [List.flatMap_map, mutBorrowsInAbs]; rw [show (Ω.abs.flatMap (fun A => (expandEnumAbsEntries σ adtTy fields A.entries).flatMap mutBorrowsInAbsEntry)) = Ω.abs.flatMap (fun A => A.entries.flatMap mutBorrowsInAbsEntry) from by congr 1; funext A; exact hent mutBorrowsInAbsEntry (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩) A.entries]; exact Nat.le_refl _)

theorem PartialStateWF.expandSymEnum {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω : SymState} {t : SymLoanTarget} {tyId : TypeDeclId} {branches : List ExpandEnumBranch}
    (hwf : PartialStateWF krate Ω)
    (hex : ExpandSymEnum krate opaqueAdts Ω t tyId branches) :
    ∀ br ∈ branches, PartialStateWF krate br.state := by
  intro br hbr
  cases hex with
  | @expandSym σ regArgs tyArgs constArgs trArgs td variants _ hread huniq hnonHole _ htd _ _ henum hlen hbranches =>
    obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp hbr
    have hi : i < branches.length := (List.getElem?_eq_some_iff.mp hget).1
    have hi' : i < variants.length := hlen ▸ hi
    obtain ⟨_, hdisc, hflen, hnd, hfresh, _, _, hrep⟩ := hbranches i hi' br hget
    have hshape : variantShapeOk krate tyId i (variants[i]'hi').discriminant.value br.fields.length = true := by
      simp [variantShapeOk, htd, henum, hi', hflen]
    have hw := srelWF_variant_mkSym_props krate tyId i (variants[i]'hi').discriminant.value br.fields hshape
    exact srelWF_partialStateWF_replaceWithVal?_nonTop (isSymB := false) hwf hread huniq hnonHole hrep
      hw.1 hw.2.1 ⟨hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1⟩
      (by rw [hw.2.2.1]; exact hnd) (fun σ' hσ => by
        rw [hw.2.2.1] at hσ; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hσ; exact hfresh p hp)
  | @expandSymB σ regArgs tyArgs constArgs trArgs td variants _ hread huniq hnonHole _ htd _ _ henum _ hlen hbranches =>
    obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp hbr
    have hi : i < branches.length := (List.getElem?_eq_some_iff.mp hget).1
    have hi' : i < variants.length := hlen ▸ hi
    obtain ⟨_, hdisc, hflen, hnd, hfresh, _, Ω_mid, hrep, hst⟩ := hbranches i hi' br hget
    have hshape : variantShapeOk krate tyId i (variants[i]'hi').discriminant.value br.fields.length = true := by
      simp [variantShapeOk, htd, henum, hi', hflen]
    have hw := srelWF_variant_mkSym_props krate tyId i (variants[i]'hi').discriminant.value br.fields hshape
    have hmid := srelWF_partialStateWF_replaceWithVal?_nonTop (isSymB := true) hwf hread huniq hnonHole hrep
      hw.1 hw.2.1 ⟨hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1⟩
      (by rw [hw.2.2.1]; exact hnd) (fun σ' hσ => by
        rw [hw.2.2.1] at hσ; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hσ; exact hfresh p hp)
    rw [hst]
    exact srelWF_partialStateWF_expandEnumAbs hmid σ (.adt tyId regArgs tyArgs constArgs trArgs) br.fields

/-- Alignment side condition required by `ExpandSymEnum.expandSymB` for `CountingWF` preservation:
    1. every projector entry in `Ω.abs` with `e.symId? = some σ` matches `adtTy` up to erased regions
       and draws all of its regions from `adtTy`;
    2. every branch field type introduces only non-erased regions already present in `adtTy`. -/
def ExpandSymBAligned (Ω : SymState) (t : SymLoanTarget) (branches : List ExpandEnumBranch) : Prop :=
  ∀ σ adtTy, t.read? Ω = some (.symB σ adtTy) →
    (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ →
      e.ty?.any (·.eqUpToErasedRegions adtTy) = true ∧ ∀ ρ ∈ e.regions, adtTy.containsRegion ρ = true) ∧
    (∀ br ∈ branches, ∀ p ∈ br.fields, ∀ ρ, ρ ≠ .erased → p.2.containsRegion ρ = true →
      adtTy.containsRegion ρ = true)

private theorem srelWF_countingWF_replaceWithVal?_nonTop_counts {ext : ExtSigEnv}
    {Ω Ω' : SymState} {t : SymLoanTarget} {σ_old : SymId} {ty_old : SymTy} {isSymB : Bool} {w : SymVal}
    (hc : CountingWF ext Ω)
    (hread : t.read? Ω = some (if isSymB then .symB σ_old ty_old else .sym σ_old ty_old))
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : t.isNonTopAbsHole = true)
    (hrep : t.replaceWithVal? Ω w = some Ω')
    (hnoLB : mutLoansInVal w = [] ∧ shrLoansInVal w = [] ∧ mutBorrowsInVal w = [] ∧
      shrBorrowsInVal w = [] ∧ resBorrowsInVal w = []) :
    (∀ ℓ, Ω'.allMutLoans.count ℓ = Ω.allMutLoans.count ℓ) ∧
    (∀ ℓ, Ω'.allMutBorrows.count ℓ = Ω.allMutBorrows.count ℓ) ∧
    (∀ ℓ, Ω'.allShrLoans.count ℓ = Ω.allShrLoans.count ℓ) ∧
    (∀ ℓ, Ω'.allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ) ∧
    (∀ ℓ ∈ ext.shrLoans, ∃ A ∈ Ω'.abs, A.canEnd = false ∧ A.containsBorrowShrRes ℓ = true) ∧
    (∀ ℓ ∈ ext.shrLoans,
      ¬ (∃ x v, Ω'.getLocal? x = some (.live v) ∧ v.containsBorrowShrRes ℓ = true) ∧
      ¬ (∃ u v, Ω'.getAnon? u = some v ∧ v.containsBorrowShrRes ℓ = true) ∧
      ¬ (∃ A ∈ Ω'.abs, A.canEnd = true ∧ A.containsBorrowShrRes ℓ = true)) ∧
    ProjMaskWF Ω' ∧
    (∀ σ' ρ, projLoanRegionCount Ω' σ' ρ = projLoanRegionCount Ω σ' ρ) ∧
    (∀ σ' ρ, ρ ≠ .erased →
      projBorrowRegionCount Ω' σ' ρ + (if isSymB then SymVal.symB σ_old ty_old else .sym σ_old ty_old).countSymBRegion σ' ρ =
      projBorrowRegionCount Ω σ' ρ + w.countSymBRegion σ' ρ) ∧
    (∀ p ∈ ext.projs, ∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ τ R, .projBorrows p.1 τ R ∈ A.entries ∧ p.2 ∈ R) := by
  let v_old := if isSymB then SymVal.symB σ_old ty_old else .sym σ_old ty_old
  have hv_empty : mutLoansInVal v_old = [] ∧ shrLoansInVal v_old = [] ∧ mutBorrowsInVal v_old = [] ∧
      shrBorrowsInVal v_old = [] ∧ resBorrowsInVal v_old = [] := by
    cases isSymB <;> simp [v_old, srelWF_mutLoansInVal_sym, srelWF_shrLoansInVal_sym, srelWF_mutBorrowsInVal_sym,
      srelWF_mutLoansInVal_symB, srelWF_shrLoansInVal_symB, srelWF_mutBorrowsInVal_symB]
    · exact ⟨by rw [shrBorrowsInVal, collectInVal.eq_def], by rw [resBorrowsInVal, collectInVal.eq_def]⟩
    · exact ⟨by rw [shrBorrowsInVal, collectInVal.eq_def], by rw [resBorrowsInVal, collectInVal.eq_def]⟩
  cases t with
  | symHole h =>
    have habs := SymHole.write?_abs_eq hrep; have hstat := SymHole.write?_staticLoans_eq hrep
    have hbal_ml := fun ℓ => cntWrite?_hole_count_bal hread hrep LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl)
      (fun C v => by have h1 := count_mutLoansInVal_plug C v ℓ; have h2 := count_mutLoansInVal_plug C v_old ℓ; dsimp only [v_old] at h2; omega)
    have hbal_mb := fun ℓ => cntWrite?_hole_count_bal hread hrep LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl)
      (fun C v => by have h1 := count_mutBorrowsInVal_plug C v ℓ; have h2 := count_mutBorrowsInVal_plug C v_old ℓ; dsimp only [v_old] at h2; omega)
    have hbal_sl := fun ℓ => cntWrite?_hole_count_bal hread hrep LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
      (fun C v => by have h1 := count_shrLoansInVal_plug C v ℓ; have h2 := count_shrLoansInVal_plug C v_old ℓ; dsimp only [v_old] at h2; omega)
    have hbal_srb := fun ℓ => cntWrite?_hole_count_bal hread hrep (fun s => s.shrBorrows ++ s.resBorrows)
      (fun v => shrBorrowsInVal v ++ resBorrowsInVal v) ℓ (fun _ => rfl) (fun C v => by
        have h1 := count_shrBorrowsInVal_plug C v ℓ; have h2 := count_resBorrowsInVal_plug C v ℓ
        have h3 := count_shrBorrowsInVal_plug C v_old ℓ; have h4 := count_resBorrowsInVal_plug C v_old ℓ
        dsimp only [v_old] at h3 h4; simp only [List.count_append] at *; omega)
    refine ⟨fun ℓ => by have := hbal_ml ℓ; rw [count_allMutLoans_eq, count_allMutLoans_eq, habs]; simp [hnoLB.1, show mutLoansInVal (if isSymB = true then SymVal.symB σ_old ty_old else .sym σ_old ty_old) = [] from hv_empty.1] at this; omega,
      fun ℓ => by have := hbal_mb ℓ; rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, habs]; simp [hnoLB.2.2.1, show mutBorrowsInVal (if isSymB = true then SymVal.symB σ_old ty_old else .sym σ_old ty_old) = [] from hv_empty.2.2.1] at this; omega,
      fun ℓ => by have := hbal_sl ℓ; rw [count_allShrLoans_eq, count_allShrLoans_eq, habs, hstat]; simp [hnoLB.2.1, show shrLoansInVal (if isSymB = true then SymVal.symB σ_old ty_old else .sym σ_old ty_old) = [] from hv_empty.2.1] at this; omega,
      fun ℓ => by have := hbal_srb ℓ; rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq, habs]; simp [hnoLB.2.2.2.1, hnoLB.2.2.2.2, show shrBorrowsInVal (if isSymB = true then SymVal.symB σ_old ty_old else .sym σ_old ty_old) = [] from hv_empty.2.2.2.1, show resBorrowsInVal (if isSymB = true then SymVal.symB σ_old ty_old else .sym σ_old ty_old) = [] from hv_empty.2.2.2.2] at this; omega,
      fun ℓ hl => by simpa [habs] using hc.shrBacked.extShrInNonEndAbs ℓ hl,
      fun ℓ hl => by
        have := hbal_srb ℓ; simp [hnoLB.2.2.2.1, hnoLB.2.2.2.2, show shrBorrowsInVal (if isSymB = true then SymVal.symB σ_old ty_old else .sym σ_old ty_old) = [] from hv_empty.2.2.2.1, show resBorrowsInVal (if isSymB = true then SymVal.symB σ_old ty_old else .sym σ_old ty_old) = [] from hv_empty.2.2.2.2] at this
        have h0 := (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).1
        have h1 := (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).2.1
        exact ⟨(cntLocalShrResCount_eq_zero_iff Ω' ℓ).mp (by omega), (cntAnonShrResCount_eq_zero_iff Ω' ℓ).mp (by omega),
          by simpa [habs] using (hc.shrBacked.extShrNotOutside ℓ hl).2.2⟩,
      fun B hB => hc.projCov.maskWF B (habs ▸ hB),
      fun σ' ρ => by simp [projLoanRegionCount, habs],
      fun σ' ρ _ => by
        have hb := cntWrite?_hole_sum_bal hread hrep (LocalSlot.countSymBRegion σ' ρ) (SymVal.countSymBRegion σ' ρ)
          (fun _ => rfl) (fun C v => by have h1 := SymVal.countSymBRegion_plug σ' ρ C v; have h2 := SymVal.countSymBRegion_plug σ' ρ C v_old; dsimp only [v_old] at h2; omega)
        dsimp only [projBorrowRegionCount]; rw [habs]; omega,
      fun p hp => by simpa [habs] using hc.projCov.extProjInNonEndAbs p hp⟩
  | absHole aid idx C =>
    have hneHole : C ≠ .hole := SymLoanTarget.isNonTopAbsHole_iff.mp hnonHole aid idx C rfl
    obtain ⟨A, e, pre, suf, e', _, hfa, _, hes, _, _, hcases, rfl⟩ := srelWF_absHole_nonTop_decomp hread hneHole hrep
    have hu := huniq aid rfl
    have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hfa
    have hsub : (∀ ℓ, (mutLoansInAbsEntry e').count ℓ = (mutLoansInAbsEntry e).count ℓ) ∧
        (∀ ℓ, (mutBorrowsInAbsEntry e').count ℓ = (mutBorrowsInAbsEntry e).count ℓ) ∧
        (∀ ℓ, (shrLoansInAbsEntry e').count ℓ = (shrLoansInAbsEntry e).count ℓ) ∧
        (∀ ℓ, (shrBorrowsInAbsEntry e').count ℓ = (shrBorrowsInAbsEntry e).count ℓ) ∧
        (∀ ℓ, (resBorrowsInAbsEntry e').count ℓ = (resBorrowsInAbsEntry e).count ℓ) ∧
        (∀ σ' ρ, e'.countProjLoanRegion σ' ρ = e.countProjLoanRegion σ' ρ) ∧
        (∀ σ' ρ, e'.countProjBorrowRegion σ' ρ + v_old.countSymBRegion σ' ρ = e.countProjBorrowRegion σ' ρ + w.countSymBRegion σ' ρ) ∧
        (AbsEntryMaskWF e → AbsEntryMaskWF e') ∧
        (∀ p : SymId × RegionVar, (∃ τ R, e = .projBorrows p.1 τ R ∧ p.2 ∈ R) → False) := by
      have hcPlug : ∀ (C₀ : SymValCtx) (v₀ : SymVal), C₀.extract? v₀ = some v_old →
          (∀ ℓ, (mutLoansInVal (C₀.plug w)).count ℓ = (mutLoansInVal v₀).count ℓ) ∧
          (∀ ℓ, (mutBorrowsInVal (C₀.plug w)).count ℓ = (mutBorrowsInVal v₀).count ℓ) ∧
          (∀ ℓ, (shrLoansInVal (C₀.plug w)).count ℓ = (shrLoansInVal v₀).count ℓ) ∧
          (∀ ℓ, (shrBorrowsInVal (C₀.plug w)).count ℓ = (shrBorrowsInVal v₀).count ℓ) ∧
          (∀ ℓ, (resBorrowsInVal (C₀.plug w)).count ℓ = (resBorrowsInVal v₀).count ℓ) ∧
          ∀ σ' ρ, (C₀.plug w).countSymBRegion σ' ρ + v_old.countSymBRegion σ' ρ =
            v₀.countSymBRegion σ' ρ + w.countSymBRegion σ' ρ := fun C₀ v₀ hex₀ => by
        rw [SymValCtx.extract?_eq_some_iff] at hex₀; subst hex₀
        refine ⟨fun ℓ => by have h1 := count_mutLoansInVal_plug C₀ w ℓ; have h2 := count_mutLoansInVal_plug C₀ v_old ℓ; rw [hnoLB.1] at h1; rw [hv_empty.1] at h2; omega,
          fun ℓ => by have h1 := count_mutBorrowsInVal_plug C₀ w ℓ; have h2 := count_mutBorrowsInVal_plug C₀ v_old ℓ; rw [hnoLB.2.2.1] at h1; rw [hv_empty.2.2.1] at h2; omega,
          fun ℓ => by have h1 := count_shrLoansInVal_plug C₀ w ℓ; have h2 := count_shrLoansInVal_plug C₀ v_old ℓ; rw [hnoLB.2.1] at h1; rw [hv_empty.2.1] at h2; omega,
          fun ℓ => by have h1 := count_shrBorrowsInVal_plug C₀ w ℓ; have h2 := count_shrBorrowsInVal_plug C₀ v_old ℓ; rw [hnoLB.2.2.2.1] at h1; rw [hv_empty.2.2.2.1] at h2; omega,
          fun ℓ => by have h1 := count_resBorrowsInVal_plug C₀ w ℓ; have h2 := count_resBorrowsInVal_plug C₀ v_old ℓ; rw [hnoLB.2.2.2.2] at h1; rw [hv_empty.2.2.2.2] at h2; omega,
          fun σ' ρ => by have h1 := SymVal.countSymBRegion_plug σ' ρ C₀ w; have h2 := SymVal.countSymBRegion_plug σ' ρ C₀ v_old; omega⟩
      rcases hcases with ⟨ℓ₀, v₀, C₀, rfl, rfl, hex₀, rfl⟩ | ⟨ℓ₀, snap₀, C₀, rfl, rfl, hex₀, rfl⟩
      · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcPlug C₀ v₀ hex₀
        exact ⟨c1, fun ℓ => by simp only [mutBorrowsInAbsEntry, List.count_cons, c2 ℓ], c3, c4, c5,
          fun _ _ => rfl, fun σ' ρ => by simp [AbsProjEntry.countProjBorrowRegion, c6 σ' ρ], fun _ => trivial,
          fun _ ⟨_, _, heq, _⟩ => by cases heq⟩
      · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcPlug C₀ snap₀ hex₀
        exact ⟨c1, c2, fun ℓ => by simp only [shrLoansInAbsEntry, List.count_cons, c3 ℓ], c4, c5,
          fun _ _ => rfl, fun σ' ρ => by simp [AbsProjEntry.countProjBorrowRegion, c6 σ' ρ], fun _ => trivial,
          fun _ ⟨_, _, heq, _⟩ => by cases heq⟩
    obtain ⟨c1, c2, c3, c4, c5, cL, cB, hmk, hnotPB⟩ := hsub
    have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa hu
    have hpΩ' := cntPerm_updateAbsEntries_of_findAbs? (pre ++ [e'] ++ suf) hfa hu
    have hflat_eq : ∀ (g : AbsProjEntry → List Nat) (a : Nat), (g e').count a = (g e).count a →
        ((Ω.updateAbsEntries aid (pre ++ [e'] ++ suf)).abs.flatMap (fun B => B.entries.flatMap g)).count a =
        (Ω.abs.flatMap (fun B => B.entries.flatMap g)).count a := fun g a heq => by
      rw [(cntPerm_flatMap hpΩ' (fun B => B.entries.flatMap g)).count_eq a,
        (cntPerm_flatMap hpΩ (fun B => B.entries.flatMap g)).count_eq a]
      simp only [List.flatMap_cons, List.count_append, hes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]; omega
    have hiff_srb : ∀ ℓ, e'.containsBorrowShrRes ℓ = e.containsBorrowShrRes ℓ := fun ℓ => by
      apply Bool.eq_iff_iff.mpr
      simp only [← mem_shrOrResBorrowsInAbsEntry_iff, ← List.count_pos_iff, c4 ℓ, c5 ℓ]
    refine ⟨fun ℓ => by rw [count_allMutLoans_eq, count_allMutLoans_eq]; have := hflat_eq mutLoansInAbsEntry ℓ (c1 ℓ); simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]; change List.count ℓ (List.flatMap mutLoansInAbs _) = List.count ℓ (List.flatMap mutLoansInAbs _) at this; rw [this],
      fun ℓ => by rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]; have := hflat_eq mutBorrowsInAbsEntry ℓ (c2 ℓ); simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]; change List.count ℓ (List.flatMap mutBorrowsInAbs _) = List.count ℓ (List.flatMap mutBorrowsInAbs _) at this; rw [this],
      fun ℓ => by rw [count_allShrLoans_eq, count_allShrLoans_eq]; have := hflat_eq shrLoansInAbsEntry ℓ (c3 ℓ); simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, cntUpdateAbsEntries_staticLoans]; change List.count ℓ (List.flatMap shrLoansInAbs _) = List.count ℓ (List.flatMap shrLoansInAbs _) at this; rw [this],
      fun ℓ => by
        rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq,
          (cntPerm_flatMap hpΩ' (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ,
          (cntPerm_flatMap hpΩ (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ]
        simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, List.flatMap_cons, List.count_append,
          shrBorrowsInAbs, resBorrowsInAbs, hes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, c4 ℓ, c5 ℓ],
      fun ℓ hl => by
        obtain ⟨B, hB, hcan, hcB⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hl
        rcases List.mem_cons.mp (hpΩ.subset hB) with hBA | hBrem
        · rw [hBA] at hcB hcan; refine ⟨{ A with entries := pre ++ [e'] ++ suf }, hpΩ'.symm.subset (.head _), hcan, ?_⟩
          simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true, hes, List.mem_append, List.mem_singleton] at hcB ⊢
          rcases hcB with ⟨x, (h1 | rfl) | h2, hcx⟩
          · exact ⟨x, Or.inl (Or.inl h1), hcx⟩
          · exact ⟨e', Or.inl (Or.inr rfl), (hiff_srb ℓ).symm ▸ hcx⟩
          · exact ⟨x, Or.inr h2, hcx⟩
        · exact ⟨B, hpΩ'.symm.subset (.tail _ hBrem), hcan, hcB⟩,
      fun ℓ hl => ⟨(hc.shrBacked.extShrNotOutside ℓ hl).1, (hc.shrBacked.extShrNotOutside ℓ hl).2.1, fun ⟨B, hB, hcan, hcB⟩ => by
        rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
        · have hcA : A.containsBorrowShrRes ℓ = true := by
            simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true, hes, List.mem_append, List.mem_singleton] at hcB ⊢
            rcases hcB with ⟨x, (h1 | rfl) | h2, hcx⟩
            · exact ⟨x, Or.inl (Or.inl h1), hcx⟩
            · exact ⟨e, Or.inl (Or.inr rfl), (hiff_srb ℓ) ▸ hcx⟩
            · exact ⟨x, Or.inr h2, hcx⟩
          exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨A, hA_mem, hcan, hcA⟩
        · exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨B, hpΩ.symm.subset (.tail _ hBrem), hcan, hcB⟩⟩,
      fun B hB x hx => by
        rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
        · rw [List.mem_append, List.mem_append, List.mem_singleton] at hx
          rcases hx with (h1 | rfl) | h2
          · exact hc.projCov.maskWF A hA_mem x (hes ▸ List.mem_append_left _ (List.mem_append_left _ h1))
          · exact hmk (hc.projCov.maskWF A hA_mem e (hes ▸ by simp))
          · exact hc.projCov.maskWF A hA_mem x (hes ▸ List.mem_append_right _ h2)
        · exact hc.projCov.maskWF B (hpΩ.symm.subset (.tail _ hBrem)) x hx,
      fun σ' ρ => by
        dsimp only [projLoanRegionCount]
        rw [cntPerm_sum_map hpΩ' (RegionAbs.countProjLoanRegion σ' ρ), cntPerm_sum_map hpΩ (RegionAbs.countProjLoanRegion σ' ρ)]
        simp [RegionAbs.countProjLoanRegion, hes, cL σ' ρ],
      fun σ' ρ _ => by
        dsimp only [projBorrowRegionCount]
        rw [cntPerm_sum_map hpΩ' (RegionAbs.countProjBorrowRegion σ' ρ), cntPerm_sum_map hpΩ (RegionAbs.countProjBorrowRegion σ' ρ)]
        simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, List.map_cons, List.sum_cons,
          RegionAbs.countProjBorrowRegion, hes, List.map_append, List.map_nil, List.sum_append, List.sum_nil, Nat.add_zero]
        have := cB σ' ρ; dsimp only [v_old] at this; omega,
      fun p hp => by
        obtain ⟨B, hB, hcan, τ, R, heB, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
        rcases List.mem_cons.mp (hpΩ.subset hB) with hBA | hBrem
        · rw [hBA] at heB hcan; rw [hes] at heB
          simp only [List.mem_append, List.mem_singleton] at heB
          rcases heB with (h1 | rfl) | h2
          · exact ⟨{ A with entries := pre ++ [e'] ++ suf }, hpΩ'.symm.subset (.head _), hcan, τ, R, List.mem_append_left _ (List.mem_append_left _ h1), hpR⟩
          · exact False.elim (hnotPB p ⟨τ, R, rfl, hpR⟩)
          · exact ⟨{ A with entries := pre ++ [e'] ++ suf }, hpΩ'.symm.subset (.head _), hcan, τ, R, List.mem_append_right _ h2, hpR⟩
        · exact ⟨B, hpΩ'.symm.subset (.tail _ hBrem), hcan, τ, R, heB, hpR⟩⟩

private theorem srelWF_read?_symFresh_ne {Ω : SymState} {t : SymLoanTarget} {σ : SymId} {ty : SymTy} {isSymB : Bool}
    (hread : t.read? Ω = some (if isSymB then .symB σ ty else .sym σ ty))
    {σ' : SymId} (hf : Ω.SymFresh σ') : σ' ≠ σ := fun he => by
  subst he; apply hf
  cases t with
  | symHole h =>
    have hc : (if isSymB then SymVal.symB σ' ty else .sym σ' ty).containsSym σ' = true := by
      cases isSymB <;> simp [SymVal.containsSym]
    exact (srelWF_hole_read?_contains_env hread (SymVal.containsSym σ') symsInVal σ'
      (fun _ => mem_symsInVal_iff σ' _) (fun C hx => (mem_symsInVal_plug _ _ _).mpr (Or.inr hx)) hc).elim
      Or.inl (Or.inr ∘ Or.inl)
  | absHole aid idx C =>
    simp only [SymLoanTarget.read?] at hread
    cases hfa : Ω.findAbs? aid <;> simp [hfa] at hread
    rename_i A; cases he : A.entries[idx]? <;> simp [he] at hread
    rename_i e; simp only [Option.bind_eq_some_iff] at hread
    rcases hread with ⟨v_root, hv, hex⟩
    rw [SymValCtx.extract?_eq_some_iff] at hex; subst hex
    have hmem : σ' ∈ symsInVal (C.plug (if isSymB then SymVal.symB σ' ty else .sym σ' ty)) :=
      (mem_symsInVal_plug _ _ _).mpr (Or.inr (by cases isSymB <;> simp [srelWF_symsInVal_sym, srelWF_symsInVal_symB]))
    refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)
    cases e with
    | loanMut _ _ =>
      simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hv
      rw [← hv, symsInVal, collectInVal.eq_def] at hmem; cases hmem
    | borrowMut _ _ =>
      simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hv
      rw [← hv] at hmem; simpa [AbsProjEntry.containsSym, ← mem_symsInVal_iff] using hmem
    | loanShr _ _ =>
      simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hv
      rw [← hv] at hmem; simpa [AbsProjEntry.containsSym, ← mem_symsInVal_iff] using hmem
    | borrowShr _ _ =>
      simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hv
      rw [← hv, symsInVal, collectInVal.eq_def] at hmem; cases hmem
    | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => simp [AbsProjEntry.loanVal?] at hv

private theorem srelWF_sum_map_le_of_mem {α : Type} (f : α → Nat) :
    ∀ (xs : List α) {x : α}, x ∈ xs → f x ≤ (xs.map f).sum
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | htl
    · omega
    · exact Nat.le_trans (srelWF_sum_map_le_of_mem f ys htl) (Nat.le_add_left _ _)

private theorem srelWF_symB_read?_borrow_pos {Ω : SymState} {t : SymLoanTarget} {σ : SymId} {adtTy : SymTy}
    {ρ : RegionVar} (hne : ρ ≠ .erased) (hadt : adtTy.containsRegion ρ = true)
    (hread : t.read? Ω = some (.symB σ adtTy)) :
    (t.insideAbs = false ∧ 1 ≤ ((Ω.locals.toList.map fun p => p.2.countSymBRegion σ ρ).sum +
      (Ω.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum)) ∨
    (∃ (aid : AbsId) (idx : Nat) (A : RegionAbs) (e : AbsProjEntry),
      t.insideAbs = true ∧ t.absId? = some aid ∧ Ω.findAbs? aid = some A ∧ A.entries[idx]? = some e ∧
      1 ≤ e.countProjBorrowRegion σ ρ ∧ ∀ τ R, e ≠ .projBorrows σ τ R) := by
  have h1_sb : (SymVal.symB σ adtTy).countSymBRegion σ ρ = 1 := by
    rw [SymVal.countSymBRegion.eq_def]; simp [hne, hadt]
  have hplug_le : ∀ (C : SymValCtx) (v : SymVal), v.countSymBRegion σ ρ ≤ (C.plug v).countSymBRegion σ ρ := fun C v => by
    have := SymVal.countSymBRegion_plug σ ρ C v; omega
  cases t with
  | symHole h =>
    left; refine ⟨rfl, ?_⟩
    cases h with
    | localHole x C =>
      simp only [SymLoanTarget.read?, SymHole.read?] at hread
      cases hx : Ω.getLocal? x <;> simp only [hx] at hread <;> try contradiction
      rename_i s; cases s <;> simp only at hread <;> try contradiction
      rename_i v_root; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
      have hm := (Ω.getLocal?_eq_some_iff_mem_toList x (.live (C.plug (.symB σ adtTy)))).mp hx
      have hle := srelWF_sum_map_le_of_mem (fun p : LocalId × LocalSlot => p.2.countSymBRegion σ ρ) Ω.locals.toList hm
      have hge := h1_sb ▸ hplug_le C (.symB σ adtTy)
      dsimp only at hle; change 1 ≤ LocalSlot.countSymBRegion σ ρ (.live (C.plug (.symB σ adtTy))) at hge
      omega
    | anonHole u C =>
      simp only [SymLoanTarget.read?, SymHole.read?] at hread
      cases hu : Ω.getAnon? u <;> simp only [hu] at hread <;> try contradiction
      rename_i v_root; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
      have hm := (Ω.getAnon?_eq_some_iff_mem_toList u (C.plug (.symB σ adtTy))).mp hu
      have hle := srelWF_sum_map_le_of_mem (fun p : LLBC.Unnamed × SymVal => p.2.countSymBRegion σ ρ) Ω.anons.toList hm
      have hge := h1_sb ▸ hplug_le C (.symB σ adtTy)
      dsimp only at hle; omega
  | absHole aid idx C =>
    right
    simp only [SymLoanTarget.read?] at hread
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hread <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hread <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hread
    rcases hread with ⟨v_root, hv, hex⟩; rw [SymValCtx.extract?_eq_some_iff] at hex; subst hex
    refine ⟨aid, idx, A, e, rfl, rfl, hfa, he, ?_, fun τ R heq => by cases heq; simp [AbsProjEntry.loanVal?] at hv⟩
    cases e <;> simp only [AbsProjEntry.loanVal?] at hv <;> try contradiction
    · injection hv with hv'; cases C <;> cases hv'
    · injection hv with hv'; have := h1_sb ▸ hplug_le C (.symB σ adtTy); rw [← hv'] at this; simpa [AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion] using this
    · injection hv with hv'; have := h1_sb ▸ hplug_le C (.symB σ adtTy); rw [← hv'] at this; simpa [AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion] using this
    · injection hv with hv'; cases C <;> cases hv'

private theorem srelWF_symB_read?_borrow_facts {ext : ExtSigEnv} {Ω : SymState}
    {t : SymLoanTarget} {σ : SymId} {adtTy : SymTy}
    (hc : CountingWF ext Ω)
    (hread : t.read? Ω = some (.symB σ adtTy))
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → ∀ r ∈ e.regions, adtTy.containsRegion r = true) :
    (∀ p ∈ ext.projs, p.1 ≠ σ) ∧
    (∀ ρ, ρ ≠ .erased → adtTy.containsRegion ρ = true →
      projBorrowRegionCount Ω σ ρ = 1 ∧ projLoanRegionCount Ω σ ρ = 1 ∧ (σ, ρ) ∉ ext.projs) := by
  have hnoExt : ∀ p ∈ ext.projs, p.1 ≠ σ := fun p hp heq => by
    subst heq
    obtain ⟨B, hB, _, τ, R, heB, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
    have hadt : adtTy.containsRegion p.2 = true := halign B hB (.projBorrows p.1 τ R) heB rfl p.2 hpR
    have hne : p.2 ≠ .erased := hc.projCov.extProjNoErased p hp
    have hcons := hc.projCov.conservation p.1 p.2 hne
    have hpos_ext : 1 ≤ ext.projs.count (p.1, p.2) := List.count_pos_iff.mpr hp
    have hge2 : 2 ≤ projBorrowRegionCount Ω p.1 p.2 := by
      rcases srelWF_symB_read?_borrow_pos hne hadt hread with ⟨_, hsum⟩ | ⟨aid, idx, A, e, _, htid, hfa, he, hge, hnePB⟩
      · have hleB := srelWF_sum_map_le_of_mem (RegionAbs.countProjBorrowRegion p.1 p.2) Ω.abs hB
        have hleE := srelWF_sum_map_le_of_mem (AbsProjEntry.countProjBorrowRegion p.1 p.2) B.entries heB
        have h1E : (AbsProjEntry.projBorrows p.1 τ R).countProjBorrowRegion p.1 p.2 = 1 := by
          simp [AbsProjEntry.countProjBorrowRegion, hpR]
        dsimp only [projBorrowRegionCount, RegionAbs.countProjBorrowRegion] at hleB hleE ⊢; omega
      · have h1E : (AbsProjEntry.projBorrows p.1 τ R).countProjBorrowRegion p.1 p.2 = 1 := by
          simp [AbsProjEntry.countProjBorrowRegion, hpR]
        by_cases hid : B.id = aid
        · have hu := huniq aid htid
          have hBA : B = A := by
            have hA := List.mem_of_find?_eq_some hfa
            have hmem : B ∈ Ω.abs := hB
            have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa hu
            rcases List.mem_cons.mp (hpΩ.subset hmem) with rfl | hrem
            · rfl
            · exfalso
              have hf : (Ω.removeAbs aid).abs.countP (fun X => X.id == aid) = 0 := by
                have hc0 := List.Perm.countP_eq (fun X : RegionAbs => X.id == aid) hpΩ
                have hfa' : Ω.abs.find? (fun X => X.id == aid) = some A := hfa
                have hAid : A.id = aid := beq_iff_eq.mp (List.find?_some (p := fun X : RegionAbs => X.id == aid) hfa')
                simp only [List.countP_cons, hAid, beq_self_eq_true, ↓reduceIte] at hc0
                dsimp only [SymState.UniqueAbsAt] at hu; omega
              exact absurd (List.countP_pos_iff (p := fun X : RegionAbs => X.id == aid) |>.mpr ⟨B, hrem, beq_iff_eq.mpr hid⟩) (by omega)
          subst hBA
          obtain ⟨hes, _⟩ := srelWF_list_take_set_eq B.entries idx e e he
          have hmemB := heB; rw [hes] at hmemB
          simp only [List.mem_append, List.mem_singleton] at hmemB
          have hle_sum : 2 ≤ (B.entries.map (AbsProjEntry.countProjBorrowRegion p.1 p.2)).sum := by
            conv => rhs; rw [hes]
            simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
            rcases hmemB with (h1 | heq) | h2
            · have := h1E ▸ srelWF_sum_map_le_of_mem (AbsProjEntry.countProjBorrowRegion p.1 p.2) _ h1; omega
            · exact absurd heq.symm (hnePB τ R)
            · have := h1E ▸ srelWF_sum_map_le_of_mem (AbsProjEntry.countProjBorrowRegion p.1 p.2) _ h2; omega
          have hleB := srelWF_sum_map_le_of_mem (RegionAbs.countProjBorrowRegion p.1 p.2) Ω.abs hB
          dsimp only [projBorrowRegionCount, RegionAbs.countProjBorrowRegion] at hleB ⊢; omega
        · have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid htid)
          have hBrem : B ∈ (Ω.removeAbs aid).abs := by
            rcases List.mem_cons.mp (hpΩ.subset hB) with rfl | hrem
            · exact absurd (beq_iff_eq.mp (List.find?_some (p := fun X : RegionAbs => X.id == aid) hfa)) hid
            · exact hrem
          have hleA := srelWF_sum_map_le_of_mem (AbsProjEntry.countProjBorrowRegion p.1 p.2) A.entries (List.mem_of_getElem? he)
          have hleB := srelWF_sum_map_le_of_mem (AbsProjEntry.countProjBorrowRegion p.1 p.2) B.entries heB
          have hle_rem := srelWF_sum_map_le_of_mem (RegionAbs.countProjBorrowRegion p.1 p.2) (Ω.removeAbs aid).abs hBrem
          have hps := cntPerm_sum_map hpΩ (RegionAbs.countProjBorrowRegion p.1 p.2)
          simp only [List.map_cons, List.sum_cons] at hps
          dsimp only [projBorrowRegionCount, RegionAbs.countProjBorrowRegion] at hleA hleB hle_rem hps ⊢; omega
    dsimp only [ProjRegionConservation] at hcons; omega
  constructor
  · exact hnoExt
  · intro ρ hne hadt
    have hnotMem : (σ, ρ) ∉ ext.projs := fun hm => hnoExt (σ, ρ) hm rfl
    have hge1 : 1 ≤ projBorrowRegionCount Ω σ ρ := by
      rcases srelWF_symB_read?_borrow_pos hne hadt hread with ⟨_, hsum⟩ | ⟨_, _, A, e, _, _, hfa, he, hge, _⟩
      · dsimp only [projBorrowRegionCount]; omega
      · have hleA := srelWF_sum_map_le_of_mem (RegionAbs.countProjBorrowRegion σ ρ) Ω.abs (List.mem_of_find?_eq_some hfa)
        have hleE := srelWF_sum_map_le_of_mem (AbsProjEntry.countProjBorrowRegion σ ρ) A.entries (List.mem_of_getElem? he)
        dsimp only [projBorrowRegionCount, RegionAbs.countProjBorrowRegion] at hleA ⊢; omega
    have hcons := hc.projCov.conservation σ ρ hne
    have hc0 : ext.projs.count (σ, ρ) = 0 := List.count_eq_zero.mpr hnotMem
    dsimp only [ProjRegionConservation] at hcons
    exact ⟨by omega, by omega, hnotMem⟩

private def srelWF_absProjOnlyLoan (σ : SymId) (ρ : RegionVar) : AbsProjEntry → Nat
  | .projLoans s _ R | .symProj s _ R true => if s == σ && ρ ∈ R then 1 else 0
  | _ => 0

private def srelWF_absProjOnlyBorrow (σ : SymId) (ρ : RegionVar) : AbsProjEntry → Nat
  | .projBorrows s _ R | .symProj s _ R false => if s == σ && ρ ∈ R then 1 else 0
  | _ => 0

private theorem srelWF_absProjOnlyLoan_eq (σ : SymId) (ρ : RegionVar) (e : AbsProjEntry) :
    srelWF_absProjOnlyLoan σ ρ e = e.countProjLoanRegion σ ρ := by
  cases e with
  | projLoans _ _ _ => simp [srelWF_absProjOnlyLoan, AbsProjEntry.countProjLoanRegion]
  | symProj _ _ _ il => cases il <;> simp [srelWF_absProjOnlyLoan, AbsProjEntry.countProjLoanRegion]
  | _ => simp [srelWF_absProjOnlyLoan, AbsProjEntry.countProjLoanRegion]

private theorem srelWF_absProjOnlyBorrow_le (σ : SymId) (ρ : RegionVar) (e : AbsProjEntry) :
    srelWF_absProjOnlyBorrow σ ρ e ≤ e.countProjBorrowRegion σ ρ := by
  cases e with
  | projBorrows _ _ _ => simp [srelWF_absProjOnlyBorrow, AbsProjEntry.countProjBorrowRegion]
  | symProj _ _ _ il => cases il <;> simp [srelWF_absProjOnlyBorrow, AbsProjEntry.countProjBorrowRegion]
  | _ => simp [srelWF_absProjOnlyBorrow]

private theorem srelWF_sum_fields_split (xs : List (SymId × SymTy)) (P : SymId × SymTy → Bool) (a b : Nat) :
    (xs.map fun p => if P p = true then a else 0).sum + (xs.map fun p => if P p = true then b else 0).sum =
    (xs.map fun p => if P p = true then a + b else 0).sum := by
  induction xs with | nil => simp | cons p fs ih =>
  simp only [List.map_cons, List.sum_cons]; cases P p <;> (simp [← ih]; try omega)

private theorem srelWF_sum_fields_nodup (P : SymTy → Bool) (c : Nat) :
    ∀ (fs : List (SymId × SymTy)), (fs.map Prod.fst).Nodup → ∀ σ_f ty_f, (σ_f, ty_f) ∈ fs →
      (fs.map fun p => if σ_f = p.1 ∧ P p.2 = true then c else 0).sum = if P ty_f = true then c else 0
  | [], _, _, _, h => by cases h
  | (s, t) :: fs, hnd, σ_f, ty_f, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hm with heq | htl
    · rcases heq with ⟨rfl, rfl⟩
      have h0 : (fs.map fun p => if s = p.1 ∧ P p.2 = true then c else 0).sum = 0 := by
        have hn := hnd.1; clear hnd hm; induction fs with | nil => simp | cons q qs ih =>
        simp only [List.map_cons, List.mem_cons, not_or] at hn; simp [hn.1, ih hn.2]
      simp [h0]
    · have hne : σ_f ≠ s := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨(σ_f, ty_f), htl, rfl⟩)
      simp [hne, srelWF_sum_fields_nodup P c fs hnd.2 σ_f ty_f htl]

private theorem srelWF_sum_fields_not_mem (P : SymTy → Bool) (c : Nat) :
    ∀ (fs : List (SymId × SymTy)) (σ' : SymId), σ' ∉ fs.map Prod.fst →
      (fs.map fun p => if σ' = p.1 ∧ P p.2 = true then c else 0).sum = 0
  | [], _, _ => rfl
  | (s, t) :: fs, σ', hn => by
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    simp [hn.1, srelWF_sum_fields_not_mem P c fs σ' hn.2]

private def srelWF_countProjSide (isLoan : Bool) (σ' : SymId) (ρ : RegionVar) (e : AbsProjEntry) : Nat :=
  if isLoan then e.countProjLoanRegion σ' ρ else e.countProjBorrowRegion σ' ρ

private def srelWF_absProjOnlySide (isLoan : Bool) (σ : SymId) (ρ : RegionVar) (e : AbsProjEntry) : Nat :=
  if isLoan then srelWF_absProjOnlyLoan σ ρ e else srelWF_absProjOnlyBorrow σ ρ e

private theorem srelWF_expandEnumAbsEntries_sums_side (isLoan : Bool)
    (σ : SymId) (adtTy : SymTy) (fields : List (SymId × SymTy))
    (hnotMem : σ ∉ fields.map Prod.fst) :
    ∀ (es : List AbsProjEntry),
      (∀ e ∈ es, e.symId? = some σ → e.ty?.any (·.eqUpToErasedRegions adtTy) = true) →
      ∀ (σ' : SymId) (ρ : RegionVar),
      ((expandEnumAbsEntries σ adtTy fields es).map (srelWF_countProjSide isLoan σ' ρ)).sum +
        (if σ' = σ then (es.map (srelWF_absProjOnlySide isLoan σ ρ)).sum else 0) =
      (es.map (srelWF_countProjSide isLoan σ' ρ)).sum +
        (if σ' = σ then 0 else
          (fields.map fun p =>
            if σ' = p.1 ∧ p.2.hasBorrows = true ∧ p.2.containsRegion ρ = true then
              (es.map (srelWF_absProjOnlySide isLoan σ ρ)).sum
            else 0).sum) := by
  have hfields : ∀ (R : List RegionVar) (matchSide : Bool)
      (mk : SymId → SymTy → List RegionVar → AbsProjEntry) (σ' : SymId) (ρ : RegionVar),
      (∀ s t Rf, srelWF_countProjSide isLoan σ' ρ (mk s t Rf) =
        if matchSide = true ∧ s = σ' ∧ ρ ∈ Rf then 1 else 0) →
      ((fields.filterMap fun (σ_f, ty_f) =>
        let R_f := R.filter (ty_f.containsRegion ·)
        if ty_f.hasBorrows && !R_f.isEmpty then some (mk σ_f ty_f R_f) else none).map
        (srelWF_countProjSide isLoan σ' ρ)).sum =
      if matchSide = true then
        (fields.map fun p =>
          if σ' = p.1 ∧ p.2.hasBorrows = true ∧ p.2.containsRegion ρ = true then
            (if ρ ∈ R then 1 else 0)
          else 0).sum
      else 0 := fun R matchSide mk σ' ρ hmk => by
    induction fields with
    | nil => simp
    | cons p fs ih =>
      rcases p with ⟨σ_f, ty_f⟩
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      by_cases hcond : (ty_f.hasBorrows && !(R.filter (ty_f.containsRegion ·)).isEmpty) = true
      · simp only [hcond, ↓reduceIte, List.map_cons, List.sum_cons, hmk, List.mem_filter]
        rw [ih (fun hm => hnotMem (.tail _ hm))]
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcond
        cases matchSide
        · simp
        · by_cases hs : σ' = σ_f
          · subst hs; by_cases htr : ty_f.containsRegion ρ = true <;> by_cases hρ : ρ ∈ R <;> simp [htr, hρ, hcond.1]
          · by_cases htr : ty_f.containsRegion ρ = true <;> by_cases hρ : ρ ∈ R <;> simp [hs, Ne.symm hs, htr, hρ, hcond.1]
      · have hf : (ty_f.hasBorrows && !(R.filter (ty_f.containsRegion ·)).isEmpty) = false := Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rw [ih (fun hm => hnotMem (.tail _ hm))]
        have hnot : ¬ (ty_f.hasBorrows = true ∧ ty_f.containsRegion ρ = true ∧ ρ ∈ R) := by
          rintro ⟨hb, htr, hρ⟩
          have hne : (R.filter (ty_f.containsRegion ·)).isEmpty = false := by
            cases he : (R.filter (ty_f.containsRegion ·)).isEmpty with | false => rfl | true =>
            simp only [List.isEmpty_iff, List.filter_eq_nil_iff, Bool.not_eq_true] at he; rw [he ρ hρ] at htr; cases htr
          simp [hb, hne] at hf
        cases matchSide <;> by_cases hs : σ' = σ_f <;> by_cases hb : ty_f.hasBorrows = true <;>
          by_cases htr : ty_f.containsRegion ρ = true <;> by_cases hρ : ρ ∈ R <;> simp_all
  have hstep_match : ∀ (σ₀ : SymId) (R₀ : List RegionVar) (matchSide : Bool)
      (mk : SymId → SymTy → List RegionVar → AbsProjEntry) (e_hd : AbsProjEntry)
      (es : List AbsProjEntry) (σ' : SymId) (ρ : RegionVar),
      σ₀ ∉ fields.map Prod.fst →
      (∀ s t Rf, srelWF_countProjSide isLoan σ' ρ (mk s t Rf) = if matchSide = true ∧ s = σ' ∧ ρ ∈ Rf then 1 else 0) →
      srelWF_countProjSide isLoan σ' ρ e_hd = (if matchSide = true ∧ σ₀ = σ' ∧ ρ ∈ R₀ then 1 else 0) →
      srelWF_absProjOnlySide isLoan σ₀ ρ e_hd = (if matchSide = true ∧ ρ ∈ R₀ then 1 else 0) →
      (((expandEnumAbsEntries σ₀ adtTy fields es).map (srelWF_countProjSide isLoan σ' ρ)).sum +
          (if σ' = σ₀ then (es.map (srelWF_absProjOnlySide isLoan σ₀ ρ)).sum else 0) =
        (es.map (srelWF_countProjSide isLoan σ' ρ)).sum +
          (if σ' = σ₀ then 0 else
            (fields.map fun p =>
              if σ' = p.1 ∧ p.2.hasBorrows = true ∧ p.2.containsRegion ρ = true then
                (es.map (srelWF_absProjOnlySide isLoan σ₀ ρ)).sum else 0).sum)) →
      ((fields.filterMap fun (σ_f, ty_f) => let R_f := R₀.filter (ty_f.containsRegion ·)
          if ty_f.hasBorrows && !R_f.isEmpty then some (mk σ_f ty_f R_f) else none).map
          (srelWF_countProjSide isLoan σ' ρ)).sum +
        ((expandEnumAbsEntries σ₀ adtTy fields es).map (srelWF_countProjSide isLoan σ' ρ)).sum +
        (if σ' = σ₀ then srelWF_absProjOnlySide isLoan σ₀ ρ e_hd + (es.map (srelWF_absProjOnlySide isLoan σ₀ ρ)).sum else 0) =
      srelWF_countProjSide isLoan σ' ρ e_hd + (es.map (srelWF_countProjSide isLoan σ' ρ)).sum +
        (if σ' = σ₀ then 0 else
          (fields.map fun p =>
            if σ' = p.1 ∧ p.2.hasBorrows = true ∧ p.2.containsRegion ρ = true then
              srelWF_absProjOnlySide isLoan σ₀ ρ e_hd + (es.map (srelWF_absProjOnlySide isLoan σ₀ ρ)).sum else 0).sum) := by
    intro σ₀ R₀ matchSide mk e_hd es σ' ρ hnot₀ hmk he_c he_o ih
    rw [hfields R₀ matchSide mk σ' ρ hmk, he_c, he_o]
    cases matchSide
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte, Nat.zero_add] at ih ⊢
      by_cases hσ : σ' = σ₀ <;> simp [hσ] at ih ⊢ <;> omega
    · simp only [↓reduceIte]
      simp only [true_and]
      by_cases hσ : σ' = σ₀
      · subst hσ
        have hz := srelWF_sum_fields_not_mem (fun ty => ty.hasBorrows && ty.containsRegion ρ) (if ρ ∈ R₀ then 1 else 0) fields σ' hnot₀
        simp only [Bool.and_eq_true] at hz; simp [hz] at ih ⊢; omega
      · simp only [hσ, Ne.symm hσ, ↓reduceIte, Nat.add_zero, false_and] at ih ⊢
        have hs := srelWF_sum_fields_split fields (fun p => decide (σ' = p.1) && p.2.hasBorrows && p.2.containsRegion ρ)
          (if ρ ∈ R₀ then 1 else 0) (es.map (srelWF_absProjOnlySide isLoan σ₀ ρ)).sum
        have hc : ∀ c, (fields.map fun p => if (decide (σ' = p.1) && p.2.hasBorrows && p.2.containsRegion ρ) = true then c else 0) =
            fields.map fun p => if σ' = p.1 ∧ p.2.hasBorrows = true ∧ p.2.containsRegion ρ = true then c else 0 := fun c =>
          List.map_congr_left fun p _ => by simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
        rw [hc, hc, hc] at hs; omega
  intro es hes σ' ρ
  induction es with
  | nil => simp [expandEnumAbsEntries, srelWF_sum_const_zero]
  | cons e es ih =>
    have ih' := ih (fun x hx => hes x (.tail _ hx))
    have hhead : e.symId? = some σ → e.ty?.any (·.eqUpToErasedRegions adtTy) = true := hes e (.head _)
    cases e with
    | projLoans σ₀ ty₀ R₀ =>
      simp only [expandEnumAbsEntries, List.map_cons, List.sum_cons]
      by_cases hs0 : σ₀ = σ
      · subst hs0; have heq := hhead rfl; simp only [AbsProjEntry.ty?, Option.any_some] at heq
        simp only [beq_self_eq_true, Bool.true_and, heq, ↓reduceIte, List.map_append, List.sum_append]
        exact hstep_match σ₀ R₀ isLoan AbsProjEntry.projLoans (.projLoans σ₀ ty₀ R₀) es σ' ρ hnotMem
          (fun s t Rf => by cases isLoan <;> simp [srelWF_countProjSide, AbsProjEntry.countProjLoanRegion, AbsProjEntry.countProjBorrowRegion])
          (by cases isLoan <;> simp [srelWF_countProjSide, AbsProjEntry.countProjLoanRegion, AbsProjEntry.countProjBorrowRegion])
          (by cases isLoan <;> simp [srelWF_absProjOnlySide, srelWF_absProjOnlyLoan, srelWF_absProjOnlyBorrow]) ih'
      · simp only [beq_false_of_ne hs0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
        have h1 : srelWF_absProjOnlySide isLoan σ ρ (.projLoans σ₀ ty₀ R₀) = 0 := by
          cases isLoan <;> simp [srelWF_absProjOnlySide, srelWF_absProjOnlyLoan, srelWF_absProjOnlyBorrow, beq_false_of_ne hs0]
        rw [h1]; by_cases hσ : σ' = σ <;> simp [hσ] at ih' ⊢ <;> omega
    | projBorrows σ₀ ty₀ R₀ =>
      simp only [expandEnumAbsEntries, List.map_cons, List.sum_cons]
      by_cases hs0 : σ₀ = σ
      · subst hs0; have heq := hhead rfl; simp only [AbsProjEntry.ty?, Option.any_some] at heq
        simp only [beq_self_eq_true, Bool.true_and, heq, ↓reduceIte, List.map_append, List.sum_append]
        exact hstep_match σ₀ R₀ (!isLoan) AbsProjEntry.projBorrows (.projBorrows σ₀ ty₀ R₀) es σ' ρ hnotMem
          (fun s t Rf => by cases isLoan <;> simp [srelWF_countProjSide, AbsProjEntry.countProjLoanRegion, AbsProjEntry.countProjBorrowRegion])
          (by cases isLoan <;> simp [srelWF_countProjSide, AbsProjEntry.countProjLoanRegion, AbsProjEntry.countProjBorrowRegion])
          (by cases isLoan <;> simp [srelWF_absProjOnlySide, srelWF_absProjOnlyLoan, srelWF_absProjOnlyBorrow]) ih'
      · simp only [beq_false_of_ne hs0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
        have h1 : srelWF_absProjOnlySide isLoan σ ρ (.projBorrows σ₀ ty₀ R₀) = 0 := by
          cases isLoan <;> simp [srelWF_absProjOnlySide, srelWF_absProjOnlyLoan, srelWF_absProjOnlyBorrow, beq_false_of_ne hs0]
        rw [h1]; by_cases hσ : σ' = σ <;> simp [hσ] at ih' ⊢ <;> omega
    | symProj σ₀ ty₀ R₀ isL =>
      simp only [expandEnumAbsEntries, List.map_cons, List.sum_cons]
      by_cases hs0 : σ₀ = σ
      · subst hs0; have heq := hhead rfl; simp only [AbsProjEntry.ty?, Option.any_some] at heq
        simp only [beq_self_eq_true, Bool.true_and, heq, ↓reduceIte, List.map_append, List.sum_append]
        exact hstep_match σ₀ R₀ (isL == isLoan) (fun s t Rf => .symProj s t Rf isL) (.symProj σ₀ ty₀ R₀ isL) es σ' ρ hnotMem
          (fun s t Rf => by cases isLoan <;> cases isL <;> simp [srelWF_countProjSide, AbsProjEntry.countProjLoanRegion, AbsProjEntry.countProjBorrowRegion])
          (by cases isLoan <;> cases isL <;> simp [srelWF_countProjSide, AbsProjEntry.countProjLoanRegion, AbsProjEntry.countProjBorrowRegion])
          (by cases isLoan <;> cases isL <;> simp [srelWF_absProjOnlySide, srelWF_absProjOnlyLoan, srelWF_absProjOnlyBorrow]) ih'
      · simp only [beq_false_of_ne hs0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
        have h1 : srelWF_absProjOnlySide isLoan σ ρ (.symProj σ₀ ty₀ R₀ isL) = 0 := by
          cases isLoan <;> cases isL <;> simp [srelWF_absProjOnlySide, srelWF_absProjOnlyLoan, srelWF_absProjOnlyBorrow, beq_false_of_ne hs0]
        rw [h1]; by_cases hσ : σ' = σ <;> simp [hσ] at ih' ⊢ <;> omega
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
      simp only [expandEnumAbsEntries, List.map_cons, List.sum_cons]
      cases isLoan <;>
        simp [srelWF_countProjSide, srelWF_absProjOnlySide, srelWF_absProjOnlyLoan, srelWF_absProjOnlyBorrow,
          AbsProjEntry.countProjLoanRegion, AbsProjEntry.countProjBorrowRegion] <;>
        (by_cases hσ : σ' = σ <;> simp [hσ] at ih' ⊢ <;> omega)

private theorem srelWF_expandEnumAbsEntries_sums (σ : SymId) (adtTy : SymTy) (fields : List (SymId × SymTy))
    (hnotMem : σ ∉ fields.map Prod.fst) :
    ∀ (es : List AbsProjEntry),
      (∀ e ∈ es, e.symId? = some σ → e.ty?.any (·.eqUpToErasedRegions adtTy) = true) →
      ∀ (σ' : SymId) (ρ : RegionVar),
      ((expandEnumAbsEntries σ adtTy fields es).map (AbsProjEntry.countProjLoanRegion σ' ρ)).sum +
        (if σ' = σ then (es.map (srelWF_absProjOnlyLoan σ ρ)).sum else 0) =
        (es.map (AbsProjEntry.countProjLoanRegion σ' ρ)).sum +
          (if σ' = σ then 0 else
            (fields.map fun p =>
              if σ' = p.1 ∧ p.2.hasBorrows = true ∧ p.2.containsRegion ρ = true then
                (es.map (srelWF_absProjOnlyLoan σ ρ)).sum
              else 0).sum) ∧
      ((expandEnumAbsEntries σ adtTy fields es).map (AbsProjEntry.countProjBorrowRegion σ' ρ)).sum +
        (if σ' = σ then (es.map (srelWF_absProjOnlyBorrow σ ρ)).sum else 0) =
        (es.map (AbsProjEntry.countProjBorrowRegion σ' ρ)).sum +
          (if σ' = σ then 0 else
            (fields.map fun p =>
              if σ' = p.1 ∧ p.2.hasBorrows = true ∧ p.2.containsRegion ρ = true then
                (es.map (srelWF_absProjOnlyBorrow σ ρ)).sum
              else 0).sum) := fun es hes σ' ρ => by
  have h1 := srelWF_expandEnumAbsEntries_sums_side true σ adtTy fields hnotMem es hes σ' ρ
  have h2 := srelWF_expandEnumAbsEntries_sums_side false σ adtTy fields hnotMem es hes σ' ρ
  rw [show srelWF_countProjSide true σ' ρ = AbsProjEntry.countProjLoanRegion σ' ρ from funext fun _ => rfl,
    show srelWF_absProjOnlySide true σ ρ = srelWF_absProjOnlyLoan σ ρ from funext fun _ => rfl] at h1
  rw [show srelWF_countProjSide false σ' ρ = AbsProjEntry.countProjBorrowRegion σ' ρ from funext fun _ => rfl,
    show srelWF_absProjOnlySide false σ ρ = srelWF_absProjOnlyBorrow σ ρ from funext fun _ => rfl] at h2
  exact ⟨h1, h2⟩

private theorem srelWF_expandEnumAbs_sums (σ : SymId) (adtTy : SymTy) (fields : List (SymId × SymTy))
    (hnotMem : σ ∉ fields.map Prod.fst) :
    ∀ (As : List RegionAbs),
      (∀ A ∈ As, ∀ e ∈ A.entries, e.symId? = some σ → e.ty?.any (·.eqUpToErasedRegions adtTy) = true) →
      ∀ (σ' : SymId) (ρ : RegionVar),
      ((As.map fun A => RegionAbs.countProjLoanRegion σ' ρ
          { A with entries := expandEnumAbsEntries σ adtTy fields A.entries }).sum +
        (if σ' = σ then (As.map fun A => (A.entries.map (srelWF_absProjOnlyLoan σ ρ)).sum).sum else 0) =
        (As.map (RegionAbs.countProjLoanRegion σ' ρ)).sum +
          (if σ' = σ then 0 else
            (fields.map fun p =>
              if σ' = p.1 ∧ p.2.hasBorrows = true ∧ p.2.containsRegion ρ = true then
                (As.map fun A => (A.entries.map (srelWF_absProjOnlyLoan σ ρ)).sum).sum
              else 0).sum)) ∧
      ((As.map fun A => RegionAbs.countProjBorrowRegion σ' ρ
          { A with entries := expandEnumAbsEntries σ adtTy fields A.entries }).sum +
        (if σ' = σ then (As.map fun A => (A.entries.map (srelWF_absProjOnlyBorrow σ ρ)).sum).sum else 0) =
        (As.map (RegionAbs.countProjBorrowRegion σ' ρ)).sum +
          (if σ' = σ then 0 else
            (fields.map fun p =>
              if σ' = p.1 ∧ p.2.hasBorrows = true ∧ p.2.containsRegion ρ = true then
                (As.map fun A => (A.entries.map (srelWF_absProjOnlyBorrow σ ρ)).sum).sum
              else 0).sum)) := by
  intro As hAs σ' ρ
  induction As with
  | nil => simp [srelWF_sum_const_zero]
  | cons A As ih =>
    obtain ⟨ihL, ihB⟩ := ih (fun B hB => hAs B (.tail _ hB))
    obtain ⟨hA_L, hA_B⟩ := srelWF_expandEnumAbsEntries_sums σ adtTy fields hnotMem A.entries (hAs A (.head _)) σ' ρ
    simp only [List.map_cons, List.sum_cons, RegionAbs.countProjLoanRegion, RegionAbs.countProjBorrowRegion] at hA_L hA_B ihL ihB ⊢
    by_cases hσ : σ' = σ
    · simp only [hσ, ↓reduceIte] at hA_L hA_B ihL ihB ⊢; exact ⟨by omega, by omega⟩
    · simp only [hσ, ↓reduceIte, Nat.add_zero] at hA_L hA_B ihL ihB ⊢
      have hsL := srelWF_sum_fields_split fields (fun p => decide (σ' = p.1) && p.2.hasBorrows && p.2.containsRegion ρ)
        (A.entries.map (srelWF_absProjOnlyLoan σ ρ)).sum (As.map fun B => (B.entries.map (srelWF_absProjOnlyLoan σ ρ)).sum).sum
      have hsB := srelWF_sum_fields_split fields (fun p => decide (σ' = p.1) && p.2.hasBorrows && p.2.containsRegion ρ)
        (A.entries.map (srelWF_absProjOnlyBorrow σ ρ)).sum (As.map fun B => (B.entries.map (srelWF_absProjOnlyBorrow σ ρ)).sum).sum
      have hcongr : ∀ c, (fields.map fun p => if (decide (σ' = p.1) && p.2.hasBorrows && p.2.containsRegion ρ) = true then c else 0) =
          fields.map fun p => if σ' = p.1 ∧ p.2.hasBorrows = true ∧ p.2.containsRegion ρ = true then c else 0 := fun c =>
        List.map_congr_left fun p _ => by simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      rw [hcongr, hcongr, hcongr] at hsL hsB
      exact ⟨by omega, by omega⟩

theorem CountingWF.expandSymEnum {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {t : SymLoanTarget} {tyId : TypeDeclId} {branches : List ExpandEnumBranch}
    (hc : CountingWF ext Ω)
    (hex : ExpandSymEnum krate opaqueAdts Ω t tyId branches)
    (halign : ExpandSymBAligned Ω t branches) :
    ∀ br ∈ branches, CountingWF ext br.state := by
  intro br hbr
  cases hex with
  | @expandSym σ regArgs tyArgs constArgs trArgs td variants _ hread huniq hnonHole _ htd _ _ henum hlen hbranches =>
    obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp hbr
    have hi : i < branches.length := (List.getElem?_eq_some_iff.mp hget).1
    have hi' : i < variants.length := hlen ▸ hi
    obtain ⟨_, _, hflen, _, _, _, hnoBor, hrep⟩ := hbranches i hi' br hget
    have hshape : variantShapeOk krate tyId i (variants[i]'hi').discriminant.value br.fields.length = true := by
      simp [variantShapeOk, htd, henum, hi', hflen]
    have hw := srelWF_variant_mkSym_props krate tyId i (variants[i]'hi').discriminant.value br.fields hshape
    have hsb0 : ∀ σ' ρ, (SymVal.variant tyId i (variants[i]'hi').discriminant.value
        (br.fields.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f)).countSymBRegion σ' ρ = 0 := fun σ' ρ => by
      rw [hw.2.2.2.2.2.2.2.2 σ' ρ]
      have h0 : ∀ xs : List (SymId × SymTy), (∀ p ∈ xs, p.2.hasBorrows = false) →
          (xs.map fun (σ_f, ty_f) =>
            if σ' = σ_f ∧ ρ ≠ .erased ∧ ty_f.hasBorrows = true ∧ ty_f.containsRegion ρ = true then 1 else 0).sum = 0 := by
        intro xs hxs; induction xs with | nil => simp | cons x xs ih => simp [hxs x (.head _), ih (fun y hy => hxs y (.tail _ hy))]
      exact h0 br.fields hnoBor
    have hcnts := srelWF_countingWF_replaceWithVal?_nonTop_counts (isSymB := false) hc hread huniq hnonHole hrep
      ⟨hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1⟩
    exact
      { shrBacked :=
          { extShrNodup := hc.shrBacked.extShrNodup
            extShrDisjMut := fun ℓ hl hm => hc.shrBacked.extShrDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp (hcnts.1 ℓ ▸ List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mpr hm))))
            extShrDisjShr := fun ℓ hl hs => hc.shrBacked.extShrDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp (hcnts.2.2.1 ℓ ▸ List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mpr hs))))
            extShrInNonEndAbs := hcnts.2.2.2.2.1
            extShrNotOutside := hcnts.2.2.2.2.2.1
            backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans _).mpr fun ℓ hpos => by
              rw [hcnts.2.2.1 ℓ]; rw [hcnts.2.2.2.1 ℓ] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos }
        mutCons :=
          { extNodup := hc.mutCons.extNodup
            extDisjMut := fun ℓ hl hm => hc.mutCons.extDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp (hcnts.1 ℓ ▸ List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mpr hm))))
            extDisjShr := fun ℓ hl hs => hc.mutCons.extDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp (hcnts.2.2.1 ℓ ▸ List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mpr hs))))
            countEq := fun ℓ => by dsimp only [mutBorrowCount, mutLoanCount]; rw [hcnts.2.1 ℓ, hcnts.1 ℓ]; exact hc.mutCons.countEq ℓ
            loanCountLe := fun ℓ => by dsimp only [mutLoanCount]; rw [hcnts.1 ℓ]; exact hc.mutCons.loanCountLe ℓ }
        projCov :=
          { maskWF := hcnts.2.2.2.2.2.2.1
            extProjNodup := hc.projCov.extProjNodup
            extProjNoErased := hc.projCov.extProjNoErased
            extProjDisjLoan := fun p hp => by rw [hcnts.2.2.2.2.2.2.2.1 p.1 p.2]; exact hc.projCov.extProjDisjLoan p hp
            extProjInNonEndAbs := hcnts.2.2.2.2.2.2.2.2.2
            conservation := fun σ' ρ hne => by
              have hb := hcnts.2.2.2.2.2.2.2.2.1 σ' ρ hne
              simp only [Bool.false_eq_true, ↓reduceIte] at hb
              rw [hsb0 σ' ρ, show (SymVal.sym σ _).countSymBRegion σ' ρ = 0 from by simp [SymVal.countSymBRegion]] at hb
              dsimp only [ProjRegionConservation]
              rw [hcnts.2.2.2.2.2.2.2.1 σ' ρ, show projBorrowRegionCount br.state σ' ρ = projBorrowRegionCount Ω σ' ρ from by omega]
              exact hc.projCov.conservation σ' ρ hne }
        extMutShrDisj := hc.extMutShrDisj }
  | @expandSymB σ regArgs tyArgs constArgs trArgs td variants _ hread huniq hnonHole _ htd _ _ henum _ hlen hbranches =>
    obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp hbr
    have hi : i < branches.length := (List.getElem?_eq_some_iff.mp hget).1
    have hi' : i < variants.length := hlen ▸ hi
    obtain ⟨_, _, hflen, hnd, hfresh, _, Ω_mid, hrep, hst⟩ := hbranches i hi' br hget
    let adtTy := SymTy.adt tyId regArgs tyArgs constArgs trArgs
    have ⟨halignA, halignBr⟩ := halign σ adtTy hread
    have hshape : variantShapeOk krate tyId i (variants[i]'hi').discriminant.value br.fields.length = true := by
      simp [variantShapeOk, htd, henum, hi', hflen]
    have hw := srelWF_variant_mkSym_props krate tyId i (variants[i]'hi').discriminant.value br.fields hshape
    have hcnts := srelWF_countingWF_replaceWithVal?_nonTop_counts (isSymB := true) hc hread huniq hnonHole hrep
      ⟨hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1⟩
    have hnotMem : σ ∉ br.fields.map Prod.fst := fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact srelWF_read?_symFresh_ne (isSymB := true) hread (hfresh p hp) rfl
    have halign_mid : ∀ A ∈ Ω_mid.abs, ∀ e ∈ A.entries, e.symId? = some σ →
        e.ty?.any (·.eqUpToErasedRegions adtTy) = true ∧ ∀ r ∈ e.regions, adtTy.containsRegion r = true := by
      intro A hA e he hsym
      cases t with
      | symHole h =>
        rw [SymLoanTarget.replaceWithVal?] at hrep; rw [SymHole.write?_abs_eq hrep] at hA
        exact halignA A hA e he hsym
      | absHole aid idx C =>
        have hneH := SymLoanTarget.isNonTopAbsHole_iff.mp hnonHole aid idx C rfl
        obtain ⟨A₀, e₀, pre₀, suf₀, e₀', _, hfa, _, hes, _, _, hcases, rfl⟩ := srelWF_absHole_nonTop_decomp hread hneH hrep
        have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
        have hpΩ' := cntPerm_updateAbsEntries_of_findAbs? (pre₀ ++ [e₀'] ++ suf₀) hfa (huniq aid rfl)
        rcases List.mem_cons.mp (hpΩ'.subset hA) with rfl | hBrem
        · rw [List.mem_append, List.mem_append, List.mem_singleton] at he
          rcases he with (h1 | rfl) | h2
          · exact halignA A₀ (List.mem_of_find?_eq_some hfa) e (hes ▸ List.mem_append_left _ (List.mem_append_left _ h1)) hsym
          · exfalso; rcases hcases with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> simp [AbsProjEntry.symId?] at hsym
          · exact halignA A₀ (List.mem_of_find?_eq_some hfa) e (hes ▸ List.mem_append_right _ h2) hsym
        · exact halignA A (hpΩ.symm.subset (.tail _ hBrem)) e he hsym
    have hent := srelWF_expandEnumAbsEntries_flatMap_eq σ adtTy br.fields
    have hmem_any := srelWF_expandEnumAbsEntries_any σ adtTy br.fields
    have ⟨hnoExt, hfacts⟩ := srelWF_symB_read?_borrow_facts hc hread huniq (fun A hA e he hsym r hr => (halignA A hA e he hsym).2 r hr)
    have hML_br : ∀ ℓ, br.state.allMutLoans.count ℓ = Ω.allMutLoans.count ℓ := fun ℓ => by
      rw [← hcnts.1 ℓ, count_allMutLoans_eq, count_allMutLoans_eq, hst]; simp only [expandEnumAbs, List.flatMap_map, mutLoansInAbs]
      rw [srelWF_flatMap_eq_of_mem Ω_mid.abs _ _ fun A _ => hent mutLoansInAbsEntry (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩) A.entries]; rfl
    have hMB_br : ∀ ℓ, br.state.allMutBorrows.count ℓ = Ω.allMutBorrows.count ℓ := fun ℓ => by
      rw [← hcnts.2.1 ℓ, SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, hst]; simp only [expandEnumAbs, List.flatMap_map, mutBorrowsInAbs]
      rw [srelWF_flatMap_eq_of_mem Ω_mid.abs _ _ fun A _ => hent mutBorrowsInAbsEntry (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩) A.entries]; rfl
    have hSL_br : ∀ ℓ, br.state.allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
      rw [← hcnts.2.2.1 ℓ, count_allShrLoans_eq, count_allShrLoans_eq, hst]; simp only [expandEnumAbs, List.flatMap_map, shrLoansInAbs]
      rw [srelWF_flatMap_eq_of_mem Ω_mid.abs _ _ fun A _ => hent shrLoansInAbsEntry (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩) A.entries]; rfl
    have hSRB_br : ∀ ℓ, br.state.allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := fun ℓ => by
      rw [← hcnts.2.2.2.1 ℓ, count_allShrResBorrows_eq, count_allShrResBorrows_eq, hst]
      have ha : ∀ (Xs : List RegionAbs), (Xs.flatMap fun A => shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ =
          (Xs.flatMap (fun A => A.entries.flatMap (fun e => shrBorrowsInAbsEntry e ++ resBorrowsInAbsEntry e))).count ℓ := fun Xs => by
        induction Xs with | nil => simp | cons X Xs ihX =>
        simp only [List.flatMap_cons, List.count_append, ihX]; congr 1; clear ihX
        dsimp only [shrBorrowsInAbs, resBorrowsInAbs]; induction X.entries with | nil => simp | cons x xs ihx => simp [List.flatMap_cons, List.count_append] at *; omega
      rw [ha (expandEnumAbs Ω_mid σ adtTy br.fields).abs, ha Ω_mid.abs]
      dsimp only [expandEnumAbs]; rw [List.flatMap_map]
      rw [srelWF_flatMap_eq_of_mem Ω_mid.abs _ _ fun A _ => hent (fun e => shrBorrowsInAbsEntry e ++ resBorrowsInAbsEntry e) (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩) A.entries]
    have hproj_br : ∀ σ' ρ,
        (projLoanRegionCount br.state σ' ρ +
          (if σ' = σ then (Ω_mid.abs.map (fun A => (A.entries.map (srelWF_absProjOnlyLoan σ ρ)).sum)).sum else 0) =
         projLoanRegionCount Ω_mid σ' ρ +
          (if σ' = σ then 0 else (br.fields.map fun p =>
            if σ' = p.1 ∧ p.2.hasBorrows = true ∧ p.2.containsRegion ρ = true then
              (Ω_mid.abs.map (fun A => (A.entries.map (srelWF_absProjOnlyLoan σ ρ)).sum)).sum
            else 0).sum)) ∧
        (projBorrowRegionCount br.state σ' ρ +
          (if σ' = σ then (Ω_mid.abs.map (fun A => (A.entries.map (srelWF_absProjOnlyBorrow σ ρ)).sum)).sum else 0) =
         projBorrowRegionCount Ω_mid σ' ρ +
          (if σ' = σ then 0 else (br.fields.map fun p =>
            if σ' = p.1 ∧ p.2.hasBorrows = true ∧ p.2.containsRegion ρ = true then
              (Ω_mid.abs.map (fun A => (A.entries.map (srelWF_absProjOnlyBorrow σ ρ)).sum)).sum
            else 0).sum)) := fun σ' ρ => by
      obtain ⟨hL, hB⟩ := srelWF_expandEnumAbs_sums σ adtTy br.fields hnotMem Ω_mid.abs
        (fun A hA e he hs => (halign_mid A hA e he hs).1) σ' ρ
      rw [hst]; dsimp only [projLoanRegionCount, projBorrowRegionCount, expandEnumAbs]
      rw [List.map_map, List.map_map]
      simp only [Function.comp_def]
      dsimp only [adtTy] at hL hB
      exact ⟨hL, by omega⟩
    have hnotMem_ext : ∀ p ∈ ext.projs, p.1 ≠ σ ∧ p.1 ∉ br.fields.map Prod.fst := fun p hp => by
      refine ⟨hnoExt p hp, fun hm => ?_⟩
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
      obtain ⟨B, hB, _, τ, R, heB, _⟩ := hc.projCov.extProjInNonEndAbs p hp
      exact hfresh q hq (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.projBorrows p.1 τ R, heB, by simp [AbsProjEntry.containsSym, hqe]⟩⟩))
    have hkeep_pb : ∀ (s : SymId) (τ : SymTy) (R : List RegionVar), s ≠ σ → ∀ es,
        .projBorrows s τ R ∈ es → .projBorrows s τ R ∈ expandEnumAbsEntries σ adtTy br.fields es := by
      intro s τ R hne es hmem; induction es with | nil => cases hmem | cons e es ih =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp [expandEnumAbsEntries, beq_false_of_ne hne]
      · cases e with
        | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
          simp only [expandEnumAbsEntries]; split
          · exact List.mem_append_right _ (ih htl)
          · exact .tail _ (ih htl)
        | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
          simp only [expandEnumAbsEntries]; exact .tail _ (ih htl)
    exact
      { shrBacked :=
          { extShrNodup := hc.shrBacked.extShrNodup
            extShrDisjMut := fun ℓ hl hm => hc.shrBacked.extShrDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp (hML_br ℓ ▸ List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mpr hm))))
            extShrDisjShr := fun ℓ hl hs => hc.shrBacked.extShrDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp (hSL_br ℓ ▸ List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mpr hs))))
            extShrInNonEndAbs := fun ℓ hl => by
              obtain ⟨A, hA, hcan, hcA⟩ := hcnts.2.2.2.2.1 ℓ hl
              rw [hst]; refine ⟨{ A with entries := expandEnumAbsEntries σ adtTy br.fields A.entries },
                List.mem_map.mpr ⟨A, hA, rfl⟩, hcan, ?_⟩
              simp only [RegionAbs.containsBorrowShrRes] at hcA ⊢
              obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hcA
              have hkeep_loanOrBor : ∀ es e₀, e₀ ∈ es → (∃ ℓ₀ v₀, e₀ = .borrowMut ℓ₀ v₀) ∨ (∃ ℓ₀ s₀, e₀ = .loanShr ℓ₀ s₀) ∨
                  (∃ ℓ₀ t₀, e₀ = .borrowShr ℓ₀ t₀) → e₀ ∈ expandEnumAbsEntries σ adtTy br.fields es := by
                intro es e₀ he₀ hk; induction es with | nil => cases he₀ | cons hd tl ih =>
                rcases List.mem_cons.mp he₀ with rfl | htl
                · rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [expandEnumAbsEntries]
                · have hrec := ih htl
                  cases hd with
                  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
                    simp only [expandEnumAbsEntries]; split
                    · exact List.mem_append_right _ hrec
                    · exact .tail _ hrec
                  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
                    simp only [expandEnumAbsEntries]; exact .tail _ hrec
              have hkin : (∃ ℓ₀ v₀, e = .borrowMut ℓ₀ v₀) ∨ (∃ ℓ₀ s₀, e = .loanShr ℓ₀ s₀) ∨ (∃ ℓ₀ t₀, e = .borrowShr ℓ₀ t₀) := by
                cases e <;> simp [AbsProjEntry.containsBorrowShrRes] at hce <;> first | exact Or.inl ⟨_, _, rfl⟩ | exact Or.inr (Or.inl ⟨_, _, rfl⟩) | exact Or.inr (Or.inr ⟨_, _, rfl⟩)
              exact List.any_eq_true.mpr ⟨e, hkeep_loanOrBor A.entries e he hkin, hce⟩
            extShrNotOutside := fun ℓ hl => by
              have hno := hcnts.2.2.2.2.2.1 ℓ hl
              rw [hst]; refine ⟨hno.1, hno.2.1, fun ⟨B, hB, hcan, hcB⟩ => ?_⟩
              obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
              exact hno.2.2 ⟨A, hA, hcan, hmem_any (AbsProjEntry.containsBorrowShrRes ℓ) (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩) A.entries hcB⟩
            backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans _).mpr fun ℓ hpos => by
              rw [hSL_br ℓ]; rw [hSRB_br ℓ] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos }
        mutCons :=
          { extNodup := hc.mutCons.extNodup
            extDisjMut := fun ℓ hl hm => hc.mutCons.extDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp (hML_br ℓ ▸ List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mpr hm))))
            extDisjShr := fun ℓ hl hs => hc.mutCons.extDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp (hSL_br ℓ ▸ List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mpr hs))))
            countEq := fun ℓ => by dsimp only [mutBorrowCount, mutLoanCount]; rw [hMB_br ℓ, hML_br ℓ]; exact hc.mutCons.countEq ℓ
            loanCountLe := fun ℓ => by dsimp only [mutLoanCount]; rw [hML_br ℓ]; exact hc.mutCons.loanCountLe ℓ }
        projCov :=
          { maskWF := fun B hB e he => by
              rw [hst] at hB; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
              have hmaskA := hcnts.2.2.2.2.2.2.1 A hA
              revert he hmaskA; induction A.entries with
              | nil => intro he _; simp [expandEnumAbsEntries] at he
              | cons hd tl ih =>
                intro he hmaskA; have hm_hd := hmaskA hd (.head _); have ihm := fun he' => ih he' (fun y hy => hmaskA y (.tail _ hy))
                cases hd with
                | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
                  simp only [expandEnumAbsEntries] at he
                  split at he
                  · rcases List.mem_append.mp he with h1 | h2
                    · simp only [List.mem_filterMap] at h1; rcases h1 with ⟨⟨σ_f, ty_f⟩, _, htx⟩
                      split at htx
                      · injection htx with hx'; subst hx'
                        rename_i hcond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                        exact ⟨List.isEmpty_eq_false_iff.mp hcond.2, hm_hd.2.1.filter _,
                          fun hm => hm_hd.2.2.1 (List.mem_filter.mp hm).1,
                          fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2⟩
                      · cases htx
                    · exact ihm h2
                  · rcases List.mem_cons.mp he with rfl | he'
                    · exact hm_hd
                    · exact ihm he'
                | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
                  simp only [expandEnumAbsEntries] at he
                  rcases List.mem_cons.mp he with rfl | he'
                  · exact hm_hd
                  · exact ihm he'
            extProjNodup := hc.projCov.extProjNodup
            extProjNoErased := hc.projCov.extProjNoErased
            extProjDisjLoan := fun p hp => by
              obtain ⟨hneσ, hnotF⟩ := hnotMem_ext p hp
              have ⟨hpL, _⟩ := hproj_br p.1 p.2
              have hz_f := srelWF_sum_fields_not_mem (fun ty => ty.hasBorrows && ty.containsRegion p.2)
                (Ω_mid.abs.map fun A => (A.entries.map (srelWF_absProjOnlyLoan σ p.2)).sum).sum br.fields p.1 hnotF
              have hcongr : (br.fields.map fun q => if p.1 = q.1 ∧ q.2.hasBorrows = true ∧ q.2.containsRegion p.2 = true then
                  (Ω_mid.abs.map fun A => (A.entries.map (srelWF_absProjOnlyLoan σ p.2)).sum).sum else 0) =
                  br.fields.map fun q => if p.1 = q.1 ∧ (q.2.hasBorrows && q.2.containsRegion p.2) = true then
                    (Ω_mid.abs.map fun A => (A.entries.map (srelWF_absProjOnlyLoan σ p.2)).sum).sum else 0 :=
                List.map_congr_left fun ⟨_, _⟩ _ => by simp [Bool.and_eq_true]
              rw [hcongr, hz_f] at hpL; simp only [hneσ, ↓reduceIte, Nat.add_zero] at hpL
              rw [hpL, hcnts.2.2.2.2.2.2.2.1 p.1 p.2]; exact hc.projCov.extProjDisjLoan p hp
            extProjInNonEndAbs := fun p hp => by
              obtain ⟨A, hA, hcan, τ, R, heA, hpR⟩ := hcnts.2.2.2.2.2.2.2.2.2 p hp
              rw [hst]; exact ⟨{ A with entries := expandEnumAbsEntries σ adtTy br.fields A.entries },
                List.mem_map.mpr ⟨A, hA, rfl⟩, hcan, τ, R, hkeep_pb p.1 τ R (hnotMem_ext p hp).1 A.entries heA, hpR⟩
            conservation := fun σ' ρ hne => by
              obtain ⟨hpL, hpB⟩ := hproj_br σ' ρ
              have hmidB := hcnts.2.2.2.2.2.2.2.2.1 σ' ρ hne
              have hmidL := hcnts.2.2.2.2.2.2.2.1 σ' ρ
              have hw_eq : (SymVal.variant tyId i (variants[i]'hi').discriminant.value
                  (br.fields.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f)).countSymBRegion σ' ρ =
                  (br.fields.map fun p =>
                    if σ' = p.1 ∧ p.2.hasBorrows = true ∧ p.2.containsRegion ρ = true then 1 else 0).sum := by
                rw [hw.2.2.2.2.2.2.2.2 σ' ρ]; congr 1; apply List.map_congr_left; rintro ⟨σ_f, ty_f⟩ _; simp [hne]
              have hsb_eq : (SymVal.symB σ adtTy).countSymBRegion σ' ρ =
                  if σ' = σ ∧ adtTy.containsRegion ρ = true then 1 else 0 := by
                rw [SymVal.countSymBRegion.eq_def]; by_cases hs : σ' = σ
                · subst hs; simp [hne]
                · simp [hs, beq_false_of_ne (Ne.symm hs)]
              have honlyL_eq : (Ω_mid.abs.map fun A => (A.entries.map (srelWF_absProjOnlyLoan σ ρ)).sum).sum =
                  projLoanRegionCount Ω_mid σ ρ := by
                dsimp only [projLoanRegionCount, RegionAbs.countProjLoanRegion]
                exact congrArg List.sum (List.map_congr_left fun A _ => congrArg List.sum (List.map_congr_left fun e _ => srelWF_absProjOnlyLoan_eq σ ρ e))
              have honlyB_le : (Ω_mid.abs.map fun A => (A.entries.map (srelWF_absProjOnlyBorrow σ ρ)).sum).sum ≤
                  projBorrowRegionCount Ω_mid σ ρ := by
                have h1 : (Ω_mid.abs.map fun A => (A.entries.map (srelWF_absProjOnlyBorrow σ ρ)).sum).sum ≤
                    (Ω_mid.abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum := by
                  induction Ω_mid.abs with | nil => simp | cons A As ih =>
                  simp only [List.map_cons, List.sum_cons, RegionAbs.countProjBorrowRegion] at ih ⊢
                  have hleA : (A.entries.map (srelWF_absProjOnlyBorrow σ ρ)).sum ≤ (A.entries.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum := by
                    induction A.entries with | nil => simp | cons e es ihe =>
                    simp only [List.map_cons, List.sum_cons]; have := srelWF_absProjOnlyBorrow_le σ ρ e; omega
                  omega
                dsimp only [projBorrowRegionCount]; omega
              dsimp only [ProjRegionConservation]
              by_cases hσ : σ' = σ
              · subst hσ; simp only [↓reduceIte, Nat.add_zero] at hpL hpB
                by_cases hadt : adtTy.containsRegion ρ = true
                · obtain ⟨hOB, _, hOnot⟩ := hfacts ρ hne hadt
                  have hc0 : ext.projs.count (σ', ρ) = 0 := List.count_eq_zero.mpr hOnot
                  have hw0 : (SymVal.variant tyId i (variants[i]'hi').discriminant.value
                      (br.fields.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f)).countSymBRegion σ' ρ = 0 := by
                    rw [hw_eq]
                    simpa [Bool.and_eq_true] using srelWF_sum_fields_not_mem (fun ty => ty.hasBorrows && ty.containsRegion ρ) 1 br.fields σ' hnotMem
                  simp only [↓reduceIte] at hmidB
                  rw [hw0, hsb_eq] at hmidB; simp [hadt] at hmidB
                  exact ⟨by omega, by omega⟩
                · have hzero : (Ω_mid.abs.map fun A => (A.entries.map (srelWF_absProjOnlyLoan σ' ρ)).sum).sum = 0 ∧
                      (Ω_mid.abs.map fun A => (A.entries.map (srelWF_absProjOnlyBorrow σ' ρ)).sum).sum = 0 := by
                    have hz : ∀ (As : List RegionAbs),
                        (∀ A ∈ As, ∀ e ∈ A.entries, e.symId? = some σ' → ∀ r ∈ e.regions, adtTy.containsRegion r = true) →
                        (As.map fun A => (A.entries.map (srelWF_absProjOnlyLoan σ' ρ)).sum).sum = 0 ∧
                        (As.map fun A => (A.entries.map (srelWF_absProjOnlyBorrow σ' ρ)).sum).sum = 0 := by
                      intro As hAs; induction As with | nil => simp | cons A As ih =>
                      have hA : (A.entries.map (srelWF_absProjOnlyLoan σ' ρ)).sum = 0 ∧
                          (A.entries.map (srelWF_absProjOnlyBorrow σ' ρ)).sum = 0 := by
                        have hAe := hAs A (.head _); clear ih hAs
                        revert hAe; induction A.entries with | nil => intro _; simp | cons e es ihe =>
                        intro hAe
                        have h1 : srelWF_absProjOnlyLoan σ' ρ e = 0 ∧ srelWF_absProjOnlyBorrow σ' ρ e = 0 := by
                          cases e with
                          | projLoans s t R =>
                            simp only [srelWF_absProjOnlyLoan, srelWF_absProjOnlyBorrow]
                            by_cases hs : s = σ'
                            · subst hs; by_cases hr : ρ ∈ R
                              · exfalso; exact hadt (hAe (.projLoans s t R) (.head _) rfl ρ hr)
                              · simp [hr]
                            · simp [beq_false_of_ne hs]
                          | projBorrows s t R =>
                            simp only [srelWF_absProjOnlyLoan, srelWF_absProjOnlyBorrow]
                            by_cases hs : s = σ'
                            · subst hs; by_cases hr : ρ ∈ R
                              · exfalso; exact hadt (hAe (.projBorrows s t R) (.head _) rfl ρ hr)
                              · simp [hr]
                            · simp [beq_false_of_ne hs]
                          | symProj s t R il =>
                            simp only [srelWF_absProjOnlyLoan, srelWF_absProjOnlyBorrow]
                            by_cases hs : s = σ'
                            · subst hs; by_cases hr : ρ ∈ R
                              · exfalso; exact hadt (hAe (.symProj s t R il) (.head _) rfl ρ hr)
                              · cases il <;> simp [hr]
                            · cases il <;> simp [beq_false_of_ne hs]
                          | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
                            simp [srelWF_absProjOnlyLoan, srelWF_absProjOnlyBorrow]
                        have htl := ihe (fun y hy => hAe y (.tail _ hy))
                        simp only [List.map_cons, List.sum_cons]; omega
                      have htl := ih (fun B hB => hAs B (.tail _ hB))
                      simp only [List.map_cons, List.sum_cons]; omega
                    exact hz Ω_mid.abs (fun A hA e he hs => (halign_mid A hA e he hs).2)
                  have hw0 : (br.fields.map fun p =>
                      if σ' = p.1 ∧ p.2.hasBorrows = true ∧ p.2.containsRegion ρ = true then 1 else 0).sum = 0 := by
                    have := srelWF_sum_fields_not_mem (fun ty => ty.hasBorrows && ty.containsRegion ρ) 1 br.fields σ' hnotMem
                    simpa [Bool.and_eq_true] using this
                  simp only [↓reduceIte] at hmidB
                  rw [hw_eq, hw0, hsb_eq] at hmidB; simp [hadt] at hmidB
                  rw [hzero.1, Nat.add_zero] at hpL; rw [hzero.2, Nat.add_zero] at hpB
                  rw [hpL, hpB, hmidL, show projBorrowRegionCount Ω_mid σ' ρ = projBorrowRegionCount Ω σ' ρ from by omega]
                  exact hc.projCov.conservation σ' ρ hne
              · simp only [hσ, ↓reduceIte, Nat.add_zero] at hpL hpB
                simp only [↓reduceIte] at hmidB
                rw [hsb_eq] at hmidB; simp [hσ] at hmidB
                by_cases hmemF : ∃ ty_f, (σ', ty_f) ∈ br.fields
                · obtain ⟨ty_f, hty_f⟩ := hmemF
                  have hfr : Ω.SymFresh σ' := hfresh (σ', ty_f) hty_f
                  have hzL := projLoanRegionCount_eq_zero_of_symFresh ρ hfr
                  have hzB := projBorrowRegionCount_eq_zero_of_symFresh ρ hfr
                  have hzE : ext.projs.count (σ', ρ) = 0 := List.count_eq_zero.mpr fun hm => hfresh (σ', ty_f) hty_f
                    (Or.inr (Or.inr (let ⟨B, hB, _, τ, R, heB, _⟩ := hc.projCov.extProjInNonEndAbs _ hm
                      ⟨B, hB, List.any_eq_true.mpr ⟨.projBorrows σ' τ R, heB, by simp [AbsProjEntry.containsSym]⟩⟩)))
                  have hsum_w := srelWF_sum_fields_nodup (fun ty => ty.hasBorrows && ty.containsRegion ρ) 1 br.fields hnd σ' ty_f hty_f
                  have hsum_absL := srelWF_sum_fields_nodup (fun ty => ty.hasBorrows && ty.containsRegion ρ)
                    (Ω_mid.abs.map fun A => (A.entries.map (srelWF_absProjOnlyLoan σ ρ)).sum).sum br.fields hnd σ' ty_f hty_f
                  have hsum_absB := srelWF_sum_fields_nodup (fun ty => ty.hasBorrows && ty.containsRegion ρ)
                    (Ω_mid.abs.map fun A => (A.entries.map (srelWF_absProjOnlyBorrow σ ρ)).sum).sum br.fields hnd σ' ty_f hty_f
                  simp only [Bool.and_eq_true] at hsum_w hsum_absL hsum_absB
                  rw [hw_eq] at hmidB
                  by_cases htb : ty_f.hasBorrows = true ∧ ty_f.containsRegion ρ = true
                  · have hadt : adtTy.containsRegion ρ = true := halignBr br hbr (σ', ty_f) hty_f ρ hne htb.2
                    obtain ⟨hOB, hOL, _⟩ := hfacts ρ hne hadt
                    have hmidB_σ := hcnts.2.2.2.2.2.2.2.2.1 σ ρ hne
                    simp only [↓reduceIte] at hmidB_σ
                    have hmidL_σ := hcnts.2.2.2.2.2.2.2.1 σ ρ
                    have hsb_σ : (SymVal.symB σ adtTy).countSymBRegion σ ρ = 1 := by rw [SymVal.countSymBRegion.eq_def]; simp [hne, hadt]
                    have hw_σ : (SymVal.variant tyId i (variants[i]'hi').discriminant.value
                        (br.fields.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f)).countSymBRegion σ ρ = 0 := by
                      rw [hw.2.2.2.2.2.2.2.2 σ ρ]
                      have := srelWF_sum_fields_not_mem (fun ty => ty.hasBorrows && ty.containsRegion ρ) 1 br.fields σ hnotMem
                      simpa [Bool.and_eq_true, hne] using this
                    rw [hsb_σ, hw_σ] at hmidB_σ
                    have honlyL_σ := honlyL_eq; have honlyB_σ := honlyB_le
                    simp only [htb.1, htb.2, and_self, ↓reduceIte] at hsum_w hsum_absL hsum_absB
                    rw [hsum_w] at hmidB; rw [hsum_absL] at hpL; rw [hsum_absB] at hpB
                    rw [hpL, hpB, hzE]; exact ⟨by omega, by omega⟩
                  · simp only [htb, ↓reduceIte] at hsum_w hsum_absL hsum_absB
                    rw [hsum_w] at hmidB; rw [hsum_absL] at hpL; rw [hsum_absB] at hpB
                    rw [hpL, hpB, hzE]; exact ⟨by omega, by omega⟩
                · have hnf : σ' ∉ br.fields.map Prod.fst := fun hm =>
                    let ⟨q, hq, hqe⟩ := List.mem_map.mp hm; hmemF ⟨q.2, hqe ▸ hq⟩
                  have hw0 := srelWF_sum_fields_not_mem (fun ty => ty.hasBorrows && ty.containsRegion ρ) 1 br.fields σ' hnf
                  have hL0 := srelWF_sum_fields_not_mem (fun ty => ty.hasBorrows && ty.containsRegion ρ)
                    (Ω_mid.abs.map fun A => (A.entries.map (srelWF_absProjOnlyLoan σ ρ)).sum).sum br.fields σ' hnf
                  have hB0 := srelWF_sum_fields_not_mem (fun ty => ty.hasBorrows && ty.containsRegion ρ)
                    (Ω_mid.abs.map fun A => (A.entries.map (srelWF_absProjOnlyBorrow σ ρ)).sum).sum br.fields σ' hnf
                  simp only [Bool.and_eq_true] at hw0 hL0 hB0
                  rw [hw_eq, hw0] at hmidB; rw [hL0] at hpL; rw [hB0] at hpB
                  rw [hpL, hpB, hmidL, hmidB]; simp only [Nat.add_zero]
                  exact hc.projCov.conservation σ' ρ hne }
        extMutShrDisj := hc.extMutShrDisj }

theorem CountingWF.expandSymEnum_sym {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {t : SymLoanTarget} {tyId : TypeDeclId} {branches : List ExpandEnumBranch}
    (hc : CountingWF ext Ω)
    (hread_sym : ∃ σ regArgs tyArgs constArgs trArgs,
      t.read? Ω = some (.sym σ (.adt tyId regArgs tyArgs constArgs trArgs)))
    (hex : ExpandSymEnum krate opaqueAdts Ω t tyId branches) :
    ∀ br ∈ branches, CountingWF ext br.state :=
  hc.expandSymEnum hex fun _ _ hb => by
    rcases hread_sym with ⟨_, _, _, _, _, hs⟩; rw [hs] at hb; cases hb

theorem StateWF.expandSymEnum {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {t : SymLoanTarget} {tyId : TypeDeclId} {branches : List ExpandEnumBranch}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hex : ExpandSymEnum krate opaqueAdts Ω t tyId branches)
    (halign : ExpandSymBAligned Ω t branches) :
    ∀ br ∈ branches, StateWF krate opaqueAdts ext br.state := fun br hbr =>
  ⟨hwf.partialWF.expandSymEnum hex br hbr, hwf.countingWF.expandSymEnum hex halign br hbr⟩

theorem StateWF.expandSymEnum_sym {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {t : SymLoanTarget} {tyId : TypeDeclId} {branches : List ExpandEnumBranch}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hread_sym : ∃ σ regArgs tyArgs constArgs trArgs,
      t.read? Ω = some (.sym σ (.adt tyId regArgs tyArgs constArgs trArgs)))
    (hex : ExpandSymEnum krate opaqueAdts Ω t tyId branches) :
    ∀ br ∈ branches, StateWF krate opaqueAdts ext br.state := fun br hbr =>
  ⟨hwf.partialWF.expandSymEnum hex br hbr, hwf.countingWF.expandSymEnum_sym hread_sym hex br hbr⟩

/-! ### 3.3 `JoinBranches` Preservation -/

theorem PartialStateWF.joinBranches {krate : Crate} {opaqueAdts : List TypeDeclId}
    {branches : List SymState} {Ω_join : SymState}
    (hne : ∃ Ωᵢ ∈ branches, PartialStateWF krate Ωᵢ)
    (hjoin : JoinBranches krate opaqueAdts branches Ω_join) :
    PartialStateWF krate Ω_join :=
  let ⟨Ωᵢ, hmem, hwfᵢ⟩ := hne
  hwfᵢ.stateRel (hjoin Ωᵢ hmem)

theorem CountingWF.joinBranches {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {branches : List SymState} {Ω_join : SymState}
    (hne : ∃ Ωᵢ ∈ branches, CountingWF ext Ωᵢ)
    (hjoin : JoinBranches krate opaqueAdts branches Ω_join) :
    CountingWF ext Ω_join :=
  let ⟨Ωᵢ, hmem, hcᵢ⟩ := hne
  hcᵢ.stateRel (hjoin Ωᵢ hmem)

theorem StateWF.joinBranches {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {branches : List SymState} {Ω_join : SymState}
    (hne : ∃ Ωᵢ ∈ branches, StateWF krate opaqueAdts ext Ωᵢ)
    (hjoin : JoinBranches krate opaqueAdts branches Ω_join) :
    StateWF krate opaqueAdts ext Ω_join :=
  let ⟨Ωᵢ, hmem, hwfᵢ⟩ := hne
  hwfᵢ.stateRel (hjoin Ωᵢ hmem)

theorem StateWF.joinBranches_of_all {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {branches : List SymState} {Ω_join : SymState}
    (hnonempty : branches ≠ [])
    (hall : ∀ Ωᵢ ∈ branches, StateWF krate opaqueAdts ext Ωᵢ)
    (hjoin : JoinBranches krate opaqueAdts branches Ω_join) :
    StateWF krate opaqueAdts ext Ω_join := by
  cases branches with
  | nil => exact absurd rfl hnonempty
  | cons Ω₀ _ => exact (hall Ω₀ (.head _)).stateRel (hjoin Ω₀ (.head _))

theorem StateWF.of_checkJoinBranches? {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {branches : List (SymState × List StateRelStep)} {Ω_join : SymState}
    (hnonempty : branches ≠ [])
    (hall : ∀ b ∈ branches, StateWF krate opaqueAdts ext b.1)
    (hchk : checkJoinBranches? krate opaqueAdts branches Ω_join = true) :
    StateWF krate opaqueAdts ext Ω_join :=
  StateWF.joinBranches_of_all (by simp [hnonempty])
    (fun Ωᵢ hmem => let ⟨b, hb, hbeq⟩ := List.mem_map.mp hmem; hbeq ▸ hall b hb)
    (checkJoinBranches?_sound hchk)

end StateRelAndJoinPreservation

/-! ## Section 4: Kernel-Checked Surface Canaries -/

section SurfaceCanaries

private abbrev srelU64 : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev srelR0 : RegionVar := .free 0

private def srelCanaryCrate : Crate :=
  let optDecl : TypeDecl :=
    { id := 0, itemMeta := { name := "Option", shortName := "Option" }
      generics := { numRegions := 0, numTypes := 1 }
      kind := .Enum
        [ { name := "None", fields := [], discriminant := { ty := .Signed .Isize, value := 0 } }
        , { name := "Some", fields := [{ name := "0", ty := .TypeVar { depth := 0, id := 0 } }],
            discriminant := { ty := .Signed .Isize, value := 1 } } ]
      layouts := [], monoLayouts := [] }
  { crateName := "m25_canary", targets := [], typeDecls := #[some optDecl]
    funDecls := #[], globalDecls := #[], traitDecls := #[], traitImpls := #[] }

private example :
    let v := SymVal.borrowMut 10 (.symB 5 (.ref srelR0 srelU64 .Mut))
    let refTy := SymTy.ref srelR0 srelU64 .Mut
    let As := [{ id := 1, regions := [srelR0]
                 entries := [.borrowMut 10 (.ignored refTy), .projBorrows 5 refTy [srelR0]] }]
    ToAbs srelCanaryCrate [] v As →
    ValWF srelCanaryCrate false v →
    (∀ A ∈ As, AbsWF srelCanaryCrate A) ∧ (∀ A ∈ As, ∀ e ∈ A.entries, AbsEntryMaskWF e) :=
  fun hto hv => ⟨ToAbs.absWF hto hv, ToAbs.maskWF hto⟩

private example {ext : ExtSigEnv} {Ω Ω' : SymState} {steps : List StateRelStep}
    (hwf : StateWF srelCanaryCrate [] ext Ω)
    (htrace : runStateRelTrace? srelCanaryCrate [] Ω steps = some Ω') :
    StateWF srelCanaryCrate [] ext Ω' :=
  StateWF.of_runStateRelTrace? hwf htrace

private example {ext : ExtSigEnv} {Ω : SymState} {t : SymLoanTarget} {σ : SymId}
    {branches : List ExpandEnumBranch}
    (hwf : StateWF srelCanaryCrate [] ext Ω)
    (hread : t.read? Ω = some (.sym σ (.adt 0 [] [srelU64] [] [])))
    (hex : ExpandSymEnum srelCanaryCrate [] Ω t 0 branches) :
    ∀ br ∈ branches, StateWF srelCanaryCrate [] ext br.state :=
  StateWF.expandSymEnum_sym hwf ⟨σ, [], [srelU64], [], [], hread⟩ hex

private example {ext : ExtSigEnv} {Ω_join : SymState}
    {branches : List (SymState × List StateRelStep)}
    (hne : branches ≠ [])
    (hall : ∀ b ∈ branches, StateWF srelCanaryCrate [] ext b.1)
    (hchk : checkJoinBranches? srelCanaryCrate [] branches Ω_join = true) :
    StateWF srelCanaryCrate [] ext Ω_join :=
  StateWF.of_checkJoinBranches? hne hall hchk

end SurfaceCanaries

end Aeneas.Sym
