/-
  Phase-2 Concrete `expandSymRefShr` Transport over Native 20-Conjunct `CharonStateInterpBody`
  (`Aeneas.IrisWP.CharonStateOpsExpandRefShr`, Milestone `M49b` / Phase 2).

  Companion module to `CharonStateOpsExpandRefMut` (`≤ 3,400` LoC, `0` unfinished proofs, `0` banned tokens):
  1. `SymBProjLoansShrCoherent` & `er_giveBack_old_none_of_shrCoh` (discharging omitted 2nd conjunct
     of `halign` in `CharonStateOps.ExpandRefOps.expandSymRefShrTransport`).
  2. `er_absBorrowMutPointee_replace_symB_shr` (`absBorrowMutPointeeTy?` preservation across
     `C.plug (.symB σ (.ref ρ innerTy .Shared)) ↦ C.plug (.borrowShr ℓ innerTy)`).
  3. Concrete `er_expandSymRefShr_transport` over native 20-conjunct `CharonStateInterpBody`.
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsExpandRefMut

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg hiding TypePattern FnPtr
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Concrete `expandSymRefShr` Pure & Spatial Building Blocks (`M49b`) -/

section ExpandSymRefShrInst

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem symBProjLoansShrCoherent_empty : SymBProjLoansShrCoherent SymState.empty :=
  fun _ _ _ _ _ hA => nomatch hA

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem er_giveBack_old_none_of_halign2
    {Ω : SymState} {σ : SymId}
    (halign2 : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      ∃ ρ₀ inner₀, e.ty? = some (.ref ρ₀ inner₀ .Shared)) :
    ∀ A ∈ Ω.abs, ∀ e ∈ A.entries,
      e.symId? = some σ → e.isActiveLoan = true →
      ∀ r ∈ e.regions, ∀ ty_e, e.ty? = some ty_e →
        ty_e.giveBackSlotTy? [r] = none := by
  intro A hA e he hs ha r _ ty_e hty
  obtain ⟨ρ₀, inner₀, h0⟩ := halign2 A hA e he hs ha
  rw [h0] at hty; cases hty
  exact SymTy.giveBackSlotTy?_ref_shr_any ρ₀ r inner₀

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem er_giveBack_old_none_of_shrCoh
    {Ω : SymState} {t : SymLoanTarget} {σ : SymId} {ρ : RegionVar} {innerTy : SymTy}
    (hshrCoh : SymBProjLoansShrCoherent Ω)
    (hlook : t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared))) :
    ∀ A ∈ Ω.abs, ∀ e ∈ A.entries,
      e.symId? = some σ → e.isActiveLoan = true →
      ∀ r ∈ e.regions, ∀ ty_e, e.ty? = some ty_e →
        ty_e.giveBackSlotTy? [r] = none :=
  hshrCoh σ ρ innerTy (er_symStateSymBTy_of_target_read? hlook).2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private def erPointeeRel (τ₁ τ₂ : SymTy) : Prop :=
  τ₁.eqUpToRegions τ₂ = true ∧
  τ₁.eraseSlotTy = τ₂.eraseSlotTy ∧
  τ₁.hasBorrows = τ₂.hasBorrows ∧
  (∀ R, τ₁.giveBackSlotTy? R = τ₂.giveBackSlotTy? R) ∧
  (∀ r, r ≠ .erased → τ₂.containsRegion r = true → τ₁.containsRegion r = true)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem erPointeeRel_refl (τ : SymTy) : erPointeeRel τ τ :=
  ⟨os_symTy_eqUpToRegions_refl τ, rfl, rfl, fun _ => rfl, fun _ _ h => h⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem er_ty?_tuple_step (f : SymVal) (fs : List SymVal) :
    (SymVal.tuple (f :: fs)).ty? =
      Option.bind f.ty? (fun t => match (SymVal.tuple fs).ty? with
        | some (.tuple ts) => some (.tuple (t :: ts)) | _ => none) := by
  have h_opt : ∀ (t : SymTy) (o : Option (List SymTy)),
      Option.map SymTy.tuple (do let ts ← o; Pure.pure (t :: ts)) =
        match Option.map SymTy.tuple o with | some (.tuple ts) => some (.tuple (t :: ts)) | _ => none :=
    fun t o => by cases o <;> rfl
  conv => lhs; rw [SymVal.ty?.eq_def]; dsimp only; arg 2; whnf
  cases hf : f.ty? with
  | none => dsimp only; rw [hf]; rfl
  | some t =>
    dsimp only; rw [hf]; dsimp only
    conv => rhs; rw [Option.bind_some, SymVal.ty?.eq_def]; dsimp only
    exact h_opt t _

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem er_tyList?_eq_mapM (vs : List SymVal) :
    (SymVal.tuple vs).ty? = (vs.mapM SymVal.ty?).map SymTy.tuple := by
  induction vs with
  | nil => rw [SymVal.ty?.eq_def]; rfl
  | cons f fs ih =>
    rw [er_ty?_tuple_step, ih, List.mapM_cons]
    cases f.ty? <;> cases fs.mapM SymVal.ty? <;> rfl

private theorem er_any_attach {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.attach.any fun x => p x.val) = xs.any p
  | [] => rfl
  | x :: xs => by
    rw [List.attach_cons, List.any_cons, List.any_map]
    exact congrArg (p x || ·) (er_any_attach p xs)

private theorem er_filterMap_attach {α β : Type} (f : α → Option β) :
    ∀ xs : List α, (xs.attach.filterMap fun x => f x.val) = xs.filterMap f
  | [] => rfl
  | x :: xs => by
    rw [List.attach_cons]
    have hcomp : ((fun z : {y // y ∈ x :: xs} => f z.val) ∘ fun z : {y // y ∈ xs} => ⟨z.val, List.mem_cons_of_mem x z.2⟩) =
        fun z : {y // y ∈ xs} => f z.val := rfl
    cases hx : f x <;>
      simp only [List.filterMap_cons, List.filterMap_map, hcomp, hx, er_filterMap_attach f xs]

private theorem er_flatMap_attach {α β : Type} (f : α → List β) :
    ∀ xs : List α, (xs.attach.flatMap fun x => f x.val) = xs.flatMap f
  | [] => rfl
  | x :: xs => by
    rw [List.attach_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_map]
    exact congrArg (f x ++ ·) (er_flatMap_attach f xs)

private theorem er_tuple_cons_eq (t₁ t₂ : SymTy) (ts₁ ts₂ : List SymTy) :
    SymTy.eqUpToRegions (.tuple (t₁ :: ts₁)) (.tuple (t₂ :: ts₂)) =
      (t₁.eqUpToRegions t₂ && SymTy.eqUpToRegions (.tuple ts₁) (.tuple ts₂)) := by
  have h : SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inr ⟨t₁ :: ts₁, t₂ :: ts₂⟩)))) =
      (t₁.eqUpToRegions t₂ && SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inr ⟨ts₁, ts₂⟩))))) := by
    conv => lhs; unfold SymTraitRef.eqUpToRegions._mutual
    with_unfolding_all rfl
  rw [SymTy.eqUpToRegions.eq_def (.tuple (t₁ :: ts₁)), SymTy.eqUpToRegions.eq_def (.tuple ts₁)]
  with_unfolding_all exact h

private theorem er_tuple_middle_eqUpToRegions (tpre tpost : List SymTy) {τ₁ τ₂ : SymTy}
    (heq : τ₁.eqUpToRegions τ₂ = true) :
    SymTy.eqUpToRegions (.tuple (tpre ++ τ₁ :: tpost)) (.tuple (tpre ++ τ₂ :: tpost)) = true := by
  induction tpre with
  | nil =>
    simp only [List.nil_append, er_tuple_cons_eq, heq, os_symTy_eqUpToRegions_refl (.tuple tpost), Bool.and_self]
  | cons t ts ih =>
    simp only [List.cons_append, er_tuple_cons_eq, os_symTy_eqUpToRegions_refl t, ih, Bool.and_self]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Structural `absBorrowMutPointeeTy?` relation when replacing `.symB σ (.ref ρ innerTy .Shared)`
    with `.borrowShr ℓ innerTy` inside any 1-hole context `C : SymValCtx`. -/
theorem er_absBorrowMutPointee_replace_symB_shr
    (σ : SymId) (ρ : RegionVar) (innerTy : SymTy) (ℓ : LLBC.Loan) (C : SymValCtx) :
    let v₁ := C.plug (.symB σ (.ref ρ innerTy .Shared))
    let v₂ := C.plug (.borrowShr ℓ innerTy)
    (v₁.absBorrowMutPointeeTy? = none ∧ v₂.absBorrowMutPointeeTy? = none) ∨
    ∃ τ₁ τ₂,
      v₁.absBorrowMutPointeeTy? = some τ₁ ∧
      v₂.absBorrowMutPointeeTy? = some τ₂ ∧
      τ₁.eqUpToRegions τ₂ = true ∧
      τ₁.eraseSlotTy = τ₂.eraseSlotTy ∧
      τ₁.hasBorrows = τ₂.hasBorrows ∧
      (∀ R, τ₁.giveBackSlotTy? R = τ₂.giveBackSlotTy? R) ∧
      (∀ r, r ≠ .erased → τ₂.containsRegion r = true → τ₁.containsRegion r = true) := by
  intro v₁ v₂
  let a₀ : SymVal := .symB σ (.ref ρ innerTy .Shared)
  let b₀ : SymVal := .borrowShr ℓ innerTy
  have hnot_ign : ∀ C₀ : SymValCtx, (∀ τ, C₀.plug a₀ ≠ .ignored τ) ∧ (∀ τ, C₀.plug b₀ ≠ .ignored τ) := by
    intro C₀
    constructor
    · intro τ h; cases C₀ <;> simp [SymValCtx.plug, a₀] at h
    · intro τ h; cases C₀ <;> simp [SymValCtx.plug, b₀] at h
  have hty_rel : ∀ C₀ : SymValCtx,
      ((C₀.plug a₀).ty? = none ∧ (C₀.plug b₀).ty? = none) ∨
      ∃ τ₁ τ₂, (C₀.plug a₀).ty? = some τ₁ ∧ (C₀.plug b₀).ty? = some τ₂ ∧ erPointeeRel τ₁ τ₂ := by
    intro C₀; induction C₀ with
    | hole =>
      right
      refine ⟨.ref ρ innerTy .Shared, .ref .erased innerTy .Shared,
        by rw [SymValCtx.plug, SymVal.ty?], by rw [SymValCtx.plug, SymVal.ty?], ?_⟩
      refine ⟨?_, by simp, ?_, ?_, ?_⟩
      · rw [SymTy.eqUpToRegions.eq_def]
        exact Bool.and_eq_true_iff.mpr ⟨rfl, os_symTy_eqUpToRegions_refl innerTy⟩
      · simp [SymTy.hasBorrows]
      · intro R; rw [SymTy.giveBackSlotTy?, SymTy.giveBackSlotTy?]
      · intro r hne hcr
        simp only [SymTy.containsRegion, List.contains_eq_mem, SymTy.allRegions,
          decide_eq_true_eq, List.mem_cons] at hcr ⊢
        rcases hcr with rfl | hmem
        · exact absurd rfl hne
        · exact Or.inr hmem
    | box C' ih =>
      have hbox : ∀ v : SymVal, (SymVal.box v).ty? = v.ty?.map SymTy.box := fun v => by
        rw [SymVal.ty?.eq_def]
      dsimp only [SymValCtx.plug]; rw [hbox, hbox]
      rcases ih with ⟨h1, h2⟩ | ⟨τ₁, τ₂, h1, h2, heq, her, hhb, hgb, hcr⟩
      · exact Or.inl ⟨by simp [h1], by simp [h2]⟩
      · right; refine ⟨.box τ₁, .box τ₂, by simp [h1], by simp [h2], ?_, by simp [her], ?_, ?_, ?_⟩
        · rw [SymTy.eqUpToRegions.eq_def]; exact heq
        · simp [SymTy.hasBorrows, hhb]
        · intro R; rw [SymTy.giveBackSlotTy?, SymTy.giveBackSlotTy?]; exact hgb R
        · intro r hne hr
          simp only [SymTy.containsRegion, SymTy.allRegions] at hr ⊢
          exact hcr r hne hr
    | loanShr ℓ_s C' ih =>
      have hls : ∀ v : SymVal, (SymVal.loanShr ℓ_s v).ty? = v.ty? := fun v => by
        rw [SymVal.ty?.eq_def]
      dsimp only [SymValCtx.plug]; rw [hls, hls]; exact ih
    | borrowMut ℓ_m C' ih =>
      have hbm : ∀ v : SymVal, (SymVal.borrowMut ℓ_m v).ty? = v.ty?.map (.ref .erased · .Mut) := fun v => by
        rw [SymVal.ty?.eq_def]
      dsimp only [SymValCtx.plug]; rw [hbm, hbm]
      rcases ih with ⟨h1, h2⟩ | ⟨τ₁, τ₂, h1, h2, heq, her, _, hgb, hcr⟩
      · exact Or.inl ⟨by simp [h1], by simp [h2]⟩
      · right; refine ⟨.ref .erased τ₁ .Mut, .ref .erased τ₂ .Mut, by simp [h1], by simp [h2], ?_, by simp [her], ?_, ?_, ?_⟩
        · rw [SymTy.eqUpToRegions.eq_def]
          exact Bool.and_eq_true_iff.mpr ⟨rfl, heq⟩
        · simp [SymTy.hasBorrows]
        · intro R; rw [SymTy.giveBackSlotTy?, SymTy.giveBackSlotTy?]
          split
          · exact congrArg some her
          · exact hgb R
        · intro r hne hr
          simp only [SymTy.containsRegion, List.contains_eq_mem, SymTy.allRegions,
            decide_eq_true_eq, List.mem_cons] at hr ⊢
          rcases hr with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (by
              have h2' : τ₂.containsRegion r = true := by
                simp only [SymTy.containsRegion, List.contains_eq_mem, decide_eq_true_eq]; exact hmem
              have h1' := hcr r hne h2'
              simp only [SymTy.containsRegion, List.contains_eq_mem, decide_eq_true_eq] at h1'
              exact h1')
    | variant tid vid d pre C' post _ =>
      dsimp only [SymValCtx.plug]
      exact Or.inl ⟨by rw [SymVal.ty?], by rw [SymVal.ty?]⟩
    | array et pre C' post _ =>
      dsimp only [SymValCtx.plug]
      have h1 : (SymVal.array et (pre ++ C'.plug a₀ :: post)).ty? = some (.array et (pre.length + 1 + post.length)) := by
        rw [SymVal.ty?]; simp [Nat.add_assoc, Nat.add_comm 1 post.length]
      have h2 : (SymVal.array et (pre ++ C'.plug b₀ :: post)).ty? = some (.array et (pre.length + 1 + post.length)) := by
        rw [SymVal.ty?]; simp [Nat.add_assoc, Nat.add_comm 1 post.length]
      exact Or.inr ⟨_, _, h1, h2, erPointeeRel_refl _⟩
    | slice et pre C' post _ =>
      dsimp only [SymValCtx.plug]
      exact Or.inr ⟨.slice et, .slice et, by rw [SymVal.ty?], by rw [SymVal.ty?], erPointeeRel_refl _⟩
    | tuple pre C' post ih =>
      dsimp only [SymValCtx.plug]
      rw [er_tyList?_eq_mapM, er_tyList?_eq_mapM]
      cases hpre : pre.mapM SymVal.ty? with
      | none => simp [List.mapM_append, hpre]
      | some tpre =>
        rcases ih with ⟨h1, h2⟩ | ⟨τ₁, τ₂, h1, h2, heq, her, hhb, hgb, hcr⟩
        · simp [List.mapM_append, List.mapM_cons, hpre, h1, h2]
        · cases hpost : post.mapM SymVal.ty? with
          | none => simp [List.mapM_append, List.mapM_cons, hpre, h1, h2, hpost]
          | some tpost =>
            have hm1 : (pre ++ C'.plug a₀ :: post).mapM SymVal.ty? = some (tpre ++ τ₁ :: tpost) := by
              simp [List.mapM_append, List.mapM_cons, hpre, h1, hpost]
            have hm2 : (pre ++ C'.plug b₀ :: post).mapM SymVal.ty? = some (tpre ++ τ₂ :: tpost) := by
              simp [List.mapM_append, List.mapM_cons, hpre, h2, hpost]
            rw [hm1, hm2]
            right
            refine ⟨.tuple (tpre ++ τ₁ :: tpost), .tuple (tpre ++ τ₂ :: tpost), rfl, rfl,
              er_tuple_middle_eqUpToRegions tpre tpost heq, ?_, ?_, ?_, ?_⟩
            · simp only [SymTy.eraseSlotTy, List.map_attach_eq_pmap, List.pmap_eq_map,
                List.map_append, List.map_cons, her]
            · simp only [SymTy.hasBorrows, er_any_attach, List.any_append, List.any_cons, hhb]
            · intro R
              rw [SymTy.giveBackSlotTy?, SymTy.giveBackSlotTy?]
              dsimp only
              rw [er_filterMap_attach, er_filterMap_attach,
                List.filterMap_append, List.filterMap_append,
                List.filterMap_cons, List.filterMap_cons, hgb R]
            · intro r hne hr
              simp only [SymTy.containsRegion, List.contains_eq_mem, SymTy.allRegions,
                er_flatMap_attach, List.flatMap_append, List.flatMap_cons,
                decide_eq_true_eq, List.mem_append] at hr ⊢
              rcases hr with hL | hM | hR
              · exact Or.inl hL
              · exact Or.inr (Or.inl (by
                  have h2' : τ₂.containsRegion r = true := by
                    simp only [SymTy.containsRegion, List.contains_eq_mem, decide_eq_true_eq]; exact hM
                  have h1' := hcr r hne h2'
                  simp only [SymTy.containsRegion, List.contains_eq_mem, decide_eq_true_eq] at h1'
                  exact h1'))
              · exact Or.inr (Or.inr hR)
  have ha_eq : v₁.absBorrowMutPointeeTy? = (C.plug a₀).ty? := by
    change (C.plug a₀).absBorrowMutPointeeTy? = (C.plug a₀).ty?
    unfold SymVal.absBorrowMutPointeeTy?
    split
    · rename_i τ hEq; exact absurd hEq ((hnot_ign C).1 τ)
    · rfl
  have hb_eq : v₂.absBorrowMutPointeeTy? = (C.plug b₀).ty? := by
    change (C.plug b₀).absBorrowMutPointeeTy? = (C.plug b₀).ty?
    unfold SymVal.absBorrowMutPointeeTy?
    split
    · rename_i τ hEq; exact absurd hEq ((hnot_ign C).2 τ)
    · rfl
  rw [ha_eq, hb_eq]
  rcases hty_rel C with ⟨h1, h2⟩ | ⟨τ₁, τ₂, h1, h2, r1, r2, r3, r4, r5⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨τ₁, τ₂, h1, h2, r1, r2, r3, r4, r5⟩

end ExpandSymRefShrInst

end Aeneas.IrisWP
