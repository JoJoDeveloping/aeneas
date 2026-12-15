import Proofs.Aeneas.Sym.Checker.DagOutlivesPrepExpr

/-!
# Certified Call-Site & Join-Branch Checkers (`Aeneas.Sym.Checker.DagOutlivesPrepCall`)

Subsection 2C.2 of `M39` atop `Proofs.Aeneas.Sym.Checker.DagOutlivesPrepExpr`:

- `dagPrep_callArgToAbs?` / `dagPrep_callArgsToAbs?` / `_sound`,
  `dagPrep_projOutputDagBuild?_sound`, `dagPrep_callerOutlivesOk` / `_sound`,
  `dagPrep_checkCallSite?` / `_sound`, and `checkJoinBranchesWithEnv?` / `_sound`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym.Checker

open Aeneas.Sym
open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg

section BodyAndFunctionChecker

open Aeneas.ITree
open Aeneas.Std
open _root_.ITree (Effect ITree)
open _root_.MiniRust.Iris (termE)

/-! ### 2C.2 `CallSiteAbsMatch`, `JoinBranchesWithEnv`, & Disjointness Helpers -/

private theorem dagPrep_mem_if_singleton {α : Type _} {c : Bool} {x y : α}
    (h : y ∈ (if c then [x] else [])) : y = x := by
  split at h
  · simp only [List.mem_singleton] at h; exact h
  · cases h

private theorem dagPrep_appendDedupLoanShr_mem {xs ys : List AbsProjEntry} {e : AbsProjEntry}
    (h : e ∈ dagAppendDedupLoanShr xs ys) : e ∈ xs ∨ e ∈ ys := by
  dsimp only [dagAppendDedupLoanShr] at h
  rcases List.mem_append.mp h with h1 | h2
  · exact .inl h1
  · exact .inr (List.mem_filter.mp h2).1

private theorem dagPrep_allRegions_tuple {xs : List SymTy} :
    (SymTy.tuple xs).allRegions = xs.flatMap SymTy.allRegions := by
  simp only [SymTy.allRegions]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.attach_cons, List.flatMap_map, ih]

private theorem dagPrep_projRegions_mem_allRegions {τ : SymTy} {r : RegionVar}
    (hr : r ∈ τ.projRegions) : r ∈ τ.allRegions := by
  dsimp only [SymTy.projRegions] at hr
  simp only [List.mem_filter, List.mem_eraseDups] at hr
  exact hr.1

mutual
  /-- Computable `CallArgToAbs` matcher for caller arguments at call sites. -/
  def dagPrep_callArgToAbs? (krate : Crate) (opaqueAdts : List TypeDeclId) (Ω_in : SymState)
      (τ : SymTy) (v : SymVal) :
      Option ((RegionVar → List AbsProjEntry) × (RegionVar → List AbsProjEntry)) :=
    if !τ.hasBorrows then
      if v.hasNoLoansOrBorrows && valMatchesErasedTy krate opaqueAdts v τ then
        some ((fun _ => []), (fun _ => []))
      else none
    else
      match τ, v with
      | .tuple τs, .tuple vs => dagPrep_callArgsToAbs? krate opaqueAdts Ω_in τs vs
      | .box τ_in, .box v_in => dagPrep_callArgToAbs? krate opaqueAdts Ω_in τ_in v_in
      | .pattern τ_in _, _ => dagPrep_callArgToAbs? krate opaqueAdts Ω_in τ_in v
      | .ref ρ τ_in .Shared, .borrowShr ℓ ty' =>
        if ρ == .erased then
          if !τ_in.hasBorrows && τ_in.eqUpToRegions ty' && (Ω_in.getStaticLoan? ℓ).isSome then
            some ((fun _ => []), (fun _ => []))
          else none
        else if !τ_in.hasBorrows && τ_in.eqUpToRegions ty' then
          some ((fun ρ' => if ρ' == ρ then [.borrowShr ℓ τ_in] else []), (fun _ => []))
        else if τ_in.hasBorrows && τ_in.canUnfoldShared && τ_in.eqUpToRegions ty' then
          match findLoanShr? Ω_in ℓ with
          | none => none
          | some t_loan =>
            if !t_loan.isHoleTarget then none
            else match t_loan.read? Ω_in with
            | some (.loanShr ℓ' snap) =>
              if ℓ' == ℓ then
                (dagPrep_callArgToAbs? krate opaqueAdts Ω_in τ_in snap).map fun (A_in, P_in) =>
                  ((fun ρ' => dagAppendDedupLoanShr (if ρ' == ρ then [.borrowShr ℓ τ_in] else []) (A_in ρ')), P_in)
              else none
            | _ => none
        else none
      | .ref ρ τ_in .Mut, .borrowMut ℓ v_in =>
        if ρ == .erased then none
        else if !τ_in.hasBorrows then
          if !v_in.hasLoans && !v_in.hasBorrows && valMatchesErasedTy krate opaqueAdts v_in τ_in then
            some ((fun ρ' => if ρ' == ρ then [.borrowMut ℓ (.ignored τ_in)] else []), (fun _ => []))
          else none
        else match v_in with
        | .symB σ τ_sv =>
          if τ_in.nestedMutShapeOk && !τ_in.containsRegion ρ && τ_in.dagNoSelfNestedMut &&
             τ_in.noRefInRef && (τ_in == τ_sv) then
            some
              ((fun r => (if r == ρ then [.borrowMut ℓ (.ignored τ_in)] else []) ++
                  (if r != .erased && τ_in.containsRegion r then [.projBorrows σ τ_in [r]] else [])),
               (fun _ => []))
          else none
        | _ => none
      | _, .symB σ τ_sv =>
        if τ.flatMut && τ.isSymProjHeadDag && τ.noRefInRef && (τ == τ_sv) then
          some ((fun r => if r != .erased && τ.containsRegion r then [.projBorrows σ τ [r]] else []), (fun _ => []))
        else none
      | _, _ => none
  termination_by sizeOf τ

  /-- List-wise computable `CallArgsToAbs` matcher. -/
  def dagPrep_callArgsToAbs? (krate : Crate) (opaqueAdts : List TypeDeclId) (Ω_in : SymState)
      (τs : List SymTy) (vs : List SymVal) :
      Option ((RegionVar → List AbsProjEntry) × (RegionVar → List AbsProjEntry)) :=
    match τs, vs with
    | [], [] => some ((fun _ => []), (fun _ => []))
    | τ :: τs', v :: vs' =>
      match dagPrep_callArgToAbs? krate opaqueAdts Ω_in τ v with
      | none => none
      | some (Ah, Ph) =>
        (dagPrep_callArgsToAbs? krate opaqueAdts Ω_in τs' vs').map fun (At, Pt) =>
          ((fun ρ => Ah ρ ++ At ρ), (fun ρ => Ph ρ ++ Pt ρ))
    | _, _ => none
  termination_by sizeOf τs
end

mutual
  theorem dagPrep_callArgToAbs?_sound {krate : Crate} {opaqueAdts : List TypeDeclId} {Ω_in : SymState}
      (τ : SymTy) (v : SymVal) (A P : RegionVar → List AbsProjEntry)
      (h : dagPrep_callArgToAbs? krate opaqueAdts Ω_in τ v = some (A, P)) :
      CallArgToAbs krate opaqueAdts Ω_in τ v A P ∧
        (∀ ρ, (A ρ).isEmpty = false → ρ ∈ τ.allRegions) ∧
        (∀ ρ, (P ρ).isEmpty = false → ρ ∈ τ.allRegions) := by
    rw [dagPrep_callArgToAbs?.eq_def] at h
    cases hnb : τ.hasBorrows
    · simp only [hnb, Bool.not_false, ↓reduceIte] at h
      obtain ⟨hcond, h1⟩ := dp_ite_some h
      simp only [Bool.and_eq_true] at hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      exact ⟨.plain hnb hcond.1 hcond.2, fun _ hr => by simp at hr, fun _ hr => by simp at hr⟩
    · simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases τ with
      | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never =>
        simp [SymTy.hasBorrows] at hnb
      | array _ _ | slice _ =>
        cases v <;> simp only at h <;> try contradiction
        obtain ⟨hcond, _⟩ := dp_ite_some h
        simp [SymTy.isSymProjHeadDag] at hcond
      | tuple τs =>
        cases v with
        | tuple vs =>
          obtain ⟨hc, ha, hp⟩ := dagPrep_callArgsToAbs?_sound τs vs A P h
          refine ⟨.tuple hc, ?_, ?_⟩
          · intro ρ hr; rw [dagPrep_allRegions_tuple]; exact ha ρ hr
          · intro ρ hr; rw [dagPrep_allRegions_tuple]; exact hp ρ hr
        | symB σ τ_sv =>
          dsimp only at h
          obtain ⟨hcond, _⟩ := dp_ite_some h
          simp [SymTy.isSymProjHeadDag] at hcond
        | _ => cases h
      | box τ_in =>
        have hbi : τ_in.hasBorrows = true := by simpa [SymTy.hasBorrows] using hnb
        cases v with
        | box v_in =>
          obtain ⟨hc, ha, hp⟩ := dagPrep_callArgToAbs?_sound τ_in v_in A P h
          exact ⟨.box hbi hc, by simpa [SymTy.allRegions] using ha, by simpa [SymTy.allRegions] using hp⟩
        | symB σ τ_sv =>
          dsimp only at h
          obtain ⟨hcond, _⟩ := dp_ite_some h
          simp [SymTy.isSymProjHeadDag] at hcond
        | _ => cases h
      | pattern τ_in pat =>
        have hbi : τ_in.hasBorrows = true := by simpa [SymTy.hasBorrows] using hnb
        obtain ⟨hc, ha, hp⟩ := dagPrep_callArgToAbs?_sound τ_in v A P h
        exact ⟨.pattern hbi hc, by simpa [SymTy.allRegions] using ha, by simpa [SymTy.allRegions] using hp⟩
      | ref ρ τ_in kind =>
        cases kind with
        | Shared =>
          cases v with
          | borrowShr ℓ ty' =>
            dsimp only at h
            by_cases her : (ρ == .erased) = true
            · simp only [her, ↓reduceIte] at h
              have rflρ : ρ = .erased := beq_iff_eq.mp her; subst rflρ
              obtain ⟨hcond, h1⟩ := dp_ite_some h
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
              simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
              exact ⟨.sharedStatic hcond.1.1 ⟨hcond.1.2, hcond.2⟩, fun _ hr => by simp at hr, fun _ hr => by simp at hr⟩
            · have herF : (ρ == .erased) = false := Bool.eq_false_iff.mpr her
              have hne : ρ ≠ .erased := fun he => by subst he; cases herF
              simp only [herF, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hc1 : (!τ_in.hasBorrows && τ_in.eqUpToRegions ty') = true
              · simp only [hc1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc1
                refine ⟨.shared hne hc1.1 hc1.2, fun r hr => ?_, fun _ hr => by simp at hr⟩
                dsimp only at hr; split at hr
                · rename_i hreq; rw [beq_iff_eq.mp hreq]; simp [SymTy.allRegions]
                · simp at hr
              · have hc1F : (!τ_in.hasBorrows && τ_in.eqUpToRegions ty') = false := Bool.eq_false_iff.mpr hc1
                simp only [hc1F, Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨hc2, h⟩ := dp_ite_some h
                simp only [Bool.and_eq_true] at hc2
                cases hf : findLoanShr? Ω_in ℓ with
                | none => rw [hf] at h; cases h
                | some t_loan =>
                  rw [hf] at h; dsimp only at h
                  obtain ⟨ht', h⟩ := dp_ite_none_some h
                  have ht : t_loan.isHoleTarget = true := by cases htc : t_loan.isHoleTarget <;> simp_all
                  cases hread : t_loan.read? Ω_in with
                  | none => rw [hread] at h; cases h
                  | some vl =>
                    cases vl with
                    | loanShr ℓ' snap =>
                      rw [hread] at h; dsimp only at h
                      obtain ⟨hleq, h⟩ := dp_ite_some h
                      simp only [beq_iff_eq] at hleq; subst hleq
                      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
                      rcases h with ⟨⟨A_in, P_in⟩, hin, rfl, rfl⟩
                      obtain ⟨hci, hai, hpi⟩ := dagPrep_callArgToAbs?_sound τ_in snap A_in P_in hin
                      refine ⟨.sharedUnfold hne hc2.1.1 hc2.1.2 hc2.2 hf ht hread hci, fun r hr => ?_,
                        fun r hr => by simp only [SymTy.allRegions]; exact List.mem_cons_of_mem _ (hpi r hr)⟩
                      dsimp only at hr
                      cases he : dagAppendDedupLoanShr (if r == ρ then [.borrowShr ℓ' τ_in] else []) (A_in r) with
                      | nil => rw [he] at hr; simp at hr
                      | cons x xs =>
                        rcases dagPrep_appendDedupLoanShr_mem (he ▸ List.mem_cons_self) with h1 | h2
                        · split at h1
                          · rename_i hreq; rw [beq_iff_eq.mp hreq]; simp [SymTy.allRegions]
                          · cases h1
                        · simp only [SymTy.allRegions]
                          exact List.mem_cons_of_mem _ (hai r (by cases hA : A_in r <;> simp_all))
                    | _ => rw [hread] at h; cases h
          | symB σ τ_sv =>
            dsimp only at h; obtain ⟨hcond, _⟩ := dp_ite_some h; simp [SymTy.isSymProjHeadDag] at hcond
          | _ => cases h
        | Mut =>
          cases v with
          | borrowMut ℓ v_in =>
            dsimp only at h
            obtain ⟨herF, h⟩ := dp_ite_none_some h
            have hne : ρ ≠ .erased := fun he => by subst he; cases herF
            cases hbi : τ_in.hasBorrows with
            | false =>
              simp only [hbi, Bool.not_false, ↓reduceIte] at h
              obtain ⟨hcond, h1⟩ := dp_ite_some h
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
              simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
              refine ⟨.«mut» hne hbi ⟨hcond.1.1, hcond.1.2⟩ hcond.2, fun r hr => ?_, fun _ hr => by simp at hr⟩
              dsimp only at hr; split at hr
              · rename_i hreq; rw [beq_iff_eq.mp hreq]; simp [SymTy.allRegions]
              · simp at hr
            | true =>
              simp only [hbi, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases v_in with
              | symB σ τ_sv =>
                dsimp only at h
                obtain ⟨hcond, h1⟩ := dp_ite_some h
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
                simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
                refine ⟨.refMutNestedSym hne hbi hcond.1.1.1.1 hcond.1.1.1.2 hcond.1.1.2 hcond.1.2 hcond.2,
                  fun r hr => ?_, fun _ hr => by simp at hr⟩
                · dsimp only at hr
                  cases hre : (r == ρ)
                  · simp only [hre, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hr
                    split at hr
                    · rename_i hc
                      simp only [Bool.and_eq_true] at hc
                      simp only [SymTy.allRegions]
                      exact List.mem_cons_of_mem _ ((SymTy.containsRegion_iff_mem_allRegions r τ_in).mp hc.2)
                    · simp at hr
                  · rw [beq_iff_eq.mp hre]; simp [SymTy.allRegions]
              | _ => cases h
          | symB σ τ_sv =>
            dsimp only at h; obtain ⟨hcond, _⟩ := dp_ite_some h; simp [SymTy.isSymProjHeadDag] at hcond
          | _ => cases h
      | adt _ _ _ _ _ | traitType _ _ =>
        cases v with
        | symB σ τ_sv =>
          dsimp only at h
          obtain ⟨hcond, h1⟩ := dp_ite_some h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
          refine ⟨.symProj hnb hcond.1.1.1 hcond.1.1.2 hcond.1.2 hcond.2, fun r hr => ?_, fun _ hr => by simp at hr⟩
          dsimp only at hr; split at hr
          · rename_i hc; simp only [Bool.and_eq_true] at hc
            exact (SymTy.containsRegion_iff_mem_allRegions r _).mp hc.2
          · simp at hr
        | _ => cases h
  termination_by sizeOf τ

  theorem dagPrep_callArgsToAbs?_sound {krate : Crate} {opaqueAdts : List TypeDeclId} {Ω_in : SymState}
      (τs : List SymTy) (vs : List SymVal) (A P : RegionVar → List AbsProjEntry)
      (h : dagPrep_callArgsToAbs? krate opaqueAdts Ω_in τs vs = some (A, P)) :
      CallArgsToAbs krate opaqueAdts Ω_in τs vs A P ∧
        (∀ ρ, (A ρ).isEmpty = false → ρ ∈ τs.flatMap SymTy.allRegions) ∧
        (∀ ρ, (P ρ).isEmpty = false → ρ ∈ τs.flatMap SymTy.allRegions) := by
    rw [dagPrep_callArgsToAbs?.eq_def] at h
    cases τs with
    | nil =>
      cases vs with
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨.nil, fun _ hr => by simp at hr, fun _ hr => by simp at hr⟩
      | cons _ _ => cases h
    | cons τ τs' =>
      cases vs with
      | nil => cases h
      | cons v vs' =>
        dsimp only at h
        cases hh : dagPrep_callArgToAbs? krate opaqueAdts Ω_in τ v with
        | none => rw [hh] at h; cases h
        | some p1 =>
          rcases p1 with ⟨Ah, Ph⟩
          rw [hh] at h; dsimp only at h
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          rcases h with ⟨⟨At, Pt⟩, htl, rfl, rfl⟩
          obtain ⟨hch, hah, hph⟩ := dagPrep_callArgToAbs?_sound τ v Ah Ph hh
          obtain ⟨hct, hat, hpt⟩ := dagPrep_callArgsToAbs?_sound τs' vs' At Pt htl
          refine ⟨.cons hch hct, fun r hr => ?_, fun r hr => ?_⟩
          · dsimp only at hr
            cases he : Ah r ++ At r with
            | nil => rw [he] at hr; simp at hr
            | cons x xs =>
              rcases List.mem_append.mp (he ▸ List.mem_cons_self) with h1 | h2
              · exact List.mem_append_left _ (hah r (by cases ha' : Ah r <;> simp_all))
              · exact List.mem_append_right _ (hat r (by cases ha' : At r <;> simp_all))
          · dsimp only at hr
            cases he : Ph r ++ Pt r with
            | nil => rw [he] at hr; simp at hr
            | cons x xs =>
              rcases List.mem_append.mp (he ▸ List.mem_cons_self) with h1 | h2
              · exact List.mem_append_left _ (hph r (by cases hp' : Ph r <;> simp_all))
              · exact List.mem_append_right _ (hpt r (by cases hp' : Pt r <;> simp_all))
  termination_by sizeOf τs
end

private theorem dpRange_nil (st : InitGenState) :
    InitGenRange st st [] (fun _ => []) (fun _ => []) [] where
  symMono := Nat.le_refl _; loanMono := Nat.le_refl _
  symBound _ h := by rcases h with h | ⟨_, _, hm, _⟩ | ⟨_, _, hm, _⟩; simp at h; cases hm; cases hm
  loanBound _ h := by rcases h with h | ⟨_, _, hm, _⟩ | ⟨_, _, hm, _⟩ | hm; simp at h; cases hm; cases hm; cases hm
  staticNodup := .nil

private theorem dpRange_sym1 {st : InitGenState} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry}
    (hs_v : ∀ v ∈ vs, ∀ σ, v.containsSym σ = true → σ = st.nextSym)
    (hs_A : ∀ ρ, ∀ e ∈ A ρ, ∀ σ, e.containsSym σ = true → σ = st.nextSym)
    (hs_P : ∀ ρ, ∀ e ∈ P ρ, ∀ σ, e.containsSym σ = true → σ = st.nextSym)
    (hl_v : ∀ v ∈ vs, ∀ ℓ, v.containsLoan ℓ = true → False)
    (hl_A : ∀ ρ, ∀ e ∈ A ρ, ∀ ℓ, e.containsLoan ℓ = true → False)
    (hl_P : ∀ ρ, ∀ e ∈ P ρ, ∀ ℓ, e.containsLoan ℓ = true → False) :
    InitGenRange st { st with nextSym := st.nextSym + 1 } vs A P [] where
  symMono := Nat.le_succ _; loanMono := Nat.le_refl _
  symBound σ hσ := by
    have heq : σ = st.nextSym := by
      rcases hσ with hs | ⟨ρ, e, he, hcs⟩ | ⟨ρ, e, he, hcs⟩
      · obtain ⟨v, hv, hcv⟩ := List.any_eq_true.mp hs; exact hs_v v hv σ hcv
      · exact hs_A ρ e he σ hcs
      · exact hs_P ρ e he σ hcs
    subst heq; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  loanBound ℓ hℓ := by
    exfalso; rcases hℓ with hl | ⟨ρ, e, he, hcl⟩ | ⟨ρ, e, he, hcl⟩ | hS
    · obtain ⟨v, hv, hcl⟩ := List.any_eq_true.mp hl; exact hl_v v hv ℓ hcl
    · exact hl_A ρ e he ℓ hcl
    · exact hl_P ρ e he ℓ hcl
    · cases hS
  staticNodup := .nil

private theorem dpRange_loan1 {st : InitGenState} {vs : List SymVal}
    {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (hs_v : ∀ v ∈ vs, ∀ σ, v.containsSym σ = true → False)
    (hs_A : ∀ ρ, ∀ e ∈ A ρ, ∀ σ, e.containsSym σ = true → False)
    (hs_P : ∀ ρ, ∀ e ∈ P ρ, ∀ σ, e.containsSym σ = true → False)
    (hl_v : ∀ v ∈ vs, ∀ ℓ, v.containsLoan ℓ = true → ℓ = st.nextLoan)
    (hl_A : ∀ ρ, ∀ e ∈ A ρ, ∀ ℓ, e.containsLoan ℓ = true → ℓ = st.nextLoan)
    (hl_P : ∀ ρ, ∀ e ∈ P ρ, ∀ ℓ, e.containsLoan ℓ = true → ℓ = st.nextLoan)
    (hl_S : ∀ ℓ ∈ S.map Prod.fst, ℓ = st.nextLoan) (hnd : (S.map Prod.fst).Nodup) :
    InitGenRange st { st with nextLoan := st.nextLoan + 1 } vs A P S where
  symMono := Nat.le_refl _; loanMono := Nat.le_succ _
  symBound σ hσ := by
    exfalso; rcases hσ with hs | ⟨ρ, e, he, hcs⟩ | ⟨ρ, e, he, hcs⟩
    · obtain ⟨v, hv, hcv⟩ := List.any_eq_true.mp hs; exact hs_v v hv σ hcv
    · exact hs_A ρ e he σ hcs
    · exact hs_P ρ e he σ hcs
  loanBound ℓ hℓ := by
    have heq : ℓ = st.nextLoan := by
      rcases hℓ with hl | ⟨ρ, e, he, hcl⟩ | ⟨ρ, e, he, hcl⟩ | hS
      · obtain ⟨v, hv, hcl⟩ := List.any_eq_true.mp hl; exact hl_v v hv ℓ hcl
      · exact hl_A ρ e he ℓ hcl
      · exact hl_P ρ e he ℓ hcl
      · exact hl_S ℓ hS
    subst heq; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  staticNodup := hnd

private theorem dpRange_symLoan1 {st : InitGenState} {vs : List SymVal}
    {A P : RegionVar → List AbsProjEntry}
    (hs_v : ∀ v ∈ vs, ∀ σ, v.containsSym σ = true → σ = st.nextSym)
    (hs_A : ∀ ρ, ∀ e ∈ A ρ, ∀ σ, e.containsSym σ = true → σ = st.nextSym)
    (hs_P : ∀ ρ, ∀ e ∈ P ρ, ∀ σ, e.containsSym σ = true → σ = st.nextSym)
    (hl_v : ∀ v ∈ vs, ∀ ℓ, v.containsLoan ℓ = true → ℓ = st.nextLoan)
    (hl_A : ∀ ρ, ∀ e ∈ A ρ, ∀ ℓ, e.containsLoan ℓ = true → ℓ = st.nextLoan)
    (hl_P : ∀ ρ, ∀ e ∈ P ρ, ∀ ℓ, e.containsLoan ℓ = true → ℓ = st.nextLoan) :
    InitGenRange st { nextSym := st.nextSym + 1, nextLoan := st.nextLoan + 1 } vs A P [] where
  symMono := Nat.le_succ _; loanMono := Nat.le_succ _
  symBound σ hσ := by
    have heq : σ = st.nextSym := by
      rcases hσ with hs | ⟨ρ, e, he, hcs⟩ | ⟨ρ, e, he, hcs⟩
      · obtain ⟨v, hv, hcv⟩ := List.any_eq_true.mp hs; exact hs_v v hv σ hcv
      · exact hs_A ρ e he σ hcs
      · exact hs_P ρ e he σ hcs
    subst heq; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  loanBound ℓ hℓ := by
    have heq : ℓ = st.nextLoan := by
      rcases hℓ with hl | ⟨ρ, e, he, hcl⟩ | ⟨ρ, e, he, hcl⟩ | hS
      · obtain ⟨v, hv, hcl⟩ := List.any_eq_true.mp hl; exact hl_v v hv ℓ hcl
      · exact hl_A ρ e he ℓ hcl
      · exact hl_P ρ e he ℓ hcl
      · cases hS
    subst heq; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  staticNodup := .nil

private theorem dpRange_weaken {st₀ st₁ st₀' st₁' : InitGenState} {vs : List SymVal}
    {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (h : InitGenRange st₀ st₁ vs A P S) (hs0 : st₀'.nextSym ≤ st₀.nextSym) (hl0 : st₀'.nextLoan ≤ st₀.nextLoan)
    (hs1 : st₁.nextSym ≤ st₁'.nextSym) (hl1 : st₁.nextLoan ≤ st₁'.nextLoan) : InitGenRange st₀' st₁' vs A P S where
  symMono := Nat.le_trans hs0 (Nat.le_trans h.symMono hs1)
  loanMono := Nat.le_trans hl0 (Nat.le_trans h.loanMono hl1)
  symBound σ hσ := let ⟨a, b⟩ := h.symBound σ hσ; ⟨Nat.le_trans hs0 a, Nat.lt_of_lt_of_le b hs1⟩
  loanBound ℓ hℓ := let ⟨a, b⟩ := h.loanBound ℓ hℓ; ⟨Nat.le_trans hl0 a, Nat.lt_of_lt_of_le b hl1⟩
  staticNodup := h.staticNodup

private theorem dpRange_disj {st₀ st₁ st₂ : InitGenState} {vs₀ vs₁ : List SymVal}
    {A₀ P₀ A₁ P₁ : RegionVar → List AbsProjEntry} {S₀ S₁ : List (LLBC.Loan × SymTy)}
    (h₀ : InitGenRange st₀ st₁ vs₀ A₀ P₀ S₀) (h₁ : InitGenRange st₁ st₂ vs₁ A₁ P₁ S₁) :
    (∀ σ, (vs₀.any (·.containsSym σ) = true ∨ AbsMapDag.containsSym A₀ σ ∨ AbsMapDag.containsSym P₀ σ) →
      (vs₁.any (·.containsSym σ)) = false ∧ ¬ AbsMapDag.containsSym A₁ σ ∧ ¬ AbsMapDag.containsSym P₁ σ) ∧
    (∀ ℓ, (vs₀.any (·.containsLoan ℓ) = true ∨ AbsMapDag.containsLoan A₀ ℓ ∨ AbsMapDag.containsLoan P₀ ℓ ∨ ℓ ∈ S₀.map Prod.fst) →
      (vs₁.any (·.containsLoan ℓ)) = false ∧ ¬ AbsMapDag.containsLoan A₁ ℓ ∧ ¬ AbsMapDag.containsLoan P₁ ℓ ∧ ℓ ∉ S₁.map Prod.fst) := by
  refine ⟨fun σ hσ => ?_, fun ℓ hℓ => ?_⟩
  · have hb0 := (h₀.symBound σ hσ).2
    refine ⟨?_, fun hm => absurd (Nat.lt_of_lt_of_le hb0 (h₁.symBound σ (Or.inr (Or.inl hm))).1) (Nat.lt_irrefl _),
      fun hm => absurd (Nat.lt_of_lt_of_le hb0 (h₁.symBound σ (Or.inr (Or.inr hm))).1) (Nat.lt_irrefl _)⟩
    cases hv : vs₁.any (·.containsSym σ)
    · rfl
    · exact absurd (Nat.lt_of_lt_of_le hb0 (h₁.symBound σ (Or.inl hv)).1) (Nat.lt_irrefl _)
  · have hb0 := (h₀.loanBound ℓ hℓ).2
    refine ⟨?_,
      fun hm => absurd (Nat.lt_of_lt_of_le hb0 (h₁.loanBound ℓ (Or.inr (Or.inl hm))).1) (Nat.lt_irrefl _),
      fun hm => absurd (Nat.lt_of_lt_of_le hb0 (h₁.loanBound ℓ (Or.inr (Or.inr (Or.inl hm)))).1) (Nat.lt_irrefl _),
      fun hm => absurd (Nat.lt_of_lt_of_le hb0 (h₁.loanBound ℓ (Or.inr (Or.inr (Or.inr hm)))).1) (Nat.lt_irrefl _)⟩
    cases hv : vs₁.any (·.containsLoan ℓ)
    · rfl
    · exact absurd (Nat.lt_of_lt_of_le hb0 (h₁.loanBound ℓ (Or.inl hv)).1) (Nat.lt_irrefl _)

private theorem dpRange_append {st₀ st₁ st₂ : InitGenState} {vs₁ vs₂ : List SymVal}
    {A₁ P₁ A₂ P₂ : RegionVar → List AbsProjEntry} {S₁ S₂ : List (LLBC.Loan × SymTy)}
    (h₁ : InitGenRange st₀ st₁ vs₁ A₁ P₁ S₁) (h₂ : InitGenRange st₁ st₂ vs₂ A₂ P₂ S₂) :
    InitGenRange st₀ st₂ (vs₁ ++ vs₂) (fun ρ => A₁ ρ ++ A₂ ρ) (fun ρ => P₁ ρ ++ P₂ ρ) (S₁ ++ S₂) := by
  have w₁ := dpRange_weaken h₁ (Nat.le_refl _) (Nat.le_refl _) h₂.symMono h₂.loanMono
  have w₂ := dpRange_weaken h₂ h₁.symMono h₁.loanMono (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨Nat.le_trans h₁.symMono h₂.symMono, Nat.le_trans h₁.loanMono h₂.loanMono, ?_, ?_, ?_⟩
  · rintro σ (hs | ⟨ρ, e, he, hcs⟩ | ⟨ρ, e, he, hcs⟩)
    · simp only [List.any_append, Bool.or_eq_true] at hs
      rcases hs with h | h; exact w₁.symBound σ (Or.inl h); exact w₂.symBound σ (Or.inl h)
    · rcases List.mem_append.mp he with h | h; exact w₁.symBound σ (Or.inr (Or.inl ⟨ρ, e, h, hcs⟩)); exact w₂.symBound σ (Or.inr (Or.inl ⟨ρ, e, h, hcs⟩))
    · rcases List.mem_append.mp he with h | h; exact w₁.symBound σ (Or.inr (Or.inr ⟨ρ, e, h, hcs⟩)); exact w₂.symBound σ (Or.inr (Or.inr ⟨ρ, e, h, hcs⟩))
  · rintro ℓ (hl | ⟨ρ, e, he, hcl⟩ | ⟨ρ, e, he, hcl⟩ | hS)
    · simp only [List.any_append, Bool.or_eq_true] at hl
      rcases hl with h | h; exact w₁.loanBound ℓ (Or.inl h); exact w₂.loanBound ℓ (Or.inl h)
    · rcases List.mem_append.mp he with h | h; exact w₁.loanBound ℓ (Or.inr (Or.inl ⟨ρ, e, h, hcl⟩)); exact w₂.loanBound ℓ (Or.inr (Or.inl ⟨ρ, e, h, hcl⟩))
    · rcases List.mem_append.mp he with h | h; exact w₁.loanBound ℓ (Or.inr (Or.inr (Or.inl ⟨ρ, e, h, hcl⟩))); exact w₂.loanBound ℓ (Or.inr (Or.inr (Or.inl ⟨ρ, e, h, hcl⟩)))
    · rw [List.map_append, List.mem_append] at hS
      rcases hS with h | h; exact w₁.loanBound ℓ (Or.inr (Or.inr (Or.inr h))); exact w₂.loanBound ℓ (Or.inr (Or.inr (Or.inr h)))
  · rw [List.map_append, List.nodup_append]
    exact ⟨h₁.staticNodup, h₂.staticNodup, fun a ha b hb heq => by
      subst heq; exact absurd (Nat.lt_of_lt_of_le (h₁.loanBound a (Or.inr (Or.inr (Or.inr ha)))).2
        (h₂.loanBound a (Or.inr (Or.inr (Or.inr hb)))).1) (Nat.lt_irrefl _)⟩

private theorem dpRange_wrapBox {st₀ st₁ : InitGenState} {v : SymVal}
    {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (h : InitGenRange st₀ st₁ [v] A P S) : InitGenRange st₀ st₁ [.box v] A P S where
  symMono := h.symMono; loanMono := h.loanMono
  symBound σ hσ := by rcases hσ with hs | hA | hP; exact h.symBound σ (Or.inl (by simpa [SymVal.containsSym] using hs)); exact h.symBound σ (Or.inr (Or.inl hA)); exact h.symBound σ (Or.inr (Or.inr hP))
  loanBound ℓ hℓ := by rcases hℓ with hl | hA | hP | hS; exact h.loanBound ℓ (Or.inl (by simpa [SymVal.containsLoan] using hl)); exact h.loanBound ℓ (Or.inr (Or.inl hA)); exact h.loanBound ℓ (Or.inr (Or.inr (Or.inl hP))); exact h.loanBound ℓ (Or.inr (Or.inr (Or.inr hS)))
  staticNodup := h.staticNodup

private theorem dpRange_wrapTuple {st₀ st₁ : InitGenState} {vs : List SymVal}
    {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (h : InitGenRange st₀ st₁ vs A P S) : InitGenRange st₀ st₁ [.tuple vs] A P S where
  symMono := h.symMono; loanMono := h.loanMono
  symBound σ hσ := by
    rcases hσ with hs | hA | hP
    · simp only [List.any_cons, List.any_nil, Bool.or_false, SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hs
      obtain ⟨x, hx, hcx⟩ := hs; exact h.symBound σ (Or.inl (List.any_eq_true.mpr ⟨x, hx, hcx⟩))
    · exact h.symBound σ (Or.inr (Or.inl hA))
    · exact h.symBound σ (Or.inr (Or.inr hP))
  loanBound ℓ hℓ := by
    rcases hℓ with hl | hA | hP | hS
    · simp only [List.any_cons, List.any_nil, Bool.or_false, SymVal.containsLoan, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hl
      obtain ⟨x, hx, hcx⟩ := hl; exact h.loanBound ℓ (Or.inl (List.any_eq_true.mpr ⟨x, hx, hcx⟩))
    · exact h.loanBound ℓ (Or.inr (Or.inl hA))
    · exact h.loanBound ℓ (Or.inr (Or.inr (Or.inl hP)))
    · exact h.loanBound ℓ (Or.inr (Or.inr (Or.inr hS)))
  staticNodup := h.staticNodup

private theorem dpRange_wrapSharedUnfold {st st₂ : InitGenState} {ρ : RegionVar} {inner : SymTy}
    {v_in : SymVal} {A_in P_in : RegionVar → List AbsProjEntry} {S_in : List (LLBC.Loan × SymTy)}
    (hr : InitGenRange { st with nextLoan := st.nextLoan + 1 } st₂ [v_in] A_in P_in S_in) :
    InitGenRange st st₂ [.borrowShr st.nextLoan inner]
      (fun ρ' => (if ρ' == ρ then [.loanShr st.nextLoan v_in] else []) ++ A_in ρ') P_in S_in where
  symMono := hr.symMono; loanMono := Nat.le_trans (Nat.le_succ _) hr.loanMono
  symBound σ hσ := by
    rcases hσ with hs | ⟨ρ₀, e, he, hcs⟩ | hP
    · simp [SymVal.containsSym] at hs
    · rcases List.mem_append.mp he with he1 | he2
      · obtain rfl := dagPrep_mem_if_singleton he1; exact hr.symBound σ (Or.inl (by simpa [AbsProjEntry.containsSym] using hcs))
      · exact hr.symBound σ (Or.inr (Or.inl ⟨ρ₀, e, he2, hcs⟩))
    · exact hr.symBound σ (Or.inr (Or.inr hP))
  loanBound ℓ hℓ := by
    rcases hℓ with hl | ⟨ρ₀, e, he, hcl⟩ | hP | hS
    · simp only [List.any_cons, List.any_nil, Bool.or_false, SymVal.containsLoan, beq_iff_eq] at hl
      subst hl; exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr.loanMono⟩
    · rcases List.mem_append.mp he with he1 | he2
      · obtain rfl := dagPrep_mem_if_singleton he1
        simp only [AbsProjEntry.containsLoan, Bool.or_eq_true, beq_iff_eq] at hcl
        rcases hcl with rfl | hcl
        · exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr.loanMono⟩
        · have hb1 := hr.loanBound ℓ (Or.inl (by simp [hcl])); exact ⟨Nat.le_trans (Nat.le_succ _) hb1.1, hb1.2⟩
      · have hb1 := hr.loanBound ℓ (Or.inr (Or.inl ⟨ρ₀, e, he2, hcl⟩)); exact ⟨Nat.le_trans (Nat.le_succ _) hb1.1, hb1.2⟩
    · have hb1 := hr.loanBound ℓ (Or.inr (Or.inr (Or.inl hP))); exact ⟨Nat.le_trans (Nat.le_succ _) hb1.1, hb1.2⟩
    · have hb1 := hr.loanBound ℓ (Or.inr (Or.inr (Or.inr hS))); exact ⟨Nat.le_trans (Nat.le_succ _) hb1.1, hb1.2⟩
  staticNodup := hr.staticNodup

mutual
  theorem dagPrep_projOutputDagBuild?_sound {Ω : SymState}
      (τ : SymTy) (st st' : InitGenState) (v : SymVal)
      (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy))
      (hfs : ∀ σ, st.nextSym ≤ σ → Ω.SymFresh σ)
      (hfl : ∀ ℓ, st.nextLoan ≤ ℓ → Ω.LoanFresh ℓ)
      (h : projOutputDagBuild? τ st = some (v, A, P, S, st')) :
      ProjOutputDag Ω τ v A P S ∧ InitGenRange st st' [v] A P S ∧
        (∀ ρ, (A ρ).isEmpty = false → ρ ∈ τ.allRegions) ∧
        (∀ ρ, (P ρ).isEmpty = false → ρ ∈ τ.allRegions) := by
    rw [projOutputDagBuild?.eq_def] at h
    cases hnb : τ.hasBorrows
    · simp only [hnb, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨.symbolic hnb (hfs _ (Nat.le_refl _)), dpRange_sym1
        (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
        (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm)
        (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp [SymVal.containsLoan] at hcl)
        (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm),
        fun _ hr => by simp at hr, fun _ hr => by simp at hr⟩
    · simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases τ with
      | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never => simp [SymTy.hasBorrows] at hnb
      | array _ _ | slice _ => simp at h
      | tuple elems =>
        simp only [Option.map_eq_some_iff, Prod.exists] at h
        rcases h with ⟨vs, A', P', S', st₁, hb, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨hp, hr, ha, hpR⟩ := dagPrep_projOutputDagListBuild?_sound elems st st' vs A P S hfs hfl hb
        refine ⟨.tuple hp, dpRange_wrapTuple hr, ?_, ?_⟩
        · intro r hr'; rw [dagPrep_allRegions_tuple]; exact ha r hr'
        · intro r hr'; rw [dagPrep_allRegions_tuple]; exact hpR r hr'
      | box inner =>
        have hbi : inner.hasBorrows = true := by simpa [SymTy.hasBorrows] using hnb
        simp only [Option.map_eq_some_iff, Prod.exists] at h
        rcases h with ⟨vi, A', P', S', st₁, hb, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨hp, hr, ha, hpR⟩ := dagPrep_projOutputDagBuild?_sound inner st st' vi A P S hfs hfl hb
        exact ⟨.box hbi hp, dpRange_wrapBox hr, by simpa [SymTy.allRegions] using ha, by simpa [SymTy.allRegions] using hpR⟩
      | pattern base _ =>
        have hbi : base.hasBorrows = true := by simpa [SymTy.hasBorrows] using hnb
        obtain ⟨hp, hr, ha, hpR⟩ := dagPrep_projOutputDagBuild?_sound base st st' v A P S hfs hfl h
        exact ⟨.pattern hbi hp, hr, by simpa [SymTy.allRegions] using ha, by simpa [SymTy.allRegions] using hpR⟩
      | ref ρ inner kind =>
        cases kind with
        | Shared =>
          dsimp only at h
          cases her : (ρ == .erased) <;> simp only [her, ↓reduceIte, Bool.false_eq_true] at h
          · have hne : ρ ≠ .erased := fun he => by subst he; simp at her
            cases hunf : (inner.hasBorrows && inner.canUnfoldShared) <;> simp only [hunf, Bool.false_eq_true, ↓reduceIte] at h
            · cases hnbi : inner.hasBorrows <;> simp only [hnbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
                refine ⟨.shared hne hnbi (hfs _ (Nat.le_refl _)) (hfl _ (Nat.le_refl _)), dpRange_symLoan1
                  (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp [SymVal.containsSym] at hcs)
                  (fun _ _ he _ hcs => by
                    obtain rfl := dagPrep_mem_if_singleton he; simp only [AbsProjEntry.containsSym, SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
                  (fun _ _ hm => by cases hm)
                  (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsLoan, beq_iff_eq] at hcl; exact hcl)
                  (fun _ _ he _ hcl => by
                    obtain rfl := dagPrep_mem_if_singleton he; simp only [AbsProjEntry.containsLoan, Bool.or_eq_true, beq_iff_eq] at hcl
                    rcases hcl with rfl | hcl; rfl; simp [SymVal.containsLoan] at hcl)
                  (fun _ _ hm => by cases hm),
                  fun r hr => ?_, fun _ hr => by simp at hr⟩
                dsimp only at hr; split at hr
                · rename_i hreq; rw [beq_iff_eq.mp hreq]; simp [SymTy.allRegions]
                · simp at hr
              · cases h
            · simp only [Bool.and_eq_true] at hunf
              simp only [Option.map_eq_some_iff, Prod.exists] at h
              rcases h with ⟨vi, A_in, P_in, S_in, st₂, hb, rfl, rfl, rfl, rfl, rfl⟩
              obtain ⟨hp, hr, ha, hpR⟩ := dagPrep_projOutputDagBuild?_sound inner { st with nextLoan := st.nextLoan + 1 } st' vi A_in P S
                hfs (fun ℓ hle => hfl ℓ (Nat.le_trans (Nat.le_succ _) hle)) hb
              have hdisjℓ : vi.containsLoan st.nextLoan = false ∧ ¬ AbsMapDag.containsLoan A_in st.nextLoan ∧
                  ¬ AbsMapDag.containsLoan P st.nextLoan ∧ st.nextLoan ∉ S.map Prod.fst :=
                ⟨by cases hv : vi.containsLoan st.nextLoan; rfl; exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
                      (hr.loanBound st.nextLoan (Or.inl (by simp [hv]))).1) (Nat.lt_irrefl _),
                 fun hm => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hr.loanBound st.nextLoan (Or.inr (Or.inl hm))).1) (Nat.lt_irrefl _),
                 fun hm => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hr.loanBound st.nextLoan (Or.inr (Or.inr (Or.inl hm)))).1) (Nat.lt_irrefl _),
                 fun hm => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hr.loanBound st.nextLoan (Or.inr (Or.inr (Or.inr hm)))).1) (Nat.lt_irrefl _)⟩
              refine ⟨.sharedUnfold hne hunf.1 hunf.2 (hfl _ (Nat.le_refl _)) hp hdisjℓ, dpRange_wrapSharedUnfold hr,
                fun r hr' => ?_, fun r hr' => by simp only [SymTy.allRegions]; exact List.mem_cons_of_mem _ (hpR r hr')⟩
              dsimp only at hr'
              cases he : (if r == ρ then [.loanShr st.nextLoan vi] else []) ++ A_in r with
              | nil => rw [he] at hr'; simp at hr'
              | cons x xs =>
                rcases List.mem_append.mp (he ▸ List.mem_cons_self) with h1 | h2
                · split at h1
                  · rename_i hreq; rw [beq_iff_eq.mp hreq]; simp [SymTy.allRegions]
                  · cases h1
                · simp only [SymTy.allRegions]
                  exact List.mem_cons_of_mem _ (ha r (by cases hA : A_in r <;> simp_all))
          · have heq : ρ = .erased := beq_iff_eq.mp her; subst heq
            cases hnbi : inner.hasBorrows <;> simp only [hnbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
              refine ⟨.sharedStatic hnbi (hfl _ (Nat.le_refl _)), dpRange_loan1
                (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp [SymVal.containsSym] at hcs)
                (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm)
                (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsLoan, beq_iff_eq] at hcl; exact hcl)
                (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm)
                (fun _ hm => by simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm; exact hm) (by simp),
                fun _ hr => by simp at hr, fun _ hr => by simp at hr⟩
            · cases h
        | Mut =>
          dsimp only at h
          cases hne_b : (ρ == .erased) <;> simp only [hne_b, ↓reduceIte, Bool.false_eq_true] at h
          · have hne : ρ ≠ .erased := fun he => by subst he; simp at hne_b
            cases hbi : inner.hasBorrows <;> simp only [hbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
              refine ⟨.«mut» hne hbi (hfs _ (Nat.le_refl _)) (hfl _ (Nat.le_refl _)), dpRange_symLoan1
                (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
                (fun _ _ he _ hcs => by obtain rfl := dagPrep_mem_if_singleton he; simp [AbsProjEntry.containsSym] at hcs)
                (fun _ _ hm => by cases hm)
                (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsLoan, Bool.or_false, beq_iff_eq] at hcl; exact hcl)
                (fun _ _ he _ hcl => by obtain rfl := dagPrep_mem_if_singleton he; simp only [AbsProjEntry.containsLoan, beq_iff_eq] at hcl; exact hcl)
                (fun _ _ hm => by cases hm),
                fun r hr => ?_, fun _ hr => by simp at hr⟩
              dsimp only at hr; split at hr
              · rename_i hreq; rw [beq_iff_eq.mp hreq]; simp [SymTy.allRegions]
              · simp at hr
            · cases hcond : (inner.nestedMutShapeOk && !inner.containsRegion ρ && inner.dagNoSelfNestedMut && inner.noRefInRef) <;> simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
              · cases h
              · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
                refine ⟨.refMutNested hne hbi hcond.1.1.1 hcond.1.1.2 hcond.1.2 (hfl _ (Nat.le_refl _)) (hfs _ (Nat.le_refl _)) hcond.2, dpRange_symLoan1
                  (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
                  (fun _ _ he _ hcs => by
                    rcases List.mem_append.mp he with he1 | he2
                    · obtain rfl := dagPrep_mem_if_singleton he1; simp [AbsProjEntry.containsSym] at hcs
                    · obtain rfl := dagPrep_mem_if_singleton he2; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
                  (fun _ _ hm => by cases hm)
                  (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsLoan, Bool.or_false, beq_iff_eq] at hcl; exact hcl)
                  (fun _ _ he _ hcl => by
                    rcases List.mem_append.mp he with he1 | he2
                    · obtain rfl := dagPrep_mem_if_singleton he1; simp only [AbsProjEntry.containsLoan, beq_iff_eq] at hcl; exact hcl
                    · obtain rfl := dagPrep_mem_if_singleton he2; simp [AbsProjEntry.containsLoan] at hcl)
                  (fun _ _ hm => by cases hm),
                  fun r hr => ?_, fun _ hr => by simp at hr⟩
                dsimp only at hr
                cases hre : (r == ρ)
                · simp only [hre, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hr
                  split at hr
                  · rename_i hc; simp only [Bool.and_eq_true] at hc
                    simp only [SymTy.allRegions]
                    exact List.mem_cons_of_mem _ ((SymTy.containsRegion_iff_mem_allRegions r inner).mp hc.2)
                  · simp at hr
                · rw [beq_iff_eq.mp hre]; simp [SymTy.allRegions]
          · cases h
      | adt id rs ts cs trs =>
        dsimp only at h
        cases hc : ((SymTy.adt id rs ts cs trs).flatMut && (SymTy.adt id rs ts cs trs).noRefInRef) <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        · cases h
        · simp only [Bool.and_eq_true] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          refine ⟨.symProj hnb hc.1 (hfs _ (Nat.le_refl _)) rfl hc.2, dpRange_sym1
            (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
            (fun _ _ he _ hcs => by obtain rfl := dagPrep_mem_if_singleton he; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
            (fun _ _ hm => by cases hm)
            (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp [SymVal.containsLoan] at hcl)
            (fun _ _ he _ hcl => by obtain rfl := dagPrep_mem_if_singleton he; simp [AbsProjEntry.containsLoan] at hcl)
            (fun _ _ hm => by cases hm),
            fun r hr => ?_, fun _ hr => by simp at hr⟩
          dsimp only at hr; split at hr
          · rename_i hc'; simp only [Bool.and_eq_true] at hc'
            exact (SymTy.containsRegion_iff_mem_allRegions r _).mp hc'.2
          · simp at hr
      | traitType tr aid =>
        dsimp only at h
        cases hc : ((SymTy.traitType tr aid).flatMut && (SymTy.traitType tr aid).noRefInRef) <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        · cases h
        · simp only [Bool.and_eq_true] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          refine ⟨.symProj hnb hc.1 (hfs _ (Nat.le_refl _)) rfl hc.2, dpRange_sym1
            (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
            (fun _ _ he _ hcs => by obtain rfl := dagPrep_mem_if_singleton he; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
            (fun _ _ hm => by cases hm)
            (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp [SymVal.containsLoan] at hcl)
            (fun _ _ he _ hcl => by obtain rfl := dagPrep_mem_if_singleton he; simp [AbsProjEntry.containsLoan] at hcl)
            (fun _ _ hm => by cases hm),
            fun r hr => ?_, fun _ hr => by simp at hr⟩
          dsimp only at hr; split at hr
          · rename_i hc'; simp only [Bool.and_eq_true] at hc'
            exact (SymTy.containsRegion_iff_mem_allRegions r _).mp hc'.2
          · simp at hr
  termination_by sizeOf τ

  theorem dagPrep_projOutputDagListBuild?_sound {Ω : SymState}
      (τs : List SymTy) (st st' : InitGenState) (vs : List SymVal)
      (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy))
      (hfs : ∀ σ, st.nextSym ≤ σ → Ω.SymFresh σ)
      (hfl : ∀ ℓ, st.nextLoan ≤ ℓ → Ω.LoanFresh ℓ)
      (h : projOutputDagListBuild? τs st = some (vs, A, P, S, st')) :
      ProjOutputDagList Ω τs vs A P S ∧ InitGenRange st st' vs A P S ∧
        (∀ ρ, (A ρ).isEmpty = false → ρ ∈ τs.flatMap SymTy.allRegions) ∧
        (∀ ρ, (P ρ).isEmpty = false → ρ ∈ τs.flatMap SymTy.allRegions) := by
    rw [projOutputDagListBuild?.eq_def] at h
    cases τs with
    | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨.nil, dpRange_nil _, fun _ hr => by simp at hr, fun _ hr => by simp at hr⟩
    | cons t ts =>
      cases hb1 : projOutputDagBuild? t st with
      | none => simp [hb1] at h
      | some res1 =>
        rcases res1 with ⟨v, Ah, Ph, Sh, st₁⟩; simp only [hb1] at h
        cases hb2 : projOutputDagListBuild? ts st₁ with
        | none => simp [hb2] at h
        | some res2 =>
          rcases res2 with ⟨vs', At, Pt, St, st₂⟩
          simp only [hb2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨hp1, hr1, ha1, hpR1⟩ := dagPrep_projOutputDagBuild?_sound t st st₁ v Ah Ph Sh hfs hfl hb1
          obtain ⟨hp2, hr2, ha2, hpR2⟩ := dagPrep_projOutputDagListBuild?_sound ts st₁ st₂ vs' At Pt St
            (fun σ hle => hfs σ (Nat.le_trans hr1.symMono hle))
            (fun ℓ hle => hfl ℓ (Nat.le_trans hr1.loanMono hle)) hb2
          have hdisj := dpRange_disj hr1 hr2
          refine ⟨.cons hp1 hp2 ⟨fun σ hσ => hdisj.1 σ (by rcases hσ with h1 | h1 | h1 <;> simp [h1]),
            fun ℓ hℓ => let d := hdisj.2 ℓ (by rcases hℓ with h1 | h1 | h1 <;> simp [h1]); ⟨d.1, d.2.1, d.2.2.1⟩⟩
            (fun p hp => (hdisj.2 p.1 (Or.inr (Or.inr (Or.inr (List.mem_map_of_mem hp))))).2.2.2), ?_, ?_, ?_⟩
          · simpa [List.singleton_append] using dpRange_append hr1 hr2
          · intro r hr; dsimp only at hr
            cases he : Ah r ++ At r with
            | nil => rw [he] at hr; simp at hr
            | cons x xs =>
              rcases List.mem_append.mp (he ▸ List.mem_cons_self) with h1 | h2
              · exact List.mem_append_left _ (ha1 r (by cases ha' : Ah r <;> simp_all))
              · exact List.mem_append_right _ (ha2 r (by cases ha' : At r <;> simp_all))
          · intro r hr; dsimp only at hr
            cases he : Ph r ++ Pt r with
            | nil => rw [he] at hr; simp at hr
            | cons x xs =>
              rcases List.mem_append.mp (he ▸ List.mem_cons_self) with h1 | h2
              · exact List.mem_append_left _ (hpR1 r (by cases hp' : Ph r <;> simp_all))
              · exact List.mem_append_right _ (hpR2 r (by cases hp' : Pt r <;> simp_all))
  termination_by sizeOf τs
end

def dpValLoans : SymVal → List LLBC.Loan
  | .loanMut ℓ _ | .borrowShr ℓ _ | .borrowRes ℓ _ => [ℓ]
  | .borrowMut ℓ inner | .loanShr ℓ inner => ℓ :: dpValLoans inner
  | .box inner => dpValLoans inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.flatMap fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; dpValLoans f
  | _ => []
termination_by v => sizeOf v

theorem dpValSyms_spec (v : SymVal) (σ : SymId) :
    v.containsSym σ = true → σ ∈ v.allSyms := by
  intro h
  induction v using SymVal.ind with
  | sym σ' _ | symB σ' _ =>
    simp only [SymVal.containsSym, beq_iff_eq] at h; subst h; simp [SymVal.allSyms]
  | borrowMut _ inner ih | loanShr _ inner ih | box inner ih =>
    rw [SymVal.allSyms.eq_def]
    exact ih (by simpa [SymVal.containsSym] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩
    rw [SymVal.allSyms.eq_def]; dsimp only
    exact List.mem_flatMap.mpr ⟨⟨f, hf⟩, List.mem_attach _ _, ih f hf hcf⟩
  | _ => simp [SymVal.containsSym] at h

theorem dpValLoans_spec (v : SymVal) (ℓ : LLBC.Loan) :
    v.containsLoan ℓ = true → ℓ ∈ dpValLoans v := by
  intro h
  induction v using SymVal.ind with
  | loanMut ℓ' _ | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp only [SymVal.containsLoan, beq_iff_eq] at h; subst h; simp [dpValLoans]
  | borrowMut ℓ' inner ih | loanShr ℓ' inner ih =>
    simp only [SymVal.containsLoan, Bool.or_eq_true, beq_iff_eq] at h
    rw [dpValLoans.eq_def]
    rcases h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h')
  | box inner ih =>
    rw [dpValLoans.eq_def]
    exact ih (by simpa [SymVal.containsLoan] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩
    rw [dpValLoans.eq_def]; dsimp only
    exact List.mem_flatMap.mpr ⟨⟨f, hf⟩, List.mem_attach _ _, ih f hf hcf⟩
  | _ => simp [SymVal.containsLoan] at h

def dpAbsEntrySyms : AbsProjEntry → List SymId
  | .projLoans σ _ _ | .projBorrows σ _ _ | .symProj σ _ _ _ => [σ]
  | .borrowMut _ v | .loanShr _ v => v.allSyms
  | _ => []

def dpAbsEntryLoans : AbsProjEntry → List LLBC.Loan
  | .loanMut ℓ _ | .borrowShr ℓ _ => [ℓ]
  | .borrowMut ℓ v | .loanShr ℓ v => ℓ :: dpValLoans v
  | _ => []

theorem dpAbsEntrySyms_spec (e : AbsProjEntry) (σ : SymId) :
    e.containsSym σ = true → σ ∈ dpAbsEntrySyms e := by
  intro h
  cases e with
  | projLoans σ' _ _ | projBorrows σ' _ _ | symProj σ' _ _ _ =>
    simp only [AbsProjEntry.containsSym, beq_iff_eq] at h; subst h; simp [dpAbsEntrySyms]
  | borrowMut _ v | loanShr _ v => exact dpValSyms_spec v σ h
  | _ => simp [AbsProjEntry.containsSym] at h

theorem dpAbsEntryLoans_spec (e : AbsProjEntry) (ℓ : LLBC.Loan) :
    e.containsLoan ℓ = true → ℓ ∈ dpAbsEntryLoans e := by
  intro h
  cases e with
  | loanMut ℓ' _ | borrowShr ℓ' _ =>
    simp only [AbsProjEntry.containsLoan, beq_iff_eq] at h; subst h; simp [dpAbsEntryLoans]
  | borrowMut ℓ' v | loanShr ℓ' v =>
    simp only [AbsProjEntry.containsLoan, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hv
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (dpValLoans_spec v ℓ hv)
  | _ => simp [AbsProjEntry.containsLoan] at h

def dpCheckDisjInRet (regsIn regsOut : List RegionVar)
    (A_in P_in A_out P_out : RegionVar → List AbsProjEntry)
    (retVal : SymVal) (S_ret : List (LLBC.Loan × SymTy)) : Bool :=
  let sLoans := S_ret.map Prod.fst
  let outSyms := regsOut.flatMap fun r => (A_out r ++ P_out r).flatMap dpAbsEntrySyms
  let outLoans := regsOut.flatMap fun r => (A_out r ++ P_out r).flatMap dpAbsEntryLoans
  regsIn.all fun r =>
    (A_in r ++ P_in r).all fun e =>
      (dpAbsEntrySyms e).all (fun σ => !retVal.containsSym σ && !outSyms.contains σ) &&
      (dpAbsEntryLoans e).all (fun ℓ => !retVal.containsLoan ℓ && !outLoans.contains ℓ && !sLoans.contains ℓ)

theorem dpCheckDisjInRet_sound
    {regsIn regsOut : List RegionVar} {A_in P_in A_out P_out : RegionVar → List AbsProjEntry}
    {retVal : SymVal} {S_ret : List (LLBC.Loan × SymTy)}
    (hAin : ∀ ρ, (A_in ρ).isEmpty = false → ρ ∈ regsIn)
    (hPin : ∀ ρ, (P_in ρ).isEmpty = false → ρ ∈ regsIn)
    (hAout : ∀ ρ, (A_out ρ).isEmpty = false → ρ ∈ regsOut)
    (hPout : ∀ ρ, (P_out ρ).isEmpty = false → ρ ∈ regsOut)
    (hc : dpCheckDisjInRet regsIn regsOut A_in P_in A_out P_out retVal S_ret = true) :
    DisjAbsDagLoan A_in P_in A_out P_out ∧
    DisjAbsDagSym A_in P_in A_out P_out ∧
    ((∀ σ, (AbsMapDag.containsSym A_in σ ∨ AbsMapDag.containsSym P_in σ) → retVal.containsSym σ = false) ∧
     (∀ ℓ, (AbsMapDag.containsLoan A_in ℓ ∨ AbsMapDag.containsLoan P_in ℓ) →
        retVal.containsLoan ℓ = false ∧ ℓ ∉ S_ret.map Prod.fst)) := by
  simp only [dpCheckDisjInRet, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hc
  have hmemIn : ∀ {r e}, (e ∈ A_in r ∨ e ∈ P_in r) → r ∈ regsIn ∧ e ∈ A_in r ++ P_in r := by
    intro r e he
    rcases he with ha | hp
    · exact ⟨hAin r (by cases h : A_in r <;> simp_all), List.mem_append_left _ ha⟩
    · exact ⟨hPin r (by cases h : P_in r <;> simp_all), List.mem_append_right _ hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ℓ (⟨r, e, he, hcl⟩ | ⟨r, e, he, hcl⟩)
    · obtain ⟨hr, hem⟩ := hmemIn (.inl he)
      have hl := ((hc r hr e hem).2 ℓ (dpAbsEntryLoans_spec e ℓ hcl)).1.2
      constructor
      · rintro ⟨r', e', he', hcl'⟩
        have hr' : r' ∈ regsOut := hAout r' (by cases h : A_out r' <;> simp_all)
        have hmemL : ℓ ∈ (regsOut.flatMap fun r0 => (A_out r0 ++ P_out r0).flatMap dpAbsEntryLoans) :=
          List.mem_flatMap.mpr ⟨r', hr', List.mem_flatMap.mpr ⟨e', List.mem_append_left _ he', dpAbsEntryLoans_spec e' ℓ hcl'⟩⟩
        rw [List.contains_iff_mem.mpr hmemL] at hl; cases hl
      · rintro ⟨r', e', he', hcl'⟩
        have hr' : r' ∈ regsOut := hPout r' (by cases h : P_out r' <;> simp_all)
        have hmemL : ℓ ∈ (regsOut.flatMap fun r0 => (A_out r0 ++ P_out r0).flatMap dpAbsEntryLoans) :=
          List.mem_flatMap.mpr ⟨r', hr', List.mem_flatMap.mpr ⟨e', List.mem_append_right _ he', dpAbsEntryLoans_spec e' ℓ hcl'⟩⟩
        rw [List.contains_iff_mem.mpr hmemL] at hl; cases hl
    · obtain ⟨hr, hem⟩ := hmemIn (.inr he)
      have hl := ((hc r hr e hem).2 ℓ (dpAbsEntryLoans_spec e ℓ hcl)).1.2
      constructor
      · rintro ⟨r', e', he', hcl'⟩
        have hr' : r' ∈ regsOut := hAout r' (by cases h : A_out r' <;> simp_all)
        have hmemL : ℓ ∈ (regsOut.flatMap fun r0 => (A_out r0 ++ P_out r0).flatMap dpAbsEntryLoans) :=
          List.mem_flatMap.mpr ⟨r', hr', List.mem_flatMap.mpr ⟨e', List.mem_append_left _ he', dpAbsEntryLoans_spec e' ℓ hcl'⟩⟩
        rw [List.contains_iff_mem.mpr hmemL] at hl; cases hl
      · rintro ⟨r', e', he', hcl'⟩
        have hr' : r' ∈ regsOut := hPout r' (by cases h : P_out r' <;> simp_all)
        have hmemL : ℓ ∈ (regsOut.flatMap fun r0 => (A_out r0 ++ P_out r0).flatMap dpAbsEntryLoans) :=
          List.mem_flatMap.mpr ⟨r', hr', List.mem_flatMap.mpr ⟨e', List.mem_append_right _ he', dpAbsEntryLoans_spec e' ℓ hcl'⟩⟩
        rw [List.contains_iff_mem.mpr hmemL] at hl; cases hl
  · rintro σ (⟨r, e, he, hcs⟩ | ⟨r, e, he, hcs⟩)
    · obtain ⟨hr, hem⟩ := hmemIn (.inl he)
      have hs := ((hc r hr e hem).1 σ (dpAbsEntrySyms_spec e σ hcs)).2
      constructor
      · rintro ⟨r', e', he', hcs'⟩
        have hr' : r' ∈ regsOut := hAout r' (by cases h : A_out r' <;> simp_all)
        have hmemS : σ ∈ (regsOut.flatMap fun r0 => (A_out r0 ++ P_out r0).flatMap dpAbsEntrySyms) :=
          List.mem_flatMap.mpr ⟨r', hr', List.mem_flatMap.mpr ⟨e', List.mem_append_left _ he', dpAbsEntrySyms_spec e' σ hcs'⟩⟩
        rw [List.contains_iff_mem.mpr hmemS] at hs; cases hs
      · rintro ⟨r', e', he', hcs'⟩
        have hr' : r' ∈ regsOut := hPout r' (by cases h : P_out r' <;> simp_all)
        have hmemS : σ ∈ (regsOut.flatMap fun r0 => (A_out r0 ++ P_out r0).flatMap dpAbsEntrySyms) :=
          List.mem_flatMap.mpr ⟨r', hr', List.mem_flatMap.mpr ⟨e', List.mem_append_right _ he', dpAbsEntrySyms_spec e' σ hcs'⟩⟩
        rw [List.contains_iff_mem.mpr hmemS] at hs; cases hs
    · obtain ⟨hr, hem⟩ := hmemIn (.inr he)
      have hs := ((hc r hr e hem).1 σ (dpAbsEntrySyms_spec e σ hcs)).2
      constructor
      · rintro ⟨r', e', he', hcs'⟩
        have hr' : r' ∈ regsOut := hAout r' (by cases h : A_out r' <;> simp_all)
        have hmemS : σ ∈ (regsOut.flatMap fun r0 => (A_out r0 ++ P_out r0).flatMap dpAbsEntrySyms) :=
          List.mem_flatMap.mpr ⟨r', hr', List.mem_flatMap.mpr ⟨e', List.mem_append_left _ he', dpAbsEntrySyms_spec e' σ hcs'⟩⟩
        rw [List.contains_iff_mem.mpr hmemS] at hs; cases hs
      · rintro ⟨r', e', he', hcs'⟩
        have hr' : r' ∈ regsOut := hPout r' (by cases h : P_out r' <;> simp_all)
        have hmemS : σ ∈ (regsOut.flatMap fun r0 => (A_out r0 ++ P_out r0).flatMap dpAbsEntrySyms) :=
          List.mem_flatMap.mpr ⟨r', hr', List.mem_flatMap.mpr ⟨e', List.mem_append_right _ he', dpAbsEntrySyms_spec e' σ hcs'⟩⟩
        rw [List.contains_iff_mem.mpr hmemS] at hs; cases hs
  · rintro σ (⟨r, e, he, hcs⟩ | ⟨r, e, he, hcs⟩)
    · obtain ⟨hr, hem⟩ := hmemIn (.inl he); exact ((hc r hr e hem).1 σ (dpAbsEntrySyms_spec e σ hcs)).1
    · obtain ⟨hr, hem⟩ := hmemIn (.inr he); exact ((hc r hr e hem).1 σ (dpAbsEntrySyms_spec e σ hcs)).1
  · rintro ℓ (⟨r, e, he, hcl⟩ | ⟨r, e, he, hcl⟩)
    · obtain ⟨hr, hem⟩ := hmemIn (.inl he)
      have hℓ := hc r hr e hem
      refine ⟨((hℓ.2 ℓ (dpAbsEntryLoans_spec e ℓ hcl)).1.1), fun hm => ?_⟩
      have hcon := (hℓ.2 ℓ (dpAbsEntryLoans_spec e ℓ hcl)).2
      rw [List.contains_iff_mem.mpr hm] at hcon; cases hcon
    · obtain ⟨hr, hem⟩ := hmemIn (.inr he)
      have hℓ := hc r hr e hem
      refine ⟨((hℓ.2 ℓ (dpAbsEntryLoans_spec e ℓ hcl)).1.1), fun hm => ?_⟩
      have hcon := (hℓ.2 ℓ (dpAbsEntryLoans_spec e ℓ hcl)).2
      rw [List.contains_iff_mem.mpr hm] at hcon; cases hcon

/-- Computable check for `CallerOutlivesOk fd Ω rl rs`. -/
def dagPrep_callerOutlivesOk (fd : FunDecl) (Ω : SymState) (rl rs : RegionVar) : Bool :=
  (match rs with | .body _ => true | _ => false) ||
  rl == rs || rs == .erased ||
  fdRegionsOutliveReachable fd.generics.regionsOutlive rl rs ||
  Ω.abs.any fun A_l =>
    Ω.abs.any fun A_s => A_l.regions.contains rl && A_s.regions.contains rs && Ω.parentsReachable A_l.id A_s.id

theorem dagPrep_callerOutlivesOk_sound {fd : FunDecl} {Ω : SymState} {rl rs : RegionVar}
    (h : dagPrep_callerOutlivesOk fd Ω rl rs = true) : CallerOutlivesOk fd Ω rl rs := by
  simp only [dagPrep_callerOutlivesOk, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (((hbody | rfl) | rfl) | hreachFd) | ⟨A_l, hAl, A_s, hAs, ⟨hrl, hrs⟩, hreach⟩
  · exact .inl hbody
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl hreachFd)))
  · exact .inr (.inr (.inr (.inr ⟨A_l, A_s, hAl, hAs,
      List.contains_iff_mem.mp hrl, List.contains_iff_mem.mp hrs, hreach⟩)))

private theorem dpLookup_zipIdx_mem {xs : List RegionVar} {b : Nat} {ρ : RegionVar}
    (hmem : ρ ∈ xs) :
    ∃ id', lookupDagAbsId? (xs.zipIdx.map fun (r, i) => (r, b + i)) ρ = some id' ∧ b ≤ id' := by
  have haux : ∀ (ys : List RegionVar) (k : Nat), ρ ∈ ys →
      ∃ id', lookupDagAbsId? ((ys.zipIdx k).map fun (r, i) => (r, b + i)) ρ = some id' ∧ b + k ≤ id' := by
    intro ys k hm
    induction ys generalizing k with
    | nil => cases hm
    | cons y ys ih =>
      simp only [List.zipIdx_cons, List.map_cons, lookupDagAbsId?, List.findSome?_cons]
      by_cases heq : (y == ρ) = true
      · simp only [heq, ↓reduceIte]; exact ⟨b + k, rfl, Nat.le_refl _⟩
      · have hne : (y == ρ) = false := Bool.eq_false_iff.mpr heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hym : ρ ∈ ys := by
          rcases List.mem_cons.mp hm with rfl | htl
          · simp at hne
          · exact htl
        obtain ⟨id', hlk, hle⟩ := ih (k + 1) hym
        exact ⟨id', hlk, Nat.le_trans (Nat.le_add_right _ 1) hle⟩
  simpa using haux xs 0 hmem

private theorem dpMap_fst_zipIdx {α : Type _} (xs : List α) (f : Nat → Nat) :
    (xs.zipIdx.map fun (x, i) => (x, f i)).map Prod.fst = xs := by
  simp only [List.map_map, Function.comp_def]
  have hshift : ∀ (ys : List α) (k : Nat), (ys.zipIdx k).map (fun p => p.1) = ys := fun ys k => by
    induction ys generalizing k with | nil => rfl | cons _ _ ih => simp [List.zipIdx_cons, ih]
  exact hshift xs 0

private theorem dpNodup_zipIdx_add {α : Type _} (xs ys : List α) (base : Nat) :
    ((xs.zipIdx.map fun (x, i) => (x, base + i)).map Prod.snd ++
     (ys.zipIdx.map fun (y, j) => (y, (base + xs.length) + j)).map Prod.snd).Nodup := by
  have h1 : ∀ (zs : List α) (b : Nat), ((zs.zipIdx.map fun (z, i) => (z, b + i)).map Prod.snd) =
      (List.range zs.length).map (b + ·) := fun zs b => by
    simp only [List.map_map, Function.comp_def]
    have hzip : ∀ (l : List α) (k : Nat), (l.zipIdx k).map (fun p => b + p.2) =
        (List.range l.length).map (fun j => b + (k + j)) := fun l k => by
      induction l generalizing k with
      | nil => simp
      | cons _ _ ih =>
        simp only [List.zipIdx_cons, List.map_cons, List.length_cons, List.range_succ_eq_map,
          List.map_map, Function.comp_def, Nat.add_zero]
        congr 1; simpa [Nat.add_assoc, Nat.add_comm 1] using ih (k + 1)
    simpa using hzip zs 0
  have hnd : ∀ (n b : Nat), ((List.range n).map (b + ·)).Nodup := fun n b => by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.nodup_append]
      refine ⟨ih, by simp, fun x hx y hy heq => ?_⟩
      subst heq; rw [List.mem_map] at hx; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      obtain ⟨j, hj, _⟩ := hx; rw [List.mem_range] at hj; omega
  rw [h1 xs base, h1 ys (base + xs.length), List.nodup_append]
  refine ⟨hnd xs.length base, hnd ys.length (base + xs.length), fun a ha b hb heq => ?_⟩
  subst heq; rw [List.mem_map] at ha hb
  obtain ⟨i, hi, _⟩ := ha; obtain ⟨j, hj, _⟩ := hb; rw [List.mem_range] at hi hj; omega

/-- Computable call-site abstraction & return builder matching `CallSiteAbsMatch`. -/
def dagPrep_checkCallSite? (krate : Crate) (opaqueAdts : List TypeDeclId) (fd : FunDecl)
    (Ω_in : SymState) (info : InferredSigSlots) (argVals : List SymVal) :
    Option (SymVal × SymState) :=
  if !info.isDag then none
  else match dagPrep_callArgsToAbs? krate opaqueAdts Ω_in info.sig.inputs argVals with
  | none => none
  | some (A_in, P_in) =>
    let st₀ : InitGenState := { nextSym := Ω_in.freshSym, nextLoan := Ω_in.freshLoan }
    match projOutputDagBuild? info.sig.output st₀ with
    | none => none
    | some (retVal, A_out, P_out, S_ret, _) =>
      let regsIn := info.sig.inputs.flatMap SymTy.allRegions
      let regsOut := info.sig.output.allRegions
      if !dpCheckDisjInRet regsIn regsOut A_in P_in A_out P_out retVal S_ret then none
      else if !info.sig.outlives.all (fun p => dagPrep_callerOutlivesOk fd Ω_in p.1 p.2) then none
      else
        let baseMain := Ω_in.freshAbsId
        let mainPairs := info.outlivesDagOrder.zipIdx.map fun (ρ, i) => (ρ, baseMain + i)
        let basePipe := baseMain + info.outlivesDagOrder.length
        let pipePairs := info.sig.nestedInnerRegions.zipIdx.map fun (ρ, i) => (ρ, basePipe + i)
        let mainEntries := fun ρ => dagAppendDedupLoanShr (A_in ρ) (A_out ρ)
        let pipeEntries := fun ρ => P_in ρ ++ P_out ρ
        let newAbs := buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries true
        let newStat := S_ret.foldl (fun m (ℓ, ty) => m.insert ℓ ty) Ω_in.staticLoans
        some (retVal, { Ω_in with staticLoans := newStat, abs := Ω_in.abs ++ newAbs })

theorem dagPrep_checkCallSite?_sound {krate : Crate} {opaqueAdts : List TypeDeclId} {fd : FunDecl}
    {Ω_in Ω_post : SymState} {info : InferredSigSlots} {argVals : List SymVal} {retVal : SymVal}
    (h : dagPrep_checkCallSite? krate opaqueAdts fd Ω_in info argVals = some (retVal, Ω_post)) :
    StaticLoansMono Ω_in Ω_post ∧
      Nonempty (CallSiteAbsMatch krate opaqueAdts fd Ω_in Ω_post info argVals retVal) := by
  dsimp only [dagPrep_checkCallSite?] at h
  obtain ⟨_, h⟩ := dp_ite_none_some h
  cases hargs : dagPrep_callArgsToAbs? krate opaqueAdts Ω_in info.sig.inputs argVals with
  | none => rw [hargs] at h; cases h
  | some p =>
    rcases p with ⟨A_in, P_in⟩; rw [hargs] at h; dsimp only at h
    cases hout : projOutputDagBuild? info.sig.output { nextSym := Ω_in.freshSym, nextLoan := Ω_in.freshLoan } with
    | none => rw [hout] at h; cases h
    | some q =>
      rcases q with ⟨v_r, A_out, P_out, S_ret, st'⟩; rw [hout] at h; dsimp only at h
      obtain ⟨hdisjB', h⟩ := dp_ite_none_some h
      have hdisjB : dpCheckDisjInRet (info.sig.inputs.flatMap SymTy.allRegions) info.sig.output.allRegions
          A_in P_in A_out P_out v_r S_ret = true := by
        cases hc : dpCheckDisjInRet _ _ _ _ _ _ _ _ <;> simp_all
      obtain ⟨houtlB', h⟩ := dp_ite_none_some h
      have houtlB : info.sig.outlives.all (fun p => dagPrep_callerOutlivesOk fd Ω_in p.1 p.2) = true := by
        cases hc : info.sig.outlives.all _ <;> simp_all
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hargs_abs, hAin, hPin⟩ := dagPrep_callArgsToAbs?_sound _ _ _ _ hargs
      obtain ⟨hret_proj, hrange, hAout, hPout⟩ := dagPrep_projOutputDagBuild?_sound info.sig.output
        { nextSym := Ω_in.freshSym, nextLoan := Ω_in.freshLoan } st' v_r A_out P_out S_ret
        (fun σ hle => (Ω_in.SymFresh_iff_not_mem_allSyms σ).mpr
          (not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le hle)))
        (fun ℓ hle => (Ω_in.LoanFresh_iff_not_mem_allLoans ℓ).mpr
          (not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le hle))) hout
      obtain ⟨hdisjLoan, hdisjSym, hdisjInRet⟩ := dpCheckDisjInRet_sound hAin hPin hAout hPout hdisjB
      have hstat_fresh : ∀ p ∈ S_ret, Ω_in.LoanFresh p.1 := fun p hp =>
        (Ω_in.LoanFresh_iff_not_mem_allLoans p.1).mpr
          (not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le
            (hrange.loanBound p.1 (Or.inr (Or.inr (Or.inr (List.mem_map_of_mem hp))))).1))
      have hmono : StaticLoansMono Ω_in
          { Ω_in with staticLoans := S_ret.foldl (fun m (ℓ, ty) => m.insert ℓ ty) Ω_in.staticLoans,
                      abs := Ω_in.abs ++ buildDagAbsList info
                        (info.outlivesDagOrder.zipIdx.map fun (ρ, i) => (ρ, Ω_in.freshAbsId + i))
                        (info.sig.nestedInnerRegions.zipIdx.map fun (ρ, i) =>
                          (ρ, Ω_in.freshAbsId + info.outlivesDagOrder.length + i))
                        (fun ρ => P_in ρ ++ P_out ρ) (fun ρ => dagAppendDedupLoanShr (A_in ρ) (A_out ρ)) true } := by
        intro ℓ ty hl
        have hnotMem : ℓ ∉ S_ret.map Prod.fst := fun hmem => by
          obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem; subst hpeq
          have hn := (hstat_fresh p hp).getStaticLoan?_eq_none
          rw [hn] at hl; cases hl
        have hfold : ∀ (xs : List (LLBC.Loan × SymTy)) (m : Std.ExtTreeMap LLBC.Loan SymTy compare),
            ℓ ∉ xs.map Prod.fst → (xs.foldl (fun acc (p : LLBC.Loan × SymTy) => acc.insert p.1 p.2) m)[ℓ]? = m[ℓ]? := by
          intro xs m hn; induction xs generalizing m with
          | nil => rfl
          | cons hd tl ih =>
            simp only [List.foldl_cons]
            rw [ih _ (fun htl => hn (List.mem_cons_of_mem _ htl))]
            have hne : ℓ ≠ hd.1 := fun he => hn (he ▸ List.mem_cons_self)
            simp only [Std.ExtTreeMap.getElem?_insert]
            split
            · rename_i hcmp; exact False.elim (hne (Nat.compare_eq_eq.mp hcmp).symm)
            · rfl
        exact (hfold S_ret Ω_in.staticLoans hnotMem).trans hl
      refine ⟨hmono, ⟨{
        mainPairs := info.outlivesDagOrder.zipIdx.map fun (ρ, i) => (ρ, Ω_in.freshAbsId + i)
        pipePairs := info.sig.nestedInnerRegions.zipIdx.map fun (ρ, i) =>
          (ρ, Ω_in.freshAbsId + info.outlivesDagOrder.length + i)
        A_in := A_in, P_in := P_in, A_out := A_out, P_out := P_out, S_ret := S_ret
        pipeEntries := fun ρ => P_in ρ ++ P_out ρ
        mainEntries := fun ρ => dagAppendDedupLoanShr (A_in ρ) (A_out ρ)
        hmain_keys := dpMap_fst_zipIdx info.outlivesDagOrder _
        hpipe_keys := dpMap_fst_zipIdx info.sig.nestedInnerRegions _
        hall_nd := dpNodup_zipIdx_add info.outlivesDagOrder info.sig.nestedInnerRegions Ω_in.freshAbsId
        hargs_abs := hargs_abs, hret_proj := hret_proj
        hdisjLoan := hdisjLoan, hdisjSym := hdisjSym, hdisjInRet := hdisjInRet
        hstat_nd := hrange.staticNodup
        hmain_ent := fun _ => rfl, hpipe_ent := fun _ => rfl
        habs_fresh := fun A hA => by
          rcases buildDagAbsList_mem_cases hA with ⟨ρ, _, hρ, rfl⟩ | ⟨ρ, hρ, _, rfl⟩
          · obtain ⟨id', hlk, hge⟩ := dpLookup_zipIdx_mem hρ
            dsimp only; rw [hlk]; dsimp only [Option.getD]
            exact (Ω_in.AbsIdFresh_iff_not_mem_allAbsIds id').mpr
              (not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hge)))
          · obtain ⟨id', hlk, hge⟩ := dpLookup_zipIdx_mem hρ
            dsimp only; rw [hlk]; dsimp only [Option.getD]
            exact (Ω_in.AbsIdFresh_iff_not_mem_allAbsIds id').mpr
              (not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le hge))
        hret_fresh := fun σ hcs => (Ω_in.SymFresh_iff_not_mem_allSyms σ).mpr
          (not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le
            (hrange.symBound σ (Or.inl (by simp [hcs]))).1))
        hret_loans := fun ℓ hcl => (Ω_in.LoanFresh_iff_not_mem_allLoans ℓ).mpr
          (not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le
            (hrange.loanBound ℓ (Or.inl (by simp [hcl]))).1))
        hstat_fresh := hstat_fresh
        hpost_loc := rfl, hpost_anon := rfl, hpost_stat := rfl, hpost_abs := rfl
        houtlives := fun p hp => dagPrep_callerOutlivesOk_sound (List.all_eq_true.mp houtlB p hp)
      }⟩⟩

/-- Verify that every branch state in `branches` refines to `Ω_join` via `checkStateRelTraceWithEnv?`. -/
def checkJoinBranchesWithEnv? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (branches : List (SymState × List StateRelStep)) (Ω_join : SymState) : Bool :=
  branches.all fun (Ω_i, tr_i) =>
    match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω_i tr_i with
    | some Ω_end => Ω_end.beq Ω_join
    | none => false

theorem checkJoinBranchesWithEnv?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {branches : List (SymState × List StateRelStep)} {Ω_join : SymState}
    (h : checkJoinBranchesWithEnv? krate opaqueAdts ctx.aliasFuel fd branches Ω_join = true) :
    ∀ p ∈ branches,
      StaticGlobalSigValid p.1 sglob →
      StaticLoansMono p.1 Ω_join ∧ ∃ xf, StateRelWithEnv krate opaqueAdts ctx sglob p.1 Ω_join xf := by
  intro ⟨Ω_i, tr_i⟩ hm hsglob
  have hall := List.all_eq_true.mp h (Ω_i, tr_i) hm
  cases htr : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel fd Ω_i tr_i with
  | none => simp [htr] at hall
  | some Ω_end =>
    simp only [htr] at hall
    have heq : Ω_end = Ω_join := SymState.beq_sound hall
    subst heq
    exact checkStateRelTraceWithEnv?_sound hsglob htr


end BodyAndFunctionChecker

end Aeneas.Sym.Checker
