import Proofs.Aeneas.Elab.TranslateReorgAndStateRel

/-!
# Elaborated Rvalue, Call-Site, & Straight-Step `ITree` Extractors (`M75b`)

Companion module to `Proofs/Aeneas/Elab/TranslateExprAndBody.lean` (`M75`) atop
`Proofs.Aeneas.Elab.TranslateReorgAndStateRel`:

1. `extractOperandsITree?` / `_sound` and modular `extractRvalITree?` / `_sound`
   (ref, unary, binary, aggregate, discriminant/len/repeat).
2. `extractCallSiteMatch?` / `_sound` (computable `CallSiteAbsMatch` extractor, `0` `Classical.choose`).
3. `extractStraightStepITree?` / `_sound` and shared `SymStmtCert` control-flow helpers.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Elab

open Aeneas.Sym
open Aeneas.Sym.Checker
open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg
open Aeneas.Std
open Aeneas.ITree
open _root_.ITree (Effect ITree ITreeF)
open _root_.MiniRust.Iris (termE)

/-! ## Section 1: Computable `ITree` Extractors & `evalSymStmtsITree?_sound` -/

section OperandsAndRvalITree

/-- Extract `ITree` for a list of `Operand`s against expected types `τs` threading `nextSym`. -/
def extractOperandsRangeITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
    SymId → SymState → List Operand → (τs : List SymTy) →
    Option (List SymVal × SymState × SymId ×
      (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))))
  | nextSym, Ω, [], [] => some ([], Ω, nextSym, fun env => pure (env, ()))
  | nextSym, Ω, [op], [τ] =>
    match extractOperandRangeITree? krate opaqueAdts ctx nextSym Ω op with
    | some (v, ⟨τ', Ω₁, s₁, it⟩) =>
      if heq : τ'.eqUpToRegions τ = true ∧ τ'.eqUpToErasedRegions τ = true then
        let hc := ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq heq.2)
        some ([v], Ω₁, s₁, if h : τ' = τ then h ▸ it else fun env => do let (e, a) ← it env; pure (e, cast hc a))
      else none
    | none => none
  | nextSym, Ω, op₁ :: op₂ :: ops, τ₁ :: τ₂ :: τs =>
    match extractOperandRangeITree? krate opaqueAdts ctx nextSym Ω op₁ with
    | some (v₁, ⟨τ₁', Ω₁, s₁, it₁⟩) =>
      if heq : τ₁'.eqUpToRegions τ₁ = true ∧ τ₁'.eqUpToErasedRegions τ₁ = true then
        let hc := ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq heq.2)
        (extractOperandsRangeITree? krate opaqueAdts ctx s₁ Ω₁ (op₂ :: ops) (τ₂ :: τs)).map fun (vs, Ω₂, s₂, it₂) =>
          (v₁ :: vs, Ω₂, s₂, fun env => do
            let (env₁, a₁) ← (if h : τ₁' = τ₁ then h ▸ it₁ else fun env => do let (e, a) ← it₁ env; pure (e, cast hc a)) env
            let (env₂, tl) ← it₂ env₁
            pure (env₂, (a₁, tl)))
      else none
    | none => none
  | _, _, _, _ => none

def extractOperandsITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (ops : List Operand) (τs : List SymTy) :
    Option (List SymVal × SymState ×
      (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier)))) :=
  (extractOperandsRangeITree? krate opaqueAdts ctx Ω.freshSym Ω ops τs).map fun (vs, Ω', _, it) => (vs, Ω', it)

theorem extractOperandsRangeITree?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx} :
    ∀ (ops : List Operand) (τs : List SymTy) (s₀ s₁ : SymId) (Ω Ω' : SymState) (vs : List SymVal),
      StaticGlobalSigValid Ω sglob →
      (∀ σ, s₀ ≤ σ → Ω.SymFresh σ) →
      dagPrep_evalOperandsRange? krate opaqueAdts ctx.aliasFuel s₀ Ω ops τs = some (vs, Ω', s₁) →
      StaticLoansMono Ω Ω' ∧ s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
      ∃ it,
        extractOperandsRangeITree? krate opaqueAdts ctx s₀ Ω ops τs = some (vs, Ω', s₁, it) ∧
        EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs τs Ω' it
  | [], [], s₀, s₁, Ω, Ω', vs, _, hfr, h => by
    simp only [dagPrep_evalOperandsRange?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨StaticLoansMono.refl _, Nat.le_refl _, hfr, _, rfl, .nil (Nat.le_refl _) Ω⟩
  | [op], [τ], s₀, s₁, Ω, Ω', vs, hsglob, hfr, h => by
    dsimp only [dagPrep_evalOperandsRange?] at h
    cases ho : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω op with
    | none => rw [ho] at h; cases h
    | some p =>
      rcases p with ⟨v, τ', Ω₁, s₁'⟩; rw [ho] at h; dsimp only at h
      split at h <;> try contradiction
      rename_i heq; simp only [Bool.and_eq_true] at heq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      obtain ⟨hle, hfr', it, hex, hm, hev⟩ := extractOperandRangeITree?_sound ctx hsglob hfr ho
      refine ⟨hm, hle, hfr', _, ?_, .single hev heq.1
        (ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq heq.2))⟩
      dsimp only [extractOperandsRangeITree?]
      rw [hex]; simp only [heq, and_self, ↓reduceDIte]
  | op₁ :: op₂ :: ops, τ₁ :: τ₂ :: τs, s₀, s₂, Ω, Ω', vs, hsglob, hfr, h => by
    dsimp only [dagPrep_evalOperandsRange?] at h
    cases ho : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω op₁ with
    | none => rw [ho] at h; cases h
    | some p =>
      rcases p with ⟨v₁, τ₁', Ω₁, s₁⟩; rw [ho] at h; dsimp only at h
      split at h <;> try contradiction
      rename_i heq; simp only [Bool.and_eq_true] at heq
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨⟨vs', Ω₂, s₂'⟩, hrest, hEq⟩
      injection hEq with hvs hrestEq
      injection hrestEq with hΩ hs₂; subst hvs hΩ hs₂
      obtain ⟨hle₁, hfr₁, it₁, hex₁, hm₁, hev₁⟩ := extractOperandRangeITree?_sound ctx hsglob hfr ho
      obtain ⟨hm₂, hle₂, hfr₂, it₂, hex₂, hev₂⟩ := extractOperandsRangeITree?_sound ctx (op₂ :: ops) (τ₂ :: τs)
        s₁ s₂' Ω₁ Ω₂ vs' (StaticGlobalSigValid.mono hsglob hm₁) hfr₁ hrest
      cases vs' with
      | nil => cases hev₂
      | cons v₂ vs =>
        refine ⟨hm₁.trans hm₂, Nat.le_trans hle₁ hle₂, hfr₂, _, ?_, .cons hev₁ hev₂ heq.1
          (ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq heq.2))⟩
        dsimp only [extractOperandsRangeITree?]
        rw [hex₁]; simp only [heq, and_self, ↓reduceDIte, hex₂, Option.map_some]
  | [], _ :: _, _, _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, _, _, h => by
    simp [dagPrep_evalOperandsRange?] at h
  | [_], _ :: _ :: _, _, _, _, _, _, _, _, h => by
    dsimp only [dagPrep_evalOperandsRange?] at h
    cases ho : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel _ _ _ with
    | none => rw [ho] at h; cases h
    | some _ => rw [ho] at h; dsimp only at h; split at h <;> cases h
  | _ :: _ :: _, [_], _, _, _, _, _, _, _, h => by
    dsimp only [dagPrep_evalOperandsRange?] at h
    cases ho : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel _ _ _ with
    | none => rw [ho] at h; cases h
    | some _ => rw [ho] at h; dsimp only at h; split at h <;> cases h

theorem extractOperandsITree?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    (ops : List Operand) (τs : List SymTy) (Ω Ω' : SymState) (vs : List SymVal)
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : dagPrep_evalOperands? krate opaqueAdts ctx.aliasFuel Ω ops τs = some (vs, Ω')) :
    ∃ it,
      extractOperandsITree? krate opaqueAdts ctx Ω ops τs = some (vs, Ω', it) ∧
      StaticLoansMono Ω Ω' ∧ EvalOperands krate opaqueAdts ctx sglob Ω ops vs τs Ω' it := by
  simp only [dagPrep_evalOperands?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨vs', Ω'', s₁⟩, h', rfl, rfl⟩
  have hfr : ∀ σ, Ω.freshSym ≤ σ → Ω.SymFresh σ := fun σ hle hcon =>
    not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le hle) ((mem_allSyms_iff_containsSym Ω σ).mpr hcon)
  obtain ⟨hm, _, _, it, hex, hit⟩ := extractOperandsRangeITree?_sound ctx ops τs Ω.freshSym s₁ Ω Ω'' vs' hsglob hfr h'
  exact ⟨it, by simp [extractOperandsITree?, hex], hm, Ω.freshSym, s₁, Nat.le_refl _, hit⟩

def extractRefSharedReuseITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω₁ : SymState)
    (sp : SymPlace) (pl : MiniRust.LLBC.Reg.Place) (destTy? : Option SymTy)
    (it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) :
    Option (SymVal × Σ τ : SymTy, SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ))) :=
  let ρ := match destTy? with | some (.ref r _ .Shared) => r | _ => .erased
  match resolvePlaceRead? Ω₁ sp 16 with
  | some t =>
    if !t.isHoleTarget then none
    else match t.read? Ω₁, placeSymTy? krate ctx.aliasFuel pl with
    | some (.loanShr ℓ snap), some ty_pl =>
      let ty := match destTy? with | some (.ref _ t_d .Shared) => t_d | _ => ty_pl
      if ty.eqUpToRegions ty_pl && valMatchesErasedTy krate opaqueAdts snap ty &&
         dagPrep_canEvalFn krate opaqueAdts Ω₁ ctx.aliasFuel 32 snap ty then
        let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 snap ty
        some (.borrowShr ℓ ty, ⟨.ref ρ ty .Shared, Ω₁, fun env => do
          let env₁ ← it_pl env
          match valOf env₁ with
          | some a => pure (env₁.mintFreshLoan Ω₁.allLoans ℓ, cast (ctx.carrier_ref ρ ty .Shared).symm a)
          | none => Aeneas.ITree.ub "missing sym val"⟩)
      else none
    | _, _ => none
  | none => none

def extractRefSharedAllocITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω₁ : SymState)
    (sp : SymPlace) (pl : MiniRust.LLBC.Reg.Place) (destTy? : Option SymTy)
    (it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) :
    Option (SymVal × Σ τ : SymTy, SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ))) :=
  let ρ := match destTy? with | some (.ref r _ .Shared) => r | _ => .erased
  match resolvePlace? Ω₁ sp 16 with
  | none => none
  | some h =>
    if !noAliasedBoxDerefPtr Ω₁ sp || !h.hasPhysicalPlace || h.insideLoanShr then none
    else match h.read? Ω₁, placeSymTy? krate ctx.aliasFuel pl with
    | some v, some ty_pl =>
      let ty := match destTy? with | some (.ref _ t_d .Shared) => t_d | _ => ty_pl
      if ty.eqUpToRegions ty_pl && semValMatchesErasedTy krate opaqueAdts v ty &&
         !v.isLoanShr && !v.hasLoans && v.srHasNoBot && !v.hasResBorrow &&
         !v.hasIgnored && v.hasNoSymB && (boxDerefPtrPlacesInVal v).isEmpty &&
         dagPrep_canEvalFn krate opaqueAdts Ω₁ ctx.aliasFuel 32 v ty then
        let ℓ := Ω₁.freshLoan
        (h.write? Ω₁ (.loanShr ℓ v)).map fun Ω' =>
          let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v ty
          (.borrowShr ℓ ty, ⟨.ref ρ ty .Shared, Ω', fun env => do
            let env₁ ← it_pl env
            match valOf env₁ with
            | some a => pure (env₁.mintFreshLoan Ω₁.allLoans ℓ, cast (ctx.carrier_ref ρ ty .Shared).symm a)
            | none => Aeneas.ITree.ub "missing sym val"⟩)
      else none
    | _, _ => none

def extractRvalRefRangeITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (nextSym : SymId) (Ω : SymState)
    (pl : MiniRust.LLBC.Reg.Place) (bk : BorrowKind) (destTy? : Option SymTy) :
    Option (SymVal × Σ τ : SymTy, SymState × SymId × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ))) :=
  match bk with
  | .Shared =>
    match extractPlaceExprRangeITree? krate opaqueAdts ctx nextSym Ω pl with
    | none => none
    | some (sp, Ω₁, s₁, it_pl) =>
      if !dagPrep_checkPlaceBounds Ω₁ sp then none
      else ((extractRefSharedReuseITree? krate opaqueAdts ctx Ω₁ sp pl destTy? it_pl).orElse fun _ =>
        extractRefSharedAllocITree? krate opaqueAdts ctx Ω₁ sp pl destTy? it_pl).map fun (v, ⟨τ, Ω', it⟩) =>
          (v, ⟨τ, Ω', s₁, it⟩)
  | .Mut | .UniqueImmutable =>
    let ρ := match destTy? with | some (.ref r _ .Mut) => r | _ => .erased
    match extractPlaceExprRangeITree? krate opaqueAdts ctx nextSym Ω pl with
    | none => none
    | some (sp, Ω₁, s₁, it_pl) =>
      if !dagPrep_checkPlaceBounds Ω₁ sp then none
      else match resolvePlace? Ω₁ sp 16 with
      | none => none
      | some h =>
        if !noAliasedBoxDerefPtr Ω₁ sp || !h.hasPhysicalPlace || h.insideLoanShr then none
        else match h.read? Ω₁, placeSymTy? krate ctx.aliasFuel pl with
        | some v, some ty_pl =>
          let ty := match destTy? with | some (.ref _ t_d .Mut) => t_d | _ => ty_pl
          if ty.eqUpToRegions ty_pl && semValMatchesErasedTy krate opaqueAdts v ty &&
             !v.hasLoans && v.srHasNoBot && !v.hasResBorrow && !v.hasIgnored &&
             (boxDerefPtrPlacesInVal v).isEmpty &&
             dagPrep_canEvalFn krate opaqueAdts Ω₁ ctx.aliasFuel 32 v ty then
            let ℓ := Ω₁.freshLoan
            (h.write? Ω₁ (.loanMut ℓ ty)).map fun Ω' =>
              let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v ty
              (.borrowMut ℓ v, ⟨.ref ρ ty .Mut, Ω', s₁, fun env => do
                let env₁ ← it_pl env
                match valOf env₁ with
                | some a => pure (env₁.mintFreshLoan Ω₁.allLoans ℓ, cast (ctx.carrier_ref ρ ty .Mut).symm a)
                | none => Aeneas.ITree.ub "missing sym val"⟩)
          else none
        | _, _ => none
  | .TwoPhaseMut =>
    let ρ := match destTy? with | some (.ref r _ .Mut) => r | _ => .erased
    match extractPlaceExprRangeITree? krate opaqueAdts ctx nextSym Ω pl with
    | none => none
    | some (sp, Ω₁, s₁, it_pl) =>
      if !dagPrep_checkPlaceBounds Ω₁ sp then none
      else match resolvePlace? Ω₁ sp 16 with
      | none => none
      | some h =>
        if !noAliasedBoxDerefPtr Ω₁ sp || !h.hasPhysicalPlace || h.insideLoanShr then none
        else match h.read? Ω₁, placeSymTy? krate ctx.aliasFuel pl with
        | some v, some ty_pl =>
          let ty := match destTy? with | some (.ref _ t_d .Mut) => t_d | _ => ty_pl
          if ty.eqUpToRegions ty_pl && semValMatchesErasedTy krate opaqueAdts v ty &&
             !v.isLoanShr && !v.hasLoans && v.srHasNoBot && !v.hasResBorrow && !v.hasIgnored &&
             (boxDerefPtrPlacesInVal v).isEmpty &&
             dagPrep_canEvalFn krate opaqueAdts Ω₁ ctx.aliasFuel 32 v ty then
            let ℓ := Ω₁.freshLoan
            (h.write? Ω₁ (.loanShr ℓ v)).map fun Ω' =>
              let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v ty
              (.borrowRes ℓ ty, ⟨.ref ρ ty .Mut, Ω', s₁, fun env => do
                let env₁ ← it_pl env
                match valOf env₁ with
                | some a => pure (env₁.mintFreshLoan Ω₁.allLoans ℓ, cast (ctx.carrier_ref ρ ty .Mut).symm a)
                | none => Aeneas.ITree.ub "missing sym val"⟩)
          else none
        | _, _ => none
  | .Shallow | .Fake =>
    match extractPlaceExprRangeITree? krate opaqueAdts ctx nextSym Ω pl with
    | none => none
    | some (sp, Ω₁, s₁, it_pl) =>
      if !dagPrep_checkPlaceBounds Ω₁ sp then none
      else match resolvePlaceRead? Ω₁ sp 16 with
      | none => none
      | some t =>
        if !t.isHoleTarget then none
        else match t.read? Ω₁, placeSymTy? krate ctx.aliasFuel pl with
        | some v_raw, some ty_pl =>
          let v := v_raw.stripLoans
          let ty := match destTy? with | some (.ref _ t_d .Shared) => t_d | _ => ty_pl
          if ty.eqUpToRegions ty_pl && semValMatchesErasedTy krate opaqueAdts v ty && v.srHasNoBot &&
             dagPrep_canEvalFn krate opaqueAdts Ω₁ ctx.aliasFuel 32 v ty then
            let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v ty
            some (.borrowFake ty, ⟨.ref .erased ty .Shared, Ω₁, s₁, fun env => do
              let env₁ ← it_pl env
              match valOf env₁ with
              | some a => pure (env₁, cast (ctx.carrier_ref .erased ty .Shared).symm a)
              | none => Aeneas.ITree.ub "missing sym val"⟩)
          else none
        | _, _ => none

def extractRvalRefITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState)
    (pl : MiniRust.LLBC.Reg.Place) (bk : BorrowKind) (destTy? : Option SymTy) :
    Option (SymVal × Σ τ : SymTy, SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ))) :=
  (extractRvalRefRangeITree? krate opaqueAdts ctx Ω.freshSym Ω pl bk destTy?).map
    fun (v, ⟨τ, Ω', _, it⟩) => (v, ⟨τ, Ω', it⟩)

def extractRvalUnaryRangeITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (nextSym : SymId) (Ω : SymState)
    (unop : UnOp) (op : Operand) (destTy? : Option SymTy) :
    Option (SymVal × Σ τ : SymTy, SymState × SymId × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ))) :=
  match unop with
  | .Cast kind =>
    match extractBoxPlaceAndTy? krate ctx.aliasFuel op with
    | some (_, boxSp, innerTy) =>
      let rk? : Option RefKind := match kind with
        | .Other "BoxDerefTransmute" => match destTy? with | some (.rawPtr _ rk) => some rk | _ => some .Mut
        | .Transmute t =>
          match (SymTy.ofLLBCTy? krate ctx.aliasFuel t 0).map (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
          | some (.rawPtr innerTy' rk) => if innerTy' == innerTy then some rk else none
          | _ => none
        | _ => none
      match rk? with
      | some rk =>
        if !dagPrep_checkPlaceBounds Ω boxSp then none
        else match resolvePlace? Ω boxSp 16 with
        | some h_box =>
          match h_box.read? Ω with
          | some (.box _) =>
            some (.boxDerefPtr boxSp innerTy, ⟨.rawPtr innerTy rk, Ω, nextSym,
              fun env => pure (env, cast (ctx.carrier_rawPtr innerTy rk).symm (UScalar.zero (ptrBits := 64) (ty := .Usize)))⟩)
          | _ => none
        | none => none
      | none => none
    | none =>
      match kind with
      | .Unsize _ _ _ =>
        match extractOperandRangeITree? krate opaqueAdts ctx nextSym Ω op with
        | some (.borrowShr ℓ (.array elemTy len), ⟨.ref ρ (.array elemTy' len') .Shared, Ω₁, s₁, it_op⟩) =>
          if h : elemTy == elemTy' && len == len' && !elemTy.hasBorrows && Ω₁.hasLoanShrArray ℓ len then
            have h12 : (elemTy == elemTy' && len == len') = true :=
              (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).1
            let ⟨he, hl⟩ := Bool.and_eq_true _ _ |>.mp h12
            have h1 : elemTy = elemTy' := beq_iff_eq.mp he
            have h2 : len = len' := beq_iff_eq.mp hl
            some (.borrowShr ℓ (.slice elemTy), ⟨.ref ρ (.slice elemTy) .Shared, Ω₁, s₁, fun env => do
              let (env₁, a) ← it_op env
              have hc1 : ctx.carrier (.ref ρ (.array elemTy' len') .Shared) = List (ctx.carrier elemTy) := by
                rw [← h1, ← h2, ctx.carrier_ref, ctx.carrier_array]
              have hc2 : ctx.carrier (.ref ρ (.slice elemTy) .Shared) = List (ctx.carrier elemTy) := by
                rw [ctx.carrier_ref, ctx.carrier_slice]
              pure (env₁, cast (hc1.trans hc2.symm) a)⟩)
          else none
        | some (.borrowMut ℓ (.array elemTy es), ⟨.ref ρ (.array elemTy' len) .Mut, Ω₁, s₁, it_op⟩) =>
          if h : elemTy == elemTy' && !elemTy.hasBorrows && Ω₁.hasLoanMutArray ℓ len then
            have h1 : elemTy = elemTy' := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).1
            some (.borrowMut ℓ (.slice elemTy es), ⟨.ref ρ (.slice elemTy) .Mut, Ω₁, s₁, fun env => do
              let (env₁, a) ← it_op env
              have hc1 : ctx.carrier (.ref ρ (.array elemTy' len) .Mut) = List (ctx.carrier elemTy) := by
                rw [h1, ctx.carrier_ref, ctx.carrier_array]
              have hc2 : ctx.carrier (.ref ρ (.slice elemTy) .Mut) = List (ctx.carrier elemTy) := by
                rw [ctx.carrier_ref, ctx.carrier_slice]
              pure (env₁, cast (hc1.trans hc2.symm) a)⟩)
          else none
        | some (.borrowRes ℓ (.array elemTy len), ⟨.ref ρ (.array elemTy' len') .Mut, Ω₁, s₁, it_op⟩) =>
          if h : elemTy == elemTy' && len == len' && !elemTy.hasBorrows && Ω₁.hasLoanShrArray ℓ len then
            have h12 : (elemTy == elemTy' && len == len') = true :=
              (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).1
            let ⟨he, hl⟩ := Bool.and_eq_true _ _ |>.mp h12
            have h1 : elemTy = elemTy' := beq_iff_eq.mp he
            have h2 : len = len' := beq_iff_eq.mp hl
            some (.borrowRes ℓ (.slice elemTy), ⟨.ref ρ (.slice elemTy) .Mut, Ω₁, s₁, fun env => do
              let (env₁, a) ← it_op env
              have hc1 : ctx.carrier (.ref ρ (.array elemTy' len') .Mut) = List (ctx.carrier elemTy) := by
                rw [← h1, ← h2, ctx.carrier_ref, ctx.carrier_array]
              have hc2 : ctx.carrier (.ref ρ (.slice elemTy) .Mut) = List (ctx.carrier elemTy) := by
                rw [ctx.carrier_ref, ctx.carrier_slice]
              pure (env₁, cast (hc1.trans hc2.symm) a)⟩)
          else none
        | _ => none
      | .Scalar s_out =>
        match extractOperandRangeITree? krate opaqueAdts ctx nextSym Ω op with
        | some (_, ⟨.scalar s_in, Ω₁, s_op, it_op⟩) =>
          let σ_out := s_op
          some (.sym σ_out (.scalar s_out), ⟨.scalar s_out, Ω₁, s_op + 1, fun env => do
            let (env₁, a_in) ← it_op env
            match carrierToScalarVal? ctx s_in a_in with
            | none => Aeneas.ITree.ub "unaryScalar input mismatch"
            | some sv_in =>
              let sv_out ← evalIntUnOpITree (.Cast (.Scalar s_out)) sv_in
              match scalarValToCarrier? ctx s_out sv_out with
              | none => Aeneas.ITree.ub "unaryScalar output mismatch"
              | some a_out => pure (env₁.insertVal σ_out (.scalar s_out) a_out, a_out)⟩)
        | _ => none
      | _ => none
  | .Not | .Neg _ =>
    match extractOperandRangeITree? krate opaqueAdts ctx nextSym Ω op with
    | some (_, ⟨.scalar s_in, Ω₁, s_op, it_op⟩) =>
      let σ_out := s_op
      some (.sym σ_out (.scalar s_in), ⟨.scalar s_in, Ω₁, s_op + 1, fun env => do
        let (env₁, a_in) ← it_op env
        match carrierToScalarVal? ctx s_in a_in with
        | none => Aeneas.ITree.ub "unaryScalar input mismatch"
        | some sv_in =>
          let sv_out ← evalIntUnOpITree unop.erase sv_in
          match scalarValToCarrier? ctx s_in sv_out with
          | none => Aeneas.ITree.ub "unaryScalar output mismatch"
          | some a_out => pure (env₁.insertVal σ_out (.scalar s_in) a_out, a_out)⟩)
    | _ => none
  | _ => none

def extractRvalUnaryITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState)
    (unop : UnOp) (op : Operand) (destTy? : Option SymTy) :
    Option (SymVal × Σ τ : SymTy, SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ))) :=
  (extractRvalUnaryRangeITree? krate opaqueAdts ctx Ω.freshSym Ω unop op destTy?).map
    fun (v, ⟨τ, Ω', _, it⟩) => (v, ⟨τ, Ω', it⟩)

def extractRvalBinaryRangeITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (nextSym : SymId) (Ω : SymState)
    (binop : BinOp) (lhs rhs : Operand) (destTy? : Option SymTy) :
    Option (SymVal × Σ τ : SymTy, SymState × SymId × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ))) :=
  if binop == .Offset then none
  else if binop == .AddChecked || binop == .SubChecked || binop == .MulChecked then
    match extractOperandRangeITree? krate opaqueAdts ctx nextSym Ω lhs with
    | some (_, ⟨.scalar (.Integer ity), Ω₁, s_l, it_l⟩) =>
      match extractOperandRangeITree? krate opaqueAdts ctx s_l Ω₁ rhs with
      | some (_, ⟨.scalar (.Integer ity'), Ω₂, s_r, it_r⟩) =>
        if h : ity = ity' then
          let σ_v := s_r
          let σ_ov := s_r + 1
          let outTy := SymTy.tuple [.scalar (.Integer ity), .scalar .Bool]
          have heqProd : ctx.carrier outTy = (ctx.carrier (.scalar (.Integer ity)) × ctx.carrier (.scalar .Bool)) := by
            rw [ctx.carrier_tuple]; rfl
          some (.tuple [.sym σ_v (.scalar (.Integer ity)), .sym σ_ov (.scalar .Bool)], ⟨outTy, Ω₂, s_r + 2, fun env => do
            let (env₁, a_l) ← it_l env
            let (env₂, a_r) ← (h ▸ it_r) env₁
            match carrierToScalarVal? ctx (.Integer ity) a_l, carrierToScalarVal? ctx (.Integer ity) a_r with
            | some sv_l, some sv_r =>
              let sv_out ← evalIntBinOpITree binop sv_l sv_r
              match sv_out with
              | .intWithOverflow _ity' val ov =>
                match scalarValToCarrier? ctx (.Integer ity) val.toScalarVal with
                | some a_v =>
                  let a_ov := cast ctx.carrier_bool.symm ov
                  let env₃ := (env₂.insertVal σ_v (.scalar (.Integer ity)) a_v).insertVal σ_ov (.scalar .Bool) a_ov
                  pure (env₃, cast heqProd.symm (a_v, a_ov))
                | none => Aeneas.ITree.ub "binaryChecked output mismatch"
              | _ => Aeneas.ITree.ub "binaryChecked kind mismatch"
            | _, _ => Aeneas.ITree.ub "binaryChecked input mismatch"⟩)
        else none
      | _ => none
    | _ => none
  else
    match extractOperandRangeITree? krate opaqueAdts ctx nextSym Ω lhs with
    | some (_, ⟨.scalar s_l, Ω₁, s_l_id, it_l⟩) =>
      match extractOperandRangeITree? krate opaqueAdts ctx s_l_id Ω₁ rhs with
      | some (_, ⟨.scalar s_r, Ω₂, s_r_id, it_r⟩) =>
        let s_out := match destTy? with
          | some (.scalar s) => s
          | _ => match binop with
            | .Eq | .Ne | .Lt | .Le | .Ge | .Gt => .Bool
            | _ => s_r
        let σ_out := s_r_id
        some (.sym σ_out (.scalar s_out), ⟨.scalar s_out, Ω₂, s_r_id + 1, fun env => do
          let (env₁, a_l) ← it_l env
          let (env₂, a_r) ← it_r env₁
          match carrierToScalarVal? ctx s_l a_l, carrierToScalarVal? ctx s_r a_r with
          | some sv_l, some sv_r =>
            let sv_out ← evalIntBinOpITree binop sv_l sv_r
            match scalarValToCarrier? ctx s_out sv_out with
            | none => Aeneas.ITree.ub "binaryScalar output mismatch"
            | some a_out => pure (env₂.insertVal σ_out (.scalar s_out) a_out, a_out)
          | _, _ => Aeneas.ITree.ub "binaryScalar input mismatch"⟩)
      | _ => none
    | _ => none

def extractRvalBinaryITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState)
    (binop : BinOp) (lhs rhs : Operand) (destTy? : Option SymTy) :
    Option (SymVal × Σ τ : SymTy, SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ))) :=
  (extractRvalBinaryRangeITree? krate opaqueAdts ctx Ω.freshSym Ω binop lhs rhs destTy?).map
    fun (v, ⟨τ, Ω', _, it⟩) => (v, ⟨τ, Ω', it⟩)

def extractRvalAggRangeITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (nextSym : SymId) (Ω : SymState)
    (kind : AggregateKind) (ops : List Operand) (destTy? : Option SymTy) :
    Option (SymVal × Σ τ : SymTy, SymState × SymId × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ))) :=
  match kind with
  | .Adt tref none none =>
    match tref.builtin with
    | some (.Tuple _) =>
      match destTy? with
      | some (.tuple τs) =>
        (extractOperandsRangeITree? krate opaqueAdts ctx nextSym Ω ops τs).map fun (vs, Ω', s₁, it_ops) =>
          (.tuple vs, ⟨.tuple τs, Ω', s₁, fun env => do
            let (env', tup) ← it_ops env
            pure (env', cast (ctx.carrier_tuple τs).symm tup)⟩)
      | _ => none
    | none =>
      if opaqueAdts.contains tref.id then none
      else match (SymTy.ofLLBCTy? krate ctx.aliasFuel (.Adt tref) 0).map
          (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
      | some (.adt tid rs ts cs trs) =>
        if tid != tref.id then none
        else match structAdtFields? krate opaqueAdts tid rs ts cs trs ctx.aliasFuel with
        | some (none, fieldTys) =>
          (extractOperandsRangeITree? krate opaqueAdts ctx nextSym Ω ops fieldTys).map fun (vs, Ω', s₁, it_ops) =>
            (.tuple vs, ⟨.adt tid rs ts cs trs, Ω', s₁, fun env => do
              let (env', tup) ← it_ops env
              match ctx.adtCodec.packStruct? tid rs ts cs trs fieldTys tup with
              | some a => pure (env', a)
              | none => Aeneas.ITree.ub "packStruct failed"⟩)
        | _ => none
      | _ => none
    | _ => none
  | .Adt tref (some vid) none =>
    if tref.builtin.isSome || opaqueAdts.contains tref.id then none
    else match (SymTy.ofLLBCTy? krate ctx.aliasFuel (.Adt tref) 0).map
        (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
    | some (.adt tid rs ts cs trs) =>
      if tid != tref.id then none
      else match enumAdtVariantFields? krate opaqueAdts tid rs ts cs trs vid none ctx.aliasFuel with
      | some (vd, fieldTys) =>
        (extractOperandsRangeITree? krate opaqueAdts ctx nextSym Ω ops fieldTys).map fun (vs, Ω', s₁, it_ops) =>
          (.variant tid vid vd.discriminant.value vs, ⟨.adt tid rs ts cs trs, Ω', s₁, fun env => do
            let (env', tup) ← it_ops env
            match ctx.adtCodec.packVariant? tid rs ts cs trs vid fieldTys tup with
            | some a => pure (env', a)
            | none => Aeneas.ITree.ub "packVariant failed"⟩)
      | none => none
    | _ => none
  | .Array llbcElem _ =>
    match (SymTy.ofLLBCTy? krate ctx.aliasFuel llbcElem 0).map
        (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
    | some elemTy =>
      (extractOperandsRangeITree? krate opaqueAdts ctx nextSym Ω ops (List.replicate ops.length elemTy)).map
        fun (vs, Ω', s₁, it_ops) =>
          (.array elemTy vs, ⟨.array elemTy ops.length, Ω', s₁, fun env => do
            let (env', tup) ← it_ops env
            have heq : (List.replicate ops.length elemTy).map ctx.carrier = List.replicate ops.length (ctx.carrier elemTy) :=
              List.map_replicate
            pure (env', cast (ctx.carrier_array elemTy ops.length).symm
              (listOfRightProdReplicate ops.length (cast (congrArg rightProdType heq) tup)))⟩)
    | none => none
  | _ => none

def extractRvalAggITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState)
    (kind : AggregateKind) (ops : List Operand) (destTy? : Option SymTy) :
    Option (SymVal × Σ τ : SymTy, SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ))) :=
  (extractRvalAggRangeITree? krate opaqueAdts ctx Ω.freshSym Ω kind ops destTy?).map
    fun (v, ⟨τ, Ω', _, it⟩) => (v, ⟨τ, Ω', it⟩)

def extractRvalDiscLenRepRangeITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (nextSym : SymId) (Ω : SymState)
    (rv : Rvalue) (destTy? : Option SymTy) :
    Option (SymVal × Σ τ : SymTy, SymState × SymId × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ))) :=
  match rv with
  | .Discriminant pl =>
    let it : IntegerTy := match destTy? with
      | some (.scalar (.Integer it')) => it'
      | _ => .Signed .Isize
    match extractPlaceExprRangeITree? krate opaqueAdts ctx nextSym Ω pl with
    | none => none
    | some (sp, Ω₁, s_pl, it_pl) =>
      if !dagPrep_checkPlaceBounds Ω₁ sp then none
      else match resolvePlaceRead? Ω₁ sp 16 with
      | none => none
      | some t =>
        if !t.isHoleTarget then none
        else match t.read? Ω₁ with
        | none => none
        | some v_raw =>
          match v_raw.stripLoans with
          | .variant tyId vid disc fs =>
            match placeSymTy? krate ctx.aliasFuel pl with
            | some adtTy =>
              if valMatchesErasedTy krate opaqueAdts (.variant tyId vid disc fs) adtTy then
                (intToIntegerCarrier? ctx it disc).map fun a_d =>
                  (.int it disc, ⟨.scalar (.Integer it), Ω₁, s_pl, fun env => do
                    let env₁ ← it_pl env
                    pure (env₁, a_d)⟩)
              else none
            | none => none
          | .sym σ (.adt id rs ts cs trs) | .symB σ (.adt id rs ts cs trs) =>
            if valMatchesErasedTy krate opaqueAdts (.sym σ (.adt id rs ts cs trs)) (.adt id rs ts cs trs) then
              let σ_d := s_pl
              some (.sym σ_d (.scalar (.Integer it)), ⟨.scalar (.Integer it), Ω₁, s_pl + 1, fun env => do
                let env₁ ← it_pl env
                match env₁.vals σ (.adt id rs ts cs trs) with
                | none => Aeneas.ITree.ub "missing sym enum"
                | some a_enum =>
                  match ctx.adtCodec.unpackVariant? id rs ts cs trs a_enum with
                  | none => Aeneas.ITree.ub "invalid enum variant"
                  | some (_vid, disc, _) =>
                    match intToIntegerCarrier? ctx it disc with
                    | none => Aeneas.ITree.ub "invalid discriminant scalar"
                    | some a_d => pure (env₁.insertVal σ_d (.scalar (.Integer it)) a_d, a_d)⟩)
            else none
          | _ => none
  | .Len pl _ sz? =>
    match extractPlaceExprRangeITree? krate opaqueAdts ctx nextSym Ω pl with
    | none => none
    | some (sp, Ω₁, s_pl, it_pl) =>
      if !dagPrep_checkPlaceBounds Ω₁ sp then none
      else match resolvePlaceRead? Ω₁ sp 16 with
      | none => none
      | some t =>
        if !t.isHoleTarget then none
        else match t.read? Ω₁, placeSymTy? krate ctx.aliasFuel pl with
        | some v_raw, some (.array elemTy len) =>
          let szOk := match sz? with | some c => constNatVal? c == some len | none => false
          if szOk && valMatchesErasedTy krate opaqueAdts v_raw.stripLoans (.array elemTy len) then
            some (.int (.Unsigned .Usize) len, ⟨.scalar (.Integer (.Unsigned .Usize)), Ω₁, s_pl, fun env => do
              let env₁ ← it_pl env
              let a_len ← natToUsizeCarrierITree ctx len
              pure (env₁, a_len)⟩)
          else none
        | some v_raw, some (.slice elemTy) =>
          if sz?.isNone && valMatchesErasedTy krate opaqueAdts v_raw.stripLoans (.slice elemTy) &&
             dagPrep_canEvalFn krate opaqueAdts Ω₁ ctx.aliasFuel 32 v_raw.stripLoans (.slice elemTy) then
            let σ_len := s_pl
            let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v_raw.stripLoans (.slice elemTy)
            some (.sym σ_len (.scalar (.Integer (.Unsigned .Usize))), ⟨.scalar (.Integer (.Unsigned .Usize)), Ω₁, s_pl + 1, fun env => do
              let env₁ ← it_pl env
              match valOf env₁ with
              | none => Aeneas.ITree.ub "missing sym slice"
              | some a =>
                let xs : List (ctx.carrier elemTy) := cast (ctx.carrier_slice elemTy) a
                let a_len ← natToUsizeCarrierITree ctx xs.length
                pure (env₁.insertVal σ_len (.scalar (.Integer (.Unsigned .Usize))) a_len, a_len)⟩)
          else none
        | _, _ => none
  | .Repeat op _ cnt =>
    match constNatVal? cnt with
    | none => none
    | some n =>
      match extractOperandRangeITree? krate opaqueAdts ctx nextSym Ω op with
      | none => none
      | some (v, ⟨elemTy, Ω', s_op, it_op⟩) =>
        if n == 1 then
          some (.array elemTy [v], ⟨.array elemTy n, Ω', s_op, fun env => do
            let (env', a) ← it_op env
            pure (env'.withVals id, cast (ctx.carrier_array elemTy n).symm (List.replicate n a))⟩)
        else if dagPrep_isAlwaysCopyable krate opaqueAdts ctx.aliasFuel elemTy 16 && op.isNonMoving then
          (dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? s_op (List.replicate n v)).map
            fun (vs, _, s₁) =>
              let upd := tebApplyCopyUpd.tebApplyCopyUpdList ctx s_op (List.replicate n v)
              (.array elemTy vs, ⟨.array elemTy n, Ω', s₁, fun env => do
                let (env', a) ← it_op env
                pure (env'.withVals upd, cast (ctx.carrier_array elemTy n).symm (List.replicate n a))⟩)
        else none
  | _ => none

def extractRvalDiscLenRepITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState)
    (rv : Rvalue) (destTy? : Option SymTy) :
    Option (SymVal × Σ τ : SymTy, SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ))) :=
  (extractRvalDiscLenRepRangeITree? krate opaqueAdts ctx Ω.freshSym Ω rv destTy?).map
    fun (v, ⟨τ, Ω', _, it⟩) => (v, ⟨τ, Ω', it⟩)

/-- Computable `EvalRvalRange` `ITree` extractor mirroring `dagPrep_evalRvalRange?`. -/
def extractRvalRangeITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (nextSym : SymId) (Ω : SymState) (rv : Rvalue)
    (destTy? : Option SymTy := none) :
    Option (SymVal × Σ τ : SymTy, SymState × SymId × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ))) :=
  match rv with
  | .Use op _ => extractOperandRangeITree? krate opaqueAdts ctx nextSym Ω op
  | .Ref pl bk => extractRvalRefRangeITree? krate opaqueAdts ctx nextSym Ω pl bk destTy?
  | .UnaryOp unop op => extractRvalUnaryRangeITree? krate opaqueAdts ctx nextSym Ω unop op destTy?
  | .BinaryOp binop lhs rhs => extractRvalBinaryRangeITree? krate opaqueAdts ctx nextSym Ω binop lhs rhs destTy?
  | .Aggregate kind ops => extractRvalAggRangeITree? krate opaqueAdts ctx nextSym Ω kind ops destTy?
  | .Discriminant _ | .Len _ _ _ | .Repeat _ _ _ =>
    extractRvalDiscLenRepRangeITree? krate opaqueAdts ctx nextSym Ω rv destTy?
  | _ => none

/-- Computable `EvalRval` `ITree` extractor mirroring `dagPrep_evalRval?`. -/
def extractRvalITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (rv : Rvalue)
    (destTy? : Option SymTy := none) :
    Option (SymVal × Σ τ : SymTy, SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ))) :=
  (extractRvalRangeITree? krate opaqueAdts ctx Ω.freshSym Ω rv destTy?).map fun (v, ⟨τ, Ω', _, it⟩) => (v, ⟨τ, Ω', it⟩)

private theorem extractRvalRefRangeITree?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {pl : MiniRust.LLBC.Reg.Place} {bk : BorrowKind} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hfr : ∀ σ, s₀ ≤ σ → Ω.SymFresh σ)
    (h : dagPrep_evalRvalRange? krate opaqueAdts ctx.aliasFuel s₀ Ω (.Ref pl bk) destTy? = some (v, τ, Ω', s₁)) :
    StaticLoansMono Ω Ω' ∧ s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
    ∃ it,
      extractRvalRefRangeITree? krate opaqueAdts ctx s₀ Ω pl bk destTy? = some (v, ⟨τ, Ω', s₁, it⟩) ∧
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Ref pl bk) v τ Ω' it := by
  cases bk with
  | Shared =>
    dsimp only [dagPrep_evalRvalRange?] at h
    cases hp : dagPrep_evalPlaceExprRange? krate opaqueAdts ctx.aliasFuel s₀ Ω pl with
    | none => rw [hp] at h; cases h
    | some p =>
      rcases p with ⟨sp, Ω₁, s_pl⟩; rw [hp] at h; dsimp only at h
      obtain ⟨hbnd', h⟩ := dp_ite_none_some h
      have hbnd : dagPrep_checkPlaceBounds Ω₁ sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω₁ sp <;> simp_all
      obtain ⟨hle₁, hfr₁, itp, hexp, hm₁, hev₁⟩ := extractPlaceExprRangeITree?_sound ctx hsglob hfr hp
      have hs₁ := StaticGlobalSigValid.mono hsglob hm₁
      let ρ := match destTy? with | some (.ref r _ .Shared) => r | _ => .erased
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨v₀, τ₀, Ω₀⟩, hbody, rfl, rfl, rfl, rfl⟩
      cases hreuse : dagPrep_evalRefSharedReuse? krate opaqueAdts ctx.aliasFuel Ω₁ sp pl destTy? with
      | none =>
        rw [hreuse, Option.orElse_none] at hbody
        have hreN : extractRefSharedReuseITree? krate opaqueAdts ctx Ω₁ sp pl destTy? itp = none := by
          dsimp only [extractRefSharedReuseITree?]
          cases hrr : resolvePlaceRead? Ω₁ sp 16 with
          | none => rfl
          | some t =>
            dsimp only [dagPrep_evalRefSharedReuse?] at hreuse
            rw [hrr] at hreuse; dsimp only at hreuse ⊢
            cases htc : t.isHoleTarget
            · rfl
            · simp only [htc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hreuse ⊢
              cases hrt : t.read? Ω₁ with
              | none => rfl
              | some vr =>
                cases hpt : placeSymTy? krate ctx.aliasFuel pl with
                | none => cases vr <;> rfl
                | some ty_pl =>
                  rw [hrt, hpt] at hreuse
                  cases vr with
                  | loanShr ℓ snap =>
                    dsimp only at hreuse ⊢
                    split at hreuse <;> simp_all
                  | _ => rfl
        dsimp only [dagPrep_evalRefSharedAlloc?] at hbody
        cases hres : resolvePlace? Ω₁ sp 16 with
        | none => rw [hres] at hbody; cases hbody
        | some hHole =>
          rw [hres] at hbody; dsimp only at hbody
          obtain ⟨hcond1, hbody⟩ := dp_ite_none_some hbody
          have hcond1' : noAliasedBoxDerefPtr Ω₁ sp = true ∧ hHole.hasPhysicalPlace = true ∧ hHole.insideLoanShr = false := by
            cases h1 : noAliasedBoxDerefPtr Ω₁ sp <;> cases h2 : hHole.hasPhysicalPlace <;>
              cases h3 : hHole.insideLoanShr <;> simp_all
          cases hread : hHole.read? Ω₁ with
          | none => rw [hread] at hbody; cases hbody
          | some v₀ =>
            cases hplTy : placeSymTy? krate ctx.aliasFuel pl with
            | none => rw [hread, hplTy] at hbody; cases hbody
            | some ty_pl =>
              rw [hread, hplTy] at hbody; dsimp only at hbody
              obtain ⟨hcond2, hbody⟩ := dp_ite_some hbody
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond2
              rcases hcond2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨heqTy, htym⟩, hnlS⟩, hnl⟩, hnb⟩, hnr⟩, hni⟩, hnsb⟩, hnbp⟩, hcan⟩
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hbody
              rcases hbody with ⟨Ωw, hw, rfl, rfl, rfl⟩
              have hval := evalSymValFn?_spec hs₁ hcan
              have hfrW : ∀ σ, s_pl ≤ σ → Ωw.SymFresh σ := fun σ hs =>
                symHole_write?_symFresh_of_sub hread hw
                  (fun hm => by simp only [symsInVal, collectInVal_loanShr] at hm; exact hm) (hfr₁ σ hs)
              refine ⟨hm₁.trans (staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw)), hle₁, hfrW, _, ?_,
                .refSharedAlloc (fun env => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v₀ _)
                  hev₁ (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlace?_sound hres)
                  hcond1'.2.1 hcond1'.2.2 hread ⟨⟨ty_pl, hplTy, heqTy⟩, hcond1'.1, hnbp⟩ htym hnlS hnl hnb hnr hni hnsb
                  Ω₁.freshLoan_isFresh hw (fun env a => hval env.vals a)⟩
              dsimp only [extractRvalRefRangeITree?]
              rw [hexp]; simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hreN, Option.orElse_none]
              dsimp only [extractRefSharedAllocITree?]
              rw [hres]; simp only [hcond1'.1, hcond1'.2.1, hcond1'.2.2, Bool.not_true, Bool.false_eq_true, Bool.or_self, ↓reduceIte,
                hread, hplTy, hnlS, Bool.not_false, hnl, hnb, hnr, hni, hnsb, hnbp, hw]
              erw [heqTy, htym, hcan]; rfl
      | some r =>
        rw [hreuse, Option.orElse_some, Option.some.injEq] at hbody; subst hbody
        dsimp only [dagPrep_evalRefSharedReuse?] at hreuse
        cases hresR : resolvePlaceRead? Ω₁ sp 16 with
        | none => rw [hresR] at hreuse; cases hreuse
        | some t =>
          rw [hresR] at hreuse; dsimp only at hreuse
          obtain ⟨ht', hreuse⟩ := dp_ite_none_some hreuse
          have ht : t.isHoleTarget = true := by cases htc : t.isHoleTarget <;> simp_all
          cases hrt : t.read? Ω₁ with
          | none => rw [hrt] at hreuse; cases hreuse
          | some vr =>
            cases vr with
            | loanShr ℓ snap =>
              cases hplTy : placeSymTy? krate ctx.aliasFuel pl with
              | none => rw [hrt, hplTy] at hreuse; cases hreuse
              | some ty_pl =>
                rw [hrt, hplTy] at hreuse; dsimp only at hreuse
                obtain ⟨hcond, hreuse⟩ := dp_ite_some hreuse
                simp only [Bool.and_eq_true] at hcond
                rcases hcond with ⟨⟨heqTy, htym⟩, hcan⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at hreuse
                rcases hreuse with ⟨rfl, rfl, rfl⟩
                have hval := evalSymValFn?_spec hs₁ hcan
                refine ⟨hm₁, hle₁, hfr₁, _, ?_, .refSharedReuse
                  (fun env => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 snap _)
                  hev₁ (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlaceRead?_sound hresR)
                  ht hrt ⟨ty_pl, hplTy, heqTy⟩ htym (fun env a => hval env.vals a)⟩
                dsimp only [extractRvalRefRangeITree?]
                rw [hexp]; simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                dsimp only [extractRefSharedReuseITree?]
                rw [hresR]; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrt, hplTy]
                erw [heqTy, htym, hcan]; rfl
            | _ => rw [hrt] at hreuse; cases placeSymTy? krate ctx.aliasFuel pl <;> simp_all
  | Mut | UniqueImmutable =>
    dsimp only [dagPrep_evalRvalRange?] at h
    cases hp : dagPrep_evalPlaceExprRange? krate opaqueAdts ctx.aliasFuel s₀ Ω pl with
    | none => rw [hp] at h; cases h
    | some p =>
      rcases p with ⟨sp, Ω₁, s_pl⟩; rw [hp] at h; dsimp only at h
      obtain ⟨hbnd', h⟩ := dp_ite_none_some h
      have hbnd : dagPrep_checkPlaceBounds Ω₁ sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω₁ sp <;> simp_all
      cases hres : resolvePlace? Ω₁ sp 16 with
      | none => rw [hres] at h; cases h
      | some hHole =>
        rw [hres] at h; dsimp only at h
        obtain ⟨hcond1, h⟩ := dp_ite_none_some h
        have hcond1' : noAliasedBoxDerefPtr Ω₁ sp = true ∧ hHole.hasPhysicalPlace = true ∧ hHole.insideLoanShr = false := by
          cases h1 : noAliasedBoxDerefPtr Ω₁ sp <;> cases h2 : hHole.hasPhysicalPlace <;>
            cases h3 : hHole.insideLoanShr <;> simp_all
        cases hread : hHole.read? Ω₁ with
        | none => rw [hread] at h; cases h
        | some v₀ =>
          cases hplTy : placeSymTy? krate ctx.aliasFuel pl with
          | none => rw [hread, hplTy] at h; cases h
          | some ty_pl =>
            rw [hread, hplTy] at h; dsimp only at h
            obtain ⟨hcond2, h⟩ := dp_ite_some h
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond2
            rcases hcond2 with ⟨⟨⟨⟨⟨⟨⟨heqTy, htym⟩, hnl⟩, hnb⟩, hnr⟩, hni⟩, hnbp⟩, hcan⟩
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
            rcases h with ⟨Ωw, hw, rfl, rfl, rfl, rfl⟩
            obtain ⟨hle₁, hfr₁, itp, hexp, hm₁, hev₁⟩ := extractPlaceExprRangeITree?_sound ctx hsglob hfr hp
            have hval := evalSymValFn?_spec (StaticGlobalSigValid.mono hsglob hm₁) hcan
            have hfrW : ∀ σ, s_pl ≤ σ → Ωw.SymFresh σ := fun σ hs =>
              symHole_write?_symFresh_of_sub hread hw
                (fun hm => by simp [symsInVal, collectInVal] at hm) (hfr₁ σ hs)
            refine ⟨hm₁.trans (staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw)), hle₁, hfrW, _, ?_,
              .refMut (fun env => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v₀ _)
                (by first | exact .inl rfl | exact .inr rfl)
                hev₁ (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlace?_sound hres)
                hcond1'.1 hcond1'.2.1 hcond1'.2.2 hread ⟨⟨ty_pl, hplTy, heqTy⟩, hnbp⟩ htym hnl hnb hnr hni
                Ω₁.freshLoan_isFresh hw (fun env a => hval env.vals a)⟩
            dsimp only [extractRvalRefRangeITree?]
            rw [hexp]; simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres,
              hcond1'.1, hcond1'.2.1, hcond1'.2.2, Bool.or_self, hread, hplTy,
              hnl, Bool.not_false, hnb, hnr, hni, hnbp]
            erw [heqTy, htym, hcan, hw]; rfl
  | TwoPhaseMut =>
    dsimp only [dagPrep_evalRvalRange?] at h
    cases hp : dagPrep_evalPlaceExprRange? krate opaqueAdts ctx.aliasFuel s₀ Ω pl with
    | none => rw [hp] at h; cases h
    | some p =>
      rcases p with ⟨sp, Ω₁, s_pl⟩; rw [hp] at h; dsimp only at h
      obtain ⟨hbnd', h⟩ := dp_ite_none_some h
      have hbnd : dagPrep_checkPlaceBounds Ω₁ sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω₁ sp <;> simp_all
      cases hres : resolvePlace? Ω₁ sp 16 with
      | none => rw [hres] at h; cases h
      | some hHole =>
        rw [hres] at h; dsimp only at h
        obtain ⟨hcond1, h⟩ := dp_ite_none_some h
        have hcond1' : noAliasedBoxDerefPtr Ω₁ sp = true ∧ hHole.hasPhysicalPlace = true ∧ hHole.insideLoanShr = false := by
          cases h1 : noAliasedBoxDerefPtr Ω₁ sp <;> cases h2 : hHole.hasPhysicalPlace <;>
            cases h3 : hHole.insideLoanShr <;> simp_all
        cases hread : hHole.read? Ω₁ with
        | none => rw [hread] at h; cases h
        | some v₀ =>
          cases hplTy : placeSymTy? krate ctx.aliasFuel pl with
          | none => rw [hread, hplTy] at h; cases h
          | some ty_pl =>
            rw [hread, hplTy] at h; dsimp only at h
            obtain ⟨hcond2, h⟩ := dp_ite_some h
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond2
            rcases hcond2 with ⟨⟨⟨⟨⟨⟨⟨⟨heqTy, htym⟩, hnlS⟩, hnl⟩, hnb⟩, hnr⟩, hni⟩, hnbp⟩, hcan⟩
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
            rcases h with ⟨Ωw, hw, rfl, rfl, rfl, rfl⟩
            obtain ⟨hle₁, hfr₁, itp, hexp, hm₁, hev₁⟩ := extractPlaceExprRangeITree?_sound ctx hsglob hfr hp
            have hval := evalSymValFn?_spec (StaticGlobalSigValid.mono hsglob hm₁) hcan
            have hfrW : ∀ σ, s_pl ≤ σ → Ωw.SymFresh σ := fun σ hs =>
              symHole_write?_symFresh_of_sub hread hw
                (fun hm => by simp only [symsInVal, collectInVal_loanShr] at hm; exact hm) (hfr₁ σ hs)
            refine ⟨hm₁.trans (staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw)), hle₁, hfrW, _, ?_,
              .refTwoPhase (fun env => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v₀ _)
                hev₁ (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlace?_sound hres)
                hcond1'.1 hcond1'.2.1 hcond1'.2.2 hread ⟨⟨ty_pl, hplTy, heqTy⟩, hnbp⟩ htym hnlS hnl hnb hnr hni
                Ω₁.freshLoan_isFresh hw (fun env a => hval env.vals a)⟩
            dsimp only [extractRvalRefRangeITree?]
            rw [hexp]; simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres,
              hcond1'.1, hcond1'.2.1, hcond1'.2.2, Bool.or_self, hread, hplTy,
              hnlS, Bool.not_false, hnl, hnb, hnr, hni, hnbp]
            erw [heqTy, htym, hcan, hw]; rfl
  | Shallow | Fake =>
    dsimp only [dagPrep_evalRvalRange?] at h
    cases hp : dagPrep_evalPlaceExprRange? krate opaqueAdts ctx.aliasFuel s₀ Ω pl with
    | none => rw [hp] at h; cases h
    | some p =>
      rcases p with ⟨sp, Ω₁, s_pl⟩; rw [hp] at h; dsimp only at h
      obtain ⟨hbnd', h⟩ := dp_ite_none_some h
      have hbnd : dagPrep_checkPlaceBounds Ω₁ sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω₁ sp <;> simp_all
      cases hres : resolvePlaceRead? Ω₁ sp 16 with
      | none => rw [hres] at h; cases h
      | some t =>
        rw [hres] at h; dsimp only at h
        obtain ⟨ht', h⟩ := dp_ite_none_some h
        have ht : t.isHoleTarget = true := by cases htc : t.isHoleTarget <;> simp_all
        cases hread : t.read? Ω₁ with
        | none => rw [hread] at h; cases h
        | some v_raw =>
          cases hplTy : placeSymTy? krate ctx.aliasFuel pl with
          | none => rw [hread, hplTy] at h; cases h
          | some ty_pl =>
            rw [hread, hplTy] at h; dsimp only at h
            obtain ⟨hcond, h⟩ := dp_ite_some h
            simp only [Bool.and_eq_true] at hcond
            rcases hcond with ⟨⟨⟨heqTy, htym⟩, hnb⟩, hcan⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl⟩
            obtain ⟨hle₁, hfr₁, itp, hexp, hm₁, hev₁⟩ := extractPlaceExprRangeITree?_sound ctx hsglob hfr hp
            have hval := evalSymValFn?_spec (StaticGlobalSigValid.mono hsglob hm₁) hcan
            refine ⟨hm₁, hle₁, hfr₁, _, ?_, .refFake (fun env => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v_raw.stripLoans _)
              (by first | exact .inl rfl | exact .inr rfl)
              hev₁ (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlaceRead?_sound hres)
              (.hole ht hread rfl htym) ⟨ty_pl, hplTy, heqTy⟩ htym hnb (fun env a => hval env.vals a)⟩
            dsimp only [extractRvalRefRangeITree?]
            rw [hexp]; simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres,
              ht, hread, hplTy, hnb]
            erw [heqTy, htym, hcan]; rfl

private theorem extractRvalUnaryRangeITree?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {unop : UnOp} {op : Operand} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hfr : ∀ σ, s₀ ≤ σ → Ω.SymFresh σ)
    (h : dagPrep_evalRvalRange? krate opaqueAdts ctx.aliasFuel s₀ Ω (.UnaryOp unop op) destTy? = some (v, τ, Ω', s₁)) :
    StaticLoansMono Ω Ω' ∧ s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
    ∃ it,
      extractRvalUnaryRangeITree? krate opaqueAdts ctx s₀ Ω unop op destTy? = some (v, ⟨τ, Ω', s₁, it⟩) ∧
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.UnaryOp unop op) v τ Ω' it := by
  cases unop with
  | Cast kind =>
    dsimp only [dagPrep_evalRvalRange?] at h
    cases hext : extractBoxPlaceAndTy? krate ctx.aliasFuel op with
    | some boxT =>
      rcases boxT with ⟨boxPl, boxSp, innerTy⟩; rw [hext] at h; dsimp only at h
      have doBox : ∀ rk, (match kind with
          | .Other "BoxDerefTransmute" => match destTy? with | some (.rawPtr _ rk) => some rk | _ => some .Mut
          | .Transmute t =>
            match (SymTy.ofLLBCTy? krate ctx.aliasFuel t 0).map (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
            | some (.rawPtr innerTy' rk) => if innerTy' == innerTy then some rk else none
            | _ => none
          | _ => none) = some rk →
          (if !dagPrep_checkPlaceBounds Ω boxSp then none
           else match resolvePlace? Ω boxSp 16 with
           | some h_box =>
             match h_box.read? Ω with
             | some (.box _) => some (.boxDerefPtr boxSp innerTy, .rawPtr innerTy rk, Ω, s₀)
             | _ => none
           | none => none) = some (v, τ, Ω', s₁) →
          StaticLoansMono Ω Ω' ∧ s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
          ∃ it,
            extractRvalUnaryRangeITree? krate opaqueAdts ctx s₀ Ω (.Cast kind) op destTy? = some (v, ⟨τ, Ω', s₁, it⟩) ∧
            EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.UnaryOp (.Cast kind) op) v τ Ω' it := fun rk hrk h' => by
        obtain ⟨hbnd', h'⟩ := dp_ite_none_some h'
        have hbnd : dagPrep_checkPlaceBounds Ω boxSp = true := by cases hbc : dagPrep_checkPlaceBounds Ω boxSp <;> simp_all
        cases hres : resolvePlace? Ω boxSp 16 with
        | none => rw [hres] at h'; cases h'
        | some h_box =>
          rw [hres] at h'; dsimp only at h'
          cases hrb : h_box.read? Ω with
          | none => rw [hrb] at h'; cases h'
          | some vb =>
            cases vb with
            | box inner =>
              rw [hrb] at h'; simp only [Option.some.injEq, Prod.mk.injEq] at h'; rcases h' with ⟨rfl, rfl, rfl, rfl⟩
              have hkind : kind = .Other "BoxDerefTransmute" ∨
                  ∃ t, kind = .Transmute t ∧
                    (SymTy.ofLLBCTy? krate ctx.aliasFuel t 0).map (·.substRegion RegionVar.normalizeSig) =
                      some (.rawPtr innerTy rk) := by
                cases kind with
                | Other s => by_cases hs : s = "BoxDerefTransmute" <;> simp_all
                | Transmute t =>
                  cases hm : (SymTy.ofLLBCTy? krate ctx.aliasFuel t 0).map (·.substRegion RegionVar.normalizeSig) with
                  | none => simp [hm] at hrk
                  | some tm =>
                    cases tm with
                    | rawPtr i' rk' =>
                      simp only [hm] at hrk
                      obtain ⟨hieq, hrk'⟩ := dp_ite_some hrk
                      simp only [beq_iff_eq, Option.some.injEq] at hieq hrk'; subst hrk' hieq
                      exact .inr ⟨t, rfl, hm⟩
                    | _ => simp [hm] at hrk
                | _ => simp at hrk
              refine ⟨StaticLoansMono.refl _, Nat.le_refl _, hfr, _, ?_,
                .boxDerefTransmute (Nat.le_refl _) hkind hext
                  (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlace?_sound hres) hrb
                  (ctx.carrier_rawPtr innerTy rk)⟩
              dsimp only [extractRvalUnaryRangeITree?]; rw [hext]; dsimp only
              change (match (match kind with
                | .Other "BoxDerefTransmute" => match destTy? with | some (.rawPtr _ rk) => some rk | _ => some .Mut
                | .Transmute t =>
                  match (SymTy.ofLLBCTy? krate ctx.aliasFuel t 0).map (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
                  | some (.rawPtr innerTy' rk) => if innerTy' == innerTy then some rk else none
                  | _ => none
                | _ => none) with | some rk => _ | none => none) = _
              rw [hrk]; simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, hrb]
            | _ => rw [hrb] at h'; cases h'
      split at h
      · exact doBox _ ‹_› h
      · cases h
    | none =>
      rw [hext] at h; dsimp only at h
      cases kind with
      | Unsize _ _ _ =>
        dsimp only at h
        cases ho : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω op with
        | none => rw [ho] at h; cases h
        | some p =>
          rcases p with ⟨v₀, τ₀, Ω₁, s_op⟩; rw [ho] at h
          obtain ⟨hle₁, hfr₁, ito, hexo, hm₁, hev₁⟩ := extractOperandRangeITree?_sound ctx hsglob hfr ho
          cases v₀ with
          | borrowShr ℓ tv =>
            cases tv <;> cases τ₀ <;> try (simp only at h; cases h; done)
            rename_i ρ tv' rk
            cases tv' <;> cases rk <;> try (simp only at h; cases h; done)
            dsimp only at h; obtain ⟨hc, h1⟩ := dp_ite_some h
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
            rcases hc with ⟨⟨⟨rfl, rfl⟩, hnoBor⟩, hshrArr⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
            refine ⟨hm₁, hle₁, hfr₁, _, ?_, .unsizeArrayShr hev₁ hnoBor hshrArr⟩
            simp [extractRvalUnaryRangeITree?, hext, hexo, hnoBor, hshrArr]
          | borrowMut ℓ tv =>
            cases tv <;> cases τ₀ <;> try (simp only at h; cases h; done)
            rename_i ρ tv' rk
            cases tv' <;> cases rk <;> try (simp only at h; cases h; done)
            dsimp only at h; obtain ⟨hc, h1⟩ := dp_ite_some h
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
            rcases hc with ⟨⟨rfl, hnoBor⟩, hloanArr⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
            refine ⟨hm₁, hle₁, hfr₁, _, ?_, .unsizeArrayMut hev₁ hnoBor hloanArr⟩
            simp [extractRvalUnaryRangeITree?, hext, hexo, hnoBor, hloanArr]
          | borrowRes ℓ tv =>
            cases tv <;> cases τ₀ <;> try (simp only at h; cases h; done)
            rename_i ρ tv' rk
            cases tv' <;> cases rk <;> try (simp only at h; cases h; done)
            dsimp only at h; obtain ⟨hc, h1⟩ := dp_ite_some h
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
            rcases hc with ⟨⟨⟨rfl, rfl⟩, hnoBor⟩, hshrArr⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
            refine ⟨hm₁, hle₁, hfr₁, _, ?_, .unsizeArrayRes hev₁ hnoBor hshrArr⟩
            simp [extractRvalUnaryRangeITree?, hext, hexo, hnoBor, hshrArr]
          | _ => simp only at h; cases h
      | Scalar s_out =>
        dsimp only at h
        cases ho : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω op with
        | none => rw [ho] at h; cases h
        | some p =>
          rcases p with ⟨v₀, τ₀, Ω₁, s_op⟩; cases τ₀ with
          | scalar s_in =>
            simp only [ho, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
            obtain ⟨hle₁, hfr₁, ito, hexo, hm₁, hev₁⟩ := extractOperandRangeITree?_sound ctx hsglob hfr ho
            refine ⟨hm₁, Nat.le_trans hle₁ (Nat.le_succ _), fun σ hle => hfr₁ σ (Nat.le_trans (Nat.le_succ _) hle),
              _, ?_, .unaryScalar hev₁ (.inr (.inr rfl)) rfl (hfr₁ s_op (Nat.le_refl _)) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
            simp [extractRvalUnaryRangeITree?, hext, hexo]; rfl
          | _ => rw [ho] at h; cases h
      | _ => cases h
  | Not =>
    dsimp only [dagPrep_evalRvalRange?] at h
    cases ho : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω op with
    | none => rw [ho] at h; cases h
    | some p =>
      rcases p with ⟨v₀, τ₀, Ω₁, s_op⟩; cases τ₀ with
      | scalar s_in =>
        simp only [ho, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨hle₁, hfr₁, ito, hexo, hm₁, hev₁⟩ := extractOperandRangeITree?_sound ctx hsglob hfr ho
        refine ⟨hm₁, Nat.le_trans hle₁ (Nat.le_succ _), fun σ hle => hfr₁ σ (Nat.le_trans (Nat.le_succ _) hle),
          _, ?_, .unaryScalar hev₁ (.inl rfl) rfl (hfr₁ s_op (Nat.le_refl _)) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
        simp [extractRvalUnaryRangeITree?, hexo]; rfl
      | _ => rw [ho] at h; cases h
  | Neg m =>
    dsimp only [dagPrep_evalRvalRange?] at h
    cases ho : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω op with
    | none => rw [ho] at h; cases h
    | some p =>
      rcases p with ⟨v₀, τ₀, Ω₁, s_op⟩; cases τ₀ with
      | scalar s_in =>
        simp only [ho, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨hle₁, hfr₁, ito, hexo, hm₁, hev₁⟩ := extractOperandRangeITree?_sound ctx hsglob hfr ho
        refine ⟨hm₁, Nat.le_trans hle₁ (Nat.le_succ _), fun σ hle => hfr₁ σ (Nat.le_trans (Nat.le_succ _) hle),
          _, ?_, .unaryScalar hev₁ (.inr (.inl ⟨m, rfl⟩)) rfl (hfr₁ s_op (Nat.le_refl _)) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
        simp [extractRvalUnaryRangeITree?, hexo]; rfl
      | _ => rw [ho] at h; cases h
  | _ =>
    dsimp only [dagPrep_evalRvalRange?] at h
    cases ho : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω op with
    | none => rw [ho] at h; cases h
    | some p => rcases p with ⟨_, τ₀, _, _⟩; cases τ₀ <;> simp [ho] at h

private theorem extractRvalBinaryRangeITree?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {binop : BinOp} {lhs rhs : Operand} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hfr : ∀ σ, s₀ ≤ σ → Ω.SymFresh σ)
    (h : dagPrep_evalRvalRange? krate opaqueAdts ctx.aliasFuel s₀ Ω (.BinaryOp binop lhs rhs) destTy? = some (v, τ, Ω', s₁)) :
    StaticLoansMono Ω Ω' ∧ s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
    ∃ it,
      extractRvalBinaryRangeITree? krate opaqueAdts ctx s₀ Ω binop lhs rhs destTy? = some (v, ⟨τ, Ω', s₁, it⟩) ∧
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.BinaryOp binop lhs rhs) v τ Ω' it := by
  dsimp only [dagPrep_evalRvalRange?] at h
  by_cases hoff : (binop == .Offset) = true
  · simp [hoff] at h
  · have hoffF : (binop == .Offset) = false := Bool.eq_false_iff.mpr hoff
    simp only [hoffF, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hchk : (binop == .AddChecked || binop == .SubChecked || binop == .MulChecked) = true
    · simp only [hchk, ↓reduceIte] at h
      cases hl : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω lhs with
      | none => rw [hl] at h; cases h
      | some p1 =>
        rcases p1 with ⟨vl, τl, Ω₁, s_l⟩; cases τl with
        | scalar sl =>
          cases sl with
          | Integer ity =>
            rw [hl] at h; dsimp only at h
            cases hr : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s_l Ω₁ rhs with
            | none => rw [hr] at h; cases h
            | some p2 =>
              rcases p2 with ⟨vr, τr, Ω₂, s_r⟩; cases τr with
              | scalar sr =>
                cases sr with
                | Integer ity' =>
                  rw [hr] at h; dsimp only at h
                  obtain ⟨heq, h1⟩ := dp_ite_some h
                  obtain rfl : ity = ity' := decide_eq_true_eq.mp heq
                  simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
                  obtain ⟨hle₁, hfr₁, itl, hexl, hm₁, hev₁⟩ := extractOperandRangeITree?_sound ctx hsglob hfr hl
                  obtain ⟨hle₂, hfr₂, itr, hexr, hm₂, hev₂⟩ :=
                    extractOperandRangeITree?_sound ctx (StaticGlobalSigValid.mono hsglob hm₁) hfr₁ hr
                  have hchk' : binop = .AddChecked ∨ binop = .SubChecked ∨ binop = .MulChecked := by
                    cases binop <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | exact False.elim (Bool.false_ne_true hchk)
                  have heqProd : ctx.carrier (.tuple [.scalar (.Integer ity), .scalar .Bool]) =
                      (ctx.carrier (.scalar (.Integer ity)) × ctx.carrier (.scalar .Bool)) := by
                    rw [ctx.carrier_tuple]; rfl
                  refine ⟨hm₁.trans hm₂,
                    Nat.le_trans hle₁ (Nat.le_trans hle₂ (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))),
                    fun σ hle => hfr₂ σ (Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)) hle),
                    _, ?_, .binaryChecked hchk' hev₁ hev₂ (hfr₂ s_r (Nat.le_refl _)) (hfr₂ (s_r + 1) (Nat.le_succ _))
                      ⟨Nat.le_refl _, Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)⟩
                      ⟨Nat.le_succ _, Nat.lt_succ_self _⟩ (Nat.ne_of_lt (Nat.lt_succ_self _)) heqProd⟩
                  simp [extractRvalBinaryRangeITree?, hoffF, hchk, hexl, hexr]; rfl
                | _ => rw [hr] at h; cases h
              | _ => rw [hr] at h; cases h
          | _ => rw [hl] at h; cases h
        | _ => rw [hl] at h; cases h
    · have hchkF : (binop == .AddChecked || binop == .SubChecked || binop == .MulChecked) = false :=
        Bool.eq_false_iff.mpr hchk
      simp only [hchkF, Bool.false_eq_true, ↓reduceIte] at h
      cases hl : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω lhs with
      | none => rw [hl] at h; cases h
      | some p1 =>
        rcases p1 with ⟨vl, τl, Ω₁, s_l⟩; cases τl with
        | scalar s_l_ty =>
          rw [hl] at h; dsimp only at h
          cases hr : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s_l Ω₁ rhs with
          | none => rw [hr] at h; cases h
          | some p2 =>
            rcases p2 with ⟨vr, τr, Ω₂, s_r_id⟩; cases τr with
            | scalar s_r =>
              simp only [hr, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
              obtain ⟨hle₁, hfr₁, itl, hexl, hm₁, hev₁⟩ := extractOperandRangeITree?_sound ctx hsglob hfr hl
              obtain ⟨hle₂, hfr₂, itr, hexr, hm₂, hev₂⟩ :=
                extractOperandRangeITree?_sound ctx (StaticGlobalSigValid.mono hsglob hm₁) hfr₁ hr
              have hnotChk : binop ≠ .AddChecked ∧ binop ≠ .SubChecked ∧ binop ≠ .MulChecked ∧ binop ≠ .Offset :=
                ⟨(fun he => by subst he; cases hchkF), (fun he => by subst he; cases hchkF),
                 (fun he => by subst he; cases hchkF), (fun he => by subst he; cases hoffF)⟩
              refine ⟨hm₁.trans hm₂, Nat.le_trans hle₁ (Nat.le_trans hle₂ (Nat.le_succ _)),
                fun σ hle => hfr₂ σ (Nat.le_trans (Nat.le_succ _) hle),
                _, ?_, .binaryScalar hev₁ hev₂ hnotChk (hfr₂ s_r_id (Nat.le_refl _)) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
              dsimp only [extractRvalBinaryRangeITree?]
              simp only [hoffF, hchkF, Bool.false_eq_true, ↓reduceIte, hexl, hexr]; rfl
            | _ => rw [hr] at h; cases h
        | _ => rw [hl] at h; cases h

private theorem extractRvalAggRangeITree?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {kind : AggregateKind} {ops : List Operand} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hfr : ∀ σ, s₀ ≤ σ → Ω.SymFresh σ)
    (h : dagPrep_evalRvalRange? krate opaqueAdts ctx.aliasFuel s₀ Ω (.Aggregate kind ops) destTy? = some (v, τ, Ω', s₁)) :
    StaticLoansMono Ω Ω' ∧ s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
    ∃ it,
      extractRvalAggRangeITree? krate opaqueAdts ctx s₀ Ω kind ops destTy? = some (v, ⟨τ, Ω', s₁, it⟩) ∧
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Aggregate kind ops) v τ Ω' it := by
  cases kind with
  | Adt tref vid? fn? =>
    cases fn? with
    | some _ => simp [dagPrep_evalRvalRange?] at h
    | none =>
      cases vid? with
      | none =>
        dsimp only [dagPrep_evalRvalRange?] at h
        cases hb : tref.builtin with
        | some bi =>
          cases bi with
          | Tuple ar =>
            rw [hb] at h; dsimp only at h
            cases destTy? with
            | none => cases h
            | some dt =>
              cases dt with
              | tuple τs =>
                simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
                rcases h with ⟨⟨vs, Ω'', s₁'⟩, hops, rfl, rfl, rfl, rfl⟩
                obtain ⟨hm, hle, hfr', it, hex, hev⟩ :=
                  extractOperandsRangeITree?_sound ctx ops τs s₀ s₁' Ω Ω'' vs hsglob hfr hops
                refine ⟨hm, hle, hfr', _, ?_, .aggregateTuple ⟨ar, hb⟩ hev (ctx.carrier_tuple τs)⟩
                simp [extractRvalAggRangeITree?, hb, hex]
              | _ => cases h
          | _ => rw [hb] at h; cases h
        | none =>
          rw [hb] at h; dsimp only at h
          obtain ⟨hnoOpF, h⟩ := dp_ite_none_some h
          cases hadt : (SymTy.ofLLBCTy? krate ctx.aliasFuel (.Adt tref) 0).map
              (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
          | none => rw [hadt] at h; cases h
          | some tyA =>
            cases tyA with
            | adt tid rs ts cs trs =>
              rw [hadt] at h; dsimp only at h
              obtain ⟨htid, h⟩ := dp_ite_none_some h
              simp only [bne_eq_false_iff_eq] at htid; subst htid
              cases hf : structAdtFields? krate opaqueAdts tref.id rs ts cs trs ctx.aliasFuel with
              | none => rw [hf] at h; cases h
              | some p =>
                rcases p with ⟨var?, fieldTys⟩
                cases var? with
                | some _ => rw [hf] at h; cases h
                | none =>
                  simp only [hf, Option.map_eq_some_iff, Prod.mk.injEq] at h
                  rcases h with ⟨⟨vs, Ω'', s₁'⟩, hops, rfl, rfl, rfl, rfl⟩
                  obtain ⟨hm, hle, hfr', it, hex, hev⟩ :=
                    extractOperandsRangeITree?_sound ctx ops fieldTys s₀ s₁' Ω Ω'' vs hsglob hfr hops
                  refine ⟨hm, hle, hfr', _, ?_, .aggregateStruct hb hnoOpF hadt hf hev⟩
                  dsimp only [extractRvalAggRangeITree?]
                  rw [hb]; simp only [hnoOpF, Bool.false_eq_true, ↓reduceIte]
                  rw [hadt]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                  rw [hf]; simp only [hex, Option.map_some]
                  congr 5; funext env
                  refine congrArg (Bind.bind (it env)) (funext fun ⟨_, tup⟩ => ?_)
                  cases ctx.adtCodec.packStruct? tref.id rs ts cs trs fieldTys tup <;> rfl
            | _ => rw [hadt] at h; cases h
      | some vid =>
        dsimp only [dagPrep_evalRvalRange?] at h
        obtain ⟨hc, h⟩ := dp_ite_none_some h
        have hcF : tref.builtin = none ∧ opaqueAdts.contains tref.id = false := by
          cases hbi : tref.builtin <;> cases ho : opaqueAdts.contains tref.id <;> simp_all
        cases hadt : (SymTy.ofLLBCTy? krate ctx.aliasFuel (.Adt tref) 0).map
            (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
        | none => rw [hadt] at h; cases h
        | some tyA =>
          cases tyA with
          | adt tid rs ts cs trs =>
            rw [hadt] at h; dsimp only at h
            obtain ⟨htid, h⟩ := dp_ite_none_some h
            simp only [bne_eq_false_iff_eq] at htid; subst htid
            cases hf : enumAdtVariantFields? krate opaqueAdts tref.id rs ts cs trs vid none ctx.aliasFuel with
            | none => rw [hf] at h; cases h
            | some p =>
              rcases p with ⟨vd, fieldTys⟩
              simp only [hf, Option.map_eq_some_iff, Prod.mk.injEq] at h
              rcases h with ⟨⟨vs, Ω'', s₁'⟩, hops, rfl, rfl, rfl, rfl⟩
              obtain ⟨hm, hle, hfr', it, hex, hev⟩ :=
                extractOperandsRangeITree?_sound ctx ops fieldTys s₀ s₁' Ω Ω'' vs hsglob hfr hops
              refine ⟨hm, hle, hfr', _, ?_, .aggregateEnum hcF.1 hcF.2 hadt hf hev⟩
              dsimp only [extractRvalAggRangeITree?]
              simp only [hcF.1, hcF.2, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
              rw [hadt]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              rw [hf]; simp only [hex, Option.map_some]
              congr 5; funext env
              refine congrArg (Bind.bind (it env)) (funext fun ⟨_, tup⟩ => ?_)
              cases ctx.adtCodec.packVariant? tref.id rs ts cs trs vid fieldTys tup <;> rfl
          | _ => rw [hadt] at h; cases h
  | Array llbcElem lenConst =>
    simp only [dagPrep_evalRvalRange?] at h
    cases helem : (SymTy.ofLLBCTy? krate ctx.aliasFuel llbcElem 0).map
        (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
    | none => rw [helem] at h; cases h
    | some elemTy =>
      simp only [helem, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨vs, Ω'', s₁'⟩, hops, rfl, rfl, rfl, rfl⟩
      obtain ⟨hm, hle, hfr', it, hex, hev⟩ :=
        extractOperandsRangeITree?_sound ctx ops (List.replicate ops.length elemTy) s₀ s₁' Ω Ω'' vs hsglob hfr hops
      exact ⟨hm, hle, hfr', _, by simp [extractRvalAggRangeITree?, helem, hex], .aggregateArray rfl hev⟩
  | RawPtr _ _ => simp [dagPrep_evalRvalRange?] at h

private theorem extractRvalDiscLenRepRangeITree?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {rv : Rvalue} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hfr : ∀ σ, s₀ ≤ σ → Ω.SymFresh σ)
    (hrv : (∃ pl, rv = .Discriminant pl) ∨ (∃ pl t s, rv = .Len pl t s) ∨ (∃ op t c, rv = .Repeat op t c))
    (h : dagPrep_evalRvalRange? krate opaqueAdts ctx.aliasFuel s₀ Ω rv destTy? = some (v, τ, Ω', s₁)) :
    StaticLoansMono Ω Ω' ∧ s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
    ∃ it,
      extractRvalDiscLenRepRangeITree? krate opaqueAdts ctx s₀ Ω rv destTy? = some (v, ⟨τ, Ω', s₁, it⟩) ∧
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω rv v τ Ω' it := by
  rcases hrv with ⟨pl, rfl⟩ | ⟨pl, llbcTy, sz?, rfl⟩ | ⟨op, llbcElem, cnt, rfl⟩
  · dsimp only [dagPrep_evalRvalRange?] at h
    cases hp : dagPrep_evalPlaceExprRange? krate opaqueAdts ctx.aliasFuel s₀ Ω pl with
    | none => rw [hp] at h; cases h
    | some p =>
      rcases p with ⟨sp, Ω₁, s_pl⟩; rw [hp] at h; dsimp only at h
      obtain ⟨hbnd', h⟩ := dp_ite_none_some h
      have hbnd : dagPrep_checkPlaceBounds Ω₁ sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω₁ sp <;> simp_all
      cases hres : resolvePlaceRead? Ω₁ sp 16 with
      | none => rw [hres] at h; cases h
      | some t =>
        rw [hres] at h; dsimp only at h
        obtain ⟨ht', h⟩ := dp_ite_none_some h
        have ht : t.isHoleTarget = true := by cases htc : t.isHoleTarget <;> simp_all
        cases hread : t.read? Ω₁ with
        | none => rw [hread] at h; cases h
        | some v_raw =>
          rw [hread] at h; dsimp only at h
          obtain ⟨hle₁, hfr₁, itp, hexp, hm₁, hev₁⟩ := extractPlaceExprRangeITree?_sound ctx hsglob hfr hp
          cases hs : v_raw.stripLoans with
          | variant tyId vid disc fs =>
            rw [hs] at h; dsimp only at h
            cases hpt : placeSymTy? krate ctx.aliasFuel pl with
            | none => rw [hpt] at h; cases h
            | some adtTy =>
              rw [hpt] at h; dsimp only at h
              obtain ⟨htym, h0⟩ := dp_ite_some h
              obtain ⟨hokInt, h1⟩ := dp_ite_some h0
              simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
              have hint : ∀ it', (match it' with | .Unsigned u => (UScalar.ofInt? 64 u disc).isSome | .Signed i => (IScalar.ofInt? 64 i disc).isSome) = true →
                  ∃ a_d, intToIntegerCarrier? ctx it' disc = some a_d := fun it' hok => by
                cases it' with
                | Unsigned u =>
                  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hok
                  exact ⟨cast (ctx.carrier_uint u).symm x, by simp [intToIntegerCarrier?, hx]⟩
                | Signed i =>
                  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hok
                  exact ⟨cast (ctx.carrier_int i).symm x, by simp [intToIntegerCarrier?, hx]⟩
              obtain ⟨a_d, ha_d⟩ := hint _ hokInt
              refine ⟨hm₁, hle₁, hfr₁, _, ?_, .discriminantConcrete hev₁ (dagPrep_checkPlaceBounds_sound hbnd)
                (resolvePlaceRead?_sound hres) (.hole ht hread hs (semValMatchesErasedTy_of_valMatches htym)) ha_d⟩
              dsimp only [extractRvalDiscLenRepRangeITree?]
              rw [hexp]; simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hres]; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hread]; dsimp only; rw [hs]; dsimp only; rw [hpt]
              simp only [htym, ↓reduceIte]; erw [ha_d]; rfl
          | sym σ tyA =>
            cases tyA with
            | adt id rs ts cs trs =>
              rw [hs] at h; dsimp only at h
              obtain ⟨htym, h⟩ := dp_ite_some h
              simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
              refine ⟨hm₁, Nat.le_trans hle₁ (Nat.le_succ _), fun σ' hle => hfr₁ σ' (Nat.le_trans (Nat.le_succ _) hle),
                _, ?_, .discriminantSym hev₁ (dagPrep_checkPlaceBounds_sound hbnd)
                  (resolvePlaceRead?_sound hres) (.hole ht hread hs (semValMatchesErasedTy_of_valMatches htym))
                  (.inl rfl) (hfr₁ s_pl (Nat.le_refl _)) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
              dsimp only [extractRvalDiscLenRepRangeITree?]
              rw [hexp]; simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hres]; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hread]; dsimp only; rw [hs]; simp only [htym, ↓reduceIte]; rfl
            | _ => rw [hs] at h; cases h
          | symB σ tyA =>
            cases tyA with
            | adt id rs ts cs trs =>
              rw [hs] at h; dsimp only at h
              obtain ⟨htym, h⟩ := dp_ite_some h
              simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
              have htym' : valMatchesErasedTy krate opaqueAdts (.sym σ (.adt id rs ts cs trs)) (.adt id rs ts cs trs) = true := by
                simpa [valMatchesErasedTy] using htym
              refine ⟨hm₁, Nat.le_trans hle₁ (Nat.le_succ _), fun σ' hle => hfr₁ σ' (Nat.le_trans (Nat.le_succ _) hle),
                _, ?_, .discriminantSym hev₁ (dagPrep_checkPlaceBounds_sound hbnd)
                  (resolvePlaceRead?_sound hres) (.hole ht hread hs (semValMatchesErasedTy_of_valMatches htym))
                  (.inr rfl) (hfr₁ s_pl (Nat.le_refl _)) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
              dsimp only [extractRvalDiscLenRepRangeITree?]
              rw [hexp]; simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hres]; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hread]; dsimp only; rw [hs]; simp only [htym', ↓reduceIte]; rfl
            | _ => rw [hs] at h; cases h
          | _ => rw [hs] at h; cases h
  · dsimp only [dagPrep_evalRvalRange?] at h
    cases hp : dagPrep_evalPlaceExprRange? krate opaqueAdts ctx.aliasFuel s₀ Ω pl with
    | none => rw [hp] at h; cases h
    | some p =>
      rcases p with ⟨sp, Ω₁, s_pl⟩; rw [hp] at h; dsimp only at h
      obtain ⟨hbnd', h⟩ := dp_ite_none_some h
      have hbnd : dagPrep_checkPlaceBounds Ω₁ sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω₁ sp <;> simp_all
      cases hres : resolvePlaceRead? Ω₁ sp 16 with
      | none => rw [hres] at h; cases h
      | some t =>
        rw [hres] at h; dsimp only at h
        obtain ⟨ht', h⟩ := dp_ite_none_some h
        have ht : t.isHoleTarget = true := by cases htc : t.isHoleTarget <;> simp_all
        cases hread : t.read? Ω₁ with
        | none => rw [hread] at h; cases h
        | some v_raw =>
          cases hpt : placeSymTy? krate ctx.aliasFuel pl with
          | none => rw [hread, hpt] at h; cases h
          | some ty_pl =>
            rw [hread, hpt] at h
            obtain ⟨hle₁, hfr₁, itp, hexp, hm₁, hev₁⟩ := extractPlaceExprRangeITree?_sound ctx hsglob hfr hp
            have hs₁ := StaticGlobalSigValid.mono hsglob hm₁
            cases ty_pl with
            | array elemTy len =>
              obtain ⟨hcond, h⟩ := dp_ite_some h
              simp only [Bool.and_eq_true] at hcond
              simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
              have hsz : ∃ c, sz? = some c ∧ constNatVal? c = some len := by
                cases hszc : sz? with
                | none => rw [hszc] at hcond; cases hcond.1
                | some c => rw [hszc] at hcond; exact ⟨c, rfl, beq_iff_eq.mp hcond.1⟩
              refine ⟨hm₁, hle₁, hfr₁, _, ?_, .lenArray hev₁ (dagPrep_checkPlaceBounds_sound hbnd)
                (resolvePlaceRead?_sound hres) (.hole ht hread rfl (semValMatchesErasedTy_of_valMatches hcond.2)) hsz⟩
              dsimp only [extractRvalDiscLenRepRangeITree?]
              rw [hexp]; simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hres]; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hread, hpt]; simp only [hcond.2, Bool.and_true]
              rcases hsz with ⟨c, rfl, hceq⟩; simp [hceq]
            | slice elemTy =>
              obtain ⟨hcond, h⟩ := dp_ite_some h
              simp only [Bool.and_eq_true] at hcond
              simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
              have hsz : sz? = none := Option.isNone_iff_eq_none.mp hcond.1.1
              have hval := evalSymValFn?_spec hs₁ hcond.2
              refine ⟨hm₁, Nat.le_trans hle₁ (Nat.le_succ _), fun σ hle => hfr₁ σ (Nat.le_trans (Nat.le_succ _) hle),
                _, ?_, .lenSlice
                  (fun env => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v_raw.stripLoans (.slice elemTy))
                  hev₁ (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlaceRead?_sound hres)
                  (.hole ht hread rfl (semValMatchesErasedTy_of_valMatches hcond.1.2)) (hfr₁ s_pl (Nat.le_refl _))
                  ⟨Nat.le_refl _, Nat.lt_succ_self _⟩ (fun env a => hval env.vals a) hsz⟩
              dsimp only [extractRvalDiscLenRepRangeITree?]
              rw [hexp]; simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hres]; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hread, hpt]; simp only [hcond.1.1, hcond.1.2, hcond.2, Bool.and_self, ↓reduceIte]; rfl
            | _ => cases h
  · dsimp only [dagPrep_evalRvalRange?] at h
    cases hcnt : constNatVal? cnt with
    | none => rw [hcnt] at h; cases h
    | some n =>
      rw [hcnt] at h; dsimp only at h
      cases ho : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω op with
      | none => rw [ho] at h; cases h
      | some p =>
        rcases p with ⟨v₀, elemTy, Ω₁, s_op⟩; rw [ho] at h; dsimp only at h
        obtain ⟨hle₁, hfr₁, ito, hexo, hm₁, hev₁⟩ := extractOperandRangeITree?_sound ctx hsglob hfr ho
        by_cases hn1 : n == 1
        · simp only [hn1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨hm₁, hle₁, hfr₁, _, ?_, .repeatArray hev₁ hcnt (.inl ⟨beq_iff_eq.mp hn1, rfl, rfl, Nat.le_refl _⟩)⟩
          dsimp only [extractRvalDiscLenRepRangeITree?]
          rw [hcnt, hexo]; simp only [hn1, ↓reduceIte]
        · have hn1F : (n == 1) = false := Bool.eq_false_iff.mpr hn1
          simp only [hn1F, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hcond, h⟩ := dp_ite_some h
          simp only [Bool.and_eq_true] at hcond
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          rcases h with ⟨⟨vs, ns, n'⟩, href, rfl, rfl, rfl, rfl⟩
          obtain ⟨hle_rf, _, hrf⟩ := tebRefreshCopyValList_spec ctx (List.replicate n v₀) vs s_op n' ns hfr₁ href
          refine ⟨hm₁, Nat.le_trans hle₁ hle_rf, fun σ hle => hfr₁ σ (Nat.le_trans hle_rf hle),
            _, ?_, .repeatArray hev₁ hcnt (.inr ⟨dagPrep_isAlwaysCopyable_sound ctx 16 elemTy hcond.1, hcond.2, ns, hrf⟩)⟩
          dsimp only [extractRvalDiscLenRepRangeITree?]
          rw [hcnt, hexo]; simp only [hn1F, Bool.false_eq_true, ↓reduceIte, hcond.1, hcond.2, Bool.and_self, href, Option.map_some]

theorem extractRvalRangeITree?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {rv : Rvalue} {destTy? : Option SymTy} {v : SymVal} {τ : SymTy}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hfr : ∀ σ, s₀ ≤ σ → Ω.SymFresh σ)
    (h : dagPrep_evalRvalRange? krate opaqueAdts ctx.aliasFuel s₀ Ω rv destTy? = some (v, τ, Ω', s₁)) :
    StaticLoansMono Ω Ω' ∧ s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
    ∃ it,
      extractRvalRangeITree? krate opaqueAdts ctx s₀ Ω rv destTy? = some (v, ⟨τ, Ω', s₁, it⟩) ∧
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω rv v τ Ω' it := by
  cases rv with
  | Use op wr =>
    obtain ⟨hle, hfr', it, hex, hm, hev⟩ := extractOperandRangeITree?_sound ctx hsglob hfr h
    exact ⟨hm, hle, hfr', it, hex, .use hev⟩
  | Ref pl bk => exact extractRvalRefRangeITree?_sound ctx hsglob hfr h
  | UnaryOp unop op => exact extractRvalUnaryRangeITree?_sound ctx hsglob hfr h
  | BinaryOp binop lhs rhs => exact extractRvalBinaryRangeITree?_sound ctx hsglob hfr h
  | Aggregate kind ops => exact extractRvalAggRangeITree?_sound ctx hsglob hfr h
  | Discriminant pl => exact extractRvalDiscLenRepRangeITree?_sound ctx hsglob hfr (.inl ⟨pl, rfl⟩) h
  | Len pl t s => exact extractRvalDiscLenRepRangeITree?_sound ctx hsglob hfr (.inr (.inl ⟨pl, t, s, rfl⟩)) h
  | Repeat op t c => exact extractRvalDiscLenRepRangeITree?_sound ctx hsglob hfr (.inr (.inr ⟨op, t, c, rfl⟩)) h
  | RawPtr _ _ | NullaryOp _ _ | ShallowInitBox _ _ | Unsupported =>
    simp [dagPrep_evalRvalRange?] at h

theorem extractRvalITree?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {rv : Rvalue} {destTy? : Option SymTy} {v : SymVal} {τ : SymTy}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : dagPrep_evalRval? krate opaqueAdts ctx.aliasFuel Ω rv destTy? = some (v, τ, Ω')) :
    ∃ it,
      extractRvalITree? krate opaqueAdts ctx Ω rv destTy? = some (v, ⟨τ, Ω', it⟩) ∧
      StaticLoansMono Ω Ω' ∧ EvalRval krate opaqueAdts ctx sglob Ω rv v τ Ω' it := by
  simp only [dagPrep_evalRval?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨v', τ', Ω'', s₁⟩, h', rfl, rfl, rfl⟩
  have hfr : ∀ σ, Ω.freshSym ≤ σ → Ω.SymFresh σ := fun σ hle hcon =>
    not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le hle) ((mem_allSyms_iff_containsSym Ω σ).mpr hcon)
  obtain ⟨hm, _, _, it, hex, hit⟩ := extractRvalRangeITree?_sound ctx hsglob hfr h'
  exact ⟨it, by simp [extractRvalITree?, hex], hm, Ω.freshSym, s₁, Nat.le_refl _, hit⟩

end OperandsAndRvalITree

private theorem tebLookup_zipIdx_mem {xs : List RegionVar} {b : Nat} {ρ : RegionVar}
    (hmem : ρ ∈ xs) :
    ∃ id', lookupDagAbsId? (xs.zipIdx.map fun (r, i) => (r, b + i)) ρ = some id' ∧ b ≤ id' := by
  have haux : ∀ (ys : List RegionVar) (k : Nat), ρ ∈ ys →
      ∃ id', lookupDagAbsId? ((ys.zipIdx k).map fun (r, i) => (r, b + i)) ρ = some id' ∧ b + k ≤ id' := by
    intro ys k hm; induction ys generalizing k with
    | nil => cases hm
    | cons y ys ih =>
      simp only [List.zipIdx_cons, List.map_cons, lookupDagAbsId?, List.findSome?_cons]
      by_cases heq : (y == ρ) = true
      · simp only [heq, ↓reduceIte]; exact ⟨b + k, rfl, Nat.le_refl _⟩
      · have hne : (y == ρ) = false := Bool.eq_false_iff.mpr heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hm with rfl | htl
        · simp at hne
        · obtain ⟨id', hlk, hle⟩ := ih (k + 1) htl
          exact ⟨id', hlk, Nat.le_trans (Nat.le_add_right _ 1) hle⟩
  simpa using haux xs 0 hmem

private theorem tebMap_fst_zipIdx {α : Type _} (xs : List α) (f : Nat → Nat) :
    (xs.zipIdx.map fun (x, i) => (x, f i)).map Prod.fst = xs := by
  simp only [List.map_map, Function.comp_def]
  have hshift : ∀ (ys : List α) (k : Nat), (ys.zipIdx k).map (fun p => p.1) = ys := fun ys k => by
    induction ys generalizing k with | nil => rfl | cons _ _ ih => simp [List.zipIdx_cons, ih]
  exact hshift xs 0

private theorem tebNodup_zipIdx_add {α : Type _} (xs ys : List α) (base : Nat) :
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

def extractCallSiteMatch? (krate : Crate) (opaqueAdts : List TypeDeclId) (fd : FunDecl)
    (Ω_in : SymState) (info : InferredSigSlots) (argVals : List SymVal) :
    Option (SymVal × SymState × List (RegionVar × AbsId) × List (RegionVar × AbsId) ×
      (RegionVar → List AbsProjEntry) × (RegionVar → List AbsProjEntry) ×
      (RegionVar → List AbsProjEntry) × (RegionVar → List AbsProjEntry) ×
      List (LLBC.Loan × SymTy)) :=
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
        some (retVal, { Ω_in with staticLoans := newStat, abs := Ω_in.abs ++ newAbs },
          mainPairs, pipePairs, A_in, P_in, A_out, P_out, S_ret)

theorem extractCallSiteMatch?_sound {krate : Crate} {opaqueAdts : List TypeDeclId} {fd : FunDecl}
    {Ω_in Ω_post : SymState} {info : InferredSigSlots} {argVals : List SymVal} {retVal : SymVal}
    (h : dagPrep_checkCallSite? krate opaqueAdts fd Ω_in info argVals = some (retVal, Ω_post)) :
    ∃ mainPairs pipePairs A_in P_in A_out P_out S_ret,
      extractCallSiteMatch? krate opaqueAdts fd Ω_in info argVals =
        some (retVal, Ω_post, mainPairs, pipePairs, A_in, P_in, A_out, P_out, S_ret) ∧
      StaticLoansMono Ω_in Ω_post ∧
      ∃ (m : CallSiteAbsMatch krate opaqueAdts fd Ω_in Ω_post info argVals retVal),
        m.mainPairs = mainPairs ∧ m.pipePairs = pipePairs ∧
        m.A_in = A_in ∧ m.P_in = P_in ∧ m.A_out = A_out ∧ m.P_out = P_out ∧ m.S_ret = S_ret := by
  have h0 := h
  dsimp only [dagPrep_checkCallSite?] at h
  obtain ⟨hdag', h⟩ := dp_ite_none_some h
  have hdag : info.isDag = true := by cases hi : info.isDag <;> simp_all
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
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      have hmono := (dagPrep_checkCallSite?_sound h0).1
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
      refine ⟨_, _, A_in, P_in, A_out, P_out, S_ret, ?_, hmono, ⟨{
        mainPairs := info.outlivesDagOrder.zipIdx.map fun (ρ, i) => (ρ, Ω_in.freshAbsId + i)
        pipePairs := info.sig.nestedInnerRegions.zipIdx.map fun (ρ, i) =>
          (ρ, Ω_in.freshAbsId + info.outlivesDagOrder.length + i)
        A_in := A_in, P_in := P_in, A_out := A_out, P_out := P_out, S_ret := S_ret
        pipeEntries := fun ρ => P_in ρ ++ P_out ρ
        mainEntries := fun ρ => dagAppendDedupLoanShr (A_in ρ) (A_out ρ)
        hmain_keys := tebMap_fst_zipIdx info.outlivesDagOrder _
        hpipe_keys := tebMap_fst_zipIdx info.sig.nestedInnerRegions _
        hall_nd := tebNodup_zipIdx_add info.outlivesDagOrder info.sig.nestedInnerRegions Ω_in.freshAbsId
        hargs_abs := hargs_abs, hret_proj := hret_proj
        hdisjLoan := hdisjLoan, hdisjSym := hdisjSym, hdisjInRet := hdisjInRet
        hstat_nd := hrange.staticNodup
        hmain_ent := fun _ => rfl, hpipe_ent := fun _ => rfl
        habs_fresh := fun A hA => by
          rcases buildDagAbsList_mem_cases hA with ⟨ρ, _, hρ, rfl⟩ | ⟨ρ, hρ, _, rfl⟩
          · obtain ⟨id', hlk, hge⟩ := tebLookup_zipIdx_mem hρ
            dsimp only; rw [hlk]; dsimp only [Option.getD]
            exact (Ω_in.AbsIdFresh_iff_not_mem_allAbsIds id').mpr
              (not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hge)))
          · obtain ⟨id', hlk, hge⟩ := tebLookup_zipIdx_mem hρ
            dsimp only; rw [hlk]; dsimp only [Option.getD]
            exact (Ω_in.AbsIdFresh_iff_not_mem_allAbsIds id').mpr
              (not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le hge))
        hret_fresh := fun σ hcs => (Ω_in.SymFresh_iff_not_mem_allSyms σ).mpr
          (not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le (hrange.symBound σ (Or.inl (by simp [hcs]))).1))
        hret_loans := fun ℓ hcl => (Ω_in.LoanFresh_iff_not_mem_allLoans ℓ).mpr
          (not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le (hrange.loanBound ℓ (Or.inl (by simp [hcl]))).1))
        hstat_fresh := hstat_fresh
        hpost_loc := rfl, hpost_anon := rfl, hpost_stat := rfl, hpost_abs := rfl
        houtlives := fun p hp => dagPrep_callerOutlivesOk_sound (List.all_eq_true.mp houtlB p hp)
      }, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      simp [extractCallSiteMatch?, hdag, hargs, hout, hdisjB, houtlB]


def tebPreReorgOf : SymStmtCert → List ReorgStep
  | .plain r _ _ | .retPrep r _ _ | .shallowBoxDrop r _
  | .switchConcrete r _ _ _ _ _ | .switchSym r _ _ _ _ _ _ _ _
  | .switchInt r _ _ _ _ _ _ _ _ | .switchEnumSym r _ _ _ _ _
  | .loop r _ _ _ _ _ => r

def tebPreRelOf : SymStmtCert → List StateRelStep
  | .plain _ r _ | .retPrep _ r _ | .shallowBoxDrop _ r
  | .switchConcrete _ r _ _ _ _ | .switchSym _ r _ _ _ _ _ _ _
  | .switchInt _ r _ _ _ _ _ _ _ | .switchEnumSym _ r _ _ _ _
  | .loop _ r _ _ _ _ => r

def tebStaticLoansMonoB (Ω₀ Ω₁ : SymState) : Bool :=
  Ω₀.staticLoans.toList.all fun (ℓ, ty) => Ω₁.getStaticLoan? ℓ == some ty

theorem tebStaticLoansMonoB_sound {Ω₀ Ω₁ : SymState}
    (h : tebStaticLoansMonoB Ω₀ Ω₁ = true) : StaticLoansMono Ω₀ Ω₁ := fun ℓ ty hl =>
  beq_iff_eq.mp (List.all_eq_true.mp h (ℓ, ty) ((Ω₀.getStaticLoan?_eq_some_iff_mem_toList ℓ ty).mp hl))

theorem tebPostRefines_clearNormal {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {post : SymPost} (hp : SymPostAlive post) :
    SymPostRefines krate opaqueAdts ctx sglob { post with normal? := none } post (fun _ env => pure env) := by
  intro o Ω₁ ho; cases o with
  | cont_normal => simp [SymPost.get] at ho
  | brk d => exact ⟨Ω₁, ho, .nil Ω₁ (hp (.brk d) _ ho)⟩
  | cont_loop d => exact ⟨Ω₁, ho, .nil Ω₁ (hp (.cont_loop d) _ ho)⟩
  | ret => exact ⟨Ω₁, ho, .nil Ω₁ (hp .ret _ ho)⟩

theorem tebPostRefines_normalStep {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {post : SymPost} {Ω_br Ω_join : SymState} {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hp : SymPostAlive post) (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω_br Ω_join xf) :
    SymPostRefines krate opaqueAdts ctx sglob (post.withNormal Ω_br) (post.withNormal Ω_join)
      (fun | .cont_normal => xf | _ => fun env => pure env) := by
  intro o Ω₁ ho; cases o with
  | cont_normal => simp only [SymPost.get_withNormal_normal, Option.some.injEq] at ho; subst ho; exact ⟨Ω_join, rfl, hrel⟩
  | brk d => exact ⟨Ω₁, ho, .nil Ω₁ (hp (.brk d) _ ho)⟩
  | cont_loop d => exact ⟨Ω₁, ho, .nil Ω₁ (hp (.cont_loop d) _ ho)⟩
  | ret => exact ⟨Ω₁, ho, .nil Ω₁ (hp .ret _ ho)⟩

theorem tebPostRefines_normalStepNoNorm {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {post : SymPost} {Ω_br Ω_join : SymState}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hp : SymPostAlive { post with normal? := none })
    (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω_br Ω_join xf) :
    SymPostRefines krate opaqueAdts ctx sglob (post.withNormal Ω_br) (post.withNormal Ω_join)
      (fun | .cont_normal => xf | _ => fun env => pure env) := by
  intro o Ω₁ ho; cases o with
  | cont_normal => simp only [SymPost.get_withNormal_normal, Option.some.injEq] at ho; subst ho; exact ⟨Ω_join, rfl, hrel⟩
  | brk d => exact ⟨Ω₁, ho, .nil Ω₁ (hp (.brk d) _ ho)⟩
  | cont_loop d => exact ⟨Ω₁, ho, .nil Ω₁ (hp (.cont_loop d) _ ho)⟩
  | ret => exact ⟨Ω₁, ho, .nil Ω₁ (hp .ret _ ho)⟩

theorem teb_sizeOf_mem_lt {α : Type _} [SizeOf α] {a : α} {xs : List α} (h : a ∈ xs) :
    sizeOf a < sizeOf xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · simp +arith
    · have := ih htl; simp +arith; omega

theorem teb_sizeOf_getElem?_lt {α : Type _} [SizeOf α] {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : sizeOf a < sizeOf xs :=
  teb_sizeOf_mem_lt (List.mem_of_getElem? h)

theorem teb_sizeOf_blk_lt_stmt {data : SwitchData} {branches : List Block} {i : Nat} {blk : Block}
    (h : branches[i]? = some blk) : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches := by
  have h1 := teb_sizeOf_getElem?_lt h
  have h2 : sizeOf blk.statements < sizeOf blk := by cases blk; simp +arith
  omega

theorem teb_sizeOf_loop_lt_stmt (body : Block) :
    sizeOf body.statements < 1 + sizeOf body := by
  have h1 : sizeOf body.statements < sizeOf body := by cases body; simp +arith
  omega

theorem tebStorageDead_staticLoans_eq {Ω Ω' : SymState} {loc : LocalId} {ty : SymTy}
    (h : Ω.storageDead loc ty = some Ω') : Ω'.staticLoans = Ω.staticLoans := by
  dsimp only [SymState.storageDead] at h
  cases hl : Ω.getLocal? loc with
  | none => rw [hl] at h; cases h
  | some s =>
    cases s with
    | dead _ => rw [hl] at h; cases h; rfl
    | live v =>
      rw [hl] at h; dsimp only at h
      by_cases hpb : v.isPlainOrBot = true
      · simp only [hpb, ↓reduceIte, SymState.killLocal] at h
        rw [hl] at h; simp only [hpb, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
      · simp only [hpb, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h
        rcases h with ⟨⟨_, Ω₁⟩, ha, hk⟩
        have h1 : Ω₁.staticLoans = Ω.staticLoans := by
          dsimp only [SymState.allocAnon, SymState.allocAnonAt] at ha
          rw [hl] at ha; dsimp only at ha
          split at ha <;> try contradiction
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
          rcases ha with ⟨_, rfl⟩; rfl
        have h2 : Ω'.staticLoans = Ω₁.staticLoans := by
          dsimp only [SymState.killLocal] at hk
          cases h2l : Ω₁.getLocal? loc <;> simp only [h2l] at hk <;> try contradiction
          rename_i s2; cases s2 <;> simp only at hk <;> try contradiction
          split at hk <;> try contradiction
          simp only [Option.some.injEq] at hk; subst hk; rfl
        exact h2.trans h1

theorem tebStateRelWithEnv_staticLoans_eq {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω₀ Ω₁ : SymState}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : StateRelWithEnv krate opaqueAdts ctx sglob Ω₀ Ω₁ xf) : Ω₁.staticLoans = Ω₀.staticLoans := by
  induction h with
  | nil _ _ => rfl
  | cons hs _ ih => exact ih.trans (dagPrep_stateRelStepRel_staticLoans_eq hs.to_stepRel)

noncomputable def extractPreITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState)
    (preReorg : List ReorgStep) (preRel : List StateRelStep) :
    Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) ×
      (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))) :=
  match extractReorgTraceITree? krate opaqueAdts ctx Ω preReorg with
  | none => none
  | some (Ω₁, xfR) =>
    (extractStateRelTraceITree? krate opaqueAdts ctx Ω₁ preRel).map fun (Ω₂, xfS) => (Ω₂, xfR, xfS)

def tebWrapPostWeaken {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (xf : SymOutcome → SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))
    (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) :
    SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)) :=
  fun env => do
    match ← it env with
    | .normal env' => do let env'' ← xf .cont_normal env'; pure (.normal env'')
    | .brk d env' => do let env'' ← xf (.brk d) env'; pure (.brk d env'')
    | .contLoop d env' => do let env'' ← xf (.cont_loop d) env'; pure (.contLoop d env'')
    | .ret env' => do let env'' ← xf .ret env'; pure (.ret env'')

noncomputable def extractStraightStepITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    (spec : SymOracleSpec) (argCount : Nat) (Ω : SymState) (s : Statement)
    (postRel : List StateRelStep) :
    Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))) :=
  match s with
  | .Assign dest rv =>
    let destTy? := placeSymTy? krate ctx.aliasFuel dest
    match extractRvalRangeITree? krate opaqueAdts ctx Ω.freshSym Ω rv destTy? with
    | none => none
    | some (v_new, ⟨τ_new, Ω₁, s₁, it_rv⟩) =>
      match extractPlaceExprRangeITree? krate opaqueAdts ctx s₁ Ω₁ dest with
      | none => none
      | some (sp, Ω₂, _, it_pl) =>
        if !dagPrep_checkPlaceBounds Ω₂ sp then none
        else match resolvePlace? Ω₂ sp 16 with
        | none => none
        | some h_dest =>
          if !noAliasedBoxDerefPtr Ω₂ sp || !noAliasedBoxDerefPtrInVal v_new sp || h_dest.insideLoanShr then none
          else match h_dest.read? Ω₂, destTy? with
          | some v_old, some τ_dest =>
            if v_old.hasNoLoansOrBorrows && τ_new.eqUpToRegions τ_dest then
              match h_dest.write? Ω₂ v_new with
              | none => none
              | some Ω_mid =>
                if tebStaticLoansMonoB Ω Ω_mid then
                  (extractStateRelTraceITree? krate opaqueAdts ctx Ω_mid postRel).map fun (Ω_fin, xf_rel) =>
                    (Ω_fin, fun env => do
                      let (env₁, _) ← it_rv env
                      let env₂ ← it_pl env₁
                      let env₃ ← xf_rel env₂
                      pure (SymExitVal.normal env₃))
                else none
            else none
          | _, _ => none
  | .SetDiscriminant dest vid =>
    match extractPlaceExprITree? krate opaqueAdts ctx Ω dest with
    | none => none
    | some (sp, Ω₁, it_pl) =>
      if !dagPrep_checkPlaceBounds Ω₁ sp then none
      else match resolvePlace? Ω₁ sp 16 with
      | none => none
      | some h_dest =>
        if !noAliasedBoxDerefPtr Ω₁ sp || h_dest.insideLoanShr then none
        else match h_dest.read? Ω₁, placeSymTy? krate ctx.aliasFuel dest with
        | some v_old, some (.adt tid _ _ _ _) =>
          if !v_old.hasNoLoansOrBorrows || opaqueAdts.contains tid then none
          else match (krate.typeDecls[tid]?).join with
          | some td =>
            match td.kind with
            | .Enum variants =>
              match variants[vid]? with
              | some vd =>
                if vd.fields.isEmpty then
                  match h_dest.write? Ω₁ (.variant tid vid vd.discriminant.value []) with
                  | none => none
                  | some Ω_mid =>
                    if tebStaticLoansMonoB Ω Ω_mid then
                      (extractStateRelTraceITree? krate opaqueAdts ctx Ω_mid postRel).map fun (Ω_fin, xf_rel) =>
                        (Ω_fin, fun env => do
                          let env₁ ← it_pl env
                          let env₂ ← xf_rel env₁
                          pure (SymExitVal.normal env₂))
                    else none
                else none
              | none => none
            | _ => none
          | none => none
        | _, _ => none
  | .StorageLive loc =>
    if loc > argCount then
      match Ω.getLocal? loc with
      | some (.dead ty) | some (.live (.bot ty)) =>
        (extractStateRelTraceITree? krate opaqueAdts ctx (Ω.storageLive loc ty) postRel).map fun (Ω_fin, xf_rel) =>
          (Ω_fin, fun env => do let env₁ ← xf_rel env; pure (SymExitVal.normal env₁))
      | _ => none
    else match Ω.getLocal? loc with
    | some (.live _) =>
      (extractStateRelTraceITree? krate opaqueAdts ctx Ω postRel).map fun (Ω_fin, xf_rel) =>
        (Ω_fin, tebWrapPostWeaken ctx (fun | .cont_normal => xf_rel | _ => fun env => pure env)
          (fun env => pure (SymExitVal.normal env)))
    | _ => none
  | .StorageDead loc =>
    if loc > argCount then
      if !noAliasedBoxDerefPtr Ω (.ofLocal loc) then none
      else match Ω.localSymTy? loc with
      | some ty =>
        match Ω.storageDead loc ty with
        | none => none
        | some Ω_mid =>
          if tebStaticLoansMonoB Ω Ω_mid then
            (extractStateRelTraceITree? krate opaqueAdts ctx Ω_mid postRel).map fun (Ω_fin, xf_rel) =>
              (Ω_fin, fun env => do let env₁ ← xf_rel env; pure (SymExitVal.normal env₁))
          else none
      | none => none
    else
      (extractStateRelTraceITree? krate opaqueAdts ctx Ω postRel).map fun (Ω_fin, xf_rel) =>
        (Ω_fin, tebWrapPostWeaken ctx (fun | .cont_normal => xf_rel | _ => fun env => pure env)
          (fun env => pure (SymExitVal.normal env)))
  | .PlaceMention pl =>
    match extractPlaceExprITree? krate opaqueAdts ctx Ω pl with
    | some (sp, Ω₁, it_pl) =>
      if dagPrep_checkPlaceBounds Ω₁ sp && tebStaticLoansMonoB Ω Ω₁ then
        (extractStateRelTraceITree? krate opaqueAdts ctx Ω₁ postRel).map fun (Ω_fin, xf_rel) =>
          (Ω_fin, tebWrapPostWeaken ctx (fun | .cont_normal => xf_rel | _ => fun env => pure env)
            (fun env => do let env₁ ← it_pl env; pure (SymExitVal.normal env₁)))
      else none
    | none => none
  | .Drop pl fnPtr kind _ =>
    match extractPlaceExprITree? krate opaqueAdts ctx Ω pl with
    | none => none
    | some (sp, Ω₁, it_pl) =>
      if !dagPrep_checkPlaceBounds Ω₁ sp then none
      else match resolvePlace? Ω₁ sp 16 with
      | none => none
      | some h_pl =>
        if !noAliasedBoxDerefPtr Ω₁ sp then none
        else match kind, h_pl.read? Ω₁ with
        | .Conditional, some (.bot _) =>
          if tebStaticLoansMonoB Ω Ω₁ then
            (extractStateRelTraceITree? krate opaqueAdts ctx Ω₁ postRel).map fun (Ω_fin, xf_rel) =>
              (Ω_fin, tebWrapPostWeaken ctx (fun | .cont_normal => xf_rel | _ => fun env => pure env)
                (fun env => do let env₁ ← it_pl env; pure (SymExitVal.normal env₁)))
          else none
        | _, some v =>
          if h_pl.insideLoanShr then none
          else match placeSymTy? krate ctx.aliasFuel pl with
          | some ty =>
            if v.hasNoLoansOrBorrows && !v.isBot &&
               (spec.isNoopDrop fnPtr ty || (v.srHasNoBot && valMatchesErasedTy krate opaqueAdts v ty && (boxDerefPtrPlacesInVal v).isEmpty)) &&
               dagPrep_canEvalFn krate opaqueAdts Ω₁ ctx.aliasFuel 32 v ty then
              match h_pl.write? Ω₁ (.bot ty) with
              | none => none
              | some Ω_mid =>
                if tebStaticLoansMonoB Ω Ω_mid then
                  (extractStateRelTraceITree? krate opaqueAdts ctx Ω_mid postRel).map fun (Ω_fin, xf_rel) =>
                    let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v ty
                    (Ω_fin, fun env => do
                      let env₁ ← it_pl env
                      if dropOracle.isNoopDrop fnPtr ty then do
                        let env₂ ← xf_rel env₁
                        pure (SymExitVal.normal env₂)
                      else
                        match valOf env₁ with
                        | none => Aeneas.ITree.ub "missing sym drop val"
                        | some a => do
                          dropOracle.dropItree fnPtr ty a
                          let env₂ ← xf_rel env₁
                          pure (SymExitVal.normal env₂))
                else none
            else none
          | none => none
        | _, none => none
  | .Assert data _ =>
    match extractOperandITree? krate opaqueAdts ctx Ω data.cond with
    | some (_, ⟨.scalar .Bool, Ω₁, it_c⟩) =>
      if tebStaticLoansMonoB Ω Ω₁ then
        (extractStateRelTraceITree? krate opaqueAdts ctx Ω₁ postRel).map fun (Ω_fin, xf_rel) =>
          (Ω_fin, tebWrapPostWeaken ctx (fun | .cont_normal => xf_rel | _ => fun env => pure env)
            (fun env => do
              let (env₁, a_b) ← it_c env
              let b : Bool := cast ctx.carrier_bool a_b
              if b == data.expected then pure (SymExitVal.normal env₁)
              else if data.onFailureIsUb then Aeneas.ITree.ub "LLBC assert UB"
              else Aeneas.ITree.panic))
      else none
    | _ => none
  | .Call c dest _ =>
    match callOracle c.func with
    | none => none
    | some entry =>
      match extractPlaceExprITree? krate opaqueAdts ctx Ω dest with
      | none => none
      | some (sp_dest, Ω_destPre, it_dest) =>
        if !dagPrep_checkPlaceBounds Ω_destPre sp_dest then none
        else match resolvePlace? Ω_destPre sp_dest 16 with
        | none => none
        | some h_destPre =>
          if !noAliasedBoxDerefPtr Ω_destPre sp_dest || h_destPre.insideLoanShr then none
          else match h_destPre.read? Ω_destPre, placeSymTy? krate ctx.aliasFuel dest with
          | some v_old, some τ_dest =>
            if v_old.hasNoLoansOrBorrows && entry.outputTy.eqUpToRegions τ_dest then
              match h_destPre.write? Ω_destPre (.bot τ_dest) with
              | none => none
              | some Ω_preArgs =>
                match extractOperandsITree? krate opaqueAdts ctx Ω_preArgs c.args entry.inputTys with
                | none => none
                | some (argVals, Ω_args, it_args) =>
                  match extractCallSiteMatch? krate opaqueAdts fd Ω_args entry.info argVals with
                  | none => none
                  | some (v_ret, Ω_mid, mainPairs, pipePairs, A_in, P_in, A_out, P_out, S_ret) =>
                    match resolvePlace? Ω_mid sp_dest 16 with
                    | none => none
                    | some h_destPost =>
                      if h_destPost.insideLoanShr then none
                      else match h_destPost.write? Ω_mid v_ret with
                      | none => none
                      | some Ω_dest =>
                        if tebStaticLoansMonoB Ω Ω_dest then
                          (extractStateRelTraceITree? krate opaqueAdts ctx Ω_dest postRel).map fun (Ω_fin, xf_rel) =>
                            (Ω_fin, fun env => do
                              let env₀ ← it_dest env
                              let (env₁, argTup) ← it_args env₀
                              let callRes ← entry.callModel argTup
                              let callFreshLoans :=
                                (loansInVal v_ret ++
                                  (entry.info.outlivesDagOrder.flatMap fun ρ => (A_out ρ).flatMap loansInAbsEntry) ++
                                  S_ret.map Prod.fst).eraseDups
                              let env₁_mint := callFreshLoans.foldl (fun e ℓ => e.mintFreshLoan Ω_args.allLoans ℓ) env₁
                              let env_call : SymExecEnv ctx :=
                                if hmut : entry.info.sig.hasNonStaticMutSignature then
                                  let resPair : ctx.carrier entry.outputTy ×
                                      BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts entry.info ctx.adtMap :=
                                    cast (by simp [CallSpecResult, hmut]) callRes
                                  let env₁' := env₁_mint.withVals
                                    (bindProjOutput ctx mainPairs A_out entry.outputTy v_ret resPair.1)
                                  registerCallBacks ctx entry.info mainPairs pipePairs
                                    A_in P_in A_out P_out resPair.2 env₁' (some argVals) (some v_ret)
                                else
                                  let a_ret : ctx.carrier entry.outputTy := cast (by simp [CallSpecResult, hmut]) callRes
                                  env₁_mint.withVals (bindProjOutput ctx mainPairs A_out entry.outputTy v_ret a_ret)
                              let env₂ ← xf_rel env_call
                              pure (SymExitVal.normal env₂))
                        else none
            else none
          | _, _ => none
  | .Nop =>
    (extractStateRelTraceITree? krate opaqueAdts ctx Ω postRel).map fun (Ω_fin, xf_rel) =>
      (Ω_fin, tebWrapPostWeaken ctx (fun | .cont_normal => xf_rel | _ => fun env => pure env)
        (fun env => pure (SymExitVal.normal env)))
  | _ => none


private theorem tebDropCond_eq_of_isBot_false {v : SymVal} (h : v.isBot = false) {α : Type _} (a c : α) (b : SymVal → α) :
    (match DropKind.Conditional, some v with | .Conditional, some (.bot _) => a | _, some v' => b v' | _, none => c) = b v := by
  cases v <;> first | exact rfl | (simp [SymVal.isBot] at h)

theorem extractStraightStepITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {spec : SymOracleSpec}
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    (hdrop : ∀ fp ty, dropOracle.isNoopDrop fp ty = spec.isNoopDrop fp ty)
    (hcall : ∀ fnOp, (callOracle fnOp).map (fun e => e.info) = spec.callSig? fnOp)
    {argCount : Nat} {Ω Ω_mid Ω_fin : SymState} {s : Statement} {postRel : List StateRelStep}
    {post₀ : SymPost}
    (hsglob : StaticGlobalSigValid Ω sglob) (halive : SymPostAlive post₀)
    (hm : dagPrep_checkStraightStep? krate opaqueAdts ctx.aliasFuel fd spec argCount Ω s = some Ω_mid)
    (hmono : tebStaticLoansMonoB Ω Ω_mid = true)
    (hrel : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel fd Ω_mid postRel = some Ω_fin) :
    StaticLoansMono Ω Ω_fin ∧
      ∃ it,
        extractStraightStepITree? krate opaqueAdts ctx dropOracle callOracle spec argCount Ω s postRel = some (Ω_fin, it) ∧
        SymEvalStmt krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω s (post₀.withNormal Ω_fin) it := by
  have hmMid : StaticLoansMono Ω Ω_mid := tebStaticLoansMonoB_sound hmono
  obtain ⟨xf_rel, hex_rel, hm_rel, hxf_rel⟩ :=
    extractStateRelTraceITree?_sound ctx (StaticGlobalSigValid.mono hsglob hmMid) hrel
  have hmRel' : StaticLoansMono Ω_mid Ω_fin :=
    staticLoans_eq_imp_mono (tebStateRelWithEnv_staticLoans_eq hxf_rel)
  have hpostF : (post₀.withNormal Ω_fin).get .cont_normal = some Ω_fin := SymPost.get_withNormal_normal _ _
  have hpostM : (post₀.withNormal Ω_mid).get .cont_normal = some Ω_mid := SymPost.get_withNormal_normal _ _
  refine ⟨hmMid.trans hmRel', ?_⟩
  cases s with
  | Assign dest rv =>
    dsimp only [dagPrep_checkStraightStep?] at hm
    cases hrv : dagPrep_evalRvalRange? krate opaqueAdts ctx.aliasFuel Ω.freshSym Ω rv (placeSymTy? krate ctx.aliasFuel dest) with
    | none => rw [hrv] at hm; cases hm
    | some p =>
      rcases p with ⟨v_new, τ_new, Ω₁, s₁⟩; rw [hrv] at hm; dsimp only at hm
      cases hp : dagPrep_evalPlaceExprRange? krate opaqueAdts ctx.aliasFuel s₁ Ω₁ dest with
      | none => rw [hp] at hm; cases hm
      | some q =>
        rcases q with ⟨sp, Ω₂, s₂⟩; rw [hp] at hm; dsimp only at hm
        obtain ⟨hbnd', hm⟩ := dp_ite_none_some hm
        have hbnd : dagPrep_checkPlaceBounds Ω₂ sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω₂ sp <;> simp_all
        cases hres : resolvePlace? Ω₂ sp 16 with
        | none => rw [hres] at hm; cases hm
        | some h_dest =>
          rw [hres] at hm; dsimp only at hm
          obtain ⟨hal, hm⟩ := dp_ite_none_some hm
          have hal' : (noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true) ∧ h_dest.insideLoanShr = false := by
            cases h1 : noAliasedBoxDerefPtr Ω₂ sp <;> cases h1v : noAliasedBoxDerefPtrInVal v_new sp <;> cases h2 : h_dest.insideLoanShr <;> simp_all
          cases hread : h_dest.read? Ω₂ with
          | none => rw [hread] at hm; cases hm
          | some v_old =>
            cases hty : placeSymTy? krate ctx.aliasFuel dest with
            | none => rw [hread, hty] at hm; cases hm
            | some τ_dest =>
              rw [hread, hty] at hm; dsimp only at hm
              obtain ⟨hc, hw⟩ := dp_ite_some hm; simp only [Bool.and_eq_true] at hc
              have hfr0 : ∀ σ, Ω.freshSym ≤ σ → Ω.SymFresh σ := fun σ hle hcon =>
                not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le hle) ((mem_allSyms_iff_containsSym Ω σ).mpr hcon)
              obtain ⟨hm1, _, hfr1, it_rv, hex_rv, hevRv⟩ := extractRvalRangeITree?_sound ctx hsglob hfr0 hrv
              obtain ⟨_, _, it_pl, hex_pl, _, hevPl⟩ :=
                extractPlaceExprRangeITree?_sound ctx (StaticGlobalSigValid.mono hsglob hm1) hfr1 hp
              refine ⟨_, ?_, .assign (Nat.le_refl _) hevRv hevPl (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlace?_sound hres)
                hal'.1 hal'.2 hread hc.1 hty hc.2 hw hpostF hxf_rel⟩
              dsimp only [extractStraightStepITree?]
              rw [hex_rv]; dsimp only; rw [hex_pl]
              simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, hal'.1.1, hal'.1.2, hal'.2,
                Bool.or_self, hread, hty, hc.1, hc.2, Bool.and_self, hw, hmono, hex_rel]
              rfl
  | SetDiscriminant dest vid =>
    dsimp only [dagPrep_checkStraightStep?] at hm
    cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω dest with
    | none => rw [hp] at hm; cases hm
    | some p =>
      rcases p with ⟨sp, Ω₁⟩; rw [hp] at hm; dsimp only at hm
      obtain ⟨hbnd', hm⟩ := dp_ite_none_some hm
      have hbnd : dagPrep_checkPlaceBounds Ω₁ sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω₁ sp <;> simp_all
      cases hres : resolvePlace? Ω₁ sp 16 with
      | none => rw [hres] at hm; cases hm
      | some h_dest =>
        rw [hres] at hm; dsimp only at hm
        obtain ⟨hal, hm⟩ := dp_ite_none_some hm
        have hal' : noAliasedBoxDerefPtr Ω₁ sp = true ∧ h_dest.insideLoanShr = false := by
          cases h1 : noAliasedBoxDerefPtr Ω₁ sp <;> cases h2 : h_dest.insideLoanShr <;> simp_all
        cases hread : h_dest.read? Ω₁ with
        | none => rw [hread] at hm; cases hm
        | some v_old =>
          cases hty : placeSymTy? krate ctx.aliasFuel dest with
          | none => rw [hread, hty] at hm; cases hm
          | some tyD =>
            cases tyD with
            | adt tid rs ts cs trs =>
              rw [hread, hty] at hm; dsimp only at hm
              obtain ⟨hcond, hm⟩ := dp_ite_none_some hm
              have hcond' : v_old.hasNoLoansOrBorrows = true ∧ opaqueAdts.contains tid = false := by
                cases h1 : v_old.hasNoLoansOrBorrows <;> cases h2 : opaqueAdts.contains tid <;> simp_all
              cases htd : (krate.typeDecls[tid]?).join with
              | none => rw [htd] at hm; cases hm
              | some td =>
                rw [htd] at hm; dsimp only at hm
                cases hkind : td.kind with
                | Enum variants =>
                  rw [hkind] at hm; dsimp only at hm
                  cases hvd : variants[vid]? with
                  | none => rw [hvd] at hm; cases hm
                  | some vd =>
                    rw [hvd] at hm; dsimp only at hm
                    obtain ⟨hfl, hw⟩ := dp_ite_some hm
                    have hfl' : vd.fields = [] := List.isEmpty_iff.mp hfl
                    obtain ⟨it_pl, hex_pl, _, hevPl⟩ := extractPlaceExprITree?_sound ctx hsglob hp
                    refine ⟨_, ?_, .setDiscriminant hevPl (dagPrep_checkPlaceBounds_sound hbnd)
                      (resolvePlace?_sound hres) hal'.1 hal'.2 hread hcond'.1 hty hcond'.2 htd hkind hvd hfl' hw hpostF hxf_rel⟩
                    simp only [extractStraightStepITree?, hex_pl, hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      hres, hal'.1, hal'.2, Bool.or_self, hread, hty, hcond'.1, hcond'.2,
                      htd, hkind, hvd, hfl, hw, hmono, hex_rel]
                    rfl
                | _ => rw [hkind] at hm; cases hm
            | _ => rw [hread, hty] at hm; cases hm
  | StorageLive loc =>
    dsimp only [dagPrep_checkStraightStep?] at hm
    by_cases hgt : loc > argCount
    · simp only [hgt, ↓reduceIte] at hm
      cases hl : Ω.getLocal? loc with
      | none => rw [hl] at hm; cases hm
      | some sl =>
        cases sl with
        | dead ty =>
          rw [hl] at hm; simp only [Option.some.injEq] at hm; subst hm
          exact ⟨_, by simp [extractStraightStepITree?, hgt, hl, hex_rel], .storageLiveExtra hgt (.inl hl) hpostF hxf_rel⟩
        | live v =>
          cases v with
          | bot ty =>
            rw [hl] at hm; simp only [Option.some.injEq] at hm; subst hm
            exact ⟨_, by simp [extractStraightStepITree?, hgt, hl, hex_rel], .storageLiveExtra hgt (.inr hl) hpostF hxf_rel⟩
          | _ => rw [hl] at hm; cases hm
    · simp only [hgt, ↓reduceIte] at hm
      cases hl : Ω.getLocal? loc with
      | none => rw [hl] at hm; cases hm
      | some sl =>
        cases sl with
        | dead _ => rw [hl] at hm; cases hm
        | live v =>
          rw [hl] at hm; simp only [Option.some.injEq] at hm; subst hm
          refine ⟨_, ?_, .postWeaken (.storageLiveParam (Nat.le_of_not_lt hgt) hl hpostM) (tebPostRefines_normalStep halive hxf_rel)⟩
          dsimp only [extractStraightStepITree?]; simp only [hgt, ↓reduceIte, hl, hex_rel, Option.map_some]; rfl
  | StorageDead loc =>
    dsimp only [dagPrep_checkStraightStep?] at hm
    by_cases hgt : loc > argCount
    · simp only [hgt, ↓reduceIte] at hm
      obtain ⟨hbox', hm⟩ := dp_ite_none_some hm
      have hbox : noAliasedBoxDerefPtr Ω (.ofLocal loc) = true := by
        cases hb : noAliasedBoxDerefPtr Ω (.ofLocal loc) <;> simp_all
      cases hty : Ω.localSymTy? loc with
      | none => rw [hty] at hm; cases hm
      | some ty =>
        rw [hty] at hm
        exact ⟨_, by simp [extractStraightStepITree?, hgt, hbox, hty, hm, hmono, hex_rel],
          .storageDead hgt hbox hty hm hpostF hxf_rel⟩
    · simp only [hgt, ↓reduceIte, Option.some.injEq] at hm; subst hm
      refine ⟨_, ?_, .postWeaken (.storageDeadParam (Nat.le_of_not_lt hgt) hpostM) (tebPostRefines_normalStep halive hxf_rel)⟩
      dsimp only [extractStraightStepITree?]; simp only [hgt, ↓reduceIte, hex_rel, Option.map_some]; rfl
  | PlaceMention pl =>
    dsimp only [dagPrep_checkStraightStep?] at hm
    cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω pl with
    | none => rw [hp] at hm; cases hm
    | some p =>
      rcases p with ⟨sp, Ω₁⟩; rw [hp] at hm; dsimp only at hm
      obtain ⟨hbnd, hm⟩ := dp_ite_some hm; simp only [Option.some.injEq] at hm; subst hm
      obtain ⟨it_pl, hex_pl, _, hevPl⟩ := extractPlaceExprITree?_sound ctx hsglob hp
      refine ⟨_, ?_, .postWeaken (.placeMention hevPl (dagPrep_checkPlaceBounds_sound hbnd) hpostM) (tebPostRefines_normalStep halive hxf_rel)⟩
      dsimp only [extractStraightStepITree?]; rw [hex_pl]; simp only [hbnd, hmono, Bool.and_self, ↓reduceIte, hex_rel, Option.map_some]; rfl
  | Drop pl fnPtr kind uw =>
    dsimp only [dagPrep_checkStraightStep?] at hm
    cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω pl with
    | none => rw [hp] at hm; cases hm
    | some p =>
      rcases p with ⟨sp, Ω₁⟩; rw [hp] at hm; dsimp only at hm
      obtain ⟨_, hm⟩ := dp_ite_none_some hm
      have hbnd : dagPrep_checkPlaceBounds Ω₁ sp = true := by cases hb : dagPrep_checkPlaceBounds Ω₁ sp <;> simp_all
      cases hres : resolvePlace? Ω₁ sp 16 with
      | none => rw [hres] at hm; cases hm
      | some h_pl =>
        rw [hres] at hm; dsimp only at hm
        obtain ⟨_, hm⟩ := dp_ite_none_some hm
        have hbox : noAliasedBoxDerefPtr Ω₁ sp = true := by cases hb : noAliasedBoxDerefPtr Ω₁ sp <;> simp_all
        obtain ⟨it_pl, hex_pl, hm1, hevPl⟩ := extractPlaceExprITree?_sound ctx hsglob hp
        have hs1 := StaticGlobalSigValid.mono hsglob hm1
        have doActive : ∀ v, h_pl.read? Ω₁ = some v →
            (if h_pl.insideLoanShr then none
             else match placeSymTy? krate ctx.aliasFuel pl with
             | some ty =>
               if v.hasNoLoansOrBorrows && !v.isBot &&
                  (spec.isNoopDrop fnPtr ty || (v.srHasNoBot && valMatchesErasedTy krate opaqueAdts v ty && (boxDerefPtrPlacesInVal v).isEmpty)) &&
                  dagPrep_canEvalFn krate opaqueAdts Ω₁ ctx.aliasFuel 32 v ty then
                 h_pl.write? Ω₁ (.bot ty)
               else none
             | none => none) = some Ω_mid →
            ∃ it,
              ((match placeSymTy? krate ctx.aliasFuel pl with
               | some ty =>
                 if v.hasNoLoansOrBorrows && !v.isBot &&
                    (spec.isNoopDrop fnPtr ty || (v.srHasNoBot && valMatchesErasedTy krate opaqueAdts v ty && (boxDerefPtrPlacesInVal v).isEmpty)) &&
                    dagPrep_canEvalFn krate opaqueAdts Ω₁ ctx.aliasFuel 32 v ty then
                   match h_pl.write? Ω₁ (.bot ty) with
                   | none => none
                   | some Ω_mid' =>
                     if tebStaticLoansMonoB Ω Ω_mid' then
                       (extractStateRelTraceITree? krate opaqueAdts ctx Ω_mid' postRel).map fun (Ω_fin', xf_rel') =>
                         let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v ty
                         (Ω_fin', fun env => do
                           let env₁ ← it_pl env
                           if dropOracle.isNoopDrop fnPtr ty then do
                             let env₂ ← xf_rel' env₁
                             pure (SymExitVal.normal env₂)
                           else
                             match valOf env₁ with
                             | none => Aeneas.ITree.ub "missing sym drop val"
                             | some a => do
                               dropOracle.dropItree fnPtr ty a
                               let env₂ ← xf_rel' env₁
                               pure (SymExitVal.normal env₂))
                     else none
                 else none
               | none => none) : Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))) =
              some (Ω_fin, it) ∧
              SymEvalStmt krate opaqueAdts ctx sglob dropOracle callOracle
                argCount Ω (.Drop pl fnPtr kind uw) (post₀.withNormal Ω_fin) it := fun v hread ha => by
          obtain ⟨hns, ha⟩ := dp_ite_none_some ha
          cases hty : placeSymTy? krate ctx.aliasFuel pl with
          | none => rw [hty] at ha; cases ha
          | some ty =>
            rw [hty] at ha; dsimp only at ha
            obtain ⟨hcond, hw⟩ := dp_ite_some ha
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hcond
            rcases hcond with ⟨⟨⟨hnlb, hnb⟩, hno⟩, hcan⟩
            have hdropEq := hdrop fnPtr ty
            have hnonNoop : dropOracle.isNoopDrop fnPtr ty = false →
                v.srHasNoBot = true ∧ valMatchesErasedTy krate opaqueAdts v ty = true ∧
                (boxDerefPtrPlacesInVal v).isEmpty = true := fun hfalse => by
              rw [hdropEq] at hfalse
              rcases hno with hn | ⟨⟨h1, h2⟩, h3⟩
              · rw [hn] at hfalse; cases hfalse
              · exact ⟨h1, h2, h3⟩
            have hnoB : (spec.isNoopDrop fnPtr ty || v.srHasNoBot && valMatchesErasedTy krate opaqueAdts v ty && (boxDerefPtrPlacesInVal v).isEmpty) = true := by
              rcases hno with h1 | ⟨⟨h1, h2⟩, h3⟩
              · simp [h1]
              · simp [h1, h2, h3]
            have hval := evalSymValFn?_spec hs1 hcan
            refine ⟨_, ?_, .dropActive (fun env => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v ty)
              hevPl (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlace?_sound hres)
              hbox hns hread hnlb hnb hty hnonNoop hw hpostF hxf_rel (fun env a => hval env.vals a)⟩
            simp only [hnlb, hnb, Bool.not_false, hnoB, Bool.and_true, hcan, ↓reduceIte, hw, hmono, hex_rel, Option.map_some]; rfl
        cases hread : h_pl.read? Ω₁ with
        | none => cases kind <;> rw [hread] at hm <;> cases hm
        | some v =>
          cases kind with
          | Precise =>
            have hns : h_pl.insideLoanShr = false := by
              rw [hread] at hm; dsimp only at hm; split at hm <;> simp_all
            have ha' : (if h_pl.insideLoanShr = true then none else match placeSymTy? krate ctx.aliasFuel pl with
                | some ty =>
                  if (v.hasNoLoansOrBorrows && !v.isBot && (spec.isNoopDrop fnPtr ty || v.srHasNoBot && valMatchesErasedTy krate opaqueAdts v ty && (boxDerefPtrPlacesInVal v).isEmpty) &&
                      dagPrep_canEvalFn krate opaqueAdts Ω₁ ctx.aliasFuel 32 v ty) = true then h_pl.write? Ω₁ (.bot ty) else none
                | none => none) = some Ω_mid := by rw [hread] at hm; exact hm
            obtain ⟨it, hit, hev⟩ := doActive v hread ha'
            refine ⟨it, ?_, hev⟩
            dsimp only [extractStraightStepITree?]; rw [hex_pl]
            simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, hbox, hread, hns]; exact hit
          | Conditional =>
            by_cases hbot : v.isBot = true
            · cases v <;> try (simp [SymVal.isBot] at hbot; done)
              rename_i ty
              rw [hread] at hm; simp only [Option.some.injEq] at hm; subst hm
              refine ⟨_, ?_, .postWeaken (.dropConditionalBot hevPl (dagPrep_checkPlaceBounds_sound hbnd)
                (resolvePlace?_sound hres) hbox hread hpostM) (tebPostRefines_normalStep halive hxf_rel)⟩
              dsimp only [extractStraightStepITree?]; rw [hex_pl]
              simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, hbox, hread, hmono, hex_rel, Option.map_some]; rfl
            · have hbotF : v.isBot = false := Bool.eq_false_iff.mpr hbot
              rw [hread] at hm
              have hm' := Eq.trans (tebDropCond_eq_of_isBot_false hbotF (some Ω₁) none _).symm hm
              have hns : h_pl.insideLoanShr = false := by
                split at hm' <;> simp_all
              obtain ⟨it, hit, hev⟩ := doActive v hread hm'
              refine ⟨it, ?_, hev⟩
              dsimp only [extractStraightStepITree?]; rw [hex_pl]
              simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, hbox, hread]
              rw [tebDropCond_eq_of_isBot_false hbotF]; simp only [hns, Bool.false_eq_true, ↓reduceIte]; exact hit
  | Assert data _ =>
    dsimp only [dagPrep_checkStraightStep?] at hm
    cases ho : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω data.cond with
    | none => rw [ho] at hm; cases hm
    | some p =>
      rcases p with ⟨vc, τc, Ω₁⟩; cases τc with
      | scalar sc =>
        cases sc with
        | Bool =>
          simp only [ho, Option.some.injEq] at hm; subst hm
          obtain ⟨it_c, hex_c, _, hevC⟩ := extractOperandITree?_sound ctx hsglob ho
          refine ⟨_, ?_, .postWeaken (.assert hevC hpostM) (tebPostRefines_normalStep halive hxf_rel)⟩
          dsimp only [extractStraightStepITree?]; rw [hex_c]
          simp only [hmono, ↓reduceIte, hex_rel, Option.map_some]; rfl
        | _ => rw [ho] at hm; cases hm
      | _ => rw [ho] at hm; cases hm
  | Call c dest _ =>
    dsimp only [dagPrep_checkStraightStep?] at hm
    cases hsig : spec.callSig? c.func with
    | none => rw [hsig] at hm; cases hm
    | some info =>
      rw [hsig] at hm; dsimp only at hm
      have hcallEq := hcall c.func
      rw [hsig, Option.map_eq_some_iff] at hcallEq
      rcases hcallEq with ⟨entry, hentry, hinfo⟩
      cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω dest with
      | none => rw [hp] at hm; cases hm
      | some p =>
        rcases p with ⟨sp_dest, Ω_destPre⟩; rw [hp] at hm; dsimp only at hm
        obtain ⟨_, hm⟩ := dp_ite_none_some hm
        have hbnd : dagPrep_checkPlaceBounds Ω_destPre sp_dest = true := by
          cases hb : dagPrep_checkPlaceBounds Ω_destPre sp_dest <;> simp_all
        cases hresPre : resolvePlace? Ω_destPre sp_dest 16 with
        | none => rw [hresPre] at hm; cases hm
        | some h_destPre =>
          rw [hresPre] at hm; dsimp only at hm
          obtain ⟨hal, hm⟩ := dp_ite_none_some hm
          have hal' : noAliasedBoxDerefPtr Ω_destPre sp_dest = true ∧ h_destPre.insideLoanShr = false := by
            cases h1 : noAliasedBoxDerefPtr Ω_destPre sp_dest <;> cases h2 : h_destPre.insideLoanShr <;> simp_all
          cases hread : h_destPre.read? Ω_destPre with
          | none => rw [hread] at hm; cases hm
          | some v_old =>
            cases hty : placeSymTy? krate ctx.aliasFuel dest with
            | none => rw [hread, hty] at hm; cases hm
            | some τ_dest =>
              rw [hread, hty] at hm; dsimp only at hm
              obtain ⟨hc, hm⟩ := dp_ite_some hm; simp only [Bool.and_eq_true] at hc
              cases hdeinit : h_destPre.write? Ω_destPre (.bot τ_dest) with
              | none => rw [hdeinit] at hm; cases hm
              | some Ω_preArgs =>
                rw [hdeinit] at hm; dsimp only at hm
                cases hargs : dagPrep_evalOperands? krate opaqueAdts ctx.aliasFuel Ω_preArgs c.args info.sig.inputs with
                | none => rw [hargs] at hm; cases hm
                | some q =>
                  rcases q with ⟨argVals, Ω_args⟩; rw [hargs] at hm; dsimp only at hm
                  cases hcs : dagPrep_checkCallSite? krate opaqueAdts fd Ω_args info argVals with
                  | none => rw [hcs] at hm; cases hm
                  | some r =>
                    rcases r with ⟨v_ret, Ω_mid'⟩; rw [hcs] at hm; dsimp only at hm
                    cases hresPost : resolvePlace? Ω_mid' sp_dest 16 with
                    | none => rw [hresPost] at hm; cases hm
                    | some h_destPost =>
                      rw [hresPost] at hm; dsimp only at hm
                      obtain ⟨hnsPost', hw⟩ := dp_ite_none_some hm
                      have hnsPost : h_destPost.insideLoanShr = false := by
                        cases hns : h_destPost.insideLoanShr <;> simp_all
                      obtain ⟨it_dest, hex_dest, hm1, hevPl⟩ := extractPlaceExprITree?_sound ctx hsglob hp
                      have hm2 := staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hdeinit)
                      have hargs' : dagPrep_evalOperands? krate opaqueAdts ctx.aliasFuel Ω_preArgs c.args entry.inputTys =
                          some (argVals, Ω_args) := by rw [← entry.hsigIn, hinfo]; exact hargs
                      obtain ⟨it_args, hex_args, _, hevArgs⟩ := extractOperandsITree?_sound ctx c.args entry.inputTys Ω_preArgs Ω_args argVals
                        (StaticGlobalSigValid.mono hsglob (hm1.trans hm2)) hargs'
                      have hcs' : dagPrep_checkCallSite? krate opaqueAdts fd Ω_args entry.info argVals = some (v_ret, Ω_mid') := by
                        rw [hinfo]; exact hcs
                      obtain ⟨mainPairs, pipePairs, A_in, P_in, A_out, P_out, S_ret, hex_cs, _, matchAbs,
                        hm1', hm2', hm3', hm4', hm5', hm6', hm7'⟩ := extractCallSiteMatch?_sound hcs'
                      have htyEq : entry.outputTy.eqUpToRegions τ_dest = true := by
                        rw [← entry.hsigOut, hinfo]; exact hc.2
                      refine ⟨_, ?_, .call hentry hevPl (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlace?_sound hresPre)
                        hal'.1 hal'.2 hread hc.1 hty hdeinit hevArgs (resolvePlace?_sound hresPost)
                        hnsPost htyEq hw hpostF hxf_rel (matchAbs := matchAbs)⟩
                      simp [extractStraightStepITree?, hentry, hex_dest, hbnd, hresPre, hal'.1, hal'.2,
                        hread, hty, hc.1, htyEq, hdeinit, hex_args, hex_cs, hresPost, hnsPost, hw, hmono, hex_rel,
                        hm1', hm2', hm3', hm4', hm5', hm6', hm7']
  | Nop =>
    simp only [dagPrep_checkStraightStep?, Option.some.injEq] at hm; subst hm
    refine ⟨_, ?_, .postWeaken (.nop hpostM) (tebPostRefines_normalStep halive hxf_rel)⟩
    dsimp only [extractStraightStepITree?]; simp only [hex_rel, Option.map_some]; rfl
  | Return | Break _ | Continue _ | Panic _ _ | UnwindTerminate _ | UnwindResume
  | UndefinedBehavior | Unsupported _ | Switch _ _ | Loop _ =>
    simp [dagPrep_checkStraightStep?] at hm

end Aeneas.Elab

