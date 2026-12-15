import Proofs.Aeneas.Sym.Checker.DagOutlivesPrepCore

/-!
# Certified Symbolic `Place`/`Operand`/`Rvalue` Evaluators (`Aeneas.Sym.Checker.DagOutlivesPrepExpr`)

Computable symbolic `Place`, `Operand`, and `Rvalue` certificate evaluators (`Subsection 2C.1`)
atop `Proofs.Aeneas.Sym.Checker.DagOutlivesPrepCore`:

- `SymOracleSpec` / `CalleeSpecTableMatches`, `dagPrep_isAlwaysCopyable` / `_sound`,
  `dagPrep_refreshCopyVal?` / `_spec`, `dagPrep_checkPlaceBounds` / `_sound`,
  `dagPrep_evalPlaceExpr?` / `_sound`, `dagPrep_evalOperand?` / `_sound`,
  `dagPrep_evalOperands?` / `_sound`, and `dagPrep_evalRval?` / `_sound`.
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

/-! ### 2C.1 `SymOracleSpec`, Copy Refresh, & `Place`/`Operand`/`Rvalue` Certificate Evaluators -/

/-- Computable summary of `DropSpecOracle` and `CallSpecOracle` supplied to the body checker. -/
structure SymOracleSpec where
  isNoopDrop : FnPtr → SymTy → Bool := fun _ _ => true
  callSig?   : FnOperand → Option InferredSigSlots := fun _ => none

/-- Compatibility predicate tying a polymorphic `CalleeSpecTable` to a `SymOracleSpec`. -/
def CalleeSpecTableMatches {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (spec : SymOracleSpec) (tbl : CalleeSpecTable Eff krate fd adtMap aliasFuel) : Prop :=
  ∀ tyCarriers constVals layouts dicts adtCodec copyOracle,
    (∀ fp ty, (tbl.dropOracle (tyCarriers := tyCarriers) (constVals := constVals)
        (layouts := layouts) (dicts := dicts) (adtCodec := adtCodec) (copyOracle := copyOracle)).isNoopDrop fp ty =
        spec.isNoopDrop fp ty) ∧
    (∀ fnOp, ((tbl.callOracle (tyCarriers := tyCarriers) (constVals := constVals)
        (layouts := layouts) (dicts := dicts) (adtCodec := adtCodec) (copyOracle := copyOracle) fnOp).map
        (fun e => e.info)) = spec.callSig? fnOp)

theorem CalleeSpecTableMatches_default {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} :
    CalleeSpecTableMatches ({} : SymOracleSpec) ({} : CalleeSpecTable Eff krate fd adtMap aliasFuel) :=
  fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- `copyOracle`-independent `Copy` check on `SymTy` (sound for ALL `ctx.copyOracle`,
    including `#[derive(Copy)]` structs and enums via `hasCopyTraitImpl`). -/
def dagPrep_isAlwaysCopyable (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (τ : SymTy) (fuel : Nat := 16) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match τ with
    | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .never | .ref _ _ .Shared => true
    | .pattern base _ | .array base _ =>
      dagPrep_isAlwaysCopyable krate opaqueAdts aliasFuel base fuel'
    | .tuple elems => elems.all (dagPrep_isAlwaysCopyable krate opaqueAdts aliasFuel · fuel')
    | .adt id rs ts cs trs =>
      if opaqueAdts.contains id then false
      else match (krate.typeDecls[id]?).join with
        | none => false
        | some td =>
          if semIsOpaqueOrPackedAdt td then false
          else if rs.length != td.generics.numRegions || ts.length != td.generics.numTypes ||
                  cs.length != td.generics.numConsts || trs.length != td.generics.numTraitClauses then false
          else if !hasCopyTraitImpl krate id then false
          else match td.kind with
            | .Struct fields =>
              match SymTy.ofLLBCTyList? krate aliasFuel
                  (fields.map (semSubstLLBCConsts cs ∘ FieldDecl.ty)) 0 with
              | some rawTys =>
                (rawTys.map (SymTy.substGenerics rs ts trs)).all
                  (dagPrep_isAlwaysCopyable krate opaqueAdts aliasFuel · fuel')
              | none => false
            | .Enum variants =>
              variants.all fun vd =>
                match SymTy.ofLLBCTyList? krate aliasFuel
                    (vd.fields.map (semSubstLLBCConsts cs ∘ FieldDecl.ty)) 0 with
                | some rawTys =>
                  (rawTys.map (SymTy.substGenerics rs ts trs)).all
                    (dagPrep_isAlwaysCopyable krate opaqueAdts aliasFuel · fuel')
                | none => false
            | _ => false
    | _ => false

theorem dagPrep_isAlwaysCopyable_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
    ∀ (fuel : Nat) (τ : SymTy),
      dagPrep_isAlwaysCopyable krate opaqueAdts ctx.aliasFuel τ fuel = true →
      τ.isCopyable krate opaqueAdts ctx fuel = true
  | 0, _, h => by simp [dagPrep_isAlwaysCopyable] at h
  | fuel' + 1, τ, h => by
    cases τ with
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | never => rfl
    | ref _ _ rk => cases rk with | Shared => rfl | Mut => simp [dagPrep_isAlwaysCopyable] at h
    | pattern base _ | array base _ =>
      exact dagPrep_isAlwaysCopyable_sound ctx fuel' base h
    | tuple elems =>
      simp only [dagPrep_isAlwaysCopyable, List.all_eq_true] at h
      simp only [SymTy.isCopyable, List.all_eq_true]
      exact fun e he => dagPrep_isAlwaysCopyable_sound ctx fuel' e (h e he)
    | adt id rs ts cs trs =>
      rw [dagPrep_isAlwaysCopyable.eq_def] at h
      rw [SymTy.isCopyable.eq_def]
      dsimp only at h ⊢
      split at h
      · cases h
      · rename_i hop
        simp only [hop]
        cases htd : (krate.typeDecls[id]?).join with
        | none => rw [htd] at h; cases h
        | some td =>
          rw [htd] at h; dsimp only at h ⊢
          split at h
          · cases h
          · rename_i hpk
            simp only [hpk]
            split at h
            · cases h
            · rename_i har
              simp only [har]
              split at h
              · cases h
              · rename_i hcp
                have hcpT : hasCopyTraitImpl krate id = true := by
                  cases hc : hasCopyTraitImpl krate id <;> simp_all
                simp only [hcpT, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases hkind : td.kind with
                | Struct fields =>
                  rw [hkind] at h; dsimp only at h ⊢
                  cases hraw : SymTy.ofLLBCTyList? krate ctx.aliasFuel
                      (fields.map (semSubstLLBCConsts cs ∘ FieldDecl.ty)) 0 with
                  | none => rw [hraw] at h; cases h
                  | some rawTys =>
                    rw [hraw] at h; dsimp only at h ⊢
                    rw [List.all_eq_true] at h ⊢
                    exact fun e he => dagPrep_isAlwaysCopyable_sound ctx fuel' e (h e he)
                | Enum variants =>
                  rw [hkind] at h; dsimp only at h ⊢
                  rw [List.all_eq_true] at h ⊢
                  intro vd hvd
                  specialize h vd hvd
                  cases hraw : SymTy.ofLLBCTyList? krate ctx.aliasFuel
                      (vd.fields.map (semSubstLLBCConsts cs ∘ FieldDecl.ty)) 0 with
                  | none => rw [hraw] at h; cases h
                  | some rawTys =>
                    rw [hraw] at h; dsimp only at h ⊢
                    rw [List.all_eq_true] at h ⊢
                    exact fun e he => dagPrep_isAlwaysCopyable_sound ctx fuel' e (h e he)
                | Opaque | Union _ | Alias _ | Error _ => rw [hkind] at h; cases h
    | slice _ | box _ | typeVar _ | traitType _ _ =>
      simp [dagPrep_isAlwaysCopyable] at h

/-- Refresh `.sym` leaves inside a copyable `SymVal` using monotonically allocated `σ ≥ nextSym`. -/
def dagPrep_refreshCopyVal? (nextSym : SymId) : SymVal → Option (SymVal × List SymId × SymId)
  | .bool b => some (.bool b, [], nextSym)
  | .int it n => some (.int it n, [], nextSym)
  | .char c => some (.char c, [], nextSym)
  | .fnDef fp => some (.fnDef fp, [], nextSym)
  | .borrowShr ℓ ty => some (.borrowShr ℓ ty, [], nextSym)
  | .borrowFake ty => some (.borrowFake ty, [], nextSym)
  | .sym _ τ => some (.sym nextSym τ, [nextSym], nextSym + 1)
  | .tuple fs =>
    (dagPrep_refreshCopyList? nextSym fs).map fun (fs', ns, n') => (.tuple fs', ns, n')
  | .variant tid vid disc fs =>
    (dagPrep_refreshCopyList? nextSym fs).map fun (fs', ns, n') => (.variant tid vid disc fs', ns, n')
  | .array elemTy fs =>
    (dagPrep_refreshCopyList? nextSym fs).map fun (fs', ns, n') => (.array elemTy fs', ns, n')
  | _ => none
where
  dagPrep_refreshCopyList? (nextSym : SymId) :
      List SymVal → Option (List SymVal × List SymId × SymId)
    | [] => some ([], [], nextSym)
    | v :: vs =>
      match dagPrep_refreshCopyVal? nextSym v with
      | none => none
      | some (v', ns₁, n₁) =>
        (dagPrep_refreshCopyList? n₁ vs).map fun (vs', ns₂, n₂) => (v' :: vs', ns₁ ++ ns₂, n₂)

/-- Apply the `SymValEnv` refresh updates matching `dagPrep_refreshCopyVal?` (in `RefreshCopyValRange` order). -/
def dagPrep_applyCopyUpd {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (nextSym : SymId) : SymVal → SymValEnv ctx → SymValEnv ctx
  | .sym σ τ, Γ => Γ.aliasSymTyped σ τ nextSym
  | .tuple fs, Γ | .variant _ _ _ fs, Γ | .array _ fs, Γ => dagPrep_applyCopyUpdList ctx nextSym fs Γ
  | _, Γ => Γ
where
  dagPrep_applyCopyUpdList {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
      (ctx : PolyTyCtx Eff krate fd) (nextSym : SymId) : List SymVal → SymValEnv ctx → SymValEnv ctx
    | [], Γ => Γ
    | v :: vs, Γ =>
      match dagPrep_refreshCopyVal? nextSym v with
      | some (_, _, n₁) => dagPrep_applyCopyUpdList ctx n₁ vs (dagPrep_applyCopyUpd ctx nextSym v Γ)
      | none => Γ

private theorem dagPrep_refreshCopyVal?_spec {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {Ω : SymState} :
    ∀ (v v' : SymVal) (nextSym nextSym' : SymId) (ns : List SymId),
      (∀ σ, nextSym ≤ σ → Ω.SymFresh σ) →
      dagPrep_refreshCopyVal? nextSym v = some (v', ns, nextSym') →
      nextSym ≤ nextSym' ∧ (∀ s ∈ ns, nextSym ≤ s ∧ s < nextSym') ∧
      RefreshCopyValRange krate ctx Ω nextSym nextSym' v v' ns (dagPrep_applyCopyUpd ctx nextSym v) := by
  intro v
  induction v using SymVal.ind with
  | bool b | int _ _ | char _ | fnDef _ | borrowShr _ _ | borrowFake _ =>
    intro v' ns₀ ns₁ ns hfr h
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨Nat.le_refl _, by simp, .leafPlain (Nat.le_refl _) rfl⟩
  | sym σ τ =>
    intro v' ns₀ ns₁ ns hfr h
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨Nat.le_succ _, fun s hs => by simp at hs; subst hs; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩,
      .sym (hfr _ (Nat.le_refl _)) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih =>
    have hL : ∀ (xs : List SymVal)
        (ihxs : ∀ x ∈ xs, ∀ v' ns₀ ns₁ ns,
          (∀ σ, ns₀ ≤ σ → Ω.SymFresh σ) →
          dagPrep_refreshCopyVal? ns₀ x = some (v', ns, ns₁) →
          ns₀ ≤ ns₁ ∧ (∀ s ∈ ns, ns₀ ≤ s ∧ s < ns₁) ∧
          RefreshCopyValRange krate ctx Ω ns₀ ns₁ x v' ns (dagPrep_applyCopyUpd ctx ns₀ x))
        (xs' : List SymVal) (ns₀ ns₁ : SymId) (ns : List SymId),
        (∀ σ, ns₀ ≤ σ → Ω.SymFresh σ) →
        dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? ns₀ xs = some (xs', ns, ns₁) →
        ns₀ ≤ ns₁ ∧ (∀ s ∈ ns, ns₀ ≤ s ∧ s < ns₁) ∧
        RefreshCopyValListRange krate ctx Ω ns₀ ns₁ xs xs' ns
          (dagPrep_applyCopyUpd.dagPrep_applyCopyUpdList ctx ns₀ xs) := by
      intro xs
      induction xs with
      | nil =>
        intro _ xs' ns₀ ns₁ ns _ h
        simp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨Nat.le_refl _, by simp, .nil (Nat.le_refl _)⟩
      | cons x xs ihL =>
        intro ihxs xs' ns₀ ns₁ ns hfr h
        dsimp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?] at h
        cases hx : dagPrep_refreshCopyVal? ns₀ x <;> simp only [hx] at h <;> try contradiction
        rename_i px; rcases px with ⟨x', ns₁x, n₁⟩
        cases hxs : dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? n₁ xs <;>
          simp only [hxs] at h <;> try contradiction
        rename_i pxs; rcases pxs with ⟨xs'', ns₂x, n₂⟩
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        obtain ⟨hle1, hrng1, hrv1⟩ := ihxs x (.head _) x' ns₀ n₁ ns₁x hfr hx
        obtain ⟨hle2, hrng2, hrv2⟩ := ihL (fun y hy => ihxs y (.tail _ hy)) xs'' n₁ n₂ ns₂x
          (fun σ hle => hfr σ (Nat.le_trans hle1 hle)) hxs
        refine ⟨Nat.le_trans hle1 hle2, fun s hs => ?_, ?_⟩
        · rw [List.mem_append] at hs
          rcases hs with hs1 | hs2
          · exact ⟨(hrng1 s hs1).1, Nat.lt_of_lt_of_le (hrng1 s hs1).2 hle2⟩
          · exact ⟨Nat.le_trans hle1 (hrng2 s hs2).1, (hrng2 s hs2).2⟩
        · have heqUpd : dagPrep_applyCopyUpd.dagPrep_applyCopyUpdList ctx ns₀ (x :: xs) =
              dagPrep_applyCopyUpd.dagPrep_applyCopyUpdList ctx n₁ xs ∘ dagPrep_applyCopyUpd ctx ns₀ x := by
            funext Γ; simp [dagPrep_applyCopyUpd.dagPrep_applyCopyUpdList, hx]
          rw [heqUpd]
          exact .cons hrv1 hrv2
    all_goals
      intro v' ns₀ ns₁ ns hfr h
      dsimp only [dagPrep_refreshCopyVal?] at h
      rw [Option.map_eq_some_iff] at h
      rcases h with ⟨⟨fs', nsa, na⟩, hlist, hmk⟩
      cases hmk
      obtain ⟨hle, hrng, hrv⟩ := hL fs ih fs' ns₀ na nsa hfr hlist
      refine ⟨hle, hrng, ?_⟩
      first | exact .tuple hrv | exact .variant hrv | exact .array hrv
  | _ =>
    intro v' ns₀ ns₁ ns _ h
    simp [dagPrep_refreshCopyVal?] at h

/-- Check `PlaceProjBoundsOk` along `rest` starting at `pref`. -/
def dagPrep_checkPlaceProjBounds (Ω : SymState) (spRoot : SymPlace)
    (pref : List SymProjElem) : List SymProjElem → Bool
  | [] => true
  | e :: rest =>
    match e with
    | .index idx? fromEnd =>
      match resolvePlaceRead? Ω { spRoot with proj := pref } 16 with
      | some t =>
        t.isHoleTarget &&
        match t.read? Ω with
        | some v' =>
          match v'.stripLoans with
          | .array _ es | .slice _ es =>
            (resolveIndex? idx? fromEnd es.length).isSome &&
            dagPrep_checkPlaceProjBounds Ω spRoot (pref ++ [e]) rest
          | _ => false
        | none => false
      | none => false
    | .subslice from? to? fromEnd =>
      match resolvePlaceRead? Ω { spRoot with proj := pref } 16 with
      | some t =>
        t.isHoleTarget &&
        match t.read? Ω with
        | some v' =>
          match v'.stripLoans with
          | .array _ es | .slice _ es =>
            match from?, to? with
            | some iFrom, some iTo =>
              (if fromEnd then iFrom + iTo ≤ es.length else iFrom ≤ iTo && iTo ≤ es.length) &&
              dagPrep_checkPlaceProjBounds Ω spRoot (pref ++ [e]) rest
            | _, _ => false
          | _ => false
        | none => false
      | none => false
    | _ => dagPrep_checkPlaceProjBounds Ω spRoot (pref ++ [e]) rest

theorem dagPrep_checkPlaceProjBounds_sound {Ω : SymState} {spRoot : SymPlace} :
    ∀ (pref rest : List SymProjElem),
      dagPrep_checkPlaceProjBounds Ω spRoot pref rest = true →
      PlaceProjBoundsOk Ω spRoot pref rest
  | pref, [], _ => .nil pref
  | pref, e :: rest, h => by
    cases e with
    | deref | field _ _ | ptrMetadata =>
      exact .stepNonIndex pref rest _ rfl (dagPrep_checkPlaceProjBounds_sound (pref ++ [_]) rest h)
    | index idx? fromEnd =>
      dsimp only [dagPrep_checkPlaceProjBounds] at h
      cases hres : resolvePlaceRead? Ω { spRoot with proj := pref } 16 with
      | none => simp [hres] at h
      | some t =>
        simp only [hres, Bool.and_eq_true] at h
        rcases h with ⟨ht, hrest⟩
        cases hread : t.read? Ω with
        | none => simp [hread] at hrest
        | some v' =>
          simp only [hread] at hrest
          cases hs : v'.stripLoans with
          | array et es =>
            rw [hs] at hrest; dsimp only at hrest
            simp only [Bool.and_eq_true] at hrest
            obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hrest.1
            exact .stepIndex pref rest idx? fromEnd t (.array et es) es.length i
              (resolvePlaceRead?_sound hres) (fun _ => ⟨v', hread, hs⟩)
              rfl hi (dagPrep_checkPlaceProjBounds_sound (pref ++ [.index idx? fromEnd]) rest hrest.2)
          | slice et es =>
            rw [hs] at hrest; dsimp only at hrest
            simp only [Bool.and_eq_true] at hrest
            obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hrest.1
            exact .stepIndex pref rest idx? fromEnd t (.slice et es) es.length i
              (resolvePlaceRead?_sound hres) (fun _ => ⟨v', hread, hs⟩)
              rfl hi (dagPrep_checkPlaceProjBounds_sound (pref ++ [.index idx? fromEnd]) rest hrest.2)
          | _ => rw [hs] at hrest; cases hrest
    | subslice from? to? fromEnd =>
      dsimp only [dagPrep_checkPlaceProjBounds] at h
      cases hres : resolvePlaceRead? Ω { spRoot with proj := pref } 16 with
      | none => simp [hres] at h
      | some t =>
        simp only [hres, Bool.and_eq_true] at h
        rcases h with ⟨ht, hrest⟩
        cases hread : t.read? Ω with
        | none => simp [hread] at hrest
        | some v' =>
          simp only [hread] at hrest
          cases hs : v'.stripLoans with
          | array et es =>
            rw [hs] at hrest; dsimp only at hrest
            cases from? with
            | none => simp at hrest
            | some iFrom =>
              cases to? with
              | none => simp at hrest
              | some iTo =>
                simp only [Bool.and_eq_true] at hrest
                have hbnd : if fromEnd then iFrom + iTo ≤ es.length else iFrom ≤ iTo ∧ iTo ≤ es.length := by
                  cases fromEnd with
                  | true => simpa using hrest.1
                  | false => simpa [Bool.and_eq_true] using hrest.1
                exact .stepSubslice pref rest (some iFrom) (some iTo) fromEnd t (.array et es) es.length iFrom iTo
                  (resolvePlaceRead?_sound hres) (fun _ => ⟨v', hread, hs⟩)
                  rfl rfl rfl hbnd
                  (dagPrep_checkPlaceProjBounds_sound (pref ++ [.subslice (some iFrom) (some iTo) fromEnd]) rest hrest.2)
          | slice et es =>
            rw [hs] at hrest; dsimp only at hrest
            cases from? with
            | none => simp at hrest
            | some iFrom =>
              cases to? with
              | none => simp at hrest
              | some iTo =>
                simp only [Bool.and_eq_true] at hrest
                have hbnd : if fromEnd then iFrom + iTo ≤ es.length else iFrom ≤ iTo ∧ iTo ≤ es.length := by
                  cases fromEnd with
                  | true => simpa using hrest.1
                  | false => simpa [Bool.and_eq_true] using hrest.1
                exact .stepSubslice pref rest (some iFrom) (some iTo) fromEnd t (.slice et es) es.length iFrom iTo
                  (resolvePlaceRead?_sound hres) (fun _ => ⟨v', hread, hs⟩)
                  rfl rfl rfl hbnd
                  (dagPrep_checkPlaceProjBounds_sound (pref ++ [.subslice (some iFrom) (some iTo) fromEnd]) rest hrest.2)
          | _ => rw [hs] at hrest; cases hrest

theorem dp_ite_some {α : Type _} {c : Bool} {x : Option α} {y : α}
    (h : (if c = true then x else none) = some y) : c = true ∧ x = some y := by
  cases c <;> simp_all

theorem dp_ite_none_some {α : Type _} {c : Bool} {x : Option α} {y : α}
    (h : (if c = true then none else x) = some y) : c = false ∧ x = some y := by
  cases c <;> simp_all

/-- Computable `PlaceBoundsOk` checker. -/
def dagPrep_checkPlaceBounds (Ω : SymState) (sp : SymPlace) : Bool :=
  checkPlaceDerefPrefixInit Ω sp 16 && dagPrep_checkPlaceProjBounds Ω { sp with proj := [] } [] sp.proj

theorem dagPrep_checkPlaceBounds_sound {Ω : SymState} {sp : SymPlace}
    (h : dagPrep_checkPlaceBounds Ω sp = true) : PlaceBoundsOk Ω sp := by
  simp only [dagPrep_checkPlaceBounds, Bool.and_eq_true] at h
  exact ⟨checkPlaceDerefPrefixInit_sound h.1, dagPrep_checkPlaceProjBounds_sound [] sp.proj h.2⟩

theorem symHole_write?_symFresh_of_sub {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal} {σ : SymId}
    (hr : h.read? Ω = some v_old) (hw : h.write? Ω w = some Ω')
    (hsub : σ ∈ symsInVal w → σ ∈ symsInVal v_old) (hf : Ω.SymFresh σ) : Ω'.SymFresh σ := by
  cases h with
  | localHole x C =>
    dsimp only [SymHole.read?] at hr; dsimp only [SymHole.write?] at hw
    cases hx : Ω.getLocal? x <;> simp only [hx] at hr hw <;> try contradiction
    rename_i slot; cases slot <;> simp only at hr hw <;> try contradiction
    rename_i vx
    cases hce : C.extract? vx <;> simp only [hce] at hr hw <;> try contradiction
    injection hr with hr_eq; subst hr_eq
    injection hw with hw_eq; subst hw_eq
    have hplug := SymValCtx.extract?_eq_some_iff.mp hce
    refine Ω.symFresh_setLocal hf ?_
    rw [Bool.eq_false_iff]; intro ht
    have hmem := (mem_symsInVal_plug C w σ).mp ((mem_symsInVal_iff σ (C.plug w)).mpr ht)
    apply hf; left
    refine ⟨x, vx, hx, (mem_symsInVal_iff σ vx).mp ?_⟩
    rw [hplug, mem_symsInVal_plug]
    exact hmem.imp id hsub
  | anonHole u C =>
    dsimp only [SymHole.read?] at hr; dsimp only [SymHole.write?] at hw
    cases hu : Ω.getAnon? u <;> simp only [hu] at hr hw <;> try contradiction
    rename_i vu
    cases hce : C.extract? vu <;> simp only [hce] at hr hw <;> try contradiction
    injection hr with hr_eq; subst hr_eq
    injection hw with hw_eq; subst hw_eq
    have hplug := SymValCtx.extract?_eq_some_iff.mp hce
    refine Ω.symFresh_setAnon hf ?_
    rw [Bool.eq_false_iff]; intro ht
    have hmem := (mem_symsInVal_plug C w σ).mp ((mem_symsInVal_iff σ (C.plug w)).mpr ht)
    apply hf; right; left
    refine ⟨u, vu, hu, (mem_symsInVal_iff σ vu).mp ?_⟩
    rw [hplug, mem_symsInVal_plug]
    exact hmem.imp id hsub

mutual
  /-- Computable `EvalPlaceExprRange` step indexed by `n : Nat` threading `nextSym`. -/
  def dagPrep_evalPlaceExprAtRange? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat) :
      Nat → SymId → SymState → MiniRust.LLBC.Reg.Place → Option (SymPlace × SymState × SymId)
    | 0, _, _, _ => none
    | _ + 1, nextSym, Ω, ⟨.Local x, _⟩ => some (.ofLocal x, Ω, nextSym)
    | _ + 1, nextSym, Ω, ⟨.Global gid _, _⟩ => some (.ofGlobal gid, Ω, nextSym)
    | n + 1, nextSym, Ω, ⟨.Projection base .Deref, _⟩ =>
      (dagPrep_evalPlaceExprAtRange? krate opaqueAdts aliasFuel (n + 1) nextSym Ω base).map
        fun (sp, Ω', s₁) => (sp.push .deref, Ω', s₁)
    | n + 1, nextSym, Ω, ⟨.Projection base (.Field vid? fid), _⟩ =>
      (dagPrep_evalPlaceExprAtRange? krate opaqueAdts aliasFuel (n + 1) nextSym Ω base).map
        fun (sp, Ω', s₁) => (sp.push (.field vid? fid), Ω', s₁)
    | n + 1, nextSym, Ω, ⟨.Projection base (.Index op fromEnd), _⟩ =>
      match dagPrep_evalPlaceExprAtRange? krate opaqueAdts aliasFuel (n + 1) nextSym Ω base with
      | none => none
      | some (sp, Ω₁, s_b) =>
        match dagPrep_evalOperandAtRange? krate opaqueAdts aliasFuel n s_b Ω₁ op with
        | some (v_idx, .scalar (.Integer (.Unsigned .Usize)), Ω₂, s₁) =>
          let idx? := match v_idx with | .int _ k => if 0 ≤ k then some k.toNat else none | _ => none
          some (sp.push (.index idx? fromEnd), Ω₂, s₁)
        | _ => none
    | n + 1, nextSym, Ω, ⟨.Projection base (.Subslice fromOp toOp fromEnd), _⟩ =>
      match dagPrep_evalPlaceExprAtRange? krate opaqueAdts aliasFuel (n + 1) nextSym Ω base with
      | none => none
      | some (sp, Ω₁, s_b) =>
        match dagPrep_evalOperandAtRange? krate opaqueAdts aliasFuel n s_b Ω₁ fromOp with
        | some (v_from, .scalar (.Integer (.Unsigned .Usize)), Ω₂, s_f) =>
          match dagPrep_evalOperandAtRange? krate opaqueAdts aliasFuel n s_f Ω₂ toOp with
          | some (v_to, .scalar (.Integer (.Unsigned .Usize)), Ω₃, s₁) =>
            let f? := match v_from with | .int _ k => if 0 ≤ k then some k.toNat else none | _ => none
            let t? := match v_to with | .int _ k => if 0 ≤ k then some k.toNat else none | _ => none
            some (sp.push (.subslice f? t? fromEnd), Ω₃, s₁)
          | _ => none
        | _ => none
    | n + 1, nextSym, Ω, ⟨.Projection base .PtrMetadata, _⟩ =>
      (dagPrep_evalPlaceExprAtRange? krate opaqueAdts aliasFuel (n + 1) nextSym Ω base).map
        fun (sp, Ω', s₁) => (sp.push .ptrMetadata, Ω', s₁)
    | _ + 1, _, _, ⟨.Projection _ (.Offset _ _), _⟩ => none
  termination_by n _ _ pl => (n, sizeOf pl)

  /-- Computable `EvalOperandRange` step indexed by `n : Nat` threading `nextSym`. -/
  def dagPrep_evalOperandAtRange? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat) :
      Nat → SymId → SymState → Operand → Option (SymVal × SymTy × SymState × SymId)
    | _, nextSym, Ω, .Const c =>
      match c.kind with
      | .Bool b =>
        match c.ty with
        | .Scalar .Bool => some (.bool b, .scalar .Bool, Ω, nextSym)
        | _ => none
      | .Integer iv =>
        match iv.ty with
        | .Unsigned uty =>
          if (UScalar.ofInt? 64 uty iv.value).isSome then
            some (.int (.Unsigned uty) iv.value, .scalar (.Integer (.Unsigned uty)), Ω, nextSym)
          else none
        | .Signed ity =>
          if (IScalar.ofInt? 64 ity iv.value).isSome then
            some (.int (.Signed ity) iv.value, .scalar (.Integer (.Signed ity)), Ω, nextSym)
          else none
      | .Char ch =>
        match c.ty with
        | .Scalar .Char => some (.char ch, .scalar .Char, Ω, nextSym)
        | _ => none
      | .FnDef fp => some (.fnDef fp.erase, .fnDef fp.erase [], Ω, nextSym)
      | .Adt none [] => some (.tuple [], .unit, Ω, nextSym)
      | _ => none
    | n, nextSym, Ω, .Copy pl =>
      match dagPrep_evalPlaceExprAtRange? krate opaqueAdts aliasFuel n nextSym Ω pl with
      | none => none
      | some (sp, Ω_pl, s_pl) =>
        if !dagPrep_checkPlaceBounds Ω_pl sp then none
        else match resolvePlaceRead? Ω_pl sp 16 with
        | none => none
        | some t =>
          if !t.isHoleTarget then none
          else match t.read? Ω_pl, placeSymTy? krate aliasFuel pl with
          | some v_raw, some τ =>
            let v := v_raw.stripLoans
            if semValMatchesErasedTy krate opaqueAdts v τ && τ.eqUpToRegions τ &&
               !v.hasLoans && !v.hasMutOrResBorrows && v.hasNoBot &&
               dagPrep_isAlwaysCopyable krate opaqueAdts aliasFuel τ 16 &&
               dagPrep_canEvalFn krate opaqueAdts Ω_pl aliasFuel 32 v τ then
              (dagPrep_refreshCopyVal? s_pl v).map fun (v_copy, _, s₁) => (v_copy, τ, Ω_pl, s₁)
            else none
          | _, _ => none
    | n, nextSym, Ω, .Move pl =>
      match dagPrep_evalPlaceExprAtRange? krate opaqueAdts aliasFuel n nextSym Ω pl with
      | none => none
      | some (sp, Ω_pl, s₁) =>
        if !dagPrep_checkPlaceBounds Ω_pl sp then none
        else match resolvePlace? Ω_pl sp 16 with
        | none => none
        | some h =>
          if !noAliasedBoxDerefPtr Ω_pl sp || h.insideLoanShr then none
          else match h.read? Ω_pl, placeSymTy? krate aliasFuel pl with
          | some v, some τ =>
            if !v.hasLoans && v.srHasNoBot && !v.hasIgnored && (boxDerefPtrPlacesInVal v).isEmpty &&
               semValMatchesErasedTy krate opaqueAdts v τ &&
               dagPrep_canEvalFn krate opaqueAdts Ω_pl aliasFuel 32 v τ then
              (h.write? Ω_pl (.bot τ)).map fun Ω' => (v, τ, Ω', s₁)
            else none
          | _, _ => none
  termination_by n _ _ op => (n, sizeOf op)
end

mutual
  private theorem dagPrep_evalPlaceExprAtRange?_staticLoans_eq {krate : Crate} {opaqueAdts : List TypeDeclId}
      {aliasFuel : Nat} :
      ∀ (n : Nat) (s₀ : SymId) (Ω : SymState) (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (Ω' : SymState) (s₁ : SymId),
        dagPrep_evalPlaceExprAtRange? krate opaqueAdts aliasFuel n s₀ Ω pl = some (sp, Ω', s₁) →
        StaticLoansMono Ω Ω'
    | 0, _, _, _, _, _, _, h => by simp [dagPrep_evalPlaceExprAtRange?] at h
    | n + 1, s₀, Ω, ⟨.Local x, _⟩, sp, Ω', s₁, h => by
      simp only [dagPrep_evalPlaceExprAtRange?, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩; exact StaticLoansMono.refl _
    | n + 1, s₀, Ω, ⟨.Global gid gs, _⟩, sp, Ω', s₁, h => by
      simp only [dagPrep_evalPlaceExprAtRange?, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩; exact StaticLoansMono.refl _
    | n + 1, s₀, Ω, ⟨.Projection base .Deref, _⟩, sp, Ω', s₁, h => by
      simp only [dagPrep_evalPlaceExprAtRange?, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨sp₀, Ω₀, s₀'⟩, hb, _, rfl, rfl⟩
      exact dagPrep_evalPlaceExprAtRange?_staticLoans_eq (n + 1) s₀ Ω base sp₀ Ω₀ s₀' hb
    | n + 1, s₀, Ω, ⟨.Projection base (.Field vid? fid), _⟩, sp, Ω', s₁, h => by
      simp only [dagPrep_evalPlaceExprAtRange?, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨sp₀, Ω₀, s₀'⟩, hb, _, rfl, rfl⟩
      exact dagPrep_evalPlaceExprAtRange?_staticLoans_eq (n + 1) s₀ Ω base sp₀ Ω₀ s₀' hb
    | n + 1, s₀, Ω, ⟨.Projection base .PtrMetadata, _⟩, sp, Ω', s₁, h => by
      simp only [dagPrep_evalPlaceExprAtRange?, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨sp₀, Ω₀, s₀'⟩, hb, _, rfl, rfl⟩
      exact dagPrep_evalPlaceExprAtRange?_staticLoans_eq (n + 1) s₀ Ω base sp₀ Ω₀ s₀' hb
    | n + 1, s₀, Ω, ⟨.Projection base (.Index op fromEnd), _⟩, sp, Ω', s₁, h => by
      rw [dagPrep_evalPlaceExprAtRange?] at h
      cases hb : dagPrep_evalPlaceExprAtRange? krate opaqueAdts aliasFuel (n + 1) s₀ Ω base with
      | none => rw [hb] at h; cases h
      | some p =>
        rcases p with ⟨sp₀, Ω₁, s_b⟩; rw [hb] at h; dsimp only at h
        cases ho : dagPrep_evalOperandAtRange? krate opaqueAdts aliasFuel n s_b Ω₁ op with
        | none => rw [ho] at h; cases h
        | some q =>
          rcases q with ⟨v_i, τ_i, Ω₂, s₁'⟩; rw [ho] at h
          cases τ_i with
          | scalar s =>
            cases s with
            | Integer it =>
              cases it with
              | Unsigned u =>
                cases u <;> simp only at h
                all_goals try contradiction
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨_, rfl, rfl⟩
                exact (dagPrep_evalPlaceExprAtRange?_staticLoans_eq (n + 1) s₀ Ω base sp₀ Ω₁ s_b hb).trans
                  (dagPrep_evalOperandAtRange?_staticLoans_eq n s_b Ω₁ op v_i _ Ω₂ s₁' ho)
              | Signed _ => cases h
            | _ => cases h
          | _ => cases h
    | n + 1, s₀, Ω, ⟨.Projection base (.Subslice fOp tOp fromEnd), _⟩, sp, Ω', s₁, h => by
      rw [dagPrep_evalPlaceExprAtRange?] at h
      cases hb : dagPrep_evalPlaceExprAtRange? krate opaqueAdts aliasFuel (n + 1) s₀ Ω base with
      | none => rw [hb] at h; cases h
      | some p =>
        rcases p with ⟨sp₀, Ω₁, s_b⟩; rw [hb] at h; dsimp only at h
        cases hf : dagPrep_evalOperandAtRange? krate opaqueAdts aliasFuel n s_b Ω₁ fOp with
        | none => rw [hf] at h; cases h
        | some q1 =>
          rcases q1 with ⟨vf, τf, Ω₂, s_f⟩; rw [hf] at h
          cases τf with
          | scalar sf =>
            cases sf with
            | Integer itf =>
              cases itf with
              | Unsigned uf =>
                cases uf <;> simp only at h
                all_goals try contradiction
                cases ht : dagPrep_evalOperandAtRange? krate opaqueAdts aliasFuel n s_f Ω₂ tOp with
                | none => rw [ht] at h; cases h
                | some q2 =>
                  rcases q2 with ⟨vt, τt, Ω₃, s₁'⟩; rw [ht] at h
                  cases τt with
                  | scalar st =>
                    cases st with
                    | Integer itt =>
                      cases itt with
                      | Unsigned ut =>
                        cases ut <;> simp only at h
                        all_goals try contradiction
                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨_, rfl, rfl⟩
                        exact ((dagPrep_evalPlaceExprAtRange?_staticLoans_eq (n + 1) s₀ Ω base sp₀ Ω₁ s_b hb).trans
                          (dagPrep_evalOperandAtRange?_staticLoans_eq n s_b Ω₁ fOp vf _ Ω₂ s_f hf)).trans
                          (dagPrep_evalOperandAtRange?_staticLoans_eq n s_f Ω₂ tOp vt _ Ω₃ s₁' ht)
                      | Signed _ => cases h
                    | _ => cases h
                  | _ => cases h
              | Signed _ => cases h
            | _ => cases h
          | _ => cases h
    | n + 1, _, _, ⟨.Projection _ (.Offset _ _), _⟩, _, _, _, h => by simp [dagPrep_evalPlaceExprAtRange?] at h
  termination_by n _ _ pl => (n, sizeOf pl)

  private theorem dagPrep_evalOperandAtRange?_staticLoans_eq {krate : Crate} {opaqueAdts : List TypeDeclId}
      {aliasFuel : Nat} :
      ∀ (n : Nat) (s₀ : SymId) (Ω : SymState) (op : Operand) (v : SymVal) (τ : SymTy) (Ω' : SymState) (s₁ : SymId),
        dagPrep_evalOperandAtRange? krate opaqueAdts aliasFuel n s₀ Ω op = some (v, τ, Ω', s₁) →
        StaticLoansMono Ω Ω'
    | _, s₀, Ω, .Const c, _, _, Ω', s₁, h => by
      rcases c with ⟨kd, ty⟩
      cases kd with
      | Bool _ =>
        cases ty with
        | Scalar sc =>
          cases sc <;> simp only [dagPrep_evalOperandAtRange?, Option.some.injEq, Prod.mk.injEq] at h <;> try contradiction
          rcases h with ⟨_, _, rfl, rfl⟩; exact StaticLoansMono.refl _
        | _ => simp [dagPrep_evalOperandAtRange?] at h
      | Integer iv =>
        rcases iv with ⟨ity, val⟩
        cases ity <;> rw [dagPrep_evalOperandAtRange?] at h <;> dsimp only at h <;>
          obtain ⟨_, h⟩ := dp_ite_some h <;>
          simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
          rcases h with ⟨_, _, rfl, rfl⟩ <;> exact StaticLoansMono.refl _
      | Char _ =>
        cases ty with
        | Scalar sc =>
          cases sc <;> simp only [dagPrep_evalOperandAtRange?, Option.some.injEq, Prod.mk.injEq] at h <;> try contradiction
          rcases h with ⟨_, _, rfl, rfl⟩; exact StaticLoansMono.refl _
        | _ => simp [dagPrep_evalOperandAtRange?] at h
      | FnDef _ =>
        simp only [dagPrep_evalOperandAtRange?, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, rfl, rfl⟩; exact StaticLoansMono.refl _
      | Adt var? args =>
        cases var? <;> cases args <;> simp only [dagPrep_evalOperandAtRange?, Option.some.injEq, Prod.mk.injEq] at h <;> try contradiction
        rcases h with ⟨_, _, rfl, rfl⟩; exact StaticLoansMono.refl _
      | _ => simp [dagPrep_evalOperandAtRange?] at h
    | n, s₀, Ω, .Copy pl, _, _, Ω', s₁, h => by
      rw [dagPrep_evalOperandAtRange?] at h
      cases hp : dagPrep_evalPlaceExprAtRange? krate opaqueAdts aliasFuel n s₀ Ω pl with
      | none => rw [hp] at h; cases h
      | some p =>
        rcases p with ⟨sp, Ω_pl, s_pl⟩; rw [hp] at h; dsimp only at h
        obtain ⟨_, h⟩ := dp_ite_none_some h
        cases hres : resolvePlaceRead? Ω_pl sp 16 <;> rw [hres] at h <;> try contradiction
        dsimp only at h; obtain ⟨_, h⟩ := dp_ite_none_some h
        cases hread : SymReadTarget.read? Ω_pl _ <;> cases hty : placeSymTy? krate aliasFuel pl <;>
          rw [hread, hty] at h <;> try contradiction
        dsimp only at h; obtain ⟨_, h⟩ := dp_ite_some h
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        rcases h with ⟨_, _, _, rfl, rfl, rfl⟩
        exact dagPrep_evalPlaceExprAtRange?_staticLoans_eq n s₀ Ω pl sp Ω_pl s_pl hp
    | n, s₀, Ω, .Move pl, _, _, Ω', s₁, h => by
      rw [dagPrep_evalOperandAtRange?] at h
      cases hp : dagPrep_evalPlaceExprAtRange? krate opaqueAdts aliasFuel n s₀ Ω pl with
      | none => rw [hp] at h; cases h
      | some p =>
        rcases p with ⟨sp, Ω_pl, s_pl⟩; rw [hp] at h; dsimp only at h
        obtain ⟨_, h⟩ := dp_ite_none_some h
        cases hres : resolvePlace? Ω_pl sp 16 with
        | none => rw [hres] at h; cases h
        | some hHole =>
          rw [hres] at h; dsimp only at h; obtain ⟨_, h⟩ := dp_ite_none_some h
          cases hread : hHole.read? Ω_pl <;> cases hty : placeSymTy? krate aliasFuel pl <;>
            rw [hread, hty] at h <;> try contradiction
          dsimp only at h; obtain ⟨_, h⟩ := dp_ite_some h
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          rcases h with ⟨Ωw, hw, _, _, rfl, rfl⟩
          exact (dagPrep_evalPlaceExprAtRange?_staticLoans_eq n s₀ Ω pl sp Ω_pl s_pl hp).trans
            (staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw))
  termination_by n _ _ op => (n, sizeOf op)
end

mutual
  private theorem dagPrep_evalPlaceExprAtRange?_sound {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      {sglob : StaticGlobalSig Eff krate fd ctx} :
      ∀ (n : Nat) (s₀ : SymId) (Ω : SymState) (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (Ω' : SymState) (s₁ : SymId),
        StaticGlobalSigValid Ω sglob →
        (∀ σ, s₀ ≤ σ → Ω.SymFresh σ) →
        dagPrep_evalPlaceExprAtRange? krate opaqueAdts ctx.aliasFuel n s₀ Ω pl = some (sp, Ω', s₁) →
        s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
        ∃ it, EvalPlaceExprAtRange krate ctx sglob opaqueAdts n s₀ s₁ Ω pl sp Ω' it
    | 0, _, _, _, _, _, _, _, _, h => by simp [dagPrep_evalPlaceExprAtRange?] at h
    | n + 1, s₀, Ω, ⟨.Local x, ty⟩, sp, Ω', s₁, _, hfr, h => by
      simp only [dagPrep_evalPlaceExprAtRange?, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨Nat.le_refl _, hfr, _, .local (Nat.le_refl _) Ω x ty⟩
    | n + 1, s₀, Ω, ⟨.Global gid gs, ty⟩, sp, Ω', s₁, _, hfr, h => by
      simp only [dagPrep_evalPlaceExprAtRange?, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨Nat.le_refl _, hfr, _, .global (Nat.le_refl _) Ω gid gs ty⟩
    | n + 1, s₀, Ω, ⟨.Projection base .Deref, ty⟩, sp, Ω', s₁, hsglob, hfr, h => by
      simp only [dagPrep_evalPlaceExprAtRange?, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨sp₀, Ω₀, s₀'⟩, hb, rfl, rfl, rfl⟩
      obtain ⟨hle, hfr', it, hit⟩ := dagPrep_evalPlaceExprAtRange?_sound ctx (n + 1) s₀ Ω base sp₀ Ω₀ s₀' hsglob hfr hb
      exact ⟨hle, hfr', _, .deref base ty sp₀ it hit⟩
    | n + 1, s₀, Ω, ⟨.Projection base (.Field vid? fid), ty⟩, sp, Ω', s₁, hsglob, hfr, h => by
      simp only [dagPrep_evalPlaceExprAtRange?, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨sp₀, Ω₀, s₀'⟩, hb, rfl, rfl, rfl⟩
      obtain ⟨hle, hfr', it, hit⟩ := dagPrep_evalPlaceExprAtRange?_sound ctx (n + 1) s₀ Ω base sp₀ Ω₀ s₀' hsglob hfr hb
      exact ⟨hle, hfr', _, .field base vid? fid ty sp₀ it hit⟩
    | n + 1, s₀, Ω, ⟨.Projection base .PtrMetadata, ty⟩, sp, Ω', s₁, hsglob, hfr, h => by
      simp only [dagPrep_evalPlaceExprAtRange?, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨sp₀, Ω₀, s₀'⟩, hb, rfl, rfl, rfl⟩
      obtain ⟨hle, hfr', it, hit⟩ := dagPrep_evalPlaceExprAtRange?_sound ctx (n + 1) s₀ Ω base sp₀ Ω₀ s₀' hsglob hfr hb
      exact ⟨hle, hfr', _, .ptrMetadata base ty sp₀ it hit⟩
    | n + 1, s₀, Ω, ⟨.Projection base (.Index op fromEnd), ty⟩, sp, Ω', s₁, hsglob, hfr, h => by
      rw [dagPrep_evalPlaceExprAtRange?] at h
      cases hb : dagPrep_evalPlaceExprAtRange? krate opaqueAdts ctx.aliasFuel (n + 1) s₀ Ω base with
      | none => rw [hb] at h; cases h
      | some p =>
        rcases p with ⟨sp₀, Ω₁, s_b⟩; rw [hb] at h; dsimp only at h
        cases ho : dagPrep_evalOperandAtRange? krate opaqueAdts ctx.aliasFuel n s_b Ω₁ op with
        | none => rw [ho] at h; cases h
        | some q =>
          rcases q with ⟨v_i, τ_i, Ω₂, s₁'⟩; rw [ho] at h
          cases τ_i with
          | scalar s =>
            cases s with
            | Integer it =>
              cases it with
              | Unsigned u =>
                cases u <;> simp only at h
                all_goals try contradiction
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                have hs₁ := StaticGlobalSigValid.mono hsglob
                  (dagPrep_evalPlaceExprAtRange?_staticLoans_eq (n + 1) s₀ Ω base sp₀ Ω₁ s_b hb)
                obtain ⟨hle_b, hfr_b, itb, hitb⟩ :=
                  dagPrep_evalPlaceExprAtRange?_sound ctx (n + 1) s₀ Ω base sp₀ Ω₁ s_b hsglob hfr hb
                obtain ⟨hle_o, hfr_o, ito, hito⟩ :=
                  dagPrep_evalOperandAtRange?_sound ctx n s_b Ω₁ op v_i _ Ω₂ s₁' hs₁ hfr_b ho
                exact ⟨Nat.le_trans hle_b hle_o, hfr_o, _, .index hitb hito (by cases v_i <;> rfl)⟩
              | Signed _ => cases h
            | _ => cases h
          | _ => cases h
    | n + 1, s₀, Ω, ⟨.Projection base (.Subslice fOp tOp fromEnd), ty⟩, sp, Ω', s₁, hsglob, hfr, h => by
      rw [dagPrep_evalPlaceExprAtRange?] at h
      cases hb : dagPrep_evalPlaceExprAtRange? krate opaqueAdts ctx.aliasFuel (n + 1) s₀ Ω base with
      | none => rw [hb] at h; cases h
      | some p =>
        rcases p with ⟨sp₀, Ω₁, s_b⟩; rw [hb] at h; dsimp only at h
        cases hf : dagPrep_evalOperandAtRange? krate opaqueAdts ctx.aliasFuel n s_b Ω₁ fOp with
        | none => rw [hf] at h; cases h
        | some q1 =>
          rcases q1 with ⟨vf, τf, Ω₂, s_f⟩; rw [hf] at h
          cases τf with
          | scalar sf =>
            cases sf with
            | Integer itf =>
              cases itf with
              | Unsigned uf =>
                cases uf <;> simp only at h
                all_goals try contradiction
                cases ht : dagPrep_evalOperandAtRange? krate opaqueAdts ctx.aliasFuel n s_f Ω₂ tOp with
                | none => rw [ht] at h; cases h
                | some q2 =>
                  rcases q2 with ⟨vt, τt, Ω₃, s₁'⟩; rw [ht] at h
                  cases τt with
                  | scalar st =>
                    cases st with
                    | Integer itt =>
                      cases itt with
                      | Unsigned ut =>
                        cases ut <;> simp only at h
                        all_goals try contradiction
                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl, rfl⟩
                        have hs₁ := StaticGlobalSigValid.mono hsglob
                          (dagPrep_evalPlaceExprAtRange?_staticLoans_eq (n + 1) s₀ Ω base sp₀ Ω₁ s_b hb)
                        have hs₂ := StaticGlobalSigValid.mono hs₁
                          (dagPrep_evalOperandAtRange?_staticLoans_eq n s_b Ω₁ fOp vf _ Ω₂ s_f hf)
                        obtain ⟨hle_b, hfr_b, itb, hitb⟩ :=
                          dagPrep_evalPlaceExprAtRange?_sound ctx (n + 1) s₀ Ω base sp₀ Ω₁ s_b hsglob hfr hb
                        obtain ⟨hle_f, hfr_f, itf, hitf⟩ :=
                          dagPrep_evalOperandAtRange?_sound ctx n s_b Ω₁ fOp vf _ Ω₂ s_f hs₁ hfr_b hf
                        obtain ⟨hle_t, hfr_t, itt, hitt⟩ :=
                          dagPrep_evalOperandAtRange?_sound ctx n s_f Ω₂ tOp vt _ Ω₃ s₁' hs₂ hfr_f ht
                        exact ⟨Nat.le_trans hle_b (Nat.le_trans hle_f hle_t), hfr_t, _,
                          .subslice hitb hitf hitt (by cases vf <;> rfl) (by cases vt <;> rfl)⟩
                      | Signed _ => cases h
                    | _ => cases h
                  | _ => cases h
              | Signed _ => cases h
            | _ => cases h
          | _ => cases h
    | n + 1, _, _, ⟨.Projection _ (.Offset _ _), _⟩, _, _, _, _, _, h => by
      simp [dagPrep_evalPlaceExprAtRange?] at h
  termination_by n _ _ pl => (n, sizeOf pl)

  private theorem dagPrep_evalOperandAtRange?_sound {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      {sglob : StaticGlobalSig Eff krate fd ctx} :
      ∀ (n : Nat) (s₀ : SymId) (Ω : SymState) (op : Operand) (v : SymVal) (τ : SymTy) (Ω' : SymState) (s₁ : SymId),
        StaticGlobalSigValid Ω sglob →
        (∀ σ, s₀ ≤ σ → Ω.SymFresh σ) →
        dagPrep_evalOperandAtRange? krate opaqueAdts ctx.aliasFuel n s₀ Ω op = some (v, τ, Ω', s₁) →
        s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
        ∃ it, EvalOperandAtRange krate opaqueAdts ctx sglob n s₀ s₁ Ω op v τ Ω' it
    | _, s₀, Ω, .Const c, _, _, _, _, _, hfr, h => by
      rcases c with ⟨kd, ty⟩
      cases kd with
      | Bool b =>
        cases ty with
        | Scalar sc =>
          cases sc <;> simp only [dagPrep_evalOperandAtRange?, Option.some.injEq, Prod.mk.injEq] at h <;> try contradiction
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨Nat.le_refl _, hfr, _, .constBool (Nat.le_refl _) b (.Scalar .Bool) rfl⟩
        | _ => simp [dagPrep_evalOperandAtRange?] at h
      | Integer iv =>
        rcases iv with ⟨ity, val⟩
        cases ity with
        | Unsigned uty =>
          rw [dagPrep_evalOperandAtRange?] at h; dsimp only at h
          obtain ⟨his, h⟩ := dp_ite_some h
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp his
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨Nat.le_refl _, hfr, _, .constUInt (Nat.le_refl _) uty val ty u hu⟩
        | Signed ity =>
          rw [dagPrep_evalOperandAtRange?] at h; dsimp only at h
          obtain ⟨his, h⟩ := dp_ite_some h
          obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp his
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨Nat.le_refl _, hfr, _, .constSInt (Nat.le_refl _) ity val ty i hi⟩
      | Char ch =>
        cases ty with
        | Scalar sc =>
          cases sc <;> simp only [dagPrep_evalOperandAtRange?, Option.some.injEq, Prod.mk.injEq] at h <;> try contradiction
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨Nat.le_refl _, hfr, _, .constChar (Nat.le_refl _) ch (.Scalar .Char) rfl⟩
        | _ => simp [dagPrep_evalOperandAtRange?] at h
      | FnDef fp =>
        simp only [dagPrep_evalOperandAtRange?, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨Nat.le_refl _, hfr, _, .constFn (Nat.le_refl _) fp ty [] (ctx.carrier_fnDef fp.erase [])⟩
      | Adt var? args =>
        cases var? <;> cases args <;> simp only [dagPrep_evalOperandAtRange?, Option.some.injEq, Prod.mk.injEq] at h <;> try contradiction
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨Nat.le_refl _, hfr, _, .constUnit (Nat.le_refl _) ty⟩
      | _ => simp [dagPrep_evalOperandAtRange?] at h
    | n, s₀, Ω, .Copy pl, v, τ, Ω', s₁, hsglob, hfr, h => by
      rw [dagPrep_evalOperandAtRange?] at h
      cases hp : dagPrep_evalPlaceExprAtRange? krate opaqueAdts ctx.aliasFuel n s₀ Ω pl with
      | none => rw [hp] at h; cases h
      | some p =>
        rcases p with ⟨sp, Ω_pl, s_pl⟩; rw [hp] at h; dsimp only at h
        obtain ⟨hbnd, h⟩ := dp_ite_none_some h
        have hbndT : dagPrep_checkPlaceBounds Ω_pl sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω_pl sp <;> simp_all
        cases hres : resolvePlaceRead? Ω_pl sp 16 with
        | none => rw [hres] at h; cases h
        | some t =>
          rw [hres] at h; dsimp only at h
          obtain ⟨ht, h⟩ := dp_ite_none_some h
          have htT : t.isHoleTarget = true := by cases htc : t.isHoleTarget <;> simp_all
          cases hread : t.read? Ω_pl with
          | none => rw [hread] at h; cases h
          | some v_raw =>
            cases hty : placeSymTy? krate ctx.aliasFuel pl with
            | none => rw [hread, hty] at h; cases h
            | some τ₀ =>
              rw [hread, hty] at h; dsimp only at h
              obtain ⟨hcond, h⟩ := dp_ite_some h
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
              rcases hcond with ⟨⟨⟨⟨⟨⟨htym, heqR⟩, hnl⟩, hnm⟩, hnb⟩, hcp⟩, hcan⟩
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
              rcases h with ⟨⟨v_c, ns, n'⟩, href, rfl, rfl, rfl, rfl⟩
              have hs₁ := StaticGlobalSigValid.mono hsglob
                (dagPrep_evalPlaceExprAtRange?_staticLoans_eq n s₀ Ω pl sp Ω_pl s_pl hp)
              have hval := evalSymValFn?_spec hs₁ hcan
              obtain ⟨hle_pl, hfr_pl, itp, hitp⟩ :=
                dagPrep_evalPlaceExprAtRange?_sound ctx n s₀ Ω pl sp Ω_pl s_pl hsglob hfr hp
              obtain ⟨hle_rf, _, hrf⟩ := dagPrep_refreshCopyVal?_spec ctx v_raw.stripLoans v_c s_pl n' ns hfr_pl href
              exact ⟨Nat.le_trans hle_pl hle_rf, fun σ hle => hfr_pl σ (Nat.le_trans hle_rf hle), _,
                .copy (fun env => evalSymValFn? krate opaqueAdts ctx Ω_pl env.vals 32 v_raw.stripLoans τ₀)
                  hitp (dagPrep_checkPlaceBounds_sound hbndT) (resolvePlaceRead?_sound hres)
                  (.hole htT hread rfl htym) ⟨τ₀, hty, heqR⟩ hnl hnm hnb
                  (dagPrep_isAlwaysCopyable_sound ctx 16 τ₀ hcp) hrf (fun env a => hval env.vals a)⟩
    | n, s₀, Ω, .Move pl, v, τ, Ω', s₁, hsglob, hfr, h => by
      rw [dagPrep_evalOperandAtRange?] at h
      cases hp : dagPrep_evalPlaceExprAtRange? krate opaqueAdts ctx.aliasFuel n s₀ Ω pl with
      | none => rw [hp] at h; cases h
      | some p =>
        rcases p with ⟨sp, Ω_pl, s_pl⟩; rw [hp] at h; dsimp only at h
        obtain ⟨hbnd, h⟩ := dp_ite_none_some h
        have hbndT : dagPrep_checkPlaceBounds Ω_pl sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω_pl sp <;> simp_all
        cases hres : resolvePlace? Ω_pl sp 16 with
        | none => rw [hres] at h; cases h
        | some hHole =>
          rw [hres] at h; dsimp only at h
          obtain ⟨hal, h⟩ := dp_ite_none_some h
          have hal' : noAliasedBoxDerefPtr Ω_pl sp = true ∧ hHole.insideLoanShr = false := by
            cases h1 : noAliasedBoxDerefPtr Ω_pl sp <;> cases h2 : hHole.insideLoanShr <;> simp_all
          cases hread : hHole.read? Ω_pl with
          | none => rw [hread] at h; cases h
          | some v₀ =>
            cases hty : placeSymTy? krate ctx.aliasFuel pl with
            | none => rw [hread, hty] at h; cases h
            | some τ₀ =>
              rw [hread, hty] at h; dsimp only at h
              obtain ⟨hcond, h⟩ := dp_ite_some h
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
              rcases hcond with ⟨⟨⟨⟨⟨hnl, hnb⟩, hni⟩, hnbp⟩, htym⟩, hcan⟩
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
              rcases h with ⟨Ωw, hw, rfl, rfl, rfl, rfl⟩
              have hs₁ := StaticGlobalSigValid.mono hsglob
                (dagPrep_evalPlaceExprAtRange?_staticLoans_eq n s₀ Ω pl sp Ω_pl s_pl hp)
              have hval := evalSymValFn?_spec hs₁ hcan
              obtain ⟨hle_pl, hfr_pl, itp, hitp⟩ :=
                dagPrep_evalPlaceExprAtRange?_sound ctx n s₀ Ω pl sp Ω_pl s_pl hsglob hfr hp
              exact ⟨hle_pl, fun σ hle => symHole_write?_symFresh_of_sub hread hw
                  (fun hm => by simp [symsInVal, collectInVal] at hm) (hfr_pl σ hle), _,
                .move (fun env => evalSymValFn? krate opaqueAdts ctx Ω_pl env.vals 32 v₀ τ₀)
                  hitp (dagPrep_checkPlaceBounds_sound hbndT) (resolvePlace?_sound hres)
                  hal'.1 hal'.2 hread hnl hnb hni hnbp hty htym hw (fun env a => hval env.vals a)⟩
  termination_by n _ _ op => (n, sizeOf op)
end

def dagPrep_evalPlaceExprRange? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (nextSym : SymId) (Ω : SymState) (pl : MiniRust.LLBC.Reg.Place) : Option (SymPlace × SymState × SymId) :=
  dagPrep_evalPlaceExprAtRange? krate opaqueAdts aliasFuel 16 nextSym Ω pl

def dagPrep_evalOperandRange? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (nextSym : SymId) (Ω : SymState) (op : Operand) : Option (SymVal × SymTy × SymState × SymId) :=
  dagPrep_evalOperandAtRange? krate opaqueAdts aliasFuel 16 nextSym Ω op

def dagPrep_evalPlaceExpr? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (pl : MiniRust.LLBC.Reg.Place) : Option (SymPlace × SymState) :=
  (dagPrep_evalPlaceExprRange? krate opaqueAdts aliasFuel Ω.freshSym Ω pl).map fun (sp, Ω', _) => (sp, Ω')

def dagPrep_evalOperand? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (op : Operand) : Option (SymVal × SymTy × SymState) :=
  (dagPrep_evalOperandRange? krate opaqueAdts aliasFuel Ω.freshSym Ω op).map fun (v, τ, Ω', _) => (v, τ, Ω')

theorem dagPrep_evalPlaceExprRange?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {Ω' : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hfr : ∀ σ, s₀ ≤ σ → Ω.SymFresh σ)
    (h : dagPrep_evalPlaceExprRange? krate opaqueAdts ctx.aliasFuel s₀ Ω pl = some (sp, Ω', s₁)) :
    StaticLoansMono Ω Ω' ∧ s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
    ∃ it, EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω' it := by
  obtain ⟨hle, hfr', it, hit⟩ := dagPrep_evalPlaceExprAtRange?_sound ctx 16 s₀ Ω pl sp Ω' s₁ hsglob hfr h
  exact ⟨dagPrep_evalPlaceExprAtRange?_staticLoans_eq 16 s₀ Ω pl sp Ω' s₁ h, hle, hfr', it, 16, hit⟩

theorem dagPrep_evalOperandRange?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω : SymState} {op : Operand} {v : SymVal} {τ : SymTy} {Ω' : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hfr : ∀ σ, s₀ ≤ σ → Ω.SymFresh σ)
    (h : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω op = some (v, τ, Ω', s₁)) :
    StaticLoansMono Ω Ω' ∧ s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
    ∃ it, EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op v τ Ω' it := by
  obtain ⟨hle, hfr', it, hit⟩ := dagPrep_evalOperandAtRange?_sound ctx 16 s₀ Ω op v τ Ω' s₁ hsglob hfr h
  exact ⟨dagPrep_evalOperandAtRange?_staticLoans_eq 16 s₀ Ω op v τ Ω' s₁ h, hle, hfr', it, 16, hit⟩

theorem dagPrep_evalPlaceExpr?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {Ω' : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω pl = some (sp, Ω')) :
    StaticLoansMono Ω Ω' ∧ ∃ it, EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω' it := by
  simp only [dagPrep_evalPlaceExpr?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨sp', Ω'', s₁⟩, h', rfl, rfl⟩
  have hfr : ∀ σ, Ω.freshSym ≤ σ → Ω.SymFresh σ := fun σ hle hcon =>
    not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le hle) ((mem_allSyms_iff_containsSym Ω σ).mpr hcon)
  obtain ⟨hm, _, _, it, hit⟩ := dagPrep_evalPlaceExprRange?_sound ctx hsglob hfr h'
  exact ⟨hm, it, Ω.freshSym, s₁, Nat.le_refl _, hit⟩

theorem dagPrep_evalOperand?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {op : Operand} {v : SymVal} {τ : SymTy} {Ω' : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω op = some (v, τ, Ω')) :
    StaticLoansMono Ω Ω' ∧ ∃ it, EvalOperand krate opaqueAdts ctx sglob Ω op v τ Ω' it := by
  simp only [dagPrep_evalOperand?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨v', τ', Ω'', s₁⟩, h', rfl, rfl, rfl⟩
  have hfr : ∀ σ, Ω.freshSym ≤ σ → Ω.SymFresh σ := fun σ hle hcon =>
    not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le hle) ((mem_allSyms_iff_containsSym Ω σ).mpr hcon)
  obtain ⟨hm, _, _, it, hit⟩ := dagPrep_evalOperandRange?_sound ctx hsglob hfr h'
  exact ⟨hm, it, Ω.freshSym, s₁, Nat.le_refl _, hit⟩

/-- Evaluate a list of `Operand`s against expected types `τs` left-to-right threading `nextSym`. -/
def dagPrep_evalOperandsRange? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat) :
    SymId → SymState → List Operand → List SymTy → Option (List SymVal × SymState × SymId)
  | nextSym, Ω, [], [] => some ([], Ω, nextSym)
  | nextSym, Ω, op :: ops, τ :: τs =>
    match dagPrep_evalOperandRange? krate opaqueAdts aliasFuel nextSym Ω op with
    | some (v, τ', Ω₁, s₁) =>
      if τ'.eqUpToRegions τ && τ'.eqUpToErasedRegions τ then
        (dagPrep_evalOperandsRange? krate opaqueAdts aliasFuel s₁ Ω₁ ops τs).map fun (vs, Ω₂, s₂) => (v :: vs, Ω₂, s₂)
      else none
    | none => none
  | _, _, _, _ => none

def dagPrep_evalOperands? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (ops : List Operand) (τs : List SymTy) : Option (List SymVal × SymState) :=
  (dagPrep_evalOperandsRange? krate opaqueAdts aliasFuel Ω.freshSym Ω ops τs).map fun (vs, Ω', _) => (vs, Ω')

theorem dagPrep_evalOperandsRange?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx} :
    ∀ (ops : List Operand) (τs : List SymTy) (s₀ s₁ : SymId) (Ω Ω' : SymState) (vs : List SymVal),
      StaticGlobalSigValid Ω sglob →
      (∀ σ, s₀ ≤ σ → Ω.SymFresh σ) →
      dagPrep_evalOperandsRange? krate opaqueAdts ctx.aliasFuel s₀ Ω ops τs = some (vs, Ω', s₁) →
      StaticLoansMono Ω Ω' ∧ s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
      ∃ it, EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs τs Ω' it
  | [], [], s₀, s₁, Ω, Ω', vs, _, hfr, h => by
    simp only [dagPrep_evalOperandsRange?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨StaticLoansMono.refl _, Nat.le_refl _, hfr, _, .nil (Nat.le_refl _) Ω⟩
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
      obtain ⟨hm, hle, hfr', it, hev⟩ := dagPrep_evalOperandRange?_sound ctx hsglob hfr ho
      exact ⟨hm, hle, hfr', _, .single hev heq.1
        (ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq heq.2))⟩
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
      obtain ⟨hm₁, hle₁, hfr₁, it₁, hev₁⟩ := dagPrep_evalOperandRange?_sound ctx hsglob hfr ho
      obtain ⟨hm₂, hle₂, hfr₂, it₂, hev₂⟩ := dagPrep_evalOperandsRange?_sound ctx (op₂ :: ops) (τ₂ :: τs)
        s₁ s₂' Ω₁ Ω₂ vs' (StaticGlobalSigValid.mono hsglob hm₁) hfr₁ hrest
      cases vs' with
      | nil => cases hev₂
      | cons v₂ vs =>
        exact ⟨hm₁.trans hm₂, Nat.le_trans hle₁ hle₂, hfr₂, _, .cons hev₁ hev₂ heq.1
          (ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq heq.2))⟩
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

theorem dagPrep_evalOperands?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    (ops : List Operand) (τs : List SymTy) (Ω Ω' : SymState) (vs : List SymVal)
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : dagPrep_evalOperands? krate opaqueAdts ctx.aliasFuel Ω ops τs = some (vs, Ω')) :
    StaticLoansMono Ω Ω' ∧ ∃ it, EvalOperands krate opaqueAdts ctx sglob Ω ops vs τs Ω' it := by
  simp only [dagPrep_evalOperands?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨vs', Ω'', s₁⟩, h', rfl, rfl⟩
  have hfr : ∀ σ, Ω.freshSym ≤ σ → Ω.SymFresh σ := fun σ hle hcon =>
    not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le hle) ((mem_allSyms_iff_containsSym Ω σ).mpr hcon)
  obtain ⟨hm, _, _, it, hit⟩ := dagPrep_evalOperandsRange?_sound ctx ops τs Ω.freshSym s₁ Ω Ω'' vs' hsglob hfr h'
  exact ⟨hm, it, Ω.freshSym, s₁, Nat.le_refl _, hit⟩

def dagPrep_evalRefSharedReuse? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (Ω₁ : SymState) (sp : SymPlace) (pl : MiniRust.LLBC.Reg.Place)
    (destTy? : Option SymTy) : Option (SymVal × SymTy × SymState) :=
  let ρ := match destTy? with | some (.ref r _ .Shared) => r | _ => .erased
  match resolvePlaceRead? Ω₁ sp 16 with
  | some t =>
    if !t.isHoleTarget then none
    else match t.read? Ω₁, placeSymTy? krate aliasFuel pl with
    | some (.loanShr ℓ snap), some ty_pl =>
      let ty := match destTy? with | some (.ref _ t_d .Shared) => t_d | _ => ty_pl
      if ty.eqUpToRegions ty_pl && valMatchesErasedTy krate opaqueAdts snap ty &&
         dagPrep_canEvalFn krate opaqueAdts Ω₁ aliasFuel 32 snap ty then
        some (.borrowShr ℓ ty, .ref ρ ty .Shared, Ω₁)
      else none
    | _, _ => none
  | none => none

def dagPrep_evalRefSharedAlloc? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (Ω₁ : SymState) (sp : SymPlace) (pl : MiniRust.LLBC.Reg.Place)
    (destTy? : Option SymTy) : Option (SymVal × SymTy × SymState) :=
  let ρ := match destTy? with | some (.ref r _ .Shared) => r | _ => .erased
  match resolvePlace? Ω₁ sp 16 with
  | none => none
  | some h =>
    if !noAliasedBoxDerefPtr Ω₁ sp || !h.hasPhysicalPlace || h.insideLoanShr then none
    else match h.read? Ω₁, placeSymTy? krate aliasFuel pl with
    | some v, some ty_pl =>
      let ty := match destTy? with | some (.ref _ t_d .Shared) => t_d | _ => ty_pl
      if ty.eqUpToRegions ty_pl && semValMatchesErasedTy krate opaqueAdts v ty &&
         !v.isLoanShr && !v.hasLoans && v.srHasNoBot && !v.hasResBorrow &&
         !v.hasIgnored && v.hasNoSymB && (boxDerefPtrPlacesInVal v).isEmpty &&
         dagPrep_canEvalFn krate opaqueAdts Ω₁ aliasFuel 32 v ty then
        let ℓ := Ω₁.freshLoan
        (h.write? Ω₁ (.loanShr ℓ v)).map fun Ω' => (.borrowShr ℓ ty, .ref ρ ty .Shared, Ω')
      else none
    | _, _ => none

/-- Pure symbolic `Rvalue` evaluator mirroring `EvalRvalRange` over `[nextSym, nextSym')`. -/
def dagPrep_evalRvalRange? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (nextSym : SymId) (Ω : SymState) (rv : Rvalue) (destTy? : Option SymTy := none) :
    Option (SymVal × SymTy × SymState × SymId) :=
  match rv with
  | .Use op _ => dagPrep_evalOperandRange? krate opaqueAdts aliasFuel nextSym Ω op
  | .Ref pl .Shared =>
    match dagPrep_evalPlaceExprRange? krate opaqueAdts aliasFuel nextSym Ω pl with
    | none => none
    | some (sp, Ω₁, s₁) =>
      if !dagPrep_checkPlaceBounds Ω₁ sp then none
      else ((dagPrep_evalRefSharedReuse? krate opaqueAdts aliasFuel Ω₁ sp pl destTy?).orElse fun _ =>
        dagPrep_evalRefSharedAlloc? krate opaqueAdts aliasFuel Ω₁ sp pl destTy?).map
        fun (v, τ, Ω') => (v, τ, Ω', s₁)
  | .Ref pl .Mut | .Ref pl .UniqueImmutable =>
    let ρ := match destTy? with | some (.ref r _ .Mut) => r | _ => .erased
    match dagPrep_evalPlaceExprRange? krate opaqueAdts aliasFuel nextSym Ω pl with
    | none => none
    | some (sp, Ω₁, s₁) =>
      if !dagPrep_checkPlaceBounds Ω₁ sp then none
      else match resolvePlace? Ω₁ sp 16 with
      | none => none
      | some h =>
        if !noAliasedBoxDerefPtr Ω₁ sp || !h.hasPhysicalPlace || h.insideLoanShr then none
        else match h.read? Ω₁, placeSymTy? krate aliasFuel pl with
        | some v, some ty_pl =>
          let ty := match destTy? with | some (.ref _ t_d .Mut) => t_d | _ => ty_pl
          if ty.eqUpToRegions ty_pl && semValMatchesErasedTy krate opaqueAdts v ty &&
             !v.hasLoans && v.srHasNoBot && !v.hasResBorrow && !v.hasIgnored &&
             (boxDerefPtrPlacesInVal v).isEmpty &&
             dagPrep_canEvalFn krate opaqueAdts Ω₁ aliasFuel 32 v ty then
            let ℓ := Ω₁.freshLoan
            (h.write? Ω₁ (.loanMut ℓ ty)).map fun Ω' => (.borrowMut ℓ v, .ref ρ ty .Mut, Ω', s₁)
          else none
        | _, _ => none
  | .Ref pl .TwoPhaseMut =>
    let ρ := match destTy? with | some (.ref r _ .Mut) => r | _ => .erased
    match dagPrep_evalPlaceExprRange? krate opaqueAdts aliasFuel nextSym Ω pl with
    | none => none
    | some (sp, Ω₁, s₁) =>
      if !dagPrep_checkPlaceBounds Ω₁ sp then none
      else match resolvePlace? Ω₁ sp 16 with
      | none => none
      | some h =>
        if !noAliasedBoxDerefPtr Ω₁ sp || !h.hasPhysicalPlace || h.insideLoanShr then none
        else match h.read? Ω₁, placeSymTy? krate aliasFuel pl with
        | some v, some ty_pl =>
          let ty := match destTy? with | some (.ref _ t_d .Mut) => t_d | _ => ty_pl
          if ty.eqUpToRegions ty_pl && semValMatchesErasedTy krate opaqueAdts v ty &&
             !v.isLoanShr && !v.hasLoans && v.srHasNoBot && !v.hasResBorrow && !v.hasIgnored &&
             (boxDerefPtrPlacesInVal v).isEmpty &&
             dagPrep_canEvalFn krate opaqueAdts Ω₁ aliasFuel 32 v ty then
            let ℓ := Ω₁.freshLoan
            (h.write? Ω₁ (.loanShr ℓ v)).map fun Ω' => (.borrowRes ℓ ty, .ref ρ ty .Mut, Ω', s₁)
          else none
        | _, _ => none
  | .Ref pl .Shallow | .Ref pl .Fake =>
    match dagPrep_evalPlaceExprRange? krate opaqueAdts aliasFuel nextSym Ω pl with
    | none => none
    | some (sp, Ω₁, s₁) =>
      if !dagPrep_checkPlaceBounds Ω₁ sp then none
      else match resolvePlaceRead? Ω₁ sp 16 with
      | none => none
      | some t =>
        if !t.isHoleTarget then none
        else match t.read? Ω₁, placeSymTy? krate aliasFuel pl with
        | some v_raw, some ty_pl =>
          let v := v_raw.stripLoans
          let ty := match destTy? with | some (.ref _ t_d .Shared) => t_d | _ => ty_pl
          if ty.eqUpToRegions ty_pl && semValMatchesErasedTy krate opaqueAdts v ty && v.srHasNoBot &&
             dagPrep_canEvalFn krate opaqueAdts Ω₁ aliasFuel 32 v ty then
            some (.borrowFake ty, .ref .erased ty .Shared, Ω₁, s₁)
          else none
        | _, _ => none
  | .UnaryOp (.Cast kind) op =>
    match extractBoxPlaceAndTy? krate aliasFuel op with
    | some (_, boxSp, innerTy) =>
      let rk? : Option RefKind := match kind with
        | .Other "BoxDerefTransmute" => match destTy? with | some (.rawPtr _ rk) => some rk | _ => some .Mut
        | .Transmute t =>
          match (SymTy.ofLLBCTy? krate aliasFuel t 0).map (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
          | some (.rawPtr innerTy' rk) => if innerTy' == innerTy then some rk else none
          | _ => none
        | _ => none
      match rk? with
      | some rk =>
        if !dagPrep_checkPlaceBounds Ω boxSp then none
        else match resolvePlace? Ω boxSp 16 with
        | some h_box =>
          match h_box.read? Ω with
          | some (.box _) => some (.boxDerefPtr boxSp innerTy, .rawPtr innerTy rk, Ω, nextSym)
          | _ => none
        | none => none
      | none => none
    | none =>
      match kind with
      | .Unsize _ _ _ =>
        match dagPrep_evalOperandRange? krate opaqueAdts aliasFuel nextSym Ω op with
        | some (.borrowShr ℓ (.array elemTy len), .ref ρ (.array elemTy' len') .Shared, Ω₁, s₁) =>
          if elemTy == elemTy' && len == len' && !elemTy.hasBorrows && Ω₁.hasLoanShrArray ℓ len then
            some (.borrowShr ℓ (.slice elemTy), .ref ρ (.slice elemTy) .Shared, Ω₁, s₁)
          else none
        | some (.borrowMut ℓ (.array elemTy es), .ref ρ (.array elemTy' len) .Mut, Ω₁, s₁) =>
          if elemTy == elemTy' && !elemTy.hasBorrows && Ω₁.hasLoanMutArray ℓ len then
            some (.borrowMut ℓ (.slice elemTy es), .ref ρ (.slice elemTy) .Mut, Ω₁, s₁)
          else none
        | some (.borrowRes ℓ (.array elemTy len), .ref ρ (.array elemTy' len') .Mut, Ω₁, s₁) =>
          if elemTy == elemTy' && len == len' && !elemTy.hasBorrows && Ω₁.hasLoanShrArray ℓ len then
            some (.borrowRes ℓ (.slice elemTy), .ref ρ (.slice elemTy) .Mut, Ω₁, s₁)
          else none
        | _ => none
      | .Scalar s_out =>
        match dagPrep_evalOperandRange? krate opaqueAdts aliasFuel nextSym Ω op with
        | some (_, .scalar _, Ω₁, s_op) => some (.sym s_op (.scalar s_out), .scalar s_out, Ω₁, s_op + 1)
        | _ => none
      | _ => none
  | .UnaryOp unop op =>
    match dagPrep_evalOperandRange? krate opaqueAdts aliasFuel nextSym Ω op with
    | some (_, .scalar s_in, Ω₁, s_op) =>
      match unop with
      | .Not | .Neg _ => some (.sym s_op (.scalar s_in), .scalar s_in, Ω₁, s_op + 1)
      | _ => none
    | _ => none
  | .BinaryOp binop lhs rhs =>
    if binop == .Offset then none
    else if binop == .AddChecked || binop == .SubChecked || binop == .MulChecked then
      match dagPrep_evalOperandRange? krate opaqueAdts aliasFuel nextSym Ω lhs with
      | some (_, .scalar (.Integer ity), Ω₁, s_l) =>
        match dagPrep_evalOperandRange? krate opaqueAdts aliasFuel s_l Ω₁ rhs with
        | some (_, .scalar (.Integer ity'), Ω₂, s_r) =>
          if decide (ity = ity') then
            let σ_v := s_r
            let σ_ov := s_r + 1
            let outTy := SymTy.tuple [.scalar (.Integer ity), .scalar .Bool]
            some (.tuple [.sym σ_v (.scalar (.Integer ity)), .sym σ_ov (.scalar .Bool)], outTy, Ω₂, s_r + 2)
          else none
        | _ => none
      | _ => none
    else
      match dagPrep_evalOperandRange? krate opaqueAdts aliasFuel nextSym Ω lhs with
      | some (_, .scalar _, Ω₁, s_l) =>
        match dagPrep_evalOperandRange? krate opaqueAdts aliasFuel s_l Ω₁ rhs with
        | some (_, .scalar s_r, Ω₂, s_r_id) =>
          let s_out := match destTy? with
            | some (.scalar s) => s
            | _ => match binop with
              | .Eq | .Ne | .Lt | .Le | .Ge | .Gt => .Bool
              | _ => s_r
          some (.sym s_r_id (.scalar s_out), .scalar s_out, Ω₂, s_r_id + 1)
        | _ => none
      | _ => none
  | .Aggregate (.Adt tref none none) ops =>
    match tref.builtin with
    | some (.Tuple _) =>
      match destTy? with
      | some (.tuple τs) =>
        (dagPrep_evalOperandsRange? krate opaqueAdts aliasFuel nextSym Ω ops τs).map fun (vs, Ω', s₁) =>
          (.tuple vs, .tuple τs, Ω', s₁)
      | _ => none
    | none =>
      if opaqueAdts.contains tref.id then none
      else match (SymTy.ofLLBCTy? krate aliasFuel (.Adt tref) 0).map
          (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
      | some (.adt tid rs ts cs trs) =>
        if tid != tref.id then none
        else match structAdtFields? krate opaqueAdts tid rs ts cs trs aliasFuel with
        | some (none, fieldTys) =>
          (dagPrep_evalOperandsRange? krate opaqueAdts aliasFuel nextSym Ω ops fieldTys).map fun (vs, Ω', s₁) =>
            (.tuple vs, .adt tid rs ts cs trs, Ω', s₁)
        | _ => none
      | _ => none
    | _ => none
  | .Aggregate (.Adt tref (some vid) none) ops =>
    if tref.builtin.isSome || opaqueAdts.contains tref.id then none
    else match (SymTy.ofLLBCTy? krate aliasFuel (.Adt tref) 0).map
        (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
    | some (.adt tid rs ts cs trs) =>
      if tid != tref.id then none
      else match enumAdtVariantFields? krate opaqueAdts tid rs ts cs trs vid none aliasFuel with
      | some (vd, fieldTys) =>
        (dagPrep_evalOperandsRange? krate opaqueAdts aliasFuel nextSym Ω ops fieldTys).map fun (vs, Ω', s₁) =>
          (.variant tid vid vd.discriminant.value vs, .adt tid rs ts cs trs, Ω', s₁)
      | none => none
    | _ => none
  | .Aggregate (.Array llbcElem _) ops =>
    match (SymTy.ofLLBCTy? krate aliasFuel llbcElem 0).map
        (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
    | some elemTy =>
      (dagPrep_evalOperandsRange? krate opaqueAdts aliasFuel nextSym Ω ops (List.replicate ops.length elemTy)).map
        fun (vs, Ω', s₁) => (.array elemTy vs, .array elemTy ops.length, Ω', s₁)
    | none => none
  | .Aggregate _ _ => none
  | .Discriminant pl =>
    let it : IntegerTy := match destTy? with
      | some (.scalar (.Integer it')) => it'
      | _ => .Signed .Isize
    match dagPrep_evalPlaceExprRange? krate opaqueAdts aliasFuel nextSym Ω pl with
    | none => none
    | some (sp, Ω₁, s_pl) =>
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
            match placeSymTy? krate aliasFuel pl with
            | some adtTy =>
              if valMatchesErasedTy krate opaqueAdts (.variant tyId vid disc fs) adtTy then
                let okInt := match it with
                  | .Unsigned u => (UScalar.ofInt? 64 u disc).isSome
                  | .Signed i => (IScalar.ofInt? 64 i disc).isSome
                if okInt then some (.int it disc, .scalar (.Integer it), Ω₁, s_pl) else none
              else none
            | none => none
          | .sym σ (.adt id rs ts cs trs) =>
            if valMatchesErasedTy krate opaqueAdts (.sym σ (.adt id rs ts cs trs)) (.adt id rs ts cs trs) then
              some (.sym s_pl (.scalar (.Integer it)), .scalar (.Integer it), Ω₁, s_pl + 1)
            else none
          | .symB σ (.adt id rs ts cs trs) =>
            if valMatchesErasedTy krate opaqueAdts (.symB σ (.adt id rs ts cs trs)) (.adt id rs ts cs trs) then
              some (.sym s_pl (.scalar (.Integer it)), .scalar (.Integer it), Ω₁, s_pl + 1)
            else none
          | _ => none
  | .Len pl _ sz? =>
    match dagPrep_evalPlaceExprRange? krate opaqueAdts aliasFuel nextSym Ω pl with
    | none => none
    | some (sp, Ω₁, s_pl) =>
      if !dagPrep_checkPlaceBounds Ω₁ sp then none
      else match resolvePlaceRead? Ω₁ sp 16 with
      | none => none
      | some t =>
        if !t.isHoleTarget then none
        else match t.read? Ω₁, placeSymTy? krate aliasFuel pl with
        | some v_raw, some (.array elemTy len) =>
          let szOk := match sz? with | some c => constNatVal? c == some len | none => false
          if szOk && valMatchesErasedTy krate opaqueAdts v_raw.stripLoans (.array elemTy len) then
            some (.int (.Unsigned .Usize) len, .scalar (.Integer (.Unsigned .Usize)), Ω₁, s_pl)
          else none
        | some v_raw, some (.slice elemTy) =>
          if sz?.isNone && valMatchesErasedTy krate opaqueAdts v_raw.stripLoans (.slice elemTy) &&
             dagPrep_canEvalFn krate opaqueAdts Ω₁ aliasFuel 32 v_raw.stripLoans (.slice elemTy) then
            some (.sym s_pl (.scalar (.Integer (.Unsigned .Usize))), .scalar (.Integer (.Unsigned .Usize)), Ω₁, s_pl + 1)
          else none
        | _, _ => none
  | .Repeat op _ cnt =>
    match constNatVal? cnt with
    | none => none
    | some n =>
      match dagPrep_evalOperandRange? krate opaqueAdts aliasFuel nextSym Ω op with
      | none => none
      | some (v, elemTy, Ω', s_op) =>
        if n == 1 then some (.array elemTy [v], .array elemTy n, Ω', s_op)
        else if dagPrep_isAlwaysCopyable krate opaqueAdts aliasFuel elemTy 16 && op.isNonMoving then
          (dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? s_op (List.replicate n v)).map
            fun (vs, _, s₁) => (.array elemTy vs, .array elemTy n, Ω', s₁)
        else none
  | _ => none

def dagPrep_evalRval? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (rv : Rvalue) (destTy? : Option SymTy := none) : Option (SymVal × SymTy × SymState) :=
  (dagPrep_evalRvalRange? krate opaqueAdts aliasFuel Ω.freshSym Ω rv destTy?).map fun (v, τ, Ω', _) => (v, τ, Ω')

private theorem dagPrep_refreshCopyValList_replicate {Eff : Effect.{0}} {krate : Crate}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {Ω : SymState} :
    ∀ (xs xs' : List SymVal) (nextSym nextSym' : SymId) (ns : List SymId),
      (∀ σ, nextSym ≤ σ → Ω.SymFresh σ) →
      dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? nextSym xs = some (xs', ns, nextSym') →
      nextSym ≤ nextSym' ∧
      RefreshCopyValListRange krate ctx Ω nextSym nextSym' xs xs' ns
        (dagPrep_applyCopyUpd.dagPrep_applyCopyUpdList ctx nextSym xs) := by
  intro xs
  induction xs with
  | nil =>
    intro xs' ns₀ ns₁ ns _ h
    simp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨Nat.le_refl _, .nil (Nat.le_refl _)⟩
  | cons x xs ih =>
    intro xs' ns₀ ns₁ ns hfr h
    dsimp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?] at h
    cases hx : dagPrep_refreshCopyVal? ns₀ x <;> simp only [hx] at h <;> try contradiction
    rename_i px; rcases px with ⟨x', ns₁x, n₁⟩
    cases hxs : dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? n₁ xs <;>
      simp only [hxs] at h <;> try contradiction
    rename_i pxs; rcases pxs with ⟨xs'', ns₂x, n₂⟩
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    obtain ⟨hle1, hrng1, hrv1⟩ := dagPrep_refreshCopyVal?_spec ctx x x' ns₀ n₁ ns₁x hfr hx
    obtain ⟨hle2, hrv2⟩ := ih xs'' n₁ n₂ ns₂x (fun σ hle => hfr σ (Nat.le_trans hle1 hle)) hxs
    have heqUpd : dagPrep_applyCopyUpd.dagPrep_applyCopyUpdList ctx ns₀ (x :: xs) =
        dagPrep_applyCopyUpd.dagPrep_applyCopyUpdList ctx n₁ xs ∘ dagPrep_applyCopyUpd ctx ns₀ x := by
      funext Γ; simp [dagPrep_applyCopyUpd.dagPrep_applyCopyUpdList, hx]
    rw [heqUpd]
    exact ⟨Nat.le_trans hle1 hle2, .cons hrv1 hrv2⟩

theorem dagPrep_evalRvalRange?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {rv : Rvalue} {destTy? : Option SymTy} {v : SymVal} {τ : SymTy}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hfr : ∀ σ, s₀ ≤ σ → Ω.SymFresh σ)
    (h : dagPrep_evalRvalRange? krate opaqueAdts ctx.aliasFuel s₀ Ω rv destTy? = some (v, τ, Ω', s₁)) :
    StaticLoansMono Ω Ω' ∧ s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
    ∃ it, EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω rv v τ Ω' it := by
  cases rv with
  | Use op wr =>
    obtain ⟨hm, hle, hfr', it, hev⟩ := dagPrep_evalOperandRange?_sound ctx hsglob hfr h
    exact ⟨hm, hle, hfr', it, .use hev⟩
  | Ref pl bk =>
    cases bk with
    | Shared =>
      dsimp only [dagPrep_evalRvalRange?] at h
      cases hp : dagPrep_evalPlaceExprRange? krate opaqueAdts ctx.aliasFuel s₀ Ω pl with
      | none => rw [hp] at h; cases h
      | some p =>
        rcases p with ⟨sp, Ω₁, s_pl⟩; rw [hp] at h; dsimp only at h
        obtain ⟨hbnd', h⟩ := dp_ite_none_some h
        have hbnd : dagPrep_checkPlaceBounds Ω₁ sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω₁ sp <;> simp_all
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        rcases h with ⟨⟨v₀, τ₀, Ω₀⟩, hbody, rfl, rfl, rfl, rfl⟩
        obtain ⟨hm₁, hle₁, hfr₁, itp, hev₁⟩ := dagPrep_evalPlaceExprRange?_sound ctx hsglob hfr hp
        have hs₁ := StaticGlobalSigValid.mono hsglob hm₁
        cases hreuse : dagPrep_evalRefSharedReuse? krate opaqueAdts ctx.aliasFuel Ω₁ sp pl destTy? with
        | none =>
          rw [hreuse, Option.orElse_none] at hbody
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
            | some v₁ =>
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
                exact ⟨hm₁.trans (staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw)), hle₁, hfrW, _,
                  .refSharedAlloc (fun env => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v₁ _)
                    hev₁ (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlace?_sound hres)
                    hcond1'.2.1 hcond1'.2.2 hread ⟨⟨ty_pl, hplTy, heqTy⟩, hcond1'.1, hnbp⟩ htym hnlS hnl hnb hnr hni hnsb
                    Ω₁.freshLoan_isFresh hw (fun env a => hval env.vals a)⟩
        | some r =>
          rw [hreuse, Option.orElse_some, Option.some.injEq] at hbody
          subst hbody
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
                  exact ⟨hm₁, hle₁, hfr₁, _, .refSharedReuse (fun env => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 snap _)
                    hev₁ (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlaceRead?_sound hresR)
                    ht hrt ⟨ty_pl, hplTy, heqTy⟩ htym (fun env a => hval env.vals a)⟩
              | _ => rw [hrt] at hreuse; cases hplTy : placeSymTy? krate ctx.aliasFuel pl <;> rw [hplTy] at hreuse <;> cases hreuse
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
              obtain ⟨hm₁, hle₁, hfr₁, itp, hev₁⟩ := dagPrep_evalPlaceExprRange?_sound ctx hsglob hfr hp
              have hval := evalSymValFn?_spec (StaticGlobalSigValid.mono hsglob hm₁) hcan
              have hfrW : ∀ σ, s_pl ≤ σ → Ωw.SymFresh σ := fun σ hs =>
                symHole_write?_symFresh_of_sub hread hw
                  (fun hm => by simp [symsInVal, collectInVal] at hm) (hfr₁ σ hs)
              exact ⟨hm₁.trans (staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw)), hle₁, hfrW, _,
                .refMut (fun env => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v₀ _)
                  (by first | exact .inl rfl | exact .inr rfl)
                  hev₁ (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlace?_sound hres)
                  hcond1'.1 hcond1'.2.1 hcond1'.2.2 hread ⟨⟨ty_pl, hplTy, heqTy⟩, hnbp⟩ htym hnl hnb hnr hni
                  Ω₁.freshLoan_isFresh hw (fun env a => hval env.vals a)⟩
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
              obtain ⟨hm₁, hle₁, hfr₁, itp, hev₁⟩ := dagPrep_evalPlaceExprRange?_sound ctx hsglob hfr hp
              have hval := evalSymValFn?_spec (StaticGlobalSigValid.mono hsglob hm₁) hcan
              have hfrW : ∀ σ, s_pl ≤ σ → Ωw.SymFresh σ := fun σ hs =>
                symHole_write?_symFresh_of_sub hread hw
                  (fun hm => by simp only [symsInVal, collectInVal_loanShr] at hm; exact hm) (hfr₁ σ hs)
              exact ⟨hm₁.trans (staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw)), hle₁, hfrW, _,
                .refTwoPhase (fun env => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v₀ _)
                  hev₁ (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlace?_sound hres)
                  hcond1'.1 hcond1'.2.1 hcond1'.2.2 hread ⟨⟨ty_pl, hplTy, heqTy⟩, hnbp⟩ htym hnlS hnl hnb hnr hni
                  Ω₁.freshLoan_isFresh hw (fun env a => hval env.vals a)⟩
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
              obtain ⟨hm₁, hle₁, hfr₁, itp, hev₁⟩ := dagPrep_evalPlaceExprRange?_sound ctx hsglob hfr hp
              have hval := evalSymValFn?_spec (StaticGlobalSigValid.mono hsglob hm₁) hcan
              exact ⟨hm₁, hle₁, hfr₁, _, .refFake (fun env => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v_raw.stripLoans _)
                (by first | exact .inl rfl | exact .inr rfl)
                hev₁ (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlaceRead?_sound hres)
                (.hole ht hread rfl htym) ⟨ty_pl, hplTy, heqTy⟩ htym hnb (fun env a => hval env.vals a)⟩
  | UnaryOp unop op =>
    cases unop with
    | Cast kind =>
      dsimp only [dagPrep_evalRvalRange?] at h
      cases hext : extractBoxPlaceAndTy? krate ctx.aliasFuel op with
      | some boxT =>
        rcases boxT with ⟨boxPl, boxSp, innerTy⟩; rw [hext] at h; dsimp only at h
        cases hrk : (match kind with
          | .Other "BoxDerefTransmute" => match destTy? with | some (.rawPtr _ rk) => some rk | _ => some .Mut
          | .Transmute t =>
            match (SymTy.ofLLBCTy? krate ctx.aliasFuel t 0).map (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
            | some (.rawPtr innerTy' rk) => if innerTy' == innerTy then some rk else none
            | _ => none
          | _ => none) with
        | none => rw [hrk] at h; cases h
        | some rk =>
          rw [hrk] at h; dsimp only at h
          obtain ⟨hbnd', h⟩ := dp_ite_none_some h
          have hbnd : dagPrep_checkPlaceBounds Ω boxSp = true := by cases hbc : dagPrep_checkPlaceBounds Ω boxSp <;> simp_all
          cases hres : resolvePlace? Ω boxSp 16 with
          | none => rw [hres] at h; cases h
          | some h_box =>
            rw [hres] at h; dsimp only at h
            cases hrb : h_box.read? Ω with
            | none => rw [hrb] at h; cases h
            | some vb =>
              cases vb with
              | box inner =>
                rw [hrb] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl, rfl⟩
                have hkind : kind = .Other "BoxDerefTransmute" ∨
                    ∃ t, kind = .Transmute t ∧
                      (SymTy.ofLLBCTy? krate ctx.aliasFuel t 0).map (·.substRegion RegionVar.normalizeSig) =
                        some (.rawPtr innerTy rk) := by
                  cases kind with
                  | Other s =>
                    by_cases hs : s = "BoxDerefTransmute"
                    · subst hs; exact .inl rfl
                    · simp [hs] at hrk
                  | Transmute t =>
                    cases hm : (SymTy.ofLLBCTy? krate ctx.aliasFuel t 0).map (·.substRegion RegionVar.normalizeSig) with
                    | none => simp [hm] at hrk
                    | some tm =>
                      cases tm with
                      | rawPtr i' rk' =>
                        simp only [hm] at hrk
                        obtain ⟨hieq, hrk'⟩ := dp_ite_some hrk
                        simp only [beq_iff_eq] at hieq
                        simp only [Option.some.injEq] at hrk'; subst hrk' hieq
                        exact .inr ⟨t, rfl, hm⟩
                      | _ => simp [hm] at hrk
                  | _ => simp at hrk
                exact ⟨StaticLoansMono.refl _, Nat.le_refl _, hfr, _, .boxDerefTransmute (Nat.le_refl _) hkind hext
                  (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlace?_sound hres) hrb
                  (ctx.carrier_rawPtr innerTy rk)⟩
              | _ => rw [hrb] at h; cases h
      | none =>
        rw [hext] at h; dsimp only at h
        cases kind with
        | Unsize target umeta path =>
          dsimp only at h
          cases ho : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω op with
          | none => rw [ho] at h; cases h
          | some p =>
            rcases p with ⟨v₀, τ₀, Ω₁, s_op⟩; rw [ho] at h
            cases v₀ with
            | borrowShr ℓ tv =>
              cases tv with
              | array elemTy len =>
                cases τ₀ with
                | ref ρ tv' rk =>
                  cases tv' with
                  | array elemTy' len' =>
                    cases rk with
                    | Shared =>
                      dsimp only at h
                      obtain ⟨hc, h1⟩ := dp_ite_some h
                      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
                      rcases hc with ⟨⟨⟨rfl, rfl⟩, hnoBor⟩, hshrArr⟩
                      simp only [Option.some.injEq, Prod.mk.injEq] at h1
                      rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
                      obtain ⟨hm₁, hle₁, hfr₁, ito, hev₁⟩ := dagPrep_evalOperandRange?_sound ctx hsglob hfr ho
                      exact ⟨hm₁, hle₁, hfr₁, _, .unsizeArrayShr hev₁ hnoBor hshrArr⟩
                    | Mut => cases h
                  | _ => cases h
                | _ => cases h
              | _ => cases h
            | borrowMut ℓ tv =>
              cases tv with
              | array elemTy es =>
                cases τ₀ with
                | ref ρ tv' rk =>
                  cases tv' with
                  | array elemTy' len =>
                    cases rk with
                    | Mut =>
                      dsimp only at h
                      obtain ⟨hc, h1⟩ := dp_ite_some h
                      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
                      rcases hc with ⟨⟨rfl, hnoBor⟩, hloanArr⟩
                      simp only [Option.some.injEq, Prod.mk.injEq] at h1
                      rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
                      obtain ⟨hm₁, hle₁, hfr₁, ito, hev₁⟩ := dagPrep_evalOperandRange?_sound ctx hsglob hfr ho
                      exact ⟨hm₁, hle₁, hfr₁, _, .unsizeArrayMut hev₁ hnoBor hloanArr⟩
                    | Shared => cases h
                  | _ => cases h
                | _ => cases h
              | _ => cases h
            | borrowRes ℓ tv =>
              cases tv with
              | array elemTy len =>
                cases τ₀ with
                | ref ρ tv' rk =>
                  cases tv' with
                  | array elemTy' len' =>
                    cases rk with
                    | Mut =>
                      dsimp only at h
                      obtain ⟨hc, h1⟩ := dp_ite_some h
                      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
                      rcases hc with ⟨⟨⟨rfl, rfl⟩, hnoBor⟩, hshrArr⟩
                      simp only [Option.some.injEq, Prod.mk.injEq] at h1
                      rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
                      obtain ⟨hm₁, hle₁, hfr₁, ito, hev₁⟩ := dagPrep_evalOperandRange?_sound ctx hsglob hfr ho
                      exact ⟨hm₁, hle₁, hfr₁, _, .unsizeArrayRes hev₁ hnoBor hshrArr⟩
                    | Shared => cases h
                  | _ => cases h
                | _ => cases h
              | _ => cases h
            | _ => cases h
        | Scalar s_out =>
          dsimp only at h
          cases ho : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω op with
          | none => rw [ho] at h; cases h
          | some p =>
            rcases p with ⟨v₀, τ₀, Ω₁, s_op⟩; cases τ₀ with
            | scalar s_in =>
              simp only [ho, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              obtain ⟨hm₁, hle₁, hfr₁, ito, hev₁⟩ := dagPrep_evalOperandRange?_sound ctx hsglob hfr ho
              exact ⟨hm₁, Nat.le_trans hle₁ (Nat.le_succ _), fun σ hle => hfr₁ σ (Nat.le_trans (Nat.le_succ _) hle), _,
                .unaryScalar hev₁ (.inr (.inr rfl)) rfl (hfr₁ s_op (Nat.le_refl _)) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
            | _ => rw [ho] at h; cases h
        | _ => cases h
    | Not =>
      dsimp only [dagPrep_evalRvalRange?] at h
      cases ho : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω op with
      | none => rw [ho] at h; cases h
      | some p =>
        rcases p with ⟨v₀, τ₀, Ω₁, s_op⟩; cases τ₀ with
        | scalar s_in =>
          simp only [ho, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          obtain ⟨hm₁, hle₁, hfr₁, ito, hev₁⟩ := dagPrep_evalOperandRange?_sound ctx hsglob hfr ho
          exact ⟨hm₁, Nat.le_trans hle₁ (Nat.le_succ _), fun σ hle => hfr₁ σ (Nat.le_trans (Nat.le_succ _) hle), _,
            .unaryScalar hev₁ (.inl rfl) rfl (hfr₁ s_op (Nat.le_refl _)) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
        | _ => rw [ho] at h; cases h
    | Neg om =>
      dsimp only [dagPrep_evalRvalRange?] at h
      cases ho : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω op with
      | none => rw [ho] at h; cases h
      | some p =>
        rcases p with ⟨v₀, τ₀, Ω₁, s_op⟩; cases τ₀ with
        | scalar s_in =>
          simp only [ho, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          obtain ⟨hm₁, hle₁, hfr₁, ito, hev₁⟩ := dagPrep_evalOperandRange?_sound ctx hsglob hfr ho
          exact ⟨hm₁, Nat.le_trans hle₁ (Nat.le_succ _), fun σ hle => hfr₁ σ (Nat.le_trans (Nat.le_succ _) hle), _,
            .unaryScalar hev₁ (.inr (.inl ⟨om, rfl⟩)) rfl (hfr₁ s_op (Nat.le_refl _)) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
        | _ => rw [ho] at h; cases h
    | _ =>
      dsimp only [dagPrep_evalRvalRange?] at h
      cases ho : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω op with
      | none => rw [ho] at h; cases h
      | some p =>
        rcases p with ⟨v₀, τ₀, Ω₁, _⟩; rw [ho] at h
        cases τ₀ <;> cases h
  | BinaryOp binop lhs rhs =>
    dsimp only [dagPrep_evalRvalRange?] at h
    obtain ⟨hoff, h⟩ := dp_ite_none_some h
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
                  simp only [Option.some.injEq, Prod.mk.injEq] at h1
                  rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
                  obtain ⟨hm₁, hle₁, hfr₁, itl, hev₁⟩ := dagPrep_evalOperandRange?_sound ctx hsglob hfr hl
                  obtain ⟨hm₂, hle₂, hfr₂, itr, hev₂⟩ := dagPrep_evalOperandRange?_sound ctx (StaticGlobalSigValid.mono hsglob hm₁) hfr₁ hr
                  have hchk' : binop = .AddChecked ∨ binop = .SubChecked ∨ binop = .MulChecked := by
                    cases binop <;> first
                      | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
                      | exact False.elim (Bool.false_ne_true hchk)
                  have heqProd : ctx.carrier (.tuple [.scalar (.Integer ity), .scalar .Bool]) =
                      (ctx.carrier (.scalar (.Integer ity)) × ctx.carrier (.scalar .Bool)) := by
                    rw [ctx.carrier_tuple]; rfl
                  exact ⟨hm₁.trans hm₂, Nat.le_trans hle₁ (Nat.le_trans hle₂ (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))),
                    fun σ hle => hfr₂ σ (Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)) hle), _,
                    .binaryChecked hchk' hev₁ hev₂ (hfr₂ s_r (Nat.le_refl _)) (hfr₂ (s_r + 1) (Nat.le_succ _))
                      ⟨Nat.le_refl _, Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)⟩
                      ⟨Nat.le_succ _, Nat.lt_succ_self _⟩ (Nat.ne_of_lt (Nat.lt_succ_self _)) heqProd⟩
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
              simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              obtain ⟨hm₁, hle₁, hfr₁, itl, hev₁⟩ := dagPrep_evalOperandRange?_sound ctx hsglob hfr hl
              obtain ⟨hm₂, hle₂, hfr₂, itr, hev₂⟩ := dagPrep_evalOperandRange?_sound ctx (StaticGlobalSigValid.mono hsglob hm₁) hfr₁ hr
              have hnotChk : binop ≠ .AddChecked ∧ binop ≠ .SubChecked ∧ binop ≠ .MulChecked ∧ binop ≠ .Offset :=
                ⟨fun he => (by subst he; cases hchkF),
                 fun he => (by subst he; cases hchkF),
                 fun he => (by subst he; cases hchkF),
                 fun he => (by subst he; cases hoff)⟩
              exact ⟨hm₁.trans hm₂, Nat.le_trans hle₁ (Nat.le_trans hle₂ (Nat.le_succ _)),
                fun σ hle => hfr₂ σ (Nat.le_trans (Nat.le_succ _) hle), _,
                .binaryScalar hev₁ hev₂ hnotChk (hfr₂ s_r_id (Nat.le_refl _)) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
            | _ => rw [hr] at h; cases h
        | _ => rw [hl] at h; cases h
  | Aggregate kind ops =>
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
                  obtain ⟨hm, hle, hfr', it, hev⟩ := dagPrep_evalOperandsRange?_sound ctx ops τs s₀ s₁' Ω Ω'' vs hsglob hfr hops
                  exact ⟨hm, hle, hfr', _, .aggregateTuple ⟨ar, hb⟩ hev (ctx.carrier_tuple τs)⟩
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
                  rcases p with ⟨var?, fieldTys⟩; cases var? with
                  | some _ => rw [hf] at h; cases h
                  | none =>
                    simp only [hf, Option.map_eq_some_iff, Prod.mk.injEq] at h
                    rcases h with ⟨⟨vs, Ω'', s₁'⟩, hops, rfl, rfl, rfl, rfl⟩
                    obtain ⟨hm, hle, hfr', it, hev⟩ := dagPrep_evalOperandsRange?_sound ctx ops fieldTys s₀ s₁' Ω Ω'' vs hsglob hfr hops
                    exact ⟨hm, hle, hfr', _, .aggregateStruct hb hnoOpF hadt hf hev⟩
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
                obtain ⟨hm, hle, hfr', it, hev⟩ := dagPrep_evalOperandsRange?_sound ctx ops fieldTys s₀ s₁' Ω Ω'' vs hsglob hfr hops
                exact ⟨hm, hle, hfr', _, .aggregateEnum hcF.1 hcF.2 hadt hf hev⟩
            | _ => rw [hadt] at h; cases h
    | Array llbcElem lenConst =>
      simp only [dagPrep_evalRvalRange?] at h
      cases helem : (SymTy.ofLLBCTy? krate ctx.aliasFuel llbcElem 0).map
          (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
      | none => rw [helem] at h; cases h
      | some elemTy =>
        simp only [helem, Option.map_eq_some_iff, Prod.mk.injEq] at h
        rcases h with ⟨⟨vs, Ω'', s₁'⟩, hops, rfl, rfl, rfl, rfl⟩
        obtain ⟨hm, hle, hfr', it, hev⟩ := dagPrep_evalOperandsRange?_sound ctx ops (List.replicate ops.length elemTy) s₀ s₁' Ω Ω'' vs hsglob hfr hops
        exact ⟨hm, hle, hfr', _, .aggregateArray rfl hev⟩
    | RawPtr _ _ => simp [dagPrep_evalRvalRange?] at h
  | Discriminant pl =>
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
          rw [hread] at h; dsimp only at h
          obtain ⟨hm₁, hle₁, hfr₁, itp, hev₁⟩ := dagPrep_evalPlaceExprRange?_sound ctx hsglob hfr hp
          cases hs : v_raw.stripLoans with
          | variant tyId vid disc fs =>
            rw [hs] at h; dsimp only at h
            cases hpt : placeSymTy? krate ctx.aliasFuel pl with
            | none => rw [hpt] at h; cases h
            | some adtTy =>
              rw [hpt] at h; dsimp only at h
              obtain ⟨htym, h0⟩ := dp_ite_some h
              obtain ⟨hokInt, h1⟩ := dp_ite_some h0
              simp only [Option.some.injEq, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
              have hint : ∀ it', (match it' with | .Unsigned u => (UScalar.ofInt? 64 u disc).isSome | .Signed i => (IScalar.ofInt? 64 i disc).isSome) = true →
                  ∃ a_d, intToIntegerCarrier? ctx it' disc = some a_d := by
                intro it' hok; cases it' with
                | Unsigned u => obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hok; exact ⟨cast (ctx.carrier_uint u).symm x, by simp [intToIntegerCarrier?, hx]⟩
                | Signed i => obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hok; exact ⟨cast (ctx.carrier_int i).symm x, by simp [intToIntegerCarrier?, hx]⟩
              obtain ⟨a_d, ha_d⟩ := hint _ hokInt
              exact ⟨hm₁, hle₁, hfr₁, _, .discriminantConcrete hev₁ (dagPrep_checkPlaceBounds_sound hbnd)
                (resolvePlaceRead?_sound hres) (.hole ht hread hs (semValMatchesErasedTy_of_valMatches htym)) ha_d⟩
          | sym σ tyA =>
            cases tyA with
            | adt id rs ts cs trs =>
              rw [hs] at h; dsimp only at h
              obtain ⟨htym, h⟩ := dp_ite_some h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨hm₁, Nat.le_trans hle₁ (Nat.le_succ _), fun σ' hle => hfr₁ σ' (Nat.le_trans (Nat.le_succ _) hle), _,
                .discriminantSym hev₁ (dagPrep_checkPlaceBounds_sound hbnd)
                  (resolvePlaceRead?_sound hres) (.hole ht hread hs (semValMatchesErasedTy_of_valMatches htym))
                  (.inl rfl) (hfr₁ s_pl (Nat.le_refl _)) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
            | _ => rw [hs] at h; cases h
          | symB σ tyA =>
            cases tyA with
            | adt id rs ts cs trs =>
              rw [hs] at h; dsimp only at h
              obtain ⟨htym, h⟩ := dp_ite_some h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨hm₁, Nat.le_trans hle₁ (Nat.le_succ _), fun σ' hle => hfr₁ σ' (Nat.le_trans (Nat.le_succ _) hle), _,
                .discriminantSym hev₁ (dagPrep_checkPlaceBounds_sound hbnd)
                  (resolvePlaceRead?_sound hres) (.hole ht hread hs (semValMatchesErasedTy_of_valMatches htym))
                  (.inr rfl) (hfr₁ s_pl (Nat.le_refl _)) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
            | _ => rw [hs] at h; cases h
          | _ => rw [hs] at h; cases h
  | Len pl llbcTy sz? =>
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
          cases hpt : placeSymTy? krate ctx.aliasFuel pl with
          | none => rw [hread, hpt] at h; cases h
          | some ty_pl =>
            rw [hread, hpt] at h
            obtain ⟨hm₁, hle₁, hfr₁, itp, hev₁⟩ := dagPrep_evalPlaceExprRange?_sound ctx hsglob hfr hp
            have hs₁ := StaticGlobalSigValid.mono hsglob hm₁
            cases ty_pl with
            | array elemTy len =>
              obtain ⟨hcond, h⟩ := dp_ite_some h
              simp only [Bool.and_eq_true] at hcond
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              have hsz : ∃ c, sz? = some c ∧ constNatVal? c = some len := by
                cases hszc : sz? with
                | none => rw [hszc] at hcond; cases hcond.1
                | some c => rw [hszc] at hcond; exact ⟨c, rfl, beq_iff_eq.mp hcond.1⟩
              exact ⟨hm₁, hle₁, hfr₁, _, .lenArray hev₁ (dagPrep_checkPlaceBounds_sound hbnd)
                (resolvePlaceRead?_sound hres) (.hole ht hread rfl (semValMatchesErasedTy_of_valMatches hcond.2)) hsz⟩
            | slice elemTy =>
              obtain ⟨hcond, h⟩ := dp_ite_some h
              simp only [Bool.and_eq_true] at hcond
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              have hsz : sz? = none := Option.isNone_iff_eq_none.mp hcond.1.1
              have hval := evalSymValFn?_spec hs₁ hcond.2
              exact ⟨hm₁, Nat.le_trans hle₁ (Nat.le_succ _), fun σ hle => hfr₁ σ (Nat.le_trans (Nat.le_succ _) hle), _,
                .lenSlice (fun env => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v_raw.stripLoans (.slice elemTy))
                  hev₁ (dagPrep_checkPlaceBounds_sound hbnd) (resolvePlaceRead?_sound hres)
                  (.hole ht hread rfl (semValMatchesErasedTy_of_valMatches hcond.1.2)) (hfr₁ s_pl (Nat.le_refl _))
                  ⟨Nat.le_refl _, Nat.lt_succ_self _⟩ (fun env a => hval env.vals a) hsz⟩
            | _ => cases h
  | Repeat op llbcElem cnt =>
    dsimp only [dagPrep_evalRvalRange?] at h
    cases hcnt : constNatVal? cnt with
    | none => rw [hcnt] at h; cases h
    | some n =>
      rw [hcnt] at h; dsimp only at h
      cases ho : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω op with
      | none => rw [ho] at h; cases h
      | some p =>
        rcases p with ⟨v₀, elemTy, Ω₁, s_op⟩; rw [ho] at h; dsimp only at h
        obtain ⟨hm₁, hle₁, hfr₁, ito, hev₁⟩ := dagPrep_evalOperandRange?_sound ctx hsglob hfr ho
        by_cases hn1 : n == 1
        · simp only [hn1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨hm₁, hle₁, hfr₁, _, .repeatArray hev₁ hcnt (.inl ⟨beq_iff_eq.mp hn1, rfl, rfl, Nat.le_refl _⟩)⟩
        · have hn1F : (n == 1) = false := Bool.eq_false_iff.mpr hn1
          simp only [hn1F, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hcond, h⟩ := dp_ite_some h
          simp only [Bool.and_eq_true] at hcond
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          rcases h with ⟨⟨vs, ns, n'⟩, href, rfl, rfl, rfl, rfl⟩
          obtain ⟨hle_rf, hrf⟩ := dagPrep_refreshCopyValList_replicate ctx (List.replicate n v₀) vs s_op n' ns hfr₁ href
          exact ⟨hm₁, Nat.le_trans hle₁ hle_rf, fun σ hle => hfr₁ σ (Nat.le_trans hle_rf hle), _,
            .repeatArray hev₁ hcnt (.inr ⟨dagPrep_isAlwaysCopyable_sound ctx 16 elemTy hcond.1, hcond.2, ns, hrf⟩)⟩
  | _ => simp [dagPrep_evalRvalRange?] at h

theorem dagPrep_evalRval?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {rv : Rvalue} {destTy? : Option SymTy} {v : SymVal} {τ : SymTy}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : dagPrep_evalRval? krate opaqueAdts ctx.aliasFuel Ω rv destTy? = some (v, τ, Ω')) :
    StaticLoansMono Ω Ω' ∧ ∃ it, EvalRval krate opaqueAdts ctx sglob Ω rv v τ Ω' it := by
  simp only [dagPrep_evalRval?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨v', τ', Ω'', s₁⟩, h', rfl, rfl, rfl⟩
  have hfr : ∀ σ, Ω.freshSym ≤ σ → Ω.SymFresh σ := fun σ hle hcon =>
    not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le hle) ((mem_allSyms_iff_containsSym Ω σ).mpr hcon)
  obtain ⟨hm, _, _, it, hit⟩ := dagPrep_evalRvalRange?_sound ctx hsglob hfr h'
  exact ⟨hm, it, Ω.freshSym, s₁, Nat.le_refl _, hit⟩

end BodyAndFunctionChecker

end Aeneas.Sym.Checker
