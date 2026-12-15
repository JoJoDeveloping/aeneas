/-
  Wave-3C / Wave-3D Concrete $N$-Variant Symbolic Enum Switch Instantiation
  (`Proofs.Aeneas.IrisWP.BodySoundEnumSwitchInst`, Milestone `M63a` Companion).

  Provides concrete constructors and kernel-checked Iris / `StateWF` proofs discharging
  `BodySoundInputsInst.CharonEnumSwitchSymInv` (`ExpandSymEnumBridge` + `ExpandSymBAligned`):
  1. **Section 1 — Pure `ExpandSymEnum`, `ValWF`, & Region-Scoping Alignment**:
     - `expandSymEnum_branch_to_variantFields`: extracts `enumAdtVariantFields?` at both fuel `16`
       and `sc.ctx.aliasFuel` (`16 ≤ sc.ctx.aliasFuel`), freshness, `Nodup`, and `replaceWithVal?`
       from `ExpandSymEnum` + `enumBranches.find?` + discriminant `Nodup`.
     - `valWF_symHole_symB_hasBorrows`: under `StateWF`, any `h_scrut.read? Ω₁ = some (.symB σ τ)`
       forces `τ.hasBorrows = true` (vacuously refuting `.symB` on all borrow-free enum types).
     - `regVarGenBounded`, `symTyRegionsBounded`, `checkCrateEnumFieldRegionsBounded`,
       `expandSymEnum_fields_regions_subset`: computable crate-level check and proof of the second
       conjunct of `ExpandSymBAligned` for arbitrary $N$-variant generic enums.
  2. **Section 2 — $N$-Variant `EnumVariantUnpackCoh` & Concrete `ExpandSymEnumBridge.step_sym`**:
     - `EnumVariantUnpackCoh`: exact non-vacuous $N$-variant `(adtCodec.unpackVariant?, HiCarrierBridge)`
       alignment (with `unpackVariant? = some (vid, disc, ⟨fieldTys, tup⟩)` as an explicit premise,
       avoiding 1-variant `AdtCodecBridgeCoh.variant_unpack_rel` over-quantification).
     - `CharonStateInterp_expandSymEnum_step_sym`: full 20-conjunct `CharonStateInterp` proof of
       $N$-variant `ExpandSymEnumBridge.step_sym` (`t = .symHole h_scrut`) via
       `CharonStateInterpBody_evacuateForExpand`, `OwnValLoanFrac_expandSymVariant`,
       `bindSymsRightProd?_field_match`, `anonBranch3_wand_replace_of_sym_any`, and
       `CharonStateInterpBody_replaceTarget_any` under `CharonExtPinExprStable`.
  3. **Section 3 — Concrete `CharonEnumSwitchSymInv` & `BodySoundLinkInputs` Assemblers**:
     - `CharonEnumSwitchSymBStep`: slim `.symB`-only sub-obligation restricted strictly to
       borrow-bearing enum instances (`(SymTy.adt tyId rs ts cs trs).hasBorrows = true`).
     - `mkCharonEnumSwitchSymInv_of_symBStep`: discharges `CharonEnumSwitchSymInv` for all
       $N$-variant enums (`step_sym` proved unconditionally).
     - `checkCrateAllEnumsMonomorphicNoRegions`, `mkCharonEnumSwitchSymInv_of_noSymBEnums`,
       `mkCharonEnumSwitchSymInv_monomorphicEnums`: zero-`.symB`-hook constructors when enum
       scrutinees are borrow-free / monomorphic.
     - `mkBodySoundLinkInputs_concreteEnumSym`, `mkBodySoundLinkInputs_allCopyEnums_concreteEnumSym`,
       `mkBodySoundLinkInputs_monomorphicEnums`, `mkBodySoundLinkInputs_allCopyEnums_monomorphicEnums`.
  4. **Section 4 — Silent Kernel Sanity Canaries (`private noncomputable example`)**.
-/
import Proofs.Aeneas.IrisWP.BodySoundInputsInst
import Proofs.Aeneas.IrisWP.CharonStateOpsExpandAdtInst
import Proofs.Aeneas.Sym.Gen.SubstInstSigFanout

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open _root_.MiniRust.LLBC.Reg
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Pure `ExpandSymEnum`, `ValWF`, & Region-Scoping Alignment -/

section PureEnumSwitchHelpers

variable {Eff : _root_.ITree.Effect.{0}}

/-- Extract `ValWF` along a `SymValCtx.extract?` context lookup. -/
private theorem valWF_of_extract? {krate : Crate} {allowIgnored allowRes : Bool} :
    ∀ (C : SymValCtx) {v v_sub : SymVal},
      ValWF krate allowIgnored v allowRes →
      C.extract? v = some v_sub →
      ValWF krate allowIgnored v_sub allowRes
  | .hole, _, _, hwf, hex => by
    obtain rfl := SymValCtx.extract?_eq_some_iff.mp hex
    exact hwf
  | .box C, v, _, hwf, hex => by
    cases v with
    | box inner => exact valWF_of_extract? C ((ValWF.box_iff inner).mp hwf) hex
    | _ => simp [SymValCtx.extract?] at hex
  | .borrowMut ℓ C, v, _, hwf, hex => by
    cases v with
    | borrowMut ℓ' inner =>
      simp only [SymValCtx.extract?] at hex
      split at hex <;> try contradiction
      exact valWF_of_extract? C ((ValWF.borrowMut_iff ℓ' inner).mp hwf) hex
    | _ => simp [SymValCtx.extract?] at hex
  | .loanShr ℓ C, v, _, hwf, hex => by
    cases v with
    | loanShr ℓ' snap =>
      simp only [SymValCtx.extract?] at hex
      split at hex <;> try contradiction
      exact valWF_of_extract? C (((ValWF.loanShr_iff ℓ' snap).mp hwf).2) hex
    | _ => simp [SymValCtx.extract?] at hex
  | .tuple pre C post, _, v_sub, hwf, hex => by
    have hpl := SymValCtx.extract?_eq_some_iff.mp hex
    subst hpl
    have hmem : C.plug v_sub ∈ pre ++ C.plug v_sub :: post := by simp
    exact valWF_of_extract? C ((ValWF.tuple_iff _).mp hwf _ hmem)
      (SymValCtx.extract?_eq_some_iff.mpr rfl)
  | .variant id vid disc pre C post, _, v_sub, hwf, hex => by
    have hpl := SymValCtx.extract?_eq_some_iff.mp hex
    subst hpl
    have hmem : C.plug v_sub ∈ pre ++ C.plug v_sub :: post := by simp
    exact valWF_of_extract? C (((ValWF.variant_iff id vid disc _).mp hwf).2 _ hmem)
      (SymValCtx.extract?_eq_some_iff.mpr rfl)
  | .array et pre C post, _, v_sub, hwf, hex => by
    have hpl := SymValCtx.extract?_eq_some_iff.mp hex
    subst hpl
    have hmem : C.plug v_sub ∈ pre ++ C.plug v_sub :: post := by simp
    exact valWF_of_extract? C ((ValWF.array_iff et _).mp hwf _ hmem)
      (SymValCtx.extract?_eq_some_iff.mpr rfl)
  | .slice et pre C post, _, v_sub, hwf, hex => by
    have hpl := SymValCtx.extract?_eq_some_iff.mp hex
    subst hpl
    have hmem : C.plug v_sub ∈ pre ++ C.plug v_sub :: post := by simp
    exact valWF_of_extract? C ((ValWF.slice_iff et _).mp hwf _ hmem)
      (SymValCtx.extract?_eq_some_iff.mpr rfl)

/-- Under `StateWF`, any `SymHole` reading `.symB σ τ` forces `τ.hasBorrows = true`. -/
theorem valWF_symHole_symB_hasBorrows {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {h_scrut : SymHole} {σ : SymId} {τ : SymTy}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hread : h_scrut.read? Ω = some (.symB σ τ)) :
    τ.hasBorrows = true := by
  have hv_wf : ValWF krate false (.symB σ τ) := by
    cases h_scrut with
    | localHole x C =>
      simp only [SymHole.read?] at hread
      cases hx : Ω.getLocal? x with
      | none => simp [hx] at hread
      | some sl =>
        rw [hx] at hread
        cases sl with
        | dead _ => simp at hread
        | live v =>
          dsimp only at hread
          exact valWF_of_extract? C (hwf.partialWF.localsWF x (.live v) hx) hread
    | anonHole u C =>
      simp only [SymHole.read?] at hread
      cases hu : Ω.getAnon? u with
      | none => simp [hu] at hread
      | some v =>
        rw [hu] at hread
        dsimp only at hread
        exact valWF_of_extract? C (hwf.partialWF.anonsWF u v hu) hread
  exact (ValWF.symB_iff σ τ).mp hv_wf

/-- Extract full branch metadata and `enumAdtVariantFields?` at `aliasFuel` (`16 ≤ aliasFuel`)
    from `ExpandSymEnum` and `enumBranches.find?`. -/
theorem expandSymEnum_branch_to_variantFields {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω₁ : SymState} {h_scrut : SymHole} {tyId : TypeDeclId}
    {σ : SymId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {enumBranches : List ExpandEnumBranch} {disc : Int} {br : ExpandEnumBranch}
    {aliasFuel : Nat} (hfuel : 16 ≤ aliasFuel)
    (hread : h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨
      h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)))
    (hex : ExpandSymEnum krate opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches)
    (hfind : enumBranches.find? (fun b => b.disc == disc) = some br) :
    ∃ (td : TypeDecl) (k_vs : List VariantDecl) (vd : VariantDecl),
      (krate.typeDecls[tyId]?).join = some td ∧
      td.kind = .Enum k_vs ∧
      br.variantId < k_vs.length ∧
      k_vs[br.variantId]? = some vd ∧
      br.disc = disc ∧
      vd.discriminant.value = disc ∧
      br.fields.length = vd.fields.length ∧
      (br.fields.map Prod.fst).Nodup ∧
      (∀ p ∈ br.fields, Ω₁.SymFresh p.1) ∧
      enumAdtVariantFields? krate opaqueAdts tyId rs ts cs trs br.variantId (some disc) aliasFuel =
        some (vd, br.fields.map Prod.snd) ∧
      (h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) →
        (∀ p ∈ br.fields, p.2.hasBorrows = false) ∧
        (SymLoanTarget.symHole h_scrut).replaceWithVal? Ω₁
          (.variant tyId br.variantId disc
            (br.fields.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f)) = some br.state) := by
  have hbr_mem : br ∈ enumBranches := List.mem_of_find?_eq_some hfind
  have hbr_disc : br.disc = disc :=
    beq_iff_eq.mp (List.find?_some (p := fun b : ExpandEnumBranch => b.disc == disc) hfind)
  obtain ⟨i, hget_i⟩ := List.mem_iff_getElem?.mp hbr_mem
  have hi_lt_br : i < enumBranches.length := (List.getElem?_eq_some_iff.mp hget_i).1
  cases hex with
  | @expandSym σ' rs' ts' cs' trs' td k_vs _ hread' _ _ hnotOpId htd hnotOpTd harity henum hlen hbranches =>
    have hval_eq :
        (SymVal.sym σ (.adt tyId rs ts cs trs) = .sym σ' (.adt tyId rs' ts' cs' trs')) := by
      rcases hread with hr | hr
      · simp only [SymLoanTarget.read?] at hread'; rw [hr] at hread'; exact Option.some.inj hread'
      · simp only [SymLoanTarget.read?] at hread'; rw [hr] at hread'; cases hread'
    injection hval_eq with _ hty_eq
    injection hty_eq with _ hrs hts hcs htrs
    subst hrs; subst hts; subst hcs; subst htrs
    have hi_lt : i < k_vs.length := hlen ▸ hi_lt_br
    obtain ⟨hvid, hdisc_i, hflen, hnd, hfresh, ⟨rawTys, hraw16, hflds⟩, hnoBor, hrep⟩ :=
      hbranches i hi_lt br hget_i
    subst hvid
    have hvd_disc : (k_vs[br.variantId]'hi_lt).discriminant.value = disc := hdisc_i.symm.trans hbr_disc
    have hen16 :
        enumAdtVariantFields? krate opaqueAdts tyId rs ts cs trs br.variantId (some disc) 16 =
          some (k_vs[br.variantId]'hi_lt, br.fields.map Prod.snd) := by
      dsimp only [enumAdtVariantFields?]
      have hnotOpTd' : semIsOpaqueOrPackedAdt td = false := hnotOpTd
      have hraw16' :
          SymTy.ofLLBCTyList? krate 16
            ((k_vs[br.variantId]'hi_lt).fields.map (semSubstLLBCConsts cs ∘ FieldDecl.ty)) 0 =
            some rawTys := hraw16
      simp only [hnotOpId, Bool.false_eq_true, ↓reduceIte, htd, Bind.bind, Option.bind,
        hnotOpTd', harity.1, harity.2.1, harity.2.2.1, harity.2.2.2, bne_self_eq_false,
        Bool.false_or, henum, List.getElem?_eq_getElem hi_lt, hvd_disc, hraw16', Pure.pure, hflds]
    refine ⟨td, k_vs, k_vs[br.variantId]'hi_lt, htd, henum, hi_lt, List.getElem?_eq_getElem hi_lt,
      hbr_disc, hvd_disc, hflen, hnd, hfresh,
      enumAdtVariantFields?_fuel_mono hfuel hen16,
      fun _ => ⟨hnoBor, hvd_disc ▸ hrep⟩⟩
  | @expandSymB σ' rs' ts' cs' trs' td k_vs _ hread' _ _ hnotOpId htd hnotOpTd harity henum _ hlen hbranches =>
    have hsym_false : h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) → False := by
      intro hr; simp only [SymLoanTarget.read?] at hread'; rw [hr] at hread'; cases hread'
    rcases hread with hr | hr
    · exact False.elim (hsym_false hr)
    · simp only [SymLoanTarget.read?] at hread'
      rw [hr] at hread'
      injection hread' with h1
      injection h1 with _ hty_eq
      injection hty_eq with _ hrs hts hcs htrs
      subst hrs; subst hts; subst hcs; subst htrs
      have hi_lt : i < k_vs.length := hlen ▸ hi_lt_br
      obtain ⟨hvid, hdisc_i, hflen, hnd, hfresh, ⟨rawTys, hraw16, hflds⟩, _⟩ :=
        hbranches i hi_lt br hget_i
      subst hvid
      have hvd_disc : (k_vs[br.variantId]'hi_lt).discriminant.value = disc := hdisc_i.symm.trans hbr_disc
      have hen16 :
          enumAdtVariantFields? krate opaqueAdts tyId rs ts cs trs br.variantId (some disc) 16 =
            some (k_vs[br.variantId]'hi_lt, br.fields.map Prod.snd) := by
        dsimp only [enumAdtVariantFields?]
        have hnotOpTd' : semIsOpaqueOrPackedAdt td = false := hnotOpTd
        have hraw16' :
            SymTy.ofLLBCTyList? krate 16
              ((k_vs[br.variantId]'hi_lt).fields.map (semSubstLLBCConsts cs ∘ FieldDecl.ty)) 0 =
              some rawTys := hraw16
        simp only [hnotOpId, Bool.false_eq_true, ↓reduceIte, htd, Bind.bind, Option.bind,
          hnotOpTd', harity.1, harity.2.1, harity.2.2.1, harity.2.2.2, bne_self_eq_false,
          Bool.false_or, henum, List.getElem?_eq_getElem hi_lt, hvd_disc, hraw16', Pure.pure, hflds]
      refine ⟨td, k_vs, k_vs[br.variantId]'hi_lt, htd, henum, hi_lt, List.getElem?_eq_getElem hi_lt,
        hbr_disc, hvd_disc, hflen, hnd, hfresh,
        enumAdtVariantFields?_fuel_mono hfuel hen16,
        fun hs => False.elim (hsym_false hs)⟩

/-- Computable check that a raw `RegionVar` in an ADT declaration is either `.erased` or
    an in-bounds type-declaration region parameter (`< numRegions`). -/
def regVarGenBounded (nr : Nat) : RegionVar → Bool
  | .erased => true
  | .free rid => rid < nr
  | .bound 0 rid => rid < nr
  | _ => false

/-- Computable check that all regions occurring in a raw `SymTy` are bounded by `nr`. -/
def symTyRegionsBounded (nr : Nat) (ty : SymTy) : Bool :=
  ty.allRegions.all (regVarGenBounded nr)

/-- Computable crate-level check certifying that every const-free enum declaration's field types
    only mention `.erased` or in-bounds declaration region parameters (`< td.generics.numRegions`). -/
def checkCrateEnumFieldRegionsBounded (krate : Crate) : Bool :=
  krate.typeDecls.toList.all fun td? =>
    match td? with
    | none => true
    | some td =>
      match td.kind with
      | .Enum variants =>
        if td.generics.numConsts == 0 then
          variants.all fun vd =>
            match SymTy.ofLLBCTyList? krate 16 (vd.fields.map FieldDecl.ty) 0 with
            | some rawTys => rawTys.all (symTyRegionsBounded td.generics.numRegions)
            | none => true
        else false
      | _ => true

private def bsesSubstRegArg (regArgs : List RegionVar) : RegionVar → RegionVar
  | .free id => (regArgs[id]?).getD (.free id)
  | .bound 0 id => (regArgs[id]?).getD (.bound 0 id)
  | r => r

private def bsesRegInSubst (regArgs : List RegionVar) (tyArgs : List SymTy)
    (trArgs : List SymTraitRef) (regs : List RegionVar) (ρ : RegionVar) : Prop :=
  (∃ r ∈ regs, ρ = bsesSubstRegArg regArgs r) ∨
  (∃ u ∈ tyArgs, ρ ∈ u.allRegions) ∨
  (∃ tr' ∈ trArgs, ρ ∈ tr'.allRegions)

private theorem bsesRegInSubst_mono {regArgs : List RegionVar} {tyArgs : List SymTy}
    {trArgs : List SymTraitRef} {r₁ r₂ : List RegionVar} {ρ : RegionVar}
    (hr : ∀ r ∈ r₁, r ∈ r₂) (h : bsesRegInSubst regArgs tyArgs trArgs r₁ ρ) :
    bsesRegInSubst regArgs tyArgs trArgs r₂ ρ :=
  h.elim (fun ⟨r, hm, e⟩ => Or.inl ⟨r, hr r hm, e⟩) Or.inr

private theorem bses_map_attach_eq.{u, v} {α : Type u} {β : Type v} (xs : List α) (g : α → β) :
    xs.attach.map (fun x => g x.val) = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.map_cons, List.map_cons, List.map_map]; exact congrArg (g x :: ·) ih

private theorem bses_flatMap_attach_eq {α β : Type} (xs : List α) (g : α → List β) :
    xs.attach.flatMap (fun x => g x.val) = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]; exact congrArg (g x ++ ·) ih

private theorem bses_flatMap_attach_snd {α β γ : Type} (xs : List (α × β)) (g : β → List γ) :
    xs.attach.flatMap (fun p => g p.val.2) = xs.flatMap (fun p => g p.2) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]; exact congrArg (g p.2 ++ ·) ih

mutual
  private theorem bses_allRegions_substGenerics_tr (regArgs : List RegionVar)
      (tyArgs : List SymTy) (trArgs : List SymTraitRef) (tr : SymTraitRef) :
      ∀ ρ ∈ (tr.substGenerics regArgs tyArgs trArgs).allRegions,
        bsesRegInSubst regArgs tyArgs trArgs tr.allRegions ρ := by
    cases tr with
    | clause cid =>
      intro ρ hρ; simp only [SymTraitRef.substGenerics] at hρ
      cases hget : trArgs[cid]? with
      | none => simp [hget, SymTraitRef.allRegions] at hρ
      | some tr' => rw [hget] at hρ; exact Or.inr (Or.inr ⟨tr', List.mem_of_getElem? hget, hρ⟩)
    | selfId => simp [SymTraitRef.substGenerics, SymTraitRef.allRegions]
    | parentClause b _ | itemClause b _ _ =>
      intro ρ hρ; simp only [SymTraitRef.substGenerics, SymTraitRef.allRegions] at hρ
      exact bsesRegInSubst_mono (by simp [SymTraitRef.allRegions])
        (bses_allRegions_substGenerics_tr regArgs tyArgs trArgs b ρ hρ)
    | traitImpl id rs ts cs trs =>
      intro ρ hρ
      simp only [SymTraitRef.substGenerics, SymTraitRef.allRegions, bses_flatMap_attach_eq,
        bses_map_attach_eq, List.mem_append, List.mem_map, List.mem_flatMap] at hρ
      rcases hρ with (⟨r, hr, rfl⟩ | ⟨_, ⟨t, ht, rfl⟩, hρt⟩) | ⟨_, ⟨r', hr', rfl⟩, hρr⟩
      · exact Or.inl ⟨r, by simp [SymTraitRef.allRegions, hr],
          by cases r with | free _ => rfl | bound d _ => cases d <;> rfl | body _ | erased => rfl⟩
      · have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact bsesRegInSubst_mono
          (fun _ h => by
            simp only [SymTraitRef.allRegions, bses_flatMap_attach_eq, List.mem_append, List.mem_flatMap]
            exact Or.inl (Or.inr ⟨t, ht, h⟩))
          (bses_allRegions_substGenerics_ty regArgs tyArgs trArgs t ρ hρt)
      · have : sizeOf r' < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr'
        exact bsesRegInSubst_mono
          (fun _ h => by
            simp only [SymTraitRef.allRegions, bses_flatMap_attach_eq, List.mem_append, List.mem_flatMap]
            exact Or.inr ⟨r', hr', h⟩)
          (bses_allRegions_substGenerics_tr regArgs tyArgs trArgs r' ρ hρr)
    | builtinOrAuto tid assocTys =>
      intro ρ hρ
      simp only [SymTraitRef.substGenerics, SymTraitRef.allRegions, bses_flatMap_attach_snd,
        List.mem_flatMap, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hρ
      obtain ⟨_, ⟨⟨aid, t⟩, ht, rfl⟩, hρt⟩ := hρ
      have : sizeOf t < 1 + tid + sizeOf assocTys := by
        have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
        simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
      exact bsesRegInSubst_mono
        (fun _ h => by
          simp only [SymTraitRef.allRegions, bses_flatMap_attach_snd, List.mem_flatMap]
          exact ⟨(aid, t), ht, h⟩)
        (bses_allRegions_substGenerics_ty regArgs tyArgs trArgs t ρ hρt)
  termination_by sizeOf tr

  private theorem bses_allRegions_substGenerics_ty (regArgs : List RegionVar)
      (tyArgs : List SymTy) (trArgs : List SymTraitRef) (t : SymTy) :
      ∀ ρ ∈ (t.substGenerics regArgs tyArgs trArgs).allRegions,
        bsesRegInSubst regArgs tyArgs trArgs t.allRegions ρ := by
    cases t with
    | scalar _ | never => simp [SymTy.substGenerics, SymTy.allRegions]
    | typeVar vid =>
      intro ρ hρ; simp only [SymTy.substGenerics] at hρ
      cases hget : tyArgs[vid]? with
      | none => simp [hget, SymTy.allRegions] at hρ
      | some u => rw [hget] at hρ; exact Or.inr (Or.inl ⟨u, List.mem_of_getElem? hget, hρ⟩)
    | tuple elems =>
      intro ρ hρ
      simp only [SymTy.substGenerics, SymTy.allRegions, bses_flatMap_attach_eq,
        bses_map_attach_eq, List.mem_flatMap, List.mem_map] at hρ
      obtain ⟨_, ⟨e, he, rfl⟩, hρe⟩ := hρ
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact bsesRegInSubst_mono
        (fun _ h => by simp only [SymTy.allRegions, bses_flatMap_attach_eq, List.mem_flatMap]; exact ⟨e, he, h⟩)
        (bses_allRegions_substGenerics_ty regArgs tyArgs trArgs e ρ hρe)
    | array e _ | slice e | box e | rawPtr e _ | pattern e _ =>
      intro ρ hρ; simp only [SymTy.substGenerics, SymTy.allRegions] at hρ
      exact bsesRegInSubst_mono (by simp [SymTy.allRegions])
        (bses_allRegions_substGenerics_ty regArgs tyArgs trArgs e ρ hρ)
    | ref ρ₀ inner _ =>
      intro ρ hρ; simp only [SymTy.substGenerics, SymTy.allRegions, List.mem_cons] at hρ
      rcases hρ with rfl | hρi
      · exact Or.inl ⟨ρ₀, by simp [SymTy.allRegions],
          by cases ρ₀ with | free _ => rfl | bound d _ => cases d <;> rfl | body _ | erased => rfl⟩
      · exact bsesRegInSubst_mono (fun _ h => by simp [SymTy.allRegions, h])
          (bses_allRegions_substGenerics_ty regArgs tyArgs trArgs inner ρ hρi)
    | fnDef _ rs =>
      intro ρ hρ; simp only [SymTy.substGenerics, SymTy.allRegions, List.mem_map] at hρ
      obtain ⟨r, hr, rfl⟩ := hρ
      exact Or.inl ⟨r, by simpa [SymTy.allRegions] using hr,
        by cases r with | free _ => rfl | bound d _ => cases d <;> rfl | body _ | erased => rfl⟩
    | fnPtr inputs output =>
      intro ρ hρ
      simp only [SymTy.substGenerics, SymTy.allRegions, bses_flatMap_attach_eq,
        bses_map_attach_eq, List.mem_append, List.mem_flatMap, List.mem_map] at hρ
      rcases hρ with ⟨_, ⟨e, he, rfl⟩, hρe⟩ | hρo
      · have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        exact bsesRegInSubst_mono
          (fun _ h => by
            simp only [SymTy.allRegions, bses_flatMap_attach_eq, List.mem_append, List.mem_flatMap]
            exact Or.inl ⟨e, he, h⟩)
          (bses_allRegions_substGenerics_ty regArgs tyArgs trArgs e ρ hρe)
      · exact bsesRegInSubst_mono
          (fun _ h => by simp only [SymTy.allRegions, List.mem_append]; exact Or.inr h)
          (bses_allRegions_substGenerics_ty regArgs tyArgs trArgs output ρ hρo)
    | adt id rs ts cs trs =>
      intro ρ hρ
      simp only [SymTy.substGenerics, SymTy.allRegions, bses_flatMap_attach_eq,
        bses_map_attach_eq, List.mem_append, List.mem_map, List.mem_flatMap] at hρ
      rcases hρ with (⟨r, hr, rfl⟩ | ⟨_, ⟨e, he, rfl⟩, hρe⟩) | ⟨_, ⟨tr, htr, rfl⟩, hρtr⟩
      · exact Or.inl ⟨r, by simp [SymTy.allRegions, hr],
          by cases r with | free _ => rfl | bound d _ => cases d <;> rfl | body _ | erased => rfl⟩
      · have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        exact bsesRegInSubst_mono
          (fun _ h => by
            simp only [SymTy.allRegions, bses_flatMap_attach_eq, List.mem_append, List.mem_flatMap]
            exact Or.inl (Or.inr ⟨e, he, h⟩))
          (bses_allRegions_substGenerics_ty regArgs tyArgs trArgs e ρ hρe)
      · have : sizeOf tr < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt htr
        exact bsesRegInSubst_mono
          (fun _ h => by
            simp only [SymTy.allRegions, bses_flatMap_attach_eq, List.mem_append, List.mem_flatMap]
            exact Or.inr ⟨tr, htr, h⟩)
          (bses_allRegions_substGenerics_tr regArgs tyArgs trArgs tr ρ hρtr)
    | traitType tr _ =>
      intro ρ hρ; simp only [SymTy.substGenerics, SymTy.allRegions] at hρ
      exact bsesRegInSubst_mono (by simp [SymTy.allRegions])
        (bses_allRegions_substGenerics_tr regArgs tyArgs trArgs tr ρ hρ)
  termination_by sizeOf t
end

/-- Under `symTyRegionsBounded rs.length rawTy`, every non-erased region in
    `rawTy.substGenerics rs ts trs` already occurs in `SymTy.adt tyId rs ts cs trs`. -/
theorem substGenerics_containsRegion_of_bounded
    {tyId : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
    {cs : List Int} {trs : List SymTraitRef} {rawTy : SymTy}
    (hbnd : symTyRegionsBounded rs.length rawTy = true)
    {ρ : RegionVar} (hne : ρ ≠ .erased)
    (hcont : (rawTy.substGenerics rs ts trs).containsRegion ρ = true) :
    (SymTy.adt tyId rs ts cs trs).containsRegion ρ = true := by
  have hmem : ρ ∈ (rawTy.substGenerics rs ts trs).allRegions :=
    (SymTy.containsRegion_iff_mem_allRegions ρ _).mp hcont
  apply (SymTy.containsRegion_iff_mem_allRegions ρ _).mpr
  have hall := List.all_eq_true.mp hbnd
  rcases bses_allRegions_substGenerics_ty rs ts trs rawTy ρ hmem with
    ⟨r, hr, hreq⟩ | ⟨t, ht_mem, ht⟩ | ⟨tr', htr', hρtr⟩
  · have hrb := hall r hr
    cases r with
    | erased => exact absurd hreq hne
    | free rid =>
      have hlt : rid < rs.length := by simpa [regVarGenBounded] using hrb
      have hget_r : (rs[rid]?).getD (.free rid) = rs[rid]'hlt := by simp [hlt]
      have hρ_eq : ρ = rs[rid]'hlt := hreq.trans hget_r
      subst hρ_eq
      simp only [SymTy.allRegions, List.mem_append]
      exact Or.inl (Or.inl (List.getElem_mem hlt))
    | bound d rid =>
      cases d with
      | zero =>
        have hlt : rid < rs.length := by simpa [regVarGenBounded] using hrb
        have hget_r : (rs[rid]?).getD (.bound 0 rid) = rs[rid]'hlt := by simp [hlt]
        have hρ_eq : ρ = rs[rid]'hlt := hreq.trans hget_r
        subst hρ_eq
        simp only [SymTy.allRegions, List.mem_append]
        exact Or.inl (Or.inl (List.getElem_mem hlt))
      | succ _ => simp [regVarGenBounded] at hrb
    | body _ => simp [regVarGenBounded] at hrb
  · simp only [SymTy.allRegions, List.mem_append, List.mem_flatMap, List.mem_attach,
      true_and, Subtype.exists]
    exact Or.inl (Or.inr ⟨t, ht_mem, ht⟩)
  · simp only [SymTy.allRegions, List.mem_append, List.mem_flatMap, List.mem_attach,
      true_and, Subtype.exists]
    exact Or.inr ⟨tr', htr', hρtr⟩

/-- Discharges the second conjunct of `ExpandSymBAligned` for all $N$ branches of `ExpandSymEnum`
    from `checkCrateEnumFieldRegionsBounded krate = true`. -/
theorem expandSymEnum_fields_regions_subset
    {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω₁ : SymState} {t : SymLoanTarget} {tyId : TypeDeclId}
    {σ : SymId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {enumBranches : List ExpandEnumBranch}
    (hbndCrate : checkCrateEnumFieldRegionsBounded krate = true)
    (hread : t.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)))
    (hex : ExpandSymEnum krate opaqueAdts Ω₁ t tyId enumBranches) :
    ∀ br ∈ enumBranches, ∀ p ∈ br.fields, ∀ ρ, ρ ≠ .erased →
      p.2.containsRegion ρ = true →
      (SymTy.adt tyId rs ts cs trs).containsRegion ρ = true := by
  cases hex with
  | expandSym hread' _ _ _ _ _ _ _ _ _ =>
    rw [hread] at hread'; cases hread'
  | @expandSymB σ' rs' ts' cs' trs' td k_vs _ hread' _ _ _ htd _ harity henum _ hlen hbranches =>
    rw [hread] at hread'
    injection hread' with h1
    injection h1 with _ hty_eq
    injection hty_eq with _ hrs hts hcs htrs
    subst hrs; subst hts; subst hcs; subst htrs
    have htd_mem : some td ∈ krate.typeDecls.toList := by
      have htd_l : (krate.typeDecls.toList[tyId]?).join = some td := by simpa using htd
      cases hg : krate.typeDecls.toList[tyId]? with
      | none => rw [hg] at htd_l; cases htd_l
      | some o =>
        rw [hg] at htd_l
        cases o with
        | none => cases htd_l
        | some td₀ =>
          injection htd_l with h0; subst h0
          exact List.mem_of_getElem? hg
    have htd_chk := (List.all_eq_true.mp hbndCrate) (some td) htd_mem
    dsimp only at htd_chk
    rw [henum] at htd_chk
    dsimp only at htd_chk
    cases hnc : (td.generics.numConsts == 0) with
    | false => rw [hnc] at htd_chk; cases htd_chk
    | true =>
      rw [hnc] at htd_chk
      simp only [↓reduceIte] at htd_chk
      have hcs_nil : cs = [] :=
        List.eq_nil_of_length_eq_zero (harity.2.2.1.trans (beq_iff_eq.mp hnc))
      intro br hbr p hp ρ hne hcont
      obtain ⟨i, hget_i⟩ := List.mem_iff_getElem?.mp hbr
      have hi_lt : i < k_vs.length := hlen ▸ (List.getElem?_eq_some_iff.mp hget_i).1
      obtain ⟨_, _, _, _, _, ⟨rawTys, hraw16, hflds⟩, _⟩ := hbranches i hi_lt br hget_i
      have hvd_chk := (List.all_eq_true.mp htd_chk) (k_vs[i]'hi_lt) (List.getElem_mem hi_lt)
      have hraw16_nil :
          SymTy.ofLLBCTyList? krate 16 ((k_vs[i]'hi_lt).fields.map FieldDecl.ty) 0 = some rawTys := by
        subst hcs_nil
        exact hraw16
      rw [hraw16_nil] at hvd_chk
      have hp_snd : p.2 ∈ br.fields.map Prod.snd := List.mem_map_of_mem hp
      rw [hflds] at hp_snd
      obtain ⟨rawTy, hraw_mem, hraw_eq⟩ := List.mem_map.mp hp_snd
      have hrb : symTyRegionsBounded rs.length rawTy = true := by
        rw [harity.1]
        exact (List.all_eq_true.mp hvd_chk) rawTy hraw_mem
      exact substGenerics_containsRegion_of_bounded hrb hne (hraw_eq ▸ hcont)

end PureEnumSwitchHelpers

/-! ## Section 2: $N$-Variant `EnumVariantUnpackCoh` & Concrete `ExpandSymEnumBridge.step_sym` -/

section ConcreteEnumSwitchStepSym

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Exact non-vacuous $N$-variant `(adtCodec.unpackVariant?, HiCarrierBridge)` alignment:
    takes `sc.ctx.adtCodec.unpackVariant? = some (vid, disc, ⟨fieldTys, tup⟩)` and crate
    discriminant `Nodup` as explicit premises, yielding:
    1. `vid_br = vid ∧ brFieldTys = fieldTys` (for both `.sym` and `.symB`), and
    2. `a_hi.1 = vidFin` + field-by-field `FieldHiListCarrierRel` on `.sym`. -/
structure EnumVariantUnpackCoh
    (sc : CharonStateCtx T GF Eff pc krate fd) : Prop where
  unpack_variant_fields_eq :
    ∀ {tyId : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
      {cs : List Int} {trs : List SymTraitRef}
      {vid_br vid : VariantId} {disc : Int} {vd : VariantDecl}
      {brFieldTys fieldTys : List SymTy}
      {a_enum : sc.ctx.carrier (.adt tyId rs ts cs trs)}
      {tup : rightProdType (fieldTys.map sc.ctx.carrier)},
      (∀ td k_vs, (krate.typeDecls[tyId]?).join = some td → td.kind = .Enum k_vs →
        (k_vs.map (·.discriminant.value)).Nodup) →
      enumAdtVariantFields? krate sc.opaqueAdts tyId rs ts cs trs vid_br (some disc) sc.ctx.aliasFuel =
        some (vd, brFieldTys) →
      sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum = some (vid, disc, ⟨fieldTys, tup⟩) →
      vid_br = vid ∧ brFieldTys = fieldTys
  unpack_variant_hi_rel :
    ∀ {tyId : TypeDeclId} {vid : VariantId} {disc : Int}
      {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {fieldTys : List SymTy}
      {vars : List (EnumVariantHiSpec T GF Eff pc)} {hne : 0 < vars.length}
      {enumSem : SemTyInterp T GF pc}
      {brSem : EnumSemBridge pc vars enumSem} {vidFin : Fin vars.length}
      (_hdisc : (vars[vidFin]).disc = disc)
      (_henum : enumVariantFieldSymTys? sc.env.krate tyId vid disc rs ts cs trs = some fieldTys)
      (hres_fs : FieldHiListResolved sc.env fieldTys (vars[vidFin]).fields)
      (hres_adt : sc.env.resolve? (.adt tyId rs ts cs trs) = some (enumHiTyRelWithSem vars hne enumSem brSem))
      {a_enum : sc.ctx.carrier (.adt tyId rs ts cs trs)} {a_hi : EnumHiCarrier vars}
      {tup : rightProdType (fieldTys.map sc.ctx.carrier)},
      sc.bridge.rel (.adt tyId rs ts cs trs) (enumHiTyRelWithSem vars hne enumSem brSem) hres_adt a_enum a_hi →
      sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum = some (vid, disc, ⟨fieldTys, tup⟩) →
      ∃ (hvid : a_hi.1 = vidFin),
        FieldHiListCarrierRel sc.env sc.ctx sc.bridge.rel fieldTys (vars[vidFin]).fields hres_fs tup
          (cast (congrArg (fun k : Fin vars.length => (vars[k]).fields.HiTy) hvid) a_hi.2)

private theorem bses_bindSymPairsTyped?_unpackRightProd_eq
    {ctx : PolyTyCtx Eff krate fd} :
    ∀ (σs : List SymId) (tys : List SymTy)
      (tup : rightProdType (tys.map ctx.carrier)) (vals : SymValEnv ctx),
      σs.length = tys.length →
      bindSymPairsTyped? ctx (σs.zip tys) (unpackRightProd ctx tys tup) vals =
        bindSymsRightProd? ctx σs tys tup vals
  | [], [], _, vals, _ => rfl
  | [s], [t], a, vals, _ => by
    simp [unpackRightProd, bindSymPairsTyped?, bindSymsRightProd?]
  | _ :: _ :: _, [], _, _, h | [], _ :: _, _, _, h | [_], _ :: _ :: _, _, _, h | _ :: _ :: _, [_], _, _, h => by
    simp at h
  | s₁ :: s₂ :: ss, t₁ :: t₂ :: ts, (a₁, atl), vals, hlen => by
    simp only [List.zip_cons_cons, unpackRightProd, bindSymPairsTyped?, bindSymsRightProd?]
    exact bses_bindSymPairsTyped?_unpackRightProd_eq (s₂ :: ss) (t₂ :: ts) atl
      (vals.insert s₁ t₁ a₁) (Nat.succ.inj hlen)

private theorem bses_bindSymsRightProd?_some_of_length
    {ctx : PolyTyCtx Eff krate fd} :
    ∀ (σs : List SymId) (tys : List SymTy)
      (tup : rightProdType (tys.map ctx.carrier)) (vals : SymValEnv ctx),
      σs.length = tys.length →
      ∃ vals', bindSymsRightProd? ctx σs tys tup vals = some vals'
  | [], [], _, vals, _ => ⟨vals, rfl⟩
  | [s], [t], a, vals, _ => ⟨vals.insert s t a, rfl⟩
  | _ :: _ :: _, [], _, _, h | [], _ :: _, _, _, h | [_], _ :: _ :: _, _, _, h | _ :: _ :: _, [_], _, _, h => by
    simp at h
  | s₁ :: s₂ :: ss, t₁ :: t₂ :: ts, (a₁, atl), vals, hlen => by
    dsimp only [bindSymsRightProd?]
    exact bses_bindSymsRightProd?_some_of_length (s₂ :: ss) (t₂ :: ts) atl
      (vals.insert s₁ t₁ a₁) (Nat.succ.inj hlen)

private theorem bses_bindSymsRightProd?_pres_ne
    {ctx : PolyTyCtx Eff krate fd} :
    ∀ (σs : List SymId) (tys : List SymTy)
      (tup : rightProdType (tys.map ctx.carrier)) (vals vals' : SymValEnv ctx) (s : SymId),
      s ∉ σs →
      bindSymsRightProd? ctx σs tys tup vals = some vals' →
      (∀ τ, vals' s τ = vals s τ) ∧ (∀ ℓ τ₀, vals'.stat ℓ τ₀ = vals.stat ℓ τ₀)
  | [], [], _, vals, vals', _, _, hb => by
    injection hb with h; subst h; exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | [s₁], [t₁], a, vals, vals', s, hns, hb => by
    dsimp only [bindSymsRightProd?] at hb
    injection hb with h; subst h
    have hne : s ≠ s₁ := fun heq => hns (heq ▸ .head _)
    exact ⟨fun τ => SymValEnv.insert_ne vals t₁ τ a (Or.inl hne), fun _ _ => rfl⟩
  | [], _ :: _, _, _, _, _, _, hb | _ :: _ :: _, [], _, _, _, _, _, hb
  | [_], _ :: _ :: _, _, _, _, _, _, hb | _ :: _ :: _, [_], _, _, _, _, _, hb => by
    simp [bindSymsRightProd?] at hb
  | s₁ :: s₂ :: ss, t₁ :: t₂ :: ts, (a₁, atl), vals, vals', s, hns, hb => by
    dsimp only [bindSymsRightProd?] at hb
    have hne₁ : s ≠ s₁ := fun heq => hns (heq ▸ .head _)
    have hns' : s ∉ s₂ :: ss := fun hm => hns (.tail _ hm)
    obtain ⟨hp, hst⟩ := bses_bindSymsRightProd?_pres_ne (s₂ :: ss) (t₂ :: ts) atl
      (vals.insert s₁ t₁ a₁) vals' s hns' hb
    exact ⟨fun τ => (hp τ).trans (SymValEnv.insert_ne vals t₁ τ a₁ (Or.inl hne₁)), hst⟩

private theorem bses_zip_fst_snd_eq :
    ∀ (ps : List (SymId × SymTy)), (ps.map Prod.fst).zip (ps.map Prod.snd) = ps
  | [] => rfl
  | (_, _) :: tl => congrArg (_ :: ·) (bses_zip_fst_snd_eq tl)

private theorem bses_mkSym_eq_sym_of_noBor :
    ∀ (ps : List (SymId × SymTy)),
      (∀ p ∈ ps, p.2.hasBorrows = false) →
      (ps.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f) =
        (ps.map fun (σ_f, ty_f) => SymVal.sym σ_f ty_f)
  | [], _ => rfl
  | (s, t) :: tl, h => by
    have ht : t.hasBorrows = false := h (s, t) (.head _)
    simp only [List.map_cons, SymVal.mkSym, ht, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (_ :: ·) (bses_mkSym_eq_sym_of_noBor tl fun p hp => h p (.tail _ hp))

private theorem bses_eqUpToErasedRegions_adt_inv
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
    {trs : List SymTraitRef} {τ₂ : SymTy}
    (h : (SymTy.adt id rs ts cs trs).eqUpToErasedRegions τ₂ = true) :
    ∃ rs₂ ts₂ trs₂,
      τ₂ = .adt id rs₂ ts₂ cs trs₂ ∧
      (SymTy.adt id rs ts cs trs).eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true := by
  have he := (eqUpToErasedRegions_iff (.adt id rs ts cs trs) τ₂).mp h
  cases τ₂ with
  | adt id₂ rs₂ ts₂ cs₂ trs₂ =>
    simp only [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at he
    injection he with hid _ _ hcs _
    subst hid; subst hcs
    exact ⟨rs₂, ts₂, trs₂, rfl, h⟩
  | _ => simp [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at he

private theorem bses_heq_prod_mk {α₁ α₂ β₁ β₂ : Type} {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₂}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) :
    HEq (a₁, b₁) (a₂, b₂) := by
  subst hα; subst hβ; cases ha; cases hb; rfl

private theorem bses_evalSymValTuple_heq_erased
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals : SymValEnv ctx} :
    ∀ {σs : List SymId} {tys₁ tys₂ : List SymTy}
      {tup₁ : rightProdType (tys₁.map ctx.carrier)},
      σs.length = tys₁.length →
      tys₁.length = tys₂.length →
      EnvBindsRightProd vals σs tys₁ tup₁ →
      (∀ i (h1 : i < tys₁.length) (h2 : i < tys₂.length),
        tys₁[i].eqUpToErasedRegions tys₂[i] = true ∧
        ctx.carrier tys₁[i] = ctx.carrier tys₂[i]) →
      (∀ ty ∈ tys₁, ty.hasBorrows = false) →
      ∃ tup₂ : rightProdType (tys₂.map ctx.carrier),
        HEq tup₂ tup₁ ∧
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω vals
          ((σs.zip tys₁).map fun (σ', ty) => .sym σ' ty) tys₂ tup₂
  | [], [], [], (), _, _, _, _, _ => ⟨(), HEq.rfl, .nil⟩
  | [s], [t₁], [t₂], a₁, _, _, hb, hpt, _ => by
    have ⟨heq_r, heq_c⟩ := hpt 0 (by simp) (by simp)
    dsimp only [EnvBindsRightProd] at hb
    refine ⟨cast heq_c a₁, cast_heq heq_c a₁, ?_⟩
    exact .single (.sym hb heq_r heq_c)
  | s₁ :: s₂ :: ss, t₁ :: t₁' :: ts₁, t₂ :: t₂' :: ts₂, (a₁, atl₁), hlen1, hlen2, hb, hpt, hnb => by
    rcases hb with ⟨hb₁, hbtl⟩
    have ⟨heq_r0, heq_c0⟩ := hpt 0 (by simp) (by simp)
    obtain ⟨atl₂, hheq_tl, hev_tl⟩ := bses_evalSymValTuple_heq_erased
      (σs := s₂ :: ss) (tys₁ := t₁' :: ts₁) (tys₂ := t₂' :: ts₂) (tup₁ := atl₁)
      (Nat.succ.inj hlen1) (Nat.succ.inj hlen2) hbtl
      (fun i h1 h2 => hpt (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      (fun ty hty => hnb ty (.tail _ hty))
    exact ⟨(cast heq_c0 a₁, atl₂),
      bses_heq_prod_mk heq_c0.symm (type_eq_of_heq hheq_tl) (cast_heq heq_c0 a₁) hheq_tl,
      .cons (.sym hb₁ heq_r0 heq_c0) hev_tl⟩
  | [], _ :: _, _, _, h1, _, _, _, _ | _ :: _, [], _, _, h1, _, _, _, _ => by simp at h1
  | [_], _ :: _ :: _, _, _, h1, _, _, _, _ | _ :: _ :: _, [_], _, _, h1, _, _, _, _ => by simp at h1
  | [_], [_], [], _, _, h2, _, _, _ | [_], [_], _ :: _ :: _, _, _, h2, _, _, _ => by simp at h2
  | _ :: _ :: _, _ :: _ :: _, [], _, _, h2, _, _, _ | _ :: _ :: _, _ :: _ :: _, [_], _, _, h2, _, _, _ => by
    simp at h2

private theorem bses_evalSymVal_sym_congr_env
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals₁ vals₂ : SymValEnv ctx}
    {σ : SymId} {τ_old : SymTy}
    (hpres : ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀)
    (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub)
    (hev : EvalSymVal krate opaqueAdts ctx sglobSig Ω vals₁ (.sym σ τ_old) τ_sub a_sub) :
    EvalSymVal krate opaqueAdts ctx sglobSig Ω vals₂ (.sym σ τ_old) τ_sub a_sub := by
  cases hev with
  | sym h1 h2 h3 => exact .sym ((hpres τ_old).trans h1) h2 h3
  | symSliceAsArray h1 h2 h3 => exact .symSliceAsArray ((hpres _).trans h1) h2 h3
  | @pattern _ base _ _ hb he =>
    exact .pattern (bses_evalSymVal_sym_congr_env hpres base _ hb) he
termination_by sizeOf τ_sub

private theorem bses_evalSymVal_variant_hole
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {vals₁ vals₂ : SymValEnv ctx}
    (hadt_erase : AdtCodecEraseCoh krate opaqueAdts ctx)
    {σ : SymId} {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
    {cs : List Int} {trs : List SymTraitRef}
    {vid : VariantId} {disc : Int} {vd : VariantDecl} {fieldTys : List SymTy} {σs : List SymId}
    (hvd : enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) ctx.aliasFuel =
      some (vd, fieldTys))
    (hnoBor : ∀ ty ∈ fieldTys, ty.hasBorrows = false)
    (hlen : σs.length = fieldTys.length)
    {a_adt : ctx.carrier (.adt id rs ts cs trs)}
    (hget_old : vals₁ σ (.adt id rs ts cs trs) = some a_adt)
    {tup : rightProdType (fieldTys.map ctx.carrier)}
    (hunp : ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt = some (vid, disc, ⟨fieldTys, tup⟩))
    (hbind : EnvBindsRightProd vals₂ σs fieldTys tup)
    (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub)
    (hev : EvalSymVal krate opaqueAdts ctx sglobSig Ω vals₁
      (.sym σ (.adt id rs ts cs trs)) τ_sub a_sub) :
    EvalSymVal krate opaqueAdts ctx sglobSig Ω' vals₂
      (.variant id vid disc ((σs.zip fieldTys).map fun (σ', ty) => SymVal.sym σ' ty)) τ_sub a_sub := by
  cases hev with
  | @pattern _ base _ _ hb he =>
    exact .pattern
      (bses_evalSymVal_variant_hole hadt_erase hvd hnoBor hlen hget_old hunp hbind base _ hb) he
  | sym h1 h2 h3 =>
    rw [hget_old] at h1
    have h_eq := Option.some.inj h1
    subst h_eq
    obtain ⟨rs₂, ts₂, trs₂, rfl, heq_adt⟩ := bses_eqUpToErasedRegions_adt_inv h2
    obtain ⟨fieldTys₂, hvd₂, hlen2, hpt⟩ :=
      expandAdt_enum_fields_erase ctx id rs ts cs trs rs₂ ts₂ trs₂ vid disc vd fieldTys heq_adt hvd
    obtain ⟨tup₂, hheq_tup, hev_tup⟩ :=
      bses_evalSymValTuple_heq_erased hlen hlen2 hbind hpt hnoBor
    have hpack := hadt_erase.packVariant_erase id rs ts cs trs rs₂ ts₂ trs₂
      vid disc disc vd vd fieldTys fieldTys₂ tup a_adt heq_adt hvd hvd₂ hunp h3 tup₂ hheq_tup
    exact EvalSymVal.enumAdt hvd₂ hev_tup hpack
termination_by sizeOf τ_sub

private theorem bses_sym_mem_of_symHole_read? {Ω : SymState} {h_scrut : SymHole}
    {σ : SymId} {τ : SymTy} (hread : h_scrut.read? Ω = some (.sym σ τ)) :
    Ω.containsSym σ := by
  have hplug : ∀ C : SymValCtx, (C.plug (.sym σ τ)).containsSym σ = true := fun C => by
    induction C with
    | hole => simp [SymValCtx.plug, SymVal.containsSym]
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      simpa [SymValCtx.plug, SymVal.containsSym] using ih
    | tuple _ C _ ih | variant _ _ _ _ C _ ih | array _ _ C _ ih | slice _ _ C _ ih =>
      simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach,
        _root_.true_and, Subtype.exists]
      exact ⟨C.plug (.sym σ τ), by simp, ih⟩
  cases h_scrut with
  | localHole x C =>
    simp only [SymHole.read?] at hread
    cases hx : Ω.getLocal? x <;> simp [hx] at hread
    rename_i sl; cases sl <;> simp at hread
    rename_i v₀
    rw [SymValCtx.extract?_eq_some_iff] at hread
    subst hread
    exact Or.inl ⟨x, C.plug (.sym σ τ), hx, hplug C⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hread
    cases hu : Ω.getAnon? u <;> simp [hu] at hread
    rename_i v₀
    rw [SymValCtx.extract?_eq_some_iff] at hread
    subst hread
    exact Or.inr (Or.inl ⟨u, C.plug (.sym σ τ), hu, hplug C⟩)

private theorem bses_getElem?_zip_eq_some {α β : Type} {a : α} {b : β} :
    ∀ (xs : List α) (ys : List β) (i : Nat),
      (xs.zip ys)[i]? = some (a, b) → xs[i]? = some a ∧ ys[i]? = some b
  | [], _, _, h | _, [], _, h => by simp at h
  | _ :: _, _ :: _, 0, h => by
    simp only [List.zip_cons_cons, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨congrArg some h.1, congrArg some h.2⟩
  | _ :: xs, _ :: ys, i + 1, h => by
    simp only [List.zip_cons_cons, List.getElem?_cons_succ] at h
    exact bses_getElem?_zip_eq_some xs ys i h

private theorem bses_mem_zip_of_getElem? {α β : Type} :
    ∀ {xs : List α} {ys : List β} {i : Nat} {a : α} {b : β},
      xs[i]? = some a → ys[i]? = some b → (a, b) ∈ xs.zip ys
  | [], _, _, _, _, hx, _ => by simp at hx
  | _, [], _, _, _, _, hy => by simp at hy
  | _ :: _, _ :: _, 0, _, _, hx, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
    subst hx; subst hy; exact .head _
  | _ :: _, _ :: _, _ + 1, _, _, hx, hy =>
    .tail _ (bses_mem_zip_of_getElem? hx hy)

private theorem bses_ownValLoanFrac_congr_syms {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {F : BorShrFracMap} {σs : List SymId} {tys : List SymTy} {vs : List LLBCVal} {k : Nat}
    (hΓ : ∀ s ∈ σs, Γ₂.get? s = Γ₁.get? s) :
    OwnValLoanFracList env L Γ₁ Γ_symB S γt F k
      ((σs.zip tys).map fun (σ', ty) => .sym σ' ty) tys vs ⊢@{IProp GF}
    OwnValLoanFracList env L Γ₂ Γ_symB S γt F k
      ((σs.zip tys).map fun (σ', ty) => .sym σ' ty) tys vs := by
  induction σs generalizing tys vs k with
  | nil =>
    simp only [List.zip_nil_left, List.map_nil]
    unfold OwnValLoanFracList
    cases tys <;> cases vs <;>
      rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
  | cons s ss ih =>
    cases tys with
    | nil =>
      simp only [List.zip_nil_right, List.map_nil]
      unfold OwnValLoanFracList
      cases vs <;>
        rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
    | cons t ts =>
      cases vs with
      | nil =>
        simp only [List.zip_cons_cons, List.map_cons]
        unfold OwnValLoanFracList
        rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
      | cons v vs =>
        simp only [List.zip_cons_cons, List.map_cons]
        refine (OwnValLoanFracList_cons_iff env L Γ₁ Γ_symB S γt F k
          (.sym s t) _ t ts v vs).1.trans ?_
        refine (BI.sep_mono ?_ (ih (k := k + 1) fun s' hs' => hΓ s' (.tail _ hs'))).trans
          (OwnValLoanFracList_cons_iff env L Γ₂ Γ_symB S γt F k (.sym s t) _ t ts v vs).2
        unfold OwnValLoanFrac
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
        cases env.resolve? t with
        | none => iintro H; iexact H
        | some H_t =>
          iintro ⟨%a_t, %hb, Hown⟩
          iexists a_t
          isplitr
          · ipureintro
            rcases hb with ⟨b, hg, hH, hval⟩
            exact ⟨b, (hΓ s (.head _)).trans hg, hH, hval⟩
          · iexact Hown

private theorem bses_peek_F_abs_len
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜∀ A ∈ Ω.abs, A.entries.length = (wit.F_abs A.id).length⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj,
    %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hextPin⟩,
    Hrest⟩
  isplitr
  · ipureintro; exact fun A hA => (hfAbsFree.2.2.1 A hA).2.1.symm
  · isplitr; · ipureintro; exact hwf
    isplitr; · ipureintro; exact hcoh
    isplitr; · ipureintro; exact hinj
    isplitr; · ipureintro
               exact ⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hextPin⟩
    iexact Hrest

/-- Concrete 20-conjunct `CharonStateInterp` proof of $N$-variant `ExpandSymEnumBridge.step_sym`
    for any `SymHole` scrutinee `h_scrut` under `CharonFunStaticWf`, `CharonAdtStaticWf`,
    `ExpandAdtUpstreamDelta`, `EnumVariantUnpackCoh`, and `CharonExtPinExprStable`. -/
theorem CharonStateInterp_expandSymEnum_step_sym
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (hvarCoh : EnumVariantUnpackCoh sc)
    {extPin : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPin)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω₁ : SymState) (h_scrut : SymHole) (tyId : TypeDeclId) (σ : SymId)
    (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (enumBranches : List ExpandEnumBranch) (env₁ : SymExecEnv sc.ctx)
    (a_enum : sc.ctx.carrier (.adt tyId rs ts cs trs))
    (vid : VariantId) (disc : Int) (fieldTys : List SymTy)
    (tup : rightProdType (fieldTys.map sc.ctx.carrier)) (br : ExpandEnumBranch)
    (hnd_krate : ∀ td k_vs, (krate.typeDecls[tyId]?).join = some td → td.kind = .Enum k_vs →
      (k_vs.map (·.discriminant.value)).Nodup)
    (hsym : h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)))
    (hex : ExpandSymEnum krate sc.opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches)
    (ha : env₁.vals σ (.adt tyId rs ts cs trs) = some a_enum)
    (hunp : sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum = some (vid, disc, ⟨fieldTys, tup⟩))
    (hfind : enumBranches.find? (fun b => b.disc == disc) = some br) :
    ∃ Γ_br : SymValEnv sc.ctx,
      bindSymPairsTyped? sc.ctx br.fields (unpackRightProd sc.ctx fieldTys tup) env₁.vals = some Γ_br ∧
      (CharonStateInterp sc γt γf fr Ω₁ env₁ extPin ⊢@{IProp GF}
        |={⊤}=> CharonStateInterp sc γt γf fr br.state (env₁.withVals (fun _ => Γ_br)) extPin) := by
  let hbcoh : ExpandSymBEnvCoherent sc := mkExpandSymBEnvCoherent hwf hadtWf
  obtain ⟨td, k_vs, vd, _, _, _, _, hbr_disc, _, _, hnd_σs, hfresh_p, hen_fuel, hsym_br⟩ :=
    expandSymEnum_branch_to_variantFields hadtWf.aliasFuel_le (Or.inl hsym) hex hfind
  obtain ⟨hnoBor_p, hrep_raw⟩ := hsym_br hsym
  obtain ⟨hvid_eq, hflds_eq⟩ := hvarCoh.unpack_variant_fields_eq hnd_krate hen_fuel hunp
  subst hvid_eq
  have hen_ft : enumAdtVariantFields? krate sc.opaqueAdts tyId rs ts cs trs br.variantId (some disc)
      sc.ctx.aliasFuel = some (vd, fieldTys) := hflds_eq ▸ hen_fuel
  let σs : List SymId := br.fields.map Prod.fst
  have hlen_σs : σs.length = fieldTys.length := by
    rw [← hflds_eq]; simp [σs]
  have hzip_eq : σs.zip fieldTys = br.fields := by
    rw [← hflds_eq]; exact bses_zip_fst_snd_eq br.fields
  have hnoBor_ft : ∀ ty ∈ fieldTys, ty.hasBorrows = false := by
    rw [← hflds_eq]
    intro ty hty
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hty
    exact hnoBor_p p hp
  have hfresh : ∀ s ∈ σs, Ω₁.SymFresh s := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    exact hfresh_p p hp
  obtain ⟨Γ_br, hbind_rp⟩ := bses_bindSymsRightProd?_some_of_length σs fieldTys tup env₁.vals hlen_σs
  have hbind_pairs :
      bindSymPairsTyped? sc.ctx br.fields (unpackRightProd sc.ctx fieldTys tup) env₁.vals = some Γ_br := by
    rw [← hzip_eq, bses_bindSymPairsTyped?_unpackRightProd_eq σs fieldTys tup env₁.vals hlen_σs]
    exact hbind_rp
  have hnot_σs : ∀ s ∉ σs, ∀ τ, Γ_br s τ = env₁.vals s τ :=
    fun s hs τ => (bses_bindSymsRightProd?_pres_ne σs fieldTys tup env₁.vals Γ_br s hs hbind_rp).1 τ
  have hstat_eq' : ∀ ℓ τ₀, Γ_br.stat ℓ τ₀ = env₁.vals.stat ℓ τ₀ := by
    have hst : ∀ (ss : List SymId) (ts_f : List SymTy)
        (tp : rightProdType (ts_f.map sc.ctx.carrier)) (v₀ v₁ : SymValEnv sc.ctx),
        bindSymsRightProd? sc.ctx ss ts_f tp v₀ = some v₁ → v₁.stat = v₀.stat := by
      intro ss
      induction ss with
      | nil => intro ts_f _ v₀ v₁ hb; cases ts_f <;> simp [bindSymsRightProd?] at hb; subst hb; rfl
      | cons s₁ ss ih =>
        intro ts_f tp v₀ v₁ hb
        cases ts_f with
        | nil => simp [bindSymsRightProd?] at hb
        | cons t₁ ts_f =>
          cases ss with
          | nil =>
            cases ts_f <;> simp [bindSymsRightProd?] at hb
            subst hb; rfl
          | cons s₂ ss =>
            cases ts_f with
            | nil => simp [bindSymsRightProd?] at hb
            | cons t₂ ts_f =>
              rcases tp with ⟨a₁, atl⟩
              exact ih (t₂ :: ts_f) atl (v₀.insert s₁ t₁ a₁) v₁ hb
    intro ℓ τ₀; rw [hst σs fieldTys tup env₁.vals Γ_br hbind_rp]
  refine ⟨Γ_br, hbind_pairs, ?_⟩
  let fs : List SymVal := (σs.zip fieldTys).map fun (σ', ty) => SymVal.sym σ' ty
  let w : SymVal := .variant tyId br.variantId disc fs
  have hupd : (SymLoanTarget.symHole h_scrut).replaceWithVal? Ω₁ w = some br.state := by
    have hmk_eq :
        (br.fields.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f) = fs := by
      rw [bses_mkSym_eq_sym_of_noBor br.fields hnoBor_p, ← hzip_eq]
    simpa [w, hmk_eq] using hrep_raw
  let env' := env₁.withVals (fun _ => Γ_br)
  have hlook : (SymLoanTarget.symHole h_scrut).read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) := hsym
  have huniq : ∀ aid, (SymLoanTarget.symHole h_scrut).absId? = some aid → Ω₁.UniqueAbsAt aid := by
    intro _ h; cases h
  have hnonHole : ∀ aid idx C, (SymLoanTarget.symHole h_scrut) = .absHole aid idx C → C ≠ .hole := by
    intro _ _ _ h; cases h
  iintro Hst
  icases (CharonStateInterp_unfold sc γt γf fr Ω₁ env₁ extPin).1 $$ Hst with ⟨%wit0, Hbody0⟩
  icases (CharonStateInterpBody_evacuateForExpand sc γt γf fr Ω₁ env₁ wit0 (σs := σs) hfresh extPin)
    $$ Hbody0 with ⟨%wit, %⟨hnot_comp, hnot_valSym⟩, Hbody⟩
  icases (CharonStateInterpBody_peek_pure sc γt γf fr Ω₁ env₁ wit extPin)
    $$ Hbody with ⟨%⟨hwf₁, hcoh, _, _, hfr_backs_orig⟩, Hbody⟩
  icases (bses_peek_F_abs_len sc γt γf fr Ω₁ env₁ wit extPin)
    $$ Hbody with ⟨%hF_len, Hbody⟩
  obtain ⟨H_adt, hres_adt, a_adt_hi, a_adt_l1, hb_adt, hev_adt, hrel_adt⟩ :=
    ExpandSymAdtProp.of_target hlook (fun _ h => by cases h) wit hcoh
  have ha_eq : a_adt_l1 = a_enum := Option.some.inj (hev_adt.symm.trans ha)
  subst a_adt_l1
  have hbr_mem : br ∈ enumBranches := List.mem_of_find?_eq_some hfind
  have hwf' : StateWF krate sc.opaqueAdts sc.ext br.state :=
    StateWF.expandSymEnum_sym hwf₁ ⟨σ, rs, ts, cs, trs, hlook⟩ hex br hbr_mem
  have hΩ'_map : { br.state with abs := br.state.abs.map fun A : RegionAbs =>
      { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } } = br.state := by
    have hfl : ∀ es : List AbsProjEntry,
        (es.flatMap fun e => if (false : Bool) then [e] else [e]) = es := by
      intro es; induction es with
      | nil => rfl
      | cons e tl ih => exact congrArg (e :: ·) ih
    rcases br.state with ⟨locs, ans, stats, absL⟩
    dsimp only
    congr 1
    induction absL with
    | nil => rfl
    | cons A tl ih =>
      rcases A with ⟨aid, regs, pars, ents, cend⟩
      rw [List.map_cons]; dsimp only; rw [hfl, ih]
  have hv_nl : (SymVal.sym σ (.adt tyId rs ts cs trs)).hasLoans = false := by
    rw [SymVal.hasLoans.eq_def]
  have hv_nbsr : ∀ ℓ, (SymVal.sym σ (.adt tyId rs ts cs trs)).containsBorrowShrRes ℓ = false :=
    fun _ => by rw [SymVal.containsBorrowShrRes.eq_def]
  have hv_nbm : ∀ ℓ, (SymVal.sym σ (.adt tyId rs ts cs trs)).containsBorrowMut ℓ = false :=
    fun _ => by rw [SymVal.containsBorrowMut.eq_def]
  have hv_pl : (SymVal.sym σ (.adt tyId rs ts cs trs)).isPlain = true := by
    rw [SymVal.isPlain.eq_def]
  have hw_nl : w.hasLoans = false := by
    rw [SymVal.hasLoans.eq_def]
    simp only [w, fs, List.any_eq_false, List.mem_attach, _root_.true_implies]
    rintro ⟨f, hf⟩; dsimp only
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hf
    rw [SymVal.hasLoans.eq_def]; simp
  have hw_nbsr : ∀ ℓ, w.containsBorrowShrRes ℓ = false := fun ℓ => by
    rw [SymVal.containsBorrowShrRes.eq_def]
    simp only [w, fs, List.any_eq_false, List.mem_attach, _root_.true_implies]
    rintro ⟨f, hf⟩; dsimp only
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hf
    rw [SymVal.containsBorrowShrRes.eq_def]; simp
  have hw_nbm : ∀ ℓ, w.containsBorrowMut ℓ = false := fun ℓ => by
    rw [SymVal.containsBorrowMut.eq_def]
    simp only [w, fs, List.any_eq_false, List.mem_attach, _root_.true_implies]
    rintro ⟨f, hf⟩; dsimp only
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hf
    rw [SymVal.containsBorrowMut.eq_def]; simp
  have hnobox : boxDerefPtrPlacesInVal w = [] := by
    rw [boxDerefPtrPlacesInVal.eq_def]
    simp only [w, fs, List.flatMap_eq_nil_iff, List.mem_attach, _root_.true_implies]
    rintro ⟨f, hf⟩; dsimp only
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hf
    rw [boxDerefPtrPlacesInVal.eq_def]
  have hw_pl : w.isPlain = true := by
    rw [SymVal.isPlain.eq_def]
    simp only [w, fs, List.all_eq_true, List.mem_attach, _root_.true_implies]
    rintro ⟨f, hf⟩; dsimp only
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hf
    rw [SymVal.isPlain.eq_def]
  have hw_noSymB : ∀ σ₀ τ₀, ¬ symValContainsSymBTy σ₀ τ₀ w := by
    intro σ₀ τ₀ hc
    dsimp only [w] at hc
    cases hc with
    | variant hmem hsub =>
      obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hmem
      cases hsub
  have hw_all_syms : ∀ s, w.containsSym s = true → s ∈ σs := fun s hs => by
    rw [SymVal.containsSym.eq_def] at hs
    simp only [w, fs, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hs
    obtain ⟨f, hf, hmf⟩ := hs
    obtain ⟨⟨sᵢ, _⟩, hmz, rfl⟩ := List.mem_map.mp hf
    simp only [SymVal.containsSym, beq_iff_eq] at hmf
    subst hmf; exact (List.of_mem_zip hmz).1
  have habs_eq : br.state.abs = Ω₁.abs := SymHole.write?_abs_eq (h := h_scrut) hupd
  have hstat_loans_eq : br.state.staticLoans = Ω₁.staticLoans := by
    have hp := symExpand_replaceWithVal?_pure_any (sc_op := sc.opaqueAdts) (ext := sc.ext) (krate := krate)
      (fun _ => false) (fun e => [e]) (fun _ h => by cases h) (fun _ h => by cases h)
      (Or.inl ⟨σ, .adt tyId rs ts cs trs, rfl⟩) hv_nl hv_nbsr hv_nbm
      hlook huniq hnonHole hw_nl hw_nbsr hw_nbm hupd
    simpa [hΩ'_map] using hp.1
  have hmut_c : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω₁ →
      MutLoanSlotTyCoherent sc.env wit.L wit.U br.state := fun hmut => by
    have hp := symExpand_replaceWithVal?_pure_any (sc_op := sc.opaqueAdts) (ext := sc.ext) (krate := krate)
      (fun _ => false) (fun e => [e]) (fun _ h => by cases h) (fun _ h => by cases h)
      (Or.inl ⟨σ, .adt tyId rs ts cs trs, rfl⟩) hv_nl hv_nbsr hv_nbm
      hlook huniq hnonHole hw_nl hw_nbsr hw_nbm hupd
    have hhas_m : ∀ ℓ ty, hasLoanMutAt br.state ℓ ty → hasLoanMutAt Ω₁ ℓ ty := by
      simpa [hΩ'_map] using hp.2.2.2.2.2.1
    have hcompat_m : ∀ ℓ τ₂, loanMutEraseTyCompat Ω₁ ℓ τ₂ = true →
        loanMutEraseTyCompat br.state ℓ τ₂ = true := by
      simpa [hΩ'_map] using hp.2.2.2.2.2.2.1
    intro A₁ hA₁ e₁ he₁ ℓ v heq hnl
    rw [habs_eq] at hA₁
    obtain ⟨τ₂, hpt₂, hcomp, hwf_sl, hmatch⟩ := hmut A₁ hA₁ e₁ he₁ ℓ v heq hnl
    exact ⟨τ₂, hpt₂, hcompat_m ℓ τ₂ hcomp, hwf_sl, fun ty hty => hmatch ty (hhas_m ℓ ty hty)⟩
  have hσ_mem : Ω₁.containsSym σ := bses_sym_mem_of_symHole_read? hsym
  have h_hole_old : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals
        (.sym σ (.adt tyId rs ts cs trs)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig br.state env'.vals w τ_sub a_sub :=
    bses_evalSymVal_variant_hole hadtWf.adtCodecEraseCoh hen_ft hnoBor_ft hlen_σs ha hunp
      (EnvBindsRightProd_of_bindSymsRightProd hnd_σs hbind_rp)
  have h_hole_new : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig br.state env'.vals
        (.sym σ (.adt tyId rs ts cs trs)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig br.state env'.vals w τ_sub a_sub :=
    fun τ_sub a_sub hev =>
      have hσ_not : σ ∉ σs := fun hm => hfresh σ hm hσ_mem
      have hev_env := bses_evalSymVal_sym_congr_env
        (fun τ₀ => (hnot_σs σ hσ_not τ₀).symm) τ_sub a_sub hev
      h_hole_old τ_sub a_sub (evalSymVal_plain_congr_state hev_env hv_pl)
  have hbr3 := anonBranch3_wand_replace_of_sym_any sc hbcoh wit.L γt wit.slotRes wit.slotRes wit.U
    hcoh hfresh hres_adt a_adt_hi a_enum ha hrel_adt hw_pl hnobox
    (fun _ _ h => by dsimp only [w] at h; cases h) (fun _ h => by cases h) hnot_σs h_hole_old
  have hval_pure :
      ∀ (_hv : (SymVal.sym σ (.adt tyId rs ts cs trs)).hasNoSymB = true),
        ∃ Γ_sym : SymValTypedEnv T GF Eff pc,
          (∀ s ∉ σs, Γ_sym.get? s = wit.Γ.get? s) ∧
          (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → SymBindingCoherent sc.env sc.ctx sc.bridge Γ_sym env'.vals s₀ τ₀) ∧
          (∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b w → False) ∧
          (∀ o L' ℓ_p, valSymBShrFracSum o wit.Γ_symB L' ℓ_p w =
            valSymBShrFracSum o wit.Γ_symB L' ℓ_p (.sym σ (.adt tyId rs ts cs trs))) ∧
          (∀ (Γ_in Γ_out : SymValTypedEnv T GF Eff pc) (F_h : BorShrFracMap) (τ_h : SymTy) (v_sub : LLBCVal),
            (ovsStripPatternsCore τ_h).eqUpToErasedRegions (ovsStripPatternsCore (.adt tyId rs ts cs trs)) = true →
            (∀ s, (SymVal.sym σ (.adt tyId rs ts cs trs)).containsSym s = true → Γ_in.get? s = wit.Γ.get? s) →
            (∀ s, w.containsSym s = true → Γ_out.get? s = Γ_sym.get? s) →
            OwnValLoanFrac sc.env wit.L Γ_in wit.Γ_symB wit.S γt F_h (.sym σ (.adt tyId rs ts cs trs)) τ_h v_sub ⊢@{IProp GF}
              OwnValLoanFrac sc.env wit.L Γ_out wit.Γ_symB wit.S γt F_h w τ_h v_sub) := fun _ => by
    obtain ⟨vars, hne, enumSem, brSem, vidFin, hdisc_v, henum_eq, hH_eq, hres_fs⟩ :=
      hwf.hiBridge.enumResolves tyId br.variantId disc rs ts cs trs vd fieldTys H_adt hen_ft hres_adt
    subst hH_eq
    obtain ⟨hvid_hi, hcar_fs⟩ :=
      hvarCoh.unpack_variant_hi_rel hdisc_v henum_eq hres_fs hres_adt hrel_adt hunp
    let a_vid : (vars[vidFin]).fields.HiTy :=
      cast (congrArg (fun k : Fin vars.length => (vars[k]).fields.HiTy) hvid_hi) a_adt_hi.2
    have hins_ex :
        ∃ Γ_sym : SymValTypedEnv T GF Eff pc,
          (∀ s ∉ σs, Γ_sym.get? s = wit.Γ.get? s) ∧
          BindSymFieldHiList sc.env Γ_sym σs fieldTys (vars[vidFin]).fields a_vid := by
      clear hcar_fs
      have hbuild : ∀ (ss : List SymId) (ts_f : List SymTy) (fs_hi : FieldHiList T GF Eff pc)
          (ahi : fs_hi.HiTy) (Γ₀ : SymValTypedEnv T GF Eff pc),
          ss.Nodup → ss.length = ts_f.length → FieldHiListResolved sc.env ts_f fs_hi →
          ∃ Γ₁ : SymValTypedEnv T GF Eff pc,
            (∀ s ∉ ss, Γ₁.get? s = Γ₀.get? s) ∧
            BindSymFieldHiList sc.env Γ₁ ss ts_f fs_hi ahi := by
        intro ss
        induction ss with
        | nil =>
          intro ts_f fs_hi ahi Γ₀ _ hlen hres_l
          cases ts_f with
          | nil =>
            cases fs_hi with
            | nil => exact ⟨Γ₀, fun _ _ => rfl, trivial⟩
            | cons _ _ => exact False.elim hres_l
          | cons _ _ => simp at hlen
        | cons s₁ ss ih =>
          intro ts_f fs_hi ahi Γ₀ hnd hlen hres_l
          rw [List.nodup_cons] at hnd
          cases ts_f with
          | nil => simp at hlen
          | cons t₁ ts_f =>
            cases fs_hi with
            | nil => exact False.elim hres_l
            | cons H₁ fs_rest =>
              rcases ahi with ⟨a₁, arest⟩
              obtain ⟨Γ_tl, hpres_tl, hbind_tl⟩ :=
                ih ts_f fs_rest arest Γ₀ hnd.2 (Nat.succ.inj hlen) hres_l.2
              refine ⟨Γ_tl.insert s₁ H₁ a₁, fun s hns => ?_, ?_⟩
              · have hne1 : s ≠ s₁ := fun heq => hns (heq ▸ .head _)
                rw [SymValTypedEnv.get?_insert_ne Γ_tl hne1 H₁ a₁]
                exact hpres_tl s (fun hm => hns (.tail _ hm))
              · refine ⟨SymValTypedEnv.binds_insert_self Γ_tl s₁ H₁ a₁, ?_⟩
                clear hpres_tl
                have hlift : ∀ (ss' : List SymId) (ts' : List SymTy)
                    (fs' : FieldHiList T GF Eff pc) (ar : fs'.HiTy),
                    s₁ ∉ ss' → ss'.length = ts'.length →
                    BindSymFieldHiList sc.env Γ_tl ss' ts' fs' ar →
                    BindSymFieldHiList sc.env (Γ_tl.insert s₁ H₁ a₁) ss' ts' fs' ar := by
                  intro ss'
                  induction ss' with
                  | nil => intro ts' fs' ar _ hl hb; cases ts' <;> cases fs' <;> first | trivial | simp at hl | exact False.elim hb
                  | cons s' ss'' ih' =>
                    intro ts' fs' ar hni hl hb
                    cases ts' with
                    | nil => simp at hl
                    | cons t' ts'' =>
                      cases fs' with
                      | nil => exact False.elim hb
                      | cons H' fs'' =>
                        rcases ar with ⟨a', ar''⟩
                        have hs_ne : s' ≠ s₁ := fun he => hni (he ▸ .head _)
                        exact ⟨(SymValTypedEnv.binds_insert_ne Γ_tl hs_ne H₁ a₁).mpr hb.1,
                          ih' ts'' fs'' ar'' (fun hm => hni (.tail _ hm)) (Nat.succ.inj hl) hb.2⟩
                exact hlift ss ts_f fs_rest arest hnd.1 (Nat.succ.inj hlen) hbind_tl
      exact hbuild σs fieldTys (vars[vidFin]).fields a_vid wit.Γ hnd_σs hlen_σs hres_fs
    obtain ⟨Γ_sym, hΓ_pres, hΓ_bind⟩ := hins_ex
    have hmatch := bindSymsRightProd?_field_match (bridge := sc.bridge) σs fieldTys
      (vars[vidFin]).fields hres_fs tup a_vid env₁.vals Γ_br hnd_σs hlen_σs hcar_fs hΓ_bind hbind_rp
    refine ⟨Γ_sym, hΓ_pres, fun s₀ τ₀ hc => ?_, fun σ₀ τ_b hc => hw_noSymB σ₀ τ_b hc,
      fun o L' ℓ_p => ?_, fun Γ_in Γ_out F_h τ_h v_sub heq_ty hΓ_in hΓ_out => ?_⟩
    · dsimp only [w] at hc
      cases hc with
      | variant hmem hsub =>
        obtain ⟨⟨sᵢ, tyᵢ⟩, hmz, rfl⟩ := List.mem_map.mp hmem
        cases hsub
        obtain ⟨i, hg_mem⟩ := List.mem_iff_getElem?.mp hmz
        obtain ⟨hgi_s, hgi_t⟩ := bses_getElem?_zip_eq_some σs fieldTys i hg_mem
        obtain ⟨Hᵢ, hresᵢ, aᵢ, aᵢ_l1, hbᵢ, hevᵢ, hrelᵢ⟩ := hmatch.2 i s₀ τ₀ hgi_s hgi_t
        exact Or.inl ⟨Hᵢ, hresᵢ, aᵢ, aᵢ_l1, hbᵢ, hevᵢ, hrelᵢ⟩
    · rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
      dsimp only [w, fs]
      induction σs.zip fieldTys with
      | nil => rw [valSymBShrFracSumList.eq_def]; rfl
      | cons p ps ih =>
        rw [List.map_cons, valSymBShrFracSumList.eq_def]
        dsimp only
        rw [valSymBShrFracSum.eq_def, ih]
        simp [Rat.zero_add]
    · have hnorm :
          OwnValLoanFrac sc.env wit.L Γ_in wit.Γ_symB wit.S γt F_h
            (.sym σ (.adt tyId rs ts cs trs)) τ_h v_sub ⊢@{IProp GF}
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h
            (.sym σ (.adt tyId rs ts cs trs)) (.adt tyId rs ts cs trs) v_sub := by
        have hΓ_σ : Γ_in.get? σ = wit.Γ.get? σ :=
          hΓ_in σ (by simp [SymVal.containsSym])
        have hb_in : Γ_in.Binds σ (enumHiTyRelWithSem vars hne enumSem brSem) a_adt_hi := by
          rcases hb_adt with ⟨b, hg, hH, hv⟩
          exact ⟨b, hΓ_σ.trans hg, hH, hv⟩
        refine (sym_bind_same_of_ownVal hres_adt hb_in).trans ?_
        iintro ⟨_, Hown⟩
        irevert Hown
        unfold OwnValLoanFrac
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def, hres_adt]
        iintro ⟨%a', %hb', Hr⟩
        iexists a'
        isplitr
        · ipureintro
          rcases hb' with ⟨b', hg', hH', hv'⟩
          exact ⟨b', hΓ_σ.symm.trans hg', hH', hv'⟩
        · iexact Hr
      refine hnorm.trans ?_
      have hvid_uniq : ∀ (a_hi' : EnumHiCarrier vars),
          wit.Γ.Binds σ (enumHiTyRelWithSem vars hne enumSem brSem) a_hi' → a_hi'.1 = vidFin := by
        intro a_hi' hb'
        rcases hb_adt with ⟨b₁, hg₁, hH₁, hv₁⟩
        rcases hb' with ⟨b₂, hg₂, hH₂, hv₂⟩
        rw [hg₁] at hg₂; injection hg₂ with hbeq; subst hbeq
        have hh : hH₁ = hH₂ := Subsingleton.elim _ _
        subst hh
        have ha_eq' : a_hi' = a_adt_hi := hv₂.symm.trans hv₁
        rw [ha_eq']; exact hvid_hi
      refine (OwnValLoanFrac_expandSymVariant sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h F_h σ
        tyId br.variantId disc rs ts cs trs fieldTys σs v_sub brSem vidFin hdisc_v henum_eq
        hres_adt hres_fs hnd_σs hlen_σs hvid_uniq).trans ?_
      iintro ⟨%Γ_tmp, %a_hi', %hveq', %⟨hb_tmp, _, hbind_tmp⟩, Hvar⟩
      have ha_hi_eq : a_hi' = a_adt_hi := by
        rcases hb_adt with ⟨b₁, hg₁, hH₁, hv₁⟩
        rcases hb_tmp with ⟨b₂, hg₂, hH₂, hv₂⟩
        rw [hg₁] at hg₂; injection hg₂ with hbeq; subst hbeq
        have hh : hH₁ = hH₂ := Subsingleton.elim _ _
        subst hh
        exact hv₂.symm.trans hv₁
      subst ha_hi_eq
      have hhveq : hveq' = hvid_hi := Subsingleton.elim _ _
      subst hhveq
      have hΓ_agree : ∀ s ∈ σs, Γ_out.get? s = Γ_tmp.get? s := by
        intro s hs
        obtain ⟨i, hsi⟩ := List.mem_iff_getElem?.mp hs
        have hi_lt_s : i < σs.length := (List.getElem?_eq_some_iff.mp hsi).1
        have hi_lt_f : i < fieldTys.length := hlen_σs ▸ hi_lt_s
        have hm_zip : (s, fieldTys[i]'hi_lt_f) ∈ σs.zip fieldTys :=
          bses_mem_zip_of_getElem? hsi (List.getElem?_eq_getElem hi_lt_f)
        have hcont : w.containsSym s = true := by
          rw [SymVal.containsSym.eq_def]
          simp only [w, fs, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
          exact ⟨.sym s (fieldTys[i]'hi_lt_f),
            List.mem_map.mpr ⟨(s, fieldTys[i]'hi_lt_f), hm_zip, rfl⟩,
            by simp [SymVal.containsSym]⟩
        have hout_eq := hΓ_out s hcont
        have hget_bind : ∀ (ss' : List SymId) (ts' : List SymTy)
            (fs' : FieldHiList T GF Eff pc) (ar : fs'.HiTy)
            (Γa Γb : SymValTypedEnv T GF Eff pc) (j : Nat) (sj : SymId),
            ss'.length = ts'.length →
            FieldHiListResolved sc.env ts' fs' →
            BindSymFieldHiList sc.env Γa ss' ts' fs' ar →
            BindSymFieldHiList sc.env Γb ss' ts' fs' ar →
            ss'[j]? = some sj →
            Γa.get? sj = Γb.get? sj := by
          intro ss'
          induction ss' with
          | nil => intro _ _ _ _ _ _ _ _ _ _ _ hj; simp at hj
          | cons s' ss'' ih' =>
            intro ts' fs' ar Γa Γb j sj hl hr hba hbb hj
            cases ts' with
            | nil => simp at hl
            | cons t' ts'' =>
              cases fs' with
              | nil => exact False.elim hr
              | cons H' fs'' =>
                rcases ar with ⟨a', ar''⟩
                cases j with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
                  subst hj
                  rcases hba.1 with ⟨⟨Ha, va⟩, hga, hHa, hva⟩
                  rcases hbb.1 with ⟨⟨Hb, vb⟩, hgb, hHb, hvb⟩
                  dsimp only at hHa hva hHb hvb
                  subst hHa; subst hHb
                  dsimp only at hva hvb
                  subst hva; subst hvb
                  exact hga.trans hgb.symm
                | succ j' =>
                  simp only [List.getElem?_cons_succ] at hj
                  exact ih' ts'' fs'' ar'' Γa Γb j' sj (Nat.succ.inj hl) hr.2 hba.2 hbb.2 hj
        exact hout_eq.trans (hget_bind σs fieldTys (vars[vidFin]).fields a_vid Γ_sym Γ_tmp i s
          hlen_σs hres_fs hΓ_bind hbind_tmp hsi)
      have Hvar_out :
          OwnValLoanFrac sc.env wit.L Γ_tmp wit.Γ_symB wit.S γt F_h w (.adt tyId rs ts cs trs) v_sub ⊢@{IProp GF}
          OwnValLoanFrac sc.env wit.L Γ_out wit.Γ_symB wit.S γt F_h w (.adt tyId rs ts cs trs) v_sub := by
        cases v_sub with
        | variant d' vs =>
          by_cases hd' : disc = d'
          · subst hd'
            refine (OwnValLoanFrac_variant_iff sc.env wit.L Γ_tmp wit.Γ_symB wit.S γt F_h
              tyId br.variantId disc fs rs ts cs trs vs henum_eq).1.trans ?_
            iintro ⟨%hlen_vs, Hlist⟩
            iapply (OwnValLoanFrac_variant_iff sc.env wit.L Γ_out wit.Γ_symB wit.S γt F_h
              tyId br.variantId disc fs rs ts cs trs vs henum_eq).2
            isplitr; · ipureintro; exact hlen_vs
            iapply (bses_ownValLoanFrac_congr_syms hΓ_agree)
            iexact Hlist
          · unfold OwnValLoanFrac
            rw [ownValLoanFracCore.eq_def]
            have hf0 : (tyId == tyId && disc == d') = false := by simp [beq_false_of_ne hd']
            simp only [w, hf0, Bool.false_eq_true, ↓reduceIte]
            iintro %hf; cases hf
        | _ =>
          unfold OwnValLoanFrac
          rw [ownValLoanFracCore.eq_def]
          iintro %hf; cases hf
      exact Hvar_out.trans
        (ownValLoanFrac_plain_align_of_coh hbcoh (v := w) hw_pl hnobox heq_ty
          (Or.inl fun _ _ h => by dsimp only [w] at h; cases h))
  have hf_eq : (fun aid => match br.state.findAbs? aid with
      | some A => expandProjEntriesF (fun _ => false) (fun e => [e]) A.entries (wit.F_abs aid)
      | none => wit.F_abs aid) = wit.F_abs :=
    funext fun aid =>
      inshr_replaceTarget_F_abs_false (Or.inl ⟨σ, .adt tyId rs ts cs trs, rfl⟩)
        hlook huniq hnonHole hupd hF_len aid
  have hfr_backs' : ∀ aid, br.state.AbsIdFresh aid →
      env'.backs aid = fun _ => pure (SlotValMap.empty sc.ctx) := by
    intro aid hfr_a
    have hfr_orig : Ω₁.AbsIdFresh aid := by
      dsimp only [SymState.AbsIdFresh, SymState.containsAbsId] at hfr_a ⊢
      rwa [← habs_eq]
    exact hfr_backs_orig aid hfr_orig
  have hrep_step := CharonStateInterpBody_replaceTarget_any sc hbcoh delta γt γf fr Ω₁ br.state env₁ env' wit
    (fun _ => false) (fun e => [e]) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
    hfresh hnot_comp (Or.inl ⟨σ, rfl⟩) (Or.inr (Or.inr ⟨tyId, rs, ts, cs, trs, rfl⟩))
    hv_nl hv_nbsr hv_nbm hw_nl hw_nbsr hw_nbm
    (fun _ h => by dsimp only [w] at h; cases h) (fun _ _ h => by dsimp only [w] at h; cases h)
    (fun s₀ τ₀ hc => absurd hc (hw_noSymB s₀ τ₀))
    (fun s₀ τ₁ _ hc1 _ => absurd hc1 (hw_noSymB s₀ τ₁))
    hw_all_syms hnobox
    (fun o L' ℓ_p => ⟨by rw [valShrFracSum.eq_def],
      fun F₀ => ⟨by rw [valShrFracSum.eq_def], by rw [valResFracSum.eq_def]⟩⟩)
    (fun o L' ℓ_p F₀ => by
      have hs1 : valShrFracSumList o L' F₀ ℓ_p 0 fs = 0 := by
        clear hval_pure
        have hz : ∀ (k : Nat) (xs : List (SymId × SymTy)),
            valShrFracSumList o L' F₀ ℓ_p k (xs.map fun (σ', ty) => SymVal.sym σ' ty) = 0 := by
          intro k xs; induction xs generalizing k with
          | nil => rw [valShrFracSumList.eq_def]; rfl
          | cons p ps ih =>
            rw [List.map_cons, valShrFracSumList.eq_def]
            dsimp only
            rw [valShrFracSum.eq_def, ih (k + 1)]
            simp [Rat.zero_add]
        exact hz 0 (σs.zip fieldTys)
      have hr1 : valResFracSumList o L' F₀ ℓ_p 0 fs = 0 := by
        clear hval_pure
        have hz : ∀ (k : Nat) (xs : List (SymId × SymTy)),
            valResFracSumList o L' F₀ ℓ_p k (xs.map fun (σ', ty) => SymVal.sym σ' ty) = 0 := by
          intro k xs; induction xs generalizing k with
          | nil => rw [valResFracSumList.eq_def]; rfl
          | cons p ps ih =>
            rw [List.map_cons, valResFracSumList.eq_def]
            dsimp only
            rw [valResFracSum.eq_def, ih (k + 1)]
            simp [Rat.zero_add]
        exact hz 0 (σs.zip fieldTys)
      exact ⟨by rw [valShrFracSum.eq_def]; exact hs1, by rw [valResFracSum.eq_def]; exact hr1⟩)
    hlook huniq hnonHole (fun _ _ _ h => by cases h)
    (fun s₀ e₀ hc hg s hs => hnot_valSym s₀ e₀ (Or.inl hc) hg s hs) hupd
    wit.slotRes (fun _ _ _ => rfl)
    ⟨rfl, rfl, hfr_backs', hnot_σs, hstat_eq'⟩
    (by rw [hΩ'_map]; exact hwf') (fun h => by rw [hΩ'_map]; exact hmut_c h) hmut_c
    (fun τ_sub a_sub h => by rw [hΩ'_map] at h ⊢; exact h_hole_new τ_sub a_sub h)
    (fun τ_sub a_sub h => by rw [hΩ'_map]; exact h_hole_old τ_sub a_sub h)
    hbr3 (fun σ₀ h => by injection h with h1; subst h1; exact ⟨H_adt, a_adt_hi, hb_adt⟩)
    hval_pure (fun h => by simp [SymVal.hasNoSymB] at h)
    (fun _ _ => by
      have henv_vals : env₁.withVals (fun _ => env'.vals) = env' := by cases env₁; rfl
      rw [hΩ'_map, hf_eq, henv_vals])
    extPin extPin (fun h => by
      rw [hΩ'_map, hf_eq]
      exact hstab habs_eq hstat_loans_eq
        wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired h)
  dsimp only at hrep_step
  rw [hΩ'_map] at hrep_step
  icases hrep_step $$ Hbody with ⟨%wit', Hbody'⟩
  imodintro
  iapply (CharonStateInterp_unfold sc γt γf fr br.state env' extPin).2
  iexists wit'
  iexact Hbody'

end ConcreteEnumSwitchStepSym

/-! ## Section 3: Concrete `CharonEnumSwitchSymInv` & `BodySoundLinkInputs` Assemblers -/

section ConcreteEnumSwitchAssemblers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Slim `.symB`-only sub-obligation for `CharonEnumSwitchSymInv`, invoked strictly when
    `h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs))` AND
    `(SymTy.adt tyId rs ts cs trs).hasBorrows = true`, threading `(pl, sp, hsw, hres)` and
    preserving `wit` on `CharonStateInterpBody` (`[P2-1]`, `CharonSimInvFocused`). -/
def CharonEnumSwitchSymBStep {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (stmtWf : MiniRust.LLBC.Reg.Statement → Prop := fun _ => True) : Prop :=
  ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω₁ : SymState) (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
    (h_scrut : SymHole) (tyId : TypeDeclId) (σ : SymId)
    (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (enumBranches : List ExpandEnumBranch) (env₁ : SymExecEnv sc.ctx)
    (a_enum : sc.ctx.carrier (.adt tyId rs ts cs trs))
    (vid : VariantId) (disc : Int) (fieldTys : List SymTy)
    (tup : rightProdType (fieldTys.map sc.ctx.carrier)) (br : ExpandEnumBranch),
    (∃ d brs, stmtWf (.Switch d brs) ∧ d.scrutinee = .Copy pl) →
    LLBC.isEnumPlaceTy krate.erase pl.ty.erase = true →
    checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
    symPlaceMatchesPlace pl sp = true →
    PlaceBoundsOk Ω₁ sp →
    ResolvePlace Ω₁ sp h_scrut →
    (SymTy.adt tyId rs ts cs trs).hasBorrows = true →
    (∀ td k_vs, (krate.typeDecls[tyId]?).join = some td → td.kind = .Enum k_vs →
      (k_vs.map (·.discriminant.value)).Nodup) →
    h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)) →
    ExpandSymEnum krate sc.opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches →
    env₁.vals σ (.adt tyId rs ts cs trs) = some a_enum →
    sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum = some (vid, disc, ⟨fieldTys, tup⟩) →
    enumBranches.find? (fun b => b.disc == disc) = some br →
    br.variantId = vid →
    br.fields.map Prod.snd = fieldTys →
    ∀ (wit : CharonStateWit sc γt Ω₁ env₁),
      CharonStateInterpBody sc γt γf fr Ω₁ env₁ wit extHook ⊢@{IProp GF}
        ⌜ExpandSymBAligned Ω₁ (.symHole h_scrut) enumBranches ∧
          (let env₁' := prePackAdtBacks sc.ctx Ω₁.abs σ tyId rs ts cs trs
             (some br.variantId) fieldTys tup br.fields env₁
           ∃ Γ_br : SymValEnv sc.ctx,
             bindSymPairsTyped? sc.ctx br.fields (unpackRightProd sc.ctx fieldTys tup) env₁'.vals = some Γ_br ∧
             (CharonStateInterp sc γt γf fr Ω₁ env₁ extHook ⊢@{IProp GF}
               |={⊤}=> CharonStateInterp sc γt γf fr br.state (env₁'.withVals (fun _ => Γ_br)) extHook))⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω₁ env₁ wit extHook

/-- Full concrete $N$-variant constructor for `BodySoundInputsInst.CharonEnumSwitchSymInv`:
    discharges `fieldTys_eq` and `step_sym` unconditionally via
    `CharonStateInterp_expandSymEnum_step_sym`, refutes `.symB` automatically via `StateWF` whenever
    `(SymTy.adt tyId rs ts cs trs).hasBorrows = false`, preserves `wit` on `CharonStateInterpBody`,
    and delegates only borrow-bearing `.symB` enum switches to `CharonEnumSwitchSymBStep`. -/
theorem mkCharonEnumSwitchSymInv_of_symBStep {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (hvarCoh : EnumVariantUnpackCoh sc)
    {extHook : CharonExtPinHook T GF sc}
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (hstab : CharonExtPinExprStable sc extHook)
    (hsymB : CharonEnumSwitchSymBStep sc extHook stmtWf) :
    CharonEnumSwitchSymInv sc extHook stmtWf := by
  intro γt γf fr Ω₁ pl sp h_scrut tyId σ rs ts cs trs enumBranches env₁
    a_enum vid disc fieldTys tup br hsw henum hpl_ast hmatch hbounds hres
    hnd_krate hread hex ha hunp hfind wit
  obtain ⟨_, _, vd, _, _, _, _, _, _, _, _, _, hen_fuel, _⟩ :=
    expandSymEnum_branch_to_variantFields hadtWf.aliasFuel_le hread hex hfind
  obtain ⟨hvid_eq, hflds_eq⟩ := hvarCoh.unpack_variant_fields_eq hnd_krate hen_fuel hunp
  iintro Hbody
  icases (CharonStateInterpBody_peek_pure sc γt γf fr Ω₁ env₁ wit extHook) $$ Hbody with
    ⟨%⟨hwf₁, _, _, _, _⟩, Hbody⟩
  rcases hread with h_sym | h_symB
  · have hno_symB : h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)) → False := by
      intro hb; rw [h_sym] at hb; cases hb
    have hstep_s := CharonStateInterp_expandSymEnum_step_sym hwf hadtWf delta hvarCoh hstab
      γt γf fr Ω₁ h_scrut tyId σ rs ts cs trs enumBranches env₁
      a_enum vid disc fieldTys tup br hnd_krate h_sym hex ha hunp hfind
    isplitr
    · ipureintro
      exact ⟨fun hb => False.elim (hno_symB hb),
        ⟨hflds_eq, fun _ => hstep_s, fun hb => False.elim (hno_symB hb)⟩⟩
    · iexact Hbody
  · have hbor : (SymTy.adt tyId rs ts cs trs).hasBorrows = true :=
      valWF_symHole_symB_hasBorrows hwf₁ h_symB
    have hno_sym : h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) → False := by
      intro hs; rw [h_symB] at hs; cases hs
    icases (hsymB γt γf fr Ω₁ pl sp h_scrut tyId σ rs ts cs trs enumBranches env₁
      a_enum vid disc fieldTys tup br hsw henum hpl_ast hmatch hbounds hres
      hbor hnd_krate h_symB hex ha hunp hfind hvid_eq hflds_eq wit)
      $$ Hbody with ⟨%⟨halign_b, hstep_b⟩, Hbody⟩
    isplitr
    · ipureintro
      exact ⟨fun _ => halign_b,
        ⟨hflds_eq, fun hs => False.elim (hno_sym hs), fun _ => hstep_b⟩⟩
    · iexact Hbody

/-- Zero-`.symB`-hook constructor for `CharonEnumSwitchSymInv` whenever `CharonStateInterpBody`
    refutes `.symB` on enum switch scrutinee places `(pl, sp, h_scrut)` (`[P2-1]`). -/
theorem mkCharonEnumSwitchSymInv_of_noSymBEnums {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (hvarCoh : EnumVariantUnpackCoh sc)
    {extHook : CharonExtPinHook T GF sc}
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (hstab : CharonExtPinExprStable sc extHook)
    (hnoSymB : ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (h_scrut : SymHole)
      (tyId : TypeDeclId) (σ : SymId) (rs : List RegionVar) (ts : List SymTy)
      (cs : List Int) (trs : List SymTraitRef) (enumBranches : List ExpandEnumBranch)
      (wit : CharonStateWit sc γt Ω₁ env₁),
      (∃ d brs, stmtWf (.Switch d brs) ∧ d.scrutinee = .Copy pl) →
      LLBC.isEnumPlaceTy krate.erase pl.ty.erase = true →
      checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      symPlaceMatchesPlace pl sp = true →
      PlaceBoundsOk Ω₁ sp →
      ResolvePlace Ω₁ sp h_scrut →
      h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)) →
      ExpandSymEnum krate sc.opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches →
      CharonStateInterpBody sc γt γf fr Ω₁ env₁ wit extHook ⊢@{IProp GF} ⌜False⌝) :
    CharonEnumSwitchSymInv sc extHook stmtWf :=
  mkCharonEnumSwitchSymInv_of_symBStep hwf hadtWf delta hvarCoh hstab
    (fun γt γf fr Ω₁ pl sp h_scrut tyId σ rs ts cs trs enumBranches env₁
      _ _ _ _ _ _ hsw henum hpl_ast hmatch hbounds hres _ _ h_symB hex _ _ _ _ _ wit => by
      iintro Hbody
      icases hnoSymB γt γf fr Ω₁ env₁ pl sp h_scrut tyId σ rs ts cs trs enumBranches wit
        hsw henum hpl_ast hmatch hbounds hres h_symB hex $$ Hbody with %hf
      cases hf)

/-- Computable crate-level check certifying that every `.Enum` declaration in `krate` has zero
    region parameters and zero type parameters (hence `(SymTy.adt tyId rs ts cs trs).hasBorrows = false`
    unconditionally whenever `rs.length = td.generics.numRegions` and
    `ts.length = td.generics.numTypes` and `td.generics.numTraitClauses = 0`). -/
def checkCrateAllEnumsMonomorphicNoRegions (krate : Crate) : Bool :=
  krate.typeDecls.toList.all fun td? =>
    match td? with
    | none => true
    | some td =>
      match td.kind with
      | .Enum _ =>
        td.generics.numRegions == 0 &&
        td.generics.numTypes == 0 &&
        td.generics.numTraitClauses == 0
      | _ => true

/-- Computable per-statement node check certifying that any enum `.Copy pl` switch scrutinee has
    borrow-free `SymTy` (`!τ.hasBorrows`), holding `by decide` on generic borrow-free enum switches
    such as `Option<u32>`, `Option<T>`, `Result<T, E>`, and `Option<Box<Tree>>` (`[P2-1]`). -/
def checkEnumSwitchNoBorrowsNode (krate : Crate) (aliasFuel : Nat) :
    MiniRust.LLBC.Reg.Statement → Bool
  | .Switch data _ =>
    match data.scrutinee with
    | .Copy pl =>
      if LLBC.isEnumPlaceTy krate.erase pl.ty.erase then
        match placeSymTy? krate aliasFuel pl with
        | some τ => !τ.hasBorrows
        | none => false
      else true
    | _ => true
  | _ => true

def checkStmtEnumSwitchesNoBorrows (krate : Crate) (aliasFuel : Nat) :
    MiniRust.LLBC.Reg.Statement → Bool :=
  checkStmtTree (checkEnumSwitchNoBorrowsNode krate aliasFuel)

def checkStmtsEnumSwitchesNoBorrows (krate : Crate) (aliasFuel : Nat) :
    List MiniRust.LLBC.Reg.Statement → Bool :=
  checkStmtsTree (checkEnumSwitchNoBorrowsNode krate aliasFuel)

/-- Computable function-level check certifying that every enum `.Copy pl` switch scrutinee in `fd`
    has borrow-free `SymTy` (`[P2-1]`). -/
def checkFunEnumSwitchesNoBorrows (krate : Crate) (aliasFuel : Nat) (fd : FunDecl) : Bool :=
  match fd.body with
  | some sb => checkStmtsEnumSwitchesNoBorrows krate aliasFuel sb.body.statements
  | none => true

theorem checkStmtsEnumSwitchesNoBorrows_mem {krate : Crate} {aliasFuel : Nat}
    {ss : List MiniRust.LLBC.Reg.Statement}
    (h : checkStmtsEnumSwitchesNoBorrows krate aliasFuel ss = true) :
    ∀ s ∈ ss, checkStmtEnumSwitchesNoBorrows krate aliasFuel s = true :=
  checkStmtsTree_mem h

theorem checkStmtEnumSwitchesNoBorrows_closed (krate : Crate) (aliasFuel : Nat) :
    StmtPredClosed (fun s => checkStmtEnumSwitchesNoBorrows krate aliasFuel s = true) :=
  checkStmtTree_closed _

theorem checkStmtEnumSwitchesNoBorrows_inv {krate : Crate} {aliasFuel : Nat}
    {d : SwitchData} {brs : List MiniRust.LLBC.Reg.Block} {pl : MiniRust.LLBC.Reg.Place}
    (h : checkStmtEnumSwitchesNoBorrows krate aliasFuel (.Switch d brs) = true)
    (hscrut : d.scrutinee = .Copy pl)
    (henum : LLBC.isEnumPlaceTy krate.erase pl.ty.erase = true) :
    ∃ τ_pl : SymTy, placeSymTy? krate aliasFuel pl = some τ_pl ∧ τ_pl.hasBorrows = false := by
  have h1 := checkStmtTree_onNode h
  dsimp only [checkEnumSwitchNoBorrowsNode] at h1
  rw [hscrut] at h1
  simp only [henum, ↓reduceIte] at h1
  cases hty : placeSymTy? krate aliasFuel pl with
  | none => rw [hty] at h1; cases h1
  | some τ_pl =>
    simp only [hty, Bool.not_eq_true'] at h1
    exact ⟨τ_pl, rfl, h1⟩

/-- Zero-hook `CharonEnumSwitchSymInv` for any crate whose `.Enum` declarations have no region,
    type, or trait parameters (`checkCrateAllEnumsMonomorphicNoRegions krate = true`). -/
theorem mkCharonEnumSwitchSymInv_monomorphicEnums {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (hvarCoh : EnumVariantUnpackCoh sc)
    {extHook : CharonExtPinHook T GF sc}
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (hstab : CharonExtPinExprStable sc extHook)
    (hmono : checkCrateAllEnumsMonomorphicNoRegions krate = true) :
    CharonEnumSwitchSymInv sc extHook stmtWf := by
  refine mkCharonEnumSwitchSymInv_of_noSymBEnums hwf hadtWf delta hvarCoh hstab ?_
  intro γt γf fr Ω₁ env₁ _ _ h_scrut tyId σ rs ts cs trs enumBranches wit
    _ _ _ _ _ _ h_symB hex
  iintro Hbody
  icases (CharonStateInterpBody_peek_pure sc γt γf fr Ω₁ env₁ wit extHook) $$ Hbody with
    ⟨%⟨hwf₁, _, _, _, _⟩, _⟩
  ipureintro
  have hbor : (SymTy.adt tyId rs ts cs trs).hasBorrows = true :=
    valWF_symHole_symB_hasBorrows hwf₁ h_symB
  cases hex with
  | expandSym hread' _ _ _ _ _ _ _ _ _ =>
    simp only [SymLoanTarget.read?] at hread'
    rw [h_symB] at hread'; cases hread'
  | @expandSymB σ' rs' ts' cs' trs' td k_vs _ hread' _ _ _ htd _ harity henum _ _ _ =>
    simp only [SymLoanTarget.read?] at hread'
    rw [h_symB] at hread'
    injection hread' with h1
    injection h1 with _ hty_eq
    injection hty_eq with _ hrs hts _ htrs
    subst hrs; subst hts; subst htrs
    have htd_mem : some td ∈ krate.typeDecls.toList := by
      have htd_l : (krate.typeDecls.toList[tyId]?).join = some td := by simpa using htd
      cases hg : krate.typeDecls.toList[tyId]? with
      | none => rw [hg] at htd_l; cases htd_l
      | some o =>
        rw [hg] at htd_l
        cases o with
        | none => cases htd_l
        | some td₀ =>
          injection htd_l with h0; subst h0
          exact List.mem_of_getElem? hg
    have hchk := (List.all_eq_true.mp hmono) (some td) htd_mem
    dsimp only at hchk
    rw [henum] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    have hrs_nil : rs = [] := List.eq_nil_of_length_eq_zero (harity.1.trans hchk.1.1)
    have hts_nil : ts = [] := List.eq_nil_of_length_eq_zero (harity.2.1.trans hchk.1.2)
    have htrs_nil : trs = [] := List.eq_nil_of_length_eq_zero (harity.2.2.2.trans hchk.2)
    subst hrs_nil; subst hts_nil; subst htrs_nil
    rw [SymTy.hasBorrows.eq_def] at hbor
    simp at hbor

/-- Master `BodySoundLinkInputs` assembler wiring concrete $N$-variant
    `mkCharonEnumSwitchSymInv_of_symBStep` directly into `BodySoundInputsInst.mkBodySoundLinkInputs`. -/
noncomputable def mkBodySoundLinkInputs_concreteEnumSym
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hwf : CharonFunStaticWf sc ac)
    (hrwf : CharonRvalStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (hvarCoh : EnumVariantUnpackCoh sc)
    (hsc_env : sc.env = hvalid.env)
    (hsc_bridge : HEq sc.bridge hvalid.bridge)
    (hinst : fnEnv.instValid hvalid)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (hstab : CharonExtPinExprStable sc extHook)
    (hunsizeStab : CharonExtPinUnsizeMutStable sc extHook)
    (halign : checkCrateBundleEnumsAlign krate pc.bundle = true)
    (hfunAst : checkFunBodyAstWf krate pc.bundle sc.ctx.aliasFuel fd = true)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hdropLoanExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ac.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ac.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (reorgLeaves : ReorgFreezeLeafHandlers sc extHook)
    (relLeaves : StateRelLeafHandlers sc extHook)
    (dropOps : DropPlaceOps sc ac ci TermPost .empty extHook := mkDropPlaceOps hwf ci TermPost .empty hstab)
    (dropAlign : DropLoweringAlignHyp sc ac tbl TermPost hvalid fnEnv callees hcallees)
    (hnbox_oracle : NotShallowBoxDropOracleHyp hvalid callees)
    (exec_call_core : ExecCallCoreHyp sc ac ci TermPost tbl fnEnv hvalid callees hcallees extHook)
    (hsymB : CharonEnumSwitchSymBStep sc extHook
      (stmtBodyAstWfInFun krate pc.bundle sc.ctx.aliasFuel fd))
    (hswitchTyped : CharonSwitchEnumPlaceTyped sc ac ci TermPost extHook
      (stmtBodyAstWfInFun krate pc.bundle sc.ctx.aliasFuel fd)) :
    BodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
      (stmtBodyAstWfInFun krate pc.bundle sc.ctx.aliasFuel fd) :=
  mkBodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
    hwf hrwf hsc_env hsc_bridge hinst hNoUb hstab hunsizeStab halign hfunAst
    hDeinit hdropLoanExt hdropArg reorgLeaves relLeaves dropOps dropAlign
    hnbox_oracle exec_call_core
    (mkCharonEnumSwitchSymInv_of_symBStep hwf hadtWf delta hvarCoh hstab hsymB)
    hswitchTyped

/-- Specialized `BodySoundLinkInputs` assembler when `checkAllCopySwitchesAreEnumsFun krate fd = true`
    (eliminating `CharonSwitchEnumPlaceTyped`) with concrete $N$-variant symbolic enum switch support. -/
noncomputable def mkBodySoundLinkInputs_allCopyEnums_concreteEnumSym
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hwf : CharonFunStaticWf sc ac)
    (hrwf : CharonRvalStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (hvarCoh : EnumVariantUnpackCoh sc)
    (hsc_env : sc.env = hvalid.env)
    (hsc_bridge : HEq sc.bridge hvalid.bridge)
    (hinst : fnEnv.instValid hvalid)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (hstab : CharonExtPinExprStable sc extHook)
    (hunsizeStab : CharonExtPinUnsizeMutStable sc extHook)
    (halign : checkCrateBundleEnumsAlign krate pc.bundle = true)
    (hfunAst : checkFunBodyAstWf krate pc.bundle sc.ctx.aliasFuel fd = true)
    (hallCopyEnums : checkAllCopySwitchesAreEnumsFun krate fd = true)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hdropLoanExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ac.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ac.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (reorgLeaves : ReorgFreezeLeafHandlers sc extHook)
    (relLeaves : StateRelLeafHandlers sc extHook)
    (dropOps : DropPlaceOps sc ac ci TermPost .empty extHook := mkDropPlaceOps hwf ci TermPost .empty hstab)
    (dropAlign : DropLoweringAlignHyp sc ac tbl TermPost hvalid fnEnv callees hcallees)
    (hnbox_oracle : NotShallowBoxDropOracleHyp hvalid callees)
    (exec_call_core : ExecCallCoreHyp sc ac ci TermPost tbl fnEnv hvalid callees hcallees extHook)
    (hsymB : CharonEnumSwitchSymBStep sc extHook
      (stmtBodyAstWfAllCopyEnums krate pc.bundle fd sc.ctx.aliasFuel)) :
    BodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
      (stmtBodyAstWfAllCopyEnums krate pc.bundle fd sc.ctx.aliasFuel) :=
  mkBodySoundLinkInputs_allCopyEnums sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
    hwf hrwf hsc_env hsc_bridge hinst hNoUb hstab hunsizeStab halign hfunAst hallCopyEnums
    hDeinit hdropLoanExt hdropArg reorgLeaves relLeaves dropOps dropAlign
    hnbox_oracle exec_call_core
    (mkCharonEnumSwitchSymInv_of_symBStep hwf hadtWf delta hvarCoh hstab hsymB)

/-- Zero-`.symB`-hook `BodySoundLinkInputs` assembler for crates whose `.Enum` declarations are
    monomorphic and region-free (`checkCrateAllEnumsMonomorphicNoRegions krate = true`). -/
noncomputable def mkBodySoundLinkInputs_monomorphicEnums
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hwf : CharonFunStaticWf sc ac)
    (hrwf : CharonRvalStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (hvarCoh : EnumVariantUnpackCoh sc)
    (hsc_env : sc.env = hvalid.env)
    (hsc_bridge : HEq sc.bridge hvalid.bridge)
    (hinst : fnEnv.instValid hvalid)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (hstab : CharonExtPinExprStable sc extHook)
    (hunsizeStab : CharonExtPinUnsizeMutStable sc extHook)
    (halign : checkCrateBundleEnumsAlign krate pc.bundle = true)
    (hfunAst : checkFunBodyAstWf krate pc.bundle sc.ctx.aliasFuel fd = true)
    (hmono : checkCrateAllEnumsMonomorphicNoRegions krate = true)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hdropLoanExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ac.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ac.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (reorgLeaves : ReorgFreezeLeafHandlers sc extHook)
    (relLeaves : StateRelLeafHandlers sc extHook)
    (dropOps : DropPlaceOps sc ac ci TermPost .empty extHook := mkDropPlaceOps hwf ci TermPost .empty hstab)
    (dropAlign : DropLoweringAlignHyp sc ac tbl TermPost hvalid fnEnv callees hcallees)
    (hnbox_oracle : NotShallowBoxDropOracleHyp hvalid callees)
    (exec_call_core : ExecCallCoreHyp sc ac ci TermPost tbl fnEnv hvalid callees hcallees extHook)
    (hswitchTyped : CharonSwitchEnumPlaceTyped sc ac ci TermPost extHook
      (stmtBodyAstWfInFun krate pc.bundle sc.ctx.aliasFuel fd)) :
    BodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
      (stmtBodyAstWfInFun krate pc.bundle sc.ctx.aliasFuel fd) :=
  mkBodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
    hwf hrwf hsc_env hsc_bridge hinst hNoUb hstab hunsizeStab halign hfunAst
    hDeinit hdropLoanExt hdropArg reorgLeaves relLeaves dropOps dropAlign
    hnbox_oracle exec_call_core
    (mkCharonEnumSwitchSymInv_monomorphicEnums hwf hadtWf delta hvarCoh hstab hmono)
    hswitchTyped

/-- Zero-enum-switch-hook `BodySoundLinkInputs` assembler when both
    `checkAllCopySwitchesAreEnumsFun krate fd = true` and
    `checkCrateAllEnumsMonomorphicNoRegions krate = true` hold `by decide`! -/
noncomputable def mkBodySoundLinkInputs_allCopyEnums_monomorphicEnums
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hwf : CharonFunStaticWf sc ac)
    (hrwf : CharonRvalStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (hvarCoh : EnumVariantUnpackCoh sc)
    (hsc_env : sc.env = hvalid.env)
    (hsc_bridge : HEq sc.bridge hvalid.bridge)
    (hinst : fnEnv.instValid hvalid)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (hstab : CharonExtPinExprStable sc extHook)
    (hunsizeStab : CharonExtPinUnsizeMutStable sc extHook)
    (halign : checkCrateBundleEnumsAlign krate pc.bundle = true)
    (hfunAst : checkFunBodyAstWf krate pc.bundle sc.ctx.aliasFuel fd = true)
    (hallCopyEnums : checkAllCopySwitchesAreEnumsFun krate fd = true)
    (hmono : checkCrateAllEnumsMonomorphicNoRegions krate = true)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hdropLoanExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ac.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ac.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (reorgLeaves : ReorgFreezeLeafHandlers sc extHook)
    (relLeaves : StateRelLeafHandlers sc extHook)
    (dropOps : DropPlaceOps sc ac ci TermPost .empty extHook := mkDropPlaceOps hwf ci TermPost .empty hstab)
    (dropAlign : DropLoweringAlignHyp sc ac tbl TermPost hvalid fnEnv callees hcallees)
    (hnbox_oracle : NotShallowBoxDropOracleHyp hvalid callees)
    (exec_call_core : ExecCallCoreHyp sc ac ci TermPost tbl fnEnv hvalid callees hcallees extHook) :
    BodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
      (stmtBodyAstWfAllCopyEnums krate pc.bundle fd sc.ctx.aliasFuel) :=
  mkBodySoundLinkInputs_allCopyEnums sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
    hwf hrwf hsc_env hsc_bridge hinst hNoUb hstab hunsizeStab halign hfunAst hallCopyEnums
    hDeinit hdropLoanExt hdropArg reorgLeaves relLeaves dropOps dropAlign
    hnbox_oracle exec_call_core
    (mkCharonEnumSwitchSymInv_monomorphicEnums hwf hadtWf delta hvarCoh hstab hmono)

end ConcreteEnumSwitchAssemblers

/-! ## Section 4: Silent Kernel Sanity Canaries (`private noncomputable example`) -/

section BodySoundEnumSwitchInstCanaries

private noncomputable example : @valWF_symHole_symB_hasBorrows = @valWF_symHole_symB_hasBorrows := rfl
private noncomputable example : @expandSymEnum_branch_to_variantFields = @expandSymEnum_branch_to_variantFields := rfl
private noncomputable example : @expandSymEnum_fields_regions_subset = @expandSymEnum_fields_regions_subset := rfl
private noncomputable example : @CharonStateInterp_expandSymEnum_step_sym = @CharonStateInterp_expandSymEnum_step_sym := rfl
private noncomputable example : @mkCharonEnumSwitchSymInv_of_symBStep = @mkCharonEnumSwitchSymInv_of_symBStep := rfl
private noncomputable example : @mkCharonEnumSwitchSymInv_of_noSymBEnums = @mkCharonEnumSwitchSymInv_of_noSymBEnums := rfl
private noncomputable example : @checkFunEnumSwitchesNoBorrows = @checkFunEnumSwitchesNoBorrows := rfl
private noncomputable example : @checkStmtEnumSwitchesNoBorrows_inv = @checkStmtEnumSwitchesNoBorrows_inv := rfl
private noncomputable example : @mkCharonEnumSwitchSymInv_monomorphicEnums = @mkCharonEnumSwitchSymInv_monomorphicEnums := rfl
private noncomputable example : @mkBodySoundLinkInputs_concreteEnumSym = @mkBodySoundLinkInputs_concreteEnumSym := rfl
private noncomputable example : @mkBodySoundLinkInputs_allCopyEnums_concreteEnumSym = @mkBodySoundLinkInputs_allCopyEnums_concreteEnumSym := rfl
private noncomputable example : @mkBodySoundLinkInputs_monomorphicEnums = @mkBodySoundLinkInputs_monomorphicEnums := rfl
private noncomputable example : @mkBodySoundLinkInputs_allCopyEnums_monomorphicEnums = @mkBodySoundLinkInputs_allCopyEnums_monomorphicEnums := rfl

end BodySoundEnumSwitchInstCanaries

end Aeneas.IrisWP
