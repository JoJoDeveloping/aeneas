/-
  Wave-3D Concrete $N$-Variant Borrow-Bearing (`.symB`) Enum Switch Core
  (`Proofs.Aeneas.IrisWP.BodySoundEnumSwitchSymBCore`, Milestone `M63a` Companion 2a).

  Provides the pure alignment, `prePackAdtBacks` commutation, `EvalSymVal` hole bridge, and
  `AnonBranch3WandTransportAny` proof (`anonBranch3_wand_replace_of_symB_enum`) for $N$-variant
  borrow-bearing `.symB` enum switches (`Option<&mut u64>`, `Result<&mut T, E>`, etc.):
  1. `UpstreamExpandAdtSymBTheorems` & `mkUpstreamExpandAdtSymBTheorems`: concrete wiring to
     `ReorgSoundExpandAdt*`, `OwnStateInterpBase`, and `BodySoundEnumSwitchInst`.
  2. `EnumSwitchSymBDelta` & `CharonExtPinEnumSymBStable`: $N$-variant `.symB` enum-variant
     entry/slot readiness and `extHook` stability across `expandEnumAbs`.
  3. `expandSymEnum_symB_branch_inv`, `expandSymEnum_symB_aligned`,
     `expandEnumAbsEntries_eq_expandSymStructInEntries`, `prePackAdtBacks_vals_and_commute`,
     `evalSymVal_variant_symB_inv`, `evalSymVal_symB_enum_hole`.
  4. `anonBranch3_wand_replace_of_symB_enum`: $N$-variant `.symB` enum transport for
     `AnonBranch3WandTransportAny` across arbitrary `C_in : SymValCtx`.
-/
import Proofs.Aeneas.IrisWP.BodySoundEnumSwitchInst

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

structure UpstreamExpandAdtSymBTheorems {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) : Type 2 where
  AnonBranch3WandTransportAny :
    (LLBC.Loan → LLBC.Loan) → LLBCThreadId → SlotResMap sc.ctx GF → SlotResMap sc.ctx GF →
    (LLBC.Loan → Option Nat) → SymState → SymExecEnv sc.ctx → SymExecEnv sc.ctx → SymVal → SymVal → Prop
  anonBranch3_statUniq_bridge :
    ∀ (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes slotRes' : SlotResMap sc.ctx GF)
      (U : LLBC.Loan → Option Nat) (Ω : SymState) (env_exec env' : SymExecEnv sc.ctx) (v_old w : SymVal),
      AnonBranch3WandTransportAnyStatUniq sc L γt slotRes slotRes' U Ω env_exec env' v_old w →
      AnonBranch3WandTransportAny L γt slotRes slotRes' U Ω env_exec env' v_old w
  expandSymEnum_fields_regions_subset :
    ∀ {Ω₁ : SymState} {t : SymLoanTarget} {tyId : TypeDeclId}
      {σ : SymId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {enumBranches : List ExpandEnumBranch},
      checkCrateEnumFieldRegionsBounded krate = true →
      t.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)) →
      ExpandSymEnum krate sc.opaqueAdts Ω₁ t tyId enumBranches →
      ∀ br ∈ enumBranches, ∀ p ∈ br.fields, ∀ ρ, ρ ≠ .erased →
        p.2.containsRegion ρ = true →
        (SymTy.adt tyId rs ts cs trs).containsRegion ρ = true
  enumAdtVariantFields?_fuel_mono :
    ∀ {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {vid : VariantId} {disc? : Option Int} {res : VariantDecl × List SymTy} {f₁ f₂ : Nat},
      f₁ ≤ f₂ →
      enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid disc? f₁ = some res →
      enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid disc? f₂ = some res
  inshr_symB_contains_of_read? :
    ∀ {Ω : SymState} {t : SymLoanTarget} {σ : SymId} {τ : SymTy},
      (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) →
      t.read? Ω = some (.symB σ τ) →
      σ ∈ Ω.allSyms ∧ Ω.containsSymB σ
  expandAdt_enum_fields_erase :
    ∀ (id : TypeDeclId) (rs₁ : List RegionVar) (ts₁ : List SymTy) (cs : List Int) (trs₁ : List SymTraitRef)
      (rs₂ : List RegionVar) (ts₂ : List SymTy) (trs₂ : List SymTraitRef)
      (vid : VariantId) (disc : Int) (vd : VariantDecl) (fieldTys₁ : List SymTy),
      (SymTy.adt id rs₁ ts₁ cs trs₁).eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true →
      enumAdtVariantFields? krate sc.opaqueAdts id rs₁ ts₁ cs trs₁ vid (some disc) sc.ctx.aliasFuel = some (vd, fieldTys₁) →
      ∃ fieldTys₂,
        enumAdtVariantFields? krate sc.opaqueAdts id rs₂ ts₂ cs trs₂ vid (some disc) sc.ctx.aliasFuel = some (vd, fieldTys₂) ∧
        fieldTys₁.length = fieldTys₂.length ∧
        ∀ i (h1 : i < fieldTys₁.length) (h2 : i < fieldTys₂.length),
          fieldTys₁[i].eqUpToErasedRegions fieldTys₂[i] = true ∧
          sc.ctx.carrier fieldTys₁[i] = sc.ctx.carrier fieldTys₂[i]
  enumVariantFieldSymTys?_eqUpToErasedRegions :
    ∀ {id : TypeDeclId} {vid : VariantId} {disc : Int}
      {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {cs : List Int} {trs₁ trs₂ : List SymTraitRef},
      (SymTy.adt id rs₁ ts₁ cs trs₁).eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true →
      match enumVariantFieldSymTys? sc.env.krate id vid disc rs₁ ts₁ cs trs₁,
            enumVariantFieldSymTys? sc.env.krate id vid disc rs₂ ts₂ cs trs₂ with
      | none, none => True
      | some v₁, some v₂ =>
        v₁.length = v₂.length ∧ ∀ i (h1 : i < v₁.length) (h2 : i < v₂.length), v₁[i].eqUpToErasedRegions v₂[i] = true
      | _, _ => False
  evalSymValTuple_of_perFieldExt_of_statUniq :
    ∀ {vals : SymValEnv sc.ctx},
      vals.StatTypeUniq →
      ∀ (vs : List SymVal) (τs : List SymTy) (tup : rightProdType (τs.map sc.ctx.carrier)),
        vs.length = τs.length →
        EvalSymValTuplePerFieldExt sc vals vs τs tup →
        ∃ extShr : Std.ExtTreeMap LLBC.Loan SymTy compare,
          EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) vals vs τs tup
  inshr_ctx_decomposeAtPred :
    ∀ (p : LLBC.Loan → Bool) (C : SymValCtx),
      (∀ ℓ, ctxEnclosesLoanShr ℓ C = true → p ℓ = false) ∨
      ∃ (C_out C_in : SymValCtx) (ℓ_own : LLBC.Loan),
        C = C_out.comp (.loanShr ℓ_own C_in) ∧
        (∀ ℓ, ctxEnclosesLoanShr ℓ C_out = true → p ℓ = false) ∧
        p ℓ_own = true
  expand_focus_ctx :
    ∀ {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
      (C : SymValCtx) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
      (∀ ℓ, ctxEnclosesLoanShr ℓ C = true → S.ownsSnapFn (L ℓ) = false) →
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          OwnValLoanFrac sc.env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx C → Γ'.get? σ = Γ.get? σ) ∧
             (∀ σ, σ ∈ symBsInCtx C → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx C → Γ_symB.get? σ = some e →
               ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ C = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget sc.env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac sc.env L Γ' Γ_symB' S γt (F.atCtx C) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac sc.env L Γ' Γ_symB' S γt F (C.plug v_hole') τ v_llbc)
  evalSymVal_symB_get_some :
    ∀ {Ω : SymState} {vals : SymValEnv sc.ctx} {σ : SymId} {τ_old τ : SymTy} {a : sc.ctx.carrier τ},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω vals (.symB σ τ_old) τ a →
      ∃ a_old : sc.ctx.carrier τ_old, vals σ τ_old = some a_old
  freshSymAbove : SymState → SymBValEnv → List SymId → List SymVal → List SymId → SymId
  sb_freshSymAbove_ge_full :
    ∀ {Ω : SymState} {ΓB : SymBValEnv} {cs : List SymId} {snaps : List SymVal} {avoid : List SymId} {σ : SymId},
      freshSymAbove Ω ΓB cs snaps avoid ≤ σ →
      ¬ Ω.containsSym σ ∧ (∀ x ∈ avoid, σ ≠ x) ∧ (∀ sn ∈ snaps, sn.containsSym σ = false) ∧
      (∀ s₀ e₀, ΓB.get? s₀ = some e₀ → s₀ ≠ σ ∧ e₀.valSym.containsSym σ = false ∧ e₀.inner.containsPlainSym σ = false)
  sbEvacPlainEnv_lt :
    ∀ (base : SymId) (env' : SymExecEnv sc.ctx) (k : Nat) (ss : List SymId) (ts : List SymTy)
      (Γ : SymValTypedEnv T GF Eff pc) (vb : SymValEnv sc.ctx) {s : SymId},
      s < base →
      (sbEvacPlainEnv (T := T) (GF := GF) (hlc := hlc) (pc := pc) base env' k ss ts Γ vb).1.get? s = Γ.get? s ∧
      ∀ τ, (sbEvacPlainEnv (T := T) (GF := GF) (hlc := hlc) (pc := pc) base env' k ss ts Γ vb).2 s τ = vb s τ
  sbEvacPlainEnv_stat :
    ∀ (base : SymId) (env' : SymExecEnv sc.ctx) (k : Nat) (ss : List SymId) (ts : List SymTy)
      (Γ : SymValTypedEnv T GF Eff pc) (vb : SymValEnv sc.ctx) (ℓ : LLBC.Loan) (τ : SymTy),
      (sbEvacPlainEnv (T := T) (GF := GF) (hlc := hlc) (pc := pc) base env' k ss ts Γ vb).2.stat ℓ τ = vb.stat ℓ τ
  sbEvacPlainEnv_at :
    ∀ (base : SymId) (env' : SymExecEnv sc.ctx) (k j : Nat) (ss : List SymId) (ts : List SymTy)
      (Γ : SymValTypedEnv T GF Eff pc) (vb : SymValEnv sc.ctx) {σⱼ : SymId} {tyⱼ : SymTy},
      ss[j]? = some σⱼ → ts[j]? = some tyⱼ → tyⱼ.hasBorrows = false →
      (sbEvacPlainEnv (T := T) (GF := GF) (hlc := hlc) (pc := pc) base env' k ss ts Γ vb).1.get? (base + (k + j)) = Γ.get? σⱼ ∧
      ∀ τ, (sbEvacPlainEnv (T := T) (GF := GF) (hlc := hlc) (pc := pc) base env' k ss ts Γ vb).2 (base + (k + j)) τ = env'.vals σⱼ τ
  val_plug_inv_props :
    ∀ {v_old w : SymVal},
      v_old.hasLoans = false → w.hasLoans = false →
      (∀ ℓ, v_old.containsBorrowShrRes ℓ = false) → (∀ ℓ, w.containsBorrowShrRes ℓ = false) →
      (∀ ℓ, v_old.containsBorrowMut ℓ = false) → (∀ ℓ, w.containsBorrowMut ℓ = false) →
      ∀ (C : SymValCtx),
        (∀ ℓ, (C.plug w).containsLoan ℓ = (C.plug v_old).containsLoan ℓ)
  sbOssBindCongr :
    ∀ {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc} {vals₁ vals₂ : SymValEnv sc.ctx} {s : SymId} {τ₀ : SymTy},
      Γ₂.get? s = Γ₁.get? s → (∀ τ, vals₂ s τ = vals₁ s τ) →
      OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ₁ vals₁ s τ₀ →
      OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ₂ vals₂ s τ₀
  sbEvalEmptyStaticCongr :
    ∀ {vals₁ vals₂ : SymValEnv sc.ctx} {ext : Std.ExtTreeMap LLBC.Loan SymTy compare}
      {v : SymVal} {τ : SymTy} {a : sc.ctx.carrier τ},
      (∀ s, v.containsSym s = true → ∀ τ₀, vals₂ s τ₀ = vals₁ s τ₀) →
      (∀ ℓ τ₀, vals₂.stat ℓ τ₀ = vals₁.stat ℓ τ₀) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans ext) vals₁ v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans ext) vals₂ v τ a
  sb_containsSymTy_containsSym :
    ∀ {s : SymId} {τ : SymTy} {v : SymVal}, symValContainsSymTy s τ v → v.containsSym s = true
  sb_hasNoSymB_imp_containsSymB_false :
    ∀ {v : SymVal}, v.hasNoSymB = true → ∀ s, v.containsSymB s = false
  ownValShrOnly_replaceInCtx_symB_gen :
    ∀ (L : LLBC.Loan → LLBC.Loan) (Γ₁ Γ₂ : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (C : SymValCtx) (F : BorShrFracMap) (τ : SymTy) {v₁ v₂ : SymVal},
      (∀ s ∈ symBsInCtx C, Γ₁.get? s = Γ₂.get? s) →
      (∀ F₀ τ_sub, symValCtxHoleTy? sc.env.krate C τ = some τ_sub →
        OwnValShrOnly sc.env L Γ₁ S γt F₀ v₁ τ_sub ⊢@{IProp GF} OwnValShrOnly sc.env L Γ₂ S γt F₀ v₂ τ_sub) →
      OwnValShrOnly sc.env L Γ₁ S γt F (C.plug v₁) τ ⊢@{IProp GF} OwnValShrOnly sc.env L Γ₂ S γt F (C.plug v₂) τ
  sbRepackShrOnlyList :
    ∀ (L : LLBC.Loan → LLBC.Loan) (ΓB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (k : Nat) (σs : List SymId) (tys τs₂ : List SymTy)
      (vs_b : List SymVal) (ss_b : List SymBInnerSnap) (fs_b : List BorShrFracMap)
      (F_old F_w : BorShrFracMap),
      σs.length = tys.length → vs_b.length = tys.length → ss_b.length = tys.length → fs_b.length = tys.length →
      (∀ (i : Nat) Fᵢ, fs_b[i]? = some Fᵢ → F_old.atIdx (k + i) = Fᵢ) →
      (∀ (i : Nat) fᵢ sᵢ Fᵢ tyᵢ, vs_b[i]? = some fᵢ → ss_b[i]? = some sᵢ → fs_b[i]? = some Fᵢ → tys[i]? = some tyᵢ →
        (tyᵢ.hasBorrows = false → fᵢ.isPlain = true ∧ sᵢ = .none) ∧
        (tyᵢ.hasBorrows = true → ∃ σᵢ eᵢ, σs[i]? = some σᵢ ∧ ΓB.get? σᵢ = some eᵢ ∧ fᵢ = eᵢ.valSym ∧ sᵢ = eᵢ.inner ∧ Fᵢ = eᵢ.fracMap ∧ eᵢ.origTy = tyᵢ)) →
      ownValShrOnlyListCore sc.env L ΓB S γt false F_old k vs_b τs₂ ∗
      ownSymBInnerShrOnlyListCore sc.env L ΓB S γt ss_b vs_b tys ⊢@{IProp GF}
        ownValShrOnlyListCore sc.env L ΓB S γt true F_w k ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty) τs₂
  tgt_ownValShrOnlyCore_congr_symB :
    ∀ (L : LLBC.Loan → LLBC.Loan) (Γ₁ Γ₂ : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (top : Bool) (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      (top = true → False) →
      v.hasNoSymB = true →
      ownValShrOnlyCore sc.env L Γ₁ S γt top F v τ = ownValShrOnlyCore sc.env L Γ₂ S γt top F v τ
  tgt_ownSymBInnerShrOnlyCore_congr_symB :
    ∀ (L : LLBC.Loan → LLBC.Loan) (Γ₁ Γ₂ : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (s : SymBInnerSnap) (v : SymVal) (τ : SymTy),
      ownSymBInnerShrOnlyCore sc.env L Γ₁ S γt s v τ = ownSymBInnerShrOnlyCore sc.env L Γ₂ S γt s v τ
  ownValLoanFrac_stripPatterns_mp :
    ∀ {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
      {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {F : BorShrFracMap}
      (w : SymVal),
      ((∀ s τ₀, w ≠ .sym s τ₀ ∧ w ≠ .symB s τ₀) ∧ (∀ ℓ sn, w ≠ .loanShr ℓ sn) ∧
       (∀ τ₀, w ≠ .ignored τ₀) ∧ (∀ b, w ≠ .bot b) ∧ (∀ ℓ τ₀, w ≠ .loanMut ℓ τ₀)) →
      ∀ (τ : SymTy) (v_llbc : LLBCVal),
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F w τ v_llbc ⊢@{IProp GF}
          OwnValLoanFrac sc.env L Γ Γ_symB S γt F w (ovsStripPatternsCore τ) v_llbc
  ownValLoanFrac_stripPatterns_mpr :
    ∀ {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
      {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {F : BorShrFracMap}
      (w : SymVal),
      ((∀ s τ₀, w ≠ .sym s τ₀ ∧ w ≠ .symB s τ₀) ∧ (∀ ℓ sn, w ≠ .loanShr ℓ sn) ∧
       (∀ τ₀, w ≠ .ignored τ₀) ∧ (∀ b, w ≠ .bot b) ∧ (∀ ℓ τ₀, w ≠ .loanMut ℓ τ₀)) →
      ∀ (τ : SymTy) (v_llbc : LLBCVal),
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F w (ovsStripPatternsCore τ) v_llbc ⊢@{IProp GF}
          OwnValLoanFrac sc.env L Γ Γ_symB S γt F w τ v_llbc
  OwnValLoanFrac_replaceInCtx_any :
    ∀ (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (Γ Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB Γ_symB' : SymBValEnv) (v_old w : SymVal),
      (∀ et es, w ≠ .slice et es) →
      (∀ F_h τ_h v_sub,
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F_h v_old τ_h v_sub ⊢@{IProp GF}
          OwnValLoanFrac sc.env L Γ' Γ_symB' S γt F_h w τ_h v_sub) →
      ∀ (C : SymValCtx) (F : BorShrFracMap) (τ : SymTy) (v_llbc : LLBCVal),
        (∀ s ∈ symsInCtx C, Γ'.get? s = Γ.get? s) →
        (∀ s ∈ symBsInCtx C, Γ_symB'.get? s = Γ_symB.get? s) →
        (∀ s e, s ∈ symBsInCtx C → Γ_symB.get? s = some e →
          ∀ s', (e.valSym.containsSym s' = true ∨ e.inner.containsPlainSym s' = true) → Γ'.get? s' = Γ.get? s') →
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F (C.plug v_old) τ v_llbc ⊢@{IProp GF}
          OwnValLoanFrac sc.env L Γ' Γ_symB' S γt F (C.plug w) τ v_llbc
  ownValLoanFrac_plain_evalSymVal_to_hiOwnRel_of_coh :
    ExpandSymBEnvCoherent sc →
    ∀ {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
      {Ω Ω_eval : SymState} {env_exec : SymExecEnv sc.ctx} {vals_symB : SymValEnv sc.ctx}
      {extShr : Std.ExtTreeMap LLBC.Loan SymTy compare}
      {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
      {F : BorShrFracMap} {f : SymVal} {ty ty₂ : SymTy} {v : LLBCVal} {a : sc.ctx.carrier ty}
      {H : HiTyRel T GF Eff pc},
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShr →
      (∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ f → SymBindingCoherent sc.env sc.ctx sc.bridge Γ vals_symB σ₀ τ₀) →
      (hres : sc.env.resolve? ty = some H) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_eval vals_symB f ty a →
      f.isPlain = true → boxDerefPtrPlacesInVal f = [] →
      (ovsStripPatternsCore ty).eqUpToErasedRegions (ovsStripPatternsCore ty₂) = true →
      ((∀ σ τ', f ≠ .sym σ τ') ∨ ty.eqUpToErasedRegions ty₂ = true) →
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F f ty₂ v ⊢@{IProp GF}
        ∃ a_hi : H.HiTy, ⌜sc.bridge.rel ty H hres a a_hi⌝ ∗ H.ownRel γt a_hi v
  evalSymVal_replaceWithVal_inShr_pres :
    ∀ {Ω Ω' : SymState} {vals₁ vals₂ : SymValEnv sc.ctx} {v_old w : SymVal},
      (∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ) →
      (∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal},
        t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∃ (t' : SymReadTarget) (snap' : SymVal),
          findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap') ∧
          (snap' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug v_old ∧ snap' = C_sub.plug w ∧
            ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms)) →
      (∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t : SymReadTarget), t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
        ∀ σ, snap.containsSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀) →
      (∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' vals₂ v_old τ_sub a_sub →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' vals₂ w τ_sub a_sub) →
      ∀ {v : SymVal} {τ : SymTy} {a : sc.ctx.carrier τ},
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₁ v τ a →
        (∀ s, v.containsSym s = true → ∀ τ₀, vals₂ s τ₀ = vals₁ s τ₀) →
        (∀ ℓ τ₀, vals₂.stat ℓ τ₀ = vals₁.stat ℓ τ₀) →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' vals₂ v τ a
  symBInnerSnap_isAllNone_props :
    ∀ (s : SymBInnerSnap), SymBInnerSnap.isAllNone s = true →
      (∀ o L ℓ_p, s.shrFracSum o L ℓ_p = 0)
  valSymBShrFracSum_expandSymBList_eq :
    ∀ (o : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan)
      (Γ_symB Γ_symB' : SymBValEnv) (σ : SymId) (ty_old : SymTy)
      (σs : List SymId) (subTys : List SymTy) {e0 : SymBValEntry} {fs : List SymVal} {ss_in : List SymBInnerSnap},
      Γ_symB.get? σ = some e0 →
      (e0.valSym = .tuple fs ∨ ∃ tid vid disc, e0.valSym = .variant tid vid disc fs) →
      ((e0.inner = .none ∧ ss_in = List.replicate subTys.length .none) ∨ (e0.inner = .fields ss_in ∧ ss_in.length = subTys.length)) →
      σs.length = subTys.length → fs.length = subTys.length →
      (∀ i σᵢ tyᵢ fᵢ sᵢ, σs[i]? = some σᵢ → subTys[i]? = some tyᵢ → fs[i]? = some fᵢ → ss_in[i]? = some sᵢ →
        (tyᵢ.hasBorrows = true → ∃ eᵢ, Γ_symB'.get? σᵢ = some eᵢ ∧ eᵢ.valSym = fᵢ ∧ eᵢ.fracMap = e0.fracMap.atIdx i ∧ eᵢ.inner = sᵢ) ∧
        (tyᵢ.hasBorrows = false → fᵢ.hasNoLoansOrBorrows = true ∧ sᵢ.shrFracSum o L' ℓ_p = 0)) →
      valSymBShrFracSumList o Γ_symB' L' ℓ_p ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty) =
        valSymBShrFracSum o Γ_symB L' ℓ_p (.symB σ ty_old)
  replaceWithVal?_containsSymB_back_any :
    ∀ {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal} {σs : List SymId},
      ((∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ)) →
      (∀ s ∈ σs, Ω.SymFresh s) →
      (∀ σ₀ τ₀, symValContainsSymBTy σ₀ τ₀ w → σ₀ ∈ σs) →
      t.read? Ω = some v_old → (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) →
      t.replaceWithVal? Ω w = some Ω₁ →
      ∀ (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry),
        (∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs) →
        (∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs) →
        (∀ e s, pred e = true → ∀ e' ∈ rep e, e'.containsSymB s = true → s ∈ σs) →
        let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
        ∀ s, Ω'.containsSymB s → s ∈ σs ∨ (s ∉ σs ∧ Ω.containsSymB s)
  symExpand_replaceWithVal?_pure_any :
    ∀ {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
      (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry),
      (∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs) →
      (∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs) →
      ((∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ)) →
      v_old.hasLoans = false → (∀ ℓ, v_old.containsBorrowShrRes ℓ = false) →
      (∀ ℓ, v_old.containsBorrowMut ℓ = false) →
      t.read? Ω = some v_old → (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) →
      w.hasLoans = false → (∀ ℓ, w.containsBorrowShrRes ℓ = false) →
      (∀ ℓ, w.containsBorrowMut ℓ = false) →
      t.replaceWithVal? Ω w = some Ω₁ →
      let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
      Ω'.staticLoans = Ω.staticLoans ∧
      (∀ ℓ, SymHoleHostedLoanShr Ω' ℓ ↔ SymHoleHostedLoanShr Ω ℓ) ∧
      (∀ ℓ, SymHoleHostedLoanMut Ω' ℓ ↔ SymHoleHostedLoanMut Ω ℓ) ∧
      (∀ ℓ, ExtMutInState sc.ext Ω' ℓ → ExtMutInState sc.ext Ω ℓ) ∧
      (∀ ℓ, AbsHostedLoanShr Ω' ℓ → AbsHostedLoanShr Ω ℓ) ∧
      (∀ ℓ ty, hasLoanMutAt Ω' ℓ ty → hasLoanMutAt Ω ℓ ty) ∧
      (∀ ℓ τ₂, loanMutEraseTyCompat Ω ℓ τ₂ = true → loanMutEraseTyCompat Ω' ℓ τ₂ = true) ∧
      (∀ ℓ, ℓ ∈ Ω'.allLoans → ℓ ∈ Ω.allLoans) ∧
      (∀ ℓ, Ω'.containsBorrowShrRes ℓ → Ω.containsBorrowShrRes ℓ) ∧
      (StateWF krate sc.opaqueAdts sc.ext Ω' →
        ∀ {ℓ : LLBC.Loan} {t_r : SymReadTarget} {snap : SymVal},
          t_r.isHoleTarget = true → t_r.read? Ω = some (.loanShr ℓ snap) →
          ∃ (t' : SymReadTarget) (snap' : SymVal),
            findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap') ∧
            (snap' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug v_old ∧ snap' = C_sub.plug w ∧
              ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms))
  projSlotTyCoherent_replaceTarget_any :
    ∀ {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal} {σs : List SymId},
      (∀ s ∈ σs, Ω.SymFresh s) →
      ((∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ)) →
      (∀ σ₀ τ₀, symValContainsSymBTy σ₀ τ₀ w → σ₀ ∈ σs) →
      (∀ σ₀ τ₁ τ₂, symValContainsSymBTy σ₀ τ₁ w → symValContainsSymBTy σ₀ τ₂ w → τ₁ = τ₂) →
      t.read? Ω = some v_old → (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) →
      t.replaceWithVal? Ω w = some Ω₁ →
      ProjSlotTyCoherent Ω → ProjSlotTyCoherent Ω₁
  expandAdt_prePackAdtBacks :
    ∀ {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
      {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
      {slotRes₁ slotRes₂ : SlotResMap sc.ctx GF} {U : LLBC.Loan → Option Nat}
      {ectx : EdgeResCtx sc.ctx GF} {edges : List (HandoffEdge sc.ctx GF)}
      {F_abs : AbsId → List AbsEntryFrac} {Ω₁ : SymState} {env_exec : SymExecEnv sc.ctx}
      (σ : SymId) (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (vid? : Option VariantId) (fieldTys : List SymTy) (origTup : rightProdType (fieldTys.map sc.ctx.carrier)) (σs : List SymId),
      σ ∉ σs →
      (SlotResEraseCoherent sc.ctx slotRes₁ L U (· ∈ Ω₁.allLoans) → SlotResEraseCoherent sc.ctx slotRes₂ L U (· ∈ Ω₁.allLoans)) →
      (∀ A ∈ Ω₁.abs, ∀ p ∈ absInKeys A ++ ectx.inWiresOf A.id ++ absOutKeys A ++ ectx.outWiresOf A.id,
        ∀ a : sc.ctx.carrier p.2, (slotRes₁ p.1 p.2 a ⊢@{IProp GF} slotRes₂ p.1 p.2 a) ∧ (slotRes₂ p.1 p.2 a ⊢@{IProp GF} slotRes₁ p.1 p.2 a)) →
      (∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true → ∃ id' rs' ts' cs' trs' R, e = .projLoans σ (.adt id' rs' ts' cs' trs') R) →
      ExpandAdtPrePackAdtReady sc.env sc.ctx sc.bridge L γt slotRes₂ U Ω₁.abs σ id rs ts cs trs vid? fieldTys origTup σs →
      ProjSlotTyCoherent { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } } →
      let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } }
      let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.adt _ _ _ _ _) _ => σ₀ == σ | _ => false
      let rep : AbsProjEntry → List AbsProjEntry := fun e => (σs.zip fieldTys).filterMap fun (σᵢ, tᵢ) =>
        let Rᵢ := e.regions.filter (tᵢ.containsRegion ·); if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
      let F_abs' : AbsId → List AbsEntryFrac := fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (F_abs aid) | none => F_abs aid
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs L Γ Γ_symB S γt slotRes₁ U ectx edges F_abs Ω₁ env_exec ⊢@{IProp GF}
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs L Γ Γ_symB S γt slotRes₂ U ectx edges F_abs' Ω'
          (prePackAdtBacks sc.ctx Ω₁.abs σ id rs ts cs trs vid? fieldTys origTup (σs.zip fieldTys) env_exec)
  evacuateForExpand :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit0 : CharonStateWit sc γt Ω env_exec)
      {σs : List SymId}, (∀ s ∈ σs, Ω.SymFresh s) →
      (extPin : CharonExtPinHook T GF sc) →
      CharonStateInterpBody sc γt γf fr Ω env_exec wit0 extPin ⊢@{IProp GF}
        ∃ wit : CharonStateWit sc γt Ω env_exec,
          ⌜(∀ s ∈ σs, s ∉ wit.complSyms ∧ wit.Γ_symB.get? s = none) ∧
            (∀ s₀ e₀, (Ω.containsSymB s₀ ∨ s₀ ∈ wit.complSyms) → wit.Γ_symB.get? s₀ = some e₀ →
              ∀ s ∈ σs, e₀.valSym.containsSym s = false ∧ e₀.inner.containsPlainSym s = false)⌝ ∗
          CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin
  peek_pure :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (extPin : CharonExtPinHook T GF sc),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
        ⌜StateWF krate sc.opaqueAdts sc.ext Ω ∧
          SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
            Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans ∧
          ProjSlotTyCoherent Ω ∧
          AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
          (∀ aid, Ω.AbsIdFresh aid → env_exec.backs aid = fun _ => pure (SlotValMap.empty sc.ctx))⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin
  replaceTarget_any :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ : SymState) (env_exec env' : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      {t : SymLoanTarget} {τ_old : SymTy} {v_old w : SymVal} {σs : List SymId}
      (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry),
      (∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs) →
      (∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs) →
      (∀ e s, pred e = true → ∀ e' ∈ rep e, e'.containsSymB s = true → s ∈ σs) →
      (∀ s ∈ σs, Ω.SymFresh s) → (∀ s ∈ σs, s ∉ wit.complSyms ∧ wit.Γ_symB.get? s = none) →
      ((∃ σ, v_old = .sym σ τ_old) ∨ (∃ σ, v_old = .symB σ τ_old)) →
      ((∃ i, ovsStripPatternsCore τ_old = .box i) ∨
       (∃ ts, ovsStripPatternsCore τ_old = .tuple ts) ∨
       (∃ id rs ts cs trs, ovsStripPatternsCore τ_old = .adt id rs ts cs trs)) →
      v_old.hasLoans = false → (∀ ℓ, v_old.containsBorrowShrRes ℓ = false) → (∀ ℓ, v_old.containsBorrowMut ℓ = false) →
      w.hasLoans = false → (∀ ℓ, w.containsBorrowShrRes ℓ = false) → (∀ ℓ, w.containsBorrowMut ℓ = false) →
      (∀ τ, w ≠ .ignored τ) → (∀ et es, w ≠ .slice et es) →
      (∀ σ₀ τ₀, symValContainsSymBTy σ₀ τ₀ w → σ₀ ∈ σs) →
      (∀ σ₀ τ₁ τ₂, symValContainsSymBTy σ₀ τ₁ w → symValContainsSymBTy σ₀ τ₂ w → τ₁ = τ₂) →
      (∀ s, w.containsSym s = true → s ∈ σs) →
      boxDerefPtrPlacesInVal w = [] →
      (∀ o L' ℓ_p, valShrFracSum o L' BorShrFracMap.empty ℓ_p v_old = 0 ∧ ∀ F₀, valShrFracSum o L' F₀ ℓ_p v_old = 0 ∧ valResFracSum o L' F₀ ℓ_p v_old = 0) →
      (∀ o L' ℓ_p F₀, valShrFracSum o L' F₀ ℓ_p w = 0 ∧ valResFracSum o L' F₀ ℓ_p w = 0) →
      t.read? Ω = some v_old → (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) →
      AbsTargetPointeePreserved Ω t w →
      (∀ s₀ e₀, Ω.containsSymB s₀ → wit.Γ_symB.get? s₀ = some e₀ → ∀ s ∈ σs, e₀.valSym.containsSym s = false ∧ e₀.inner.containsPlainSym s = false) →
      t.replaceWithVal? Ω w = some Ω₁ →
      ∀ (slotRes' : SlotResMap sc.ctx GF), (∀ ℓ τ a, slotRes' (.loan ℓ) τ a = wit.slotRes (.loan ℓ) τ a) →
      (env'.innerOrigin = env_exec.innerOrigin ∧ env'.usedOrigins = env_exec.usedOrigins ∧
        (∀ aid, Ω₁.AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty sc.ctx)) ∧
        (∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ) ∧
        (∀ ℓ τ₀, env'.vals.stat ℓ τ₀ = env_exec.vals.stat ℓ τ₀)) →
      StateWF krate sc.opaqueAdts sc.ext { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } →
      (MutLoanSlotTyCoherent sc.env wit.L wit.U Ω →
        MutLoanSlotTyCoherent sc.env wit.L wit.U { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }) →
      (MutLoanSlotTyCoherent sc.env wit.L wit.U Ω → MutLoanSlotTyCoherent sc.env wit.L wit.U Ω₁) →
      (∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
        let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals v_old τ_sub a_sub →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w τ_sub a_sub) →
      (∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_old τ_sub a_sub →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } env'.vals w τ_sub a_sub) →
      AnonBranch3WandTransportAny wit.L γt wit.slotRes slotRes' wit.U Ω env_exec env' v_old w →
      (∀ σ, v_old = .sym σ τ_old → ∃ (H_old : HiTyRel T GF Eff pc) (a_hi : H_old.HiTy), wit.Γ.Binds σ H_old a_hi) →
      (v_old.hasNoSymB = true →
        ∃ Γ_sym : SymValTypedEnv T GF Eff pc,
          (∀ s ∉ σs, Γ_sym.get? s = wit.Γ.get? s) ∧
          (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → SymBindingCoherent sc.env sc.ctx sc.bridge Γ_sym env'.vals s₀ τ₀) ∧
          (∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b w → False) ∧
          (∀ o L' ℓ_p, valSymBShrFracSum o wit.Γ_symB L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p v_old) ∧
          (∀ (Γ_in Γ_out : SymValTypedEnv T GF Eff pc) (F_h : BorShrFracMap) (τ_h : SymTy) (v_sub : LLBCVal),
            (ovsStripPatternsCore τ_h).eqUpToErasedRegions (ovsStripPatternsCore τ_old) = true →
            (∀ s, v_old.containsSym s = true → Γ_in.get? s = wit.Γ.get? s) →
            (∀ s, w.containsSym s = true → Γ_out.get? s = Γ_sym.get? s) →
            OwnValLoanFrac sc.env wit.L Γ_in wit.Γ_symB wit.S γt F_h v_old τ_h v_sub ⊢@{IProp GF}
              OwnValLoanFrac sc.env wit.L Γ_out wit.Γ_symB wit.S γt F_h w τ_h v_sub)) →
      (let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
       let vals_symB' : SymValEnv sc.ctx := { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ }
       v_old.hasNoSymB = false → ∀ (F_h : BorShrFracMap) (τ_h : SymTy) (v_sub : LLBCVal),
        (ovsStripPatternsCore τ_h).eqUpToErasedRegions (ovsStripPatternsCore τ_old) = true →
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h v_old τ_h v_sub ⊢@{IProp GF}
          ∃ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
            ⌜(∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) ∧
             (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → SymBindingCoherent sc.env sc.ctx sc.bridge Γ' env'.vals s₀ τ₀) ∧
             (∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b w →
               ∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier τ_b) (heq : sc.ctx.carrier e.origTy = sc.ctx.carrier τ_b),
                 Γ_symB'.get? σ₀ = some e ∧ e.origTy = τ_b ∧ env'.vals σ₀ τ_b = some a_l1 ∧
                 EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' e.valSym e.origTy (cast heq.symm a_l1)) ∧
             (∀ σ_b e σ₀ τ₀, σ_b ∈ σs → Ω'.containsSymB σ_b → Γ_symB'.get? σ_b = some e →
               (SymValContainsSymTy σ₀ τ₀ e.valSym ∨ SymBInnerContainsSymTy σ₀ τ₀ e.inner) →
               SymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' σ₀ τ₀) ∧
             (∀ σ_b e, σ_b ∈ σs → Ω'.containsSymB σ_b → Γ_symB'.get? σ_b = some e →
               SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' e.inner e.valSym e.origTy) ∧
             (∀ o L' ℓ_p, valSymBShrFracSum o Γ_symB' L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p v_old) ∧
             (∀ s e, (Ω'.containsSymB s ∨ s ∈ wit.complSyms) → Γ_symB'.get? s = some e →
               (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
               (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true))⌝ ∗
            OwnValLoanFrac sc.env wit.L Γ' Γ_symB' wit.S γt F_h w τ_h v_sub) →
      (∀ Γ' Γ_symB',
        let F_abs' : AbsId → List AbsEntryFrac := fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (wit.F_abs aid) | none => wit.F_abs aid
        let env_vals := env_exec.withVals (fun _ => env'.vals)
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω₁ env_vals ⊢@{IProp GF}
          InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt slotRes' wit.U wit.ectx wit.edges F_abs'
            { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } env') →
      ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc),
      (let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
       let F_abs' : AbsId → List AbsEntryFrac := fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (wit.F_abs aid) | none => wit.F_abs aid
       extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
         extPin₂ Ω' wit.L wit.S slotRes' wit.U wit.edges wit.ectx F_abs' wit.shrReqs wit.extShrRetired) →
      let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ ⊢@{IProp GF}
        ∃ wit' : CharonStateWit sc γt Ω' env', CharonStateInterpBody sc γt γf fr Ω' env' wit' extPin₂


/-- Concrete instantiation of `UpstreamExpandAdtSymBTheorems` from public upstream
    `ReorgSoundExpandAdt*`, `OwnStateInterpBase`, and `BodySoundEnumSwitchInst` theorems. -/
noncomputable def mkUpstreamExpandAdtSymBTheorems {T : Type} [Target T]
    {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hbcoh : ExpandSymBEnvCoherent sc)
    (delta : ExpandAdtUpstreamDelta sc) :
    UpstreamExpandAdtSymBTheorems sc where
  AnonBranch3WandTransportAny := AnonBranch3WandTransportAny sc
  anonBranch3_statUniq_bridge := delta.anonBranch3_statUniq_bridge
  expandSymEnum_fields_regions_subset := expandSymEnum_fields_regions_subset
  enumAdtVariantFields?_fuel_mono := enumAdtVariantFields?_fuel_mono
  inshr_symB_contains_of_read? := inshr_symB_contains_of_read?
  expandAdt_enum_fields_erase := expandAdt_enum_fields_erase
  enumVariantFieldSymTys?_eqUpToErasedRegions := enumVariantFieldSymTys?_eqUpToErasedRegions
  evalSymValTuple_of_perFieldExt_of_statUniq := evalSymValTuple_of_perFieldExt_of_statUniq sc
  inshr_ctx_decomposeAtPred := inshr_ctx_decomposeAtPred
  expand_focus_ctx := expand_focus_ctx
  evalSymVal_symB_get_some := evalSymVal_symB_get_some
  freshSymAbove := freshSymAbove
  sb_freshSymAbove_ge_full := sb_freshSymAbove_ge_full
  sbEvacPlainEnv_lt := sbEvacPlainEnv_lt
  sbEvacPlainEnv_stat := sbEvacPlainEnv_stat
  sbEvacPlainEnv_at := sbEvacPlainEnv_at
  val_plug_inv_props h1 h2 h3 h4 h5 h6 C := (val_plug_inv_props h1 h2 h3 h4 h5 h6 C).1
  sbOssBindCongr := sbOssBindCongr
  sbEvalEmptyStaticCongr := sbEvalEmptyStaticCongr
  sb_containsSymTy_containsSym := sb_containsSymTy_containsSym
  sb_hasNoSymB_imp_containsSymB_false := sb_hasNoSymB_imp_containsSymB_false
  ownValShrOnly_replaceInCtx_symB_gen L Γ₁ Γ₂ S γt C F τ {v₁ v₂} h1 h2 :=
    ownValShrOnly_replaceInCtx_symB_gen sc.env L Γ₁ Γ₂ S γt (v₁ := v₁) (v₂ := v₂) C F τ h1 h2
  sbRepackShrOnlyList := sbRepackShrOnlyList sc.env
  tgt_ownValShrOnlyCore_congr_symB L Γ₁ Γ₂ S γt top F v τ hnot _ :=
    tgt_ownValShrOnlyCore_congr_symB sc.env L Γ₁ Γ₂ S γt top F v τ (fun h => False.elim (hnot h))
  tgt_ownSymBInnerShrOnlyCore_congr_symB := tgt_ownSymBInnerShrOnlyCore_congr_symB sc.env
  ownValLoanFrac_stripPatterns_mp := ownValLoanFrac_stripPatterns_mp
  ownValLoanFrac_stripPatterns_mpr := ownValLoanFrac_stripPatterns_mpr
  OwnValLoanFrac_replaceInCtx_any := OwnValLoanFrac_replaceInCtx_any sc.env
  ownValLoanFrac_plain_evalSymVal_to_hiOwnRel_of_coh :=
    fun hb {_} {_} {_} {_} {_} {_} {_} {_} {_} {_} {_} {_} {_} {_} {_} {_} {_} h1 h2 h3 h4 h5 h6 h7 h8 =>
      ownValLoanFrac_plain_evalSymVal_to_hiOwnRel_of_coh hb h1 h2 h3 h4 h5 h6 h7 h8
  evalSymVal_replaceWithVal_inShr_pres := evalSymVal_replaceWithVal_inShr_pres
  symBInnerSnap_isAllNone_props s h := (symBInnerSnap_isAllNone_props s h).1
  valSymBShrFracSum_expandSymBList_eq := valSymBShrFracSum_expandSymBList_eq
  replaceWithVal?_containsSymB_back_any := replaceWithVal?_containsSymB_back_any
  symExpand_replaceWithVal?_pure_any := symExpand_replaceWithVal?_pure_any
  projSlotTyCoherent_replaceTarget_any := projSlotTyCoherent_replaceTarget_any
  expandAdt_prePackAdtBacks := expandAdt_prePackAdtBacks
  evacuateForExpand := CharonStateInterpBody_evacuateForExpand sc
  peek_pure := CharonStateInterpBody_peek_pure sc
  replaceTarget_any := CharonStateInterpBody_replaceTarget_any sc hbcoh delta

/-! ## Section 1: $N$-Variant `EnumSwitchSymBDelta`, `CharonExtPinEnumSymBStable`, & Pure `ExpandSymEnum.expandSymB` Alignment -/

section PureEnumSymBHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Non-vacuous $N$-variant `.symB` enum-variant upstream delta (`Option<&mut u64>`, `Result<&mut T, E>`, etc.):
    counterpart of `ExpandAdtUpstreamDelta.{symB_entry_ready, slotRes_adt_ready}` replacing 1-variant
    `structAdtFields?` with `enumAdtVariantFields?` + runtime `unpackVariant? = some (vid, disc, ⟨fieldTys, tup⟩)`. -/
structure EnumSwitchSymBDelta
    (sc : CharonStateCtx T GF Eff pc krate fd) : Prop where
  symB_variant_entry_ready :
    ∀ (γt : LLBCThreadId) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
      (t : SymLoanTarget) (σ : SymId) (id : TypeDeclId) (rs : List RegionVar)
      (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (vid : VariantId) (disc : Int) (vd : VariantDecl)
      (fieldTys : List SymTy) (newSyms : List SymId)
      (a_enum : sc.ctx.carrier (.adt id rs ts cs trs))
      (tup : rightProdType (fieldTys.map sc.ctx.carrier)),
      (∀ td k_vs, (krate.typeDecls[id]?).join = some td → td.kind = .Enum k_vs →
        (k_vs.map (·.discriminant.value)).Nodup) →
      StateWF krate sc.opaqueAdts sc.ext Ω →
      t.read? Ω = some (.symB σ (.adt id rs ts cs trs)) →
      enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid (some disc) sc.ctx.aliasFuel =
        some (vd, fieldTys) →
      newSyms.length = fieldTys.length →
      (∀ s ∈ newSyms, Ω.SymFresh s) →
      env_exec.vals σ (.adt id rs ts cs trs) = some a_enum →
      sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_enum = some (vid, disc, ⟨fieldTys, tup⟩) →
      ∀ wit : CharonStateWit sc γt Ω env_exec,
        SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
          Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
        SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec →
        SymBExpandEntryReady sc.env Ω wit.Γ_symB wit.complSyms
          σ (.adt id rs ts cs trs) (some (vid, disc)) fieldTys newSyms
  slotRes_variant_ready :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx) (extPin : CharonExtPinHook T GF sc)
      (t : SymLoanTarget) (σ : SymId) (id : TypeDeclId) (rs : List RegionVar)
      (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (vid : VariantId) (disc : Int) (vd : VariantDecl)
      (fieldTys : List SymTy) (σs : List SymId)
      (a_enum : sc.ctx.carrier (.adt id rs ts cs trs))
      (tup : rightProdType (fieldTys.map sc.ctx.carrier)),
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ →
        e.kind = .projLoans ∧
        e.ty?.any (·.eqUpToErasedRegions (.adt id rs ts cs trs)) = true ∧
        ∀ r ∈ e.regions, (SymTy.adt id rs ts cs trs).containsRegion r = true) →
      t.read? Ω = some (.symB σ (.adt id rs ts cs trs)) →
      enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid (some disc) sc.ctx.aliasFuel =
        some (vd, fieldTys) →
      σs.length = fieldTys.length → σs.Nodup → (∀ s ∈ σs, Ω.SymFresh s) →
      t.replaceWithVal? Ω
        (.variant id vid disc ((σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) = some Ω₁ →
      env_exec.vals σ (.adt id rs ts cs trs) = some a_enum →
      sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_enum = some (vid, disc, ⟨fieldTys, tup⟩) →
      ∀ (wit : CharonStateWit sc γt Ω env_exec),
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
          ∃ slotRes' : SlotResMap sc.ctx GF,
            ⌜(∀ k τ a, (∀ s ∈ σs, ∀ r, k ≠ .proj s r) → slotRes' k τ a = wit.slotRes k τ a) ∧
             SlotResEraseCoherent sc.ctx slotRes' wit.L wit.U (· ∈ Ω₁.allLoans) ∧
             ExpandAdtPrePackAdtReady sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U
               Ω₁.abs σ id rs ts cs trs (some vid) fieldTys tup σs⌝ ∗
            CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin

/-- `extHook` stability across `.symB` enum projector expansion (`expandEnumAbs` + fresh `.proj` keys in `slotRes'`). -/
def CharonExtPinEnumSymBStable
    (sc : CharonStateCtx T GF Eff pc krate fd) (extHook : CharonExtPinHook T GF sc) : Prop :=
  ∀ {Ω Ω_mid : SymState} {σs : List SymId}
    {pred : AbsProjEntry → Bool} {rep : AbsProjEntry → List AbsProjEntry},
    (∀ s ∈ σs, Ω.SymFresh s) →
    Ω_mid.abs = Ω.abs →
    Ω_mid.staticLoans = Ω.staticLoans →
    (∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs) →
    (∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs) →
    ∀ L S slotRes U edges ectx F_abs shrReqs extRet slotRes',
      (∀ k τ a, (∀ s ∈ σs, ∀ r, k ≠ .proj s r) → slotRes' k τ a = slotRes k τ a) →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      let Ω' : SymState :=
        { Ω_mid with abs := Ω_mid.abs.map fun A : RegionAbs =>
            { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
      let F_abs' : AbsId → List AbsEntryFrac := fun aid =>
        match Ω_mid.findAbs? aid with
        | some A => expandProjEntriesF pred rep A.entries (F_abs aid)
        | none => F_abs aid
      extHook Ω' L S slotRes' U edges ectx F_abs' shrReqs extRet

theorem CharonExtPinEnumSymBStable.trivial
    (sc : CharonStateCtx T GF Eff pc krate fd) :
    CharonExtPinEnumSymBStable sc (fun _ _ _ _ _ _ _ _ _ _ => True) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True.intro

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem bsb_enumVariantFieldSymTys?_of_enumAdtVariantFields?
    {opaqueAdts : List TypeDeclId} {id : TypeDeclId}
    {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {vid : VariantId} {disc : Int} {vd : VariantDecl} {fieldTys : List SymTy}
    (hen : enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) 16 = some (vd, fieldTys)) :
    enumVariantFieldSymTys? krate id vid disc rs ts cs trs = some fieldTys := by
  dsimp only [enumAdtVariantFields?] at hen
  split at hen; · cases hen
  · dsimp only [Bind.bind, Option.bind] at hen
    cases htd : (krate.typeDecls[id]?).join with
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
              rcases hen with ⟨hvd_eq, hft⟩; subst vd' hft
              dsimp only [enumVariantFieldSymTys?]
              simp only [htd, hk, hvid, hdisc_b, ↓reduceIte]
              have hsub : (vd.fields.map (semSubstLLBCConsts cs ∘ FieldDecl.ty)) =
                  (vd.fields.map fun f => substLLBCConstsSym cs f.ty) := rfl
              rw [← hsub, hraw]
          | _ => rw [hk] at hen; cases hen

theorem bsb_evalSymVal_symB_of_coh
    (sc : CharonStateCtx T GF Eff pc krate fd) {γt : LLBCThreadId}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} (wit : CharonStateWit sc γt Ω env_exec)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    {h_u : SymHole} {σ : SymId} {ty_old : SymTy}
    (hlook : (SymLoanTarget.symHole h_u).read? Ω = some (.symB σ ty_old))
    (hns : ∀ el, ty_old ≠ .slice el) :
    ∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier ty_old) (heq : sc.ctx.carrier e.origTy = sc.ctx.carrier ty_old),
      wit.Γ_symB.get? σ = some e ∧ env_exec.vals σ ty_old = some a_l1 ∧
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans)
        wit.vals_symB e.valSym e.origTy (cast heq.symm a_l1) := by
  have hp : ∀ (C : SymValCtx), symValContainsSymBTy σ ty_old (C.plug (.symB σ ty_old)) := fun C => by
    induction C with
    | hole => exact .symB | box _ ih => exact .box ih | borrowMut _ _ ih => exact .borrowMut ih
    | loanShr _ _ ih => exact .loanShr ih | tuple _ _ _ ih => exact .tuple (by simp) ih
    | variant _ _ _ _ _ _ ih => exact .variant (by simp) ih | array _ _ _ _ ih => exact .array (by simp) ih
    | slice _ _ _ _ ih => exact .slice (by simp) ih
  have hmem' : SymStateContainsEnvSymBTy Ω σ ty_old := by
    cases h_u with
    | localHole x C =>
      simp only [SymLoanTarget.read?, SymHole.read?] at hlook
      cases hx : Ω.getLocal? x <;> simp [hx] at hlook; rename_i sl; cases sl <;> simp at hlook; rename_i v₀
      rw [SymValCtx.extract?_eq_some_iff] at hlook; exact Or.inl ⟨x, v₀, hx, hlook ▸ hp C⟩
    | anonHole u C =>
      simp only [SymLoanTarget.read?, SymHole.read?] at hlook
      cases hu : Ω.getAnon? u <;> simp [hu] at hlook; rename_i v₀
      rw [SymValCtx.extract?_eq_some_iff] at hlook; exact Or.inr (Or.inl ⟨u, v₀, hu, hlook ▸ hp C⟩)
  rcases hcoh.symBCoherent σ ty_old hmem' with ⟨e, a_l1, heq, hg, _, hv, hev⟩ | ⟨el, _, _, _, _, _, hslice, _⟩
  · exact ⟨e, a_l1, heq, hg, hv, hev⟩
  · exact absurd hslice (hns el)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_evalSymVal_ctx_any_extract
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {vals : SymValEnv ctx}
    (C : SymValCtx) (v_hole : SymVal) :
    ∀ {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals (C.plug v_hole) τ a →
      ∃ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
        EvalSymVal krate opaqueAdts ctx sglobSig Ω vals v_hole τ_sub a_sub := by
  have hlist : ∀ (pre : List SymVal) (v_m : SymVal) (post : List SymVal) (el : SymTy) (as' : List (ctx.carrier el)),
      EvalSymValList krate opaqueAdts ctx sglobSig Ω vals (pre ++ v_m :: post) el as' →
      ∃ a_m : ctx.carrier el, EvalSymVal krate opaqueAdts ctx sglobSig Ω vals v_m el a_m := by
    intro pre v_m post el; induction pre with
    | nil => intro as' h; cases h with | cons h1 _ => exact ⟨_, h1⟩
    | cons _ ps ih => intro as' h; cases h with | cons _ h2 => exact ih _ h2
  have htup : ∀ (pre : List SymVal) (v_m : SymVal) (post : List SymVal) (τs : List SymTy)
      (tup : rightProdType (τs.map ctx.carrier)),
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω vals (pre ++ v_m :: post) τs tup →
      ∃ (τ_m : SymTy) (a_m : ctx.carrier τ_m), EvalSymVal krate opaqueAdts ctx sglobSig Ω vals v_m τ_m a_m := by
    intro pre v_m post; induction pre with
    | nil => intro τs tup h; cases h with | single h1 => exact ⟨_, _, h1⟩ | cons h1 _ => exact ⟨_, _, h1⟩
    | cons p ps ih =>
      intro τs tup h; generalize hvs : (p :: ps ++ v_m :: post) = vs at h
      cases h with
      | nil => simp at hvs
      | single _ => cases ps <;> simp at hvs
      | cons _ h2 => injection hvs with _ htl; exact ih _ _ (htl ▸ h2)
  induction C with
  | hole => intro τ a hev; exact ⟨τ, a, hev⟩
  | box C_i ih =>
    intro τ; induction τ with
    | pattern _ _ ihp => intro a h; cases h with | pattern hb _ => exact ihp hb
    | box _ => intro a h; cases h with | box hi => exact ih hi
    | _ => intro a h; cases h
  | borrowMut _ C_i ih =>
    intro τ; induction τ with
    | pattern _ _ ihp => intro a h; cases h with | pattern hb _ => exact ihp hb
    | ref _ _ kd => intro a h; cases kd with | Shared => cases h | Mut => cases h with | borrowMut hi => exact ih hi
    | _ => intro a h; cases h
  | loanShr _ C_i ih =>
    intro τ; induction τ with
    | pattern _ _ ihp =>
      intro a h; cases h with
      | loanShr hi => exact ih hi
      | pattern hb _ => exact ihp hb
    | _ =>
      intro a h; cases h with
      | loanShr hi => exact ih hi
  | tuple pre C_i post ih =>
    intro τ; induction τ with
    | pattern _ _ ihp => intro a h; cases h with | pattern hb _ => exact ihp hb
    | tuple τs => intro a h; cases h with | tuple ht _ _ => obtain ⟨_, _, hm⟩ := htup pre _ post τs _ ht; exact ih hm
    | adt _ _ _ _ _ => intro a h; cases h with | structAdt _ ht _ => obtain ⟨_, _, hm⟩ := htup pre _ post _ _ ht; exact ih hm
    | _ => intro a h; cases h
  | variant _ _ _ pre C_i post ih =>
    intro τ; induction τ with
    | pattern _ _ ihp => intro a h; cases h with | pattern hb _ => exact ihp hb
    | adt _ _ _ _ _ => intro a h; cases h with | enumAdt _ ht _ => obtain ⟨_, _, hm⟩ := htup pre _ post _ _ ht; exact ih hm
    | _ => intro a h; cases h
  | array _ pre C_i post ih =>
    intro τ; induction τ with
    | pattern _ _ ihp => intro a h; cases h with | pattern hb _ => exact ihp hb
    | array el _ => intro a h; cases h with | array _ _ hl => obtain ⟨_, hm⟩ := hlist pre _ post el _ hl; exact ih hm
    | slice el => intro a h; cases h with | arrayAsSlice _ hl => obtain ⟨_, hm⟩ := hlist pre _ post el _ hl; exact ih hm
    | _ => intro a h; cases h
  | slice _ pre C_i post ih =>
    intro τ; induction τ with
    | pattern _ _ ihp => intro a h; cases h with | pattern hb _ => exact ihp hb
    | slice el => intro a h; cases h with | slice _ hl => obtain ⟨_, hm⟩ := hlist pre _ post el _ hl; exact ih hm
    | array el _ => intro a h; cases h with | sliceAsArray _ _ hl => obtain ⟨_, hm⟩ := hlist pre _ post el _ hl; exact ih hm
    | _ => intro a h; cases h

/-- Extract full `.symB` branch metadata (`hen16`, `hen_fuel`, `halignA`, `Ω_mid`, `hrep`, `hst`)
    from `ExpandSymEnum.expandSymB` + `enumBranches.find?`. -/
theorem expandSymEnum_symB_branch_inv
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (up : UpstreamExpandAdtSymBTheorems sc)
    {Ω₁ : SymState} {h_scrut : SymHole} {tyId : TypeDeclId}
    {σ : SymId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {enumBranches : List ExpandEnumBranch} {disc : Int} {br : ExpandEnumBranch}
    (hfuel : 16 ≤ sc.ctx.aliasFuel)
    (h_symB : h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)))
    (hex : ExpandSymEnum krate sc.opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches)
    (hfind : enumBranches.find? (fun b => b.disc == disc) = some br) :
    ∃ (td : TypeDecl) (k_vs : List VariantDecl) (vd : VariantDecl) (Ω_mid : SymState),
      br ∈ enumBranches ∧
      (krate.typeDecls[tyId]?).join = some td ∧
      td.kind = .Enum k_vs ∧
      br.disc = disc ∧
      vd.discriminant.value = disc ∧
      (br.fields.map Prod.fst).Nodup ∧
      (∀ p ∈ br.fields, Ω₁.SymFresh p.1) ∧
      (∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ →
        e.kind = .projLoans ∧
        e.ty?.any (·.eqUpToErasedRegions (.adt tyId rs ts cs trs)) = true ∧
        ∀ r ∈ e.regions, (SymTy.adt tyId rs ts cs trs).containsRegion r = true) ∧
      enumAdtVariantFields? krate sc.opaqueAdts tyId rs ts cs trs br.variantId (some disc) 16 =
        some (vd, br.fields.map Prod.snd) ∧
      enumAdtVariantFields? krate sc.opaqueAdts tyId rs ts cs trs br.variantId (some disc) sc.ctx.aliasFuel =
        some (vd, br.fields.map Prod.snd) ∧
      (SymLoanTarget.symHole h_scrut).replaceWithVal? Ω₁
        (.variant tyId br.variantId disc
          (br.fields.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f)) = some Ω_mid ∧
      br.state = expandEnumAbs Ω_mid σ (.adt tyId rs ts cs trs) br.fields := by
  have hbr_mem : br ∈ enumBranches := List.mem_of_find?_eq_some hfind
  have hbr_disc : br.disc = disc :=
    beq_iff_eq.mp (List.find?_some (p := fun b : ExpandEnumBranch => b.disc == disc) hfind)
  obtain ⟨i, hget_i⟩ := List.mem_iff_getElem?.mp hbr_mem
  have hi_lt_br : i < enumBranches.length := (List.getElem?_eq_some_iff.mp hget_i).1
  cases hex with
  | expandSym hread' _ _ _ _ _ _ _ _ _ =>
    simp only [SymLoanTarget.read?] at hread'; rw [h_symB] at hread'; cases hread'
  | @expandSymB σ' rs' ts' cs' trs' td k_vs _ hread' _ _ hnotOpId htd hnotOpTd harity henum halignA hlen hbranches =>
    simp only [SymLoanTarget.read?] at hread'
    rw [h_symB] at hread'
    injection hread' with h1
    injection h1 with hσ_eq hty_eq
    injection hty_eq with _ hrs hts hcs htrs
    subst hσ_eq; subst hrs; subst hts; subst hcs; subst htrs
    have hi_lt : i < k_vs.length := hlen ▸ hi_lt_br
    obtain ⟨hvid, hdisc_i, _, hnd, hfresh, ⟨rawTys, hraw16, hflds⟩, Ω_mid, hrep, hst⟩ :=
      hbranches i hi_lt br hget_i
    subst hvid
    have hvd_disc : (k_vs[br.variantId]'hi_lt).discriminant.value = disc := hdisc_i.symm.trans hbr_disc
    have hen16 :
        enumAdtVariantFields? krate sc.opaqueAdts tyId rs ts cs trs br.variantId (some disc) 16 =
          some (k_vs[br.variantId]'hi_lt, br.fields.map Prod.snd) := by
      dsimp only [enumAdtVariantFields?]
      simp only [hnotOpId, Bool.false_eq_true, ↓reduceIte, htd, Bind.bind, Option.bind,
        hnotOpTd, harity.1, harity.2.1, harity.2.2.1, harity.2.2.2, bne_self_eq_false,
        Bool.false_or, henum, List.getElem?_eq_getElem hi_lt, hvd_disc, hraw16, Pure.pure, hflds]
    exact ⟨td, k_vs, k_vs[br.variantId]'hi_lt, Ω_mid, hbr_mem, htd, henum, hbr_disc, hvd_disc,
      hnd, hfresh, halignA, hen16, up.enumAdtVariantFields?_fuel_mono hfuel hen16,
      hvd_disc ▸ hrep, hst⟩

/-- Proves `ExpandSymBAligned Ω₁ (.symHole h_scrut) enumBranches` directly from `ExpandSymEnum.expandSymB`'s
    `halignA` guard + `checkCrateEnumFieldRegionsBounded krate = true`. -/
theorem expandSymEnum_symB_aligned
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (up : UpstreamExpandAdtSymBTheorems sc)
    {Ω₁ : SymState} {h_scrut : SymHole} {tyId : TypeDeclId}
    {σ : SymId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {enumBranches : List ExpandEnumBranch}
    (hbndCrate : checkCrateEnumFieldRegionsBounded krate = true)
    (h_symB : h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)))
    (hex : ExpandSymEnum krate sc.opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches) :
    ExpandSymBAligned Ω₁ (.symHole h_scrut) enumBranches := by
  have hread_t : (SymLoanTarget.symHole h_scrut).read? Ω₁ =
      some (.symB σ (.adt tyId rs ts cs trs)) := h_symB
  have hsub := up.expandSymEnum_fields_regions_subset hbndCrate hread_t hex
  cases hex with
  | expandSym hread' _ _ _ _ _ _ _ _ _ =>
    simp only [SymLoanTarget.read?] at hread'; rw [h_symB] at hread'; cases hread'
  | @expandSymB σ' rs' ts' cs' trs' _ _ _ hread' _ _ _ _ _ _ _ halignA _ _ =>
    simp only [SymLoanTarget.read?] at hread'
    rw [h_symB] at hread'
    injection hread' with h1
    injection h1 with hσ_eq hty_eq
    injection hty_eq with _ hrs hts hcs htrs
    subst hσ_eq; subst hrs; subst hts; subst hcs; subst htrs
    intro σ₀ adtTy₀ hr₀
    simp only [SymLoanTarget.read?] at hr₀
    rw [h_symB] at hr₀
    injection hr₀ with h0
    injection h0 with hσ₀ hadt₀
    subst hσ₀; subst hadt₀
    exact ⟨fun A hA e he hs => ⟨(halignA A hA e he hs).2.1, (halignA A hA e he hs).2.2⟩, hsub⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem bsb_zip_fst_snd_eq :
    ∀ (ps : List (SymId × SymTy)), (ps.map Prod.fst).zip (ps.map Prod.snd) = ps
  | [] => rfl
  | (_, _) :: tl => congrArg (_ :: ·) (bsb_zip_fst_snd_eq tl)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem bsb_eqUpToErasedRegions_adt_right {t₁ : SymTy} {id : TypeDeclId}
    {rs₂ : List RegionVar} {ts₂ : List SymTy} {cs : List Int} {trs₂ : List SymTraitRef}
    (h : t₁.eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true) :
    ∃ rs₁ ts₁ trs₁, t₁ = .adt id rs₁ ts₁ cs trs₁ ∧
      (SymTy.adt id rs₁ ts₁ cs trs₁).eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true := by
  have heq := (eqUpToErasedRegions_iff t₁ (.adt id rs₂ ts₂ cs trs₂)).mp h
  cases t₁ with
  | adt id₁ rs₁ ts₁ cs₁ trs₁ =>
    simp only [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at heq
    injection heq with hid _ _ hcs _
    subst hid; subst hcs
    exact ⟨rs₁, ts₁, trs₁, rfl, h⟩
  | _ => simp [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at heq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_eqUpToErasedRegions_adt_inv {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
    {cs : List Int} {trs : List SymTraitRef} {τ₂ : SymTy}
    (h : (SymTy.adt id rs ts cs trs).eqUpToErasedRegions τ₂ = true) :
    ∃ rs₂ ts₂ trs₂, τ₂ = .adt id rs₂ ts₂ cs trs₂ ∧
      (SymTy.adt id rs ts cs trs).eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true := by
  have he := (eqUpToErasedRegions_iff (.adt id rs ts cs trs) τ₂).mp h
  cases τ₂ with
  | adt id₂ rs₂ ts₂ cs₂ trs₂ =>
    simp only [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at he
    injection he with hid _ _ hcs _
    subst hid; subst hcs
    exact ⟨rs₂, ts₂, trs₂, rfl, h⟩
  | _ => simp [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at he

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Under `halignA`, `expandEnumAbsEntries` agrees 1-for-1 with `expandSymStructInEntries`
    and with `flatMap (fun e => if pred e then rep e else [e])`. -/
theorem expandEnumAbsEntries_eq_expandSymStructInEntries
    {σ : SymId} {tyId : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
    {cs : List Int} {trs : List SymTraitRef}
    {fields : List (SymId × SymTy)} {σs : List SymId} {fieldTys : List SymTy}
    (hσs : σs = fields.map Prod.fst) (hflds : fields.map Prod.snd = fieldTys)
    {es : List AbsProjEntry}
    (halign_es : ∀ e ∈ es, e.symId? = some σ →
      e.kind = .projLoans ∧
      e.ty?.any (·.eqUpToErasedRegions (.adt tyId rs ts cs trs)) = true) :
    let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.adt _ _ _ _ _) _ => σ₀ == σ | _ => false
    let rep : AbsProjEntry → List AbsProjEntry := fun e =>
      (σs.zip fieldTys).filterMap fun (σᵢ, tᵢ) =>
        let Rᵢ := e.regions.filter (tᵢ.containsRegion ·)
        if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
    expandEnumAbsEntries σ (.adt tyId rs ts cs trs) fields es =
      expandSymStructInEntries σ σs fieldTys es ∧
    expandSymStructInEntries σ σs fieldTys es =
      es.flatMap (fun e => if pred e then rep e else [e]) := by
  intro pred rep
  have hzip : σs.zip fieldTys = fields := by rw [hσs, ← hflds]; exact bsb_zip_fst_snd_eq fields
  have h2 : ∀ xs : List AbsProjEntry,
      expandSymStructInEntries σ σs fieldTys xs =
        xs.flatMap (fun e => if pred e then rep e else [e]) := fun xs => by
    unfold expandSymStructInEntries; congr 1; funext e
    cases e with
    | projLoans σ₀ bt R =>
      cases bt <;> simp [pred, rep, AbsProjEntry.regions]
    | _ => rfl
  refine ⟨?_, h2 es⟩
  induction es with
  | nil => rfl
  | cons e tl ih =>
    have ihtl := ih fun x hx => halign_es x (.tail _ hx)
    have hhd := halign_es e (.head _)
    cases e with
    | projLoans σ' ty R =>
      by_cases hσ : σ' = σ
      · subst hσ
        obtain ⟨_, hty_eq⟩ := hhd rfl
        simp only [AbsProjEntry.ty?, Option.any_some] at hty_eq
        obtain ⟨rs', ts', trs', rfl, _⟩ := bsb_eqUpToErasedRegions_adt_right hty_eq
        simp [expandEnumAbsEntries, expandSymStructInEntries, hty_eq, hzip, ihtl]
      · cases ty <;> simp [expandEnumAbsEntries, expandSymStructInEntries, beq_false_of_ne hσ, hσ, ihtl]
    | projBorrows σ' ty R =>
      have hne : (σ' == σ) = false := by
        apply beq_false_of_ne; intro hσ; subst hσ
        have hk := (hhd rfl).1; simp [AbsProjEntry.kind] at hk
      simp [expandEnumAbsEntries, expandSymStructInEntries, hne, ihtl]
    | symProj σ' ty R isLoan =>
      have hne : (σ' == σ) = false := by
        apply beq_false_of_ne; intro hσ; subst hσ
        have hk := (hhd rfl).1; simp [AbsProjEntry.kind] at hk
      simp [expandEnumAbsEntries, expandSymStructInEntries, hne, ihtl]
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
      simp [expandEnumAbsEntries, expandSymStructInEntries, ihtl]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_foldl_if_preMapBack_env_eq {ctx : PolyTyCtx Eff krate fd}
    (stepA : RegionAbs → Option (SlotValMap ctx → SlotValMap ctx)) :
    ∀ (xs : List RegionAbs) (e₁ e₂ : SymExecEnv ctx),
      e₁.backs = e₂.backs → e₁.innerOrigin = e₂.innerOrigin → e₁.usedOrigins = e₂.usedOrigins →
      (xs.foldl (fun acc A => match stepA A with | none => acc | some f => acc.preMapBack A.id f) e₁).vals = e₁.vals ∧
      (xs.foldl (fun acc A => match stepA A with | none => acc | some f => acc.preMapBack A.id f) e₁) =
        { xs.foldl (fun acc A => match stepA A with | none => acc | some f => acc.preMapBack A.id f) e₂ with vals := e₁.vals } ∧
      (∀ aid, (∀ A ∈ xs, A.id ≠ aid) →
        (xs.foldl (fun acc A => match stepA A with | none => acc | some f => acc.preMapBack A.id f) e₁).backs aid = e₁.backs aid)
  | [], e₁, e₂, hb, hio, hu => ⟨rfl, by cases e₁; cases e₂; simp at hb hio hu; subst hb hio hu; rfl, fun _ _ => rfl⟩
  | A :: xs, e₁, e₂, hb, hio, hu => by
    have h1 : ∀ a : SymExecEnv ctx, (match stepA A with | none => a | some f => a.preMapBack A.id f).vals = a.vals ∧
        (match stepA A with | none => a | some f => a.preMapBack A.id f).innerOrigin = a.innerOrigin ∧
        (match stepA A with | none => a | some f => a.preMapBack A.id f).usedOrigins = a.usedOrigins := fun a => by
      cases stepA A <;> exact ⟨rfl, rfl, rfl⟩
    have hb1 : (match stepA A with | none => e₁ | some f => e₁.preMapBack A.id f).backs =
        (match stepA A with | none => e₂ | some f => e₂.preMapBack A.id f).backs := by
      cases stepA A <;> simp [SymExecEnv.preMapBack, SymExecEnv.insertBack, hb]
    have ih := bsb_foldl_if_preMapBack_env_eq stepA xs _ _ hb1 (by rw [(h1 e₁).2.1, (h1 e₂).2.1, hio]) (by rw [(h1 e₁).2.2, (h1 e₂).2.2, hu])
    refine ⟨ih.1.trans (h1 e₁).1, ?_, fun aid hnd => ?_⟩
    · simp only [List.foldl_cons, ih.2.1, (h1 e₁).1]
    · simp only [List.foldl_cons]; rw [ih.2.2 aid fun B hB => hnd B (.tail _ hB)]
      have hne_aid : aid ≠ A.id := Ne.symm (hnd A (.head _))
      cases stepA A <;> simp [SymExecEnv.preMapBack, SymExecEnv.insertBack, hne_aid]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- `prePackAdtBacks` preserves `.vals` and commutes with `.withVals (fun _ => Γ_br)`. -/
theorem prePackAdtBacks_vals_and_commute {ctx : PolyTyCtx Eff krate fd}
    (abs : List RegionAbs) (σ : SymId) (id : TypeDeclId) (rs : List RegionVar)
    (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) (vid? : Option VariantId)
    (fieldTys : List SymTy) (tup : rightProdType (fieldTys.map ctx.carrier))
    (fields : List (SymId × SymTy)) (env₁ : SymExecEnv ctx) (Γ_br : SymValEnv ctx) :
    (prePackAdtBacks ctx abs σ id rs ts cs trs vid? fieldTys tup fields env₁).vals = env₁.vals ∧
    (prePackAdtBacks ctx abs σ id rs ts cs trs vid? fieldTys tup fields env₁).withVals (fun _ => Γ_br) =
      prePackAdtBacks ctx abs σ id rs ts cs trs vid? fieldTys tup fields (env₁.withVals (fun _ => Γ_br)) ∧
    ((∀ aid, (∀ A ∈ abs, A.id ≠ aid) → env₁.backs aid = fun _ => pure (SlotValMap.empty ctx)) →
      ∀ (aid : AbsId),
      (∀ A ∈ abs, A.id ≠ aid) →
      (prePackAdtBacks ctx abs σ id rs ts cs trs vid? fieldTys tup fields (env₁.withVals (fun _ => Γ_br))).backs aid =
        fun _ => pure (SlotValMap.empty ctx)) := by
  let origVals := unpackRightProd ctx fieldTys tup
  let adtTy : SymTy := .adt id rs ts cs trs
  let adtFn : RegionAbs → Option (SlotValMap ctx → SlotValMap ctx) := fun A =>
    let regs := A.entries.flatMap fun | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions adtTy then R else [] | _ => []
    if regs.isEmpty then none else some fun m => regs.foldl (fun acc r =>
      match adtTy.giveBackSlotTy? [r] with
      | none => acc
      | some slotAdtTy => match collectAdtUpdFields? ctx r acc (fields.zip origVals) with
        | none => acc
        | some updVals => match rightProdOfTypedList? ctx fieldTys updVals with
          | none => acc
          | some tup' =>
            match (match vid? with | none => ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup' | some vid => ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup') with
            | some a_new => if he : adtTy.eraseSlotTy = slotAdtTy.eraseSlotTy then acc.insert (.proj σ r) slotAdtTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_new) else acc
            | none => acc) m
  have hfold : ∀ xs e₀, prePackAdtBacks ctx xs σ id rs ts cs trs vid? fieldTys tup fields e₀ =
      xs.foldl (fun acc A => match adtFn A with | none => acc | some f => acc.preMapBack A.id f) e₀ := fun xs e₀ => by
    unfold prePackAdtBacks
    induction xs generalizing e₀ with
    | nil => rfl
    | cons A xs ih =>
      simp only [List.foldl_cons]
      change List.foldl _
        (if (A.entries.flatMap fun | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions adtTy then R else [] | _ => []).isEmpty
         then e₀ else e₀.preMapBack A.id _) xs =
        List.foldl _ (match adtFn A with | none => e₀ | some f => e₀.preMapBack A.id f) xs
      rw [ih]
      dsimp only [adtFn]
      cases (A.entries.flatMap fun | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions adtTy then R else [] | _ => []).isEmpty <;> rfl
  have hf1 := bsb_foldl_if_preMapBack_env_eq adtFn abs env₁ env₁ rfl rfl rfl
  have hf2 := bsb_foldl_if_preMapBack_env_eq adtFn abs (env₁.withVals (fun _ => Γ_br)) env₁ rfl rfl rfl
  refine ⟨by rw [hfold]; exact hf1.1, ?_, fun hfr aid hne => ?_⟩
  · rw [hfold, hfold, hf2.2.1]; rfl
  · rw [hfold, hf2.2.2 aid hne]; exact hfr aid hne

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- $N$-variant `EvalSymVal` inversion on `.variant id vid disc fs` using `enumAdtVariantFields?`
    and `unpackVariant?` directly (zero `structAdtFields?`!). -/
theorem evalSymVal_variant_symB_inv {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals : SymValEnv ctx}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {vid : VariantId} {disc : Int} {vd : VariantDecl} {fieldTys : List SymTy} {fs : List SymVal}
    {a_enum : ctx.carrier (.adt id rs ts cs trs)}
    {tup : rightProdType (fieldTys.map ctx.carrier)}
    (hen : enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) ctx.aliasFuel = some (vd, fieldTys))
    (hunp : ctx.adtCodec.unpackVariant? id rs ts cs trs a_enum = some (vid, disc, ⟨fieldTys, tup⟩))
    (hev : EvalSymVal krate opaqueAdts ctx sglobSig Ω vals (.variant id vid disc fs) (.adt id rs ts cs trs) a_enum) :
    EvalSymValTuple krate opaqueAdts ctx sglobSig Ω vals fs fieldTys tup := by
  cases hev with
  | enumAdt h1 ht hpk =>
    rw [hen] at h1
    injection h1 with h1'
    injection h1' with _ hf_eq
    subst hf_eq
    obtain ⟨disc', hunp'⟩ := ctx.adtCodec.variant_roundtrip id rs ts cs trs vid fieldTys _ a_enum hpk
    rw [hunp] at hunp'
    injection hunp' with h2
    injection h2 with _ h3
    injection h3 with _ hsig
    cases hsig
    exact ht

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_heq_prod_mk {α₁ α₂ β₁ β₂ : Type} {x₁ : α₁} {x₂ : α₂} {y₁ : β₁} {y₂ : β₂}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (hx : HEq x₂ x₁) (hy : HEq y₂ y₁) :
    HEq (x₂, y₂) (x₁, y₁) := by
  subst hα hβ; cases hx; cases hy; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_map_carrier_eq_of_pointwise {ctx : PolyTyCtx Eff krate fd} :
    ∀ {τs₁ τs₂ : List SymTy}, τs₁.length = τs₂.length →
      (∀ i (h1 : i < τs₁.length) (h2 : i < τs₂.length), ctx.carrier τs₁[i] = ctx.carrier τs₂[i]) →
      τs₁.map ctx.carrier = τs₂.map ctx.carrier
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, hlen, hpt => by
    simp only [List.map_cons]
    exact congr (congrArg List.cons (hpt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)))
      (bsb_map_carrier_eq_of_pointwise (Nat.succ.inj hlen) fun i h1 h2 => hpt (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by cases h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_evalSymValTuple_heq_erased {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals : SymValEnv ctx} :
    ∀ {σs : List SymId} {τs₁ τs₂ : List SymTy} {tup₁ : rightProdType (τs₁.map ctx.carrier)},
      σs.length = τs₁.length → τs₁.length = τs₂.length →
      EnvBindsRightProd vals σs τs₁ tup₁ →
      (∀ i (h1 : i < τs₁.length) (h2 : i < τs₂.length),
        τs₁[i].eqUpToErasedRegions τs₂[i] = true ∧ ctx.carrier τs₁[i] = ctx.carrier τs₂[i]) →
      ∃ tup₂ : rightProdType (τs₂.map ctx.carrier),
        HEq tup₂ tup₁ ∧
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω vals
          ((σs.zip τs₁).map fun (σ', ty) => SymVal.mkSym σ' ty) τs₂ tup₂ := by
  intro σs τs₁
  induction τs₁ generalizing σs with
  | nil =>
    intro τs₂ _ hlen1 hlen2 _ _
    cases σs <;> cases τs₂ <;> simp at hlen1 hlen2
    exact ⟨(), HEq.rfl, .nil⟩
  | cons ty₁ rest₁ ih =>
    cases rest₁ with
    | nil =>
      intro τs₂ a₁ hlen1 hlen2 hbind hpt
      cases σs with
      | nil => simp at hlen1
      | cons σ ss =>
        cases ss with
        | cons _ _ => simp at hlen1
        | nil =>
          cases τs₂ with
          | nil => simp at hlen2
          | cons ty₂ ts₂ =>
            cases ts₂ with
            | cons _ _ => simp at hlen2
            | nil =>
              obtain ⟨heqTy, hcar⟩ := hpt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
              have hget : vals σ ty₁ = some a₁ := hbind
              refine ⟨cast hcar a₁, cast_heq hcar a₁, ?_⟩
              simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
              cases hb : ty₁.hasBorrows with
              | false => simp only [SymVal.mkSym, hb, Bool.false_eq_true, ↓reduceIte]; exact .single (.sym hget heqTy hcar)
              | true => simp only [SymVal.mkSym, hb, ↓reduceIte]; exact .single (.symB hget heqTy hcar)
    | cons ty₁' τs₁ =>
      intro τs₂ tup₁ hlen1 hlen2 hbind hpt
      rcases tup₁ with ⟨a₁, tl₁⟩
      cases σs with
      | nil => simp at hlen1
      | cons σ₁ ss =>
        cases ss with
        | nil => simp at hlen1
        | cons σ₂ σs =>
          cases τs₂ with
          | nil => simp at hlen2
          | cons ty₂ ts₂ =>
            cases ts₂ with
            | nil => simp at hlen2
            | cons ty₂' τs₂ =>
              obtain ⟨heqTy₁, hcar₁⟩ := hpt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
              have hget₁ : vals σ₁ ty₁ = some a₁ := hbind.1
              obtain ⟨tl₂, hheq_tl, htl_ev⟩ := ih (σs := σ₂ :: σs) (τs₂ := ty₂' :: τs₂) (tup₁ := tl₁)
                (Nat.succ.inj hlen1) (Nat.succ.inj hlen2) hbind.2 fun i h1 h2 =>
                  hpt (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
              have hmap_tl : (ty₁' :: τs₁).map ctx.carrier = (ty₂' :: τs₂).map ctx.carrier :=
                bsb_map_carrier_eq_of_pointwise (Nat.succ.inj hlen2) fun i h1 h2 =>
                  (hpt (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)).2
              refine ⟨(cast hcar₁ a₁, tl₂),
                bsb_heq_prod_mk hcar₁ (congrArg rightProdType hmap_tl) (cast_heq hcar₁ a₁) hheq_tl, ?_⟩
              simp only [List.zip_cons_cons, List.map_cons]
              cases hb : ty₁.hasBorrows with
              | false => simp only [SymVal.mkSym, hb, Bool.false_eq_true, ↓reduceIte]; exact .cons (.sym hget₁ heqTy₁ hcar₁) htl_ev
              | true => simp only [SymVal.mkSym, hb, ↓reduceIte]; exact .cons (.symB hget₁ heqTy₁ hcar₁) htl_ev

/-- $N$-variant hole-level `EvalSymVal` transport for `.symB σ (.adt id rs ts cs trs)`
    into `.variant id vid disc ((σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty)`. -/
theorem evalSymVal_symB_enum_hole
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (up : UpstreamExpandAdtSymBTheorems sc)
    (hadt_erase : AdtCodecEraseCoh krate sc.opaqueAdts sc.ctx)
    {Ω Ω' : SymState} {vals₁ vals₂ : SymValEnv sc.ctx}
    {σ : SymId} {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {vid : VariantId} {disc : Int} {vd : VariantDecl} {fieldTys : List SymTy} {σs : List SymId}
    (hvd : enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid (some disc) sc.ctx.aliasFuel = some (vd, fieldTys))
    (hlen : σs.length = fieldTys.length)
    {a_adt : sc.ctx.carrier (.adt id rs ts cs trs)}
    (hget_old : vals₁ σ (.adt id rs ts cs trs) = some a_adt)
    {tup : rightProdType (fieldTys.map sc.ctx.carrier)}
    (hunp : sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt = some (vid, disc, ⟨fieldTys, tup⟩))
    (hbind : EnvBindsRightProd vals₂ σs fieldTys tup) :
    let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty
    ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₁ (.symB σ (.adt id rs ts cs trs)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' vals₂ (.variant id vid disc fs) τ_sub a_sub := by
  intro fs
  have hnonpat : ∀ {τ_s : SymTy} (_hnp : ∀ b p, τ_s ≠ .pattern b p) (a_sub : sc.ctx.carrier τ_s),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₁ (.symB σ (.adt id rs ts cs trs)) τ_s a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' vals₂ (.variant id vid disc fs) τ_s a_sub := by
    intro τ_s hnp a_sub hev
    have hcases : ∃ (heqTy : (SymTy.adt id rs ts cs trs).eqUpToErasedRegions τ_s = true)
        (heq : sc.ctx.carrier (.adt id rs ts cs trs) = sc.ctx.carrier τ_s), a_sub = cast heq a_adt := by
      cases hev with
      | pattern _ _ => exact absurd rfl (hnp _ _)
      | symB h1 h2 h3 => rw [hget_old] at h1; injection h1 with h_a; exact ⟨h2, h3, congrArg (cast h3) h_a.symm⟩
    obtain ⟨heqTy, heq, rfl⟩ := hcases
    obtain ⟨rs₂, ts₂, trs₂, rfl, heq_adt⟩ := bsb_eqUpToErasedRegions_adt_inv heqTy
    obtain ⟨fieldTys₂, hvd₂, hlen2, hpt⟩ := up.expandAdt_enum_fields_erase id rs ts cs trs rs₂ ts₂ trs₂ vid disc vd fieldTys heq_adt hvd
    obtain ⟨tup₂, hheq_tup, hev_tup⟩ := bsb_evalSymValTuple_heq_erased hlen hlen2 hbind hpt
    have hpack := hadt_erase.packVariant_erase id rs ts cs trs rs₂ ts₂ trs₂ vid disc disc vd vd fieldTys fieldTys₂ tup a_adt heq_adt hvd hvd₂ hunp heq tup₂ hheq_tup
    exact EvalSymVal.enumAdt hvd₂ hev_tup hpack
  intro τ_sub; induction τ_sub with
  | pattern base pat ih =>
    intro a_sub hev; cases hev with
    | symB _ h2 _ =>
      have := (eqUpToErasedRegions_iff (.adt id rs ts cs trs) (.pattern base pat)).mp h2
      simp [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at this
    | pattern hb he => exact .pattern (ih _ hb) he
  | _ => exact hnonpat (fun _ _ h => by cases h)

end PureEnumSymBHelpers

/-! ## Section 2: $N$-Variant `anonBranch3_wand_replace_of_symB_enum` & `CharonStateInterp_expandSymEnum_step_symB` -/

section ConcreteEnumSwitchStepSymB

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem bsb_symValContainsSymTy_to_upper {σ : SymId} {τ₀ : SymTy} {v : SymVal}
    (h : symValContainsSymTy σ τ₀ v) : SymValContainsSymTy σ τ₀ v := by
  induction h with
  | sym => exact .sym | box _ ih => exact .box ih | borrowMut _ ih => exact .borrowMut ih | loanShr _ ih => exact .loanShr ih
  | tuple hf _ ih => exact .tuple hf ih | variant hf _ ih => exact .variant hf ih | array hf _ ih => exact .array hf ih | slice hf _ ih => exact .slice hf ih

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_symValContainsSymTy_plug_of_hole {s₀ : SymId} {τ₀ : SymTy} {v : SymVal} :
    ∀ C : SymValCtx, symValContainsSymTy s₀ τ₀ v → symValContainsSymTy s₀ τ₀ (C.plug v)
  | .hole, h => h
  | .box C, h => .box (bsb_symValContainsSymTy_plug_of_hole C h)
  | .borrowMut _ C, h => .borrowMut (bsb_symValContainsSymTy_plug_of_hole C h)
  | .loanShr _ C, h => .loanShr (bsb_symValContainsSymTy_plug_of_hole C h)
  | .tuple _ C _, h => .tuple (by simp) (bsb_symValContainsSymTy_plug_of_hole C h)
  | .variant _ _ _ _ C _, h => .variant (by simp) (bsb_symValContainsSymTy_plug_of_hole C h)
  | .array _ _ C _, h => .array (by simp) (bsb_symValContainsSymTy_plug_of_hole C h)
  | .slice _ _ C _, h => .slice (by simp) (bsb_symValContainsSymTy_plug_of_hole C h)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem bsb_containsSymB_of_symValContains {s₀ : SymId} {τ₀ : SymTy} {u : SymVal}
    (h : symValContainsSymBTy s₀ τ₀ u) : u.containsSymB s₀ = true := by
  induction h with
  | symB => simp [SymVal.containsSymB]
  | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSymB] using ih
  | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
    simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hf, ih⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem bsb_val_containsSym_of_containsSymB (v : SymVal) {s : SymId}
    (h : v.containsSymB s = true) : v.containsSym s = true := by
  induction v using SymVal.ind with
  | symB _ _ =>
    rw [SymVal.containsSymB.eq_def] at h; rw [SymVal.containsSym.eq_def]; exact h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rw [SymVal.containsSymB.eq_def] at h; rw [SymVal.containsSym.eq_def]; exact ih h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.containsSymB.eq_def] at h
    rw [SymVal.containsSym.eq_def]
    simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h ⊢
    obtain ⟨f, hf, hfb⟩ := h
    exact ⟨f, hf, ih f hf hfb⟩
  | _ => rw [SymVal.containsSymB.eq_def] at h; cases h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem bsb_hasNoLoansOrBorrows_of_isPlain :
    ∀ {v : SymVal}, v.isPlain = true → v.hasNoLoansOrBorrows = true := by
  intro v hv
  have hpair : v.hasLoans = false ∧ v.hasBorrows = false := by
    induction v using SymVal.ind with
    | borrowMut _ _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | loanMut _ _ | loanShr _ _ _ | symB _ _ =>
      rw [SymVal.isPlain.eq_def] at hv; cases hv
    | box inner ih =>
      rw [SymVal.isPlain.eq_def] at hv
      obtain ⟨hl, hb⟩ := ih hv
      exact ⟨by rw [SymVal.hasLoans.eq_def]; exact hl, by rw [SymVal.hasBorrows.eq_def]; exact hb⟩
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      rw [SymVal.isPlain.eq_def] at hv
      simp only [List.all_eq_true, List.mem_attach, _root_.true_implies] at hv
      refine ⟨?_, ?_⟩
      · rw [SymVal.hasLoans.eq_def]; simp only [List.any_eq_false, List.mem_attach, _root_.true_implies]
        intro ⟨f, hf⟩; simp [(ih f hf (hv ⟨f, hf⟩)).1]
      · rw [SymVal.hasBorrows.eq_def]; simp only [List.any_eq_false, List.mem_attach, _root_.true_implies]
        intro ⟨f, hf⟩; simp [(ih f hf (hv ⟨f, hf⟩)).2]
    | _ => exact ⟨by rw [SymVal.hasLoans.eq_def], by rw [SymVal.hasBorrows.eq_def]⟩
  simp [SymVal.hasNoLoansOrBorrows, hpair.1, hpair.2]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem bsb_of_mem_zip {α β : Type} {a : α} {b : β} :
    ∀ {xs : List α} {ys : List β}, (a, b) ∈ xs.zip ys → a ∈ xs ∧ b ∈ ys
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    rcases List.mem_cons.mp h with heq | htl
    · injection heq with h1 h2; subst h1; subst h2; exact ⟨.head _, .head _⟩
    · obtain ⟨h1, h2⟩ := bsb_of_mem_zip htl; exact ⟨.tail _ h1, .tail _ h2⟩

private theorem bsb_symValContainsSymTy_plug_cases
    {sc : CharonStateCtx T GF Eff pc krate fd} (up : UpstreamExpandAdtSymBTheorems sc)
    {s₀ : SymId} {τ₀ : SymTy} {v : SymVal} :
    ∀ C : SymValCtx, symValContainsSymTy s₀ τ₀ (C.plug v) →
      symValContainsSymTy s₀ τ₀ v ∨ (s₀ ∈ symsInCtx C ∧ ∀ v', symValContainsSymTy s₀ τ₀ (C.plug v'))
  | .hole, h => Or.inl h
  | .box C, h => by
    cases h with | box h' =>
      exact (bsb_symValContainsSymTy_plug_cases up C h').imp id fun ⟨hm, hf⟩ =>
        ⟨by simpa [symsInCtx, collectInCtx] using hm, fun v' => .box (hf v')⟩
  | .borrowMut _ C, h => by
    cases h with | borrowMut h' =>
      exact (bsb_symValContainsSymTy_plug_cases up C h').imp id fun ⟨hm, hf⟩ =>
        ⟨by simpa [symsInCtx, collectInCtx] using hm, fun v' => .borrowMut (hf v')⟩
  | .loanShr _ C, h => by
    cases h with | loanShr h' =>
      exact (bsb_symValContainsSymTy_plug_cases up C h').imp id fun ⟨hm, hf⟩ =>
        ⟨by simpa [symsInCtx, collectInCtx] using hm, fun v' => .loanShr (hf v')⟩
  | .tuple pre C post, h => by
    cases h with | tuple hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symsInVal_iff s₀ _).mpr (up.sb_containsSymTy_containsSym hcf)⟩, fun _ => .tuple (by simp [h1]) hcf⟩
      · exact (bsb_symValContainsSymTy_plug_cases up C hcf).imp id fun ⟨hm, hall⟩ =>
          ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun v' => .tuple (by simp) (hall v')⟩
      · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symsInVal_iff s₀ _).mpr (up.sb_containsSymTy_containsSym hcf)⟩), fun _ => .tuple (by simp [h2]) hcf⟩
  | .variant _ _ _ pre C post, h => by
    cases h with | variant hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symsInVal_iff s₀ _).mpr (up.sb_containsSymTy_containsSym hcf)⟩, fun _ => .variant (by simp [h1]) hcf⟩
      · exact (bsb_symValContainsSymTy_plug_cases up C hcf).imp id fun ⟨hm, hall⟩ =>
          ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun v' => .variant (by simp) (hall v')⟩
      · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symsInVal_iff s₀ _).mpr (up.sb_containsSymTy_containsSym hcf)⟩), fun _ => .variant (by simp [h2]) hcf⟩
  | .array _ pre C post, h => by
    cases h with | array hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symsInVal_iff s₀ _).mpr (up.sb_containsSymTy_containsSym hcf)⟩, fun _ => .array (by simp [h1]) hcf⟩
      · exact (bsb_symValContainsSymTy_plug_cases up C hcf).imp id fun ⟨hm, hall⟩ =>
          ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun v' => .array (by simp) (hall v')⟩
      · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symsInVal_iff s₀ _).mpr (up.sb_containsSymTy_containsSym hcf)⟩), fun _ => .array (by simp [h2]) hcf⟩
  | .slice _ pre C post, h => by
    cases h with | slice hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symsInVal_iff s₀ _).mpr (up.sb_containsSymTy_containsSym hcf)⟩, fun _ => .slice (by simp [h1]) hcf⟩
      · exact (bsb_symValContainsSymTy_plug_cases up C hcf).imp id fun ⟨hm, hall⟩ =>
          ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun v' => .slice (by simp) (hall v')⟩
      · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symsInVal_iff s₀ _).mpr (up.sb_containsSymTy_containsSym hcf)⟩), fun _ => .slice (by simp [h2]) hcf⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_symValContainsSymBTy_plug_cases {s₀ : SymId} {τ₀ : SymTy} {v : SymVal} :
    ∀ C : SymValCtx, symValContainsSymBTy s₀ τ₀ (C.plug v) →
      symValContainsSymBTy s₀ τ₀ v ∨ (s₀ ∈ symBsInCtx C ∧ ∀ v', symValContainsSymBTy s₀ τ₀ (C.plug v'))
  | .hole, h => Or.inl h
  | .box C, h => by
    cases h with | box h' =>
      exact (bsb_symValContainsSymBTy_plug_cases C h').imp id fun ⟨hm, hf⟩ =>
        ⟨by simpa [symBsInCtx, collectInCtx] using hm, fun v' => .box (hf v')⟩
  | .borrowMut _ C, h => by
    cases h with | borrowMut h' =>
      exact (bsb_symValContainsSymBTy_plug_cases C h').imp id fun ⟨hm, hf⟩ =>
        ⟨by simpa [symBsInCtx, collectInCtx] using hm, fun v' => .borrowMut (hf v')⟩
  | .loanShr _ C, h => by
    cases h with | loanShr h' =>
      exact (bsb_symValContainsSymBTy_plug_cases C h').imp id fun ⟨hm, hf⟩ =>
        ⟨by simpa [symBsInCtx, collectInCtx] using hm, fun v' => .loanShr (hf v')⟩
  | .tuple pre C post, h => by
    cases h with | tuple hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symBsInVal_iff s₀ _).mpr (bsb_containsSymB_of_symValContains hcf)⟩, fun _ => .tuple (by simp [h1]) hcf⟩
      · exact (bsb_symValContainsSymBTy_plug_cases C hcf).imp id fun ⟨hm, hall⟩ =>
          ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun v' => .tuple (by simp) (hall v')⟩
      · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symBsInVal_iff s₀ _).mpr (bsb_containsSymB_of_symValContains hcf)⟩), fun _ => .tuple (by simp [h2]) hcf⟩
  | .variant _ _ _ pre C post, h => by
    cases h with | variant hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symBsInVal_iff s₀ _).mpr (bsb_containsSymB_of_symValContains hcf)⟩, fun _ => .variant (by simp [h1]) hcf⟩
      · exact (bsb_symValContainsSymBTy_plug_cases C hcf).imp id fun ⟨hm, hall⟩ =>
          ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun v' => .variant (by simp) (hall v')⟩
      · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symBsInVal_iff s₀ _).mpr (bsb_containsSymB_of_symValContains hcf)⟩), fun _ => .variant (by simp [h2]) hcf⟩
  | .array _ pre C post, h => by
    cases h with | array hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symBsInVal_iff s₀ _).mpr (bsb_containsSymB_of_symValContains hcf)⟩, fun _ => .array (by simp [h1]) hcf⟩
      · exact (bsb_symValContainsSymBTy_plug_cases C hcf).imp id fun ⟨hm, hall⟩ =>
          ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun v' => .array (by simp) (hall v')⟩
      · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symBsInVal_iff s₀ _).mpr (bsb_containsSymB_of_symValContains hcf)⟩), fun _ => .array (by simp [h2]) hcf⟩
  | .slice _ pre C post, h => by
    cases h with | slice hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symBsInVal_iff s₀ _).mpr (bsb_containsSymB_of_symValContains hcf)⟩, fun _ => .slice (by simp [h1]) hcf⟩
      · exact (bsb_symValContainsSymBTy_plug_cases C hcf).imp id fun ⟨hm, hall⟩ =>
          ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun v' => .slice (by simp) (hall v')⟩
      · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symBsInVal_iff s₀ _).mpr (bsb_containsSymB_of_symValContains hcf)⟩), fun _ => .slice (by simp [h2]) hcf⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_mem_symBsInCtx_implies_symsInCtx {s : SymId} :
    ∀ C : SymValCtx, s ∈ symBsInCtx C → s ∈ symsInCtx C := by
  intro C; induction C with
  | hole => intro h; simp [symBsInCtx, collectInCtx] at h
  | box C ih | borrowMut _ C ih | loanShr _ C ih =>
    intro h; simpa [symsInCtx, symBsInCtx, collectInCtx] using ih (by simpa [symBsInCtx, collectInCtx] using h)
  | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
    intro h; simp only [symBsInCtx, symsInCtx, collectInCtx, List.mem_append, List.mem_flatMap] at h ⊢
    rcases h with (⟨v, hv, hm⟩ | hm) | ⟨v, hv, hm⟩
    · exact Or.inl (Or.inl ⟨v, hv, (mem_symsInVal_iff s v).mpr (bsb_val_containsSym_of_containsSymB v ((mem_symBsInVal_iff s v).mp hm))⟩)
    · exact Or.inl (Or.inr (ih hm))
    · exact Or.inr ⟨v, hv, (mem_symsInVal_iff s v).mpr (bsb_val_containsSym_of_containsSymB v ((mem_symBsInVal_iff s v).mp hm))⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_mem_symBsInCtx_comp_left {s : SymId} :
    ∀ (C₁ C₂ : SymValCtx), s ∈ symBsInCtx C₁ → s ∈ symBsInCtx (C₁.comp C₂) := by
  intro C₁ C₂; induction C₁ with
  | hole => intro h; simp [symBsInCtx, collectInCtx] at h
  | box C₁ ih | borrowMut _ C₁ ih | loanShr _ C₁ ih =>
    intro h; simpa [SymValCtx.comp, symBsInCtx, collectInCtx] using ih (by simpa [symBsInCtx, collectInCtx] using h)
  | tuple pre C₁ post ih | variant _ _ _ pre C₁ post ih | array _ pre C₁ post ih | slice _ pre C₁ post ih =>
    intro h; simp only [SymValCtx.comp, symBsInCtx, collectInCtx, List.mem_append] at h ⊢
    rcases h with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (ih h2))
    · exact Or.inr h3

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_symBValEnv_get?_erase_ne (ΓB : SymBValEnv) {s σ : SymId} (hne : s ≠ σ) :
    (ΓB.erase σ).get? s = ΓB.get? s := by
  simp [SymBValEnv.get?, SymBValEnv.erase, Std.ExtTreeMap.getElem?_erase, Ne.symm hne]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_ovsStripPatternsCore_not_pattern :
    ∀ (τ base : SymTy) (pat : TcbTypePattern), ovsStripPatternsCore τ ≠ .pattern base pat
  | .pattern b _, base, pat => bsb_ovsStripPatternsCore_not_pattern b base pat
  | .scalar _, _, _ | .array _ _, _, _ | .slice _, _, _ | .tuple _, _, _
  | .adt _ _ _ _ _, _, _ | .box _, _, _ | .ref _ _ _, _, _ | .rawPtr _ _, _, _
  | .fnDef _ _, _, _ | .fnPtr _ _, _, _ | .typeVar _, _, _ | .traitType _ _, _, _
  | .never, _, _ => fun h => SymTy.noConfusion h

theorem bsb_ownValLoanFracCore_false_stripPatterns
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (tyId : TypeDeclId) (vid : VariantId) (disc : Int) (fs : List SymVal) :
    ∀ (τ : SymTy) (v_llbc : LLBCVal),
      ownValLoanFracCore env L Γ Γ_symB S γt false F (.variant tyId vid disc fs) τ v_llbc =
        ownValLoanFracCore env L Γ Γ_symB S γt false F (.variant tyId vid disc fs) (ovsStripPatternsCore τ) v_llbc
  | .pattern base _, v_llbc => by
    dsimp only [ovsStripPatternsCore]
    conv => lhs; rw [ownValLoanFracCore.eq_def]
    exact bsb_ownValLoanFracCore_false_stripPatterns env L Γ Γ_symB S γt F tyId vid disc fs base v_llbc
  | .scalar _, _ | .array _ _, _ | .slice _, _ | .tuple _, _
  | .adt _ _ _ _ _, _ | .box _, _ | .ref _ _ _, _ | .rawPtr _ _, _
  | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .traitType _ _, _
  | .never, _ => rfl

private theorem bsb_ossBindCongr_key
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc} {vals₁ vals₂ : SymValEnv ctx} {s₁ s₂ : SymId} {τ₀ : SymTy}
    (hΓ : Γ₂.get? s₂ = Γ₁.get? s₁) (hv : ∀ τ, vals₂ s₂ τ = vals₁ s₁ τ)
    (h : OssSymBindingCoherent env ctx bridge Γ₁ vals₁ s₁ τ₀) :
    OssSymBindingCoherent env ctx bridge Γ₂ vals₂ s₂ τ₀ := by
  have hbg : ∀ {H : HiTyRel T GF Eff pc} {a : H.HiTy}, Γ₁.Binds s₁ H a → Γ₂.Binds s₂ H a :=
    fun ⟨b, hg, hH, hv_b⟩ => ⟨b, hΓ.trans hg, hH, hv_b⟩
  rcases h with ⟨H, hr, ah, al, hb, h1, hrel⟩ | ⟨el, len, H, hr, ah, asl, aar, rfl, hb, hsl, harr, hl, hc, hrel⟩
  · exact Or.inl ⟨H, hr, ah, al, hbg hb, (hv τ₀).trans h1, hrel⟩
  · exact Or.inr ⟨el, len, H, hr, ah, asl, aar, rfl, hbg hb, (hv (.slice el)).trans hsl, (hv (.array el len)).trans harr, hl, hc, hrel⟩

private theorem bsb_sbExtractOne
    {sc : CharonStateCtx T GF Eff pc krate fd} (up : UpstreamExpandAdtSymBTheorems sc)
    (L'' : LLBC.Loan → LLBC.Loan) (Γ'' : SymValTypedEnv T GF Eff pc) (ΓB'' : SymBValEnv)
    (S'' : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (valsB'' : SymValEnv sc.ctx)
    (env' : SymExecEnv sc.ctx) (base : SymId)
    (hsp_ΓB : ∀ s₀ e₀, ΓB''.get? s₀ = some e₀ →
      (∀ x, e₀.valSym.containsSym x = true → x < base) ∧
      (∀ x, e₀.inner.containsPlainSym x = true → x < base))
    (k : Nat) (σ₁ : SymId) (ty₁ ty₂ : SymTy) (v₁ : LLBCVal) (a₁ : sc.ctx.carrier ty₁)
    (Γ_ev : SymValTypedEnv T GF Eff pc) (valsB_ev : SymValEnv sc.ctx)
    (h_lt : ∀ s < base, Γ_ev.get? s = Γ''.get? s ∧ ∀ τ, valsB_ev s τ = valsB'' s τ)
    (hstat_ev : ∀ ℓ τ, valsB_ev.stat ℓ τ = valsB''.stat ℓ τ)
    (hat0 : ty₁.hasBorrows = false → Γ_ev.get? (base + (k + 0)) = Γ''.get? σ₁ ∧ ∀ τ, valsB_ev (base + (k + 0)) τ = env'.vals σ₁ τ)
    (hbind1 : env'.vals σ₁ ty₁ = some a₁)
    (hsym1 : ty₁.hasBorrows = false → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' env'.vals σ₁ ty₁)
    (hsymB1 : ∀ e₁, ty₁.hasBorrows = true → ΓB''.get? σ₁ = some e₁ →
      e₁.origTy = ty₁ ∧
      (∀ s τ₀, symValContainsSymTy s τ₀ e₁.valSym → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' valsB'' s τ₀) ∧
      ∃ (a_b : sc.ctx.carrier ty₁) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
        env'.vals σ₁ ty₁ = some a_b ∧
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB'' e₁.valSym ty₁ a_b)
    (F_w : BorShrFracMap) :
    OwnValLoanFrac sc.env L'' Γ'' ΓB'' S'' γt (F_w.atIdx k) (SymVal.mkSym σ₁ ty₁) ty₂ v₁ ⊢@{IProp GF}
      ∃ (f₁ : SymVal) (s₁ : SymBInnerSnap) (F₁ : BorShrFracMap),
        ⌜f₁.hasNoSymB = true ∧ f₁.hasLoans = false ∧ f₁.canMove = true ∧
         (ty₁.hasBorrows = false → f₁.isPlain = true) ∧
         (∀ s τ₀, symValContainsSymTy s τ₀ f₁ → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ_ev valsB_ev s τ₀) ∧
         (∃ extShr, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB_ev f₁ ty₁ a₁) ∧
         ((ty₁.hasBorrows = false → f₁ = .sym (base + (k + 0)) ty₁ ∧ s₁ = .none ∧ F₁ = BorShrFracMap.empty) ∧
          (ty₁.hasBorrows = true → ∃ e₁, ΓB''.get? σ₁ = some e₁ ∧ f₁ = e₁.valSym ∧ s₁ = e₁.inner ∧ F₁ = e₁.fracMap ∧ e₁.origTy = ty₁))⌝ ∗
        (∀ (F_h : BorShrFracMap), ⌜F_h = F₁⌝ -∗
          ownValLoanFracCore sc.env L'' Γ_ev ΓB'' S'' γt false F_h f₁ ty₂ v₁ ∗
          OwnSymBInner sc.env L'' Γ_ev ΓB'' S'' γt s₁ f₁ ty₁) := by
  cases hb : ty₁.hasBorrows with
  | false =>
    simp only [SymVal.mkSym, hb, Bool.false_eq_true, ↓reduceIte]
    have hat := hat0 hb
    have hco := bsb_ossBindCongr_key hat.1 hat.2 (hsym1 hb)
    have hev_a : valsB_ev (base + (k + 0)) ty₁ = some a₁ := (hat.2 ty₁).trans hbind1
    iintro H0; iexists (.sym (base + (k + 0)) ty₁), .none, BorShrFracMap.empty
    isplitr
    · ipureintro; refine ⟨by rw [SymVal.hasNoSymB.eq_def], by rw [SymVal.hasLoans.eq_def],
        by rw [SymVal.canMove.eq_def], (fun _ => by rw [SymVal.isPlain.eq_def]),
        (fun s τ₀ hs => by cases hs; exact hco),
        ⟨∅, .sym hev_a ((eqUpToErasedRegions_iff ty₁ ty₁).mpr rfl) rfl⟩,
        ⟨fun _ => ⟨rfl, rfl, rfl⟩, False.elim⟩⟩
    · iintro %F_h _; isplitl [H0]
      · iapply (OwnValLoanFrac_to_core_false sc.env L'' Γ_ev ΓB'' S'' γt F_h (.sym (base + (k + 0)) ty₁) ty₂ v₁ (by rw [SymVal.hasNoSymB.eq_def]))
        unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
        cases sc.env.resolve? ty₂ with
        | none => iexact H0
        | some H₂ =>
          icases H0 with ⟨%a_hi, %⟨b, hg, hH, hv_b⟩, Hown⟩
          iexists a_hi; isplitr; · { ipureintro; exact ⟨b, hat.1.trans hg, hH, hv_b⟩ }; iexact Hown
      · iapply (OwnSymBInner_none_iff sc.env L'' Γ_ev ΓB'' S'' γt (.sym (base + (k + 0)) ty₁) ty₁).mpr; itrivial
  | true =>
    simp only [SymVal.mkSym, hb, ↓reduceIte]
    iintro H0
    icases (OwnValLoanFrac_symB_iff sc.env L'' Γ'' ΓB'' S'' γt (F_w.atIdx k) σ₁ ty₁ ty₂ v₁).1 $$ H0 with ⟨%e₁, %hg₁, Hv₁, Hin₁⟩
    obtain ⟨horig, hpl₁, a_b, extShr, ha_b, hev_b⟩ := hsymB1 e₁ hb hg₁
    have ha_eq : a_b = a₁ := Option.some.inj (ha_b.symm.trans hbind1); subst ha_eq
    have hsp1 := hsp_ΓB σ₁ e₁ hg₁
    have hev_ev := up.sbEvalEmptyStaticCongr (fun s hs τ₀ => (h_lt s (hsp1.1 s hs)).2 τ₀) hstat_ev hev_b
    iexists e₁.valSym, e₁.inner, e₁.fracMap
    isplitr
    · ipureintro; refine ⟨e₁.noSymB, e₁.noLoans, e₁.canMove, (fun h => Bool.noConfusion h),
        (fun s τ₀ hs => up.sbOssBindCongr (h_lt s (hsp1.1 s (up.sb_containsSymTy_containsSym hs))).1
          (h_lt s (hsp1.1 s (up.sb_containsSymTy_containsSym hs))).2 (hpl₁ s τ₀ hs)),
        ⟨extShr, hev_ev⟩, ⟨fun h => Bool.noConfusion h, fun _ => ⟨e₁, hg₁, rfl, rfl, rfl, horig⟩⟩⟩
    · iintro %F_h %rfl; isplitl [Hv₁]
      · iapply (ownValLoanFracCore_congr_ctx sc.env γt false (fun _ _ => rfl)
          (fun s hs => (h_lt s (hsp1.1 s hs)).1.symm)
          (fun _ _ => rfl)
          (fun s _ hs => by rw [up.sb_hasNoSymB_imp_containsSymB_false e₁.noSymB s] at hs; cases hs)
          (fun _ _ => rfl) (fun _ _ => rfl)).1; iexact Hv₁
      · rw [← horig]; iapply (OwnSymBInner_congr_ctx sc.env γt e₁.inner e₁.valSym e₁.origTy
          (fun _ _ => rfl) (fun s hs => (h_lt s (hsp1.2 s hs)).1.symm) (fun _ _ => rfl)).1; iexact Hin₁

private theorem bsb_sbExtractList
    {sc : CharonStateCtx T GF Eff pc krate fd} (up : UpstreamExpandAdtSymBTheorems sc)
    (L'' : LLBC.Loan → LLBC.Loan) (Γ'' : SymValTypedEnv T GF Eff pc) (ΓB'' : SymBValEnv)
    (S'' : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (valsB'' : SymValEnv sc.ctx)
    (env' : SymExecEnv sc.ctx) (base : SymId)
    (hsp_ΓB : ∀ s₀ e₀, ΓB''.get? s₀ = some e₀ →
      (∀ x, e₀.valSym.containsSym x = true → x < base) ∧
      (∀ x, e₀.inner.containsPlainSym x = true → x < base)) :
    ∀ (k : Nat) (σs : List SymId) (tys tys₂ : List SymTy) (vs : List LLBCVal)
      (tup : rightProdType (tys.map sc.ctx.carrier))
      (Γ_ev : SymValTypedEnv T GF Eff pc) (valsB_ev : SymValEnv sc.ctx),
      σs.length = tys.length → tys₂.length = tys.length → vs.length = tys.length →
      (∀ s < base, Γ_ev.get? s = Γ''.get? s ∧ ∀ τ, valsB_ev s τ = valsB'' s τ) →
      (∀ ℓ τ, valsB_ev.stat ℓ τ = valsB''.stat ℓ τ) →
      (∀ j σⱼ tyⱼ, σs[j]? = some σⱼ → tys[j]? = some tyⱼ → tyⱼ.hasBorrows = false →
        Γ_ev.get? (base + (k + j)) = Γ''.get? σⱼ ∧ ∀ τ, valsB_ev (base + (k + j)) τ = env'.vals σⱼ τ) →
      EnvBindsRightProd env'.vals σs tys tup →
      (∀ σᵢ tyᵢ, (σᵢ, tyᵢ) ∈ σs.zip tys → tyᵢ.hasBorrows = false →
        OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' env'.vals σᵢ tyᵢ) →
      (∀ σᵢ tyᵢ eᵢ, (σᵢ, tyᵢ) ∈ σs.zip tys → tyᵢ.hasBorrows = true → ΓB''.get? σᵢ = some eᵢ →
        eᵢ.origTy = tyᵢ ∧
        (∀ s τ₀, symValContainsSymTy s τ₀ eᵢ.valSym → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' valsB'' s τ₀) ∧
        ∃ (a_b : sc.ctx.carrier tyᵢ) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
          env'.vals σᵢ tyᵢ = some a_b ∧
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB'' eᵢ.valSym tyᵢ a_b) →
      ∀ F_w : BorShrFracMap,
      OwnValLoanFracList sc.env L'' Γ'' ΓB'' S'' γt F_w k ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty) tys₂ vs ⊢@{IProp GF}
        ∃ (vs_b : List SymVal) (ss_b : List SymBInnerSnap) (fs_b : List BorShrFracMap),
          ⌜vs_b.length = tys.length ∧ ss_b.length = tys.length ∧ fs_b.length = tys.length ∧
           (∀ f ∈ vs_b, f.hasNoSymB = true ∧ f.hasLoans = false ∧ f.canMove = true) ∧
           (∀ p ∈ vs_b.zip tys, p.2.hasBorrows = false → p.1.isPlain = true) ∧
           (∀ s τ₀, (∃ f ∈ vs_b, symValContainsSymTy s τ₀ f) →
             OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ_ev valsB_ev s τ₀) ∧
           EvalSymValTuplePerFieldExt sc valsB_ev vs_b tys tup ∧
           (∀ i fᵢ sᵢ Fᵢ tyᵢ, vs_b[i]? = some fᵢ → ss_b[i]? = some sᵢ → fs_b[i]? = some Fᵢ → tys[i]? = some tyᵢ →
             (tyᵢ.hasBorrows = false → ∃ σᵢ, σs[i]? = some σᵢ ∧ fᵢ = .sym (base + (k + i)) tyᵢ ∧ sᵢ = .none ∧ Fᵢ = BorShrFracMap.empty) ∧
             (tyᵢ.hasBorrows = true → ∃ σᵢ eᵢ, σs[i]? = some σᵢ ∧ ΓB''.get? σᵢ = some eᵢ ∧ fᵢ = eᵢ.valSym ∧ sᵢ = eᵢ.inner ∧ Fᵢ = eᵢ.fracMap ∧ eᵢ.origTy = tyᵢ))⌝ ∗
          (∀ (F_old : BorShrFracMap),
            ⌜∀ j Fⱼ, fs_b[j]? = some Fⱼ → F_old.atIdx (k + j) = Fⱼ⌝ -∗
            ownValLoanFracListCore sc.env L'' Γ_ev ΓB'' S'' γt false F_old k vs_b tys₂ vs ∗
            OwnSymBInnerList sc.env L'' Γ_ev ΓB'' S'' γt ss_b vs_b tys) := by
  intro k σs tys
  induction tys generalizing k σs with
  | nil =>
    intro tys₂ vs _ Γ_ev valsB_ev h1 h2 h3 _ _ _ _ _ _ F_w
    cases σs <;> cases tys₂ <;> cases vs <;> simp at h1 h2 h3
    iintro _; iexists [], [], []
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, (fun _ h => by cases h), (fun _ h => by cases h),
        (fun _ _ ⟨_, h, _⟩ => by cases h), trivial, fun _ _ _ _ _ hf => by simp at hf⟩
    · iintro %F_old _; isplitl []
      · rw [ownValLoanFracListCore.eq_def]; itrivial
      · iapply (OwnSymBInnerList_nil_iff sc.env L'' Γ_ev ΓB'' S'' γt).mpr; itrivial
  | cons ty₁ restTys ih =>
    cases restTys with
    | nil =>
      intro tys₂ vs tup Γ_ev valsB_ev h1 h2 h3 h_lt hstat_ev h_at hbind hsym_w hsymB_w F_w
      cases σs with | nil => simp at h1 | cons σ₁ ss => cases ss with | cons _ _ => simp at h1 | nil =>
      cases tys₂ with | nil => simp at h2 | cons ty₂ ts₂ => cases ts₂ with | cons _ _ => simp at h2 | nil =>
      cases vs with | nil => simp at h3 | cons v₁ vs' => cases vs' with | cons _ _ => simp at h3 | nil =>
      simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
      iintro Hlist
      icases (OwnValLoanFracList_cons_iff sc.env L'' Γ'' ΓB'' S'' γt F_w k _ [] ty₂ [] v₁ []).1 $$ Hlist with ⟨Hhd, _⟩
      icases (bsb_sbExtractOne up L'' Γ'' ΓB'' S'' γt valsB'' env' base hsp_ΓB k σ₁ ty₁ ty₂ v₁ tup Γ_ev valsB_ev
        h_lt hstat_ev (h_at 0 σ₁ ty₁ rfl rfl) hbind (hsym_w σ₁ ty₁ (.head _)) (hsymB_w σ₁ ty₁ · (.head _)) F_w) $$ Hhd with
        ⟨%f₁, %s₁, %F₁, %⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩, Hhw⟩
      iexists [f₁], [s₁], [F₁]
      isplitr
      · ipureintro; refine ⟨rfl, rfl, rfl, (fun f hf => by simp at hf; subst hf; exact ⟨ha1, ha2, ha3⟩),
          (fun p hp => by simp at hp; subst hp; exact ha4),
          (fun s τ₀ ⟨f, hf, hsf⟩ => by simp at hf; subst hf; exact ha5 s τ₀ hsf),
          ha6, fun i fᵢ sᵢ Fᵢ tyᵢ hf hs hF ht => ?_⟩
        cases i with | succ _ => simp at hf | zero =>
          simp at hf hs hF ht; subst hf hs hF ht
          exact ⟨fun h => ⟨σ₁, rfl, ha7 h⟩, fun h => let ⟨e₁, he⟩ := ha8 h; ⟨σ₁, e₁, rfl, he⟩⟩
      · iintro %F_old %hF_old
        icases Hhw $$ %(F_old.atIdx k) [] with ⟨Hv', Hin'⟩
        · ipureintro; simpa using hF_old 0 F₁ rfl
        isplitl [Hv']
        · rw [ownValLoanFracListCore.eq_def]; isplitl [Hv']; (· iexact Hv'); rw [ownValLoanFracListCore.eq_def]; itrivial
        · iapply (OwnSymBInnerList_cons_iff sc.env L'' Γ_ev ΓB'' S'' γt s₁ [] f₁ [] ty₁ []).2
          isplitl [Hin']; (· iexact Hin'); iapply (OwnSymBInnerList_nil_iff sc.env L'' Γ_ev ΓB'' S'' γt).2; itrivial
    | cons ty₂ tys =>
      intro tys₂ vs tup Γ_ev valsB_ev h1 h2 h3 h_lt hstat_ev h_at hbind hsym_w hsymB_w F_w
      cases σs with | nil => simp at h1 | cons σ₁ ss => cases ss with | nil => simp at h1 | cons σ₂ σs =>
      cases tys₂ with | nil => simp at h2 | cons ty₂₁ ts₂ => cases ts₂ with | nil => simp at h2 | cons ty₂₂ tys₂ =>
      cases vs with | nil => simp at h3 | cons v₁ vs' => cases vs' with | nil => simp at h3 | cons v₂ vs =>
      simp only [List.length_cons, Nat.succ.injEq] at h1 h2 h3
      rcases tup with ⟨a₁, a_tl⟩
      rw [List.zip_cons_cons, List.map_cons]
      iintro Hlist
      icases (OwnValLoanFracList_cons_iff sc.env L'' Γ'' ΓB'' S'' γt F_w k _ _ ty₂₁ (ty₂₂ :: tys₂) v₁ (v₂ :: vs)).1 $$ Hlist with ⟨Hhd, Htl⟩
      icases (bsb_sbExtractOne up L'' Γ'' ΓB'' S'' γt valsB'' env' base hsp_ΓB k σ₁ ty₁ ty₂₁ v₁ a₁ Γ_ev valsB_ev
        h_lt hstat_ev (h_at 0 σ₁ ty₁ rfl rfl) hbind.1 (hsym_w σ₁ ty₁ (.head _)) (hsymB_w σ₁ ty₁ · (.head _)) F_w) $$ Hhd with
        ⟨%f₁, %s₁, %F₁, %⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩, Hhw⟩
      icases (ih (k + 1) (σ₂ :: σs) (ty₂₂ :: tys₂) (v₂ :: vs) a_tl Γ_ev valsB_ev
        (congrArg Nat.succ h1) (congrArg Nat.succ h2) (congrArg Nat.succ h3) h_lt hstat_ev
        (fun j σⱼ tyⱼ hs ht hb => by
          have hk_eq : base + (k + 1 + j) = base + (k + (j + 1)) := by simp only [Nat.add_assoc, Nat.add_comm 1 j]
          rw [hk_eq]; exact h_at (j + 1) σⱼ tyⱼ hs ht hb)
        hbind.2 (fun σᵢ tyᵢ hm => hsym_w σᵢ tyᵢ (.tail _ hm)) (fun σᵢ tyᵢ eᵢ hm => hsymB_w σᵢ tyᵢ eᵢ (.tail _ hm)) F_w) $$ Htl with
        ⟨%vs_tl, %ss_tl, %fs_tl, %⟨htl1, htl2, htl3, htl4, htl5, htl6, htl7, htl8⟩, Htlw⟩
      cases vs_tl with
      | nil => simp at htl1
      | cons f₂ vs_tl =>
      iexists (f₁ :: f₂ :: vs_tl), (s₁ :: ss_tl), (F₁ :: fs_tl)
      isplitr
      · ipureintro; refine ⟨by simp [htl1], by simp [htl2], by simp [htl3],
          (fun f hf => by rcases List.mem_cons.mp hf with rfl | h; (· exact ⟨ha1, ha2, ha3⟩); exact htl4 f h),
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | h; (· exact ha4); exact htl5 p h),
          (fun s τ₀ ⟨f, hf, hsf⟩ => by rcases List.mem_cons.mp hf with rfl | h; (· exact ha5 s τ₀ hsf); exact htl6 s τ₀ ⟨f, h, hsf⟩),
          ⟨ha6, htl7⟩,
          fun i fᵢ sᵢ Fᵢ tyᵢ hf hs hF ht => ?_⟩
        cases i with
        | zero =>
          simp at hf hs hF ht; subst hf hs hF ht
          exact ⟨fun h => ⟨σ₁, rfl, by simpa using ha7 h⟩, fun h => let ⟨e₁, he⟩ := ha8 h; ⟨σ₁, e₁, rfl, he⟩⟩
        | succ j =>
          have hmj := htl8 j fᵢ sᵢ Fᵢ tyᵢ hf hs hF ht
          exact ⟨fun h => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hmj.1 h, fun h => hmj.2 h⟩
      · iintro %F_old %hF_old
        icases Hhw $$ %(F_old.atIdx k) [] with ⟨Hv', Hin'⟩
        · ipureintro; simpa using hF_old 0 F₁ rfl
        icases Htlw $$ %F_old [] with ⟨Hv_tl, Hin_tl⟩
        · ipureintro; intro j Fⱼ hj; simpa [Nat.add_assoc, Nat.add_comm 1 j] using hF_old (j + 1) Fⱼ hj
        isplitl [Hv' Hv_tl]
        · conv => rhs; rw [ownValLoanFracListCore.eq_def]
          isplitl [Hv']; (· iexact Hv'); iexact Hv_tl
        · iapply (OwnSymBInnerList_cons_iff sc.env L'' Γ_ev ΓB'' S'' γt s₁ ss_tl f₁ (f₂ :: vs_tl) ty₁ (ty₂ :: tys)).2
          iframe Hin' Hin_tl

/-- $N$-variant Branch-3 `AnonBranch3WandTransportAny` for `.symB σ (.adt id rs ts cs trs)`
    into `.variant id vid disc ((σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty)`,
    using `enumAdtVariantFields?` directly (zero `structAdtFields?`!). -/
theorem anonBranch3_wand_replace_of_symB_enum
    (sc : CharonStateCtx T GF Eff pc krate fd) (up : UpstreamExpandAdtSymBTheorems sc)
    (hbcoh : ExpandSymBEnvCoherent sc)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes slotRes' : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    {Ω : SymState} {env_exec env' : SymExecEnv sc.ctx}
    {σ : SymId} {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {vid : VariantId} {disc : Int} {vd : VariantDecl} {fieldTys : List SymTy} {σs : List SymId}
    (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s)
    (_hnd : σs.Nodup) (hlen_σ : σs.length = fieldTys.length)
    (henv_pres : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ)
    (hvd : enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid (some disc) 16 = some (vd, fieldTys))
    (h_env_vals : ∀ (a_old : sc.ctx.carrier (.adt id rs ts cs trs)),
      env_exec.vals σ (.adt id rs ts cs trs) = some a_old →
      ∃ tup : rightProdType (fieldTys.map sc.ctx.carrier),
        sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_old = some (vid, disc, ⟨fieldTys, tup⟩) ∧
        EnvBindsRightProd env'.vals σs fieldTys tup) :
    let w := SymVal.variant id vid disc ((σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
    up.AnonBranch3WandTransportAny L γt slotRes slotRes' U Ω env_exec env' (.symB σ (.adt id rs ts cs trs)) w := by
  intro w
  let ty_old : SymTy := .adt id rs ts cs trs
  have hw_pl : w.hasLoans = false ∧ (∀ ℓ', w.containsBorrowShrRes ℓ' = false) ∧ (∀ ℓ', w.containsBorrowMut ℓ' = false) := by
    have hmk_f : ∀ s t, (SymVal.mkSym s t).hasLoans = false ∧ (∀ ℓ', (SymVal.mkSym s t).containsBorrowShrRes ℓ' = false) ∧
        (∀ ℓ', (SymVal.mkSym s t).containsBorrowMut ℓ' = false) := fun s t => by
      cases ht : t.hasBorrows <;> simp [SymVal.mkSym, ht, SymVal.hasLoans, SymVal.containsBorrowShrRes, SymVal.containsBorrowMut]
    exact ⟨by simp [w, SymVal.hasLoans]; intro s t _; exact (hmk_f s t).1,
      fun ℓ' => by simp [w, SymVal.containsBorrowShrRes]; intro s t _; exact (hmk_f s t).2.1 ℓ',
      fun ℓ' => by simp [w, SymVal.containsBorrowMut]; intro s t _; exact (hmk_f s t).2.2 ℓ'⟩
  refine up.anonBranch3_statUniq_bridge L γt slotRes slotRes' U Ω env_exec env' (.symB σ ty_old) w ?_
  intro ℓ C_in τ_in v_l a_in hCin_syms hnot_ctx hev_c hsr_ℓ _huns_in _hres_in _h_sym_hole; iintro Hw
  iintro %L'' %Γ'' %ΓB'' %S'' %valsB'' %F_w %⟨hL'', hsym'', hsymB'', huniq_stat⟩ Hfrac
  rcases up.inshr_ctx_decomposeAtPred (fun ℓ₀ => S''.ownsSnapFn (L'' ℓ₀)) C_in with hno | ⟨C_out, C_sub, ℓ_own, rfl, _, hp_own⟩
  · icases (up.expand_focus_ctx C_in Γ'' ΓB'' γt F_w w τ_in v_l hno) $$ Hfrac with ⟨%τ_sub, %v_sub, Hsub, Hwand⟩
    obtain ⟨_, _, hev_hole⟩ := bsb_evalSymVal_ctx_any_extract C_in (.symB σ ty_old) hev_c
    obtain ⟨a_old, hget_old⟩ := up.evalSymVal_symB_get_some hev_hole
    obtain ⟨tup, hunp, hbind_tup⟩ := h_env_vals a_old hget_old
    let base := up.freshSymAbove Ω ΓB'' [] [C_in.plug w, C_in.plug (.symB σ ty_old)] (σ :: σs)
    have hsp : ∀ x ≥ base, ¬ Ω.containsSym x ∧ (∀ a ∈ σ :: σs, x ≠ a) ∧
        (∀ sn ∈ [C_in.plug w, C_in.plug (.symB σ ty_old)], sn.containsSym x = false) ∧
        (∀ s₀ e₀, ΓB''.get? s₀ = some e₀ → s₀ ≠ x ∧ e₀.valSym.containsSym x = false ∧ e₀.inner.containsPlainSym x = false) :=
      fun _ hx => up.sb_freshSymAbove_ge_full hx
    have hlt_all : ∀ s ∈ Ω.allSyms, s < base := fun s hs =>
      Classical.byContradiction fun hge =>
        (hsp s (Nat.le_of_not_lt hge)).1 ((mem_allSyms_iff_containsSym Ω s).mp hs)
    have hlt_ΓB : ∀ s₀ e₀, ΓB''.get? s₀ = some e₀ → s₀ < base ∧
        (∀ x, e₀.valSym.containsSym x = true → x < base) ∧
        (∀ x, e₀.inner.containsPlainSym x = true → x < base) := by
      intro s₀ e₀ hg
      refine ⟨?_, ?_, ?_⟩
      · exact Classical.byContradiction fun hge => (hsp s₀ (Nat.le_of_not_lt hge)).2.2.2 s₀ e₀ hg |>.1 rfl
      · intro x hx
        exact Classical.byContradiction fun hge => by
          rw [(hsp x (Nat.le_of_not_lt hge)).2.2.2 s₀ e₀ hg |>.2.1] at hx; cases hx
      · intro x hx
        exact Classical.byContradiction fun hge => by
          rw [(hsp x (Nat.le_of_not_lt hge)).2.2.2 s₀ e₀ hg |>.2.2] at hx; cases hx
    let Γ_ev := (sbEvacPlainEnv (T := T) (GF := GF) (hlc := hlc) (pc := pc) base env' 0 σs fieldTys Γ'' valsB'').1
    let valsB_ev := (sbEvacPlainEnv (T := T) (GF := GF) (hlc := hlc) (pc := pc) base env' 0 σs fieldTys Γ'' valsB'').2
    have h_lt : ∀ s < base, Γ_ev.get? s = Γ''.get? s ∧ ∀ τ, valsB_ev s τ = valsB'' s τ :=
      fun _ hs => up.sbEvacPlainEnv_lt base env' 0 σs fieldTys Γ'' valsB'' hs
    have hstat_ev : ∀ ℓ τ, valsB_ev.stat ℓ τ = valsB''.stat ℓ τ := up.sbEvacPlainEnv_stat base env' 0 σs fieldTys Γ'' valsB''
    have h_at : ∀ j σⱼ tyⱼ, σs[j]? = some σⱼ → fieldTys[j]? = some tyⱼ → tyⱼ.hasBorrows = false →
        Γ_ev.get? (base + (0 + j)) = Γ''.get? σⱼ ∧ ∀ τ, valsB_ev (base + (0 + j)) τ = env'.vals σⱼ τ :=
      fun j _ _ hs ht hb => up.sbEvacPlainEnv_at base env' 0 j σs fieldTys Γ'' valsB'' hs ht hb
    have hno_ctx_plug : ∀ ℓ₀, (C_in.plug (.symB σ ty_old)).containsLoan ℓ₀ = true → L'' ℓ₀ = L ℓ₀ := fun ℓ₀ hc => by
      have hpl := @up.val_plug_inv_props (.symB σ ty_old) w (by rw [SymVal.hasLoans.eq_def]) hw_pl.1
        (fun _ => by rw [SymVal.containsBorrowShrRes.eq_def]) hw_pl.2.1
        (fun _ => by rw [SymVal.containsBorrowMut.eq_def]) hw_pl.2.2 C_in
      rw [← hpl ℓ₀] at hc; exact hL'' ℓ₀ hc
    have hw_field_sy : ∀ σᵢ tyᵢ, (σᵢ, tyᵢ) ∈ σs.zip fieldTys → tyᵢ.hasBorrows = false →
        OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' env'.vals σᵢ tyᵢ := fun σᵢ tyᵢ hmz hbf => by
      have hm_w : symValContainsSymTy σᵢ tyᵢ w :=
        .variant (List.mem_map.mpr ⟨(σᵢ, tyᵢ), hmz, rfl⟩) (by simp [SymVal.mkSym, hbf]; exact .sym)
      exact hsym'' σᵢ tyᵢ (bsb_symValContainsSymTy_plug_of_hole C_in hm_w)
    have hw_field_syB : ∀ σᵢ tyᵢ eᵢ, (σᵢ, tyᵢ) ∈ σs.zip fieldTys → tyᵢ.hasBorrows = true → ΓB''.get? σᵢ = some eᵢ →
        eᵢ.origTy = tyᵢ ∧
        (∀ s τ₀, symValContainsSymTy s τ₀ eᵢ.valSym → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' valsB'' s τ₀) ∧
        ∃ (a_b : sc.ctx.carrier tyᵢ) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
          env'.vals σᵢ tyᵢ = some a_b ∧
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB'' eᵢ.valSym tyᵢ a_b :=
      fun σᵢ tyᵢ eᵢ hmz hbt hg => by
        have hm_w : symValContainsSymBTy σᵢ tyᵢ w :=
          .variant (List.mem_map.mpr ⟨(σᵢ, tyᵢ), hmz, rfl⟩) (by simp [SymVal.mkSym, hbt]; exact .symB)
        have hmem_plug : ∀ C : SymValCtx, symValContainsSymBTy σᵢ tyᵢ (C.plug w) := fun C => by
          induction C with
          | hole => exact hm_w | box _ ih => exact .box ih | borrowMut _ _ ih => exact .borrowMut ih
          | loanShr _ _ ih => exact .loanShr ih | tuple _ _ _ ih => exact .tuple (by simp) ih
          | variant _ _ _ _ _ _ ih => exact .variant (by simp) ih | array _ _ _ _ ih => exact .array (by simp) ih
          | slice _ _ _ _ ih => exact .slice (by simp) ih
        exact hsymB'' σᵢ tyᵢ eᵢ (hmem_plug C_in) hg
    have hen_old := bsb_enumVariantFieldSymTys?_of_enumAdtVariantFields? hvd
    rw [← sc.henv_krate] at hen_old
    have hnot_w : (∀ s τ₀, w ≠ .sym s τ₀ ∧ w ≠ .symB s τ₀) ∧ (∀ ℓ sn, w ≠ .loanShr ℓ sn) ∧
        (∀ τ₀, w ≠ .ignored τ₀) ∧ (∀ b, w ≠ .bot b) ∧ (∀ ℓ τ₀, w ≠ .loanMut ℓ τ₀) :=
      ⟨fun _ _ => ⟨fun h => SymVal.noConfusion h, fun h => SymVal.noConfusion h⟩,
        fun _ _ h => SymVal.noConfusion h, fun _ h => SymVal.noConfusion h,
        fun _ h => SymVal.noConfusion h, fun _ _ h => SymVal.noConfusion h⟩
    have h_extract : OwnValLoanFrac sc.env L'' Γ'' ΓB'' S'' γt (F_w.atCtx C_in) w τ_sub v_sub ⊢@{IProp GF}
        ∃ (tys₂ : List SymTy) (vs_l : List LLBCVal),
          ⌜tys₂.length = fieldTys.length ∧ vs_l.length = fieldTys.length ∧
            (∀ vs_b F_old, vs_b.length = fieldTys.length →
              ownValLoanFracListCore sc.env L'' Γ_ev ΓB'' S'' γt false F_old 0 vs_b tys₂ vs_l ⊢@{IProp GF}
              ownValLoanFracCore sc.env L'' Γ_ev ΓB'' S'' γt false F_old (.variant id vid disc vs_b) τ_sub v_sub)⌝ ∗
          OwnValLoanFracList sc.env L'' Γ'' ΓB'' S'' γt (F_w.atCtx C_in) 0 ((σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty) tys₂ vs_l := by
      refine (up.ownValLoanFrac_stripPatterns_mp w hnot_w τ_sub v_sub).trans ?_
      cases hst : ovsStripPatternsCore τ_sub with
      | pattern base pat => exact False.elim (bsb_ovsStripPatternsCore_not_pattern τ_sub base pat hst)
      | adt id₂ rs₂ ts₂ cs₂ trs₂ =>
        cases v_sub with
        | variant d₂ vs_l =>
          by_cases hc : id = id₂ ∧ disc = d₂
          · rcases hc with ⟨rfl, rfl⟩
            cases hen : enumVariantFieldSymTys? sc.env.krate id vid disc rs₂ ts₂ cs₂ trs₂ with
            | none => dsimp only [w]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]; iintro %hf; cases hf
            | some vTys₂ =>
              refine (OwnValLoanFrac_variant_iff sc.env L'' Γ'' ΓB'' S'' γt (F_w.atCtx C_in) id vid disc _ rs₂ ts₂ cs₂ trs₂ vs_l hen).1.trans ?_
              iintro ⟨%⟨hl1, hl2⟩, Hlist⟩; simp only [List.length_map, List.length_zip, hlen_σ, Nat.min_self] at hl1 hl2
              iexists vTys₂, vs_l; isplitr
              · ipureintro; refine ⟨hl1.symm, hl2, ?_⟩
                intro vs_b F_old hlv
                rw [bsb_ownValLoanFracCore_false_stripPatterns, hst]
                conv => rhs; rw [ownValLoanFracCore.eq_def]
                have hcond : (vs_b.length == vTys₂.length && vs_l.length == vs_b.length) = true := by
                  simp [hlv, hl1, hl2]
                simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte, hen, hcond]
                exact .rfl
              · iexact Hlist
          · have hf0 : (id == id₂ && disc == d₂) = false := by
              rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
              by_cases h1 : id = id₂; right; exact fun h2 => hc ⟨h1, h2⟩; left; exact h1
            dsimp only [w]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hf0]; iintro %hf; cases hf
        | _ => dsimp only [w]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => dsimp only [w]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    icases h_extract $$ Hsub with ⟨%tys₂, %vs_l, %⟨ht2, hv2, hfrac_repack⟩, Hlist⟩
    icases (bsb_sbExtractList up L'' Γ'' ΓB'' S'' γt valsB'' env' base (fun s₀ e₀ hg => (hlt_ΓB s₀ e₀ hg).2)
      0 σs fieldTys tys₂ vs_l tup Γ_ev valsB_ev hlen_σ ht2 hv2 h_lt hstat_ev h_at hbind_tup hw_field_sy hw_field_syB (F_w.atCtx C_in)) $$ Hlist with
      ⟨%vs_b, %ss_b, %fs_b, %⟨hlv, hls, hlf, hwf_b, _, hco_b, hper_b, helem_b⟩, Hwand_b⟩
    obtain ⟨ext_old, heval_tup⟩ := up.evalSymValTuple_of_perFieldExt_of_statUniq
      (fun ℓ τ₁ τ₂ h1 h2 => huniq_stat ℓ τ₁ τ₂ (by simpa [hstat_ev] using h1) (by simpa [hstat_ev] using h2))
      vs_b fieldTys tup hlv hper_b
    let F_old := BorShrFracMap.ofFields fs_b
    have hF_idx : ∀ j Fⱼ, fs_b[j]? = some Fⱼ → F_old.atIdx (0 + j) = Fⱼ := fun j Fⱼ hj => by
      simp only [Nat.zero_add]; exact BorShrFracMap.ofFields_atIdx fs_b hj
    icases Hwand_b $$ %F_old [] with ⟨Hfrac_l, Hin_l⟩
    · ipureintro; exact hF_idx
    let e_old : SymBValEntry :=
      ⟨.variant id vid disc vs_b, ty_old, F_old,
        by simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, _root_.true_implies]; intro ⟨f, hm⟩; simp [(hwf_b f hm).1],
        by simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, _root_.true_implies]; intro ⟨f, hm⟩; simp [(hwf_b f hm).2.1],
        by simp only [SymVal.canMove, List.all_eq_true, List.mem_attach, _root_.true_implies]; intro ⟨f, hm⟩; exact (hwf_b f hm).2.2,
        .fields ss_b⟩
    let ΓB_ev := ΓB''.insert σ e_old
    ihave H_hole_frac : OwnValLoanFrac sc.env L'' Γ_ev ΓB_ev S'' γt (F_w.atCtx C_in) (.symB σ ty_old) τ_sub v_sub $$ [Hfrac_l Hin_l]
    · iapply (OwnValLoanFrac_symB_of_get?_iff sc.env L'' Γ_ev ΓB_ev S'' γt (F_w.atCtx C_in) σ ty_old τ_sub v_sub (SymBValEnv.get?_insert_self ΓB'' σ e_old)).2
      isplitl [Hfrac_l]
      · iapply (ownValLoanFracCore_congr_ctx sc.env (L₁ := L'') (L₂ := L'') (Γ₁ := Γ_ev) (Γ₂ := Γ_ev)
          (Γ_symB₁ := ΓB'') (Γ_symB₂ := ΓB_ev) (S₁ := S'') (S₂ := S'') γt false (fun _ _ => rfl) (fun _ _ => rfl)
          (fun s hs => by rw [up.sb_hasNoSymB_imp_containsSymB_false e_old.noSymB s] at hs; cases hs)
          (fun s _ hs => by rw [up.sb_hasNoSymB_imp_containsSymB_false e_old.noSymB s] at hs; cases hs)
          (fun _ _ => rfl) (fun _ _ => rfl)).1
        iapply (hfrac_repack vs_b F_old hlv); iexact Hfrac_l
      · iapply (OwnSymBInner_congr_ctx sc.env γt e_old.inner e_old.valSym e_old.origTy (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).1
        iapply (OwnSymBInner_fields_variant_iff sc.env L'' Γ_ev ΓB'' S'' γt ss_b id vid disc vs_b rs ts cs trs hen_old).2
        isplitr; · { ipureintro; exact ⟨hls.trans hlv.symm, hlv⟩ }; iexact Hin_l
    have hsym_plug : ∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ (C_in.plug (.symB σ ty_old)) →
        OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ_ev env_exec.vals s₀ τ₀ := fun s₀ τ₀ hs => by
      rcases bsb_symValContainsSymTy_plug_cases up C_in hs with h0 | ⟨hm_ctx, h_all⟩
      · cases h0
      · have hm_om := hCin_syms s₀ hm_ctx
        have hns_σs : s₀ ∉ σs := fun hm => hfresh_σs s₀ hm ((mem_allSyms_iff_containsSym Ω s₀).mp hm_om)
        exact up.sbOssBindCongr (h_lt s₀ (hlt_all s₀ hm_om)).1 (fun τ => (henv_pres s₀ hns_σs τ).symm) (hsym'' s₀ τ₀ (h_all w))
    have heval_old : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        (SymState.empty.withGhostStaticLoans ext_old) valsB_ev e_old.valSym ty_old a_old :=
      .enumAdt (up.enumAdtVariantFields?_fuel_mono hbcoh.aliasFuel_le hvd) heval_tup
        (sc.ctx.adtCodec.variant_unpack_pack id rs ts cs trs a_old vid disc fieldTys tup hunp)
    have hplain_old : ∀ s τ₀, symValContainsSymTy s τ₀ e_old.valSym →
        OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ_ev valsB_ev s τ₀ := fun s τ₀ hs => by
      cases hs with | variant hf hsf => exact hco_b s τ₀ ⟨_, hf, hsf⟩
    have hsymB_plug : ∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (C_in.plug (.symB σ ty_old)) → ΓB_ev.get? σ₀ = some e₀ →
        e₀.origTy = τ_b ∧ (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ_ev valsB_ev s τ₀) ∧
        ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
          env_exec.vals σ₀ τ_b = some a_b ∧ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB_ev e₀.valSym τ_b a_b := by
      intro σ₀ τ_b e₀ hb hg
      rcases bsb_symValContainsSymBTy_plug_cases C_in hb with h0 | ⟨hmB_ctx, h_all⟩
      · cases h0; simp only [ΓB_ev, SymBValEnv.get?_insert_self, Option.some.injEq] at hg; subst hg
        exact ⟨rfl, hplain_old, a_old, ext_old, hget_old, heval_old⟩
      · have hne : σ₀ ≠ σ := fun h => by subst σ₀; exact (hnot_ctx σ ty_old (Or.inr rfl)).2 hmB_ctx
        rw [SymBValEnv.get?_insert_ne ΓB'' hne e_old] at hg
        obtain ⟨horig, hplain, a_b, extShr, hev_b, heval_b⟩ := hsymB'' σ₀ τ_b e₀ (h_all w) hg
        have hns_σs : σ₀ ∉ σs := fun hm => hfresh_σs σ₀ hm ((mem_allSyms_iff_containsSym Ω σ₀).mp
          (hCin_syms σ₀ (bsb_mem_symBsInCtx_implies_symsInCtx C_in hmB_ctx)))
        have hsp_e := hlt_ΓB σ₀ e₀ hg
        exact ⟨horig, fun s τ₀ hs => up.sbOssBindCongr (h_lt s (hsp_e.2.1 s (up.sb_containsSymTy_containsSym hs))).1
            (h_lt s (hsp_e.2.1 s (up.sb_containsSymTy_containsSym hs))).2 (hplain s τ₀ hs),
          a_b, extShr, (henv_pres σ₀ hns_σs τ_b).symm.trans hev_b,
          up.sbEvalEmptyStaticCongr (fun s hs τ₀ => (h_lt s (hsp_e.2.1 s hs)).2 τ₀) hstat_ev heval_b⟩
    ihave Hfrac_old := Hwand $$ %Γ_ev %ΓB_ev %(.symB σ ty_old) [] H_hole_frac
    · ipureintro; refine ⟨fun s hs => (h_lt s (hlt_all s (hCin_syms s hs))).1,
        fun s hs => SymBValEnv.get?_insert_ne ΓB'' (fun h => by subst s; exact (hnot_ctx σ ty_old (Or.inr rfl)).2 hs) e_old,
        fun s e _ hg s' hs' => ?_, hno, Or.inr trivial⟩
      rcases hs' with h1 | h2
      · exact (h_lt s' ((hlt_ΓB s e hg).2.1 s' h1)).1
      · exact (h_lt s' ((hlt_ΓB s e hg).2.2 s' h2)).1
    have huniq_stat_ev : valsB_ev.StatTypeUniq := fun ℓ τ₁ τ₂ h1 h2 =>
      huniq_stat ℓ τ₁ τ₂ (by simpa [hstat_ev] using h1) (by simpa [hstat_ev] using h2)
    icases Hw $$ %L'' %Γ_ev %ΓB_ev %S'' %valsB_ev %F_w %⟨hno_ctx_plug, hsym_plug, hsymB_plug, huniq_stat_ev⟩ Hfrac_old with ⟨Hpay, Hshr⟩
    isplitl [Hpay]
    · unfold LoanMutSlotPayload; dsimp only; split
      · exact .rfl
      · exact BI.sep_mono .rfl (hsr_ℓ τ_in a_in)
    · iapply (up.ownValShrOnly_replaceInCtx_symB_gen L'' ΓB_ev ΓB'' S'' γt C_in F_w τ_in
        (v₁ := .symB σ ty_old) (v₂ := w)
        (fun s hs => SymBValEnv.get?_insert_ne ΓB'' (fun h => by subst s; exact (hnot_ctx σ ty_old (Or.inr rfl)).2 hs) e_old))
      · intro F₀ τ_h _hτ
        conv => lhs; unfold OwnValShrOnly; rw [ownValShrOnlyCore.eq_def]
        dsimp only [ΓB_ev]; rw [SymBValEnv.get?_insert_self]; simp only [↓reduceDIte]
        iintro ⟨H1, H2⟩
        ihave H1' : ownValShrOnlyCore sc.env L'' ΓB'' S'' γt false F_old (.variant id vid disc vs_b) τ_h $$ [H1]
        · rw [up.tgt_ownValShrOnlyCore_congr_symB L'' ΓB_ev ΓB'' S'' γt false F_old (.variant id vid disc vs_b) τ_h (fun h => by cases h) e_old.noSymB]; iexact H1
        ihave H2' : ownSymBInnerShrOnlyCore sc.env L'' ΓB'' S'' γt (.fields ss_b) (.variant id vid disc vs_b) ty_old $$ [H2]
        · rw [up.tgt_ownSymBInnerShrOnlyCore_congr_symB L'' ΓB_ev ΓB'' S'' γt (.fields ss_b) (.variant id vid disc vs_b) ty_old]; iexact H2
        conv => rhs; unfold OwnValShrOnly; dsimp only [w]; rw [ownValShrOnlyCore.eq_def]
        cases hst_h : ovsStripPatternsCore τ_h with
        | adt id_h rs_h ts_h cs_h trs_h =>
          dsimp only
          by_cases hid_h : id == id_h
          · simp only [hid_h, ↓reduceIte]
            cases hen_h : enumVariantFieldSymTys? sc.env.krate id vid disc rs_h ts_h cs_h trs_h with
            | none => simp only; itrivial
            | some vTys_h =>
              simp only
              have hrep_list : ownValShrOnlyListCore sc.env L'' ΓB'' S'' γt false F_old 0 vs_b vTys_h ∗
                  ownSymBInnerShrOnlyListCore sc.env L'' ΓB'' S'' γt ss_b vs_b fieldTys ⊢@{IProp GF}
                  ownValShrOnlyListCore sc.env L'' ΓB'' S'' γt true F₀ 0
                    ((σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty) vTys_h :=
                up.sbRepackShrOnlyList L'' ΓB'' S'' γt 0 σs fieldTys vTys_h vs_b ss_b fs_b F_old F₀ hlen_σ hlv hls hlf hF_idx
                  fun i fᵢ sᵢ Fᵢ tyᵢ hf hs hFi ht =>
                    have hmi := helem_b i fᵢ sᵢ Fᵢ tyᵢ hf hs hFi ht
                    ⟨fun h => let ⟨_, _, hf', hs', _⟩ := hmi.1 h; ⟨by rw [hf']; rw [SymVal.isPlain.eq_def], hs'⟩,
                     fun h => let ⟨σᵢ, eᵢ, hsi, hg, hf', hs', hFi', ho⟩ := hmi.2 h; ⟨σᵢ, eᵢ, hsi, hg, hf', hs', hFi', ho⟩⟩
              iapply hrep_list
              isplitl [H1']
              · rw [ownValShrOnlyCore.eq_def]; simp only [hst_h, hid_h, ↓reduceIte, hen_h]; iexact H1'
              · rw [ownSymBInnerShrOnlyCore.eq_def]
                simp only [ty_old, ovsStripPatternsCore, hen_old, hlv, hls, beq_self_eq_true, Bool.and_self, ↓reduceIte]
                iexact H2'
          · simp only [hid_h, Bool.false_eq_true, ↓reduceIte]; itrivial
        | _ => dsimp only; itrivial
      · iexact Hshr
  · let C_in := C_out.comp (.loanShr ℓ_own C_sub)
    let ΓB_ev := ΓB''.erase σ
    have hno_ctx_plug : ∀ ℓ₀, (C_in.plug (.symB σ ty_old)).containsLoan ℓ₀ = true → L'' ℓ₀ = L ℓ₀ := fun ℓ₀ hc => by
      have hpl := @up.val_plug_inv_props (.symB σ ty_old) w (by rw [SymVal.hasLoans.eq_def]) hw_pl.1
        (fun _ => by rw [SymVal.containsBorrowShrRes.eq_def]) hw_pl.2.1
        (fun _ => by rw [SymVal.containsBorrowMut.eq_def]) hw_pl.2.2 C_in
      rw [← hpl ℓ₀] at hc; exact hL'' ℓ₀ hc
    have hns_out : ∀ s ∈ symBsInCtx C_out, s ≠ σ := fun s hs he => by
      subst s; exact (hnot_ctx σ ty_old (Or.inr rfl)).2 (bsb_mem_symBsInCtx_comp_left C_out (.loanShr ℓ_own C_sub) hs)
    have hB_eq_out : ∀ s ∈ symBsInCtx C_out, ΓB_ev.get? s = ΓB''.get? s := fun s hs =>
      bsb_symBValEnv_get?_erase_ne ΓB'' (hns_out s hs)
    have hfrac_old : OwnValLoanFrac sc.env L'' Γ'' ΓB'' S'' γt F_w (C_in.plug w) τ_in v_l ⊢@{IProp GF}
        OwnValLoanFrac sc.env L'' Γ'' ΓB_ev S'' γt F_w (C_in.plug (.symB σ ty_old)) τ_in v_l := by
      rw [SymValCtx.plug_comp, SymValCtx.plug_comp]
      refine up.OwnValLoanFrac_replaceInCtx_any L'' S'' γt Γ'' Γ'' ΓB'' ΓB_ev
        (.loanShr ℓ_own (C_sub.plug w)) (.loanShr ℓ_own (C_sub.plug (.symB σ ty_old))) (fun _ _ h => by cases h)
        (fun F_h τ_h v_sub => by
          unfold ShrLoanPin.ownsSnapFn at hp_own; cases hp : S''.get? (L'' ℓ_own) with
          | none => simp [hp] at hp_own
          | some pin =>
            have hos : pin.ownsSnap = true := by simpa [hp] using hp_own
            exact (OwnValLoanFrac_loanShr_pinned_iff sc.env L'' Γ'' ΓB'' S'' γt F_h ℓ_own _ τ_h v_sub hp hos).1.trans
              (OwnValLoanFrac_loanShr_pinned_iff sc.env L'' Γ'' ΓB_ev S'' γt F_h ℓ_own _ τ_h v_sub hp hos).2)
        C_out F_w τ_in v_l (fun _ _ => rfl) hB_eq_out (fun _ _ _ _ _ _ => rfl)
    have hsym_plug : ∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ (C_in.plug (.symB σ ty_old)) →
        OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' env_exec.vals s₀ τ₀ := fun s₀ τ₀ hs => by
      rcases bsb_symValContainsSymTy_plug_cases up C_in hs with h0 | ⟨hm_ctx, h_all⟩
      · cases h0
      · have hns_σs : s₀ ∉ σs := fun hm => hfresh_σs s₀ hm ((mem_allSyms_iff_containsSym Ω s₀).mp (hCin_syms s₀ hm_ctx))
        exact up.sbOssBindCongr rfl (fun τ => (henv_pres s₀ hns_σs τ).symm) (hsym'' s₀ τ₀ (h_all w))
    have hsymB_plug : ∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (C_in.plug (.symB σ ty_old)) → ΓB_ev.get? σ₀ = some e₀ →
        e₀.origTy = τ_b ∧ (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' valsB'' s τ₀) ∧
        ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
          env_exec.vals σ₀ τ_b = some a_b ∧ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB'' e₀.valSym τ_b a_b := by
      intro σ₀ τ_b e₀ hb hg
      rcases bsb_symValContainsSymBTy_plug_cases C_in hb with h0 | ⟨hmB_ctx, h_all⟩
      · cases h0; simp [ΓB_ev, SymBValEnv.get?, SymBValEnv.erase] at hg
      · have hne : σ₀ ≠ σ := fun h => by subst σ₀; exact (hnot_ctx σ ty_old (Or.inr rfl)).2 hmB_ctx
        rw [bsb_symBValEnv_get?_erase_ne ΓB'' hne] at hg
        obtain ⟨horig, hplain, a_b, extShr, hev_b, heval_b⟩ := hsymB'' σ₀ τ_b e₀ (h_all w) hg
        have hns_σs : σ₀ ∉ σs := fun hm => hfresh_σs σ₀ hm ((mem_allSyms_iff_containsSym Ω σ₀).mp
          (hCin_syms σ₀ (bsb_mem_symBsInCtx_implies_symsInCtx C_in hmB_ctx)))
        exact ⟨horig, hplain, a_b, extShr, (henv_pres σ₀ hns_σs τ_b).symm.trans hev_b, heval_b⟩
    ihave Hfrac' := hfrac_old $$ Hfrac
    icases Hw $$ %L'' %Γ'' %ΓB_ev %S'' %valsB'' %F_w %⟨hno_ctx_plug, hsym_plug, hsymB_plug, huniq_stat⟩ Hfrac' with ⟨Hpay, Hshr⟩
    isplitl [Hpay]
    · unfold LoanMutSlotPayload; dsimp only; split
      · exact .rfl
      · exact BI.sep_mono .rfl (hsr_ℓ τ_in a_in)
    · irevert Hshr
      rw [SymValCtx.plug_comp, SymValCtx.plug_comp]; simp only [SymValCtx.plug]
      iintro Hshr
      iapply (up.ownValShrOnly_replaceInCtx_symB_gen L'' ΓB_ev ΓB'' S'' γt C_out F_w τ_in
        (v₁ := .loanShr ℓ_own (C_sub.plug (.symB σ ty_old)))
        (v₂ := .loanShr ℓ_own (C_sub.plug w)) hB_eq_out)
      · intro F₀ τ_h _; unfold OwnValShrOnly; rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
        unfold ShrLoanPin.ownsSnapFn at hp_own; cases hp : S''.get? (L'' ℓ_own) with
        | none => simp [hp] at hp_own
        | some pin =>
          have hos : pin.ownsSnap = true := by simpa [hp] using hp_own
          dsimp only; rw [hos]; simp
      · iexact Hshr


end ConcreteEnumSwitchStepSymB

/-! ## Section 3: Silent Kernel Sanity Canaries (`private noncomputable example`) -/

section BodySoundEnumSwitchSymBCoreCanaries

private noncomputable example : @mkUpstreamExpandAdtSymBTheorems = @mkUpstreamExpandAdtSymBTheorems := rfl
private noncomputable example : @CharonExtPinEnumSymBStable.trivial = @CharonExtPinEnumSymBStable.trivial := rfl
private noncomputable example : @expandSymEnum_symB_branch_inv = @expandSymEnum_symB_branch_inv := rfl
private noncomputable example : @expandSymEnum_symB_aligned = @expandSymEnum_symB_aligned := rfl
private noncomputable example : @expandEnumAbsEntries_eq_expandSymStructInEntries = @expandEnumAbsEntries_eq_expandSymStructInEntries := rfl
private noncomputable example : @prePackAdtBacks_vals_and_commute = @prePackAdtBacks_vals_and_commute := rfl
private noncomputable example : @evalSymVal_variant_symB_inv = @evalSymVal_variant_symB_inv := rfl
private noncomputable example : @evalSymVal_symB_enum_hole = @evalSymVal_symB_enum_hole := rfl
private noncomputable example : @anonBranch3_wand_replace_of_symB_enum = @anonBranch3_wand_replace_of_symB_enum := rfl

end BodySoundEnumSwitchSymBCoreCanaries

end Aeneas.IrisWP
