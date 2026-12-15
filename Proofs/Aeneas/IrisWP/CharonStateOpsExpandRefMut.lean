/-
  Phase-2 Concrete `ExpandRefOps` & `ExpandRefB3aHooks` Instantiation over Native 20-Conjunct `CharonStateInterpBody`
  (`Aeneas.IrisWP.CharonStateOpsExpandRefMut`, Milestone `M49b` / Phase 2).

  Pre-staged for promotion into `Proofs/Aeneas/IrisWP/CharonStateOpsExpandRefInst.lean`
  (`≤ 3,400` LoC, `0` unfinished proofs, `0` banned tokens, ZERO `ExpandRefB3aSupply`):
  1. **Section 1 (`CharonExpandRefStaticWf`, Pure Wire/Coherence Helpers, & Carrier Extraction)**:
     - Eliminates legacy `ExpandRefB3aSupply` (`[P2-B106-INST-1]`) completely.
     - Proves unconditional `.borrowShr`-zip preservation across `t.replaceWithVal?` +
       `expandSymRefShrInEntries` + `pushAbs` (`expandSymRefShr_canEndFalse_borrowShr_zip`).
     - Proves unconditional `ProjSlotTyCoherent`, `MutLoanSlotTyCoherent`, and `UnsizeReadyInv`
       preservation across `expandSymRefShr` and `expandSymRefMut`.
     - Extracts `a_ref`, `e : SymBValEntry`, `ℓ_old`, and inner evaluation / shared pin directly from
       Phase-2 `SymEnvCoherence.symBCoherent` + `AllShrRefLoansPinned`.
  2. **Section 2 (Concrete `expandSymRefMutTransport`)**:
     - Concrete `evacuateComplSym_uncond` + `evacuateFreshSyms` + `mintFreshLoan_withExtPin_rel`,
       `OwnValLoanFrac` conversion (`ovr_ownValLoanFrac_evalSymVal_rec`) + `expand_focus_ctx` +
       `OwnValLoanFrac_expandSymRefMut{,_unsized}`, `BoxDerefPtrCoherence_write_symExpand`,
       `ownAbsDagEntry_expandSymRefMut`, `OwnAbsShrEntryEager`, `InterpAbsDag_pushAbs`,
       `InterpAbsShrDagEager_pushAbs`, `SymEnvCoherence`, `SymBLeafCoherent`, and `ExtRootLoanMapInj`.
  3. **Section 3 (Concrete `expandSymRefShrTransport`)**:
     - Concrete `evacuateComplSym_uncond` + `evacuateFreshSyms` + `mintFreshLoan_withExtPin_rel`,
       `StateWF` (`PartialStateWF.expandSymRefShr` + `CountingWF.expandSymRefShr_guarded`),
       `InterpAbsDag` transport across `expandSymRefShrInEntries` + `env₂` (`preMapBack` fold
       erasing `.proj σ_in r` for arbitrary `innerTy`, including `.adt`) + `ownAbsDagEntry_expandSymRefShr`
       + `InterpAbsDag_pushAbs`, concrete sub-pinning `OwnAbsShrEntryEager` + `AbsShrSidecarEntry`
       helpers, and `.borrowShr`-zip `hExtPin` discharge.
  4. **Section 4 (`mkExpandRefOps`, `mkExpandRefB3aHooks`, `_ofStaticWf{_ext}`, & Silent Canaries)**.
-/
import Proofs.Aeneas.IrisWP.CharonStateOps
import Proofs.Aeneas.IrisWP.ReorgSoundExpandRef
import Proofs.Aeneas.IrisWP.ReorgSoundExpandAdtCore
import Proofs.Aeneas.IrisWP.OwnState
import Proofs.Aeneas.IrisWP.OwnStatePlaceHole
import Proofs.Aeneas.IrisWP.OwnStatePlaceAndAnon
import Proofs.Aeneas.IrisWP.OwnStateSlotRes
import Proofs.Aeneas.IrisWP.OwnValReorgAux
import Proofs.Aeneas.IrisWP.OwnValSplitShr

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

/-! ## Section 1: Static Crate/Resolver Invariants, Pure Helpers, & Carrier Extraction -/

section ExpandRefStaticAndPureHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Pure static crate/resolver invariants on `sc` used by `M49b` (`ExpandRefOps`), derived
    unconditionally from `CharonFunStaticWf sc ac` (zero `symTyNoSlice`, zero universal
    `resolve_noBorrows`, zero extra static fields). -/
structure CharonExpandRefStaticWf
    (sc : CharonStateCtx T GF Eff pc krate fd) where
  adtCoh : AdtCodecBridgeCoh sc.opaqueAdts sc.env sc.ctx sc.bridge
  hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → sc.env.resolve? τ₁ = sc.env.resolve? τ₂
  hEraseCoh : ∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToErasedRegions τ₂ = true)
    (hcar : sc.ctx.carrier τ₁ = sc.ctx.carrier τ₂) (H : HiTyRel T GF Eff pc)
    (h₁ : sc.env.resolve? τ₁ = some H) (h₂ : sc.env.resolve? τ₂ = some H)
    (a₁ : sc.ctx.carrier τ₁) (b : H.HiTy),
    sc.bridge.rel τ₁ H h₁ a₁ b → sc.bridge.rel τ₂ H h₂ (cast hcar a₁) b
  hPatternTy : ∀ (base : SymTy) (pat : TypePattern) (H_b H_p : HiTyRel T GF Eff pc),
    sc.env.resolve? base = some H_b → sc.env.resolve? (.pattern base pat) = some H_p →
    H_p.semInterp.resolvedTy.ty = H_b.semInterp.resolvedTy.ty
  hTupResolves : ∀ elems H, elems ≠ [] → sc.env.resolve? (.tuple elems) = some H →
    ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
      (br : TupleSemBridge pc fs tupSem),
      H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved sc.env elems fs
  hStructResolves : ∀ id rs ts cs trs fieldTys H,
    structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (none, fieldTys) →
    sc.env.resolve? (.adt id rs ts cs trs) = some H →
    ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
      (br : TupleSemBridge pc fs tupSem),
      structFieldSymTys? sc.env.krate id rs ts cs trs = some fieldTys ∧
      H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved sc.env fieldTys fs
  hEnumResolves : ∀ id vid disc rs ts cs trs vd fieldTys H,
    enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid (some disc) sc.ctx.aliasFuel = some (vd, fieldTys) →
    sc.env.resolve? (.adt id rs ts cs trs) = some H →
    ∃ (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
      (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem) (vidFin : Fin vars.length),
      (vars[vidFin]).disc = disc ∧
      enumVariantFieldSymTys? sc.env.krate id vid disc rs ts cs trs = some fieldTys ∧
      H = enumHiTyRelWithSem vars hne enumSem br ∧ FieldHiListResolved sc.env fieldTys (vars[vidFin]).fields

theorem er_resolve?_ref_none (env : HiTypeEnv T GF Eff pc) (ρ : RegionVar) (innerTy : SymTy) (rk : RefKind) :
    env.resolve? (.ref ρ innerTy rk) = none := by
  rw [HiTypeEnv.resolve?, resolveSymHiTyRel?.eq_def]

theorem er_unsizedSem_of_resolve? (env : HiTypeEnv T GF Eff pc) {τ : SymTy} {H : HiTyRel T GF Eff pc}
    (huns : isUnsizedTarget env τ = true) (hres : env.resolve? τ = some H) :
    env.resolveSem? τ = some H.semInterp ∧
      H.semInterp.resolvedTy.pointee.layout.isSized = false := by
  have hsem : env.resolveSem? τ = some H.semInterp := by
    simp [HiTypeEnv.resolveSem?, hres]
  refine ⟨hsem, ?_⟩
  simpa [isUnsizedTarget, hsem] using huns

/-- Entry-expansion predicate matching `expandSymRefShrStep` (rewriting only `.projLoans σ _ _`
    and `.symProj σ _ _ true`, leaving `.borrowShr`, `.loanShr`, `.borrowMut`, `.loanMut`,
    `.projBorrows`, and non-`σ` entries untouched). -/
def isExpandSymRefShrTarget (σ : SymId) : AbsProjEntry → Bool
  | .projLoans σ' _ _ => σ' == σ
  | .symProj σ' _ _ true => σ' == σ
  | _ => false

theorem expandSymRefShrInEntries_eq_flatMap_ite
    (σ σ_in : SymId) (ρ : RegionVar) (innerTy : SymTy) (es : List AbsProjEntry) :
    expandSymRefShrInEntries σ σ_in ρ innerTy es =
      es.flatMap fun e =>
        if isExpandSymRefShrTarget σ e then expandSymRefShrStep σ σ_in ρ innerTy e else [e] := by
  rw [expandSymRefShrInEntries_eq_flatMap]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, ih]
    refine congrArg (· ++ _) ?_
    cases e with
    | projLoans σ' ty_e R =>
      dsimp only [isExpandSymRefShrTarget, expandSymRefShrStep]
      by_cases h : (σ' == σ) = true <;> simp [h]
    | symProj σ' ty_e R b =>
      cases b <;> dsimp only [isExpandSymRefShrTarget, expandSymRefShrStep]
      · rfl
      · by_cases h : (σ' == σ) = true <;> simp [h]
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | projBorrows _ _ _ => rfl

/-- Fraction list transformer accompanying `expandSymRefShrInEntries`, assigning `.none` to each
    rewritten `.projLoans` / `.symProj _ _ _ true` output and preserving every other entry's
    `AbsEntryFrac` 1-for-1 (`[P2-B106-INST-1]`). -/
def expandSymRefShrEntriesF (σ σ_in : SymId) (ρ : RegionVar) (innerTy : SymTy) :
    List AbsProjEntry → List AbsEntryFrac → List AbsEntryFrac :=
  expandProjEntriesF (isExpandSymRefShrTarget σ) (expandSymRefShrStep σ σ_in ρ innerTy)

/-- Unpack `t.replaceWithVal? Ω w = some Ω₁` when `t = .absHole aid₀ idx C` and `C ≠ .hole`. -/
theorem er_replaceWithVal?_absHole_nonHole_dest
    {Ω Ω₁ : SymState} {aid₀ : AbsId} {idx : Nat} {C : SymValCtx} {w : SymVal}
    (hne : C ≠ .hole)
    (hupd : (SymLoanTarget.absHole aid₀ idx C).replaceWithVal? Ω w = some Ω₁) :
    ∃ (A₀ : RegionAbs) (e₀ e' : AbsProjEntry),
      Ω.findAbs? aid₀ = some A₀ ∧
      A₀.entries[idx]? = some e₀ ∧
      ((∃ ℓ_b v_b C_i, e₀ = .borrowMut ℓ_b v_b ∧ C = .borrowMut ℓ_b C_i ∧ (C_i.extract? v_b).isSome = true ∧ e' = .borrowMut ℓ_b (C_i.plug w)) ∨
       (∃ ℓ_s v_s C_i, e₀ = .loanShr ℓ_s v_s ∧ C = .loanShr ℓ_s C_i ∧ (C_i.extract? v_s).isSome = true ∧ e' = .loanShr ℓ_s (C_i.plug w))) ∧
      Ω₁ = Ω.updateAbsEntries aid₀ (A₀.entries.set idx e') := by
  dsimp only [SymLoanTarget.replaceWithVal?] at hupd
  cases hfa : Ω.findAbs? aid₀ with
  | none => rw [hfa] at hupd; simp at hupd
  | some A₀ =>
    rw [hfa] at hupd; dsimp only at hupd
    cases hent : A₀.entries[idx]? with
    | none => rw [hent] at hupd; simp at hupd
    | some e₀ =>
      rw [hent] at hupd; dsimp only at hupd
      cases C with
      | hole => exact absurd rfl hne
      | borrowMut ℓ_c C_i =>
        cases e₀ <;> simp [AbsProjEntry.loanVal?, SymValCtx.extract?] at hupd
        rename_i ℓ_b v_b
        by_cases hℓ : ℓ_c = ℓ_b
        · subst hℓ; simp only [↓reduceIte, SymValCtx.plug] at hupd
          rcases hupd with ⟨hex, _, h1, rfl⟩
          cases h1
          exact ⟨A₀, _, _, rfl, hent, Or.inl ⟨ℓ_c, v_b, C_i, rfl, rfl, hex, rfl⟩, rfl⟩
        · simp [hℓ] at hupd
      | loanShr ℓ_c C_i =>
        cases e₀ <;> simp [AbsProjEntry.loanVal?, SymValCtx.extract?] at hupd
        rename_i ℓ_s v_s
        by_cases hℓ : ℓ_c = ℓ_s
        · subst hℓ; simp only [↓reduceIte, SymValCtx.plug] at hupd
          rcases hupd with ⟨hex, _, h1, rfl⟩
          cases h1
          exact ⟨A₀, _, _, rfl, hent, Or.inr ⟨ℓ_c, v_s, C_i, rfl, rfl, hex, rfl⟩, rfl⟩
        · simp [hℓ] at hupd
      | _ =>
        cases e₀ <;> simp [AbsProjEntry.loanVal?, SymValCtx.extract?] at hupd

/-- Unconditional `.borrowShr`-zip preservation across `t.replaceWithVal?` +
    `expandSymRefShrInEntries` + `pushAbs`, eliminating the false `F_abs' bid = wit.F_abs bid`
    premise of legacy `ExpandRefB3aSupply` (`[P2-B106-INST-1]`). -/
theorem expandSymRefShr_canEndFalse_borrowShr_zip
    {Ω Ω₁ : SymState} {t : SymLoanTarget} {w : SymVal}
    {σ σ_in : SymId} {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    {F_abs : AbsId → List AbsEntryFrac} {fs_new : List AbsEntryFrac}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (hnonHole : ∀ aid₀ idx C, t = .absHole aid₀ idx C → C ≠ .hole)
    (hfreshAbs : Ω.AbsIdFresh aid)
    (hupd : t.replaceWithVal? Ω w = some Ω₁) :
    let Ω_mid : SymState :=
      { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
          { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
    let Ω' := Ω_mid.pushAbs (expandRefShrAbs aid ρ σ σ_in innerTy ℓ)
    let F_abs' : AbsId → List AbsEntryFrac := fun bid =>
      if bid == aid then fs_new
      else match Ω₁.findAbs? bid with
        | some A₁ => expandSymRefShrEntriesF σ σ_in ρ innerTy A₁.entries (F_abs bid)
        | none => F_abs bid
    ∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
      ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
        (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id) := by
  intro Ω_mid Ω' F_abs'
  have hnd_eq : ∀ {X Y : RegionAbs}, X ∈ Ω.abs → Y ∈ Ω.abs → X.id = Y.id → X = Y := fun hX hY hid => by
    have hfX := abs_find_of_mem_nodup hnd hX
    have hfY := abs_find_of_mem_nodup hnd hY
    rw [hid, hfY] at hfX; exact Option.some.inj hfX.symm
  have hzip_step : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac) (ℓ₀ : LLBC.Loan) (τ₀ : SymTy) (q₀ : AbsEntryFrac),
      (.borrowShr ℓ₀ τ₀, q₀) ∈ es.zip fs →
      (.borrowShr ℓ₀ τ₀, q₀) ∈ (expandSymRefShrInEntries σ σ_in ρ innerTy es).zip
        (expandSymRefShrEntriesF σ σ_in ρ innerTy es fs) := by
    intro es fs ℓ₀ τ₀ q₀ hmem
    rw [expandSymRefShrInEntries_eq_flatMap_ite]
    dsimp only [expandSymRefShrEntriesF]
    induction es generalizing fs with
    | nil => simp at hmem
    | cons e es ih =>
      cases fs with
      | nil => simp at hmem
      | cons f fs =>
        have hlen_head :
            ((if isExpandSymRefShrTarget σ e then expandSymRefShrStep σ σ_in ρ innerTy e else [e])).length =
            ((if isExpandSymRefShrTarget σ e then (expandSymRefShrStep σ σ_in ρ innerTy e).map (fun _ => AbsEntryFrac.none) else [f])).length := by
          cases isExpandSymRefShrTarget σ e <;> simp
        simp only [List.zip_cons_cons, List.mem_cons] at hmem
        simp only [List.flatMap_cons, expandProjEntriesF]
        rw [List.zip_append hlen_head, List.mem_append]
        rcases hmem with hhd | htl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhd
          left; simp [isExpandSymRefShrTarget]
        · right; exact ih fs htl
  have habs_rel : (Ω₁.abs.map RegionAbs.id).Nodup ∧
      ∀ B₁ ∈ Ω₁.abs, ∀ B₀ ∈ Ω.abs, B₁.id = B₀.id →
        ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ B₁.entries.zip (F_abs B₁.id) := by
    cases ht : t with
    | symHole _ =>
      rw [ht] at hupd
      have habs_eq : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hupd
      refine ⟨habs_eq ▸ hnd, fun B₁ hB₁ B₀ hB₀ hid ℓ₀ τ₀ q₀ hm => ?_⟩
      rw [habs_eq] at hB₁
      have rfl_eq := hnd_eq hB₁ hB₀ hid
      subst rfl_eq; exact hm
    | absHole aid₀ idx C =>
      rw [ht] at hupd
      obtain ⟨A₀, e₀, e', hfa, hent, hcases, rfl⟩ :=
        er_replaceWithVal?_absHole_nonHole_dest (hnonHole aid₀ idx C ht) hupd
      have hnd₁ : ((Ω.updateAbsEntries aid₀ (A₀.entries.set idx e')).abs.map RegionAbs.id).Nodup := by
        rw [SymState.updateAbsEntries_eq_updateAbs,
          SymState.abs_map_id_updateAbs (f := RegionAbs.withEntries (A₀.entries.set idx e')) (fun _ _ => rfl)]
        exact hnd
      refine ⟨hnd₁, fun B₁ hB₁ B₀ hB₀ hid ℓ₀ τ₀ q₀ hzm => ?_⟩
      simp only [SymState.updateAbsEntries, List.mem_map] at hB₁
      rcases hB₁ with ⟨B_pre, hB_pre, rfl⟩
      by_cases hba : B_pre.id == aid₀
      · simp only [hba, ↓reduceIte] at hid ⊢
        have hEq0 := hnd_eq hB_pre hB₀ hid
        subst hEq0
        have hEqA : B_pre = A₀ := Option.some.inj ((abs_find_of_mem_nodup hnd hB_pre).symm.trans (eq_of_beq hba ▸ hfa))
        subst hEqA
        rw [List.mem_iff_getElem] at hzm ⊢
        rcases hzm with ⟨k, hk, hget⟩
        simp only [List.length_zip] at hk
        refine ⟨k, by simp [List.length_zip, List.length_set]; exact hk, ?_⟩
        simp only [List.getElem_zip] at hget ⊢
        have hne_k : idx ≠ k := fun hEqK => by
          subst hEqK
          have hk_lt : idx < B_pre.entries.length := Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
          have hek : B_pre.entries[idx] = e₀ := by
            have h1 : B_pre.entries[idx]? = some B_pre.entries[idx] := List.getElem?_eq_getElem hk_lt
            exact Option.some.inj (h1.symm.trans hent)
          rw [hek] at hget
          rcases hcases with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> cases (Prod.mk.inj hget).1
        rw [List.getElem_set_ne hne_k]; exact hget
      · simp only [hba, Bool.false_eq_true, ↓reduceIte] at hid ⊢
        have hEq0 := hnd_eq hB_pre hB₀ hid
        subst hEq0; exact hzm
  intro B hB B₀ hB₀ hid hce ℓ₀ τ₀ q₀ hzm
  simp only [Ω', SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
  rcases hB with hB_mid | rfl
  · simp only [Ω_mid, List.mem_map] at hB_mid
    rcases hB_mid with ⟨B₁, hB₁, rfl⟩
    have hne_aid : B₁.id ≠ aid := fun hEq => hfreshAbs ⟨B₀, hB₀, hid.symm.trans hEq⟩
    have hfa₁ : Ω₁.findAbs? B₁.id = some B₁ := abs_find_of_mem_nodup habs_rel.1 hB₁
    dsimp only [F_abs']
    simp only [beq_false_of_ne hne_aid, Bool.false_eq_true, ↓reduceIte, hfa₁]
    exact hzip_step B₁.entries (F_abs B₁.id) ℓ₀ τ₀ q₀ (habs_rel.2 B₁ hB₁ B₀ hB₀ hid ℓ₀ τ₀ q₀ hzm)
  · simp [expandRefShrAbs] at hce

/-- Extract both `SymStateContainsEnvSymBTy` and `SymStateHasSymBTy` from `t.read? Ω = some (.symB σ τ)`. -/
theorem er_symStateSymBTy_of_target_read?
    {Ω : SymState} {t : SymLoanTarget} {σ : SymId} {τ : SymTy}
    (hlook : t.read? Ω = some (.symB σ τ)) :
    SymStateContainsEnvSymBTy Ω σ τ ∧ SymStateHasSymBTy Ω σ τ := by
  cases t with
  | symHole h =>
    cases h with
    | localHole x C =>
      simp only [SymLoanTarget.read?, SymHole.read?] at hlook
      cases hx : Ω.getLocal? x <;> simp [hx] at hlook
      rename_i sl; cases sl <;> simp at hlook; rename_i v_root
      rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook
      exact ⟨Or.inl ⟨x, _, hx, symValContainsSymBTy_plug_hole σ τ C⟩,
        Or.inl ⟨x, _, hx, symValContainsSymBTy_plug_hole σ τ C⟩⟩
    | anonHole u C =>
      simp only [SymLoanTarget.read?, SymHole.read?] at hlook
      cases hu : Ω.getAnon? u <;> simp [hu] at hlook
      rename_i v_root
      rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook
      exact ⟨Or.inr (Or.inl ⟨u, _, hu, symValContainsSymBTy_plug_hole σ τ C⟩),
        Or.inr (Or.inl ⟨u, _, hu, symValContainsSymBTy_plug_hole σ τ C⟩)⟩
  | absHole aid₀ idx C =>
    dsimp only [SymLoanTarget.read?] at hlook
    cases hfa : Ω.findAbs? aid₀ with
    | none => rw [hfa] at hlook; simp at hlook
    | some A =>
      rw [hfa] at hlook; dsimp only at hlook; have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hfa
      cases he : A.entries[idx]? with
      | none => rw [he] at hlook; simp at hlook
      | some ent =>
        rw [he] at hlook; dsimp only at hlook; have hent_mem := List.mem_of_getElem? he
        cases ent with
        | loanMut _ _ =>
          dsimp only [AbsProjEntry.loanVal?] at hlook; cases C <;> simp [SymValCtx.extract?] at hlook
        | borrowMut ℓ_b v_b =>
          dsimp only [AbsProjEntry.loanVal?] at hlook
          cases C with
          | borrowMut ℓ_c C_i =>
            simp only [Option.bind_some, SymValCtx.extract?] at hlook
            split at hlook <;> try simp at hlook
            rw [SymValCtx.extract?_eq_some_iff] at hlook
            have hplug : symValContainsSymBTy σ τ v_b := hlook ▸ symValContainsSymBTy_plug_hole σ τ C_i
            exact ⟨Or.inr (Or.inr ⟨A, hA, Or.inl ⟨ℓ_b, v_b, hent_mem, hplug⟩⟩),
              Or.inr (Or.inr ⟨A, hA, _, hent_mem, Or.inl ⟨ℓ_b, v_b, rfl, hplug⟩⟩)⟩
          | _ => simp [SymValCtx.extract?] at hlook
        | loanShr ℓ_s snap =>
          dsimp only [AbsProjEntry.loanVal?] at hlook
          cases C with
          | loanShr ℓ_c C_i =>
            simp only [Option.bind_some, SymValCtx.extract?] at hlook
            split at hlook <;> try simp at hlook
            rw [SymValCtx.extract?_eq_some_iff] at hlook
            have hplug : symValContainsSymBTy σ τ snap := hlook ▸ symValContainsSymBTy_plug_hole σ τ C_i
            exact ⟨Or.inr (Or.inr ⟨A, hA, Or.inr ⟨ℓ_s, snap, hent_mem, hplug⟩⟩),
              Or.inr (Or.inr ⟨A, hA, _, hent_mem, Or.inr ⟨ℓ_s, snap, rfl, hplug⟩⟩)⟩
          | _ => simp [SymValCtx.extract?] at hlook
        | borrowShr _ _ =>
          dsimp only [AbsProjEntry.loanVal?] at hlook
          cases C <;> simp [SymValCtx.extract?] at hlook
        | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
          simp [AbsProjEntry.loanVal?] at hlook

/-- `ProjSlotTyCoherent` preservation across `expandSymRefShr` (unconditional — requires zero
    extra type premise on `halign`!). -/
theorem projSlotTyCoherent_expandSymRefShr
    {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ σ_in : SymId}
    {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (hcoh : ProjSlotTyCoherent Ω)
    (hlook : t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared)))
    (hnonHole : ∀ aid₀ idx C, t = .absHole aid₀ idx C → C ≠ .hole)
    (hfreshSym : Ω.SymFresh σ_in)
    (hupd : t.replaceWithVal? Ω (.borrowShr ℓ innerTy) = some Ω₁) :
    let Ω_mid : SymState :=
      { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
          { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
    ProjSlotTyCoherent (Ω_mid.pushAbs (expandRefShrAbs aid ρ σ σ_in innerTy ℓ)) := by
  intro Ω_mid
  let Ω' := Ω_mid.pushAbs (expandRefShrAbs aid ρ σ σ_in innerTy ℓ)
  have hhas_orig := (er_symStateSymBTy_of_target_read? hlook).2
  have hnotB : ∀ s τ, ¬ symValContainsSymBTy s τ (.borrowShr ℓ innerTy) := fun _ _ h => by cases h
  have hhas_sub : ∀ s τ, SymStateHasSymBTy Ω₁ s τ → SymStateHasSymBTy Ω s τ := fun s τ hb => by
    cases ht : t with
    | symHole sh =>
      rw [ht] at hlook hupd
      cases sh with
      | localHole x C =>
        simp only [SymLoanTarget.read?, SymHole.read?, SymLoanTarget.replaceWithVal?, SymHole.write?] at hlook hupd
        cases hx : Ω.getLocal? x <;> simp [hx] at hlook hupd
        rename_i sl; cases sl <;> simp at hlook hupd; rename_i v_root
        rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook
        rcases hupd with ⟨_, rfl⟩
        rcases hb with ⟨y, vy, hy, hvy⟩ | han | habs
        · by_cases hyx : y = x
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
            subst hy; exact Or.inl ⟨y, _, hx, symValContainsSymBTy_plug_replace s τ _ _ (hnotB s τ) C hvy⟩
          · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy
            exact Or.inl ⟨y, vy, hy, hvy⟩
        · exact Or.inr (Or.inl han)
        · exact Or.inr (Or.inr habs)
      | anonHole u C =>
        simp only [SymLoanTarget.read?, SymHole.read?, SymLoanTarget.replaceWithVal?, SymHole.write?] at hlook hupd
        cases hu : Ω.getAnon? u <;> simp [hu] at hlook hupd
        rename_i v_root
        rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook
        rcases hupd with ⟨_, rfl⟩
        rcases hb with hloc | ⟨u', vu', hu', hvu⟩ | habs
        · exact Or.inl hloc
        · by_cases huu : u' = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'
            subst hu'; exact Or.inr (Or.inl ⟨u', _, hu, symValContainsSymBTy_plug_replace s τ _ _ (hnotB s τ) C hvu⟩)
          · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'
            exact Or.inr (Or.inl ⟨u', vu', hu', hvu⟩)
        · exact Or.inr (Or.inr habs)
    | absHole aid₀ idx C =>
      rw [ht] at hupd
      obtain ⟨A₀, e₀, e', hfa, hent, hcases, rfl⟩ :=
        er_replaceWithVal?_absHole_nonHole_dest (hnonHole aid₀ idx C ht) hupd
      rcases hb with hloc | han | ⟨B₁, hB₁, eb, heb, hsub⟩
      · exact Or.inl hloc
      · exact Or.inr (Or.inl han)
      · simp only [SymState.updateAbsEntries, List.mem_map] at hB₁
        rcases hB₁ with ⟨B₀, hB₀, rfl⟩
        by_cases hba : B₀.id == aid₀
        · simp only [hba, ↓reduceIte] at heb
          have hEqA : B₀ = A₀ := Option.some.inj ((abs_find_of_mem_nodup hnd hB₀).symm.trans (eq_of_beq hba ▸ hfa))
          subst hEqA
          rcases List.mem_or_eq_of_mem_set heb with heb₀ | rfl
          · exact Or.inr (Or.inr ⟨B₀, hB₀, eb, heb₀, hsub⟩)
          · have he₀_mem : e₀ ∈ B₀.entries := List.mem_of_getElem? hent
            rcases hcases with ⟨ℓ_b, v_b, C_i, rfl, _, hex, rfl⟩ | ⟨ℓ_s, v_s, C_i, rfl, _, hex, rfl⟩
            · obtain ⟨v_old, hv_old⟩ := Option.isSome_iff_exists.mp hex
              rw [SymValCtx.extract?_eq_some_iff] at hv_old; subst hv_old
              rcases hsub with ⟨_, _, hh, hvy⟩ | ⟨_, _, hh, _⟩
              · cases hh; exact Or.inr (Or.inr ⟨B₀, hB₀, _, he₀_mem,
                  Or.inl ⟨ℓ_b, _, rfl, symValContainsSymBTy_plug_replace s τ _ _ (hnotB s τ) C_i hvy⟩⟩)
              · cases hh
            · obtain ⟨v_old, hv_old⟩ := Option.isSome_iff_exists.mp hex
              rw [SymValCtx.extract?_eq_some_iff] at hv_old; subst hv_old
              rcases hsub with ⟨_, _, hh, _⟩ | ⟨_, _, hh, hvy⟩
              · cases hh
              · cases hh; exact Or.inr (Or.inr ⟨B₀, hB₀, _, he₀_mem,
                  Or.inr ⟨ℓ_s, _, rfl, symValContainsSymBTy_plug_replace s τ _ _ (hnotB s τ) C_i hvy⟩⟩)
        · simp only [hba, Bool.false_eq_true, ↓reduceIte] at heb
          exact Or.inr (Or.inr ⟨B₀, hB₀, eb, heb, hsub⟩)
  have habs_entry_orig : ∀ B₁ ∈ Ω₁.abs, ∀ e ∈ B₁.entries, (∀ ℓ_m v_m, e ≠ .borrowMut ℓ_m v_m) →
      (∀ ℓ_s v_s, e ≠ .loanShr ℓ_s v_s) → ∃ B₀ ∈ Ω.abs, e ∈ B₀.entries := by
    intro B₁ hB₁ e he hnm hns
    cases ht : t with
    | symHole _ => rw [ht] at hupd; rw [SymHole.write?_abs_eq hupd] at hB₁; exact ⟨B₁, hB₁, he⟩
    | absHole aid₀ idx C =>
      rw [ht] at hupd
      obtain ⟨A₀, e₀, e', hfa, _, hcases, rfl⟩ :=
        er_replaceWithVal?_absHole_nonHole_dest (hnonHole aid₀ idx C ht) hupd
      simp only [SymState.updateAbsEntries, List.mem_map] at hB₁
      rcases hB₁ with ⟨B₀, hB₀, rfl⟩
      by_cases hba : B₀.id == aid₀
      · simp only [hba, ↓reduceIte] at he
        have hEqA : B₀ = A₀ := Option.some.inj ((abs_find_of_mem_nodup hnd hB₀).symm.trans (eq_of_beq hba ▸ hfa))
        subst hEqA
        rcases List.mem_or_eq_of_mem_set he with he₀ | rfl
        · exact ⟨B₀, hB₀, he₀⟩
        · rcases hcases with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
          · exact False.elim (hnm _ _ rfl)
          · exact False.elim (hns _ _ rfl)
      · simp only [hba, Bool.false_eq_true, ↓reduceIte] at he
        exact ⟨B₀, hB₀, he⟩
  have hstep_no_sub : ∀ e₁ e, e ∈ expandSymRefShrStep σ σ_in ρ innerTy e₁ →
      ((∃ ℓ_m v_m, e = .borrowMut ℓ_m v_m) ∨ (∃ ℓ_s v_s, e = .loanShr ℓ_s v_s)) → e = e₁ := by
    intro e₁ e hstep hml
    cases e₁ with
    | projLoans σ' ty_e R =>
      exfalso; dsimp only [expandSymRefShrStep] at hstep
      by_cases hσ : (σ' == σ) = true
      · simp only [hσ, ↓reduceIte, List.mem_append] at hstep
        rcases hstep with h1 | h2
        · split at h1 <;> simp at h1; subst h1; rcases hml with ⟨_, _, hh⟩ | ⟨_, _, hh⟩ <;> cases hh
        · split at h2 <;> simp at h2; rcases h2 with ⟨_, rfl⟩
          rcases hml with ⟨_, _, hh⟩ | ⟨_, _, hh⟩ <;> cases hh
      · simp only [hσ, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hstep; subst hstep
        rcases hml with ⟨_, _, hh⟩ | ⟨_, _, hh⟩ <;> cases hh
    | symProj σ' ty_e R b =>
      exfalso; cases b <;> dsimp only [expandSymRefShrStep] at hstep
      · simp only [List.mem_singleton] at hstep; subst hstep; rcases hml with ⟨_, _, hh⟩ | ⟨_, _, hh⟩ <;> cases hh
      · by_cases hσ : (σ' == σ) = true
        · simp only [hσ, ↓reduceIte, List.mem_append] at hstep
          rcases hstep with h1 | h2
          · split at h1 <;> simp at h1; subst h1; rcases hml with ⟨_, _, hh⟩ | ⟨_, _, hh⟩ <;> cases hh
          · split at h2 <;> simp at h2; rcases h2 with ⟨_, rfl⟩
            rcases hml with ⟨_, _, hh⟩ | ⟨_, _, hh⟩ <;> cases hh
        · simp only [hσ, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hstep; subst hstep
          rcases hml with ⟨_, _, hh⟩ | ⟨_, _, hh⟩ <;> cases hh
    | _ => simp only [expandSymRefShrStep, List.mem_singleton] at hstep; exact hstep
  have hclass : ∀ s r τ, SymStateProjTyAt Ω' s r τ → (s = σ_in ∧ τ = innerTy) ∨ SymStateProjTyAt Ω s r τ := by
    intro s r τ hp
    rcases hp with ⟨B, hB, e, he, hm⟩ | ⟨hb, hreg⟩
    · simp only [Ω', SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB_mid | rfl
      · simp only [Ω_mid, List.mem_map] at hB_mid
        rcases hB_mid with ⟨B₁, hB₁, rfl⟩
        rw [expandSymRefShrInEntries_eq_flatMap, List.mem_flatMap] at he
        rcases he with ⟨e₁, he₁, hstep⟩
        cases e₁ with
        | projLoans σ' ty_e R =>
          dsimp only [expandSymRefShrStep] at hstep
          by_cases hσ : (σ' == σ) = true
          · simp only [hσ, ↓reduceIte, List.mem_append] at hstep
            have hEqσ : σ' = σ := eq_of_beq hσ; subst hEqσ
            obtain ⟨B₀, hB₀, he₀⟩ := habs_entry_orig B₁ hB₁ _ he₁ (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            rcases hstep with hout | hin
            · split at hout <;> simp at hout
              rename_i hcr; subst hout
              rcases hm with ⟨rfl, hr, rfl⟩
              rw [List.mem_singleton] at hr; subst hr
              exact Or.inr (Or.inl ⟨B₀, hB₀, _, he₀, rfl, List.contains_iff_mem.mp hcr, rfl⟩)
            · split at hin <;> simp at hin
              rcases hin with ⟨_, rfl⟩
              rcases hm with ⟨rfl, _, rfl⟩
              exact Or.inl ⟨rfl, rfl⟩
          · simp only [hσ, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hstep; subst hstep
            obtain ⟨B₀, hB₀, he₀⟩ := habs_entry_orig B₁ hB₁ _ he₁ (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            exact Or.inr (Or.inl ⟨B₀, hB₀, _, he₀, hm⟩)
        | symProj σ' ty_e R b =>
          cases b with
          | false =>
            simp only [expandSymRefShrStep, List.mem_singleton] at hstep; subst hstep
            obtain ⟨B₀, hB₀, he₀⟩ := habs_entry_orig B₁ hB₁ _ he₁ (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            exact Or.inr (Or.inl ⟨B₀, hB₀, _, he₀, hm⟩)
          | true =>
            dsimp only [expandSymRefShrStep] at hstep
            by_cases hσ : (σ' == σ) = true
            · simp only [hσ, ↓reduceIte, List.mem_append] at hstep
              have hEqσ : σ' = σ := eq_of_beq hσ; subst hEqσ
              obtain ⟨B₀, hB₀, he₀⟩ := habs_entry_orig B₁ hB₁ _ he₁ (fun _ _ h => by cases h) (fun _ _ h => by cases h)
              rcases hstep with hout | hin
              · split at hout <;> simp at hout
                rename_i hcr; subst hout
                rcases hm with ⟨rfl, hr, rfl⟩
                rw [List.mem_singleton] at hr; subst hr
                exact Or.inr (Or.inl ⟨B₀, hB₀, _, he₀, rfl, List.contains_iff_mem.mp hcr, rfl⟩)
              · split at hin <;> simp at hin
                rcases hin with ⟨_, rfl⟩
                rcases hm with ⟨rfl, _, rfl⟩
                exact Or.inl ⟨rfl, rfl⟩
            · simp only [hσ, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hstep; subst hstep
              obtain ⟨B₀, hB₀, he₀⟩ := habs_entry_orig B₁ hB₁ _ he₁ (fun _ _ h => by cases h) (fun _ _ h => by cases h)
              exact Or.inr (Or.inl ⟨B₀, hB₀, _, he₀, hm⟩)
        | projBorrows _ _ _ =>
          simp only [expandSymRefShrStep, List.mem_singleton] at hstep; subst hstep
          obtain ⟨B₀, hB₀, he₀⟩ := habs_entry_orig B₁ hB₁ _ he₁ (fun _ _ h => by cases h) (fun _ _ h => by cases h)
          exact Or.inr (Or.inl ⟨B₀, hB₀, _, he₀, hm⟩)
        | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
          simp only [expandSymRefShrStep, List.mem_singleton] at hstep; subst hstep
          cases hm
      · simp only [expandRefShrAbs, List.mem_cons, List.not_mem_nil, _root_.or_false] at he
        rcases he with rfl | rfl
        · rcases hm with ⟨rfl, hr, rfl⟩
          rw [List.mem_singleton] at hr; subst hr
          exact Or.inr (Or.inr ⟨hhas_orig, by simp [SymTy.containsRegion, SymTy.allRegions]⟩)
        · cases hm
    · rcases hb with hloc | han | ⟨B, hB, e, he, hsub⟩
      · exact Or.inr (Or.inr ⟨hhas_sub s τ (Or.inl hloc), hreg⟩)
      · exact Or.inr (Or.inr ⟨hhas_sub s τ (Or.inr (Or.inl han)), hreg⟩)
      · simp only [Ω', SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB_mid | rfl
        · simp only [Ω_mid, List.mem_map] at hB_mid
          rcases hB_mid with ⟨B₁, hB₁, rfl⟩
          rw [expandSymRefShrInEntries_eq_flatMap, List.mem_flatMap] at he
          rcases he with ⟨e₁, he₁, hstep⟩
          have he_eq : e = e₁ := hstep_no_sub e₁ e hstep (by
            rcases hsub with ⟨ℓ_m, v_m, rfl, _⟩ | ⟨ℓ_s, v_s, rfl, _⟩
            · exact Or.inl ⟨ℓ_m, v_m, rfl⟩
            · exact Or.inr ⟨ℓ_s, v_s, rfl⟩)
          subst he_eq
          exact Or.inr (Or.inr ⟨hhas_sub s τ (Or.inr (Or.inr ⟨B₁, hB₁, e, he₁, hsub⟩)), hreg⟩)
        · simp only [expandRefShrAbs, List.mem_cons, List.not_mem_nil, _root_.or_false] at he
          rcases he with rfl | rfl
          · rcases hsub with ⟨_, _, hh, _⟩ | ⟨_, _, hh, _⟩ <;> cases hh
          · rcases hsub with ⟨_, _, hh, _⟩ | ⟨_, _, hh, hvy⟩
            · cases hh
            · cases hh
              dsimp only [SymVal.mkSym] at hvy
              split at hvy
              · cases hvy; exact Or.inl ⟨rfl, rfl⟩
              · cases hvy
  have hnot_fresh_proj : ∀ r τ, ¬ SymStateProjTyAt Ω σ_in r τ := fun r τ hp => by
    apply hfreshSym
    rcases hp with ⟨A, hA, e, he, hm⟩ | ⟨hb, _⟩
    · refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
      cases e with
      | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
        rcases hm with ⟨rfl, _⟩; simp [AbsProjEntry.containsSym]
      | _ => cases hm
    · have hcontB : ∀ {v : SymVal} {τ₀ : SymTy}, symValContainsSymBTy σ_in τ₀ v → v.containsSym σ_in = true := by
        intro v τ₀ h; induction h <;> simp_all [SymVal.containsSym]
        all_goals exact ⟨_, ‹_›, ‹_›⟩
      rcases hb with ⟨x, vx, hx, hv⟩ | ⟨u, vu, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩
      · exact Or.inl ⟨x, vx, hx, hcontB hv⟩
      · exact Or.inr (Or.inl ⟨u, vu, hu, hcontB hv⟩)
      · refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
        rcases hsub with ⟨_, _, rfl, hv⟩ | ⟨_, _, rfl, hv⟩ <;> simpa [AbsProjEntry.containsSym] using hcontB hv
  intro s r τ₁ τ₂ h1 h2 heq
  rcases hclass s r τ₁ h1 with ⟨rfl, rfl⟩ | ho1
  · rcases hclass _ r τ₂ h2 with ⟨_, rfl⟩ | ho2
    · rfl
    · exact False.elim (hnot_fresh_proj r τ₂ ho2)
  · rcases hclass s r τ₂ h2 with ⟨rfl, rfl⟩ | ho2
    · exact False.elim (hnot_fresh_proj r τ₁ ho1)
    · exact hcoh _ r τ₁ τ₂ ho1 ho2 heq

/-- Extract `(a_ref, e, ℓ_old, v_in)` from Phase-2 `SymEnvCoherence` for `expandSymRefMut`
    (given `hnoRes : ∀ e, wit.Γ_symB.get? σ = some e → e.valSym.hasResBorrow = false`). -/
theorem er_symB_mut_entry_extract
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (hstWf : CharonExpandRefStaticWf sc)
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    {h : SymHole} {σ : SymId} {ρ : RegionVar} {innerTy : SymTy}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
    (hnoRes : ∀ e, wit.Γ_symB.get? σ = some e → e.valSym.hasResBorrow = false) :
    ∃ (a_ref : sc.ctx.carrier (.ref ρ innerTy .Mut))
      (e : SymBValEntry) (ℓ_old : LLBC.Loan) (v_in : SymVal),
      Ω.containsSymB σ ∧
      env_exec.vals σ (.ref ρ innerTy .Mut) = some a_ref ∧
      wit.Γ_symB.get? σ = some e ∧
      e.origTy = .ref ρ innerTy .Mut ∧
      e.valSym = .borrowMut ℓ_old v_in ∧
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v_in innerTy
        (cast (sc.ctx.carrier_ref ρ innerTy .Mut) a_ref) := by
  have hhas : SymStateContainsEnvSymBTy Ω σ (.ref ρ innerTy .Mut) :=
    SymHole.read?_symB_containsSymBTy hlook
  have hcont : Ω.containsSymB σ := os_symStateContainsSymB_of_containsEnvSymBTy hhas
  rcases hcoh.symBCoherent σ (.ref ρ innerTy .Mut) hhas with
    ⟨e, a_ref, heq_c, hget, horig, hval, heval⟩ |
    ⟨_, _, _, _, _, _, hτ, _⟩
  · have hnr := hnoRes e hget
    rcases e with ⟨valSym, origTy, fracMap, noSymB, noLoans, canMove, inner⟩
    dsimp only at horig heq_c heval hnr
    subst horig
    have heval' : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB valSym (.ref ρ innerTy .Mut) a_ref := heval
    cases valSym with
    | borrowMut ℓ_old v_in =>
      refine ⟨a_ref, _, ℓ_old, v_in, hcont, hval, hget, rfl, rfl, ?_⟩
      cases heval' with
      | borrowMut hev_in =>
        simpa [cast_cast] using hev_in
    | borrowRes _ _ =>
      simp [SymVal.hasResBorrow] at hnr
    | symB _ _ =>
      simp [SymVal.hasNoSymB] at noSymB
    | loanShr _ _ | loanMut _ _ =>
      simp [SymVal.hasLoans] at noLoans
    | sym σ_p τ_p =>
      cases heval' with
      | sym _ heq_reg _ =>
        exfalso
        rcases hcoh.symBPlainSymCoherent σ ⟨_, _, fracMap, noSymB, noLoans, canMove, inner⟩
            σ_p τ_p hcont hget (Or.inl .sym) with
          ⟨H, hres, _⟩ | ⟨el, _, _, _, _, _, _, rfl, _⟩
        · rw [hstWf.hEraseRes heq_reg, er_resolve?_ref_none] at hres
          cases hres
        · simp [SymTy.eqUpToErasedRegions, SymTy.eraseAllRegions, SymTy.substRegion] at heq_reg
    | _ => cases heval'
  · cases hτ

/-- Extract `(a_ref, e, ℓ_old, ty_b, e_pin)` from Phase-2 `SymEnvCoherence` + `AllShrRefLoansPinned`
    for `expandSymRefShr`. -/
theorem er_symB_shr_entry_extract
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (hstWf : CharonExpandRefStaticWf sc)
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    {t : SymLoanTarget} {σ : SymId} {ρ : RegionVar} {innerTy : SymTy}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hpinAll : AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L
      (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (hlook : t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared))) :
    ∃ (a_ref : sc.ctx.carrier (.ref ρ innerTy .Shared))
      (e : SymBValEntry) (ℓ_old : LLBC.Loan) (ty_b : SymTy)
      (e_pin : ShrLoanPinEntry T GF Eff pc),
      Ω.containsSymB σ ∧
      env_exec.vals σ (.ref ρ innerTy .Shared) = some a_ref ∧
      wit.Γ_symB.get? σ = some e ∧
      e.origTy = .ref ρ innerTy .Shared ∧
      e.valSym = .borrowShr ℓ_old ty_b ∧
      wit.S.get? (wit.L ℓ_old) = some e_pin := by
  have hhas := (er_symStateSymBTy_of_target_read? hlook).1
  have hcont : Ω.containsSymB σ := os_symStateContainsSymB_of_containsEnvSymBTy hhas
  rcases hcoh.symBCoherent σ (.ref ρ innerTy .Shared) hhas with
    ⟨e, a_ref, heq_c, hget, horig, hval, heval⟩ |
    ⟨_, _, _, _, _, _, hτ, _⟩
  · rcases e with ⟨valSym, origTy, fracMap, noSymB, noLoans, canMove, inner⟩
    dsimp only at horig heq_c heval
    subst horig
    have heval' : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB valSym (.ref ρ innerTy .Shared) a_ref := heval
    cases valSym with
    | borrowShr ℓ_old ty_b =>
      have hpin_pair :=
        hpinAll.2.2.2.1 σ ⟨_, _, fracMap, noSymB, noLoans, canMove, inner⟩ (Or.inl hcont) hget
      have hpin_some : (wit.S.get? (wit.L ℓ_old)).isSome = true :=
        hpin_pair.1 ℓ_old (by simp [SymVal.containsBorrowShrRes])
      obtain ⟨e_pin, hpin⟩ := Option.isSome_iff_exists.mp hpin_some
      exact ⟨a_ref, _, ℓ_old, ty_b, e_pin, hcont, hval, hget, rfl, rfl, hpin⟩
    | symB _ _ =>
      simp [SymVal.hasNoSymB] at noSymB
    | loanShr _ _ | loanMut _ _ =>
      simp [SymVal.hasLoans] at noLoans
    | sym σ_p τ_p =>
      cases heval' with
      | sym _ heq_reg _ =>
        exfalso
        rcases hcoh.symBPlainSymCoherent σ ⟨_, _, fracMap, noSymB, noLoans, canMove, inner⟩
            σ_p τ_p hcont hget (Or.inl .sym) with
          ⟨H, hres, _⟩ | ⟨el, _, _, _, _, _, _, rfl, _⟩
        · rw [hstWf.hEraseRes heq_reg, er_resolve?_ref_none] at hres
          cases hres
        · simp [SymTy.eqUpToErasedRegions, SymTy.eraseAllRegions, SymTy.substRegion] at heq_reg
    | _ => cases heval'
  · cases hτ

/-- Infinite-fibers invariant on `L : LLBC.Loan → LLBC.Loan` (`[66423a45 P1-5B]`): every physical
    loan `ℓ_p` has an unallocated symbolic preimage outside any finite `avoid` list, enabling
    ghost loan evacuation without modifying `L` (`L' = wit.L` on all `ℓ₀ ≠ ℓ`). -/
def LoanMapInfiniteFibers (L : LLBC.Loan → LLBC.Loan) : Prop :=
  ∀ (ℓ_p : LLBC.Loan) (avoid : List LLBC.Loan),
    ∃ ℓ_g : LLBC.Loan, ℓ_g ∉ avoid ∧ L ℓ_g = ℓ_p

theorem loanMapInfiniteFibers_update {L : LLBC.Loan → LLBC.Loan}
    (hinf : LoanMapInfiniteFibers L) (ℓ ℓ_p_new : LLBC.Loan) :
    LoanMapInfiniteFibers (fun ℓ₀ => if ℓ₀ == ℓ then ℓ_p_new else L ℓ₀) := by
  intro ℓ_p avoid
  obtain ⟨ℓ_g, hnin, hL⟩ := hinf ℓ_p (ℓ :: avoid)
  have hne : ℓ_g ≠ ℓ := fun h => hnin (h ▸ .head _)
  refine ⟨ℓ_g, fun hm => hnin (.tail _ hm), ?_⟩
  simp [beq_false_of_ne hne, hL]

/-- Post-`#48` `CallShrWandsBag.symBFreeCoherent` (`OwnStatePlaceAndAnon.lean:2506` with the
    stale `bag.subpins = [] ∧` conjunct dropped, as queued for the consolidated `StateOwn` delta). -/
def symBFreeCoherentPost48 {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (Γ_symB Γ_symB_free : SymBValEnv) (bag : CallShrWandsBag T GF Eff pc S L γt) : Prop :=
  (bag.subpins.map (·.σ)).Nodup ∧
  ∀ σ : SymId,
    ((∀ s ∈ bag.subpins, s.σ ≠ σ) → Γ_symB_free.get? σ = Γ_symB.get? σ) ∧
    (∀ s ∈ bag.subpins, s.σ = σ →
      Γ_symB.get? σ = some s.e_full ∧ Γ_symB_free.get? σ = some s.e_half)

theorem symBFreeCoherentPost48_of_symBFreeCoherent
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Γ_symB Γ_symB_free : SymBValEnv} {bag : CallShrWandsBag T GF Eff pc S L γt}
    (h : CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free bag) :
    symBFreeCoherentPost48 Γ_symB Γ_symB_free bag :=
  h.2

/-- Construct the `SubpinShrParkEntry` across `expandSymRefShr` (`OwnValLoanFrac_expandSymRefShr_subpin`). -/
noncomputable def er_mkSubpinShrParkEntry
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (σ : SymId) (ℓ_phys_sub ℓ_old_phys : LLBC.Loan) (q_old : Qp)
    (pin_old : ShrLoanPinEntry T GF Eff pc)
    (e_full e_half : SymBValEntry)
    (valLlbc : LLBCVal) (ownsSnap : Bool) :
    let tok := subpinShrTok pin_old q_old.half ℓ_old_phys
    let hfrac := subpinShrTok_fractional pin_old q_old.half ℓ_old_phys
    let S' := S.insertCompound ℓ_phys_sub valLlbc ownsSnap tok hfrac
    SubpinShrParkEntry T GF Eff pc S' γt :=
  let tok := subpinShrTok pin_old q_old.half ℓ_old_phys
  let hfrac := subpinShrTok_fractional pin_old q_old.half ℓ_old_phys
  { σ          := σ
    ℓ_phys_sub := ℓ_phys_sub
    ℓ_old_phys := ℓ_old_phys
    q_old      := q_old.half
    pin_old    := pin_old
    e_full     := e_full
    e_half     := e_half
    pin_sub    := .compound valLlbc ownsSnap tok hfrac
    hpin_sub   := ShrLoanPin.get?_insertCompound_self S ℓ_phys_sub valLlbc ownsSnap tok hfrac
    hrecombine := by
      dsimp only [ShrLoanPinEntry.tokOf, tok, subpinShrTok]
      rw [Qp.one_mul] }

theorem symBFreeCoherentPost48_pushSubpin
    {S : ShrLoanPin T GF Eff pc} {L' : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Γ_symB Γ_symB_free : SymBValEnv}
    (σ : SymId) (ℓ_phys_sub ℓ_old_phys : LLBC.Loan) (q_old : Qp)
    (pin_old : ShrLoanPinEntry T GF Eff pc) (e_full e_half : SymBValEntry)
    (valLlbc : LLBCVal) (ownsSnap : Bool)
    (hfresh_phys : S.get? ℓ_phys_sub = none)
    (subpins_prev : List (SubpinShrParkEntry T GF Eff pc S γt))
    (hcoh_prev : (subpins_prev.map (·.σ)).Nodup ∧
      ∀ σ₀ : SymId,
        ((∀ s ∈ subpins_prev, s.σ ≠ σ₀) → Γ_symB_free.get? σ₀ = Γ_symB.get? σ₀) ∧
        (∀ s ∈ subpins_prev, s.σ = σ₀ →
          Γ_symB.get? σ₀ = some s.e_full ∧ Γ_symB_free.get? σ₀ = some s.e_half))
    (hnot_sub : ∀ s ∈ subpins_prev, s.σ ≠ σ)
    {σ_in : SymId} (hne_in : σ_in ≠ σ) (hnot_sub_in : ∀ s ∈ subpins_prev, s.σ ≠ σ_in)
    (e_in? : Option SymBValEntry) :
    let tok := subpinShrTok pin_old q_old.half ℓ_old_phys
    let hfrac := subpinShrTok_fractional pin_old q_old.half ℓ_old_phys
    let S' := S.insertCompound ℓ_phys_sub valLlbc ownsSnap tok hfrac
    let park := er_mkSubpinShrParkEntry (S := S) (γt := γt)
      σ ℓ_phys_sub ℓ_old_phys q_old pin_old e_full e_half valLlbc ownsSnap
    let subpins' : List (SubpinShrParkEntry T GF Eff pc S' γt) :=
      park :: subpins_prev.map fun s =>
        { s with
          hpin_sub := by
            have hne_p : s.ℓ_phys_sub ≠ ℓ_phys_sub := fun hEq => by
              have hs := s.hpin_sub; rw [hEq, hfresh_phys] at hs; cases hs
            rw [ShrLoanPin.get?_insertCompound_ne S hne_p]; exact s.hpin_sub }
    let Γ_symB₁ := Γ_symB.insert σ e_full
    let Γ_symB_free₁ := Γ_symB_free.insert σ e_half
    let Γ_symB' := match e_in? with | some e_in => Γ_symB₁.insert σ_in e_in | none => Γ_symB₁
    let Γ_symB_free' := match e_in? with | some e_in => Γ_symB_free₁.insert σ_in e_in | none => Γ_symB_free₁
    ∀ (wands' : List (CallShrRegionWand T GF Eff pc S' L' γt))
      (relays' : List (CallRelayLedgerEntry T GF Eff pc S' L' γt))
      (addrPins' : List (LLBC.Loan × MrPlace)),
      symBFreeCoherentPost48 Γ_symB' Γ_symB_free'
        { wands := wands', subpins := subpins', relays := relays', addrPins := addrPins' } := by
  intro tok hfrac S' park subpins' Γ_symB₁ Γ_symB_free₁ Γ_symB' Γ_symB_free' wands' relays' addrPins'
  have hmap_eq : subpins'.map (·.σ) = σ :: subpins_prev.map (·.σ) := by
    dsimp only [subpins', park, er_mkSubpinShrParkEntry]
    simp [List.map_map, Function.comp_def]
  refine ⟨?_, fun σ₀ => ⟨fun hnone => ?_, fun s hs hEq => ?_⟩⟩
  · rw [hmap_eq, List.nodup_cons]
    refine ⟨fun hm => ?_, hcoh_prev.1⟩
    rcases List.mem_map.mp hm with ⟨s, hs, rfl⟩
    exact hnot_sub s hs rfl
  · have hne_σ : σ₀ ≠ σ := fun hEq => hnone park (.head _) hEq.symm
    have hprev_ne : ∀ s ∈ subpins_prev, s.σ ≠ σ₀ := fun s hs =>
      hnone { s with hpin_sub := _ } (.tail _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
    cases e_in? with
    | none =>
      dsimp only [Γ_symB', Γ_symB_free', Γ_symB₁, Γ_symB_free₁]
      rw [SymBValEnv.get?_insert_ne _ hne_σ, SymBValEnv.get?_insert_ne _ hne_σ]
      exact (hcoh_prev.2 σ₀).1 hprev_ne
    | some e_in =>
      dsimp only [Γ_symB', Γ_symB_free', Γ_symB₁, Γ_symB_free₁]
      by_cases hin : σ₀ = σ_in
      · subst hin; simp [SymBValEnv.get?_insert_self]
      · rw [SymBValEnv.get?_insert_ne _ hin, SymBValEnv.get?_insert_ne _ hin,
            SymBValEnv.get?_insert_ne _ hne_σ, SymBValEnv.get?_insert_ne _ hne_σ]
        exact (hcoh_prev.2 σ₀).1 hprev_ne
  · subst hEq
    rcases List.mem_cons.mp hs with rfl | htl
    · dsimp only [park, er_mkSubpinShrParkEntry]
      cases e_in? with
      | none =>
        dsimp only [Γ_symB', Γ_symB_free', Γ_symB₁, Γ_symB_free₁]
        exact ⟨SymBValEnv.get?_insert_self _ _ _, SymBValEnv.get?_insert_self _ _ _⟩
      | some e_in =>
        dsimp only [Γ_symB', Γ_symB_free', Γ_symB₁, Γ_symB_free₁]
        rw [SymBValEnv.get?_insert_ne _ hne_in.symm, SymBValEnv.get?_insert_ne _ hne_in.symm]
        exact ⟨SymBValEnv.get?_insert_self _ _ _, SymBValEnv.get?_insert_self _ _ _⟩
    · rcases List.mem_map.mp htl with ⟨s₀, hs₀, rfl⟩
      have hne_σ : s₀.σ ≠ σ := hnot_sub s₀ hs₀
      have hne_in₀ : s₀.σ ≠ σ_in := hnot_sub_in s₀ hs₀
      cases e_in? with
      | none =>
        dsimp only [Γ_symB', Γ_symB_free', Γ_symB₁, Γ_symB_free₁]
        rw [SymBValEnv.get?_insert_ne _ hne_σ, SymBValEnv.get?_insert_ne _ hne_σ]
        exact (hcoh_prev.2 s₀.σ).2 s₀ hs₀ rfl
      | some e_in =>
        dsimp only [Γ_symB', Γ_symB_free', Γ_symB₁, Γ_symB_free₁]
        rw [SymBValEnv.get?_insert_ne _ hne_in₀, SymBValEnv.get?_insert_ne _ hne_in₀,
            SymBValEnv.get?_insert_ne _ hne_σ, SymBValEnv.get?_insert_ne _ hne_σ]
        exact (hcoh_prev.2 s₀.σ).2 s₀ hs₀ rfl

end ExpandRefStaticAndPureHelpers

/-! ## Section 2: Concrete `expandSymRefMut` Building Blocks & Transport -/

section ExpandSymRefMutInst

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem er_insertVal_mintFreshLoan_comm
    {ctx : PolyTyCtx Eff krate fd} (env : SymExecEnv ctx)
    (σ : SymId) (τ : SymTy) (a : ctx.carrier τ)
    (liveLoans : List LLBC.Loan) (ℓ : LLBC.Loan) :
    (env.insertVal σ τ a).mintFreshLoan liveLoans ℓ =
      (env.mintFreshLoan liveLoans ℓ).insertVal σ τ a := by
  dsimp only [SymExecEnv.insertVal, SymExecEnv.mintFreshLoan]
  split <;> rfl

theorem er_charonStateInterpBody_extract_extPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (extPin₁ : CharonExtPinHook T GF sc) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ ⊢@{IProp GF}
      ⌜extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit (fun _ _ _ _ _ _ _ _ _ _ => True) := by
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj,
    %⟨hw, hp, hu, hsb, hqr, hls, has, hsbf, hfaf, hext⟩, Hrest⟩
  isplitr
  · ipureintro; exact hext
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; exact ⟨hw, hp, hu, hsb, hqr, hls, has, hsbf, hfaf, trivial⟩
  iexact Hrest

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
mutual
  theorem er_eraseSlotRegions_hasBorrows_false (tr : SymTraitRef) (h : tr.hasBorrows = false) :
      tr.eraseSlotRegions.hasBorrows = false := by
    cases tr with
    | clause _ | selfId => simp [SymTraitRef.eraseSlotRegions, SymTraitRef.hasBorrows]
    | parentClause b _ | itemClause b _ _ =>
      rw [SymTraitRef.hasBorrows] at h
      simpa [SymTraitRef.eraseSlotRegions, SymTraitRef.hasBorrows] using er_eraseSlotRegions_hasBorrows_false b h
    | traitImpl id rs ts cs trs =>
      rw [SymTraitRef.hasBorrows] at h
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff, List.any_eq_false, Bool.not_eq_true] at h
      rcases h with ⟨⟨rfl, hts⟩, htrs⟩
      rw [SymTraitRef.eraseSlotRegions, SymTraitRef.hasBorrows]
      simp only [List.map_nil, List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.or_eq_false_iff,
        List.any_eq_false, Bool.not_eq_true]
      refine ⟨fun ⟨t', ht'⟩ _ => ?_, fun ⟨r', hr'⟩ _ => ?_⟩
      · obtain ⟨⟨t, ht⟩, _, rfl⟩ := List.mem_map.mp ht'
        have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt id [] ts cs trs t ht
        exact er_eraseSlotTy_hasBorrows_false t (hts ⟨t, ht⟩ (List.mem_attach _ _))
      · obtain ⟨⟨r, hr⟩, _, rfl⟩ := List.mem_map.mp hr'
        have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt id [] ts cs trs r hr
        exact er_eraseSlotRegions_hasBorrows_false r (htrs ⟨r, hr⟩ (List.mem_attach _ _))
    | builtinOrAuto tid assocTys =>
      rw [SymTraitRef.hasBorrows] at h
      simp only [List.any_eq_false, Bool.not_eq_true] at h
      rw [SymTraitRef.eraseSlotRegions, SymTraitRef.hasBorrows]
      simp only [List.any_eq_false, Bool.not_eq_true]
      intro ⟨⟨a', t'⟩, hp'⟩ _
      obtain ⟨⟨⟨a, t⟩, hp⟩, _, hEq⟩ := List.mem_map.mp hp'
      cases hEq
      have h1 := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) hp
      have : sizeOf t < 1 + tid + sizeOf assocTys := by
        simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h1; exact h1
      exact er_eraseSlotTy_hasBorrows_false t (h ⟨⟨a, t⟩, hp⟩ (List.mem_attach _ _))
  termination_by sizeOf tr

  theorem er_eraseSlotTy_hasBorrows_false (t : SymTy) (h : t.hasBorrows = false) :
      t.eraseSlotTy.hasBorrows = false := by
    cases t with
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never =>
      simp [SymTy.eraseSlotTy, SymTy.hasBorrows]
    | ref _ _ _ => simp [SymTy.hasBorrows] at h
    | array e _ | slice e | box e | pattern e _ =>
      rw [SymTy.hasBorrows] at h
      simpa [SymTy.eraseSlotTy, SymTy.hasBorrows] using er_eraseSlotTy_hasBorrows_false e h
    | tuple elems =>
      rw [SymTy.hasBorrows] at h; simp only [List.any_eq_false, Bool.not_eq_true] at h
      rw [SymTy.eraseSlotTy, SymTy.hasBorrows]; simp only [List.any_eq_false, Bool.not_eq_true]
      intro ⟨e', he'⟩ _
      obtain ⟨⟨e, he⟩, _, rfl⟩ := List.mem_map.mp he'
      have := SymTy.mem_tuple_sizeOf_lt he
      exact er_eraseSlotTy_hasBorrows_false e (h ⟨e, he⟩ (List.mem_attach _ _))
    | adt id rs ts cs trs =>
      rw [SymTy.hasBorrows] at h
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff, List.any_eq_false, Bool.not_eq_true] at h
      rcases h with ⟨⟨rfl, hts⟩, htrs⟩
      rw [SymTy.eraseSlotTy, SymTy.hasBorrows]
      simp only [List.map_nil, List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.or_eq_false_iff,
        List.any_eq_false, Bool.not_eq_true]
      refine ⟨fun ⟨t', ht'⟩ _ => ?_, fun ⟨r', hr'⟩ _ => ?_⟩
      · obtain ⟨⟨t, ht⟩, _, rfl⟩ := List.mem_map.mp ht'
        have := @SymTy.mem_adt_types_sizeOf_lt id [] ts cs trs t ht
        exact er_eraseSlotTy_hasBorrows_false t (hts ⟨t, ht⟩ (List.mem_attach _ _))
      · obtain ⟨⟨r, hr⟩, _, rfl⟩ := List.mem_map.mp hr'
        have := @SymTy.mem_adt_traitRefs_sizeOf_lt id [] ts cs trs r hr
        exact er_eraseSlotRegions_hasBorrows_false r (htrs ⟨r, hr⟩ (List.mem_attach _ _))
    | traitType tr _ =>
      rw [SymTy.hasBorrows] at h
      simpa [SymTy.eraseSlotTy, SymTy.hasBorrows] using er_eraseSlotRegions_hasBorrows_false tr h
  termination_by sizeOf t
end

/-- Minimal `CharonSlotResWit` readiness at `(.proj σ ρ)` for `M49b` `expandSymRefMut`
    when `h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut))` (`innerTy.hasBorrows = false`,
    `ρ ≠ .erased`, `expandSymRefMutReady Ω σ = true`) and `e.valSym = .borrowMut ℓ_old v_in`.
    Supports both `wireOrig? = some (ρ, .ref ρ innerTy .Mut)` (arbitrary borrow-free `innerTy`) and
    `wireOrig? = none` (when `innerTy.eqUpToErasedRegions innerTy.eraseSlotTy = true`), and both
    sized/uncoerced-slice (`U = none`) and coerced-slice (`U = some N`) borrows (`0` `symTyNoSlice`). -/
def ExpandRefMutProjSlotReady
    (sc : CharonStateCtx T GF Eff pc krate fd) {γt : LLBCThreadId}
    (L : LLBC.Loan → LLBC.Loan) (slotRes : SlotResMap sc.ctx GF)
    (U : LLBC.Loan → Option Nat) (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty)
    (srWit : CharonSlotResWit sc.env sc.ctx sc.bridge L γt slotRes)
    (σ : SymId) (ρ : RegionVar) (innerTy : SymTy) (ℓ_act : LLBC.Loan) : Prop :=
  ((srWit.wireOrig? (.proj σ ρ) = none ∧ innerTy.eqUpToErasedRegions innerTy.eraseSlotTy = true) ∨
    srWit.wireOrig? (.proj σ ρ) = some (ρ, .ref ρ innerTy .Mut)) ∧
  srWit.placePin (.proj σ ρ) = [] ∧
  (∀ p_in : MrPlace, ⊢@{IProp GF} srWit.ticketOf (.proj σ ρ) 0 p_in) ∧
  ∃ H_in : HiTyRel T GF Eff pc,
    sc.env.resolve? innerTy = some H_in ∧
    ((match ovsStripPatternsCore innerTy with | .slice _ => U (L ℓ_act) = none | _ => True) →
      loanTy? (L ℓ_act) = some H_in.semInterp.resolvedTy.ty) ∧
    (∀ (ℓ_w : LLBC.Loan) (p_thin p_wide : MrPlace) (N : Nat)
       (arrMiniTy : _root_.MiniRust.Ty) (id : AllocId) (off : Offset),
      (∃ e_sl, ovsStripPatternsCore innerTy = .slice e_sl) →
      U (L ℓ_act) = some N →
      p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) →
      p_wide.aligned = p_thin.aligned →
      (∀ elemMiniTy, H_in.semInterp.resolvedTy.ty = .Slice elemMiniTy →
        arrMiniTy = .Array elemMiniTy (Int.ofNat N)) →
      LoanPlaceBounds T loanTy? -∗
      ((L ℓ_act) ↦addr p_thin) -∗
      (ℓ_w ↦addr p_wide) -∗
      place_meta T p_thin arrMiniTy id off -∗
      (⌜p_wide.aligned = true⌝ ∗ PlaceInboundsFor H_in p_wide))

/-- Concrete backward-relay entailment `LoanMutSlotPayload (.loan ℓ) innerTy a ⊢
    SlotResEntry (.proj σ ρ) innerTy.eraseSlotTy ((empty).insert (.proj σ ρ) innerTy a)`
    from `CharonSlotResWit` + persistent `LoanPlaceBounds` + `ExpandRefMutProjSlotReady`. -/
theorem er_loanMutSlotPayload_to_projSlotResEntry
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (hstWf : CharonExpandRefStaticWf sc)
    {γt : LLBCThreadId}
    {L' : LLBC.Loan → LLBC.Loan} {slotRes' : SlotResMap sc.ctx GF}
    {U' : LLBC.Loan → Option Nat} {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    (srWit : CharonSlotResWit sc.env sc.ctx sc.bridge L' γt slotRes')
    {σ : SymId} {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan}
    (hnoBor : innerTy.hasBorrows = false)
    (hready_sr : ExpandRefMutProjSlotReady sc L' slotRes' U' loanTy? srWit σ ρ innerTy ℓ)
    (a : sc.ctx.carrier innerTy)
    (_hbr : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge innerTy a) :
    LoanPlaceBounds T loanTy? -∗
    LoanMutSlotPayload sc.env sc.ctx sc.bridge L' γt slotRes' U' (.loan ℓ) innerTy a -∗
    SlotResEntry sc.env sc.ctx sc.bridge L' γt slotRes' U' (.proj σ ρ) innerTy.eraseSlotTy
      ((SlotValMap.empty sc.ctx).insert (.proj σ ρ) innerTy a) := by
  rcases hready_sr with ⟨hwOrig, hpinNil, hticket, H_in, hres_in, hloanTy_none, hslice_wide⟩
  let m := (SlotValMap.empty sc.ctx).insert (.proj σ ρ) innerTy a
  have her_idem : innerTy.eraseSlotTy = innerTy.eraseSlotTy.eraseSlotTy :=
    (oss_eraseSlotTy_idem innerTy).symm
  have hnb_er1 : innerTy.eraseSlotTy.hasBorrows = false :=
    er_eraseSlotTy_hasBorrows_false innerTy hnoBor
  have hnot_ref_er : ∀ r' inn kd, innerTy.eraseSlotTy ≠ .ref r' inn kd := fun r' inn kd hEq => by
    have hb := hnb_er1; rw [hEq] at hb; simp [SymTy.hasBorrows] at hb
  have hg_self : m.getTyped? (.proj σ ρ) innerTy = some a :=
    SlotValMap.getTyped?_insert_self (SlotValMap.empty sc.ctx) (.proj σ ρ) innerTy a
  obtain ⟨a_er, hg_er⟩ :=
    SlotValMap.getTyped?_of_eqUpToErasedRegions m (.proj σ ρ) her_idem (Or.inr hnot_ref_er) hg_self
  have ha_er_eq : a_er = cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq her_idem) a :=
    SlotValMap.getTyped?_cast_of_eraseSlotTy_eq m (.proj σ ρ) her_idem (Or.inr hnot_ref_er) hg_self hg_er
  unfold LoanMutSlotPayload; dsimp only
  split <;> rename_i hres'
  · rw [hres_in] at hres'; cases hres'
    iintro #Hlb ⟨%a_hi, %hrel_in, Hbranch⟩
    have hbr_er : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge innerTy.eraseSlotTy a_er := by
      intro H' hres''
      rw [ha_er_eq]
      exact sc.bridge.rel_eq_of_eraseSlotTy_eq hres_in hres'' her_idem a a_hi hrel_in
    ihave Hcore : ∃ (p_in : MrPlace) (v_in : LLBCVal),
        ⌜p_in.aligned = true⌝ ∗ H_in.ownHiPlace γt p_in a_hi v_in ∗ PlaceInboundsFor H_in p_in $$ [Hbranch]
    · icases Hbranch with (⟨%hU_guard, Htok⟩ | Hwide)
      · unfold hiLoanMutTok
        icases Htok with ⟨%p_in, %v_in, #Haddr, Hhi⟩
        ihave ⟨%hal, #Hinb⟩ := LoanPlaceBounds.lookup_hi (hloanTy_none hU_guard) $$ Hlb Haddr
        iexists p_in, v_in; isplitr; · { ipureintro; exact hal }; iframe Hhi Hinb
      · icases Hwide with ⟨%ℓ_w, %p_thin, %p_wide, %N, %arrMiniTy, %id, %off,
          %⟨hsl, hU_some⟩, #Hthin, #Hwide_addr, #Hpm, %⟨_, hwiden, hal_eq, harr⟩, Htok_w⟩
        icases (hiLoanMutTok_addr_agree H_in γt ℓ_w p_wide a_hi) $$ Hwide_addr Htok_w with
          ⟨%v_in, _, Hhi⟩
        ihave ⟨%hal_w, #Hinb_w⟩ :=
          hslice_wide ℓ_w p_thin p_wide N arrMiniTy id off hsl hU_some hwiden hal_eq harr $$
            Hlb Hthin Hwide_addr Hpm
        iexists p_wide, v_in; isplitr; · { ipureintro; exact hal_w }; iframe Hhi Hinb_w
    icases Hcore with ⟨%p_in, %v_in, %hal_in, Hhi, #Hinb⟩
    unfold SlotResEntry LoanMutSlotPayload; dsimp only
    iexists a_er
    isplitr; · ipureintro; exact ⟨hg_er, hbr_er⟩
    iapply (srWit.proj_equiv σ ρ innerTy.eraseSlotTy a_er).2
    unfold OwnWireSlotRes OwnWireSlotResBody
    rcases hwOrig with ⟨hwNone, heq_er_reg⟩ | hwSome
    · rw [hwNone, hpinNil]; dsimp only
      have hres_er : sc.env.resolve? innerTy.eraseSlotTy = some H_in := by
        rw [← hstWf.hEraseRes heq_er_reg]; exact hres_in
      have hnb_er : (!innerTy.eraseSlotTy.eraseSlotTy.hasBorrows) = true := by
        rw [oss_eraseSlotTy_idem innerTy, hnb_er1]; rfl
      rw [hnb_er]; simp only [↓reduceIte]
      have hres_er2 : sc.env.resolve? innerTy.eraseSlotTy.eraseSlotTy = some H_in := by
        rw [oss_eraseSlotTy_idem innerTy]; exact hres_er
      split <;> rename_i hres_chk
      · rw [hres_er2] at hres_chk; cases hres_chk
        unfold OwnWireLeafRes
        rw [hnb_er]; simp only [↓reduceIte]
        split <;> rename_i hres_chk2
        · rw [hres_er2] at hres_chk2; cases hres_chk2
          simp only [↓reduceDIte]
          iexists p_in, v_in, a_hi
          isplitr
          · ipureintro
            refine ⟨hal_in, fun _ => nofun, ?_⟩
            have hrel_er : sc.bridge.rel innerTy.eraseSlotTy H_in hres_er a_er a_hi := by
              rw [ha_er_eq]
              exact hstWf.hEraseCoh heq_er_reg (sc.ctx.carrier_eq_of_eraseSlotTy_eq her_idem)
                H_in hres_in hres_er a a_hi hrel_in
            have hcast_id :
                cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (rfl : innerTy.eraseSlotTy.eraseSlotTy.eraseSlotTy = innerTy.eraseSlotTy.eraseSlotTy.eraseSlotTy))
                  (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem innerTy.eraseSlotTy).symm) a_er) =
                cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem innerTy.eraseSlotTy).symm) a_er := rfl
            rw [hcast_id]
            have heq_er2 : innerTy.eraseSlotTy.eqUpToErasedRegions innerTy.eraseSlotTy.eraseSlotTy = true := by
              simp [SymTy.eqUpToErasedRegions, oss_eraseSlotTy_idem innerTy]
            exact hstWf.hEraseCoh heq_er2
              (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem innerTy.eraseSlotTy).symm)
              H_in hres_er hres_er2 a_er a_hi hrel_er
          iframe Hhi Hinb
          iapply hticket p_in
        · rw [hres_er2] at hres_chk2; cases hres_chk2
      · rw [hres_er2] at hres_chk; cases hres_chk
    · rw [hwSome, hpinNil]; dsimp only
      unfold OwnWireOrigAt; rw [OwnWireOrigAtStep.eq_def]
      simp only [beq_self_eq_true, ↓reduceIte, List.head?_nil]
      unfold OwnWireLeafRes
      simp only [hnoBor, Bool.not_false, ↓reduceIte]
      split <;> rename_i hres_chk
      · rw [hres_in] at hres_chk; cases hres_chk
        have he_slot : innerTy.eraseSlotTy.eraseSlotTy.eraseSlotTy = innerTy.eraseSlotTy := by
          rw [oss_eraseSlotTy_idem innerTy, oss_eraseSlotTy_idem innerTy]
        simp only [he_slot, ↓reduceDIte]
        have hcast_back :
            cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq he_slot)
              (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem innerTy.eraseSlotTy).symm) a_er) = a := by
          rw [ha_er_eq]
          apply eq_of_heq
          exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))
        rw [hcast_back]
        iexists p_in, v_in, a_hi
        isplitr
        · ipureintro; exact ⟨hal_in, fun _ => nofun, hrel_in⟩
        iframe Hhi Hinb
        iapply hticket p_in
      · rw [hres_in] at hres_chk; cases hres_chk
  · rw [hres_in] at hres'; cases hres'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private def erOddDecode : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 == 0 then
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      erOddDecode ((n + 1) / 2)
    else (n + 1) / 2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem erOddDecode_pow2_mul_odd (y : Nat) :
    ∀ m : Nat, erOddDecode (2 ^ m * (2 * y + 1)) = y
  | 0 => by
    simp only [Nat.pow_zero, Nat.one_mul]
    rw [show 2 * y + 1 = (2 * y) + 1 from rfl, erOddDecode]
    have hmod : (((2 * y + 1) % 2 == 0) = false) := by
      apply Bool.eq_false_iff.mpr; intro h; have := beq_iff_eq.mp h; omega
    rw [hmod]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | m + 1 => by
    have hpos : 0 < 2 ^ m * (2 * y + 1) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
    have heq : 2 ^ (m + 1) * (2 * y + 1) = 2 * (2 ^ m * (2 * y + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
    rw [heq]
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.mul_pos (by decide : 0 < 2) hpos))
    rw [ht, erOddDecode]
    have hmod : (((t + 1) % 2 == 0) = true) := by
      apply beq_iff_eq.mpr; omega
    have hdiv : (t + 1) / 2 = 2 ^ m * (2 * y + 1) := by omega
    simp only [hmod, ↓reduceIte, hdiv]
    exact erOddDecode_pow2_mul_odd y m

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem er_lt_pow2 : ∀ m : Nat, m < 2 ^ m
  | 0 => by decide
  | m + 1 => by have ih := er_lt_pow2 m; rw [Nat.pow_succ]; omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Constructive initialization witness for `LoanMapInfiniteFibers`: for any initial loan map
    `L_init : LLBC.Loan → LLBC.Loan` and any finite initial domain `initDom : List LLBC.Loan`
    (covering both `FnSoundInitAndFinal` and `FnSoundDropGlue`), extending `L_init` outside
    `initDom` by `erOddDecode` agrees with `L_init` on `initDom` and satisfies `LoanMapInfiniteFibers`. -/
theorem er_loanMapInfiniteFibers_init
    (L_init : LLBC.Loan → LLBC.Loan) (initDom : List LLBC.Loan) :
    let L₀ : LLBC.Loan → LLBC.Loan :=
      fun ℓ => if ℓ ∈ initDom then L_init ℓ else erOddDecode ℓ
    (∀ ℓ ∈ initDom, L₀ ℓ = L_init ℓ) ∧ LoanMapInfiniteFibers L₀ := by
  intro L₀
  refine ⟨fun ℓ hℓ => by simp [L₀, hℓ], fun ℓ_p avoid => ?_⟩
  let B := listMaxNat (initDom ++ avoid)
  let ℓ_g : LLBC.Loan := 2 ^ (B + 1) * (2 * ℓ_p + 1)
  have hpow : B + 1 < 2 ^ (B + 1) := er_lt_pow2 (B + 1)
  have hle : 2 ^ (B + 1) ≤ ℓ_g :=
    Nat.le_mul_of_pos_right (2 ^ (B + 1)) (Nat.succ_pos (2 * ℓ_p))
  have hg_gt_B : B < ℓ_g :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self B) (Nat.le_of_lt (Nat.lt_of_lt_of_le hpow hle))
  have hnot_all := not_mem_of_listMaxNat_lt hg_gt_B
  have hnin_init : ℓ_g ∉ initDom := fun hm => hnot_all (List.mem_append_left _ hm)
  have hnin_avoid : ℓ_g ∉ avoid := fun hm => hnot_all (List.mem_append_right _ hm)
  refine ⟨ℓ_g, hnin_avoid, ?_⟩
  simp only [L₀, hnin_init, ↓reduceIte]
  exact erOddDecode_pow2_mul_odd ℓ_p (B + 1)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem er_giveBackSlotTy?_none_of_hasBorrows_false (R : List RegionVar) :
    ∀ (ty : SymTy), ty.hasBorrows = false → ty.giveBackSlotTy? R = none
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _
  | .typeVar _, _ | .never, _ | .traitType _ _, _ => by rw [SymTy.giveBackSlotTy?]
  | .ref _ _ _, h => by simp [SymTy.hasBorrows] at h
  | .box inner, h | .pattern inner _, h => by
    rw [SymTy.giveBackSlotTy?]
    exact er_giveBackSlotTy?_none_of_hasBorrows_false R inner (by simpa [SymTy.hasBorrows] using h)
  | .array elem _, h | .slice elem, h => by
    rw [SymTy.giveBackSlotTy?]
    rw [er_giveBackSlotTy?_none_of_hasBorrows_false R elem (by simpa [SymTy.hasBorrows] using h)]
    rfl
  | .tuple elems, h => by
    rw [SymTy.giveBackSlotTy?]
    rw [SymTy.hasBorrows] at h
    simp only [List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    have hnil : (elems.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? R) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact er_giveBackSlotTy?_none_of_hasBorrows_false R e (h ⟨e, he⟩)
    rw [hnil]; rfl
  | .adt id rs ts cs trs, h => by
    rw [SymTy.hasBorrows] at h
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff, List.any_eq_false,
      List.mem_attach, true_implies, Bool.not_eq_true] at h
    rcases h with ⟨⟨rfl, hts⟩, _⟩
    rw [SymTy.giveBackSlotTy?]
    have hnil : (ts.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? R) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf (SymTy.adt id [] ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
      exact er_giveBackSlotTy?_none_of_hasBorrows_false R e (hts ⟨e, he⟩)
    simp [hnil]
termination_by ty => sizeOf ty

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- `CharonWireCoherent` preservation across `h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁`
    followed by `pushAbs (expandRefMutAbs aid ρ σ innerTy ℓ)` (`innerTy.hasBorrows = false`). -/
theorem er_charonWireCoherent_expandSymRefMut
    {ctx : PolyTyCtx Eff krate fd}
    {Ω Ω₁ : SymState} {innerOrigin : LLBC.Loan → LLBC.Loan} {ectx : EdgeResCtx ctx GF}
    {h : SymHole} {σ σ_in : SymId} {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (hwire : CharonWireCoherent Ω innerOrigin ectx)
    (hectx_wf : EdgeResCtxWF Ω ectx)
    (hfreshAbs : Ω.AbsIdFresh aid)
    (hnoBor : innerTy.hasBorrows = false)
    (hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁) :
    CharonWireCoherent (Ω₁.pushAbs (expandRefMutAbs aid ρ σ innerTy ℓ)) innerOrigin ectx := by
  let A_mut := expandRefMutAbs aid ρ σ innerTy ℓ
  let Ω' := Ω₁.pushAbs A_mut
  have habs₁ : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hupd
  have hclr : ectx.isClearedAt aid := hectx_wf.fresh_isClearedAt aid hfreshAbs
  have hmem_iff : ∀ X, X ∈ Ω'.abs ↔ X ∈ Ω.abs ∨ X = A_mut := by
    intro X; simp [Ω', SymState.pushAbs, habs₁]
  refine
    { outerPipeIn_backed := fun C hC x hx => by
        rcases (hmem_iff C).mp hC with hC₀ | rfl
        · obtain ⟨P, hP, hpC, hxP⟩ := hwire.outerPipeIn_backed C hC₀ x hx
          exact ⟨P, (hmem_iff P).mpr (Or.inl hP), hpC, hxP⟩
        · dsimp only [A_mut, expandRefMutAbs] at hx
          rw [hclr.2.2.2.1] at hx; cases hx
      innerIn_backed := fun C hC o r τ hm => by
        rcases (hmem_iff C).mp hC with hC₀ | rfl
        · obtain ⟨hrC, hrne, hback⟩ := hwire.innerIn_backed C hC₀ o r τ hm
          refine ⟨hrC, hrne, ?_⟩
          rcases hback with ⟨P, hP, hpC, hrest⟩ | ⟨M, hM, hmC, hcan⟩
          · exact Or.inl ⟨P, (hmem_iff P).mpr (Or.inl hP), hpC, hrest⟩
          · exact Or.inr ⟨M, (hmem_iff M).mpr (Or.inl hM), hmC, hcan⟩
        · dsimp only [A_mut, expandRefMutAbs] at hm
          rw [hclr.2.1] at hm; cases hm
      innerOut_backed := fun P hP o r τ hm => by
        rcases (hmem_iff P).mp hP with hP₀ | rfl
        · obtain ⟨hrP, hrne, hback⟩ := hwire.innerOut_backed P hP₀ o r τ hm
          refine ⟨hrP, hrne, ?_⟩
          rcases hback with ⟨A_l, hAl, hpP, hrest⟩ | ⟨M, hM, hmP, hcan⟩
          · exact Or.inl ⟨A_l, (hmem_iff A_l).mpr (Or.inl hAl), hpP, hrest⟩
          · exact Or.inr ⟨M, (hmem_iff M).mpr (Or.inl hM), hmP, hcan⟩
        · dsimp only [A_mut, expandRefMutAbs] at hm
          rw [hclr.2.2.1] at hm; cases hm
      loanMut_origin_ty_compat := fun A₁ hA₁ ℓ₁ ty₁ he₁ A₂ hA₂ ℓ₂ ty₂ he₂ hio r τ₁ τ₂ hg₁ hg₂ => by
        have hnot_A : ∀ ℓ₀ ty₀, .loanMut ℓ₀ ty₀ ∈ A_mut.entries → ∀ τ₀, ty₀.giveBackSlotTy? [r] ≠ some τ₀ := by
          intro ℓ₀ ty₀ he₀ τ₀ hg₀
          simp only [A_mut, expandRefMutAbs, List.mem_cons, List.not_mem_nil, _root_.or_false] at he₀
          rcases he₀ with h0 | h0
          · cases h0
          · cases h0
            rw [er_giveBackSlotTy?_none_of_hasBorrows_false [r] innerTy hnoBor] at hg₀
            cases hg₀
        rcases (hmem_iff A₁).mp hA₁ with hA₁₀ | rfl
        · rcases (hmem_iff A₂).mp hA₂ with hA₂₀ | rfl
          · exact hwire.loanMut_origin_ty_compat A₁ hA₁₀ ℓ₁ ty₁ he₁ A₂ hA₂₀ ℓ₂ ty₂ he₂ hio r τ₁ τ₂ hg₁ hg₂
          · exact absurd hg₂ (hnot_A ℓ₂ ty₂ he₂ τ₂)
        · exact absurd hg₁ (hnot_A ℓ₁ ty₁ he₁ τ₁)
      borrowMut_origin_inj := fun A hA hcan ℓ₁ v₁ ty₁ he₁ hpt₁ hnb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ hnb₂ hne => by
        rcases (hmem_iff A).mp hA with hA₀ | rfl
        · exact hwire.borrowMut_origin_inj A hA₀ hcan ℓ₁ v₁ ty₁ he₁ hpt₁ hnb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ hnb₂ hne
        · simp only [A_mut, expandRefMutAbs, List.mem_cons, List.not_mem_nil, _root_.or_false] at he₁
          rcases he₁ with h0 | h0 <;> cases h0
      innerOut_unsplit_complete_exact := fun A_out hAout ℓ₀ ty_in he₀ hnb r τ hrne hcr hgb hexP => by
        rcases (hmem_iff A_out).mp hAout with hAout₀ | rfl
        · rcases hexP with ⟨P₀, hP₀, hp₀, hr₀⟩
          rcases (hmem_iff P₀).mp hP₀ with hP₀_old | rfl
          · obtain ⟨Pt, hPt, hpt, hrt, hmemt, hunqt⟩ :=
              hwire.innerOut_unsplit_complete_exact A_out hAout₀ ℓ₀ ty_in he₀ hnb r τ hrne hcr hgb ⟨P₀, hP₀_old, hp₀, hr₀⟩
            exact ⟨Pt, (hmem_iff Pt).mpr (Or.inl hPt), hpt, hrt, hmemt, hunqt⟩
          · simp [A_mut, expandRefMutAbs] at hp₀
        · simp only [A_mut, expandRefMutAbs, List.mem_cons, List.not_mem_nil, _root_.or_false] at he₀
          rcases he₀ with h0 | h0
          · cases h0
          · cases h0; rw [hnoBor] at hnb; cases hnb
      innerIn_unreleased_complete_exact := fun P hP hcan ℓ₀ v₀ ty₀ he₀ hpt₀ hnb r τ hrne hcr hgb hexC => by
        rcases (hmem_iff P).mp hP with hP₀ | rfl
        · rcases hexC with ⟨C₀, hC₀, hc₀, hr₀⟩
          rcases (hmem_iff C₀).mp hC₀ with hC₀_old | rfl
          · obtain ⟨Ct, hCt, hct, hrt, hmemt, hunqt⟩ :=
              hwire.innerIn_unreleased_complete_exact P hP₀ hcan ℓ₀ v₀ ty₀ he₀ hpt₀ hnb r τ hrne hcr hgb ⟨C₀, hC₀_old, hc₀, hr₀⟩
            exact ⟨Ct, (hmem_iff Ct).mpr (Or.inl hCt), hct, hrt, hmemt, hunqt⟩
          · simp [A_mut, expandRefMutAbs] at hc₀
        · simp only [A_mut, expandRefMutAbs, List.mem_cons, List.not_mem_nil, _root_.or_false] at he₀
          rcases he₀ with h0 | h0 <;> cases h0 }

/-- Consolidated pure-invariant preservation across `expandSymRefMut`:
    `StateWF`, `ExtRootLoanMapInj`, `ProjSlotTyCoherent`, `MutLoanSlotTyCoherent`, and `CharonWireCoherent`. -/
theorem er_pure_invs_expandSymRefMut
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω Ω₁ : SymState} {innerOrigin : LLBC.Loan → LLBC.Loan} {ectx : EdgeResCtx sc.ctx GF}
    {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {h : SymHole} {σ σ_in : SymId} {ρ : RegionVar} {innerTy : SymTy} {ℓ ℓ_old : LLBC.Loan} {aid : AbsId}
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hinj : ExtRootLoanMapInj sc.ext Ω sc.sglob L)
    (hprojCoh : ProjSlotTyCoherent Ω)
    (hmutCoh : MutLoanSlotTyCoherent sc.env L U Ω)
    (hwire : CharonWireCoherent Ω innerOrigin ectx)
    (hectx_wf : EdgeResCtxWF Ω ectx)
    (hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
    (hnoBor : innerTy.hasBorrows = false)
    (hreg : ρ ≠ .erased)
    (hinnerRegs : ∀ r ∈ innerTy.allRegions, r = .erased ∨ r = ρ)
    (hfreshLoan : Ω.LoanFresh ℓ) (hfreshSym : Ω.SymFresh σ_in) (hfreshAbs : Ω.AbsIdFresh aid)
    (hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁) :
    let Ω' := Ω₁.pushAbs (expandRefMutAbs aid ρ σ innerTy ℓ)
    let L' := fun ℓ' => if ℓ' == ℓ then L ℓ_old else L ℓ'
    StateWF krate sc.opaqueAdts sc.ext Ω' ∧
    ExtRootLoanMapInj sc.ext Ω' sc.sglob L' ∧
    ProjSlotTyCoherent Ω' ∧
    MutLoanSlotTyCoherent sc.env L' U Ω' ∧
    CharonWireCoherent Ω' innerOrigin ectx := by
  intro Ω' L'
  have hnotExtMut : ℓ ∉ sc.ext.mutLoans :=
    hwf.countingWF.mutCons.loanFresh_not_mem_extLoans hfreshLoan
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' :=
    ⟨hwf.partialWF.expandSymRefMut hlook hreg hfreshLoan hfreshSym hfreshAbs hupd,
     hwf.countingWF.expandSymRefMut_guarded hlook hreg hfreshLoan hupd fun ρ' hne htr =>
       (hinnerRegs ρ' (List.contains_iff_mem.mp htr)).elim (fun h => absurd h hne) id⟩
  have hinj' : ExtRootLoanMapInj sc.ext Ω' sc.sglob L' :=
    extRootLoanMapInj_expandSymRefMut hinj hlook hfreshLoan hnotExtMut hupd
  have hproj' : ProjSlotTyCoherent Ω' :=
    projSlotTyCoherent_expandSymRefMut hprojCoh hlook hupd
  have hmut' : MutLoanSlotTyCoherent sc.env L' U Ω' :=
    mutLoanSlotTyCoherent_expandSymRefMut hmutCoh hlook hfreshLoan hupd
  have hwire' : CharonWireCoherent Ω' innerOrigin ectx :=
    er_charonWireCoherent_expandSymRefMut hwire hectx_wf hfreshAbs hnoBor hupd
  exact ⟨hwf', hinj', hproj', hmut', hwire'⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem er_edgeResCtxWF_pushAbs_nil
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {ectx : EdgeResCtx ctx GF} {A : RegionAbs}
    (hwf_c : EdgeResCtxWF Ω ectx)
    (hf : Ω.AbsIdFresh A.id)
    (hpar : A.parents = [])
    (hno_child : ∀ C ∈ Ω.abs, A.id ∉ C.parents) :
    EdgeResCtxWF (Ω.pushAbs A) ectx := by
  have hclr := hwf_c.fresh_isClearedAt A.id hf
  have hcons : ectx.consumers A.id = [] := hclr.1
  have hin_nil : ectx.inWiresOf A.id = [] := ectx.inWiresOf_eq_nil_of_isClearedAt hclr
  have hout_nil : ectx.outWiresOf A.id = [] := ectx.outWiresOf_eq_nil_of_isClearedAt hclr
  refine ⟨?_, hwf_c.2.1, fun P hP => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.pushAbs, List.map_append, List.map_singleton]
    exact List.nodup_append.mpr ⟨hwf_c.1, by simp, fun id₁ h1 id₂ h2 heq => by
      simp only [List.mem_map] at h1; simp only [List.mem_singleton] at h2
      rcases h1 with ⟨B, hB, rfl⟩; subst h2; exact hf ⟨B, hB, heq⟩⟩
  · simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hP
    rcases hP with hP | rfl
    · have ⟨hnd, hiff⟩ := hwf_c.2.2.1 P hP
      refine ⟨hnd, fun cid => (hiff cid).trans ⟨?_, ?_⟩⟩
      · rintro ⟨C, hC, hid, hmem⟩; exact ⟨C, by simp [SymState.pushAbs, hC], hid, hmem⟩
      · rintro ⟨C, hC, hid, hmem⟩
        simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hC
        rcases hC with hC | rfl
        · exact ⟨C, hC, hid, hmem⟩
        · rw [hpar] at hmem; cases hmem
    · refine ⟨hcons ▸ List.nodup_nil, fun cid => ⟨(fun hc => by rw [hcons] at hc; cases hc), ?_⟩⟩
      rintro ⟨C, hC, _, hmem⟩
      simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC | rfl
      · exact absurd hmem (hno_child C hC)
      · rw [hpar] at hmem; cases hmem
  · intro P hP k hk
    simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hP
    rcases hP with hP | rfl
    · have ⟨hk_t, hk_in, hk_out⟩ := hwf_c.2.2.2.1 P hP k hk
      refine ⟨hk_t, fun B hB p hp => ?_, fun B hB p hp => ?_⟩
      · simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact hk_in B hB p hp
        · rw [hin_nil] at hp; cases hp
      · simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact hk_out B hB p hp
        · rw [hout_nil] at hp; cases hp
    · rw [hclr.2.2.2.2.2] at hk; cases hk
  · simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hin_nil]
    exact hwf_c.2.2.2.2.1
  · simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hout_nil]
    exact hwf_c.2.2.2.2.2.1
  · intro A₁ hA₁ B₁ hB₁ p₁ hp₁ p₂ hp₂ heq
    simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hA₁ hB₁
    rcases hA₁ with hA₁ | rfl
    · rcases hB₁ with hB₁ | rfl
      · exact hwf_c.wireTyAgree A₁ hA₁ B₁ hB₁ p₁ hp₁ p₂ hp₂ heq
      · rw [hout_nil] at hp₂; cases hp₂
    · rw [hin_nil] at hp₁; cases hp₁
  · intro bid hfb
    exact hwf_c.fresh_isClearedAt bid fun ⟨B, hB, hid⟩ =>
      hfb ⟨B, by simp [SymState.pushAbs, hB], hid⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem er_symHole_write?_dest {Ω Ω₁ : SymState} {h : SymHole} {v_old w : SymVal}
    (hr : h.read? Ω = some v_old) (hw : h.write? Ω w = some Ω₁) :
    (∃ x v_root, h = .localHole x h.ctx ∧ Ω.getLocal? x = some (.live v_root) ∧
      v_root = h.ctx.plug v_old ∧ Ω₁ = Ω.setLocal x (.live (h.ctx.plug w))) ∨
    (∃ u v_root, h = .anonHole u h.ctx ∧ Ω.getAnon? u = some v_root ∧
      v_root = h.ctx.plug v_old ∧ Ω₁ = Ω.setAnon u (h.ctx.plug w)) := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hr; simp only [SymHole.write?] at hw
    cases hg : Ω.getLocal? x <;> simp only [hg] at hr hw <;> try contradiction
    rename_i slot; cases slot <;> simp only at hr hw <;> try contradiction
    rename_i v_root; rw [SymValCtx.extract?_eq_some_iff] at hr
    split at hw <;> try contradiction
    injection hw with hEq; exact Or.inl ⟨x, v_root, rfl, hg, hr, hEq.symm⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hr; simp only [SymHole.write?] at hw
    cases hg : Ω.getAnon? u <;> simp only [hg] at hr hw <;> try contradiction
    rename_i v_root; rw [SymValCtx.extract?_eq_some_iff] at hr
    split at hw <;> try contradiction
    injection hw with hEq; exact Or.inr ⟨u, v_root, rfl, hg, hr, hEq.symm⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem er_containsLoan_plug_sub {ℓ ℓ₀ : LLBC.Loan} {v_old w : SymVal}
    (hleaf : w.containsLoan ℓ₀ = true → ℓ₀ = ℓ ∨ v_old.containsLoan ℓ₀ = true)
    (C : SymValCtx) (hc : (C.plug w).containsLoan ℓ₀ = true) :
    ℓ₀ = ℓ ∨ (C.plug v_old).containsLoan ℓ₀ = true := by
  induction C with
  | hole => exact hleaf hc
  | box C' ih => rw [SymValCtx.plug, SymVal.containsLoan] at hc ⊢; exact ih hc
  | borrowMut ℓ_c C' ih | loanShr ℓ_c C' ih =>
    simp only [SymValCtx.plug, SymVal.containsLoan, Bool.or_eq_true] at hc ⊢
    exact hc.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => (ih h2).imp id Or.inr)
  | tuple pre C' post ih | variant _ _ _ pre C' post ih
  | array _ pre C' post ih | slice _ pre C' post ih =>
    simp only [SymValCtx.plug, SymVal.containsLoan, List.any_eq_true, List.mem_attach,
      _root_.true_and, Subtype.exists, List.mem_append, List.mem_cons] at hc ⊢
    rcases hc with ⟨f, hp | rfl | hpo, hf⟩
    · exact Or.inr ⟨f, Or.inl hp, hf⟩
    · exact (ih hf).imp id (fun hc' => ⟨_, Or.inr (Or.inl rfl), hc'⟩)
    · exact Or.inr ⟨f, Or.inr (Or.inr hpo), hf⟩

/-- Concrete spatial `InterpAbsDag` + `InterpAbsShrDagEager` push across `expandSymRefMut`
    from `CharonSlotResWit` + `ExpandRefMutProjSlotReady` + persistent `LoanPlaceBounds`. -/
theorem er_pushAbs_dag_and_shr_expandSymRefMut
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (hstWf : CharonExpandRefStaticWf sc)
    {γt : LLBCThreadId}
    {Ω Ω₁ : SymState} {h : SymHole}
    {σ σ_in : SymId} {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    {L' : LLBC.Loan → LLBC.Loan} {Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB Γ_symB_free : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {slotRes' : SlotResMap sc.ctx GF} {U' : LLBC.Loan → Option Nat}
    {ectx' : EdgeResCtx sc.ctx GF} {edges : List (HandoffEdge sc.ctx GF)}
    {F_abs F_abs_free : AbsId → List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    {env₁ : SymExecEnv sc.ctx}
    (srWit : CharonSlotResWit sc.env sc.ctx sc.bridge L' γt slotRes')
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
    (hnoBor : innerTy.hasBorrows = false)
    (hfreshAbs : Ω.AbsIdFresh aid)
    (hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁)
    (hio_ℓ : env₁.innerOrigin ℓ ∈ env₁.usedOrigins)
    (hshrNil : shrReqs aid = [])
    (hnoProjBor : match Γ_symB_free.get? σ with
      | some e =>
        (⊢@{IProp GF} typedValShrTokBag sc.env.krate L' S γt [ρ] e.fracMap e.valSym e.origTy) ∧
        (⊢@{IProp GF} symBInnerTokBag sc.env.krate L' S γt [ρ] e)
      | none => True)
    (hready_sr : ExpandRefMutProjSlotReady sc L' slotRes' U' loanTy? srWit σ ρ innerTy ℓ)
    (hproj' : ProjSlotTyCoherent (Ω₁.pushAbs (expandRefMutAbs aid ρ σ innerTy ℓ)))
    (hmut' : MutLoanSlotTyCoherent sc.env L' U' (Ω₁.pushAbs (expandRefMutAbs aid ρ σ innerTy ℓ))) :
    let env' := env₁.insertBack aid fun m_in =>
      match m_in.getTyped? (.loan ℓ) innerTy with
      | some a => pure ((SlotValMap.empty sc.ctx).insert (.proj σ ρ) innerTy a)
      | none => Aeneas.ITree.ub "missing expandSymRefMut input"
    let F_abs' : AbsId → List AbsEntryFrac := fun bid => if bid == aid then [.none, .none] else F_abs bid
    let F_abs_free' : AbsId → List AbsEntryFrac := fun bid => if bid == aid then [.none, .none] else F_abs_free bid
    let Ω' := Ω₁.pushAbs (expandRefMutAbs aid ρ σ innerTy ℓ)
    LoanPlaceBounds T loanTy? -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs L' Γ' Γ_symB S γt slotRes' U' ectx' edges F_abs Ω env₁ -∗
    InterpAbsShrDagEager sc.env L' Γ' Γ_symB_free S γt shrReqs F_abs_free Ω -∗
    (InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs L' Γ' Γ_symB S γt slotRes' U' ectx' edges F_abs' Ω' env' ∗
     InterpAbsShrDagEager sc.env L' Γ' Γ_symB_free S γt shrReqs F_abs_free' Ω') := by
  intro env' F_abs' F_abs_free' Ω'
  let A_mut := expandRefMutAbs aid ρ σ innerTy ℓ
  have habs₁ : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hupd
  have hfreshAbs₁ : Ω₁.AbsIdFresh aid := fun ⟨B, hB, hid⟩ => hfreshAbs ⟨B, habs₁ ▸ hB, hid⟩
  have hnoChild₁ : ∀ C ∈ Ω₁.abs, aid ∉ C.parents := fun C hC hm => by
    obtain ⟨B, hB, hid⟩ := hwf.partialWF.parentsWF.targets_exist C (habs₁ ▸ hC) aid hm
    exact hfreshAbs ⟨B, hB, hid⟩
  have hloans_sub : ∀ ℓ₀ ∈ Ω'.allLoans, ℓ₀ = ℓ ∨ ℓ₀ ∈ Ω.allLoans := by
    intro ℓ₀ hℓ₀
    rw [mem_allLoans_iff_containsLoan] at hℓ₀
    rcases hℓ₀ with ⟨y, vy, hy, hc⟩ | ⟨u', vu, hu', hc⟩ | hst | ⟨B, hB, hc⟩
    · rcases er_symHole_write?_dest hlook hupd with ⟨x, _, _, hx, rfl, hΩ₁⟩ | ⟨u, _, _, hu, rfl, hΩ₁⟩
      · dsimp only [Ω', SymState.getLocal?] at hy
        rw [SymState.pushAbs_locals, hΩ₁] at hy
        change (Ω.setLocal x (.live (h.ctx.plug (.borrowMut ℓ (.sym σ_in innerTy))))).getLocal? y = some (.live vy) at hy
        by_cases hyx : y = x
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
          subst hy
          exact (er_containsLoan_plug_sub (ℓ := ℓ)
            (fun h0 => Or.inl (by simpa [SymVal.containsLoan, beq_iff_eq] using h0)) h.ctx hc).imp id
            (fun hc' => (mem_allLoans_iff_containsLoan Ω ℓ₀).mpr (Or.inl ⟨y, _, hx, hc'⟩))
        · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy
          exact Or.inr ((mem_allLoans_iff_containsLoan Ω ℓ₀).mpr (Or.inl ⟨y, vy, hy, hc⟩))
      · dsimp only [Ω', SymState.getLocal?] at hy; rw [SymState.pushAbs_locals, hΩ₁] at hy
        exact Or.inr ((mem_allLoans_iff_containsLoan Ω ℓ₀).mpr (Or.inl ⟨y, vy, hy, hc⟩))
    · rcases er_symHole_write?_dest hlook hupd with ⟨x, _, _, hx, rfl, hΩ₁⟩ | ⟨u, _, _, hu, rfl, hΩ₁⟩
      · dsimp only [Ω', SymState.getAnon?] at hu'; rw [SymState.pushAbs_anons, hΩ₁] at hu'
        exact Or.inr ((mem_allLoans_iff_containsLoan Ω ℓ₀).mpr (Or.inr (Or.inl ⟨u', vu, hu', hc⟩)))
      · dsimp only [Ω', SymState.getAnon?] at hu'
        rw [SymState.pushAbs_anons, hΩ₁] at hu'
        change (Ω.setAnon u (h.ctx.plug (.borrowMut ℓ (.sym σ_in innerTy)))).getAnon? u' = some vu at hu'
        by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
          exact (er_containsLoan_plug_sub (ℓ := ℓ)
            (fun h0 => Or.inl (by simpa [SymVal.containsLoan, beq_iff_eq] using h0)) h.ctx hc).imp id
            (fun hc' => (mem_allLoans_iff_containsLoan Ω ℓ₀).mpr (Or.inr (Or.inl ⟨u', _, hu, hc'⟩)))
        · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'
          exact Or.inr ((mem_allLoans_iff_containsLoan Ω ℓ₀).mpr (Or.inr (Or.inl ⟨u', vu, hu', hc⟩)))
    · simp only [Ω', SymState.getStaticLoan?, SymState.pushAbs_staticLoans, SymHole.write?_staticLoans_eq hupd] at hst
      exact Or.inr ((mem_allLoans_iff_containsLoan Ω ℓ₀).mpr (Or.inr (Or.inr (Or.inl hst))))
    · simp only [Ω', SymState.pushAbs, habs₁, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact Or.inr ((mem_allLoans_iff_containsLoan Ω ℓ₀).mpr (Or.inr (Or.inr (Or.inr ⟨B, hB, hc⟩))))
      · simp only [expandRefMutAbs, RegionAbs.containsLoan, List.any_cons, List.any_nil,
          Bool.or_false, AbsProjEntry.containsLoan, Bool.false_or, beq_iff_eq] at hc
        exact Or.inl hc
  iintro #Hlb Hdag Hshr
  irevert Hdag; unfold InterpAbsDag; iintro Hdag
  icases Hdag with ⟨%⟨hwf_c, hwf_e, hEnv, _, _, _, hfr_b, hio_u, hwire_u, hret_u⟩, Hdag_list⟩
  have hclr : ectx'.isClearedAt aid := hwf_c.fresh_isClearedAt aid hfreshAbs
  have hcons_nil : ectx'.consumers aid = [] := hclr.1
  have hout_nil : ectx'.outWiresOf aid = [] := ectx'.outWiresOf_eq_nil_of_isClearedAt hclr
  have hexOut_nil : edgesExtraOut edges aid = [] := by
    dsimp only [edgesExtraOut]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he hp
    obtain ⟨_, ⟨P, hP, hid⟩, _⟩ := hwf_e e he
    exact hfreshAbs ⟨P, hP, hid.trans (beq_iff_eq.mp hp)⟩
  have hsr' : SlotResEraseCoherent sc.ctx slotRes' L' U' (· ∈ Ω'.allLoans) :=
    srWit.slotResEraseCoherent hEnv U' (· ∈ Ω'.allLoans)
  have hwf_c₁ : EdgeResCtxWF Ω₁ ectx' := by
    simpa only [EdgeResCtxWF, SymState.AbsIdFresh, SymState.containsAbsId, habs₁] using hwf_c
  have hwf_c' : EdgeResCtxWF Ω' ectx' :=
    er_edgeResCtxWF_pushAbs_nil hwf_c₁ hfreshAbs₁ rfl hnoChild₁
  have hwf_e' : HandoffEdgesWF Ω' edges := fun e he => by
    obtain ⟨hsc, ⟨P, hP, hp⟩, ⟨C, hC, hc, hmem⟩⟩ := hwf_e e he
    exact ⟨hsc, ⟨P, by simp [Ω', SymState.pushAbs, habs₁, hP], hp⟩,
      ⟨C, by simp [Ω', SymState.pushAbs, habs₁, hC], hc, hmem⟩⟩
  isplitl [Hdag_list]
  · isplitr
    · ipureintro
      refine ⟨hwf_c', hwf_e', hEnv, hproj', hmut', hsr', ?_, ?_, ?_, ?_⟩
      · intro bid hfb
        have hne : bid ≠ aid := fun hEq =>
          hfb ⟨A_mut, by simp [Ω', A_mut, SymState.pushAbs], hEq.symm⟩
        have hfb₀ : Ω.AbsIdFresh bid := fun ⟨B, hB, hid⟩ =>
          hfb ⟨B, by simp [Ω', SymState.pushAbs, habs₁, hB], hid⟩
        dsimp only [env', SymExecEnv.insertBack]
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact hfr_b bid hfb₀
      · intro ℓ₀ hℓ₀
        dsimp only [env', SymExecEnv.insertBack]
        rcases hloans_sub ℓ₀ hℓ₀ with rfl | hmem₀
        · exact hio_ℓ
        · exact hio_u ℓ₀ hmem₀
      · intro B hB o r τ hm
        dsimp only [env', SymExecEnv.insertBack]
        simp only [Ω', SymState.pushAbs, habs₁, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact hwire_u B hB o r τ hm
        · dsimp only [A_mut, expandRefMutAbs] at hm
          rw [hclr.2.1, hclr.2.2.1, hclr.2.2.2.1, hclr.2.2.2.2.1] at hm
          cases hm
      · intro B hB k hk o r hor
        dsimp only [env', SymExecEnv.insertBack]
        simp only [Ω', SymState.pushAbs, habs₁, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact hret_u B hB k hk o r hor
        · dsimp only [A_mut, expandRefMutAbs] at hk
          rw [hclr.2.2.2.2.2] at hk; cases hk
    · simp only [Ω', SymState.pushAbs, habs₁]
      iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
      isplitl [Hdag_list]
      · iapply (BigSepL.bigSepL_mono (PROP := IProp GF)
          (Φ := fun _ B => OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs L' Γ' Γ_symB S γt slotRes' U' ectx' env₁ edges B (F_abs B.id)))
        · intro _ B hB_get
          have hB : B ∈ Ω.abs := List.mem_of_getElem? hB_get
          have hne : B.id ≠ aid := fun hEq => hfreshAbs ⟨B, hB, hEq⟩
          have hF : F_abs' B.id = F_abs B.id := by
            dsimp only [F_abs']; simp [beq_false_of_ne hne]
          have hb : env'.backs B.id = env₁.backs B.id := by
            dsimp only [env', SymExecEnv.insertBack]; simp [beq_false_of_ne hne]
          unfold OwnAbsDagEntry
          rw [hF, hb]
        · iexact Hdag_list
      · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
        have hF_self : F_abs' A_mut.id = [.none, .none] := by
          dsimp only [F_abs', A_mut, expandRefMutAbs]; simp
        rw [hF_self]
        unfold OwnAbsDagEntry InterpAbsDagWand
        iexists (LoanPlaceBounds T loanTy?)
        isplitr; · iexact Hlb
        isplitr; · ipureintro; rfl
        iintro %m_in %TermPost %Ψ #Hlb' Hpool Hin _ _ _ Hwp
        irevert Hin
        dsimp only [A_mut, expandRefMutAbs, InterpAbsInEntries, InterpAbsInEntry]
        iintro Hin
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hin with ⟨_, Hin1⟩
        icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).1 $$ Hin1 with Hslot_in
        iunfold SlotResEntry at Hslot_in
        icases Hslot_in with ⟨%a, %⟨hg, hbr⟩, Hpay⟩
        have hback_eq : env'.backs aid m_in =
            pure ((SlotValMap.empty sc.ctx).insert (.proj σ ρ) innerTy a) := by
          dsimp only [env', SymExecEnv.insertBack]; simp [hg]
        irevert Hwp
        dsimp only [A_mut, expandRefMutAbs]
        rw [hback_eq, _root_.Aeneas.ITree.wpWith_pure]
        iintro Hwp
        imod Hwp with Hψ
        ihave Hslot_out := er_loanMutSlotPayload_to_projSlotResEntry hstWf srWit hnoBor hready_sr a hbr $$ Hlb' Hpay
        imodintro
        iexists ((SlotValMap.empty sc.ctx).insert (.proj σ ρ) innerTy a)
        isplitr
        · ipureintro
          exact OutputKeyDom_insert_nonEdge innerTy a (fun _ _ _ h0 => by cases h0)
            (by simp [absOutKeys, absOutKeysOfEntry, SymTy.giveBackSlotTy?_ref_mut_self])
            (OutputKeyDom_empty _ (ectx'.outWiresOf aid) (ectx'.retiredWires aid))
        iframe Hpool Hψ
        rw [hout_nil, hcons_nil, hexOut_nil, WireSlotBag_nil]
        isplitl [Hslot_out]
        · unfold InterpAbsOutEntries
          isplitr; · ipureintro; rfl
          dsimp only [List.zip_cons_cons, List.zip_nil_left]
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitl [Hslot_out]
          · unfold InterpAbsOutEntry
            dsimp only
            iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
            rw [SymTy.giveBackSlotTy?_ref_mut_self]
            iexact Hslot_out
          · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
            unfold InterpAbsOutEntry; dsimp only; itrivial
        · isplitr; · itrivial
          isplitr
          · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
          · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  · ihave Hshr₁ : InterpAbsShrDagEager sc.env L' Γ' Γ_symB_free S γt shrReqs F_abs_free' Ω₁ $$ [Hshr]
    · unfold InterpAbsShrDagEager
      icases Hshr with ⟨%⟨hnd_r, hmem_r, hfr_r⟩, Hshr_list⟩
      rw [habs₁]
      isplitr
      · ipureintro
        refine ⟨hnd_r, hmem_r, fun bid hfb => hfr_r bid (fun ⟨B, hB, hid⟩ => hfb ⟨B, habs₁.symm ▸ hB, hid⟩)⟩
      · iapply (BigSepL.bigSepL_mono (PROP := IProp GF))
        · intro _ B hB_get
          have hB : B ∈ Ω.abs := List.mem_of_getElem? hB_get
          have hne : B.id ≠ aid := fun hEq => hfreshAbs ⟨B, hB, hEq⟩
          have hF : F_abs_free' B.id = F_abs_free B.id := by
            dsimp only [F_abs_free']; simp [beq_false_of_ne hne]
          rw [hF]
        · iexact Hshr_list
    have hshrReqs_eq : (fun id => if id == A_mut.id then ([] : List (LLBC.Loan × Qp)) else shrReqs id) = shrReqs := by
      funext bid; dsimp only [A_mut, expandRefMutAbs]
      by_cases hba : bid = aid
      · subst hba; simp [hshrNil]
      · simp [beq_false_of_ne hba]
    have hF_self : F_abs_free' A_mut.id = [.none, .none] := by
      dsimp only [F_abs_free', A_mut, expandRefMutAbs]; simp
    ihave HA_shr : OwnAbsShrEntryEager sc.env L' Γ' Γ_symB_free S γt [] A_mut (F_abs_free' A_mut.id) $$ []
    · rw [hF_self]
      unfold OwnAbsShrEntryEager
      simp only [A_mut, expandRefMutAbs, List.zip_cons_cons, List.zip_nil_left, AbsProjEntry.isLoanShr,
        List.filter_cons, List.filter_nil, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      isplitr; · ipureintro; rfl
      isplitr; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr
      · unfold InterpAbsEntryF InterpAbsEntry; dsimp only
        isplitr; · ipureintro; rfl
        cases hg_free : Γ_symB_free.get? σ with
        | none => itrivial
        | some e =>
          rw [hg_free] at hnoProjBor
          isplitr
          · iapply hnoProjBor.1
          · iapply hnoProjBor.2
      · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
        unfold InterpAbsEntryF InterpAbsEntry; dsimp only
        isplitr; · ipureintro; rfl
        itrivial
    ihave Hpushed := InterpAbsShrDagEager_pushAbs (A := A_mut) hfreshAbs₁ [] $$ Hshr₁ HA_shr
    irevert Hpushed; rw [hshrReqs_eq]; iintro Hpushed
    iexact Hpushed

/-- Transport `CallShrWandsBag` from `L` to `L'` when `L'` agrees with `L` on every `ℓ₀ ≠ ℓ`
    and `ℓ` has been pre-evacuated from `bag.wands` and `bag.relays`. -/
theorem er_callShrWandsBag_congr_freshL
    {S : ShrLoanPin T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (ℓ : LLBC.Loan)
    (hL_ne : ∀ ℓ₀, ℓ₀ ≠ ℓ → L' ℓ₀ = L ℓ₀)
    (hfr_wands : ∀ w ∈ bag.wands,
      (∀ p ∈ w.retLoans, p.1 ≠ ℓ) ∧
      (∀ p ∈ w.retCollected, p.1 ≠ ℓ) ∧
      (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ))
    (hfr_rel : ∀ r ∈ bag.relays, r.ℓ_root ≠ ℓ)
    (hret : ∀ w ∈ bag.wands, ∀ p ∈ w.retCollected, (S.get? (L p.1)).isSome = true)
    (hpark : ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, (S.get? (L p.ℓ_in)).isSome = true) :
    ∃ bag' : CallShrWandsBag T GF Eff pc S L' γt,
      (bag.inv ⊢@{IProp GF} bag'.inv) ∧
      bag'.subpins = bag.subpins ∧
      bag'.addrPins = bag.addrPins ∧
      (∀ ℓ_r, bag'.cancelledFracSym ℓ_r = bag.cancelledFracSym ℓ_r) ∧
      (∀ aid idx, bag'.parkedActiveFracAt aid idx = bag.parkedActiveFracAt aid idx) ∧
      (∀ w' ∈ bag'.wands, ∀ p ∈ w'.retCollected, (S.get? (L' p.1)).isSome = true) ∧
      (∀ w' ∈ bag'.wands, ∀ p ∈ w'.parkedIn, (S.get? (L' p.ℓ_in)).isSome = true) ∧
      (∀ Γ_symB Γ_symB_free,
        CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free bag →
        CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free bag') ∧
      (∀ Γ_symB Γ_symB_free,
        symBFreeCoherentPost48 Γ_symB Γ_symB_free bag →
        symBFreeCoherentPost48 Γ_symB Γ_symB_free bag') ∧
      (∀ Ω, CallShrWandsBag.WandListWf Ω bag.wands bag.relays →
        CallShrWandsBag.WandListWf Ω bag'.wands bag'.relays) ∧
      (∀ Ω F_abs F_abs_free,
        CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag →
        CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag') ∧
      (∀ r ∈ bag.relays, ∃ r' ∈ bag'.relays,
        r'.ℓ_root = r.ℓ_root ∧ r'.ℓ_phys = r.ℓ_phys ∧ r'.q_tot = r.q_tot ∧ r'.pin = r.pin) ∧
      (∀ r' ∈ bag'.relays, ∃ r ∈ bag.relays,
        r'.ℓ_root = r.ℓ_root ∧ r'.ℓ_phys = r.ℓ_phys ∧ r'.q_ret = r.q_ret ∧
        r'.q_tot = r.q_tot ∧ r'.pin = r.pin) := by
  have hin_eq : ∀ reqs : List (LLBC.Loan × Qp), (∀ p ∈ reqs, p.1 ≠ ℓ) →
      InterpAbsLoanShrIn S L' γt reqs ⊣⊢@{IProp GF} InterpAbsLoanShrIn S L γt reqs := by
    intro reqs hne; unfold InterpAbsLoanShrIn
    constructor <;> refine BigSepL.bigSepL_mono fun {_} {p} hm => ?_
    · rw [hL_ne p.1 (hne p (List.mem_of_getElem? hm))]
    · rw [hL_ne p.1 (hne p (List.mem_of_getElem? hm))]
  let trW : ∀ w ∈ bag.wands, CallShrRegionWand T GF Eff pc S L' γt := fun w hw =>
    { ownerAid := w.ownerAid
      retLoans := w.retLoans
      retCollected := w.retCollected
      parkedIn := w.parkedIn
      held := w.held
      inTokensProp := w.inTokensProp
      wand := by
        iintro Hh Hp Hreqs
        ihave H1 := w.wand $$ Hh
        ihave H2 := H1 $$ Hp
        iapply H2
        iapply (hin_eq w.retLoans (hfr_wands w hw).1).1
        iexact Hreqs
      hinTokens := w.hinTokens.trans
        (hin_eq (w.parkedIn.map fun p => (p.ℓ_in, p.q_in)) (fun q hq => by
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          exact (hfr_wands w hw).2.2 p hp)).2 }
  let trR : ∀ r ∈ bag.relays, CallRelayLedgerEntry T GF Eff pc S L' γt := fun r hr =>
    { ℓ_root := r.ℓ_root
      ℓ_phys := r.ℓ_phys
      pin := r.pin
      q_ret := r.q_ret
      q_tot := r.q_tot
      hL := (hL_ne r.ℓ_root (hfr_rel r hr)).trans r.hL
      hS := r.hS }
  let bag' : CallShrWandsBag T GF Eff pc S L' γt :=
    { wands := bag.wands.attach.map fun p => trW p.1 p.2
      subpins := bag.subpins
      relays := bag.relays.attach.map fun p => trR p.1 p.2
      addrPins := bag.addrPins }
  have hcanc_eq : ∀ ℓ_r, bag'.cancelledFracSym ℓ_r = bag.cancelledFracSym ℓ_r := fun ℓ_r => by
    unfold CallShrWandsBag.cancelledFracSym CallShrWandsBag.cancelledFracWs; dsimp only [bag']
    congr 1
    suffices h : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt))
        (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S L' γt),
        (∀ w hw, (tw w hw).parkedIn = w.parkedIn) →
        ((ws.attach.map fun p => tw p.1 p.2).flatMap fun w =>
          w.parkedIn.map fun p => if p.isCancelled && p.ℓ_in == ℓ_r then p.q_in.val else 0) =
        (ws.flatMap fun w =>
          w.parkedIn.map fun p => if p.isCancelled && p.ℓ_in == ℓ_r then p.q_in.val else 0) from
      h bag.wands trW fun _ _ => rfl
    intro ws; induction ws with
    | nil => intro _ _; rfl
    | cons w ws ih =>
      intro tw hp
      simp only [List.attach_cons, List.map_cons, List.flatMap_cons, List.map_map,
        Function.comp_def, hp w (.head _)]
      exact congrArg (_ ++ ·) (ih (fun z hz => tw z (.tail _ hz)) (fun z hz => hp z (.tail _ hz)))
  have hpark_eq : ∀ aid idx, bag'.parkedActiveFracAt aid idx = bag.parkedActiveFracAt aid idx :=
    os_bag_parkedActiveFracAt_congr bag' bag (by
      dsimp only [bag']; rw [List.map_map]
      suffices h : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt))
          (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S L' γt),
          (∀ w hw, (tw w hw).parkedIn = w.parkedIn) →
          (ws.attach.map fun p => (tw p.1 p.2).parkedIn.map fun q => (q.isCancelled, q.aid, q.idx, q.q_in)) =
            ws.map fun w => w.parkedIn.map fun q => (q.isCancelled, q.aid, q.idx, q.q_in) from
        h bag.wands trW fun _ _ => rfl
      intro ws; induction ws with
      | nil => intro _ _; rfl
      | cons w ws ih =>
        intro tw hp
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hp w (.head _)]
        exact congrArg (_ :: ·) (ih (fun z hz => tw z (.tail _ hz)) (fun z hz => hp z (.tail _ hz))))
  have hrel_roots : bag'.relays.map (·.ℓ_root) = bag.relays.map (·.ℓ_root) := by
    dsimp only [bag']; rw [List.map_map]
    suffices h : ∀ (rs : List (CallRelayLedgerEntry T GF Eff pc S L γt))
        (tr : ∀ r ∈ rs, CallRelayLedgerEntry T GF Eff pc S L' γt),
        (∀ r hr, (tr r hr).ℓ_root = r.ℓ_root) →
        (rs.attach.map fun p => (tr p.1 p.2).ℓ_root) = rs.map (·.ℓ_root) from
      h bag.relays trR fun _ _ => rfl
    intro rs; induction rs with
    | nil => intro _ _; rfl
    | cons r rs ih =>
      intro tr hr
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hr r (.head _)]
      exact congrArg (_ :: ·) (ih (fun z hz => tr z (.tail _ hz)) (fun z hz => hr z (.tail _ hz)))
  have hinv : bag.inv ⊢@{IProp GF} bag'.inv := by
    unfold CallShrWandsBag.inv; dsimp only [bag']
    have hw_inv : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt))
        (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S L' γt),
        (∀ w hw, (tw w hw).held = w.held ∧ (tw w hw).retCollected = w.retCollected) →
        (∀ w ∈ ws, ∀ p ∈ w.retCollected, p.1 ≠ ℓ) →
        ([∗list] w ∈ ws, w.inv) ⊢@{IProp GF} ([∗list] w ∈ (ws.attach.map fun p => tw p.1 p.2), w.inv) := by
      intro ws; induction ws with
      | nil => intro _ _ _; exact .rfl
      | cons w ws ih =>
        intro tw hp hfr
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
        iintro H
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hhd, Htl⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [Hhd]
        · unfold CallShrRegionWand.inv
          rw [(hp w (.head _)).1, (hp w (.head _)).2]
          icases Hhd with ⟨Hh, Hc⟩
          isplitl [Hh]; · iexact Hh
          iapply (hin_eq w.retCollected (hfr w (.head _))).2; iexact Hc
        · iapply (ih (fun z hz => tw z (.tail _ hz))
            (fun z hz => hp z (.tail _ hz)) (fun z hz => hfr z (.tail _ hz)))
          iexact Htl
    have hr_inv : ∀ (rs : List (CallRelayLedgerEntry T GF Eff pc S L γt))
        (tr : ∀ r ∈ rs, CallRelayLedgerEntry T GF Eff pc S L' γt),
        (∀ r hr, (tr r hr).retTok = r.retTok) →
        ([∗list] r ∈ rs, r.retTok) ⊢@{IProp GF} ([∗list] r ∈ (rs.attach.map fun p => tr p.1 p.2), r.retTok) := by
      intro rs; induction rs with
      | nil => intro _ _; exact .rfl
      | cons r rs ih =>
        intro tr hr
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
        iintro H
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hhd, Htl⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [Hhd]
        · rw [hr r (.head _)]; iexact Hhd
        · iapply (ih (fun z hz => tr z (.tail _ hz)) (fun z hz => hr z (.tail _ hz))); iexact Htl
    exact BI.sep_mono
      (hw_inv bag.wands trW (fun _ _ => ⟨rfl, rfl⟩) (fun w hw => (hfr_wands w hw).2.1))
      (BI.sep_mono (hr_inv bag.relays trR fun _ _ => rfl) .rfl)
  have hwand_wf : ∀ Ω, CallShrWandsBag.WandListWf Ω bag.wands bag.relays →
      CallShrWandsBag.WandListWf Ω bag'.wands bag'.relays := by
    intro Ω
    suffices h : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt))
        (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S L' γt),
        (∀ w hw, (tw w hw).ownerAid = w.ownerAid ∧ (tw w hw).retLoans = w.retLoans ∧
          (tw w hw).retCollected = w.retCollected ∧ (tw w hw).parkedIn = w.parkedIn) →
        (∀ w ∈ ws, ∀ p ∈ w.retLoans, p.1 ≠ ℓ) →
        CallShrWandsBag.WandListWf Ω ws bag.relays →
        CallShrWandsBag.WandListWf Ω (ws.attach.map fun p => tw p.1 p.2) bag'.relays from
      h bag.wands trW (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) (fun w hw => (hfr_wands w hw).1)
    intro ws; induction ws with
    | nil => intro _ _ _ _; trivial
    | cons w ws ih =>
      intro tw heq hfr hwf
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
      rcases hwf with ⟨⟨hnd_ret, hpin_ret⟩, hdisj_ret, hdisj_park, hown_nc, hcanc_ok, hnd_col, hsub_col, huncol, htl⟩
      obtain ⟨ho, hrl, hrc, hpk⟩ := heq w (.head _)
      have hmem_ws' : ∀ w' ∈ (ws.attach.map fun p => tw p.1 (.tail _ p.2)),
          ∃ w₀ ∈ ws, w'.ownerAid = w₀.ownerAid ∧ w'.retLoans = w₀.retLoans ∧
            w'.retCollected = w₀.retCollected ∧ w'.parkedIn = w₀.parkedIn := by
        intro w' hw'
        rcases List.mem_map.mp hw' with ⟨⟨w₀, hw₀⟩, _, rfl⟩
        exact ⟨w₀, hw₀, heq w₀ (.tail _ hw₀)⟩
      refine ⟨⟨by rw [hrl]; exact hnd_ret, fun p hp => ?_⟩, ?_, ?_, ?_, ?_,
        by rw [hrc]; exact hnd_col, by rw [hrc, hrl]; exact hsub_col, ?_,
        ih (fun z hz => tw z (.tail _ hz)) (fun z hz => heq z (.tail _ hz))
          (fun z hz => hfr z (.tail _ hz)) htl⟩
      · rw [hrl] at hp
        obtain ⟨hp1, pin, hpin, hcr⟩ := hpin_ret p hp
        exact ⟨hp1, pin, (hL_ne p.1 (hfr w (.head _) p hp)) ▸ hpin, hcr⟩
      · intro p hp w' hw' p' hp'
        rw [hrl] at hp; obtain ⟨w₀, hw₀, _, hrl₀, _, _⟩ := hmem_ws' w' hw'; rw [hrl₀] at hp'
        exact hdisj_ret p hp w₀ hw₀ p' hp'
      · intro p hp; rw [hrl] at hp
        refine ⟨by rw [hpk]; exact (hdisj_park p hp).1, fun w' hw' q hq => ?_⟩
        obtain ⟨w₀, hw₀, _, _, _, hpk₀⟩ := hmem_ws' w' hw'; rw [hpk₀] at hq
        exact (hdisj_park p hp).2 w₀ hw₀ q hq
      · intro p hp; rw [hpk] at hp; rw [ho]; exact hown_nc p hp
      · intro p hp hpc; rw [hpk] at hp; rw [ho]
        obtain ⟨h1, h2⟩ := hcanc_ok p hp hpc
        refine ⟨h1.imp id fun ⟨r, hr, hrr⟩ =>
          ⟨trR r hr, List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_attach _ _, rfl⟩, hrr⟩, fun w' hw' pr hpr hnc heq_p => ?_⟩
        obtain ⟨w₀, hw₀, ho₀, hrl₀, hrc₀, _⟩ := hmem_ws' w' hw'
        rw [hrl₀] at hpr; rw [hrc₀] at hnc; rw [ho₀]
        exact h2 w₀ hw₀ pr hpr hnc heq_p
      · intro p hp hnc; rw [hrl] at hp; rw [hrc] at hnc; rw [ho]
        exact (huncol p hp hnc).imp id fun ⟨r, hr, hrr, hqt⟩ =>
          ⟨trR r hr, List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_attach _ _, rfl⟩, hrr, hqt⟩
  refine ⟨bag', hinv, rfl, rfl, hcanc_eq, hpark_eq, ?_, ?_,
    (fun _ _ h => h), (fun _ _ h => h), hwand_wf, ?_, ?_, ?_⟩
  · intro w' hw' p hp
    rcases List.mem_map.mp hw' with ⟨⟨w, hw⟩, _, rfl⟩
    rw [hL_ne p.1 ((hfr_wands w hw).2.1 p hp)]; exact hret w hw p hp
  · intro w' hw' p hp
    rcases List.mem_map.mp hw' with ⟨⟨w, hw⟩, _, rfl⟩
    rw [hL_ne p.ℓ_in ((hfr_wands w hw).2.2 p hp)]; exact hpark w hw p hp
  · intro Ω F_abs F_abs_free ⟨hc1, ⟨hc2a, hc2b⟩, hc3, hc4⟩
    refine ⟨?_, ⟨hrel_roots ▸ hc2a, ?_⟩, ?_, hwand_wf Ω hc4⟩
    · intro w' hw' p hp hnc
      rcases List.mem_map.mp hw' with ⟨⟨w, hw⟩, _, rfl⟩
      exact hc1 w hw p hp hnc
    · intro r' hr'
      rcases List.mem_map.mp hr' with ⟨⟨r, hr⟩, _, rfl⟩
      rw [hcanc_eq]; exact hc2b r hr
    · intro A hA
      obtain ⟨hA1, hA2, hA3, hA4⟩ := hc3 A hA
      refine ⟨hA1, hA2, hA3, fun idx e he => ?_⟩
      have h0 := hA4 idx e he
      cases e <;> try exact h0
      rw [hpark_eq]
      refine ⟨fun w' hw' p hp hnc ha hi => ?_, h0.2⟩
      rcases List.mem_map.mp hw' with ⟨⟨w, hw⟩, _, rfl⟩
      exact h0.1 w hw p hp hnc ha hi
  · intro r hr
    exact ⟨trR r hr, List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_attach _ _, rfl⟩, rfl, rfl, rfl, rfl⟩
  · intro r' hr'
    rcases List.mem_map.mp hr' with ⟨⟨r, hr⟩, _, rfl⟩
    exact ⟨r, hr, rfl, rfl, rfl, rfl, rfl⟩

/-- Preserve `CallShrWandsBag.fAbsFreeCoherent` across replacing `Ω` with `Ω₁.pushAbs A_new`
    when `Ω₁.abs = Ω.abs`, `A_new` is fresh and has no `.borrowShr` entries,
    `F_abs' A_new.id = F_abs_free' A_new.id`, and all relay roots remain absent from `Ω'`. -/
theorem er_fAbsFreeCoherent_pushAbs_noBorShr
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω Ω₁ : SymState} {A_new : RegionAbs}
    {F_abs F_abs_free F_abs' F_abs_free' : AbsId → List AbsEntryFrac}
    {bag : CallShrWandsBag T GF Eff pc S L γt}
    (hcoh : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag)
    (habs₁ : Ω₁.abs = Ω.abs)
    (hfreshAbs : Ω.AbsIdFresh A_new.id)
    (hF_ne : ∀ bid, bid ≠ A_new.id → F_abs' bid = F_abs bid ∧ F_abs_free' bid = F_abs_free bid)
    (hF_new_eq : F_abs_free' A_new.id = F_abs' A_new.id)
    (hF_new_len : (F_abs' A_new.id).length = A_new.entries.length)
    (hF_new_noPark : ∀ f ∈ F_abs' A_new.id, f ≠ .parked)
    (hnew_noBorShr : ∀ ℓ_in ty, .borrowShr ℓ_in ty ∉ A_new.entries)
    (hrel_fresh : ∀ r ∈ bag.relays, ¬ (Ω₁.pushAbs A_new).containsLoan r.ℓ_root) :
    CallShrWandsBag.fAbsFreeCoherent (Ω₁.pushAbs A_new) F_abs' F_abs_free' bag := by
  rcases hcoh with ⟨hc1, ⟨hc2a, hc2b⟩, hc3, hc4⟩
  have hwand' : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt),
      CallShrWandsBag.WandListWf Ω ws bag.relays →
      CallShrWandsBag.WandListWf (Ω₁.pushAbs A_new) ws bag.relays := by
    intro ws; induction ws with
    | nil => intro _; trivial
    | cons w ws ih =>
      intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      refine ⟨h1, h2, h3, h4, ?_, h6, h7, ?_, ih h9⟩
      · intro p hp hpc
        obtain ⟨ha, hb⟩ := h5 p hp hpc
        exact ⟨ha.imp (fun ⟨A, hA, hid, sn, hsn⟩ =>
          ⟨A, by simp [SymState.pushAbs, habs₁, hA], hid, sn, hsn⟩) id, hb⟩
      · intro p hp hnc
        exact (h8 p hp hnc).imp (fun ⟨A, hA, hid, sn, hsn⟩ =>
          ⟨A, by simp [SymState.pushAbs, habs₁, hA], hid, sn, hsn⟩) id
  refine ⟨?_, ⟨hc2a, fun r hr => ⟨hrel_fresh r hr, (hc2b r hr).2⟩⟩, ?_, hwand' bag.wands hc4⟩
  · intro w hw p hp hnc
    obtain ⟨A, hA, hid, ty, hget⟩ := hc1 w hw p hp hnc
    exact ⟨A, by simp [SymState.pushAbs, habs₁, hA], hid, ty, hget⟩
  · intro A hA
    simp only [SymState.pushAbs, habs₁, List.mem_append, List.mem_singleton] at hA
    rcases hA with hA_old | rfl
    · have hne : A.id ≠ A_new.id := fun hEq => hfreshAbs ⟨A, hA_old, hEq⟩
      obtain ⟨he1, he2⟩ := hF_ne A.id hne
      rw [he1, he2]; exact hc3 A hA_old
    · refine ⟨hF_new_noPark, hF_new_len, by rw [hF_new_eq]; exact hF_new_len, fun idx e he => ?_⟩
      cases e with
      | borrowShr ℓ_in ty =>
        exact False.elim (hnew_noBorShr ℓ_in ty (List.mem_of_getElem? he))
      | _ => rw [hF_new_eq]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem er_evalSymVal_plain_irrel
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω₁ Ω₂ : SymState} {Γ : SymValEnv ctx} :
    ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      v.isPlain = true → EvalSymVal krate opaqueAdts ctx sglob Ω₁ Γ v τ a →
      EvalSymVal krate opaqueAdts ctx sglob Ω₂ Γ v τ a := by
  have hp_list : ∀ {fs : List SymVal}, (fs.attach.all fun f => f.val.isPlain) = true → ∀ f ∈ fs, f.isPlain = true := by
    intro fs h f hf; rw [List.all_eq_true] at h; exact h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩)
  intro v τ a hpl h
  exact EvalSymVal.rec
    (motive_1 := fun v τ a _ => v.isPlain = true → EvalSymVal krate opaqueAdts ctx sglob Ω₂ Γ v τ a)
    (motive_2 := fun es elemTy as' _ => (∀ e ∈ es, e.isPlain = true) → EvalSymValList krate opaqueAdts ctx sglob Ω₂ Γ es elemTy as')
    (motive_3 := fun vs τs tup _ => (∀ v ∈ vs, v.isPlain = true) → EvalSymValTuple krate opaqueAdts ctx sglob Ω₂ Γ vs τs tup)
    (fun b _ => .bool b)
    (fun uty n u hu _ => .uint uty n u hu)
    (fun ity n i hi _ => .sint ity n i hi)
    (fun c _ => .char c)
    (fun hfp heq _ => .fnDef hfp heq)
    (fun heqTy heq _ => .boxDerefPtr heqTy heq)
    (fun hget heqTy heq _ => .sym hget heqTy heq)
    (fun _ _ _ hp => by simp [SymVal.isPlain] at hp)
    (fun hget heqTy heq _ => .symSliceAsArray hget heqTy heq)
    (fun _ _ _ hp => by simp [SymVal.isPlain] at hp)
    (fun _ ih hp => .box (ih (by simpa [SymVal.isPlain] using hp)))
    (fun _ _ hp => by simp [SymVal.isPlain] at hp)
    (fun _ _ _ _ _ hp => by simp [SymVal.isPlain] at hp)
    (fun _ _ _ _ _ hp => by simp [SymVal.isPlain] at hp)
    (fun _ _ _ _ hp => by simp [SymVal.isPlain] at hp)
    (fun _ _ _ _ _ hp => by simp [SymVal.isPlain] at hp)
    (fun _ _ hp => by simp [SymVal.isPlain] at hp)
    (fun heqTy hlen _ ih hp => .array heqTy hlen (ih (hp_list (by simpa [SymVal.isPlain] using hp))))
    (fun heqTy _ ih hp => .slice heqTy (ih (hp_list (by simpa [SymVal.isPlain] using hp))))
    (fun heqTy _ ih hp => .arrayAsSlice heqTy (ih (hp_list (by simpa [SymVal.isPlain] using hp))))
    (fun heqTy hlen _ ih hp => .sliceAsArray heqTy hlen (ih (hp_list (by simpa [SymVal.isPlain] using hp))))
    (fun _ heq ha ih hp => .tuple (ih (hp_list (by simpa [SymVal.isPlain] using hp))) heq ha)
    (fun _ heq ih hp => .pattern (ih hp) heq)
    (fun hfields _ hpack ih hp => .structAdt hfields (ih (hp_list (by simpa [SymVal.isPlain] using hp))) hpack)
    (fun hfields _ hpack ih hp => .enumAdt hfields (ih (hp_list (by simpa [SymVal.isPlain] using hp))) hpack)
    (fun elemTy _ => .nil elemTy)
    (fun _ _ ih1 ih2 hp => .cons (ih1 (hp _ (.head _))) (ih2 fun g hg => hp g (.tail _ hg)))
    (fun _ => .nil)
    (fun _ ih hp => .single (ih (hp _ (.head _))))
    (fun _ _ ih1 ih2 hp => .cons (ih1 (hp _ (.head _))) (ih2 fun g hg => hp g (.tail _ hg))) h hpl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem er_isPlain_props {v : SymVal} (hpl : v.isPlain = true) :
    v.hasNoSymB = true ∧ v.hasLoans = false ∧ v.canMove = true ∧
    (∀ ℓ, v.containsBorrowMut ℓ = false) ∧ (∀ ℓ, v.containsLoan ℓ = false) ∧
    (∀ s, v.containsSymB s = false) ∧
    (∀ ℓ ty_b, ¬ symValContainsBorrowShrTy ℓ ty_b v) ∧
    (∀ ℓ ty_b, ¬ symValContainsBorrowResTy ℓ ty_b v) := by
  have hnsb : ∀ w : SymVal, w.isPlain = true → w.hasNoSymB = true := by
    intro w; induction w using SymVal.ind with
    | box _ ih => intro hp; simpa [SymVal.hasNoSymB] using ih (by simpa [SymVal.isPlain] using hp)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro hp; simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
      rw [SymVal.hasNoSymB]; simp only [Bool.not_eq_true', List.any_eq_false]
      intro ⟨f, hf⟩ _; simp [ih f hf (hp ⟨f, hf⟩)]
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => intro _; simp [SymVal.hasNoSymB]
    | _ => intro hp; simp [SymVal.isPlain] at hp
  have hnl : ∀ w : SymVal, w.isPlain = true → w.hasLoans = false := by
    intro w; induction w using SymVal.ind with
    | box _ ih => intro hp; simpa [SymVal.hasLoans] using ih (by simpa [SymVal.isPlain] using hp)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro hp; simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
      rw [SymVal.hasLoans, List.any_eq_false]; intro ⟨f, hf⟩ _; simp [ih f hf (hp ⟨f, hf⟩)]
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => intro _; simp [SymVal.hasLoans]
    | _ => intro hp; simp [SymVal.isPlain] at hp
  have hcm : ∀ w : SymVal, w.isPlain = true → w.canMove = true := by
    intro w; induction w using SymVal.ind with
    | box _ ih => intro hp; simpa [SymVal.canMove] using ih (by simpa [SymVal.isPlain] using hp)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro hp; simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
      rw [SymVal.canMove, List.all_eq_true]; intro ⟨f, hf⟩ _; exact ih f hf (hp ⟨f, hf⟩)
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => intro _; simp [SymVal.canMove]
    | _ => intro hp; simp [SymVal.isPlain] at hp
  have hcbm : ∀ w : SymVal, w.isPlain = true → ∀ ℓ, w.containsBorrowMut ℓ = false := by
    intro w; induction w using SymVal.ind with
    | box _ ih => intro hp ℓ; simpa [SymVal.containsBorrowMut] using ih (by simpa [SymVal.isPlain] using hp) ℓ
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro hp ℓ; simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
      rw [SymVal.containsBorrowMut, List.any_eq_false]; intro ⟨f, hf⟩ _; simp [ih f hf (hp ⟨f, hf⟩) ℓ]
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => intro _ _; simp [SymVal.containsBorrowMut]
    | _ => intro hp; simp [SymVal.isPlain] at hp
  have hcl : ∀ w : SymVal, w.isPlain = true → ∀ ℓ, w.containsLoan ℓ = false := by
    intro w; induction w using SymVal.ind with
    | box _ ih => intro hp ℓ; simpa [SymVal.containsLoan] using ih (by simpa [SymVal.isPlain] using hp) ℓ
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro hp ℓ; simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
      rw [SymVal.containsLoan, List.any_eq_false]; intro ⟨f, hf⟩ _; simp [ih f hf (hp ⟨f, hf⟩) ℓ]
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => intro _ _; simp [SymVal.containsLoan]
    | _ => intro hp; simp [SymVal.isPlain] at hp
  have hshr : ∀ {w : SymVal} {ℓ ty_b}, symValContainsBorrowShrTy ℓ ty_b w → w.isPlain = false := by
    intro w ℓ ty_b hw; induction hw with
    | borrowShr => rw [SymVal.isPlain.eq_def]
    | box _ ih => rw [SymVal.isPlain.eq_def]; exact ih
    | borrowMut _ _ | loanShr _ _ => rw [SymVal.isPlain.eq_def]
    | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
      rw [SymVal.isPlain.eq_def]; dsimp only
      simp only [List.all_eq_false, Bool.not_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hf, ih⟩
  have hres : ∀ {w : SymVal} {ℓ ty_b}, symValContainsBorrowResTy ℓ ty_b w → w.isPlain = false := by
    intro w ℓ ty_b hw; induction hw with
    | borrowRes => rw [SymVal.isPlain.eq_def]
    | box _ ih => rw [SymVal.isPlain.eq_def]; exact ih
    | borrowMut _ _ | loanShr _ _ => rw [SymVal.isPlain.eq_def]
    | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
      rw [SymVal.isPlain.eq_def]; dsimp only
      simp only [List.all_eq_false, Bool.not_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hf, ih⟩
  have hcsb : ∀ w : SymVal, w.isPlain = true → ∀ s, w.containsSymB s = false := by
    intro w; induction w using SymVal.ind with
    | box _ ih => intro hp s; simpa [SymVal.containsSymB] using ih (by simpa [SymVal.isPlain] using hp) s
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro hp s; simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
      rw [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hf⟩ _; simp [ih f hf (hp ⟨f, hf⟩) s]
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => intro _ _; simp [SymVal.containsSymB]
    | _ => intro hp; simp [SymVal.isPlain] at hp
  exact ⟨hnsb v hpl, hnl v hpl, hcm v hpl, hcbm v hpl, hcl v hpl, hcsb v hpl,
    fun _ _ hb => (by rw [hshr hb] at hpl; cases hpl),
    fun _ _ hb => (by rw [hres hb] at hpl; cases hpl)⟩

private theorem er_eqUpToErasedRegions_imp_eraseSlotTy_eq {t₁ t₂ : SymTy}
    (h : t₁.eqUpToErasedRegions t₂ = true) : t₁.eraseSlotTy = t₂.eraseSlotTy := by
  have haux : ∀ (n : Nat),
      (∀ (tr : SymTraitRef), sizeOf tr ≤ n →
        (tr.substRegion (fun _ => .erased)).eraseSlotRegions = tr.eraseSlotRegions) ∧
      (∀ (t : SymTy), sizeOf t ≤ n →
        (t.substRegion (fun _ => .erased)).eraseSlotTy = t.eraseSlotTy) := by
    intro n; induction n with
    | zero =>
      exact ⟨fun tr h0 => by cases tr <;> simp +arith at h0,
             fun t h0 => by cases t <;> simp +arith at h0⟩
    | succ n ih =>
      refine ⟨fun tr hle => ?_, fun t hle => ?_⟩
      · cases tr with
        | clause _ | selfId => simp [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions]
        | parentClause b c =>
          simp [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions, ih.1 b (by simp only [SymTraitRef.parentClause.sizeOf_spec] at hle; omega)]
        | itemClause b a c =>
          simp [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions, ih.1 b (by simp only [SymTraitRef.itemClause.sizeOf_spec] at hle; omega)]
        | traitImpl id rs ts cs trs =>
          simp only [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions, oss_map_attach_eq, List.map_map, Function.comp_def]
          refine congr (congrArg (fun x => SymTraitRef.traitImpl id (rs.map fun _ => .erased) x cs) ?_) ?_
          · exact List.map_congr_left fun t ht => ih.2 t (by have := SymTraitRef.mem_traitImpl_types_sizeOf_lt (implId := id) (rs := rs) (cs := cs) (trs := trs) ht; omega)
          · exact List.map_congr_left fun r hr => ih.1 r (by have := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt (implId := id) (rs := rs) (ts := ts) (cs := cs) hr; omega)
        | builtinOrAuto tid assocTys =>
          simp only [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions, oss_map_attach_snd_eq, List.map_map, Function.comp_def]
          congr 1
          exact List.map_congr_left fun ⟨a, t⟩ ht => Prod.ext rfl (ih.2 t (by
            have hsz := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
            simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at hsz hle; omega))
      · cases t with
        | scalar _ | typeVar _ | never | fnDef _ _ => simp [SymTy.substRegion, SymTy.eraseSlotTy]
        | array e _ => simp [SymTy.substRegion, SymTy.eraseSlotTy, ih.2 e (by simp only [SymTy.array.sizeOf_spec] at hle; omega)]
        | slice e => simp [SymTy.substRegion, SymTy.eraseSlotTy, ih.2 e (by simp only [SymTy.slice.sizeOf_spec] at hle; omega)]
        | box e => simp [SymTy.substRegion, ih.2 e (by simp only [SymTy.box.sizeOf_spec] at hle; omega)]
        | ref _ e _ => simp [SymTy.substRegion, ih.2 e (by simp only [SymTy.ref.sizeOf_spec] at hle; omega)]
        | rawPtr e _ => simp [SymTy.substRegion, SymTy.eraseSlotTy, ih.2 e (by simp only [SymTy.rawPtr.sizeOf_spec] at hle; omega)]
        | pattern e _ => simp [SymTy.substRegion, SymTy.eraseSlotTy, ih.2 e (by simp only [SymTy.pattern.sizeOf_spec] at hle; omega)]
        | tuple elems =>
          simp only [SymTy.substRegion, SymTy.eraseSlotTy, oss_map_attach_eq, List.map_map, Function.comp_def]
          exact congrArg SymTy.tuple (List.map_congr_left fun x hx => ih.2 x (by have := SymTy.mem_tuple_sizeOf_lt hx; omega))
        | fnPtr inputs output =>
          simp only [SymTy.substRegion, SymTy.eraseSlotTy, oss_map_attach_eq, List.map_map, Function.comp_def]
          exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun x hx => ih.2 x (by have := SymTy.mem_fnPtr_inputs_sizeOf_lt (output := output) hx; omega)))
            (ih.2 output (by simp only [SymTy.fnPtr.sizeOf_spec] at hle; omega))
        | adt id rs ts cs trs =>
          simp only [SymTy.substRegion, SymTy.eraseSlotTy, oss_map_attach_eq, List.map_map, Function.comp_def]
          refine congr (congrArg (fun x => SymTy.adt id (rs.map fun _ => .erased) x cs) ?_) ?_
          · exact List.map_congr_left fun x hx => ih.2 x (by have := SymTy.mem_adt_types_sizeOf_lt (id := id) (rs := rs) (cs := cs) (trs := trs) hx; omega)
          · exact List.map_congr_left fun x hx => ih.1 x (by have := SymTy.mem_adt_traitRefs_sizeOf_lt (id := id) (rs := rs) (ts := ts) (cs := cs) hx; omega)
        | traitType tr _ =>
          simp [SymTy.substRegion, SymTy.eraseSlotTy, ih.1 tr (by simp only [SymTy.traitType.sizeOf_spec] at hle; omega)]
  have heq : t₁.substRegion (fun _ => .erased) = t₂.substRegion (fun _ => .erased) := beq_iff_eq.mp h
  rw [← (haux (sizeOf t₁)).2 t₁ (Nat.le_refl _), heq, (haux (sizeOf t₂)).2 t₂ (Nat.le_refl _)]

/-- Convert `ownValLoanFracCore sc.env L' wit.Γ wit.Γ_symB wit.S γt false F_f v_in inner_s v`
    into `∃ a_hi : H_in.HiTy, ⌜sc.bridge.rel innerTy H_in hres_in a_in a_hi⌝ ∗ H_in.ownRel γt a_hi v`
    via `OwnValLoanFrac_evalSymVal_symB_to_hiOwnRel` on a 1-anon dummy state, supporting arbitrary
    region-erasure-equivalent `inner_s` (`inner_s.eqUpToErasedRegions innerTy = true`, including `.pattern`). -/
theorem er_ownValLoanFrac_evalSymVal_symB_inner_to_hiOwnRel
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (hstWf : CharonExpandRefStaticWf sc)
    {γt : LLBCThreadId} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {wit : CharonStateWit sc γt Ω env_exec}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    {σ : SymId} {e : SymBValEntry} {ℓ_old : LLBC.Loan} {v_in : SymVal}
    {innerTy inner_s : SymTy} {a_in : sc.ctx.carrier innerTy} {H_in : HiTyRel T GF Eff pc}
    (hcont : Ω.containsSymB σ)
    (hget : wit.Γ_symB.get? σ = some e)
    (he : e.valSym = .borrowMut ℓ_old v_in)
    (hev : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
      (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v_in innerTy a_in)
    (hpl : v_in.isPlain = true) (hnbd : boxDerefPtrPlacesInVal v_in = [])
    (heq_er : inner_s.eqUpToErasedRegions innerTy = true)
    (hres_in : sc.env.resolve? innerTy = some H_in)
    (L' : LLBC.Loan → LLBC.Loan) (F_f : BorShrFracMap) (v : LLBCVal) :
    ownValLoanFracCore sc.env L' wit.Γ wit.Γ_symB wit.S γt false F_f v_in inner_s v ⊢@{IProp GF}
      ∃ a_hi : H_in.HiTy,
        ⌜sc.bridge.rel innerTy H_in hres_in a_in a_hi⌝ ∗ H_in.ownRel γt a_hi v := by
  obtain ⟨hnsb, hnl, hcm, hcbm, hcl, hcsb, _, _⟩ := er_isPlain_props hpl
  have heq_er_sym : innerTy.eqUpToErasedRegions inner_s = true := by
    simp only [SymTy.eqUpToErasedRegions, beq_iff_eq] at heq_er ⊢; exact heq_er.symm
  have her_eq : innerTy.eraseSlotTy = inner_s.eraseSlotTy :=
    er_eqUpToErasedRegions_imp_eraseSlotTy_eq heq_er_sym
  have hcar : sc.ctx.carrier innerTy = sc.ctx.carrier inner_s :=
    sc.ctx.carrier_eq_of_eraseSlotTy_eq her_eq
  have hres_s : sc.env.resolve? inner_s = some H_in :=
    (hstWf.hEraseRes heq_er).trans hres_in
  let e_d : SymBValEntry := ⟨v_in, innerTy, F_f, hnsb, hnl, hcm, .none⟩
  let Γ_symB_d : SymBValEnv := SymBValEnv.empty.insert 0 e_d
  let Ω_d : SymState :=
    { SymState.empty with
      anons := (Std.ExtTreeMap.empty : Std.ExtTreeMap LLBC.Unnamed SymVal compare).insert 0 (.symB 0 innerTy)
      staticLoans := Ω.staticLoans }
  let env_d : SymExecEnv sc.ctx := { env_exec with vals := env_exec.vals.insert 0 innerTy a_in }
  have han_d : ∀ u v', Ω_d.getAnon? u = some v' → u = 0 ∧ v' = .symB 0 innerTy := fun u v' hu => by
    dsimp only [Ω_d, SymState.getAnon?, SymState.empty] at hu
    rw [Std.ExtTreeMap.getElem?_insert] at hu
    split at hu
    · rename_i hcmp
      simp only [Option.some.injEq] at hu
      exact ⟨(Std.LawfulEqCmp.compare_eq_iff_eq.mp hcmp).symm, hu.symm⟩
    · simp at hu
  have hg_d : Γ_symB_d.get? 0 = some e_d := SymBValEnv.get?_insert_self SymBValEnv.empty 0 e_d
  have hstat_eq : (Ω_d.withGhostStaticLoans wit.extShrLoans).staticLoans =
      (Ω.withGhostStaticLoans wit.extShrLoans).staticLoans := rfl
  have hev_d : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
      (Ω_d.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v_in innerTy a_in :=
    er_evalSymVal_plain_irrel hpl hev
  have coh_d : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω_d wit.Γ Γ_symB_d wit.S wit.L env_d wit.vals_symB wit.extShrLoans :=
    { staticSigValid := hcoh.staticSigValid
      staticLoansWf := hcoh.staticLoansWf
      symCoherent := fun σ₀ τ' hs => by
        exfalso
        rcases hs with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩ | ⟨A, hA, _⟩
        · simp [Ω_d, SymState.getLocal?, SymState.empty] at hx
        · obtain ⟨_, rfl⟩ := han_d u v' hu; cases hv
        · simp [Ω_d, SymState.empty] at hA
      symBCoherent := fun σ₀ τ' hb => by
        rcases hb with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩ | ⟨A, hA, _⟩
        · simp [Ω_d, SymState.getLocal?, SymState.empty] at hx
        · obtain ⟨_, rfl⟩ := han_d u v' hu
          cases hv
          exact Or.inl ⟨e_d, a_in, rfl, hg_d, rfl,
            SymValEnv.insert_self env_exec.vals 0 innerTy a_in, hev_d⟩
        · simp [Ω_d, SymState.empty] at hA
      symBPlainSymCoherent := fun σ_b e₀ σ₀ τ₀ _ hg₀ hs₀ => by
        dsimp only [Γ_symB_d] at hg₀
        by_cases h0 : σ_b = 0
        · subst h0; rw [SymBValEnv.get?_insert_self] at hg₀; cases hg₀
          rcases hs₀ with hs_val | hs_in
          · exact hcoh.symBPlainSymCoherent σ e σ₀ τ₀ hcont hget
              (Or.inl (he ▸ SymValContainsSymTy.borrowMut hs_val))
          · dsimp only [e_d] at hs_in; simp [SymBInnerContainsSymTy] at hs_in
        · rw [SymBValEnv.get?_insert_ne _ h0] at hg₀
          simp [SymBValEnv.get?, SymBValEnv.empty] at hg₀
      symBInnerCoherent := fun σ_b e₀ _ hg₀ => by
        dsimp only [Γ_symB_d] at hg₀
        by_cases h0 : σ_b = 0
        · subst h0; rw [SymBValEnv.get?_insert_self] at hg₀; cases hg₀
          dsimp only [e_d]; rw [SymBInnerCoherent.eq_def]; trivial
        · rw [SymBValEnv.get?_insert_ne _ h0] at hg₀
          simp [SymBValEnv.get?, SymBValEnv.empty] at hg₀
      pinCoherent := fun ℓ_r snap _ _ _ _ ⟨h_r, hr⟩ _ => by
        exfalso
        cases h_r with
        | localHole _ _ => simp [SymHole.read?, Ω_d, SymState.getLocal?, SymState.empty] at hr
        | anonHole u C =>
          simp only [SymHole.read?] at hr
          cases hu : Ω_d.getAnon? u with
          | none => rw [hu] at hr; cases hr
          | some v' =>
            rw [hu] at hr; obtain ⟨_, rfl⟩ := han_d u v' hu
            have hpl_eq := SymValCtx.extract?_eq_some_iff.mp hr
            cases C <;> simp [SymValCtx.plug] at hpl_eq
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ_r ty_b _ hs => by
        exfalso
        rcases hs with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩ | ⟨A, hA, _⟩
        · simp [Ω_d, SymState.getLocal?, SymState.empty] at hx
        · obtain ⟨_, rfl⟩ := han_d u v' hu; cases hv
        · simp [Ω_d, SymState.empty] at hA
      resLoanSnapEval := fun ℓ_r ty_b _ hr => by
        exfalso
        rcases hr with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩
        · simp [Ω_d, SymState.getLocal?, SymState.empty] at hx
        · obtain ⟨_, rfl⟩ := han_d u v' hu; cases hv }
  have hev_symB : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_d env_d.vals
      (.symB 0 innerTy) inner_s (cast hcar a_in) :=
    .symB (SymValEnv.insert_self env_exec.vals 0 innerTy a_in) heq_er_sym hcar
  have hc_d : SymStateContainsEnvSymBTy Ω_d 0 innerTy :=
    Or.inr (Or.inl ⟨0, .symB 0 innerTy, by simp [Ω_d, SymState.getAnon?], .symB⟩)
  have hstrip_comm : ∀ τ₀ : SymTy, (ovsStripPatternsCore τ₀).eraseAllRegions = ovsStripPatternsCore τ₀.eraseAllRegions := by
    intro τ₀; induction τ₀ with
    | pattern b p ih => simpa [ovsStripPatternsCore, SymTy.eraseAllRegions, SymTy.substRegion] using ih
    | _ => simp [ovsStripPatternsCore, SymTy.eraseAllRegions, SymTy.substRegion]
  have hpl_d : ∀ e₀ : SymBValEntry, Γ_symB_d.get? 0 = some e₀ →
      e₀.valSym.isPlain = true ∧ boxDerefPtrPlacesInVal e₀.valSym = [] ∧
      (ovsStripPatternsCore e₀.origTy).eqUpToErasedRegions (ovsStripPatternsCore inner_s) = true := by
    intro e₀ hg₀; rw [hg_d] at hg₀; cases hg₀
    refine ⟨hpl, hnbd, ?_⟩
    simp only [SymTy.eqUpToErasedRegions, beq_iff_eq] at heq_er_sym ⊢
    rw [hstrip_comm, hstrip_comm, heq_er_sym]
  have hfold_ov : ∀ (L₀ : LLBC.Loan → LLBC.Loan) (Γ_sb₀ : SymBValEnv),
      ownValLoanFracCore sc.env L₀ wit.Γ Γ_sb₀ wit.S γt true F_f v_in inner_s v =
        OwnValLoanFrac sc.env L₀ wit.Γ Γ_sb₀ wit.S γt F_f v_in inner_s v :=
    fun _ _ => by unfold OwnValLoanFrac; rfl
  have hto_d : ownValLoanFracCore sc.env L' wit.Γ wit.Γ_symB wit.S γt false F_f v_in inner_s v ⊢@{IProp GF}
      OwnValLoanFrac sc.env wit.L wit.Γ Γ_symB_d wit.S γt F_f (.symB 0 innerTy) inner_s v := by
    rw [ownValLoanFracCore_allowSymB_irrel sc.env L' wit.Γ wit.Γ_symB wit.S γt F_f v_in inner_s v hnsb hcbm,
      hfold_ov L' wit.Γ_symB]
    refine (OwnValLoanFrac_congr_ctx (L₁ := L') (L₂ := wit.L)
      (Γ_symB₁ := wit.Γ_symB) (Γ_symB₂ := Γ_symB_d) (S₁ := wit.S) (S₂ := wit.S) sc.env γt
      (fun ℓ' h' => by rw [hcl ℓ'] at h'; cases h')
      (fun _ _ => rfl)
      (fun s' hs' => by rw [hcsb s'] at hs'; cases hs')
      (fun s' _ hs' _ => False.elim (by rw [hcsb s'] at hs'; cases hs'))
      (fun ℓ' hor => by
        have hc := hor.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
        rw [hcl ℓ'] at hc; cases hc)
      (fun _ _ => rfl)).mp.trans ?_
    refine .trans ?_ (OwnValLoanFrac_symB_of_get?_none_iff sc.env wit.L wit.Γ Γ_symB_d wit.S γt
      F_f 0 innerTy inner_s v hg_d rfl).mpr
    dsimp only [e_d]
    rw [ownValLoanFracCore_allowSymB_irrel sc.env wit.L wit.Γ Γ_symB_d wit.S γt F_f v_in inner_s v hnsb hcbm,
      hfold_ov wit.L Γ_symB_d]
  refine hto_d.trans ((OwnValLoanFrac_evalSymVal_symB_to_hiOwnRel sc.opaqueAdts sc.env sc.ctx sc.bridge
    hstWf.adtCoh sc.sglob sc.sglobSig Ω_d wit.Γ Γ_symB_d wit.S wit.L env_d γt coh_d
    hstWf.hEraseRes hstWf.hEraseCoh hstWf.hPatternTy hstWf.hTupResolves
    hstWf.hStructResolves hstWf.hEnumResolves hev_symB hc_d hpl_d F_f v hres_s).trans ?_)
  iintro ⟨%a_hi, %hrel_s, Hown⟩
  iexists a_hi
  isplitr
  · ipureintro
    have hrel_back := hstWf.hEraseCoh heq_er hcar.symm H_in hres_s hres_in (cast hcar a_in) a_hi hrel_s
    simpa [cast_cast] using hrel_back
  · iexact Hown

/-- Expand `.symB σ (.ref ρ innerTy .Mut)` into `.borrowMut ℓ (.sym σ_in innerTy)` at any
    pattern-wrapped `τ_sub` (`ovsStripPatternsCore τ_sub = .ref ρ_s inner_s .Mut`,
    `inner_s.eqUpToErasedRegions innerTy = true`), retaining `⌜sc.bridge.rel innerTy H_in hres_in a_in a_hi⌝`
    and covering both sized (`isUnsizedTarget = false`) and unsized (`isUnsizedTarget = true`) targets. -/
theorem er_ownValLoanFrac_expandSymRefMut_with_rel
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (hstWf : CharonExpandRefStaticWf sc)
    {γt : LLBCThreadId} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {wit : CharonStateWit sc γt Ω env_exec}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    {σ σ_in : SymId} {ρ : RegionVar} {innerTy τ_sub : SymTy} {ℓ ℓ_old : LLBC.Loan}
    {e : SymBValEntry} {v_in : SymVal} {a_in : sc.ctx.carrier innerTy} {H_in : HiTyRel T GF Eff pc}
    (hcont : Ω.containsSymB σ)
    (hget : wit.Γ_symB.get? σ = some e)
    (he : e.valSym = .borrowMut ℓ_old v_in)
    (hnoIn : e.inner = .none)
    (hev : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
      (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v_in innerTy a_in)
    (hpl : v_in.isPlain = true) (hnbd : boxDerefPtrPlacesInVal v_in = [])
    (hres_in : sc.env.resolve? innerTy = some H_in)
    (L' : LLBC.Loan → LLBC.Loan) (hL'_eq : L' ℓ = L' ℓ_old)
    (F_sub : BorShrFracMap) (v_sub : LLBCVal)
    (hτ_sub : ∃ ρ_s inner_s, ovsStripPatternsCore τ_sub = .ref ρ_s inner_s .Mut ∧
      inner_s.eqUpToErasedRegions innerTy = true ∧
      (isUnsizedTarget sc.env inner_s = false → ∀ ℓ_r, v_sub ≠ .borrowRes ℓ_r)) :
    OwnValLoanFrac sc.env L' wit.Γ wit.Γ_symB wit.S γt F_sub
        (.symB σ (.ref ρ innerTy .Mut)) τ_sub v_sub ⊢@{IProp GF}
      ∃ a_hi : H_in.HiTy,
        ⌜sc.bridge.rel innerTy H_in hres_in a_in a_hi⌝ ∗
        OwnValLoanFrac sc.env L' (wit.Γ.insert σ_in H_in a_hi) wit.Γ_symB wit.S γt F_sub
          (.borrowMut ℓ (.sym σ_in innerTy)) τ_sub v_sub := by
  rcases hτ_sub with ⟨ρ_s, inner_s, hstrip, heq_er, hnotRes⟩
  have hres_s : sc.env.resolve? inner_s = some H_in :=
    (hstWf.hEraseRes heq_er).trans hres_in
  have hstrip_bm : ∀ (Γ₀ : SymValTypedEnv T GF Eff pc) (b : Bool) (F₀ : BorShrFracMap)
      (ℓ₀ : LLBC.Loan) (w₀ : SymVal) (τ₀ : SymTy) (v₀ : LLBCVal),
      ownValLoanFracCore sc.env L' Γ₀ wit.Γ_symB wit.S γt b F₀ (.borrowMut ℓ₀ w₀) τ₀ v₀ =
        ownValLoanFracCore sc.env L' Γ₀ wit.Γ_symB wit.S γt b F₀ (.borrowMut ℓ₀ w₀) (ovsStripPatternsCore τ₀) v₀ := by
    intro Γ₀ b F₀ ℓ₀ w₀ τ₀ v₀; induction τ₀ with
    | pattern base pat ih =>
      conv => lhs; rw [ownValLoanFracCore.eq_def]
      exact ih
    | _ => rfl
  have hstrip_ov : ∀ (Γ₀ : SymValTypedEnv T GF Eff pc) (τ₀ : SymTy) (v₀ : LLBCVal),
      OwnValLoanFrac sc.env L' Γ₀ wit.Γ_symB wit.S γt F_sub
        (.borrowMut ℓ (.sym σ_in innerTy)) (ovsStripPatternsCore τ₀) v₀ ⊢@{IProp GF}
      OwnValLoanFrac sc.env L' Γ₀ wit.Γ_symB wit.S γt F_sub
        (.borrowMut ℓ (.sym σ_in innerTy)) τ₀ v₀ := by
    intro Γ₀ τ₀ v₀
    unfold OwnValLoanFrac
    rw [hstrip_bm Γ₀ true F_sub ℓ (.sym σ_in innerTy) τ₀ v₀]
  refine (OwnValLoanFrac_symB_of_get?_none_iff sc.env L' wit.Γ wit.Γ_symB wit.S γt F_sub
    σ (.ref ρ innerTy .Mut) τ_sub v_sub hget hnoIn).1.trans ?_
  rw [he, hstrip_bm wit.Γ false e.fracMap ℓ_old v_in τ_sub v_sub, hstrip]
  cases hsz : isUnsizedTarget sc.env inner_s with
  | false =>
    rw [ownValLoanFracCore.eq_def]; simp only [hsz, Bool.false_eq_true, ↓reduceIte]
    cases v_sub with
    | borrowRes ℓ_r => exact False.elim (hnotRes hsz ℓ_r rfl)
    | borrowMut ℓ' v_in_l =>
      iintro ⟨%hℓ', Hin⟩; subst hℓ'
      icases er_ownValLoanFrac_evalSymVal_symB_inner_to_hiOwnRel hstWf hcoh hcont hget he hev hpl hnbd
        heq_er hres_in L' e.fracMap.atInner v_in_l $$ Hin with ⟨%a_hi, %hrel, Hown⟩
      iexists a_hi
      isplitr; · ipureintro; exact hrel
      iapply (hstrip_ov (wit.Γ.insert σ_in H_in a_hi) τ_sub (.borrowMut (L' ℓ_old) v_in_l))
      rw [hstrip]
      iapply (OwnValLoanFrac_borrowMut_sized_iff sc.env L' (wit.Γ.insert σ_in H_in a_hi) wit.Γ_symB wit.S γt
        F_sub ℓ (.sym σ_in innerTy) ρ_s inner_s (.borrowMut (L' ℓ_old) v_in_l) hsz).mpr
      iexists v_in_l
      isplitr; · ipureintro; exact congrArg (fun ℓ₀ => LLBCVal.borrowMut ℓ₀ v_in_l) hL'_eq.symm
      iapply (OwnValLoanFrac_sym_iff sc.env L' (wit.Γ.insert σ_in H_in a_hi) wit.Γ_symB wit.S γt
        F_sub.atInner σ_in innerTy inner_s v_in_l a_hi hres_s
        (SymValTypedEnv.binds_insert_self wit.Γ σ_in H_in a_hi)).mpr
      iexact Hown
    | _ => dsimp only; iintro %hf; cases hf
  | true =>
    obtain ⟨hsem, hunsized⟩ := er_unsizedSem_of_resolve? sc.env hsz hres_s
    rw [ownValLoanFracCore.eq_def]; simp only [hsz, ↓reduceIte, hsem]
    iintro ⟨%ℓ_w, %p', %v_in_l, %hv, #Haddr_w, Hdisj, Hpl, Hin⟩
    icases er_ownValLoanFrac_evalSymVal_symB_inner_to_hiOwnRel hstWf hcoh hcont hget he hev hpl hnbd
      heq_er hres_in L' e.fracMap.atInner v_in_l $$ Hin with ⟨%a_hi, %hrel, Hown⟩
    iexists a_hi
    isplitr; · ipureintro; exact hrel
    iapply (hstrip_ov (wit.Γ.insert σ_in H_in a_hi) τ_sub v_sub)
    rw [hstrip]
    iapply (OwnValLoanFrac_borrowMut_unsized_iff sc.env L' (wit.Γ.insert σ_in H_in a_hi) wit.Γ_symB wit.S γt
      F_sub ℓ (.sym σ_in innerTy) ρ_s inner_s v_sub hsem hunsized).mpr
    iexists ℓ_w, p', v_in_l
    isplitr; · ipureintro; exact hv
    isplitr; · iexact Haddr_w
    isplitl [Hdisj]
    · icases Hdisj with ⟨%heqw | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ha_thin, #Hpm, %⟨hm, hw, hal, _, haTy⟩⟩⟩
      · ileft; ipureintro; rw [hL'_eq]; exact heqw
      · iright; iexists p_thin, N, arrMiniTy, id, off
        isplitr; · rw [hL'_eq]; iexact Ha_thin
        isplitr; · iexact Hpm
        ipureintro; exact ⟨hm, hw, hal, trivial, haTy⟩
    isplitl [Hpl]; · iexact Hpl
    iapply (OwnValLoanFrac_sym_iff sc.env L' (wit.Γ.insert σ_in H_in a_hi) wit.Γ_symB wit.S γt
      F_sub.atInner σ_in innerTy inner_s v_in_l a_hi hres_s
      (SymValTypedEnv.binds_insert_self wit.Γ σ_in H_in a_hi)).mpr
    iexact Hown

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Deterministic hole-type walker for `C : SymValCtx` along `τ : SymTy`, matching `OwnValLoanFrac`. -/
def erSymValCtxHoleTy? (krate : Crate) : SymValCtx → SymTy → Option SymTy
  | .hole, τ => some τ
  | .box C_i, τ =>
    match ovsStripPatternsCore τ with
    | .box innerTy => erSymValCtxHoleTy? krate C_i innerTy
    | _ => none
  | .borrowMut _ C_i, τ =>
    match ovsStripPatternsCore τ with
    | .ref _ innerTy .Mut => erSymValCtxHoleTy? krate C_i innerTy
    | _ => none
  | .loanShr _ C_i, τ => erSymValCtxHoleTy? krate C_i τ
  | .tuple pre C_i _, τ =>
    match ovsStripPatternsCore τ with
    | .tuple τs => τs[pre.length]?.bind (erSymValCtxHoleTy? krate C_i)
    | .adt id rs ts cs trs =>
      (structFieldSymTys? krate id rs ts cs trs).bind fun fTys =>
        fTys[pre.length]?.bind (erSymValCtxHoleTy? krate C_i)
    | _ => none
  | .variant tyId vid disc pre C_i _, τ =>
    match ovsStripPatternsCore τ with
    | .adt id rs ts cs trs =>
      if tyId == id then
        (enumVariantFieldSymTys? krate id vid disc rs ts cs trs).bind fun vTys =>
          vTys[pre.length]?.bind (erSymValCtxHoleTy? krate C_i)
      else none
    | _ => none
  | .array _ _ C_i _, τ | .slice _ _ C_i _, τ =>
    match ovsStripPatternsCore τ with
    | .array el _ | .slice el => erSymValCtxHoleTy? krate C_i el
    | _ => none

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem erSymValCtxHoleTy?_pattern_of_ne_hole (krate : Crate) {C : SymValCtx}
    (hne : C ≠ .hole) (hnl : ∀ ℓ C', C ≠ .loanShr ℓ C') (b : SymTy) (pat : TypePattern) :
    erSymValCtxHoleTy? krate C (.pattern b pat) = erSymValCtxHoleTy? krate C b := by
  cases C with
  | hole => exact absurd rfl hne
  | loanShr ℓ C' => exact absurd rfl (hnl ℓ C')
  | _ => simp [erSymValCtxHoleTy?, ovsStripPatternsCore]

/-- Pure reachable-state coherence tying `.symB σ (.ref ρ innerTy .Shared)` to active loan-side
    projectors on `σ`: because `.ref ρ₀ inner₀ .Shared` never carries a backward give-back slot
    (`giveBackSlotTy? [r] = none`), every active loan-side projector on `σ` has `giveBackSlotTy? [r] = none`. -/
def SymBProjLoansShrCoherent (Ω : SymState) : Prop :=
  ∀ (σ : SymId) (ρ : RegionVar) (innerTy : SymTy),
    SymStateHasSymBTy Ω σ (.ref ρ innerTy .Shared) →
    ∀ A ∈ Ω.abs, ∀ e ∈ A.entries,
      e.symId? = some σ → e.isActiveLoan = true →
      ∀ r ∈ e.regions, ∀ ty_e, e.ty? = some ty_e →
        ty_e.giveBackSlotTy? [r] = none

private theorem er_focus_pattern_peel {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {C : SymValCtx} {v_hole : SymVal}
    (hne : C ≠ .hole) (hnl : ∀ ℓ C', C ≠ .loanShr ℓ C')
    (hnot_w : ∀ v_hole' : SymVal, ∀ t ℓ σ snap,
      C.plug v_hole' ≠ .bot t ∧ C.plug v_hole' ≠ .loanMut ℓ t ∧
      C.plug v_hole' ≠ .ignored t ∧ C.plug v_hole' ≠ .sym σ t ∧
      C.plug v_hole' ≠ .symB σ t ∧ C.plug v_hole' ≠ .loanShr ℓ snap)
    {F : BorShrFracMap} {τ : SymTy} {v_llbc : LLBCVal}
    {P : SymTy → LLBCVal → IProp GF}
    (hbody : OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) (ovsStripPatternsCore τ) v_llbc ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
        ⌜erSymValCtxHoleTy? env.krate C (ovsStripPatternsCore τ) = some τ_sub⌝ ∗
        P τ_sub v_sub ∗
        ∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
          (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
          (F_hole' : BorShrFracMap) (v_hole' : SymVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S' ∧
           (∀ ℓ, ctxEnclosesLoanShr ℓ C = true → S'.ownsSnapFn (L' ℓ) = false) ∧
           (∀ et es, v_hole' ≠ .slice et es)⌝ -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') (ovsStripPatternsCore τ) v_llbc) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
        ⌜erSymValCtxHoleTy? env.krate C τ = some τ_sub⌝ ∗
        P τ_sub v_sub ∗
        ∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
          (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
          (F_hole' : BorShrFracMap) (v_hole' : SymVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S' ∧
           (∀ ℓ, ctxEnclosesLoanShr ℓ C = true → S'.ownsSnapFn (L' ℓ) = false) ∧
           (∀ et es, v_hole' ≠ .slice et es)⌝ -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') τ v_llbc := by
  induction τ with
  | pattern base pat ih =>
    have h1 := (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat v_llbc (hnot_w v_hole)).1
    refine h1.trans ((ih hbody).trans ?_)
    iintro ⟨%τ_sub, %v_sub, %hhole, HP, Hw⟩
    iexists τ_sub, v_sub
    isplitr; · ipureintro; rwa [erSymValCtxHoleTy?_pattern_of_ne_hole env.krate hne hnl base pat]
    isplitl [HP]; · iexact HP
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %hcond Hsub'
    iapply (OwnValLoanFrac_pattern_iff env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') base pat v_llbc (hnot_w v_hole')).2
    iapply Hw $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %hcond Hsub'
  | _ => exact hbody

private theorem er_list_split_at {α : Type} (xs : List α) (k : Nat) (hk : k < xs.length) :
    xs = xs.take k ++ xs[k] :: xs.drop (k + 1) ∧
    (xs.take k).length = k ∧
    xs[k]? = some xs[k] := by
  refine ⟨?_, List.length_take_of_le (Nat.le_of_lt hk), List.getElem?_eq_getElem hk⟩
  conv => lhs; rw [← List.take_append_drop k xs, List.drop_eq_getElem_cons hk]

private theorem er_ovsCtxPreserves_sub {C_outer C_i : SymValCtx}
    {L L' : LLBC.Loan → LLBC.Loan} {Γ Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc}
    (h : OvsCtxPreserves C_outer L L' Γ Γ' Γ_symB Γ_symB' S S')
    (hsub : ∀ {f : SymVal → List Nat} {bm ls : LLBC.Loan → List Nat} {x : Nat},
      x ∈ collectInCtx f bm ls C_i → x ∈ collectInCtx f bm ls C_outer) :
    OvsCtxPreserves C_i L L' Γ Γ' Γ_symB Γ_symB' S S' :=
  ⟨fun ℓ hl => h.1 ℓ (hsub hl),
   fun σ hs => h.2.1 σ (hsub hs),
   fun σ hs => h.2.2.1 σ (hsub hs),
   fun σ e hs hg => h.2.2.2.1 σ e (hsub hs) hg,
   fun ℓ ho => h.2.2.2.2 ℓ (ho.elim (fun a => .inl (hsub a))
     (fun b => b.elim (fun b1 => .inr (.inl (hsub b1))) (fun b2 => .inr (.inr (hsub b2)))))⟩

private theorem er_focus_list_mid_step {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (C_outer C_i : SymValCtx) (pre post : List SymVal) (F : BorShrFracMap)
    (v_hole : SymVal) (τs τ_pre : List SymTy) (τ_mid : SymTy) (τ_post : List SymTy)
    (vs : List LLBCVal) (τ_outer : SymTy) (v_llbc : LLBCVal)
    (hτ_eq : τs = τ_pre ++ τ_mid :: τ_post)
    (hk_v : pre.length < vs.length) (hτ_tk : τ_pre.length = pre.length)
    (hhole_eq : erSymValCtxHoleTy? env.krate C_outer τ_outer = erSymValCtxHoleTy? env.krate C_i τ_mid)
    (hpath_eq : symValCtxPath C_outer = pre.length :: symValCtxPath C_i)
    (hencl_eq : ∀ ℓ, ctxEnclosesLoanShr ℓ C_outer = ctxEnclosesLoanShr ℓ C_i)
    (hctx_to_t : ∀ L' Γ' Γ_symB' S',
      OvsCtxPreserves C_outer L L' Γ Γ' Γ_symB Γ_symB' S S' →
      OvsCtxPreserves (.tuple pre C_i post) L L' Γ Γ' Γ_symB Γ_symB' S S')
    (ih : OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) (C_i.plug v_hole) τ_mid vs[pre.length] ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
        ⌜erSymValCtxHoleTy? env.krate C_i τ_mid = some τ_sub⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt ((F.atIdx pre.length).atCtx C_i) v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal),
          ⌜OvsCtxPreserves C_i L L' Γ Γ' Γ_symB Γ_symB' S S' ∧
           (∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → S'.ownsSnapFn (L' ℓ) = false) ∧
           (∀ et es, v_hole' ≠ .slice et es)⌝ -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt ((F.atIdx pre.length).plugCtx C_i F_hole') (C_i.plug v_hole') τ_mid vs[pre.length]))
    (hbuild : ∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
        (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
        (F_hole' : BorShrFracMap) (v_hole' : SymVal),
      OwnValLoanFracList env L' Γ' Γ_symB' S' γt (F.plugCtx C_outer F_hole') 0
        (pre ++ C_i.plug v_hole' :: post) τs vs ⊢@{IProp GF}
      OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C_outer F_hole') (C_outer.plug v_hole') τ_outer v_llbc)
    (hatCtx_eq : F.atCtx C_outer = (F.atIdx pre.length).atCtx C_i) :
    OwnValLoanFracList env L Γ Γ_symB S γt F 0
        (pre ++ C_i.plug v_hole :: post) τs vs ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
        ⌜erSymValCtxHoleTy? env.krate C_outer τ_outer = some τ_sub⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C_outer) v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal),
          ⌜OvsCtxPreserves C_outer L L' Γ Γ' Γ_symB Γ_symB' S S' ∧
           (∀ ℓ, ctxEnclosesLoanShr ℓ C_outer = true → S'.ownsSnapFn (L' ℓ) = false) ∧
           (∀ et es, v_hole' ≠ .slice et es)⌝ -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C_outer F_hole') (C_outer.plug v_hole') τ_outer v_llbc) := by
  obtain ⟨hv_eq, hv_tk, _⟩ := er_list_split_at vs pre.length hk_v
  have hfocus : OwnValLoanFracList env L Γ Γ_symB S γt F 0 (pre ++ C_i.plug v_hole :: post) τs vs ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) (C_i.plug v_hole) τ_mid vs[pre.length] ∗
        (OwnValLoanFracList env L Γ Γ_symB S γt F 0 pre τ_pre (vs.take pre.length) ∗
         OwnValLoanFracList env L Γ Γ_symB S γt F (pre.length + 1) post τ_post (vs.drop (pre.length + 1))) := by
    conv => lhs; rw [hτ_eq, hv_eq]
    exact (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post
      τ_pre τ_mid τ_post (vs.take pre.length) vs[pre.length] (vs.drop (pre.length + 1)) hτ_tk hv_tk).1
  iintro Hlist
  icases hfocus $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
  icases ih $$ Hmid with ⟨%τ_sub, %v_sub, %hh, Hsub, Hwand⟩
  iexists τ_sub, v_sub
  isplitr; · ipureintro; rw [hhole_eq]; exact hh
  isplitl [Hsub]; · rw [hatCtx_eq]; iexact Hsub
  iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %⟨hctx, hno', hsz'⟩ Hsub'
  have hctx_t := hctx_to_t L' Γ' Γ_symB' S' hctx
  ihave Hmid' := Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' [] Hsub'
  · ipureintro; exact ⟨ovs_inner_hctx_of_list hctx_t, fun ℓ h => hno' ℓ ((hencl_eq ℓ).trans h), hsz'⟩
  iapply hbuild L' Γ' Γ_symB' S' F_hole' v_hole'
  let vs1 := vs.take pre.length
  let v_mid := vs[pre.length]
  let vs2 := vs.drop (pre.length + 1)
  have hv_eq' : vs = vs1 ++ v_mid :: vs2 := hv_eq
  have hplug : OwnValLoanFrac env L' Γ' Γ_symB' S' γt ((F.atIdx pre.length).plugCtx C_i F_hole') (C_i.plug v_hole') τ_mid v_mid -∗
      OwnValLoanFracList env L Γ Γ_symB S γt F 0 pre τ_pre vs1 -∗
      OwnValLoanFracList env L Γ Γ_symB S γt F (pre.length + 1) post τ_post vs2 -∗
      OwnValLoanFracList env L' Γ' Γ_symB' S' γt (F.plugCtx C_outer F_hole') 0 (pre ++ C_i.plug v_hole' :: post) τs vs := by
    unfold BorShrFracMap.plugCtx; rw [hpath_eq, hτ_eq, hv_eq']
    exact ovsOwnValLoanFracList_plug_at0 env γt pre (C_i.plug v_hole') post
      τ_pre τ_mid τ_post vs1 v_mid vs2
      C_i F_hole' hτ_tk hv_tk (ovs_list_hctx_of_ctx hctx_t)
  iapply hplug $$ Hmid' Hpre Hpost

/-- Unified 1-hole focus & plug theorem for `OwnValLoanFrac` supporting ALL `SymValCtx` constructors
    (including `.borrowMut` sized/unsized and `.loanShr` unpinned or `.compound` with `ownsSnap = false`),
    producing `erSymValCtxHoleTy? env.krate C τ = some τ_sub` and updating `(L, Γ, Γ_symB, S, F)` to
    `(L', Γ', Γ_symB', S', F.plugCtx C F_hole')` at fixed Layer-3 `v_llbc`. -/
theorem er_focus_ctx_holeTy_plug {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc} :
    ∀ (C : SymValCtx) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
      (∀ ℓ, ctxEnclosesLoanShr ℓ C = true → S.ownsSnapFn (L ℓ) = false) →
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          ⌜erSymValCtxHoleTy? env.krate C τ = some τ_sub⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
          (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
             (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
             (F_hole' : BorShrFracMap) (v_hole' : SymVal),
            ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S' ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ C = true → S'.ownsSnapFn (L' ℓ) = false) ∧
             (∀ et es, v_hole' ≠ .slice et es)⌝ -∗
            OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') τ v_llbc)
  | .hole, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, _ => by
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole, BorShrFracMap.plugCtx_hole, erSymValCtxHoleTy?]
    iintro H; iexists τ, v_llbc
    isplitr; · ipureintro; rfl
    isplitl [H]; · iexact H
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' _ H'; iexact H'
  | .loanShr ℓ C_i, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno => by
    have hns : S.ownsSnapFn (L ℓ) = false := hno ℓ (by simp [ctxEnclosesLoanShr])
    have hno_in : ∀ ℓ', ctxEnclosesLoanShr ℓ' C_i = true → S.ownsSnapFn (L ℓ') = false :=
      fun ℓ' h => hno ℓ' (by simp [ctxEnclosesLoanShr, h])
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_loanShr, erSymValCtxHoleTy?]
    have hfg : ∀ F_h, (F.plugCtx (.loanShr ℓ C_i) F_h).atInner = F.atInner.plugCtx C_i F_h := fun F_h => by
      simpa [BorShrFracMap.atInner, BorShrFracMap.plugCtx] using
        BorShrFracMap.plugPath_atIdx_eq_plugCtx 0 C_i F F_h
    cases hp : S.get? (L ℓ) with
    | none =>
      refine (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v_hole) τ v_llbc hp).1.trans ?_
      iintro ⟨%u_snap, %hv, Hmid⟩
      icases (er_focus_ctx_holeTy_plug C_i Γ Γ_symB γt F.atInner v_hole τ u_snap hno_in) $$ Hmid with
        ⟨%τ_sub, %v_sub, %hh, Hsub, Hwand⟩
      iexists τ_sub, v_sub
      isplitr; · ipureintro; exact hh
      isplitl [Hsub]; · iexact Hsub
      iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %⟨hctx, hno', hsz'⟩ Hsub'
      have hL_ℓ : L' ℓ = L ℓ := hctx.1 ℓ (by simp [loansInCtx, collectInCtx])
      have hS_ℓ : S'.get? (L' ℓ) = none :=
        (hctx.2.2.2.2 ℓ (.inl (by simp [shrLoansInCtx, collectInCtx]))).trans hp
      iapply (OwnValLoanFrac_loanShr_unfolded_iff env L' Γ' Γ_symB' S' γt
        (F.plugCtx (.loanShr ℓ C_i) F_hole') ℓ (C_i.plug v_hole') τ v_llbc hS_ℓ).2
      iexists u_snap; isplitr; · ipureintro; rw [hL_ℓ]; exact hv
      rw [hfg F_hole']
      iapply Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' [] Hsub'
      ipureintro
      exact ⟨er_ovsCtxPreserves_sub hctx (by intro _ _ _ _ hx; simp [collectInCtx, hx]),
        fun ℓ' hl => hno' ℓ' (by simp [ctxEnclosesLoanShr, hl]), hsz'⟩
    | some pin =>
      have hos : pin.ownsSnap = false := by simpa [ShrLoanPin.ownsSnapFn, hp] using hns
      refine (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v_hole) τ v_llbc hp hos).1.trans ?_
      iintro ⟨%hv, Hmid⟩
      icases (er_focus_ctx_holeTy_plug C_i Γ Γ_symB γt F.atInner v_hole τ pin.valLlbc hno_in) $$ Hmid with
        ⟨%τ_sub, %v_sub, %hh, Hsub, Hwand⟩
      iexists τ_sub, v_sub
      isplitr; · ipureintro; exact hh
      isplitl [Hsub]; · iexact Hsub
      iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %⟨hctx, hno', hsz'⟩ Hsub'
      have hL_ℓ : L' ℓ = L ℓ := hctx.1 ℓ (by simp [loansInCtx, collectInCtx])
      have hS_ℓ : S'.get? (L' ℓ) = some pin :=
        (hctx.2.2.2.2 ℓ (.inl (by simp [shrLoansInCtx, collectInCtx]))).trans hp
      iapply (OwnValLoanFrac_loanShr_compound_iff env L' Γ' Γ_symB' S' γt
        (F.plugCtx (.loanShr ℓ C_i) F_hole') ℓ (C_i.plug v_hole') τ v_llbc hS_ℓ hos).2
      isplitr; · ipureintro; rw [hL_ℓ]; exact hv
      rw [hfg F_hole']
      iapply Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' [] Hsub'
      ipureintro
      exact ⟨er_ovsCtxPreserves_sub hctx (by intro _ _ _ _ hx; simp [collectInCtx, hx]),
        fun ℓ' hl => hno' ℓ' (by simp [ctxEnclosesLoanShr, hl]), hsz'⟩
  | .box C_i, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno => by
    refine er_focus_pattern_peel (by nofun) (fun _ _ => by nofun)
      (fun w => ovs_pattern_hnot_of_plug (v_hole := w) (by nofun) (fun _ _ => by nofun)) ?_
    cases hst : ovsStripPatternsCore τ with
    | box innerTy =>
      cases v_llbc with
      | box p_heap inner_v =>
        simp only [SymValCtx.plug, BorShrFracMap.atCtx_box]
        have hhole_eq : erSymValCtxHoleTy? env.krate (.box C_i) (.box innerTy) = erSymValCtxHoleTy? env.krate C_i innerTy := rfl
        have hfg : ∀ F_h, (F.plugCtx (.box C_i) F_h).atInner = F.atInner.plugCtx C_i F_h := fun F_h => by
          simpa [BorShrFracMap.atInner, BorShrFracMap.plugCtx] using
            BorShrFracMap.plugPath_atIdx_eq_plugCtx 0 C_i F F_h
        refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).1.trans ?_
        refine (er_focus_ctx_holeTy_plug C_i Γ Γ_symB γt F.atInner v_hole innerTy inner_v hno).trans ?_
        iintro ⟨%τ_sub, %v_sub, %hh, Hsub, Hwand⟩
        iexists τ_sub, v_sub
        isplitr; · ipureintro; rw [hhole_eq]; exact hh
        isplitl [Hsub]; · iexact Hsub
        iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %⟨hctx, hno', hsz'⟩ Hsub'
        iapply (OwnValLoanFrac_box_iff env L' Γ' Γ_symB' S' γt
          (F.plugCtx (.box C_i) F_hole') (C_i.plug v_hole') innerTy p_heap inner_v).2
        rw [hfg F_hole']
        iapply Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' [] Hsub'
        ipureintro
        exact ⟨er_ovsCtxPreserves_sub hctx (by intro _ _ _ _ hx; simpa [collectInCtx] using hx), hno', hsz'⟩
      | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | pattern b p => exact False.elim (ovsStripPatterns_not_pattern τ b p (ovsStripPatterns_eq_core τ ▸ hst))
    | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .borrowMut ℓ C_i, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno => by
    refine er_focus_pattern_peel (by nofun) (fun _ _ => by nofun)
      (fun w => ovs_pattern_hnot_of_plug (v_hole := w) (by nofun) (fun _ _ => by nofun)) ?_
    cases hst : ovsStripPatternsCore τ with
    | ref ρ innerTy rk =>
      cases rk with
      | Shared => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | Mut =>
        simp only [SymValCtx.plug, BorShrFracMap.atCtx_borrowMut]
        have hhole_eq : erSymValCtxHoleTy? env.krate (.borrowMut ℓ C_i) (.ref ρ innerTy .Mut) =
            erSymValCtxHoleTy? env.krate C_i innerTy := rfl
        have hfg : ∀ F_h, (F.plugCtx (.borrowMut ℓ C_i) F_h).atInner = F.atInner.plugCtx C_i F_h := fun F_h => by
          simpa [BorShrFracMap.atInner, BorShrFracMap.plugCtx] using
            BorShrFracMap.plugPath_atIdx_eq_plugCtx 0 C_i F F_h
        cases hsz : isUnsizedTarget env innerTy with
        | false =>
          refine (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v_hole) ρ innerTy v_llbc hsz).1.trans ?_
          iintro ⟨%v_in, %heq, Hmid⟩
          icases (er_focus_ctx_holeTy_plug C_i Γ Γ_symB γt F.atInner v_hole innerTy v_in hno) $$ Hmid with
            ⟨%τ_sub, %v_sub, %hh, Hsub, Hwand⟩
          iexists τ_sub, v_sub
          isplitr; · ipureintro; rw [hhole_eq]; exact hh
          isplitl [Hsub]; · iexact Hsub
          iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %⟨hctx, hno', hsz'⟩ Hsub'
          have hL_ℓ : L' ℓ = L ℓ := hctx.1 ℓ (by simp [loansInCtx, collectInCtx])
          iapply (OwnValLoanFrac_borrowMut_sized_iff env L' Γ' Γ_symB' S' γt
            (F.plugCtx (.borrowMut ℓ C_i) F_hole') ℓ (C_i.plug v_hole') ρ innerTy v_llbc hsz).2
          iexists v_in; isplitr; · ipureintro; rw [hL_ℓ]; exact heq
          rw [hfg F_hole']
          iapply Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' [] Hsub'
          ipureintro
          exact ⟨er_ovsCtxPreserves_sub hctx (by intro _ _ _ _ hx; simp [collectInCtx, hx]), hno', hsz'⟩
        | true =>
          cases hsem : env.resolveSem? innerTy with
          | none =>
            unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hsz, hsem]; iintro %hf; cases hf
          | some I =>
            have hunsized : I.resolvedTy.pointee.layout.isSized = false := by
              simp only [isUnsizedTarget, hsem, Bool.not_eq_true'] at hsz; exact hsz
            by_cases hC : C_i = .hole
            · subst hC
              simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole]
              refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ v_hole ρ innerTy v_llbc hsem hunsized).1.trans ?_
              iintro ⟨%ℓ_w, %p', %v_in, %hv, #Haddr, Hdisj, Hpl, Hmid⟩
              iexists innerTy, v_in
              isplitr; · ipureintro; rfl
              isplitl [Hmid]; · iexact Hmid
              iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %⟨hctx, _, hnotSlice⟩ Hsub'
              have hL_ℓ : L' ℓ = L ℓ := hctx.1 ℓ (by simp [loansInCtx, collectInCtx])
              iapply (OwnValLoanFrac_borrowMut_unsized_iff env L' Γ' Γ_symB' S' γt
                (F.plugCtx (.borrowMut ℓ .hole) F_hole') ℓ v_hole' ρ innerTy v_llbc hsem hunsized).2
              iexists ℓ_w, p', v_in
              isplitr; · ipureintro; exact hv
              isplitr; · iexact Haddr
              isplitl [Hdisj]
              · icases Hdisj with (%hlw | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Hat, #Hpm, %⟨hm1, hm2, hm3, _, hm4⟩⟩)
                · ileft; ipureintro; rw [hL_ℓ]; exact hlw
                · iright; iexists p_thin, N, arrMiniTy, id, off
                  isplitr; · rw [hL_ℓ]; iexact Hat
                  isplitr; · iexact Hpm
                  ipureintro; refine ⟨hm1, hm2, hm3, ?_, hm4⟩
                  cases v_hole' with
                  | slice et es => exact absurd rfl (hnotSlice et es)
                  | _ => trivial
              isplitl [Hpl]; · iexact Hpl
              rw [hfg F_hole', BorShrFracMap.plugCtx_hole]; iexact Hsub'
            · refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v_hole) ρ innerTy v_llbc hsem hunsized).1.trans ?_
              iintro ⟨%ℓ_w, %p', %v_in, %hv, #Haddr, Hdisj, Hpl, Hmid⟩
              icases (er_focus_ctx_holeTy_plug C_i Γ Γ_symB γt F.atInner v_hole innerTy v_in hno) $$ Hmid with
                ⟨%τ_sub, %v_sub, %hh, Hsub, Hwand⟩
              iexists τ_sub, v_sub
              isplitr; · ipureintro; rw [hhole_eq]; exact hh
              isplitl [Hsub]; · iexact Hsub
              iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %⟨hctx, hno', hsz'⟩ Hsub'
              have hL_ℓ : L' ℓ = L ℓ := hctx.1 ℓ (by simp [loansInCtx, collectInCtx])
              iapply (OwnValLoanFrac_borrowMut_unsized_iff env L' Γ' Γ_symB' S' γt
                (F.plugCtx (.borrowMut ℓ C_i) F_hole') ℓ (C_i.plug v_hole') ρ innerTy v_llbc hsem hunsized).2
              iexists ℓ_w, p', v_in
              isplitr; · ipureintro; exact hv
              isplitr; · iexact Haddr
              isplitl [Hdisj]
              · icases Hdisj with (%hlw | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Hat, #Hpm, %⟨hm1, hm2, hm3, hmatch, hm4⟩⟩)
                · ileft; ipureintro; rw [hL_ℓ]; exact hlw
                · iright; iexists p_thin, N, arrMiniTy, id, off
                  isplitr; · rw [hL_ℓ]; iexact Hat
                  isplitr; · iexact Hpm
                  ipureintro; refine ⟨hm1, hm2, hm3, ?_, hm4⟩
                  cases C_i with
                  | hole => exact absurd rfl hC
                  | slice _ pre _ post => simp [SymValCtx.plug] at hmatch ⊢; exact hmatch
                  | box _ | borrowMut _ _ | loanShr _ _ | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ =>
                    simp [SymValCtx.plug] at hmatch ⊢
              isplitl [Hpl]; · iexact Hpl
              rw [hfg F_hole']
              iapply Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' [] Hsub'
              ipureintro
              exact ⟨er_ovsCtxPreserves_sub hctx (by intro _ _ _ _ hx; simp [collectInCtx, hx]), hno', hsz'⟩
    | pattern b p => exact False.elim (ovsStripPatterns_not_pattern τ b p (ovsStripPatterns_eq_core τ ▸ hst))
    | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .tuple pre C_i post, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno => by
    refine er_focus_pattern_peel (by nofun) (fun _ _ => by nofun)
      (fun w => ovs_pattern_hnot_of_plug (v_hole := w) (by nofun) (fun _ _ => by nofun)) ?_
    cases hst : ovsStripPatternsCore τ with
    | tuple τs =>
      cases v_llbc with
      | tuple vs =>
        refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) τs vs).1.trans ?_
        iintro ⟨%⟨hlen_τ, hlen_v⟩, Hlist⟩
        have hk_τ : pre.length < τs.length := by simp at hlen_τ; omega
        have hk_v : pre.length < vs.length := by simp at hlen_v; omega
        obtain ⟨hτ_eq, hτ_tk, hτ_get⟩ := er_list_split_at τs pre.length hk_τ
        iapply (er_focus_list_mid_step (.tuple pre C_i post) C_i pre post F v_hole
          τs (τs.take pre.length) τs[pre.length] (τs.drop (pre.length + 1)) vs (.tuple τs) (.tuple vs)
          hτ_eq hk_v hτ_tk (by simp [erSymValCtxHoleTy?, ovsStripPatternsCore, hτ_get]) rfl (fun _ => rfl)
          (fun _ _ _ _ h => h)
          (er_focus_ctx_holeTy_plug (env := env) C_i Γ Γ_symB γt (F.atIdx pre.length) v_hole τs[pre.length] vs[pre.length] hno)
          (fun L' Γ' Γ_symB' S' F_hole' v_hole' => by
            simp only [SymValCtx.plug]
            iintro Hl; iapply (OwnValLoanFrac_tuple_iff env L' Γ' Γ_symB' S' γt
              (F.plugCtx (.tuple pre C_i post) F_hole') (pre ++ C_i.plug v_hole' :: post) τs vs).2
            isplitr; · { ipureintro; simp at hlen_τ hlen_v ⊢; exact ⟨hlen_τ, hlen_v⟩ }
            iexact Hl)
          (BorShrFracMap.atCtx_tuple pre C_i post F)) $$ Hlist
      | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | adt id rs ts cs trs =>
      cases v_llbc with
      | tuple vs =>
        cases hsf : structFieldSymTys? env.krate id rs ts cs trs with
        | none =>
          simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hsf]
          iintro %hf; cases hf
        | some fTys =>
          refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) id rs ts cs trs vs hsf).1.trans ?_
          iintro ⟨%⟨hlen_τ, hlen_v⟩, Hlist⟩
          have hk_τ : pre.length < fTys.length := by simp at hlen_τ; omega
          have hk_v : pre.length < vs.length := by simp at hlen_v; omega
          obtain ⟨hτ_eq, hτ_tk, hτ_get⟩ := er_list_split_at fTys pre.length hk_τ
          iapply (er_focus_list_mid_step (.tuple pre C_i post) C_i pre post F v_hole
            fTys (fTys.take pre.length) fTys[pre.length] (fTys.drop (pre.length + 1)) vs (.adt id rs ts cs trs) (.tuple vs)
            hτ_eq hk_v hτ_tk (by simp [erSymValCtxHoleTy?, ovsStripPatternsCore, hsf, hτ_get]) rfl (fun _ => rfl)
            (fun _ _ _ _ h => h)
            (er_focus_ctx_holeTy_plug (env := env) C_i Γ Γ_symB γt (F.atIdx pre.length) v_hole fTys[pre.length] vs[pre.length] hno)
            (fun L' Γ' Γ_symB' S' F_hole' v_hole' => by
              simp only [SymValCtx.plug]
              iintro Hl; iapply (OwnValLoanFrac_struct_iff env L' Γ' Γ_symB' S' γt
                (F.plugCtx (.tuple pre C_i post) F_hole') (pre ++ C_i.plug v_hole' :: post) id rs ts cs trs vs hsf).2
              isplitr; · { ipureintro; simp at hlen_τ hlen_v ⊢; exact ⟨hlen_τ, hlen_v⟩ }
              iexact Hl)
            (BorShrFracMap.atCtx_tuple pre C_i post F)) $$ Hlist
      | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | pattern b p => exact False.elim (ovsStripPatterns_not_pattern τ b p (ovsStripPatterns_eq_core τ ▸ hst))
    | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .variant tyId vid disc pre C_i post, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno => by
    refine er_focus_pattern_peel (by nofun) (fun _ _ => by nofun)
      (fun w => ovs_pattern_hnot_of_plug (v_hole := w) (by nofun) (fun _ _ => by nofun)) ?_
    cases hst : ovsStripPatternsCore τ with
    | adt id rs ts cs trs =>
      cases v_llbc with
      | variant d' vs =>
        by_cases hid : tyId = id ∧ disc = d'
        · rcases hid with ⟨rfl, rfl⟩
          cases hev : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
          | none =>
            simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hev]
            iintro %hf; cases hf
          | some vTys =>
            refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc
              (pre ++ C_i.plug v_hole :: post) rs ts cs trs vs hev).1.trans ?_
            iintro ⟨%⟨hlen_τ, hlen_v⟩, Hlist⟩
            have hk_τ : pre.length < vTys.length := by simp at hlen_τ; omega
            have hk_v : pre.length < vs.length := by simp at hlen_v; omega
            obtain ⟨hτ_eq, hτ_tk, hτ_get⟩ := er_list_split_at vTys pre.length hk_τ
            iapply (er_focus_list_mid_step (.variant tyId vid disc pre C_i post) C_i pre post F v_hole
              vTys (vTys.take pre.length) vTys[pre.length] (vTys.drop (pre.length + 1)) vs (.adt tyId rs ts cs trs) (.variant disc vs)
              hτ_eq hk_v hτ_tk (by simp [erSymValCtxHoleTy?, ovsStripPatternsCore, hev, hτ_get]) rfl (fun _ => rfl)
              (fun _ _ _ _ h => er_ovsCtxPreserves_sub h (fun hx => hx))
              (er_focus_ctx_holeTy_plug (env := env) C_i Γ Γ_symB γt (F.atIdx pre.length) v_hole vTys[pre.length] vs[pre.length] hno)
              (fun L' Γ' Γ_symB' S' F_hole' v_hole' => by
                simp only [SymValCtx.plug]
                iintro Hl; iapply (OwnValLoanFrac_variant_iff env L' Γ' Γ_symB' S' γt
                  (F.plugCtx (.variant tyId vid disc pre C_i post) F_hole') tyId vid disc
                  (pre ++ C_i.plug v_hole' :: post) rs ts cs trs vs hev).2
                isplitr; · { ipureintro; simp at hlen_τ hlen_v ⊢; exact ⟨hlen_τ, hlen_v⟩ }
                iexact Hl)
              (BorShrFracMap.atCtx_variant tyId vid disc pre C_i post F)) $$ Hlist
        · simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
          have hbf : (tyId == id && disc == d') = false := by
            apply Bool.eq_false_iff.mpr; simp [beq_iff_eq]; exact fun h1 h2 => hid ⟨h1, h2⟩
          simp [hbf]; iintro %hf; cases hf
      | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | pattern b p => exact False.elim (ovsStripPatterns_not_pattern τ b p (ovsStripPatterns_eq_core τ ▸ hst))
    | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .array elemTy pre C_i post, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno => by
    refine er_focus_pattern_peel (by nofun) (fun _ _ => by nofun)
      (fun w => ovs_pattern_hnot_of_plug (v_hole := w) (by nofun) (fun _ _ => by nofun)) ?_
    cases hst : ovsStripPatternsCore τ with
    | array elemTy' len =>
      cases v_llbc with
      | array vs =>
        refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' (pre ++ C_i.plug v_hole :: post) len vs).1.trans ?_
        iintro ⟨%⟨hlen_τ, hlen_v⟩, Hlist⟩
        have hk_v : pre.length < vs.length := by simp at hlen_v; omega
        have hrep : ∀ w : SymVal, List.replicate (pre ++ w :: post).length elemTy' =
            List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' := fun w => by
          rw [show (pre ++ w :: post).length = pre.length + 1 + post.length by
            simp [Nat.add_assoc, Nat.add_comm 1 post.length]]
          exact ovs_replicate_split elemTy' pre.length post.length
        iapply (er_focus_list_mid_step (.array elemTy pre C_i post) C_i pre post F v_hole
          (List.replicate (pre ++ C_i.plug v_hole :: post).length elemTy')
          (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy') vs (.array elemTy' len) (.array vs)
          (hrep (C_i.plug v_hole)) hk_v (List.length_replicate ..) rfl rfl (fun _ => rfl)
          (fun _ _ _ _ h => er_ovsCtxPreserves_sub h (fun hx => hx))
          (er_focus_ctx_holeTy_plug (env := env) C_i Γ Γ_symB γt (F.atIdx pre.length) v_hole elemTy' vs[pre.length] hno)
          (fun L' Γ' Γ_symB' S' F_hole' v_hole' => by
            simp only [SymValCtx.plug]
            iintro Hl; iapply (OwnValLoanFrac_array_iff env L' Γ' Γ_symB' S' γt
              (F.plugCtx (.array elemTy pre C_i post) F_hole') elemTy elemTy' (pre ++ C_i.plug v_hole' :: post) len vs).2
            isplitr; · { ipureintro; simp at hlen_τ hlen_v ⊢; exact ⟨hlen_τ, hlen_v⟩ }
            rw [show (pre ++ C_i.plug v_hole' :: post).length = (pre ++ C_i.plug v_hole :: post).length by simp]
            iexact Hl)
          (BorShrFracMap.atCtx_array elemTy pre C_i post F)) $$ Hlist
      | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | pattern b p => exact False.elim (ovsStripPatterns_not_pattern τ b p (ovsStripPatterns_eq_core τ ▸ hst))
    | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .slice elemTy pre C_i post, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno => by
    refine er_focus_pattern_peel (by nofun) (fun _ _ => by nofun)
      (fun w => ovs_pattern_hnot_of_plug (v_hole := w) (by nofun) (fun _ _ => by nofun)) ?_
    have hrep : ∀ (elemTy' : SymTy) (w : SymVal), List.replicate (pre ++ w :: post).length elemTy' =
        List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' := fun elemTy' w => by
      rw [show (pre ++ w :: post).length = pre.length + 1 + post.length by
        simp [Nat.add_assoc, Nat.add_comm 1 post.length]]
      exact ovs_replicate_split elemTy' pre.length post.length
    cases hst : ovsStripPatternsCore τ with
    | slice elemTy' =>
      cases v_llbc with
      | slice vs =>
        refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' (pre ++ C_i.plug v_hole :: post) vs).1.trans ?_
        iintro ⟨%hlen_v, Hlist⟩
        have hk_v : pre.length < vs.length := by simp at hlen_v; omega
        iapply (er_focus_list_mid_step (.slice elemTy pre C_i post) C_i pre post F v_hole
          (List.replicate (pre ++ C_i.plug v_hole :: post).length elemTy')
          (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy') vs (.slice elemTy') (.slice vs)
          (hrep elemTy' (C_i.plug v_hole)) hk_v (List.length_replicate ..) rfl rfl (fun _ => rfl)
          (fun _ _ _ _ h => er_ovsCtxPreserves_sub h (fun hx => hx))
          (er_focus_ctx_holeTy_plug (env := env) C_i Γ Γ_symB γt (F.atIdx pre.length) v_hole elemTy' vs[pre.length] hno)
          (fun L' Γ' Γ_symB' S' F_hole' v_hole' => by
            simp only [SymValCtx.plug]
            iintro Hl; iapply (OwnValLoanFrac_slice_iff env L' Γ' Γ_symB' S' γt
              (F.plugCtx (.slice elemTy pre C_i post) F_hole') elemTy elemTy' (pre ++ C_i.plug v_hole' :: post) vs).2
            isplitr; · { ipureintro; simp at hlen_v ⊢; exact hlen_v }
            rw [show (pre ++ C_i.plug v_hole' :: post).length = (pre ++ C_i.plug v_hole :: post).length by simp]
            iexact Hl)
          (BorShrFracMap.atCtx_slice elemTy pre C_i post F)) $$ Hlist
      | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | array elemTy' len =>
      cases v_llbc with
      | array vs =>
        refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' (pre ++ C_i.plug v_hole :: post) len vs).1.trans ?_
        iintro ⟨%⟨hlen_τ, hlen_v⟩, Hlist⟩
        have hk_v : pre.length < vs.length := by simp at hlen_v; omega
        iapply (er_focus_list_mid_step (.slice elemTy pre C_i post) C_i pre post F v_hole
          (List.replicate (pre ++ C_i.plug v_hole :: post).length elemTy')
          (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy') vs (.array elemTy' len) (.array vs)
          (hrep elemTy' (C_i.plug v_hole)) hk_v (List.length_replicate ..) rfl rfl (fun _ => rfl)
          (fun _ _ _ _ h => er_ovsCtxPreserves_sub h (fun hx => hx))
          (er_focus_ctx_holeTy_plug (env := env) C_i Γ Γ_symB γt (F.atIdx pre.length) v_hole elemTy' vs[pre.length] hno)
          (fun L' Γ' Γ_symB' S' F_hole' v_hole' => by
            simp only [SymValCtx.plug]
            iintro Hl; iapply (OwnValLoanFrac_slice_at_array_iff env L' Γ' Γ_symB' S' γt
              (F.plugCtx (.slice elemTy pre C_i post) F_hole') elemTy elemTy' (pre ++ C_i.plug v_hole' :: post) len vs).2
            isplitr; · { ipureintro; simp at hlen_τ hlen_v ⊢; exact ⟨hlen_τ, hlen_v⟩ }
            rw [show (pre ++ C_i.plug v_hole' :: post).length = (pre ++ C_i.plug v_hole :: post).length by simp]
            iexact Hl)
          (BorShrFracMap.atCtx_slice elemTy pre C_i post F)) $$ Hlist
      | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | pattern b p => exact False.elim (ovsStripPatterns_not_pattern τ b p (ovsStripPatterns_eq_core τ ▸ hst))
    | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

end ExpandSymRefMutInst

end Aeneas.IrisWP
