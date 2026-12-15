/-
  Phase-2 Soundness for Abstraction Management `StateRelStepWithEnv` Steps
  (`Aeneas.IrisWP.StateRelSoundMerge`, Milestone `M54`).

  Upgrades `StateRelSoundMerge_stage.lean` against `OwnStateLedgerCore_p2_stage.lean` and
  `OwnStateCore_p2_stage.lean`:
  1. **Eager `.loanShr` (`InterpAbsShrDagEager`) & Symbolic `AbsShrLoanLedger`**:
     - `pushEmptyAbs`, `absPerm`, `absEndDupSharedBorrow`, `clearAbs` updated to
       3-conjunct `InterpAbsShrDagEager`, `SymBLeafCoherent`, `ExtRootLoanMapInj`, `wit.vals_symB`,
       symbolic `AbsShrLoanLedger`, 4-tuple `Qp` `extShrRetired`, and `wit.dynStatRes`.
     - `absEndSharedLoanDrop` uses `OwnAbsShrEntryEager.extract_loanShr_split` +
       `InterpAbsShrDagEager` + `e_drop.retTok` to **eliminate both `hshr_ext` and `hshr_rem`**.
     - `sm_shrCancel_absLedger_deposit_p2` matches entries symbolically by `e.ℓ_root`
       (`nodupRoot`, zero `rootInj` / `AbsHostedLoanShrPA` needed!).
  2. **Option `(A)` `noCrossWireMerge` (`MergeWireCompletenessOk` Eliminated)**:
     - Proves ALL 7 fields of `CharonWireCoherent` across `mergeAbs` and `mergeParentChild`
       (including 0-`canEnd` `innerOut_unsplit_complete_exact` & `innerIn_unreleased_complete_exact`)
       directly from `(hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)`,
       `hnoOrphan`, `hnoNestedParent`, and `hparentCanEnd`.
  3. **9-Field `CharonExtPinHook` (`[P1.6]`)**:
     Every rule supports `(extPin₁ extPin₂ : CharonExtPinHook T GF sc)` with `hExtPin`,
     plus default-hook corollaries matching `StateRelLeafHandlers`.
-/
import Proofs.Aeneas.IrisWP.OwnState
import Proofs.Aeneas.IrisWP.OwnStateMergeCore
import Proofs.Aeneas.Sym.StateWF.StateRelWFCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

/- Note: `noCrossWireMerge` (`hasInnerInBackingParent`, `hasInnerOutBackingParent`,
   `absHoldsNestedFor`) and `noDualNestedMutBorPostCancel` are imported directly from
   `Proofs.Aeneas.Sym.StateRelAndJoin` (via `Proofs.Aeneas.IrisWP.OwnState`). -/

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl TraitRef VariantDecl FieldDecl)
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

attribute [local simp] Rat.zero_add Rat.add_zero

/-! ## Section 1: Pure `SymState`, `SymEnvCoherence`, `FullRootLoanMapInj`, & `InterpAbsShrDagEager` Helpers -/

section Phase2MergeHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem sm_findAbs?_id {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (h : Ω.findAbs? aid = some A) : A.id = aid := by
  dsimp only [SymState.findAbs?] at h
  generalize Ω.abs = xs at h
  induction xs with
  | nil => simp at h
  | cons B Bs ih =>
    simp only [List.find?_cons] at h
    cases hb : B.id == aid
    · simp only [hb] at h; exact ih h
    · simp only [hb, Option.some.injEq] at h; subst h; exact beq_iff_eq.mp hb

theorem sm_updateAbsEntries_eq_updateAbs {Ω : SymState} {aid : AbsId}
    {A : RegionAbs} (es' : List AbsProjEntry)
    (hu : Ω.AllUniqueAbs) (hA : Ω.findAbs? aid = some A) :
    Ω.updateAbsEntries aid es' = Ω.updateAbs aid (fun _ => { A with entries := es' }) := by
  dsimp only [SymState.updateAbsEntries, SymState.updateAbs]
  congr 1; refine List.map_congr_left fun B hB => ?_
  by_cases hid : B.id = aid
  · have hBA := hu.eq_of_findAbs? hA hB hid
    subst B; simp [hid]
  · simp [beq_false_of_ne hid]

theorem sm_entries_zip_perm {α β : Type _} :
    ∀ {xs ys : List α} (_hp : xs.Perm ys) (fs : List β),
      fs.length = xs.length →
      ∃ fs' : List β, fs'.length = ys.length ∧ (xs.zip fs).Perm (ys.zip fs')
  | [], [], .nil, [], _ => ⟨[], rfl, .nil⟩
  | [], [], .nil, _ :: _, hlen => by simp at hlen
  | _ :: _, _ :: _, .cons x hp, [], hlen => by simp at hlen
  | _ :: _, _ :: _, .cons x hp, f :: fs, hlen => by
    obtain ⟨fs', hlen', hp'⟩ := sm_entries_zip_perm hp fs (Nat.succ.inj hlen)
    exact ⟨f :: fs', by simp [hlen'], by simp only [List.zip_cons_cons]; exact .cons (x, f) hp'⟩
  | _ :: _ :: _, _ :: _ :: _, .swap x y l, [], hlen => by simp at hlen
  | _ :: _ :: _, _ :: _ :: _, .swap x y l, [f], hlen => by simp at hlen
  | _ :: _ :: _, _ :: _ :: _, .swap x y l, f₁ :: f₂ :: fs, hlen => by
    refine ⟨f₂ :: f₁ :: fs, by simpa using hlen, ?_⟩
    simp only [List.zip_cons_cons]; exact .swap (x, f₂) (y, f₁) (l.zip fs)
  | xs, zs, .trans hp₁ hp₂, fs, hlen => by
    obtain ⟨fs₁, hlen₁, hp_z1⟩ := sm_entries_zip_perm hp₁ fs hlen
    obtain ⟨fs₂, hlen₂, hp_z2⟩ := sm_entries_zip_perm hp₂ fs₁ hlen₁
    exact ⟨fs₂, hlen₂, hp_z1.trans hp_z2⟩

theorem sm_absEntries_perm_sums (ownsSnap : LLBC.Loan → Bool) (krate : Crate)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    {es es' : List AbsProjEntry} {fs fs' : List AbsEntryFrac}
    (hp_e : es.Perm es') (hp_zip : (es.zip fs).Perm (es'.zip fs')) :
    absEntriesShrFracSum ownsSnap L es fs ℓ_phys = absEntriesShrFracSum ownsSnap L es' fs' ℓ_phys ∧
    absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es = absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es' ∧
    absEntriesSymBShrFracSum ownsSnap Γ_symB L es fs ℓ_phys = absEntriesSymBShrFracSum ownsSnap Γ_symB L es' fs' ℓ_phys ∧
    absEntriesResFracSum ownsSnap L es fs ℓ_phys = absEntriesResFracSum ownsSnap L es' fs' ℓ_phys :=
  ⟨os_rat_perm_sum_eq (hp_zip.map _), os_rat_perm_sum_eq (hp_e.map _),
    os_rat_perm_sum_eq (hp_zip.map _), os_rat_perm_sum_eq (hp_zip.map _)⟩

theorem sm_findLoanShr?_hole_congr {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons) {ℓ : LLBC.Loan} {h : SymHole}
    (hf : findLoanShr? Ω₁ ℓ = some (.symHole h)) :
    findLoanShr? Ω₂ ℓ = some (.symHole h) := by
  dsimp only [findLoanShr?, SymState.getLocal?, SymState.getAnon?, SymState.getStaticLoan?] at hf ⊢
  rw [← hloc, ← han]
  split at hf
  · exact hf
  · split at hf
    · exact hf
    · exfalso
      split at hf
      · rename_i t habs
        obtain ⟨_, A, _, _, hA, _⟩ := List.findSome?_eq_some_iff.mp habs
        split at hA
        · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hA; cases hf
        · cases hA
      · simp only [Option.map_eq_some_iff] at hf
        obtain ⟨_, _, hne⟩ := hf; cases hne

theorem sm_findLoanShr?_hole_congr_gen {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons)
    (habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}
    (hf : findLoanShr? Ω₁ ℓ = some t) (ht : t.isHoleTarget = true)
    (hr : t.read? Ω₁ = some (.loanShr ℓ snap)) :
    ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
      t'.read? Ω₂ = some (.loanShr ℓ snap) := by
  cases t with
  | symHole h =>
    refine ⟨.symHole h, sm_findLoanShr?_hole_congr hloc han hf, rfl, ?_⟩
    cases h <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← han] using hr
  | absHole aid idx C => exact habs_shr ℓ aid idx C snap hf hr
  | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht

/-- Transport `EvalSymVal` across `Ω.abs`-only updates preserving `locals`, `anons`,
    `staticLoans`, and `vals`, including `.absHole` shared loans via `habs_shr`. -/
theorem sm_evalSymVal_abs_upd {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
    (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons)
    (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hvals : Γ₁ = Γ₂) :
    ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ Γ₁ v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ v τ a := by
  subst hvals
  intro v τ a h
  exact EvalSymVal.rec
    (motive_1 := fun v τ a _ => EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₁ v τ a)
    (motive_2 := fun vs el as' _ => EvalSymValList krate opaqueAdts ctx sglobSig Ω₂ Γ₁ vs el as')
    (motive_3 := fun vs τs tup _ => EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₂ Γ₁ vs τs tup)
    (fun b => .bool b) (fun uty n u hu => .uint uty n u hu) (fun ity n i hi => .sint ity n i hi)
    (fun c => .char c) (fun hfp heq => .fnDef hfp heq) (fun hty heq => .boxDerefPtr hty heq)
    (fun hg hty heq => .sym hg hty heq) (fun hg hty heq => .symB hg hty heq)
    (fun hg hty heq => .symSliceAsArray hg hty heq) (fun hg hty heq => .symBSliceAsArray hg hty heq)
    (fun _ ih => .box ih) (fun _ ih => .borrowMut ih)
    (fun hf ht hr _ ih =>
      let ⟨_, hf', ht', hr'⟩ := sm_findLoanShr?_hole_congr_gen hloc han habs_shr hf ht hr
      .borrowShrLocal hf' ht' hr' ih)
    (fun hf ht hr _ ih =>
      let ⟨_, hf', ht', hr'⟩ := sm_findLoanShr?_hole_congr_gen hloc han habs_shr hf ht hr
      .borrowRes hf' ht' hr' ih)
    (fun hs hl hty heq => .borrowShrStatic hs hl hty heq)
    (fun hs hnot hget hty heq => .borrowShrDynStatic (by simpa [SymState.getStaticLoan?, ← hstat] using hs) hnot hget hty heq)
    (fun _ ih => .loanShr ih) (fun hty hlen _ ih => .array hty hlen ih) (fun hty _ ih => .slice hty ih)
    (fun hty _ ih => .arrayAsSlice hty ih) (fun hty hlen _ ih => .sliceAsArray hty hlen ih)
    (fun _ heq ha ih => .tuple ih heq ha) (fun _ heq ih => .pattern ih heq)
    (fun hfl _ hpk ih => .structAdt hfl ih hpk) (fun hfl _ hpk ih => .enumAdt hfl ih hpk)
    (fun elemTy => .nil elemTy) (fun _ _ ih1 ih2 => .cons ih1 ih2)
    .nil (fun _ ih => .single ih) (fun _ _ ih1 ih2 => .cons ih1 ih2) h

/-- Phase-2 13-arg `SymEnvCoherence` wrapper supporting `extShrLoans`, `withGhostStaticLoans`,
    all 3 `shrLoanSnapEval` branches, `Ω.abs` in `symCoherent`/`symBCoherent`, and `.absHole`. -/
theorem sm_symEnvCoherence_abs_upd {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env₁ env₂ : SymExecEnv ctx} {vals_symB : SymValEnv ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (hvals : env₁.vals = env₂.vals)
    (hsb_sub : ∀ σ_b, Ω₂.containsSymB σ_b → Ω₁.containsSymB σ_b)
    (habs_ent_sub : ∀ A ∈ Ω₂.abs, ∀ e ∈ A.entries, ∃ A₀ ∈ Ω₁.abs, e ∈ A₀.entries)
    (habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hcoh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig
      Ω₁ Γ Γ_symB S L env₁ vals_symB extShrLoans) :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig
      Ω₂ Γ Γ_symB S L env₂ vals_symB extShrLoans := by
  have hext_shr : ∀ ℓ aid idx C snap,
      findLoanShr? (Ω₁.withGhostStaticLoans extShrLoans) ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? (Ω₁.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? (Ω₂.withGhostStaticLoans extShrLoans) ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? (Ω₂.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ snap) := fun ℓ aid idx C snap hf hr => by
    have hf1 := (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω₁ extShrLoans ℓ (t := .absHole aid idx C) rfl).mp hf
    have hr1 : (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) := by
      rwa [← SymState.withGhostStaticLoans_readTarget_read? Ω₁ extShrLoans rfl]
    obtain ⟨t', hf', ht', hr'⟩ := habs_shr ℓ aid idx C snap hf1 hr1
    exact ⟨t', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω₂ extShrLoans ℓ ht').mpr hf', ht',
      (SymState.withGhostStaticLoans_readTarget_read? Ω₂ extShrLoans ht').trans hr'⟩
  have hst_ext : (Ω₁.withGhostStaticLoans extShrLoans).staticLoans = (Ω₂.withGhostStaticLoans extShrLoans).staticLoans := by
    simp only [SymState.withGhostStaticLoans, hstat]
  exact
    { staticSigValid := fun g e hs => by simpa [SymState.getStaticLoan?, ← hstat] using hcoh.staticSigValid g e hs
      staticLoansWf := by simpa [← hstat] using hcoh.staticLoansWf
      symCoherent := fun σ τ hc => by
        have hc₁ : SymStateContainsEnvSymTy Ω₁ σ τ := by
          rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ⟨ℓ, v, he, hv⟩ | ⟨ℓ, sn, he, hv⟩⟩
          · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
          · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
          · obtain ⟨A₀, hA₀, he₀⟩ := habs_ent_sub A hA (.borrowMut ℓ v) he
            exact Or.inr (Or.inr ⟨A₀, hA₀, Or.inl ⟨ℓ, v, he₀, hv⟩⟩)
          · obtain ⟨A₀, hA₀, he₀⟩ := habs_ent_sub A hA (.loanShr ℓ sn) he
            exact Or.inr (Or.inr ⟨A₀, hA₀, Or.inr ⟨ℓ, sn, he₀, hv⟩⟩)
        simpa only [← hvals] using hcoh.symCoherent σ τ hc₁
      symBCoherent := fun σ τ hc => by
        have hc₁ : SymStateContainsEnvSymBTy Ω₁ σ τ := by
          rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ⟨ℓ, v, he, hv⟩ | ⟨ℓ, sn, he, hv⟩⟩
          · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
          · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
          · obtain ⟨A₀, hA₀, he₀⟩ := habs_ent_sub A hA (.borrowMut ℓ v) he
            exact Or.inr (Or.inr ⟨A₀, hA₀, Or.inl ⟨ℓ, v, he₀, hv⟩⟩)
          · obtain ⟨A₀, hA₀, he₀⟩ := habs_ent_sub A hA (.loanShr ℓ sn) he
            exact Or.inr (Or.inr ⟨A₀, hA₀, Or.inr ⟨ℓ, sn, he₀, hv⟩⟩)
        rcases hcoh.symBCoherent σ τ hc₁ with
          ⟨e, a_l1, heq, hget, heq_orig, hv, hev⟩ |
          ⟨elemTy', len, e, a_sl, a_arr, heq, rfl, heq_orig, hget, hsl, harr, hlen, hcast, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, hget, heq_orig, hvals ▸ hv,
            sm_evalSymVal_abs_upd (Ω₁ := Ω₁.withGhostStaticLoans extShrLoans)
              (Ω₂ := Ω₂.withGhostStaticLoans extShrLoans) hloc hanon hst_ext hext_shr rfl hev⟩
        · exact Or.inr ⟨elemTy', len, e, a_sl, a_arr, heq, rfl, heq_orig, hget, hvals ▸ hsl, hvals ▸ harr, hlen, hcast,
            sm_evalSymVal_abs_upd (Ω₁ := Ω₁.withGhostStaticLoans extShrLoans)
              (Ω₂ := Ω₂.withGhostStaticLoans extShrLoans) hloc hanon hst_ext hext_shr rfl hev⟩
      symBPlainSymCoherent := fun σ_b e σ τ₀ hc hg hmem =>
        hcoh.symBPlainSymCoherent σ_b e σ τ₀ (hsb_sub σ_b hc) hg hmem
      symBInnerCoherent := fun σ_b e hc hg =>
        os_symBInnerCoherent_congr_loc_an_stat_guarded
          (Ω₁ := Ω₁.withGhostStaticLoans extShrLoans) (Ω₂ := Ω₂.withGhostStaticLoans extShrLoans)
          hloc hanon hst_ext (fun _ => True)
          (fun ℓ aid idx C snap _ => hext_shr ℓ aid idx C snap) (fun _ _ _ _ _ _ _ => trivial) rfl
          e.inner e.valSym e.origTy (hcoh.symBInnerCoherent σ_b e (hsb_sub σ_b hc) hg) (fun _ _ => trivial)
      pinCoherent := fun ℓ sn H a w u ⟨h, hr⟩ hp => by
        have hr1 : h.read? Ω₁ = some (.loanShr ℓ sn) := by
          cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hr
        obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ sn H a w u ⟨h, hr1⟩ hp
        exact ⟨τ_s, hres, a_l1, hrel, sm_evalSymVal_abs_upd hloc hanon hstat habs_shr hvals hev⟩
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
        have hc₁ : (∃ x v, Ω₁.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
            (∃ u v, Ω₁.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
            (∃ A ∈ Ω₁.abs,
              (.borrowShr ℓ ty_b ∈ A.entries) ∨
              (∃ ℓ' v, .loanShr ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
              (∃ ℓ' v, .borrowMut ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v)) := by
          rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, he | ⟨ℓ', v, he, hv⟩ | ⟨ℓ', v, he, hv⟩⟩
          · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
          · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
          · obtain ⟨A₀, hA₀, he₀⟩ := habs_ent_sub A hA (.borrowShr ℓ ty_b) he
            exact Or.inr (Or.inr ⟨A₀, hA₀, Or.inl he₀⟩)
          · obtain ⟨A₀, hA₀, he₀⟩ := habs_ent_sub A hA (.loanShr ℓ' v) he
            exact Or.inr (Or.inr ⟨A₀, hA₀, Or.inr (Or.inl ⟨ℓ', v, he₀, hv⟩)⟩)
          · obtain ⟨A₀, hA₀, he₀⟩ := habs_ent_sub A hA (.borrowMut ℓ' v) he
            exact Or.inr (Or.inr ⟨A₀, hA₀, Or.inr (Or.inr ⟨ℓ', v, he₀, hv⟩)⟩)
        rcases hcoh.shrLoanSnapEval ℓ ty_b τ hc₁ heq hcar with
          ⟨t, sn, hf, ht, hr, a, hev⟩ | hsg | ⟨ty_s, a_st, hst, hns, hvs, heq_s, hcar_s⟩
        · obtain ⟨t', hf', ht', hr'⟩ := sm_findLoanShr?_hole_congr_gen hloc hanon habs_shr hf ht hr
          exact Or.inl ⟨t', sn, hf', ht', hr', a, sm_evalSymVal_abs_upd hloc hanon hstat habs_shr hvals hev⟩
        · exact Or.inr (Or.inl hsg)
        · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, ← hstat] using hst,
            hns, hvals ▸ hvs, heq_s, hcar_s⟩)
      resLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
        obtain ⟨t, sn, hf, ht, hr, a, hev⟩ :=
          hcoh.resLoanSnapEval ℓ ty_b τ (by simpa [SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hc) heq hcar
        obtain ⟨t', hf', ht', hr'⟩ := sm_findLoanShr?_hole_congr_gen hloc hanon habs_shr hf ht hr
        exact ⟨t', sn, hf', ht', hr', a, sm_evalSymVal_abs_upd hloc hanon hstat habs_shr hvals hev⟩ }

theorem sm_symBLeafCoherent_abs_upd
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {Ω₁ Ω₂ : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {vals_symB : SymValEnv ctx} {env₁ env₂ : SymExecEnv ctx}
    (hsym_sub : ∀ s ∈ Ω₂.allSyms, s ∈ Ω₁.allSyms)
    (hsb_sub : ∀ σ_b, Ω₂.containsSymB σ_b → Ω₁.containsSymB σ_b)
    (hvals : env₁.vals = env₂.vals)
    (hsb : SymBLeafCoherent env ctx bridge Ω₁ Γ Γ_symB vals_symB env₁)
    (hstat : Ω₁.staticLoans = Ω₂.staticLoans := by rfl) :
    SymBLeafCoherent env ctx bridge Ω₂ Γ Γ_symB vals_symB env₂ :=
  ⟨fun s hs τ => (hsb.1 s (hsym_sub s hs) τ).trans (congrFun (congrFun (congrArg SymValEnv.sym hvals) s) τ),
   fun ℓ ty h => (hsb.2.1 ℓ ty (by simpa [SymState.getStaticLoan?, hstat] using h)).trans
     (congrFun (congrFun (congrArg SymValEnv.stat hvals) ℓ) ty),
   fun σ e hσ hg => hsb.2.2 σ e (hsb_sub σ hσ) hg⟩

theorem sm_allSyms_sub_of_loc_an_abs {Ω₁ Ω₂ : SymState}
    (hloc : Ω₂.locals = Ω₁.locals) (han : Ω₂.anons = Ω₁.anons)
    (habs : ∀ A ∈ Ω₂.abs, ∀ s, A.containsSym s = true → ∃ A₀ ∈ Ω₁.abs, A₀.containsSym s = true) :
    ∀ s ∈ Ω₂.allSyms, s ∈ Ω₁.allSyms := by
  intro s hs
  rw [mem_allSyms_iff_containsSym] at hs ⊢
  rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ha⟩
  · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
  · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, han] using hu, hv⟩)
  · obtain ⟨A₀, hA₀, ha₀⟩ := habs A hA s ha
    exact Or.inr (Or.inr ⟨A₀, hA₀, ha₀⟩)

theorem sm_containsSymB_sub_of_loc_an_abs {Ω₁ Ω₂ : SymState}
    (hloc : Ω₂.locals = Ω₁.locals) (han : Ω₂.anons = Ω₁.anons)
    (habs : ∀ A ∈ Ω₂.abs, ∀ σ, A.containsSymB σ = true → ∃ A₀ ∈ Ω₁.abs, A₀.containsSymB σ = true) :
    ∀ σ, Ω₂.containsSymB σ → Ω₁.containsSymB σ := by
  intro σ hσ
  rcases hσ with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ha⟩
  · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
  · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, han] using hu, hv⟩)
  · obtain ⟨A₀, hA₀, ha₀⟩ := habs A hA σ ha
    exact Or.inr (Or.inr ⟨A₀, hA₀, ha₀⟩)

/-- Transport `EvalSymVal` across `Ω.abs`-only updates preserving `locals`, `anons`,
    `staticLoans`, and `vals`. -/
theorem sm_evalSymVal_abs_upd_sym {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
    (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons)
    (hstat : Ω₁.staticLoans = Ω₂.staticLoans) (hvals : Γ₁ = Γ₂)
    (habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap)) :
    ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ Γ₁ v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ v τ a :=
  sm_evalSymVal_abs_upd hloc han hstat habs_shr hvals

/-- Transport `AnonMutPayloads` across `Ω.abs`-only updates preserving `locals`, `anons`,
    `staticLoans`, `env_exec.vals`, `env_exec.innerOrigin`, and `.absHole` shared loans. -/
theorem sm_anonMutPayloads_abs_upd
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {opaqueAdts : List TypeDeclId} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    {Ω₁ Ω₂ : SymState} {env₁ env₂ : SymExecEnv ctx}
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none)
    (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons)
    (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hvals : env₁.vals = env₂.vals) (hio : env₁.innerOrigin = env₂.innerOrigin)
    (llbcAnon : LLBC.Unnamed → LLBCVal := fun _ => .unit) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω₁ env₁ anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω₂ env₂ anonApp? llbcAnon :=
  AnonMutPayloads_congr_eval env ctx bridge γt U opaqueAdts sglobSig anonTy?
    (fun _ _ => rfl) (fun _ _ _ => .rfl)
    (fun _ _ _ hev => sm_evalSymVal_abs_upd hloc han hstat habs_shr hvals hev)
    (fun _ _ _ => by rw [hvals])
    (fun _ _ _ _ hb => by rwa [← hvals] at hb)
    (fun _ _ _ _ => by rw [hio])
    han.symm anonApp? llbcAnon

theorem sm_ownAnonPolyVals_abs_upd
    (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) {Ω₁ Ω₂ : SymState} (han : Ω₁.anons = Ω₂.anons) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω₁ =
      OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω₂ :=
  OwnAnonPolyVals_absPerm env γt anonTy? anonApp? llbcAnon han

/-- `OwnAbsShrEntryEager` permutation invariance along `A.entries` and `fs`. -/
theorem sm_ownAbsShrEntryEager_entries_perm
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (shrReqs : List (LLBC.Loan × Qp)) {A A' : RegionAbs} {fs fs' : List AbsEntryFrac}
    (hlen_e : A.entries.length = A'.entries.length) (hlen_f : fs.length = fs'.length)
    (hp_zip : (A.entries.zip fs).Perm (A'.entries.zip fs')) :
    OwnAbsShrEntryEager env L Γ Γ_symB S γt shrReqs A fs ⊣⊢@{IProp GF}
      OwnAbsShrEntryEager env L Γ Γ_symB S γt shrReqs A' fs' := by
  have hp_l : ((A.entries.zip fs).filter (fun p => p.1.isLoanShr)).Perm
      ((A'.entries.zip fs').filter (fun p => p.1.isLoanShr)) := hp_zip.filter _
  have hp_nl : ((A.entries.zip fs).filter (fun p => !p.1.isLoanShr)).Perm
      ((A'.entries.zip fs').filter (fun p => !p.1.isLoanShr)) := hp_zip.filter _
  have hl_iff : A.entries.length = fs.length ↔ A'.entries.length = fs'.length := by
    rw [hlen_e, hlen_f]
  unfold OwnAbsShrEntryEager
  have h1 : ([∗list] p ∈ (A.entries.zip fs).filter (fun p => p.1.isLoanShr), InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊣⊢@{IProp GF}
      ([∗list] p ∈ (A'.entries.zip fs').filter (fun p => p.1.isLoanShr), InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) :=
    BigSepL.bigSepL_perm hp_l
  have h2 : ([∗list] p ∈ (A.entries.zip fs).filter (fun p => !p.1.isLoanShr), InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊣⊢@{IProp GF}
      ([∗list] p ∈ (A'.entries.zip fs').filter (fun p => !p.1.isLoanShr), InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) :=
    BigSepL.bigSepL_perm hp_nl
  cases shrReqs with
  | nil =>
    refine BI.sep_congr ?_ (BI.sep_congr h1 h2)
    isplit; { iintro %h; ipureintro; exact hl_iff.mp h }; { iintro %h; ipureintro; exact hl_iff.mpr h }
  | cons p reqs =>
    refine BI.sep_congr ?_ (BI.sep_congr h1 ?_)
    · isplit; { iintro %h; ipureintro; exact hl_iff.mp h }; { iintro %h; ipureintro; exact hl_iff.mpr h }
    · isplit <;> iintro H Hpool Hreqs
      · imod H $$ Hpool Hreqs with ⟨Hpool', Hnl⟩
        imodintro; isplitl [Hpool']; · iexact Hpool'
        iapply h2.1; iexact Hnl
      · imod H $$ Hpool Hreqs with ⟨Hpool', Hnl⟩
        imodintro; isplitl [Hpool']; · iexact Hpool'
        iapply h2.2; iexact Hnl

theorem sm_interpAbsShrDagEager_pushAbs
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {A : RegionAbs}
    (hf : Ω.AbsIdFresh A.id)
    (hnd_A : ((shrReqs A.id).map Prod.fst).Nodup := by simp)
    (hdisj_A : ∀ B ∈ Ω.abs, ∀ p ∈ shrReqs B.id, ∀ q ∈ shrReqs A.id, p.1 ≠ q.1 := by
      intro _ _ _ _ _ h; simp at h)
    (hmem_A : ∀ p ∈ shrReqs A.id, ∃ snap, .loanShr p.1 snap ∈ A.entries := by
      intro _ h; simp at h) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt (fun id => if id == A.id then [] else shrReqs id) F_abs Ω -∗
    OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs A.id) A (F_abs A.id) -∗
      InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs (Ω.pushAbs A) := by
  unfold InterpAbsShrDagEager
  iintro ⟨%⟨hnd, hmem, hfr⟩, Hlist⟩ HA
  have hne_of : ∀ B ∈ Ω.abs, B.id ≠ A.id := fun B hB heq => hf ⟨B, hB, heq⟩
  have hlist_congr : ([∗list] B ∈ Ω.abs, OwnAbsShrEntryEager env L Γ Γ_symB S γt
        (if B.id == A.id then [] else shrReqs B.id) B (F_abs B.id)) ⊢@{IProp GF}
      ([∗list] B ∈ Ω.abs, OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs B.id) B (F_abs B.id)) := by
    refine BigSepL.bigSepL_mono fun {_} {B} hB => ?_
    simp [beq_false_of_ne (hne_of B (List.mem_of_getElem? hB))]
  ihave Hlist' := hlist_congr $$ Hlist
  have heq_m : ∀ (bs : List RegionAbs), (∀ B ∈ bs, B.id ≠ A.id) →
      (bs.flatMap fun B => if B.id == A.id then [] else shrReqs B.id) =
      (bs.flatMap fun B => shrReqs B.id) := by
    intro bs; induction bs with
    | nil => intro _; rfl
    | cons B bs ih =>
      intro hne
      simp only [List.flatMap_cons, beq_false_of_ne (hne B (.head _)), Bool.false_eq_true, ↓reduceIte,
        ih (fun C hC => hne C (.tail _ hC))]
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.map_append]
      rw [heq_m Ω.abs hne_of] at hnd
      refine List.nodup_append.mpr ⟨hnd, hnd_A, ?_⟩
      intro x hx y hy
      simp only [List.mem_map, List.mem_flatMap] at hx hy
      rcases hx with ⟨p, ⟨B, hB, hp⟩, rfl⟩
      rcases hy with ⟨q, hq, rfl⟩
      exact hdisj_A B hB p hp q hq
    · intro B hB p hp
      simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact hmem B hB p (by simpa [beq_false_of_ne (hne_of B hB)] using hp)
      · exact hmem_A p hp
    · intro aid haid
      have hne_aid : aid ≠ A.id := fun h => haid ⟨A, by simp [SymState.pushAbs], h.symm⟩
      have h0 := hfr aid fun ⟨B, hB, hid⟩ => haid ⟨B, by simp [SymState.pushAbs, hB], hid⟩
      simpa [beq_false_of_ne hne_aid] using h0
  · dsimp only [SymState.pushAbs]
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hlist']; · iexact Hlist'
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [HA]; · iexact HA
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial

theorem sm_interpAbsShrDagEager_removeAbs
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs A.id) A (F_abs A.id) ∗
      InterpAbsShrDagEager env L Γ Γ_symB S γt
        (fun id => if id == A.id then [] else shrReqs id) F_abs (Ω.removeAbs aid) := by
  have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  have hAid := sm_findAbs?_id hA
  have hne_rem : ∀ B ∈ (Ω.removeAbs aid).abs, B.id ≠ A.id := fun B hB => by
    rw [hAid]; exact bne_iff_ne.mp (List.mem_filter.mp hB).2
  unfold InterpAbsShrDagEager
  iintro ⟨%⟨hnd, hmem, hfr⟩, Hlist⟩
  ihave Hlist_p := (BigSepL.bigSepL_perm (PROP := IProp GF) hpΩ).1 $$ Hlist
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist_p with ⟨HA, Hrem⟩
  isplitl [HA]; · iexact HA
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · have hnd_p := ((cntPerm_flatMap hpΩ (fun B => shrReqs B.id)).map Prod.fst).nodup_iff.mp hnd
      simp only [List.flatMap_cons, List.map_append] at hnd_p
      have hnd_r := (List.nodup_append.mp hnd_p).2.1
      have heq_r : ((Ω.removeAbs aid).abs.flatMap fun B => if B.id == A.id then [] else shrReqs B.id) =
          ((Ω.removeAbs aid).abs.flatMap fun B => shrReqs B.id) := by
        have aux : ∀ bs : List RegionAbs, (∀ B ∈ bs, B.id ≠ A.id) →
            (bs.flatMap fun B => if B.id == A.id then [] else shrReqs B.id) =
            (bs.flatMap fun B => shrReqs B.id) := by
          intro bs; induction bs with
          | nil => intro _; rfl
          | cons B bs ih =>
            intro hne
            simp only [List.flatMap_cons, beq_false_of_ne (hne B (.head _)), Bool.false_eq_true,
              ↓reduceIte, ih (fun C hC => hne C (.tail _ hC))]
        exact aux _ hne_rem
      rwa [heq_r]
    · intro B hB p hp
      simp only [beq_false_of_ne (hne_rem B hB), Bool.false_eq_true, ↓reduceIte] at hp
      exact hmem B (List.mem_filter.mp hB).1 p hp
    · intro x hx
      by_cases hxa : x = A.id
      · simp [hxa]
      · simp only [beq_false_of_ne hxa, Bool.false_eq_true, ↓reduceIte]
        exact hfr x fun ⟨B, hB, hid⟩ => by
          by_cases hba : B.id = aid
          · exact hxa (hid.symm.trans (hba.trans hAid.symm))
          · exact hx ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hba⟩, hid⟩
  · iapply (BigSepL.bigSepL_mono (Φ := fun _ B => OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs B.id) B (F_abs B.id))
      fun {_} {B} hB => by
        simp [beq_false_of_ne (hne_rem B (List.mem_of_getElem? hB))])
    iexact Hrem

theorem sm_interpAbsShrDagEager_focus_abs_update_F
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs A.id) A (F_abs A.id) ∗
      (∀ (A' : RegionAbs) (fs' : List AbsEntryFrac),
        ⌜A'.id = A.id ∧ (∀ p ∈ shrReqs A.id, ∃ snap, .loanShr p.1 snap ∈ A'.entries)⌝ -∗
        OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs A.id) A' fs' -∗
        InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs
          (fun id => if id == A.id then fs' else F_abs id) (Ω.updateAbs A.id (fun _ => A'))) := by
  have hAid := sm_findAbs?_id hA
  have huniq_A : Ω.UniqueAbsAt A.id := hAid ▸ huniq
  have hpΩ := cntPerm_cons_removeAbs_of_findAbs? (hAid ▸ hA) huniq_A
  have hne_rem : ∀ B ∈ (Ω.removeAbs A.id).abs, B.id ≠ A.id := fun B hB =>
    bne_iff_ne.mp (List.mem_filter.mp hB).2
  unfold InterpAbsShrDagEager
  iintro ⟨%⟨hnd, hmem, hfr⟩, Hlist⟩
  ihave Hlist_p := (BigSepL.bigSepL_perm (PROP := IProp GF) hpΩ).1 $$ Hlist
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist_p with ⟨HA, Hrem⟩
  isplitl [HA]; · iexact HA
  iintro %A' %fs' %⟨hAid', hmem'⟩ HA'
  let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A.id then fs' else F_abs id
  have hp_upd : (Ω.updateAbs A.id (fun _ => A')).abs.Perm (A' :: (Ω.removeAbs A.id).abs) := by
    have hcnt1 : Ω.abs.countP (·.id == A.id) = 1 := by
      have hpos : 0 < Ω.abs.countP (·.id == A.id) :=
        List.countP_pos_iff.mpr ⟨A, List.mem_of_find?_eq_some (hAid ▸ hA), beq_self_eq_true A.id⟩
      dsimp only [SymState.UniqueAbsAt] at huniq_A; omega
    suffices aux : ∀ (xs : List RegionAbs),
        xs.find? (·.id == A.id) = some A → xs.countP (·.id == A.id) = 1 →
        (xs.map fun B => if B.id == A.id then A' else B).Perm (A' :: xs.filter (·.id != A.id)) from
      aux Ω.abs (hAid ▸ hA) hcnt1
    intro xs hA' huniq'
    induction xs with
    | nil => simp at hA'
    | cons B Bs ih =>
      simp only [List.find?_cons] at hA'; simp only [List.countP_cons] at huniq'
      simp only [List.map_cons, List.filter_cons]
      cases hb : B.id == A.id
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hA' huniq'
        simp only [bne, hb, Bool.not_false, ↓reduceIte]
        exact (List.Perm.cons B (ih hA' huniq')).trans (List.Perm.swap A' B _)
      · simp only [hb, Option.some.injEq, ↓reduceIte] at hA' huniq'; subst hA'
        simp only [bne, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hall : ∀ X ∈ Bs, (X.id == B.id) = false := fun X hX => by
          cases hc : X.id == B.id; rfl
          have hpos := List.countP_pos_iff (p := (·.id == B.id)).mpr ⟨X, hX, hc⟩
          omega
        have hmap_id : (Bs.map fun X => if X.id == B.id then A' else X) = Bs := by
          rw [show (Bs.map fun X => if X.id == B.id then A' else X) = Bs.map id from
            List.map_congr_left (fun X hX => by simp [hall X hX]), List.map_id]
        rw [hmap_id, List.filter_eq_self.mpr (fun X hX => by simp [hall X hX])]
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · have h1 := ((cntPerm_flatMap hpΩ (fun B => shrReqs B.id)).map Prod.fst).nodup_iff.mp hnd
      rw [((cntPerm_flatMap hp_upd (fun B => shrReqs B.id)).map Prod.fst).nodup_iff]
      rw [List.flatMap_cons, hAid']
      exact h1
    · intro B hB p hp
      rcases List.mem_cons.mp (hp_upd.subset hB) with rfl | hrem
      · rw [hAid'] at hp; exact hmem' p hp
      · exact hmem B (List.mem_filter.mp hrem).1 p hp
    · intro x hx
      refine hfr x fun ⟨B, hB, hid⟩ => ?_
      by_cases hba : B.id = A.id
      · exact hx ⟨A', hp_upd.symm.subset (.head _), hAid'.trans (hba.symm.trans hid)⟩
      · exact hx ⟨B, hp_upd.symm.subset (.tail _ (List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hba⟩)), hid⟩
  · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hp_upd).2
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [HA']
    · dsimp only [F_abs']; rw [hAid']; simp only [beq_self_eq_true, ↓reduceIte]; iexact HA'
    · iapply (BigSepL.bigSepL_mono (Φ := fun _ B => OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs B.id) B (F_abs B.id))
        fun {_} {B} hB => by
          dsimp only [F_abs']
          simp [beq_false_of_ne (hne_rem B (List.mem_of_getElem? hB))])
      iexact Hrem

theorem sm_ownAbsShrEntryEager_nil
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (A : RegionAbs) (fs : List AbsEntryFrac) :
    OwnAbsShrEntryEager env L Γ Γ_symB S γt [] A fs ⊣⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs := by
  have hp : (A.entries.zip fs).Perm
      ((A.entries.zip fs).filter (fun p => p.1.isLoanShr) ++
       (A.entries.zip fs).filter (fun p => !p.1.isLoanShr)) := by
    suffices aux : ∀ {α : Type _} (q : α → Bool) (xs : List α),
        xs.Perm (xs.filter q ++ xs.filter (fun x => !q x)) from
      aux (fun p => p.1.isLoanShr) (A.entries.zip fs)
    intro α q xs; induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases q x <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · exact (ih.cons x).trans List.perm_middle.symm
      · exact ih.cons x
  unfold OwnAbsShrEntryEager InterpAbsEntriesF
  isplit
  · iintro ⟨%hl, Hl, Hnl⟩; isplitr; · ipureintro; exact hl
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hp).2
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hl Hnl
  · iintro ⟨%hl, Hzip⟩; isplitr; · ipureintro; exact hl
    ihave Hzip' := (BigSepL.bigSepL_perm (PROP := IProp GF) hp).1 $$ Hzip
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mp; iexact Hzip'

theorem sm_wire_pin_uns_updateEntries
    {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {A : RegionAbs} {es' : List AbsProjEntry}
    {innerOrigin : LLBC.Loan → LLBC.Loan} {ectx : EdgeResCtx ctx GF}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {snaps snaps' : List SymVal} {complSyms : List SymId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    (huniq_all : Ω.AllUniqueAbs)
    (hA : Ω.findAbs? A.id = some A)
    (hsub_ent : ∀ e ∈ es', e ∈ A.entries)
    (hbm_iff : ∀ ℓ₀ v₀, AbsProjEntry.borrowMut ℓ₀ v₀ ∈ es' ↔ AbsProjEntry.borrowMut ℓ₀ v₀ ∈ A.entries)
    (hlm_iff : ∀ ℓ₀ ty₀, AbsProjEntry.loanMut ℓ₀ ty₀ ∈ es' ↔ AbsProjEntry.loanMut ℓ₀ ty₀ ∈ A.entries)
    (hsn_eq : snaps' = snaps)
    (hwire : CharonWireCoherent Ω innerOrigin ectx)
    (hpin : AllShrRefLoansPinned Ω Γ_symB S L snaps complSyms)
    (huns : UnsizeReadyInv ctx slotRes L U Ω) :
    CharonWireCoherent (Ω.updateAbs A.id (fun _ => { A with entries := es' })) innerOrigin ectx ∧
    AllShrRefLoansPinned (Ω.updateAbs A.id (fun _ => { A with entries := es' })) Γ_symB S L snaps' complSyms ∧
    UnsizeReadyInv ctx slotRes L U (Ω.updateAbs A.id (fun _ => { A with entries := es' })) := by
  let A' : RegionAbs := { A with entries := es' }
  let f_upd : RegionAbs → RegionAbs := fun C => if C.id == A.id then A' else C
  have hf_mem : ∀ C ∈ Ω.abs, f_upd C ∈ (Ω.updateAbs A.id (fun _ => A')).abs := fun C hC =>
    List.mem_map.mpr ⟨C, hC, rfl⟩
  have hf_inv : ∀ B ∈ (Ω.updateAbs A.id (fun _ => A')).abs, ∃ C ∈ Ω.abs, f_upd C = B := fun B hB =>
    List.mem_map.mp hB
  have hf_id : ∀ C ∈ Ω.abs, (f_upd C).id = C.id := fun C _ => by
    dsimp only [f_upd, A']; by_cases hid : C.id = A.id <;> simp [hid]
  have hf_par : ∀ C ∈ Ω.abs, (f_upd C).parents = C.parents := fun C hC => by
    dsimp only [f_upd, A']; by_cases hid : C.id = A.id
    · have hCA := huniq_all.eq_of_findAbs? hA hC hid; subst C; simp
    · simp [beq_false_of_ne hid]
  have hf_reg : ∀ C ∈ Ω.abs, (f_upd C).regions = C.regions := fun C hC => by
    dsimp only [f_upd, A']; by_cases hid : C.id = A.id
    · have hCA := huniq_all.eq_of_findAbs? hA hC hid; subst C; simp
    · simp [beq_false_of_ne hid]
  have hf_can : ∀ C ∈ Ω.abs, (f_upd C).canEnd = C.canEnd := fun C hC => by
    dsimp only [f_upd, A']; by_cases hid : C.id = A.id
    · have hCA := huniq_all.eq_of_findAbs? hA hC hid; subst C; simp
    · simp [beq_false_of_ne hid]
  have hf_ent_sub : ∀ C ∈ Ω.abs, ∀ e ∈ (f_upd C).entries, e ∈ C.entries := fun C hC e he => by
    dsimp only [f_upd, A'] at he; by_cases hid : C.id = A.id
    · have hCA := huniq_all.eq_of_findAbs? hA hC hid; simp only [beq_iff_eq.mpr hid, ↓reduceIte] at he
      exact hCA ▸ hsub_ent e he
    · simpa [beq_false_of_ne hid] using he
  have hf_bm : ∀ C ∈ Ω.abs, ∀ ℓ₀ v₀,
      AbsProjEntry.borrowMut ℓ₀ v₀ ∈ (f_upd C).entries ↔ AbsProjEntry.borrowMut ℓ₀ v₀ ∈ C.entries :=
    fun C hC ℓ₀ v₀ => by
      dsimp only [f_upd, A']; by_cases hid : C.id = A.id
      · have hCA := huniq_all.eq_of_findAbs? hA hC hid; simpa [beq_iff_eq.mpr hid, hCA] using hbm_iff ℓ₀ v₀
      · simp [beq_false_of_ne hid]
  have hf_lm : ∀ C ∈ Ω.abs, ∀ ℓ₀ ty₀,
      AbsProjEntry.loanMut ℓ₀ ty₀ ∈ (f_upd C).entries ↔ AbsProjEntry.loanMut ℓ₀ ty₀ ∈ C.entries :=
    fun C hC ℓ₀ ty₀ => by
      dsimp only [f_upd, A']; by_cases hid : C.id = A.id
      · have hCA := huniq_all.eq_of_findAbs? hA hC hid; simpa [beq_iff_eq.mpr hid, hCA] using hlm_iff ℓ₀ ty₀
      · simp [beq_false_of_ne hid]
  have hwire' : CharonWireCoherent (Ω.updateAbs A.id (fun _ => A')) innerOrigin ectx :=
    { outerPipeIn_backed := fun C hC x hx => by
        obtain ⟨C₀, hC₀, rfl⟩ := hf_inv C hC; rw [hf_id C₀ hC₀] at hx
        obtain ⟨P₀, hP₀, hp1, hp2⟩ := hwire.outerPipeIn_backed C₀ hC₀ x hx
        exact ⟨f_upd P₀, hf_mem P₀ hP₀, by rwa [hf_id P₀ hP₀, hf_par C₀ hC₀], by rwa [hf_id P₀ hP₀]⟩
      innerIn_backed := fun C hC o r τ hm => by
        obtain ⟨C₀, hC₀, rfl⟩ := hf_inv C hC; rw [hf_id C₀ hC₀] at hm
        obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerIn_backed C₀ hC₀ o r τ hm
        refine ⟨by rwa [hf_reg C₀ hC₀], hr2, ?_⟩
        rcases hdisj with ⟨P₀, hP₀, hp1, ℓ₀, v₀, ty₀, he, hpt, htb, ho, hgb⟩ | ⟨M₀, hM₀, hmpar, hcM⟩
        · exact Or.inl ⟨f_upd P₀, hf_mem P₀ hP₀, by rwa [hf_id P₀ hP₀, hf_par C₀ hC₀],
            ℓ₀, v₀, ty₀, (hf_bm P₀ hP₀ ℓ₀ v₀).mpr he, hpt, htb, ho, hgb⟩
        · exact Or.inr ⟨f_upd M₀, hf_mem M₀ hM₀, by rwa [hf_id M₀ hM₀, hf_par C₀ hC₀], by rwa [hf_can M₀ hM₀]⟩
      innerOut_backed := fun P hP o r τ hm => by
        obtain ⟨P₀, hP₀, rfl⟩ := hf_inv P hP; rw [hf_id P₀ hP₀] at hm
        obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerOut_backed P₀ hP₀ o r τ hm
        refine ⟨by rwa [hf_reg P₀ hP₀], hr2, ?_⟩
        rcases hdisj with ⟨Al, hAl, hAlp, ℓ₀, ty_in, he, htb, ho, hgb⟩ | ⟨M₀, hM₀, hmpar, hcM⟩
        · exact Or.inl ⟨f_upd Al, hf_mem Al hAl, by rwa [hf_id Al hAl, hf_par P₀ hP₀],
            ℓ₀, ty_in, (hf_lm Al hAl ℓ₀ ty_in).mpr he, htb, ho, hgb⟩
        · exact Or.inr ⟨f_upd M₀, hf_mem M₀ hM₀, by rwa [hf_id M₀ hM₀, hf_par P₀ hP₀], by rwa [hf_can M₀ hM₀]⟩
      loanMut_origin_ty_compat := fun A₁ hA₁ ℓ₁ ty₁ he₁ A₂ hA₂ ℓ₂ ty₂ he₂ ho => by
        obtain ⟨A₁₀, hA₁₀, rfl⟩ := hf_inv A₁ hA₁; obtain ⟨A₂₀, hA₂₀, rfl⟩ := hf_inv A₂ hA₂
        exact hwire.loanMut_origin_ty_compat A₁₀ hA₁₀ ℓ₁ ty₁ ((hf_lm A₁₀ hA₁₀ ℓ₁ ty₁).mp he₁)
          A₂₀ hA₂₀ ℓ₂ ty₂ ((hf_lm A₂₀ hA₂₀ ℓ₂ ty₂).mp he₂) ho
      borrowMut_origin_inj := fun A₁ hA₁ hc₁ ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ => by
        obtain ⟨A₁₀, hA₁₀, rfl⟩ := hf_inv A₁ hA₁
        exact hwire.borrowMut_origin_inj A₁₀ hA₁₀ (hf_can A₁₀ hA₁₀ ▸ hc₁)
          ℓ₁ v₁ ty₁ ((hf_bm A₁₀ hA₁₀ ℓ₁ v₁).mp he₁) hpt₁ htb₁
          ℓ₂ v₂ ty₂ ((hf_bm A₁₀ hA₁₀ ℓ₂ v₂).mp he₂) hpt₂ htb₂
      innerOut_unsplit_complete_exact := fun Ao hAo ℓ ty_in he htb r τ hne hcr hgb ⟨P₀, hP₀, hp0, hr0⟩ => by
        obtain ⟨Ao₀, hAo₀, rfl⟩ := hf_inv Ao hAo; obtain ⟨P₀₀, hP₀₀, rfl⟩ := hf_inv P₀ hP₀
        obtain ⟨Pt₀, hPt₀, hpt_par, hpt_reg, hpt_in, hpt_ex⟩ :=
          hwire.innerOut_unsplit_complete_exact Ao₀ hAo₀ ℓ ty_in
            ((hf_lm Ao₀ hAo₀ ℓ ty_in).mp he) htb r τ hne hcr hgb
            ⟨P₀₀, hP₀₀, by rwa [hf_id Ao₀ hAo₀, hf_par P₀₀ hP₀₀] at hp0, hf_reg P₀₀ hP₀₀ ▸ hr0⟩
        exact ⟨f_upd Pt₀, hf_mem Pt₀ hPt₀, by rwa [hf_id Ao₀ hAo₀, hf_par Pt₀ hPt₀],
          hf_reg Pt₀ hPt₀ ▸ hpt_reg, by rwa [hf_id Pt₀ hPt₀], fun τ₀ h => hpt_ex τ₀ (by rwa [hf_id Pt₀ hPt₀] at h)⟩
      innerIn_unreleased_complete_exact := fun P hP hcP ℓ v₀ ty₀ he hpt htb r τ hne hcr hgb ⟨C₀, hC₀, hp0, hr0⟩ => by
        obtain ⟨P₀, hP₀, rfl⟩ := hf_inv P hP; obtain ⟨C₀₀, hC₀₀, rfl⟩ := hf_inv C₀ hC₀
        obtain ⟨Ct₀, hCt₀, hct_par, hct_reg, hct_in, hct_ex⟩ :=
          hwire.innerIn_unreleased_complete_exact P₀ hP₀ (hf_can P₀ hP₀ ▸ hcP) ℓ v₀ ty₀
            ((hf_bm P₀ hP₀ ℓ v₀).mp he) hpt htb r τ hne hcr hgb
            ⟨C₀₀, hC₀₀, by rwa [hf_id P₀ hP₀, hf_par C₀₀ hC₀₀] at hp0, hf_reg C₀₀ hC₀₀ ▸ hr0⟩
        exact ⟨f_upd Ct₀, hf_mem Ct₀ hCt₀, by rwa [hf_id P₀ hP₀, hf_par Ct₀ hCt₀], hf_reg Ct₀ hCt₀ ▸ hct_reg,
          by rwa [hf_id Ct₀ hCt₀], fun τ₀ h => hct_ex τ₀ (by rwa [hf_id Ct₀ hCt₀] at h)⟩ }
  have hpin' : AllShrRefLoansPinned (Ω.updateAbs A.id (fun _ => A')) Γ_symB S L snaps' complSyms :=
    ⟨hpin.1, hpin.2.1,
     fun B hB e he => by obtain ⟨C₀, hC₀, rfl⟩ := hf_inv B hB; exact hpin.2.2.1 C₀ hC₀ e (hf_ent_sub C₀ hC₀ e he),
     fun σ e hc hg => hpin.2.2.2.1 σ e (hc.imp (fun hsb => by
       rcases hsb with h1 | h2 | ⟨B, hB, hb⟩
       · exact Or.inl h1
       · exact Or.inr (Or.inl h2)
       · obtain ⟨C₀, hC₀, rfl⟩ := hf_inv B hB; simp only [RegionAbs.containsSymB, List.any_eq_true] at hb
         rcases hb with ⟨e₀, he₀, hce₀⟩; exact Or.inr (Or.inr ⟨C₀, hC₀, List.any_eq_true.mpr ⟨e₀, hf_ent_sub C₀ hC₀ e₀ he₀, hce₀⟩⟩)) id) hg,
     hsn_eq ▸ hpin.2.2.2.2⟩
  have hloans_sub : ∀ ℓ ∈ (Ω.updateAbs A.id (fun _ => A')).allLoans, ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with h1 | h2 | h3 | ⟨B, hB, hc⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · obtain ⟨C₀, hC₀, rfl⟩ := hf_inv B hB; simp only [RegionAbs.containsLoan, List.any_eq_true] at hc
      rcases hc with ⟨e₀, he₀, hce₀⟩; exact Or.inr (Or.inr (Or.inr ⟨C₀, hC₀, List.any_eq_true.mpr ⟨e₀, hf_ent_sub C₀ hC₀ e₀ he₀, hce₀⟩⟩))
  have hlm_at_sub : ∀ ℓ ty, hasLoanMutAt (Ω.updateAbs A.id (fun _ => A')) ℓ ty → hasLoanMutAt Ω ℓ ty := by
    rintro ℓ ty (h1 | h2 | ⟨B, hB, e, he, hm⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · obtain ⟨C₀, hC₀, rfl⟩ := hf_inv B hB; exact Or.inr (Or.inr ⟨C₀, hC₀, e, hf_ent_sub C₀ hC₀ e he, hm⟩)
  have huns' : UnsizeReadyInv ctx slotRes L U (Ω.updateAbs A.id (fun _ => A')) :=
    ⟨fun ℓ e₁ e₂ len ⟨hℓ, ℓ_arr, e_arr, len_arr, hm_arr, hL⟩ =>
       huns.1 ℓ e₁ e₂ len ⟨hloans_sub ℓ hℓ, ℓ_arr, e_arr, len_arr, hlm_at_sub _ _ hm_arr, hL⟩,
     fun ℓ_arr e_arr len_arr hm hu B hB => by
       obtain ⟨C₀, hC₀, rfl⟩ := hf_inv B hB; have hprev := huns.2.1 ℓ_arr e_arr len_arr (hlm_at_sub _ _ hm) hu C₀ hC₀
       exact ⟨fun ℓ' ty e_sl he => hprev.1 ℓ' ty e_sl (hf_ent_sub C₀ hC₀ _ he),
         fun ℓ' v τ e_sl he => hprev.2 ℓ' v τ e_sl (hf_ent_sub C₀ hC₀ _ he)⟩,
     fun ℓ e_arr len_arr n hm => huns.2.2.1 ℓ e_arr len_arr n (hlm_at_sub _ _ hm),
     fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ hm₁ hm₂ => huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ (hlm_at_sub _ _ hm₁) (hlm_at_sub _ _ hm₂)⟩
  exact ⟨hwire', hpin', huns'⟩

end Phase2MergeHelpers

/-! ## Section 3: `absEndSharedLoanDrop` Eager Helper & `mergeAbs*` Pure Helpers -/

section Phase2MergeAndDrop

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Phase-2 `OwnAbsShrEntryEager` + `InterpAbsShrDagEager` step for `absEndSharedLoanDrop`
    without `hshr_ext` or `hshr_rem`: extracts `InterpAbsEntryF ... (.loanShr ℓ snap) f_drop`
    eagerly and adapts `shrReqs A.id ↦ (shrReqs A.id).filter (·.1 != ℓ)` directly using
    `e_drop.retTok`! Returns `e_drop.retTok` unused whenever `¬ (shrReqs A.id).any (·.1 == ℓ)`. -/
theorem sm_interpAbsShrDagEager_absEndSharedLoanDrop
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal}
    {pre suf : List AbsProjEntry}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap} {complSyms : List SymId}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hsymB : SymBShrReachableShadowed env.krate (fun ℓ' => S.ownsSnapFn (L ℓ')) Ω Γ_symB id F_abs ℓ ℓ complSyms)
    {cancelledSym : LLBC.Loan → Rat}
    (hcanc0 : (shrReqs A.id).any (·.1 == ℓ) = true → cancelledSym ℓ = 0)
    {e_drop : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym}
    (he_root : e_drop.ℓ_root = ℓ)
    (hq_match : ∀ q, shrReqsLookup (shrReqs A.id) ℓ = some q → q = e_drop.q_tot) :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ suf)
    let shrReqs' := fun id => if id == A.id then (shrReqs A.id).filter (fun p => p.1 != ℓ) else shrReqs id
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω -∗
    NaPool γt (↑unsyncN) -∗
    e_drop.retTok -∗
    |={⊤}=> ∃ (fs_pre fs_suf : List AbsEntryFrac) (f_drop : AbsEntryFrac),
      ⌜fs_pre.length = pre.length ∧ fs_suf.length = suf.length ∧
        F_abs A.id = fs_pre ++ [f_drop] ++ fs_suf⌝ ∗
      NaPool γt (↑unsyncN) ∗
      InterpAbsEntryF env L Γ Γ_symB S γt (.loanShr ℓ snap) f_drop ∗
      (if (shrReqs A.id).any (·.1 == ℓ) then emp else e_drop.retTok) ∗
      InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs'
        (fun id => if id == A.id then fs_pre ++ fs_suf else F_abs id) Ω' := by
  intro Ω' shrReqs'
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  iintro Hdag Hpool Htok
  iunfold InterpAbsShrDagEager at Hdag
  icases Hdag with ⟨%⟨hnd_r, hmem_r, hfr_r⟩, Hlist⟩
  ihave Hdag0 : InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω $$ [Hlist]
  · unfold InterpAbsShrDagEager
    isplitr; · ipureintro; exact ⟨hnd_r, hmem_r, hfr_r⟩
    iexact Hlist
  icases (sm_interpAbsShrDagEager_removeAbs hA huniq) $$ Hdag0 with ⟨HA_shr, Hrem⟩
  iunfold OwnAbsShrEntryEager at HA_shr
  icases HA_shr with ⟨%hlen_A, Hl, Hnl⟩
  have hn_lt : pre.length < (F_abs A.id).length := by rw [← hlen_A, hes]; simp
  let fs_pre := (F_abs A.id).take pre.length
  let f_drop := (F_abs A.id)[pre.length]
  let fs_suf := (F_abs A.id).drop (pre.length + 1)
  have hlen_pre : fs_pre.length = pre.length := by simp [fs_pre]; omega
  have hfs_eq : F_abs A.id = fs_pre ++ [f_drop] ++ fs_suf := by
    have h1 := (List.take_append_drop pre.length (F_abs A.id)).symm
    have h2 := List.drop_eq_getElem_cons hn_lt
    rw [h1, h2]; simp [fs_pre, f_drop, fs_suf]
  have hlen_suf : fs_suf.length = suf.length := by
    have h1 := congrArg List.length hfs_eq; have h2 := congrArg List.length hes
    rw [← hlen_A] at h1; simp at h1 h2; omega
  ihave HA_re : OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs A.id) A (F_abs A.id) $$ [Hl Hnl]
  · unfold OwnAbsShrEntryEager
    isplitr; · ipureintro; exact hlen_A
    iframe Hl Hnl
  icases (OwnAbsShrEntryEager.extract_loanShr_split env L Γ Γ_symB S γt (shrReqs A.id) A (F_abs A.id)
    hes hfs_eq hlen_pre.symm) $$ HA_re with ⟨Hdrop, HA_rem⟩
  let A' : RegionAbs := { A with entries := pre ++ suf }
  let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A.id then fs_pre ++ fs_suf else F_abs id
  have hupd_eq : Ω.updateAbsEntries A.id (pre ++ suf) = (Ω.updateAbs A.id (fun _ => A')) := by
    dsimp only [SymState.updateAbsEntries, SymState.updateAbs, A']
    congr 1; refine List.map_congr_left fun B hB => ?_
    by_cases hid : B.id = A.id
    · obtain ⟨as₁, as₂, hsp⟩ := List.append_of_mem hA_mem
      have hcu : Ω.UniqueAbsAt A.id := huniq; dsimp only [SymState.UniqueAbsAt] at hcu
      have hBeq : B = A := by
        by_cases hne : B = A; exact hne
        exfalso; rw [hsp] at hB hcu; rcases List.mem_append.mp hB with h1 | h2
        · have := List.countP_pos_iff (p := (·.id == A.id)).mpr ⟨B, h1, beq_iff_eq.mpr hid⟩; simp [List.countP_append] at hcu; omega
        · rcases List.mem_cons.mp h2 with rfl | h3; exact hne rfl
          have := List.countP_pos_iff (p := (·.id == A.id)).mpr ⟨B, h3, beq_iff_eq.mpr hid⟩; simp [List.countP_append] at hcu; omega
      simp [hBeq]
    · simp [beq_false_of_ne hid]
  have hperm_rem : ((Ω.removeAbs A.id).pushAbs A').abs.Perm Ω'.abs := by
    have h1 := List.perm_append_singleton A' (Ω.removeAbs A.id).abs
    have hp_upd : (Ω.updateAbs A.id (fun _ => A')).abs.Perm (A' :: (Ω.removeAbs A.id).abs) := by
      simpa [← hupd_eq] using cntPerm_updateAbsEntries_of_findAbs? (pre ++ suf) hA huniq
    exact h1.trans (by simpa [Ω', hupd_eq] using hp_upd.symm)
  have hfresh_rem : (Ω.removeAbs A.id).AbsIdFresh A'.id := fun ⟨B, hB, hid⟩ => by
    have hb := (List.mem_filter.mp hB).2; simp [A', hid] at hb
  have hnd_aid : ((shrReqs A.id).map Prod.fst).Nodup := by
    obtain ⟨as₁, as₂, hsp⟩ := List.append_of_mem hA_mem
    have h1 := hnd_r; rw [hsp, List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append] at h1
    exact (List.nodup_append.mp (List.nodup_append.mp h1).2.1).1
  have hdisj_rem_aid : ∀ B ∈ (Ω.removeAbs A.id).abs, ∀ q₁ ∈ shrReqs B.id, ∀ q₂ ∈ shrReqs A.id, q₁.1 ≠ q₂.1 := by
    intro B hB q₁ hq₁ q₂ hq₂
    have hB_mem : B ∈ Ω.abs := (List.mem_filter.mp hB).1
    have hB_ne : B.id ≠ A.id := bne_iff_ne.mp (List.mem_filter.mp hB).2
    have hBA : B ≠ A := fun h => hB_ne (congrArg RegionAbs.id h)
    obtain ⟨as₁, as₂, hsp⟩ := List.append_of_mem hA_mem
    have h1 := hnd_r; rw [hsp, List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append] at h1
    rw [hsp, List.mem_append, List.mem_cons] at hB_mem
    rcases hB_mem with hB1 | (rfl | hB2)
    · have hd := (List.nodup_append.mp h1).2.2
      exact hd q₁.1 (List.mem_map.mpr ⟨q₁, List.mem_flatMap.mpr ⟨B, hB1, hq₁⟩, rfl⟩)
        q₂.1 (List.mem_append_left _ (List.mem_map.mpr ⟨q₂, hq₂, rfl⟩))
    · exact absurd rfl hBA
    · have hd := (List.nodup_append.mp (List.nodup_append.mp h1).2.1).2.2
      exact fun heq => hd q₂.1 (List.mem_map.mpr ⟨q₂, hq₂, rfl⟩)
        q₁.1 (List.mem_map.mpr ⟨q₁, List.mem_flatMap.mpr ⟨B, hB2, hq₁⟩, rfl⟩) heq.symm
  have hmem_filt_A' : ∀ q ∈ (shrReqs A.id).filter (fun q => q.1 != ℓ), ∃ sn, .loanShr q.1 sn ∈ A'.entries := by
    intro q hq
    have hqm := (List.mem_filter.mp hq).1
    have hqne : q.1 ≠ ℓ := bne_iff_ne.mp (List.mem_filter.mp hq).2
    obtain ⟨sn, hsn⟩ := hmem_r A hA_mem q hqm
    rw [hes, List.mem_append, List.mem_append, List.mem_singleton] at hsn
    dsimp only [A']
    rcases hsn with (h1 | h2) | h3
    · exact ⟨sn, List.mem_append_left _ h1⟩
    · injection h2 with hℓ _; exact absurd hℓ hqne
    · exact ⟨sn, List.mem_append_right _ h3⟩
  by_cases hany : (shrReqs A.id).any (·.1 == ℓ) = true
  · obtain ⟨p, hp_mem, hp1b⟩ := List.any_eq_true.mp hany
    have hp1 : p.1 = ℓ := beq_iff_eq.mp hp1b
    have hlu : shrReqsLookup (shrReqs A.id) ℓ = some p.2 := by
      suffices aux : ∀ (rs : List (LLBC.Loan × Qp)),
          p ∈ rs → (rs.map Prod.fst).Nodup → shrReqsLookup rs ℓ = some p.2 from
        aux (shrReqs A.id) hp_mem hnd_aid
      intro rs hm hnd; dsimp only [shrReqsLookup]
      induction rs with | nil => cases hm | cons r rs ih =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
        rcases List.mem_cons.mp hm with rfl | htl
        · simp [hp1]
        · have hne : (r.1 == ℓ) = false := beq_false_of_ne fun he => hnd.1 ⟨p, htl, hp1.trans he.symm⟩
          simp [hne, ih htl hnd.2]
    have hq_ret_tot : e_drop.q_ret = some e_drop.q_tot :=
      e_drop.retTok_eq_tot_of_not_containsBorrowShrRes (he_root ▸ hnoBor) (he_root ▸ hsymB) (he_root ▸ hcanc0 hany)
    have hqeq : e_drop.q_ret = some p.2 := hq_ret_tot.trans (congrArg some (hq_match p.2 hlu).symm)
    have hperm_r : (shrReqs A.id).Perm (p :: (shrReqs A.id).filter (fun q => q.1 != ℓ)) := by
      suffices aux : ∀ (rs : List (LLBC.Loan × Qp)),
          p ∈ rs → (rs.map Prod.fst).Nodup → rs.Perm (p :: rs.filter (fun q => q.1 != ℓ)) from
        aux (shrReqs A.id) hp_mem hnd_aid
      intro rs hm hnd
      induction rs with | nil => cases hm | cons r rs ih =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
        rcases List.mem_cons.mp hm with hpr | htl
        · subst r
          have hnf : (p.1 != ℓ) = false := by simp [hp1]
          have hsf := List.filter_eq_self.mpr fun q hq => bne_iff_ne.mpr fun he => hnd.1 ⟨q, hq, he.trans hp1.symm⟩
          simp only [List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte, hsf]
          exact List.Perm.refl _
        · have hnt : (r.1 != ℓ) = true := bne_iff_ne.mpr fun he => hnd.1 ⟨p, htl, hp1.trans he.symm⟩
          simp only [List.filter_cons, hnt, ↓reduceIte]; exact (List.Perm.cons r (ih htl hnd.2)).trans (List.Perm.swap p r _)
    have htok_p : e_drop.retTok ⊢@{IProp GF} match S.get? (L p.1) with | some pin => pin.tokOf γt p.2 (L p.1) | none => emp := by
      have hLp : L p.1 = e_drop.ℓ_phys := by rw [hp1, ← he_root, e_drop.hL]
      dsimp only [AbsShrLoanLedgerEntry.retTok]; rw [hqeq, hLp, e_drop.hS]
    ihave Hshr_rem_upd : InterpAbsShrDagEager env L Γ Γ_symB S γt
        (fun id => if id == A'.id then [] else shrReqs' id) F_abs' (Ω.removeAbs A.id) $$ [Hrem]
    · have heq_f : (fun id => if id == A'.id then [] else shrReqs' id) =
          (fun id => if id == A.id then [] else shrReqs id) := by
        funext id; dsimp only [shrReqs', A']; cases id == A.id <;> simp
      rw [heq_f]
      irevert Hrem; unfold InterpAbsShrDagEager; iintro ⟨%hpure, Hrl⟩
      isplitr; · ipureintro; exact hpure
      iapply (BigSepL.bigSepL_mono
        (Φ := fun _ B => OwnAbsShrEntryEager env L Γ Γ_symB S γt (if B.id == A.id then [] else shrReqs B.id) B (F_abs B.id))
        (Ψ := fun _ B => OwnAbsShrEntryEager env L Γ Γ_symB S γt (if B.id == A.id then [] else shrReqs B.id) B (F_abs' B.id))
        fun {_} {B} hm => by
          have hneB : B.id ≠ A.id := bne_iff_ne.mp (List.mem_filter.mp (List.mem_of_getElem? hm)).2
          dsimp only [F_abs']; simp [beq_false_of_ne hneB])
      iexact Hrl
    cases hrem_eq : (shrReqs A.id).filter (fun q => q.1 != ℓ) with
    | nil =>
      have hperm_s : (shrReqs A.id).Perm [p] := by simpa [hrem_eq] using hperm_r
      have hreqs_c : InterpAbsLoanShrIn S L γt [p] ⊢@{IProp GF} InterpAbsLoanShrIn S L γt (shrReqs A.id) := by
        unfold InterpAbsLoanShrIn
        exact (BigSepL.bigSepL_perm (PROP := IProp GF) hperm_s).2
      ihave Htok1 : InterpAbsLoanShrIn S L γt (shrReqs A.id) $$ [Htok]
      · iapply hreqs_c; iapply (InterpAbsLoanShrIn_cons S L γt p []).mpr
        isplitl [Htok]; · iapply htok_p; iexact Htok
        · unfold InterpAbsLoanShrIn; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      imod (OwnAbsShrEntryEager.fire_shrReqs env L Γ Γ_symB S γt (shrReqs A.id) A' (fs_pre ++ fs_suf)) $$
        Hpool Htok1 HA_rem with ⟨Hpool', HentA'⟩
      ihave HA'_eag : OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs' A'.id) A' (F_abs' A'.id) $$ [HentA']
      · dsimp only [shrReqs', F_abs', A']; simp only [beq_self_eq_true, ↓reduceIte, hrem_eq]
        iapply (sm_ownAbsShrEntryEager_nil env L Γ Γ_symB S γt A' (fs_pre ++ fs_suf)).2; iexact HentA'
      have hshr'_nil : shrReqs' A'.id = [] := by simp [shrReqs', A', hrem_eq]
      ihave Hdag_p := sm_interpAbsShrDagEager_pushAbs hfresh_rem
        (by simp [hshr'_nil]) (fun _ _ _ _ _ h => by simp [hshr'_nil] at h) (fun _ h => by simp [hshr'_nil] at h)
        $$ Hshr_rem_upd HA'_eag
      imodintro; iexists fs_pre, fs_suf, f_drop
      isplitr; · ipureintro; exact ⟨hlen_pre, hlen_suf, hfs_eq⟩
      isplitl [Hpool']; · iexact Hpool'
      isplitl [Hdrop]; · iexact Hdrop
      isplitr; · simp [hany]; itrivial
      iapply (InterpAbsShrDagEager_absPerm hperm_rem); iexact Hdag_p
    | cons r rs =>
      ihave HA'_eag : OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs' A'.id) A' (F_abs' A'.id) $$ [HA_rem Htok]
      · dsimp only [shrReqs', F_abs', A']; simp only [beq_self_eq_true, ↓reduceIte, hrem_eq]
        iunfold OwnAbsShrEntryEager at HA_rem
        unfold OwnAbsShrEntryEager
        icases HA_rem with ⟨%hl', Hl', Hw'⟩
        isplitr; · ipureintro; exact hl'
        isplitl [Hl']; · iexact Hl'
        have hnz : shrReqs A.id ≠ [] := fun he => by rw [he] at hp_mem; cases hp_mem
        cases hs_orig : shrReqs A.id with
        | nil => exact absurd hs_orig hnz
        | cons x xs =>
          iintro Hpool_i Hrem_i
          have hreqs_c : (e_drop.retTok ∗ InterpAbsLoanShrIn S L γt (r :: rs)) ⊢@{IProp GF}
              InterpAbsLoanShrIn S L γt (x :: xs) := by
            rw [← hs_orig, ← hrem_eq]
            have hperm_in : InterpAbsLoanShrIn S L γt (p :: List.filter (fun q => q.1 != ℓ) (shrReqs A.id)) ⊢@{IProp GF}
                InterpAbsLoanShrIn S L γt (shrReqs A.id) := by
              unfold InterpAbsLoanShrIn
              exact (BigSepL.bigSepL_perm (PROP := IProp GF) hperm_r).2
            refine .trans ?_ hperm_in
            iintro ⟨Ht, Hr⟩; iapply (InterpAbsLoanShrIn_cons S L γt p _).mpr
            isplitl [Ht]
            · iapply htok_p; iexact Ht
            · iexact Hr
          ihave Hreqs_full := hreqs_c $$ [Htok Hrem_i]
          · iframe Htok Hrem_i
          iapply Hw' $$ Hpool_i Hreqs_full
      have hshr'_eq : shrReqs' A'.id = (shrReqs A.id).filter (fun q => q.1 != ℓ) := by simp [shrReqs', A']
      ihave Hdag_p := sm_interpAbsShrDagEager_pushAbs hfresh_rem
        (by rw [hshr'_eq]; exact (List.Sublist.map Prod.fst (List.filter_sublist)).nodup hnd_aid)
        (fun B hB q₁ hq₁ q₂ hq₂ => by
          have hneB : B.id ≠ A.id := bne_iff_ne.mp (List.mem_filter.mp hB).2
          have hq₁' : q₁ ∈ shrReqs B.id := by dsimp only [shrReqs'] at hq₁; simpa [beq_false_of_ne hneB] using hq₁
          rw [hshr'_eq] at hq₂
          exact hdisj_rem_aid B hB q₁ hq₁' q₂ (List.mem_filter.mp hq₂).1)
        (fun q hq => by rw [hshr'_eq] at hq; exact hmem_filt_A' q hq)
        $$ Hshr_rem_upd HA'_eag
      imodintro; iexists fs_pre, fs_suf, f_drop
      isplitr; · ipureintro; exact ⟨hlen_pre, hlen_suf, hfs_eq⟩
      isplitl [Hpool]; · iexact Hpool
      isplitl [Hdrop]; · iexact Hdrop
      isplitr; · simp [hany]; itrivial
      iapply (InterpAbsShrDagEager_absPerm hperm_rem); iexact Hdag_p
  · have hsf : (shrReqs A.id).filter (fun q => q.1 != ℓ) = shrReqs A.id := List.filter_eq_self.mpr fun q hq =>
      bne_iff_ne.mpr fun he => hany (List.any_eq_true.mpr ⟨q, hq, beq_iff_eq.mpr he⟩)
    have hshr_eq : shrReqs' = shrReqs := by
      funext id; dsimp only [shrReqs']; by_cases hid : id = A.id <;> simp [hid, hsf]
    rw [hshr_eq]
    ihave HA'_eag : OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs A'.id) A' (F_abs' A'.id) $$ [HA_rem]
    · dsimp only [F_abs', A']; simp only [beq_self_eq_true, ↓reduceIte]; iexact HA_rem
    ihave Hshr_rem_upd : InterpAbsShrDagEager env L Γ Γ_symB S γt
        (fun id => if id == A'.id then [] else shrReqs id) F_abs' (Ω.removeAbs A.id) $$ [Hrem]
    · irevert Hrem; unfold InterpAbsShrDagEager; iintro ⟨%hpure, Hrl⟩
      isplitr; · ipureintro; exact hpure
      iapply (BigSepL.bigSepL_mono
        (Φ := fun _ B => OwnAbsShrEntryEager env L Γ Γ_symB S γt (if B.id == A.id then [] else shrReqs B.id) B (F_abs B.id))
        (Ψ := fun _ B => OwnAbsShrEntryEager env L Γ Γ_symB S γt (if B.id == A'.id then [] else shrReqs B.id) B (F_abs' B.id))
        fun {_} {B} hm => by
          have hneB : B.id ≠ A.id := bne_iff_ne.mp (List.mem_filter.mp (List.mem_of_getElem? hm)).2
          dsimp only [F_abs', A']; simp [beq_false_of_ne hneB])
      iexact Hrl
    ihave Hdag_p := sm_interpAbsShrDagEager_pushAbs hfresh_rem
      (by dsimp only [A']; exact hnd_aid)
      (fun B hB q₁ hq₁ q₂ hq₂ => hdisj_rem_aid B hB q₁ hq₁ q₂ (by simpa [A'] using hq₂))
      (fun q hq => by dsimp only [A'] at hq; rw [← hsf] at hq; exact hmem_filt_A' q hq)
      $$ Hshr_rem_upd HA'_eag
    imodintro; iexists fs_pre, fs_suf, f_drop
    isplitr; · ipureintro; exact ⟨hlen_pre, hlen_suf, hfs_eq⟩
    isplitl [Hpool]; · iexact Hpool
    isplitl [Hdrop]; · iexact Hdrop
    isplitl [Htok]; · simp [hany]; iexact Htok
    iapply (InterpAbsShrDagEager_absPerm hperm_rem); iexact Hdag_p

/-- Eager `.union` composition on `OwnAbsShrEntryEager`: works for arbitrary non-empty `reqs₁`, `reqs₂`
    with ZERO `hshr_reqs` wand-firing (`shrReqs' := reqs₁ ++ reqs₂`)! -/
theorem sm_ownAbsShrEntryEager_merge_union
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {B₁ A₂ A_merged : RegionAbs} {fs₁ fs₂ : List AbsEntryFrac} {reqs₁ reqs₂ : List (LLBC.Loan × Qp)}
    (hent_m : A_merged.entries = B₁.entries ++ A₂.entries) :
    OwnAbsShrEntryEager env L Γ Γ_symB S γt reqs₁ B₁ fs₁ -∗
    OwnAbsShrEntryEager env L Γ Γ_symB S γt reqs₂ A₂ fs₂ -∗
      OwnAbsShrEntryEager env L Γ Γ_symB S γt (reqs₁ ++ reqs₂) A_merged (fs₁ ++ fs₂) := by
  unfold OwnAbsShrEntryEager
  iintro ⟨%hl1, Hl1, Hnl1⟩ ⟨%hl2, Hl2, Hnl2⟩
  have hl_m : A_merged.entries.length = (fs₁ ++ fs₂).length := by rw [hent_m]; simp [hl1, hl2]
  have hzip_m : A_merged.entries.zip (fs₁ ++ fs₂) = B₁.entries.zip fs₁ ++ A₂.entries.zip fs₂ := by
    rw [hent_m, List.zip_append hl1]
  have hf_l : (A_merged.entries.zip (fs₁ ++ fs₂)).filter (fun p => p.1.isLoanShr) =
      (B₁.entries.zip fs₁).filter (fun p => p.1.isLoanShr) ++ (A₂.entries.zip fs₂).filter (fun p => p.1.isLoanShr) := by
    rw [hzip_m, List.filter_append]
  have hf_nl : (A_merged.entries.zip (fs₁ ++ fs₂)).filter (fun p => !p.1.isLoanShr) =
      (B₁.entries.zip fs₁).filter (fun p => !p.1.isLoanShr) ++ (A₂.entries.zip fs₂).filter (fun p => !p.1.isLoanShr) := by
    rw [hzip_m, List.filter_append]
  isplitr; · ipureintro; exact hl_m
  isplitl [Hl1 Hl2]
  · rw [hf_l]; iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hl1 Hl2
  · rw [hf_nl]
    cases reqs₁ with
    | nil =>
      cases reqs₂ with
      | nil =>
        dsimp only [List.nil_append]
        iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hnl1 Hnl2
      | cons r₂ rs₂ =>
        dsimp only [List.nil_append]
        iintro Hpool Hreqs
        imod Hnl2 $$ Hpool Hreqs with ⟨Hpool', Hnl2'⟩
        imodintro; isplitl [Hpool']; · iexact Hpool'
        iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hnl1 Hnl2'
    | cons r₁ rs₁ =>
      cases reqs₂ with
      | nil =>
        simp only [List.append_nil]
        iintro Hpool Hreqs
        imod Hnl1 $$ Hpool Hreqs with ⟨Hpool', Hnl1'⟩
        imodintro; isplitl [Hpool']; · iexact Hpool'
        iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hnl1' Hnl2
      | cons r₂ rs₂ =>
        simp only [List.cons_append]
        iintro Hpool Hreqs
        have hreqs_sp : InterpAbsLoanShrIn S L γt (r₁ :: (rs₁ ++ (r₂ :: rs₂))) ⊢@{IProp GF}
            InterpAbsLoanShrIn S L γt (r₁ :: rs₁) ∗ InterpAbsLoanShrIn S L γt (r₂ :: rs₂) := by
          rw [← List.cons_append]
          unfold InterpAbsLoanShrIn
          exact (BigSepL.bigSepL_append (PROP := IProp GF)).mp
        icases hreqs_sp $$ Hreqs with ⟨Hr1, Hr2⟩
        imod Hnl1 $$ Hpool Hr1 with ⟨Hpool1, Hnl1'⟩
        imod Hnl2 $$ Hpool1 Hr2 with ⟨Hpool2, Hnl2'⟩
        imodintro; isplitl [Hpool2]; · iexact Hpool2
        iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hnl1' Hnl2'

theorem sm_hasNoLB_val_zero_pure (Γ_symB : SymBValEnv) (v : SymVal)
    (hnoLB : v.hasNoLoansOrBorrows = true) :
    ∀ (f_in : BorShrFracMap) (o : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      valShrFracSum o L₀ f_in ℓ_p v = 0 ∧ valResFracSum o L₀ f_in ℓ_p v = 0 ∧
      valSymBShrFracSum o Γ_symB L₀ ℓ_p v = 0 := by
  have hnl : v.hasLoans = false ∧ v.hasBorrows = false := (SymVal.hasNoLoansOrBorrows_iff v).mp hnoLB
  intro f_in o L₀ ℓ_p
  refine ⟨valShrFracSum_zero_of_noLB o L₀ ℓ_p f_in v hnoLB, ?_, ?_⟩
  · suffices aux : ∀ (w : SymVal),
        (w.hasLoans = false ∧ w.hasBorrows = false) → ∀ (f' : BorShrFracMap), valResFracSum o L₀ f' ℓ_p w = 0 from
      aux v hnl f_in
    intro w
    induction w using SymVal.ind with
    | bot _ | ignored _ | sym _ _ | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ =>
      intro _ _; rw [valResFracSum.eq_def]
    | loanMut _ _ | loanShr _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | symB _ _ =>
      intro hw _; simp [SymVal.hasLoans, SymVal.hasBorrows] at hw
    | box _ ih =>
      intro hw f'
      rw [valResFracSum.eq_def]; exact ih (by simpa [SymVal.hasLoans, SymVal.hasBorrows] using hw) f'.atInner
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro hw f'
      simp [SymVal.hasLoans, SymVal.hasBorrows] at hw; rw [valResFracSum.eq_def]; dsimp only
      suffices hfl : ∀ (gs : List SymVal), (∀ g ∈ gs, ∀ f'', valResFracSum o L₀ f'' ℓ_p g = 0) →
          ∀ k, valResFracSumList o L₀ f' ℓ_p k gs = 0 from
        hfl fs (fun g hg f'' => ih g hg ⟨hw.1 g hg, hw.2 g hg⟩ f'') 0
      intro gs hgs k; induction gs generalizing k with
      | nil => rw [valResFracSumList.eq_def]
      | cons g gs ihg =>
        rw [valResFracSumList.eq_def]; dsimp only
        rw [hgs g (.head _) (f'.atIdx k), ihg (fun g' hg' => hgs g' (.tail _ hg')) (k + 1), Rat.add_zero]
  · suffices aux : ∀ (w : SymVal),
        (w.hasLoans = false ∧ w.hasBorrows = false) → valSymBShrFracSum o Γ_symB L₀ ℓ_p w = 0 from
      aux v hnl
    intro w hw
    induction w using SymVal.ind with
    | bot _ | ignored _ | sym _ _ | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ =>
      rw [valSymBShrFracSum.eq_def]
    | loanMut _ _ | loanShr _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | symB _ _ =>
      simp [SymVal.hasLoans, SymVal.hasBorrows] at hw
    | box _ ih =>
      rw [valSymBShrFracSum.eq_def]; exact ih (by simpa [SymVal.hasLoans, SymVal.hasBorrows] using hw)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp [SymVal.hasLoans, SymVal.hasBorrows] at hw; rw [valSymBShrFracSum.eq_def]; dsimp only
      suffices hfl : ∀ (gs : List SymVal), (∀ g ∈ gs, valSymBShrFracSum o Γ_symB L₀ ℓ_p g = 0) →
          valSymBShrFracSumList o Γ_symB L₀ ℓ_p gs = 0 from
        hfl fs (fun g hg => ih g hg ⟨hw.1 g hg, hw.2 g hg⟩)
      intro gs hgs; induction gs with
      | nil => rw [valSymBShrFracSumList.eq_def]
      | cons g gs ihg =>
        rw [valSymBShrFracSumList.eq_def]; dsimp only
        rw [hgs g (.head _), ihg (fun g' hg' => hgs g' (.tail _ hg')), Rat.add_zero]

theorem sm_hasNoLB_borrowMut_zero_pure (ℓ : LLBC.Loan) {v : SymVal}
    (hnoLB : v.hasNoLoansOrBorrows = true) (f : AbsEntryFrac)
    (Γ_symB : SymBValEnv) (o : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) :
    absEntryFracVal o L₀ ℓ_p (.borrowMut ℓ v) f = 0 ∧
    absEntryResFracVal o L₀ ℓ_p (.borrowMut ℓ v) f = 0 ∧
    absEntrySymBShrFracVal o Γ_symB L₀ ℓ_p (.borrowMut ℓ v) f = 0 := by
  cases f with
  | none | parked | shr _ => cases v <;> simp [absEntryFracVal, absEntryResFracVal, absEntrySymBShrFracVal]
  | sub F_in =>
    have hnl : v.hasLoans = false ∧ v.hasBorrows = false := (SymVal.hasNoLoansOrBorrows_iff v).mp hnoLB
    cases v with
    | ignored _ => simp [absEntryFracVal, absEntryResFracVal, absEntrySymBShrFracVal]
    | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | symB _ _ | loanMut _ _ | loanShr _ _ =>
      simp [SymVal.hasLoans, SymVal.hasBorrows] at hnl
    | _ =>
      have hz := sm_hasNoLB_val_zero_pure Γ_symB _ hnoLB F_in o L₀ ℓ_p
      exact ⟨hz.1, hz.2.1, hz.2.2⟩

private theorem sm_ownAbsShrEntryEager_drop_nonLoanShr
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {reqs : List (LLBC.Loan × Qp)} {A : RegionAbs} {fs : List AbsEntryFrac}
    {pre suf : List AbsProjEntry} {e_rm : AbsProjEntry}
    (hes : A.entries = pre ++ [e_rm] ++ suf) (hnl_rm : e_rm.isLoanShr = false) :
    OwnAbsShrEntryEager env L Γ Γ_symB S γt reqs A fs ⊢@{IProp GF}
      ∃ (fs_pre fs_suf : List AbsEntryFrac) (f_rm : AbsEntryFrac),
        ⌜fs_pre.length = pre.length ∧ fs_suf.length = suf.length ∧ fs = fs_pre ++ [f_rm] ++ fs_suf⌝ ∗
        OwnAbsShrEntryEager env L Γ Γ_symB S γt reqs { A with entries := pre ++ suf } (fs_pre ++ fs_suf) := by
  unfold OwnAbsShrEntryEager
  iintro ⟨%hlen, Hl, Hnl⟩
  have hn_lt : pre.length < fs.length := by rw [← hlen, hes]; simp
  let fs_pre := fs.take pre.length
  let f_rm := fs[pre.length]
  let fs_suf := fs.drop (pre.length + 1)
  have hlen_pre : fs_pre.length = pre.length := by simp [fs_pre]; omega
  have hfs_eq : fs = fs_pre ++ [f_rm] ++ fs_suf := by
    have h1 := (List.take_append_drop pre.length fs).symm
    have h2 := List.drop_eq_getElem_cons hn_lt
    rw [h1, h2]; simp [fs_pre, f_rm, fs_suf]
  have hlen_suf : fs_suf.length = suf.length := by
    have h1 := congrArg List.length hfs_eq; have h2 := congrArg List.length hes
    rw [← hlen] at h1; simp at h1 h2; omega
  have hzip_old : A.entries.zip fs = pre.zip fs_pre ++ (e_rm, f_rm) :: suf.zip fs_suf := by
    rw [hes, hfs_eq, List.append_assoc, List.append_assoc, List.zip_append hlen_pre.symm]
    dsimp only [List.singleton_append]; rw [List.zip_cons_cons]
  have hzip_new : (pre ++ suf).zip (fs_pre ++ fs_suf) = pre.zip fs_pre ++ suf.zip fs_suf :=
    List.zip_append hlen_pre.symm
  have hf_l : (A.entries.zip fs).filter (fun p => p.1.isLoanShr) =
      ((pre ++ suf).zip (fs_pre ++ fs_suf)).filter (fun p => p.1.isLoanShr) := by
    rw [hzip_old, hzip_new, List.filter_append, List.filter_append, List.filter_cons, hnl_rm]; simp
  have hf_nl : ((A.entries.zip fs).filter (fun p => !p.1.isLoanShr)).Perm
      ((e_rm, f_rm) :: (((pre ++ suf).zip (fs_pre ++ fs_suf)).filter (fun p => !p.1.isLoanShr))) := by
    rw [hzip_old, hzip_new, List.filter_append, List.filter_append, List.filter_cons, hnl_rm]
    simp only [Bool.not_false, ↓reduceIte]; exact List.perm_middle
  iexists fs_pre, fs_suf, f_rm
  isplitr; · ipureintro; exact ⟨hlen_pre, hlen_suf, hfs_eq⟩
  isplitr; · ipureintro; simp [hlen_pre, hlen_suf]
  isplitl [Hl]; · dsimp only; rw [← hf_l]; iexact Hl
  cases reqs with
  | nil =>
    icases (BigSepL.bigSepL_perm (PROP := IProp GF) hf_nl).1 $$ Hnl with Hnl'
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hnl' with ⟨_, Hrem⟩
    iexact Hrem
  | cons r rs =>
    iintro Hpool Hreqs
    imod Hnl $$ Hpool Hreqs with ⟨Hpool', Hnl'⟩
    icases (BigSepL.bigSepL_perm (PROP := IProp GF) hf_nl).1 $$ Hnl' with Hnl''
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hnl'' with ⟨_, Hrem⟩
    imodintro; iframe Hpool' Hrem

private theorem sm_ownAbsShrEntryEager_extract_nonLoanShr_nil
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {A : RegionAbs} {fs : List AbsEntryFrac}
    {pre suf : List AbsProjEntry} {e_rm : AbsProjEntry}
    (hes : A.entries = pre ++ [e_rm] ++ suf) (hnl_rm : e_rm.isLoanShr = false) :
    OwnAbsShrEntryEager env L Γ Γ_symB S γt [] A fs ⊢@{IProp GF}
      ∃ (fs_pre fs_suf : List AbsEntryFrac) (f_rm : AbsEntryFrac),
        ⌜fs_pre.length = pre.length ∧ fs_suf.length = suf.length ∧ fs = fs_pre ++ [f_rm] ++ fs_suf⌝ ∗
        InterpAbsEntryF env L Γ Γ_symB S γt e_rm f_rm ∗
        OwnAbsShrEntryEager env L Γ Γ_symB S γt [] { A with entries := pre ++ suf } (fs_pre ++ fs_suf) := by
  unfold OwnAbsShrEntryEager
  iintro ⟨%hlen, Hl, Hnl⟩
  have hn_lt : pre.length < fs.length := by rw [← hlen, hes]; simp
  let fs_pre := fs.take pre.length
  let f_rm := fs[pre.length]
  let fs_suf := fs.drop (pre.length + 1)
  have hlen_pre : fs_pre.length = pre.length := by simp [fs_pre]; omega
  have hfs_eq : fs = fs_pre ++ [f_rm] ++ fs_suf := by
    have h1 := (List.take_append_drop pre.length fs).symm
    have h2 := List.drop_eq_getElem_cons hn_lt
    rw [h1, h2]; simp [fs_pre, f_rm, fs_suf]
  have hlen_suf : fs_suf.length = suf.length := by
    have h1 := congrArg List.length hfs_eq; have h2 := congrArg List.length hes
    rw [← hlen] at h1; simp at h1 h2; omega
  have hzip_old : A.entries.zip fs = pre.zip fs_pre ++ (e_rm, f_rm) :: suf.zip fs_suf := by
    rw [hes, hfs_eq, List.append_assoc, List.append_assoc, List.zip_append hlen_pre.symm]
    dsimp only [List.singleton_append]; rw [List.zip_cons_cons]
  have hzip_new : (pre ++ suf).zip (fs_pre ++ fs_suf) = pre.zip fs_pre ++ suf.zip fs_suf :=
    List.zip_append hlen_pre.symm
  have hf_l : (A.entries.zip fs).filter (fun p => p.1.isLoanShr) =
      ((pre ++ suf).zip (fs_pre ++ fs_suf)).filter (fun p => p.1.isLoanShr) := by
    rw [hzip_old, hzip_new, List.filter_append, List.filter_append, List.filter_cons, hnl_rm]; simp
  have hf_nl : ((A.entries.zip fs).filter (fun p => !p.1.isLoanShr)).Perm
      ((e_rm, f_rm) :: (((pre ++ suf).zip (fs_pre ++ fs_suf)).filter (fun p => !p.1.isLoanShr))) := by
    rw [hzip_old, hzip_new, List.filter_append, List.filter_append, List.filter_cons, hnl_rm]
    simp only [Bool.not_false, ↓reduceIte]; exact List.perm_middle
  icases (BigSepL.bigSepL_perm (PROP := IProp GF) hf_nl).1 $$ Hnl with Hnl'
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hnl' with ⟨Hrm, Hrem⟩
  iexists fs_pre, fs_suf, f_rm
  isplitr; · ipureintro; exact ⟨hlen_pre, hlen_suf, hfs_eq⟩
  isplitl [Hrm]; · iexact Hrm
  isplitr; · ipureintro; simp [hlen_pre, hlen_suf]
  isplitl [Hl]; · dsimp only; rw [← hf_l]; iexact Hl
  iexact Hrem

abbrev sm_noBorOriginColl_of_guard := @os_noBorOriginColl_of_guard
abbrev sm_merge_wireCoherent := @os_merge_wireCoherent

theorem sm_mergeAbs_disj_cp {Ω : SymState} (hu : Ω.AllUniqueAbs) (hpwf : Ω.ParentsWF)
    {A₁ A₂ : RegionAbs} (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hacyc : Ω.parentsReachable A₁.id A₂.id = false ∧ Ω.parentsReachable A₂.id A₁.id = false) :
    ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents := by
  have hA₁_mem : A₁ ∈ Ω.abs := List.mem_of_find?_eq_some hA₁
  have hA₂_mem : A₂ ∈ Ω.abs := List.mem_of_find?_eq_some hA₂
  obtain ⟨rank, hrank⟩ := hpwf.acyclic
  intro B hB _ _ hor; refine ⟨fun hm1 => ?_, fun hm2 => ?_⟩
  · rcases hor with h1 | h2
    · have := hrank B hB A₁.id h1; have := hrank A₁ hA₁_mem B.id hm1; omega
    · have hr12 := srelWF_parentsReachable_of_parent hu hpwf hrank hA₁_mem hm1 (srelWF_parentsReachable_direct hu hB h2)
      rw [hacyc.1] at hr12; cases hr12
  · rcases hor with h1 | h2
    · have hr21 := srelWF_parentsReachable_of_parent hu hpwf hrank hA₂_mem hm2 (srelWF_parentsReachable_direct hu hB h1)
      rw [hacyc.2] at hr21; cases hr21
    · have := hrank B hB A₂.id h2; have := hrank A₂ hA₂_mem B.id hm2; omega

theorem sm_mergeParentChild_disj_cp {Ω : SymState} (hu : Ω.AllUniqueAbs) (hpwf : Ω.ParentsWF)
    {A₁ A₂ : RegionAbs} (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hnoBack : Ω.parentsReachable A₂.id A₁.id = false)
    (hnoIndirect : ∀ p ∈ A₁.parents, p ≠ A₂.id → Ω.parentsReachable p A₂.id = false) :
    ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents := by
  have hA₁_mem : A₁ ∈ Ω.abs := List.mem_of_find?_eq_some hA₁
  have hA₂_mem : A₂ ∈ Ω.abs := List.mem_of_find?_eq_some hA₂
  obtain ⟨rank, hrank⟩ := hpwf.acyclic
  intro B hB _ hne2 hor; refine ⟨fun hm1 => ?_, fun hm2 => ?_⟩
  · rcases hor with h1 | h2
    · have := hrank B hB A₁.id h1; have := hrank A₁ hA₁_mem B.id hm1; omega
    · have hf := hnoIndirect B.id hm1 hne2; have ht := srelWF_parentsReachable_direct hu hB h2; rw [ht] at hf; cases hf
  · rcases hor with h1 | h2
    · have hr21 := srelWF_parentsReachable_of_parent hu hpwf hrank hA₂_mem hm2 (srelWF_parentsReachable_direct hu hB h1)
      rw [hnoBack] at hr21; cases hr21
    · have := hrank B hB A₂.id h2; have := hrank A₂ hA₂_mem B.id hm2; omega

theorem sm_merge_proj_nd {ext : ExtSigEnv} {Ω : SymState} (hc : CountingWF ext Ω) :
    ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup :=
  fun A hA σ τ rs he => (hc.projCov.maskWF A hA (.projLoans σ τ rs) he).2.1

theorem sm_merge_disj_out1_out2 {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id) :
    ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst := by
  have hp1 := cntPerm_cons_removeAbs_of_findAbs? hA₁ huniq₁
  have hA₂' : (Ω.removeAbs A₁.id).findAbs? A₂.id = some A₂ := by rw [SymState.findAbs?_removeAbs_ne Ω hne.symm]; exact hA₂
  have huniq₂' : (Ω.removeAbs A₁.id).UniqueAbsAt A₂.id := by
    have hpeq := List.Perm.countP_eq (fun B : RegionAbs => B.id == A₂.id) hp1
    simp only [List.countP_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at hpeq
    dsimp only [SymState.UniqueAbsAt] at huniq₂ ⊢; omega
  have hp2 := cntPerm_cons_removeAbs_of_findAbs? hA₂' huniq₂'
  have hp_all : Ω.abs.Perm (A₁ :: A₂ :: ((Ω.removeAbs A₁.id).removeAbs A₂.id).abs) := hp1.trans (.cons A₁ hp2)
  have hA₁_mem : A₁ ∈ Ω.abs := List.mem_of_find?_eq_some hA₁
  intro k hk2 _ hk1
  have hbm_of : ∀ {A : RegionAbs} {ℓ}, (.loan ℓ : BackSlotKey) ∈ (absOutKeys A).map Prod.fst → ∃ v, .borrowMut ℓ v ∈ A.entries := by
    intro A ℓ hm; simp only [absOutKeys, List.mem_map, List.mem_flatMap] at hm
    rcases hm with ⟨⟨k', τ'⟩, ⟨e, he, hk⟩, hfst⟩
    cases e with
    | borrowMut ℓ' v =>
      simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList, Prod.mk.injEq] at hk
      rcases hk with ⟨_, _, h1, _⟩; rw [← h1] at hfst; injection hfst with hℓ; subst hℓ; exact ⟨v, he⟩
    | projBorrows _ _ R =>
      simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at hk
      rcases hk with ⟨_, _, ⟨_, _, h1, _⟩⟩; rw [← h1] at hfst; cases hfst
    | symProj _ _ R isLoan =>
      cases isLoan with
      | true => simp [absOutKeysOfEntry] at hk
      | false =>
        simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at hk
        rcases hk with ⟨_, _, ⟨_, _, h1, _⟩⟩; rw [← h1] at hfst; cases hfst
    | _ => simp [absOutKeysOfEntry] at hk
  have hpb_of : ∀ {A : RegionAbs} {σ r}, (BackSlotKey.proj σ r : BackSlotKey) ∈ (absOutKeys A).map Prod.fst →
      ∃ e ∈ A.entries, (∃ τ R, e = .projBorrows σ τ R ∧ r ∈ R) ∨ (∃ τ R, e = .symProj σ τ R false ∧ r ∈ R) := by
    intro A σ r hm; simp only [absOutKeys, List.mem_map, List.mem_flatMap] at hm
    rcases hm with ⟨⟨k', τ'⟩, ⟨e, he, hk⟩, hfst⟩
    cases e with
    | borrowMut _ v =>
      simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList, Prod.mk.injEq] at hk
      rcases hk with ⟨_, _, h1, _⟩; rw [← h1] at hfst; cases hfst
    | projBorrows σ' τ' R =>
      simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at hk
      rcases hk with ⟨r', hr', ⟨_, _, h1, _⟩⟩; rw [← h1] at hfst; injection hfst with hσ hr; subst hσ hr
      exact ⟨.projBorrows σ' τ' R, he, Or.inl ⟨τ', R, rfl, hr'⟩⟩
    | symProj σ' τ' R isLoan =>
      cases isLoan with | true => simp [absOutKeysOfEntry] at hk | false =>
        simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at hk
        rcases hk with ⟨r', hr', ⟨_, _, h1, _⟩⟩; rw [← h1] at hfst; injection hfst with hσ hr; subst hσ hr
        exact ⟨.symProj σ' τ' R false, he, Or.inr ⟨τ', R, rfl, hr'⟩⟩
    | _ => simp [absOutKeysOfEntry] at hk
  cases k with
  | loan ℓ =>
    obtain ⟨v₁, hv₁⟩ := hbm_of hk1; obtain ⟨v₂, hv₂⟩ := hbm_of hk2
    have hc1 : 1 ≤ (mutBorrowsInAbs A₁).count ℓ := List.count_pos_iff.mpr
      ((mem_mutBorrowsInAbs_iff ℓ A₁).mpr (List.any_eq_true.mpr ⟨.borrowMut ℓ v₁, hv₁, by simp [AbsProjEntry.containsBorrowMut]⟩))
    have hc2 : 1 ≤ (mutBorrowsInAbs A₂).count ℓ := List.count_pos_iff.mpr
      ((mem_mutBorrowsInAbs_iff ℓ A₂).mpr (List.any_eq_true.mpr ⟨.borrowMut ℓ v₂, hv₂, by simp [AbsProjEntry.containsBorrowMut]⟩))
    have hle1 : Ω.allMutBorrows.count ℓ ≤ 1 := by
      change mutBorrowCount Ω ℓ ≤ 1
      rw [hc.mutCons.countEq ℓ]
      exact hc.mutCons.loanCountLe ℓ
    rw [SymState.count_allMutBorrows_eq, (cntPerm_flatMap hp_all mutBorrowsInAbs).count_eq ℓ] at hle1
    simp only [List.flatMap_cons, List.count_append] at hle1; omega
  | proj σ r =>
    obtain ⟨e₁, he₁, hk_1⟩ := hpb_of hk1; obtain ⟨e₂, he₂, hk_2⟩ := hpb_of hk2
    have hmask₁ := hc.projCov.maskWF A₁ hA₁_mem e₁ he₁
    have hne_er : r ≠ .erased := by rcases hk_1 with ⟨τ, R, rfl, hr⟩ | ⟨τ, R, rfl, hr⟩ <;> exact fun he => hmask₁.2.2.1 (he ▸ hr)
    have h1 : 1 ≤ A₁.countProjBorrowRegion σ r := by
      dsimp only [RegionAbs.countProjBorrowRegion]; have := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ r) he₁
      rcases hk_1 with ⟨τ, R, rfl, hr⟩ | ⟨τ, R, rfl, hr⟩
      · have h1e : AbsProjEntry.countProjBorrowRegion σ r (.projBorrows σ τ R) = 1 := by simp [AbsProjEntry.countProjBorrowRegion, hr]
        omega
      · have h1e : AbsProjEntry.countProjBorrowRegion σ r (.symProj σ τ R false) = 1 := by simp [AbsProjEntry.countProjBorrowRegion, hr]
        omega
    have h2 : 1 ≤ A₂.countProjBorrowRegion σ r := by
      dsimp only [RegionAbs.countProjBorrowRegion]; have := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ r) he₂
      rcases hk_2 with ⟨τ, R, rfl, hr⟩ | ⟨τ, R, rfl, hr⟩
      · have h1e : AbsProjEntry.countProjBorrowRegion σ r (.projBorrows σ τ R) = 1 := by simp [AbsProjEntry.countProjBorrowRegion, hr]
        omega
      · have h1e : AbsProjEntry.countProjBorrowRegion σ r (.symProj σ τ R false) = 1 := by simp [AbsProjEntry.countProjBorrowRegion, hr]
        omega
    have hcons := hc.projCov.conservation σ r hne_er
    dsimp only [ProjRegionConservation, projBorrowRegionCount] at hcons
    rw [cntPerm_sum_map hp_all (RegionAbs.countProjBorrowRegion σ r)] at hcons
    simp only [List.map_cons, List.sum_cons] at hcons; omega
  | _ =>
    simp only [absOutKeys, List.mem_map, List.mem_flatMap] at hk1
    rcases hk1 with ⟨⟨k', τ'⟩, ⟨e, _, hk⟩, hfst⟩
    cases e with
    | borrowMut _ v =>
      simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList, Prod.mk.injEq] at hk
      rcases hk with ⟨_, _, h1, _⟩; rw [← h1] at hfst; cases hfst
    | projBorrows _ _ R =>
      simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at hk
      rcases hk with ⟨_, _, ⟨_, _, h1, _⟩⟩; rw [← h1] at hfst; cases hfst
    | symProj _ _ R isLoan =>
      cases isLoan with
      | true => simp [absOutKeysOfEntry] at hk
      | false =>
        simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at hk
        rcases hk with ⟨_, _, ⟨_, _, h1, _⟩⟩; rw [← h1] at hfst; cases hfst
    | _ => simp [absOutKeysOfEntry] at hk

private theorem sm_containsLoan_of_containsLoan_pushEmpty {Ω : SymState} {aid : AbsId}
    {regions : List RegionVar} {ℓ : LLBC.Loan}
    (h : (Ω.pushAbs { id := aid, regions }).containsLoan ℓ) : Ω.containsLoan ℓ := by
  rcases h with h1 | h2 | h3 | ⟨B, hB, hb⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · rcases List.mem_append.mp hB with hB0 | hB1
    · exact Or.inr (Or.inr (Or.inr ⟨B, hB0, hb⟩))
    · rw [List.mem_singleton.mp hB1] at hb; simp [RegionAbs.containsLoan] at hb

theorem sm_fAbsFreeCoherent_pushEmptyAbs
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω : SymState} {F_abs F_abs_free : AbsId → List AbsEntryFrac}
    {bag : CallShrWandsBag T GF Eff pc S L γt}
    {aid : AbsId} {regions : List RegionVar}
    (hfresh : Ω.AbsIdFresh aid)
    (hf : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag) :
    CallShrWandsBag.fAbsFreeCoherent (Ω.pushAbs { id := aid, regions })
      (fun id => if id == aid then [] else F_abs id)
      (fun id => if id == aid then [] else F_abs_free id) bag := by
  have hwl : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt),
      CallShrWandsBag.WandListWf Ω ws bag.relays →
      CallShrWandsBag.WandListWf (Ω.pushAbs { id := aid, regions }) ws bag.relays := by
    intro ws; induction ws with
    | nil => intro _; trivial
    | cons w ws ih =>
      intro hwf
      refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
        (fun p hp hpc =>
          ⟨(hwf.2.2.2.2.1 p hp hpc).1.imp (fun ⟨B, hB, hr⟩ => ⟨B, List.mem_append_left _ hB, hr⟩) id,
           (hwf.2.2.2.2.1 p hp hpc).2⟩),
        hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
        (fun p hp hnc => (hwf.2.2.2.2.2.2.2.1 p hp hnc).imp (fun ⟨B, hB, hr⟩ => ⟨B, List.mem_append_left _ hB, hr⟩) id),
        ih hwf.2.2.2.2.2.2.2.2⟩
  refine ⟨fun w hw p hp hnc => ?_, ⟨hf.2.1.1, fun r hr => ?_⟩, fun B hB => ?_, hwl bag.wands hf.2.2.2⟩
  · obtain ⟨B, hB, hid, ty, hget⟩ := hf.1 w hw p hp hnc
    exact ⟨B, List.mem_append_left _ hB, hid, ty, hget⟩
  · obtain ⟨hnc, hsum⟩ := hf.2.1.2 r hr
    exact ⟨fun hc => hnc (sm_containsLoan_of_containsLoan_pushEmpty hc), hsum⟩
  · rcases List.mem_append.mp hB with hB0 | hB1
    · have hne : B.id ≠ aid := fun h => hfresh ⟨B, hB0, h⟩
      obtain ⟨hnoPark, hl1, hl2, hloop⟩ := hf.2.2.1 B hB0
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hnoPark, hl1, hl2, fun idx e he => hloop idx e he⟩
    · have hBeq : B = { id := aid, regions := regions } := List.mem_singleton.mp hB1
      subst B
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro _ h; simp at h
      · simp
      · simp
      · intro idx e he; dsimp only at he; cases idx <;> cases he

private theorem sm_containsLoan_of_containsLoan_removeAbs {Ω : SymState} {aid : AbsId} {ℓ : LLBC.Loan}
    (h : (Ω.removeAbs aid).containsLoan ℓ) : Ω.containsLoan ℓ := by
  rcases h with h1 | h2 | h3 | ⟨B, hB, hb⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr ⟨B, (List.mem_filter.mp hB).1, hb⟩))

theorem sm_fAbsFreeCoherent_clearAbs
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω : SymState} {F_abs F_abs_free : AbsId → List AbsEntryFrac}
    {bag : CallShrWandsBag T GF Eff pc S L γt}
    {A : RegionAbs}
    (huniq : Ω.AllUniqueAbs) (hA : Ω.findAbs? A.id = some A) (hemp : A.entries = [])
    (hf : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag) :
    CallShrWandsBag.fAbsFreeCoherent (Ω.removeAbs A.id) F_abs F_abs_free bag := by
  have hmem_rem : ∀ B ∈ Ω.abs, ∀ ℓ sn, .loanShr ℓ sn ∈ B.entries → B ∈ (Ω.removeAbs A.id).abs := by
    intro B hB ℓ sn hsn
    refine List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun hba => ?_⟩
    have hBA := huniq.eq_of_findAbs? hA hB hba
    rw [hBA, hemp] at hsn; cases hsn
  have hwl : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt),
      CallShrWandsBag.WandListWf Ω ws bag.relays →
      CallShrWandsBag.WandListWf (Ω.removeAbs A.id) ws bag.relays := by
    intro ws; induction ws with
    | nil => intro _; trivial
    | cons w ws ih =>
      intro hwf
      refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
        (fun p hp hpc =>
          ⟨(hwf.2.2.2.2.1 p hp hpc).1.imp (fun ⟨B, hB, hid, sn, hsn⟩ => ⟨B, hmem_rem B hB _ sn hsn, hid, sn, hsn⟩) id,
           (hwf.2.2.2.2.1 p hp hpc).2⟩),
        hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
        (fun p hp hnc => (hwf.2.2.2.2.2.2.2.1 p hp hnc).imp (fun ⟨B, hB, hid, sn, hsn⟩ => ⟨B, hmem_rem B hB _ sn hsn, hid, sn, hsn⟩) id),
        ih hwf.2.2.2.2.2.2.2.2⟩
  refine ⟨fun w hw p hp hnc => ?_, ⟨hf.2.1.1, fun r hr => ?_⟩, fun B hB => hf.2.2.1 B (List.mem_filter.mp hB).1, hwl bag.wands hf.2.2.2⟩
  · obtain ⟨B, hB, hid, ty, hget⟩ := hf.1 w hw p hp hnc
    by_cases hba : B.id = A.id
    · exfalso; have hBA := huniq.eq_of_findAbs? hA hB hba; rw [hBA, hemp] at hget; cases hget
    · exact ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hba⟩, hid, ty, hget⟩
  · obtain ⟨hnc, hsum⟩ := hf.2.1.2 r hr
    exact ⟨fun hc => hnc (sm_containsLoan_of_containsLoan_removeAbs hc), hsum⟩

abbrev sm_symTraitRef_eqUpToRegions_refl := @os_symTraitRef_eqUpToRegions_refl
abbrev sm_symTy_eqUpToRegions_refl := @os_symTy_eqUpToRegions_refl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sm_merge_bor_proj_eq {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) {A₁ A₂ : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id) :
    ∀ σ r τ₁ τ₂,
      (∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
        ∃ R, (e = .projBorrows σ τ₁ R ∨ e = .symProj σ τ₁ R false) ∧ r ∈ R) →
      (∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
        ∃ R, (e = .projBorrows σ τ₂ R ∨ e = .symProj σ τ₂ R false) ∧ r ∈ R) →
      τ₁.eqUpToRegions τ₂ = true := by
  have hA₁_mem : A₁ ∈ Ω.abs := List.mem_of_find?_eq_some hA₁
  have hA₂_mem : A₂ ∈ Ω.abs := List.mem_of_find?_eq_some hA₂
  have hp1 := cntPerm_cons_removeAbs_of_findAbs? hA₁ huniq₁
  have hA₂' : (Ω.removeAbs A₁.id).findAbs? A₂.id = some A₂ := by
    rw [SymState.findAbs?_removeAbs_ne Ω hne.symm]; exact hA₂
  have huniq₂' : (Ω.removeAbs A₁.id).UniqueAbsAt A₂.id := by
    have hpeq := List.Perm.countP_eq (fun B : RegionAbs => B.id == A₂.id) hp1
    simp only [List.countP_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at hpeq
    dsimp only [SymState.UniqueAbsAt] at huniq₂ ⊢; omega
  have hp2 := cntPerm_cons_removeAbs_of_findAbs? hA₂' huniq₂'
  have hp_all : Ω.abs.Perm (A₁ :: A₂ :: ((Ω.removeAbs A₁.id).removeAbs A₂.id).abs) := hp1.trans (.cons A₁ hp2)
  intro σ r τ₁ τ₂ ⟨B₁, hB₁, e₁, he₁, R₁, hk₁, hr₁⟩ ⟨B₂, hB₂, e₂, he₂, R₂, hk₂, hr₂⟩
  have hB₁_Ω : B₁ ∈ Ω.abs := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hB₁; rcases hB₁ with rfl | rfl <;> assumption
  have hmask₁ := hc.projCov.maskWF B₁ hB₁_Ω e₁ he₁
  have hne_er : r ≠ .erased := by
    rcases hk₁ with rfl | rfl <;> exact fun he => hmask₁.2.2.1 (he ▸ hr₁)
  have hcons := hc.projCov.conservation σ r hne_er
  dsimp only [ProjRegionConservation, projBorrowRegionCount] at hcons
  rw [cntPerm_sum_map hp_all (RegionAbs.countProjBorrowRegion σ r)] at hcons
  simp only [List.map_cons, List.sum_cons] at hcons
  have hcnt_pos : ∀ (τ : SymTy) (R : List RegionVar) (e : AbsProjEntry),
      (e = .projBorrows σ τ R ∨ e = .symProj σ τ R false) → r ∈ R →
      AbsProjEntry.countProjBorrowRegion σ r e = 1 := fun τ R e hk hr => by
    rcases hk with rfl | rfl <;> simp [AbsProjEntry.countProjBorrowRegion, hr]
  have he_same_in : ∀ (A : RegionAbs) (e₁' e₂' : AbsProjEntry),
      e₁' ∈ A.entries → e₂' ∈ A.entries →
      AbsProjEntry.countProjBorrowRegion σ r e₁' = 1 →
      AbsProjEntry.countProjBorrowRegion σ r e₂' = 1 →
      A.countProjBorrowRegion σ r ≤ 1 →
      e₁' = e₂' := fun A e₁' e₂' h1 h2 hc1 hc2 hle => by
    obtain ⟨p, s, hes⟩ := List.append_of_mem h1
    rw [hes, List.mem_append, List.mem_cons] at h2
    rcases h2 with h2p | (rfl | h2s)
    · have := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ r) h2p
      have : A.countProjBorrowRegion σ r =
          (p.map (AbsProjEntry.countProjBorrowRegion σ r)).sum +
          AbsProjEntry.countProjBorrowRegion σ r e₁' +
          (s.map (AbsProjEntry.countProjBorrowRegion σ r)).sum := by
        dsimp only [RegionAbs.countProjBorrowRegion]; rw [hes, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
      omega
    · rfl
    · have := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ r) h2s
      have : A.countProjBorrowRegion σ r =
          (p.map (AbsProjEntry.countProjBorrowRegion σ r)).sum +
          AbsProjEntry.countProjBorrowRegion σ r e₁' +
          (s.map (AbsProjEntry.countProjBorrowRegion σ r)).sum := by
        dsimp only [RegionAbs.countProjBorrowRegion]; rw [hes, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
      omega
  have hc1 := hcnt_pos τ₁ R₁ e₁ hk₁ hr₁
  have hc2 := hcnt_pos τ₂ R₂ e₂ hk₂ hr₂
  have hb1 : 1 ≤ B₁.countProjBorrowRegion σ r := by
    dsimp only [RegionAbs.countProjBorrowRegion]; have := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ r) he₁; omega
  have hb2 : 1 ≤ B₂.countProjBorrowRegion σ r := by
    dsimp only [RegionAbs.countProjBorrowRegion]; have := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ r) he₂; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB₁ hB₂
  rcases hB₁ with h1 | h1 <;> rcases hB₂ with h2 | h2 <;> subst B₁ B₂
  · have heq := he_same_in A₁ e₁ e₂ he₁ he₂ hc1 hc2 (by omega)
    rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl <;> cases heq <;> exact os_symTy_eqUpToRegions_refl _
  · exfalso; omega
  · exfalso; omega
  · have heq := he_same_in A₂ e₁ e₂ he₁ he₂ hc1 hc2 (by omega)
    rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl <;> cases heq <;> exact os_symTy_eqUpToRegions_refl _

end Phase2MergeAndDrop

/-! ## Section 4: Shared Symbolic/Physical Root Token Extraction & `CallShrWandsBag` Perm/Dup Helpers -/

section Phase2MergeRootHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Non-negative fraction pin-token bucket indexed by physical loan `ℓ_phys` and `r : Rat`. -/
noncomputable def smOptPinTokByPhys (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_phys : LLBC.Loan) (r : Rat) : IProp GF :=
  if h : 0 < r then
    match S.get? ℓ_phys with
    | some pin => pin.tokOf γt ⟨r, h⟩ ℓ_phys
    | none => iprop(⌜False⌝)
  else iprop(emp)

/-- Non-negative fraction pin-token bucket indexed by symbolic root `ℓ_root` and `r : Rat`. -/
noncomputable def smOptPinTokByRoot (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (ℓ_root : LLBC.Loan) (r : Rat) : IProp GF :=
  smOptPinTokByPhys S γt (L ℓ_root) r

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
theorem sm_optPinTok_nonneg_of_not_pos {r : Rat} (hnn : 0 ≤ r) (hn : ¬ (0 < r)) : r = 0 := by
  grind

theorem sm_optPinTokByPhys_zero (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_phys : LLBC.Loan) :
    smOptPinTokByPhys S γt ℓ_phys 0 ⊣⊢@{IProp GF} emp := by
  unfold smOptPinTokByPhys
  have hn : ¬ (0 < (0 : Rat)) := by decide
  simp only [hn, ↓reduceDIte]
  exact .rfl

theorem sm_optPinTokByPhys_add (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_phys : LLBC.Loan) {r₁ r₂ : Rat} (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) :
    smOptPinTokByPhys S γt ℓ_phys r₁ ∗ smOptPinTokByPhys S γt ℓ_phys r₂ ⊢@{IProp GF}
      smOptPinTokByPhys S γt ℓ_phys (r₁ + r₂) := by
  by_cases hp1 : 0 < r₁ <;> by_cases hp2 : 0 < r₂
  · have hp12 : 0 < r₁ + r₂ := by grind
    unfold smOptPinTokByPhys
    simp only [hp1, hp2, hp12, ↓reduceDIte]
    cases S.get? ℓ_phys with
    | none => iintro ⟨%hf, _⟩; cases hf
    | some pin =>
      have hqeq : (⟨r₁, hp1⟩ : Qp) + ⟨r₂, hp2⟩ = ⟨r₁ + r₂, hp12⟩ := Subtype.ext rfl
      rw [← hqeq]
      exact (pin.instFractionalTokOf γt ℓ_phys).fractional ⟨r₁, hp1⟩ ⟨r₂, hp2⟩ |>.2
  · have hz2 := sm_optPinTok_nonneg_of_not_pos h2 hp2; subst hz2
    simp only [Rat.add_zero]; iintro ⟨H1, _⟩; iexact H1
  · have hz1 := sm_optPinTok_nonneg_of_not_pos h1 hp1; subst hz1
    simp only [Rat.zero_add]; iintro ⟨_, H2⟩; iexact H2
  · have hz1 := sm_optPinTok_nonneg_of_not_pos h1 hp1
    have hz2 := sm_optPinTok_nonneg_of_not_pos h2 hp2
    subst hz1 hz2; simp only [Rat.add_zero]
    iintro _; iapply (sm_optPinTokByPhys_zero S γt ℓ_phys).2; itrivial

theorem sm_optPinToks_empty_phys (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (r : LLBC.Loan → Rat) :
    ∀ ℓs : List LLBC.Loan, (∀ ℓ_p ∈ ℓs, r ℓ_p = 0) →
      iprop(emp) ⊢@{IProp GF} ([∗list] ℓ_p ∈ ℓs, smOptPinTokByPhys S γt ℓ_p (r ℓ_p))
  | [], _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | ℓ_p :: rest, hr => by
    iintro _; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl []
    · rw [hr ℓ_p (.head _)]; iapply (sm_optPinTokByPhys_zero S γt ℓ_p).2; itrivial
    · iapply (sm_optPinToks_empty_phys S γt r rest fun x hx => hr x (.tail _ hx)); itrivial

theorem sm_optPinToks_add_phys (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (r₁ r₂ : LLBC.Loan → Rat) (hr1 : ∀ ℓ_p, 0 ≤ r₁ ℓ_p) (hr2 : ∀ ℓ_p, 0 ≤ r₂ ℓ_p) :
    ∀ ℓs : List LLBC.Loan,
      ([∗list] ℓ_p ∈ ℓs, smOptPinTokByPhys S γt ℓ_p (r₁ ℓ_p)) ∗
      ([∗list] ℓ_p ∈ ℓs, smOptPinTokByPhys S γt ℓ_p (r₂ ℓ_p)) ⊢@{IProp GF}
        ([∗list] ℓ_p ∈ ℓs, smOptPinTokByPhys S γt ℓ_p (r₁ ℓ_p + r₂ ℓ_p))
  | [] => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | ℓ_p :: rest => by
    iintro ⟨H1, H2⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H1 with ⟨H1h, H1t⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H2 with ⟨H2h, H2t⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [H1h H2h]
    · iapply (sm_optPinTokByPhys_add S γt ℓ_p (hr1 ℓ_p) (hr2 ℓ_p)); iframe H1h H2h
    · iapply (sm_optPinToks_add_phys S γt r₁ r₂ hr1 hr2 rest); iframe H1t H2t

theorem sm_optPinToks_extract_single_phys (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (ℓ_t : LLBC.Loan) (pin : ShrLoanPinEntry T GF Eff pc) (q : Qp)
    (hpin : S.get? ℓ_t = some pin) :
    ∀ ℓs : List LLBC.Loan, ℓs.Nodup →
      pin.tokOf γt q ℓ_t ⊢@{IProp GF}
        ([∗list] ℓ_p ∈ ℓs, smOptPinTokByPhys S γt ℓ_p (if ℓ_t == ℓ_p then q.val else 0))
  | [], _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | ℓ_p :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    by_cases heq : ℓ_t = ℓ_p
    · subst heq; iintro Htok; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Htok]; · simp only [beq_self_eq_true, ↓reduceIte]; unfold smOptPinTokByPhys; simp [q.2, hpin]; iexact Htok
      · iapply (sm_optPinToks_empty_phys S γt _ rest fun x hx => by simp [beq_false_of_ne (fun h : ℓ_t = x => hnd.1 (h.symm ▸ hx))]); itrivial
    · iintro Htok; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl []; · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]; iapply (sm_optPinTokByPhys_zero S γt ℓ_p).2; itrivial
      · iapply (sm_optPinToks_extract_single_phys S γt ℓ_t pin q hpin rest hnd.2); iexact Htok

theorem sm_optPinToks_congr_fn_phys (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (ℓs : List LLBC.Loan) (f g : LLBC.Loan → Rat) (h : ∀ ℓ_p, f ℓ_p = g ℓ_p) :
    iprop([∗list] ℓ_p ∈ ℓs, smOptPinTokByPhys S γt ℓ_p (f ℓ_p)) =
      iprop([∗list] ℓ_p ∈ ℓs, smOptPinTokByPhys S γt ℓ_p (g ℓ_p)) :=
  congrArg (fun fn : LLBC.Loan → Rat => iprop([∗list] ℓ_p ∈ ℓs, smOptPinTokByPhys S γt ℓ_p (fn ℓ_p))) (funext h)

theorem sm_optPinToks_congr_fn_phys_mem (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (ℓs : List LLBC.Loan) (f g : LLBC.Loan → Rat)
    (h : ∀ ℓ_p ∈ ℓs, f ℓ_p = g ℓ_p) :
    ([∗list] ℓ_p ∈ ℓs, smOptPinTokByPhys S γt ℓ_p (f ℓ_p)) ⊢@{IProp GF}
      ([∗list] ℓ_p ∈ ℓs, smOptPinTokByPhys S γt ℓ_p (g ℓ_p)) :=
  BigSepL.bigSepL_mono fun {_} {ℓ_p} hm => by rw [h ℓ_p (List.mem_of_getElem? hm)]

theorem sm_optPinToks_empty (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (r : LLBC.Loan → Rat) :
    ∀ ℓs : List LLBC.Loan, (∀ ℓ_r ∈ ℓs, r ℓ_r = 0) →
      iprop(emp) ⊢@{IProp GF} ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (r ℓ_r))
  | [], _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | ℓ_r :: rest, hr => by
    iintro _; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl []; · unfold smOptPinTokByRoot; rw [hr ℓ_r (.head _)]; iapply (sm_optPinTokByPhys_zero S γt (L ℓ_r)).2; itrivial
    · iapply (sm_optPinToks_empty L S γt r rest fun x hx => hr x (.tail _ hx)); itrivial

theorem sm_optPinToks_add (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (r₁ r₂ : LLBC.Loan → Rat)
    (hr1 : ∀ ℓ_r, 0 ≤ r₁ ℓ_r) (hr2 : ∀ ℓ_r, 0 ≤ r₂ ℓ_r) :
    ∀ ℓs : List LLBC.Loan,
      ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (r₁ ℓ_r)) ∗
      ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (r₂ ℓ_r)) ⊢@{IProp GF}
        ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (r₁ ℓ_r + r₂ ℓ_r))
  | [] => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | ℓ_r :: rest => by
    iintro ⟨H1, H2⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H1 with ⟨H1h, H1t⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H2 with ⟨H2h, H2t⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [H1h H2h]
    · unfold smOptPinTokByRoot; iapply (sm_optPinTokByPhys_add S γt (L ℓ_r) (hr1 ℓ_r) (hr2 ℓ_r)); iframe H1h H2h
    · iapply (sm_optPinToks_add L S γt r₁ r₂ hr1 hr2 rest); iframe H1t H2t

theorem sm_optPinToks_extract_single (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (ℓ_t : LLBC.Loan) (pin : ShrLoanPinEntry T GF Eff pc) (q : Qp)
    (hpin : S.get? (L ℓ_t) = some pin) :
    ∀ ℓs : List LLBC.Loan, ℓs.Nodup →
      pin.tokOf γt q (L ℓ_t) ⊢@{IProp GF}
        ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (if ℓ_t == ℓ_r then q.val else 0))
  | [], _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | ℓ_r :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    by_cases heq : ℓ_t = ℓ_r
    · subst heq; iintro Htok; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Htok]; · simp only [beq_self_eq_true, ↓reduceIte]; unfold smOptPinTokByRoot smOptPinTokByPhys; simp [q.2, hpin]; iexact Htok
      · iapply (sm_optPinToks_empty L S γt _ rest fun x hx => by simp [beq_false_of_ne (fun h : ℓ_t = x => hnd.1 (h.symm ▸ hx))]); itrivial
    · iintro Htok; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl []; · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]; unfold smOptPinTokByRoot; iapply (sm_optPinTokByPhys_zero S γt (L ℓ_r)).2; itrivial
      · iapply (sm_optPinToks_extract_single L S γt ℓ_t pin q hpin rest hnd.2); iexact Htok

theorem sm_optPinToks_congr_fn (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (ℓs : List LLBC.Loan) (f g : LLBC.Loan → Rat) (h : ∀ ℓ_r, f ℓ_r = g ℓ_r) :
    iprop([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (f ℓ_r)) =
      iprop([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (g ℓ_r)) :=
  congrArg (fun fn : LLBC.Loan → Rat => iprop([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (fn ℓ_r))) (funext h)

theorem sm_optPinToks_split_append
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (f : LLBC.Loan → Rat) (xs ys : List LLBC.Loan) :
    ([∗list] ℓ_r ∈ xs ++ ys, smOptPinTokByRoot L S γt ℓ_r (f ℓ_r)) ⊢@{IProp GF}
      ([∗list] ℓ_r ∈ xs, smOptPinTokByRoot L S γt ℓ_r (f ℓ_r)) ∗
      ([∗list] ℓ_r ∈ ys, smOptPinTokByRoot L S γt ℓ_r (f ℓ_r)) :=
  (BigSepL.bigSepL_append (PROP := IProp GF)).1

private theorem sm_rat_sum_nonneg_loc {α : Type _} (xs : List α) (f : α → Rat)
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Rat.add_nonneg (hf x (.head _)) (ih fun y hy => hf y (.tail _ hy))

private theorem sm_typedValShrFracSumList_nonneg (krate : Crate) (R : List RegionVar) (ℓ_r : LLBC.Loan) :
    ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy) (F : BorShrFracMap),
      0 ≤ typedValShrFracSumList krate id R F ℓ_r k fs τs
  | _, [], [], _ | _, [], _ :: _, _ | _, _ :: _, [], _ => by rw [typedValShrFracSumList.eq_def]; exact Rat.le_refl
  | k, f :: fs, t :: ts, F => by
    rw [typedValShrFracSumList.eq_def]
    exact Rat.add_nonneg (typedValShrFracSum_nonneg krate id R ℓ_r f (F.atIdx k) t)
      (sm_typedValShrFracSumList_nonneg krate R ℓ_r (k + 1) fs ts F)

theorem sm_typedValShrTokBag_extract_by_root (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar)
    (ℓs : List LLBC.Loan) (hnd : ℓs.Nodup) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      typedValShrTokBag krate L S γt R F v τ ⊢@{IProp GF}
        ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (typedValShrFracSum krate id R F ℓ_r v τ)) := by
  have hlist :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy) (F : BorShrFracMap),
        (∀ f ∈ fs, ∀ F' τ', typedValShrTokBag krate L S γt R F' f τ' ⊢@{IProp GF}
          ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (typedValShrFracSum krate id R F' ℓ_r f τ'))) →
        typedValShrTokBagList krate L S γt R F k fs τs ⊢@{IProp GF}
          ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (typedValShrFracSumList krate id R F ℓ_r k fs τs)) := by
    intro k fs; induction fs generalizing k with
    | nil => intro τs F _; cases τs <;> (rw [typedValShrTokBagList.eq_def]; exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [typedValShrFracSumList.eq_def])
    | cons f fs ih =>
      intro τs F hrec; cases τs with
      | nil => rw [typedValShrTokBagList.eq_def]; exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [typedValShrFracSumList.eq_def]
      | cons t ts =>
        rw [typedValShrTokBagList.eq_def]; iintro ⟨Hh, Ht⟩
        ihave Hh' := hrec f (.head _) (F.atIdx k) t $$ Hh
        ihave Ht' := ih (k + 1) ts F (fun g hg => hrec g (.tail _ hg)) $$ Ht
        have heq_l := sm_optPinToks_congr_fn L S γt ℓs
          (fun ℓ_r => typedValShrFracSum krate id R (F.atIdx k) ℓ_r f t + typedValShrFracSumList krate id R F ℓ_r (k + 1) fs ts)
          (fun ℓ_r => typedValShrFracSumList krate id R F ℓ_r k (f :: fs) (t :: ts))
          (fun ℓ_r => by conv => rhs; rw [typedValShrFracSumList.eq_def])
        rw [← heq_l]
        iapply (sm_optPinToks_add L S γt _ _ (fun ℓ_r => typedValShrFracSum_nonneg krate id R ℓ_r f (F.atIdx k) t)
          (fun ℓ_r => sm_typedValShrFracSumList_nonneg krate R ℓ_r (k + 1) fs ts F) ℓs); iframe Hh' Ht'
  suffices hmain : ∀ (v : SymVal) (F : BorShrFracMap) (τ : SymTy),
      typedValShrTokBag krate L S γt R F v τ ⊢@{IProp GF}
        ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (typedValShrFracSum krate id R F ℓ_r v τ)) from
    fun F v τ => hmain v F τ
  intro v; induction v using SymVal.ind with
  | borrowShr ℓ ty_b =>
    intro F τ; rw [typedValShrTokBag.eq_def]; cases hst : ovsStripPatterns τ with
    | ref ρ _ rk =>
      cases rk with
      | Mut => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [typedValShrFracSum.eq_def, hst]
      | Shared =>
        dsimp only; by_cases hc : R.contains ρ = true
        · simp only [hc, ↓reduceIte]
          cases hp : S.get? (L ℓ) with
          | none => iintro %hf; cases hf
          | some pin =>
            cases hq : F.get? [] ℓ with
            | none => iintro %hf; cases hf
            | some q =>
              have heq_l := sm_optPinToks_congr_fn L S γt ℓs (fun ℓ_r => if ℓ == ℓ_r then q.val else 0)
                (fun ℓ_r => typedValShrFracSum krate id R F ℓ_r (.borrowShr ℓ ty_b) τ)
                (fun ℓ_r => by
                  conv => rhs; rw [typedValShrFracSum.eq_def, hst]
                  by_cases hℓ : ℓ = ℓ_r
                  · subst hℓ; simp [List.contains_iff_mem.mp hc, hq, optQpVal]
                  · simp [hℓ])
              rw [← heq_l]; exact sm_optPinToks_extract_single L S γt ℓ pin q hp ℓs hnd
        · have hnin : ρ ∉ R := fun hm => hc (List.contains_iff_mem.mpr hm)
          simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
          exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [typedValShrFracSum.eq_def, hst]; simp [hnin]
    | _ => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [typedValShrFracSum.eq_def, hst]
  | box inner ih =>
    intro F τ; rw [typedValShrTokBag.eq_def]; cases hst : ovsStripPatterns τ with
    | box innerTy =>
      have heq_l := sm_optPinToks_congr_fn L S γt ℓs
        (fun ℓ_r => typedValShrFracSum krate id R F.atInner ℓ_r inner innerTy)
        (fun ℓ_r => typedValShrFracSum krate id R F ℓ_r (.box inner) τ)
        (fun ℓ_r => by conv => rhs; rw [typedValShrFracSum.eq_def, hst])
      rw [← heq_l]; exact ih F.atInner innerTy
    | _ => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [typedValShrFracSum.eq_def, hst]
  | tuple fs ih =>
    intro F τ; rw [typedValShrTokBag.eq_def]; cases hst : ovsStripPatterns τ with
    | tuple τs =>
      have heq_l := sm_optPinToks_congr_fn L S γt ℓs
        (fun ℓ_r => typedValShrFracSumList krate id R F ℓ_r 0 fs τs)
        (fun ℓ_r => typedValShrFracSum krate id R F ℓ_r (.tuple fs) τ)
        (fun ℓ_r => by conv => rhs; rw [typedValShrFracSum.eq_def, hst])
      rw [← heq_l]; exact hlist 0 fs τs F (fun f hf F' t => ih f hf F' t)
    | adt adtId rs ts cs trs =>
      dsimp only; cases hs : structFieldSymTys? krate adtId rs ts cs trs with
      | none => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [typedValShrFracSum.eq_def, hst]; dsimp only; rw [hs]
      | some fTys =>
        have heq_l := sm_optPinToks_congr_fn L S γt ℓs
          (fun ℓ_r => typedValShrFracSumList krate id R F ℓ_r 0 fs fTys)
          (fun ℓ_r => typedValShrFracSum krate id R F ℓ_r (.tuple fs) τ)
          (fun ℓ_r => by conv => rhs; rw [typedValShrFracSum.eq_def, hst]; dsimp only; rw [hs])
        rw [← heq_l]; exact hlist 0 fs fTys F (fun f hf F' t => ih f hf F' t)
    | _ => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [typedValShrFracSum.eq_def, hst]
  | variant tyId vid disc fs ih =>
    intro F τ; rw [typedValShrTokBag.eq_def]; cases hst : ovsStripPatterns τ with
    | adt tyId' rs ts cs trs =>
      dsimp only; by_cases h1 : tyId = tyId'
      · subst h1; simp only [beq_self_eq_true, ↓reduceIte]
        cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [typedValShrFracSum.eq_def, hst]; simp [hen]
        | some vTys =>
          have heq_l := sm_optPinToks_congr_fn L S γt ℓs
            (fun ℓ_r => typedValShrFracSumList krate id R F ℓ_r 0 fs vTys)
            (fun ℓ_r => typedValShrFracSum krate id R F ℓ_r (.variant tyId vid disc fs) τ)
            (fun ℓ_r => by conv => rhs; rw [typedValShrFracSum.eq_def, hst]; simp [hen])
          rw [← heq_l]; exact hlist 0 fs vTys F (fun f hf F' t => ih f hf F' t)
      · have h1f : (tyId == tyId') = false := beq_false_of_ne h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [typedValShrFracSum.eq_def, hst]; simp [h1f]
    | _ => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [typedValShrFracSum.eq_def, hst]
  | array elemTy es ih =>
    intro F τ; rw [typedValShrTokBag.eq_def]; cases hst : ovsStripPatterns τ with
    | array elemTy' _ =>
      have heq_l := sm_optPinToks_congr_fn L S γt ℓs
        (fun ℓ_r => typedValShrFracSumList krate id R F ℓ_r 0 es (List.replicate es.length elemTy'))
        (fun ℓ_r => typedValShrFracSum krate id R F ℓ_r (.array elemTy es) τ)
        (fun ℓ_r => by conv => rhs; rw [typedValShrFracSum.eq_def, hst])
      rw [← heq_l]; exact hlist 0 es (List.replicate es.length elemTy') F (fun f hf F' t => ih f hf F' t)
    | _ => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [typedValShrFracSum.eq_def, hst]
  | slice elemTy es ih =>
    intro F τ; rw [typedValShrTokBag.eq_def]; cases hst : ovsStripPatterns τ with
    | slice elemTy' =>
      have heq_l := sm_optPinToks_congr_fn L S γt ℓs
        (fun ℓ_r => typedValShrFracSumList krate id R F ℓ_r 0 es (List.replicate es.length elemTy'))
        (fun ℓ_r => typedValShrFracSum krate id R F ℓ_r (.slice elemTy es) τ)
        (fun ℓ_r => by conv => rhs; rw [typedValShrFracSum.eq_def, hst])
      rw [← heq_l]; exact hlist 0 es (List.replicate es.length elemTy') F (fun f hf F' t => ih f hf F' t)
    | array elemTy' _ =>
      have heq_l := sm_optPinToks_congr_fn L S γt ℓs
        (fun ℓ_r => typedValShrFracSumList krate id R F ℓ_r 0 es (List.replicate es.length elemTy'))
        (fun ℓ_r => typedValShrFracSum krate id R F ℓ_r (.slice elemTy es) τ)
        (fun ℓ_r => by conv => rhs; rw [typedValShrFracSum.eq_def, hst])
      rw [← heq_l]; exact hlist 0 es (List.replicate es.length elemTy') F (fun f hf F' t => ih f hf F' t)
    | _ => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [typedValShrFracSum.eq_def, hst]
  | _ => intro F τ; rw [typedValShrTokBag.eq_def]; exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [typedValShrFracSum.eq_def]

mutual
  theorem sm_symBInnerTokBagCore_extract_by_root (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar)
      (ℓs : List LLBC.Loan) (hnd : ℓs.Nodup) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        symBInnerTokBagCore krate L S γt R snap v_sym τ ⊢@{IProp GF}
          ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (symBInnerFracSumCore krate id R ℓ_r snap v_sym τ))
    | .none, _, _ => by
      rw [symBInnerTokBagCore.eq_def]
      exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def]
    | .shr v_in F_in sub o_s p_s l_s, v_sym, τ => by
      rw [symBInnerTokBagCore.eq_def]
      cases hst : ovsStripPatterns τ with
      | ref _ innerTy rk =>
        cases rk with
        | Mut =>
          exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]
        | Shared =>
          iintro ⟨H1, H2⟩
          ihave H1' := sm_typedValShrTokBag_extract_by_root krate L S γt R ℓs hnd F_in v_in innerTy $$ H1
          ihave H2' := sm_symBInnerTokBagCore_extract_by_root krate L S γt R ℓs hnd sub v_in innerTy $$ H2
          have heq_l := sm_optPinToks_congr_fn L S γt ℓs
            (fun ℓ_r => typedValShrFracSum krate id R F_in ℓ_r v_in innerTy + symBInnerFracSumCore krate id R ℓ_r sub v_in innerTy)
            (fun ℓ_r => symBInnerFracSumCore krate id R ℓ_r (.shr v_in F_in sub o_s p_s l_s) v_sym τ)
            (fun ℓ_r => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst])
          rw [← heq_l]
          iapply (sm_optPinToks_add L S γt _ _
            (fun ℓ_r => typedValShrFracSum_nonneg krate id R ℓ_r v_in F_in innerTy)
            (fun ℓ_r => symBInnerFracSumCore_nonneg krate id R ℓ_r sub v_in innerTy) ℓs)
          iframe H1' H2'
      | _ => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]
    | .fields ss, v_sym, τ => by
      rw [symBInnerTokBagCore.eq_def]
      cases v_sym with
      | box inner =>
        cases hst : ovsStripPatterns τ with
        | box innerTy =>
          cases ss with
          | nil => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]
          | cons s ss' =>
            cases ss' with
            | nil =>
              have heq_l := sm_optPinToks_congr_fn L S γt ℓs
                (fun ℓ_r => symBInnerFracSumCore krate id R ℓ_r s inner innerTy)
                (fun ℓ_r => symBInnerFracSumCore krate id R ℓ_r (.fields [s]) (.box inner) τ)
                (fun ℓ_r => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst])
              rw [← heq_l]; exact sm_symBInnerTokBagCore_extract_by_root krate L S γt R ℓs hnd s inner innerTy
            | cons _ _ => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]
        | _ => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]
      | borrowMut ℓ_m inner =>
        cases hst : ovsStripPatterns τ with
        | ref _ innerTy k =>
          cases k with
          | Shared => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]
          | Mut =>
            cases ss with
            | nil => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]
            | cons s ss' =>
              cases ss' with
              | nil =>
                have heq_l := sm_optPinToks_congr_fn L S γt ℓs
                  (fun ℓ_r => symBInnerFracSumCore krate id R ℓ_r s inner innerTy)
                  (fun ℓ_r => symBInnerFracSumCore krate id R ℓ_r (.fields [s]) (.borrowMut ℓ_m inner) τ)
                  (fun ℓ_r => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst])
                rw [← heq_l]; exact sm_symBInnerTokBagCore_extract_by_root krate L S γt R ℓs hnd s inner innerTy
              | cons _ _ => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]
        | _ => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]
      | tuple fs =>
        cases hst : ovsStripPatterns τ with
        | tuple τs =>
          dsimp only; split
          · rename_i hlen
            have heq_l := sm_optPinToks_congr_fn L S γt ℓs
              (fun ℓ_r => symBInnerFracSumListCore krate id R ℓ_r ss fs τs)
              (fun ℓ_r => symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.tuple fs) τ)
              (fun ℓ_r => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen])
            rw [← heq_l]; exact sm_symBInnerTokBagListCore_extract_by_root krate L S γt R ℓs hnd ss fs τs
          · rename_i hlen
            exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen]
        | adt adtId rs ts cs trs =>
          dsimp only; cases hs : structFieldSymTys? krate adtId rs ts cs trs with
          | none =>
            exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [hs]
          | some fTys =>
            dsimp only; split
            · rename_i hlen
              have heq_l := sm_optPinToks_congr_fn L S γt ℓs
                (fun ℓ_r => symBInnerFracSumListCore krate id R ℓ_r ss fs fTys)
                (fun ℓ_r => symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.tuple fs) τ)
                (fun ℓ_r => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [hs]; simp [hlen])
              rw [← heq_l]; exact sm_symBInnerTokBagListCore_extract_by_root krate L S γt R ℓs hnd ss fs fTys
            · rename_i hlen
              exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [hs]; simp [hlen]
        | _ => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]
      | variant tyId vid disc fs =>
        cases hst : ovsStripPatterns τ with
        | adt tyId' rs ts cs trs =>
          dsimp only; split
          · rename_i htid
            cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
            | none =>
              exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by
                rw [symBInnerFracSumCore.eq_def, hst]; simp [htid, hen]
            | some vTys =>
              dsimp only; split
              · rename_i hlen
                have heq_l := sm_optPinToks_congr_fn L S γt ℓs
                  (fun ℓ_r => symBInnerFracSumListCore krate id R ℓ_r ss fs vTys)
                  (fun ℓ_r => symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.variant tyId vid disc fs) τ)
                  (fun ℓ_r => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; simp [htid, hen, hlen])
                rw [← heq_l]; exact sm_symBInnerTokBagListCore_extract_by_root krate L S γt R ℓs hnd ss fs vTys
              · rename_i hlen
                exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by
                  rw [symBInnerFracSumCore.eq_def, hst]; simp [htid, hen, hlen]
          · rename_i htid
            exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [htid]
        | _ => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]
      | array elemTy es =>
        cases hst : ovsStripPatterns τ with
        | array elemTy' _ =>
          dsimp only; split
          · rename_i hlen
            have heq_l := sm_optPinToks_congr_fn L S γt ℓs
              (fun ℓ_r => symBInnerFracSumListCore krate id R ℓ_r ss es (List.replicate es.length elemTy'))
              (fun ℓ_r => symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.array elemTy es) τ)
              (fun ℓ_r => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen])
            rw [← heq_l]; exact sm_symBInnerTokBagListCore_extract_by_root krate L S γt R ℓs hnd ss es (List.replicate es.length elemTy')
          · rename_i hlen
            exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen]
        | _ => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]
      | slice elemTy es =>
        cases hst : ovsStripPatterns τ with
        | slice elemTy' =>
          dsimp only; split
          · rename_i hlen
            have heq_l := sm_optPinToks_congr_fn L S γt ℓs
              (fun ℓ_r => symBInnerFracSumListCore krate id R ℓ_r ss es (List.replicate es.length elemTy'))
              (fun ℓ_r => symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.slice elemTy es) τ)
              (fun ℓ_r => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen])
            rw [← heq_l]; exact sm_symBInnerTokBagListCore_extract_by_root krate L S γt R ℓs hnd ss es (List.replicate es.length elemTy')
          · rename_i hlen
            exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen]
        | array elemTy' _ =>
          dsimp only; split
          · rename_i hlen
            have heq_l := sm_optPinToks_congr_fn L S γt ℓs
              (fun ℓ_r => symBInnerFracSumListCore krate id R ℓ_r ss es (List.replicate es.length elemTy'))
              (fun ℓ_r => symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.slice elemTy es) τ)
              (fun ℓ_r => by conv => rhs; rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen])
            rw [← heq_l]; exact sm_symBInnerTokBagListCore_extract_by_root krate L S γt R ℓs hnd ss es (List.replicate es.length elemTy')
          · rename_i hlen
            exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen]
        | _ => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def, hst]
      | _ => exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def]
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem sm_symBInnerTokBagListCore_extract_by_root (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar)
      (ℓs : List LLBC.Loan) (hnd : ℓs.Nodup) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        symBInnerTokBagListCore krate L S γt R ss fs τs ⊢@{IProp GF}
          ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (symBInnerFracSumListCore krate id R ℓ_r ss fs τs))
    | [], [], [] => by
      rw [symBInnerTokBagListCore.eq_def]
      exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumListCore.eq_def]
    | s :: ss, f :: fs, t :: ts => by
      rw [symBInnerTokBagListCore.eq_def]; iintro ⟨Hh, Ht⟩
      ihave Hh' := sm_symBInnerTokBagCore_extract_by_root krate L S γt R ℓs hnd s f t $$ Hh
      ihave Ht' := sm_symBInnerTokBagListCore_extract_by_root krate L S γt R ℓs hnd ss fs ts $$ Ht
      have heq_l := sm_optPinToks_congr_fn L S γt ℓs
        (fun ℓ_r => symBInnerFracSumCore krate id R ℓ_r s f t + symBInnerFracSumListCore krate id R ℓ_r ss fs ts)
        (fun ℓ_r => symBInnerFracSumListCore krate id R ℓ_r (s :: ss) (f :: fs) (t :: ts))
        (fun ℓ_r => by conv => rhs; rw [symBInnerFracSumListCore.eq_def])
      rw [← heq_l]
      iapply (sm_optPinToks_add L S γt _ _
        (fun ℓ_r => symBInnerFracSumCore_nonneg krate id R ℓ_r s f t)
        (fun ℓ_r => symBInnerFracSumListCore_nonneg krate id R ℓ_r ss fs ts) ℓs)
      iframe Hh' Ht'
    | [], _ :: _, _ => by
      rw [symBInnerTokBagListCore.eq_def]
      exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumListCore.eq_def]
    | _ :: _, [], _ => by
      rw [symBInnerTokBagListCore.eq_def]
      exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumListCore.eq_def]
    | _ :: _, _ :: _, [] => by
      rw [symBInnerTokBagListCore.eq_def]
      exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumListCore.eq_def]
    | [], [], _ :: _ => by
      rw [symBInnerTokBagListCore.eq_def]
      exact sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [symBInnerFracSumListCore.eq_def]
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem sm_symBInnerTokBag_extract_by_root (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar)
    (ℓs : List LLBC.Loan) (hnd : ℓs.Nodup) (e : SymBValEntry) :
    symBInnerTokBag krate L S γt R e ⊢@{IProp GF}
      ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (symBInnerFracSum krate id R ℓ_r e)) :=
  sm_symBInnerTokBagCore_extract_by_root krate L S γt R ℓs hnd e.inner e.valSym e.origTy

theorem sm_absEntries_cancelled_extract_optPinToks_by_root
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓs : List LLBC.Loan) (hnd : ℓs.Nodup) (owns₀ : LLBC.Loan → Bool) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, (∃ ℓ ty, e = .borrowShr ℓ ty) ∨ (∃ σ τ R, e = .projBorrows σ τ R) ∨
        (∃ ℓ v, e = .borrowMut ℓ v ∧ v.hasNoLoansOrBorrows = true)) →
      InterpAbsEntriesF env L Γ Γ_symB S γt es fs ⊢@{IProp GF}
        ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r
          (absEntriesShrFracSum owns₀ id es fs ℓ_r + absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_r es))
  | [], fs, _ => by
    iintro H; icases InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt [] fs $$ H with %hl
    cases fs with | cons _ _ => simp at hl | nil =>
      iapply (sm_optPinToks_empty L S γt _ ℓs fun _ _ => by simp [absEntriesShrFracSum, absProjBorrowsShrFracSum]); itrivial
  | e :: es, [], _ => by
    iintro H; icases InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt (e :: es) [] $$ H with %hl; simp at hl
  | e :: es, f :: fs, hall => by
    iintro H; icases (InterpAbsEntriesF_cons env L Γ Γ_symB S γt e es f fs).1 $$ H with ⟨Hhd, Htl⟩
    ihave Htl' := sm_absEntries_cancelled_extract_optPinToks_by_root env L Γ Γ_symB S γt ℓs hnd owns₀ es fs
      (fun g hg => hall g (.tail _ hg)) $$ Htl
    have he_nn : ∀ ℓ_r, 0 ≤ absEntryFracVal owns₀ id ℓ_r e f + absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_r [e] :=
      fun ℓ_r => Rat.add_nonneg (absEntryFracVal_nonneg owns₀ id ℓ_r e f) (by
        unfold absProjBorrowsShrFracSum; cases e with
        | projBorrows σ _ R =>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
          cases Γ_symB.get? σ with
          | none => exact (Rat.le_refl : (0 : Rat) ≤ 0)
          | some entry =>
            exact Rat.add_nonneg (typedValShrFracSum_nonneg env.krate id R ℓ_r entry.valSym entry.fracMap entry.origTy)
              (symBInnerFracSum_nonneg env.krate id R ℓ_r entry)
        | _ => simp)
    have htl_nn : ∀ ℓ_r, 0 ≤ absEntriesShrFracSum owns₀ id es fs ℓ_r + absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_r es :=
      fun ℓ_r => Rat.add_nonneg (absEntriesShrFracSum_nonneg owns₀ id ℓ_r es fs) (by
        unfold absProjBorrowsShrFracSum; refine sm_rat_sum_nonneg_loc _ _ fun x _ => ?_
        cases x with
        | projBorrows σ _ R =>
          dsimp only
          cases Γ_symB.get? σ with
          | none => exact (Rat.le_refl : (0 : Rat) ≤ 0)
          | some entry =>
            exact Rat.add_nonneg (typedValShrFracSum_nonneg env.krate id R ℓ_r entry.valSym entry.fracMap entry.origTy)
              (symBInnerFracSum_nonneg env.krate id R ℓ_r entry)
        | _ => exact (Rat.le_refl : (0 : Rat) ≤ 0))
    have hhd_tok : InterpAbsEntryF env L Γ Γ_symB S γt e f ⊢@{IProp GF}
        ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r
          (absEntryFracVal owns₀ id ℓ_r e f + absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_r [e])) := by
      rcases hall e (.head _) with ⟨ℓ, ty, rfl⟩ | ⟨σ, τ, R, rfl⟩ | ⟨ℓ, v, rfl, hplain⟩
      · unfold InterpAbsEntryF; dsimp only
        cases hp : S.get? (L ℓ) with
        | none => cases f <;> (iintro %hf; cases hf)
        | some pin =>
          cases f with
          | none | sub _ => iintro %hf; cases hf
          | parked =>
            iintro _; iapply (sm_optPinToks_empty L S γt _ ℓs fun _ _ => by simp [absEntryFracVal, absProjBorrowsShrFracSum]); itrivial
          | shr q =>
            have heq_l := sm_optPinToks_congr_fn L S γt ℓs (fun ℓ_r => if ℓ == ℓ_r then q.val else 0)
              (fun ℓ_r => absEntryFracVal owns₀ id ℓ_r (.borrowShr ℓ ty) (.shr q) + absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_r [.borrowShr ℓ ty])
              (fun ℓ_r => by simp [absEntryFracVal, absProjBorrowsShrFracSum])
            rw [← heq_l]; exact sm_optPinToks_extract_single L S γt ℓ pin q hp ℓs hnd
      · unfold InterpAbsEntryF InterpAbsEntry; dsimp only
        iintro ⟨%hf, Hpb⟩; subst hf
        cases hg : Γ_symB.get? σ with
        | none =>
          iapply (sm_optPinToks_empty L S γt _ ℓs fun ℓ_r _ => by simp [absEntryFracVal, absProjBorrowsShrFracSum, hg])
          itrivial
        | some entry =>
          icases Hpb with ⟨H1, H2⟩
          ihave H1' := sm_typedValShrTokBag_extract_by_root env.krate L S γt R ℓs hnd entry.fracMap entry.valSym entry.origTy $$ H1
          ihave H2' := sm_symBInnerTokBag_extract_by_root env.krate L S γt R ℓs hnd entry $$ H2
          have heq_l := sm_optPinToks_congr_fn L S γt ℓs
            (fun ℓ_r => typedValShrFracSum env.krate id R entry.fracMap ℓ_r entry.valSym entry.origTy + symBInnerFracSum env.krate id R ℓ_r entry)
            (fun ℓ_r => absEntryFracVal owns₀ id ℓ_r (.projBorrows σ τ R) .none + absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_r [.projBorrows σ τ R])
            (fun ℓ_r => by simp [absEntryFracVal, absProjBorrowsShrFracSum, hg])
          rw [← heq_l]
          iapply (sm_optPinToks_add L S γt _ _ (fun ℓ_r => typedValShrFracSum_nonneg env.krate id R ℓ_r _ _ _)
            (fun ℓ_r => symBInnerFracSum_nonneg env.krate id R ℓ_r entry) ℓs); iframe H1' H2'
      · have hz := sm_hasNoLB_borrowMut_zero_pure ℓ hplain f
        iintro _; iapply (sm_optPinToks_empty L S γt _ ℓs fun ℓ_r _ => by
          have hz' := hz Γ_symB owns₀ id ℓ_r; simp [hz'.1, absProjBorrowsShrFracSum]); itrivial
    ihave Hhd' := hhd_tok $$ Hhd
    have heq_sum := sm_optPinToks_congr_fn L S γt ℓs
      (fun ℓ_r => (absEntryFracVal owns₀ id ℓ_r e f + absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_r [e]) +
        (absEntriesShrFracSum owns₀ id es fs ℓ_r + absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_r es))
      (fun ℓ_r => absEntriesShrFracSum owns₀ id (e :: es) (f :: fs) ℓ_r + absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_r (e :: es))
      (fun ℓ_r => by
        rw [absEntriesShrFracSum_cons]; simp only [absProjBorrowsShrFracSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
        grind)
    rw [← heq_sum]; iapply (sm_optPinToks_add L S γt _ _ he_nn htl_nn ℓs); iframe Hhd' Htl'

theorem sm_collect_optPinToks_by_phys
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (f : LLBC.Loan → Rat) (hf_nn : ∀ ℓ_r, 0 ≤ f ℓ_r) (p_loc : List LLBC.Loan) (hnd : p_loc.Nodup) :
    ∀ xs : List LLBC.Loan, (∀ ℓ_v ∈ xs, L ℓ_v ∈ p_loc) →
      ([∗list] ℓ_v ∈ xs, smOptPinTokByRoot L S γt ℓ_v (f ℓ_v)) ⊢@{IProp GF}
        ([∗list] ℓ_p ∈ p_loc, smOptPinTokByPhys S γt ℓ_p
          ((xs.map fun ℓ_v => if L ℓ_v == ℓ_p then f ℓ_v else 0).sum))
  | [], _ => sm_optPinToks_empty_phys S γt _ p_loc fun _ _ => rfl
  | ℓ_v :: xs, hsub => by
    iintro H
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hhd, Htl⟩
    ihave Htl' := sm_collect_optPinToks_by_phys L S γt f hf_nn p_loc hnd xs (fun z hz => hsub z (.tail _ hz)) $$ Htl
    have Hhd' : smOptPinTokByRoot L S γt ℓ_v (f ℓ_v) ⊢@{IProp GF}
        ([∗list] ℓ_p ∈ p_loc, smOptPinTokByPhys S γt ℓ_p (if L ℓ_v == ℓ_p then f ℓ_v else 0)) := by
      unfold smOptPinTokByRoot
      by_cases hpos : 0 < f ℓ_v
      · unfold smOptPinTokByPhys; simp only [hpos, ↓reduceDIte]
        cases hS : S.get? (L ℓ_v) with
        | none => iintro %hf; cases hf
        | some pin => exact sm_optPinToks_extract_single_phys S γt (L ℓ_v) pin ⟨f ℓ_v, hpos⟩ hS p_loc hnd
      · have hz := sm_optPinTok_nonneg_of_not_pos (hf_nn ℓ_v) hpos
        iintro _; iapply (sm_optPinToks_empty_phys S γt _ p_loc fun _ _ => by simp [hz]); itrivial
    ihave Hhd'' := Hhd' $$ Hhd
    have heq_s := sm_optPinToks_congr_fn_phys S γt p_loc
      (fun ℓ_p => (if L ℓ_v == ℓ_p then f ℓ_v else 0) + (xs.map fun z => if L z == ℓ_p then f z else 0).sum)
      (fun ℓ_p => ((ℓ_v :: xs).map fun z => if L z == ℓ_p then f z else 0).sum)
      (fun _ => rfl)
    rw [← heq_s]
    iapply (sm_optPinToks_add_phys S γt _ _
      (fun ℓ_p => by split; exact hf_nn ℓ_v; exact Rat.le_refl)
      (fun ℓ_p => sm_rat_sum_nonneg_loc xs _ fun z _ => by split; exact hf_nn z; exact Rat.le_refl) p_loc)
    iframe Hhd'' Htl'

theorem sm_localLedger_deposit_list_by_phys
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω Ω' : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {complSyms complSyms' : List SymId}
    (fp : LLBC.Loan → Rat) (hfp_nn : ∀ ℓ_p, 0 ≤ fp ℓ_p)
    (hcons : ∀ e_ℓ_p,
      stateShrFracSumPhys S.ownsSnapFn env.krate Ω' Γ_symB L F_loc F_anon F_abs' e_ℓ_p complSyms' + fp e_ℓ_p =
      stateShrFracSumPhys S.ownsSnapFn env.krate Ω Γ_symB L F_loc F_anon F_abs e_ℓ_p complSyms)
    (hsh_pres : ∀ ℓ_r ℓ_p, SymHoleHostedLoanShr Ω ℓ_r →
      RootShrShadowed env.krate S.ownsSnapFn Ω Γ_symB L F_loc F_anon F_abs ℓ_r ℓ_p complSyms →
      RootShrShadowed env.krate S.ownsSnapFn Ω' Γ_symB L F_loc F_anon F_abs' ℓ_r ℓ_p complSyms')
    (hhost_pres : ∀ ℓ_r snap, (∃ h : SymHole, h.read? Ω = some (.loanShr ℓ_r snap)) →
      ∃ h : SymHole, h.read? Ω' = some (.loanShr ℓ_r snap)) :
    ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)),
      ([∗list] ℓ_p ∈ xs.map (·.ℓ_phys), smOptPinTokByPhys S γt ℓ_p (fp ℓ_p)) -∗
      ([∗list] e ∈ xs, e.retTok) -∗
      ∃ xs' : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω' F_loc F_anon F_abs' complSyms'),
        ⌜xs'.map (·.ℓ_root) = xs.map (·.ℓ_root) ∧ xs'.map (·.snap) = xs.map (·.snap) ∧
          (∀ e' ∈ xs', ∃ e ∈ xs, e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧
            e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧ e.pin = e'.pin ∧
            (∀ v, e.ownSnapRel v = e'.ownSnapRel v) ∧ (e.q_ret.isSome = true → e'.q_ret.isSome = true) ∧
            e.polyTy = e'.polyTy)⌝ ∗
        ([∗list] e' ∈ xs', e'.retTok)
  | [] => by
    iintro _ _; iexists []
    isplitr; · ipureintro; exact ⟨rfl, rfl, fun _ h => by cases h⟩
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | e :: xs => by
    iintro Htoks Hrets
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hrets with ⟨He, Htl⟩
    rw [List.map_cons]; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Htoks with ⟨Hpin_tok, Htoks_tl⟩
    icases sm_localLedger_deposit_list_by_phys fp hfp_nn hcons hsh_pres hhost_pres xs $$ Htoks_tl Htl with
      ⟨%xs', %⟨hmr, hms, hsub⟩, Hxs'⟩
    by_cases hpos : 0 < fp e.ℓ_phys
    · let q_add : Qp := ⟨fp e.ℓ_phys, hpos⟩
      have hpin_eq : smOptPinTokByPhys S γt e.ℓ_phys (fp e.ℓ_phys) = e.pin.tokOf γt q_add e.ℓ_phys := by
        unfold smOptPinTokByPhys; simp only [hpos, ↓reduceDIte, e.hS]; rfl
      let e' : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω' F_loc F_anon F_abs' complSyms' :=
        { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
          place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin
          q_ret := some (match e.q_ret with | some q => q + q_add | none => q_add)
          F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
          hosted := hhost_pres e.ℓ_root e.snap e.hosted, hL := e.hL, hS := e.hS
          hsum := by
            have hs := e.hsum; have hc := hcons e.ℓ_phys
            cases hqr : e.q_ret <;> simp [hqr, optQpVal, q_add] at hs ⊢ <;> grind
          hshadow := hsh_pres e.ℓ_root e.ℓ_phys e.hostedShr e.hshadow
          unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac }
      iexists (e' :: xs')
      isplitr
      · ipureintro; refine ⟨congrArg (e.ℓ_root :: ·) hmr, congrArg (e.snap :: ·) hms, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | htl
        · exact ⟨e, .head _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ => rfl), (fun _ => rfl), rfl⟩
        · obtain ⟨e₀, he₀, hm⟩ := hsub z htl; exact ⟨e₀, .tail _ he₀, hm⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr [Hxs']
      · irevert Hpin_tok He; unfold LocalShrLoanLedgerEntry.retTok; dsimp only [e']; rw [hpin_eq]; iintro Hpin_tok He
        cases hqr : e.q_ret with
        | none => iexact Hpin_tok
        | some q => dsimp only; iapply ((e.pin.instFractionalTokOf γt e.ℓ_phys).fractional q q_add).2; iframe He Hpin_tok
      · iexact Hxs'
    · have hf0 : fp e.ℓ_phys = 0 := sm_optPinTok_nonneg_of_not_pos (hfp_nn e.ℓ_phys) hpos
      let e' : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω' F_loc F_anon F_abs' complSyms' :=
        { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
          place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
          F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
          hosted := hhost_pres e.ℓ_root e.snap e.hosted, hL := e.hL, hS := e.hS
          hsum := by have hs := e.hsum; have hc := hcons e.ℓ_phys; rw [hf0, Rat.add_zero] at hc; rw [hc]; exact hs
          hshadow := hsh_pres e.ℓ_root e.ℓ_phys e.hostedShr e.hshadow
          unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac }
      iexists (e' :: xs')
      isplitr
      · ipureintro; refine ⟨congrArg (e.ℓ_root :: ·) hmr, congrArg (e.snap :: ·) hms, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | htl
        · exact ⟨e, .head _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ => rfl), id, rfl⟩
        · obtain ⟨e₀, he₀, hm⟩ := hsub z htl; exact ⟨e₀, .tail _ he₀, hm⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [He]; · irevert He; unfold LocalShrLoanLedgerEntry.retTok; dsimp only [e']; iintro He; iexact He
      · iexact Hxs'

theorem sm_absLedger_deposit_list_by_root
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω Ω' : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {shrReqs shrReqs' : AbsId → List (LLBC.Loan × Qp)} {complSyms complSyms' : List SymId}
    {cancelledSym cancelledSym' : LLBC.Loan → Rat}
    (aidMap : AbsId → AbsId)
    (f : LLBC.Loan → Rat) (hf_nn : ∀ ℓ_r, 0 ≤ f ℓ_r)
    (hcons : ∀ ℓ_r,
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω' Γ_symB F_loc F_anon F_abs' ℓ_r complSyms' +
        cancelledSym' ℓ_r + f ℓ_r =
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω Γ_symB F_loc F_anon F_abs ℓ_r complSyms +
        cancelledSym ℓ_r)
    (hhost : ∀ e_aid ℓ_r, (∃ A ∈ Ω.abs, A.id = e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ A.entries) →
      ∃ A' ∈ Ω'.abs, A'.id = aidMap e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ A'.entries)
    (hqt : ∀ e_aid ℓ_r q_tot,
      (∀ A ∈ Ω.abs, A.id = e_aid → A.canEnd = true → ∀ q, shrReqsLookup (shrReqs e_aid) ℓ_r = some q → q = q_tot) →
      ∀ A ∈ Ω'.abs, A.id = aidMap e_aid → A.canEnd = true → ∀ q, shrReqsLookup (shrReqs' (aidMap e_aid)) ℓ_r = some q → q = q_tot) :
    ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)),
      ([∗list] ℓ_r ∈ xs.map (·.ℓ_root), smOptPinTokByRoot L S γt ℓ_r (f ℓ_r)) -∗
      ([∗list] e ∈ xs, e.retTok) -∗
      ∃ xs' : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω' F_loc F_anon F_abs' shrReqs' complSyms' cancelledSym'),
        ⌜xs'.map (·.ℓ_root) = xs.map (·.ℓ_root) ∧
          (∀ e' ∈ xs', ∃ e ∈ xs, e'.aid = aidMap e.aid ∧ e'.ℓ_root = e.ℓ_root ∧
            e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin)⌝ ∗
        ([∗list] e' ∈ xs', e'.retTok)
  | [] => by
    iintro _ _; iexists []
    isplitr; · ipureintro; exact ⟨rfl, fun _ h => by cases h⟩
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | e :: xs => by
    iintro Htoks Hrets
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hrets with ⟨He, Htl⟩
    rw [List.map_cons]; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Htoks with ⟨Hpin_tok, Htoks_tl⟩
    icases sm_absLedger_deposit_list_by_root aidMap f hf_nn hcons hhost hqt xs $$ Htoks_tl Htl with
      ⟨%xs', %⟨hmr, hsub⟩, Hxs'⟩
    by_cases hpos : 0 < f e.ℓ_root
    · let q_add : Qp := ⟨f e.ℓ_root, hpos⟩
      have hpin_eq : smOptPinTokByRoot L S γt e.ℓ_root (f e.ℓ_root) = e.pin.tokOf γt q_add e.ℓ_phys := by
        unfold smOptPinTokByRoot smOptPinTokByPhys; simp only [hpos, ↓reduceDIte, e.hL, e.hS]; rfl
      let e' : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω' F_loc F_anon F_abs' shrReqs' complSyms' cancelledSym' :=
        { aid := aidMap e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
          q_ret := some (match e.q_ret with | some q => q + q_add | none => q_add), q_tot := e.q_tot
          hosted := hhost e.aid e.ℓ_root e.hosted, hL := e.hL, hS := e.hS
          hq_tot := hqt e.aid e.ℓ_root e.q_tot e.hq_tot
          hscaledQtot := e.hscaledQtot
          hsum := by
            have hs := e.hsum; have hc := hcons e.ℓ_root
            cases hqr : e.q_ret <;> simp [hqr, optQpVal, q_add] at hs ⊢ <;> grind }
      iexists (e' :: xs')
      isplitr
      · ipureintro; refine ⟨congrArg (e.ℓ_root :: ·) hmr, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | htl
        · exact ⟨e, .head _, rfl, rfl, rfl, rfl⟩
        · obtain ⟨e₀, he₀, hm⟩ := hsub z htl; exact ⟨e₀, .tail _ he₀, hm⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr [Hxs']
      · irevert Hpin_tok He; unfold AbsShrLoanLedgerEntry.retTok; dsimp only [e']; rw [hpin_eq]; iintro Hpin_tok He
        cases hqr : e.q_ret with
        | none => iexact Hpin_tok
        | some q => dsimp only; iapply ((e.pin.instFractionalTokOf γt e.ℓ_phys).fractional q q_add).2; iframe He Hpin_tok
      · iexact Hxs'
    · have hf0 : f e.ℓ_root = 0 := sm_optPinTok_nonneg_of_not_pos (hf_nn e.ℓ_root) hpos
      let e' : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω' F_loc F_anon F_abs' shrReqs' complSyms' cancelledSym' :=
        { aid := aidMap e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
          q_ret := e.q_ret, q_tot := e.q_tot
          hosted := hhost e.aid e.ℓ_root e.hosted, hL := e.hL, hS := e.hS
          hq_tot := hqt e.aid e.ℓ_root e.q_tot e.hq_tot
          hscaledQtot := e.hscaledQtot
          hsum := by have hs := e.hsum; have hc := hcons e.ℓ_root; grind }
      iexists (e' :: xs')
      isplitr
      · ipureintro; refine ⟨congrArg (e.ℓ_root :: ·) hmr, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | htl
        · exact ⟨e, .head _, rfl, rfl, rfl, rfl⟩
        · obtain ⟨e₀, he₀, hm⟩ := hsub z htl; exact ⟨e₀, .tail _ he₀, hm⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [He]; · irevert He; unfold AbsShrLoanLedgerEntry.retTok; dsimp only [e']; iintro He; iexact He
      · iexact Hxs'

theorem sm_extRetired_append_by_root
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (f : LLBC.Loan → Rat) :
    ∀ (roots : List LLBC.Loan)
      (ret0 : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)),
      ([∗list] ℓ_r ∈ roots, smOptPinTokByRoot L S γt ℓ_r (f ℓ_r)) -∗
      ([∗list] r ∈ ret0, r.2.2.2.tokOf γt r.2.2.1 r.2.1) -∗
      ∃ ret' : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc),
        ([∗list] r ∈ ret', r.2.2.2.tokOf γt r.2.2.1 r.2.1)
  | [], ret0 => by iintro _ Hret; iexists ret0; iexact Hret
  | ℓ_r :: rest, ret0 => by
    iintro Htoks Hret
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)
      (Φ := fun _ ℓ_r => smOptPinTokByRoot L S γt ℓ_r (f ℓ_r))).1 $$ Htoks with ⟨Hh, Ht⟩
    by_cases hpos : 0 < f ℓ_r
    · irevert Hh
      rw [show smOptPinTokByRoot L S γt ℓ_r (f ℓ_r) =
          (match S.get? (L ℓ_r) with | some pin => pin.tokOf γt ⟨f ℓ_r, hpos⟩ (L ℓ_r) | none => iprop(False)) by
        unfold smOptPinTokByRoot smOptPinTokByPhys; simp [hpos]]
      cases hS : S.get? (L ℓ_r) with
      | none => iintro %hf; cases hf
      | some pin =>
        iintro Hh
        icases sm_extRetired_append_by_root L S γt f rest ((ℓ_r, L ℓ_r, ⟨f ℓ_r, hpos⟩, pin) :: ret0) $$ Ht
          [Hh Hret] with ⟨%ret', Hret'⟩
        · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)
            (Φ := fun _ (r : LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc) =>
              r.2.2.2.tokOf γt r.2.2.1 r.2.1)).mpr; iframe Hh Hret
        · iexists ret'; iexact Hret'
    · iapply (sm_extRetired_append_by_root L S γt f rest ret0) $$ Ht Hret

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sm_perm_idx_bij :
    ∀ {xs ys : List AbsProjEntry}, xs.Perm ys →
      ∀ (fs gs : List AbsEntryFrac), xs.length = fs.length → xs.length = gs.length →
        ∃ (fs' gs' : List AbsEntryFrac) (fwd bwd : Nat → Nat),
          ys.length = fs'.length ∧ ys.length = gs'.length ∧
          (xs.zip fs).Perm (ys.zip fs') ∧ (xs.zip gs).Perm (ys.zip gs') ∧
          (∀ i < xs.length, fwd i < ys.length ∧ bwd (fwd i) = i ∧
            ys[fwd i]? = xs[i]? ∧ fs'[fwd i]? = fs[i]? ∧ gs'[fwd i]? = gs[i]?) ∧
          (∀ j < ys.length, bwd j < xs.length ∧ fwd (bwd j) = j ∧
            xs[bwd j]? = ys[j]? ∧ fs'[j]? = fs[bwd j]? ∧ gs'[j]? = gs[bwd j]?)
  | [], _, .nil, fs, gs, h1, h2 => by
    cases fs <;> cases gs <;> simp at h1 h2
    exact ⟨[], [], id, id, rfl, rfl, .nil, .nil, fun i hi => by simp at hi, fun j hj => by simp at hj⟩
  | x :: xs, _ :: ys, .cons _ hp, fs, gs, h1, h2 => by
    cases fs with | nil => simp at h1 | cons f fs =>
    cases gs with | nil => simp at h2 | cons g gs =>
    obtain ⟨fs', gs', fwd, bwd, hl1, hl2, hp1, hp2, hf, hb⟩ :=
      sm_perm_idx_bij hp fs gs (Nat.succ.inj h1) (Nat.succ.inj h2)
    let fwd' := fun i => match i with | 0 => 0 | i + 1 => fwd i + 1
    let bwd' := fun j => match j with | 0 => 0 | j + 1 => bwd j + 1
    refine ⟨f :: fs', g :: gs', fwd', bwd', by simp [hl1], by simp [hl2],
      .cons (x, f) hp1, .cons (x, g) hp2, fun i hi => ?_, fun j hj => ?_⟩
    · cases i with
      | zero => simp [fwd', bwd']
      | succ i =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
        obtain ⟨hlt, heq, hxs, hfs, hgs⟩ := hf i hi
        exact ⟨Nat.succ_lt_succ hlt, congrArg Nat.succ heq, by simpa [fwd'] using hxs,
          by simpa [fwd'] using hfs, by simpa [fwd'] using hgs⟩
    · cases j with
      | zero => simp [fwd', bwd']
      | succ j =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
        obtain ⟨hlt, heq, hxs, hfs, hgs⟩ := hb j hj
        exact ⟨Nat.succ_lt_succ hlt, congrArg Nat.succ heq, by simpa [bwd'] using hxs,
          by simpa [bwd'] using hfs, by simpa [bwd'] using hgs⟩
  | y :: x :: l, _, .swap _ _ _, fs, gs, h1, h2 => by
    cases fs with | nil => simp at h1 | cons f₁ fs => cases fs with | nil => simp at h1 | cons f₂ fs =>
    cases gs with | nil => simp at h2 | cons g₁ gs => cases gs with | nil => simp at h2 | cons g₂ gs =>
    let swapIdx := fun i => match i with | 0 => 1 | 1 => 0 | k => k
    refine ⟨f₂ :: f₁ :: fs, g₂ :: g₁ :: gs, swapIdx, swapIdx,
      by simp at h1 ⊢; exact h1, by simp at h2 ⊢; exact h2,
      .swap (x, f₂) (y, f₁) _, .swap (x, g₂) (y, g₁) _, ?_, ?_⟩
    · intro i hi; cases i with | zero => simp [swapIdx] | succ i => cases i with
      | zero => simp [swapIdx]
      | succ k =>
        dsimp only [swapIdx, List.getElem?_cons_succ]
        exact ⟨by simp at hi ⊢; omega, rfl, rfl, rfl, rfl⟩
    · intro j hj; cases j with | zero => simp [swapIdx] | succ j => cases j with
      | zero => simp [swapIdx]
      | succ k =>
        dsimp only [swapIdx, List.getElem?_cons_succ]
        exact ⟨by simp at hj ⊢; omega, rfl, rfl, rfl, rfl⟩
  | xs, zs, .trans h₁₂ h₂₃, fs, gs, h1, h2 => by
    obtain ⟨fs₂, gs₂, f₁, b₁, hl12, hl22, hp1a, hp1b, hf₁, hb₁⟩ := sm_perm_idx_bij h₁₂ fs gs h1 h2
    obtain ⟨fs₃, gs₃, f₂, b₂, hl13, hl23, hp2a, hp2b, hf₂, hb₂⟩ := sm_perm_idx_bij h₂₃ fs₂ gs₂ hl12 hl22
    refine ⟨fs₃, gs₃, fun i => f₂ (f₁ i), fun j => b₁ (b₂ j), hl13, hl23, hp1a.trans hp2a, hp1b.trans hp2b,
      fun i hi => ?_, fun j hj => ?_⟩
    · obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := hf₁ i hi
      obtain ⟨h2a, h2b, h2c, h2d, h2e⟩ := hf₂ (f₁ i) h1a
      exact ⟨h2a, by dsimp only; rw [h2b, h1b], h2c.trans h1c, h2d.trans h1d, h2e.trans h1e⟩
    · obtain ⟨h2a, h2b, h2c, h2d, h2e⟩ := hb₂ j hj
      obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := hb₁ (b₂ j) h2a
      exact ⟨h1a, by dsimp only; rw [h1b, h2b], h1c.trans h2c, h2d.trans h1d, h2e.trans h1e⟩

theorem sm_callShrBag_absPerm
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt)
    {Ω : SymState} {A : RegionAbs} {es' : List AbsProjEntry}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.AllUniqueAbs)
    (hperm : A.entries.Perm es')
    {F_abs F_abs_free : AbsId → List AbsEntryFrac}
    (hret : ∀ w ∈ bag.wands, ∀ p ∈ w.retCollected, (S.get? (L p.1)).isSome = true)
    (hpark : ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, (S.get? (L p.ℓ_in)).isSome = true)
    (hf : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag) :
    ∃ (fs' gs' : List AbsEntryFrac) (bag' : CallShrWandsBag T GF Eff pc S L γt),
      let Ω' := Ω.updateAbsEntries A.id es'
      let F_abs' := fun id => if id == A.id then fs' else F_abs id
      let F_abs_free' := fun id => if id == A.id then gs' else F_abs_free id
      (A.entries.zip (F_abs A.id)).Perm (es'.zip fs') ∧
      (A.entries.zip (F_abs_free A.id)).Perm (es'.zip gs') ∧
      es'.length = fs'.length ∧ es'.length = gs'.length ∧
      (bag'.inv ⊣⊢@{IProp GF} bag.inv) ∧
      (∀ ℓ_r, bag'.cancelledFracSym ℓ_r = bag.cancelledFracSym ℓ_r) ∧
      (∀ w' ∈ bag'.wands, ∀ p ∈ w'.retCollected, (S.get? (L p.1)).isSome = true) ∧
      (∀ w' ∈ bag'.wands, ∀ p ∈ w'.parkedIn, (S.get? (L p.ℓ_in)).isSome = true) ∧
      bag'.subpins = bag.subpins ∧
      bag'.addrPins = bag.addrPins ∧
      bag'.relays = bag.relays ∧
      CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' bag' := by
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hfl := (hf.2.2.1 A hA_mem).2.1
  have hgl := (hf.2.2.1 A hA_mem).2.2.1
  obtain ⟨fs', gs', fwd, bwd, hl1, hl2, hp1, hp2, hfwd, hbwd⟩ :=
    sm_perm_idx_bij hperm (F_abs A.id) (F_abs_free A.id) hfl.symm hgl.symm
  let trP : CallParkedBorrow → CallParkedBorrow := fun p =>
    if !p.isCancelled && (p.aid == A.id) then { p with idx := fwd p.idx } else p
  let trW : CallShrRegionWand T GF Eff pc S L γt → CallShrRegionWand T GF Eff pc S L γt := fun w =>
    { w with
      parkedIn := w.parkedIn.map trP
      hinTokens := by
        have hmap : (w.parkedIn.map trP).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
          rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def, trP]; split <;> rfl
        rw [hmap]; exact w.hinTokens }
  let bag' : CallShrWandsBag T GF Eff pc S L γt :=
    { bag with wands := bag.wands.map trW }
  let A' : RegionAbs := { A with entries := es' }
  let Ω' := Ω.updateAbsEntries A.id es'
  let F_abs' := fun id => if id == A.id then fs' else F_abs id
  let F_abs_free' := fun id => if id == A.id then gs' else F_abs_free id
  have hupd_eq : Ω.updateAbsEntries A.id es' = Ω.updateAbs A.id (fun _ => A') :=
    sm_updateAbsEntries_eq_updateAbs es' huniq hA
  have hsub_abs : ∀ B ∈ Ω'.abs, B ∈ Ω.abs ∨ (B = A' ∧ A ∈ Ω.abs) := fun B hB => by
    dsimp only [Ω'] at hB; rw [hupd_eq] at hB; simp only [SymState.updateAbs, List.mem_map] at hB
    rcases hB with ⟨C, hC, rfl⟩; by_cases hid : C.id = A.id
    · exact Or.inr ⟨by simp [hid], hA_mem⟩
    · exact Or.inl (by simpa [beq_false_of_ne hid] using hC)
  have hloans_iff : ∀ ℓ_r, Ω'.containsLoan ℓ_r ↔ Ω.containsLoan ℓ_r := fun ℓ_r => by
    have hmem_iff : ∀ e, e ∈ A'.entries ↔ e ∈ A.entries := fun _ => hperm.symm.mem_iff
    constructor
    · rintro (h | h | h | ⟨B, hB, hb⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact Or.inr (Or.inr (Or.inr ⟨B, hB0, hb⟩))
        obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hb
        exact Or.inr (Or.inr (Or.inr ⟨A, hA0, List.any_eq_true.mpr ⟨e, (hmem_iff e).mp he, hce⟩⟩))
    · rintro (h | h | h | ⟨B, hB, hb⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · dsimp only [Ω']; rw [hupd_eq]; by_cases hid : B.id = A.id
        · have hBA := huniq.eq_of_findAbs? hA hB hid; subst B
          obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hb
          exact Or.inr (Or.inr (Or.inr ⟨A', List.mem_map.mpr ⟨A, hA_mem, by simp⟩, List.any_eq_true.mpr ⟨e, (hmem_iff e).mpr he, hce⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hid]⟩, hb⟩))
  have hbag_inv : bag'.inv ⊣⊢@{IProp GF} bag.inv := by
    unfold CallShrWandsBag.inv; dsimp only [bag']
    refine BI.sep_congr ?_ .rfl; rw [BigSepL.bigSepL_map]
    exact ⟨BigSepL.bigSepL_mono (fun {_} {_} _ => .rfl), BigSepL.bigSepL_mono (fun {_} {_} _ => .rfl)⟩
  have hbag_canc : ∀ ℓ_r, bag'.cancelledFracSym ℓ_r = bag.cancelledFracSym ℓ_r := fun ℓ_r => by
    unfold CallShrWandsBag.cancelledFracSym; dsimp only [bag']; apply congrArg List.sum
    induction bag.wands with | nil => rfl | cons w ws ih =>
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih]; apply congrArg (· ++ _)
      dsimp only [trW]
      rw [List.map_map]; apply List.map_congr_left; intro p _
      dsimp only [Function.comp_def, trP]; split <;> rfl
  have hlt_of_getSome : ∀ {α : Type _} {xs : List α} {idx : Nat} {a : α}, xs[idx]? = some a → idx < xs.length := by
    intro α xs idx a h; exact Nat.lt_of_not_le fun hge => by rw [List.getElem?_eq_none hge] at h; cases h
  have hpark_A_eq : ∀ (j : Nat), j < es'.length →
      bag'.parkedActiveFracAt A.id j = bag.parkedActiveFracAt A.id (bwd j) := by
    intro j hj; obtain ⟨_, hfb, _, _, _⟩ := hbwd j hj
    unfold CallShrWandsBag.parkedActiveFracAt; dsimp only [bag']; congr 1
    suffices haux : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt),
        (∀ w ∈ ws, ∀ p ∈ w.parkedIn, p.isCancelled = false → ∃ B ∈ Ω.abs, B.id = p.aid ∧ ∃ ty, B.entries[p.idx]? = some (.borrowShr p.ℓ_in ty)) →
        (ws.map trW).flatMap (fun w => w.parkedIn.map fun p => if !p.isCancelled && (p.aid == A.id) && (p.idx == j) then p.q_in.val else (0 : Rat)) =
          ws.flatMap (fun w => w.parkedIn.map fun p => if !p.isCancelled && (p.aid == A.id) && (p.idx == bwd j) then p.q_in.val else (0 : Rat)) from
      haux bag.wands hf.1
    intro ws hws; induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.map_cons, List.flatMap_cons, ih fun z hz => hws z (.tail _ hz)]
      congr 1; rw [List.map_map]; apply List.map_congr_left; intro p hp
      dsimp only [Function.comp_def, trW, trP]
      by_cases hnc : p.isCancelled = false <;> by_cases ha : p.aid = A.id
      · simp only [hnc, ha, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        obtain ⟨B, hB, hid, _, hget⟩ := hws w (.head _) p hp hnc
        have hBA := huniq.eq_of_findAbs? hA hB (hid.trans ha); subst B
        have hplt := hlt_of_getSome hget
        obtain ⟨_, hbf, _, _, _⟩ := hfwd p.idx hplt
        by_cases h1 : fwd p.idx = j
        · have hb2 : p.idx = bwd j := by rw [← h1, hbf]
          simp [hfb, hb2]
        · have hb2 : p.idx ≠ bwd j := fun h => h1 (by rw [h, hfb])
          simp [h1, hb2]
      all_goals simp [hnc, ha]
  have hpark_ne_eq : ∀ {aid : AbsId}, aid ≠ A.id → ∀ (j : Nat),
      bag'.parkedActiveFracAt aid j = bag.parkedActiveFracAt aid j := fun {aid} hne j => by
    unfold CallShrWandsBag.parkedActiveFracAt; dsimp only [bag']; congr 1
    induction bag.wands with | nil => rfl | cons w ws ih =>
      simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
      rw [List.map_map]; apply List.map_congr_left; intro p _
      dsimp only [Function.comp_def, trW, trP]
      by_cases hnc : p.isCancelled = false <;> by_cases ha : p.aid = A.id
      · simp [hnc, ha, beq_false_of_ne hne.symm]
      all_goals simp [hnc, ha]
  have hwl_perm : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt)),
      CallShrWandsBag.WandListWf Ω ws bag.relays →
      CallShrWandsBag.WandListWf Ω' (ws.map trW) bag.relays := by
    intro ws; induction ws with
    | nil => intro _; trivial
    | cons w ws ih =>
      intro hwf
      have htrP_c : ∀ q : CallParkedBorrow, (trP q).isCancelled = q.isCancelled := fun q => by
        dsimp only [trP]; split <;> rfl
      have htrP_aid : ∀ q : CallParkedBorrow, (trP q).aid = q.aid := fun q => by
        dsimp only [trP]; split <;> rfl
      have htrP_l : ∀ q : CallParkedBorrow, (trP q).ℓ_in = q.ℓ_in := fun q => by
        dsimp only [trP]; split <;> rfl
      have hmap_abs_shr : ∀ {B₀ : RegionAbs} {ℓ₀ : LLBC.Loan} {sn : SymVal},
          B₀ ∈ Ω.abs → .loanShr ℓ₀ sn ∈ B₀.entries →
          ∃ B' ∈ Ω'.abs, B'.id = B₀.id ∧ .loanShr ℓ₀ sn ∈ B'.entries := by
        intro B₀ ℓ₀ sn hB₀ hsn
        dsimp only [Ω']; rw [hupd_eq]
        by_cases hid : B₀.id = A.id
        · have hBA := huniq.eq_of_findAbs? hA hB₀ hid; subst B₀
          exact ⟨A', List.mem_map.mpr ⟨A, hA_mem, by simp⟩, rfl, hperm.subset hsn⟩
        · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [beq_false_of_ne hid]⟩, rfl, hsn⟩
      refine ⟨hwf.1,
        (fun p hp w' hw' => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; exact hwf.2.1 p hp w₀ hw₀),
        (fun p hp => ⟨fun q' hq' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]; exact (hwf.2.2.1 p hp).1 q hq,
          fun w' hw' q' hq' => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
                                  rw [htrP_l]; exact (hwf.2.2.1 p hp).2 w₀ hw₀ q hq⟩),
        (fun q' hq' hnc' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hnc'; rw [htrP_aid]; exact hwf.2.2.2.1 q hq hnc'),
        (fun q' hq' hqc' => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hqc'; rw [htrP_l]
          obtain ⟨hor, haid⟩ := hwf.2.2.2.2.1 q hq hqc'
          exact ⟨hor.imp (fun ⟨B₀, hB₀, hid, sn, hsn⟩ => let ⟨B', hB', hid', hsn'⟩ := hmap_abs_shr hB₀ hsn; ⟨B', hB', hid'.trans hid, sn, hsn'⟩) id,
            fun w' hw' pr hpr_in hnc_pr hpr => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; exact haid w₀ hw₀ pr hpr_in hnc_pr hpr⟩),
        hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
        (fun p hp hnc => (hwf.2.2.2.2.2.2.2.1 p hp hnc).imp
          (fun ⟨B₀, hB₀, hid, sn, hsn⟩ => let ⟨B', hB', hid', hsn'⟩ := hmap_abs_shr hB₀ hsn; ⟨B', hB', hid'.trans hid, sn, hsn'⟩) id),
        ih hwf.2.2.2.2.2.2.2.2⟩
  refine ⟨fs', gs', bag', hp1, hp2, hl1, hl2, hbag_inv, hbag_canc, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · intro w' hw' p hp; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; exact hret w hw p hp
  · intro w' hw' p hp; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    have hℓ : (trP p₀).ℓ_in = p₀.ℓ_in := by dsimp only [trP]; split <;> rfl
    rw [hℓ]; exact hpark w hw p₀ hp₀
  · refine ⟨?_, ⟨hf.2.1.1, fun r hr => ?_⟩, fun B' hB' => ?_, hwl_perm bag.wands hf.2.2.2⟩
    · intro w' hw' p' hp' hnc'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
      have hnc : p.isCancelled = false := by
        cases hc : p.isCancelled; · rfl
        · have : (trP p).isCancelled = true := by dsimp only [trP]; simp [hc]
          rw [this] at hnc'; cases hnc'
      obtain ⟨B, hB, hid, ty, hget⟩ := hf.1 w hw p hp hnc
      by_cases ha : p.aid = A.id
      · have hBA := huniq.eq_of_findAbs? hA hB (hid.trans ha); subst B
        have hplt := hlt_of_getSome hget
        obtain ⟨_, _, hes_eq, _, _⟩ := hfwd p.idx hplt
        have htr : trP p = { p with idx := fwd p.idx } := by dsimp only [trP]; simp [hnc, ha]
        exact ⟨A', by rw [hupd_eq]; exact List.mem_map.mpr ⟨A, hA_mem, by simp⟩,
          by simp [A', htr, ha], ty,
          by simp only [htr, A']; rw [hes_eq]; exact hget⟩
      · have htr : trP p = p := by dsimp only [trP]; simp [hnc, ha]
        have hBne : B.id ≠ A.id := hid ▸ ha
        exact ⟨B, by rw [hupd_eq]; exact List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hBne]⟩,
          by simp [htr, hid], ty, by simpa [htr] using hget⟩
    · obtain ⟨hno, hsum⟩ := hf.2.1.2 r hr
      exact ⟨fun hc => hno ((hloans_iff r.ℓ_root).mp hc), by rw [hbag_canc]; exact hsum⟩
    · rw [hupd_eq] at hB'; simp only [SymState.updateAbs, List.mem_map] at hB'
      rcases hB' with ⟨C, hC, rfl⟩
      by_cases hCa : C.id = A.id
      · have hCA := huniq.eq_of_findAbs? hA hC hCa; subst C
        dsimp only [A']; simp only [beq_self_eq_true, ↓reduceIte]
        have hnoPark' : ∀ f ∈ fs', f ≠ .parked := fun f hf_m => by
          have hp_snd : fs'.Perm (F_abs A.id) := by
            have hpz := hp1.symm.map Prod.snd
            rwa [List.map_snd_zip (by omega), List.map_snd_zip (by omega)] at hpz
          exact (hf.2.2.1 A hA_mem).1 f (hp_snd.subset hf_m)
        refine ⟨hnoPark', hl1.symm, hl2.symm, fun j e hj => ?_⟩
        have hj_lt := hlt_of_getSome hj
        obtain ⟨_, _, hes_eq, hfs_eq, hgs_eq⟩ := hbwd j hj_lt
        have hA_get : A.entries[bwd j]? = some e := hes_eq.trans hj
        have h0 := (hf.2.2.1 A hA_mem).2.2.2 (bwd j) e hA_get
        cases e with
        | borrowShr ℓ_in _ =>
          dsimp only; rw [hpark_A_eq j hj_lt]
          refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, ?_⟩
          · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
            have hnc : p.isCancelled = false := by
              cases hc : p.isCancelled; · rfl
              · have : (trP p).isCancelled = true := by dsimp only [trP]; simp [hc]
                rw [this] at hnc'; cases hnc'
            obtain ⟨B, hB, hid, _, hget⟩ := hf.1 w hw p hp hnc
            have hpa : p.aid = A.id := by
              dsimp only [trW, trP] at hid'; split at hid'; { exact hid' }; exact hid'
            have hBA := huniq.eq_of_findAbs? hA hB (hid.trans hpa); subst B
            have hplt := hlt_of_getSome hget
            obtain ⟨_, hbf, _, _, _⟩ := hfwd p.idx hplt
            have htr : trP p = { p with idx := fwd p.idx } := by dsimp only [trW, trP]; simp [hnc, hpa]
            have hidx_eq : fwd p.idx = j := by simpa [htr] using hidx'
            have hp_bwd : p.idx = bwd j := by rw [← hidx_eq, hbf]
            simpa [htr] using h0.1 w hw p hp hnc hpa hp_bwd
          · simp only [hfs_eq, hgs_eq]; exact h0.2
        | _ => dsimp only; rw [hfs_eq, hgs_eq]; exact h0
      · simp only [beq_false_of_ne hCa, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hnoPark_b, hl1_b, hl2_b, hloop⟩ := hf.2.2.1 C hC
        refine ⟨hnoPark_b, hl1_b, hl2_b, fun idx e he => ?_⟩
        have h0 := hloop idx e he
        cases e with
        | borrowShr ℓ_in _ =>
          rw [hpark_ne_eq hCa idx]; refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, h0.2⟩
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
          have hnc : p.isCancelled = false := by
            cases hc : p.isCancelled; · rfl
            · have : (trP p).isCancelled = true := by dsimp only [trP]; simp [hc]
              rw [this] at hnc'; cases hnc'
          have hne_a : p.aid ≠ A.id := fun h => by
            dsimp only [trW, trP] at hid'; simp [hnc, h] at hid'; exact hCa hid'.symm
          have htr : trP p = p := by dsimp only [trW, trP]; simp [hnc, hne_a]
          rw [htr] at hid' hidx' ⊢; exact h0.1 w hw p hp hnc hid' hidx'
        | _ => exact h0

def smDupMergeFrac : AbsEntryFrac → AbsEntryFrac → AbsEntryFrac
  | .shr q₁, .shr q₂ => .shr (q₁ + q₂)
  | .shr q₁, _ => .shr q₁
  | _, .shr q₂ => .shr q₂
  | .parked, _ | _, .parked => .parked
  | _, _ => .none

theorem sm_callShrBag_dupSharedBorrow
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt)
    {Ω : SymState} {A : RegionAbs} {pre suf : List AbsProjEntry}
    {ℓ : LLBC.Loan} {ty₁ ty₂ : SymTy}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.AllUniqueAbs)
    (hes : A.entries = pre ++ [.borrowShr ℓ ty₁, .borrowShr ℓ ty₂] ++ suf)
    {F_abs F_abs_free : AbsId → List AbsEntryFrac}
    (hret : ∀ w ∈ bag.wands, ∀ p ∈ w.retCollected, (S.get? (L p.1)).isSome = true)
    (hpark : ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, (S.get? (L p.ℓ_in)).isSome = true)
    (hf : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag)
    {fsp fss : List AbsEntryFrac} {f₁ f₂ : AbsEntryFrac}
    (hF_eq : F_abs A.id = fsp ++ [f₁, f₂] ++ fss) (hlen_p : pre.length = fsp.length)
    {gsp gss : List AbsEntryFrac} {g₁ g₂ : AbsEntryFrac}
    (hG_eq : F_abs_free A.id = gsp ++ [g₁, g₂] ++ gss) (hlen_gp : pre.length = gsp.length)
    (hg₁ : ∀ F_in, g₁ ≠ .sub F_in) (hg₂ : ∀ F_in, g₂ ≠ .sub F_in) :
    let bag' := bag.dupSharedBorrow A.id pre.length
    let Ω' := Ω.updateAbsEntries A.id (pre ++ [.borrowShr ℓ ty₁] ++ suf)
    let F_abs' := fun id => if id == A.id then fsp ++ [smDupMergeFrac f₁ f₂] ++ fss else F_abs id
    let F_abs_free' := fun id => if id == A.id then gsp ++ [smDupMergeFrac g₁ g₂] ++ gss else F_abs_free id
    (∀ w' ∈ bag'.wands, ∀ p ∈ w'.retCollected, (S.get? (L p.1)).isSome = true) ∧
    (∀ w' ∈ bag'.wands, ∀ p ∈ w'.parkedIn, (S.get? (L p.ℓ_in)).isSome = true) ∧
    CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' bag' := by
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hfl := (hf.2.2.1 A hA_mem).2.1
  have hgl := (hf.2.2.1 A hA_mem).2.2.1
  have hlen_s : suf.length = fss.length := by
    have h1 := congrArg List.length hes; have h2 := congrArg List.length hF_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2; omega
  have hlen_gs : suf.length = gss.length := by
    have h1 := congrArg List.length hes; have h2 := congrArg List.length hG_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2; omega
  let f' := smDupMergeFrac f₁ f₂
  let g' := smDupMergeFrac g₁ g₂
  let bag' := bag.dupSharedBorrow A.id pre.length
  let A' : RegionAbs := { A with entries := pre ++ [.borrowShr ℓ ty₁] ++ suf }
  let Ω' := Ω.updateAbsEntries A.id (pre ++ [.borrowShr ℓ ty₁] ++ suf)
  let F_abs' := fun id => if id == A.id then fsp ++ [f'] ++ fss else F_abs id
  let F_abs_free' := fun id => if id == A.id then gsp ++ [g'] ++ gss else F_abs_free id
  have hupd_eq : Ω.updateAbsEntries A.id (pre ++ [.borrowShr ℓ ty₁] ++ suf) = Ω.updateAbs A.id (fun _ => A') :=
    sm_updateAbsEntries_eq_updateAbs _ huniq hA
  have hsub_ent : ∀ e ∈ A'.entries, e ∈ A.entries := fun e he => by
    dsimp only [A'] at he; rw [hes]; simp only [List.mem_append, List.mem_cons] at he ⊢
    rcases he with (h1 | (rfl | h2)) | h3; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr (Or.inl rfl)); cases h2; exact Or.inr h3
  have hsub_abs : ∀ B ∈ Ω'.abs, B ∈ Ω.abs ∨ (B = A' ∧ A ∈ Ω.abs) := fun B hB => by
    dsimp only [Ω'] at hB; rw [hupd_eq] at hB; simp only [SymState.updateAbs, List.mem_map] at hB
    rcases hB with ⟨C, hC, rfl⟩; by_cases hid : C.id = A.id; { exact Or.inr ⟨by simp [hid], hA_mem⟩ }; exact Or.inl (by simpa [beq_false_of_ne hid] using hC)
  have hloans_sub : ∀ ℓ_r, Ω'.containsLoan ℓ_r → Ω.containsLoan ℓ_r := fun ℓ_r h => by
    rcases h with h1 | h2 | h3 | ⟨B, hB, hb⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact Or.inr (Or.inr (Or.inr ⟨B, hB0, hb⟩))
      obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hb
      exact Or.inr (Or.inr (Or.inr ⟨A, hA0, List.any_eq_true.mpr ⟨e, hsub_ent e he, hce⟩⟩))
  have haid_tr : ∀ p : CallParkedBorrow,
      (if !p.isCancelled && (p.aid == A.id) then
        if p.idx == pre.length + 1 then { p with idx := pre.length }
        else if pre.length + 1 < p.idx then { p with idx := p.idx - 1 }
        else p
      else p).aid = p.aid := fun p => by split; { split; { rfl }; { split <;> rfl } }; rfl
  have hidx_tr : ∀ p : CallParkedBorrow,
      (if !p.isCancelled && (p.aid == A.id) then
        if p.idx == pre.length + 1 then { p with idx := pre.length }
        else if pre.length + 1 < p.idx then { p with idx := p.idx - 1 }
        else p
      else p).ℓ_in = p.ℓ_in := fun p => by split; { split; { rfl }; { split <;> rfl } }; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro w' hw' p hp
    simp only [CallShrWandsBag.dupSharedBorrow, List.mem_map] at hw'
    rcases hw' with ⟨w, hw, rfl⟩; exact hret w hw p hp
  · intro w' hw' p hp
    simp only [CallShrWandsBag.dupSharedBorrow, List.mem_map] at hw'
    rcases hw' with ⟨w, hw, rfl⟩; simp only [List.mem_map] at hp
    rcases hp with ⟨p₀, hp₀, rfl⟩; rw [hidx_tr p₀]; exact hpark w hw p₀ hp₀
  · let trP : CallParkedBorrow → CallParkedBorrow := fun p =>
      if !p.isCancelled && (p.aid == A.id) then
        if p.idx == pre.length + 1 then { p with idx := pre.length }
        else if pre.length + 1 < p.idx then { p with idx := p.idx - 1 }
        else p
      else p
    have htrP_c : ∀ q : CallParkedBorrow, (trP q).isCancelled = q.isCancelled := fun q => by
      dsimp only [trP]; split; { split; { rfl }; { split <;> rfl } }; rfl
    have htrP_aid : ∀ q : CallParkedBorrow, (trP q).aid = q.aid := fun q => by
      dsimp only [trP]; split; { split; { rfl }; { split <;> rfl } }; rfl
    have hpark_A_eq : ∀ j : Nat,
        bag'.parkedActiveFracAt A.id j =
          if j < pre.length then bag.parkedActiveFracAt A.id j
          else if j == pre.length then bag.parkedActiveFracAt A.id pre.length + bag.parkedActiveFracAt A.id (pre.length + 1)
          else bag.parkedActiveFracAt A.id (j + 1) := by
      intro j
      unfold CallShrWandsBag.parkedActiveFracAt; dsimp only [bag', CallShrWandsBag.dupSharedBorrow]
      by_cases hj1 : j < pre.length
      · simp only [hj1, ↓reduceIte]
        congr 1; induction bag.wands with | nil => rfl | cons w ws ih =>
          simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
          rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]
          by_cases hnc : p.isCancelled = false <;> by_cases ha : p.aid = A.id
          · simp only [hnc, ha, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            by_cases hp1 : p.idx = pre.length + 1
            · simp [hp1, show pre.length ≠ j by omega, show pre.length + 1 ≠ j by omega]
            · by_cases hp2 : pre.length + 1 < p.idx
              · simp [hp1, hp2, show p.idx - 1 ≠ j by omega, show p.idx ≠ j by omega]
              · simp [hnc, ha, hp1, hp2]
          all_goals simp [hnc, ha]
      · by_cases hj2 : j = pre.length
        · subst hj2; simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true]
          induction bag.wands with | nil => simp | cons w ws ih =>
            simp only [List.map_cons, List.flatMap_cons, List.sum_append, ih]
            have hw_sum : ((w.parkedIn.map trP).map fun p => if !p.isCancelled && (p.aid == A.id) && (p.idx == pre.length) then p.q_in.val else 0).sum =
                (w.parkedIn.map fun p => if !p.isCancelled && (p.aid == A.id) && (p.idx == pre.length) then p.q_in.val else 0).sum +
                (w.parkedIn.map fun p => if !p.isCancelled && (p.aid == A.id) && (p.idx == pre.length + 1) then p.q_in.val else 0).sum := by
              clear ih; induction w.parkedIn with | nil => simp | cons p ps ihp =>
                simp only [List.map_cons, List.sum_cons]
                by_cases hnc : p.isCancelled = false <;> by_cases ha : p.aid = A.id
                · by_cases hp1 : p.idx = pre.length + 1
                  · simp [trP, hnc, ha, hp1] at ihp ⊢; grind
                  · by_cases hp2 : pre.length + 1 < p.idx
                    · simp [trP, hnc, ha, hp1, hp2, show p.idx - 1 ≠ pre.length by omega, show p.idx ≠ pre.length by omega] at ihp ⊢; grind
                    · simp [trP, hnc, ha, hp1, hp2] at ihp ⊢; grind
                all_goals (simp [trP, hnc, ha] at ihp ⊢; grind)
            dsimp only [trP] at hw_sum
            rw [hw_sum]; grind
        · simp only [hj1, ↓reduceIte, beq_false_of_ne hj2, Bool.false_eq_true]
          congr 1; induction bag.wands with | nil => rfl | cons w ws ih =>
            simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
            rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]
            by_cases hnc : p.isCancelled = false <;> by_cases ha : p.aid = A.id
            · simp only [hnc, ha, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte]
              by_cases hp1 : p.idx = pre.length + 1
              · simp [hp1, show pre.length ≠ j by omega]
              · by_cases hp2 : pre.length + 1 < p.idx
                · have hsub : (p.idx - 1 = j) ↔ (p.idx = j + 1) := by omega
                  simp [hp1, hp2, hsub]
                · simp [hnc, ha, hp1, hp2, show p.idx ≠ j by omega, show p.idx ≠ j + 1 by omega]
            all_goals simp [hnc, ha]
    have hpark_ne_eq : ∀ {aid : AbsId}, aid ≠ A.id → ∀ j : Nat,
        bag'.parkedActiveFracAt aid j = bag.parkedActiveFracAt aid j := fun {aid} hne j => by
      unfold CallShrWandsBag.parkedActiveFracAt; dsimp only [bag', CallShrWandsBag.dupSharedBorrow]; congr 1
      induction bag.wands with | nil => rfl | cons w ws ih =>
        simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
        rw [List.map_map]; apply List.map_congr_left; intro p _
        dsimp only [Function.comp_def]
        by_cases hnc : p.isCancelled = false <;> by_cases ha : p.aid = A.id
        · have h1 : (trP p).aid = A.id := by rw [htrP_aid, ha]
          dsimp only [trP] at h1
          by_cases hp1 : p.idx == pre.length + 1
          · simp [hnc, ha, hp1, beq_false_of_ne hne.symm]
          · by_cases hp2 : pre.length + 1 < p.idx <;> simp [hnc, ha, hp1, hp2, beq_false_of_ne hne.symm]
        all_goals simp [hnc, ha]
    have hwl_dup : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt)),
        CallShrWandsBag.WandListWf Ω ws bag.relays →
        CallShrWandsBag.WandListWf Ω' (ws.map fun w =>
          { w with
            parkedIn := w.parkedIn.map trP
            hinTokens := by
              have hmap : (w.parkedIn.map trP).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
                rw [List.map_map]; apply List.map_congr_left; intro p _
                dsimp only [Function.comp_def, trP]; split; { split; { rfl }; { split <;> rfl } }; rfl
              rw [hmap]; exact w.hinTokens }) bag.relays := by
      intro ws; induction ws with
      | nil => intro _; trivial
      | cons w ws ih =>
        intro hwf
        have htrP_l : ∀ q : CallParkedBorrow, (trP q).ℓ_in = q.ℓ_in := fun q => hidx_tr q
        have hmap_abs_shr : ∀ {B₀ : RegionAbs} {ℓ₀ : LLBC.Loan} {sn : SymVal},
            B₀ ∈ Ω.abs → .loanShr ℓ₀ sn ∈ B₀.entries →
            ∃ B' ∈ Ω'.abs, B'.id = B₀.id ∧ .loanShr ℓ₀ sn ∈ B'.entries := by
          intro B₀ ℓ₀ sn hB₀ hsn
          dsimp only [Ω']; rw [hupd_eq]
          by_cases hid : B₀.id = A.id
          · have hBA := huniq.eq_of_findAbs? hA hB₀ hid; subst B₀
            rw [hes, List.mem_append, List.mem_append, List.mem_cons, List.mem_singleton] at hsn
            have hsn' : .loanShr ℓ₀ sn ∈ A'.entries := by
              dsimp only [A']; rcases hsn with (h1 | (hc | hc)) | h2
              · exact List.mem_append_left _ (List.mem_append_left _ h1)
              · cases hc
              · cases hc
              · exact List.mem_append_right _ h2
            exact ⟨A', List.mem_map.mpr ⟨A, hA_mem, by simp⟩, rfl, hsn'⟩
          · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [beq_false_of_ne hid]⟩, rfl, hsn⟩
        refine ⟨hwf.1,
          (fun p hp w' hw' => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; exact hwf.2.1 p hp w₀ hw₀),
          (fun p hp => ⟨fun q' hq' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]; exact (hwf.2.2.1 p hp).1 q hq,
            fun w' hw' q' hq' => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
                                    rw [htrP_l]; exact (hwf.2.2.1 p hp).2 w₀ hw₀ q hq⟩),
          (fun q' hq' hnc' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hnc'; rw [htrP_aid]; exact hwf.2.2.2.1 q hq hnc'),
          (fun q' hq' hqc' => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hqc'; rw [htrP_l]
            obtain ⟨hor, haid⟩ := hwf.2.2.2.2.1 q hq hqc'
            exact ⟨hor.imp (fun ⟨B₀, hB₀, hid, sn, hsn⟩ => let ⟨B', hB', hid', hsn'⟩ := hmap_abs_shr hB₀ hsn; ⟨B', hB', hid'.trans hid, sn, hsn'⟩) id,
              fun w' hw' pr hpr_in hnc_pr hpr => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; exact haid w₀ hw₀ pr hpr_in hnc_pr hpr⟩),
          hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
          (fun p hp hnc => (hwf.2.2.2.2.2.2.2.1 p hp hnc).imp
            (fun ⟨B₀, hB₀, hid, sn, hsn⟩ => let ⟨B', hB', hid', hsn'⟩ := hmap_abs_shr hB₀ hsn; ⟨B', hB', hid'.trans hid, sn, hsn'⟩) id),
          ih hwf.2.2.2.2.2.2.2.2⟩
    refine ⟨?_, ⟨hf.2.1.1, fun r hr => ?_⟩, fun B' hB' => ?_, hwl_dup bag.wands hf.2.2.2⟩
    · intro w' hw' p' hp' hnc'
      simp only [CallShrWandsBag.dupSharedBorrow, List.mem_map] at hw'
      rcases hw' with ⟨w, hw, rfl⟩; simp only [List.mem_map] at hp'
      rcases hp' with ⟨p, hp, rfl⟩
      have hnc : p.isCancelled = false := by
        cases hc : p.isCancelled; · rfl
        · have : (trP p).isCancelled = true := by dsimp only [trP]; simp [hc]
          rw [this] at hnc'; cases hnc'
      obtain ⟨B, hB, hid, ty, hget⟩ := hf.1 w hw p hp hnc
      by_cases ha : p.aid = A.id
      · have hBA := huniq.eq_of_findAbs? hA hB (hid.trans ha); subst B
        have hget' : ∃ ty', A'.entries[(trP p).idx]? = some (.borrowShr p.ℓ_in ty') := by
          dsimp only [trP]; simp only [hnc, ha, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          by_cases hp1 : p.idx = pre.length + 1
          · rw [hp1, hes, List.append_assoc, List.getElem?_append_right (by omega)] at hget
            dsimp only [List.cons_append] at hget
            rw [Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero] at hget
            injection hget with hget_e; injection hget_e with hℓ_eq _
            refine ⟨ty₁, ?_⟩
            simp only [hp1, beq_self_eq_true, ↓reduceIte]
            dsimp only [A']; rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
            dsimp only [List.cons_append]; rw [List.getElem?_cons_zero, hℓ_eq]
          · by_cases hp2 : pre.length + 1 < p.idx
            · rw [hes, List.append_assoc, List.getElem?_append_right (by omega)] at hget
              dsimp only [List.cons_append] at hget
              rw [show p.idx - pre.length = (p.idx - pre.length - 1) + 1 by omega, List.getElem?_cons_succ,
                  show p.idx - pre.length - 1 = (p.idx - pre.length - 2) + 1 by omega, List.getElem?_cons_succ] at hget
              refine ⟨ty, ?_⟩
              simp only [beq_false_of_ne hp1, Bool.false_eq_true, ↓reduceIte, hp2]
              dsimp only [A']; rw [List.append_assoc, List.getElem?_append_right (by omega)]
              dsimp only [List.cons_append]
              rw [show p.idx - 1 - pre.length = (p.idx - pre.length - 2) + 1 by omega, List.getElem?_cons_succ]
              exact hget
            · by_cases hpeq : p.idx = pre.length
              · rw [hpeq, hes, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
                dsimp only [List.cons_append] at hget
                rw [List.getElem?_cons_zero] at hget
                injection hget with hget_e; injection hget_e with hℓ_eq _
                refine ⟨ty₁, ?_⟩
                simp only [beq_false_of_ne hp1, Bool.false_eq_true, hp2, ↓reduceIte]
                dsimp only [A']; rw [hpeq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
                dsimp only [List.cons_append]; rw [List.getElem?_cons_zero, hℓ_eq]
              · have hlt2 : p.idx < pre.length := by omega
                rw [hes, List.append_assoc, List.getElem?_append_left hlt2] at hget
                refine ⟨ty, ?_⟩
                simp only [beq_false_of_ne hp1, Bool.false_eq_true, hp2, ↓reduceIte]
                dsimp only [A']; rw [List.append_assoc, List.getElem?_append_left hlt2]; exact hget
        obtain ⟨ty', hget'⟩ := hget'
        refine ⟨A', by rw [hupd_eq]; exact List.mem_map.mpr ⟨A, hA_mem, by simp⟩,
          by rw [htrP_aid p, ha], ty',
          by rw [show (trP p).ℓ_in = p.ℓ_in from hidx_tr p]; exact hget'⟩
      · have htr : trP p = p := by dsimp only [trP]; simp [hnc, ha]
        have hBne : B.id ≠ A.id := hid ▸ ha
        change ∃ B' ∈ Ω'.abs, B'.id = (trP p).aid ∧ ∃ ty', B'.entries[(trP p).idx]? = some (.borrowShr (trP p).ℓ_in ty')
        rw [htr]
        exact ⟨B, by dsimp only [Ω']; rw [hupd_eq]; exact List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hBne]⟩,
          hid, ty, hget⟩
    · obtain ⟨hno, hsum⟩ := hf.2.1.2 r hr
      refine ⟨fun hc => hno (hloans_sub r.ℓ_root hc), ?_⟩
      have hcc := bag.dupSharedBorrow_cancelledFracSym A.id pre.length r.ℓ_root
      simpa [bag', hcc] using hsum
    · rw [hupd_eq] at hB'; simp only [SymState.updateAbs, List.mem_map] at hB'
      rcases hB' with ⟨C, hC, rfl⟩
      by_cases hCa : C.id = A.id
      · have hCA := huniq.eq_of_findAbs? hA hC hCa; subst C
        dsimp only [A']; simp only [beq_self_eq_true, ↓reduceIte]
        rw [show smDupMergeFrac f₁ f₂ = f' from rfl, show smDupMergeFrac g₁ g₂ = g' from rfl,
            show bag.dupSharedBorrow A.id pre.length = bag' from rfl]
        have hnoPark' : ∀ f ∈ fsp ++ [f'] ++ fss, f ≠ .parked := by
          have hf_sub : ∀ f ∈ fsp ++ [f₁, f₂] ++ fss, f ≠ .parked := fun f hf_m =>
            (hf.2.2.1 A hA_mem).1 f (hF_eq ▸ hf_m)
          have h1 : f₁ ≠ .parked := hf_sub f₁ (by simp)
          have h2 : f₂ ≠ .parked := hf_sub f₂ (by simp)
          have hfm : f' ≠ .parked := by cases f₁ <;> cases f₂ <;> simp_all [f', smDupMergeFrac]
          intro f hf_m; simp only [List.mem_append, List.mem_singleton] at hf_m
          rcases hf_m with (h | rfl) | h
          · exact hf_sub f (List.mem_append_left _ (List.mem_append_left _ h))
          · exact hfm
          · exact hf_sub f (List.mem_append_right _ h)
        refine ⟨hnoPark', by simp [hlen_p, hlen_s], by simp [hlen_gp, hlen_gs], fun j e hj => ?_⟩
        have h0 := (hf.2.2.1 A hA_mem).2.2.2
        by_cases hj1 : j < pre.length
        · have hj_A : A.entries[j]? = some e := by
            rw [hes, List.append_assoc, List.getElem?_append_left hj1]
            simpa [List.append_assoc, List.getElem?_append_left hj1] using hj
          have hA_j := h0 j e hj_A
          have hfj : (fsp ++ [f'] ++ fss)[j]? = (F_abs A.id)[j]? := by
            rw [hF_eq, List.append_assoc, List.append_assoc,
              List.getElem?_append_left (show j < fsp.length by omega),
              List.getElem?_append_left (show j < fsp.length by omega)]
          have hgj : (gsp ++ [g'] ++ gss)[j]? = (F_abs_free A.id)[j]? := by
            rw [hG_eq, List.append_assoc, List.append_assoc,
              List.getElem?_append_left (show j < gsp.length by omega),
              List.getElem?_append_left (show j < gsp.length by omega)]
          cases e with
          | borrowShr ℓ_in _ =>
            have hpk : bag'.parkedActiveFracAt A.id j = bag.parkedActiveFracAt A.id j := by rw [hpark_A_eq j]; simp [hj1]
            dsimp only; rw [hpk, hfj, hgj]; refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, hA_j.2⟩
            simp only [bag', CallShrWandsBag.dupSharedBorrow, List.mem_map] at hw'
            rcases hw' with ⟨w, hw, rfl⟩; simp only [List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
            have hnc : p.isCancelled = false := by cases hc : p.isCancelled; rfl; simp [hc] at hnc'
            have hpa : p.aid = A.id := by rw [haid_tr p] at hid'; exact hid'
            have hidx_eq : p.idx = j := by
              by_cases hp1 : p.idx = pre.length + 1
              · simp [hnc, hpa, hp1] at hidx'; omega
              · by_cases hp2 : pre.length + 1 < p.idx <;> (simp [hnc, hpa, hp1, hp2] at hidx'; omega)
            rw [hidx_tr p]; exact hA_j.1 w hw p hp hnc hpa hidx_eq
          | _ => dsimp only; rw [hfj, hgj]; exact hA_j
        · by_cases hj2 : j = pre.length
          · subst hj2
            have he_eq : e = .borrowShr ℓ ty₁ := by
              rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at hj
              simp at hj; exact hj.symm
            subst he_eq
            have hA_1 := h0 pre.length (.borrowShr ℓ ty₁) (by rw [hes, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp)
            have hA_2 := h0 (pre.length + 1) (.borrowShr ℓ ty₂) (by rw [hes, List.append_assoc, List.getElem?_append_right (by omega)]; simp)
            have hff1 : (F_abs A.id)[pre.length]? = some f₁ := by rw [hF_eq, List.append_assoc, List.getElem?_append_right (by omega), hlen_p]; simp
            have hff2 : (F_abs A.id)[pre.length + 1]? = some f₂ := by rw [hF_eq, List.append_assoc, List.getElem?_append_right (by omega)]; simp [hlen_p]
            have hfg1 : (F_abs_free A.id)[pre.length]? = some g₁ := by rw [hG_eq, List.append_assoc, List.getElem?_append_right (by omega), hlen_gp]; simp
            have hfg2 : (F_abs_free A.id)[pre.length + 1]? = some g₂ := by rw [hG_eq, List.append_assoc, List.getElem?_append_right (by omega)]; simp [hlen_gp]
            have hff' : (fsp ++ [f'] ++ fss)[pre.length]? = some f' := by
              rw [List.append_assoc, List.getElem?_append_right (by omega), hlen_p]; simp
            have hfg' : (gsp ++ [g'] ++ gss)[pre.length]? = some g' := by
              rw [List.append_assoc, List.getElem?_append_right (by omega), hlen_gp]; simp
            have hpk : bag'.parkedActiveFracAt A.id pre.length =
                bag.parkedActiveFracAt A.id pre.length + bag.parkedActiveFracAt A.id (pre.length + 1) := by
              rw [hpark_A_eq pre.length]; simp
            dsimp only; rw [hpk, hff', hfg']; refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, ?_⟩
            · simp only [bag', CallShrWandsBag.dupSharedBorrow, List.mem_map] at hw'
              rcases hw' with ⟨w, hw, rfl⟩; simp only [List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
              have hnc : p.isCancelled = false := by cases hc : p.isCancelled; rfl; simp [hc] at hnc'
              have hpa : p.aid = A.id := by rw [haid_tr p] at hid'; exact hid'
              rw [hidx_tr p]
              by_cases hp1 : p.idx = pre.length + 1
              · exact hA_2.1 w hw p hp hnc hpa hp1
              · by_cases hp2 : pre.length + 1 < p.idx
                · simp [hnc, hpa, hp1, hp2] at hidx'; omega
                · simp [hnc, hpa, hp1, hp2] at hidx'; exact hA_1.1 w hw p hp hnc hpa hidx'
            · have hp1_nn := bag.parkedActiveFracAt_nonneg A.id pre.length
              have hp2_nn := bag.parkedActiveFracAt_nonneg A.id (pre.length + 1)
              have hc1 := hA_1.2; have hc2 := hA_2.2
              rw [hff1, hfg1] at hc1; rw [hff2, hfg2] at hc2
              rcases hc1 with ⟨hz1, hg1_eq⟩ | ⟨hp1, q1, hf1_eq, hd1⟩ <;>
                rcases hc2 with ⟨hz2, hg2_eq⟩ | ⟨hp2, q2, hf2_eq, hd2⟩
              · cases hg1_eq; cases hg2_eq; exact Or.inl ⟨by simp [hz1, hz2], rfl⟩
              · cases hg1_eq; cases hf2_eq
                have hpos : 0 < bag.parkedActiveFracAt A.id pre.length + bag.parkedActiveFracAt A.id (pre.length + 1) := by
                  rw [hz1, Rat.zero_add]; exact hp2
                cases f₁ with
                | sub F_in => exact absurd rfl (hg₁ F_in)
                | none | parked =>
                  refine Or.inr ⟨hpos, q2, rfl, ?_⟩
                  rcases hd2 with ⟨hpk2, hv2⟩ | ⟨qf2, hgf2, hv2⟩
                  · cases hpk2; left; exact ⟨rfl, by simp [hz1, hv2]⟩
                  · cases hgf2; right; exact ⟨qf2, rfl, by simp [hz1, hv2]⟩
                | shr q1 =>
                  refine Or.inr ⟨hpos, q1 + q2, rfl, ?_⟩
                  rcases hd2 with ⟨hpk2, hv2⟩ | ⟨qf2, hgf2, hv2⟩
                  · cases hpk2; right; exact ⟨q1, rfl, by simp [Qp.val_add, hz1, hv2]⟩
                  · cases hgf2; right; exact ⟨q1 + qf2, rfl, by simp [Qp.val_add, hz1, hv2]; grind⟩
              · cases hg2_eq; cases hf1_eq
                have hpos : 0 < bag.parkedActiveFracAt A.id pre.length + bag.parkedActiveFracAt A.id (pre.length + 1) := by
                  rw [hz2, Rat.add_zero]; exact hp1
                cases f₂ with
                | sub F_in => exact absurd rfl (hg₂ F_in)
                | none | parked =>
                  refine Or.inr ⟨hpos, q1, rfl, ?_⟩
                  rcases hd1 with ⟨hpk1, hv1⟩ | ⟨qf1, hgf1, hv1⟩
                  · cases hpk1; left; exact ⟨rfl, by simp [hz2, hv1]⟩
                  · cases hgf1; right; exact ⟨qf1, rfl, by simp [hz2, hv1]⟩
                | shr q2 =>
                  refine Or.inr ⟨hpos, q1 + q2, rfl, ?_⟩
                  rcases hd1 with ⟨hpk1, hv1⟩ | ⟨qf1, hgf1, hv1⟩
                  · cases hpk1; right; exact ⟨q2, rfl, by simp [Qp.val_add, hz2, hv1]; grind⟩
                  · cases hgf1; right; exact ⟨qf1 + q2, rfl, by simp [Qp.val_add, hz2, hv1]; grind⟩
              · cases hf1_eq; cases hf2_eq
                have hpos : 0 < bag.parkedActiveFracAt A.id pre.length + bag.parkedActiveFracAt A.id (pre.length + 1) := by grind
                refine Or.inr ⟨hpos, q1 + q2, rfl, ?_⟩
                rcases hd1 with ⟨hpk1, hv1⟩ | ⟨qf1, hgf1, hv1⟩ <;> rcases hd2 with ⟨hpk2, hv2⟩ | ⟨qf2, hgf2, hv2⟩
                · cases hpk1; cases hpk2; left; exact ⟨rfl, by simp [Qp.val_add, hv1, hv2]⟩
                · cases hpk1; cases hgf2; right; exact ⟨qf2, rfl, by simp [Qp.val_add, hv1, hv2]; grind⟩
                · cases hgf1; cases hpk2; right; exact ⟨qf1, rfl, by simp [Qp.val_add, hv1, hv2]; grind⟩
                · cases hgf1; cases hgf2; right; exact ⟨qf1 + qf2, rfl, by simp [Qp.val_add, hv1, hv2]; grind⟩
          · have hj_gt : pre.length < j := by omega
            have hj_A : A.entries[j + 1]? = some e := by
              rw [List.append_assoc, List.getElem?_append_right (by omega)] at hj
              dsimp only [List.cons_append] at hj
              rw [show j - pre.length = (j - pre.length - 1) + 1 by omega, List.getElem?_cons_succ] at hj
              rw [hes, List.append_assoc, List.getElem?_append_right (by omega)]
              dsimp only [List.cons_append]
              rw [show j + 1 - pre.length = (j - pre.length - 1) + 1 + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ]
              exact hj
            have hA_j := h0 (j + 1) e hj_A
            have hfj : (fsp ++ [f'] ++ fss)[j]? = (F_abs A.id)[j + 1]? := by
              rw [List.append_assoc, List.getElem?_append_right (show fsp.length ≤ j by omega)]
              dsimp only [List.cons_append]
              rw [show j - fsp.length = (j - fsp.length - 1) + 1 by omega, List.getElem?_cons_succ]
              rw [hF_eq, List.append_assoc, List.getElem?_append_right (show fsp.length ≤ j + 1 by omega)]
              dsimp only [List.cons_append]
              rw [show j + 1 - fsp.length = (j - fsp.length - 1) + 1 + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ]
            have hgj : (gsp ++ [g'] ++ gss)[j]? = (F_abs_free A.id)[j + 1]? := by
              rw [List.append_assoc, List.getElem?_append_right (show gsp.length ≤ j by omega)]
              dsimp only [List.cons_append]
              rw [show j - gsp.length = (j - gsp.length - 1) + 1 by omega, List.getElem?_cons_succ]
              rw [hG_eq, List.append_assoc, List.getElem?_append_right (show gsp.length ≤ j + 1 by omega)]
              dsimp only [List.cons_append]
              rw [show j + 1 - gsp.length = (j - gsp.length - 1) + 1 + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ]
            cases e with
            | borrowShr ℓ_in _ =>
              have hpk : bag'.parkedActiveFracAt A.id j = bag.parkedActiveFracAt A.id (j + 1) := by
                rw [hpark_A_eq j]; simp [hj1, beq_false_of_ne hj2]
              dsimp only; rw [hpk, hfj, hgj]; refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, hA_j.2⟩
              simp only [bag', CallShrWandsBag.dupSharedBorrow, List.mem_map] at hw'
              rcases hw' with ⟨w, hw, rfl⟩; simp only [List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
              have hnc : p.isCancelled = false := by cases hc : p.isCancelled; rfl; simp [hc] at hnc'
              have hpa : p.aid = A.id := by rw [haid_tr p] at hid'; exact hid'
              have hidx_eq : p.idx = j + 1 := by
                by_cases hp1 : p.idx = pre.length + 1
                · simp [hnc, hpa, hp1] at hidx'; omega
                · by_cases hp2 : pre.length + 1 < p.idx <;> (simp [hnc, hpa, hp1, hp2] at hidx'; omega)
              rw [hidx_tr p]; exact hA_j.1 w hw p hp hnc hpa hidx_eq
            | _ => dsimp only; rw [hfj, hgj]; exact hA_j
      · simp only [beq_false_of_ne hCa, Bool.false_eq_true, ↓reduceIte]
        rw [show bag.dupSharedBorrow A.id pre.length = bag' from rfl]
        obtain ⟨hnoPark_b, hl1_b, hl2_b, hloop⟩ := hf.2.2.1 C hC
        refine ⟨hnoPark_b, hl1_b, hl2_b, fun idx e he => ?_⟩
        have h0 := hloop idx e he
        cases e with
        | borrowShr ℓ_in _ =>
          dsimp only; rw [hpark_ne_eq hCa idx]; refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, h0.2⟩
          simp only [bag', CallShrWandsBag.dupSharedBorrow, List.mem_map] at hw'
          rcases hw' with ⟨w, hw, rfl⟩; simp only [List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
          have hnc : p.isCancelled = false := by cases hc : p.isCancelled; rfl; simp [hc] at hnc'
          have hne_a : (p.aid == A.id) = false := beq_false_of_ne fun h =>
            hCa (by rw [haid_tr p] at hid'; exact hid'.symm.trans h)
          simp only [hnc, hne_a, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hid' hidx' ⊢
          exact h0.1 w hw p hp hnc hid' hidx'
        | _ => exact h0

end Phase2MergeRootHelpers

end Aeneas.IrisWP

