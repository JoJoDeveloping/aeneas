/-
  Phase-2 Sealed Public Soundness of `ReorgOneWithEnv.endAbsDag` (`M52` Part 3):
  `CharonStateInterpBody_endAbsDag_fire_withPayloads`,
  `CharonStateInterpBody_endAbsDag_fire_withExtPin`,
  `CharonStateInterpBody_endAbsDag_fire`,
  `CharonStateInterp_endAbsDag_fire_withExtPin`,
  `CharonStateInterp_endAbsDag_fire`,
  `mkEndAbsDagHandler_withExtPin`, and `mkEndAbsDagHandler_of_wit_withExtPin`
  (`Aeneas.IrisWP.ReorgSoundEndAbsDagFire`).

  Companion to `ReorgSoundEndAbsDag` (`ReorgSoundEndAbsDag_p2_stage.lean`), keeping every
  module cleanly `≤ 3,450` LoC with `0` banned tokens.
-/
import Proofs.Aeneas.IrisWP.ReorgSoundEndAbsDag

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl TraitRef VariantDecl FieldDecl)
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

attribute [local simp] Rat.zero_add Rat.add_zero

/-! ## Section 4: Public `CharonStateInterp{Body,}_endAbsDag_fire*` & `mkEndAbsDagHandler*` -/

section EndAbsDagPublicFire

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Any resolved `.slice e_sl` reports `isUnsizedTarget env (.slice e_sl) = true`
    (zero pattern-equality assumption required). -/
theorem ed_isUnsizedTarget_of_slice
    {env : HiTypeEnv T GF Eff pc} {H : HiTyRel T GF Eff pc} {e_sl : SymTy}
    (hres : env.resolve? (.slice e_sl) = some H) :
    isUnsizedTarget env (.slice e_sl) = true := by
  have hres_sl : resolveSymHiTyRel? env (.slice e_sl) = some H := hres
  rw [resolveSymHiTyRel?.eq_def] at hres_sl
  dsimp only at hres_sl
  cases hre : resolveSymHiTyRel? env e_sl with
  | none => rw [hre] at hres_sl; cases hres_sl
  | some H_elem =>
    rw [hre] at hres_sl; dsimp only at hres_sl
    split at hres_sl
    · rename_i hsz
      injection hres_sl with hHeq
      subst hHeq
      have huns : (sliceHiTyRel H_elem hsz).semInterp.resolvedTy.pointee.layout.isSized = false :=
        (sliceSemBridge_direct pc H_elem.semInterp hsz H_elem.zeroShareSteps).slice_unsized
      have hsem : env.resolveSem? (.slice e_sl) = some (sliceHiTyRel H_elem hsz).semInterp := by
        unfold HiTypeEnv.resolveSem?; rw [hres]; rfl
      unfold isUnsizedTarget; simp [hsem, huns]
    · cases hres_sl

/-- Discharges `EndAbsDagSideCond.flatMutResolve` directly from `EndableFlatMutResolvable`
    on `Ω`, using `ed_release_outSyms_in_A_and_cover` (`[P1-B109-1, 2]` + Batch 115, `0` `hres_pat`). -/
theorem endAbsDag_flatMutResolve_of_endable
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hendable : ∀ A₀ ∈ Ω.abs, A₀.canEnd = true →
      ∀ ℓ v ty, .borrowMut ℓ v ∈ A₀.entries → v.absBorrowMutPointeeTy? = some ty →
      ty.hasBorrows = false → Nonempty (sc.ctx.carrier ty) →
      (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? ty = some H) ∧
      ((∃ e_sl, ovsStripPatternsCore ty = .slice e_sl) → isUnsizedTarget sc.env ty = true)) :
    ∀ os ∈ outSyms, os.2.2.hasBorrows = false → Nonempty (sc.ctx.carrier os.2.2) →
      (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? os.2.2 = some H) ∧
      ((∃ e_sl, ovsStripPatternsCore os.2.2 = .slice e_sl) → isUnsizedTarget sc.env os.2.2 = true) := by
  intro os hos hfb hne
  have hA_mem : A ∈ Ω.abs := dagEnd_findAbs?_mem hA
  have hcan : A.canEnd = true := ((RegionAbs.canEndNow_iff A).mp hcanEnd).1
  obtain ⟨v₀, hbm, hpt⟩ := (ed_release_outSyms_in_A_and_cover hrel).1 os hos
  exact hendable A hA_mem hcan os.1 v₀ os.2.2 hbm hpt hfb hne

private theorem dag_filt_borShr_sum_eq (xs : List (AbsProjEntry × AbsEntryFrac))
    (g : AbsProjEntry × AbsEntryFrac → Rat)
    (hg : ∀ p ∈ xs, (match p.1 with | .borrowShr _ _ => true | _ => false) = false → g p = 0) :
    (xs.map g).sum = ((xs.filter fun p => match p.1 with | .borrowShr _ _ => true | _ => false).map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hh : (match x.1 with | .borrowShr _ _ => true | _ => false)
    · simp [hh, hg x (.head _) hh, ih (fun p hp => hg p (.tail _ hp)), Rat.zero_add]
    · simp [hh, ih (fun p hp => hg p (.tail _ hp))]

private theorem dag_pbSum_nonneg (krate : Crate) (Γ_symB : SymBValEnv) (es : List AbsProjEntry)
    (L₀ : LLBC.Loan → LLBC.Loan) (ℓ₀ : LLBC.Loan) :
    0 ≤ absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ₀ es := by
  unfold absProjBorrowsShrFracSum
  refine os_rat_sum_nonneg _ _ fun e _ => ?_
  cases e with
  | projBorrows σ _ R =>
    dsimp only; cases Γ_symB.get? σ with
    | none => exact Rat.le_refl
    | some entry =>
      exact Rat.add_nonneg (typedValShrFracSum_nonneg krate L₀ R ℓ₀ _ _ _)
        (symBInnerFracSum_nonneg krate L₀ R ℓ₀ entry)
  | _ => exact Rat.le_refl

private theorem dag_ledger_host_and_snap_disj
    {Ω Ω_mid Ω_fin : SymState} {aid : AbsId} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {newAnons : List (LLBC.Unnamed × EdAnonKind)}
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) es outSyms projLinks Ω_mid)
    (hloc_fin : Ω_fin.locals = Ω.locals)
    (hperm_na : Ω_fin.anons.toList.Perm (newAnons.map (fun p => (p.1, p.2.val)) ++ Ω.anons.toList)) :
    (∀ ℓ_r snap, (∃ h : SymHole, h.read? Ω = some (.loanShr ℓ_r snap)) →
      ∃ h' : SymHole, h'.read? Ω_fin = some (.loanShr ℓ_r snap)) ∧
    (∀ ℓ_r, SymHoleHostedLoanShr Ω_fin ℓ_r → SymHoleHostedLoanShr Ω ℓ_r) ∧
    (∀ snap, (∃ ℓ_r, ∃ h : SymHole, h.read? Ω = some (.loanShr ℓ_r snap)) →
      ∀ σ, snap.containsSym σ = true → ∀ p ∈ outSyms, p.2.1 ≠ σ) := by
  refine ⟨fun ℓ_r snap ⟨h, hr⟩ => ?_, fun ℓ_r ⟨h, sn, hr⟩ => ?_, fun snap ⟨ℓ_r, h, hr⟩ σ hcs p hp => ?_⟩
  · cases h with
    | localHole x C => exact ⟨.localHole x C, by simpa [SymHole.read?, SymState.getLocal?, hloc_fin] using hr⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      have hu' : Ω_fin.getAnon? u = some _ := (Ω_fin.getAnon?_eq_some_iff_mem_toList u _).mpr
        (hperm_na.symm.subset (List.mem_append_right _ ((Ω.getAnon?_eq_some_iff_mem_toList u _).mp hu)))
      exact ⟨.anonHole u C, by simpa [SymHole.read?, hu'] using hr⟩
  · cases h with
    | localHole x C => exact ⟨.localHole x C, sn, by simpa [SymHole.read?, SymState.getLocal?, ← hloc_fin] using hr⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hr; cases hu : Ω_fin.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      rcases List.mem_append.mp (hperm_na.subset ((Ω_fin.getAnon?_eq_some_iff_mem_toList u _).mp hu)) with hna | hold
      · rcases List.mem_map.mp hna with ⟨⟨_, k₀⟩, _, heq⟩; cases heq
        have hc : k₀.val.containsLoanShr ℓ_r = true := by
          rw [← mem_shrLoansInVal_iff, SymValCtx.extract?_eq_some_iff.mp hr, mem_shrLoansInVal_plug]
          exact Or.inr (by rw [mem_shrLoansInVal_iff]; simp [SymVal.containsLoanShr])
        cases k₀ with
        | borShr _ _ => simp [EdAnonKind.val, SymVal.containsLoanShr] at hc
        | borMut _ _ ty₀ => dsimp only [EdAnonKind.val, SymVal.mkSym, SymVal.containsLoanShr] at hc; split at hc <;> simp [SymVal.containsLoanShr] at hc
      · exact ⟨.anonHole u C, sn, by simpa [SymHole.read?, (Ω.getAnon?_eq_some_iff_mem_toList u _).mpr hold] using hr⟩
  · cases h with
    | localHole x C =>
      simp only [SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
      rename_i sl; cases sl <;> simp only at hr <;> try contradiction
      rename_i v
      have hcv : v.containsSym σ = true := by
        rw [← mem_symsInVal_iff, SymValCtx.extract?_eq_some_iff.mp hr, mem_symsInVal_plug]
        exact Or.inr (by rw [mem_symsInVal_iff]; simp [SymVal.containsSym, hcs])
      exact ed_release_outSyms_disj_local hrel (by simpa [SymState.removeAbs, SymState.getLocal?] using hx) hcv p hp
    | anonHole u C =>
      simp only [SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      rename_i v
      have hcv : v.containsSym σ = true := by
        rw [← mem_symsInVal_iff, SymValCtx.extract?_eq_some_iff.mp hr, mem_symsInVal_plug]
        exact Or.inr (by rw [mem_symsInVal_iff]; simp [SymVal.containsSym, hcs])
      exact ed_release_outSyms_disj_anon hrel hu hcv p hp

/-- Core Phase-2 `CharonStateInterpBody` soundness for DAG abstraction ending
    (`ReorgOneWithEnv.endAbsDag`), parameterized directly by wire/origin disjointness
    and `wit`-extracted state invariants (`StateWF`, `SymEnvCoherence`, `CharonWireCoherent`, `extPin`),
    exposing key `wit'` identities. -/
theorem CharonStateInterpBody_endAbsDag_fire_withWire
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {TermPost : TerminationInfo → IProp GF}
    {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hflatRes :
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      ∀ os ∈ outSyms, os.2.2.hasBorrows = false → Nonempty (sc.ctx.carrier os.2.2) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? os.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore os.2.2 = .slice e_sl) → isUnsizedTarget sc.env os.2.2 = true))
    (hnoImmutWire :
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω
        wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
      EdgeResCtxWF Ω wit.ectx →
      CharonWireCoherent Ω env_exec.innerOrigin wit.ectx →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      ∀ C ∈ Ω.abs, aid ∈ C.parents →
        ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
        ∀ r ∈ C.regions, r ≠ .erased → os.2.2.containsRegion r = true →
        os.2.2.giveBackSlotTy? [r] = none →
        ∀ τ', (env_exec.innerOrigin os.1, r, τ') ∉ wit.ectx.innerIn C.id)
    (hnoCoParentOriginColl :
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω
        wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
      EdgeResCtxWF Ω wit.ectx →
      CharonWireCoherent Ω env_exec.innerOrigin wit.ectx →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      ∀ C ∈ Ω.abs, aid ∈ C.parents →
        ∀ P ∈ Ω.abs, P.id ∈ C.parents → P.id ≠ aid → P.canEnd = true →
        ∀ ℓ v₀ ty₀, .borrowMut ℓ v₀ ∈ P.entries →
        v₀.absBorrowMutPointeeTy? = some ty₀ → ty₀.hasBorrows = true →
        ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
        ∀ r ∈ C.regions, r ≠ .erased → os.2.2.containsRegion r = true →
        (ty₀.giveBackSlotTy? [r]).isSome = true →
        env_exec.innerOrigin ℓ ≠ env_exec.innerOrigin os.1)
    (hnested :
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω
        wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
      ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L →
      EdgeResCtxWF Ω wit.ectx →
      CharonWireCoherent Ω env_exec.innerOrigin wit.ectx →
      AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms →
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      EndAbsDagNestedOutHook sc γt wit.L wit.S wit.slotRes wit.U
        (Ω_mid.removeParentAll aid) outSyms wit.extShrLoans)
    (hfresh_retired_syms : ∀ p ∈ outSyms,
      ∀ σ₀ e, wit.Γ_symB.get? σ₀ = some e →
        e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀)
    (hcompl_disj : ∀ p ∈ outSyms, p.2.2.hasBorrows = true → p.2.1 ∉ wit.complSyms)
    (hextPin_pres : ∀ (slotRes' : SlotResMap sc.ctx GF) (edges' : List (HandoffEdge sc.ctx GF))
      (ectx' : EdgeResCtx sc.ctx GF) (F_abs' : AbsId → List AbsEntryFrac),
      let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
      let Ω_fin := Ω_mid.removeParentAll aid
      StateWF krate sc.opaqueAdts sc.ext Ω →
      (∀ id, wit.shrReqs id = []) →
      slotRes' = dagEnd_slotRes' wit.slotRes env_exec.innerOrigin outSyms →
      edges' = wit.edges.filter (fun e => e.prodId != aid) →
      ectx' = dagEnd_ectx' wit.ectx aid childIds env_exec.innerOrigin outSyms →
      (∀ B ∈ Ω_fin.abs, B.entries.length = (F_abs' B.id).length) →
      (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
          (B₀.entries.zip (wit.F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
      (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
          (B₀.entries.zip (wit.F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
      (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
          p ∈ B₀.entries.zip (wit.F_abs B₀.id) ∨ p.2 = .none) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω_fin wit.L wit.S slotRes' wit.U edges' ectx' F_abs' wit.shrReqs wit.extShrRetired) :
    let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
    let Ω_fin := Ω_mid.removeParentAll aid
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (execEndAbsBack sc.ctx aid outSyms projLinks childIds env_exec) Ψ -∗
    |={⊤}=> ∃ (env' : SymExecEnv sc.ctx) (wit' : CharonStateWit sc γt Ω_fin env'),
      ⌜wit'.L = wit.L ∧ wit'.S = wit.S ∧
        wit'.slotRes = dagEnd_slotRes' wit.slotRes env_exec.innerOrigin outSyms ∧
        wit'.ectx = dagEnd_ectx' wit.ectx aid childIds env_exec.innerOrigin outSyms ∧
        wit'.edges = wit.edges.filter (fun e => e.prodId != aid)⌝ ∗
      NaPool γt (↑unsyncN) ∗
      CharonStateInterpBody sc γt γf fr Ω_fin env' wit' extPin ∗
      Ψ env' := by
  intro childIds Ω_fin
  iintro Hbody Hpool Hwp
  iunfold CharonStateInterpBody at Hbody
  icases Hbody with ⟨%hwf, %hcoh, %hinj,
    %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have hAid : A.id = aid := dagEnd_findAbs?_id hA
  have hA_mem : A ∈ Ω.abs := dagEnd_findAbs?_mem hA
  have hcan := (RegionAbs.canEndNow_iff A).mp hcanEnd
  have hnl : ∀ e ∈ A.entries, e.isActiveLoan = false := (RegionAbs.hasNoLoans_iff A).mp hcan.2.1
  have hnoLoan : ∀ ℓ snap, .loanShr ℓ snap ∉ A.entries := fun ℓ snap hm =>
    absurd (hnl _ hm) (by simp [AbsProjEntry.isActiveLoan])
  have ⟨hloc_eq, hst_eq⟩ := ed_release_locals_staticLoans_eq hrel
  have hloc_fin : Ω_fin.locals = Ω.locals := hloc_eq
  have hst_fin : Ω_fin.staticLoans = Ω.staticLoans := hst_eq
  obtain ⟨_, _, han, _, _⟩ := ed_release_entries_rel hrel
  obtain ⟨newAnons, hnd_na, hnone_na0, hperm_na0, hmem_na, hfm_na, hfilt_shr⟩ :=
    ed_release_borShr_filterMap hrel
  have hnone_na : ∀ p ∈ newAnons, Ω.getAnon? p.1 = none := hnone_na0
  have hperm_na : Ω_fin.anons.toList.Perm (newAnons.map (fun p => (p.1, p.2.val)) ++ Ω.anons.toList) := hperm_na0
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω_fin :=
    hwf.reorgOne (.endAbsDag hA huniq hcanEnd hrel.to_release)
  have htail := endAbsDag_releaseSymsTailFresh hwf hA hcanEnd hrel
  have hnd_syms := endAbsDag_outSyms_nodup hrel
  have hnoInWires : wit.ectx.inWiresOf aid = [] :=
    hAid ▸ hwire.inWiresOf_nil_of_canEnd_parents_nil hA_mem hcan.1 hcan.2.2
  have hpar_nd := endAbsDag_parents_nodup hwf
  have hdisj_outSyms := endAbsDag_disjOutSyms_of_wire hwf.partialWF hA hcanEnd hrel hwire
  icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF_len, Hdag⟩
  ihave Hdag_wf : (⌜EdgeResCtxWF Ω wit.ectx⌝ ∗ InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec) $$ [Hdag]
  · unfold InterpAbsDag; icases Hdag with ⟨%hh, Hrest⟩
    isplitr; { ipureintro; exact hh.1 }; isplitr; { ipureintro; exact hh }; iexact Hrest
  icases Hdag_wf with ⟨%hwf_c, Hdag⟩
  have hinner_routed_perm := endAbsDag_innerRoutedPerm_of_noImmutWire hwf.partialWF hA hcanEnd hrel hwf_c hwire
    (hnoImmutWire hwf hcoh hwf_c hwire hextPin)
  have hF_rem : ∀ B₀ ∈ (Ω.removeAbs aid).abs, B₀.entries.length = (wit.F_abs B₀.id).length :=
    fun B₀ hB₀ => hF_len B₀ (List.mem_filter.mp hB₀).1
  -- Step 1: Fire `InterpAbsDag_endAbsDag_fire`
  imod (InterpAbsDag_endAbsDag_fire hA huniq hcanEnd hrel htail hnd_syms hnoInWires
      (endAbsDag_rem_regions_nodup hwf) (endAbsDag_projKeyDisj hwf) hpar_nd
      hdisj_outSyms hinner_routed_perm) $$ Hdag Hpool Hwp with
    ⟨%Γ', %env', %slotRes', %ectx', %edges', %F_abs',
     %⟨henv_vals, hstat_Γ, henv_io, henv_uo, hectx_eq, hsr'_eq, hedges_eq, hΓ'_other, hid_map,
       hF'_len, hzip_non, hzip_shr, hzip_act, hsr'_pres, hnoSym_fin⟩,
     Hpool', Hdag', HoutSyms, Hψ⟩
  have hsr_loan : ∀ ℓ τ a, wit.slotRes (.loan ℓ) τ a = slotRes' (.loan ℓ) τ a := fun ℓ τ a => by
    rw [hsr'_eq]; rfl
  have hpay_sr : ∀ ℓ τ a_l1,
      LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U (.loan ℓ) τ a_l1 ⊢@{IProp GF}
        LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ) τ a_l1 := by
    intro ℓ τ a_l1; unfold LoanMutSlotPayload; dsimp only; split; { exact .rfl }; rw [hsr_loan]
  -- Step 2: Split `HoutSyms` into flat + nested, resolve flat `outSyms`, fire `hnested`, & recombine `outSyms`
  let flatSyms := outSyms.filter (fun p => !p.2.2.hasBorrows)
  let nestedSyms := outSyms.filter (·.2.2.hasBorrows)
  have hnd_flat : (flatSyms.map (fun p => p.2.1)).Nodup := hnd_syms.sublist (List.filter_sublist.map _)
  ihave Hout_perm := (BigSepL.bigSepL_perm (PROP := IProp GF) (dag_perm_filter (fun p : LLBC.Loan × SymId × SymTy => !p.2.2.hasBorrows) outSyms)).1 $$ HoutSyms
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hout_perm with
    ⟨Hout_flat0, Hout_nested0⟩
  have hflat_sr :
      ([∗list] p ∈ flatSyms, ∃ a_l1 : sc.ctx.carrier p.2.2,
        ⌜Γ' p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel sc.env sc.ctx sc.bridge p.2.2 a_l1⌝ ∗
        LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U (.loan p.1) p.2.2 a_l1) ⊢@{IProp GF}
      ([∗list] p ∈ flatSyms, ∃ a_l1 : sc.ctx.carrier p.2.2,
        ⌜Γ' p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel sc.env sc.ctx sc.bridge p.2.2 a_l1⌝ ∗
        LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan p.1) p.2.2 a_l1) := by
    apply BigSepL.bigSepL_mono; intro _ p _; iintro ⟨%a_l1, %hm, Hp⟩
    iexists a_l1; isplitr; { ipureintro; exact hm }
    iapply hpay_sr; iexact Hp
  ihave Hout_flat := hflat_sr $$ Hout_flat0
  have hres_flat : ∀ p ∈ flatSyms, Nonempty (sc.ctx.carrier p.2.2) →
      (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? p.2.2 = some H) ∧
      ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget sc.env p.2.2 = true) := fun p hp hne =>
    let hmf := List.mem_filter.mp hp
    hflatRes hwf hextPin p hmf.1 (by simpa using hmf.2) hne
  icases dag_extract_flat_outSyms_hi sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U Γ'
      flatSyms wit.Γ hnd_flat hres_flat $$ Hout_flat with ⟨%Γ_fin, %⟨hΓ_fin_other, hΓ_fin_flat⟩, Hflat_hi⟩
  have hflat_hb : ∀ p ∈ flatSyms, p.2.2.hasBorrows = false := fun p hp => by
    simpa using (List.mem_filter.mp hp).2
  have hbr_flat : ∀ p ∈ flatSyms, ∃ a_l1 : sc.ctx.carrier p.2.2,
      env'.vals p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel sc.env sc.ctx sc.bridge p.2.2 a_l1 :=
    fun p hp => let ⟨_, _, _, a_l1, _, hg, _, hbr⟩ := hΓ_fin_flat p hp; ⟨a_l1, by rw [henv_vals]; exact hg, hbr⟩
  ihave Hflat_vals0 := dag_finalize_flat_outSyms_ownVal sc wit.L Γ_fin wit.Γ_symB wit.S γt wit.slotRes wit.U
    Ω_fin env' wit.placePin flatSyms hflat_hb hres_flat hbr_flat $$ Hflat_hi
  have hnest_filt : (outSyms.filter fun p => !(!p.2.2.hasBorrows)) = nestedSyms :=
    List.filter_congr fun p _ => by simp
  irevert Hout_nested0; rw [hnest_filt]; iintro Hout_nested0
  have hnest_sr :
      ([∗list] p ∈ nestedSyms, ∃ a_l1 : sc.ctx.carrier p.2.2,
        ⌜Γ' p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel sc.env sc.ctx sc.bridge p.2.2 a_l1⌝ ∗
        LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U (.loan p.1) p.2.2 a_l1) ⊢@{IProp GF}
      ([∗list] p ∈ nestedSyms, ∃ a_l1 : sc.ctx.carrier p.2.2,
        ⌜env'.vals p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel sc.env sc.ctx sc.bridge p.2.2 a_l1⌝ ∗
        LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan p.1) p.2.2 a_l1) := by
    apply BigSepL.bigSepL_mono; intro _ p _; rw [henv_vals]
    iintro ⟨%a_l1, %hm, Hp⟩; iexists a_l1; isplitr; { ipureintro; exact hm }
    iapply hpay_sr; iexact Hp
  ihave Hout_nested := hnest_sr $$ Hout_nested0
  let activeSymBLeaves : List SymId :=
    wit.Γ_symB.map.toList.flatMap fun (_, e) => symsInVal e.valSym ++ dagSymsInInner e.inner
  let outSymIds : List SymId := outSyms.map (·.2.1)
  let avoidSyms : List SymId := Ω.allSyms ++ activeSymBLeaves ++ outSymIds
  let valsB_base : SymValEnv sc.ctx :=
    { sym := fun s τ => if outSyms.any (fun p => p.2.1 == s) then Γ' s τ else wit.vals_symB s τ
      stat := wit.vals_symB.stat }
  imod (hnested hwf hcoh hinj hwf_c hwire hpin_all huns hextPin
      Γ_fin wit.Γ_symB env' valsB_base wit.placePin avoidSyms wit.complSyms
      (fun p hp => let hm := List.mem_filter.mp hp; hcompl_disj p hm.1 hm.2)) $$ Hout_nested Hcomp with
    ⟨%Γ_ext, %Γ_symB_ext, %valsB_ext, %llbc_nested, %nestedApp?, %complSyms',
     %⟨hΓ_avoid, hvalsB_avoid, hvalsB_stat, hΓ_symB_off, hcompl_sub, hnested_spec, hcomp_phys, hcomp_sym⟩,
     Hnest_anon0, Hnest_tok, Hcomp'⟩
  have hΓ_fin_other' : ∀ σ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ_fin.get? σ = wit.Γ.get? σ := fun σ hne =>
    hΓ_fin_other σ fun p hp heq => hne p (List.mem_filter.mp hp).1 heq
  have hΓ_ext_orig : ∀ s ∈ Ω.allSyms, (∀ p ∈ outSyms, p.2.1 ≠ s) → Γ_ext.get? s = wit.Γ.get? s := fun s hs hne =>
    (hΓ_avoid s (List.mem_append_left _ (List.mem_append_left _ hs))).trans (hΓ_fin_other' s hne)
  have hΓ_ext_leaf : ∀ σ e, Ω.containsSymB σ → wit.Γ_symB.get? σ = some e →
      ∀ s, (e.valSym.containsSym s = true ∨ e.inner.containsPlainSym s = true) →
        Γ_ext.get? s = Γ_fin.get? s ∧ valsB_ext s = valsB_base s := by
    intro σ e _ hg s hs
    have hmem_l := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hg
    have hm_av : s ∈ avoidSyms := by
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(σ, e), hmem_l, ?_⟩))
      exact hs.elim (fun hv => List.mem_append_left _ ((mem_symsInVal_iff s e.valSym).mpr hv))
        (fun hi => List.mem_append_right _ (dag_mem_symsInInner_of_containsPlainSym hi))
    exact ⟨hΓ_avoid s hm_av, hvalsB_avoid s hm_av⟩
  have hflat_vals_ext :
      ([∗list] p ∈ flatSyms, ∃ v_mut : LLBCVal,
        OwnValLoanFrac sc.env wit.L Γ_fin wit.Γ_symB wit.S γt BorShrFracMap.empty
          (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut ∗
        AnonValMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
          Ω_fin env' wit.placePin (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut) ⊢@{IProp GF}
      ([∗list] p ∈ flatSyms, ∃ v_mut : LLBCVal,
        OwnValLoanFrac sc.env wit.L Γ_ext Γ_symB_ext wit.S γt BorShrFracMap.empty
          (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut ∗
        dagNewAnonPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
          Ω_fin env' wit.placePin (if p.2.2.hasBorrows then nestedApp? p.1 else none)
          (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut) := by
    apply BigSepL.bigSepL_mono; intro _ ⟨ℓ, σ, ty⟩ hm
    have hp := List.mem_of_getElem? hm
    have hnb := hflat_hb (ℓ, σ, ty) hp
    have hmk : SymVal.mkSym σ ty = .sym σ ty := by simp [SymVal.mkSym, hnb]
    iintro ⟨%v_mut, Hfrac, Hanon⟩; iexists v_mut; isplitl [Hfrac]
    · rw [hmk]
      have hΓ_sym : ∀ s, (SymVal.borrowMut ℓ (.sym σ ty)).containsSym s = true → Γ_fin.get? s = Γ_ext.get? s := fun s hs => by
        simp only [SymVal.containsSym, beq_iff_eq] at hs; subst hs
        exact (hΓ_avoid _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun q => q.2.1) (List.mem_filter.mp hp).1))).symm
      iapply (OwnValLoanFrac_congr_ctx sc.env γt (fun _ _ => rfl) hΓ_sym
        (fun _ hs => by simp [SymVal.containsSymB] at hs) (fun _ _ hs _ => by simp [SymVal.containsSymB] at hs)
        (fun _ _ => rfl) (fun _ _ => rfl)).1
      iexact Hfrac
    · simp only [hnb, Bool.false_eq_true, ↓reduceIte, dagNewAnonPayload]; iexact Hanon
  ihave Hflat_vals := hflat_vals_ext $$ Hflat_vals0
  have hnest_vals_ext :
      ([∗list] p ∈ nestedSyms,
        match nestedApp? p.1 with
        | none => AnonValMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
            Ω_fin env' wit.placePin (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) (llbc_nested p.1)
        | some t_u => ⌜SymTyAppCompat sc.env (.ref .erased p.2.2 .Mut) t_u⌝ ∗
            ownValNoAddrAppOpt sc.env.hκ.toInstCtx γt t_u (llbc_nested p.1)) ∗
      ([∗list] p ∈ nestedSyms,
        OwnValLoanFrac sc.env wit.L Γ_ext Γ_symB_ext wit.S γt BorShrFracMap.empty
          (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) (llbc_nested p.1)) ⊢@{IProp GF}
      ([∗list] p ∈ nestedSyms, ∃ v_mut : LLBCVal,
        OwnValLoanFrac sc.env wit.L Γ_ext Γ_symB_ext wit.S γt BorShrFracMap.empty
          (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut ∗
        dagNewAnonPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
          Ω_fin env' wit.placePin (if p.2.2.hasBorrows then nestedApp? p.1 else none)
          (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut) := by
    iintro ⟨Ha, Hf⟩
    ihave Hboth := (dagEnd_bigSepL_sep nestedSyms
      (fun p => OwnValLoanFrac sc.env wit.L Γ_ext Γ_symB_ext wit.S γt BorShrFracMap.empty
        (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) (llbc_nested p.1))
      (fun p => match nestedApp? p.1 with
        | none => AnonValMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
            Ω_fin env' wit.placePin (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) (llbc_nested p.1)
        | some t_u => iprop(⌜SymTyAppCompat sc.env (.ref .erased p.2.2 .Mut) t_u⌝ ∗
            ownValNoAddrAppOpt sc.env.hκ.toInstCtx γt t_u (llbc_nested p.1)))).1 $$ [Hf Ha]
    · iframe Hf Ha
    iapply (BigSepL.bigSepL_mono fun {_} {p} hm => ?_) $$ Hboth
    have htb : p.2.2.hasBorrows = true := (List.mem_filter.mp (List.mem_of_getElem? hm)).2
    iintro ⟨Hf1, Ha1⟩; iexists llbc_nested p.1; isplitl [Hf1]; { iexact Hf1 }
    simp only [htb, ↓reduceIte, dagNewAnonPayload]; iexact Ha1
  ihave Hnest_vals := hnest_vals_ext $$ [Hnest_anon0 Hnest_tok]
  · iframe Hnest_anon0 Hnest_tok
  ihave Hout_vals :
      ([∗list] p ∈ outSyms, ∃ v_mut : LLBCVal,
        OwnValLoanFrac sc.env wit.L Γ_ext Γ_symB_ext wit.S γt BorShrFracMap.empty
          (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut ∗
        dagNewAnonPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
          Ω_fin env' wit.placePin (if p.2.2.hasBorrows then nestedApp? p.1 else none)
          (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut) $$
      [Hflat_vals Hnest_vals]
  · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) (dag_perm_filter (fun p : LLBC.Loan × SymId × SymTy => !p.2.2.hasBorrows) outSyms)).2
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    rw [hnest_filt]; iframe Hflat_vals Hnest_vals
  -- Step 3: Check `AllShrRefLoansPinned` on `(Ω_fin, Γ_symB_ext, complSyms')`, then unpark `bag_u` & remap `F_abs_free'`
  have hpin_all_mid : AllShrRefLoansPinned Ω_fin Γ_symB_ext wit.S wit.L (wit.ledger.entries.map (·.snap)) complSyms' :=
    endAbsDag_allShrRefLoansPinned hA hrel
      (fun σ hne => hΓ_symB_off σ fun p hp => hne p (List.mem_filter.mp hp).1 (List.mem_filter.mp hp).2)
      (fun p hp htb hc => hcompl_disj p hp htb (hcompl_sub p.2.1 hc))
      (fun os hos htb e hg =>
        let ⟨e', _, hg', _, _, _, _, _, hpn, _⟩ := hnested_spec os (List.mem_filter.mpr ⟨hos, htb⟩)
        have heq : e = e' := by rw [hg'] at hg; cases hg; rfl
        heq ▸ ⟨fun ℓ hl => hpn ℓ (Or.inl hl), fun ℓ hl => hpn ℓ (Or.inr hl)⟩)
      rfl ⟨hpin_all.1, hpin_all.2.1, hpin_all.2.2.1,
        fun σ e hc hg => hpin_all.2.2.2.1 σ e (hc.elim Or.inl fun h => Or.inr (hcompl_sub σ h)) hg,
        hpin_all.2.2.2.2⟩
  have hΓB_free : ∀ σ, wit.Γ_symB_free.get? σ = wit.Γ_symB.get? σ := fun σ =>
    (hsymBFree.2.2 σ).1 fun _ h => by rw [hsymBFree.1] at h; cases h
  ihave HshrDag_sb := (InterpAbsShrDagEager_congr_ctx wit.Γ wit.Γ wit.Γ_symB_free wit.Γ_symB wit.S wit.S
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ σ _ => hΓB_free σ)
    (fun _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
    (fun _ _ _ _ _ _ => rfl)).1 $$ HshrDag
  imod (wit.callShrBag.unparkAbs_of_noLoanShr hA huniq hnoLoan hfAbsFree) $$ [Hbag Hpool'] with
    ⟨%bag_u, %parkedAct, %⟨hsp_u, hadd_u, hsub_u, hno_aid_u, hno_park_u, hp_ok, hp_sum, hcanc_u, hcoh_u, hrel_u⟩, Hpool_u, Hbag_u, Hact⟩
  · iframe Hbag Hpool'
  icases (dag_interpAbsShrDagEager_removeAbs hA huniq (wit.shrReqsNil aid)) $$ HshrDag_sb with ⟨HA_shr0, HshrDag_rem⟩
  ihave HA_shr_full : InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt A.entries (wit.F_abs A.id) $$ [HA_shr0 Hact]
  · iapply (OwnAbsShrEntryEager.unpark_to_entriesF hA_mem hfAbsFree
      (fun p hp => let ⟨h1, h2, h3⟩ := hp_ok p hp; ⟨h1, h2.trans hAid.symm, h3⟩) (hAid ▸ hp_sum))
    isplitr [Hact]; { rw [hAid]; iapply dag_interpAbsEntriesF_to_ownAbsShrEntryEager_nil; iexact HA_shr0 }
    iexact Hact
  have hshr_rem_eq : (fun id => if id == aid then [] else wit.shrReqs id) = (fun _ => ([] : List (LLBC.Loan × Qp))) :=
    funext fun id => by by_cases h : id == aid <;> simp only [h]; { rfl }; { exact wit.shrReqsNil id }
  let F_abs_free_u : AbsId → List AbsEntryFrac := fun id => if id == aid then wit.F_abs aid else wit.F_abs_free id
  ihave hshr_dag_u : InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (fun _ => []) F_abs_free_u (Ω.removeAbs aid) $$ [HshrDag_rem]
  · irevert HshrDag_rem; rw [hshr_rem_eq]; unfold InterpAbsShrDagEager
    iintro ⟨%hp, Hl⟩; isplitr; { ipureintro; exact hp }
    have hmono :
        ([∗list] x ∈ (Ω.removeAbs aid).abs,
          OwnAbsShrEntryEager sc.env wit.L wit.Γ wit.Γ_symB wit.S γt [] x (wit.F_abs_free x.id)) ⊢@{IProp GF}
        ([∗list] x ∈ (Ω.removeAbs aid).abs,
          OwnAbsShrEntryEager sc.env wit.L wit.Γ wit.Γ_symB wit.S γt [] x (F_abs_free_u x.id)) :=
      BigSepL.bigSepL_mono fun {_} {B} hm => by
        have hne : B.id ≠ aid := bne_iff_ne.mp (List.mem_filter.mp (List.mem_of_getElem? hm)).2
        dsimp only [F_abs_free_u]; rw [beq_false_of_ne hne]; exact .rfl
    iapply hmono; iexact Hl
  let F_abs_free' := dagFAbsFree' (Ω.removeAbs aid) Ω_fin F_abs' F_abs_free_u
  let bag_fin := dagRemapBagList (Ω.removeAbs aid) Ω_fin.abs bag_u
  icases (dag_freeFracs_and_bag_pres bag_u hwf.partialWF hA huniq hA_mem hrel hid_map hF'_len
      hzip_non hzip_shr hzip_act hno_aid_u hno_park_u hcoh_u hpin_all_mid) $$ hshr_dag_u Hbag_u with
    ⟨%⟨hsp_rb, hrel_rb, hadd_rb, hcanc_rb, hpark_pin_fin, hret_col_fin, hcoh_fin⟩, HshrDag_free', Hbag_fin⟩
  -- Step 4: Extract `A`'s `.projBorrows` pin tokens & `.borrowShr` tokens from `HA_shr_full`
  let pbSum : LLBC.Loan → Rat := fun ℓ_p => absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p A.entries
  let pbSum_sym : LLBC.Loan → Rat := fun ℓ_r => absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB id ℓ_r A.entries
  let physTargets : List LLBC.Loan := wit.ledger.entries.map (·.ℓ_phys)
  let symTargets : List LLBC.Loan := wit.absLedger.entries.map (·.ℓ_root)
  have hnd_phys : physTargets.Nodup := by
    have hinj_e : ∀ e₁ ∈ wit.ledger.entries, ∀ e₂ ∈ wit.ledger.entries, e₁.ℓ_phys = e₂.ℓ_phys → e₁ = e₂ := by
      intro e₁ he1 e₂ he2 heq
      have hreq := hinj.rootInj e₁.ℓ_root e₂.ℓ_root (Or.inl e₁.hostedShr) (Or.inl e₂.hostedShr) (e₁.hL.trans (heq.trans e₂.hL.symm))
      suffices aux : ∀ {α : Type _} (f : α → LLBC.Loan) (xs : List α), (xs.map f).Nodup →
          ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b from
        aux (·.ℓ_root) wit.ledger.entries wit.ledger.nodupRoot e₁ he1 e₂ he2 hreq
      intro α f xs; induction xs with
      | nil => intro _ _ h1 _ _; cases h1
      | cons x xs ih =>
        intro hr a h1 b h2 hreq'
        rw [List.map_cons, List.nodup_cons] at hr
        rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
        · rfl
        · exact absurd (hreq' ▸ List.mem_map_of_mem h2') hr.1
        · exact absurd (hreq'.symm ▸ List.mem_map_of_mem h1') hr.1
        · exact ih hr.2 a h1' b h2' hreq'
    dsimp only [physTargets]
    suffices aux2 : ∀ {α : Type _} (f g : α → LLBC.Loan) (xs : List α), (xs.map f).Nodup →
        (∀ e₁ ∈ xs, ∀ e₂ ∈ xs, g e₁ = g e₂ → e₁ = e₂) → (xs.map g).Nodup from
      aux2 (·.ℓ_root) (·.ℓ_phys) wit.ledger.entries wit.ledger.nodupRoot hinj_e
    intro α f g xs; induction xs with | nil => intro _ _; exact .nil | cons x xs ih =>
      intro hr hinj_xs
      rw [List.map_cons, List.nodup_cons] at hr ⊢
      refine ⟨fun hm => ?_, ih hr.2 (fun a ha b hb => hinj_xs a (.tail _ ha) b (.tail _ hb))⟩
      rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
      have hxy := hinj_xs x (.head _) y (.tail _ hy) heq.symm
      subst hxy; exact hr.1 (List.mem_map_of_mem hy)
  have hdisj_ps : ∀ ℓ_p ∈ physTargets, ∀ ℓ_s ∈ symTargets, wit.L ℓ_s ≠ ℓ_p := fun ℓ_p hp ℓ_s hs => by
    rcases List.mem_map.mp hp with ⟨e₁, _, rfl⟩
    rcases List.mem_map.mp hs with ⟨e₂, _, rfl⟩
    obtain ⟨B, hB, _, sn, hsn⟩ := e₂.hosted
    intro heq
    exact hinj.symAbsPhysDisj e₁.ℓ_root e₂.ℓ_root e₁.hostedShr ⟨B, hB, sn, hsn⟩ (e₁.hL.trans heq.symm)
  irevert HA_shr_full; rw [hAid]; iintro HA_shr_full
  icases dag_absEntries_sums_A_dag sc.env wit.L wit.Γ wit.Γ_symB wit.S γt A.entries (wit.F_abs aid) hnl
      (dag_release_clean_es hrel) $$ HA_shr_full with ⟨%hA_sums, HA_shr'⟩
  icases dag_absProjBorrows_extract_joint sc.env wit.L wit.Γ wit.Γ_symB wit.S γt physTargets symTargets
      hnd_phys wit.absLedger.nodupRoot hdisj_ps A.entries (wit.F_abs aid) $$ HA_shr' with ⟨Hpins_loc, Hpins_abs, HborShrs⟩
  -- Step 5: Allocate `newAnons` into `OwnAnonSlots`, `OwnAnonPolyVals`, & `AnonMutPayloads`
  have hborShr_congr :
      ([∗list] p ∈ (A.entries.zip (wit.F_abs aid)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
          InterpAbsEntryF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt p.1 p.2) ⊢@{IProp GF}
      ([∗list] p ∈ (A.entries.zip (wit.F_abs aid)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
          InterpAbsEntryF sc.env wit.L Γ_ext Γ_symB_ext wit.S γt p.1 p.2) := by
    apply BigSepL.bigSepL_mono; intro _ ⟨e, f⟩ hm
    have hmf := (List.mem_filter.mp (List.mem_of_getElem? hm)).2
    cases e <;> simp at hmf ⊢; exact .rfl
  ihave HborShrs' :
      ([∗list] p ∈ (A.entries.zip (wit.F_abs aid)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
          InterpAbsEntryF sc.env wit.L Γ_ext Γ_symB_ext wit.S γt p.1 p.2) $$ [HborShrs]
  · iclear Hsglob Hbdp Hlb; istop; exact hborShr_congr
  have hzip_sp : ∀ p ∈ (A.entries.zip (wit.F_abs aid)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
      ∃ ℓ ty, p.1 = .borrowShr ℓ ty := fun ⟨e, _⟩ hp => by
    have hm := (List.mem_filter.mp hp).2; cases e <;> simp at hm; exact ⟨_, _, rfl⟩
  have hzip_np : ∀ p ∈ (A.entries.zip (wit.F_abs aid)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
      p.2 ≠ .parked := fun ⟨_, f⟩ hp =>
    (hAid ▸ (hfAbsFree.2.2.1 A hA_mem).1) f (List.of_mem_zip (List.mem_filter.mp hp).1).2
  have hzip_fm :
      newAnons.filterMap (fun p => match p.2 with | .borShr ℓ ty => some (ℓ, ty) | .borMut _ _ _ => none) =
      ((A.entries.zip (wit.F_abs aid)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false)).filterMap
        (fun p => match p.1 with | .borrowShr ℓ ty => some (ℓ, ty) | _ => none) := by
    refine hfilt_shr.trans ?_
    have aux : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac), es.length = fs.length →
        es.filterMap (fun e => match e with | .borrowShr ℓ ty => some (ℓ, ty) | _ => none) =
        ((es.zip fs).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false)).filterMap
          (fun p => match p.1 with | .borrowShr ℓ ty => some (ℓ, ty) | _ => none) := fun es => by
      induction es with | nil => intro _ _; simp | cons e es ih =>
        intro fs hl; cases fs with | nil => simp at hl | cons f fs =>
          simp only [List.length_cons, Nat.succ.injEq] at hl; cases e <;> simp [List.zip_cons_cons, ih fs hl]
    exact aux A.entries (wit.F_abs aid) (hAid ▸ hF_len A hA_mem)
  icases dag_newAnons_interp_and_sums_aux (nestedApp? := nestedApp?) newAnons _ outSyms hnd_na hzip_sp hzip_np hfm_na hzip_fm
      $$ HborShrs' Hout_vals with ⟨%F_na, %llbc_na, %⟨hna_shr_sum, hna_zero⟩, Hna_vals⟩
  icases (dagEnd_bigSepL_sep newAnons _ _).2 $$ Hna_vals with ⟨Hna_toks, Hna_pays⟩
  have hΓ_an : ∀ u v, Ω.getAnon? u = some v → ∀ σ, v.containsSym σ = true → wit.Γ.get? σ = Γ_ext.get? σ :=
    fun u v hu σ hs => (hΓ_ext_orig σ ((mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inl ⟨u, v, hu, hs⟩)))
      (ed_release_outSyms_disj_anon hrel hu hs)).symm
  have hΓ_symB_an : ∀ u v, Ω.getAnon? u = some v → ∀ σ, v.containsSymB σ = true → wit.Γ_symB.get? σ = Γ_symB_ext.get? σ :=
    fun u v hu σ hs => (hΓ_symB_off σ fun p hp heq =>
      ed_release_outSyms_disj_anon hrel hu (os_val_containsSym_of_containsSymB v hs) p (List.mem_filter.mp hp).1 heq).symm
  have hSymB_ext_an : ∀ u v, Ω.getAnon? u = some v → ∀ σ entry, v.containsSymB σ = true → wit.Γ_symB.get? σ = some entry →
      (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) → wit.L ℓ = wit.L ℓ) ∧
      (∀ σ', (entry.valSym.containsSym σ' = true ∨ entry.inner.containsPlainSym σ' = true) → wit.Γ.get? σ' = Γ_ext.get? σ') ∧
      (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true ∨
          entry.inner.containsLoanShr ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) → wit.S.get? (wit.L ℓ) = wit.S.get? (wit.L ℓ)) :=
    fun u v hu σ entry hs hg => ⟨fun _ _ => rfl, fun σ' hcs => by
      have h1 := (hΓ_ext_leaf σ entry (Or.inr (Or.inl ⟨u, v, hu, hs⟩)) hg σ' hcs).1
      have hne : ∀ p ∈ outSyms, p.2.1 ≠ σ' := fun p hp heq => by
        rcases hcs with h1 | h2
        · have := (hfresh_retired_syms p hp σ entry hg).1; rw [heq, h1] at this; cases this
        · obtain ⟨τ₀, ht⟩ := dag_containsPlainSymTy_of_containsPlainSym h2
          exact absurd (heq ▸ ht) ((hfresh_retired_syms p hp σ entry hg).2 τ₀)
      exact (h1.trans (hΓ_fin_other' σ' hne)).symm, fun _ _ => rfl⟩
  ihave Han_Γ := (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon Ω (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
    hΓ_an hΓ_symB_an hSymB_ext_an (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1 $$ Han
  icases dag_alloc_newAnons_ownAnonSlots sc.env wit.L Γ_ext Γ_symB_ext wit.S γt F_na llbc_na
      newAnons Ω Ω_fin wit.anonTy? wit.F_anon wit.llbcAnon hnd_na hnone_na hloc_fin hst_fin hperm_na
      $$ Hna_toks Han_Γ with ⟨%anonTy'?, %F_anon', %llbcAnon', %⟨_, hna_old, hna_new⟩, Han'⟩
  let anonApp'? : LLBC.Unnamed → Option TyApp := fun u =>
    match newAnons.find? (fun p => p.1 == u) with
    | some p => p.2.app? nestedApp?
    | none => wit.anonApp? u
  have ht_old : ∀ u v, Ω.getAnon? u = some v →
      anonTy'? u = wit.anonTy? u ∧ anonApp'? u = wit.anonApp? u ∧ llbcAnon' u = wit.llbcAnon u := fun u v hu => by
    have hnone_u : newAnons.find? (fun p => p.1 == u) = none := List.find?_eq_none.mpr fun p hp hpu => by
      have h := hnone_na p hp; rw [beq_iff_eq.mp hpu, hu] at h; cases h
    exact ⟨(hna_old u v hu).1, by simp [anonApp'?, hnone_u], (hna_old u v hu).2.2⟩
  have hfind_na : ∀ p ∈ newAnons, newAnons.find? (fun q => q.1 == p.1) = some p := by
    suffices aux : ∀ (xs : List (LLBC.Unnamed × EdAnonKind)), (xs.map Prod.fst).Nodup →
        ∀ p ∈ xs, xs.find? (fun q => q.1 == p.1) = some p from aux newAnons hnd_na
    intro xs; induction xs with
    | nil => intro _ _ hm; cases hm
    | cons x xs ih =>
      intro hnd p hp; rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hp with rfl | htl
      · simp [List.find?]
      · have hne : x.1 ≠ p.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem htl)
        simp [List.find?, beq_false_of_ne hne, ih hnd.2 p htl]
  have ht_new : ∀ p ∈ newAnons, anonTy'? p.1 = some p.2.ty ∧
      anonApp'? p.1 = p.2.app? nestedApp? ∧ llbcAnon' p.1 = llbc_na p.1 := fun p hp =>
    ⟨(hna_new p hp).1, by simp [anonApp'?, hfind_na p hp], (hna_new p hp).2.2⟩
  icases dag_split_newAnonPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes slotRes' wit.U
      sc.opaqueAdts sc.sglobSig wit.placePin hsr_loan ht_new $$ Hna_pays with ⟨Hna_poly, Hna_mut⟩
  ihave Hpoly' := dag_alloc_newAnons_ownAnonPolyVals sc.env γt hperm_na ht_old $$ Hna_poly Hpoly
  have hno_an_orig : ∀ p ∈ outSyms, ¬ ∃ u v, Ω.getAnon? u = some v ∧ v.containsSym p.2.1 = true :=
    fun p hp ⟨u, v, hu, hv⟩ => ed_release_outSyms_disj_anon hrel hu hv p hp rfl
  ihave HanonMut' := dag_alloc_newAnons_anonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes slotRes' wit.U
    sc.opaqueAdts sc.sglobSig wit.placePin hwf.partialWF hwf'.partialWF hA hcanEnd hrel henv_io
    hsr_loan (fun σ τ hne => by rw [henv_vals]; exact hΓ'_other σ τ hne) (henv_vals.symm ▸ hstat_Γ)
    hno_an_orig hperm_na ht_old $$ Hna_mut HanonMut
  -- Step 6: `SymEnvCoherence`, `SymBLeafCoherent`, conservation, & `RootShrShadowed`
  have hvalsB_base_other : ∀ s, (∀ p ∈ outSyms, p.2.1 ≠ s) → ∀ τ, valsB_base s τ = wit.vals_symB s τ :=
    fun s hne τ => by
      have hf : outSyms.any (fun p => p.2.1 == s) = false :=
        List.any_eq_false.mpr fun p hp => by simp [beq_false_of_ne (hne p hp)]
      simp [valsB_base, hf]
  have hvalsB_base_out : ∀ p ∈ outSyms, ∀ τ, valsB_base p.2.1 τ = env'.vals p.2.1 τ := fun p hp τ => by
    have ht : outSyms.any (fun q => q.2.1 == p.2.1) = true :=
      List.any_eq_true.mpr ⟨p, hp, beq_self_eq_true p.2.1⟩
    simp [valsB_base, ht, henv_vals]
  have hvalsB_ext_orig : ∀ s ∈ Ω.allSyms, ∀ τ, valsB_ext s τ = valsB_base s τ := fun s hs τ =>
    congrFun (hvalsB_avoid s (List.mem_append_left _ (List.mem_append_left _ hs))) τ
  have hvalsB_ext_out : ∀ p ∈ outSyms, ∀ τ, valsB_ext p.2.1 τ = valsB_base p.2.1 τ := fun p hp τ =>
    congrFun (hvalsB_avoid p.2.1 (List.mem_append_right _ (List.mem_map_of_mem hp))) τ
  have hvalsB_ext_leaf : ∀ σ e, Ω.containsSymB σ → wit.Γ_symB.get? σ = some e →
      ∀ s τ, (e.valSym.containsSym s = true ∨ e.inner.containsPlainSym s = true) →
        valsB_ext s τ = valsB_base s τ ∧ Γ_ext.get? s = Γ_fin.get? s := by
    intro σ e hcsB hg s τ hs
    have h1 := hΓ_ext_leaf σ e hcsB hg s hs
    exact ⟨congrFun h1.2 τ, h1.1⟩
  have hΓ_symB_off' : ∀ σ, (∀ p ∈ outSyms, p.2.2.hasBorrows = true → p.2.1 ≠ σ) →
      Γ_symB_ext.get? σ = wit.Γ_symB.get? σ := fun σ hne =>
    hΓ_symB_off σ fun p hp heq => hne p (List.mem_filter.mp hp).1 (List.mem_filter.mp hp).2 heq
  have hΓ_ext_flat : ∀ os ∈ outSyms, os.2.2.hasBorrows = false →
      ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? os.2.2 = some H)
        (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier os.2.2),
        Γ' os.2.1 os.2.2 = some a_l1 ∧ Γ_ext.Binds os.2.1 H a_hi ∧ sc.bridge.rel os.2.2 H hres a_l1 a_hi := by
    intro os hos hbf
    obtain ⟨H, hres, a_hi, a_l1, ⟨b, hgb, h1, h2⟩, hg, hbr, _⟩ :=
      hΓ_fin_flat os (List.mem_filter.mpr ⟨hos, by simp [hbf]⟩)
    have hge : Γ_ext.get? os.2.1 = Γ_fin.get? os.2.1 :=
      hΓ_avoid os.2.1 (List.mem_append_right _ (List.mem_map_of_mem hos))
    exact ⟨H, hres, a_hi, a_l1, hg, ⟨b, hge.trans hgb, h1, h2⟩, hbr⟩
  have hvalsB_symB_leaf : ∀ σ_b e, Ω.containsSymB σ_b → wit.Γ_symB.get? σ_b = some e →
      (∀ σ τ, (e.valSym.containsSym σ = true ∨ e.inner.containsPlainSym σ = true) → valsB_ext σ τ = wit.vals_symB σ τ) ∧
      (∀ s τ₀, (symValContainsSymTy s τ₀ e.valSym ∨ SymBInnerContainsSymTy s τ₀ e.inner) → Γ_ext.get? s = wit.Γ.get? s) := by
    intro σ_b e hcsB hg
    refine ⟨fun s τ hs => ?_, fun s τ₀ hs => ?_⟩
    · have hne : ∀ p ∈ outSyms, p.2.1 ≠ s := fun p hp heq => by
        rcases hs with h1 | h2
        · have := (hfresh_retired_syms p hp σ_b e hg).1; rw [heq, h1] at this; cases this
        · obtain ⟨τ₀, ht⟩ := dag_containsPlainSymTy_of_containsPlainSym h2
          exact absurd (heq ▸ ht) ((hfresh_retired_syms p hp σ_b e hg).2 τ₀)
      exact (hvalsB_ext_leaf σ_b e hcsB hg s τ hs).1.trans (hvalsB_base_other s hne τ)
    · have hs' : e.valSym.containsSym s = true ∨ e.inner.containsPlainSym s = true :=
        hs.elim (fun h => Or.inl (ed_containsSym_of_symValContainsSymTy h))
          (fun h => Or.inr (SymBInnerSnap.containsPlainSym_of_ContainsPlainSymTy (ed_symBInnerContainsSymTy_iff_containsPlainSymTy.mp h)))
      have hne : ∀ p ∈ outSyms, p.2.1 ≠ s := fun p hp heq => by
        rcases hs with h1 | h2
        · have := (hfresh_retired_syms p hp σ_b e hg).1
          rw [heq, ed_containsSym_of_symValContainsSymTy h1] at this; cases this
        · exact absurd (heq ▸ ed_symBInnerContainsSymTy_iff_containsPlainSymTy.mp h2)
            ((hfresh_retired_syms p hp σ_b e hg).2 τ₀)
      exact (hvalsB_ext_leaf σ_b e hcsB hg s .unit hs').2.trans (hΓ_fin_other' s hne)
  have hΓ_symB_nested_spec : ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
      ∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier os.2.2),
        Γ_symB_ext.get? os.2.1 = some e ∧ e.origTy = os.2.2 ∧
        SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω_fin.withGhostStaticLoans wit.extShrLoans)
          valsB_ext e.inner e.valSym os.2.2 ∧
        Γ' os.2.1 os.2.2 = some a_l1 ∧
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_fin.withGhostStaticLoans wit.extShrLoans)
          valsB_ext e.valSym os.2.2 a_l1 ∧
        (∀ s τ₀, (symValContainsSymTy s τ₀ e.valSym ∨ SymBInnerContainsSymTy s τ₀ e.inner) →
          SymBindingCoherent sc.env sc.ctx sc.bridge Γ_ext valsB_ext s τ₀) := by
    intro os hos htb
    obtain ⟨e, a_l1, h1, h2, h3, h4, h5, h6, _, _⟩ := hnested_spec os (List.mem_filter.mpr ⟨hos, htb⟩)
    exact ⟨e, a_l1, h1, h2, h3, henv_vals ▸ h4, h5, h6⟩
  have hcoh' := endAbsDag_symEnvCoherence hwf.partialWF hwf'.partialWF hA hcanEnd hrel hcoh henv_vals hΓ'_other hstat_Γ
    hΓ_ext_orig hΓ_ext_flat hΓ_symB_off' hvalsB_stat
    (fun σ τ hs hne => (hvalsB_ext_orig σ hs τ).trans (hvalsB_base_other σ hne τ))
    hvalsB_symB_leaf hΓ_symB_nested_spec
  have hsbLeaf' := dag_symBLeafCoherent_pres hA_mem hrel
    (fun σ τ hne => by rw [henv_vals]; exact hΓ'_other σ τ hne) (henv_vals.symm ▸ hstat_Γ)
    hvalsB_base_other hvalsB_base_out hvalsB_ext_orig hvalsB_ext_out hvalsB_ext_leaf hvalsB_stat
    hΓ_fin_other' hΓ_symB_off (fun B hB e he os hos => (hnoSym_fin B hB e he os hos).1)
    hfresh_retired_syms (fun os hos htb =>
      let ⟨e, _, h1, _, _, _, _, h6, _, _⟩ := hnested_spec os (List.mem_filter.mpr ⟨hos, htb⟩)
      ⟨e, h1, h6⟩) hsbLeaf
  have hA_sums_filt : ∀ (owns₀ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ : LLBC.Loan),
      absEntriesSymBShrFracSum owns₀ wit.Γ_symB L₀ A.entries (wit.F_abs A.id) ℓ = 0 ∧
      absEntriesResFracSum owns₀ L₀ A.entries (wit.F_abs A.id) ℓ = 0 ∧
      absEntriesShrFracSum owns₀ L₀ A.entries (wit.F_abs A.id) ℓ =
        (((A.entries.zip (wit.F_abs aid)).filter fun p => match p.1 with | .borrowShr _ _ => true | _ => false).map
          fun p => match p.1, p.2 with | .borrowShr ℓ' _, .shr q => if L₀ ℓ' == ℓ then q.val else 0 | _, _ => 0).sum := by
    intro owns₀ L₀ ℓ
    rw [hAid]
    obtain ⟨h1, h2, h3⟩ := hA_sums owns₀ L₀ ℓ
    refine ⟨h1, h2, h3.trans (dag_filt_borShr_sum_eq _ _ fun ⟨e, f⟩ _ hh => ?_)⟩
    cases e <;> simp at hh ⊢
  have hrat_cancel : ∀ (a b c d e f : Rat), a + b = c - d + e + f → e + f = d → a + b = c := by
    intros; grind
  have hcons_phys_base := dag_stateShrFracSum_endAbs wit.S.ownsSnapFn sc.env.krate wit.Γ_symB Γ_symB_ext wit.L
    wit.F_loc wit.F_anon F_anon' wit.F_abs F_abs' wit.complSyms complSyms' hA huniq hrel hid_map hF_rem hF'_len
    hzip_non hzip_shr (fun B hB e he os hos => (hnoSym_fin B hB e he os hos).1)
    hΓ_symB_off hperm_na (fun u v hu => (hna_old u v hu).2.1) (fun p hp => (hna_new p hp).2.1)
    (hna_shr_sum wit.S.ownsSnapFn wit.L) (hna_zero wit.S.ownsSnapFn wit.L)
    (hA_sums_filt wit.S.ownsSnapFn wit.L)
  have hcons_phys : ∀ ℓ_p, (∃ ℓ_r, SymHoleHostedLoanShr Ω_fin ℓ_r ∧ wit.L ℓ_r = ℓ_p) →
      stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω_fin Γ_symB_ext wit.L wit.F_loc F_anon' F_abs' ℓ_p complSyms' +
        pbSum ℓ_p =
      stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := by
    rintro ℓ_p ⟨ℓ_r, hhost_r, rfl⟩
    exact hrat_cancel _ _ _ _ _ _ (hcons_phys_base (wit.L ℓ_r)).1 (hcomp_phys wit.S.ownsSnapFn ℓ_r hhost_r)
  have hcons_sym_base := dag_stateShrFracSum_endAbs (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate
    wit.Γ_symB Γ_symB_ext id wit.F_loc wit.F_anon F_anon' wit.F_abs F_abs' wit.complSyms complSyms'
    hA huniq hrel hid_map hF_rem hF'_len hzip_non hzip_shr
    (fun B hB e he os hos => (hnoSym_fin B hB e he os hos).1)
    hΓ_symB_off hperm_na (fun u v hu => (hna_old u v hu).2.1) (fun p hp => (hna_new p hp).2.1)
    (hna_shr_sum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id)
    (hna_zero (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id)
    (hA_sums_filt (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id)
  have hcons_sym : ∀ ℓ_root, AbsHostedLoanShr Ω_fin ℓ_root →
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω_fin Γ_symB_ext
        wit.F_loc F_anon' F_abs' ℓ_root complSyms' + pbSum_sym ℓ_root =
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB
        wit.F_loc wit.F_anon wit.F_abs ℓ_root wit.complSyms := fun ℓ_root hhost => by
    exact hrat_cancel _ _ _ _ _ _ (hcons_sym_base ℓ_root).1
      (hcomp_sym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) ℓ_root (Or.inl hhost))
  have hwf_env : PartialStateWF sc.env.krate Ω := by rw [sc.henv_krate]; exact hwf.partialWF
  have hsh_pres := dag_rootShrShadowed_pres sc.env.krate wit.S.ownsSnapFn wit.Γ_symB Γ_symB_ext wit.L
    wit.F_loc wit.F_anon F_anon' wit.F_abs F_abs' wit.complSyms complSyms'
    hwf_env hA huniq hnl hrel hid_map hF_rem hF'_len hzip_non hzip_shr
    (fun B hB e he os hos => (hnoSym_fin B hB e he os hos).1) hΓ_symB_off newAnons
    (fun ⟨u₀, k₀⟩ hp => by have hm := hmem_na (u₀, k₀) hp; cases k₀; { trivial }; { exact hm }) hperm_na
    (fun ℓ_r hr => hcomp_phys wit.S.ownsSnapFn ℓ_r hr)
    (fun ℓ_v ha => hcomp_sym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) ℓ_v (Or.inr ha))
    hcons_sym_base
  -- Step 7: Deposit pin tokens into `wit.ledger` & `wit.absLedger`
  have hpb_nn : ∀ ℓ_p, 0 ≤ pbSum ℓ_p := dag_pbSum_nonneg sc.env.krate wit.Γ_symB A.entries wit.L
  have hpb_sym_nn : ∀ ℓ_r, 0 ≤ pbSum_sym ℓ_r := dag_pbSum_nonneg sc.env.krate wit.Γ_symB A.entries id
  obtain ⟨hhost_led, hhost_led_rev, hsnap_disj0⟩ :=
    dag_ledger_host_and_snap_disj hrel hloc_fin hperm_na
  have hsnap_disj : ∀ e ∈ wit.ledger.entries, ∀ σ, e.snap.containsSym σ = true → ∀ p ∈ outSyms, p.2.1 ≠ σ :=
    fun e _ => hsnap_disj0 e.snap ⟨e.ℓ_root, e.hosted⟩
  have hΓ_led : ∀ e ∈ wit.ledger.entries, ∀ σ, e.snap.containsSym σ = true → Γ_ext.get? σ = wit.Γ.get? σ :=
    fun e he σ hcs => hΓ_ext_orig σ ((os_localLedgerEntry_snap_syms_in_state e).1 σ hcs) (hsnap_disj e he σ hcs)
  have hΓB_led : ∀ e ∈ wit.ledger.entries, ∀ σ, e.snap.containsSymB σ = true → Γ_symB_ext.get? σ = wit.Γ_symB.get? σ :=
    fun e he σ hcs => hΓ_symB_off σ fun p hp heq =>
      hsnap_disj e he σ (os_val_containsSym_of_containsSymB e.snap hcs) p (List.mem_filter.mp hp).1 heq
  have hΓB_ext_led : ∀ e ∈ wit.ledger.entries, ∀ σ entry, e.snap.containsSymB σ = true →
      Γ_symB_ext.get? σ = some entry →
      ∀ σ', (entry.valSym.containsSym σ' = true ∨ entry.inner.containsPlainSym σ' = true) →
        Γ_ext.get? σ' = wit.Γ.get? σ' := by
    intro e he σ entry hcs hg σ' hcs'
    have hg₀ : wit.Γ_symB.get? σ = some entry := (hΓB_led e he σ hcs).symm.trans hg
    have h1 := (hΓ_ext_leaf σ entry ((os_localLedgerEntry_snap_syms_in_state e).2.2 σ hcs) hg₀ σ' hcs').1
    have hne : ∀ p ∈ outSyms, p.2.1 ≠ σ' := fun p hp heq => by
      rcases hcs' with h1 | h2
      · have := (hfresh_retired_syms p hp σ entry hg₀).1; rw [heq, h1] at this; cases this
      · obtain ⟨τ₀, ht⟩ := dag_containsPlainSymTy_of_containsPlainSym h2
        exact absurd (heq ▸ ht) ((hfresh_retired_syms p hp σ entry hg₀).2 τ₀)
    exact h1.trans (hΓ_fin_other' σ' hne)
  irevert Hled; unfold LocalShrLoanLedger.inv; iintro Hled
  icases dag_ledger_deposit_list pbSum hpb_nn hcons_phys hsh_pres hhost_led wit.ledger.entries
      hΓ_led hΓB_led hΓB_ext_led $$ Hpins_loc Hled with ⟨%xs_led, %⟨hmr_led, hms_led, hcov_led⟩, Hled'⟩
  let ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L Γ_ext Γ_symB_ext wit.S γt Ω_fin wit.F_loc F_anon' F_abs' complSyms' :=
    { entries := xs_led, nodupRoot := by rw [hmr_led]; exact wit.ledger.nodupRoot
      covers := fun ℓ_r hr =>
        let ⟨e, he, heq_r⟩ := wit.ledger.covers ℓ_r (hhost_led_rev ℓ_r hr)
        let ⟨e', he', heq'⟩ := List.mem_map.mp (by rw [hmr_led]; exact List.mem_map_of_mem he)
        ⟨e', he', heq'.trans heq_r⟩ }
  obtain ⟨hbwd, hfwd, _, _, _⟩ := ed_release_entries_rel hrel
  have hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup :=
    (List.nodup_cons.mp ((cntPerm_cons_removeAbs_of_findAbs? hA huniq).map RegionAbs.id |>.nodup_iff.mp hwf.partialWF.allUniqueAbs)).2
  have hhost_abs : ∀ e_aid ℓ_r, (∃ B₀ ∈ Ω.abs, B₀.id = e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ B₀.entries) →
      ∃ B' ∈ Ω_fin.abs, B'.id = e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ B'.entries := fun e_aid ℓ_r ⟨B₀, hB₀, hid0, sn, hsn⟩ => by
    have hne : B₀.id ≠ aid := fun he => absurd (hnl _ (by rw [← hwf.partialWF.abs_eq_of_findAbs? hA hB₀ he]; exact hsn)) (by simp [AbsProjEntry.isActiveLoan])
    have hB₀_rem : B₀ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hB₀, bne_iff_ne.mpr hne⟩
    obtain ⟨Bm, hBm, hidm, _, _, _, _, _, hls, _⟩ := hfwd B₀ hB₀_rem
    exact ⟨Bm.removeParent aid, List.mem_map_of_mem hBm, hidm.trans hid0, sn, hls ℓ_r sn hsn⟩
  have hhost_abs_rev : ∀ ℓ_r, AbsHostedLoanShr Ω_fin ℓ_r → AbsHostedLoanShr Ω ℓ_r := fun ℓ_r ⟨B', hB', sn, hsn⟩ => by
    simp only [Ω_fin, SymState.removeParentAll, List.mem_map] at hB'; rcases hB' with ⟨Bm, hBm, rfl⟩
    obtain ⟨B₀, hB₀, _, _, _, _, hs, _⟩ := hbwd Bm hBm
    exact ⟨B₀, (List.mem_filter.mp hB₀).1, sn, hs ℓ_r sn (by simpa [RegionAbs.removeParent] using hsn)⟩
  have hcanc_sym : ∀ ℓ_r, AbsHostedLoanShr Ω_fin ℓ_r → bag_fin.cancelledFracSym ℓ_r = wit.callShrBag.cancelledFracSym ℓ_r :=
    fun ℓ_r hr => let ⟨B, hB, sn, hsn⟩ := hhost_abs_rev ℓ_r hr
      (hcanc_rb ℓ_r).trans (hcanc_u ℓ_r
        (Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.loanShr ℓ_r sn, hsn, by simp [AbsProjEntry.containsLoan]⟩⟩))))
  irevert HabsLed; unfold AbsShrLoanLedger.inv; iintro HabsLed
  icases dag_absLedger_deposit_list (shrReqs' := wit.shrReqs) pbSum_sym hpb_sym_nn hcanc_sym hcons_sym hhost_abs
      (fun e_aid _ _ _ _ _ _ _ q hq => by rw [wit.shrReqsNil e_aid] at hq; simp [shrReqsLookup] at hq)
      wit.absLedger.entries $$ Hpins_abs HabsLed with ⟨%xs_abs, %⟨hmr_abs, hcov_abs⟩, HabsLed'⟩
  let absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L Γ_symB_ext wit.S γt Ω_fin
      wit.F_loc F_anon' F_abs' wit.shrReqs complSyms' bag_fin.cancelledFracSym :=
    { entries := xs_abs, nodupRoot := by rw [hmr_abs]; exact wit.absLedger.nodupRoot
      covers := fun ℓ_r hr =>
        let ⟨e, he, heq_r⟩ := wit.absLedger.covers ℓ_r (hhost_abs_rev ℓ_r hr)
        let ⟨e', he', heq'⟩ := List.mem_map.mp (by rw [hmr_abs]; exact List.mem_map_of_mem he)
        ⟨e', he', heq'.trans heq_r⟩ }
  -- Step 8: Transport remaining conjuncts & repack `wit'`
  have hinj' := endAbsDag_extRootLoanMapInj hA hrel hinj
  have hwire' : CharonWireCoherent Ω_fin env'.innerOrigin ectx' := by
    rw [hectx_eq]
    exact endAbsDag_wireCoherent hwf.partialWF hA hcanEnd hrel henv_io hwire
      (hnoCoParentOriginColl hwf hcoh hwf_c hwire hextPin)
  have hpin_all' : AllShrRefLoansPinned Ω_fin Γ_symB_ext wit.S wit.L (ledger'.entries.map (·.snap)) complSyms' := by
    dsimp only [ledger']; rw [hms_led]; exact hpin_all_mid
  have huns' : UnsizeReadyInv sc.ctx slotRes' wit.L wit.U Ω_fin :=
    endAbsDag_unsizeReadyInv hA hrel (fun ℓ τ a => (hsr_loan ℓ τ a).symm) huns
  have hqret' : ∀ e' ∈ ledger'.entries, e'.q_ret.isSome = true := fun e' he' =>
    let ⟨e, he, _, _, _, _, _, _, _, _, hq⟩ := hcov_led e' he'; hq (hqret e he)
  have hlocSide' : wit.localShrSide.Covers ledger' (some bag_fin.addrPins) :=
    (hlocSide.to_none.transport_ledger fun e' he' =>
      let ⟨e, he, a1, a2, a3, a4, a5, a6, a7, a8, _⟩ := hcov_led e' he'
      ⟨e, he, a1, a2, a3, a4, a5, a6, a7, a8⟩).of_addrPins
      (by rw [hadd_rb, hadd_u]; exact hlocSide.2)
  have habsSide' : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some bag_fin.addrPins) :=
    AbsShrSidecar.Covers.of_addrPins (fun p hp => by
      rcases List.mem_map.mp hp with ⟨e', he', rfl⟩
      obtain ⟨e, he, h1, h2, h3, h4⟩ := hcov_abs e' he'
      obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide.lookup (List.mem_map_of_mem he)
      exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩)
      (by rw [hadd_rb, hadd_u]; exact habsSide.2)
  have hsymBFree' : CallShrWandsBag.symBFreeCoherent Γ_symB_ext Γ_symB_ext bag_fin :=
    ⟨hsp_rb.trans (hsp_u.trans hsymBFree.1), by rw [hsp_rb, hsp_u]; exact hsymBFree.2.1,
     fun σ => ⟨fun _ => rfl, fun _ h => False.elim (by rw [hsp_rb, hsp_u, hsymBFree.1] at h; cases h)⟩⟩
  have hextPin' := hextPin_pres slotRes' edges' ectx' F_abs' hwf wit.shrReqsNil hsr'_eq hedges_eq hectx_eq
    hF'_len hzip_non hzip_shr hzip_act hextPin
  ihave Hloc' := dag_ownLocalSlots_pres sc.env wit.L wit.S γt γf fr sc.localTy? sc.localPty?
    sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc hrel hΓ_ext_orig hΓ_symB_off
    (fun σ e hcsB hg s hcs' => (hΓ_ext_leaf σ e hcsB hg s hcs').1.trans (hΓ_fin_other' s fun p hp heq => by
      rcases hcs' with h1 | h2
      · have := (hfresh_retired_syms p hp σ e hg).1; rw [heq, h1] at this; cases this
      · obtain ⟨τ₀, ht⟩ := dag_containsPlainSymTy_of_containsPlainSym h2
        exact absurd (heq ▸ ht) ((hfresh_retired_syms p hp σ e hg).2 τ₀))) $$ Hloc
  ihave %halive_bdp : iprop(⌜Ω.boxDerefPtrsAlive⌝) $$ [Hbdp]
  · unfold BoxDerefPtrCoherence; icases Hbdp with ⟨%ha, _⟩; ipureintro; exact ha
  ihave Hbdp' := endAbsDag_boxDerefPtrCoherence hrel (fun u v hu => (hna_old u v hu).2.2)
    (endAbsDag_boxDerefPtrsAlive hrel halive_bdp) $$ Hbdp
  irevert Hdag'; unfold InterpAbsDag; iintro Hdag'
  icases Hdag' with ⟨%hdag'_pure, Hdag_list⟩
  have hdag_repack : ([∗list] B ∈ Ω_fin.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs
        wit.L wit.Γ wit.Γ_symB wit.S γt slotRes' wit.U ectx' env' edges' B (F_abs' B.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ_ext Γ_symB_ext wit.S γt
        slotRes' wit.U ectx' edges' F_abs' Ω_fin env' := by
    iintro Hl
    iapply (InterpAbsDag_congr_ctx wit.Γ Γ_ext wit.Γ_symB Γ_symB_ext wit.S wit.S (fun _ _ => rfl) hdag'_pure.2.2.2.2.2.1)
    unfold InterpAbsDag; isplitr; { ipureintro; exact hdag'_pure }
    iexact Hl
  ihave Hdag'' := hdag_repack $$ Hdag_list
  have hΓ_abs : ∀ B ∈ Ω_fin.abs, ∀ e ∈ B.entries, ∀ σ, e.containsSym σ = true → wit.Γ.get? σ = Γ_ext.get? σ := by
    intro B hB e he σ hcs
    have hmem_avoid : σ ∈ avoidSyms := by
      rcases dag_fin_allSyms_sub hA_mem hrel σ ((mem_allSyms_iff_containsSym Ω_fin σ).mpr
          (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, hcs⟩⟩))) with hΩ | ⟨p, hp, rfl⟩
      · exact List.mem_append_left _ (List.mem_append_left _ hΩ)
      · exact List.mem_append_right _ (List.mem_map_of_mem hp)
    have h1 := hΓ_avoid σ hmem_avoid
    have h2 := hΓ_fin_other σ fun p hp heq => by
      have hm := List.mem_filter.mp hp
      have hnb : p.2.2.hasBorrows = false := by simpa using hm.2
      have hf := (hnoSym_fin B hB e he p hm.1).2 hnb
      rw [heq, hcs] at hf; cases hf
    exact (h1.trans h2).symm
  have hΓB_abs : ∀ B ∈ Ω_fin.abs, ∀ e ∈ B.entries, ∀ σ, ovsAbsEntryContainsSymB e σ = true →
      wit.Γ_symB.get? σ = Γ_symB_ext.get? σ := fun B hB e he σ hcs =>
    (hΓ_symB_off σ fun p hp heq => by
      have h0 := (hnoSym_fin B hB e he p (List.mem_filter.mp hp).1).1
      rw [heq, hcs] at h0; cases h0).symm
  have hSymB_ext_abs : ∀ B ∈ Ω_fin.abs, ∀ e ∈ B.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      wit.Γ_symB.get? σ = some entry →
      (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) → wit.L ℓ = wit.L ℓ) ∧
      (∀ σ', (entry.valSym.containsSym σ' = true ∨ entry.inner.containsPlainSym σ' = true) →
        wit.Γ.get? σ' = Γ_ext.get? σ') ∧
      (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true ∨
          entry.inner.containsLoanShr ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) →
        wit.S.get? (wit.L ℓ) = wit.S.get? (wit.L ℓ)) := by
    intro B hB e he σ entry hcs hg
    have hcsB : Ω.containsSymB σ := by
      simp only [Ω_fin, SymState.removeParentAll, List.mem_map] at hB
      rcases hB with ⟨Bm, hBm, rfl⟩
      obtain ⟨Br, hBr, _, hsub_e⟩ := (ed_release_abs_entries_sub hrel) Bm hBm
      have he' : e ∈ Bm.entries := by simpa [RegionAbs.removeParent] using he
      rcases hsub_e e he' with h_in | ⟨_, _, _, _, _, _, rfl⟩
      · exact Or.inr (Or.inr ⟨Br, (List.mem_filter.mp hBr).1, List.any_eq_true.mpr ⟨e, h_in, by
          cases e <;> simp [ovsAbsEntryContainsSymB] at hcs <;> simp [AbsProjEntry.containsSymB, hcs]⟩⟩)
      · simp [ovsAbsEntryContainsSymB] at hcs
    refine ⟨fun _ _ => rfl, fun σ' hcs' => ?_, fun _ _ => rfl⟩
    have h1 := (hΓ_ext_leaf σ entry hcsB hg σ' hcs').1
    have hne : ∀ p ∈ outSyms, p.2.1 ≠ σ' := fun p hp heq => by
      rcases hcs' with ha | hb
      · have := (hfresh_retired_syms p hp σ entry hg).1; rw [heq, ha] at this; cases this
      · obtain ⟨τ₀, ht⟩ := dag_containsPlainSymTy_of_containsPlainSym hb
        exact absurd (heq ▸ ht) ((hfresh_retired_syms p hp σ entry hg).2 τ₀)
    exact (h1.trans (hΓ_fin_other' σ' hne)).symm
  irevert HshrDag_free'
  rw [show (fun _ : AbsId => ([] : List (LLBC.Loan × Qp))) = wit.shrReqs from (funext wit.shrReqsNil).symm]
  iintro HshrDag_free'
  ihave HshrDag' := (InterpAbsShrDagEager_congr_ctx wit.Γ Γ_ext wit.Γ_symB Γ_symB_ext wit.S wit.S
    (fun _ _ => rfl) hΓ_abs hΓB_abs hSymB_ext_abs (fun _ _ _ _ _ _ => rfl)).1 $$ HshrDag_free'
  have hst_cv : (Ω_fin.crateStaticView sc.sglobSig).staticLoans = (Ω.crateStaticView sc.sglobSig).staticLoans := by
    dsimp only [SymState.crateStaticView]; rw [hst_fin]
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω_fin.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => by simpa [SymState.getStaticLoan?, hst_cv] using wit.statRes.inView x hx
      covers := fun ℓ symTy hs => wit.statRes.covers ℓ symTy (by simpa [SymState.getStaticLoan?, hst_cv] using hs) }
  obtain ⟨dynStatRes', hdyn_ent⟩ := wit.dynStatRes.transport_congr (Ω₂ := Ω_fin) (vals₂ := env'.vals)
    (fun ℓ symTy hst _ => by simpa only [SymState.getStaticLoan?, hst_fin] using hst)
    (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun p e _ => by rw [henv_vals, hstat_Γ]; exact e.hstat)
    (fun ℓ τ₁ τ₂ h1 h2 => wit.dynStatRes.statUniq ℓ τ₁ τ₂
      (by rwa [henv_vals, hstat_Γ] at h1) (by rwa [henv_vals, hstat_Γ] at h2))
  ihave Hdyn' := hdyn_ent $$ Hdyn
  let wit' : CharonStateWit sc γt Ω_fin env' :=
    { wit with
      Γ := Γ_ext, Γ_symB := Γ_symB_ext, vals_symB := valsB_ext
      anonTy? := anonTy'?, anonApp? := anonApp'?
      F_anon := F_anon', F_abs := F_abs', complSyms := complSyms'
      llbcAnon := llbcAnon', slotRes := slotRes', ectx := ectx', edges := edges'
      ledger := ledger', callShrBag := bag_fin
      callShrBagRetPinned := fun w hw p hp =>
        let ⟨w₀, hw₀, hrc⟩ := hret_col_fin w hw; wit.callShrBagRetPinned w₀ (hsub_u w₀ hw₀) p (hrc ▸ hp)
      callShrBagParkedPinned := hpark_pin_fin
      callShrSubpinsPinned := by rw [hsp_rb, hsp_u]; exact wit.callShrSubpinsPinned
      absLedger := absLedger', statRes := statRes', dynStatRes := dynStatRes'
      slotResWit := wit.slotResWit.map fun w =>
        w.endAbsDag env_exec.innerOrigin outSyms slotRes' (by rw [hsr'_eq]; rfl)
      Γ_symB_free := Γ_symB_ext, F_abs_free := F_abs_free' }
  have hstat_eq : statRes'.inv = wit.statRes.inv := rfl
  imodintro; iexists env', wit'
  isplitr; { ipureintro; exact ⟨rfl, rfl, hsr'_eq, hectx_eq, hedges_eq⟩ }
  isplitl [Hpool_u]; { iexact Hpool_u }
  isplitr [Hψ]
  · unfold CharonStateInterpBody
    isplitr; { ipureintro; exact hwf' }
    isplitr; { ipureintro; exact hcoh' }
    isplitr; { ipureintro; exact hinj' }
    isplitr; { ipureintro; exact ⟨hwire', hpin_all', huns', hsbLeaf', hqret', hlocSide', habsSide', hsymBFree', hcoh_fin, hextPin'⟩ }
    dsimp only [wit', LocalShrLoanLedger.inv, AbsShrLoanLedger.inv, DynStaticShrLoanReserve.inv]
    rw [hstat_eq]
    have hret_step :
        CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx ⊢@{IProp GF}
        CharonExtRetInv bag_fin.relays wit.extShrRetired ectx' := by
      rw [hectx_eq]
      have hsp_mid : wit.ectx.spWireInv =
          (dagEnd_ectx_mid wit.ectx aid childIds env_exec.innerOrigin outSyms).spWireInv := rfl
      exact CharonExtRetInv_congr (hrel_rb ▸ hrel_u)
        (hsp_mid ▸ (dagEnd_ectx_mid wit.ectx aid childIds env_exec.innerOrigin outSyms).spWireInv_clearAbs aid)
    iframe Hsglob Hloc' Han' Hpoly' HanonMut' Hbdp' Hdag'' HshrDag' Hbag_fin Hled' HabsLed' Hstat Hdyn' Hcomp' Hlb
    iapply hret_step
    iexact Hret
  · iexact Hψ

/-- Core Phase-2 `CharonStateInterpBody` soundness for DAG abstraction ending
    (`ReorgOneWithEnv.endAbsDag`), parameterized by `EndAbsDagSideCond`,
    `EndAbsDagNestedOutHook`, and `CharonExtPinHook`, exposing key `wit'` identities. -/
theorem CharonStateInterpBody_endAbsDag_fire_withPayloads
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {TermPost : TerminationInfo → IProp GF}
    {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hside :
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      EndAbsDagSideCond sc hA hcanEnd hrel)
    (hnested : EndAbsDagNestedOutHook sc γt wit.L wit.S wit.slotRes wit.U
      (Ω_mid.removeParentAll aid) outSyms wit.extShrLoans)
    (hfresh_retired_syms : ∀ p ∈ outSyms,
      ∀ σ₀ e, wit.Γ_symB.get? σ₀ = some e →
        e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀)
    (hcompl_disj : ∀ p ∈ outSyms, p.2.2.hasBorrows = true → p.2.1 ∉ wit.complSyms)
    (hextPin_pres : ∀ (slotRes' : SlotResMap sc.ctx GF) (edges' : List (HandoffEdge sc.ctx GF))
      (ectx' : EdgeResCtx sc.ctx GF) (F_abs' : AbsId → List AbsEntryFrac),
      let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
      let Ω_fin := Ω_mid.removeParentAll aid
      StateWF krate sc.opaqueAdts sc.ext Ω →
      (∀ id, wit.shrReqs id = []) →
      slotRes' = dagEnd_slotRes' wit.slotRes env_exec.innerOrigin outSyms →
      edges' = wit.edges.filter (fun e => e.prodId != aid) →
      ectx' = dagEnd_ectx' wit.ectx aid childIds env_exec.innerOrigin outSyms →
      (∀ B ∈ Ω_fin.abs, B.entries.length = (F_abs' B.id).length) →
      (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
          (B₀.entries.zip (wit.F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
      (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
          (B₀.entries.zip (wit.F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
      (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
          p ∈ B₀.entries.zip (wit.F_abs B₀.id) ∨ p.2 = .none) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω_fin wit.L wit.S slotRes' wit.U edges' ectx' F_abs' wit.shrReqs wit.extShrRetired) :
    let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
    let Ω_fin := Ω_mid.removeParentAll aid
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (execEndAbsBack sc.ctx aid outSyms projLinks childIds env_exec) Ψ -∗
    |={⊤}=> ∃ (env' : SymExecEnv sc.ctx) (wit' : CharonStateWit sc γt Ω_fin env'),
      ⌜wit'.L = wit.L ∧ wit'.S = wit.S ∧
        wit'.slotRes = dagEnd_slotRes' wit.slotRes env_exec.innerOrigin outSyms ∧
        wit'.ectx = dagEnd_ectx' wit.ectx aid childIds env_exec.innerOrigin outSyms ∧
        wit'.edges = wit.edges.filter (fun e => e.prodId != aid)⌝ ∗
      NaPool γt (↑unsyncN) ∗
      CharonStateInterpBody sc γt γf fr Ω_fin env' wit' extPin ∗
      Ψ env' := by
  refine CharonStateInterpBody_endAbsDag_fire_withWire sc γt γf fr Ω Ω_mid env_exec wit
    hA huniq hcanEnd hrel extPin (fun hwf hext => (hside hwf hext).flatMutResolve) ?_ ?_
    (fun _ _ _ _ _ _ _ _ => hnested) hfresh_retired_syms hcompl_disj hextPin_pres
  · intro hwf _ _ hwire hext C hC hCpar ⟨ℓ₀, σ₀, ty₀⟩ hos htb r hr_c hr_ne hcon hgb τ' hm_in
    have hA_mem := dagEnd_findAbs?_mem hA
    have hcan := (RegionAbs.canEndNow_iff A).mp hcanEnd
    have ⟨hinA, _⟩ := ed_release_outSyms_in_A_and_cover hrel
    have ⟨hnoCoP, hnoNonEnd⟩ := (hside hwf hext).noCoParentSlotOverlap C hC hCpar (ℓ₀, σ₀, ty₀) hos htb r hr_c hr_ne hcon
    obtain ⟨_, _, hdisj_w⟩ := hwire.innerIn_backed C hC (env_exec.innerOrigin ℓ₀) r τ' hm_in
    rcases hdisj_w with ⟨P, hP, hPpar, ℓ₁, v₁, ty₁, hbm₁, hpt₁, htb₁, horig₁, hgb₁⟩ | ⟨M, hM, hMpar, hcanM⟩
    · by_cases hPid : P.id = aid
      · rw [hwf.partialWF.abs_eq_of_findAbs? hA hP hPid] at hbm₁
        obtain ⟨v₀, hm₀, hp₀⟩ := hinA (ℓ₀, σ₀, ty₀) hos
        have hℓeq : ℓ₁ = ℓ₀ := Classical.byContradiction fun hne =>
          hwire.borrowMut_origin_inj A hA_mem hcan.1 ℓ₁ v₁ ty₁ hbm₁ hpt₁ htb₁ ℓ₀ v₀ ty₀ hm₀ hp₀ htb hne horig₁
        subst hℓeq
        have hveq : v₁ = v₀ := by
          have hnd_A : (mutBorrowsInAbs A).Nodup := by
            obtain ⟨pre, suf, heq⟩ := List.mem_iff_append.mp hA_mem
            have hnd_all := (SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω).mp hwf.partialWF.uniqueBorrowMut
            have hsub : (mutBorrowsInAbs A).Sublist Ω.allMutBorrows := by
              unfold SymState.allMutBorrows; refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
              rw [heq, List.flatMap_append, List.flatMap_cons]
              exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
            exact hsub.nodup hnd_all
          dsimp only [mutBorrowsInAbs] at hnd_A
          suffices aux : ∀ (es : List AbsProjEntry), (es.flatMap mutBorrowsInAbsEntry).Nodup →
              .borrowMut ℓ₁ v₁ ∈ es → .borrowMut ℓ₁ v₀ ∈ es → v₁ = v₀ from aux A.entries hnd_A hbm₁ hm₀
          intro es; induction es with
          | nil => intro _ h1; cases h1
          | cons e es ih =>
            intro hnd h1 h2; simp only [List.flatMap_cons] at hnd
            rcases List.mem_cons.mp h1 with rfl | h1'
            · rcases List.mem_cons.mp h2 with h2eq | h2'
              · cases h2eq; rfl
              · exfalso; simp only [mutBorrowsInAbsEntry, List.cons_append, List.nodup_cons, List.mem_append] at hnd
                exact hnd.1 (Or.inr (List.mem_flatMap.mpr ⟨.borrowMut ℓ₁ v₀, h2', by simp [mutBorrowsInAbsEntry]⟩))
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exfalso; simp only [mutBorrowsInAbsEntry, List.cons_append, List.nodup_cons, List.mem_append] at hnd
                exact hnd.1 (Or.inr (List.mem_flatMap.mpr ⟨.borrowMut ℓ₁ v₁, h1', by simp [mutBorrowsInAbsEntry]⟩))
              · exact ih ((List.sublist_append_right _ _).nodup hnd) h1' h2'
        subst hveq; rw [hp₀] at hpt₁; cases hpt₁; rw [hgb] at hgb₁; cases hgb₁
      · rw [hnoCoP P hP hPpar hPid ℓ₁ v₁ ty₁ hbm₁ hpt₁ htb₁] at hgb₁; cases hgb₁
    · rw [hnoNonEnd hgb M hM hMpar] at hcanM; cases hcanM
  · intro hwf _ _ _ hext C hC hCpar P hP hPpar hPid _ ℓ v₀ ty₀ hbm hpt htb os hos htb_os r hr_c hr_ne hcon hgb_some
    rw [((hside hwf hext).noCoParentSlotOverlap C hC hCpar os hos htb_os r hr_c hr_ne hcon).1
      P hP hPpar hPid ℓ v₀ ty₀ hbm hpt htb] at hgb_some
    cases hgb_some

/-- `CharonStateInterpBody` wrapper for `ReorgOneWithEnv.endAbsDag` (`extPin`-parameterized). -/
theorem CharonStateInterpBody_endAbsDag_fire_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {TermPost : TerminationInfo → IProp GF}
    {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hside :
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      EndAbsDagSideCond sc hA hcanEnd hrel)
    (hnested : EndAbsDagNestedOutHook sc γt wit.L wit.S wit.slotRes wit.U
      (Ω_mid.removeParentAll aid) outSyms wit.extShrLoans)
    (hfresh_retired_syms : ∀ p ∈ outSyms,
      ∀ σ₀ e, wit.Γ_symB.get? σ₀ = some e →
        e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀)
    (hcompl_disj : ∀ p ∈ outSyms, p.2.2.hasBorrows = true → p.2.1 ∉ wit.complSyms)
    (hextPin_pres : ∀ (slotRes' : SlotResMap sc.ctx GF) (edges' : List (HandoffEdge sc.ctx GF))
      (ectx' : EdgeResCtx sc.ctx GF) (F_abs' : AbsId → List AbsEntryFrac),
      let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
      let Ω_fin := Ω_mid.removeParentAll aid
      StateWF krate sc.opaqueAdts sc.ext Ω →
      (∀ id, wit.shrReqs id = []) →
      slotRes' = dagEnd_slotRes' wit.slotRes env_exec.innerOrigin outSyms →
      edges' = wit.edges.filter (fun e => e.prodId != aid) →
      ectx' = dagEnd_ectx' wit.ectx aid childIds env_exec.innerOrigin outSyms →
      (∀ B ∈ Ω_fin.abs, B.entries.length = (F_abs' B.id).length) →
      (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
          (B₀.entries.zip (wit.F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
      (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
          (B₀.entries.zip (wit.F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
      (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
          p ∈ B₀.entries.zip (wit.F_abs B₀.id) ∨ p.2 = .none) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω_fin wit.L wit.S slotRes' wit.U edges' ectx' F_abs' wit.shrReqs wit.extShrRetired) :
    let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
    let Ω_fin := Ω_mid.removeParentAll aid
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (execEndAbsBack sc.ctx aid outSyms projLinks childIds env_exec) Ψ -∗
    |={⊤}=> ∃ (env' : SymExecEnv sc.ctx) (wit' : CharonStateWit sc γt Ω_fin env'),
      NaPool γt (↑unsyncN) ∗
      CharonStateInterpBody sc γt γf fr Ω_fin env' wit' extPin ∗
      Ψ env' := by
  iintro Hbody Hpool Hwp
  imod (CharonStateInterpBody_endAbsDag_fire_withPayloads sc γt γf fr Ω Ω_mid env_exec wit
      hA huniq hcanEnd hrel extPin hside hnested hfresh_retired_syms hcompl_disj hextPin_pres)
      $$ Hbody Hpool Hwp with ⟨%env', %wit', _, Hpool', Hbody', Hψ⟩
  imodintro; iexists env', wit'; iframe Hpool' Hbody' Hψ

/-- Fixed-state default-hook specialization of `CharonStateInterpBody_endAbsDag_fire_withExtPin`. -/
theorem CharonStateInterpBody_endAbsDag_fire
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {TermPost : TerminationInfo → IProp GF}
    {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hside : StateWF krate sc.opaqueAdts sc.ext Ω → EndAbsDagSideCond sc hA hcanEnd hrel)
    (hnested : EndAbsDagNestedOutHook sc γt wit.L wit.S wit.slotRes wit.U
      (Ω_mid.removeParentAll aid) outSyms wit.extShrLoans)
    (hfresh_retired_syms : ∀ p ∈ outSyms,
      ∀ σ₀ e, wit.Γ_symB.get? σ₀ = some e →
        e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀)
    (hcompl_disj : ∀ p ∈ outSyms, p.2.2.hasBorrows = true → p.2.1 ∉ wit.complSyms) :
    let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
    let Ω_fin := Ω_mid.removeParentAll aid
    CharonStateInterpBody sc γt γf fr Ω env_exec wit -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (execEndAbsBack sc.ctx aid outSyms projLinks childIds env_exec) Ψ -∗
    |={⊤}=> ∃ (env' : SymExecEnv sc.ctx) (wit' : CharonStateWit sc γt Ω_fin env'),
      NaPool γt (↑unsyncN) ∗
      CharonStateInterpBody sc γt γf fr Ω_fin env' wit' ∗
      Ψ env' :=
  CharonStateInterpBody_endAbsDag_fire_withExtPin sc γt γf fr Ω Ω_mid env_exec wit
    hA huniq hcanEnd hrel (fun _ _ _ _ _ _ _ _ _ _ => True) (fun hwf _ => hside hwf)
    hnested hfresh_retired_syms hcompl_disj (by intros; trivial)

/-- Phase-2 sealed `CharonStateInterp` soundness for DAG abstraction ending (`ReorgOneWithEnv.endAbsDag`),
    with **zero** `∀ wit` side conditions: ghost-evacuates `outSyms` out of `complSyms` first
    (`dag_evacuate_complSyms_list`), then evacuates retired plain `.sym`s out of `Γ_symB`
    (`CharonStateInterpBody_evacuateSyms`), and fires `CharonStateInterpBody_endAbsDag_fire_withPayloads`. -/
theorem CharonStateInterp_endAbsDag_fire_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {TermPost : TerminationInfo → IProp GF}
    {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hside :
      StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndAbsDagSideCond sc hA hcanEnd hrel)
    (hnested_all : ∀ L S slotRes U extShrLoans,
      EndAbsDagNestedOutHook sc γt L S slotRes U (Ω_mid.removeParentAll aid) outSyms extShrLoans)
    (hextPin_pres : ∀ L S slotRes U edges ectx F_abs shrReqs extRet
      (slotRes' : SlotResMap sc.ctx GF) (edges' : List (HandoffEdge sc.ctx GF))
      (ectx' : EdgeResCtx sc.ctx GF) (F_abs' : AbsId → List AbsEntryFrac),
      let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
      let Ω_fin := Ω_mid.removeParentAll aid
      StateWF krate sc.opaqueAdts sc.ext Ω →
      (∀ id, shrReqs id = []) →
      slotRes' = dagEnd_slotRes' slotRes env_exec.innerOrigin outSyms →
      edges' = edges.filter (fun e => e.prodId != aid) →
      ectx' = dagEnd_ectx' ectx aid childIds env_exec.innerOrigin outSyms →
      (∀ B ∈ Ω_fin.abs, B.entries.length = (F_abs' B.id).length) →
      (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
      (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
      (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
          p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) →
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin Ω_fin L S slotRes' U edges' ectx' F_abs' shrReqs extRet) :
    let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
    let Ω_fin := Ω_mid.removeParentAll aid
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (execEndAbsBack sc.ctx aid outSyms projLinks childIds env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
      NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr Ω_fin env' extPin ∗
      Ψ env' := by
  intro childIds Ω_fin
  iintro Hcsi Hpool Hwp
  irevert Hpool Hwp
  istop
  refine CharonStateInterp_elim fun wit => ?_
  iintro Hbody Hpool Hwp
  icases dag_evacuate_complSyms_list sc γt γf fr Ω env_exec (outSyms.map (·.2.1)) extPin
      (outSyms.map (·.2.1)) wit (fun _ h => h) $$ Hbody with
    ⟨%wit₁, %⟨hcomp_out, _⟩, Hbody₁⟩
  icases CharonStateInterpBody_evacuateSyms sc γt γf fr Ω env_exec wit₁ (outSyms.map (·.2.1)) extPin $$ Hbody₁ with
    ⟨%wit₀, %⟨hevac, _, _, _, _, _, _, _, _, _, hcomp_eq, _⟩, Hbody₀⟩
  imod (CharonStateInterpBody_endAbsDag_fire_withPayloads sc γt γf fr Ω Ω_mid env_exec wit₀
      hA huniq hcanEnd hrel extPin
      (fun hwf hext => hside hwf wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired hext)
      (hnested_all wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.extShrLoans)
      (fun p hp σ₀ e hg => hevac σ₀ e hg p.2.1 (List.mem_map_of_mem hp))
      (fun p hp _ => hcomp_eq ▸ hcomp_out p.2.1 (List.mem_map_of_mem hp))
      (hextPin_pres wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired))
      $$ Hbody₀ Hpool Hwp with ⟨%env', %wit', _, Hpool', Hbody', Hψ⟩
  imodintro; iexists env'
  isplitl [Hpool']; { iexact Hpool' }
  isplitr [Hψ]; { iapply (CharonStateInterp_intro wit'); iexact Hbody' }
  iexact Hψ

/-- Fixed-state default-hook specialization of `CharonStateInterp_endAbsDag_fire_withExtPin`. -/
theorem CharonStateInterp_endAbsDag_fire
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {TermPost : TerminationInfo → IProp GF}
    {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hside : StateWF krate sc.opaqueAdts sc.ext Ω → EndAbsDagSideCond sc hA hcanEnd hrel)
    (hnested_all : ∀ L S slotRes U extShrLoans,
      EndAbsDagNestedOutHook sc γt L S slotRes U (Ω_mid.removeParentAll aid) outSyms extShrLoans) :
    let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
    let Ω_fin := Ω_mid.removeParentAll aid
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (execEndAbsBack sc.ctx aid outSyms projLinks childIds env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
      NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr Ω_fin env' ∗
      Ψ env' :=
  CharonStateInterp_endAbsDag_fire_withExtPin sc γt γf fr Ω Ω_mid env_exec hA huniq hcanEnd hrel
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun hwf _ _ _ _ _ _ _ _ _ _ => hside hwf) hnested_all
    (by intros; trivial)

/-- Concrete `ReorgRemainingLeafHandlers.endAbsDag_sound` builder (`extHook`-parameterized,
    Option A `[P2-B26-XMOD-1]`, `[P1-B109-2]` receiving `StateWF` and `extHook`). -/
theorem mkEndAbsDagHandler_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hside_endAbsDag : ∀ {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)}
      (_hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
      (hA : Ω.findAbs? aid = some A) (_huniq : Ω.UniqueAbsAt aid)
      (hcanEnd : A.canEndNow = true)
      (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid),
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndAbsDagSideCond sc hA hcanEnd hrel)
    (hnested_endAbsDag : ∀ (γt : LLBCThreadId) {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ L S slotRes U extShrLoans,
        EndAbsDagNestedOutHook sc γt L S slotRes U (Ω_mid.removeParentAll aid) outSyms extShrLoans)
    (hextPin_pres : ∀ (env_exec : SymExecEnv sc.ctx) {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet
        (slotRes' : SlotResMap sc.ctx GF) (edges' : List (HandoffEdge sc.ctx GF))
        (ectx' : EdgeResCtx sc.ctx GF) (F_abs' : AbsId → List AbsEntryFrac),
        let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
        let Ω_fin := Ω_mid.removeParentAll aid
        (∀ id, shrReqs id = []) →
        slotRes' = dagEnd_slotRes' slotRes env_exec.innerOrigin outSyms →
        edges' = edges.filter (fun e => e.prodId != aid) →
        ectx' = dagEnd_ectx' ectx aid childIds env_exec.innerOrigin outSyms →
        (∀ B ∈ Ω_fin.abs, B.entries.length = (F_abs' B.id).length) →
        (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
          (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
            (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
        (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
          (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
            (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
        (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
          ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
            p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω_fin L S slotRes' U edges' ectx' F_abs' shrReqs extRet) :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A →
      Ω.UniqueAbsAt aid →
      A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (execEndAbsBack sc.ctx aid outSyms projLinks
          ((Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id) env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr (Ω_mid.removeParentAll aid) env' extHook) := by
  intro γt γf fr env_exec TermPost Ψ Ω Ω_mid aid A outSyms projLinks hA huniq hcanEnd hrel
  unfold LUpd1 LUpd
  iintro Hcsi Hwp Hframe Hpool
  imod (CharonStateInterp_endAbsDag_fire_withExtPin sc γt γf fr Ω Ω_mid env_exec hA huniq hcanEnd hrel
      extHook (fun hwf => hside_endAbsDag hwf hA huniq hcanEnd hrel)
      (hnested_endAbsDag γt hA huniq hcanEnd hrel)
      (fun L S sr U ed ec Fa sq er sr' ed' ec' Fa' hwf hsq =>
        hextPin_pres env_exec hwf hA huniq hcanEnd hrel L S sr U ed ec Fa sq er sr' ed' ec' Fa' hsq))
      $$ Hcsi Hpool Hwp with ⟨%env', Hpool', Hcsi', Hψ⟩
  imodintro; iframe Hframe Hpool'
  iexists env'; iframe Hψ Hcsi'

/-- Witness-internalized `CharonStateInterp` soundness for DAG abstraction ending
    (`ReorgOneWithEnv.endAbsDag`), extracting `wit₀`, `StateWF`, `SymEnvCoherence`,
    `CharonWireCoherent`, and `extPin` directly from `CharonStateInterp` and discharging
    `flatMutResolve` internally from `EndableFlatMutResolvable` in `extPin` (`0` `hres_pat`). -/
theorem CharonStateInterp_endAbsDag_fire_of_wit_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {TermPost : TerminationInfo → IProp GF}
    {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hendable : ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      ∀ A₀ ∈ Ω.abs, A₀.canEnd = true →
        ∀ ℓ v ty, .borrowMut ℓ v ∈ A₀.entries → v.absBorrowMutPointeeTy? = some ty →
        ty.hasBorrows = false → Nonempty (sc.ctx.carrier ty) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? ty = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore ty = .slice e_sl) → isUnsizedTarget sc.env ty = true))
    (hnoImmutWire : ∀ (wit₀ : CharonStateWit sc γt Ω env_exec),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω
        wit₀.Γ wit₀.Γ_symB wit₀.S wit₀.L env_exec wit₀.vals_symB wit₀.extShrLoans →
      EdgeResCtxWF Ω wit₀.ectx →
      CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
      extPin Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      ∀ C ∈ Ω.abs, aid ∈ C.parents →
        ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
        ∀ r ∈ C.regions, r ≠ .erased → os.2.2.containsRegion r = true →
        os.2.2.giveBackSlotTy? [r] = none →
        ∀ τ', (env_exec.innerOrigin os.1, r, τ') ∉ wit₀.ectx.innerIn C.id)
    (hnoCoParentOriginColl : ∀ (wit₀ : CharonStateWit sc γt Ω env_exec),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω
        wit₀.Γ wit₀.Γ_symB wit₀.S wit₀.L env_exec wit₀.vals_symB wit₀.extShrLoans →
      EdgeResCtxWF Ω wit₀.ectx →
      CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
      extPin Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      ∀ C ∈ Ω.abs, aid ∈ C.parents →
        ∀ P ∈ Ω.abs, P.id ∈ C.parents → P.id ≠ aid → P.canEnd = true →
        ∀ ℓ v₀ ty₀, .borrowMut ℓ v₀ ∈ P.entries →
        v₀.absBorrowMutPointeeTy? = some ty₀ → ty₀.hasBorrows = true →
        ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
        ∀ r ∈ C.regions, r ≠ .erased → os.2.2.containsRegion r = true →
        (ty₀.giveBackSlotTy? [r]).isSome = true →
        env_exec.innerOrigin ℓ ≠ env_exec.innerOrigin os.1)
    (hnested_wit : ∀ (wit₀ : CharonStateWit sc γt Ω env_exec),
      (∀ p ∈ outSyms, p.2.1 ∉ wit₀.complSyms) →
      (∀ p ∈ outSyms, ∀ σ₀ e, wit₀.Γ_symB.get? σ₀ = some e →
        e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀) →
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω
        wit₀.Γ wit₀.Γ_symB wit₀.S wit₀.L env_exec wit₀.vals_symB wit₀.extShrLoans →
      ExtRootLoanMapInj sc.ext Ω sc.sglob wit₀.L →
      EdgeResCtxWF Ω wit₀.ectx →
      CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
      AllShrRefLoansPinned Ω wit₀.Γ_symB wit₀.S wit₀.L (wit₀.ledger.entries.map (·.snap)) wit₀.complSyms →
      UnsizeReadyInv sc.ctx wit₀.slotRes wit₀.L wit₀.U Ω →
      extPin Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      EndAbsDagNestedOutHook sc γt wit₀.L wit₀.S wit₀.slotRes wit₀.U
        (Ω_mid.removeParentAll aid) outSyms wit₀.extShrLoans)
    (hextPin_pres : ∀ L S slotRes U edges ectx F_abs shrReqs extRet
      (slotRes' : SlotResMap sc.ctx GF) (edges' : List (HandoffEdge sc.ctx GF))
      (ectx' : EdgeResCtx sc.ctx GF) (F_abs' : AbsId → List AbsEntryFrac),
      let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
      let Ω_fin := Ω_mid.removeParentAll aid
      StateWF krate sc.opaqueAdts sc.ext Ω →
      (∀ id, shrReqs id = []) →
      slotRes' = dagEnd_slotRes' slotRes env_exec.innerOrigin outSyms →
      edges' = edges.filter (fun e => e.prodId != aid) →
      ectx' = dagEnd_ectx' ectx aid childIds env_exec.innerOrigin outSyms →
      (∀ B ∈ Ω_fin.abs, B.entries.length = (F_abs' B.id).length) →
      (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
      (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
      (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
          p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) →
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin Ω_fin L S slotRes' U edges' ectx' F_abs' shrReqs extRet) :
    let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
    let Ω_fin := Ω_mid.removeParentAll aid
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (execEndAbsBack sc.ctx aid outSyms projLinks childIds env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
      NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr Ω_fin env' extPin ∗
      Ψ env' := by
  intro childIds Ω_fin
  iintro Hcsi Hpool Hwp
  irevert Hpool Hwp
  istop
  refine CharonStateInterp_elim fun wit => ?_
  iintro Hbody Hpool Hwp
  icases dag_evacuate_complSyms_list sc γt γf fr Ω env_exec (outSyms.map (·.2.1)) extPin
      (outSyms.map (·.2.1)) wit (fun _ h => h) $$ Hbody with
    ⟨%wit₁, %⟨hcomp_out, _⟩, Hbody₁⟩
  icases CharonStateInterpBody_evacuateSyms sc γt γf fr Ω env_exec wit₁ (outSyms.map (·.2.1)) extPin $$ Hbody₁ with
    ⟨%wit₀, %⟨hevac, _, _, _, _, _, _, _, _, _, hcomp_eq, _⟩, Hbody₀⟩
  have hcomp_disj_all : ∀ p ∈ outSyms, p.2.1 ∉ wit₀.complSyms :=
    fun p hp => hcomp_eq ▸ hcomp_out p.2.1 (List.mem_map_of_mem hp)
  have hevac_all : ∀ p ∈ outSyms, ∀ σ₀ e, wit₀.Γ_symB.get? σ₀ = some e →
      e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀ :=
    fun p hp σ₀ e hg => hevac σ₀ e hg p.2.1 (List.mem_map_of_mem hp)
  imod (CharonStateInterpBody_endAbsDag_fire_withWire sc γt γf fr Ω Ω_mid env_exec wit₀
      hA huniq hcanEnd hrel extPin
      (fun hwf hext => endAbsDag_flatMutResolve_of_endable sc hA hcanEnd hrel
        (hendable wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired hwf hext))
      (hnoImmutWire wit₀)
      (hnoCoParentOriginColl wit₀)
      (hnested_wit wit₀ hcomp_disj_all hevac_all)
      hevac_all
      (fun p hp _ => hcomp_disj_all p hp)
      (hextPin_pres wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired))
      $$ Hbody₀ Hpool Hwp with ⟨%env', %wit', _, Hpool', Hbody', Hψ⟩
  imodintro; iexists env'
  isplitl [Hpool']; { iexact Hpool' }
  isplitr [Hψ]; { iapply (CharonStateInterp_intro wit'); iexact Hbody' }
  iexact Hψ

/-- Witness-internalized `ReorgRemainingLeafHandlers.endAbsDag_sound` builder (`extHook`-parameterized,
    discharging `flatMutResolve` from `EndableFlatMutResolvable` with `0` `hres_pat`). -/
theorem mkEndAbsDagHandler_of_wit_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hendable : ∀ Ω L S slotRes U edges ectx F_abs shrReqs extRet,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      ∀ A₀ ∈ Ω.abs, A₀.canEnd = true →
        ∀ ℓ v ty, .borrowMut ℓ v ∈ A₀.entries → v.absBorrowMutPointeeTy? = some ty →
        ty.hasBorrows = false → Nonempty (sc.ctx.carrier ty) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? ty = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore ty = .slice e_sl) → isUnsizedTarget sc.env ty = true))
    (hnoImmutWire : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ (wit₀ : CharonStateWit sc γt Ω env_exec),
        StateWF krate sc.opaqueAdts sc.ext Ω →
        SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω
          wit₀.Γ wit₀.Γ_symB wit₀.S wit₀.L env_exec wit₀.vals_symB wit₀.extShrLoans →
        EdgeResCtxWF Ω wit₀.ectx →
        CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
        extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
        ∀ C ∈ Ω.abs, aid ∈ C.parents →
          ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
          ∀ r ∈ C.regions, r ≠ .erased → os.2.2.containsRegion r = true →
          os.2.2.giveBackSlotTy? [r] = none →
          ∀ τ', (env_exec.innerOrigin os.1, r, τ') ∉ wit₀.ectx.innerIn C.id)
    (hnoCoParentOriginColl : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ (wit₀ : CharonStateWit sc γt Ω env_exec),
        StateWF krate sc.opaqueAdts sc.ext Ω →
        SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω
          wit₀.Γ wit₀.Γ_symB wit₀.S wit₀.L env_exec wit₀.vals_symB wit₀.extShrLoans →
        EdgeResCtxWF Ω wit₀.ectx →
        CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
        extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
        ∀ C ∈ Ω.abs, aid ∈ C.parents →
          ∀ P ∈ Ω.abs, P.id ∈ C.parents → P.id ≠ aid → P.canEnd = true →
          ∀ ℓ v₀ ty₀, .borrowMut ℓ v₀ ∈ P.entries →
          v₀.absBorrowMutPointeeTy? = some ty₀ → ty₀.hasBorrows = true →
          ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
          ∀ r ∈ C.regions, r ≠ .erased → os.2.2.containsRegion r = true →
          (ty₀.giveBackSlotTy? [r]).isSome = true →
          env_exec.innerOrigin ℓ ≠ env_exec.innerOrigin os.1)
    (hnested_wit : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ (wit₀ : CharonStateWit sc γt Ω env_exec),
        (∀ p ∈ outSyms, p.2.1 ∉ wit₀.complSyms) →
        (∀ p ∈ outSyms, ∀ σ₀ e, wit₀.Γ_symB.get? σ₀ = some e →
          e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀) →
        StateWF krate sc.opaqueAdts sc.ext Ω →
        SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω
          wit₀.Γ wit₀.Γ_symB wit₀.S wit₀.L env_exec wit₀.vals_symB wit₀.extShrLoans →
        ExtRootLoanMapInj sc.ext Ω sc.sglob wit₀.L →
        EdgeResCtxWF Ω wit₀.ectx →
        CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
        AllShrRefLoansPinned Ω wit₀.Γ_symB wit₀.S wit₀.L (wit₀.ledger.entries.map (·.snap)) wit₀.complSyms →
        UnsizeReadyInv sc.ctx wit₀.slotRes wit₀.L wit₀.U Ω →
        extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
        EndAbsDagNestedOutHook sc γt wit₀.L wit₀.S wit₀.slotRes wit₀.U
          (Ω_mid.removeParentAll aid) outSyms wit₀.extShrLoans)
    (hextPin_pres : ∀ (env_exec : SymExecEnv sc.ctx) {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet
        (slotRes' : SlotResMap sc.ctx GF) (edges' : List (HandoffEdge sc.ctx GF))
        (ectx' : EdgeResCtx sc.ctx GF) (F_abs' : AbsId → List AbsEntryFrac),
        let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
        let Ω_fin := Ω_mid.removeParentAll aid
        (∀ id, shrReqs id = []) →
        slotRes' = dagEnd_slotRes' slotRes env_exec.innerOrigin outSyms →
        edges' = edges.filter (fun e => e.prodId != aid) →
        ectx' = dagEnd_ectx' ectx aid childIds env_exec.innerOrigin outSyms →
        (∀ B ∈ Ω_fin.abs, B.entries.length = (F_abs' B.id).length) →
        (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
          (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
            (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
        (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
          (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
            (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
        (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
          ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
            p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω_fin L S slotRes' U edges' ectx' F_abs' shrReqs extRet) :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A →
      Ω.UniqueAbsAt aid →
      A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (execEndAbsBack sc.ctx aid outSyms projLinks
          ((Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id) env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr (Ω_mid.removeParentAll aid) env' extHook) := by
  intro γt γf fr env_exec TermPost Ψ Ω Ω_mid aid A outSyms projLinks hA huniq hcanEnd hrel
  unfold LUpd1 LUpd
  iintro Hcsi Hwp Hframe Hpool
  imod (CharonStateInterp_endAbsDag_fire_of_wit_withExtPin sc γt γf fr Ω Ω_mid env_exec
      hA huniq hcanEnd hrel extHook (hendable Ω)
      (hnoImmutWire γt env_exec hA huniq hcanEnd hrel)
      (hnoCoParentOriginColl γt env_exec hA huniq hcanEnd hrel)
      (hnested_wit γt env_exec hA huniq hcanEnd hrel)
      (fun L S sr U ed ec Fa sq er sr' ed' ec' Fa' hwf hsq =>
        hextPin_pres env_exec hwf hA huniq hcanEnd hrel L S sr U ed ec Fa sq er sr' ed' ec' Fa' hsq))
      $$ Hcsi Hpool Hwp with ⟨%env', Hpool', Hcsi', Hψ⟩
  imodintro; iframe Hframe Hpool'
  iexists env'; iframe Hψ Hcsi'

end EndAbsDagPublicFire

end Aeneas.IrisWP