/-
  Single-Wand DAG Abstraction Ending Soundness
  (`Aeneas.IrisWP.OwnStateDagEnd`, Hybrid Approach C Seam 2).

  Imports `OwnStateDagEndCore` and proves the public DAG abstraction-ending theorems:
  1. `InterpAbsDag_endAbsFlat_fire` (`ReorgOneWithEnv.endAbsFlat`)
  2. `InterpAbsDag_clearAbs_fire` (`StateRelStepWithEnv.clearAbs`)
  3. `InterpAbsDag_endAbsDag_fire` (unified `|childIds| = 0, 1, ≥ 2` for `ReorgOneWithEnv.endAbsDag`)
  4. `InterpAbsShrDag_removeAbs` & `InterpAbsShrDag_endAbs_step`
-/
import Proofs.Aeneas.IrisWP.OwnStateDagEndCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree


/-! ## Section 3: Abstraction Ending (`InterpAbsDag_endAbsFlat_fire`, `InterpAbsDag_clearAbs_fire`, `InterpAbsDag_endAbsDag_fire`) -/

section DagEndFire

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagEnd_allLoans_subset_of_findAbs
    {allowNested : Bool} {aid : AbsId} {Ω Ω_mid : SymState} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hA_mem : A ∈ Ω.abs)
    (hrel : ReleaseAbsEntriesSyms allowNested aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid) :
    ∀ ℓ ∈ Ω_mid.allLoans, ℓ ∈ Ω.allLoans := by
  have hsub_rem : ∀ ℓ₀ ∈ (Ω.removeAbs aid).allLoans, ℓ₀ ∈ Ω.allLoans := fun ℓ₀ hℓ₀ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ₀ ⊢
    rcases hℓ₀ with h | h | h | ⟨B, hB, hBc⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨B, (List.mem_filter.mp hB).1, hBc⟩))
  have hes_mem : ∀ e ∈ A.entries, ∀ ℓ₀, e.containsLoan ℓ₀ = true → ℓ₀ ∈ Ω.allLoans :=
    fun e he ℓ₀ hce => (mem_allLoans_iff_containsLoan Ω ℓ₀).mpr
      (Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, he, hce⟩⟩)))
  exact dagEnd_allLoans_subset_release hrel hsub_rem hes_mem

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagEnd_bindReleasedMutSyms?_stat {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) (Γ Γ' : SymValEnv ctx)
    (outSyms : List (LLBC.Loan × SymId × SymTy))
    (hb : bindReleasedMutSyms? ctx m Γ outSyms = some Γ') :
    Γ'.stat = Γ.stat := by
  induction outSyms generalizing Γ with
  | nil => cases hb; rfl
  | cons p rest ih =>
    simp only [bindReleasedMutSyms?] at hb
    cases hm : m.getTyped? (.loan p.1) p.2.2 <;> rw [hm] at hb <;> try cases hb
    exact ih (Γ.insert p.2.1 p.2.2 _) hb

/-- Flat abstraction ending (`ReorgOneWithEnv.endAbsFlat`): executes `env_exec.backs aid` once,
    binds released mutable borrow symbols into `Γ'`, discharges `projLinks` onto ancestor abstractions,
    returns linear `LoanMutSlotPayload`s for `outSyms`, and preserves the full `InterpAbsDag` header,
    non-active-loan / `.loanShr` / active-loan `.none` `zip` invariants, and fresh symbol absence. -/
theorem InterpAbsDag_endAbsFlat_fire
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω Ω' : SymState} {env_exec : SymExecEnv ctx}
    {aid : AbsId} {A : RegionAbs} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hnd_syms : (outSyms.map (fun p => p.2.1)).Nodup)
    (hnoInWires : ectx.inWiresOf aid = [])
    (hR'_nd : projLinks ≠ [] → ∀ B ∈ (Ω.removeAbs aid).abs, ∀ e ∈ B.entries, e.regions.Nodup)
    (hproj_key_disj : projLinks ≠ [] → ∀ B ∈ (Ω.removeAbs aid).abs, B.entries.Pairwise fun e₁ e₂ =>
      e₁.isActiveLoan = true → e₂.isActiveLoan = true →
      ∀ σ, e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost
      (execEndAbsBack ctx aid outSyms projLinks [] env_exec) Ψ -∗
    |={⊤}=> ∃ (Γ' : SymValEnv ctx) (env' : SymExecEnv ctx) (F_abs' : AbsId → List AbsEntryFrac),
      ⌜env'.vals = Γ' ∧ Γ'.stat = env_exec.vals.stat ∧ env'.innerOrigin = env_exec.innerOrigin ∧
       env'.usedOrigins = env_exec.usedOrigins ∧
       (∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ' σ τ = env_exec.vals σ τ) ∧
       Ω'.abs.map RegionAbs.id = (Ω.removeAbs aid).abs.map RegionAbs.id ∧
       (∀ B ∈ Ω'.abs, B.entries.length = (F_abs' B.id).length) ∧
       (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
         (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
           (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) ∧
       (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
         (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
           (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) ∧
       (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
         ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
           p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) ∧
       (∀ B ∈ Ω'.abs, ∀ e ∈ B.entries, ∀ os ∈ outSyms, e.containsSym os.2.1 = false)⌝ ∗
      NaPool γt (↑unsyncN) ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U (ectx.clearAbs aid) edges F_abs' Ω' env' ∗
      ([∗list] p ∈ outSyms, ∃ a_l1 : ctx.carrier p.2.2,
        ⌜Γ' p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel env ctx bridge p.2.2 a_l1⌝ ∗
        LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan p.1) p.2.2 a_l1) ∗
      Ψ env' := by
  have hAid : A.id = aid := dagEnd_findAbs?_id hA
  have hA_mem : A ∈ Ω.abs := dagEnd_findAbs?_mem hA
  have hcan := RegionAbs.canEndNow_iff A |>.mp hcanEnd
  have hnl : ∀ e ∈ A.entries, e.isActiveLoan = false := (RegionAbs.hasNoLoans_iff A).mp hcan.2.1
  have hflat_noBor : ∀ os ∈ outSyms, os.2.2.hasBorrows = false := by
    have haux : ∀ {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
        {os_l : List (LLBC.Loan × SymId × SymTy)} {pls : List (AbsId × SymId × List RegionVar)},
        ReleaseAbsEntriesSyms false aid Ω₀ es os_l pls Ω₁ → ∀ os ∈ os_l, os.2.2.hasBorrows = false := by
      intro Ω₀ Ω₁ es os_l pls hr
      induction hr with
      | nil _ => intro _ h; cases h
      | borrowShr _ _ ih => exact ih
      | borrowMut _ _ hfl _ _ _ _ _ ih =>
        intro os hos; rcases List.mem_cons.mp hos with rfl | htl; exact hfl rfl; exact ih os htl
      | projBorrows _ _ _ _ _ _ _ ih | symProjBorrow _ _ _ _ _ _ _ ih => exact ih
    exact haux hrel
  have htail_flat : ReleaseSymsTailFresh hrel := by
    have haux : ∀ {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
        {os_l : List (LLBC.Loan × SymId × SymTy)} {pls : List (AbsId × SymId × List RegionVar)}
        (hr : ReleaseAbsEntriesSyms false aid Ω₀ es os_l pls Ω₁),
        ReleaseSymsTailFresh hr := by
      intro Ω₀ Ω₁ es os_l pls hr
      induction hr with
      | nil _ => exact .nil
      | borrowShr hfresh _ ih => exact .borrowShr (hfresh := hfresh) ih
      | borrowMut hty hclean hfl hfa hfs hgt hcov _ ih =>
        exact .borrowMut (hty := hty) (hclean := hclean) (hflat := hfl) (hfreshAnon := hfa)
          (hfreshSym := hfs) (hgtSym := hgt) (hcover := hcov) (fun htb => by rw [hfl rfl] at htb; cases htb) ih
      | projBorrows ha hu he hus hul hm _ ih =>
        exact .projBorrows (hanc := ha) (huniq := hu) (hentries := he)
          (huniqSlot := hus) (huniqLender := hul) (hmask := hm) ih
      | symProjBorrow ha hu he hus hul hm _ ih =>
        exact .symProjBorrow (hanc := ha) (huniq := hu) (hentries := he)
          (huniqSlot := hus) (huniqLender := hul) (hmask := hm) ih
    exact haux hrel
  obtain ⟨ex, Ω_proj, hex_map, hlist_proj, hdep_eq, hex_mem, hfr_out, hsplit_wand⟩ :=
    dagEnd_splitReleaseSyms hrel htail_flat
  have hdep_id : Ω_proj.abs = Ω'.abs := by
    rw [← hdep_eq, dagEnd_depositAll_eq_map]
    have hnil : ∀ B : RegionAbs, dagEnd_childDepositEntries outSyms B = [] := fun B =>
      List.flatMap_eq_nil_iff.mpr fun os hos => by simp [hflat_noBor os hos]
    symm
    refine (List.map_congr_left fun B _ => ?_).trans (List.map_id _)
    simp only [hnil B, List.append_nil]
    split <;> rfl
  have hmasks := dagEndProjLinkList_all_mask hlist_proj
  iintro Hdag Hpool Hwp
  icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF_len, Hdag⟩
  icases InterpAbsDag_split_abs hA huniq $$ Hdag with
    ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, hio, hwire_u, hret_u⟩, HA, Hrem⟩
  have hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup := by
    have hp := (cntPerm_cons_removeAbs_of_findAbs? hA huniq).map RegionAbs.id |>.nodup_iff.mp hwf_c.1
    exact (List.nodup_cons.mp hp).2
  have hF_rem : ∀ B ∈ (Ω.removeAbs aid).abs, B.entries.length = (F_abs B.id).length :=
    fun B hB => hF_len B (List.mem_filter.mp hB).1
  icases dagEnd_unwrap_entry $$ HA with ⟨%held, Hheld, HA_w⟩
  irevert HA_w; unfold InterpAbsDagWand; iintro ⟨%_, Hwand⟩
  have hexIn_nil : edgesExtraIn edges aid = [] :=
    hAid ▸ edgesExtraIn_nil_of_parents_nil hwf_e hwf_c.1 hA_mem hcan.2.2
  let Φ : SlotValMap ctx → IProp GF := fun m_out =>
    Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost
      (match bindReleasedMutSyms? ctx m_out env_exec.vals outSyms with
       | none => Aeneas.ITree.ub "missing abs backward output for loan"
       | some Γ' =>
         let env₁ : SymExecEnv ctx := { env_exec.removeBack A.id with vals := Γ' }
         let env₂ : SymExecEnv ctx := projLinks.foldl (fun eAcc (ancId, σ, R') =>
           eAcc.partialApplyMap ancId (fun
             | .proj σ' r => if σ' == σ && R'.contains r then m_out (.proj σ' r) else none
             | _ => none)) env₁
         pure env₂) Ψ
  have hwp_def :
      Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost
        (execEndAbsBack ctx aid outSyms projLinks [] env_exec) Ψ =
      Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost
        (env_exec.backs A.id (SlotValMap.empty ctx)) Φ := by
    simp only [execEndAbsBack, List.foldl_nil, ← hAid]
    rw [Aeneas.ITree.wpWith_bind_eq]; rfl
  irevert Hwp
  rw [hwp_def]
  iintro Hwp
  have hHin0 : iprop(emp) ⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U (SlotValMap.empty ctx) A.entries :=
    dagEnd_InterpAbsInEntries_emp_of_hasNoLoans env ctx bridge L γt slotRes (U := U) (SlotValMap.empty ctx) hnl
  have hHwin0 : iprop(emp) ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) (SlotValMap.empty ctx) := by
    rw [hAid, hnoInWires, WireSlotBag_nil]
  have hHpar0 : iprop(emp) ⊢@{IProp GF}
      [∗list] pid ∈ A.parents, ectx.edgeRes pid A.id (SlotValMap.empty ctx) := by
    rw [hcan.2.2]; exact (BigSepL.bigSepL_nil (PROP := IProp GF)).2
  have hHexIn0 : iprop(emp) ⊢@{IProp GF}
      [∗list] p ∈ edgesExtraIn edges A.id, p.2 (SlotValMap.empty ctx) := by
    rw [hAid, hexIn_nil]; exact (BigSepL.bigSepL_nil (PROP := IProp GF)).2
  ihave Hin0 := hHin0 $$ [] ; · itrivial
  ihave Hwin0 := hHwin0 $$ [] ; · itrivial
  ihave Hpar0 := hHpar0 $$ [] ; · itrivial
  ihave HexIn0 := hHexIn0 $$ [] ; · itrivial
  imod Hwand $$ %(SlotValMap.empty ctx) %TermPost %Φ
    Hheld Hpool Hin0 Hwin0 Hpar0 HexIn0 Hwp with
    ⟨%m_out, %_, Hpool', Hout, _, _, _, Hwp_rest⟩
  icases hsplit_wand m_out (F_abs aid) $$ Hout with ⟨HoutBag, HprojBags⟩
  icases bindReleasedMutSyms?_some_of_outSymsSlotBag outSyms env_exec.vals hnd_syms $$ HoutBag with
    ⟨%Γ', %⟨hbind, hpres_vals⟩, HoutSyms⟩
  irevert Hwp_rest; dsimp only [Φ]; rw [hbind]; dsimp only; rw [Aeneas.ITree.wpWith_pure]
  iintro Hfupd_ψ; imod Hfupd_ψ with Hψ
  let env₁ : SymExecEnv ctx := { (env_exec.removeBack aid) with vals := Γ' }
  have hrem_env1 :
      ([∗list] B ∈ (Ω.removeAbs aid).abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) ⊢@{IProp GF}
      ([∗list] B ∈ (Ω.removeAbs aid).abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₁ edges B (F_abs B.id)) := by
    refine dagEnd_bigSepL_mono fun B hB => ?_
    have hne : B.id ≠ aid := fun he => by have hb := (List.mem_filter.mp hB).2; simp [he] at hb
    exact OwnAbsDagEntry_congr_back (by simp [env₁, SymExecEnv.removeBack, SymExecEnv.insertBack, hne])
  ihave Hrem1 := hrem_env1 $$ Hrem
  let env₂ : SymExecEnv ctx := (ex.map fun x => (x.1, x.2.1, x.2.2.1)).foldl (fun eAcc (ancId, σ, R') =>
    eAcc.partialApplyMap ancId fun
      | .proj σ' r => if σ' == σ && R'.contains r then m_out (.proj σ' r) else none
      | _ => none) env₁
  have hfold_pres : ∀ (pls : List (AbsId × SymId × List RegionVar)) (e0 : SymExecEnv ctx),
      let e := pls.foldl (fun eAcc (ancId, σ, R') => eAcc.partialApplyMap ancId fun
        | .proj σ' r => if σ' == σ && R'.contains r then m_out (.proj σ' r) else none | _ => none) e0
      e.vals = e0.vals ∧ e.innerOrigin = e0.innerOrigin ∧ e.usedOrigins = e0.usedOrigins ∧
      (∀ bid, bid ∉ pls.map Prod.fst → e.backs bid = e0.backs bid) := by
    intro pls; induction pls with
    | nil => intro e0; exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    | cons p pls ih =>
      intro e0
      have h1 := ih (e0.partialApplyMap p.1 fun
        | .proj σ' r => if σ' == p.2.1 && p.2.2.contains r then m_out (.proj σ' r) else none | _ => none)
      refine ⟨h1.1, h1.2.1, h1.2.2.1, fun bid hnot => ?_⟩
      have h2 := h1.2.2.2 bid (fun hm => hnot (.tail _ hm))
      have hne : (bid == p.1) = false := beq_false_of_ne fun he => hnot (he ▸ .head _)
      dsimp only [SymExecEnv.partialApplyMap, SymExecEnv.insertBack] at h2
      rw [hne] at h2; exact h2
  have ⟨hvals2, hio2, hused2, hbacks2⟩ := hfold_pres (ex.map fun x => (x.1, x.2.1, x.2.2.1)) env₁
  have ⟨hcoh_ex, hcoh', hmut', hfr', hio', hmem_orig⟩ := dagEnd_release_header_pres
    hA_mem hAid hrel hex_map hlist_proj hex_mem hmasks hcoh hmut hfr hio
    (fun _ => rfl) hio2 hused2 hbacks2
  have hne_ex : ex ≠ [] → projLinks ≠ [] := fun hne hnil => hne (by
    rw [← hex_map] at hnil; exact List.map_eq_nil_iff.mp hnil)
  icases dagEnd_applyProjList_fold m_out hwf_c.2.1 (fun e he => (hwf_e e he).1)
      hlist_proj hnd_rem hF_rem (fun h => hR'_nd (hne_ex h)) (fun h => hproj_key_disj (hne_ex h))
      hcoh_ex $$ HprojBags Hrem1 with
    ⟨%F_abs', %⟨hF', hzip_p, hshr_p, hact_p⟩, Hlist_proj⟩
  have ⟨hwf_c', hwf_e_filt⟩ := dagEnd_wf_after_endAbs hA_mem hAid hcan.2.2 hwf_c hwf_e hnd_rem
    hlist_proj (Or.inr ⟨hdep_id.symm, hnoWaiter⟩)
  have hfilt_eq : edges.filter (fun e => e.prodId != aid) = edges := by
    refine List.filter_eq_self.mpr fun e he => bne_iff_ne.mpr fun heq => by
      obtain ⟨_, _, ⟨C₀, hC₀, _, hmem⟩⟩ := hwf_e e he
      exact hnoWaiter C₀ hC₀ (heq ▸ hmem)
  have hwf_e' : HandoffEdgesWF Ω' edges := hfilt_eq ▸ hwf_e_filt
  have hsr' : SlotResEraseCoherent ctx slotRes L U (· ∈ Ω'.allLoans) :=
    hsr.mono_active (dagEnd_allLoans_subset_of_findAbs hA_mem hrel)
  have hwire_u' : ∀ B ∈ Ω'.abs, ∀ o r τ,
      (o, r, τ) ∈ (ectx.clearAbs aid).innerIn B.id ++ (ectx.clearAbs aid).innerOut B.id ++
        (ectx.clearAbs aid).outerPipeIn B.id ++ (ectx.clearAbs aid).outerPipeOut B.id →
      o ∈ env₂.usedOrigins := fun B hB o r τ hm => by
    obtain ⟨B₀, hB₀, hid₀⟩ := hmem_orig B hB
    have hne : B.id ≠ aid := fun he => by
      have hm_id : B.id ∈ (Ω.removeAbs aid).abs.map RegionAbs.id := by
        rw [← dagEndProjLinkList_map_id hlist_proj, hdep_id]; exact List.mem_map_of_mem hB
      rw [List.mem_map] at hm_id; rcases hm_id with ⟨B₁, hB₁, hid₁⟩
      have hb := (List.mem_filter.mp hB₁).2; simp [hid₁, he] at hb
    have hm' : (o, r, τ) ∈ ectx.innerIn B₀.id ++ ectx.innerOut B₀.id ++ ectx.outerPipeIn B₀.id ++ ectx.outerPipeOut B₀.id := by
      rw [hid₀]; simpa only [EdgeResCtx.clearAbs, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] using hm
    rw [hused2]; exact hwire_u B₀ hB₀ o r τ hm'
  have hret_u' : ∀ B ∈ Ω'.abs, ∀ k ∈ (ectx.clearAbs aid).retiredWires B.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env₂.usedOrigins := fun B hB k hk o r hko => by
    obtain ⟨B₀, hB₀, hid₀⟩ := hmem_orig B hB
    have hne : B.id ≠ aid := fun he => by
      have hm_id : B.id ∈ (Ω.removeAbs aid).abs.map RegionAbs.id := by
        rw [← dagEndProjLinkList_map_id hlist_proj, hdep_id]; exact List.mem_map_of_mem hB
      rw [List.mem_map] at hm_id; rcases hm_id with ⟨B₁, hB₁, hid₁⟩
      have hb := (List.mem_filter.mp hB₁).2; simp [hid₁, he] at hb
    have hk' : k ∈ ectx.retiredWires B₀.id := by
      rw [hid₀]; simpa only [EdgeResCtx.clearAbs, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] using hk
    rw [hused2]; exact hret_u B₀ hB₀ k hk' o r hko
  have hlist_clear :
      ([∗list] B ∈ Ω_proj.abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₂ edges B (F_abs' B.id)) ⊢@{IProp GF}
      ([∗list] B ∈ Ω_proj.abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U (ectx.clearAbs aid) env₂ edges B (F_abs' B.id)) := by
    refine dagEnd_bigSepL_mono fun B hB => ?_
    obtain ⟨B₀, hB₀, hid₀, _, _⟩ := (dagEndProjLinkList_mem_id_parents hlist_proj).1 B hB
    have hB₀_mem := (List.mem_filter.mp hB₀).1
    have hne : B.id ≠ aid := fun he => by
      have hb := (List.mem_filter.mp hB₀).2; simp [hid₀, he] at hb
    have hcons : ectx.consumers B.id = (ectx.clearAbs aid).consumers B.id := by
      dsimp only [EdgeResCtx.clearAbs]
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      symm
      refine List.filter_eq_self.mpr fun cid hcid => bne_iff_ne.mpr fun hca => by
        rw [hca] at hcid
        obtain ⟨C₀, hC₀, hc₀, hmem⟩ := ((hwf_c.2.2.1 B₀ hB₀_mem).2 aid).mp (hid₀ ▸ hcid)
        have hCA := hwf_c.abs_unique hC₀ hA_mem (hc₀.trans hAid.symm)
        subst hCA; rw [hcan.2.2] at hmem; cases hmem
    exact OwnAbsDagEntry_congr_ectx
      (by simp [EdgeResCtx.inWiresOf, EdgeResCtx.clearAbs, hne])
      (by simp [EdgeResCtx.outWiresOf, EdgeResCtx.clearAbs, hne])
      (by simp [EdgeResCtx.clearAbs, hne])
      hcons
      (fun _ _ _ => .rfl)
      (fun _ _ _ => .rfl)
  ihave Hlist_fin := hlist_clear $$ Hlist_proj
  have hmap_id : Ω'.abs.map RegionAbs.id = (Ω.removeAbs aid).abs.map RegionAbs.id := by
    rw [← hdep_id]; exact dagEndProjLinkList_map_id hlist_proj
  have hnoSym_out : ∀ B ∈ Ω'.abs, ∀ e ∈ B.entries, ∀ os ∈ outSyms, e.containsSym os.2.1 = false := by
    intro B hB e he os hos
    have hfalse := hfr_out B (hdep_id ▸ hB) os hos
    cases hc : e.containsSym os.2.1 with
    | false => rfl
    | true => exact absurd (hfalse.symm.trans (List.any_eq_true.mpr ⟨e, he, hc⟩)) Bool.false_ne_true
  imodintro
  iexists Γ', env₂, F_abs'
  isplitr
  · ipureintro
    exact ⟨hvals2, dagEnd_bindReleasedMutSyms?_stat m_out env_exec.vals Γ' outSyms hbind,
      hio2, hused2, hpres_vals.2, hmap_id, (fun B hB => hF' B (hdep_id ▸ hB)),
      (fun B hB B₀ hB₀ hid => hzip_p B (hdep_id ▸ hB) B₀ hB₀ hid),
      (fun B hB B₀ hB₀ hid => hshr_p B (hdep_id ▸ hB) B₀ hB₀ hid),
      (fun B hB B₀ hB₀ hid p hp ha => hact_p B (hdep_id ▸ hB) B₀ hB₀ hid p hp ha),
      hnoSym_out⟩
  iframe Hpool' HoutSyms
  isplitl [Hlist_fin]
  · unfold InterpAbsDag
    isplitr
    · ipureintro; exact ⟨hwf_c', hwf_e', hEnv, hcoh', hmut', hsr', hfr', hio', hwire_u', hret_u'⟩
    · rw [← hdep_id]; iexact Hlist_fin
  · rw [← hex_map, hAid]; iexact Hψ

/-- Clearing an empty parentless abstraction (`StateRelStepWithEnv.clearAbs`):
    direct specialization of `InterpAbsDag_endAbsFlat_fire` preserving `F_abs` directly. -/
theorem InterpAbsDag_clearAbs_fire
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    {aid : AbsId} {A : RegionAbs}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hempty : A.entries = []) (hparents : A.parents = []) (hcan : A.canEnd = true)
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents)
    (hnoInWires : ectx.inWiresOf aid = []) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost
      (execEndAbsBack ctx aid [] [] [] env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv ctx,
      ⌜env'.vals = env_exec.vals ∧ env'.innerOrigin = env_exec.innerOrigin ∧
       env'.usedOrigins = env_exec.usedOrigins⌝ ∗
      NaPool γt (↑unsyncN) ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U (ectx.clearAbs aid) edges F_abs (Ω.removeAbs aid) env' ∗
      Ψ env' := by
  have hAid : A.id = aid := dagEnd_findAbs?_id hA
  have hA_mem : A ∈ Ω.abs := dagEnd_findAbs?_mem hA
  have hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries [] [] (Ω.removeAbs aid) := by
    rw [hempty]; exact .nil _
  iintro Hdag Hpool Hwp
  icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF_len, Hdag⟩
  icases InterpAbsDag_split_abs hA huniq $$ Hdag with
    ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, hio, hwire_u, hret_u⟩, HA, Hrem⟩
  have hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup := by
    have hp := (cntPerm_cons_removeAbs_of_findAbs? hA huniq).map RegionAbs.id |>.nodup_iff.mp hwf_c.1
    exact (List.nodup_cons.mp hp).2
  icases dagEnd_unwrap_entry $$ HA with ⟨%held, Hheld, HA_w⟩
  irevert HA_w; unfold InterpAbsDagWand; iintro ⟨%_, Hwand⟩
  have hexIn_nil : edgesExtraIn edges aid = [] :=
    hAid ▸ edgesExtraIn_nil_of_parents_nil hwf_e hwf_c.1 hA_mem hparents
  let env' := env_exec.removeBack aid
  let Φ : SlotValMap ctx → IProp GF := fun _ =>
    Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (pure env') Ψ
  have hwp_def :
      Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost
        (execEndAbsBack ctx aid [] [] [] env_exec) Ψ =
      Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost
        (env_exec.backs A.id (SlotValMap.empty ctx)) Φ := by
    simp only [execEndAbsBack, bindReleasedMutSyms?, List.foldl_nil, ← hAid]
    rw [Aeneas.ITree.wpWith_bind_eq]; congr 1; funext _; dsimp only [Φ, env', SymExecEnv.removeBack, SymExecEnv.insertBack]; rw [hAid]
  irevert Hwp; rw [hwp_def]; iintro Hwp
  have hHin0 : iprop(emp) ⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U (SlotValMap.empty ctx) A.entries :=
    dagEnd_InterpAbsInEntries_emp_of_hasNoLoans env ctx bridge L γt slotRes (U := U) (SlotValMap.empty ctx)
      (by intro _ hm; rw [hempty] at hm; cases hm)
  have hHwin0 : iprop(emp) ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) (SlotValMap.empty ctx) := by
    rw [hAid, hnoInWires, WireSlotBag_nil]
  have hHpar0 : iprop(emp) ⊢@{IProp GF}
      [∗list] pid ∈ A.parents, ectx.edgeRes pid A.id (SlotValMap.empty ctx) := by
    rw [hparents]; exact (BigSepL.bigSepL_nil (PROP := IProp GF)).2
  have hHexIn0 : iprop(emp) ⊢@{IProp GF}
      [∗list] p ∈ edgesExtraIn edges A.id, p.2 (SlotValMap.empty ctx) := by
    rw [hAid, hexIn_nil]; exact (BigSepL.bigSepL_nil (PROP := IProp GF)).2
  ihave Hin0 := hHin0 $$ [] ; · itrivial
  ihave Hwin0 := hHwin0 $$ [] ; · itrivial
  ihave Hpar0 := hHpar0 $$ [] ; · itrivial
  ihave HexIn0 := hHexIn0 $$ [] ; · itrivial
  imod Hwand $$ %(SlotValMap.empty ctx) %TermPost %Φ
    Hheld Hpool Hin0 Hwin0 Hpar0 HexIn0 Hwp with
    ⟨%m_out, %_, Hpool', _, _, _, _, Hwp_rest⟩
  irevert Hwp_rest; dsimp only [Φ]; rw [Aeneas.ITree.wpWith_pure]; iintro Hwp_rest; imod Hwp_rest with Hψ
  have ⟨_, hcoh', hmut', hfr', hio', _⟩ := dagEnd_release_header_pres
    (env₁ := env') (env₂ := env')
    hA_mem hAid hrel rfl (.nil _) (fun _ h => by cases h) (fun _ h => by cases h) hcoh hmut hfr hio
    (fun _ => rfl) rfl rfl (fun _ _ => rfl)
  have ⟨hwf_c', hwf_e_filt⟩ := dagEnd_wf_after_endAbs hA_mem hAid hparents hwf_c hwf_e hnd_rem
    (.nil _) (Or.inr ⟨rfl, hnoWaiter⟩)
  have hfilt_eq : edges.filter (fun e => e.prodId != aid) = edges := by
    refine List.filter_eq_self.mpr fun e he => bne_iff_ne.mpr fun heq => by
      obtain ⟨_, _, ⟨C₀, hC₀, _, hmem⟩⟩ := hwf_e e he; exact hnoWaiter C₀ hC₀ (heq ▸ hmem)
  have hsr' : SlotResEraseCoherent ctx slotRes L U (· ∈ (Ω.removeAbs aid).allLoans) :=
    hsr.mono_active (dagEnd_allLoans_subset_of_findAbs hA_mem hrel)
  have hwire_u' : ∀ B ∈ (Ω.removeAbs aid).abs, ∀ o r τ,
      (o, r, τ) ∈ (ectx.clearAbs aid).innerIn B.id ++ (ectx.clearAbs aid).innerOut B.id ++
        (ectx.clearAbs aid).outerPipeIn B.id ++ (ectx.clearAbs aid).outerPipeOut B.id →
      o ∈ env'.usedOrigins := fun B hB o r τ hm => by
    have hB_mem := (List.mem_filter.mp hB).1
    have hne : B.id ≠ aid := fun he => by have hb := (List.mem_filter.mp hB).2; simp [he] at hb
    exact hwire_u B hB_mem o r τ (by simpa only [EdgeResCtx.clearAbs, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] using hm)
  have hret_u' : ∀ B ∈ (Ω.removeAbs aid).abs, ∀ k ∈ (ectx.clearAbs aid).retiredWires B.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins := fun B hB k hk o r hko => by
    have hB_mem := (List.mem_filter.mp hB).1
    have hne : B.id ≠ aid := fun he => by have hb := (List.mem_filter.mp hB).2; simp [he] at hb
    exact hret_u B hB_mem k (by simpa only [EdgeResCtx.clearAbs, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] using hk) o r hko
  have hlist_fin :
      ([∗list] B ∈ (Ω.removeAbs aid).abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) ⊢@{IProp GF}
      ([∗list] B ∈ (Ω.removeAbs aid).abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U (ectx.clearAbs aid) env' edges B (F_abs B.id)) := by
    refine dagEnd_bigSepL_mono fun B hB => ?_
    have hB_mem := (List.mem_filter.mp hB).1
    have hne : B.id ≠ aid := fun he => by have hb := (List.mem_filter.mp hB).2; simp [he] at hb
    have hcons : ectx.consumers B.id = (ectx.clearAbs aid).consumers B.id := by
      dsimp only [EdgeResCtx.clearAbs]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; symm
      refine List.filter_eq_self.mpr fun cid hcid => bne_iff_ne.mpr fun hca => by
        rw [hca] at hcid; obtain ⟨C₀, hC₀, hc₀, hmem⟩ := ((hwf_c.2.2.1 B hB_mem).2 aid).mp hcid
        have hCA := hwf_c.abs_unique hC₀ hA_mem (hc₀.trans hAid.symm); subst hCA; rw [hparents] at hmem; cases hmem
    refine (OwnAbsDagEntry_congr_ectx
      (by simp [EdgeResCtx.inWiresOf, EdgeResCtx.clearAbs, hne])
      (by simp [EdgeResCtx.outWiresOf, EdgeResCtx.clearAbs, hne])
      (by simp [EdgeResCtx.clearAbs, hne]) hcons (fun _ _ _ => .rfl) (fun _ _ _ => .rfl)).trans ?_
    exact OwnAbsDagEntry_congr_back (by simp [env', SymExecEnv.removeBack, SymExecEnv.insertBack, hne])
  ihave Hlist_fin := hlist_fin $$ Hrem
  imodintro; iexists env'
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  isplitl [Hpool']; · iexact Hpool'
  isplitl [Hlist_fin]
  · unfold InterpAbsDag; isplitr
    · ipureintro; exact ⟨hwf_c', hfilt_eq ▸ hwf_e_filt, hEnv, hcoh', hmut', hsr', hfr', hio', hwire_u', hret_u'⟩
    · iexact Hlist_fin
  · iexact Hψ

private def dagEnd_routeProjOne {ctx : PolyTyCtx Eff krate fd}
    (ℓ_orig : LLBC.Loan) (σ : SymId) (ty : SymTy)
    (rs : List RegionVar) (acc : SlotValMap ctx) : SlotValMap ctx :=
  rs.foldl (fun acc₂ r =>
    match ty.giveBackSlotTy? [r] with
    | some ty_r =>
      match acc₂.getTyped? (.proj σ r) ty_r with
      | some a_r => acc₂.insert (.loanInner ℓ_orig r) ty_r a_r
      | none => acc₂
    | none => acc₂) acc

private theorem dagEnd_eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α), xs.eraseDups.Nodup := by
  intro xs
  have haux : ∀ (n : Nat) (ys : List α), ys.length ≤ n → ys.eraseDups.Nodup := by
    intro n
    induction n with
    | zero =>
      intro ys hle
      cases ys with
      | nil => simp [List.eraseDups]
      | cons _ _ => simp at hle
    | succ n ih =>
      intro ys hle
      cases ys with
      | nil => simp [List.eraseDups]
      | cons y ys =>
        rw [List.eraseDups_cons, List.nodup_cons]
        have hlen_f : (ys.filter (fun z => !(z == y))).length ≤ n := by
          have := List.length_filter_le (fun z => !(z == y)) ys
          simp only [List.length_cons] at hle; omega
        refine ⟨fun hm => ?_, ih _ hlen_f⟩
        have hmem_f := List.mem_eraseDups.mp hm
        have hf := (List.mem_filter.mp hmem_f).2
        simp at hf
  exact haux xs.length xs Nat.le.refl


private theorem dagEnd_routeProjOne_preserves_ne {ctx : PolyTyCtx Eff krate fd}
    (ℓ_orig : LLBC.Loan) (σ : SymId) (ty : SymTy) (k : BackSlotKey) :
    ∀ (rs : List RegionVar) (acc : SlotValMap ctx),
      (∀ r ∈ rs, k ≠ .loanInner ℓ_orig r) →
      dagEnd_routeProjOne ℓ_orig σ ty rs acc k = acc k
  | [], _, _ => rfl
  | r :: rs, acc, hk => by
    dsimp only [dagEnd_routeProjOne] at *
    rw [List.foldl_cons]
    refine (dagEnd_routeProjOne_preserves_ne ℓ_orig σ ty k rs _ (fun r' hr' => hk r' (.tail _ hr'))).trans ?_
    cases ty.giveBackSlotTy? [r] with
    | none => simp only
    | some ty_r =>
      simp only
      cases acc.getTyped? (.proj σ r) ty_r with
      | none => simp only
      | some a_r =>
        simp only [SlotValMap.insert, beq_false_of_ne (hk r (.head _)), Bool.false_eq_true, ↓reduceIte]

private theorem dagEnd_routeProjOne_getTyped? {ctx : PolyTyCtx Eff krate fd}
    (ℓ_orig : LLBC.Loan) (σ : SymId) (ty : SymTy) (r : RegionVar) (ty_r : SymTy)
    (a_r : ctx.carrier ty_r) (hgb : ty.giveBackSlotTy? [r] = some ty_r) :
    ∀ (rs : List RegionVar) (acc : SlotValMap ctx),
      rs.Nodup → r ∈ rs → acc.getTyped? (.proj σ r) ty_r = some a_r →
      (dagEnd_routeProjOne ℓ_orig σ ty rs acc).getTyped? (.loanInner ℓ_orig r) ty_r = some a_r
  | [], _, _, hr, _ => by cases hr
  | r' :: rs, acc, hnd, hr, hget => by
    rw [List.nodup_cons] at hnd
    have hfold : dagEnd_routeProjOne ℓ_orig σ ty (r' :: rs) acc =
        dagEnd_routeProjOne ℓ_orig σ ty rs
          (match ty.giveBackSlotTy? [r'] with
           | some ty_r' => match acc.getTyped? (.proj σ r') ty_r' with
             | some a_r' => acc.insert (.loanInner ℓ_orig r') ty_r' a_r' | none => acc
           | none => acc) := rfl
    rw [hfold]
    rcases List.mem_cons.mp hr with rfl | htl
    · simp only [hgb, hget]
      have hpres : (dagEnd_routeProjOne ℓ_orig σ ty rs
          (acc.insert (.loanInner ℓ_orig r) ty_r a_r)) (.loanInner ℓ_orig r) =
          (acc.insert (.loanInner ℓ_orig r) ty_r a_r) (.loanInner ℓ_orig r) :=
        dagEnd_routeProjOne_preserves_ne ℓ_orig σ ty (.loanInner ℓ_orig r) rs _
          (fun r₀ hr₀ heq => hnd.1 (by cases heq; exact hr₀))
      rw [SlotValMap.getTyped?_congr hpres]
      exact SlotValMap.getTyped?_insert_self acc (.loanInner ℓ_orig r) ty_r a_r
    · have hget' : (match ty.giveBackSlotTy? [r'] with
          | some ty_r' =>
            match acc.getTyped? (.proj σ r') ty_r' with
            | some a_r' => acc.insert (.loanInner ℓ_orig r') ty_r' a_r'
            | none => acc
          | none => acc).getTyped? (.proj σ r) ty_r = some a_r := by
        cases hgb' : ty.giveBackSlotTy? [r'] with
        | none => simp only; exact hget
        | some ty_r' =>
          simp only
          cases hm' : acc.getTyped? (.proj σ r') ty_r' with
          | none => simp only; exact hget
          | some a_r' =>
            simp only
            rw [SlotValMap.getTyped?_insert_ne acc (fun h => by cases h) ty_r' ty_r a_r']
            exact hget
      exact dagEnd_routeProjOne_getTyped? ℓ_orig σ ty r ty_r a_r hgb rs _ hnd.2 htl hget'

private def dagEnd_routeProjToInner {ctx : PolyTyCtx Eff krate fd}
    (innerOrigin : LLBC.Loan → LLBC.Loan)
    (outSyms : List (LLBC.Loan × SymId × SymTy)) (m_c : SlotValMap ctx) : SlotValMap ctx :=
  outSyms.foldl (fun acc (ℓ, σ, ty) =>
    if ty.hasBorrows then
      dagEnd_routeProjOne (innerOrigin ℓ) σ ty (ty.allRegions.eraseDups.filter (· != .erased)) acc
    else acc) m_c

private theorem dagEnd_routeProjToInner_preserves_ne {ctx : PolyTyCtx Eff krate fd}
    (innerOrigin : LLBC.Loan → LLBC.Loan) (k : BackSlotKey) :
    ∀ (outSyms : List (LLBC.Loan × SymId × SymTy)) (m_c : SlotValMap ctx),
      (∀ os ∈ outSyms, os.2.2.hasBorrows = true → ∀ r ∈ os.2.2.allRegions, r ≠ .erased →
        k ≠ .loanInner (innerOrigin os.1) r) →
      dagEnd_routeProjToInner innerOrigin outSyms m_c k = m_c k
  | [], _, _ => rfl
  | (ℓ, σ, ty) :: rest, m_c, hk => by
    dsimp only [dagEnd_routeProjToInner] at *
    rw [List.foldl_cons]
    refine (dagEnd_routeProjToInner_preserves_ne innerOrigin k rest _
      (fun os hos => hk os (.tail _ hos))).trans ?_
    by_cases htb : ty.hasBorrows = true
    · simp only [htb, ↓reduceIte]
      exact dagEnd_routeProjOne_preserves_ne (innerOrigin ℓ) σ ty k _ m_c fun r hr => by
        simp only [List.mem_filter, List.mem_eraseDups, bne_iff_ne] at hr
        exact hk (ℓ, σ, ty) (.head _) htb r hr.1 hr.2
    · simp [htb]

private theorem dagEnd_routeProjToInner_getTyped? {ctx : PolyTyCtx Eff krate fd}
    (innerOrigin : LLBC.Loan → LLBC.Loan)
    (ℓ : LLBC.Loan) (σ : SymId) (ty : SymTy) (r : RegionVar) (ty_r : SymTy)
    (a_r : ctx.carrier ty_r)
    (htb : ty.hasBorrows = true) (hr : r ∈ ty.allRegions) (hne : r ≠ .erased)
    (hgb : ty.giveBackSlotTy? [r] = some ty_r) :
    ∀ (outSyms : List (LLBC.Loan × SymId × SymTy)) (m_c : SlotValMap ctx),
      ((outSyms.filter (·.2.2.hasBorrows)).map (fun p => innerOrigin p.1)).Nodup →
      (ℓ, σ, ty) ∈ outSyms →
      m_c.getTyped? (.proj σ r) ty_r = some a_r →
      (dagEnd_routeProjToInner innerOrigin outSyms m_c).getTyped? (.loanInner (innerOrigin ℓ) r) ty_r = some a_r
  | [], _, _, hmem, _ => by cases hmem
  | (ℓ₀, σ₀, ty₀) :: rest, m_c, hnd, hmem, hget => by
    have hfold : dagEnd_routeProjToInner innerOrigin ((ℓ₀, σ₀, ty₀) :: rest) m_c =
        dagEnd_routeProjToInner innerOrigin rest
          (if ty₀.hasBorrows then dagEnd_routeProjOne (innerOrigin ℓ₀) σ₀ ty₀
            (ty₀.allRegions.eraseDups.filter (· != .erased)) m_c else m_c) := rfl
    rw [hfold]
    rcases List.mem_cons.mp hmem with hhd | htl
    · cases hhd
      simp only [htb, ↓reduceIte]
      have hnd_filt : (((ℓ, σ, ty) :: rest).filter (·.2.2.hasBorrows)) =
          (ℓ, σ, ty) :: rest.filter (·.2.2.hasBorrows) := by simp [htb]
      rw [hnd_filt, List.map_cons, List.nodup_cons] at hnd
      have h1 : (dagEnd_routeProjOne (innerOrigin ℓ) σ ty
          (ty.allRegions.eraseDups.filter (· != .erased)) m_c).getTyped? (.loanInner (innerOrigin ℓ) r) ty_r =
          some a_r := by
        refine dagEnd_routeProjOne_getTyped? (innerOrigin ℓ) σ ty r ty_r a_r hgb _ m_c ?_ ?_ hget
        · exact (dagEnd_eraseDups_nodup _).sublist List.filter_sublist
        · simp [List.mem_filter, List.mem_eraseDups, bne_iff_ne, hr, hne]
      have hpres := dagEnd_routeProjToInner_preserves_ne innerOrigin (.loanInner (innerOrigin ℓ) r) rest
        (dagEnd_routeProjOne (innerOrigin ℓ) σ ty (ty.allRegions.eraseDups.filter (· != .erased)) m_c)
        (fun os hos hos_tb r₀ _ _ heq =>
          hnd.1 (List.mem_map.mpr ⟨os, List.mem_filter.mpr ⟨hos, hos_tb⟩,
            (BackSlotKey.loanInner.inj heq).1.symm⟩))
      rw [SlotValMap.getTyped?_congr hpres]; exact h1
    · by_cases htb₀ : ty₀.hasBorrows = true
      · have hnd' : ((rest.filter (·.2.2.hasBorrows)).map (fun p => innerOrigin p.1)).Nodup := by
          have h1 : ((ℓ₀, σ₀, ty₀) :: rest).filter (·.2.2.hasBorrows) =
              (ℓ₀, σ₀, ty₀) :: rest.filter (·.2.2.hasBorrows) := by simp [htb₀]
          rw [h1, List.map_cons, List.nodup_cons] at hnd; exact hnd.2
        simp only [htb₀, ↓reduceIte]
        have hget' : (dagEnd_routeProjOne (innerOrigin ℓ₀) σ₀ ty₀
            (ty₀.allRegions.eraseDups.filter (· != .erased)) m_c).getTyped? (.proj σ r) ty_r = some a_r := by
          have hpr := dagEnd_routeProjOne_preserves_ne (innerOrigin ℓ₀) σ₀ ty₀ (.proj σ r)
            (ty₀.allRegions.eraseDups.filter (· != .erased)) m_c (fun _ _ h => by cases h)
          rw [SlotValMap.getTyped?_congr hpr]; exact hget
        exact dagEnd_routeProjToInner_getTyped? innerOrigin ℓ σ ty r ty_r a_r htb hr hne hgb
          rest _ hnd' htl hget'
      · have hnd' : ((rest.filter (·.2.2.hasBorrows)).map (fun p => innerOrigin p.1)).Nodup := by
          have h1 : ((ℓ₀, σ₀, ty₀) :: rest).filter (·.2.2.hasBorrows) =
              rest.filter (·.2.2.hasBorrows) := by simp [htb₀]
          rw [h1] at hnd; exact hnd
        simp only [htb₀, Bool.false_eq_true, ↓reduceIte]
        exact dagEnd_routeProjToInner_getTyped? innerOrigin ℓ σ ty r ty_r a_r htb hr hne hgb
          rest m_c hnd' htl hget

private theorem dagEnd_routeProjToInner_bag
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    (innerOrigin : LLBC.Loan → LLBC.Loan)
    (outSyms : List (LLBC.Loan × SymId × SymTy)) (C : RegionAbs)
    (m_edge m_c : SlotValMap ctx)
    (hedge_noInner : ∀ ℓ r, m_edge (.loanInner ℓ r) = none)
    (hdisj_outSyms : ((outSyms.filter (·.2.2.hasBorrows)).map (fun p => innerOrigin p.1)).Nodup)
    (hslot_route : ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
      ∀ r ∈ os.2.2.allRegions, r ≠ .erased → ∀ τ_s, os.2.2.giveBackSlotTy? [r] = some τ_s →
      ∀ a : ctx.carrier τ_s, slotRes (.proj os.2.1 r) τ_s a ⊢@{IProp GF} slotRes (.loanInner (innerOrigin os.1) r) τ_s a) :
    InterpAbsInEntries env ctx bridge L γt slotRes U m_c (dagEnd_childDepositEntries outSyms C) ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U (dagEnd_routedInnerKeys innerOrigin outSyms C)
        (m_edge.union (dagEnd_routeProjToInner innerOrigin outSyms m_c)) := by
  let m_fin := m_edge.union (dagEnd_routeProjToInner innerOrigin outSyms m_c)
  have hmem_of_cpr : ∀ (ty : SymTy) (r : RegionVar), r ∈ childProjRegs ty C → r ∈ ty.allRegions ∧ r ≠ .erased := by
    intro ty r hr
    simp only [childProjRegs, List.mem_eraseDups, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hr
    exact ⟨(SymTy.containsRegion_iff_mem_allRegions r ty).mp hr.2.2, hr.2.1⟩
  have hregs : ∀ (ℓ : LLBC.Loan) (σ : SymId) (ty : SymTy),
      (ℓ, σ, ty) ∈ outSyms → ty.hasBorrows = true →
      ∀ (rs : List RegionVar), (∀ r ∈ rs, r ∈ ty.allRegions ∧ r ≠ .erased) →
      WireSlotBag env ctx bridge L γt slotRes U
        (rs.filterMap fun r => (ty.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)) m_c ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U
        (rs.filterMap fun r => (ty.giveBackSlotTy? [r]).map fun τ_s => (.loanInner (innerOrigin ℓ) r, τ_s))
        m_fin := by
    intro ℓ σ ty hos htb rs hrs
    induction rs with
    | nil => simp only [List.filterMap_nil, WireSlotBag_nil]; exact .rfl
    | cons r rs ih =>
      simp only [List.filterMap_cons]
      cases hgb : ty.giveBackSlotTy? [r] with
      | none =>
        simp only [Option.map_none]
        exact ih fun r' hr' => hrs r' (.tail _ hr')
      | some τ_s =>
        simp only [Option.map_some]
        refine (WireSlotBag_cons env ctx bridge L γt slotRes (.proj σ r, τ_s) _ m_c).1.trans ?_
        refine (BI.sep_mono ?_ (ih fun r' hr' => hrs r' (.tail _ hr'))).trans
          (WireSlotBag_cons env ctx bridge L γt slotRes (.loanInner (innerOrigin ℓ) r, τ_s) _ m_fin).2
        dsimp only [SlotResEntry]
        iintro ⟨%a, %⟨hg, hbr⟩, Hpay⟩
        have ⟨hr_all, hr_ne⟩ := hrs r (.head _)
        have hg_route := dagEnd_routeProjToInner_getTyped? innerOrigin ℓ σ ty r τ_s a htb hr_all hr_ne hgb
          outSyms m_c hdisj_outSyms hos hg
        have hg_fin : m_fin.getTyped? (.loanInner (innerOrigin ℓ) r) τ_s = some a := by
          have hu : m_fin (.loanInner (innerOrigin ℓ) r) =
              dagEnd_routeProjToInner innerOrigin outSyms m_c (.loanInner (innerOrigin ℓ) r) :=
            SlotValMap.union_eq_right (hedge_noInner (innerOrigin ℓ) r)
          rw [SlotValMap.getTyped?_congr hu]; exact hg_route
        iexists a; isplitr; · ipureintro; exact ⟨hg_fin, hbr⟩
        dsimp only [LoanMutSlotPayload]
        iapply (hslot_route (ℓ, σ, ty) hos htb r hr_all hr_ne τ_s hgb a); iexact Hpay
  have haux : ∀ (os : List (LLBC.Loan × SymId × SymTy)),
      (∀ x ∈ os, x ∈ outSyms) →
      InterpAbsInEntries env ctx bridge L γt slotRes U m_c (dagEnd_childDepositEntries os C) ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U (dagEnd_routedInnerKeys innerOrigin os C) m_fin := by
    intro os hos
    induction os with
    | nil => simp only [dagEnd_childDepositEntries, dagEnd_routedInnerKeys, List.flatMap_nil,
        InterpAbsInEntries, WireSlotBag_nil]; iintro _; itrivial
    | cons x rest ih =>
      rcases x with ⟨ℓ, σ, ty⟩
      have Hih := ih (fun y hy => hos y (.tail _ hy))
      by_cases htb : ty.hasBorrows = true
      · by_cases hrc : (childProjRegs ty C).isEmpty = true
        · have hnil : childProjRegs ty C = [] := List.isEmpty_iff.mp hrc
          have hdep_step : dagEnd_childDepositEntries ((ℓ, σ, ty) :: rest) C = dagEnd_childDepositEntries rest C := by
            simp only [dagEnd_childDepositEntries, List.flatMap_cons, htb, ↓reduceIte, hrc, List.nil_append]
          have hkey_step : dagEnd_routedInnerKeys innerOrigin ((ℓ, σ, ty) :: rest) C =
              dagEnd_routedInnerKeys innerOrigin rest C := by
            simp [dagEnd_routedInnerKeys, htb, hnil]
          rw [hdep_step, hkey_step]; exact Hih
        · have hdep_step : dagEnd_childDepositEntries ((ℓ, σ, ty) :: rest) C =
              .projLoans σ ty (childProjRegs ty C) :: dagEnd_childDepositEntries rest C := by
            simp only [dagEnd_childDepositEntries, List.flatMap_cons, htb, ↓reduceIte, hrc,
              Bool.false_eq_true, List.cons_append, List.nil_append]
          have hkey_step : dagEnd_routedInnerKeys innerOrigin ((ℓ, σ, ty) :: rest) C =
              ((childProjRegs ty C).filterMap fun r => (ty.giveBackSlotTy? [r]).map fun τ_s =>
                (.loanInner (innerOrigin ℓ) r, τ_s)) ++ dagEnd_routedInnerKeys innerOrigin rest C := by
            simp [dagEnd_routedInnerKeys, htb]
          rw [hdep_step, hkey_step]
          refine (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (U := U) m_c _).1.trans ?_
          rw [List.flatMap_cons, absInKeysOfEntry]
          refine (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_c).1.trans ?_
          refine .trans ?_ (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_fin).2
          refine BI.sep_mono (hregs ℓ σ ty (hos (ℓ, σ, ty) (.head _)) htb (childProjRegs ty C)
              (fun r hr => hmem_of_cpr ty r hr)) ?_
          exact (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (U := U) m_c _).2.trans Hih
      · have hdep_step : dagEnd_childDepositEntries ((ℓ, σ, ty) :: rest) C = dagEnd_childDepositEntries rest C := by
          simp [dagEnd_childDepositEntries, htb]
        have hkey_step : dagEnd_routedInnerKeys innerOrigin ((ℓ, σ, ty) :: rest) C =
            dagEnd_routedInnerKeys innerOrigin rest C := by
          simp [dagEnd_routedInnerKeys, htb]
        rw [hdep_step, hkey_step]; exact Hih
  exact haux outSyms (fun _ h => h)

omit [LLBCBaseGS GF] in
private theorem dagEnd_filter_consId_perm_flatMap {ctx : PolyTyCtx Eff krate fd}
    (edges : List (HandoffEdge ctx GF)) (aid : AbsId) :
    ∀ (cs : List AbsId), cs.Nodup →
      (∀ e ∈ edges, e.prodId = aid → e.consId ∈ cs) →
      (edges.filter (fun e => e.prodId == aid)).Perm
        (cs.flatMap (fun cid => edges.filter (fun e => e.prodId == aid && e.consId == cid)))
  | [], _, hcov => by
    have hnil : edges.filter (fun e => e.prodId == aid) = [] :=
      List.filter_eq_nil_iff.mpr fun e he hpe => by
        exact absurd (hcov e he (beq_iff_eq.mp hpe)) (by simp)
    rw [hnil]; exact .refl _
  | cid :: cs, hnd, hcov => by
    rw [List.nodup_cons] at hnd
    have hp := dagEnd_perm_filter (fun e : HandoffEdge ctx GF => e.consId == cid)
      (edges.filter (fun e => e.prodId == aid))
    have h1 : (edges.filter (fun e => e.prodId == aid)).filter (fun e => e.consId == cid) =
        edges.filter (fun e => e.prodId == aid && e.consId == cid) := by
      rw [List.filter_filter]; refine List.filter_congr fun e _ => by simp [Bool.and_comm]
    have h2 : ((edges.filter (fun e => e.prodId == aid)).filter (fun e => !(e.consId == cid))).Perm
        (cs.flatMap (fun c' => edges.filter (fun e => e.prodId == aid && e.consId == c'))) := by
      have ih := dagEnd_filter_consId_perm_flatMap
        (edges.filter (fun e => !(e.consId == cid))) aid cs hnd.2 (fun e he hp_eq => by
          have hm := List.mem_filter.mp he
          have hmem_cs := hcov e hm.1 hp_eq
          rcases List.mem_cons.mp hmem_cs with rfl | htl
          · simp at hm
          · exact htl)
      have hl : (edges.filter (fun e => e.prodId == aid)).filter (fun e => !(e.consId == cid)) =
          (edges.filter (fun e => !(e.consId == cid))).filter (fun e => e.prodId == aid) := by
        rw [List.filter_filter, List.filter_filter]
        refine List.filter_congr fun e _ => by simp [Bool.and_comm]
      have hr : ∀ (xs : List AbsId), (∀ x ∈ xs, x ≠ cid) →
          xs.flatMap (fun c' => (edges.filter (fun e => !(e.consId == cid))).filter
            (fun e => e.prodId == aid && e.consId == c')) =
          xs.flatMap (fun c' => edges.filter (fun e => e.prodId == aid && e.consId == c')) := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons c' cs' ihc =>
          simp only [List.flatMap_cons]
          congr 1
          · rw [List.filter_filter]; refine List.filter_congr fun e _ => ?_
            by_cases hce : (e.consId == c') = true
            · have hne : e.consId ≠ cid := (beq_iff_eq.mp hce) ▸ hxs c' (.head _)
              simp [hce, beq_false_of_ne hne]
            · simp [hce]
          · exact ihc fun x hx => hxs x (.tail _ hx)
      rw [hl, ← hr cs (fun x hx heq => hnd.1 (heq ▸ hx))]; exact ih
    rw [h1] at hp
    rw [List.flatMap_cons]
    exact hp.trans (h2.append_left _)

private theorem dagEnd_preMapBack_fold_pres {ctx : PolyTyCtx Eff krate fd}
    (f_of : AbsId → SlotValMap ctx → SlotValMap ctx) :
    ∀ (cids : List AbsId) (e0 : SymExecEnv ctx),
      let e := cids.foldl (fun eAcc cid => eAcc.preMapBack cid (f_of cid)) e0
      e.vals = e0.vals ∧ e.innerOrigin = e0.innerOrigin ∧ e.usedOrigins = e0.usedOrigins ∧
      (∀ bid, bid ∉ cids → e.backs bid = e0.backs bid)
  | [], e0 => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | cid :: cids, e0 => by
    have ih := dagEnd_preMapBack_fold_pres f_of cids (e0.preMapBack cid (f_of cid))
    refine ⟨ih.1, ih.2.1, ih.2.2.1, fun bid hnot => ?_⟩
    have h1 := ih.2.2.2 bid (fun hm => hnot (.tail _ hm))
    have hne : (bid == cid) = false := beq_false_of_ne (fun heq => hnot (heq ▸ .head _))
    dsimp only [SymExecEnv.preMapBack, SymExecEnv.insertBack] at h1
    rw [hne] at h1; exact h1

private theorem dagEnd_applyChildOuts_fold
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx ectx' : EdgeResCtx ctx GF}
    {edges edges' : List (HandoffEdge ctx GF)}
    (aid : AbsId) (outSyms : List (LLBC.Loan × SymId × SymTy))
    (m_out : SlotValMap ctx) (innerOrigin : LLBC.Loan → LLBC.Loan)
    (hsc_e : EdgeResScoped ectx) (hsc_h : ∀ e ∈ edges, HandoffEdgeScoped e)
    (hdisj_outSyms : ((outSyms.filter (·.2.2.hasBorrows)).map (fun p => innerOrigin p.1)).Nodup)
    (hslot_route : ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
      ∀ r ∈ os.2.2.allRegions, r ≠ .erased → ∀ τ_s, os.2.2.giveBackSlotTy? [r] = some τ_s →
      ∀ a : ctx.carrier τ_s, slotRes (.proj os.2.1 r) τ_s a ⊢@{IProp GF} slotRes (.loanInner (innerOrigin os.1) r) τ_s a)
    (hedges'_eq : edges' = edges.filter (fun e => e.prodId != aid))
    (hdom_out : ∀ o r, m_out (.outerToPipe o r) ≠ none →
      (∃ τ, (o, r, τ) ∈ ectx.outerPipeOut aid) ∨ (.outerToPipe o r) ∈ ectx.retiredWires aid) :
    ∀ (cs : List RegionAbs) (env_cur : SymExecEnv ctx) (F_cur : AbsId → List AbsEntryFrac),
      env_cur.innerOrigin = innerOrigin →
      (cs.map RegionAbs.id).Nodup →
      (∀ C ∈ cs, ∀ x ∈ ectx'.outerPipeIn C.id, (.outerToPipe x.1 x.2.1) ∉ ectx.retiredWires aid) →
      (∀ C ∈ cs,
        aid ∈ C.parents ∧
        C.parents.Nodup ∧
        C.id ≠ aid ∧
        ectx'.consumers C.id = ectx.consumers C.id ∧
        (∀ p c m, ectx'.edgeRes p c m = ectx.edgeRes p c m) ∧
        ectx'.outWiresOf C.id = ectx.outWiresOf C.id ∧
        ectx'.retiredWires C.id = ectx.retiredWires C.id ∧
        C.entries.length = (F_cur C.id).length ∧
        (((ectx.innerIn C.id).filter (fun (o, r, _) =>
          outSyms.any fun (ℓ₀, _, ty₀) =>
            ty₀.hasBorrows && (o == innerOrigin ℓ₀) && (r != .erased) && ty₀.containsRegion r)).map
          (fun (o, r, τ) => (.loanInner o r, τ))).Perm
          (dagEnd_routedInnerKeys innerOrigin outSyms C) ∧
        (∀ x ∈ ectx'.innerIn C.id, ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
          x.1 = innerOrigin os.1 → x.2.1 = .erased ∨ os.2.2.containsRegion x.2.1 = false) ∧
        (ectx.innerIn C.id).Perm
          (ectx'.innerIn C.id ++ (ectx.innerIn C.id).filter (fun (o, r, _) =>
            outSyms.any fun (ℓ₀, _, ty₀) =>
              ty₀.hasBorrows && (o == innerOrigin ℓ₀) && (r != .erased) && ty₀.containsRegion r)) ∧
        (ectx.outerPipeIn C.id).Perm
          (ectx'.outerPipeIn C.id ++ (ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x)) ∧
        (∀ x ∈ ectx'.outerPipeIn C.id, ∀ y ∈ ectx.outerPipeOut aid, (x.1, x.2.1) = (y.1, y.2.1) → x = y) ∧
        (∀ x ∈ ectx'.outerPipeIn C.id, !((ectx.outerPipeOut aid).contains x) = true)) →
      ([∗list] C ∈ cs,
        ectx.edgeRes aid C.id m_out ∗
        WireSlotBag env ctx bridge L γt slotRes U
          (((ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x)).map
            (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) m_out ∗
        ([∗list] p ∈ edgesExtraIn (edges.filter (fun e => e.prodId == aid)) C.id, p.2 m_out)) -∗
      ([∗list] C ∈ cs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_cur edges C (F_cur C.id)) -∗
      let env_fin := (cs.map RegionAbs.id).foldl (fun eAcc cid =>
        let m_edge : SlotValMap ctx := fun
          | .edge p c k => if p == aid && c == cid then m_out (.edge p c k) else none
          | .outerToPipe ℓ r => m_out (.outerToPipe ℓ r)
          | _ => none
        eAcc.preMapBack cid (fun m_c => m_edge.union (dagEnd_routeProjToInner innerOrigin outSyms m_c))) env_cur
      [∗list] C ∈ cs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env_fin edges'
          { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }
          (F_cur C.id ++ List.replicate (dagEnd_childDepositEntries outSyms C).length AbsEntryFrac.none)
  | [], env_cur, F_cur, _, _, _, _ => by
    simp only [List.map_nil, List.foldl_nil]
    iintro _ _
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
  | C :: cs, env_cur, F_cur, hio_cur, hnd, hret_not_in, hcs => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ⟨hpar_in, hpar_nd, hne_cid, hcons_c, hedge_c, hwout_c, hret_c, hlen_c, hinner_perm, hinner_disj,
        hinner_split, houter_split, houter_nocoll, houter_filt⟩ := hcs C (.head _)
    let mkF : AbsId → SlotValMap ctx → SlotValMap ctx := fun cid m_c =>
      let m_edge : SlotValMap ctx := fun
        | .edge p c k => if p == aid && c == cid then m_out (.edge p c k) else none
        | .outerToPipe ℓ r => m_out (.outerToPipe ℓ r)
        | _ => none
      m_edge.union (dagEnd_routeProjToInner innerOrigin outSyms m_c)
    let m_edge : SlotValMap ctx := fun
      | .edge p c k => if p == aid && c == C.id then m_out (.edge p c k) else none
      | .outerToPipe ℓ r => m_out (.outerToPipe ℓ r)
      | _ => none
    let f_C : SlotValMap ctx → SlotValMap ctx := mkF C.id
    let env_next := env_cur.preMapBack C.id f_C
    have hio_next : env_next.innerOrigin = innerOrigin := hio_cur
    let es_dep := dagEnd_childDepositEntries outSyms C
    let C' : RegionAbs := { C.removeParent aid with entries := C.entries ++ es_dep }
    let fs' := F_cur C.id ++ List.replicate es_dep.length AbsEntryFrac.none
    have hlen' : C'.entries.length = fs'.length := by
      simp only [C', fs', List.length_append, List.length_replicate, hlen_c]
    have hdep_out_nil : ∀ e ∈ es_dep, absOutKeysOfEntry e = [] := fun e he => by
      dsimp only [es_dep, dagEnd_childDepositEntries] at he
      rw [List.mem_flatMap] at he
      rcases he with ⟨⟨ℓ, σ, ty⟩, _, hmem⟩
      by_cases htb : ty.hasBorrows = true
      · simp only [htb, ↓reduceIte] at hmem
        split at hmem
        · cases hmem
        · simp at hmem; subst hmem; rfl
      · simp [htb] at hmem
    have hdep_out_emp : ∀ e ∈ es_dep, ∀ (m : SlotValMap ctx) f,
        InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes U m e f = iprop(emp) := fun e he m f => by
      dsimp only [es_dep, dagEnd_childDepositEntries] at he
      rw [List.mem_flatMap] at he
      rcases he with ⟨⟨ℓ, σ, ty⟩, _, hmem⟩
      by_cases htb : ty.hasBorrows = true
      · simp only [htb, ↓reduceIte] at hmem
        split at hmem
        · cases hmem
        · simp at hmem; subst hmem; rfl
      · simp [htb] at hmem
    have hnone_in : ∀ (m_c : SlotValMap ctx) (k : BackSlotKey),
        (∀ ℓ r, k ≠ .loanInner ℓ r) → (∀ p c i, k ≠ .edge p c i) → (∀ ℓ r, k ≠ .outerToPipe ℓ r) →
        f_C m_c k = m_c k := fun m_c k hni hne hno => by
      dsimp only [f_C, mkF]
      have hm0 : (match k with
          | .edge p c i => if p == aid && c == C.id then m_out (.edge p c i) else none
          | .outerToPipe ℓ r => m_out (.outerToPipe ℓ r) | _ => none) = none := by
        cases k with
        | edge p c i => exact absurd rfl (hne p c i)
        | outerToPipe ℓ r => exact absurd rfl (hno ℓ r)
        | loan _ | proj _ _ | loanInner _ _ => rfl
      rw [SlotValMap.union_eq_right hm0]
      exact dagEnd_routeProjToInner_preserves_ne innerOrigin k outSyms m_c
        (fun os _ _ r _ _ heq => hni _ _ heq)
    let P_C : IProp GF := iprop(
      ectx.edgeRes aid C.id m_out ∗
      WireSlotBag env ctx bridge L γt slotRes U
        (((ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x)).map
          (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) m_out ∗
      ([∗list] p ∈ edgesExtraIn (edges.filter (fun e => e.prodId == aid)) C.id, p.2 m_out))
    have HC_step :
        P_C -∗
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_cur edges C (F_cur C.id) -∗
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env_next edges' C' fs' := by
      refine dagEnd_preMap f_C P_C rfl hlen' (fun m_in => ?_) ?_ ?_ ?_ ?_ ?_
      · iintro ⟨Hedge_m, Houter_m, Hhand_m⟩ Hin' Hwin' Hpar' HexIn'
        irevert Hin'; unfold InterpAbsInEntries; iintro Hin'
        icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hin' with
          ⟨Hin_orig, Hin_dep⟩
        have hHin_orig : ([∗list] e ∈ C.entries, InterpAbsInEntry env ctx bridge L γt slotRes U m_in e) ⊢@{IProp GF}
            InterpAbsInEntries env ctx bridge L γt slotRes U (f_C m_in) C.entries := by
          have hcongr_m : ∀ p ∈ C.entries.flatMap absInKeysOfEntry, m_in p.1 = f_C m_in p.1 := by
            intro p hp
            rw [List.mem_flatMap] at hp; rcases hp with ⟨e, _, hpe⟩
            have hkp : (∀ ℓ r, p.1 ≠ .loanInner ℓ r) ∧ (∀ a b i, p.1 ≠ .edge a b i) ∧ (∀ ℓ r, p.1 ≠ .outerToPipe ℓ r) := by
              cases e with
              | loanMut _ _ => simp [absInKeysOfEntry] at hpe; subst hpe; exact ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              | projLoans _ _ _ =>
                simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
                rcases hpe with ⟨_, _, _, _, rfl⟩; exact ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              | symProj _ _ _ il =>
                cases il
                · simp [absInKeysOfEntry] at hpe
                · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
                  rcases hpe with ⟨_, _, _, _, rfl⟩; exact ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              | _ => simp [absInKeysOfEntry] at hpe
            exact (hnone_in m_in p.1 hkp.1 hkp.2.1 hkp.2.2).symm
          exact (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (U := U) m_in C.entries).1.trans
            ((WireSlotBag_congr_map hcongr_m).1.trans
              (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (U := U) (f_C m_in) C.entries).2)
        ihave Hin_fin := hHin_orig $$ Hin_orig
        irevert Hwin'; unfold EdgeResCtx.inWiresOf; rw [RegionAbs.removeParent_id]
        iintro Hwin'
        icases (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_in).1 $$ Hwin' with ⟨Hwin_in, Hwin_out⟩
        have hHwin_in_pres :
            WireSlotBag env ctx bridge L γt slotRes U
              ((ectx'.innerIn C.id).map (fun (o, r, τ) => (.loanInner o r, τ))) m_in ⊢@{IProp GF}
            WireSlotBag env ctx bridge L γt slotRes U
              ((ectx'.innerIn C.id).map (fun (o, r, τ) => (.loanInner o r, τ))) (f_C m_in) := by
          refine (WireSlotBag_congr_map fun p hp => ?_).1
          rw [List.mem_map] at hp; rcases hp with ⟨⟨o, r, τ⟩, hx, rfl⟩
          dsimp only [f_C, mkF]
          rw [SlotValMap.union_eq_right rfl]
          exact (dagEnd_routeProjToInner_preserves_ne innerOrigin (.loanInner o r) outSyms m_in
            fun os hos hos_tb r' hr' hr'_ne heq => by
              have heq_o : o = innerOrigin os.1 := (BackSlotKey.loanInner.inj heq).1
              have heq_r : r = r' := (BackSlotKey.loanInner.inj heq).2
              subst heq_r
              rcases hinner_disj (o, r, τ) hx os hos hos_tb heq_o with he | hc
              · exact hr'_ne he
              · have hc' := (SymTy.containsRegion_iff_mem_allRegions r os.2.2).mpr hr'
                rw [hc] at hc'; cases hc').symm
        ihave Hwin_in' := hHwin_in_pres $$ Hwin_in
        ihave Hbag_dep := dagEnd_routeProjToInner_bag (U := U) innerOrigin outSyms C m_edge m_in
          (fun _ _ => rfl) hdisj_outSyms hslot_route $$ [Hin_dep]
        · irevert Hin_dep; dsimp only [es_dep, InterpAbsInEntries]; iintro Hin_dep; iexact Hin_dep
        ihave Hbag_routed := dagEnd_wireSlotBag_perm env ctx bridge L γt slotRes (U := U) hinner_perm.symm (f_C m_in) $$ Hbag_dep
        have hinner_perm_map := hinner_split.map (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))
        rw [List.map_append] at hinner_perm_map
        ihave Hwin_in_all := (WireSlotBag_append env ctx bridge L γt slotRes _ _ (f_C m_in)).2 $$ [Hwin_in' Hbag_routed]
        · iframe Hwin_in' Hbag_routed
        ihave Hwin_in_fin := dagEnd_wireSlotBag_perm env ctx bridge L γt slotRes (U := U) hinner_perm_map.symm (f_C m_in) $$ Hwin_in_all
        have hHwin_out_pres :
            WireSlotBag env ctx bridge L γt slotRes U
              ((ectx'.outerPipeIn C.id).map (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) m_in ⊢@{IProp GF}
            WireSlotBag env ctx bridge L γt slotRes U
              ((ectx'.outerPipeIn C.id).map (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) (f_C m_in) := by
          refine (WireSlotBag_congr_map fun p hp => ?_).1
          rw [List.mem_map] at hp; rcases hp with ⟨⟨ℓ, r, τ⟩, hx, rfl⟩
          have hnone_o : m_out (.outerToPipe ℓ r) = none := by
            cases hm : m_out (.outerToPipe ℓ r) with
            | none => rfl
            | some _ =>
              exfalso
              rcases hdom_out ℓ r (by simp [hm]) with ⟨τ', hy⟩ | hret
              · have heq_x := houter_nocoll (ℓ, r, τ) hx (ℓ, r, τ') hy rfl
                have hτeq : τ = τ' := (Prod.mk.inj (Prod.mk.inj heq_x).2).2
                subst hτeq
                have hf := houter_filt (ℓ, r, τ) hx
                simp only [List.contains_iff_mem.mpr hy] at hf
                cases hf
              · exact hret_not_in C (.head _) (ℓ, r, τ) hx hret
          have h1 : f_C m_in (.outerToPipe ℓ r) =
              dagEnd_routeProjToInner innerOrigin outSyms m_in (.outerToPipe ℓ r) :=
            SlotValMap.union_eq_right (m₁ := m_edge) hnone_o
          rw [h1]
          exact (dagEnd_routeProjToInner_preserves_ne innerOrigin (.outerToPipe ℓ r) outSyms m_in
            fun _ _ _ _ _ _ h => by cases h).symm
        ihave Hwin_out' := hHwin_out_pres $$ Hwin_out
        have hHouter_m_trans :
            WireSlotBag env ctx bridge L γt slotRes U
              (((ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x)).map
                (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) m_out ⊢@{IProp GF}
            WireSlotBag env ctx bridge L γt slotRes U
              (((ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x)).map
                (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) (f_C m_in) := by
          have hcongr_o : ∀ p ∈ (((ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x)).map
              (fun (ℓ, r, τ) => (BackSlotKey.outerToPipe ℓ r, τ))), m_out p.1 = m_edge p.1 := by
            intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨⟨ℓ, r, τ⟩, _, rfl⟩; rfl
          iintro Ho
          iapply (WireSlotBag_union_left (m₁ := m_edge) (m₂ := dagEnd_routeProjToInner innerOrigin outSyms m_in))
          iapply (WireSlotBag_congr_map hcongr_o).1
          iexact Ho
        ihave Houter_m' := hHouter_m_trans $$ Houter_m
        have houter_perm_map := houter_split.map (fun (ℓ, r, τ) => (BackSlotKey.outerToPipe ℓ r, τ))
        rw [List.map_append] at houter_perm_map
        ihave Hwin_out_all := (WireSlotBag_append env ctx bridge L γt slotRes _ _ (f_C m_in)).2 $$ [Hwin_out' Houter_m']
        · iframe Hwin_out' Houter_m'
        ihave Hwin_out_fin := dagEnd_wireSlotBag_perm env ctx bridge L γt slotRes (U := U) houter_perm_map.symm (f_C m_in) $$ Hwin_out_all
        ihave Hwin_fin := (WireSlotBag_append env ctx bridge L γt slotRes _ _ (f_C m_in)).2 $$ [Hwin_in_fin Hwin_out_fin]
        · iframe Hwin_in_fin Hwin_out_fin
        have hpar_filt_eq : C.parents.filter (fun p => p == aid) = [aid] := by
          clear hedge_c hcons_c hwout_c hret_c hinner_perm hinner_disj hinner_split houter_split houter_nocoll houter_filt
            hdisj_outSyms hslot_route hdom_out hret_not_in
          generalize C.parents = ps at hpar_in hpar_nd
          induction ps with
          | nil => cases hpar_in
          | cons p ps ih =>
            rw [List.nodup_cons] at hpar_nd
            rw [List.filter_cons]
            rcases List.mem_cons.mp hpar_in with rfl | htl
            · simp only [beq_self_eq_true, ↓reduceIte]
              have hzero : ps.filter (fun q => q == aid) = [] := List.filter_eq_nil_iff.mpr fun q hq hc =>
                hpar_nd.1 ((beq_iff_eq.mp hc) ▸ hq)
              rw [hzero]
            · have hne_p : (p == aid) = false := beq_false_of_ne (fun heq => hpar_nd.1 (heq ▸ htl))
              simp only [hne_p, Bool.false_eq_true, ↓reduceIte]
              exact ih htl hpar_nd.2
        have hpar_perm : (aid :: C'.parents).Perm C.parents := by
          have hp := (dagEnd_perm_filter (fun p : AbsId => p == aid) C.parents).symm
          rw [hpar_filt_eq] at hp
          have hrem_eq : C.parents.filter (fun p => !(p == aid)) = C'.parents := by
            refine List.filter_congr fun p _ => by simp [bne]
          rw [hrem_eq] at hp
          exact hp
        have hedge_aid_ext : ectx.edgeRes aid C.id m_out ⊢@{IProp GF} ectx.edgeRes aid C.id (f_C m_in) := by
          refine hsc_e aid C.id m_out (f_C m_in) fun k v hmk => ?_
          dsimp only [f_C, mkF]
          have hm1 : (fun x : BackSlotKey => match x with
              | .edge p c i => if p == aid && c == C.id then m_out (.edge p c i) else none
              | .outerToPipe ℓ r => m_out (.outerToPipe ℓ r) | _ => none) (.edge aid C.id k) = some v := by
            simp [hmk]
          have hm_is : ((fun x : BackSlotKey => match x with
              | .edge p c i => if p == aid && c == C.id then m_out (.edge p c i) else none
              | .outerToPipe ℓ r => m_out (.outerToPipe ℓ r) | _ => none) (.edge aid C.id k)).isSome = true := by
            rw [hm1]; rfl
          rw [SlotValMap.union_eq_left hm_is]
          exact hm1
        ihave Hedge_m' := hedge_aid_ext $$ Hedge_m
        have hHpar_surv :
            ([∗list] pid ∈ C'.parents, ectx'.edgeRes pid C.id m_in) ⊢@{IProp GF}
            ([∗list] pid ∈ C'.parents, ectx.edgeRes pid C.id (f_C m_in)) := by
          refine dagEnd_bigSepL_mono fun pid hpid => ?_
          have hne_p : pid ≠ aid := by
            have hm := (List.mem_filter.mp hpid).2
            simpa [bne_iff_ne] using hm
          rw [hedge_c pid C.id m_in]
          refine hsc_e pid C.id m_in (f_C m_in) fun k v hv => ?_
          have heq : f_C m_in (.edge pid C.id k) = m_in (.edge pid C.id k) := by
            dsimp only [f_C, mkF]
            have hm0 : (match BackSlotKey.edge pid C.id k with
                | .edge p c i => if p == aid && c == C.id then m_out (.edge p c i) else none
                | .outerToPipe ℓ r => m_out (.outerToPipe ℓ r)
                | _ => none) = (none : Option (Σ τ, ctx.carrier τ)) := by
              simp [beq_false_of_ne hne_p]
            rw [SlotValMap.union_eq_right hm0]
            exact dagEnd_routeProjToInner_preserves_ne innerOrigin (.edge pid C.id k) outSyms m_in
              fun _ _ _ _ _ _ h => by cases h
          rw [heq]; exact hv
        ihave Hpar_surv := hHpar_surv $$ Hpar'
        ihave Hpar_cons := (BigSepL.bigSepL_cons (PROP := IProp GF)
          (Φ := fun _ pid => ectx.edgeRes pid C.id (f_C m_in))).2 $$ [Hedge_m' Hpar_surv]
        · isplitl [Hedge_m']; · iexact Hedge_m'
          · iexact Hpar_surv
        ihave Hpar_fin := (BigSepL.bigSepL_perm (PROP := IProp GF) hpar_perm).1 $$ Hpar_cons
        have hpf := (dagEnd_perm_filter (fun e : HandoffEdge ctx GF => e.prodId != aid)
            (edges.filter (fun e => e.consId == C.id))).symm
        have hexIn_perm : (edgesExtraIn edges' C.id ++
            edgesExtraIn (edges.filter (fun e => e.prodId == aid)) C.id).Perm (edgesExtraIn edges C.id) := by
          dsimp only [edgesExtraIn]
          have hnot_eq2 : (edges.filter (fun e => e.consId == C.id)).filter (fun e => !(e.prodId != aid)) =
              (edges.filter (fun e => e.prodId == aid)).filter (fun e => e.consId == C.id) := by
            rw [List.filter_filter, List.filter_filter]
            refine List.filter_congr fun e _ => by simp [bne, Bool.and_comm]
          have hneq_eq2 : (edges.filter (fun e => e.consId == C.id)).filter (fun e => e.prodId != aid) =
              edges'.filter (fun e => e.consId == C.id) := by
            rw [hedges'_eq, List.filter_filter, List.filter_filter]
            refine List.filter_congr fun e _ => by simp [Bool.and_comm]
          rw [hneq_eq2, hnot_eq2] at hpf
          simpa [List.map_append] using hpf.map (fun e => (e.prodId, e.pred))
        have hHexIn_surv :
            ([∗list] p ∈ edgesExtraIn edges' C.id, p.2 m_in) ⊢@{IProp GF}
            ([∗list] p ∈ edgesExtraIn edges' C.id, p.2 (f_C m_in)) := by
          refine dagEnd_bigSepL_mono fun p hp => ?_
          simp only [edgesExtraIn, hedges'_eq, List.mem_map, List.mem_filter, bne_iff_ne] at hp
          rcases hp with ⟨e, ⟨⟨he, hpe⟩, hce⟩, rfl⟩
          have heq_c : e.consId = C.id := beq_iff_eq.mp hce
          refine hsc_h e he m_in (f_C m_in) fun k v hv => ?_
          have heq : f_C m_in (.edge e.prodId e.consId k) = m_in (.edge e.prodId e.consId k) := by
            dsimp only [f_C, mkF]
            have hm0 : (match BackSlotKey.edge e.prodId e.consId k with
                | .edge p c i => if p == aid && c == C.id then m_out (.edge p c i) else none
                | _ => none) = (none : Option (Σ τ, ctx.carrier τ)) := by
              simp [beq_false_of_ne hpe]
            rw [SlotValMap.union_eq_right hm0]
            exact dagEnd_routeProjToInner_preserves_ne innerOrigin (.edge e.prodId e.consId k) outSyms m_in
              fun _ _ _ _ _ _ h => by cases h
          rw [heq]; exact hv
        ihave HexIn_surv := hHexIn_surv $$ HexIn'
        have hHhand_ext :
            ([∗list] p ∈ edgesExtraIn (edges.filter (fun e => e.prodId == aid)) C.id, p.2 m_out) ⊢@{IProp GF}
            ([∗list] p ∈ edgesExtraIn (edges.filter (fun e => e.prodId == aid)) C.id, p.2 (f_C m_in)) := by
          refine dagEnd_bigSepL_mono fun p hp => ?_
          simp only [edgesExtraIn, List.mem_map, List.mem_filter, beq_iff_eq] at hp
          rcases hp with ⟨e, ⟨⟨he, hpe⟩, hce⟩, rfl⟩
          refine hsc_h e he m_out (f_C m_in) fun k v hmk => ?_
          dsimp only [f_C, mkF]
          have h1 : (match BackSlotKey.edge e.prodId e.consId k with
              | .edge p c i => if p == aid && c == C.id then m_out (.edge p c i) else none
              | _ => none) = some v := by
            simp only [hpe, hce, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            rw [← hpe, ← hce]; exact hmk
          have h1_is : ((match BackSlotKey.edge e.prodId e.consId k with
              | .edge p c i => if p == aid && c == C.id then m_out (.edge p c i) else none
              | _ => none)).isSome = true := by rw [h1]; rfl
          rw [SlotValMap.union_eq_left h1_is]
          exact h1
        ihave Hhand_m' := hHhand_ext $$ Hhand_m
        ihave HexIn_all := (BigSepL.bigSepL_append (PROP := IProp GF)).2 $$ [HexIn_surv Hhand_m']
        · iframe HexIn_surv Hhand_m'
        ihave HexIn_fin := (BigSepL.bigSepL_perm (PROP := IProp GF) hexIn_perm).1 $$ HexIn_all
        isplitl [Hin_fin]; · irevert Hin_fin; unfold InterpAbsInEntries; iintro Hin_fin; iexact Hin_fin
        isplitl [Hwin_fin]; · iexact Hwin_fin
        isplitl [Hpar_fin]; · iexact Hpar_fin
        · iexact HexIn_fin
      · intro m_out₀ hdom₀
        have hdom₀' : OutputKeyDom C (ectx'.outWiresOf C'.id) (ectx'.retiredWires C'.id) m_out₀ := by
          rw [RegionAbs.removeParent_id, hwout_c, hret_c]; exact hdom₀
        refine OutputKeyDom_mono (A := C) (A' := C') rfl (fun k hk => ?_) hdom₀'
        simp only [List.map_append, List.mem_append] at hk ⊢
        rcases hk with (h | h) | h
        · left; left
          simp only [absOutKeys, C', List.flatMap_append, List.map_append] at h ⊢
          exact List.mem_append_left _ h
        · left; right; exact h
        · right; exact h
      · intro m_out₀
        exact dagEnd_InterpAbsOutEntries_append_none env ctx bridge L Γ Γ_symB S γt slotRes m_out₀
          C.entries es_dep (F_cur C.id) (List.replicate es_dep.length AbsEntryFrac.none)
          (fun e he f => hdep_out_emp e he m_out₀ f) List.length_replicate.symm
      · intro m_out₀; rw [RegionAbs.removeParent_id, hwout_c]
      · intro m_out₀; rw [RegionAbs.removeParent_id, hcons_c]
        exact dagEnd_bigSepL_mono fun cid _ => by rw [hedge_c]
      · intro m_out₀
        dsimp only [edgesExtraOut]
        have hfilt_ne : edges'.filter (fun e => e.prodId == C'.id) = edges.filter (fun e => e.prodId == C.id) := by
          rw [hedges'_eq, List.filter_filter]
          refine List.filter_congr fun e _ => ?_
          simp only [C', RegionAbs.removeParent_id]
          by_cases hpe : (e.prodId == C.id) = true
          · have hne_p : (e.prodId != aid) = true := bne_iff_ne.mpr ((beq_iff_eq.mp hpe) ▸ hne_cid)
            simp [hpe, hne_p]
          · simp [hpe]
        rw [hfilt_ne]
    iintro Hpays Hlist
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hpays with ⟨Hpay_hd, Hpay_tl⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hlist with ⟨HC, Hcs⟩
    ihave HC' := HC_step $$ Hpay_hd HC
    have hcs_next :
        ([∗list] B ∈ cs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_cur edges B (F_cur B.id)) ⊢@{IProp GF}
        ([∗list] B ∈ cs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_next edges B (F_cur B.id)) := by
      refine dagEnd_bigSepL_mono fun B hB => ?_
      have hne_b : B.id ≠ C.id := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hB)
      exact OwnAbsDagEntry_congr_back
        (by simp [env_next, SymExecEnv.preMapBack, SymExecEnv.insertBack, hne_b])
    ihave Hcs_next := hcs_next $$ Hcs
    ihave Hcs_fin := dagEnd_applyChildOuts_fold (U := U) aid outSyms m_out innerOrigin hsc_e hsc_h
      hdisj_outSyms hslot_route hedges'_eq hdom_out cs env_next F_cur hio_next hnd.2
      (fun B hB => hret_not_in B (.tail _ hB)) (fun B hB => hcs B (.tail _ hB)) $$ Hpay_tl Hcs_next
    simp only [List.map_cons, List.foldl_cons]
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    isplitl [HC']
    · have hpres := dagEnd_preMapBack_fold_pres mkF (cs.map RegionAbs.id) env_next
      have hback_c : (List.foldl (fun eAcc cid => eAcc.preMapBack cid (mkF cid)) env_next
          (List.map RegionAbs.id cs)).backs C'.id = env_next.backs C'.id :=
        hpres.2.2.2 C'.id hnd.1
      iapply (OwnAbsDagEntry_congr_back hback_c.symm)
      iexact HC'
    · iexact Hcs_fin

private theorem dagEnd_perm_append_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → ∃ rem, ys.Perm (rem ++ xs)
  | [], ys, _, _ => ⟨ys, by simp⟩
  | x :: xs, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have hx_mem := hsub x (.head _)
    obtain ⟨ys₁, ys₂, rfl⟩ := List.append_of_mem hx_mem
    have hsub_tl : ∀ z ∈ xs, z ∈ ys₁ ++ ys₂ := fun z hz => by
      rcases List.mem_append.mp (hsub z (.tail _ hz)) with h1 | h2
      · exact List.mem_append_left _ h1
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact absurd hz hnd.1
        · exact List.mem_append_right _ h2'
    obtain ⟨rem, hperm⟩ := dagEnd_perm_append_of_nodup_subset xs (ys₁ ++ ys₂) hnd.2 hsub_tl
    exact ⟨rem, List.perm_middle.trans ((List.Perm.cons x hperm).trans List.perm_middle.symm)⟩

private theorem dagEnd_perm_flatMap {α β : Type} (f : α → List β)
    {xs ys : List α} (h : xs.Perm ys) :
    (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left (f x)
  | swap x y zs =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right (zs.flatMap f) List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Boolean predicate identifying `.loanInner` wires routed from `outSyms` during `endAbsDag`. -/
def dagEnd_isRoutedInner (innerOrigin : LLBC.Loan → LLBC.Loan)
    (outSyms : List (LLBC.Loan × SymId × SymTy)) : LLBC.Loan × RegionVar × SymTy → Bool :=
  fun (o, r, _) =>
    outSyms.any fun (ℓ₀, _, ty₀) =>
      ty₀.hasBorrows && (o == innerOrigin ℓ₀) && (r != .erased) && ty₀.containsRegion r

/-- Intermediate `EdgeResCtx` stripping routed inner/outer pipe wires from surviving children before `clearAbs aid`. -/
def dagEnd_ectx_mid {ctx : PolyTyCtx Eff krate fd}
    (ectx : EdgeResCtx ctx GF) (aid : AbsId) (childIds : List AbsId)
    (innerOrigin : LLBC.Loan → LLBC.Loan) (outSyms : List (LLBC.Loan × SymId × SymTy)) :
    EdgeResCtx ctx GF :=
  { ectx with
    innerIn := fun cid =>
      if childIds.contains cid then
        (ectx.innerIn cid).filter (fun x => !dagEnd_isRoutedInner innerOrigin outSyms x)
      else ectx.innerIn cid
    outerPipeIn := fun cid =>
      if childIds.contains cid then
        (ectx.outerPipeIn cid).filter (fun x => !(ectx.outerPipeOut aid).contains x)
      else ectx.outerPipeIn cid }

/-- Post-`endAbsDag` `EdgeResCtx`: `(dagEnd_ectx_mid ectx aid childIds innerOrigin outSyms).clearAbs aid`. -/
def dagEnd_ectx' {ctx : PolyTyCtx Eff krate fd}
    (ectx : EdgeResCtx ctx GF) (aid : AbsId) (childIds : List AbsId)
    (innerOrigin : LLBC.Loan → LLBC.Loan) (outSyms : List (LLBC.Loan × SymId × SymTy)) :
    EdgeResCtx ctx GF :=
  (dagEnd_ectx_mid ectx aid childIds innerOrigin outSyms).clearAbs aid

/-- Post-`endAbsDag` `SlotResMap` routing `.proj os.2.1 r ↦ .loanInner (innerOrigin os.1) r` for borrow-bearing `outSyms`. -/
noncomputable def dagEnd_slotRes' {ctx : PolyTyCtx Eff krate fd}
    (slotRes : SlotResMap ctx GF) (innerOrigin : LLBC.Loan → LLBC.Loan)
    (outSyms : List (LLBC.Loan × SymId × SymTy)) : SlotResMap ctx GF := fun k τ a =>
  match k with
  | .proj σ r =>
    match outSyms.find? (fun os => os.2.2.hasBorrows && (os.2.1 == σ)) with
    | some os => slotRes (.loanInner (innerOrigin os.1) r) τ a
    | none => slotRes (.proj σ r) τ a
  | _ => slotRes k τ a

private def dagEnd_F_abs' (outSyms : List (LLBC.Loan × SymId × SymTy))
    (children : List RegionAbs) (F_proj : AbsId → List AbsEntryFrac) : AbsId → List AbsEntryFrac :=
  fun bid =>
    match children.find? (fun C => C.id == bid) with
    | some C => F_proj C.id ++ List.replicate (dagEnd_childDepositEntries outSyms C).length AbsEntryFrac.none
    | none => F_proj bid

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagEnd_outerPipe_cover {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {ectx : EdgeResCtx ctx GF} (aid : AbsId)
    (hwf_c : EdgeResCtxWF Ω ectx) :
    ∃ remOut : List (LLBC.Loan × RegionVar × SymTy),
      (ectx.outerPipeOut aid).Perm
        (remOut ++ ((Ω.abs.filter (fun C => C.parents.contains aid)).flatMap
          (fun C => (ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x)))) := by
  let usedOuter := (Ω.abs.filter (fun C => C.parents.contains aid)).flatMap
    (fun C => (ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x))
  have hnd_filt : ((Ω.abs.filter (fun C => C.parents.contains aid)).map RegionAbs.id).Nodup :=
    hwf_c.1.sublist (List.filter_sublist.map RegionAbs.id)
  have hnd_keys : (usedOuter.map (fun (ℓ, r, _) => BackSlotKey.outerToPipe ℓ r)).Nodup := by
    dsimp only [usedOuter]; rw [List.map_flatMap]
    refine dagEnd_flatMap_nodup_of_sublist RegionAbs.id
      (fun C => ((ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x)).map
        (fun (ℓ, r, _) => BackSlotKey.outerToPipe ℓ r))
      (fun C => (ectx.inWiresOf C.id).map Prod.fst)
      (Ω.abs.filter (fun C => C.parents.contains aid)) Ω.abs hnd_filt ?_
      (by rw [← List.map_flatMap]; exact hwf_c.2.2.2.2.1)
    intro C hC
    refine ⟨C, (List.mem_filter.mp hC).1, rfl, ?_⟩
    have hsub : ((ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x)).Sublist
        (ectx.outerPipeIn C.id) := List.filter_sublist
    have hmap_sub := hsub.map (fun (ℓ, r, _) => BackSlotKey.outerToPipe ℓ r)
    have hin_sub : ((ectx.outerPipeIn C.id).map (fun (ℓ, r, _) => BackSlotKey.outerToPipe ℓ r)).Sublist
        ((ectx.inWiresOf C.id).map Prod.fst) := by
      simp only [EdgeResCtx.inWiresOf, List.map_append, List.map_map, Function.comp_def]
      exact List.sublist_append_right _ _
    exact hmap_sub.trans hin_sub
  have hnd_used : usedOuter.Nodup := by
    clear hwf_c hnd_filt
    generalize hused : usedOuter = uo at hnd_keys ⊢
    clear hused
    induction uo with
    | nil => exact .nil
    | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons] at hnd_keys
      exact List.nodup_cons.mpr ⟨fun h => hnd_keys.1 (List.mem_map_of_mem h), ih hnd_keys.2⟩
  refine dagEnd_perm_append_of_nodup_subset usedOuter (ectx.outerPipeOut aid) hnd_used fun x hx => ?_
  dsimp only [usedOuter] at hx; rw [List.mem_flatMap] at hx
  rcases hx with ⟨C, _, hx_f⟩
  exact List.contains_iff_mem.mp (List.mem_filter.mp hx_f).2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagEnd_slotRes'_pres {ctx : PolyTyCtx Eff krate fd}
    (slotRes : SlotResMap ctx GF) (innerOrigin : LLBC.Loan → LLBC.Loan)
    (outSyms : List (LLBC.Loan × SymId × SymTy)) :
    ∀ k, (∀ os ∈ outSyms, os.2.2.hasBorrows = true → ∀ r, k ≠ .proj os.2.1 r) →
      dagEnd_slotRes' slotRes innerOrigin outSyms k = slotRes k := by
  intro k hk
  cases k with
  | loan _ | loanInner _ _ | outerToPipe _ _ | edge _ _ _ => rfl
  | proj σ r =>
    have hnone : outSyms.find? (fun os => os.2.2.hasBorrows && (os.2.1 == σ)) = none := by
      rw [List.find?_eq_none]
      intro os hos hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨hc1, hc2⟩
      subst hc2
      exact hk os hos hc1 r rfl
    funext τ a; dsimp only [dagEnd_slotRes']; rw [hnone]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagEnd_slotRes'_coherent {ctx : PolyTyCtx Eff krate fd}
    (slotRes : SlotResMap ctx GF) (L : LLBC.Loan → LLBC.Loan) (U : LLBC.Loan → Option Nat)
    (innerOrigin : LLBC.Loan → LLBC.Loan)
    (outSyms : List (LLBC.Loan × SymId × SymTy))
    {act₁ act₂ : LLBC.Loan → Prop}
    (hmono : ∀ ℓ, act₂ ℓ → act₁ ℓ)
    (hsr : SlotResEraseCoherent ctx slotRes L U act₁) :
    SlotResEraseCoherent ctx (dagEnd_slotRes' slotRes innerOrigin outSyms) L U act₂ := by
  refine ⟨fun k τ₁ τ₂ hact heq her a₁ => ?_,
    fun ℓ e₁ e₂ len hact heq her hnb a₁ a₂ hU hlen hcast =>
      hsr.2 ℓ e₁ e₂ len (hmono ℓ hact) heq her hnb a₁ a₂ hU hlen hcast⟩
  have hact' : ∀ ℓ, k = .loan ℓ → act₁ ℓ := fun ℓ hk => hmono ℓ (hact ℓ hk)
  cases k with
  | loan _ | loanInner _ _ | outerToPipe _ _ | edge _ _ _ =>
    exact hsr.1 _ τ₁ τ₂ hact' heq her a₁
  | proj σ r =>
    dsimp only [dagEnd_slotRes']
    cases outSyms.find? (fun os => os.2.2.hasBorrows && (os.2.1 == σ)) with
    | none => exact hsr.1 (.proj σ r) τ₁ τ₂ (fun _ h => by cases h) (fun _ h => by cases h) her a₁
    | some os => exact hsr.1 (.loanInner (innerOrigin os.1) r) τ₁ τ₂ (fun _ h => by cases h) (fun _ h => by cases h) her a₁

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagEnd_slotRes'_route {ctx : PolyTyCtx Eff krate fd}
    (slotRes : SlotResMap ctx GF) (innerOrigin : LLBC.Loan → LLBC.Loan)
    (outSyms : List (LLBC.Loan × SymId × SymTy))
    (hnd_syms : (outSyms.map (fun p => p.2.1)).Nodup) :
    ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
      ∀ r ∈ os.2.2.allRegions, r ≠ .erased → ∀ τ_s, os.2.2.giveBackSlotTy? [r] = some τ_s →
      ∀ a : ctx.carrier τ_s,
        dagEnd_slotRes' slotRes innerOrigin outSyms (.proj os.2.1 r) τ_s a ⊢@{IProp GF}
          dagEnd_slotRes' slotRes innerOrigin outSyms (.loanInner (innerOrigin os.1) r) τ_s a := by
  intro os hos htb r _ _ τ_s _ a
  have hfind : outSyms.find? (fun x => x.2.2.hasBorrows && (x.2.1 == os.2.1)) = some os := by
    generalize hoss : outSyms = xs
    have hm' : os ∈ xs := hoss ▸ hos
    have hnd' : (xs.map fun p => p.2.1).Nodup := hoss ▸ hnd_syms
    clear hoss hos
    induction xs with
    | nil => cases hm'
    | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons] at hnd'
      rw [List.find?_cons]
      rcases List.mem_cons.mp hm' with rfl | htl
      · simp [htb]
      · have hne : (x.2.1 == os.2.1) = false :=
          beq_false_of_ne fun he => hnd'.1 (he ▸ List.mem_map_of_mem htl)
        simp [hne, ih htl hnd'.2]
  dsimp only [dagEnd_slotRes']; rw [hfind]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagEnd_ch_id_eq
    {ctx : PolyTyCtx Eff krate fd} {ectx : EdgeResCtx ctx GF}
    {Ω Ω_proj : SymState} {aid : AbsId} {A : RegionAbs}
    {ex : List (AbsId × SymId × List RegionVar × SymTy × List RegionVar × SymTy)}
    (hA_mem : A ∈ Ω.abs) (hAid : A.id = aid) (hpar_nil : A.parents = [])
    (hwf_c : EdgeResCtxWF Ω ectx)
    (hlist_proj : DagEndProjLinkList ex (Ω.removeAbs aid) Ω_proj) :
    (Ω_proj.abs.filter (fun C => C.parents.contains aid)).map RegionAbs.id =
      (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id := by
  have hrem_filt : (Ω.removeAbs aid).abs.filter (fun C => C.parents.contains aid) =
      Ω.abs.filter (fun C => C.parents.contains aid) := by
    have hsub : ∀ C ∈ Ω.abs, C.parents.contains aid = true → (C.id != aid) = true := fun C hC hp =>
      bne_iff_ne.mpr fun he => by
        have hCA := hwf_c.abs_unique hC hA_mem (he.trans hAid.symm)
        subst hCA; rw [hpar_nil] at hp; cases hp
    dsimp only [SymState.removeAbs]
    generalize Ω.abs = xs at hsub
    induction xs with
    | nil => rfl
    | cons C Cs ih =>
      have ih' := ih fun X hX => hsub X (.tail _ hX)
      by_cases hp : C.parents.contains aid = true
      · have h1 := hsub C (.head _) hp
        simp only [List.filter_cons, hp, h1, ↓reduceIte]; exact congrArg (C :: ·) ih'
      · have hpf : C.parents.contains aid = false := Bool.eq_false_iff.mpr hp
        by_cases hi : (C.id != aid) = true
        · simp only [List.filter_cons, hpf, hi, ↓reduceIte, Bool.false_eq_true]; exact ih'
        · have hif : (C.id != aid) = false := Bool.eq_false_iff.mpr hi
          simp only [List.filter_cons, hpf, hif, Bool.false_eq_true, ↓reduceIte]; exact ih'
  rw [← hrem_filt]
  exact dagEndProjLinkList_filter_parents aid hlist_proj

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagEnd_F_abs'_child (outSyms : List (LLBC.Loan × SymId × SymTy))
    (children : List RegionAbs) (F_proj : AbsId → List AbsEntryFrac)
    (hnd_c : (children.map RegionAbs.id).Nodup) :
    ∀ C ∈ children, dagEnd_F_abs' outSyms children F_proj C.id =
      F_proj C.id ++ List.replicate (dagEnd_childDepositEntries outSyms C).length AbsEntryFrac.none := by
  intro C hC
  have hfind : children.find? (fun X => X.id == C.id) = some C := by
    generalize hcs_eq : children = cs_l
    have hC' : C ∈ cs_l := hcs_eq ▸ hC
    have hnd_c' : (cs_l.map RegionAbs.id).Nodup := hcs_eq ▸ hnd_c
    clear hcs_eq hC hnd_c
    induction cs_l with
    | nil => cases hC'
    | cons X Xs ih =>
      rw [List.map_cons, List.nodup_cons] at hnd_c'
      rw [List.find?_cons]
      rcases List.mem_cons.mp hC' with rfl | htl
      · simp
      · have hne : (X.id == C.id) = false := beq_false_of_ne fun he => hnd_c'.1 (he ▸ List.mem_map_of_mem htl)
        simp [hne, ih htl hnd_c'.2]
  simp [dagEnd_F_abs', hfind]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagEnd_F_abs'_non (outSyms : List (LLBC.Loan × SymId × SymTy))
    (Ω_proj : SymState) (aid : AbsId) (F_proj : AbsId → List AbsEntryFrac)
    (hnd_proj : (Ω_proj.abs.map RegionAbs.id).Nodup) :
    ∀ B ∈ Ω_proj.abs.filter (fun B => !B.parents.contains aid),
      dagEnd_F_abs' outSyms (Ω_proj.abs.filter (fun C => C.parents.contains aid)) F_proj B.id = F_proj B.id := by
  intro B hB
  have hBm := List.mem_filter.mp hB
  have hnone : (Ω_proj.abs.filter (fun C => C.parents.contains aid)).find? (fun X => X.id == B.id) = none := by
    rw [List.find?_eq_none]
    intro X hX heq
    have hXm := List.mem_filter.mp hX
    have hBX := dagEnd_abs_eq_of_id_eq hnd_proj hXm.1 hBm.1 (beq_iff_eq.mp heq)
    subst hBX
    have hbf := hBm.2
    rw [hXm.2] at hbf; cases hbf
  simp only [dagEnd_F_abs', hnone]

private theorem dagEnd_endAbsDag_split_child_pay
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (innerOrigin : LLBC.Loan → LLBC.Loan) (outSyms : List (LLBC.Loan × SymId × SymTy))
    (m_out : SlotValMap ctx) (children : List RegionAbs)
    (hAid : A.id = aid) (hA_mem : A ∈ Ω.abs)
    (hwf_c : EdgeResCtxWF Ω ectx) (hwf_e : HandoffEdgesWF Ω edges)
    (hnd_c : (children.map RegionAbs.id).Nodup)
    (hch_id_eq : children.map RegionAbs.id = (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id) :
    ([∗list] cid ∈ ectx.consumers aid, ectx.edgeRes aid cid m_out) -∗
    WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf aid) m_out -∗
    ([∗list] p ∈ edgesExtraOut edges aid, p.2 m_out) -∗
    ([∗list] C ∈ children,
      ectx.edgeRes aid C.id m_out ∗
      WireSlotBag env ctx bridge L γt (dagEnd_slotRes' slotRes innerOrigin outSyms) U
        (((ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x)).map
          (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) m_out ∗
      ([∗list] p ∈ edgesExtraIn (edges.filter (fun e => e.prodId == aid)) C.id, p.2 m_out)) := by
  let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
  let slotRes' := dagEnd_slotRes' slotRes innerOrigin outSyms
  iintro Hcons Hwout HexOut
  have hcons_perm : (ectx.consumers aid).Perm (children.map RegionAbs.id) := by
    refine List.perm_ext_iff_of_nodup (hAid ▸ (hwf_c.2.2.1 A hA_mem).1)
      (hch_id_eq ▸ hwf_c.1.sublist (List.filter_sublist.map RegionAbs.id)) |>.mpr fun cid => ?_
    rw [← hAid, (hwf_c.2.2.1 A hA_mem).2 cid, hAid, hch_id_eq]
    simp only [List.mem_map, List.mem_filter, List.contains_iff_mem]
    exact ⟨fun ⟨C, hC, hid, hp⟩ => ⟨C, ⟨hC, hp⟩, hid⟩, fun ⟨C, ⟨hC, hp⟩, hid⟩ => ⟨C, hC, hid, hp⟩⟩
  have hcons_bag : ([∗list] cid ∈ ectx.consumers aid, ectx.edgeRes aid cid m_out) ⊢@{IProp GF}
      ([∗list] C ∈ children, ectx.edgeRes aid C.id m_out) := by
    refine (BigSepL.bigSepL_perm (PROP := IProp GF) hcons_perm).1.trans ?_
    rw [BigSepL.bigSepL_map]
  ihave Hchild_edges := hcons_bag $$ Hcons
  obtain ⟨remOut, hremOut_perm⟩ := dagEnd_outerPipe_cover aid hwf_c
  have houter_filt_perm : ((Ω.abs.filter (fun C => C.parents.contains aid)).flatMap
      (fun C => (ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x))).Perm
      (children.flatMap (fun C => (ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x))) := by
    have hmap_eq : ∀ (xs ys : List RegionAbs), xs.map RegionAbs.id = ys.map RegionAbs.id →
        (xs.flatMap (fun C => (ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x))) =
        (ys.flatMap (fun C => (ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x))) := by
      intro xs ys heq
      induction xs generalizing ys with
      | nil => cases ys with | nil => rfl | cons _ _ => simp at heq
      | cons x xs ih =>
        cases ys with
        | nil => simp at heq
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at heq
          simp only [List.flatMap_cons, heq.1, ih ys heq.2]
    rw [hmap_eq _ children hch_id_eq.symm]
  have houter_bag : WireSlotBag env ctx bridge L γt slotRes U
        (ectx.outWiresOf aid) m_out ⊢@{IProp GF}
      [∗list] C ∈ children, WireSlotBag env ctx bridge L γt slotRes' U
        (((ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x)).map
          (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) m_out := by
    unfold EdgeResCtx.outWiresOf
    refine (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_out).1.trans ?_
    iintro ⟨_, Ho⟩
    have hperm_map := (hremOut_perm.trans (houter_filt_perm.append_left remOut)).map
      (fun (ℓ, r, τ) => (BackSlotKey.outerToPipe ℓ r, τ))
    rw [List.map_append] at hperm_map
    ihave Ho1 := dagEnd_wireSlotBag_perm env ctx bridge L γt slotRes hperm_map m_out $$ Ho
    icases (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_out).1 $$ Ho1 with ⟨_, Hused⟩
    have hcongr_outer : WireSlotBag env ctx bridge L γt slotRes U
          ((children.flatMap (fun C => (ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x))).map
            (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) m_out ⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes' U
          ((children.flatMap (fun C => (ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x))).map
            (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) m_out := by
      refine (WireSlotBag_congr_slotRes env ctx bridge L γt _ m_out fun p hp _ => ?_).1
      rw [List.mem_map] at hp; rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩; exact .rfl
    ihave Hused' := hcongr_outer $$ Hused
    have hsplit_cs : ∀ (cs_l : List RegionAbs),
        WireSlotBag env ctx bridge L γt slotRes' U
          ((cs_l.flatMap (fun C => (ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x))).map
            (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) m_out ⊢@{IProp GF}
        [∗list] C ∈ cs_l, WireSlotBag env ctx bridge L γt slotRes' U
          (((ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x)).map
            (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) m_out := by
      intro cs_l
      induction cs_l with
      | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
      | cons C cs ih =>
        simp only [List.flatMap_cons, List.map_append]
        refine (WireSlotBag_append env ctx bridge L γt slotRes' _ _ m_out).1.trans ?_
        iintro ⟨Hhd, Htl⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
        isplitl [Hhd]; · iexact Hhd
        · iapply ih; iexact Htl
    iapply hsplit_cs; iexact Hused'
  ihave Hchild_outer := houter_bag $$ Hwout
  have hexOut_edges_cov : ∀ e ∈ edges, e.prodId = aid → e.consId ∈ children.map RegionAbs.id := by
    intro e he hpe
    rw [hch_id_eq]
    obtain ⟨_, _, ⟨C, hC, hc, hmem⟩⟩ := hwf_e e he
    simp only [List.mem_map, List.mem_filter, List.contains_iff_mem]
    exact ⟨C, ⟨hC, hpe ▸ hmem⟩, hc⟩
  have hhand_bag : ([∗list] p ∈ edgesExtraOut edges aid, p.2 m_out) ⊢@{IProp GF}
      [∗list] C ∈ children, [∗list] p ∈ edgesExtraIn (edges.filter (fun e => e.prodId == aid)) C.id, p.2 m_out := by
    dsimp only [edgesExtraOut]
    have hp := dagEnd_filter_consId_perm_flatMap edges aid (children.map RegionAbs.id) hnd_c hexOut_edges_cov
    have hmap_l : ([∗list] p ∈ (edges.filter (fun e => e.prodId == aid)).map (fun (e : HandoffEdge ctx GF) => (e.consId, e.pred)), p.2 m_out) =
        ([∗list] e ∈ edges.filter (fun e => e.prodId == aid), e.pred m_out) := by
      rw [BigSepL.bigSepL_map (PROP := IProp GF) (f := fun (e : HandoffEdge ctx GF) => (e.consId, e.pred)) (Φ := fun _ p => p.2 m_out)]
    rw [hmap_l]
    refine (BigSepL.bigSepL_perm (PROP := IProp GF) hp).1.trans ?_
    have hsplit_e : ∀ (cs_l : List RegionAbs),
        ([∗list] e ∈ (cs_l.map RegionAbs.id).flatMap (fun cid => edges.filter (fun e => e.prodId == aid && e.consId == cid)), e.pred m_out) ⊢@{IProp GF}
        [∗list] C ∈ cs_l, [∗list] p ∈ edgesExtraIn (edges.filter (fun e => e.prodId == aid)) C.id, p.2 m_out := by
      intro cs_l
      induction cs_l with
      | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
      | cons C cs ih =>
        simp only [List.map_cons, List.flatMap_cons]
        refine (BigSepL.bigSepL_append (PROP := IProp GF)).1.trans ?_
        iintro ⟨Hhd, Htl⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
        isplitl [Hhd]
        · dsimp only [edgesExtraIn]
          have heq_f : edges.filter (fun e => (e.prodId == aid && e.consId == C.id)) =
              (edges.filter (fun e => e.prodId == aid)).filter (fun e => e.consId == C.id) := by
            rw [List.filter_filter]
            refine List.filter_congr fun e _ => Bool.and_comm _ _
          rw [← heq_f, BigSepL.bigSepL_map]; iexact Hhd
        · iapply ih; iexact Htl
    exact hsplit_e children
  ihave Hchild_hand := hhand_bag $$ HexOut
  ihave Hcpay1 := (dagEnd_bigSepL_sep children _ _).1 $$ [Hchild_outer Hchild_hand]
  · iframe Hchild_outer Hchild_hand
  iapply (dagEnd_bigSepL_sep children _ _).1
  iframe Hchild_edges Hcpay1

private theorem dagEnd_children_nonChildren_finish
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes' : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {Ω Ω_proj Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    (outSyms : List (LLBC.Loan × SymId × SymTy))
    (innerOrigin : LLBC.Loan → LLBC.Loan)
    {ex : List (AbsId × SymId × List RegionVar × SymTy × List RegionVar × SymTy)}
    (hlist_proj : DagEndProjLinkList ex (Ω.removeAbs aid) Ω_proj)
    (hdep_eq : dagEnd_depositAll aid outSyms Ω_proj.abs = Ω_mid.abs)
    (hA_mem : A ∈ Ω.abs) (hAid : A.id = aid) (hpar_nil : A.parents = [])
    (hwf_c : EdgeResCtxWF Ω ectx) (hwf_e : HandoffEdgesWF Ω edges)
    (hnd_proj : (Ω_proj.abs.map RegionAbs.id).Nodup)
    {env₂ env₃ : SymExecEnv ctx} {F_proj : AbsId → List AbsEntryFrac}
    (hfold_backs : ∀ bid, bid ∉ ((Ω_proj.abs.filter (fun C => C.parents.contains aid)).map RegionAbs.id) →
      env₃.backs bid = env₂.backs bid) :
    let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
    let ectx_mid := dagEnd_ectx_mid ectx aid childIds innerOrigin outSyms
    let ectx' := dagEnd_ectx' ectx aid childIds innerOrigin outSyms
    let edges' := edges.filter (fun e => e.prodId != aid)
    let children := Ω_proj.abs.filter (fun C => C.parents.contains aid)
    let F_abs' := dagEnd_F_abs' outSyms children F_proj
    let Ω_fin := Ω_mid.removeParentAll aid
    ([∗list] C ∈ children,
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx_mid env₃ edges'
        { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }
        (F_proj C.id ++ List.replicate (dagEnd_childDepositEntries outSyms C).length AbsEntryFrac.none)) -∗
    ([∗list] B ∈ Ω_proj.abs.filter (fun B => !B.parents.contains aid),
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx env₂ edges B (F_proj B.id)) -∗
    ([∗list] B ∈ Ω_fin.abs,
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env₃ edges' B (F_abs' B.id)) := by
  intro childIds ectx_mid ectx' edges' children F_abs' Ω_fin
  have ⟨hfwd_mem, _⟩ := dagEndProjLinkList_mem_id_parents hlist_proj
  have hnd_c : (children.map RegionAbs.id).Nodup := hnd_proj.sublist (List.filter_sublist.map RegionAbs.id)
  have hF_child := dagEnd_F_abs'_child outSyms children F_proj hnd_c
  have hF_non := dagEnd_F_abs'_non outSyms Ω_proj aid F_proj hnd_proj
  have hch_id_eq : children.map RegionAbs.id = childIds :=
    dagEnd_ch_id_eq hA_mem hAid hpar_nil hwf_c hlist_proj
  let nonChildren := Ω_proj.abs.filter (fun B => !B.parents.contains aid)
  have hsplit_proj_perm : Ω_proj.abs.Perm (children ++ nonChildren) :=
    dagEnd_perm_filter (fun C => C.parents.contains aid) Ω_proj.abs
  have hfin_abs_eq : Ω_fin.abs = Ω_proj.abs.map fun C =>
      if C.parents.contains aid then
        { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }
      else C.removeParent aid := by
    dsimp only [Ω_fin]
    simp only [SymState.removeParentAll, ← hdep_eq, dagEnd_depositAll_eq_map, List.map_map, Function.comp_def]
    refine List.map_congr_left fun C _ => ?_
    by_cases hp : C.parents.contains aid = true
    · simp only [hp, ↓reduceIte, RegionAbs.removeParent]
    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]
  have hfin_perm : (children.map (fun (C : RegionAbs) =>
      { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }) ++
      nonChildren.map (RegionAbs.removeParent aid)).Perm Ω_fin.abs := by
    rw [hfin_abs_eq]
    have hp := hsplit_proj_perm.symm.map (fun C =>
      if C.parents.contains aid then
        { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }
      else C.removeParent aid)
    rw [List.map_append] at hp
    have hl : children.map (fun C => if C.parents.contains aid then
          { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }
        else C.removeParent aid) =
        children.map (fun C => { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }) :=
      List.map_congr_left fun C hC => by
        have hp := (List.mem_filter.mp hC).2
        simp only [hp, ↓reduceIte, RegionAbs.removeParent]
    have hr : nonChildren.map (fun C => if C.parents.contains aid then
          { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }
        else C.removeParent aid) =
        nonChildren.map (RegionAbs.removeParent aid) :=
      List.map_congr_left fun B hB => by
        have hbf : B.parents.contains aid = false := by
          cases h : B.parents.contains aid
          · rfl
          · have hm := (List.mem_filter.mp hB).2; rw [h] at hm; cases hm
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    rwa [hl, hr] at hp
  iintro Hchildren_fin Hnon
  have hchildren_fix :
      ([∗list] C ∈ children,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx_mid env₃ edges'
          { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }
          (F_proj C.id ++ List.replicate (dagEnd_childDepositEntries outSyms C).length AbsEntryFrac.none)) ⊢@{IProp GF}
      ([∗list] C ∈ children.map (fun C =>
          { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }),
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env₃ edges' C (F_abs' C.id)) := by
    rw [BigSepL.bigSepL_map]
    refine dagEnd_bigSepL_mono fun C hC => ?_
    have hCm := List.mem_filter.mp hC
    obtain ⟨C₀, hC₀, hid₀, _, _⟩ := hfwd_mem C hCm.1
    have hC₀_mem := (List.mem_filter.mp hC₀).1
    have hC_ne : C.id ≠ aid := fun he => by
      have hb := (List.mem_filter.mp hC₀).2; simp [hid₀, he] at hb
    have hcons_c' : ectx_mid.consumers C.id = ectx'.consumers C.id := by
      dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs]
      simp only [beq_false_of_ne hC_ne, Bool.false_eq_true, ↓reduceIte]
      symm
      refine List.filter_eq_self.mpr fun cid hcid => bne_iff_ne.mpr fun hca => by
        rw [hca] at hcid
        obtain ⟨X₀, hX₀, hx₀, hmem⟩ := ((hwf_c.2.2.1 C₀ hC₀_mem).2 aid).mp (hid₀ ▸ hcid)
        have hXA := hwf_c.abs_unique hX₀ hA_mem (hx₀.trans hAid.symm)
        subst hXA; rw [hpar_nil] at hmem; cases hmem
    dsimp only [F_abs']; rw [RegionAbs.removeParent_id, hF_child C hC]
    exact OwnAbsDagEntry_congr_ectx
      (by simp [EdgeResCtx.inWiresOf, ectx_mid, ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid, hC_ne])
      (by simp [EdgeResCtx.outWiresOf, ectx_mid, ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid, hC_ne])
      (by simp [ectx_mid, ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid, hC_ne])
      hcons_c' (fun _ _ _ => .rfl) (fun _ _ _ => .rfl)
  ihave Hchildren_mapped := hchildren_fix $$ Hchildren_fin
  have hnon_fin : ([∗list] B ∈ nonChildren,
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx env₂ edges B (F_proj B.id)) ⊢@{IProp GF}
      ([∗list] B ∈ nonChildren.map (RegionAbs.removeParent aid),
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' env₃ edges' B (F_abs' B.id)) := by
    rw [BigSepL.bigSepL_map]
    refine dagEnd_bigSepL_mono fun B hB => ?_
    have hBm := List.mem_filter.mp hB
    have hnot_par : aid ∉ B.parents := fun hmem => by
      have hp : B.parents.contains aid = true := List.contains_iff_mem.mpr hmem
      have hbf := hBm.2; rw [hp] at hbf; cases hbf
    have hB_rm : B.removeParent aid = B := by
      dsimp only [RegionAbs.removeParent]
      congr 1; exact List.filter_eq_self.mpr fun p hp => bne_iff_ne.mpr (fun heq => hnot_par (heq ▸ hp))
    have hnot_ch_id : B.id ∉ children.map RegionAbs.id := by
      intro hmem
      simp only [List.mem_map] at hmem
      rcases hmem with ⟨X, hX, heq⟩
      have hXm := List.mem_filter.mp hX
      have hBX := dagEnd_abs_eq_of_id_eq hnd_proj hXm.1 hBm.1 heq
      subst hBX
      have hbf := hBm.2; rw [hXm.2] at hbf; cases hbf
    have hnot_ch_bool : childIds.contains B.id = false := by
      rw [← hch_id_eq]
      exact Bool.eq_false_iff.mpr fun h => hnot_ch_id (List.contains_iff_mem.mp h)
    have hback_b : env₂.backs B.id = env₃.backs B.id := (hfold_backs B.id hnot_ch_id).symm
    obtain ⟨B₀, hB₀, hid₀, hpar₀, _⟩ := hfwd_mem B hBm.1
    have hB₀_mem := (List.mem_filter.mp hB₀).1
    have hB_ne_aid : B.id ≠ aid := by
      have hb := (List.mem_filter.mp hB₀).2
      simpa [hid₀, bne_iff_ne] using hb
    have hwin_b : ectx.inWiresOf B.id = ectx'.inWiresOf B.id := by
      simp only [EdgeResCtx.inWiresOf, ectx', dagEnd_ectx', EdgeResCtx.clearAbs,
        dagEnd_ectx_mid, beq_false_of_ne hB_ne_aid, hnot_ch_bool, Bool.false_eq_true, ↓reduceIte]
    have hwout_b : ectx.outWiresOf B.id = ectx'.outWiresOf B.id := by
      simp only [EdgeResCtx.outWiresOf, ectx', dagEnd_ectx', EdgeResCtx.clearAbs,
        dagEnd_ectx_mid, beq_false_of_ne hB_ne_aid, Bool.false_eq_true, ↓reduceIte]
    have hret_b : ectx.retiredWires B.id = ectx'.retiredWires B.id := by
      simp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid,
        beq_false_of_ne hB_ne_aid, Bool.false_eq_true, ↓reduceIte]
    have hcons_b : ectx.consumers B.id = ectx'.consumers B.id := by
      dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs]
      simp only [beq_false_of_ne hB_ne_aid, Bool.false_eq_true, ↓reduceIte]
      symm
      refine List.filter_eq_self.mpr fun cid hcid => bne_iff_ne.mpr fun hca => by
        rw [hca] at hcid
        obtain ⟨C₀, hC₀, hc₀, hmem⟩ := ((hwf_c.2.2.1 B₀ hB₀_mem).2 aid).mp (hid₀ ▸ hcid)
        have hCA := hwf_c.abs_unique hC₀ hA_mem (hc₀.trans hAid.symm)
        subst hCA; rw [hpar_nil] at hmem; cases hmem
    have hedges_in_b : edgesExtraIn edges B.id = edgesExtraIn edges' B.id := by
      dsimp only [edges']
      exact (edgesExtraIn_filter_prod edges (fun e => e.prodId != aid) B.id fun e he hce =>
        bne_iff_ne.mpr fun hpa => by
          obtain ⟨_, _, ⟨C₀, hC₀, hc₀, hmem⟩⟩ := hwf_e e he
          have hCB := hwf_c.abs_unique hC₀ hB₀_mem (hc₀.trans (hce.trans hid₀.symm))
          subst hCB; exact hnot_par (hpar₀ ▸ (hpa ▸ hmem))).symm
    rw [hB_rm]; dsimp only [F_abs']; rw [hF_non B hB]
    refine (OwnAbsDagEntry_congr_back hback_b).trans ?_
    refine (OwnAbsDagEntry_congr_ectx hwin_b hwout_b hret_b hcons_b (fun _ _ _ => .rfl) (fun _ _ _ => .rfl)).trans ?_
    rw [OwnAbsDagEntry_congr_edges_eq hedges_in_b
      (edgesExtraOut_filter_ne_prod edges aid B.id hB_ne_aid).symm]
  ihave Hnon_mapped := hnon_fin $$ Hnon
  ihave Hall_fin := (BigSepL.bigSepL_append (PROP := IProp GF)).2 $$ [Hchildren_mapped Hnon_mapped]
  · iframe Hchildren_mapped Hnon_mapped
  iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hfin_perm).1
  iexact Hall_fin

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagEnd_symVal_containsSymB_imp_containsSym (σ : SymId) :
    ∀ v : SymVal, v.containsSymB σ = true → v.containsSym σ = true
  | .symB σ' _, h => by simpa [SymVal.containsSymB, SymVal.containsSym] using h
  | .borrowMut _ inner, h => by
    simpa [SymVal.containsSymB, SymVal.containsSym] using
      dagEnd_symVal_containsSymB_imp_containsSym σ inner (by simpa [SymVal.containsSymB] using h)
  | .loanShr _ inner, h => by
    simpa [SymVal.containsSymB, SymVal.containsSym] using
      dagEnd_symVal_containsSymB_imp_containsSym σ inner (by simpa [SymVal.containsSymB] using h)
  | .box inner, h => by
    simpa [SymVal.containsSymB, SymVal.containsSym] using
      dagEnd_symVal_containsSymB_imp_containsSym σ inner (by simpa [SymVal.containsSymB] using h)
  | .tuple fs, h | .variant _ _ _ fs, h | .array _ fs, h | .slice _ fs, h => by
    simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hfb⟩
    have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨f, hf, dagEnd_symVal_containsSymB_imp_containsSym σ f hfb⟩
  | .bool _, h | .int _ _, h | .char _, h | .fnDef _, h | .boxDerefPtr _ _, h | .bot _, h
  | .loanMut _ _, h | .borrowShr _ _, h | .borrowRes _ _, h | .borrowFake _, h | .sym _ _, h | .ignored _, h => by
    simp [SymVal.containsSymB] at h
termination_by v => sizeOf v
decreasing_by all_goals simp_wf; all_goals omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagEnd_ovsAbsEntryContainsSymB_false_of_containsSym_false
    {e : AbsProjEntry} {σ : SymId} (h : e.containsSym σ = false) :
    ovsAbsEntryContainsSymB e σ = false := by
  cases e with
  | borrowMut _ v | loanShr _ v =>
    cases hb : v.containsSymB σ
    · exact hb
    · have hs := dagEnd_symVal_containsSymB_imp_containsSym σ v hb
      simp [AbsProjEntry.containsSym, hs] at h
  | projBorrows σ' _ _ => simpa [ovsAbsEntryContainsSymB, AbsProjEntry.containsSym] using h
  | projLoans _ _ _ | loanMut _ _ | borrowShr _ _ | symProj _ _ _ _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagEnd_eq_of_map_fst_nodup {α β : Type} (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {a b : α}, a ∈ xs → b ∈ xs → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, hnd, a, b, ha, hb, heq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (heq ▸ List.mem_map_of_mem hb') hnd.1
    · exact absurd (heq.symm ▸ List.mem_map_of_mem ha') hnd.1
    · exact dagEnd_eq_of_map_fst_nodup f hnd.2 ha' hb' heq

private theorem dagEnd_post_deposit_header_wf
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {F_abs F_proj : AbsId → List AbsEntryFrac}
    {Ω Ω_proj Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {ex : List (AbsId × SymId × List RegionVar × SymTy × List RegionVar × SymTy)}
    {env_exec env₂ env₃ : SymExecEnv ctx}
    (hA_mem : A ∈ Ω.abs) (hAid : A.id = aid) (hpar_nil : A.parents = [])
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hlist_proj : DagEndProjLinkList ex (Ω.removeAbs aid) Ω_proj)
    (hdep_eq : dagEnd_depositAll aid outSyms Ω_proj.abs = Ω_mid.abs)
    (hnd_syms : (outSyms.map (fun p => p.2.1)).Nodup)
    (hfr_out : ∀ B ∈ Ω_proj.abs, ∀ os ∈ outSyms, B.containsSym os.2.1 = false)
    (hwf_c : EdgeResCtxWF Ω ectx) (hwf_e : HandoffEdgesWF Ω edges)
    (hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup)
    (hF_proj : ∀ B ∈ Ω_proj.abs, B.entries.length = (F_proj B.id).length)
    (hzip_proj : ∀ B ∈ Ω_proj.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_proj B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan))
    (hshr_proj : ∀ B ∈ Ω_proj.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_proj B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr))
    (hact_proj : ∀ B ∈ Ω_proj.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      ∀ p ∈ B.entries.zip (F_proj B.id), p.1.isActiveLoan = true →
        p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none)
    (hcoh_mid : ProjSlotTyCoherent Ω_mid) (hmut_mid : MutLoanSlotTyCoherent env L U Ω_mid)
    (hfr_env2 : ∀ bid, Ω_mid.AbsIdFresh bid → env₂.backs bid = fun _ => pure (SlotValMap.empty ctx))
    (hio_mid : ∀ ℓ ∈ Ω_mid.allLoans, env₂.innerOrigin ℓ ∈ env₂.usedOrigins)
    (hmem_orig : ∀ B ∈ Ω_mid.abs, ∃ B₀ ∈ Ω.abs, B₀.id = B.id)
    (hwire_u : ∀ A ∈ Ω.abs, ∀ o r τ,
      (o, r, τ) ∈ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id →
      o ∈ env_exec.usedOrigins)
    (hret_u : ∀ A ∈ Ω.abs, ∀ k ∈ ectx.retiredWires A.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env_exec.usedOrigins)
    (hio2 : env₂.innerOrigin = env_exec.innerOrigin) (hused2 : env₂.usedOrigins = env_exec.usedOrigins)
    (hio3 : env₃.innerOrigin = env_exec.innerOrigin) (hused3 : env₃.usedOrigins = env_exec.usedOrigins)
    (hbacks3 : ∀ bid, bid ∉ ((Ω_proj.abs.filter (fun C => C.parents.contains aid)).map RegionAbs.id) →
      env₃.backs bid = env₂.backs bid) :
    let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
    let ectx' := dagEnd_ectx' ectx aid childIds env_exec.innerOrigin outSyms
    let edges' := edges.filter (fun e => e.prodId != aid)
    let children := Ω_proj.abs.filter (fun C => C.parents.contains aid)
    let F_abs' := dagEnd_F_abs' outSyms children F_proj
    let Ω_fin := Ω_mid.removeParentAll aid
    Ω_fin.abs.map RegionAbs.id = (Ω.removeAbs aid).abs.map RegionAbs.id ∧
    (∀ B ∈ Ω_fin.abs, B.entries.length = (F_abs' B.id).length) ∧
    EdgeResCtxWF Ω_fin ectx' ∧
    HandoffEdgesWF Ω_fin edges' ∧
    ProjSlotTyCoherent Ω_fin ∧
    MutLoanSlotTyCoherent env L U Ω_fin ∧
    (∀ bid, Ω_fin.AbsIdFresh bid → env₃.backs bid = fun _ => pure (SlotValMap.empty ctx)) ∧
    (∀ ℓ ∈ Ω_fin.allLoans, env₃.innerOrigin ℓ ∈ env₃.usedOrigins) ∧
    (∀ B ∈ Ω_fin.abs, ∀ o r τ,
      (o, r, τ) ∈ ectx'.innerIn B.id ++ ectx'.innerOut B.id ++ ectx'.outerPipeIn B.id ++ ectx'.outerPipeOut B.id →
      o ∈ env₃.usedOrigins) ∧
    (∀ B ∈ Ω_fin.abs, ∀ k ∈ ectx'.retiredWires B.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env₃.usedOrigins) ∧
    (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) ∧
    (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) ∧
    (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
        p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) ∧
    (∀ B ∈ Ω_fin.abs, ∀ e ∈ B.entries, ∀ os ∈ outSyms,
      ovsAbsEntryContainsSymB e os.2.1 = false ∧
        (os.2.2.hasBorrows = false → e.containsSym os.2.1 = false)) := by
  intro childIds ectx' edges' children F_abs' Ω_fin
  have ⟨hfwd_mem, _⟩ := dagEndProjLinkList_mem_id_parents hlist_proj
  have hproj_id : Ω_proj.abs.map RegionAbs.id = (Ω.removeAbs aid).abs.map RegionAbs.id :=
    dagEndProjLinkList_map_id hlist_proj
  have hnd_proj : (Ω_proj.abs.map RegionAbs.id).Nodup := hproj_id ▸ hnd_rem
  have hnd_c : (children.map RegionAbs.id).Nodup := hnd_proj.sublist (List.filter_sublist.map RegionAbs.id)
  have hF_child := dagEnd_F_abs'_child outSyms children F_proj hnd_c
  have hF_non := dagEnd_F_abs'_non outSyms Ω_proj aid F_proj hnd_proj
  let nonChildren := Ω_proj.abs.filter (fun B => !B.parents.contains aid)
  have hsplit_proj_perm : Ω_proj.abs.Perm (children ++ nonChildren) :=
    dagEnd_perm_filter (fun C => C.parents.contains aid) Ω_proj.abs
  have hfin_abs_eq : Ω_fin.abs = Ω_proj.abs.map fun C =>
      if C.parents.contains aid then
        { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }
      else C.removeParent aid := by
    dsimp only [Ω_fin]
    simp only [SymState.removeParentAll, ← hdep_eq, dagEnd_depositAll_eq_map, List.map_map, Function.comp_def]
    refine List.map_congr_left fun C _ => ?_
    by_cases hp : C.parents.contains aid = true
    · simp only [hp, ↓reduceIte, RegionAbs.removeParent]
    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]
  have hfin_map_id_proj : Ω_fin.abs.map RegionAbs.id = (Ω_proj.abs.map (RegionAbs.removeParent aid)).map RegionAbs.id := by
    rw [hfin_abs_eq, List.map_map, List.map_map]
    refine List.map_congr_left fun C _ => by dsimp only [Function.comp_def]; split <;> rfl
  have hfin_map_id : Ω_fin.abs.map RegionAbs.id = (Ω.removeAbs aid).abs.map RegionAbs.id :=
    hfin_map_id_proj.trans (by simp [List.map_map, Function.comp_def, hproj_id])
  have hfin_perm : (children.map (fun (C : RegionAbs) =>
      { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }) ++
      nonChildren.map (RegionAbs.removeParent aid)).Perm Ω_fin.abs := by
    rw [hfin_abs_eq]
    have hp := hsplit_proj_perm.symm.map (fun C =>
      if C.parents.contains aid then
        { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }
      else C.removeParent aid)
    rw [List.map_append] at hp
    have hl : children.map (fun C => if C.parents.contains aid then
          { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }
        else C.removeParent aid) =
        children.map (fun C => { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }) :=
      List.map_congr_left fun C hC => by
        have hp := (List.mem_filter.mp hC).2
        simp only [hp, ↓reduceIte, RegionAbs.removeParent]
    have hr : nonChildren.map (fun C => if C.parents.contains aid then
          { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }
        else C.removeParent aid) =
        nonChildren.map (RegionAbs.removeParent aid) :=
      List.map_congr_left fun B hB => by
        have hbf : B.parents.contains aid = false := by
          cases h : B.parents.contains aid
          · rfl
          · have hm := (List.mem_filter.mp hB).2; rw [h] at hm; cases hm
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    rwa [hl, hr] at hp
  have hlen_fin : ∀ B ∈ Ω_fin.abs, B.entries.length = (F_abs' B.id).length := by
    intro B hB
    rcases List.mem_append.mp (hfin_perm.symm.subset hB) with hm | hm
    · rw [List.mem_map] at hm; rcases hm with ⟨C, hC, rfl⟩
      dsimp only [F_abs']
      simp only [RegionAbs.removeParent_id, List.length_append, hF_child C hC, List.length_replicate,
        hF_proj C (List.mem_filter.mp hC).1]
    · rw [List.mem_map] at hm; rcases hm with ⟨X, hX, rfl⟩
      rw [RegionAbs.removeParent_id, RegionAbs.removeParent_entries]
      dsimp only [F_abs', children]
      rw [hF_non X hX, hF_proj X (List.mem_filter.mp hX).1]
  have hwf_proj_rm : EdgeResCtxWF { Ω_proj with abs := Ω_proj.abs.map (RegionAbs.removeParent aid) } (ectx.clearAbs aid) ∧
      HandoffEdgesWF { Ω_proj with abs := Ω_proj.abs.map (RegionAbs.removeParent aid) } edges' :=
    dagEnd_wf_after_endAbs hA_mem hAid hpar_nil hwf_c hwf_e hnd_rem hlist_proj (Or.inl rfl)
  have hwf_c' : EdgeResCtxWF Ω_fin ectx' := by
    have hmem_iff : ∀ P, P ∈ Ω_fin.abs →
        ∃ Q ∈ Ω_proj.abs.map (RegionAbs.removeParent aid), Q.id = P.id ∧ Q.parents = P.parents := by
      intro P hP; rw [hfin_abs_eq, List.mem_map] at hP; rcases hP with ⟨C, hC, rfl⟩
      refine ⟨C.removeParent aid, List.mem_map_of_mem hC, ?_, ?_⟩
      · split <;> rfl
      · split <;> rfl
    have hmem_iff2 : ∀ Q ∈ Ω_proj.abs.map (RegionAbs.removeParent aid),
        ∃ P ∈ Ω_fin.abs, P.id = Q.id ∧ P.parents = Q.parents := by
      intro Q hQ; rw [List.mem_map] at hQ; rcases hQ with ⟨C, hC, rfl⟩
      refine ⟨if C.parents.contains aid then
          { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }
        else C.removeParent aid, hfin_abs_eq ▸ List.mem_map_of_mem hC, ?_, ?_⟩
      · split <;> rfl
      · split <;> rfl
    have hnd_fin : (Ω_fin.abs.map RegionAbs.id).Nodup := by
      rw [hfin_map_id_proj]; exact hwf_proj_rm.1.1
    have hin_sub : ∀ bid, (ectx'.inWiresOf bid).Sublist ((ectx.clearAbs aid).inWiresOf bid) := fun bid => by
      dsimp only [EdgeResCtx.inWiresOf, ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid]
      by_cases hba : (bid == aid) = true
      · simp [hba]
      · simp only [hba, Bool.false_eq_true, ↓reduceIte]
        refine List.Sublist.append ?_ ?_
        · refine List.Sublist.map _ ?_
          split
          · exact List.filter_sublist
          · exact List.Sublist.refl _
        · refine List.Sublist.map _ ?_
          split
          · exact List.filter_sublist
          · exact List.Sublist.refl _
    refine ⟨hnd_fin, hwf_proj_rm.1.2.1, fun P hP => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨Q, hQ, hid, _⟩ := hmem_iff P hP
      have ⟨hnd_q, hiff_q⟩ := hwf_proj_rm.1.2.2.1 Q hQ
      refine ⟨hid ▸ hnd_q, fun cid => ?_⟩
      change cid ∈ (ectx.clearAbs aid).consumers P.id ↔ _
      rw [← hid]; refine (hiff_q cid).trans ⟨?_, ?_⟩
      · rintro ⟨C₀, hC₀, hcid, hmem⟩
        obtain ⟨C, hC, hid_c, hpar_c⟩ := hmem_iff2 C₀ hC₀
        exact ⟨C, hC, hid_c.trans hcid, hpar_c ▸ hmem⟩
      · rintro ⟨C, hC, hcid, hmem⟩
        obtain ⟨C₀, hC₀, hid_c, hpar_c⟩ := hmem_iff C hC
        exact ⟨C₀, hC₀, hid_c.trans hcid, hpar_c ▸ hmem⟩
    · intro P hP k hk
      obtain ⟨Q, hQ, hid, _⟩ := hmem_iff P hP
      have ⟨hkt, hkd_in, hkd_out⟩ := hwf_proj_rm.1.2.2.2.1 Q hQ k (hid ▸ hk)
      refine ⟨hkt, fun B hB p hp => ?_, fun B hB p hp => ?_⟩
      · obtain ⟨QB, hQB, hidB, _⟩ := hmem_iff B hB
        exact hkd_in QB hQB p (hidB ▸ (hin_sub B.id).subset hp)
      · obtain ⟨QB, hQB, hidB, _⟩ := hmem_iff B hB
        exact hkd_out QB hQB p (hidB ▸ hp)
    · rw [List.map_flatMap]
      refine dagEnd_flatMap_nodup_of_sublist RegionAbs.id
          (fun A => (ectx'.inWiresOf A.id).map Prod.fst)
          (fun A => ((ectx.clearAbs aid).inWiresOf A.id).map Prod.fst)
          Ω_fin.abs (Ω_proj.abs.map (RegionAbs.removeParent aid)) hnd_fin (fun P hP => ?_) ?_
      · obtain ⟨Q, hQ, hid, _⟩ := hmem_iff P hP
        exact ⟨Q, hQ, hid, hid ▸ (hin_sub P.id).map Prod.fst⟩
      · rw [← List.map_flatMap]; exact hwf_proj_rm.1.2.2.2.2.1
    · rw [List.map_flatMap]
      refine dagEnd_flatMap_nodup_of_sublist RegionAbs.id
          (fun A => (ectx'.outWiresOf A.id).map Prod.fst)
          (fun A => ((ectx.clearAbs aid).outWiresOf A.id).map Prod.fst)
          Ω_fin.abs (Ω_proj.abs.map (RegionAbs.removeParent aid)) hnd_fin (fun P hP => ?_) ?_
      · obtain ⟨Q, hQ, hid, _⟩ := hmem_iff P hP
        exact ⟨Q, hQ, hid, hid ▸ List.Sublist.refl _⟩
      · rw [← List.map_flatMap]; exact hwf_proj_rm.1.2.2.2.2.2.1
    · intro A₁ hA₁ B₁ hB₁ p₁ hp₁ p₂ hp₂ heq
      obtain ⟨QA, hQA, hidA, _⟩ := hmem_iff A₁ hA₁
      obtain ⟨QB, hQB, hidB, _⟩ := hmem_iff B₁ hB₁
      exact hwf_proj_rm.1.wireTyAgree QA hQA QB hQB p₁ (hidA ▸ (hin_sub A₁.id).subset hp₁) p₂ (hidB ▸ hp₂) heq
    · intro bid hfb
      by_cases hba : bid = aid
      · subst hba
        exact (dagEnd_ectx_mid ectx bid childIds env_exec.innerOrigin outSyms).clearAbs_isClearedAt_self bid
      · have hfb_rm : ({ Ω_proj with abs := Ω_proj.abs.map (RegionAbs.removeParent aid) } : SymState).AbsIdFresh bid :=
          fun ⟨Q, hQ, hid⟩ => by
            obtain ⟨P, hP, hid_p, _⟩ := hmem_iff2 Q hQ
            exact hfb ⟨P, hP, hid_p.trans hid⟩
        have hc := hwf_proj_rm.1.fresh_isClearedAt bid hfb_rm
        have hcons_c : (ectx.clearAbs aid).consumers bid = [] := hc.1
        have hin_c : (ectx.clearAbs aid).innerIn bid = [] := hc.2.1
        have hout_c : (ectx.clearAbs aid).innerOut bid = [] := hc.2.2.1
        have hopi_c : (ectx.clearAbs aid).outerPipeIn bid = [] := hc.2.2.2.1
        have hopo_c : (ectx.clearAbs aid).outerPipeOut bid = [] := hc.2.2.2.2.1
        have hret_c : (ectx.clearAbs aid).retiredWires bid = [] := hc.2.2.2.2.2
        have hb_f : (bid == aid) = false := beq_false_of_ne hba
        simp only [EdgeResCtx.clearAbs, hb_f, Bool.false_eq_true, ↓reduceIte] at hcons_c hin_c hout_c hopi_c hopo_c hret_c
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid]
          simp only [hb_f, Bool.false_eq_true, ↓reduceIte, hcons_c]
        · dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid]
          simp only [hb_f, Bool.false_eq_true, ↓reduceIte]; split <;> simp [hin_c]
        · dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid]
          simp only [hb_f, Bool.false_eq_true, ↓reduceIte, hout_c]
        · dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid]
          simp only [hb_f, Bool.false_eq_true, ↓reduceIte]; split <;> simp [hopi_c]
        · dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid]
          simp only [hb_f, Bool.false_eq_true, ↓reduceIte, hopo_c]
        · dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid]
          simp only [hb_f, Bool.false_eq_true, ↓reduceIte, hret_c]
  have hwf_e' : HandoffEdgesWF Ω_fin edges' := fun e he => by
    obtain ⟨hs, ⟨P₀, hP₀, hp⟩, ⟨C₀, hC₀, hc, hmem⟩⟩ := hwf_proj_rm.2 e he
    rw [List.mem_map] at hP₀ hC₀
    rcases hP₀ with ⟨Px, hPx, rfl⟩; rcases hC₀ with ⟨Cx, hCx, rfl⟩
    let mk := fun C : RegionAbs => if C.parents.contains aid then
      { C.removeParent aid with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }
      else C.removeParent aid
    refine ⟨hs, ⟨mk Px, hfin_abs_eq ▸ List.mem_map_of_mem hPx, ?_⟩,
        ⟨mk Cx, hfin_abs_eq ▸ List.mem_map_of_mem hCx, ?_, ?_⟩⟩
    · dsimp only [mk]; split <;> exact hp
    · dsimp only [mk]; split <;> exact hc
    · dsimp only [mk]; split <;> exact hmem
  have hcoh' : ProjSlotTyCoherent Ω_fin := fun σ r τ₁ τ₂ h1 h2 => by
    have hup : ∀ τ, SymStateProjTyAt Ω_fin σ r τ → SymStateProjTyAt Ω_mid σ r τ := by
      intro τ hp; rcases hp with ⟨B, hB, e, he, hm⟩ | ⟨hb, hreg⟩
      · dsimp only [Ω_fin, SymState.removeParentAll] at hB
        rw [List.mem_map] at hB
        rcases hB with ⟨Bm, hBm, rfl⟩
        exact Or.inl ⟨Bm, hBm, e, he, hm⟩
      · refine Or.inr ⟨?_, hreg⟩
        rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, e, he, hs⟩
        · exact Or.inl ⟨x, v, hx, hv⟩
        · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
        · dsimp only [Ω_fin, SymState.removeParentAll] at hB
          rw [List.mem_map] at hB
          rcases hB with ⟨Bm, hBm, rfl⟩
          exact Or.inr (Or.inr ⟨Bm, hBm, e, he, hs⟩)
    exact hcoh_mid σ r τ₁ τ₂ (hup τ₁ h1) (hup τ₂ h2)
  have hmut' : MutLoanSlotTyCoherent env L U Ω_fin := fun A₁ hA₁ e₁ he₁ ℓ v he hv => by
    dsimp only [Ω_fin, SymState.removeParentAll] at hA₁
    rw [List.mem_map] at hA₁
    rcases hA₁ with ⟨B₁, hB₁, rfl⟩
    obtain ⟨τ₂, hpt, hc, hwf_sl, hm⟩ := hmut_mid B₁ hB₁ e₁ he₁ ℓ v he hv
    refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hm ty ?_⟩
    · unfold loanMutEraseTyCompat at hc ⊢
      simp only [Bool.and_eq_true, List.all_eq_true] at hc ⊢
      refine ⟨⟨hc.1.1, hc.1.2⟩, fun A₂ hA₂ e₂ he₂ => ?_⟩
      dsimp only [Ω_fin, SymState.removeParentAll] at hA₂
      rw [List.mem_map] at hA₂
      rcases hA₂ with ⟨B₂, hB₂, rfl⟩
      exact hc.2 B₂ hB₂ e₂ he₂
    · rcases hty with ⟨x, vx, hx, hvx⟩ | ⟨u, vu, hu, hvu⟩ | ⟨A₂, hA₂, hs⟩
      · exact Or.inl ⟨x, vx, hx, hvx⟩
      · exact Or.inr (Or.inl ⟨u, vu, hu, hvu⟩)
      · dsimp only [Ω_fin, SymState.removeParentAll] at hA₂
        rw [List.mem_map] at hA₂
        rcases hA₂ with ⟨B₂, hB₂, rfl⟩
        exact Or.inr (Or.inr ⟨B₂, hB₂, hs⟩)
  have hfr' : ∀ bid, Ω_fin.AbsIdFresh bid → env₃.backs bid = fun _ => pure (SlotValMap.empty ctx) := by
    intro bid hfb
    have hfb_mid : Ω_mid.AbsIdFresh bid := fun ⟨Bm, hBm, hid⟩ =>
      hfb ⟨Bm.removeParent aid, List.mem_map_of_mem hBm, hid⟩
    have hnot_ch : bid ∉ children.map RegionAbs.id := by
      intro hm; rw [List.mem_map] at hm; rcases hm with ⟨C, hC, rfl⟩
      have hC_proj := (List.mem_filter.mp hC).1
      have hmid_id : C.id ∈ Ω_mid.abs.map RegionAbs.id := by
        rw [(dagEnd_releaseAbs_map_id hrel).1, ← hproj_id]; exact List.mem_map_of_mem hC_proj
      rw [List.mem_map] at hmid_id; rcases hmid_id with ⟨Bm, hBm, hid⟩
      exact hfb_mid ⟨Bm, hBm, hid⟩
    rw [hbacks3 bid hnot_ch]; exact hfr_env2 bid hfb_mid
  have hio' : ∀ ℓ ∈ Ω_fin.allLoans, env₃.innerOrigin ℓ ∈ env₃.usedOrigins := by
    intro ℓ hℓ
    have hℓ_mid : ℓ ∈ Ω_mid.allLoans := by
      rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
      rcases hℓ with h | h | h | ⟨B, hB, hBc⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · dsimp only [Ω_fin, SymState.removeParentAll] at hB
        rw [List.mem_map] at hB
        rcases hB with ⟨Bm, hBm, rfl⟩
        exact Or.inr (Or.inr (Or.inr ⟨Bm, hBm, hBc⟩))
    have h := hio_mid ℓ hℓ_mid
    rw [hio2, hused2] at h
    rw [hio3, hused3]
    exact h
  have hwire_u' : ∀ B ∈ Ω_fin.abs, ∀ o r τ,
      (o, r, τ) ∈ ectx'.innerIn B.id ++ ectx'.innerOut B.id ++ ectx'.outerPipeIn B.id ++ ectx'.outerPipeOut B.id →
      o ∈ env₃.usedOrigins := fun B hB o r τ hm => by
    rw [hfin_abs_eq, List.mem_map] at hB; rcases hB with ⟨C, hC, hBeq⟩
    obtain ⟨C_rem, hC_rem, hid_rem, _, _⟩ := hfwd_mem C hC
    have hne_c : C.id ≠ aid := fun he => by
      have hb := (List.mem_filter.mp hC_rem).2; simp [hid_rem, he] at hb
    have hB_ne : B.id ≠ aid := by rw [← hBeq]; split <;> exact hne_c
    have hC_mid : C.id ∈ Ω_mid.abs.map RegionAbs.id := by
      rw [(dagEnd_releaseAbs_map_id hrel).1, ← hproj_id]
      exact List.mem_map_of_mem hC
    rw [List.mem_map] at hC_mid; rcases hC_mid with ⟨Bm, hBm, hidm⟩
    have hid_eq : B.id = Bm.id := by rw [← hBeq]; split <;> exact hidm.symm
    obtain ⟨B₀, hB₀, hid₀⟩ := hmem_orig Bm hBm
    have hbf : (B.id == aid) = false := beq_false_of_ne hB_ne
    have hm₀ : (o, r, τ) ∈ ectx.innerIn B₀.id ++ ectx.innerOut B₀.id ++ ectx.outerPipeIn B₀.id ++ ectx.outerPipeOut B₀.id := by
      rw [hid₀, ← hid_eq]
      simp only [List.mem_append] at hm ⊢
      rcases hm with ((h | h) | h) | h
      · left; left; left; dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid] at h
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
        split at h; exact (List.mem_filter.mp h).1; exact h
      · left; left; right; dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid] at h
        simpa only [hbf, Bool.false_eq_true, ↓reduceIte] using h
      · left; right; dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid] at h
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
        split at h; exact (List.mem_filter.mp h).1; exact h
      · right; dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid] at h
        simpa only [hbf, Bool.false_eq_true, ↓reduceIte] using h
    rw [hused3]; exact hwire_u B₀ hB₀ o r τ hm₀
  have hret_u' : ∀ B ∈ Ω_fin.abs, ∀ k ∈ ectx'.retiredWires B.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env₃.usedOrigins := fun B hB k hk o r hko => by
    rw [hfin_abs_eq, List.mem_map] at hB; rcases hB with ⟨C, hC, hBeq⟩
    obtain ⟨C_rem, hC_rem, hid_rem, _, _⟩ := hfwd_mem C hC
    have hne_c : C.id ≠ aid := fun he => by
      have hb := (List.mem_filter.mp hC_rem).2; simp [hid_rem, he] at hb
    have hB_ne : B.id ≠ aid := by rw [← hBeq]; split <;> exact hne_c
    have hC_mid : C.id ∈ Ω_mid.abs.map RegionAbs.id := by
      rw [(dagEnd_releaseAbs_map_id hrel).1, ← hproj_id]
      exact List.mem_map_of_mem hC
    rw [List.mem_map] at hC_mid; rcases hC_mid with ⟨Bm, hBm, hidm⟩
    have hid_eq : B.id = Bm.id := by rw [← hBeq]; split <;> exact hidm.symm
    obtain ⟨B₀, hB₀, hid₀⟩ := hmem_orig Bm hBm
    have hbf : (B.id == aid) = false := beq_false_of_ne hB_ne
    have hk₀ : k ∈ ectx.retiredWires B₀.id := by
      rw [hid₀, ← hid_eq]
      dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid] at hk
      simpa only [hbf, Bool.false_eq_true, ↓reduceIte] using hk
    rw [hused3]; exact hret_u B₀ hB₀ k hk₀ o r hko
  have hzip_fin : ∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan) := by
    intro B hB B₀ hB₀ hid
    rcases List.mem_append.mp (hfin_perm.symm.subset hB) with hm | hm
    · rw [List.mem_map] at hm; rcases hm with ⟨C, hC, rfl⟩
      have hlen_c := hF_proj C (List.mem_filter.mp hC).1
      dsimp only [F_abs']
      rw [RegionAbs.removeParent_id, hF_child C hC, List.zip_append hlen_c, List.filter_append]
      have hnil : ((dagEnd_childDepositEntries outSyms C).zip
          (List.replicate (dagEnd_childDepositEntries outSyms C).length AbsEntryFrac.none)).filter
          (fun (e, _) => !e.isActiveLoan) = [] := by
        rw [List.filter_eq_nil_iff]
        intro ⟨e, f⟩ hp
        have he := (List.of_mem_zip hp).1
        dsimp only [dagEnd_childDepositEntries] at he
        rw [List.mem_flatMap] at he
        rcases he with ⟨⟨_, _, ty⟩, _, hmem⟩
        by_cases htb : ty.hasBorrows = true
        · simp only [htb, ↓reduceIte] at hmem
          split at hmem
          · cases hmem
          · simp at hmem; subst hmem; simp [AbsProjEntry.isActiveLoan]
        · simp [htb] at hmem
      rw [hnil, List.append_nil]
      exact hzip_proj C (List.mem_filter.mp hC).1 B₀ hB₀ hid
    · rw [List.mem_map] at hm; rcases hm with ⟨X, hX, rfl⟩
      dsimp only [F_abs']
      rw [RegionAbs.removeParent_id, RegionAbs.removeParent_entries, hF_non X hX]
      exact hzip_proj X (List.mem_filter.mp hX).1 B₀ hB₀ hid
  have hshr_fin : ∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr) := by
    intro B hB B₀ hB₀ hid
    rcases List.mem_append.mp (hfin_perm.symm.subset hB) with hm | hm
    · rw [List.mem_map] at hm; rcases hm with ⟨C, hC, rfl⟩
      have hlen_c := hF_proj C (List.mem_filter.mp hC).1
      dsimp only [F_abs']
      rw [RegionAbs.removeParent_id, hF_child C hC, List.zip_append hlen_c, List.filter_append]
      have hnil : ((dagEnd_childDepositEntries outSyms C).zip
          (List.replicate (dagEnd_childDepositEntries outSyms C).length AbsEntryFrac.none)).filter
          (fun (e, _) => e.isLoanShr) = [] := by
        rw [List.filter_eq_nil_iff]
        intro ⟨e, f⟩ hp
        have he := (List.of_mem_zip hp).1
        dsimp only [dagEnd_childDepositEntries] at he
        rw [List.mem_flatMap] at he
        rcases he with ⟨⟨_, _, ty⟩, _, hmem⟩
        by_cases htb : ty.hasBorrows = true
        · simp only [htb, ↓reduceIte] at hmem
          split at hmem
          · cases hmem
          · simp at hmem; subst hmem; simp [AbsProjEntry.isLoanShr]
        · simp [htb] at hmem
      rw [hnil, List.append_nil]
      exact hshr_proj C (List.mem_filter.mp hC).1 B₀ hB₀ hid
    · rw [List.mem_map] at hm; rcases hm with ⟨X, hX, rfl⟩
      dsimp only [F_abs']
      rw [RegionAbs.removeParent_id, RegionAbs.removeParent_entries, hF_non X hX]
      exact hshr_proj X (List.mem_filter.mp hX).1 B₀ hB₀ hid
  have hact_fin : ∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
        p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none := by
    intro B hB B₀ hB₀ hid p hp hp_act
    rcases List.mem_append.mp (hfin_perm.symm.subset hB) with hm | hm
    · rw [List.mem_map] at hm; rcases hm with ⟨C, hC, rfl⟩
      have hlen_c := hF_proj C (List.mem_filter.mp hC).1
      dsimp only [F_abs'] at hp
      rw [RegionAbs.removeParent_id, hF_child C hC, List.zip_append hlen_c] at hp
      rcases List.mem_append.mp hp with hp_c | hp_dep
      · exact hact_proj C (List.mem_filter.mp hC).1 B₀ hB₀ hid p hp_c hp_act
      · exact Or.inr (List.mem_replicate.mp (List.of_mem_zip hp_dep).2).2
    · rw [List.mem_map] at hm; rcases hm with ⟨X, hX, rfl⟩
      dsimp only [F_abs'] at hp
      rw [RegionAbs.removeParent_id, RegionAbs.removeParent_entries, hF_non X hX] at hp
      exact hact_proj X (List.mem_filter.mp hX).1 B₀ hB₀ hid p hp hp_act
  have hnoSym_fin : ∀ B ∈ Ω_fin.abs, ∀ e ∈ B.entries, ∀ os ∈ outSyms,
      ovsAbsEntryContainsSymB e os.2.1 = false ∧
        (os.2.2.hasBorrows = false → e.containsSym os.2.1 = false) := by
    intro B hB e he os hos
    rw [hfin_abs_eq, List.mem_map] at hB
    rcases hB with ⟨C, hC, rfl⟩
    by_cases hpar_c : C.parents.contains aid = true
    · simp only [hpar_c, ↓reduceIte] at he
      rcases List.mem_append.mp he with h1 | h2
      · have hcs : e.containsSym os.2.1 = false := by
          have hfalse := hfr_out C hC os hos
          cases hc : e.containsSym os.2.1 with
          | false => rfl
          | true => exact absurd (hfalse.symm.trans (List.any_eq_true.mpr ⟨e, h1, hc⟩)) Bool.false_ne_true
        exact ⟨dagEnd_ovsAbsEntryContainsSymB_false_of_containsSym_false hcs, fun _ => hcs⟩
      · dsimp only [dagEnd_childDepositEntries] at h2
        rw [List.mem_flatMap] at h2
        rcases h2 with ⟨⟨ℓ₀, σ₀, ty₀⟩, hos₀, h2'⟩
        by_cases htb : ty₀.hasBorrows = true
        · simp only [htb, ↓reduceIte] at h2'
          split at h2'
          · cases h2'
          · simp only [List.mem_singleton] at h2'
            subst h2'
            refine ⟨rfl, fun hnoB => ?_⟩
            simp only [AbsProjEntry.containsSym, beq_eq_false_iff_ne]
            intro heq_σ
            have hos_eq := dagEnd_eq_of_map_fst_nodup (fun p : LLBC.Loan × SymId × SymTy => p.2.1)
              hnd_syms hos hos₀ heq_σ
            rw [hos_eq, htb] at hnoB
            cases hnoB
        · simp only [htb, Bool.false_eq_true, ↓reduceIte] at h2'
          cases h2'
    · have hpf : C.parents.contains aid = false := Bool.eq_false_iff.mpr hpar_c
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, RegionAbs.removeParent_entries] at he
      have hcs : e.containsSym os.2.1 = false := by
        have hfalse := hfr_out C hC os hos
        cases hc : e.containsSym os.2.1 with
        | false => rfl
        | true => exact absurd (hfalse.symm.trans (List.any_eq_true.mpr ⟨e, he, hc⟩)) Bool.false_ne_true
      exact ⟨dagEnd_ovsAbsEntryContainsSymB_false_of_containsSym_false hcs, fun _ => hcs⟩
  exact ⟨hfin_map_id, hlen_fin, hwf_c', hwf_e', hcoh', hmut', hfr', hio', hwire_u', hret_u',
    hzip_fin, hshr_fin, hact_fin, hnoSym_fin⟩

/-- DAG abstraction ending (`ReorgOneWithEnv.endAbsDag`): unified handling for `|childIds| = 0, 1, ≥ 2`.
    Executes `env_exec.backs aid (SlotValMap.empty ctx)` ONCE, binds `outSyms`, discharges `projLinks`
    onto ancestors, constructs `slotRes'` routing `.proj os.2.1 r ↦ .loanInner (innerOrigin os.1) r`,
    routes `edge` / `outerToPipe` / `proj → loanInner` wires into every surviving child, clears `aid`
    in `ectx'`, and preserves the full 10-conjunct `InterpAbsDag` header, exact post-`ectx'`/`slotRes'`/`edges'`
    identities, `zip` fraction invariants, and strengthened symbol-absence postconditions. -/
theorem InterpAbsDag_endAbsDag_fire
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω Ω_mid : SymState} {env_exec : SymExecEnv ctx}
    {aid : AbsId} {A : RegionAbs} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (htail : ReleaseSymsTailFresh hrel)
    (hnd_syms : (outSyms.map (fun p => p.2.1)).Nodup)
    (hnoInWires : ectx.inWiresOf aid = [])
    (hR'_nd : ∀ B ∈ (Ω.removeAbs aid).abs, ∀ e ∈ B.entries, e.regions.Nodup)
    (hproj_key_disj : ∀ B ∈ (Ω.removeAbs aid).abs, B.entries.Pairwise fun e₁ e₂ =>
      e₁.isActiveLoan = true → e₂.isActiveLoan = true →
      ∀ σ, e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions)
    (hpar_nd : ∀ C ∈ Ω.abs, C.parents.Nodup)
    (hdisj_outSyms : ((outSyms.filter (·.2.2.hasBorrows)).map (fun p => env_exec.innerOrigin p.1)).Nodup)
    (hinner_routed_perm : ∀ C ∈ Ω.abs, aid ∈ C.parents →
      (((ectx.innerIn C.id).filter (fun (o, r, _) =>
        outSyms.any fun (ℓ₀, _, ty₀) =>
          ty₀.hasBorrows && (o == env_exec.innerOrigin ℓ₀) &&
          (r != .erased) && ty₀.containsRegion r)).map
        (fun (o, r, τ) => (.loanInner o r, τ))).Perm
        (dagEnd_routedInnerKeys env_exec.innerOrigin outSyms C)) :
    let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
    let Ω_fin := Ω_mid.removeParentAll aid
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost
      (execEndAbsBack ctx aid outSyms projLinks childIds env_exec) Ψ -∗
    |={⊤}=> ∃ (Γ' : SymValEnv ctx) (env' : SymExecEnv ctx) (slotRes' : SlotResMap ctx GF)
        (ectx' : EdgeResCtx ctx GF) (edges' : List (HandoffEdge ctx GF))
        (F_abs' : AbsId → List AbsEntryFrac),
      ⌜env'.vals = Γ' ∧ Γ'.stat = env_exec.vals.stat ∧ env'.innerOrigin = env_exec.innerOrigin ∧
       env'.usedOrigins = env_exec.usedOrigins ∧
       ectx' = dagEnd_ectx' ectx aid childIds env_exec.innerOrigin outSyms ∧
       slotRes' = dagEnd_slotRes' slotRes env_exec.innerOrigin outSyms ∧
       edges' = edges.filter (fun e => e.prodId != aid) ∧
       (∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ' σ τ = env_exec.vals σ τ) ∧
       Ω_fin.abs.map RegionAbs.id = (Ω.removeAbs aid).abs.map RegionAbs.id ∧
       (∀ B ∈ Ω_fin.abs, B.entries.length = (F_abs' B.id).length) ∧
       (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
         (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
           (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) ∧
       (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
         (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
           (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) ∧
       (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
         ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
           p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) ∧
       (∀ k, (∀ os ∈ outSyms, os.2.2.hasBorrows = true → ∀ r, k ≠ .proj os.2.1 r) →
         slotRes' k = slotRes k) ∧
       (∀ B ∈ Ω_fin.abs, ∀ e ∈ B.entries, ∀ os ∈ outSyms,
         ovsAbsEntryContainsSymB e os.2.1 = false ∧
           (os.2.2.hasBorrows = false → e.containsSym os.2.1 = false))⌝ ∗
      NaPool γt (↑unsyncN) ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' edges' F_abs' Ω_fin env' ∗
      ([∗list] p ∈ outSyms, ∃ a_l1 : ctx.carrier p.2.2,
        ⌜Γ' p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel env ctx bridge p.2.2 a_l1⌝ ∗
        LoanMutSlotPayload env ctx bridge L γt slotRes' U (.loan p.1) p.2.2 a_l1) ∗
      Ψ env' := by
  intro childIds Ω_fin
  have hAid : A.id = aid := dagEnd_findAbs?_id hA
  have hA_mem : A ∈ Ω.abs := dagEnd_findAbs?_mem hA
  have hcan := RegionAbs.canEndNow_iff A |>.mp hcanEnd
  have hnl : ∀ e ∈ A.entries, e.isActiveLoan = false := (RegionAbs.hasNoLoans_iff A).mp hcan.2.1
  obtain ⟨ex, Ω_proj, hex_map, hlist_proj, hdep_eq, hex_mem, hfr_out, hsplit_wand⟩ :=
    dagEnd_splitReleaseSyms hrel htail
  have hmasks := dagEndProjLinkList_all_mask hlist_proj
  have ⟨hfwd_mem, _⟩ := dagEndProjLinkList_mem_id_parents hlist_proj
  let ectx_mid := dagEnd_ectx_mid ectx aid childIds env_exec.innerOrigin outSyms
  let ectx' := dagEnd_ectx' ectx aid childIds env_exec.innerOrigin outSyms
  let edges' : List (HandoffEdge ctx GF) := edges.filter (fun e => e.prodId != aid)
  let slotRes' := dagEnd_slotRes' slotRes env_exec.innerOrigin outSyms
  have hsr'_pres := dagEnd_slotRes'_pres slotRes env_exec.innerOrigin outSyms
  iintro Hdag Hpool Hwp
  icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF_len, Hdag⟩
  icases InterpAbsDag_split_abs hA huniq $$ Hdag with
    ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, hio, hwire_u, hret_u⟩, HA, Hrem⟩
  have hloans_fin : ∀ ℓ ∈ Ω_fin.allLoans, ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
    have hℓ_mid : ℓ ∈ Ω_mid.allLoans := by
      rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
      rcases hℓ with h | h | h | ⟨B, hB, hBc⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · dsimp only [Ω_fin, SymState.removeParentAll] at hB
        rw [List.mem_map] at hB
        rcases hB with ⟨Bm, hBm, rfl⟩
        exact Or.inr (Or.inr (Or.inr ⟨Bm, hBm, hBc⟩))
    exact dagEnd_allLoans_subset_of_findAbs hA_mem hrel ℓ hℓ_mid
  have hsr' := dagEnd_slotRes'_coherent slotRes L U env_exec.innerOrigin outSyms hloans_fin hsr
  have hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup := by
    have hp := (cntPerm_cons_removeAbs_of_findAbs? hA huniq).map RegionAbs.id |>.nodup_iff.mp hwf_c.1
    exact (List.nodup_cons.mp hp).2
  have hF_rem : ∀ B ∈ (Ω.removeAbs aid).abs, B.entries.length = (F_abs B.id).length :=
    fun B hB => hF_len B (List.mem_filter.mp hB).1
  icases dagEnd_unwrap_entry $$ HA with ⟨%held, Hheld, HA_w⟩
  irevert HA_w; unfold InterpAbsDagWand; iintro ⟨%_, Hwand⟩
  have hexIn_nil : edgesExtraIn edges aid = [] :=
    hAid ▸ edgesExtraIn_nil_of_parents_nil hwf_e hwf_c.1 hA_mem hcan.2.2
  let Φ : SlotValMap ctx → IProp GF := fun m_out =>
    Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost
      (match bindReleasedMutSyms? ctx m_out env_exec.vals outSyms with
       | none => Aeneas.ITree.ub "missing abs backward output for loan"
       | some Γ' =>
         let env₁ : SymExecEnv ctx := { env_exec.removeBack A.id with vals := Γ' }
         let env₂ : SymExecEnv ctx := projLinks.foldl (fun eAcc (ancId, σ, R') =>
           eAcc.partialApplyMap ancId (fun
             | .proj σ' r => if σ' == σ && R'.contains r then m_out (.proj σ' r) else none
             | _ => none)) env₁
         let env₃ : SymExecEnv ctx := childIds.foldl (fun eAcc cid =>
           let m_edge : SlotValMap ctx := fun
             | .edge p c k => if p == A.id && c == cid then m_out (.edge p c k) else none
             | .outerToPipe ℓ r => m_out (.outerToPipe ℓ r)
             | _ => none
           eAcc.preMapBack cid (fun m_c => m_edge.union (dagEnd_routeProjToInner env_exec.innerOrigin outSyms m_c))) env₂
         pure env₃) Ψ
  have hwp_def :
      Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost
        (execEndAbsBack ctx aid outSyms projLinks childIds env_exec) Ψ =
      Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost
        (env_exec.backs A.id (SlotValMap.empty ctx)) Φ := by
    simp only [execEndAbsBack, ← hAid]
    rw [Aeneas.ITree.wpWith_bind_eq]; rfl
  irevert Hwp; rw [hwp_def]; iintro Hwp
  have hHin0 : iprop(emp) ⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U (SlotValMap.empty ctx) A.entries :=
    dagEnd_InterpAbsInEntries_emp_of_hasNoLoans env ctx bridge L γt slotRes (U := U) (SlotValMap.empty ctx) hnl
  have hHwin0 : iprop(emp) ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) (SlotValMap.empty ctx) := by
    rw [hAid, hnoInWires, WireSlotBag_nil]
  have hHpar0 : iprop(emp) ⊢@{IProp GF}
      [∗list] pid ∈ A.parents, ectx.edgeRes pid A.id (SlotValMap.empty ctx) := by
    rw [hcan.2.2]; exact (BigSepL.bigSepL_nil (PROP := IProp GF)).2
  have hHexIn0 : iprop(emp) ⊢@{IProp GF}
      [∗list] p ∈ edgesExtraIn edges A.id, p.2 (SlotValMap.empty ctx) := by
    rw [hAid, hexIn_nil]; exact (BigSepL.bigSepL_nil (PROP := IProp GF)).2
  ihave Hin0 := hHin0 $$ [] ; · itrivial
  ihave Hwin0 := hHwin0 $$ [] ; · itrivial
  ihave Hpar0 := hHpar0 $$ [] ; · itrivial
  ihave HexIn0 := hHexIn0 $$ [] ; · itrivial
  imod Hwand $$ %(SlotValMap.empty ctx) %TermPost %Φ
    Hheld Hpool Hin0 Hwin0 Hpar0 HexIn0 Hwp with
    ⟨%m_out, %hdom_m, Hpool', Hout, Hwout, Hcons, HexOut, Hwp_rest⟩
  icases hsplit_wand m_out (F_abs aid) $$ Hout with ⟨HoutBag, HprojBags⟩
  icases bindReleasedMutSyms?_some_of_outSymsSlotBag outSyms env_exec.vals hnd_syms $$ HoutBag with
    ⟨%Γ', %⟨hbind, hpres_vals⟩, HoutSyms⟩
  irevert Hwp_rest; dsimp only [Φ]; rw [hbind]; dsimp only; rw [Aeneas.ITree.wpWith_pure]
  iintro Hfupd_ψ; imod Hfupd_ψ with Hψ
  let env₁ : SymExecEnv ctx := { (env_exec.removeBack aid) with vals := Γ' }
  have hrem_env1 :
      ([∗list] B ∈ (Ω.removeAbs aid).abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) ⊢@{IProp GF}
      ([∗list] B ∈ (Ω.removeAbs aid).abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₁ edges B (F_abs B.id)) := by
    refine dagEnd_bigSepL_mono fun B hB => ?_
    have hne : B.id ≠ aid := fun he => by have hb := (List.mem_filter.mp hB).2; simp [he] at hb
    exact OwnAbsDagEntry_congr_back (by simp [env₁, SymExecEnv.removeBack, SymExecEnv.insertBack, hne])
  ihave Hrem1 := hrem_env1 $$ Hrem
  let env₂ : SymExecEnv ctx := (ex.map fun x => (x.1, x.2.1, x.2.2.1)).foldl (fun eAcc (ancId, σ, R') =>
    eAcc.partialApplyMap ancId fun
      | .proj σ' r => if σ' == σ && R'.contains r then m_out (.proj σ' r) else none
      | _ => none) env₁
  have hfold_pres : ∀ (pls : List (AbsId × SymId × List RegionVar)) (e0 : SymExecEnv ctx),
      let e := pls.foldl (fun eAcc (ancId, σ, R') => eAcc.partialApplyMap ancId fun
        | .proj σ' r => if σ' == σ && R'.contains r then m_out (.proj σ' r) else none | _ => none) e0
      e.vals = e0.vals ∧ e.innerOrigin = e0.innerOrigin ∧ e.usedOrigins = e0.usedOrigins ∧
      (∀ bid, bid ∉ pls.map Prod.fst → e.backs bid = e0.backs bid) := by
    intro pls; induction pls with
    | nil => intro e0; exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    | cons p pls ih =>
      intro e0
      have h1 := ih (e0.partialApplyMap p.1 fun
        | .proj σ' r => if σ' == p.2.1 && p.2.2.contains r then m_out (.proj σ' r) else none | _ => none)
      refine ⟨h1.1, h1.2.1, h1.2.2.1, fun bid hnot => ?_⟩
      have h2 := h1.2.2.2 bid (fun hm => hnot (.tail _ hm))
      have hne : (bid == p.1) = false := beq_false_of_ne fun he => hnot (he ▸ .head _)
      dsimp only [SymExecEnv.partialApplyMap, SymExecEnv.insertBack] at h2
      rw [hne] at h2; exact h2
  have ⟨hvals2, hio2, hused2, hbacks2⟩ := hfold_pres (ex.map fun x => (x.1, x.2.1, x.2.2.1)) env₁
  have ⟨hcoh_ex, hcoh_mid, hmut_mid, hfr_env2, hio_mid, hmem_orig⟩ := dagEnd_release_header_pres
    hA_mem hAid hrel hex_map hlist_proj hex_mem hmasks hcoh hmut hfr hio
    (fun _ => rfl) hio2 hused2 hbacks2
  icases dagEnd_applyProjList_fold m_out hwf_c.2.1 (fun e he => (hwf_e e he).1)
      hlist_proj hnd_rem hF_rem (fun _ => hR'_nd) (fun _ => hproj_key_disj)
      hcoh_ex $$ HprojBags Hrem1 with
    ⟨%F_proj, %⟨hF_proj, hzip_proj, hshr_proj, hact_proj⟩, Hlist_proj⟩
  have hproj_slot :
      ([∗list] B ∈ Ω_proj.abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₂ edges B (F_proj B.id)) ⊢@{IProp GF}
      ([∗list] B ∈ Ω_proj.abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx env₂ edges B (F_proj B.id)) := by
    refine dagEnd_bigSepL_mono fun B hB => (OwnAbsDagEntry_congr_slotRes fun p hp a => ?_).1
    have hneq_os : ∀ os ∈ outSyms, os.2.2.hasBorrows = true → ∀ r, p.1 ≠ .proj os.2.1 r := by
      intro os hos _ r heq
      simp only [List.mem_append] at hp
      rcases hp with ((hp | hp) | hp) | hp
      · unfold absInKeys at hp; rw [List.mem_flatMap] at hp
        rcases hp with ⟨e, he, hpe⟩
        have hc : B.containsSym os.2.1 = true := by
          simp only [RegionAbs.containsSym, List.any_eq_true]
          refine ⟨e, he, ?_⟩
          cases e with
          | loanMut _ _ => simp [absInKeysOfEntry] at hpe; subst hpe; cases heq
          | projLoans σ₀ _ _ =>
            simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
            rcases hpe with ⟨_, _, _, _, rfl⟩; cases heq; simp [AbsProjEntry.containsSym]
          | symProj σ₀ _ _ il =>
            cases il
            · simp [absInKeysOfEntry] at hpe
            · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
              rcases hpe with ⟨_, _, _, _, rfl⟩; cases heq; simp [AbsProjEntry.containsSym]
          | _ => simp [absInKeysOfEntry] at hpe
        exact Bool.false_ne_true ((hfr_out B hB os hos).symm.trans hc)
      · simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases heq
      · unfold absOutKeys at hp; rw [List.mem_flatMap] at hp
        rcases hp with ⟨e, he, hpe⟩
        have hc : B.containsSym os.2.1 = true := by
          simp only [RegionAbs.containsSym, List.any_eq_true]
          refine ⟨e, he, ?_⟩
          cases e with
          | borrowMut _ v =>
            simp only [absOutKeysOfEntry, List.mem_map] at hpe
            rcases hpe with ⟨_, _, rfl⟩; cases heq
          | projBorrows σ₀ _ _ =>
            simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
            rcases hpe with ⟨_, _, _, _, rfl⟩; cases heq; simp [AbsProjEntry.containsSym]
          | symProj σ₀ _ _ il =>
            cases il
            · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
              rcases hpe with ⟨_, _, _, _, rfl⟩; cases heq; simp [AbsProjEntry.containsSym]
            · simp [absOutKeysOfEntry] at hpe
          | _ => simp [absOutKeysOfEntry] at hpe
        exact Bool.false_ne_true ((hfr_out B hB os hos).symm.trans hc)
      · simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases heq
    dsimp only [slotRes']; rw [hsr'_pres p.1 hneq_os]
    exact .rfl
  irevert Hψ; irevert HoutSyms; irevert HexOut; irevert Hcons; irevert Hwout; irevert Hpool'
  irevert Hlist_proj
  refine BI.entails_trans ?_ (BI.wand_mono hproj_slot .rfl)
  iintro _ Hlist_proj' Hpool' Hwout Hcons HexOut HoutSyms Hψ
  have hslot_route' := dagEnd_slotRes'_route slotRes env_exec.innerOrigin outSyms hnd_syms
  have hproj_id : Ω_proj.abs.map RegionAbs.id = (Ω.removeAbs aid).abs.map RegionAbs.id :=
    dagEndProjLinkList_map_id hlist_proj
  have hnd_proj : (Ω_proj.abs.map RegionAbs.id).Nodup := hproj_id ▸ hnd_rem
  let children := Ω_proj.abs.filter (fun C => C.parents.contains aid)
  let nonChildren := Ω_proj.abs.filter (fun B => !B.parents.contains aid)
  have hch_id_eq : children.map RegionAbs.id = childIds :=
    dagEnd_ch_id_eq hA_mem hAid hcan.2.2 hwf_c hlist_proj
  have hnd_c : (children.map RegionAbs.id).Nodup := hnd_proj.sublist (List.filter_sublist.map RegionAbs.id)
  irevert Hwout; rw [hAid]; iintro Hwout
  ihave Hcpay := dagEnd_endAbsDag_split_child_pay env_exec.innerOrigin outSyms m_out children
    hAid hA_mem hwf_c hwf_e hnd_c hch_id_eq $$ Hcons Hwout HexOut
  have hsplit_proj_perm : Ω_proj.abs.Perm (children ++ nonChildren) :=
    dagEnd_perm_filter (fun C => C.parents.contains aid) Ω_proj.abs
  icases (BigSepL.bigSepL_perm (PROP := IProp GF) hsplit_proj_perm).1 $$ Hlist_proj' with ⟨Hchildren, Hnon⟩
  have hdom_out : ∀ o r, m_out (.outerToPipe o r) ≠ none →
      (∃ τ, (o, r, τ) ∈ ectx.outerPipeOut aid) ∨ (.outerToPipe o r) ∈ ectx.retiredWires aid := by
    intro o r hne
    have hm := hdom_m.2 (.outerToPipe o r) (fun _ _ _ h => by cases h) (Option.isSome_iff_ne_none.mpr hne)
    simp only [List.map_append, List.mem_append, List.mem_map] at hm
    rcases hm with (⟨p, hp, hpe⟩ | ⟨p, hp, hpe⟩) | hret
    · unfold absOutKeys at hp; rw [List.mem_flatMap] at hp
      rcases hp with ⟨e, _, hke⟩
      cases e with
      | borrowMut _ v =>
        simp only [absOutKeysOfEntry, List.mem_map] at hke
        rcases hke with ⟨_, _, rfl⟩; cases hpe
      | projBorrows _ _ _ =>
        simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hke
        rcases hke with ⟨_, _, _, _, rfl⟩; cases hpe
      | symProj _ _ _ il =>
        cases il <;> simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hke
        · rcases hke with ⟨_, _, _, _, rfl⟩; cases hpe
        · cases hke
      | _ => simp [absOutKeysOfEntry] at hke
    · simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨ℓ', r', τ'⟩, hmem, rfl⟩
      · cases hpe
      · cases hpe; exact Or.inl ⟨τ', hAid ▸ hmem⟩
    · exact Or.inr (hAid ▸ hret)
  have hret_not_in : ∀ C ∈ children, ∀ x ∈ ectx_mid.outerPipeIn C.id,
      (.outerToPipe x.1 x.2.1) ∉ ectx.retiredWires aid := by
    intro C hC x hx hret
    have hCm := List.mem_filter.mp hC
    obtain ⟨C₀, hC₀, hid₀, _, _⟩ := hfwd_mem C hCm.1
    have hC_ch : childIds.contains C.id = true := List.contains_iff_mem.mpr (by
      rw [← hch_id_eq]; exact List.mem_map_of_mem hC)
    have hx' : x ∈ ectx.outerPipeIn C₀.id := by
      dsimp only [ectx_mid, dagEnd_ectx_mid] at hx; simp only [hC_ch, ↓reduceIte] at hx
      rw [hid₀]; exact (List.mem_filter.mp hx).1
    have hp : (BackSlotKey.outerToPipe x.1 x.2.1, x.2.2) ∈ ectx.inWiresOf C₀.id := by
      simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map]
      exact Or.inr ⟨x, hx', rfl⟩
    exact (hwf_c.2.2.2.1 A hA_mem (.outerToPipe x.1 x.2.1) (hAid ▸ hret)).2.1
      C₀ (List.mem_filter.mp hC₀).1 _ hp rfl
  have hcs_cond : ∀ C ∈ children,
      aid ∈ C.parents ∧ C.parents.Nodup ∧ C.id ≠ aid ∧
      ectx_mid.consumers C.id = ectx.consumers C.id ∧
      (∀ p c m, ectx_mid.edgeRes p c m = ectx.edgeRes p c m) ∧
      ectx_mid.outWiresOf C.id = ectx.outWiresOf C.id ∧
      ectx_mid.retiredWires C.id = ectx.retiredWires C.id ∧
      C.entries.length = (F_proj C.id).length ∧
      (((ectx.innerIn C.id).filter (dagEnd_isRoutedInner env_exec.innerOrigin outSyms)).map
        (fun (o, r, τ) => (.loanInner o r, τ))).Perm
        (dagEnd_routedInnerKeys env_exec.innerOrigin outSyms C) ∧
      (∀ x ∈ ectx_mid.innerIn C.id, ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
        x.1 = env_exec.innerOrigin os.1 →
        x.2.1 = .erased ∨ os.2.2.containsRegion x.2.1 = false) ∧
      (ectx.innerIn C.id).Perm
        (ectx_mid.innerIn C.id ++ (ectx.innerIn C.id).filter (dagEnd_isRoutedInner env_exec.innerOrigin outSyms)) ∧
      (ectx.outerPipeIn C.id).Perm
        (ectx_mid.outerPipeIn C.id ++ (ectx.outerPipeIn C.id).filter (fun x => (ectx.outerPipeOut aid).contains x)) ∧
      (∀ x ∈ ectx_mid.outerPipeIn C.id, ∀ y ∈ ectx.outerPipeOut aid, (x.1, x.2.1) = (y.1, y.2.1) → x = y) ∧
      (∀ x ∈ ectx_mid.outerPipeIn C.id, !((ectx.outerPipeOut aid).contains x) = true) := by
    intro C hC
    have hCm := List.mem_filter.mp hC
    obtain ⟨C₀, hC₀, hid₀, hpar₀, hreg₀⟩ := hfwd_mem C hCm.1
    have hC₀_mem := (List.mem_filter.mp hC₀).1
    have hC_ch : childIds.contains C.id = true := List.contains_iff_mem.mpr (by
      rw [← hch_id_eq]; exact List.mem_map_of_mem hC)
    have hC_ne : C.id ≠ aid := fun he => by
      have hb := (List.mem_filter.mp hC₀).2; simp [hid₀, he] at hb
    refine ⟨List.contains_iff_mem.mp hCm.2, hpar₀ ▸ hpar_nd C₀ hC₀_mem, hC_ne, rfl,
      (fun _ _ _ => rfl), rfl, rfl, hF_proj C hCm.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hid₀]
      have h1 := hinner_routed_perm C₀ hC₀_mem (hpar₀ ▸ List.contains_iff_mem.mp hCm.2)
      have hkeys_eq : dagEnd_routedInnerKeys env_exec.innerOrigin outSyms C₀ =
          dagEnd_routedInnerKeys env_exec.innerOrigin outSyms C := by
        simp only [dagEnd_routedInnerKeys, childProjRegs, hreg₀]
      exact h1.trans (List.Perm.of_eq hkeys_eq)
    · intro x hx os hos htb heq
      have hx' : x ∈ (ectx.innerIn C.id).filter (fun x => !dagEnd_isRoutedInner env_exec.innerOrigin outSyms x) := by
        dsimp only [ectx_mid, dagEnd_ectx_mid] at hx; simp only [hC_ch, ↓reduceIte] at hx; exact hx
      have hfm := (List.mem_filter.mp hx').2
      apply Classical.byContradiction
      intro hnot
      have hne_er : x.2.1 ≠ .erased := fun h => hnot (Or.inl h)
      have hcon : os.2.2.containsRegion x.2.1 = true := by
        by_cases hc : os.2.2.containsRegion x.2.1 = true
        · exact hc
        · exact absurd (Or.inr (Bool.eq_false_iff.mpr hc)) hnot
      have his : dagEnd_isRoutedInner env_exec.innerOrigin outSyms x = true := List.any_eq_true.mpr
        ⟨os, hos, by simp [htb, heq, hne_er, hcon]⟩
      simp [his] at hfm
    · have h1 := (dagEnd_perm_filter (dagEnd_isRoutedInner env_exec.innerOrigin outSyms) (ectx.innerIn C.id)).trans
        List.perm_append_comm
      dsimp only [ectx_mid, dagEnd_ectx_mid]; simp only [hC_ch, ↓reduceIte]; exact h1
    · have h1 := (dagEnd_perm_filter (fun x => (ectx.outerPipeOut aid).contains x) (ectx.outerPipeIn C.id)).trans
        List.perm_append_comm
      dsimp only [ectx_mid, dagEnd_ectx_mid]; simp only [hC_ch, ↓reduceIte]; exact h1
    · intro x hx y hy hxy
      have hx' : x ∈ (ectx.outerPipeIn C.id).filter (fun x => !(ectx.outerPipeOut aid).contains x) := by
        dsimp only [ectx_mid, dagEnd_ectx_mid] at hx; simp only [hC_ch, ↓reduceIte] at hx; exact hx
      have hp₁ : (BackSlotKey.outerToPipe x.1 x.2.1, x.2.2) ∈ ectx.inWiresOf C₀.id := by
        simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map]
        exact Or.inr ⟨x, hid₀ ▸ (List.mem_filter.mp hx').1, rfl⟩
      have hp₂ : (BackSlotKey.outerToPipe y.1 y.2.1, y.2.2) ∈ ectx.outWiresOf A.id := by
        simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map]
        exact Or.inr ⟨y, hAid ▸ hy, rfl⟩
      have hτ := hwf_c.2.2.2.2.2.2.1 C₀ hC₀_mem A hA_mem _ hp₁ _ hp₂
        (by rw [(Prod.mk.inj hxy).1, (Prod.mk.inj hxy).2])
      rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
      simp only [Prod.mk.injEq] at hxy hτ ⊢; exact ⟨hxy.1, hxy.2, hτ⟩
    · intro x hx
      have hx' : x ∈ (ectx.outerPipeIn C.id).filter (fun x => !(ectx.outerPipeOut aid).contains x) := by
        dsimp only [ectx_mid, dagEnd_ectx_mid] at hx; simp only [hC_ch, ↓reduceIte] at hx; exact hx
      exact (List.mem_filter.mp hx').2
  ihave Hchildren_fin := dagEnd_applyChildOuts_fold aid outSyms m_out env_exec.innerOrigin
      hwf_c.2.1 (fun e he => (hwf_e e he).1) hdisj_outSyms hslot_route' rfl hdom_out
      children env₂ F_proj hio2 hnd_c hret_not_in hcs_cond $$ Hcpay Hchildren
  let env₃ : SymExecEnv ctx := (children.map RegionAbs.id).foldl (fun eAcc cid =>
    let m_edge : SlotValMap ctx := fun
      | .edge p c k => if p == aid && c == cid then m_out (.edge p c k) else none
      | .outerToPipe ℓ r => m_out (.outerToPipe ℓ r)
      | _ => none
    eAcc.preMapBack cid (fun m_c => m_edge.union (dagEnd_routeProjToInner env_exec.innerOrigin outSyms m_c))) env₂
  have hfold3 := dagEnd_preMapBack_fold_pres (ctx := ctx) (fun cid m_c =>
    let m_edge : SlotValMap ctx := fun
      | .edge p c k => if p == aid && c == cid then m_out (.edge p c k) else none
      | .outerToPipe ℓ r => m_out (.outerToPipe ℓ r)
      | _ => none
    m_edge.union (dagEnd_routeProjToInner env_exec.innerOrigin outSyms m_c)) (children.map RegionAbs.id) env₂
  let F_abs' := dagEnd_F_abs' outSyms children F_proj
  ihave Hdag_list := dagEnd_children_nonChildren_finish outSyms env_exec.innerOrigin
    hlist_proj hdep_eq hA_mem hAid hcan.2.2 hwf_c hwf_e hnd_proj hfold3.2.2.2 $$ Hchildren_fin Hnon
  have hvals3 : env₃.vals = Γ' := hfold3.1.trans hvals2
  have hio3 : env₃.innerOrigin = env_exec.innerOrigin := hfold3.2.1.trans hio2
  have hused3 : env₃.usedOrigins = env_exec.usedOrigins := hfold3.2.2.1.trans hused2
  have ⟨hfin_map_id, hlen_fin, hwf_c', hwf_e', hcoh', hmut', hfr', hio', hwire_u', hret_u',
      hzip_fin, hshr_fin, hact_fin, hnoSym_fin⟩ :=
    dagEnd_post_deposit_header_wf hA_mem hAid hcan.2.2 hrel hlist_proj hdep_eq hnd_syms hfr_out hwf_c hwf_e
      hnd_rem hF_proj hzip_proj hshr_proj hact_proj hcoh_mid hmut_mid hfr_env2 hio_mid hmem_orig hwire_u hret_u
      hio2 hused2 hio3 hused3 hfold3.2.2.2
  have hOutSyms_sr' :
      ([∗list] p ∈ outSyms, ∃ a_l1 : ctx.carrier p.2.2,
        ⌜Γ' p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel env ctx bridge p.2.2 a_l1⌝ ∗
        LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan p.1) p.2.2 a_l1) ⊢@{IProp GF}
      ([∗list] p ∈ outSyms, ∃ a_l1 : ctx.carrier p.2.2,
        ⌜Γ' p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel env ctx bridge p.2.2 a_l1⌝ ∗
        LoanMutSlotPayload env ctx bridge L γt slotRes' U (.loan p.1) p.2.2 a_l1) := by
    refine dagEnd_bigSepL_mono fun p _ => ?_
    exact .rfl
  ihave HoutSyms' := hOutSyms_sr' $$ HoutSyms
  imodintro
  iexists Γ', env₃, slotRes', ectx', edges', F_abs'
  isplitr
  · ipureintro
    exact ⟨hvals3, dagEnd_bindReleasedMutSyms?_stat m_out env_exec.vals Γ' outSyms hbind,
      hio3, hused3, rfl, rfl, rfl, hpres_vals.2, hfin_map_id, hlen_fin,
      hzip_fin, hshr_fin, hact_fin, hsr'_pres, hnoSym_fin⟩
  iframe Hpool' HoutSyms'
  isplitl [Hdag_list]
  · unfold InterpAbsDag
    isplitr
    · ipureintro; exact ⟨hwf_c', hwf_e', hEnv, hcoh', hmut', hsr', hfr', hio', hwire_u', hret_u'⟩
    · iexact Hdag_list
  · rw [← hch_id_eq, ← hex_map]; dsimp only [env₃, env₂, env₁]; iexact Hψ

/-- Removes `aid` from the companion `InterpAbsShrDag`, extracting `OwnAbsShrEntry ... (shrReqs aid) A (F_abs aid)`
    and zeroing out `shrReqs` at `aid` (`fun id => if id == aid then [] else shrReqs id`). -/
theorem InterpAbsShrDag_removeAbs
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs aid) A (F_abs aid) ∗
      InterpAbsShrDag env L Γ Γ_symB S γt (fun id => if id == aid then [] else shrReqs id) F_abs (Ω.removeAbs aid) := by
  have hAid : A.id = aid := dagEnd_findAbs?_id hA
  have hpermΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id => if id == aid then [] else shrReqs id
  unfold InterpAbsShrDag
  iintro ⟨%⟨hnd_r, hmem_r, hfr_r⟩, Hlist⟩
  ihave Hcons := (BigSepL.bigSepL_perm (PROP := IProp GF) hpermΩ).1 $$ Hlist
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hcons with ⟨HA, Hrest⟩
  irevert HA; rw [hAid]; iintro HA
  isplitl [HA]; · iexact HA
  have hfm_eq : ∀ (xs : List RegionAbs), (∀ B ∈ xs, B.id ≠ aid) →
      (xs.flatMap fun B => shrReqs' B.id) = (xs.flatMap fun B => shrReqs B.id) := by
    intro xs hne
    induction xs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.flatMap_cons, shrReqs', beq_false_of_ne (hne B (.head _)), Bool.false_eq_true,
        ↓reduceIte, ih fun X hX => hne X (.tail _ hX)]
  have hne_rem : ∀ B ∈ (Ω.removeAbs aid).abs, B.id ≠ aid := fun B hB he => by
    have hb := (List.mem_filter.mp hB).2; simp [he] at hb
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · rw [hfm_eq (Ω.removeAbs aid).abs hne_rem]
      have hperm_fm := (dagEnd_perm_flatMap (fun B => shrReqs B.id) hpermΩ.symm).map Prod.fst
      have hnd_all := hperm_fm.nodup_iff.mpr hnd_r
      simp only [List.flatMap_cons, List.map_append] at hnd_all
      exact (List.nodup_append.mp hnd_all).2.1
    · intro B hB p hp
      have hne := hne_rem B hB
      have hp' : p ∈ shrReqs B.id := by
        dsimp only [shrReqs'] at hp
        simpa only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] using hp
      exact hmem_r B (List.mem_filter.mp hB).1 p hp'
    · intro bid hfb
      by_cases hba : bid = aid
      · simp [hba]
      · simp only [beq_false_of_ne hba, Bool.false_eq_true, ↓reduceIte]
        exact hfr_r bid fun ⟨B, hB, hid⟩ =>
          hfb ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr (hid ▸ hba)⟩, hid⟩
  · have hmono :
        ([∗list] B ∈ (Ω.removeAbs aid).abs,
          OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs B.id) B (F_abs B.id)) ⊢@{IProp GF}
        ([∗list] B ∈ (Ω.removeAbs aid).abs,
          OwnAbsShrEntry env L Γ Γ_symB S γt (if B.id == aid then [] else shrReqs B.id) B (F_abs B.id)) :=
      dagEnd_bigSepL_mono fun B hB => by
        simp only [beq_false_of_ne (hne_rem B hB)]; exact .rfl
    iapply hmono; iexact Hrest

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagEnd_flatMap_eq_of_map_id {β : Type} (f : AbsId → List β) :
    ∀ (xs ys : List RegionAbs), xs.map RegionAbs.id = ys.map RegionAbs.id →
      xs.flatMap (fun A => f A.id) = ys.flatMap (fun A => f A.id)
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.flatMap_cons, h.1, dagEnd_flatMap_eq_of_map_id f xs ys h.2]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagEnd_mem_zip_of_mem_left {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      ∀ {x}, x ∈ xs → ∃ y, (x, y) ∈ xs.zip ys
  | [], [], _, _, hx => by cases hx
  | _ :: _, y :: _, _, _, .head _ => ⟨y, by simp⟩
  | _ :: xs, _ :: ys, hlen, x, .tail _ hx => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    obtain ⟨y, hy⟩ := dagEnd_mem_zip_of_mem_left hlen hx
    exact ⟨y, by simp [hy]⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagEnd_perm_absEntryFrac_partition (ps : List (AbsProjEntry × AbsEntryFrac)) :
    ps.Perm
      (ps.filter (fun p => !p.1.isActiveLoan) ++
       (ps.filter (fun p => p.1.isLoanShr) ++
        ps.filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr))) := by
  have h1 := dagEnd_perm_filter (fun p : AbsProjEntry × AbsEntryFrac => !p.1.isActiveLoan) ps
  have h2 := dagEnd_perm_filter (fun p : AbsProjEntry × AbsEntryFrac => p.1.isLoanShr)
    (ps.filter (fun p => !(!p.1.isActiveLoan)))
  have hf1 : (ps.filter (fun p => !(!p.1.isActiveLoan))).filter (fun p => p.1.isLoanShr) =
      ps.filter (fun p => p.1.isLoanShr) := by
    rw [List.filter_filter]
    refine List.filter_congr fun p _ => ?_
    cases p.1 <;> simp [AbsProjEntry.isActiveLoan, AbsProjEntry.isLoanShr]
  have hf2 : (ps.filter (fun p => !(!p.1.isActiveLoan))).filter (fun p => !p.1.isLoanShr) =
      ps.filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr) := by
    rw [List.filter_filter]
    refine List.filter_congr fun p _ => ?_
    simp [Bool.and_comm]
  rw [hf1, hf2] at h2
  exact h1.trans (h2.append_left _)

private theorem dagEnd_interpAbsEntryF_otherAct_eq
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {e : AbsProjEntry} (f : AbsEntryFrac)
    (hact : e.isActiveLoan = true) (hns : e.isLoanShr = false) :
    InterpAbsEntryF env L Γ Γ_symB S γt e f ⊣⊢@{IProp GF} ⌜f = .none⌝ := by
  cases e with
  | projBorrows _ _ _ | borrowMut _ _ | borrowShr _ _ =>
    simp [AbsProjEntry.isActiveLoan] at hact
  | loanShr _ _ => simp [AbsProjEntry.isLoanShr] at hns
  | projLoans _ _ _ | loanMut _ _ | symProj _ _ _ _ =>
    unfold InterpAbsEntryF InterpAbsEntry; dsimp only
    isplit
    · iintro ⟨%hf, _⟩; ipureintro; exact hf
    · iintro %hf; isplitr; · { ipureintro; exact hf }; itrivial

private theorem dagEnd_bigSepL_otherAct_extract
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ ps : List (AbsProjEntry × AbsEntryFrac),
      (∀ p ∈ ps, p.1.isActiveLoan = true ∧ p.1.isLoanShr = false) →
      ([∗list] p ∈ ps, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
        ⌜∀ p ∈ ps, p.2 = .none⌝
  | [], _ => by iintro _; ipureintro; intro _ h; cases h
  | p :: ps, hall => by
    refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans ?_
    iintro ⟨Hhd, Htl⟩
    have hp := hall p (.head _)
    ihave %hf := (dagEnd_interpAbsEntryF_otherAct_eq env L Γ Γ_symB S γt p.2 hp.1 hp.2).1 $$ Hhd
    ihave %hfs := dagEnd_bigSepL_otherAct_extract env L Γ Γ_symB S γt ps
      (fun q hq => hall q (.tail _ hq)) $$ Htl
    ipureintro
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq_tl
    · exact hf
    · exact hfs q hq_tl

private theorem dagEnd_bigSepL_otherAct_build
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ ps : List (AbsProjEntry × AbsEntryFrac),
      (∀ p ∈ ps, p.1.isActiveLoan = true ∧ p.1.isLoanShr = false ∧ p.2 = .none) →
      iprop(emp) ⊢@{IProp GF}
        ([∗list] p ∈ ps, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2)
  | [], _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
  | p :: ps, hall => by
    refine .trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    iintro _
    have hp := hall p (.head _)
    isplitl []
    · iapply (dagEnd_interpAbsEntryF_otherAct_eq env L Γ Γ_symB S γt p.2 hp.1 hp.2.1).2
      ipureintro; exact hp.2.2
    · iapply (dagEnd_bigSepL_otherAct_build env L Γ Γ_symB S γt ps
        (fun q hq => hall q (.tail _ hq)))
      itrivial

private theorem dagEnd_interpAbsEntriesF_step
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {B B₀ : RegionAbs} {fs fs₀ : List AbsEntryFrac}
    (hlen : B.entries.length = fs.length)
    (hnon : (B.entries.zip fs).filter (fun (e, _) => !e.isActiveLoan) =
      (B₀.entries.zip fs₀).filter (fun (e, _) => !e.isActiveLoan))
    (hshr : (B.entries.zip fs).filter (fun (e, _) => e.isLoanShr) =
      (B₀.entries.zip fs₀).filter (fun (e, _) => e.isLoanShr))
    (hact : ∀ p ∈ B.entries.zip fs, p.1.isActiveLoan = true → p ∈ B₀.entries.zip fs₀ ∨ p.2 = .none) :
    InterpAbsEntriesF env L Γ Γ_symB S γt B₀.entries fs₀ ⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt B.entries fs := by
  unfold InterpAbsEntriesF
  iintro ⟨_, H0⟩
  ihave Hpart0 := (BigSepL.bigSepL_perm (PROP := IProp GF)
    (dagEnd_perm_absEntryFrac_partition (B₀.entries.zip fs₀))).1 $$ H0
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hpart0 with ⟨Hnon0, Hrest0⟩
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hrest0 with ⟨Hshr0, Hother0⟩
  have hother_cond0 : ∀ p ∈ (B₀.entries.zip fs₀).filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr),
      p.1.isActiveLoan = true ∧ p.1.isLoanShr = false := fun p hp => by
    have hm := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
    exact hm
  ihave %hnone0 := dagEnd_bigSepL_otherAct_extract env L Γ Γ_symB S γt _ hother_cond0 $$ Hother0
  have hother_cond : ∀ p ∈ (B.entries.zip fs).filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr),
      p.1.isActiveLoan = true ∧ p.1.isLoanShr = false ∧ p.2 = .none := fun p hp => by
    have hmf := List.mem_filter.mp hp
    have hm2 : p.1.isActiveLoan = true ∧ p.1.isLoanShr = false := by
      simpa only [Bool.and_eq_true, Bool.not_eq_true'] using hmf.2
    refine ⟨hm2.1, hm2.2, ?_⟩
    rcases hact p hmf.1 hm2.1 with hp₀ | hp_none
    · exact hnone0 p (List.mem_filter.mpr ⟨hp₀, hmf.2⟩)
    · exact hp_none
  have hother_ent : iprop(emp) ⊢@{IProp GF}
      ([∗list] p ∈ (B.entries.zip fs).filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr),
        InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) :=
    dagEnd_bigSepL_otherAct_build env L Γ Γ_symB S γt _ hother_cond
  ihave Hother := hother_ent $$ [] ; · itrivial
  isplitr; · ipureintro; exact hlen
  iapply (BigSepL.bigSepL_perm (PROP := IProp GF)
    (dagEnd_perm_absEntryFrac_partition (B.entries.zip fs)).symm).1
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
  isplitl [Hnon0]
  · rw [hnon]; iexact Hnon0
  · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
    isplitl [Hshr0]
    · rw [hshr]; iexact Hshr0
    · iexact Hother

/-- Transports `InterpAbsShrDag` across `endAbsFlat` / `endAbsDag` (`[P1-2]`), preserving
    non-active-loan and `.loanShr` zip entries while regenerating non-`.loanShr` active-loan
    entries (`loanMut`, `projLoans`, `symProj _ _ _ true`) whose fractions are `AbsEntryFrac.none`. -/
theorem InterpAbsShrDag_endAbs_step
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {Ω_rem Ω_after : SymState}
    (hid_map : Ω_after.abs.map RegionAbs.id = Ω_rem.abs.map RegionAbs.id)
    (hlen_rem : ∀ B₀ ∈ Ω_rem.abs, B₀.entries.length = (F_abs B₀.id).length)
    (hlen_after : ∀ B ∈ Ω_after.abs, B.entries.length = (F_abs' B.id).length)
    (hzip_non : ∀ B ∈ Ω_after.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan))
    (hzip_shr : ∀ B ∈ Ω_after.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr))
    (hzip_act : ∀ B ∈ Ω_after.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
        p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) :
    InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs Ω_rem ⊢@{IProp GF}
      InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs' Ω_after := by
  have hmem_match : ∀ B ∈ Ω_after.abs, ∃ B₀ ∈ Ω_rem.abs, B.id = B₀.id := fun B hB => by
    have hm : B.id ∈ Ω_rem.abs.map RegionAbs.id := by
      rw [← hid_map]; exact List.mem_map_of_mem hB
    rw [List.mem_map] at hm
    rcases hm with ⟨B₀, hB₀, hid⟩
    exact ⟨B₀, hB₀, hid.symm⟩
  have hlist_step :
      ∀ (xs ys : List RegionAbs),
        xs.map RegionAbs.id = ys.map RegionAbs.id →
        (∀ B ∈ xs, B ∈ Ω_after.abs) →
        (∀ B₀ ∈ ys, B₀ ∈ Ω_rem.abs) →
        ([∗list] B₀ ∈ ys, OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs B₀.id) B₀ (F_abs B₀.id)) ⊢@{IProp GF}
        ([∗list] B ∈ xs, OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs B.id) B (F_abs' B.id)) := by
    intro xs
    induction xs with
    | nil =>
      intro ys hmap _ _
      cases ys with
      | nil => exact .rfl
      | cons _ _ => simp at hmap
    | cons B Bs ih =>
      intro ys hmap hxs hys
      cases ys with
      | nil => simp at hmap
      | cons B₀ B₀s =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        rcases hmap with ⟨hid, htl⟩
        refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans
          (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
        refine BI.sep_mono ?_ (ih B₀s htl (fun X hX => hxs X (.tail _ hX)) (fun X hX => hys X (.tail _ hX)))
        have hB := hxs B (.head _)
        have hB₀ := hys B₀ (.head _)
        have hstep := dagEnd_interpAbsEntriesF_step env L Γ Γ_symB S γt
          (hlen_after B hB) (hzip_non B hB B₀ hB₀ hid) (hzip_shr B hB B₀ hB₀ hid) (hzip_act B hB B₀ hB₀ hid)
        cases hr : shrReqs B.id with
        | nil =>
          have hr₀ : shrReqs B₀.id = [] := hid ▸ hr
          rw [hr₀, OwnAbsShrEntry_nil, OwnAbsShrEntry_nil]
          exact hstep
        | cons q reqs =>
          have hr₀ : shrReqs B₀.id = q :: reqs := hid ▸ hr
          rw [hr₀]
          unfold OwnAbsShrEntry
          iintro Hent Hpool Hreqs
          imod Hent $$ Hpool Hreqs with ⟨Hpool', H0⟩
          imodintro
          isplitl [Hpool']; · iexact Hpool'
          iapply hstep; iexact H0
  unfold InterpAbsShrDag
  iintro ⟨%⟨hnd, hmem, hfr⟩, Hlist⟩
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · rw [dagEnd_flatMap_eq_of_map_id shrReqs Ω_after.abs Ω_rem.abs hid_map]
      exact hnd
    · intro B hB p hp
      obtain ⟨B₀, hB₀, hid⟩ := hmem_match B hB
      obtain ⟨snap, hsn⟩ := hmem B₀ hB₀ p (hid ▸ hp)
      obtain ⟨f, hf⟩ := dagEnd_mem_zip_of_mem_left (hlen_rem B₀ hB₀) hsn
      have hfm : (.loanShr p.1 snap, f) ∈ (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr) :=
        List.mem_filter.mpr ⟨hf, rfl⟩
      rw [← hzip_shr B hB B₀ hB₀ hid] at hfm
      exact ⟨snap, (List.of_mem_zip (List.mem_filter.mp hfm).1).1⟩
    · intro aid haid
      apply hfr aid
      intro ⟨B₀, hB₀, hid₀⟩
      have hm : aid ∈ Ω_after.abs.map RegionAbs.id := by
        rw [hid_map]; exact List.mem_map.mpr ⟨B₀, hB₀, hid₀⟩
      rw [List.mem_map] at hm
      rcases hm with ⟨B, hB, hid⟩
      exact haid ⟨B, hB, hid⟩
  · iapply (hlist_step Ω_after.abs Ω_rem.abs hid_map (fun _ h => h) (fun _ h => h))
    iexact Hlist

end DagEndFire

/-! ## Section 4: Silent Kernel Sanity Canaries -/

section SilentCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private noncomputable example : @InterpAbsDag_endAbsFlat_fire = @InterpAbsDag_endAbsFlat_fire := rfl
private noncomputable example : @InterpAbsDag_clearAbs_fire = @InterpAbsDag_clearAbs_fire := rfl
private noncomputable example : @InterpAbsDag_endAbsDag_fire = @InterpAbsDag_endAbsDag_fire := rfl
private noncomputable example : @InterpAbsShrDag_removeAbs = @InterpAbsShrDag_removeAbs := rfl
private noncomputable example : @InterpAbsShrDag_endAbs_step = @InterpAbsShrDag_endAbs_step := rfl

end SilentCanaries

end Aeneas.IrisWP