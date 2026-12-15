/-
  Phase-2 Reference-Misc, BoxDerefTransmute, Unsize, Discriminant, & Len-Slice Instantiation
  (`Aeneas.IrisWP.EvalRvalSoundInstRefMisc`, Milestone `M58` Part 2 / Instantiation Bridge).

  Target module path: `Proofs.Aeneas.IrisWP.EvalRvalSoundInstRefMisc`
  Re-exports `CharonPlaceStepPinFocusWf sc ctx hwf hbase` from `EvalRvalSoundInstRefCore`
  and concretely discharges the 7 misc/unsize/box/discriminant/len fields of `CharonRvalStaticWf sc ctx`:
  - `#25` (`ers_inst_boxDerefTransmute_focus_p2`)
  - `#27` (`ers_inst_unsizeArrayShr_repack_p2`)
  - `#28` (`ers_inst_unsizeArrayMut_repack_p2`)
  - `#29` (`ers_inst_unsizeArrayRes_repack_p2`)
  - `#30` (`ers_inst_discriminantConcrete_focus_p2`)
  - `#32` (`ers_inst_discriminantSym_focus_p2`)
  - `#34` (`ers_inst_lenSlice_focus_p2`)
-/
import Proofs.Aeneas.IrisWP.EvalRvalSoundInstRefCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 2 (cont.): `borrowMut` Unsize Body Swap & `#27`, `#28`, `#29` -/

section ArrayUnsizeRepackMisc

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

private theorem ers_inst_swap_pending_body_borrowMut_slice
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    {hwf : CharonFunStaticWf sc ctx} {hbase : CharonEvalStaticWf sc ctx}
    (hpinWf : CharonPlaceStepPinFocusWf sc ctx hwf hbase)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω₁ : SymState} {env₁ : SymExecEnv sc.ctx}
    {ℓ ℓ_w : LLBC.Loan} {elemTy elemTy_d : SymTy} {len : Nat} {es : List SymVal}
    (wit : CharonStateWit sc γt (pushPendingAnons Ω₁ [.borrowMut ℓ (.array elemTy es)]) env₁)
    (extHook : CharonExtPinHook T GF sc)
    (hstab : CharonExtPinExprStable sc extHook)
    (hunsStab : CharonExtPinUnsizeMutStable sc extHook)
    (hwf_next : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnons Ω₁ [.borrowMut ℓ (.slice elemTy_d es)]))
    (hnl_arr : (SymVal.borrowMut ℓ (.array elemTy es)).hasLoans = false)
    (hnb_bdp : boxDerefPtrPlacesInVal (.array elemTy es) = [])
    (hloanArr : Ω₁.hasLoanMutArray ℓ len = true)
    {llbcAnon' : LLBC.Unnamed → LLBCVal}
    (hll_eq : ∀ w, w ≠ Ω₁.freshAnon → llbcAnon' w = wit.llbcAnon w)
    (_hll_u : llbcAnon' Ω₁.freshAnon = .borrowRes ℓ_w) :
    let U' : LLBC.Loan → Option Nat := fun ℓp => if ℓp == wit.L ℓ then some len else wit.U ℓp
    CharonStateInterpBodyPending sc γt γf fr Ω₁ [.borrowMut ℓ (.array elemTy es)] env₁ wit extHook ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt (pushPendingAnons Ω₁ [.borrowMut ℓ (.slice elemTy_d es)]) env₁,
        ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.S = wit.S ∧
          wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
          wit'.F_anon = wit.F_anon ∧ wit'.llbcAnon = llbcAnon' ∧ wit'.U = U'⌝ ∗
        CharonStateInterpBodyPending sc γt γf fr Ω₁ [.borrowMut ℓ (.slice elemTy_d es)] env₁ wit' extHook := by
  intro U'
  let v_old := SymVal.borrowMut ℓ (.array elemTy es)
  let v_new := SymVal.borrowMut ℓ (.slice elemTy_d es)
  let Ω_old := pushPendingAnon Ω₁ v_old
  let Ω_new := pushPendingAnon Ω₁ v_new
  let u := Ω₁.freshAnon
  have hfr : Ω₁.AnonFresh u := Ω₁.freshAnon_isFresh
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfr
  have hnl_new : v_new.hasLoans = false := by
    simpa [v_new, v_old, SymVal.hasLoans, ers_inst_symVal_contains_eq_borrowMut_arr_slice] using hnl_arr
  have hcon_eq := ers_inst_symVal_contains_eq_borrowMut_arr_slice ℓ elemTy elemTy_d es
  have hperm_old : Ω_old.anons.toList.Perm ((u, v_old) :: Ω₁.anons.toList) :=
    osf_extTreeMap_insert_none_perm Ω₁.anons v_old hfr
  have hperm_new : Ω_new.anons.toList.Perm ((u, v_new) :: Ω₁.anons.toList) :=
    osf_extTreeMap_insert_none_perm Ω₁.anons v_new hfr
  have hne_u : ∀ u' w, Ω₁.getAnon? u' = some w → u' ≠ u := fun u' w hu' heq => by
    subst heq; rw [hfr] at hu'; cases hu'
  have heq_an_ne : ∀ u' w, Ω_new.getAnon? u' = some w → u' ≠ u → Ω₁.getAnon? u' = some w := fun u' w hu' hne => by
    simpa [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hne] using hu'
  have hloc_01 : Ω_new.locals = Ω_old.locals := by simp [Ω_new, Ω_old, pushPendingAnon]
  have habs_01 : Ω_new.abs = Ω_old.abs := by simp [Ω_new, Ω_old, pushPendingAnon]
  have hstat_01 : ∀ ℓ', Ω_new.getStaticLoan? ℓ' = Ω_old.getStaticLoan? ℓ' := fun ℓ' => by
    simp [Ω_new, Ω_old, pushPendingAnon, SymState.getStaticLoan?]
  have hread_shr_new_to_old : ∀ (h : SymHole) ℓ_r w,
      h.read? Ω_new = some (.loanShr ℓ_r w) → h.read? Ω_old = some (.loanShr ℓ_r w) := by
    intro h ℓ_r w hr
    cases h with
    | localHole x C => simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr
    | anonHole u' C =>
      by_cases hu : u' = u
      · subst hu; simp only [SymHole.read?, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr
        have hcon := (SymValCtx.extract?_eq_some_iff C v_new (.loanShr ℓ_r w)).mp hr ▸
          SymVal.containsLoanShr_plug_self C (.loanShr ℓ_r w)
        rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanShr hcon)] at hnl_new; cases hnl_new
      · simpa [SymHole.read?, Ω_old, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu] using hr
  have hread_shr_old_to_new : ∀ (h : SymHole) ℓ_r w,
      h.read? Ω_old = some (.loanShr ℓ_r w) → h.read? Ω_new = some (.loanShr ℓ_r w) := by
    intro h ℓ_r w hr
    cases h with
    | localHole x C => simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr
    | anonHole u' C =>
      by_cases hu : u' = u
      · subst hu; simp only [SymHole.read?, Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr
        have hcon := (SymValCtx.extract?_eq_some_iff C v_old (.loanShr ℓ_r w)).mp hr ▸
          SymVal.containsLoanShr_plug_self C (.loanShr ℓ_r w)
        rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanShr hcon)] at hnl_arr; cases hnl_arr
      · simpa [SymHole.read?, Ω_old, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu] using hr
  have hread_mut_new_to_old : ∀ (h : SymHole) ℓ_r t_m,
      h.read? Ω_new = some (.loanMut ℓ_r t_m) → h.read? Ω_old = some (.loanMut ℓ_r t_m) := by
    intro h ℓ_r t_m hr
    cases h with
    | localHole x C => simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr
    | anonHole u' C =>
      by_cases hu : u' = u
      · subst hu; simp only [SymHole.read?, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr
        have hcon := (SymValCtx.extract?_eq_some_iff C v_new (.loanMut ℓ_r t_m)).mp hr ▸
          SymVal.containsLoanMut_plug_self C (.loanMut ℓ_r t_m)
        rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanMut hcon)] at hnl_new; cases hnl_new
      · simpa [SymHole.read?, Ω_old, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu] using hr
  have hread_mut_old_to_new : ∀ (h : SymHole) ℓ_r t_m,
      h.read? Ω_old = some (.loanMut ℓ_r t_m) → h.read? Ω_new = some (.loanMut ℓ_r t_m) := by
    intro h ℓ_r t_m hr
    cases h with
    | localHole x C => simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr
    | anonHole u' C =>
      by_cases hu : u' = u
      · subst hu; simp only [SymHole.read?, Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr
        have hcon := (SymValCtx.extract?_eq_some_iff C v_old (.loanMut ℓ_r t_m)).mp hr ▸
          SymVal.containsLoanMut_plug_self C (.loanMut ℓ_r t_m)
        rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanMut hcon)] at hnl_arr; cases hnl_arr
      · simpa [SymHole.read?, Ω_old, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu] using hr
  have hhost_eq : ∀ ℓ', SymHoleHostedLoanShr Ω_new ℓ' ↔ SymHoleHostedLoanShr Ω_old ℓ' := fun ℓ' =>
    ⟨fun ⟨h, hr⟩ => ⟨h, hread_shr_new_to_old h ℓ' _ hr⟩, fun ⟨h, hr⟩ => ⟨h, hread_shr_old_to_new h ℓ' _ hr⟩⟩
  have hmut_eq : ∀ ℓ', SymHoleHostedLoanMut Ω_new ℓ' ↔ SymHoleHostedLoanMut Ω_old ℓ' := fun ℓ' =>
    ⟨fun ⟨h, t_m, hr⟩ => ⟨h, t_m, hread_mut_new_to_old h ℓ' t_m hr⟩,
     fun ⟨h, t_m, hr⟩ => ⟨h, t_m, hread_mut_old_to_new h ℓ' t_m hr⟩⟩
  have hsum_phys_eq : ∀ (wit0 : CharonStateWit sc γt Ω_old env₁) ℓ_p,
      stateShrFracSumPhys wit0.S.ownsSnapFn krate Ω_new wit0.Γ_symB wit0.L wit0.F_loc wit0.F_anon wit0.F_abs ℓ_p wit0.complSyms =
      stateShrFracSumPhys wit0.S.ownsSnapFn krate Ω_old wit0.Γ_symB wit0.L wit0.F_loc wit0.F_anon wit0.F_abs ℓ_p wit0.complSyms := by
    intro wit0 ℓ_p
    have hp0 := (hperm_old.map fun (w, v) =>
        valShrFracSum wit0.S.ownsSnapFn wit0.L (wit0.F_anon w) ℓ_p v +
          valSymBShrFracSum wit0.S.ownsSnapFn wit0.Γ_symB wit0.L ℓ_p v).sum_eq
    have hp1 := (hperm_new.map fun (w, v) =>
        valShrFracSum wit0.S.ownsSnapFn wit0.L (wit0.F_anon w) ℓ_p v +
          valSymBShrFracSum wit0.S.ownsSnapFn wit0.Γ_symB wit0.L ℓ_p v).sum_eq
    unfold stateShrFracSumPhys
    rw [hloc_01, habs_01, hp0, hp1]
    simp only [List.map_cons, List.sum_cons, v_new, v_old]
    have hf_eq : valShrFracSum wit0.S.ownsSnapFn wit0.L (wit0.F_anon u) ℓ_p (.borrowMut ℓ (.slice elemTy_d es)) =
        valShrFracSum wit0.S.ownsSnapFn wit0.L (wit0.F_anon u) ℓ_p (.borrowMut ℓ (.array elemTy es)) := by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    have hsb_eq : valSymBShrFracSum wit0.S.ownsSnapFn wit0.Γ_symB wit0.L ℓ_p (.borrowMut ℓ (.slice elemTy_d es)) =
        valSymBShrFracSum wit0.S.ownsSnapFn wit0.Γ_symB wit0.L ℓ_p (.borrowMut ℓ (.array elemTy es)) := by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    rw [hf_eq, hsb_eq]
  have hsum_sym_eq : ∀ (wit0 : CharonStateWit sc γt Ω_old env₁) ℓ_r,
      stateShrFracSumSym (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) krate Ω_new wit0.Γ_symB wit0.F_loc wit0.F_anon wit0.F_abs ℓ_r wit0.complSyms =
      stateShrFracSumSym (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) krate Ω_old wit0.Γ_symB wit0.F_loc wit0.F_anon wit0.F_abs ℓ_r wit0.complSyms := by
    intro wit0 ℓ_r
    have hp0 := (hperm_old.map fun (w, v) =>
        valShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon w) ℓ_r v +
          valSymBShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) wit0.Γ_symB id ℓ_r v).sum_eq
    have hp1 := (hperm_new.map fun (w, v) =>
        valShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon w) ℓ_r v +
          valSymBShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) wit0.Γ_symB id ℓ_r v).sum_eq
    unfold stateShrFracSumSym stateShrFracSumPhys
    rw [hloc_01, habs_01, hp0, hp1]
    simp only [List.map_cons, List.sum_cons, v_new, v_old]
    have hf_eq : valShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon u) ℓ_r (.borrowMut ℓ (.slice elemTy_d es)) =
        valShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon u) ℓ_r (.borrowMut ℓ (.array elemTy es)) := by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    have hsb_eq : valSymBShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) wit0.Γ_symB id ℓ_r (.borrowMut ℓ (.slice elemTy_d es)) =
        valSymBShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) wit0.Γ_symB id ℓ_r (.borrowMut ℓ (.array elemTy es)) := by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    rw [hf_eq, hsb_eq]
  have hres0 : ∀ (wit0 : CharonStateWit sc γt Ω_old env₁) ℓ_v,
      stateResOnlyFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) Ω_new id wit0.F_loc wit0.F_anon wit0.F_abs ℓ_v =
      stateResOnlyFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) Ω_old id wit0.F_loc wit0.F_anon wit0.F_abs ℓ_v := by
    intro wit0 ℓ_v
    have hp0 := (hperm_old.map fun (w, v) =>
        valResFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon w) ℓ_v v).sum_eq
    have hp1 := (hperm_new.map fun (w, v) =>
        valResFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon w) ℓ_v v).sum_eq
    unfold stateResOnlyFracSum
    rw [hloc_01, habs_01, hp0, hp1]
    simp only [List.map_cons, List.sum_cons, v_new, v_old]
    have hf_eq : valResFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon u) ℓ_v (.borrowMut ℓ (.slice elemTy_d es)) =
        valResFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon u) ℓ_v (.borrowMut ℓ (.array elemTy es)) := by
      rw [valResFracSum.eq_def, valResFracSum.eq_def]; dsimp only
      rw [valResFracSum.eq_def, valResFracSum.eq_def]
    rw [hf_eq]
  have hhas_mut_1 : ∃ e_arr, hasLoanMutAt Ω₁ ℓ (.array e_arr len) :=
    ers_refmisc_hasLoanMutArray_implies_hasLoanMutAt hloanArr
  have hhas_mut_old : ∃ e_arr, hasLoanMutAt Ω_old ℓ (.array e_arr len) := by
    obtain ⟨e_arr, ha⟩ := hhas_mut_1
    refine ⟨e_arr, ?_⟩
    rcases ha with ⟨x, w, hx, hw⟩ | ⟨u', w, hu', hw⟩ | ⟨A, hA, e, he, hce⟩
    · exact Or.inl ⟨x, w, by simpa [Ω_old, pushPendingAnon] using hx, hw⟩
    · exact Or.inr (Or.inl ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u' w hu')] using hu', hw⟩)
    · exact Or.inr (Or.inr ⟨A, by simpa [Ω_old, pushPendingAnon] using hA, e, he, hce⟩)
  rcases hhas_mut_old with ⟨e_arr_h, harr_old⟩
  unfold CharonStateInterpBodyPending
  iintro ⟨%hwf0, %hcoh0, %hinj0, %⟨hwire0, hpin0, huns0, hsb0, hret0, hls0, has0, hbf0, hff0, hext0⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have huniq_base : Ω₁.UniqueLoanDefs :=
    ers_refmisc_uniqueLoanDefs_of_pushPendingAnon_plain hwf0.partialWF.uniqueLoanDefs hnl_arr
  have hfind_01 : ∀ ℓ', findLoanShr? Ω_new ℓ' = findLoanShr? Ω_old ℓ' := fun ℓ' => by
    rw [show Ω_new = pushPendingAnon Ω₁ v_new from rfl,
        show Ω_old = pushPendingAnon Ω₁ v_old from rfl,
        ers_refmisc_findLoanShr?_pushPendingAnon_eq huniq_base hnl_new ℓ',
        ers_refmisc_findLoanShr?_pushPendingAnon_eq huniq_base hnl_arr ℓ']
  have hread_tgt_01 : ∀ (t : SymReadTarget) ℓ' sn, t.isHoleTarget = true →
      t.read? Ω_old = some (.loanShr ℓ' sn) → t.read? Ω_new = some (.loanShr ℓ' sn) := fun t ℓ' sn ht' hr => by
    cases t with
    | symHole sh => exact hread_shr_old_to_new sh ℓ' sn hr
    | absHole _ _ _ => simpa [SymReadTarget.read?, habs_01] using hr
    | staticLoan _ _ _ | global _ _ => cases ht'
  have hev_01 : ∀ {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_old env₁.vals v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_new env₁.vals v τ a := fun hev =>
    (ers_refmisc_evalSymVal_congr_anons_stat (fun _ => True) (fun _ _ => trivial)
      hloc_01 habs_01 hstat_01 (fun ℓ' t ht' hf => by rw [hfind_01 ℓ']; exact hf)
      (fun ℓ' sh sn hr => hread_shr_old_to_new sh ℓ' sn hr)
      (fun _ _ => rfl) (fun _ _ _ => trivial) (fun _ => True) (fun _ h => h)).1 hev
  have hev_gh_01 : ∀ {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_old.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_new.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a := fun hev => by
    have hloc_g : (Ω_new.withGhostStaticLoans wit.extShrLoans).locals =
        (Ω_old.withGhostStaticLoans wit.extShrLoans).locals := by
      simpa [SymState.withGhostStaticLoans] using hloc_01
    have habs_g : (Ω_new.withGhostStaticLoans wit.extShrLoans).abs =
        (Ω_old.withGhostStaticLoans wit.extShrLoans).abs := by
      simpa [SymState.withGhostStaticLoans] using habs_01
    have hstat_g : ∀ ℓ', (Ω_new.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ' =
        (Ω_old.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ' := fun ℓ' => by
      simp [SymState.withGhostStaticLoans, SymState.getStaticLoan?, hstat_01 ℓ']
    have huniq_gh : (Ω₁.withGhostStaticLoans wit.extShrLoans).UniqueLoanDefs := by
      simpa [SymState.withGhostStaticLoans, SymState.allLoanDefs] using huniq_base
    have hfind_gh : ∀ ℓ', findLoanShr? (Ω_new.withGhostStaticLoans wit.extShrLoans) ℓ' =
        findLoanShr? (Ω_old.withGhostStaticLoans wit.extShrLoans) ℓ' := fun ℓ' => by
      have hc0 : Ω_old.withGhostStaticLoans wit.extShrLoans =
          pushPendingAnon (Ω₁.withGhostStaticLoans wit.extShrLoans) v_old := by
        simp [Ω_old, SymState.withGhostStaticLoans, pushPendingAnon, SymState.setAnon, SymState.freshAnon]
      have hc1 : Ω_new.withGhostStaticLoans wit.extShrLoans =
          pushPendingAnon (Ω₁.withGhostStaticLoans wit.extShrLoans) v_new := by
        simp [Ω_new, SymState.withGhostStaticLoans, pushPendingAnon, SymState.setAnon, SymState.freshAnon]
      rw [hc0, hc1, ers_refmisc_findLoanShr?_pushPendingAnon_eq huniq_gh hnl_new ℓ',
          ers_refmisc_findLoanShr?_pushPendingAnon_eq huniq_gh hnl_arr ℓ']
    exact (ers_refmisc_evalSymVal_congr_anons_stat (fun _ => True) (fun _ _ => trivial)
      hloc_g habs_g hstat_g (fun ℓ' t ht' hf => by rw [hfind_gh ℓ']; exact hf)
      (fun ℓ' sh sn hr => by
        rw [SymState.withGhostStaticLoans_readTarget_read? _ _ rfl (t := .symHole sh)] at hr ⊢
        exact hread_shr_old_to_new sh ℓ' sn hr)
      (fun _ _ => rfl) (fun _ _ _ => trivial) (fun _ => True) (fun _ h => h)).1 hev
  have hsub_symB : ∀ σ_b, Ω_new.containsSymB σ_b → Ω_old.containsSymB σ_b := fun σ_b hc => by
    rcases hc with ⟨x, w, hx, hs⟩ | ⟨u', w, hu', hs⟩ | ⟨A, hA, e, he, hs⟩
    · exact Or.inl ⟨x, w, by rwa [← hloc_01], hs⟩
    · by_cases hu_eq : u' = u
      · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
        exact Or.inr (Or.inl ⟨u, v_old, by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self],
          (hcon_eq.2.2.2.2.2.2.2.2.1 σ_b).mp hs⟩)
      · exact Or.inr (Or.inl ⟨u', w, by
          simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hs⟩)
    · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], e, he, hs⟩)
  have hsb_b : ∀ ℓ_r, SymStateContainsBorrowShr Ω_new ℓ_r ↔ SymStateContainsBorrowShr Ω_old ℓ_r := fun ℓ_r => by
    constructor
    · rintro (⟨x, w, hx, hc⟩ | ⟨u', w, hu', hc⟩ | ⟨A, hA, hAc⟩)
      · exact Or.inl ⟨x, w, by rwa [← hloc_01], hc⟩
      · by_cases hu_eq : u' = u
        · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
          exact Or.inr (Or.inl ⟨u, v_old, by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self],
            (hcon_eq.2.2.2.1 ℓ_r).mp hc⟩)
        · exact Or.inr (Or.inl ⟨u', w, by
            simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hc⟩)
      · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], hAc⟩)
    · rintro (⟨x, w, hx, hc⟩ | ⟨u', w, hu', hc⟩ | ⟨A, hA, hAc⟩)
      · exact Or.inl ⟨x, w, by rwa [hloc_01], hc⟩
      · by_cases hu_eq : u' = u
        · subst hu_eq; simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
          exact Or.inr (Or.inl ⟨u, v_new, by simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self],
            (hcon_eq.2.2.2.1 ℓ_r).mpr hc⟩)
        · have hbase : Ω₁.getAnon? u' = some w := by
            simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu'
          exact Or.inr (Or.inl ⟨u', w, by simpa [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase, hc⟩)
      · exact Or.inr (Or.inr ⟨A, by rwa [habs_01], hAc⟩)
  have hsh_eq : ∀ ℓ_r ℓ_p,
      RootShrShadowed krate wit.S.ownsSnapFn Ω_new wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms ↔
      RootShrShadowed krate wit.S.ownsSnapFn Ω_old wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms := by
    intro ℓ_r ℓ_p
    have hsb_u_eq : valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v_new =
        valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v_old := by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    constructor <;> rintro ⟨⟨h1, h2, h3, h4⟩, ⟨ha1, ha2⟩⟩
    · refine ⟨⟨fun x w hx => (h1 x w (by rwa [← hloc_01])).imp id (hsb_b ℓ_r).mp,
        fun u' w hu' => ?_,
        fun A hA => (h3 A (by rwa [← habs_01])).imp id (hsb_b ℓ_r).mp,
        h4.imp id (hsb_b ℓ_r).mp⟩,
        ⟨fun ℓ_v hv hl => by rw [← hsum_sym_eq wit ℓ_v]; exact (ha1 ℓ_v hv hl).imp id (hsb_b ℓ_r).mp,
         fun ℓ_v hv hl => by rw [← hres0 wit ℓ_v]; exact ha2 ℓ_v hv hl⟩⟩
      by_cases hu_eq : u' = u
      · subst hu_eq; simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
        exact (h2 u v_new (by simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self])).imp
          (fun hz => by rw [hsb_u_eq] at hz; exact hz) (hsb_b ℓ_r).mp
      · have hbase : Ω₁.getAnon? u' = some w := by
          simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu'
        exact (h2 u' w (by simpa [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase)).imp id (hsb_b ℓ_r).mp
    · refine ⟨⟨fun x w hx => (h1 x w (by rwa [hloc_01])).imp id (hsb_b ℓ_r).mpr,
        fun u' w hu' => ?_,
        fun A hA => (h3 A (by rwa [habs_01])).imp id (hsb_b ℓ_r).mpr,
        h4.imp id (hsb_b ℓ_r).mpr⟩,
        ⟨fun ℓ_v hv hl => by rw [hsum_sym_eq wit ℓ_v]; exact (ha1 ℓ_v hv hl).imp id (hsb_b ℓ_r).mpr,
         fun ℓ_v hv hl => by rw [hres0 wit ℓ_v]; exact ha2 ℓ_v hv hl⟩⟩
      by_cases hu_eq : u' = u
      · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
        exact (h2 u v_old (by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self])).imp
          (fun hz => by rw [hsb_u_eq]; exact hz) (hsb_b ℓ_r).mpr
      · have hbase : Ω₁.getAnon? u' = some w := heq_an_ne u' w hu' hu_eq
        exact (h2 u' w (by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase)).imp id (hsb_b ℓ_r).mpr
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω_new wit.Γ wit.Γ_symB wit.S wit.L env₁ wit.vals_symB wit.extShrLoans :=
    { staticSigValid := fun gid entry hg => by
        simpa [StaticGlobalSigValid, SymState.getStaticLoan?, hstat_01] using hcoh0.staticSigValid gid entry hg
      staticLoansWf := by simpa [Ω_new, Ω_old, pushPendingAnon] using hcoh0.staticLoansWf
      symCoherent := fun σ τ' hc => by
        refine hcoh0.symCoherent σ τ' ?_
        rcases hc with ⟨x, w, hx, hs⟩ | ⟨u', w, hu', hs⟩
        · exact Or.inl ⟨x, w, by rwa [← hloc_01], hs⟩
        · by_cases hu_eq : u' = u
          · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
            exact Or.inr ⟨u, v_old, by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self],
              (hcon_eq.2.2.2.2.2.2.2.2.2.1 σ τ').mp hs⟩
          · exact Or.inr ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hs⟩
      symBCoherent := fun σ τ' hc => by
        have hc0 : SymStateContainsEnvSymBTy Ω_old σ τ' := by
          rcases hc with ⟨x, w, hx, hs⟩ | ⟨u', w, hu', hs⟩
          · exact Or.inl ⟨x, w, by rwa [← hloc_01], hs⟩
          · by_cases hu_eq : u' = u
            · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
              exact Or.inr ⟨u, v_old, by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self],
                (hcon_eq.2.2.2.2.2.2.2.2.2.2.1 σ τ').mp hs⟩
            · exact Or.inr ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hs⟩
        rcases hcoh0.symBCoherent σ τ' hc0 with
          ⟨e, a_l1, heq, hg, heqo, hval, hev⟩ | ⟨el, len', e, a_sl, a_arr, heq, rfl, heqo, hg, hsl, harr, hlen', hca, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, hg, heqo, hval, hev_gh_01 hev⟩
        · exact Or.inr ⟨el, len', e, a_sl, a_arr, heq, rfl, heqo, hg, hsl, harr, hlen', hca, hev_gh_01 hev⟩
      symBPlainSymCoherent := fun σ_b e σ τ₀ hcB hg hcs =>
        hcoh0.symBPlainSymCoherent σ_b e σ τ₀ (hsub_symB σ_b hcB) hg hcs
      symBInnerCoherent := fun σ_b e hcB hg =>
        SymBInnerCoherent_congr (fun _ => True) (fun _ _ _ _ hev => hev_gh_01 hev) e.inner e.valSym e.origTy
          (fun _ _ => trivial) (hcoh0.symBInnerCoherent σ_b e (hsub_symB σ_b hcB) hg)
      pinCoherent := fun ℓ_root snap H a_hi w u' ⟨h, hr⟩ hpin => by
        obtain ⟨τ_s, hres, a_l1, hbr, hev⟩ :=
          hcoh0.pinCoherent ℓ_root snap H a_hi w u' ⟨h, hread_shr_new_to_old h ℓ_root snap hr⟩ hpin
        exact ⟨τ_s, hres, a_l1, hbr, hev_01 hev⟩
      sglobCoherent := hcoh0.sglobCoherent
      shrLoanSnapEval := fun ℓ' ty_b τ hc heq_er hcar => by
        have hc0 : (∃ x v, Ω_old.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
            (∃ u' v, Ω_old.getAnon? u' = some v ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
            (∃ A ∈ Ω_old.abs, (.borrowShr ℓ' ty_b ∈ A.entries) ∨
              (∃ ℓ₀ v, .loanShr ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
              (∃ ℓ₀ v, .borrowMut ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ' ty_b v)) := by
          rcases hc with ⟨x, w, hx, hb⟩ | ⟨u', w, hu', hb⟩ | ⟨A, hA, hAc⟩
          · exact Or.inl ⟨x, w, by rwa [← hloc_01], hb⟩
          · by_cases hu_eq : u' = u
            · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
              exact Or.inr (Or.inl ⟨u, v_old, by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self],
                (hcon_eq.2.2.2.2.2.2.2.2.2.2.2.1 ℓ' ty_b).mp hb⟩)
            · exact Or.inr (Or.inl ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hb⟩)
          · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], hAc⟩)
        rcases hcoh0.shrLoanSnapEval ℓ' ty_b τ hc0 heq_er hcar with ⟨t_l, sn, hf, ht', hr, a_sn, hev⟩ | h2 | h3
        · exact Or.inl ⟨t_l, sn, (hfind_01 ℓ').symm ▸ hf, ht', hread_tgt_01 t_l ℓ' sn ht' hr, a_sn, hev_01 hev⟩
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h3.choose, h3.choose_spec.choose, hstat_01 ℓ' ▸ h3.choose_spec.choose_spec.1, h3.choose_spec.choose_spec.2⟩)
      resLoanSnapEval := fun ℓ' ty_b τ hc heq_er hcar => by
        have hc0 : (∃ x v, Ω_old.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ' ty_b v) ∨
            (∃ u' v, Ω_old.getAnon? u' = some v ∧ symValContainsBorrowResTy ℓ' ty_b v) := by
          rcases hc with ⟨x, w, hx, hb⟩ | ⟨u', w, hu', hb⟩
          · exact Or.inl ⟨x, w, by rwa [← hloc_01], hb⟩
          · by_cases hu_eq : u' = u
            · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
              exact Or.inr ⟨u, v_old, by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self],
                (hcon_eq.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ' ty_b).mp hb⟩
            · exact Or.inr ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hb⟩
        obtain ⟨t_l, sn, hf, ht', hr, a_sn, hev⟩ := hcoh0.resLoanSnapEval ℓ' ty_b τ hc0 heq_er hcar
        exact ⟨t_l, sn, (hfind_01 ℓ').symm ▸ hf, ht', hread_tgt_01 t_l ℓ' sn ht' hr, a_sn, hev_01 hev⟩ }
  have hloans_sub : ∀ ℓ', ℓ' ∈ Ω_new.allLoans → ℓ' ∈ Ω_old.allLoans := fun ℓ' hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with ⟨x, w, hx, hl⟩ | ⟨u', w, hu', hl⟩ | ⟨A, hA, hl⟩
    · exact Or.inl ⟨x, w, by rwa [← hloc_01], hl⟩
    · by_cases hu_eq : u' = u
      · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
        exact Or.inr (Or.inl ⟨u, v_old, by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self],
          (hcon_eq.1 ℓ').mp hl⟩)
      · exact Or.inr (Or.inl ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hl⟩)
    · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], hl⟩)
  have hmut_rev : ∀ ℓ' e len', Ω_new.hasLoanMutAt ℓ' e len' = true → Ω_old.hasLoanMutAt ℓ' e len' = true := by
    intro ℓ' e len' hm
    obtain ⟨h_l, hr_l⟩ := hasLoanMutAt_implies_read? hm
    cases h_l with
    | localHole x C =>
      exact read?_loanMut_implies_hasLoanMutAt (t := .symHole (.localHole x C))
        (by simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr_l)
    | anonHole u' C =>
      by_cases hu_eq : u' = u
      · subst hu_eq; simp only [SymHole.read?, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr_l
        have hcon := (SymValCtx.extract?_eq_some_iff C v_new (.loanMut ℓ' (.array e len'))).mp hr_l ▸
          SymVal.containsLoanMut_plug_self C (.loanMut ℓ' (.array e len'))
        rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanMut hcon)] at hnl_new; cases hnl_new
      · exact read?_loanMut_implies_hasLoanMutAt (t := .symHole (.anonHole u' C))
          (by simpa [SymHole.read?, Ω_old, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hr_l)
  have huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L U' Ω_new :=
    ⟨fun ℓ' e₁ e₂ len' ⟨h1, ℓ_a, e_a, l_a, h2, h3⟩ hU' =>
        huns0.1 ℓ' e₁ e₂ len' ⟨hloans_sub ℓ' h1, ℓ_a, e_a, l_a, hmut_rev ℓ_a e_a l_a h2, h3⟩ (by
          by_cases hhit : wit.L ℓ' = wit.L ℓ
          · simp [U', hhit] at hU'
          · simpa only [U', beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte] using hU'),
     fun ℓ_a e_a l_a h1 hU0 A hA =>
        huns0.2.1 ℓ_a e_a l_a (hmut_rev ℓ_a e_a l_a h1) (by
          by_cases hhit : wit.L ℓ_a = wit.L ℓ
          · simp [U', hhit] at hU0
          · simpa only [U', beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte] using hU0) A (by rwa [← habs_01]),
     fun ℓ' e_a l_a n h1 hU' => by
        by_cases hhit : wit.L ℓ' = wit.L ℓ
        · simp only [U', beq_iff_eq.mpr hhit, ↓reduceIte, Option.some.injEq] at hU'
          exact hU'.symm.trans (huns0.2.2.2 ℓ ℓ' e_arr_h e_a len l_a harr_old (hmut_rev ℓ' e_a l_a h1) hhit.symm)
        · have hU0 : wit.U (wit.L ℓ') = some n := by
            dsimp only [U'] at hU'; simp only [beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte] at hU'; exact hU'
          exact huns0.2.2.1 ℓ' e_a l_a n (hmut_rev ℓ' e_a l_a h1) hU0,
     fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ h1 h2 => huns0.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ (hmut_rev ℓ₁ e₁ l₁ h1) (hmut_rev ℓ₂ e₂ l₂ h2)⟩
  have hext_unsize : extHook Ω_old wit.L wit.S wit.slotRes U' wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired :=
    hunsStab Ω_old Ω_old wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
      ℓ len rfl (fun _ _ h => h) hinj0 huns0 ⟨e_arr_h, harr_old⟩ hext0
  have hext' : extHook Ω_new wit.L wit.S wit.slotRes U' wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired :=
    hstab Ω_old Ω_new wit.L wit.L wit.S wit.S wit.slotRes wit.slotRes U' U'
      wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
      habs_01 (fun ℓ' ty hst => ⟨hstat_01 ℓ' ▸ hst, rfl⟩)
      (fun _ _ => rfl) (fun _ _ h => h) (fun _ _ => rfl) rfl hext_unsize
  have hmap_led : ∀ e ∈ wit.ledger.entries,
      LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω_new
        wit.F_loc wit.F_anon wit.F_abs wit.complSyms := fun e he =>
    { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
      place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
      F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
      hosted := (hhost_eq e.ℓ_root).mpr e.hosted
      hL := e.hL, hS := e.hS
      hsum := by rw [hsum_phys_eq wit e.ℓ_phys]; exact e.hsum
      hshadow := (hsh_eq e.ℓ_root e.ℓ_phys).mpr e.hshadow
      unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac }
  obtain ⟨led', hled_i, hsnap_eq, hled_src⟩ := os_localLedger_transport_full wit.ledger hmap_led
    (fun _ _ => rfl) (fun _ _ => rfl) (fun ℓ' h => (hhost_eq ℓ').mp h) (fun _ _ => rfl)
  obtain ⟨absLed', habs_i, habs_src⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω_new)
    (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs)
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms)
    (cancelledSym₂ := wit.callShrBag.cancelledFracSym)
    (fun ℓ_r ⟨A, hA, sn, hs⟩ => ⟨A, by rwa [← habs_01], sn, hs⟩)
    (fun e _ => e.hL) (fun e _ => e.hS)
    (fun e _ _ => let ⟨A₀, hA₀, hid₀, sn₀, hs₀⟩ := e.hosted; ⟨A₀, by rwa [← habs_01], hid₀, sn₀, hs₀⟩)
    (fun e _ A hA hid hcan q hq => e.hq_tot A (by rwa [← habs_01]) hid hcan q hq)
    (fun e _ => congrArg (· + _) (hsum_sym_eq wit e.ℓ_root))
  have hstat_view : Ω_new.crateStaticView sc.sglobSig = Ω_old.crateStaticView sc.sglobSig := by
    simp only [SymState.crateStaticView, SymState.getStaticLoan?, Ω_new, Ω_old, pushPendingAnon]
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω_new.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => by simpa [hstat_view] using wit.statRes.inView x hx
      covers := fun ℓ' τ hst => wit.statRes.covers ℓ' τ (by simpa [hstat_view] using hst) }
  obtain ⟨dynStatRes', hdync⟩ := wit.dynStatRes.transport_congr
    (S₂ := wit.S) (L₂ := wit.L) (vals₂ := env₁.vals) (Ω₂ := Ω_new)
    (fun ℓ' symTy hst _ => by rwa [← hstat_01 ℓ'])
    (fun _ _ _ => rfl) (fun _ d _ => d.hpin) (fun _ d _ => d.hstat)
  have hinj' : ExtRootLoanMapInj sc.ext Ω_new sc.sglob wit.L :=
    hinj0.mono
      (fun ℓ' _ _ hst => by rwa [← hstat_01 ℓ'])
      (fun ℓ' hr => by
        rcases hr with h1 | ⟨eg, heg, rfl, hst⟩ | h3 | h4
        · exact Or.inl ((hhost_eq ℓ').mp h1)
        · exact Or.inr (Or.inl ⟨eg, heg, rfl, by rwa [← hstat_01 _]⟩)
        · exact Or.inr (Or.inr (Or.inl ((hmut_eq ℓ').mp h3)))
        · rcases h4 with ⟨hext, hx, w, hxw, hb⟩ | ⟨hext, hu', w, huw, hb⟩ | ⟨hext, A, hA, e, he, hb⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, hx, w, by rwa [← hloc_01], hb⟩)))
          · by_cases hu_eq : hu' = u
            · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at huw; subst huw
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, u, v_old,
                by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self],
                (hcon_eq.2.2.2.2.2.2.1 ℓ').mp hb⟩))))
            · have hbase : Ω₁.getAnon? hu' = some w := heq_an_ne hu' w huw hu_eq
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, hu', w, by
                simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase, hb⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hext, A, by rwa [← habs_01], e, he, hb⟩)))))
      (fun ℓ' hns => by
        rcases hns with h1 | h3 | h4
        · exact Or.inl ((hhost_eq ℓ').mp h1)
        · exact Or.inr (Or.inl ((hmut_eq ℓ').mp h3))
        · rcases h4 with ⟨hext, hx, w, hxw, hb⟩ | ⟨hext, hu', w, huw, hb⟩ | ⟨hext, A, hA, e, he, hb⟩
          · exact Or.inr (Or.inr (Or.inl ⟨hext, hx, w, by rwa [← hloc_01], hb⟩))
          · by_cases hu_eq : hu' = u
            · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at huw; subst huw
              exact Or.inr (Or.inr (Or.inl ⟨hext, u, v_old,
                by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self],
                (hcon_eq.2.2.2.2.2.2.1 ℓ').mp hb⟩))
            · have hbase : Ω₁.getAnon? hu' = some w := heq_an_ne hu' w huw hu_eq
              exact Or.inr (Or.inr (Or.inl ⟨hext, hu', w, by
                simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase, hb⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hext, A, by rwa [← habs_01], e, he, hb⟩))))
      (fun ℓ' h => (hhost_eq ℓ').mp h)
      (fun ℓ' ⟨A, hA, sn, hsn⟩ => ⟨A, by rwa [← habs_01], sn, hsn⟩)
  have hwire' : CharonWireCoherent Ω_new env₁.innerOrigin wit.ectx :=
    CharonWireCoherent_of_abs_eq habs_01 hwire0
  have hpin_all' : AllShrRefLoansPinned Ω_new wit.Γ_symB wit.S wit.L (led'.entries.map (·.snap)) wit.complSyms := by
    refine ⟨fun x v hx ℓ' hc => hpin0.1 x v (by rwa [← hloc_01]) ℓ' hc,
      fun u' v hu' ℓ' hc => ?_,
      fun A hA => hpin0.2.2.1 A (by rwa [← habs_01]),
      fun σ e hc => hpin0.2.2.2.1 σ e (hc.imp hsub_symB id),
      hsnap_eq ▸ hpin0.2.2.2.2⟩
    by_cases hu_eq : u' = u
    · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
      exact hpin0.2.1 u v_old (by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self]) ℓ'
        (hc.imp (fun h => (hcon_eq.2.2.1 ℓ').mp h) (fun h => (hcon_eq.2.2.2.2.2.1 ℓ').mp h))
    · have hbase : Ω₁.getAnon? u' = some v := heq_an_ne u' v hu' hu_eq
      exact hpin0.2.1 u' v (by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase) ℓ' hc
  have hsyms_sub : ∀ s, s ∈ Ω_new.allSyms → s ∈ Ω_old.allSyms := fun s hs => by
    rw [mem_allSyms_iff_containsSym] at hs ⊢
    rcases hs with ⟨x, w, hx, hcs⟩ | ⟨u', w, hu', hcs⟩ | ⟨A, hA, hcs⟩
    · exact Or.inl ⟨x, w, by rwa [← hloc_01], hcs⟩
    · by_cases hu_eq : u' = u
      · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
        exact Or.inr (Or.inl ⟨u, v_old, by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self],
          (hcon_eq.2.2.2.2.2.2.2.1 s).mp hcs⟩)
      · exact Or.inr (Or.inl ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hcs⟩)
    · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], hcs⟩)
  have hsb' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω_new wit.Γ wit.Γ_symB wit.vals_symB env₁ :=
    ⟨fun s hs τ => hsb0.1 s (hsyms_sub s hs) τ,
     fun ℓ' ty hst => hsb0.2.1 ℓ' ty (by rwa [← hstat_01 ℓ']),
     fun σ e hc hg => hsb0.2.2 σ e (hsub_symB σ hc) hg⟩
  have hqret' : ∀ e ∈ led'.entries, e.q_ret.isSome = true := fun e he => by
    obtain ⟨e₀, he₀, rfl⟩ := hled_src e he; exact hret0 e₀ he₀
  have hlocSide' : wit.localShrSide.Covers led' (some wit.callShrBag.addrPins) :=
    hls0.transport_ledger fun e he => by
      obtain ⟨e₀, he₀, rfl⟩ := hled_src e he
      exact ⟨e₀, he₀, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have habsSide' : wit.absShrSide.Covers (absLed'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) :=
    AbsShrSidecar.Covers.of_addrPins (fun p hp => by
      simp only [List.mem_map] at hp; rcases hp with ⟨e', he', rfl⟩
      obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_src e' he'
      obtain ⟨s, hs, s1, s2, s3, s4⟩ := has0.lookup (List.mem_map_of_mem he)
      exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩) has0.2
  have hff' : CallShrWandsBag.fAbsFreeCoherent Ω_new wit.F_abs wit.F_abs_free wit.callShrBag := by
    simpa [CallShrWandsBag.fAbsFreeCoherent, habs_01] using hff0
  have hll_base : ∀ w, (Ω₁.getAnon? w).isSome → llbcAnon' w = wit.llbcAnon w := fun w hw => by
    obtain ⟨v_w, hv_w⟩ := Option.isSome_iff_exists.mp hw
    exact hll_eq w (hne_u w v_w hv_w)
  have halive_p : Ω_new.boxDerefPtrsAlive := hwf_next.partialWF.boxDerefPtrsAlive
  have hnb_bdp_new : boxDerefPtrPlacesInVal v_new = [] := by
    have heq_b : boxDerefPtrPlacesInVal v_new = boxDerefPtrPlacesInVal v_old := hcon_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [heq_b]; simpa [v_old, boxDerefPtrPlacesInVal] using hnb_bdp
  have hbdp_p : BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc llbcAnon' Ω_new := by
    refine BoxDerefPtrCoherence_of_preserve sc.env sc.localPty? halive_p ?_ ?_ $$ Hbdp
    · intro bp hmem
      rcases mem_allBoxDerefPtrPlaces_iff.mp hmem with ⟨x, w, hx, hbp⟩ | ⟨u', w, hu', hbp⟩
      · exact mem_allBoxDerefPtrPlaces_iff.mpr (Or.inl ⟨x, w, by rwa [← hloc_01], hbp⟩)
      · by_cases hu_eq : u' = u
        · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
          rw [hnb_bdp_new] at hbp; cases hbp
        · exact mem_allBoxDerefPtrPlaces_iff.mpr (Or.inr ⟨u', w, by
            simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hbp⟩)
    · intro bp hb inner p_heap inner_v _ hres0 hr0 hll0 hraw0
      have hres_p : ResolvePlace Ω_new bp hb := ers_refmisc_resolvePlace_congr_locals hloc_01.symm hres0
      rcases ers_refmisc_resolvePlace_localHole hres0 with ⟨x_b, C_b, rfl⟩
      have hr_p : (SymHole.localHole x_b C_b).read? Ω_new = some (.box inner) := by
        simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr0
      have hraw_p : ∀ h_src it, h_src.read? Ω_new = some (.boxDerefPtr bp it) →
          holeLLBCVal? wit.llbcLoc llbcAnon' h_src = some (.rawPtr p_heap.ptr) := by
        intro h_src it hr_s
        cases h_src with
        | localHole x C => exact hraw0 (.localHole x C) it (by simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr_s)
        | anonHole u' C =>
          by_cases hu_eq : u' = u
          · subst hu_eq; simp only [SymHole.read?, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr_s
            have hcon := SymHole.mem_allBoxDerefPtrPlaces_of_read? (h := .anonHole u C)
              (by simp [SymHole.read?, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self, hr_s])
            exfalso
            have hmem : bp ∈ boxDerefPtrPlacesInVal v_new := by
              rw [← (SymValCtx.extract?_eq_some_iff C v_new (.boxDerefPtr bp it)).mp hr_s]
              exact mem_boxDerefPtrPlacesInVal_plug C (.boxDerefPtr bp it) bp (by simp [boxDerefPtrPlacesInVal])
            rw [hnb_bdp_new] at hmem; cases hmem
          · have hr0_s : (SymHole.anonHole u' C).read? Ω_old = some (.boxDerefPtr bp it) := by
              simpa [SymHole.read?, Ω_old, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hr_s
            have h0 := hraw0 (.anonHole u' C) it hr0_s
            simpa [holeLLBCVal?, hll_eq u' hu_eq] using h0
      exact ⟨inner, inner_v, hres_p, hr_p, hll0, hraw_p,
        (fun _ _ _ => FramePreservesLocal_refl _ _), fun _ _ hhb => by cases hhb⟩
  let wit' : CharonStateWit sc γt Ω_new env₁ :=
    { L := wit.L, Γ := wit.Γ, Γ_symB := wit.Γ_symB, vals_symB := wit.vals_symB, S := wit.S
      anonTy? := wit.anonTy?, anonApp? := wit.anonApp?, F_loc := wit.F_loc, F_anon := wit.F_anon
      F_abs := wit.F_abs, complSyms := wit.complSyms, llbcLoc := wit.llbcLoc, llbcAnon := llbcAnon'
      slotRes := wit.slotRes, U := U', ectx := wit.ectx, edges := wit.edges
      shrReqs := wit.shrReqs, shrReqsNil := wit.shrReqsNil, loanTy? := wit.loanTy?
      ledger := led', callShrBag := wit.callShrBag, callShrBagRetPinned := wit.callShrBagRetPinned
      callShrBagParkedPinned := wit.callShrBagParkedPinned, callShrSubpinsPinned := wit.callShrSubpinsPinned
      absLedger := absLed', statRes := statRes', dynStatRes := dynStatRes'
      extShrRetired := wit.extShrRetired, localShrSide := wit.localShrSide, absShrSide := wit.absShrSide
      placePin := wit.placePin, slotResWit := wit.slotResWit
      Γ_symB_free := wit.Γ_symB_free, F_abs_free := wit.F_abs_free
      extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub }
  iexists wit'
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold CharonStateInterpBodyPending
  isplitr; · ipureintro; exact hwf_next
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj'
  isplitr
  · ipureintro; exact ⟨hwire', hpin_all', huns', hsb', hqret', hlocSide', habsSide', hbf0, hff', hext'⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]
  · change OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
        sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω_old ⊢@{IProp GF} _
    iexact Hloc
  isplitl [Han]
  · unfold OwnAnonSlots
    refine BigSepL.bigSepL_mono (fun _ ⟨w, v⟩ hm => ?_) $$ Han
    have hw := (Ω₁.getAnon?_eq_some_iff_mem_toList w v).mpr (List.mem_of_getElem? hm)
    rw [OwnAnonSlot_congr_llbc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon
      (llbcAnon₂ := llbcAnon') (fun w' h => by subst h; exact (hll_base w (by simp [hw])).symm) w v]
    exact .rfl
  isplitl [Hpoly]
  · iapply (OwnAnonPolyVals_congr_ctx sc.env γt Ω₁ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun w _ hw => (hll_base w (by simp [hw])).symm)).1
    iexact Hpoly
  isplitl [HanonMut]
  · have Han_u := (ers_refmisc_anonMutPayloads_congr_U sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U U'
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₁ env₁ wit.anonApp? wit.llbcAnon
      (ers_refmisc_hsl_unsized hpinWf.sliceCoh)) $$ HanonMut
    iapply (AnonMutPayloads_congr_ctx sc.env sc.ctx sc.bridge wit.L γt wit.slotRes U'
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₁ env₁ wit.anonApp? wit.llbcAnon
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun w _ hw => (hll_base w (by simp [hw])).symm)).1
    iexact Han_u
  isplitr; · iexact hbdp_p
  isplitl [Hdag]
  · irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
    have hsr' : SlotResEraseCoherent sc.ctx wit.slotRes wit.L U' (· ∈ Ω_new.allLoans) := by
      refine ⟨hsr_d.1, fun ℓ' e₁ e₂ len' hact heq her a₁ a₂ hU' hlen hcast => ?_⟩
      by_cases hhit : wit.L ℓ' = wit.L ℓ
      · have hlen_eq : len' = len := by
          simp only [U', beq_iff_eq.mpr hhit, ↓reduceIte, Option.some.injEq] at hU'; exact hU'.symm
        subst hlen_eq
        cases hU0 : wit.U (wit.L ℓ') with
        | none => exact huns0.1 ℓ' e₁ e₂ len' ⟨hloans_sub _ hact, ℓ, e_arr_h, len', harr_old, hhit⟩ hU0 heq her a₁ a₂ hlen hcast
        | some len₀ =>
          have hlen0_eq : len₀ = len' := huns0.2.2.1 ℓ e_arr_h len' len₀ harr_old (hhit ▸ hU0)
          exact hsr_d.2 ℓ' e₁ e₂ len' (hloans_sub _ hact) heq her a₁ a₂ (hlen0_eq ▸ hU0) hlen hcast
      · have hU_eq : wit.U (wit.L ℓ') = some len' := by
          dsimp only [U'] at hU'; simp only [beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte] at hU'; exact hU'
        exact hsr_d.2 ℓ' e₁ e₂ len' (hloans_sub _ hact) heq her a₁ a₂ hU_eq hlen hcast
    have hdag0 : InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω_old env₁ := by
      unfold InterpAbsDag; isplitr; · ipureintro; exact ⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩
      iexact HdagL
    have hdag_u := InterpAbsDag_congr_ctx wit.Γ wit.Γ wit.Γ_symB wit.Γ_symB wit.S wit.S
      (fun _ _ => rfl) (by
        refine ⟨hsr_d.1, fun ℓ' e₁ e₂ len' hact heq her a₁ a₂ hU' hlen hcast => ?_⟩
        by_cases hhit : wit.L ℓ' = wit.L ℓ
        · have hlen_eq : len' = len := by
            simp only [U', beq_iff_eq.mpr hhit, ↓reduceIte, Option.some.injEq] at hU'; exact hU'.symm
          subst hlen_eq
          cases hU0 : wit.U (wit.L ℓ') with
          | none => exact huns0.1 ℓ' e₁ e₂ len' ⟨hact, ℓ, e_arr_h, len', harr_old, hhit⟩ hU0 heq her a₁ a₂ hlen hcast
          | some len₀ =>
            have hlen0_eq : len₀ = len' := huns0.2.2.1 ℓ e_arr_h len' len₀ harr_old (hhit ▸ hU0)
            exact hsr_d.2 ℓ' e₁ e₂ len' hact heq her a₁ a₂ (hlen0_eq ▸ hU0) hlen hcast
        · have hU_eq : wit.U (wit.L ℓ') = some len' := by
            dsimp only [U'] at hU'; simp only [beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte] at hU'; exact hU'
          exact hsr_d.2 ℓ' e₁ e₂ len' hact heq her a₁ a₂ hU_eq hlen hcast)
      (fun A hA ℓ' τ hor ⟨e_sl, hsl⟩ => by
        cases hU0 : wit.U (wit.L ℓ) with
        | some len₀ =>
          have hlen_eq : len₀ = len := huns0.2.2.1 ℓ e_arr_h len len₀ harr_old hU0
          by_cases hhit : wit.L ℓ' = wit.L ℓ
          · simp [U', hhit, hU0, hlen_eq]
          · simp only [U', beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte]
        | none =>
          have hne : wit.L ℓ' ≠ wit.L ℓ := by
            rcases hor with hl | ⟨v, hb, hpt⟩
            · exact (huns0.2.1 ℓ e_arr_h len harr_old hU0 A hA).1 ℓ' τ e_sl hl hsl
            · exact (huns0.2.1 ℓ e_arr_h len harr_old hU0 A hA).2 ℓ' v τ e_sl hb hpt hsl
          simp only [U', beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]) $$ hdag0
    irevert hdag_u; unfold InterpAbsDag; iintro ⟨%⟨h1, h2, h3, h4, h5, _, h7, h8, h9, h10⟩, Hdl⟩
    isplitr
    · ipureintro
      exact ⟨habs_01 ▸ h1, habs_01 ▸ h2, habs_01 ▸ h3, by simpa [ProjSlotTyCoherent, habs_01] using h4,
        ⟨fun A hA ℓ' ty hm hres => h5.1 A (habs_01 ▸ hA) ℓ' ty hm hres |>.imp id
           (fun ⟨ℓ₀, h1', h2'⟩ => ⟨ℓ₀, h1', fun ht' => let ⟨l0, b0⟩ := h2' ht'; ⟨l0, b0⟩⟩),
         fun A hA => h5.2 A (habs_01 ▸ hA)⟩,
        hsr', by simpa [SymState.AbsIdFresh, habs_01] using h7, fun ℓ' hl => h8 ℓ' (hloans_sub ℓ' hl),
        fun A hA => h9 A (habs_01 ▸ hA), fun A hA => h10 A (habs_01 ▸ hA)⟩
    · rw [← habs_01]; iexact Hdl
  isplitl [HshrDag]
  · irevert HshrDag; unfold InterpAbsShrDagEager; rw [← habs_01]; iintro H'; iexact H'
  isplitl [Hbag]; · unfold CallShrWandsBag.inv; dsimp only [wit']; iexact Hbag
  isplitl [Hled]; · iapply hled_i; iexact Hled
  isplitl [HabsLed]; · iapply habs_i; iexact HabsLed
  isplitl [Hstat]; · iexact Hstat
  isplitl [Hdyn]; · iapply hdync; iexact Hdyn
  iframe Hcomp Hlb Hret

/-! ### Reference/Array/Slice Repack Helpers & `#27`, `#28`, `#29` -/

private theorem ers_refmisc_isUnsized_array_false
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    {hwf : CharonFunStaticWf sc ctx} {hbase : CharonEvalStaticWf sc ctx}
    (hpinWf : CharonPlaceStepPinFocusWf sc ctx hwf hbase)
    (elemTy : SymTy) (len : Nat) :
    isUnsizedTarget sc.env (.array elemTy len) = false := by
  by_contra hne
  have htrue : isUnsizedTarget sc.env (.array elemTy len) = true := Bool.eq_true_of_not_eq_false hne
  obtain ⟨el, hel⟩ := hpinWf.huns_only_slice (.array elemTy len) htrue
  cases hel

private theorem ers_refmisc_isUnsized_slice_true
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    {hwf : CharonFunStaticWf sc ctx} {hbase : CharonEvalStaticWf sc ctx}
    (hpinWf : CharonPlaceStepPinFocusWf sc ctx hwf hbase)
    (elemTy : SymTy) :
    isUnsizedTarget sc.env (.slice elemTy) = true := by
  dsimp only [isUnsizedTarget]
  cases hr : sc.env.resolveSem? (.slice elemTy) with
  | none => rfl
  | some I => simp [(hpinWf.sliceCoh.sliceCoh hr).1]

private theorem ers_refmisc_mkPendingRuntimeOne
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx) (hbase : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {anonTy? : LLBC.Unnamed → Option SymTy} {anonApp? : LLBC.Unnamed → Option TyApp}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {llbcAnon : LLBC.Unnamed → LLBCVal}
    {u : LLBC.Unnamed} {v_new : SymVal} {τ_new : SymTy} {t_new : TyApp} {rty_new : ResolvedTy}
    {v_llbc : LLBCVal} {mv : MrValue} {D_deref : IProp GF}
    (hτ_u : anonTy? u = some τ_new)
    (ht_u : anonApp? u = some t_new)
    (hl_u : llbcAnon u = v_llbc)
    (hc_new : SymTyAppCompat sc.env τ_new t_new)
    (htr_new : TyApp.TraitRefsWf T pc.env.prog t_new) (hnc_new : TyAppNoCycleStubs t_new)
    (hres_new : TyApp.resolve? T pc ctx.κ t_new false 64 = .ok rty_new)
    (hsz_new : rty_new.pointee.layout.isSized = true) (hwf_ty : rty_new.ty.Wf T pc.env.prog)
    (hnl : v_new.hasLoans = false)
    (hv_nb : v_llbc ≠ .bot) (hno_l : v_llbc.hasOuterLoan = false) (hnb_v : v_llbc.hasNoBot = true)
    (huc_v : v_llbc.hasNoOuterUnsafeCell = true)
    (hadt_v : rty_new.pointee.freeze = true ∨ v_llbc.hasNoOuterAdt = true)
    (hbdp_nil : boxDerefPtrPlacesInVal v_new = [])
    (hbox_v : ∀ p_h v_in, v_llbc = .box p_h v_in →
      (∃ inner_s, v_new = .box inner_s) ∨ (∃ σ ty_b, v_new = .sym σ ty_b) ∨ (∃ σ ty_b, v_new = .symB σ ty_b))
    (hDeref : iprop(concretizesApp ctx.κ t_new v_llbc mv 64 ∗
        (evalTyAppPreds ctx.κ t_new).ownNoAddr ci.γt v_llbc ∗
        OwnValLoanFrac sc.env L Γ Γ_symB S ci.γt (F_anon u) v_new τ_new v_llbc ∗
        D_deref) ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv rty_new.ty).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(concretizesApp ctx.κ t_new v_llbc mv 64 ∗
          (evalTyAppPreds ctx.κ t_new).ownNoAddr ci.γt v_llbc ∗
          OwnValLoanFrac sc.env L Γ Γ_symB S ci.γt (F_anon u) v_new τ_new v_llbc ∗
          D_deref) }}) :
    OwnValLoanFrac sc.env L Γ Γ_symB S ci.γt (F_anon u) v_new τ_new v_llbc -∗
      concretizesApp ctx.κ t_new v_llbc mv 64 -∗
      (evalTyAppPreds ctx.κ t_new).ownNoAddr ci.γt v_llbc -∗
      val_valid T pc.env mv rty_new.ty -∗
      D_deref -∗
      PendingRuntimeOne sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon
        u v_new τ_new mv rty_new.ty := by
  let P_val : IProp GF := iprop(
    concretizesApp ctx.κ t_new v_llbc mv 64 ∗
    (evalTyAppPreds ctx.κ t_new).ownNoAddr ci.γt v_llbc ∗
    OwnValLoanFrac sc.env L Γ Γ_symB S ci.γt (F_anon u) v_new τ_new v_llbc ∗
    D_deref)
  have hcheck : P_val ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv rty_new.ty).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => P_val }} := hDeref
  have hstore : ∀ (p_dst : MrPlace) (τ_dst : SymTy) (t_dst : TyApp) (rty_dst : ResolvedTy),
      τ_new.eqUpToRegions τ_dst = true →
      SymTyAppCompat sc.env τ_dst t_dst →
      TyApp.TraitRefsWf T pc.env.prog t_dst →
      TyAppNoCycleStubs t_dst →
      TyApp.resolve? T pc ctx.κ t_dst false 64 = .ok rty_dst →
      rty_dst.ty = rty_new.ty →
      rty_dst.pointee.layout.isSized = true →
      (iprop(live_place_pts T pc.env p_dst (.own 1) mv rty_new.ty ∗ P_val) ⊢@{IProp GF}
        |={⊤}=> ∃ v_llbc' : LLBCVal,
          ⌜v_llbc' ≠ .bot ∧
            v_llbc'.hasOuterLoan = false ∧
            (∀ C bp it, C.extract? v_new = some (.boxDerefPtr bp it) →
              symValCtxLLBC? C v_llbc' = symValCtxLLBC? C (llbcAnon u)) ∧
            (∀ p_h v_in, v_llbc' = .box p_h v_in →
              (∃ inner_s, v_new = .box inner_s) ∨
              (∃ σ ty_b, v_new = .sym σ ty_b) ∨
              (∃ σ ty_b, v_new = .symB σ ty_b))⌝ ∗
          (evalTyAppPreds ctx.κ t_dst).ownPlace ci.γt p_dst v_llbc' ∗
          OwnValLoanFrac sc.env L Γ Γ_symB S ci.γt (F_anon u) v_new τ_dst v_llbc') := by
    intro p_dst τ_dst t_dst rty_dst heqR hc_dst _ _ hres_dst _ _
    obtain ⟨_, _, hown_eq, _, _, _, hov_eq⟩ :=
      hwf.exprWf.compat_eqUpToRegions heqR hc_new hc_dst hres_new hres_dst
    have hiff := (evalTyAppPreds_ownPlace_iff_ownVal hbase.hFuel hbase.hSemWf ctx.κ
      htr_new hnc_new hres_new hsz_new ci.γt p_dst v_llbc hno_l hnb_v huc_v hadt_v).2
    dsimp only [P_val]
    iintro ⟨Hpts, #Hc', Hna', Hov', _HD'⟩
    ihave Hown_new := hiff $$ [Hpts Hna']
    · iexists mv
      isplitl [Hpts]; · iexact Hpts
      isplitr; · iexact Hc'
      iexact Hna'
    ihave Hown_dst := (hown_eq ci.γt p_dst v_llbc).1 $$ Hown_new
    ihave Hov_dst := (hov_eq L Γ Γ_symB S ci.γt (F_anon u) v_new v_llbc).1 $$ Hov'
    imodintro
    iexists v_llbc
    isplitr
    · ipureintro
      refine ⟨hv_nb, hno_l, (fun C bp it hC => ?_), hbox_v⟩
      exfalso
      have hmem : bp ∈ boxDerefPtrPlacesInVal v_new := by
        rw [← (SymValCtx.extract?_eq_some_iff C v_new (.boxDerefPtr bp it)).mp hC]
        exact mem_boxDerefPtrPlacesInVal_plug C (.boxDerefPtr bp it) bp (by simp [boxDerefPtrPlacesInVal])
      rw [hbdp_nil] at hmem; cases hmem
    · iframe Hown_dst Hov_dst
  unfold PendingRuntimeOne
  iintro Hov #Hc Hna #Hvv HD
  iexists τ_new, t_new, rty_new, P_val
  isplitr
  · ipureintro
    refine ⟨hτ_u, symTy_eqUpToRegions_refl _, ht_u, hc_new, htr_new, hnc_new, hres_new, rfl, hsz_new,
      hbase.hWideWf, hwf_ty, hnl, hl_u ▸ hv_nb, hl_u ▸ hno_l, hl_u ▸ hbox_v, hcheck, hstore, fun _ =>
        ⟨hl_u ▸ hnb_v, hl_u ▸ huc_v, hadt_v.imp id (fun h => hl_u ▸ h),
          D_deref, (hl_u ▸ hDeref), by iintro HP; exact HP⟩⟩
  · isplitr; · iexact Hvv
    dsimp only [P_val]; iframe Hc Hna Hov HD

private theorem ers_refmisc_evalOwnPlaceArrayElems_to_sliceOwnPlace_iff
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx) (hbase : CharonEvalStaticWf sc ctx)
    (hpinWf : CharonPlaceStepPinFocusWf sc ctx hwf hbase)
    {elemTy : SymTy} {len : Nat} {t_arr : TyApp}
    {I_slice : SemTyInterp T GF pc}
    (hcomp : SymTyAppCompat sc.env (.array elemTy len) t_arr)
    (hsem : sc.env.resolveSem? (.slice elemTy) = some I_slice)
    (γt : LLBCThreadId) (p_thin : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = len)
    (hcan : (IntType.usizeTy T).canRepresent (Int.ofNat len) = true)
    (hnz : p_thin.ptr.thin_pointer.addr ≠ 0) :
    let p_wide : MrPlace :=
      { ptr := ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat len)))
        aligned := p_thin.aligned }
    (evalTyAppPreds ctx.κ t_arr).ownPlace γt p_thin (.array vs) ⊣⊢@{IProp GF}
      ∃ (arrMiniTy : Ty) (id : AllocId) (off : Offset),
        ⌜(∀ elemMiniTy, I_slice.resolvedTy.ty = .Slice elemMiniTy →
            arrMiniTy = .Array elemMiniTy (Int.ofNat len)) ∧
          I_slice.resolvedTy.pointee.layout.isSized = false⌝ ∗
        place_meta T p_thin arrMiniTy id off ∗
        I_slice.ownPlace γt p_wide (.slice vs) := by
  intro p_wide
  obtain ⟨id_a, tyApps_a, cArgs_a, trArgs_a, rty_core, rty_el, rTys_a, rTrs_a,
      elem_a, count_a, mElem, mCount, arrSz, elemSz, elemAl,
      hc_core, _htr_core, _hnc_core, hr_core, _hr_eq_ty, hrl_a, htrs_a, hgp_a,
      harr_ty, _hsz_core, hwf_core, _, hel_lay, _, _, hcnt_eq,
      hr_el, hm_el, _hsz_el, _htr_el, _hnc_el, hc_el⟩ :=
    ers_inst_strip_array_compat hwf hcomp
  obtain ⟨rty_arr, _htr_arr, _hnc_arr, hr_arr, _⟩ := hwf.exprWf.compat_resolves_wf _ _ hcomp
  have hcongr_arr := (hwf.exprWf.compat_eqUpToRegions (symTy_eqUpToRegions_refl _) hc_core hcomp hr_core hr_arr).2.2.1
  have huns := (hpinWf.sliceCoh.sliceCoh hsem).1
  obtain ⟨hsl_ty, I_elem, br, hel_ty, helem_co⟩ :=
    hpinWf.slice_elem_coh hsem hc_el hr_el
  have hel_szal : br.elem_sz = elemSz ∧ br.elem_al = elemAl := by
    have h0 := br.elem_layout
    rw [hel_ty, hm_el, hel_lay, Option.some.injEq, LayoutStrategy.Sized.injEq] at h0
    exact ⟨h0.1.symm, h0.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hel_szal
  have hmCount_eq : mCount = Int.ofNat len := by
    have hnn : 0 ≤ mCount := by
      rw [harr_ty] at hwf_core
      exact (Ty.wf_array T pc.env.prog mElem mCount hwf_core).1
    rw [← hcnt_eq]; exact (Int.toNat_of_nonneg hnn).symm
  have hlen_m : vs.length = mCount.toNat := by rw [hlen, hcnt_eq]
  have heq_arr_unfold :=
    evalTyAppPreds_poly_ownPlace_array ctx.κ hr_core hrl_a htrs_a hgp_a harr_ty hel_lay γt p_thin vs hlen_m
  have hpm_al : ∀ id off,
      place_meta T p_thin rty_core.ty id off ⊢@{IProp GF}
        ⌜p_thin.aligned = true ∧ br.elem_al.isAligned p_thin.ptr.thin_pointer.addr = true⌝ := by
    intro id off
    have hwf_a := hwf_core
    rw [harr_ty] at hwf_a
    obtain ⟨_, _, _, hlay_arr⟩ := Ty.wf_array_layout T pc.env.prog mElem mCount br.elem_sz br.elem_al hwf_a hel_lay
    unfold place_meta
    iintro ⟨%kind, %ba, %asz, %aal, %sz, %al, %hp, _⟩
    have hal_eq : al = br.elem_al := by
      have h := hp.2.2.2.1; rw [harr_ty, hlay_arr] at h; cases h; rfl
    ipureintro; exact ⟨hp.1, hal_eq ▸ hp.2.2.2.2.2⟩
  have hbig_eq : ∀ (k : Nat) (us : List LLBCVal),
      evalOwnPlaceArrayElems ctx.κ (evalTyAppPreds ctx.κ) (TyApp.poly elem_a tyApps_a cArgs_a trArgs_a)
        p_thin br.elem_sz k γt us 64 ⊣⊢@{IProp GF}
      ([∗list] i ↦ v ∈ us, I_elem.ownPlace γt (sliceElemPlace p_wide br.elem_sz (k + i)) v) := by
    intro k us; induction us generalizing k with
    | nil =>
      rw [evalOwnPlaceArrayElems.eq_1]; exact BigSepL.bigSepL_nil.symm
    | cons v vs' ih =>
      rw [evalOwnPlaceArrayElems.eq_2, BigSepL.bigSepL_cons.to_eq]
      have hp_off : placeOffset p_thin ⟨↑k * br.elem_sz.raw⟩ = sliceElemPlace p_wide br.elem_sz (k + 0) := by
        simp only [Nat.add_zero, sliceElemPlace, p_wide, placeOffset, ThinPointer.widen,
          Pointer.withThinPointer, ThinPointer.withAddr]
        rfl
      have hsh : ([∗list] i ↦ v ∈ vs', I_elem.ownPlace γt (sliceElemPlace p_wide br.elem_sz ((k + 1) + i)) v) ⊣⊢@{IProp GF}
          ([∗list] i ↦ v ∈ vs', I_elem.ownPlace γt (sliceElemPlace p_wide br.elem_sz (k + (i + 1))) v) := by
        isplit <;> iapply BigSepL.bigSepL_mono <;> intro i w _ <;>
          (rw [Nat.add_assoc, Nat.add_comm 1 i]; exact .rfl)
      have helem_v := helem_co γt (sliceElemPlace p_wide br.elem_sz (k + 0)) v
      exact BIBase.BiEntails.sep_mono (by rw [hp_off]; exact helem_v.symm) ((ih (k + 1)).trans hsh)
  have hbig_zero := (hbig_eq 0 vs).trans (by
    isplit <;> iapply BigSepL.bigSepL_mono <;> intro i v _ <;> simp)
  isplit
  · iintro Hown
    have Hcore : (evalTyAppPreds ctx.κ (TyApp.poly id_a tyApps_a cArgs_a trArgs_a)).ownPlace γt p_thin (.array vs) :=
      (hcongr_arr γt p_thin (.array vs)).mpr $$ Hown
    rw [heq_arr_unfold] at Hcore
    icases Hcore with ⟨%id, %off, #Hpm, Helems⟩
    ihave ⟨%hal_p, %hal_addr⟩ := hpm_al id off $$ Hpm
    iexists rty_core.ty, id, off
    isplitr
    · ipureintro
      refine ⟨fun elemMiniTy hst => ?_, huns⟩
      rw [hsl_ty, hm_el, _root_.MiniRust.Ty.Slice.injEq] at hst
      rw [harr_ty, hmCount_eq, hst]
    isplitr; · iexact Hpm
    iapply (br.ownPlace_slice_iff γt p_wide vs).mpr
    unfold sliceOwnPlace
    isplitr
    · ipureintro
      refine ⟨?_, hal_p, hal_addr, hnz, hlen ▸ hcan⟩
      simp [p_wide, ThinPointer.widen, hlen]
    · iapply hbig_zero.mp; iexact Helems
  · iintro ⟨%arrMiniTy, %id, %off, %⟨harrTy, _⟩, #Hpm, Hsl⟩
    have hme_eq : arrMiniTy = rty_core.ty := by
      have hm := harrTy mElem (by rw [hsl_ty, hm_el])
      rw [harr_ty, hmCount_eq, hm]
    subst hme_eq
    iapply (hcongr_arr γt p_thin (.array vs)).mp
    rw [heq_arr_unfold]
    iexists id, off
    isplitr; · iexact Hpm
    icases (br.ownPlace_slice_iff γt p_wide vs).mp $$ Hsl with ⟨_, Helems'⟩
    iapply hbig_zero.mpr; iexact Helems'

private theorem ers_refmisc_concretizesApp_ref_extract
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ρ : RegionVar} {elemTy : SymTy} {len : Nat} {rk : RefKind} {t : TyApp} {rty : ResolvedTy}
    {v_llbc : LLBCVal} {mv : MrValue}
    (hcomp : SymTyAppCompat sc.env (.ref ρ (.array elemTy len) rk) t)
    (hres : TyApp.resolve? T pc ctx.κ t false 64 = .ok rty) :
    let mutbl : Mutability := match rk with | .Shared => .Immutable | .Mut => .Mutable
    concretizesApp ctx.κ t v_llbc mv 64 ⊢@{IProp GF}
      ∃ (p' : MrPlace) (pt_in : PtrType) (rty_in : ResolvedTy) (arrApp elemApp : TyApp)
        (mElem : Ty) (arrSz elemSz : Size) (elemAl : Align) (rty_el : ResolvedTy),
        ⌜rty.ty = .Ptr pt_in ∧ pt_in = .Ref mutbl rty_in.pointee ∧ mv = .Ptr p'.ptr ∧
          p'.ptr.metadata = none ∧
          SpecInt.inBounds p'.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          p'.ptr.thin_pointer.addr ≠ 0 ∧
          SymTyAppCompat sc.env (.array elemTy len) arrApp ∧
          TyApp.resolve? T pc ctx.κ arrApp false 64 = .ok rty_in ∧
          rty_in.pointee.layout = .Sized arrSz elemAl ∧
          rty_in.ty = .Array mElem (Int.ofNat len) ∧
          mElem.layout? T = some (.Sized elemSz elemAl) ∧
          elemSz.mulM (Int.ofNat len) = .ret arrSz ∧
          SymTyAppCompat sc.env elemTy elemApp ∧
          TyApp.resolve? T pc ctx.κ elemApp false 64 = .ok rty_el ∧
          rty_el.ty = mElem ∧
          (rk = .Shared → ∃ ℓ₀, v_llbc = .borrowShr ℓ₀) ∧
          (rk = .Mut → (∃ ℓ₀ v₀, v_llbc = .borrowMut ℓ₀ v₀) ∨ (∃ ℓ₀, v_llbc = .borrowRes ℓ₀))⌝ ∗
        ptr_valid T pc.env p'.ptr pt_in ∗
        (match v_llbc with
         | .borrowShr ℓ₀ => ℓ₀ ↦addr p'
         | .borrowMut ℓ₀ _ => ℓ₀ ↦addr p'
         | .borrowRes ℓ₀ => ℓ₀ ↦addr p'
         | _ => iprop(⌜False⌝)) := by
  intro mutbl
  obtain ⟨id, tyApps, cArgs, trArgs, rty_c, rTys, rTrs, innerPty,
      hc_c, _htr_c, _hnc_c, hr_c, _hr_eq, hrl, htrs, hgp, _hsz_c, hc_in, hpt_in⟩ :=
    ers_inst_strip_ref_compat hwf hcomp
  obtain ⟨_rty_in_w, _, _, hr_in, _⟩ := hwf.exprWf.compat_resolves_wf _ _ hc_in
  obtain ⟨id_a, tyApps_a, cArgs_a, trArgs_a, rty_ac, rty_el, _rTys_a, _rTrs_a,
      elem_a, _count_a, mElem, mCount, arrSz, elemSz, elemAl,
      hc_ac, _htr_ac, _hnc_ac, hr_ac, _hr_eq_ac, _hrl_a, _htrs_a, _hgp_a,
      harr_ac, _hsz_ac, hwf_ac, hlay_ac, hel_lay, _, _, hcnt_eq,
      hr_el, hm_el, _hsz_el, _htr_el, _hnc_el, hc_el⟩ :=
    ers_inst_strip_array_compat hwf hc_in
  have hcongr_arr := hwf.exprWf.compat_eqUpToRegions (symTy_eqUpToRegions_refl _) hc_in hc_ac hr_in hr_ac
  have hty_in_eq : rty_in.ty = .Array mElem (Int.ofNat len) := by
    rw [hcongr_arr.1, harr_ac]
    have hnn : 0 ≤ mCount := by
      rw [harr_ac] at hwf_ac
      exact (Ty.wf_array T pc.env.prog mElem mCount hwf_ac).1
    rw [← hcnt_eq, Int.toNat_of_nonneg hnn]
  have hlay_pt_in : rty_in.pointee.layout = .Sized arrSz elemAl := by
    rw [hcongr_arr.2.1]
    have hwf_ac_r := TyApp.resolve?_wf pc ctx.κ _htr_ac hr_ac
    have hl := hwf_ac_r.layout_eq
    rw [hlay_ac, Option.some.injEq] at hl
    exact hl.symm
  have hmul : elemSz.mulM (Int.ofNat len) = .ret arrSz := by
    have hlay_arr_m : (_root_.MiniRust.Ty.Array mElem (Int.ofNat len)).layout? T = some (.Sized arrSz elemAl) := by
      have hnn : 0 ≤ mCount := by
        rw [harr_ac] at hwf_ac
        exact (Ty.wf_array T pc.env.prog mElem mCount hwf_ac).1
      simpa [← hcnt_eq, Int.toNat_of_nonneg hnn, ← harr_ac] using hlay_ac
    exact ers_inst_array_layout_parts hlay_arr_m hel_lay
  have hcongr := hwf.exprWf.compat_eqUpToRegions (symTy_eqUpToRegions_refl _) hcomp hc_c hres hr_c
  have hty_eq_ref : rty.ty = .Ptr (.Ref mutbl rty_in.pointee) := by
    have hres_ref : MiniRust.Poly.resolvePoly? T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false 64 = .ok rty_c := by
      have h0 := hr_c
      rw [TyApp.resolve?_poly pc ctx.κ id tyApps cArgs trArgs false 64] at h0
      simp only [hrl, htrs, bind, Except.bind] at h0; exact h0
    have hres_in_m : MiniRust.Poly.resolvePoly? T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } innerPty false 64 = .ok rty_in := by
      have h0 := hr_in
      rw [TyApp.resolve?_poly pc ctx.κ innerPty tyApps cArgs trArgs false 64] at h0
      simp only [hrl, htrs, bind, Except.bind] at h0; exact h0
    have hres_pt : MiniRust.Poly.resolvePoly? T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } innerPty true 63 = .ok rty_in :=
      hwf.hFuel.allowPointee (hwf.hFuel.up63 hres_in_m)
    rw [MiniRust.Poly.resolvePoly?.eq_def] at hres_ref
    simp only [hgp, bind, Except.bind, pure, Except.pure] at hres_ref
    rw [hres_pt] at hres_ref; dsimp only at hres_ref
    cases hs : scalarResolved? T (.Ptr (.Ref mutbl rty_in.pointee)) (inhabited := rty_in.pointee.inhabited) with
    | error _ => simp [hs] at hres_ref
    | ok rs =>
      simp only [hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hres_ref
      have heq_p := (congrArg ResolvedTy.ty hres_ref.symm).trans (ers_scalarResolved_bind_ty_eq T _ _ hs)
      rw [hcongr.1, heq_p]
  iintro Hc
  have Hcc : concretizesApp ctx.κ (TyApp.poly id tyApps cArgs trArgs) v_llbc mv 64 :=
    (hcongr.2.2.2.2.2 v_llbc mv).mp $$ Hc
  rw [concretizesApp_poly] at Hcc
  unfold concretizesPolyApp at Hcc
  simp only [TyApp.polyWith_true, hr_c, hrl, htrs, hgp] at Hcc
  have hpv_props : ∀ (p' : MrPlace),
      ptr_valid T pc.env p'.ptr (.Ref mutbl rty_in.pointee) ⊢@{IProp GF}
        ⌜p'.ptr.metadata = none ∧
          SpecInt.inBounds p'.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          p'.ptr.thin_pointer.addr ≠ 0⌝ := by
    intro p'
    unfold ptr_valid
    have hmk_none : (PtrType.Ref mutbl rty_in.pointee).metaKind = .None := by
      simp [PtrType.metaKind, hlay_pt_in, LayoutStrategy.metaKind]
    simp only [hmk_none, PtrType.safePointee]
    iintro ⟨%hinb, %hmeta, %_, %_, %_, %_, %_, %hnz, _⟩
    ipureintro
    have hm_none : p'.ptr.metadata = none := by cases hm : p'.ptr.metadata <;> simp_all
    exact ⟨hm_none, hinb, hnz⟩
  cases rk with
  | Shared =>
    dsimp only [mutbl] at hpt_in hty_eq_ref hpv_props Hcc ⊢
    icases Hcc with ⟨%ℓ₀, %p', %⟨rfl, rfl⟩, #Haddr, #Hvv⟩
    have Hpv : ptr_valid T pc.env p'.ptr (.Ref .Immutable rty_in.pointee) := by
      rw [← hcongr.1, hty_eq_ref] at Hvv; exact Hvv
    ihave %⟨hm_n, hinb, hnz⟩ := hpv_props p' $$ Hpv
    iexists p', (.Ref .Immutable rty_in.pointee), rty_in, (TyApp.poly innerPty tyApps cArgs trArgs),
      (TyApp.poly elem_a tyApps_a cArgs_a trArgs_a), mElem, arrSz, elemSz, elemAl, rty_el
    isplitr
    · ipureintro
      refine ⟨hty_eq_ref, rfl, rfl, hm_n, hinb, hnz, hc_in, hr_in, hlay_pt_in, hty_in_eq, hel_lay,
        hmul, hc_el, hr_el, hm_el, (fun _ => ⟨ℓ₀, rfl⟩), (fun h => by cases h)⟩
    isplitr; · iexact Hpv
    iexact Haddr
  | Mut =>
    dsimp only [mutbl] at hpt_in hty_eq_ref hpv_props Hcc ⊢
    cases v_llbc with
    | borrowMut ℓ₀ v₀ =>
      icases Hcc with ⟨%p', %rfl, #Haddr, #Hvv⟩
      have Hpv : ptr_valid T pc.env p'.ptr (.Ref .Mutable rty_in.pointee) := by
        rw [← hcongr.1, hty_eq_ref] at Hvv; exact Hvv
      ihave %⟨hm_n, hinb, hnz⟩ := hpv_props p' $$ Hpv
      iexists p', (.Ref .Mutable rty_in.pointee), rty_in, (TyApp.poly innerPty tyApps cArgs trArgs),
        (TyApp.poly elem_a tyApps_a cArgs_a trArgs_a), mElem, arrSz, elemSz, elemAl, rty_el
      isplitr
      · ipureintro
        refine ⟨hty_eq_ref, rfl, rfl, hm_n, hinb, hnz, hc_in, hr_in, hlay_pt_in, hty_in_eq, hel_lay,
          hmul, hc_el, hr_el, hm_el, (fun h => by cases h), (fun _ => Or.inl ⟨ℓ₀, v₀, rfl⟩)⟩
      isplitr; · iexact Hpv
      iexact Haddr
    | borrowRes ℓ₀ =>
      icases Hcc with ⟨%p', %rfl, #Haddr, #Hvv⟩
      have Hpv : ptr_valid T pc.env p'.ptr (.Ref .Mutable rty_in.pointee) := by
        rw [← hcongr.1, hty_eq_ref] at Hvv; exact Hvv
      ihave %⟨hm_n, hinb, hnz⟩ := hpv_props p' $$ Hpv
      iexists p', (.Ref .Mutable rty_in.pointee), rty_in, (TyApp.poly innerPty tyApps cArgs trArgs),
        (TyApp.poly elem_a tyApps_a cArgs_a trArgs_a), mElem, arrSz, elemSz, elemAl, rty_el
      isplitr
      · ipureintro
        refine ⟨hty_eq_ref, rfl, rfl, hm_n, hinb, hnz, hc_in, hr_in, hlay_pt_in, hty_in_eq, hel_lay,
          hmul, hc_el, hr_el, hm_el, (fun h => by cases h), (fun _ => Or.inr ⟨ℓ₀, rfl⟩)⟩
      isplitr; · iexact Hpv
      iexact Haddr
    | _ => dsimp only at Hcc; iintro; exact False.elim (by cases Hcc)

private theorem ers_refmisc_concretizesApp_ref_intro
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ρ : RegionVar} {elemTy : SymTy} {rk : RefKind} {t : TyApp} {rty : ResolvedTy}
    {pt : PtrType} {p_wide : MrPlace} {ℓ_w : LLBC.Loan}
    (hcomp : SymTyAppCompat sc.env (.ref ρ (.slice elemTy) rk) t)
    (hres : TyApp.resolve? T pc ctx.κ t false 64 = .ok rty)
    (hty : rty.ty = .Ptr pt) :
    (ℓ_w ↦addr p_wide) -∗
    ptr_valid T pc.env p_wide.ptr pt -∗
    let v_llbc : LLBCVal := match rk with | .Shared => .borrowShr ℓ_w | .Mut => .borrowRes ℓ_w
    concretizesApp ctx.κ t v_llbc (.Ptr p_wide.ptr) 64 ∗
    (evalTyAppPreds ctx.κ t).ownNoAddr γt v_llbc := by
  let mutbl : Mutability := match rk with | .Shared => .Immutable | .Mut => .Mutable
  obtain ⟨id, tyApps, cArgs, trArgs, rty_c, rTys, rTrs, innerPty,
      hc_c, _htr_c, _hnc_c, hr_c, hr_eq, hrl, htrs, hgp, _hsz_c, hc_in, _hpt_in⟩ :=
    ers_inst_strip_ref_compat hwf hcomp
  have hcongr := hwf.exprWf.compat_eqUpToRegions (symTy_eqUpToRegions_refl _) hc_c hcomp hr_c hres
  have hty_c_eq : rty_c.ty = .Ptr pt := (hr_eq rty hres).trans hty
  iintro #Haddr #Hpv
  cases rk with
  | Shared =>
    dsimp only
    isplitr
    · iapply (hcongr.2.2.2.2.2 (.borrowShr ℓ_w) (.Ptr p_wide.ptr)).mp
      rw [concretizesApp_poly]
      unfold concretizesPolyApp
      simp only [TyApp.polyWith_true, hr_c, hrl, htrs, hgp, hty_c_eq]
      iexists ℓ_w, p_wide
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      iframe Haddr Hpv
    · iapply (hcongr.2.2.2.2.1 γt (.borrowShr ℓ_w)).mp
      rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
      simp only [TyApp.polyWith_true, hr_c, hrl, htrs, hgp]
      iexists ℓ_w; ipureintro; rfl
  | Mut =>
    dsimp only
    isplitr
    · iapply (hcongr.2.2.2.2.2 (.borrowRes ℓ_w) (.Ptr p_wide.ptr)).mp
      rw [concretizesApp_poly]
      unfold concretizesPolyApp
      simp only [TyApp.polyWith_true, hr_c, hrl, htrs, hgp, hty_c_eq]
      iexists p_wide
      isplitr; · ipureintro; rfl
      iframe Haddr Hpv
    · iapply (hcongr.2.2.2.2.1 γt (.borrowRes ℓ_w)).mp
      rw [evalTyAppPreds_poly_ownNoAddr_refMut_borrowRes ctx.κ hr_c hrl htrs hgp]
      itrivial

/-! ### `#27` `ers_inst_unsizeArrayShr_repack_p2`, `#28` `ers_inst_unsizeArrayMut_repack_p2`, `#29` `ers_inst_unsizeArrayRes_repack_p2` -/

theorem ers_inst_unsizeArrayShr_repack_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx) (hbase : CharonEvalStaticWf sc ctx)
    (hpinWf : CharonPlaceStepPinFocusWf sc ctx hwf hbase)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {destTy : MiniRust.LLBC.Ty}
    (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
    (ℓ : LLBC.Loan) (ρ : RegionVar) (elemTy : SymTy) (len : Nat)
    (mv_op : MrValue) (ty_op : Ty) (tgtPty : PolyTyId) (pt : PtrType)
    (hstab : CharonExtPinExprStable sc extHook)
    (hnoBor : elemTy.hasBorrows = false)
    (hshrArr : Ω₁.hasLoanShrArray ℓ len = true)
    (htyl : TyLowers ctx.krate ctx.ptrSize pc.bundle destTy tgtPty)
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.ref ρ (.slice elemTy) .Shared))
    (hcan : (IntType.usizeTy T).canRepresent (Int.ofNat len) = true)
    (hres_pt : resolvePolyTy? T pc.bundle ctx.κ.monoEnv tgtPty = .ok (.Ptr pt))
    (_hmk : pt.metaKind = .ElementCount) :
    CharonSimInvPending sc ci TermPost extPin fr Ω₁
      [(.borrowShr ℓ (.array elemTy len), .ref ρ (.array elemTy len) .Shared, mv_op, ty_op)] env₁ extHook ⊢@{IProp GF}
    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      (iprop(∃ (thin_ptr : MrThinPtr) (ptr_ty_in : PtrType) (D : IProp GF),
        ⌜mv_op = .Ptr (ThinPointer.widen thin_ptr none) ∧
          ty_op = .Ptr ptr_ty_in ∧
          (IntType.usizeTy T).canRepresent (Int.ofNat len) = true ∧
          (D ⊢ WPi (embedLangStep ci.tid
              (pc.env.checkPtrDerefLang
                (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt).run) @>
            langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
        ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt ∗
        D ∗
        (ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt ∗ D -∗
          CharonSimInvPending sc ci TermPost extPin fr Ω₁
            [(.borrowShr ℓ (.slice elemTy), .ref ρ (.slice elemTy) .Shared,
              .Ptr (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))), .Ptr pt)]
            env₁ extHook))) := by
  let v_old := SymVal.borrowShr ℓ (.array elemTy len)
  let v_new := SymVal.borrowShr ℓ (.slice elemTy)
  let τ_old := SymTy.ref ρ (.array elemTy len) .Shared
  let τ_new := SymTy.ref ρ (.slice elemTy) .Shared
  let u := Ω₁.freshAnon
  have hmap_old : [(v_old, τ_old, mv_op, ty_op)].map Prod.fst = [v_old] := rfl
  obtain ⟨τ_dest, rty_dest, heq_dest, hc_dest, htr_dest, hnc_dest, hr_dest, hmty_dest, hwf_dest⟩ :=
    ers_inst_destTy_compat hwf htyl hres_pt hdest
  obtain ⟨ρ_d, slTy_d, rfl, heq_sl_d⟩ := ers_inst_symTy_eqUpToRegions_ref_right heq_dest
  obtain ⟨elemTy_d, rfl, helem_d⟩ := ers_inst_symTy_eqUpToRegions_slice_right heq_sl_d
  obtain ⟨id_d, tyApps_d, cArgs_d, trArgs_d, rty_dc, _rTys_d, _rTrs_d, slPty_d,
      hc_dc, _htr_dc, _hnc_dc, hr_dc, hr_eq_d, _hrl_d, _htrs_d, _hgp_d, hsz_dc, hc_sl_d, hpt_d⟩ :=
    ers_inst_strip_ref_compat hwf hc_dest
  obtain ⟨rty_sl, _htr_sl, _hnc_sl, hr_sl, _⟩ := hwf.exprWf.compat_resolves_wf _ _ hc_sl_d
  obtain ⟨id_s, tyApps_s, cArgs_s, trArgs_s, rty_sc, rty_el_s, _rTys_s, _rTrs_s, elemPty_s,
      mElem_s, elemSz_s, elemAl_s, hc_sc, _htr_sc, _hnc_sc, hr_sc, hr_eq_s, _hrl_s, _htrs_s, _hgp_s,
      hty_sc, hlay_sc, hinh_sc, hr_el_s, hm_el_s, hel_lay_s, hc_el_s⟩ :=
    ers_inst_strip_slice_compat hwf hc_sl_d
  have hpt_sl_eq : pt = .Ref .Immutable rty_sl.pointee := by
    have hty_dc : rty_dc.ty = .Ptr pt := (hr_eq_d rty_dest hr_dest).trans hmty_dest
    exact hpt_d rty_sl pt hr_sl hty_dc
  have hlay_pt_sl : rty_sl.pointee.layout = .Slice elemSz_s elemAl_s := by
    have h := (hr_eq_s rty_sl hr_sl).2
    rw [← h]; exact hlay_sc
  have hinh_pt_sl : rty_sl.pointee.inhabited = true := by
    have h := (hr_eq_s rty_sl hr_sl).2
    rw [← h]; exact hinh_sc
  unfold CharonSimInvPending CharonStateInterpPending
  dsimp only
  rw [hmap_old]
  dsimp only [PendingRuntimeMatch]
  unfold PendingRuntimeOne
  iintro ⟨%hNoUb, ⟨%wit, Hbody, ⟨%τ_i, %t_i, %rty_i, %P_val, %hp, #Hvv_old, HP⟩, _⟩, Hpool, Hext⟩
  obtain ⟨hτ_i, heq_i, ht_i, hc_i, htr_i, hnc_i, hres_i, hmty_i, hsz_i, hwide, hwf_i, hnl_old,
      hll_nb, hll_nol, _hbox, _hchk, _hst, hdir⟩ := hp
  have hdir_t : isDirectModeBPending v_old τ_i = true := by simp [isDirectModeBPending, v_old]
  obtain ⟨hnb_i, huc_i, hadt_i, D_deref, hDeref_i, hP_split⟩ := hdir hdir_t
  obtain ⟨ρ_i, arrTy_i, rfl, heq_arr_i⟩ := ers_inst_symTy_eqUpToRegions_ref_right heq_i
  obtain ⟨elemTy_i, rfl, helem_i⟩ := ers_inst_symTy_eqUpToRegions_array_right heq_arr_i
  icases hP_split $$ HP with ⟨#Hc_i, Hna_i, Hov_i, HD_i⟩
  icases (ers_refmisc_concretizesApp_ref_extract hwf hc_i hres_i) $$ Hc_i with
    ⟨%p_thin, %pt_in, %rty_in, %arrApp_in, %elemApp_in, %mElem_in, %arrSz, %elemSz_in, %elemAl_in, %rty_el_in,
     %⟨hty_ri_eq, hpt_in_eq, hmv_eq, hmeta_in, _hinb_in, _hnz_in, _hc_arr_in, _hr_in, hlay_arr_in,
       _hty_arr_in, _hel_lay_in, hmul_in, _hc_el_in, hr_el_in, hm_el_in, hsh_llbc, _⟩,
     #Hpv_in, #Haddr_thin⟩
  obtain ⟨ℓ_in, hll_eq_in⟩ := hsh_llbc rfl
  have hty_op_eq : ty_op = .Ptr pt_in := hmty_i.symm.trans hty_ri_eq
  have hthin_eq : p_thin.ptr = ThinPointer.widen p_thin.ptr.thin_pointer none := by
    cases hpt_p : p_thin.ptr; simp only [Pointer.meta] at hmeta_in
    subst hmeta_in; rfl
  have hmv_eq' : mv_op = .Ptr (ThinPointer.widen p_thin.ptr.thin_pointer none) := by
    rw [hmv_eq, hthin_eq]
  have hel_eq_m : mElem_in = mElem_s := by
    have heq_el : elemTy_i.eqUpToRegions elemTy_d = true :=
      symTy_eqUpToRegions_trans helem_i helem_d
    have h0 := (hwf.exprWf.compat_eqUpToRegions heq_el _hc_el_in hc_el_s hr_el_in hr_el_s).1
    have hms_eq : rty_el_s.ty = mElem_s := by
      have h1 := (hr_eq_s rty_sl hr_sl).1
      have h2 := congrArg (fun _ => rty_el_s.ty) h1
      rw [hm_el_s]; exact rfl
    rw [← hm_el_in, h0, hm_el_s]
  have hel_szal : elemSz_in = elemSz_s ∧ elemAl_in = elemAl_s := by
    rw [hel_eq_m, hel_lay_s, Option.some.injEq, LayoutStrategy.Sized.injEq] at _hel_lay_in
    exact _hel_lay_in
  obtain ⟨rfl, rfl⟩ := hel_szal
  let p_wide : MrPlace :=
    { ptr := ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat len)))
      aligned := p_thin.aligned }
  have hp_wide_ptr : p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat len))) := rfl
  have Hpv_wide : ⊢@{IProp GF} ptr_valid T pc.env p_wide.ptr pt := by
    rw [hpt_sl_eq, hp_wide_ptr]
    iapply (ers_inst_ptrValid_widen_array_to_slice hlay_arr_in hlay_pt_sl hmul_in hinh_pt_sl hcan)
    rw [← hthin_eq, ← hpt_in_eq]; iexact Hpv_in
  have hcheck_eq : (pc.env.checkPtrDerefLang p_wide.ptr pt).run =
      (pc.env.checkValueDerefLang mv_op ty_op).run := by
    rw [hmv_eq', hty_op_eq, hpt_in_eq, hpt_sl_eq, hp_wide_ptr]
    exact ers_inst_checkPtrDeref_array_to_slice hlay_arr_in hlay_pt_sl hmul_in
  -- Obtain `wit.S.get? (wit.L ℓ) = some e` and `findLoanShr? Ω₁ ℓ`!
  iintro
  unfold CharonStateInterpBodyPending at Hbody
  icases Hbody with ⟨%hwf0, %hcoh0, %hinj0, %⟨hwire0, hpin0, huns0, hsb0, hret0, hls0, has0, hbf0, hff0, hext0⟩, Hrest_body⟩
  have huniq_1 : Ω₁.UniqueLoanDefs :=
    ers_refmisc_uniqueLoanDefs_of_pushPendingAnon_plain hwf0.partialWF.uniqueLoanDefs hnl_old
  obtain ⟨t_loan, snap_et, es, hfind, ht, hread, hlen_es⟩ :=
    hpinWf.hasLoanShrArray_findSome huniq_1 hshrArr
  have hS_get : (wit.S.get? (wit.L ℓ)).isSome = true := by
    refine hpin0.2.1 u v_old (by simp [pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon, SymState.getAnon?_setAnon_self])
      ℓ (Or.inr (by simp [v_old, SymVal.containsBorrowShrRes, SymVal.containsBorrowShr]))
  obtain ⟨e_pin, hpS⟩ := Option.isSome_iff_exists.mp hS_get
  have Hbody_re : CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω₁ [v_old] env₁ wit extHook := by
    unfold CharonStateInterpBodyPending
    isplitr; · ipureintro; exact hwf0
    isplitr; · ipureintro; exact hcoh0
    isplitr; · ipureintro; exact hinj0
    isplitr; · ipureintro; exact ⟨hwire0, hpin0, huns0, hsb0, hret0, hls0, has0, hbf0, hff0, hext0⟩
    iexact Hrest_body
  ihave ⟨%harr_pin_ex, Hbody_re⟩ := hpinWf.arrayShrPin_valLlbc wit extHook ℓ len e_pin hshrArr hpS $$ Hbody_re
  have huns_arr_f : isUnsizedTarget sc.env (.array elemTy_i len) = false :=
    ers_refmisc_isUnsized_array_false hpinWf elemTy_i len
  have hll_old_eq : wit.llbcAnon u = .borrowShr (wit.L ℓ) := by
    icases (OwnValLoanFrac_borrowShr_sized_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
        (wit.F_anon u) ℓ (.array elemTy len) ρ_i (.array elemTy_i len) (wit.llbcAnon u) huns_arr_f hpS).mp $$ Hov_i with
      ⟨%q, %⟨hl_eq, _⟩, _⟩
    exact hl_eq
  have hℓ_in_eq : ℓ_in = wit.L ℓ := by
    have h := hll_old_eq.symm.trans hll_eq_in
    exact LLBCVal.borrowShr.inj h
  subst hℓ_in_eq
  have huns_sl : isUnsizedTarget sc.env (.slice elemTy) = true :=
    ers_refmisc_isUnsized_slice_true hpinWf elemTy
  icases (OwnValLoanFrac_borrowShr_sized_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
      (wit.F_anon u) ℓ (.array elemTy len) ρ_i (.array elemTy_i len) (.borrowShr (wit.L ℓ)) huns_arr_f hpS).mp $$
      (by rw [← hll_old_eq]; exact Hov_i) with ⟨%q, %⟨_, hq⟩, Htok⟩
  have Hov_old : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
      (wit.F_anon u) (.borrowShr ℓ (.array elemTy len)) (.ref ρ (.array elemTy len) .Shared)
      (.borrowShr (wit.L ℓ)) := by
    iapply (OwnValLoanFrac_borrowShr_sized_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
      (wit.F_anon u) ℓ (.array elemTy len) ρ (.array elemTy len) (.borrowShr (wit.L ℓ))
      (ers_refmisc_isUnsized_array_false hpinWf elemTy len) hpS).mpr
    iexists q; isplitr; · ipureintro; exact ⟨rfl, hq⟩
    iexact Htok
  have halloc := OwnValLoanFrac_unsize_array_to_slice_shr_alloc sc.env wit.L wit.Γ wit.Γ_symB wit.S
    ci.γt (wit.F_anon u) ℓ (.array elemTy len) (.slice elemTy) ρ ρ_d elemTy len p_thin [] ⊤
    huns_sl hmeta_in hcan harr_pin_ex
  iapply LUpd_fupd
  imod (halloc $$ [Hov_old]) with ⟨%ℓ_w, _, #Haddr_wide, Hov_sl⟩
  · iframe Haddr_thin Hov_old
  imodintro
  have Hov_dest : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
      (wit.F_anon u) v_new (.ref ρ_d (.slice elemTy_d) .Shared) (.borrowShr ℓ_w) := by
    have hcongr_sl := (hwf.exprWf.compat_eqUpToRegions heq_dest hc_dest hc_dest hr_dest hr_dest).2.2.2.2.2
    have hcongr_s := (hwf.exprWf.compat_eqUpToRegions (symTy_eqUpToRegions_refl (.ref ρ_d (.slice elemTy_d) .Shared))
      hc_dest hc_dest hr_dest hr_dest)
    -- Transport `OwnValLoanFrac` from `.ref ρ (.slice elemTy) .Shared` to `.ref ρ_d (.slice elemTy_d) .Shared`!
    -- Both share `wit.F_anon u`, `wit.S.get? (wit.L ℓ) = some e_pin`, `isUnsizedTarget = true`, `#Haddr_thin`, `#Haddr_wide`!
    icases (OwnValLoanFrac_borrowShr_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
        (wit.F_anon u) ℓ (.slice elemTy) ρ_d (.slice elemTy) (.borrowShr ℓ_w) hpS).mp $$ Hov_sl with
      ⟨%ℓ₀, %q₀, %⟨hll0, hq0⟩, _, Htok0⟩
    injection hll0 with hℓ₀; subst hℓ₀
    iapply (OwnValLoanFrac_borrowShr_of_wide sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
      (wit.F_anon u) ℓ ℓ_w (.slice elemTy) ρ_d (.slice elemTy_d) p_thin p_wide len
      (ers_refmisc_isUnsized_slice_true hpinWf elemTy_d) hq0 hpS hmeta_in hp_wide_ptr rfl hcan harr_pin_ex)
    iframe Haddr_thin Haddr_wide Htok0
  have hDeref_new : iprop(D_deref ∗ concretizesApp ctx.κ t_i (wit.llbcAnon u) mv_op 64 ∗
        (evalTyAppPreds ctx.κ t_i).ownNoAddr ci.γt (wit.llbcAnon u) ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_anon u) v_new
          (.ref ρ_d (.slice elemTy_d) .Shared) (.borrowShr ℓ_w)) ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkPtrDerefLang p_wide.ptr pt).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(D_deref ∗ concretizesApp ctx.κ t_i (wit.llbcAnon u) mv_op 64 ∗
          (evalTyAppPreds ctx.κ t_i).ownNoAddr ci.γt (wit.llbcAnon u) ∗
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_anon u) v_new
            (.ref ρ_d (.slice elemTy_d) .Shared) (.borrowShr ℓ_w)) }} := by
    iintro ⟨HD', #Hc', Hna', Hov'⟩
    icases (OwnValLoanFrac_borrowShr_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
        (wit.F_anon u) ℓ (.slice elemTy) ρ_d (.slice elemTy_d) (.borrowShr ℓ_w) hpS).mp $$ Hov' with
      ⟨%ℓ₀, %q₀, %⟨hll0, hq0⟩, _, Htok0⟩
    injection hll0 with hℓ₀; subst hℓ₀
    have Hov_back : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
        (wit.F_anon u) v_old τ_i (wit.llbcAnon u) := by
      rw [hll_old_eq]
      iapply (OwnValLoanFrac_borrowShr_sized_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
        (wit.F_anon u) ℓ (.array elemTy len) ρ_i (.array elemTy_i len) (.borrowShr (wit.L ℓ)) huns_arr_f hpS).mpr
      iexists q₀; isplitr; · ipureintro; exact ⟨rfl, hq0⟩
      iexact Htok0
    rw [hcheck_eq]
    ihave Hwp := hDeref_i $$ [Hc' Hna' Hov_back HD']
    · iframe Hc' Hna' Hov_back HD'
    iapply wpi_wand $$ Hwp
    iintro %u_unit ⟨#Hc2, Hna2, Hov2, HD2⟩; cases u_unit
    icases (OwnValLoanFrac_borrowShr_sized_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
        (wit.F_anon u) ℓ (.array elemTy len) ρ_i (.array elemTy_i len) (.borrowShr (wit.L ℓ)) huns_arr_f hpS).mp $$
        (by rw [← hll_old_eq]; exact Hov2) with ⟨%q₂, %⟨_, hq2⟩, Htok2⟩
    isplitl [HD2]; · iexact HD2
    isplitr; · iexact Hc2
    isplitl [Hna2]; · iexact Hna2
    iapply (OwnValLoanFrac_borrowShr_of_wide sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
      (wit.F_anon u) ℓ ℓ_w (.slice elemTy) ρ_d (.slice elemTy_d) p_thin p_wide len
      (ers_refmisc_isUnsized_slice_true hpinWf elemTy_d) hq2 hpS hmeta_in hp_wide_ptr rfl hcan harr_pin_ex)
    iframe Haddr_thin Haddr_wide Htok2
  let D_out : IProp GF := iprop(D_deref ∗ concretizesApp ctx.κ t_i (wit.llbcAnon u) mv_op 64 ∗
    (evalTyAppPreds ctx.κ t_i).ownNoAddr ci.γt (wit.llbcAnon u) ∗
    OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_anon u) v_new
      (.ref ρ_d (.slice elemTy_d) .Shared) (.borrowShr ℓ_w))
  let llbcAnon' := fun w => if w = u then LLBCVal.borrowShr ℓ_w else wit.llbcAnon w
  have hwf_next : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnons Ω₁ [v_new]) :=
    ers_inst_swap_pending_stateWF_borrowShr_slice (elemTy' := elemTy) hwf0
  ihave Hbody_swap := ers_inst_swap_pending_body_borrowShr_slice hpinWf ci.γt ci.γf fr wit extHook
    hstab hwf_next hfind ht hread hlen_es (τ_new' := .ref ρ_d (.slice elemTy_d) .Shared)
    (t_new' := TyApp.ofPoly ctx.κ tgtPty) (fun w hne => by simp [llbcAnon', hne]) (by simp [llbcAnon']) $$ Hbody_re
  icases Hbody_swap with ⟨%wit', %⟨hL', hΓ', hΓsb', hS', hτ', ht', hF', hll'⟩, Hbody'⟩
  have hsz_dest'' : rty_dest.pointee.layout.isSized = true := by
    rw [(hwf.exprWf.compat_eqUpToRegions (symTy_eqUpToRegions_refl _) hc_dest hc_dc hr_dest hr_dc).2.1]
    exact hsz_dc
  iexists p_thin.ptr.thin_pointer, pt_in, iprop(D_out ∗ CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω₁ [v_new] env₁ wit' extHook ∗
    NaPool ci.γt (↑unsyncN) ∗ extPin.pinInv)
  isplitr
  · ipureintro
    refine ⟨hmv_eq', hty_op_eq, hcan, ?_⟩
    iintro ⟨HD_o, Hbody_o, Hpool_o, Hext_o⟩
    iapply wpi_wand $$ (hDeref_new $$ HD_o)
    iintro %u_unit HD_o'; cases u_unit; iframe HD_o' Hbody_o Hpool_o Hext_o
  isplitr; · iexact Hpv_wide
  isplitl [HD_i Hna_i Hov_dest Hbody' Hpool Hext]
  · isplitl [HD_i Hna_i Hov_dest]; · dsimp only [D_out]; iframe HD_i Hc_i Hna_i Hov_dest
    iframe Hbody' Hpool Hext
  iintro ⟨#Hpv_w, ⟨⟨HD_o, #Hc_o, Hna_o, Hov_o⟩, Hbody_o, Hpool_o, Hext_o⟩⟩
  have hll_u' : wit'.llbcAnon u = .borrowShr ℓ_w := by rw [hll']; simp [llbcAnon']
  have hnl_new : v_new.hasLoans = false := by simp [v_new, SymVal.hasLoans]
  have hc_τd : SymTyAppCompat sc.env (.ref ρ_d (.slice elemTy_d) .Shared) (TyApp.ofPoly ctx.κ tgtPty) := hc_dest
  have Hconc_na := (ers_refmisc_concretizesApp_ref_intro hwf hc_τd hr_dest hmty_dest (γt := ci.γt)) $$ Haddr_wide Hpv_w
  icases Hconc_na with ⟨#Hc_new, Hna_new⟩
  let D_pend : IProp GF := iprop(D_o ∗ concretizesApp ctx.κ t_i (wit.llbcAnon u) mv_op 64 ∗
    (evalTyAppPreds ctx.κ t_i).ownNoAddr ci.γt (wit.llbcAnon u))
  have hDeref_pend : iprop(concretizesApp ctx.κ (TyApp.ofPoly ctx.κ tgtPty) (.borrowShr ℓ_w) (.Ptr p_wide.ptr) 64 ∗
        (evalTyAppPreds ctx.κ (TyApp.ofPoly ctx.κ tgtPty)).ownNoAddr ci.γt (.borrowShr ℓ_w) ∗
        OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S ci.γt (wit'.F_anon u) v_new
          (.ref ρ_d (.slice elemTy_d) .Shared) (.borrowShr ℓ_w) ∗
        D_pend) ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Ptr p_wide.ptr) rty_dest.ty).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(concretizesApp ctx.κ (TyApp.ofPoly ctx.κ tgtPty) (.borrowShr ℓ_w) (.Ptr p_wide.ptr) 64 ∗
          (evalTyAppPreds ctx.κ (TyApp.ofPoly ctx.κ tgtPty)).ownNoAddr ci.γt (.borrowShr ℓ_w) ∗
          OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S ci.γt (wit'.F_anon u) v_new
            (.ref ρ_d (.slice elemTy_d) .Shared) (.borrowShr ℓ_w) ∗
          D_pend) }} := by
    iintro ⟨#Hc_n, Hna_n, Hov_n, HD_x, #Hc_old, Hna_old⟩
    rw [hmty_dest]
    change WPi (embedLangStep ci.tid (pc.env.checkPtrDerefLang p_wide.ptr pt).run) @> _ ; _ {{ _ }}
    have Hov_o' : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_anon u) v_new
        (.ref ρ_d (.slice elemTy_d) .Shared) (.borrowShr ℓ_w) := by
      rw [← hL', ← hΓ', ← hΓsb', ← hS', ← hF']; exact Hov_n
    ihave Hwp := hDeref_new $$ [HD_x Hna_old Hov_o']
    · iframe HD_x Hc_old Hna_old Hov_o'
    iapply wpi_wand $$ Hwp
    iintro %u_unit ⟨HD2, #Hc2, Hna2, Hov2⟩; cases u_unit
    have Hov_n' : OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S ci.γt (wit'.F_anon u) v_new
        (.ref ρ_d (.slice elemTy_d) .Shared) (.borrowShr ℓ_w) := by
      rw [hL', hΓ', hΓsb', hS', hF']; exact Hov2
    isplitr; · iexact Hc_n
    isplitl [Hna_n]; · iexact Hna_n
    isplitl [Hov_n']; · iexact Hov_n'
    dsimp only [D_pend]; iframe HD2 Hc2 Hna2
  have Hov_o_fin : OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S ci.γt (wit'.F_anon u) v_new
      (.ref ρ_d (.slice elemTy_d) .Shared) (.borrowShr ℓ_w) := by
    rw [hL', hΓ', hΓsb', hS', hF']; exact Hov_o
  ihave Hone := ers_refmisc_mkPendingRuntimeOne hwf hbase hτ' ht' hll_u' hc_τd htr_dest hnc_dest
    hr_dest hsz_dest'' hwf_dest hnl_new (by simp) (by simp [LLBCVal.hasOuterLoan])
    (by simp [LLBCVal.hasNoBot]) (by simp [LLBCVal.hasNoOuterUnsafeCell])
    (Or.inr (by simp [LLBCVal.hasNoOuterAdt])) (by simp [v_new, boxDerefPtrPlacesInVal])
    (fun _ _ h => by cases h) hDeref_pend $$ Hov_o_fin Hc_new Hna_new (hmty_dest ▸ Hpv_w) [HD_o Hna_o]
  · dsimp only [D_pend]; iframe HD_o Hc_o Hna_o
  have Hpend_new : PendingRuntimeOne sc ci TermPost wit'.L wit'.Γ wit'.Γ_symB wit'.S
      wit'.anonTy? wit'.anonApp? wit'.F_anon wit'.llbcAnon u v_new τ_new (.Ptr p_wide.ptr) (.Ptr pt) := by
    iapply (PendingRuntimeOne_transport_eqUpToRegions ci TermPost wit'.L wit'.Γ wit'.Γ_symB wit'.S
      wit'.anonTy? wit'.anonApp? wit'.F_anon wit'.llbcAnon u v_new _ (.Ptr p_wide.ptr) (.Ptr pt)
      (symTy_eqUpToRegions_symm heq_dest))
    rw [← hmty_dest]; exact Hone
  unfold CharonSimInvPending CharonStateInterpPending
  dsimp only
  rw [show [(v_new, τ_new, .Ptr p_wide.ptr, .Ptr pt)].map Prod.fst = [v_new] from rfl]
  isplitr; · ipureintro; exact hNoUb
  isplitr [Hpool_o Hext_o]
  · iexists wit'
    isplitl [Hbody_o]; · iexact Hbody_o
    dsimp only [PendingRuntimeMatch]
    isplitl [Hpend_new]; · iexact Hpend_new
    itrivial
  iframe Hpool_o Hext_o

theorem ers_inst_unsizeArrayMut_repack_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx) (hbase : CharonEvalStaticWf sc ctx)
    (hpinWf : CharonPlaceStepPinFocusWf sc ctx hwf hbase)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {destTy : MiniRust.LLBC.Ty}
    (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
    (ℓ : LLBC.Loan) (ρ : RegionVar) (elemTy : SymTy) (len : Nat) (es : List SymVal)
    (mv_op : MrValue) (ty_op : Ty) (tgtPty : PolyTyId) (pt : PtrType)
    (hstab : CharonExtPinExprStable sc extHook)
    (hunsStab : CharonExtPinUnsizeMutStable sc extHook)
    (hnoBor : elemTy.hasBorrows = false)
    (hloanArr : Ω₁.hasLoanMutArray ℓ len = true)
    (htyl : TyLowers ctx.krate ctx.ptrSize pc.bundle destTy tgtPty)
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.ref ρ (.slice elemTy) .Mut))
    (hcan : (IntType.usizeTy T).canRepresent (Int.ofNat len) = true)
    (hres_pt : resolvePolyTy? T pc.bundle ctx.κ.monoEnv tgtPty = .ok (.Ptr pt))
    (_hmk : pt.metaKind = .ElementCount) :
    CharonSimInvPending sc ci TermPost extPin fr Ω₁
      [(.borrowMut ℓ (.array elemTy es), .ref ρ (.array elemTy len) .Mut, mv_op, ty_op)] env₁ extHook ⊢@{IProp GF}
    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      (iprop(∃ (thin_ptr : MrThinPtr) (ptr_ty_in : PtrType) (D : IProp GF),
        ⌜mv_op = .Ptr (ThinPointer.widen thin_ptr none) ∧
          ty_op = .Ptr ptr_ty_in ∧
          (IntType.usizeTy T).canRepresent (Int.ofNat len) = true ∧
          (D ⊢ WPi (embedLangStep ci.tid
              (pc.env.checkPtrDerefLang
                (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt).run) @>
            langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
        ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt ∗
        D ∗
        (ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt ∗ D -∗
          CharonSimInvPending sc ci TermPost extPin fr Ω₁
            [(.borrowMut ℓ (.slice elemTy es), .ref ρ (.slice elemTy) .Mut,
              .Ptr (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))), .Ptr pt)]
            env₁ extHook))) := by
  let v_old := SymVal.borrowMut ℓ (.array elemTy es)
  let v_new := SymVal.borrowMut ℓ (.slice elemTy es)
  let τ_old := SymTy.ref ρ (.array elemTy len) .Mut
  let τ_new := SymTy.ref ρ (.slice elemTy) .Mut
  let u := Ω₁.freshAnon
  have hmap_old : [(v_old, τ_old, mv_op, ty_op)].map Prod.fst = [v_old] := rfl
  obtain ⟨τ_dest, rty_dest, heq_dest, hc_dest, htr_dest, hnc_dest, hr_dest, hmty_dest, hwf_dest⟩ :=
    ers_inst_destTy_compat hwf htyl hres_pt hdest
  obtain ⟨ρ_d, slTy_d, rfl, heq_sl_d⟩ := ers_inst_symTy_eqUpToRegions_ref_right heq_dest
  obtain ⟨elemTy_d, rfl, helem_d⟩ := ers_inst_symTy_eqUpToRegions_slice_right heq_sl_d
  obtain ⟨id_d, tyApps_d, cArgs_d, trArgs_d, rty_dc, _rTys_d, _rTrs_d, slPty_d,
      hc_dc, _htr_dc, _hnc_dc, hr_dc, hr_eq_d, _hrl_d, _htrs_d, _hgp_d, hsz_dc, hc_sl_d, hpt_d⟩ :=
    ers_inst_strip_ref_compat hwf hc_dest
  obtain ⟨rty_sl, _htr_sl, _hnc_sl, hr_sl, _⟩ := hwf.exprWf.compat_resolves_wf _ _ hc_sl_d
  obtain ⟨id_s, tyApps_s, cArgs_s, trArgs_s, rty_sc, rty_el_s, _rTys_s, _rTrs_s, elemPty_s,
      mElem_s, elemSz_s, elemAl_s, hc_sc, _htr_sc, _hnc_sc, hr_sc, hr_eq_s, _hrl_s, _htrs_s, _hgp_s,
      hty_sc, hlay_sc, hinh_sc, hr_el_s, hm_el_s, hel_lay_s, hc_el_s⟩ :=
    ers_inst_strip_slice_compat hwf hc_sl_d
  have hsz_dest : rty_dest.pointee.layout.isSized = true := by
    rw [(hwf.exprWf.compat_eqUpToRegions (symTy_eqUpToRegions_refl _) hc_dest hc_dc hr_dest hr_dc).2.1]
    exact hsz_dc
  have hpt_sl_eq : pt = .Ref .Mutable rty_sl.pointee := by
    have hty_dc : rty_dc.ty = .Ptr pt := (hr_eq_d rty_dest hr_dest).trans hmty_dest
    exact hpt_d rty_sl pt hr_sl hty_dc
  have hlay_pt_sl : rty_sl.pointee.layout = .Slice elemSz_s elemAl_s := by
    have h := (hr_eq_s rty_sl hr_sl).2
    rw [← h]; exact hlay_sc
  have hinh_pt_sl : rty_sl.pointee.inhabited = true := by
    have h := (hr_eq_s rty_sl hr_sl).2
    rw [← h]; exact hinh_sc
  have hc_el_canon : SymTyAppCompat sc.env elemTy (TyApp.poly elemPty_s tyApps_s cArgs_s trArgs_s) :=
    hc_el_s.of_regionShapeEq (symTy_eqUpToRegions_iff_regionShapeEq.mp (symTy_eqUpToRegions_symm helem_d))
  obtain ⟨I_slice, hsem⟩ := Option.isSome_iff_exists.mp (hpinWf.sliceSem_some elemTy hnoBor ⟨_, hc_el_canon⟩)
  have huns_sl_phys : I_slice.resolvedTy.pointee.layout.isSized = false :=
    (hpinWf.sliceCoh.sliceCoh hsem).1
  have huns_sl_true : isUnsizedTarget sc.env (.slice elemTy) = true :=
    ers_refmisc_isUnsized_slice_true hpinWf elemTy
  have hc_new_compat : SymTyAppCompat sc.env τ_new (TyApp.ofPoly ctx.κ tgtPty) :=
    hc_dest.of_regionShapeEq (symTy_eqUpToRegions_iff_regionShapeEq.mp (symTy_eqUpToRegions_symm heq_dest))
  iintro Hsim
  icases (hpinWf.unsizeMut_noBoxDeref fr Ω₁ env₁ ℓ ρ elemTy len es mv_op ty_op hloanArr) $$ Hsim with ⟨%hnb_bdp, Hsim⟩
  unfold CharonSimInvPending CharonStateInterpPending at Hsim
  dsimp only at Hsim
  rw [hmap_old] at Hsim
  dsimp only [PendingRuntimeMatch] at Hsim
  unfold PendingRuntimeOne at Hsim
  icases Hsim with ⟨%hNoUb, ⟨%wit, Hbody, ⟨%τ_i, %t_i, %rty_i, %P_val, %hp, #Hvv_old, HP⟩, _⟩, Hpool, Hext⟩
  obtain ⟨hτ_i, heq_i, ht_i, hc_i, htr_i, hnc_i, hres_i, hmty_i, hsz_i, hwide, hwf_i, hnl_old,
      hll_nb, hll_nol, _hbox, _hchk, _hst, hdir⟩ := hp
  have hdir_t : isDirectModeBPending v_old τ_i = true := by simp [isDirectModeBPending, v_old]
  obtain ⟨hnb_i, huc_i, hadt_i, D_deref, hDeref_i, hP_split⟩ := hdir hdir_t
  obtain ⟨ρ_i, arrTy_i, rfl, heq_arr_i⟩ := ers_inst_symTy_eqUpToRegions_ref_right heq_i
  obtain ⟨elemTy_i, rfl, helem_i⟩ := ers_inst_symTy_eqUpToRegions_array_right heq_arr_i
  icases hP_split $$ HP with ⟨#Hc_i, Hna_i, Hov_i, HD_i⟩
  icases (ers_refmisc_concretizesApp_ref_extract hwf hc_i hres_i) $$ Hc_i with
    ⟨%p_thin, %pt_in, %rty_in, %arrApp_in, %elemApp_in, %mElem_in, %arrSz, %elemSz_in, %elemAl_in, %rty_el_in,
     %⟨hty_ri_eq, hpt_in_eq, hmv_eq, hmeta_in, _hinb_in, hnz_in, hc_arr_in, hr_in, hlay_arr_in,
       hty_arr_in, hel_lay_in, hmul_in, hc_el_in, hr_el_in, hm_el_in, _, _⟩,
     #Hpv_in, #Haddr_thin⟩
  have hty_op_eq : ty_op = .Ptr pt_in := hmty_i.symm.trans hty_ri_eq
  have hthin_eq : p_thin.ptr = ThinPointer.widen p_thin.ptr.thin_pointer none := by
    cases hpt_p : p_thin.ptr; simp only [Pointer.meta] at hmeta_in
    subst hmeta_in; rfl
  have hmv_eq' : mv_op = .Ptr (ThinPointer.widen p_thin.ptr.thin_pointer none) := by
    rw [hmv_eq, hthin_eq]
  have hel_eq_m : mElem_in = mElem_s := by
    have heq_el : elemTy_i.eqUpToRegions elemTy_d = true :=
      symTy_eqUpToRegions_trans helem_i helem_d
    have h0 := (hwf.exprWf.compat_eqUpToRegions heq_el hc_el_in hc_el_s hr_el_in hr_el_s).1
    rw [← hm_el_in, h0, hm_el_s]
  have hel_szal : elemSz_in = elemSz_s ∧ elemAl_in = elemAl_s := by
    rw [hel_eq_m, hel_lay_s, Option.some.injEq, LayoutStrategy.Sized.injEq] at hel_lay_in
    exact hel_lay_in
  obtain ⟨rfl, rfl⟩ := hel_szal
  let p_wide : MrPlace :=
    { ptr := ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat len)))
      aligned := p_thin.aligned }
  have hp_wide_ptr : p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat len))) := rfl
  have Hpv_wide : ⊢@{IProp GF} ptr_valid T pc.env p_wide.ptr pt := by
    rw [hpt_sl_eq, hp_wide_ptr]
    iapply (ers_inst_ptrValid_widen_array_to_slice hlay_arr_in hlay_pt_sl hmul_in hinh_pt_sl hcan)
    rw [← hthin_eq, ← hpt_in_eq]; iexact Hpv_in
  have hcheck_eq : (pc.env.checkPtrDerefLang p_wide.ptr pt).run =
      (pc.env.checkValueDerefLang mv_op ty_op).run := by
    rw [hmv_eq', hty_op_eq, hpt_in_eq, hpt_sl_eq, hp_wide_ptr]
    exact ers_inst_checkPtrDeref_array_to_slice hlay_arr_in hlay_pt_sl hmul_in
  have huns_arr_f : isUnsizedTarget sc.env (.array elemTy_i len) = false :=
    ers_refmisc_isUnsized_array_false hpinWf elemTy_i len
  icases (OwnValLoanFrac_borrowMut_sized_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_anon u)
      ℓ (.array elemTy es) ρ_i (.array elemTy_i len) (wit.llbcAnon u) huns_arr_f).mp $$ Hov_i with
    ⟨%v_in, %hll_bm, Hov_arr_in⟩
  cases v_in with
  | array vs =>
    icases (OwnValLoanFrac_array_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_anon u).atInner
        elemTy elemTy_i es len vs).mp $$ Hov_arr_in with ⟨%⟨hlen_es, hlen_vs⟩, Hov_elems⟩
    obtain ⟨id_i, tyApps_i, cArgs_i, trArgs_i, rty_ic, _rTys_i, _rTrs_i, innerPty_i,
        hc_ic, _htr_ic, _hnc_ic, hr_ic, _hr_eq_i, hrl_i, htrs_i, hgp_i, _hsz_ic, hc_in_i, _hpt_in_i⟩ :=
      ers_inst_strip_ref_compat hwf hc_i
    have hcongr_na_i := (hwf.exprWf.compat_eqUpToRegions (symTy_eqUpToRegions_refl _) hc_i hc_ic hres_i hr_ic).2.2.2.2.1
    have hna_unfold : ∀ us, (evalTyAppPreds ctx.κ t_i).ownNoAddr ci.γt (.borrowMut (wit.L ℓ) us) ⊣⊢@{IProp GF}
        ∃ p_arr : MrPlace, (wit.L ℓ ↦addr p_arr) ∗
          (evalTyAppPreds ctx.κ (TyApp.poly innerPty_i tyApps_i cArgs_i trArgs_i)).ownPlace ci.γt p_arr us := by
      intro us
      have h1 := hcongr_na_i ci.γt (.borrowMut (wit.L ℓ) us)
      rw [evalTyAppPreds_poly_ownNoAddr_refMut ctx.κ hr_ic hrl_i htrs_i hgp_i] at h1
      exact h1
    icases (hna_unfold (.array vs)).mp $$ (by rw [← hll_bm]; exact Hna_i) with
      ⟨%p_arr, #Haddr_arr, Hpl_arr⟩
    have Haddr_thin_mut : ⊢@{IProp GF} wit.L ℓ ↦addr p_thin := by rw [hll_bm] at Haddr_thin; exact Haddr_thin
    ihave %hp_arr_eq := loanAddrTok_agree_wand $$ Haddr_thin_mut Haddr_arr
    subst hp_arr_eq
    have heq_el_id : elemTy_i.eqUpToRegions elemTy = true := symTy_eqUpToRegions_symm helem_i
    have hpl_iff := ers_refmisc_evalOwnPlaceArrayElems_to_sliceOwnPlace_iff hwf hbase hpinWf
      hc_in_i heq_el_id hc_el_canon hr_el_s hsem ci.γt p_thin vs hlen_vs hcan hnz_in
    icases hpl_iff.mp $$ Hpl_arr with ⟨%arrMiniTy, %id_pm, %off_pm, %⟨harrTy_eq, _⟩, #Hpm, Hsl_own⟩
    have halloc := (loanAddrTok_alloc_cofinite (GF := GF) [] p_wide).trans (ovsBupd_to_fupd ⊤ _)
    iapply LUpd_fupd
    imod halloc with ⟨%ℓ_w, _, #Haddr_wide⟩
    imodintro
    have hcongr_el_id := (hwf.exprWf.compat_eqUpToRegions heq_el_id hc_el_in hc_el_canon hr_el_in hr_el_s).2.2.2.2.2
    have hlist_congr : ∀ (k : Nat) (es₀ : List SymVal) (vs₀ : List LLBCVal),
        OwnValLoanFracList sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_anon u).atInner k es₀
          (List.replicate es₀.length elemTy_i) vs₀ ⊣⊢@{IProp GF}
        OwnValLoanFracList sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_anon u).atInner k es₀
          (List.replicate es₀.length elemTy) vs₀ := by
      intro k es₀
      induction es₀ generalizing k with
      | nil =>
        intro vs₀; simp only [List.length_nil, List.replicate_zero]; exact BIBase.BiEntails.rfl
      | cons e_h e_tl ih =>
        intro vs₀
        cases vs₀ with
        | nil =>
          isplit <;> iintro H <;> (unfold OwnValLoanFracList at H; rw [ownValLoanFracListCore.eq_def] at H; exact H)
        | cons v_h v_tl =>
          simp only [List.length_cons, List.replicate_succ]
          refine (OwnValLoanFracList_cons_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
            (wit.F_anon u).atInner k e_h e_tl elemTy_i _ v_h v_tl).trans ?_
          refine BIBase.BiEntails.trans ?_
            (OwnValLoanFracList_cons_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
              (wit.F_anon u).atInner k e_h e_tl elemTy _ v_h v_tl).symm
          exact BIBase.BiEntails.sep_mono
            (hcongr_el_id wit.L wit.Γ wit.Γ_symB wit.S ci.γt ((wit.F_anon u).atInner.atIdx k) e_h v_h)
            (ih (k + 1) v_tl)
    have hlist_0 := hlist_congr 0 es vs
    rw [hlen_es, ← hlen_vs] at hlist_0
    have Hov_sl : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_anon u)
        v_new τ_new (.borrowRes ℓ_w) := by
      iapply (OwnValLoanFrac_borrowMut_unsized_of_wide sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
        (wit.F_anon u) ℓ ℓ_w (.slice elemTy es) ρ elemTy p_thin p_wide len arrMiniTy id_pm off_pm (.slice vs)
        hsem huns_sl_phys hmeta_in hp_wide_ptr rfl hlen_es harrTy_eq)
      isplitr; · iexact Haddr_wide
      isplitr; · iexact Haddr_thin_mut
      isplitr; · iexact Hpm
      isplitl [Hsl_own]; · iexact Hsl_own
      iapply (OwnValLoanFrac_slice_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
        (wit.F_anon u).atInner elemTy elemTy es vs).mpr
      isplitr; · ipureintro; exact hlen_vs
      iapply hlist_0.mp
      simpa [hlen_es, hlen_vs] using Hov_elems
    have hcheck_wide : (pc.env.checkPtrDerefLang p_wide.ptr pt).run =
        (pc.env.checkPtrDerefLang p_thin.ptr (.Ref .Mutable rty_in.pointee)).run := by
      rw [hpt_sl_eq, hp_wide_ptr]
      exact ers_inst_checkPtrDeref_array_to_slice hlay_arr_in hlay_pt_sl hmul_in
    have hDeref_sl : ∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
        (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc) (F' : BorShrFracMap),
        OwnValLoanFrac sc.env L' Γ' Γ_symB' S' ci.γt F' v_new τ_new (.borrowRes ℓ_w) ⊢@{IProp GF}
          WPi (embedLangStep ci.tid (pc.env.checkPtrDerefLang p_wide.ptr pt).run) @>
            langH T (threadWP pc.env TermPost) NoErrPost; ⊤
            {{ fun () => OwnValLoanFrac sc.env L' Γ' Γ_symB' S' ci.γt F' v_new τ_new (.borrowRes ℓ_w) }} := by
      intro L' Γ' Γ_symB' S' F'
      iintro Hov_w
      icases (OwnValLoanFrac_borrowMut_unsized_iff sc.env L' Γ' Γ_symB' S' ci.γt F' ℓ (.slice elemTy es)
          ρ elemTy (.borrowRes ℓ_w) hsem huns_sl_phys).mp $$ Hov_w with
        ⟨%ℓ_w', %p_w', %v_in', %⟨hℓ_eq, hv_in_eq⟩, #Hw', Hdisj, Hsl_w', Hov_el_w'⟩
      have hℓw' : ℓ_w = ℓ_w' := LLBCVal.borrowRes.inj hℓ_eq
      subst hℓw'
      ihave %hpw_eq := loanAddrTok_agree_wand $$ Haddr_wide Hw'
      subst hpw_eq
      cases v_in' with
      | slice vs' =>
        icases (OwnValLoanFrac_slice_iff sc.env L' Γ' Γ_symB' S' ci.γt F'.atInner
            elemTy elemTy es vs').mp $$ Hov_el_w' with ⟨%hlen_vs', Hov_el_list'⟩
        have hlen_vs_len' : vs'.length = len := hlen_vs'.symm.trans hlen_es
        have hpl_iff' := ers_refmisc_evalOwnPlaceArrayElems_to_sliceOwnPlace_iff hwf hbase hpinWf
          hc_arr_in heq_el_id hc_el_canon hr_el_s hsem ci.γt p_thin vs' hlen_vs_len' hcan hnz_in
        have hsz_in : rty_in.pointee.layout.isSized = true := by
          rw [hlay_pt_in]; rfl
        have Hown_arr' : (evalTyAppPreds ctx.κ arrApp_in).ownPlace ci.γt p_thin (.array vs') := by
          iapply hpl_iff'.mpr
          iexists arrMiniTy, id_pm, off_pm
          isplitr; · ipureintro; exact ⟨harrTy_eq, huns_sl_phys⟩
          isplitr; · iexact Hpm
          iexact Hsl_w'
        rw [hcheck_wide]
        ihave Hwp := (hpinWf.ownPlace_checkPtrDeref_inhabited.2.1 .Mutable p_thin (.array vs')
          hc_arr_in hr_in hsz_in hmeta_in (by simp) (by simp [LLBCVal.hasOuterLoan])) $$ Hown_arr'
        iapply wpi_wand $$ Hwp
        iintro %u_unit Hown_arr2; cases u_unit
        icases hpl_iff'.mp $$ Hown_arr2 with ⟨%arrMiniTy2, %id2, %off2, %⟨harrTy_eq2, _⟩, #Hpm2, Hsl_w2⟩
        iapply (OwnValLoanFrac_borrowMut_unsized_iff sc.env L' Γ' Γ_symB' S' ci.γt F' ℓ (.slice elemTy es)
          ρ elemTy (.borrowRes ℓ_w) hsem huns_sl_phys).mpr
        iexists ℓ_w, p_wide, (.slice vs')
        isplitr; · ipureintro; exact ⟨rfl, rfl⟩
        isplitr; · iexact Haddr_wide
        isplitl [Hdisj]; · iexact Hdisj
        isplitl [Hsl_w2]; · iexact Hsl_w2
        iapply (OwnValLoanFrac_slice_iff sc.env L' Γ' Γ_symB' S' ci.γt F'.atInner elemTy elemTy es vs').mpr
        isplitr; · ipureintro; exact hlen_vs'
        iexact Hov_el_list'
      | _ =>
        irevert Hov_el_w'; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    let llbcAnon' := fun w => if w = u then LLBCVal.borrowRes ℓ_w else wit.llbcAnon w
    have hwf_next : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnons Ω₁ [v_new]) :=
      ers_inst_swap_pending_stateWF_borrowMut_slice (elemTy' := elemTy) hwf0
    ihave Hbody_swap := ers_inst_swap_pending_body_borrowMut_slice hpinWf ci.γt ci.γf fr wit extHook
      hstab hunsStab hwf_next hnl_old hnb_bdp hloanArr (elemTy_d := elemTy) (τ_new' := τ_new)
      (t_new' := TyApp.ofPoly ctx.κ tgtPty) (fun w hne => by simp [llbcAnon', hne]) (by simp [llbcAnon']) $$ Hbody
    icases Hbody_swap with ⟨%wit', %⟨hL', hΓ', hΓsb', hS', hτ', ht', hF', hll', hU'⟩, Hbody'⟩
    let D_out : IProp GF := iprop(D_deref ∗
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_anon u) v_new τ_new (.borrowRes ℓ_w) ∗
      CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω₁ [v_new] env₁ wit' extHook ∗
      NaPool ci.γt (↑unsyncN) ∗ extPin.pinInv)
    iexists p_thin.ptr.thin_pointer, pt_in, D_out
    isplitr
    · ipureintro
      refine ⟨hmv_eq', hty_op_eq, hcan, ?_⟩
      iintro ⟨HD_o, Hov_o, Hbody_o, Hpool_o, Hext_o⟩
      iapply wpi_wand $$ (hDeref_sl wit.L wit.Γ wit.Γ_symB wit.S (wit.F_anon u) $$ Hov_o)
      iintro %u_unit Hov_o'; cases u_unit; iframe HD_o Hov_o' Hbody_o Hpool_o Hext_o
    isplitr; · iexact Hpv_wide
    isplitl [HD_i Hov_sl Hbody' Hpool Hext]
    · dsimp only [D_out]; iframe HD_i Hov_sl Hbody' Hpool Hext
    iintro ⟨#Hpv_w, ⟨HD_o, Hov_o, Hbody_o, Hpool_o, Hext_o⟩⟩
    have hll_u' : wit'.llbcAnon u = .borrowRes ℓ_w := by rw [hll']; simp [llbcAnon']
    have hnl_new : v_new.hasLoans = false := by
      simpa [v_new, v_old, SymVal.hasLoans, ers_inst_symVal_contains_eq_borrowMut_arr_slice] using hnl_old
    have hr_new_ty : rty_dest.ty = .Ptr pt := hmty_dest
    have Hconc_na := (ers_refmisc_concretizesApp_ref_intro hwf hc_new_compat hr_dest hr_new_ty (γt := ci.γt)) $$ Haddr_wide Hpv_w
    icases Hconc_na with ⟨#Hc_new, Hna_new⟩
    have Hov_o_fin : OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S ci.γt (wit'.F_anon u)
        v_new τ_new (.borrowRes ℓ_w) := by
      rw [hL', hΓ', hΓsb', hS', hF']; exact Hov_o
    have hDeref_pend : iprop(concretizesApp ctx.κ (TyApp.ofPoly ctx.κ tgtPty) (.borrowRes ℓ_w) (.Ptr p_wide.ptr) 64 ∗
          (evalTyAppPreds ctx.κ (TyApp.ofPoly ctx.κ tgtPty)).ownNoAddr ci.γt (.borrowRes ℓ_w) ∗
          OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S ci.γt (wit'.F_anon u) v_new
            τ_new (.borrowRes ℓ_w) ∗ D_o) ⊢@{IProp GF}
        WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Ptr p_wide.ptr) rty_dest.ty).run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤
          {{ fun () => iprop(concretizesApp ctx.κ (TyApp.ofPoly ctx.κ tgtPty) (.borrowRes ℓ_w) (.Ptr p_wide.ptr) 64 ∗
            (evalTyAppPreds ctx.κ (TyApp.ofPoly ctx.κ tgtPty)).ownNoAddr ci.γt (.borrowRes ℓ_w) ∗
            OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S ci.γt (wit'.F_anon u) v_new
              τ_new (.borrowRes ℓ_w) ∗ D_o) }} := by
      iintro ⟨#Hc_n, Hna_n, Hov_n, HD_x⟩
      rw [hmty_dest]
      change WPi (embedLangStep ci.tid (pc.env.checkPtrDerefLang p_wide.ptr pt).run) @> _ ; _ {{ _ }}
      ihave Hwp := hDeref_sl wit'.L wit'.Γ wit'.Γ_symB wit'.S (wit'.F_anon u) $$ Hov_n
      iapply wpi_wand $$ Hwp
      iintro %u_unit Hov_n'; cases u_unit
      iframe Hc_n Hna_n Hov_n' HD_x
    ihave Hone := ers_refmisc_mkPendingRuntimeOne hwf hbase hτ' ht' hll_u' hc_new_compat htr_dest hnc_dest
      hr_dest hsz_dest hwf_dest hnl_new (by simp) (by simp [LLBCVal.hasOuterLoan])
      (by simp [LLBCVal.hasNoBot]) (by simp [LLBCVal.hasNoOuterUnsafeCell])
      (Or.inr (by simp [LLBCVal.hasNoOuterAdt])) (by
        have heq_b : boxDerefPtrPlacesInVal v_new = boxDerefPtrPlacesInVal v_old :=
          (ers_inst_symVal_contains_eq_borrowMut_arr_slice ℓ elemTy elemTy es).2.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [heq_b]; simpa [v_old, boxDerefPtrPlacesInVal] using hnb_bdp)
      (fun _ _ h => by cases h) hDeref_pend $$ Hov_o_fin Hc_new Hna_new (hmty_dest ▸ Hpv_w) HD_o
    unfold CharonSimInvPending CharonStateInterpPending
    dsimp only
    rw [show [(v_new, τ_new, .Ptr p_wide.ptr, .Ptr pt)].map Prod.fst = [v_new] from rfl]
    isplitr; · ipureintro; exact hNoUb
    isplitr [Hpool_o Hext_o]
    · iexists wit'
      isplitl [Hbody_o]; · iexact Hbody_o
      dsimp only [PendingRuntimeMatch]
      isplitl [Hone]; · rw [← hmty_dest]; exact Hone
      itrivial
    iframe Hpool_o Hext_o
  | _ =>
    irevert Hov_arr_in; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

theorem ers_inst_unsizeArrayRes_repack_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx) (hbase : CharonEvalStaticWf sc ctx)
    (hpinWf : CharonPlaceStepPinFocusWf sc ctx hwf hbase)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {destTy : MiniRust.LLBC.Ty}
    (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
    (ℓ : LLBC.Loan) (ρ : RegionVar) (elemTy : SymTy) (len : Nat)
    (mv_op : MrValue) (ty_op : Ty) (tgtPty : PolyTyId) (pt : PtrType)
    (hstab : CharonExtPinExprStable sc extHook)
    (hnoBor : elemTy.hasBorrows = false)
    (hshrArr : Ω₁.hasLoanShrArray ℓ len = true)
    (htyl : TyLowers ctx.krate ctx.ptrSize pc.bundle destTy tgtPty)
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.ref ρ (.slice elemTy) .Mut))
    (hcan : (IntType.usizeTy T).canRepresent (Int.ofNat len) = true)
    (hres_pt : resolvePolyTy? T pc.bundle ctx.κ.monoEnv tgtPty = .ok (.Ptr pt))
    (hmk : pt.metaKind = .ElementCount) :
    CharonSimInvPending sc ci TermPost extPin fr Ω₁
      [(.borrowRes ℓ (.array elemTy len), .ref ρ (.array elemTy len) .Mut, mv_op, ty_op)] env₁ extHook ⊢@{IProp GF}
    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      (iprop(∃ (thin_ptr : MrThinPtr) (ptr_ty_in : PtrType) (D : IProp GF),
        ⌜mv_op = .Ptr (ThinPointer.widen thin_ptr none) ∧
          ty_op = .Ptr ptr_ty_in ∧
          (IntType.usizeTy T).canRepresent (Int.ofNat len) = true ∧
          (D ⊢ WPi (embedLangStep ci.tid
              (pc.env.checkPtrDerefLang
                (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt).run) @>
            langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
        ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt ∗
        D ∗
        (ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))) pt ∗ D -∗
          CharonSimInvPending sc ci TermPost extPin fr Ω₁
            [(.borrowRes ℓ (.slice elemTy), .ref ρ (.slice elemTy) .Mut,
              .Ptr (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len)))), .Ptr pt)]
            env₁ extHook))) := by
  let v_old := SymVal.borrowRes ℓ (.array elemTy len)
  let v_new := SymVal.borrowRes ℓ (.slice elemTy)
  let τ_old := SymTy.ref ρ (.array elemTy len) .Mut
  let τ_new := SymTy.ref ρ (.slice elemTy) .Mut
  let u := Ω₁.freshAnon
  have hmap_old : [(v_old, τ_old, mv_op, ty_op)].map Prod.fst = [v_old] := rfl
  obtain ⟨τ_dest, rty_dest, heq_dest, hc_dest, htr_dest, hnc_dest, hr_dest, hmty_dest, hwf_dest⟩ :=
    ers_inst_destTy_compat hwf htyl hres_pt hdest
  obtain ⟨ρ_d, slTy_d, rfl, heq_sl_d⟩ := ers_inst_symTy_eqUpToRegions_ref_right heq_dest
  obtain ⟨elemTy_d, rfl, helem_d⟩ := ers_inst_symTy_eqUpToRegions_slice_right heq_sl_d
  obtain ⟨id_d, tyApps_d, cArgs_d, trArgs_d, rty_dc, _rTys_d, _rTrs_d, slPty_d,
      hc_dc, _htr_dc, _hnc_dc, hr_dc, hr_eq_d, _hrl_d, _htrs_d, _hgp_d, hsz_dc, hc_sl_d, hpt_d⟩ :=
    ers_inst_strip_ref_compat hwf hc_dest
  obtain ⟨rty_sl, _htr_sl, _hnc_sl, hr_sl, _⟩ := hwf.exprWf.compat_resolves_wf _ _ hc_sl_d
  obtain ⟨id_s, tyApps_s, cArgs_s, trArgs_s, rty_sc, rty_el_s, _rTys_s, _rTrs_s, elemPty_s,
      mElem_s, elemSz_s, elemAl_s, hc_sc, _htr_sc, _hnc_sc, hr_sc, hr_eq_s, _hrl_s, _htrs_s, _hgp_s,
      hty_sc, hlay_sc, hinh_sc, hr_el_s, hm_el_s, hel_lay_s, hc_el_s⟩ :=
    ers_inst_strip_slice_compat hwf hc_sl_d
  have hsz_dest : rty_dest.pointee.layout.isSized = true := by
    rw [(hwf.exprWf.compat_eqUpToRegions (symTy_eqUpToRegions_refl _) hc_dest hc_dc hr_dest hr_dc).2.1]
    exact hsz_dc
  have hpt_sl_eq : pt = .Ref .Mutable rty_sl.pointee := by
    have hty_dc : rty_dc.ty = .Ptr pt := (hr_eq_d rty_dest hr_dest).trans hmty_dest
    exact hpt_d rty_sl pt hr_sl hty_dc
  have hlay_pt_sl : rty_sl.pointee.layout = .Slice elemSz_s elemAl_s := by
    have h := (hr_eq_s rty_sl hr_sl).2
    rw [← h]; exact hlay_sc
  have hinh_pt_sl : rty_sl.pointee.inhabited = true := by
    have h := (hr_eq_s rty_sl hr_sl).2
    rw [← h]; exact hinh_sc
  unfold CharonSimInvPending CharonStateInterpPending
  dsimp only
  rw [hmap_old]
  dsimp only [PendingRuntimeMatch]
  unfold PendingRuntimeOne
  iintro ⟨%hNoUb, ⟨%wit, Hbody, ⟨%τ_i, %t_i, %rty_i, %P_val, %hp, #Hvv_old, HP⟩, _⟩, Hpool, Hext⟩
  obtain ⟨hτ_i, heq_i, ht_i, hc_i, htr_i, hnc_i, hres_i, hmty_i, hsz_i, hwide, hwf_i, hnl_old,
      hll_nb, hll_nol, _hbox, _hchk, _hst, hdir⟩ := hp
  have hdir_t : isDirectModeBPending v_old τ_i = true := by simp [isDirectModeBPending, v_old]
  obtain ⟨hnb_i, huc_i, hadt_i, D_deref, hDeref_i, hP_split⟩ := hdir hdir_t
  obtain ⟨ρ_i, arrTy_i, rfl, heq_arr_i⟩ := ers_inst_symTy_eqUpToRegions_ref_right heq_i
  obtain ⟨elemTy_i, rfl, helem_i⟩ := ers_inst_symTy_eqUpToRegions_array_right heq_arr_i
  icases hP_split $$ HP with ⟨#Hc_i, Hna_i, Hov_i, HD_i⟩
  icases (ers_refmisc_concretizesApp_ref_extract hwf hc_i hres_i) $$ Hc_i with
    ⟨%p_thin, %pt_in, %rty_in, %arrApp_in, %elemApp_in, %mElem_in, %arrSz, %elemSz_in, %elemAl_in, %rty_el_in,
     %⟨hty_ri_eq, hpt_in_eq, hmv_eq, hmeta_in, _hinb_in, _hnz_in, _hc_arr_in, _hr_in, hlay_arr_in,
       _hty_arr_in, _hel_lay_in, hmul_in, _hc_el_in, hr_el_in, hm_el_in, _, hmut_llbc⟩,
     #Hpv_in, #Haddr_thin⟩
  have hty_op_eq : ty_op = .Ptr pt_in := hmty_i.symm.trans hty_ri_eq
  have hthin_eq : p_thin.ptr = ThinPointer.widen p_thin.ptr.thin_pointer none := by
    cases hpt_p : p_thin.ptr; simp only [Pointer.meta] at hmeta_in
    subst hmeta_in; rfl
  have hmv_eq' : mv_op = .Ptr (ThinPointer.widen p_thin.ptr.thin_pointer none) := by
    rw [hmv_eq, hthin_eq]
  have hel_eq_m : mElem_in = mElem_s := by
    have heq_el : elemTy_i.eqUpToRegions elemTy_d = true :=
      symTy_eqUpToRegions_trans helem_i helem_d
    have h0 := (hwf.exprWf.compat_eqUpToRegions heq_el _hc_el_in hc_el_s hr_el_in hr_el_s).1
    rw [← hm_el_in, h0, hm_el_s]
  have hel_szal : elemSz_in = elemSz_s ∧ elemAl_in = elemAl_s := by
    rw [hel_eq_m, hel_lay_s, Option.some.injEq, LayoutStrategy.Sized.injEq] at _hel_lay_in
    exact _hel_lay_in
  obtain ⟨rfl, rfl⟩ := hel_szal
  let p_wide : MrPlace :=
    { ptr := ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat len)))
      aligned := p_thin.aligned }
  have hp_wide_ptr : p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat len))) := rfl
  have Hpv_wide : ⊢@{IProp GF} ptr_valid T pc.env p_wide.ptr pt := by
    rw [hpt_sl_eq, hp_wide_ptr]
    iapply (ers_inst_ptrValid_widen_array_to_slice hlay_arr_in hlay_pt_sl hmul_in hinh_pt_sl hcan)
    rw [← hthin_eq, ← hpt_in_eq]; iexact Hpv_in
  have hcheck_eq : (pc.env.checkPtrDerefLang p_wide.ptr pt).run =
      (pc.env.checkValueDerefLang mv_op ty_op).run := by
    rw [hmv_eq', hty_op_eq, hpt_in_eq, hpt_sl_eq, hp_wide_ptr]
    exact ers_inst_checkPtrDeref_array_to_slice hlay_arr_in hlay_pt_sl hmul_in
  iintro
  unfold CharonStateInterpBodyPending at Hbody
  icases Hbody with ⟨%hwf0, %hcoh0, %hinj0, %⟨hwire0, hpin0, huns0, hsb0, hret0, hls0, has0, hbf0, hff0, hext0⟩, Hrest_body⟩
  have huniq_1 : Ω₁.UniqueLoanDefs :=
    ers_refmisc_uniqueLoanDefs_of_pushPendingAnon_plain hwf0.partialWF.uniqueLoanDefs hnl_old
  obtain ⟨t_loan, snap_et, es, hfind, ht, hread, hlen_es⟩ :=
    hpinWf.hasLoanShrArray_findSome huniq_1 hshrArr
  have hS_get : (wit.S.get? (wit.L ℓ)).isSome = true := by
    refine hpin0.2.1 u v_old (by simp [pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon, SymState.getAnon?_setAnon_self])
      ℓ (Or.inr (by simp [v_old, SymVal.containsBorrowShrRes, SymVal.containsBorrowRes]))
  obtain ⟨e_pin, hpS⟩ := Option.isSome_iff_exists.mp hS_get
  have Hbody_re : CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω₁ [v_old] env₁ wit extHook := by
    unfold CharonStateInterpBodyPending
    isplitr; · ipureintro; exact hwf0
    isplitr; · ipureintro; exact hcoh0
    isplitr; · ipureintro; exact hinj0
    isplitr; · ipureintro; exact ⟨hwire0, hpin0, huns0, hsb0, hret0, hls0, has0, hbf0, hff0, hext0⟩
    iexact Hrest_body
  ihave ⟨%harr_pin_ex, Hbody_re⟩ := hpinWf.arrayShrPin_valLlbc wit extHook ℓ len e_pin hshrArr hpS $$ Hbody_re
  have huns_arr_f : isUnsizedTarget sc.env (.array elemTy_i len) = false :=
    ers_refmisc_isUnsized_array_false hpinWf elemTy_i len
  icases (OwnValLoanFrac_borrowRes_sized_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
      (wit.F_anon u) ℓ (.array elemTy len) ρ_i (.array elemTy_i len) (wit.llbcAnon u) huns_arr_f hpS).mp $$ Hov_i with
    ⟨%q, %⟨hll_old_eq, hq⟩, Htok⟩
  have Haddr_thin_res : ⊢@{IProp GF} wit.L ℓ ↦addr p_thin := by rw [hll_old_eq] at Haddr_thin; exact Haddr_thin
  have Hov_old : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
      (wit.F_anon u) (.borrowRes ℓ (.array elemTy len)) (.ref ρ (.array elemTy len) .Mut)
      (.borrowRes (wit.L ℓ)) := by
    iapply (OwnValLoanFrac_borrowRes_sized_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
      (wit.F_anon u) ℓ (.array elemTy len) ρ (.array elemTy_i len) (.borrowRes (wit.L ℓ))
      (ers_refmisc_isUnsized_array_false hpinWf elemTy len) hpS).mpr
    iexists q; isplitr; · ipureintro; exact ⟨rfl, hq⟩
    iexact Htok
  have huns_sl : isUnsizedTarget sc.env (.slice elemTy) = true :=
    ers_refmisc_isUnsized_slice_true hpinWf elemTy
  have halloc := OwnValLoanFrac_unsize_array_to_slice_res_alloc sc.env wit.L wit.Γ wit.Γ_symB wit.S
    ci.γt (wit.F_anon u) ℓ (.array elemTy len) (.slice elemTy) ρ ρ_d elemTy len p_thin [] ⊤
    huns_sl hmeta_in hcan harr_pin_ex
  iapply LUpd_fupd
  imod (halloc $$ [Haddr_thin_res Hov_old]) with ⟨%ℓ_w, _, #Haddr_wide, Hov_sl⟩
  · iframe Haddr_thin_res Hov_old
  imodintro
  have Hov_dest : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
      (wit.F_anon u) v_new (.ref ρ_d (.slice elemTy_d) .Mut) (.borrowRes ℓ_w) := by
    icases (OwnValLoanFrac_borrowRes_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
        (wit.F_anon u) ℓ (.slice elemTy) ρ_d (.slice elemTy) (.borrowRes ℓ_w) hpS).mp $$ Hov_sl with
      ⟨%ℓ₀, %q₀, %⟨hll0, hq0⟩, _, Htok0⟩
    injection hll0 with hℓ₀; subst hℓ₀
    iapply (OwnValLoanFrac_borrowRes_of_wide sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
      (wit.F_anon u) ℓ ℓ_w (.slice elemTy) ρ_d (.slice elemTy_d) p_thin p_wide len
      (ers_refmisc_isUnsized_slice_true hpinWf elemTy_d) hq0 hpS hmeta_in hp_wide_ptr rfl hcan harr_pin_ex)
    iframe Haddr_thin_res Haddr_wide Htok0
  have hDeref_new : iprop(D_deref ∗ concretizesApp ctx.κ t_i (wit.llbcAnon u) mv_op 64 ∗
        (evalTyAppPreds ctx.κ t_i).ownNoAddr ci.γt (wit.llbcAnon u) ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_anon u) v_new
          (.ref ρ_d (.slice elemTy_d) .Mut) (.borrowRes ℓ_w)) ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkPtrDerefLang p_wide.ptr pt).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(D_deref ∗ concretizesApp ctx.κ t_i (wit.llbcAnon u) mv_op 64 ∗
          (evalTyAppPreds ctx.κ t_i).ownNoAddr ci.γt (wit.llbcAnon u) ∗
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_anon u) v_new
            (.ref ρ_d (.slice elemTy_d) .Mut) (.borrowRes ℓ_w)) }} := by
    iintro ⟨HD', #Hc', Hna', Hov'⟩
    icases (OwnValLoanFrac_borrowRes_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
        (wit.F_anon u) ℓ (.slice elemTy) ρ_d (.slice elemTy_d) (.borrowRes ℓ_w) hpS).mp $$ Hov' with
      ⟨%ℓ₀, %q₀, %⟨hll0, hq0⟩, _, Htok0⟩
    injection hll0 with hℓ₀; subst hℓ₀
    have Hov_back : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
        (wit.F_anon u) v_old τ_i (wit.llbcAnon u) := by
      rw [hll_old_eq]
      iapply (OwnValLoanFrac_borrowRes_sized_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
        (wit.F_anon u) ℓ (.array elemTy len) ρ_i (.array elemTy_i len) (.borrowRes (wit.L ℓ)) huns_arr_f hpS).mpr
      iexists q₀; isplitr; · ipureintro; exact ⟨rfl, hq0⟩
      iexact Htok0
    rw [hcheck_eq]
    ihave Hwp := hDeref_i $$ [Hc' Hna' Hov_back HD']
    · iframe Hc' Hna' Hov_back HD'
    iapply wpi_wand $$ Hwp
    iintro %u_unit ⟨#Hc2, Hna2, Hov2, HD2⟩; cases u_unit
    icases (OwnValLoanFrac_borrowRes_sized_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
        (wit.F_anon u) ℓ (.array elemTy len) ρ_i (.array elemTy_i len) (.borrowRes (wit.L ℓ)) huns_arr_f hpS).mp $$
        (by rw [← hll_old_eq]; exact Hov2) with ⟨%q₂, %⟨_, hq2⟩, Htok2⟩
    isplitl [HD2]; · iexact HD2
    isplitr; · iexact Hc2
    isplitl [Hna2]; · iexact Hna2
    iapply (OwnValLoanFrac_borrowRes_of_wide sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
      (wit.F_anon u) ℓ ℓ_w (.slice elemTy) ρ_d (.slice elemTy_d) p_thin p_wide len
      (ers_refmisc_isUnsized_slice_true hpinWf elemTy_d) hq2 hpS hmeta_in hp_wide_ptr rfl hcan harr_pin_ex)
    iframe Haddr_thin_res Haddr_wide Htok2
  let D_out : IProp GF := iprop(D_deref ∗ concretizesApp ctx.κ t_i (wit.llbcAnon u) mv_op 64 ∗
    (evalTyAppPreds ctx.κ t_i).ownNoAddr ci.γt (wit.llbcAnon u) ∗
    OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_anon u) v_new
      (.ref ρ_d (.slice elemTy_d) .Mut) (.borrowRes ℓ_w))
  let llbcAnon' := fun w => if w = u then LLBCVal.borrowRes ℓ_w else wit.llbcAnon w
  have hwf_next : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnons Ω₁ [v_new]) :=
    ers_inst_swap_pending_stateWF_borrowRes_slice (elemTy' := elemTy) hwf0

    ers_inst_swap_pending_stateWF_borrowRes_slice (elemTy' := elemTy) hwf0
  ihave Hbody_swap := ers_inst_swap_pending_body_borrowRes_slice hpinWf ci.γt ci.γf fr wit extHook
    hstab hwf_next hfind ht hread hlen_es (τ_new' := .ref ρ_d (.slice elemTy_d) .Mut)
    (t_new' := TyApp.ofPoly ctx.κ tgtPty) (fun w hne => by simp [llbcAnon', hne]) (by simp [llbcAnon']) $$ Hbody_re
  icases Hbody_swap with ⟨%wit', %⟨hL', hΓ', hΓsb', hS', hτ', ht', hF', hll'⟩, Hbody'⟩
  iexists p_thin.ptr.thin_pointer, pt_in, iprop(D_out ∗ CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω₁ [v_new] env₁ wit' extHook ∗
    NaPool ci.γt (↑unsyncN) ∗ extPin.pinInv)
  isplitr
  · ipureintro
    refine ⟨hmv_eq', hty_op_eq, hcan, ?_⟩
    iintro ⟨HD_o, Hbody_o, Hpool_o, Hext_o⟩
    iapply wpi_wand $$ (hDeref_new $$ HD_o)
    iintro %u_unit HD_o'; cases u_unit; iframe HD_o' Hbody_o Hpool_o Hext_o
  isplitr; · iexact Hpv_wide
  isplitl [HD_i Hna_i Hov_dest Hbody' Hpool Hext]
  · isplitl [HD_i Hna_i Hov_dest]; · dsimp only [D_out]; iframe HD_i Hc_i Hna_i Hov_dest
    iframe Hbody' Hpool Hext
  iintro ⟨#Hpv_w, ⟨⟨HD_o, #Hc_o, Hna_o, Hov_o⟩, Hbody_o, Hpool_o, Hext_o⟩⟩
  have hll_u' : wit'.llbcAnon u = .borrowRes ℓ_w := by rw [hll']; simp [llbcAnon']
  have hnl_new : v_new.hasLoans = false := by simp [v_new, SymVal.hasLoans]
  have hc_τd : SymTyAppCompat sc.env (.ref ρ_d (.slice elemTy_d) .Mut) (TyApp.ofPoly ctx.κ tgtPty) := hc_dest
  have Hconc_na := (ers_refmisc_concretizesApp_ref_intro hwf hc_τd hr_dest hmty_dest (γt := ci.γt)) $$ Haddr_wide Hpv_w
  icases Hconc_na with ⟨#Hc_new, Hna_new⟩
  let D_pend : IProp GF := iprop(D_o ∗ concretizesApp ctx.κ t_i (wit.llbcAnon u) mv_op 64 ∗
    (evalTyAppPreds ctx.κ t_i).ownNoAddr ci.γt (wit.llbcAnon u))
  have hDeref_pend : iprop(concretizesApp ctx.κ (TyApp.ofPoly ctx.κ tgtPty) (.borrowRes ℓ_w) (.Ptr p_wide.ptr) 64 ∗
        (evalTyAppPreds ctx.κ (TyApp.ofPoly ctx.κ tgtPty)).ownNoAddr ci.γt (.borrowRes ℓ_w) ∗
        OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S ci.γt (wit'.F_anon u) v_new
          (.ref ρ_d (.slice elemTy_d) .Mut) (.borrowRes ℓ_w) ∗
        D_pend) ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Ptr p_wide.ptr) rty_dest.ty).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(concretizesApp ctx.κ (TyApp.ofPoly ctx.κ tgtPty) (.borrowRes ℓ_w) (.Ptr p_wide.ptr) 64 ∗
          (evalTyAppPreds ctx.κ (TyApp.ofPoly ctx.κ tgtPty)).ownNoAddr ci.γt (.borrowRes ℓ_w) ∗
          OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S ci.γt (wit'.F_anon u) v_new
            (.ref ρ_d (.slice elemTy_d) .Mut) (.borrowRes ℓ_w) ∗
          D_pend) }} := by
    iintro ⟨#Hc_n, Hna_n, Hov_n, HD_x, #Hc_old, Hna_old⟩
    rw [hmty_dest]
    change WPi (embedLangStep ci.tid (pc.env.checkPtrDerefLang p_wide.ptr pt).run) @> _ ; _ {{ _ }}
    have Hov_o' : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_anon u) v_new
        (.ref ρ_d (.slice elemTy_d) .Mut) (.borrowRes ℓ_w) := by
      rw [← hL', ← hΓ', ← hΓsb', ← hS', ← hF']; exact Hov_n
    ihave Hwp := hDeref_new $$ [HD_x Hna_old Hov_o']
    · iframe HD_x Hc_old Hna_old Hov_o'
    iapply wpi_wand $$ Hwp
    iintro %u_unit ⟨HD2, #Hc2, Hna2, Hov2⟩; cases u_unit
    have Hov_n' : OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S ci.γt (wit'.F_anon u) v_new
        (.ref ρ_d (.slice elemTy_d) .Mut) (.borrowRes ℓ_w) := by
      rw [hL', hΓ', hΓsb', hS', hF']; exact Hov2
    isplitr; · iexact Hc_n
    isplitl [Hna_n]; · iexact Hna_n
    isplitl [Hov_n']; · iexact Hov_n'
    dsimp only [D_pend]; iframe HD2 Hc2 Hna2
  have Hov_o_fin : OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S ci.γt (wit'.F_anon u) v_new
      (.ref ρ_d (.slice elemTy_d) .Mut) (.borrowRes ℓ_w) := by
    rw [hL', hΓ', hΓsb', hS', hF']; exact Hov_o
  ihave Hone := ers_refmisc_mkPendingRuntimeOne hwf hbase hτ' ht' hll_u' hc_τd htr_dest hnc_dest
    hr_dest hsz_dest hwf_dest hnl_new (by simp) (by simp [LLBCVal.hasOuterLoan])
    (by simp [LLBCVal.hasNoBot]) (by simp [LLBCVal.hasNoOuterUnsafeCell])
    (Or.inr (by simp [LLBCVal.hasNoOuterAdt])) (by simp [v_new, boxDerefPtrPlacesInVal])
    (fun _ _ h => by cases h) hDeref_pend $$ Hov_o_fin Hc_new Hna_new (hmty_dest ▸ Hpv_w) [HD_o Hna_o]
  · dsimp only [D_pend]; iframe HD_o Hc_o Hna_o
  have Hpend_new : PendingRuntimeOne sc ci TermPost wit'.L wit'.Γ wit'.Γ_symB wit'.S
      wit'.anonTy? wit'.anonApp? wit'.F_anon wit'.llbcAnon u v_new τ_new (.Ptr p_wide.ptr) (.Ptr pt) := by
    iapply (PendingRuntimeOne_transport_eqUpToRegions ci TermPost wit'.L wit'.Γ wit'.Γ_symB wit'.S
      wit'.anonTy? wit'.anonApp? wit'.F_anon wit'.llbcAnon u v_new _ (.Ptr p_wide.ptr) (.Ptr pt)
      (symTy_eqUpToRegions_symm heq_dest))
    rw [← hmty_dest]; exact Hone
  unfold CharonSimInvPending CharonStateInterpPending
  dsimp only
  rw [show [(v_new, τ_new, .Ptr p_wide.ptr, .Ptr pt)].map Prod.fst = [v_new] from rfl]
  isplitr; · ipureintro; exact hNoUb
  isplitr [Hpool_o Hext_o]
  · iexists wit'
    isplitl [Hbody_o]; · iexact Hbody_o
    dsimp only [PendingRuntimeMatch]
    isplitl [Hpend_new]; · iexact Hpend_new
    itrivial
  iframe Hpool_o Hext_o

end ArrayUnsizeRepackMisc

/-! ## Section 3: `BoxDerefTransmute`, `Discriminant`, & `Len` Slice (`#25`, `#30`, `#32`, `#34`) -/

section FocusFieldsMisc

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

theorem ers_inst_boxDerefTransmute_focus_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    {hwf : CharonFunStaticWf sc ctx} {hbase : CharonEvalStaticWf sc ctx}
    (hpinWf : CharonPlaceStepPinFocusWf sc ctx hwf hbase)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (kind : CastKind) (op : MiniRust.LLBC.Operand) (boxPl : MiniRust.LLBC.Place)
    (boxSp : SymPlace) (innerTy : SymTy) (rk : RefKind) (h_box : SymHole) (inner : SymVal)
    (destTy : MiniRust.LLBC.Ty) (tgt : PolyTyId) (innerExpr : PolyValueExpr)
    (targetTy : Ty) (mInner : ValueExpr)
    (hstab : CharonExtPinExprStable sc extHook)
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.UnaryOp (.Cast kind) op) destTy = true)
    (hkind : kind = .Other "BoxDerefTransmute" ∨ ∃ t, kind = .Transmute t ∧
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel t 0).map (·.substRegion RegionVar.normalizeSig) =
        some (.rawPtr innerTy rk))
    (hbox : extractBoxPlaceAndTy? krate sc.ctx.aliasFuel op = some (boxPl, boxSp, innerTy))
    (hplWf : checkPlaceAstWf krate fd sc.ctx.aliasFuel boxPl = true)
    (hbnd : PlaceBoundsOk Ω boxSp) (hres : ResolvePlace Ω boxSp h_box)
    (hrd : h_box.read? Ω = some (.box inner))
    (hlval : RvalueLowers ctx.krate ctx.ptrSize pc.bundle (.UnaryOp (.Cast kind) op) destTy
      (.UnOp (.Cast (.Transmute tgt)) innerExpr))
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.rawPtr innerTy rk))
    (htgt : resolvePolyTy? T pc.bundle ctx.κ.monoEnv tgt = .ok targetTy)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv innerExpr mInner) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ⊢@{IProp GF}
      ∃ (old_ty : Ty) (v_in : MrValue) (oldAl newAl : Align) (sz : Size) (bytes : AbstractBytes T)
        (raw_val : MrValue) (D : IProp GF),
        ⌜old_ty.layout T = .ret (.Sized sz oldAl) ∧
          targetTy.layout T = .ret (.Sized sz newAl) ∧
          old_ty.encode T v_in = .ret bytes ∧
          OptionT.run (targetTy.decode T bytes) = .ret (some raw_val) ∧
          (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang raw_val targetTy).run) @>
            langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
        val_valid T pc.env raw_val targetTy ∗
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          ⊤ ci.entryMask ci.entryMask
          { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
          mInner (fun v' ty' => iprop(⌜v' = v_in ∧ ty' = old_ty⌝ ∗ D)) ∗
        (val_valid T pc.env raw_val targetTy ∗ D -∗
          CharonSimInvPending sc ci TermPost extPin fr Ω
            [(.boxDerefPtr boxSp innerTy, .rawPtr innerTy rk, raw_val, targetTy)] env_exec extHook) :=
  hpinWf.boxDerefTransmute_focus_read fr Ω env_exec kind op boxPl boxSp innerTy rk h_box inner
    destTy tgt innerExpr targetTy mInner hstab hrvWf hkind hbox hplWf hbnd hres hrd hlval hdest htgt hvi

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_refmisc_bringInBounds_of_canRepresent (it : IntType) (n : Int)
    (h : it.canRepresent n = true) : it.bringInBounds n = n := by
  have h1 : SpecInt.inBounds n it.signed it.size = true := h
  simp only [SpecInt.inBounds, Bool.and_eq_true, beq_iff_eq] at h1
  exact h1.2.symm

theorem ers_inst_discriminantConcrete_focus_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx) (hbase : CharonEvalStaticWf sc ctx)
    (hpinWf : CharonPlaceStepPinFocusWf sc ctx hwf hbase)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {ptId : PolyTyId} {variants : SpecMap Int Variant} {dt : IntType} {d_m : Discriminator}
    {sz : Size} {al : Align}
    (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : Ty)
    (t : SymReadTarget) (tyId : TypeDeclId) (vid : VariantId) (disc : Int)
    (fs : List SymVal) (adtTy : SymTy) (it : IntegerTy)
    (a_d : sc.ctx.carrier (.scalar (.Integer it)))
    (destTy : MiniRust.LLBC.Ty) (isBare : Bool)
    (hstab : CharonExtPinExprStable sc extHook)
    (hplWf : checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.Discriminant pl) destTy = true)
    (hnotBare : isBare = true → ∀ it_d, destTy ≠ .Scalar (.Integer it_d))
    (hbnd : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlaceRead Ω₁ sp t)
    (hread : ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t (.variant tyId vid disc fs) adtTy)
    (hint : intToIntegerCarrier? sc.ctx it disc = some a_d)
    (htyl : TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty ptId)
    (hres_enum : resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok (.Enum variants dt d_m sz al))
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer it)))
    (hdestCompat : ∀ τ_dest, (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map
      (·.substRegion RegionVar.normalizeSig) = some τ_dest → ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest) :
    SymPlaceFocusRel hbase fr Ω₁ pl sp p_sub subTy -∗
    CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗
    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      (iprop(∃ (dq : DFrac) (d : Int) (data : MrValue),
        ⌜subTy = .Enum variants dt d_m sz al ∧
          (Ty.Enum variants dt d_m sz al).Wf T pc.env.prog ∧
          SpecInt.inBounds sz.bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          (isBare = true → dt = integerTyToMini 8 it) ∧
          (if isBare then d else (integerTyToMini 8 it).bringInBounds d) = disc⌝ ∗
        live_place_pts T pc.env p_sub dq (.Variant d data) (.Enum variants dt d_m sz al) ∗
        live_place_inbounds T p_sub sz ∗
        (live_place_pts T pc.env p_sub dq (.Variant d data) (.Enum variants dt d_m sz al) -∗
          LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
            (CharonSimInvPending sc ci TermPost extPin fr Ω₁
              [(.int it disc, .scalar (.Integer it),
                .Int (if isBare then d else (integerTyToMini 8 it).bringInBounds d),
                .Int (integerTyToMini 8 it))] env₁ extHook ∗
              val_valid T pc.env
                (.Int (if isBare then d else (integerTyToMini 8 it).bringInBounds d))
                (.Int (integerTyToMini 8 it)))))) := by
  by_cases hbare : isBare = true
  · exact False.elim (ers_inst_discriminant_not_isBare_of_wf hrvWf hdest (hnotBare hbare))
  · obtain rfl : isBare = false := Bool.eq_false_iff.mpr hbare
    have hrep := (ers_intToIntegerCarrier_canRepresent_rel hwf.base.hPtrBytes8 sc hint).1
    rw [← ers_integerTyToMini_eq it] at hrep
    have hbring : (integerTyToMini 8 it).bringInBounds disc = disc :=
      ers_refmisc_bringInBounds_of_canRepresent (integerTyToMini 8 it) disc hrep
    iintro ⟨%hmatch, #Hpin⟩ Hsim
    rw [← hpinWf.hpin_eq] at Hpin
    ihave Hupd := hpinWf.placeStepPin_enum_variant_acc fr Ω₁ env₁ pl sp p_sub subTy t
      (.variant tyId vid disc fs) adtTy hplWf hmatch hbnd hres hread htyl hres_enum $$ Hpin Hsim
    iapply LUpd_mono $$ Hupd
    iintro ⟨%dq, %d, %data, %hp, Hpts, #Hinb, Hclose⟩
    have hd_eq : d = disc := hp.2.2.2.2.2.1 tyId vid disc fs rfl
    have hbr_d : (integerTyToMini 8 it).bringInBounds d = disc := by rw [hd_eq, hbring]
    iexists dq, d, data
    isplitr
    · ipureintro
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, (fun h => by cases h), by simpa using hbr_d⟩
    isplitl [Hpts]; · iexact Hpts
    isplitr; · iexact Hinb
    iintro Hpts'
    ihave Hsim_up := Hclose $$ Hpts'
    iapply LUpd_mono $$ Hsim_up
    iintro Hsim'
    ihave #Hvv := ers_intToIntegerCarrier_val_valid hwf.base.hPtrBytes8 sc hint
    have Hpend := ers_inst_scalarIntPush_repack_p2 hwf hbase fr Ω₁ env₁ it disc a_d hstab hdest hdestCompat hint $$ Hsim' Hvv
    simp only [Bool.false_eq_true, ↓reduceIte, hbr_d, ers_integerTyToMini_eq it]
    isplitl [Hpend]; · iexact Hpend
    iexact Hvv

theorem ers_inst_discriminantSym_focus_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx) (hbase : CharonEvalStaticWf sc ctx)
    (hpinWf : CharonPlaceStepPinFocusWf sc ctx hwf hbase)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {ptId : PolyTyId} {variants : SpecMap Int Variant} {dt : IntType} {d_m : Discriminator}
    {sz : Size} {al : Align} {payload : (fieldTys : List SymTy) × rightProdType (fieldTys.map sc.ctx.carrier)}
    (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : Ty)
    (t : SymReadTarget) (v : SymVal) (σ : SymId) (id : TypeDeclId)
    (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (it : IntegerTy) (σ_d : SymId)
    (a_enum : sc.ctx.carrier (.adt id rs ts cs trs)) (vid : VariantId) (disc : Int)
    (a_d : sc.ctx.carrier (.scalar (.Integer it)))
    (destTy : MiniRust.LLBC.Ty) (isBare : Bool)
    (hstab : CharonExtPinExprStable sc extHook)
    (hplWf : checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.Discriminant pl) destTy = true)
    (hnotBare : isBare = true → ∀ it_d, destTy ≠ .Scalar (.Integer it_d))
    (hbnd : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlaceRead Ω₁ sp t)
    (hread : ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t v (.adt id rs ts cs trs))
    (hvar_sym : v = .sym σ (.adt id rs ts cs trs) ∨ v = .symB σ (.adt id rs ts cs trs))
    (hfresh : Ω₁.SymFresh σ_d)
    (heval : env₁.vals σ (.adt id rs ts cs trs) = some a_enum)
    (hunpack : sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_enum = some (vid, disc, payload))
    (hint : intToIntegerCarrier? sc.ctx it disc = some a_d)
    (htyl : TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty ptId)
    (hres_enum : resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok (.Enum variants dt d_m sz al))
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer it)))
    (hdestCompat : ∀ τ_dest, (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map
      (·.substRegion RegionVar.normalizeSig) = some τ_dest → ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest) :
    SymPlaceFocusRel hbase fr Ω₁ pl sp p_sub subTy -∗
    CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗
    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      (iprop(∃ (dq : DFrac) (d : Int) (data : MrValue),
        ⌜subTy = .Enum variants dt d_m sz al ∧
          (Ty.Enum variants dt d_m sz al).Wf T pc.env.prog ∧
          SpecInt.inBounds sz.bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          (isBare = true → dt = integerTyToMini 8 it) ∧
          (if isBare then d else (integerTyToMini 8 it).bringInBounds d) = disc ∧
          CharonEvalScalarRel sc (.Integer it) a_d
            (.Int (if isBare then d else (integerTyToMini 8 it).bringInBounds d))
            (.Int (integerTyToMini 8 it))⌝ ∗
        live_place_pts T pc.env p_sub dq (.Variant d data) (.Enum variants dt d_m sz al) ∗
        live_place_inbounds T p_sub sz ∗
        (live_place_pts T pc.env p_sub dq (.Variant d data) (.Enum variants dt d_m sz al) -∗
          LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
            (CharonSimInvPending sc ci TermPost extPin fr Ω₁
              [(.sym σ_d (.scalar (.Integer it)), .scalar (.Integer it),
                .Int (if isBare then d else (integerTyToMini 8 it).bringInBounds d),
                .Int (integerTyToMini 8 it))]
              (env₁.insertVal σ_d (.scalar (.Integer it)) a_d) extHook ∗
              val_valid T pc.env
                (.Int (if isBare then d else (integerTyToMini 8 it).bringInBounds d))
                (.Int (integerTyToMini 8 it)))))) := by
  by_cases hbare : isBare = true
  · exact False.elim (ers_inst_discriminant_not_isBare_of_wf hrvWf hdest (hnotBare hbare))
  · obtain rfl : isBare = false := Bool.eq_false_iff.mpr hbare
    obtain ⟨hrep, hrel⟩ := ers_intToIntegerCarrier_canRepresent_rel hwf.base.hPtrBytes8 sc hint
    rw [← ers_integerTyToMini_eq it] at hrep hrel
    have hbring : (integerTyToMini 8 it).bringInBounds disc = disc :=
      ers_refmisc_bringInBounds_of_canRepresent (integerTyToMini 8 it) disc hrep
    rcases hdest with ⟨τ_dest, hmap_d, heq_d⟩
    obtain rfl := symTy_eqUpToRegions_scalar_right heq_d
    obtain ⟨t_out, hcomp_out⟩ := hdestCompat (.scalar (.Integer it)) hmap_d
    obtain ⟨rty_out, htr_out, hnc_out, hres_out, hwf_ty_out⟩ := hwf.exprWf.compat_resolves_wf _ _ hcomp_out
    obtain ⟨H_out, hresH, a_hi, v_llbc, hbr, hne_bot, hne_box, hv_int, _, HownRel, hsc_prop⟩ :=
      ers_inst_scalar_hi_of_rel sc ctx hwf (.Integer it) a_d (.Int disc) (.Int (integerTyToMini 8 it)) hrel ci.γt
    obtain ⟨Hconc_na, hty_out_eq⟩ := hsc_prop t_out rty_out hcomp_out hres_out
    obtain ⟨hsz_out, _⟩ := ers_inst_scalar_sized_and_check hwf ci TermPost (.Integer it) a_d
      (.Int disc) (.Int (integerTyToMini 8 it)) hrel t_out rty_out hcomp_out hres_out hty_out_eq (v_llbc := v_llbc)
    have hv_llbc_eq : v_llbc = .int disc := hv_int it disc rfl rfl
    subst hv_llbc_eq
    have hnoSafe : rty_out.ty.hasNoSafePtrs = true := by
      rw [hty_out_eq]; simp [Ty.hasNoSafePtrs]
    iintro ⟨%hmatch, #Hpin⟩ Hsim
    rw [← hpinWf.hpin_eq] at Hpin
    ihave Hupd := hpinWf.placeStepPin_enum_variant_acc fr Ω₁ env₁ pl sp p_sub subTy t v
      (.adt id rs ts cs trs) hplWf hmatch hbnd hres hread htyl hres_enum $$ Hpin Hsim
    iapply LUpd_mono $$ Hupd
    iintro ⟨%dq, %d, %data, %hp, Hpts, #Hinb, Hclose⟩
    have hd_eq : d = disc := hp.2.2.2.2.2.2 σ id rs ts cs trs a_enum vid disc payload rfl hvar_sym heval hunpack
    have hbr_d : (integerTyToMini 8 it).bringInBounds d = disc := by rw [hd_eq, hbring]
    iexists dq, d, data
    isplitr
    · ipureintro
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, (fun h => by cases h),
        by simpa using hbr_d, by simpa using hrel⟩
    isplitl [Hpts]; · iexact Hpts
    isplitr; · iexact Hinb
    iintro Hpts'
    ihave Hsim_up := Hclose $$ Hpts'
    iapply LUpd_mono $$ Hsim_up
    iintro ⟨%hNoUb, Hstate, Hpool, Hext⟩
    refine (CharonStateInterp_elim fun wit₀ => ?_) $$ Hstate Hpool Hext
    iintro Hbody₀ Hpool Hext
    ihave #HownRel_0 := HownRel $$ []
    ihave ⟨#Hc_out, Hna_out⟩ := Hconc_na $$ []
    ihave #Hvv := ers_intToIntegerCarrier_val_valid hwf.base.hPtrBytes8 sc hint
    have Hpush := hbase.insertFreshSym_push_modeB_p2 ci.γt ci.γf fr Ω₁ [] env₁ wit₀ extHook σ_d
      (.scalar (.Integer it)) a_d hresH a_hi t_out (.int disc) hstab hfresh rfl hbr hcomp_out
      (by simp) (fun _ _ h => by cases h) $$ Hbody₀ HownRel_0 Hna_out
    icases Hpush with ⟨%wit₁, %⟨hτ_u, ht_u, hl_u, _⟩, Hbody₁, Hov₁, Hpres₁⟩
    simp only [List.nil_append, pushPendingAnons_nil] at Hbody₁ Hov₁ hτ_u ht_u hl_u
    have Hpend_fin := CharonSimInvPending_snoc_noSafePtrs hbase hNoUb wit₀ wit₁ rfl Hpres₁
      hτ_u ht_u hl_u hcomp_out htr_out hnc_out hres_out hsz_out hwf_ty_out hnoSafe rfl
      (by simp) (by simp [LLBCVal.hasOuterLoan]) (by simp [LLBCVal.hasNoBot])
      (by simp [LLBCVal.hasNoOuterUnsafeCell]) (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))
      (fun _ _ h => by cases h) (pending := [])
      $$ Hbody₁ (by unfold PendingRuntimeMatch; itrivial) Hov₁ Hc_out Hna_out (hty_out_eq ▸ Hvv) Hpool Hext
    simp only [Bool.false_eq_true, ↓reduceIte, hbr_d, List.nil_append, hty_out_eq] at Hpend_fin ⊢
    isplitl [Hpend_fin]; · iexact Hpend_fin
    iexact Hvv

theorem ers_inst_lenSlice_focus_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx) (hbase : CharonEvalStaticWf sc ctx)
    (hpinWf : CharonPlaceStepPinFocusWf sc ctx hwf hbase)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {ptrTy innerPtId : PolyTyId} {destTy : MiniRust.LLBC.Ty}
    (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Place) (sp : SymPlace) (p_sl : MrPlace) (subTy : Ty)
    (t : SymReadTarget) (v : SymVal)
    (elemTy : SymTy) (σ_len : SymId) (a_sl : sc.ctx.carrier (.slice elemTy))
    (mk : PointerMetaKind)
    (hstab : CharonExtPinExprStable sc extHook)
    (hplWf : checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer (.Unsigned .Usize))))
    (hdestCompat : ∀ τ_dest, (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map
      (·.substRegion RegionVar.normalizeSig) = some τ_dest → ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (hbnd : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlaceRead Ω₁ sp t)
    (hread : ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t v (.slice elemTy))
    (hfresh : Ω₁.SymFresh σ_len)
    (hev : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v (.slice elemTy) a_sl)
    (hptr : pc.bundle.polyTypes[ptrTy]? = some (.RawPtr innerPtId))
    (htyl : TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty innerPtId)
    (hres_ptr : resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptrTy = .ok (.Ptr (.Raw mk))) :
    let xs : List (sc.ctx.carrier elemTy) := cast (sc.ctx.carrier_slice elemTy) a_sl
    SymPlaceFocusRel hbase fr Ω₁ pl sp p_sl subTy -∗
    CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗
    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      (iprop(∃ (a_len : sc.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))),
        ⌜mk = .ElementCount ∧
          SpecInt.inBounds p_sl.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          p_sl.ptr.metadata = some (.ElementCount (Int.ofNat xs.length)) ∧
          (IntType.usizeTy T).canRepresent (Int.ofNat xs.length) = true ∧
          natToUsizeCarrier? sc.ctx xs.length = some a_len ∧
          CharonEvalScalarRel sc (.Integer (.Unsigned .Usize)) a_len
            (.Int (Int.ofNat xs.length)) (.Int (IntType.usizeTy T))⌝ ∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(.sym σ_len (.scalar (.Integer (.Unsigned .Usize))),
            .scalar (.Integer (.Unsigned .Usize)),
            .Int (Int.ofNat xs.length), .Int (IntType.usizeTy T))]
          (env₁.insertVal σ_len (.scalar (.Integer (.Unsigned .Usize))) a_len) extHook ∗
        val_valid T pc.env (.Int (Int.ofNat xs.length)) (.Int (IntType.usizeTy T)))) := by
  intro xs
  rcases hdest with ⟨τ_dest, hmap_d, heq_d⟩
  obtain rfl := symTy_eqUpToRegions_scalar_right heq_d
  obtain ⟨t_out, hcomp_out⟩ := hdestCompat (.scalar (.Integer (.Unsigned .Usize))) hmap_d
  obtain ⟨rty_out, htr_out, hnc_out, hres_out, hwf_ty_out⟩ := hwf.exprWf.compat_resolves_wf _ _ hcomp_out
  iintro ⟨%hmatch, #Hpin⟩ Hsim
  rw [← hpinWf.hpin_eq] at Hpin
  ihave Hupd := hpinWf.placeStepPin_slice_meta_valid fr Ω₁ env₁ pl sp p_sl subTy t v elemTy a_sl mk
    hplWf hmatch hbnd hres hread hev hptr htyl hres_ptr $$ Hpin Hsim
  iapply LUpd_mono $$ Hupd
  iintro ⟨%⟨hmk, hinb, hmeta, hcan⟩, Hsim'⟩
  have hlt : xs.length < 2 ^ 64 := by
    have hcan64 : _root_.Aeneas.Std.UScalar.canRepresent 64 .Usize (Int.ofNat xs.length) = true := by
      have hp8 : 0 < 8 := by decide
      rw [_root_.Aeneas.Std.UIntTy.canRepresent_eq_toMiniTy hp8 .Usize (Int.ofNat xs.length)]
      simpa [ers_integerTyToMini_eq (.Unsigned .Usize), IntType.usizeTy, hwf.base.hPtrBytes8] using hcan
    rw [_root_.Aeneas.Std.UScalar.canRepresent_iff_lt] at hcan64
    rw [← _root_.Aeneas.Std.int_ofNat_two_pow] at hcan64
    exact Int.ofNat_lt.mp hcan64.2
  let u_len : _root_.Aeneas.Std.UScalar 64 .Usize := ⟨⟨xs.length, hlt⟩⟩
  let a_len : sc.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) := cast (sc.ctx.carrier_uint .Usize).symm u_len
  have hu_ofNat : _root_.Aeneas.Std.UScalar.ofNat? 64 .Usize xs.length = some u_len := by
    simp [_root_.Aeneas.Std.UScalar.ofNat?, hlt, u_len]
  have hnat_eq : natToUsizeCarrier? sc.ctx xs.length = some a_len := by
    simp [natToUsizeCarrier?, hu_ofNat, a_len]
  have hint_len := ers_natToUsizeCarrier?_eq_int hnat_eq
  obtain ⟨_, hrel⟩ := ers_intToIntegerCarrier_canRepresent_rel hwf.base.hPtrBytes8 sc hint_len
  rw [← ers_integerTyToMini_eq (.Unsigned .Usize)] at hrel
  have husize_eq : (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 (.Unsigned .Usize)) = IntType.usizeTy T := by
    simpa [ers_integerTyToMini_eq (.Unsigned .Usize)] using
      congrArg (fun (b : Nat) => ({ signed := .Unsigned, size := Size.fromBytesConst b } : IntType)) hwf.base.hPtrBytes8.symm
  rw [husize_eq] at hrel
  obtain ⟨H_out, hresH, a_hi, v_llbc, hbr, hne_bot, hne_box, hv_int, _, HownRel, hsc_prop⟩ :=
    ers_inst_scalar_hi_of_rel sc ctx hwf (.Integer (.Unsigned .Usize)) a_len (.Int (Int.ofNat xs.length))
      (.Int (IntType.usizeTy T)) hrel ci.γt
  obtain ⟨Hconc_na, hty_out_eq⟩ := hsc_prop t_out rty_out hcomp_out hres_out
  obtain ⟨hsz_out, _⟩ := ers_inst_scalar_sized_and_check hwf ci TermPost (.Integer (.Unsigned .Usize)) a_len
    (.Int (Int.ofNat xs.length)) (.Int (IntType.usizeTy T)) hrel t_out rty_out hcomp_out hres_out hty_out_eq (v_llbc := v_llbc)
  have hv_llbc_eq : v_llbc = .int (Int.ofNat xs.length) := hv_int (.Unsigned .Usize) (Int.ofNat xs.length) rfl rfl
  subst hv_llbc_eq
  have hnoSafe : rty_out.ty.hasNoSafePtrs = true := by
    rw [hty_out_eq]; simp [Ty.hasNoSafePtrs]
  iexists a_len
  isplitr; · ipureintro; exact ⟨hmk, hinb, hmeta, hcan, hnat_eq, hrel⟩
  icases Hsim' with ⟨%hNoUb, Hstate, Hpool, Hext⟩
  refine (CharonStateInterp_elim fun wit₀ => ?_) $$ Hstate Hpool Hext
  iintro Hbody₀ Hpool Hext
  ihave #HownRel_0 := HownRel $$ []
  ihave ⟨#Hc_out, Hna_out⟩ := Hconc_na $$ []
  ihave #Hvv := ers_intToIntegerCarrier_val_valid hwf.base.hPtrBytes8 sc hint_len
  rw [← ers_integerTyToMini_eq (.Unsigned .Usize)] at Hvv
  rw [husize_eq] at Hvv
  have Hpush := hbase.insertFreshSym_push_modeB_p2 ci.γt ci.γf fr Ω₁ [] env₁ wit₀ extHook σ_len
    (.scalar (.Integer (.Unsigned .Usize))) a_len hresH a_hi t_out (.int (Int.ofNat xs.length))
    hstab hfresh rfl hbr hcomp_out (by simp) (fun _ _ h => by cases h) $$ Hbody₀ HownRel_0 Hna_out
  icases Hpush with ⟨%wit₁, %⟨hτ_u, ht_u, hl_u, _⟩, Hbody₁, Hov₁, Hpres₁⟩
  simp only [List.nil_append, pushPendingAnons_nil] at Hbody₁ Hov₁ hτ_u ht_u hl_u
  have Hpend_fin := CharonSimInvPending_snoc_noSafePtrs hbase hNoUb wit₀ wit₁ rfl Hpres₁
    hτ_u ht_u hl_u hcomp_out htr_out hnc_out hres_out hsz_out hwf_ty_out hnoSafe rfl
    (by simp) (by simp [LLBCVal.hasOuterLoan]) (by simp [LLBCVal.hasNoBot])
    (by simp [LLBCVal.hasNoOuterUnsafeCell]) (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))
    (fun _ _ h => by cases h) (pending := [])
    $$ Hbody₁ (by unfold PendingRuntimeMatch; itrivial) Hov₁ Hc_out Hna_out (hty_out_eq ▸ Hvv) Hpool Hext
  simp only [List.nil_append, hty_out_eq] at Hpend_fin ⊢
  isplitl [Hpend_fin]; · iexact Hpend_fin
  iexact Hvv

end FocusFieldsMisc

/-! ## Section 4: Silent Kernel Sanity Canaries (`0` Banned Tokens) -/

section RefMiscCanaries

private example {ρ : RegionVar} {inner : SymTy} {rk : RefKind} {τ' : SymTy}
    (h : (SymTy.ref ρ inner rk).eqUpToRegions τ' = true) :
    ∃ ρ' inner', τ' = .ref ρ' inner' rk ∧ inner.eqUpToRegions inner' = true :=
  ers_inst_symTy_eqUpToRegions_ref_right h

private example {elemTy : SymTy} {τ' : SymTy}
    (h : (SymTy.slice elemTy).eqUpToRegions τ' = true) :
    ∃ elemTy', τ' = .slice elemTy' ∧ elemTy.eqUpToRegions elemTy' = true :=
  ers_inst_symTy_eqUpToRegions_slice_right h

private example (it : IntType) (n : Int) (h : it.canRepresent n = true) :
    it.bringInBounds n = n :=
  ers_refmisc_bringInBounds_of_canRepresent it n h

end RefMiscCanaries

end Aeneas.IrisWP