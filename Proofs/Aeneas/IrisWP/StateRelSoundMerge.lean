/-
  Phase-2 Soundness for Abstraction Management `StateRelStepWithEnv` Steps
  (`Aeneas.IrisWP.StateRelSoundMerge`, Milestone `M54`).

  Companion to `Proofs.Aeneas.IrisWP.StateRelSoundMergeCore` & `OwnStateMerge`:
  1. **Unconditional Phase-2 Rules (`Section 1`)**:
     - `StateRelSound_pushEmptyAbs_p2`
     - `StateRelSound_absPerm_p2` (with `sm_callShrBag_absPerm`)
     - `StateRelSound_absEndDupSharedBorrow_p2` (with `sm_callShrBag_dupSharedBorrow`)
     - `StateRelSound_clearAbs_p2`
     All synced to 20-conjunct `CharonStateInterpBody` (`ExtRootLoanMapInj`, `sc.sglobSig`,
     `OwnAnonPolyVals`, `AnonMutPayloads` + `wit.llbcAnon`, `CallShrWandsBag` + `fAbsFreeCoherent` +
     `symBFreeCoherent`, `wit.Γ_symB_free` + `wit.F_abs_free`, `wit.shrReqsNil`, `hqRet`,
     `localShrSide`, `absShrSide`, and 4-tuple `Qp` `extShrRetired`).
  2. **DAG Merge Rules (`Section 2`)**:
     - `StateRelSound_mergeAbs_p2`
     - `StateRelSound_mergeParentChild_p2`
     Composed directly via `CharonStateInterp_merge{Abs,ParentChild}_withExtPin` (`OwnStateMerge`)
     + two-bucket `(p_loc, r_abs ++ r_ext)` cancelled-token reconciliation (`0` `∀ wit` hypotheses).
  3. **Uniform `LUpd1` Leaf Wrappers (`Section 3`)** matching `StateRelLeafHandlers`.
-/
import Proofs.Aeneas.IrisWP.StateRelSoundMergeCore
import Proofs.Aeneas.IrisWP.OwnStateMerge
import Proofs.Aeneas.Sym.StateWF.StateRelWF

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

/-! ## Section 1: Unconditional Phase-2 Rules (`pushEmptyAbs`, `absPerm`, `absEndDupSharedBorrow`, `clearAbs`) -/

section UnconditionalPhase2Merge

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Phase-2 unconditional soundness of `.pushEmptyAbs aid regions` with `extPin₁ → extPin₂`. -/
theorem StateRelSound_pushEmptyAbs_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {aid : AbsId} {regions : List RegionVar}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.pushEmptyAbs aid regions)
      (Ω.pushAbs { id := aid, regions }))
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extShrRetired,
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
      extPin₂ (Ω.pushAbs { id := aid, regions }) L S slotRes U edges ectx
        (fun id => if id == aid then [] else F_abs id) shrReqs extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
      NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr (Ω.pushAbs { id := aid, regions }) env' extPin₂ ∗
      Ψ env' := by
  cases hstep with
  | pushEmptyAbs hfresh hnoEr =>
    let A : RegionAbs := { id := aid, regions }
    iintro Hint Hpool Hwp
    irevert Hwp; rw [Aeneas.ITree.wpWith_pure]; iintro Hwp
    imod Hwp with Hψ
    icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hint with ⟨%wit, Hbody⟩
    iunfold CharonStateInterpBody at Hbody
    icases Hbody with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
      #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    have hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.pushAbs A) := hwf.stateRelStep (.pushEmptyAbs hfresh hnoEr)
    iunfold InterpAbsDag at Hdag
    icases Hdag with ⟨%⟨hwf_c, hwf_e, hEnv, hcoh0, hmut0, hsr0, hfr0, hio0, hwu0, hru0⟩, HdagL⟩
    have hclr := hwf_c.fresh_isClearedAt A.id hfresh
    have hdag_repack : ([∗list] B ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB
          wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges B (wit.F_abs B.id)) ⊢@{IProp GF}
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec := by
      iintro Hl; unfold InterpAbsDag; isplitr; { ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh0, hmut0, hsr0, hfr0, hio0, hwu0, hru0⟩ }; iexact Hl
    ihave Hdag0 := hdag_repack $$ HdagL
    have hcoh_p' : ProjSlotTyCoherent (Ω.pushAbs A) := fun σ r τ₁ τ₂ h1 h2 => by
      have hsub : ∀ τ, SymStateProjTyAt (Ω.pushAbs A) σ r τ → SymStateProjTyAt Ω σ r τ := fun τ hp => by
        rcases hp with ⟨B, hB, e, he, hm⟩ | ⟨hb, hreg⟩
        · rcases List.mem_append.mp hB with hB0 | hB1; exact Or.inl ⟨B, hB0, e, he, hm⟩; rw [List.mem_singleton.mp hB1] at he; cases he
        · refine Or.inr ⟨?_, hreg⟩; rcases hb with h | h | ⟨B, hB, e, he, hsub⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · rcases List.mem_append.mp hB with hB0 | hB1; exact Or.inr (Or.inr ⟨B, hB0, e, he, hsub⟩); rw [List.mem_singleton.mp hB1] at he; cases he
      exact hcoh0 σ r τ₁ τ₂ (hsub τ₁ h1) (hsub τ₂ h2)
    have hmut_p' : MutLoanSlotTyCoherent sc.env wit.L wit.U (Ω.pushAbs A) := fun B hB e he ℓ v heq hv => by
      rcases List.mem_append.mp hB with hB0 | hB1
      · obtain ⟨τ₂, hpt, hcomp_m, hwf_sl, hmatch⟩ := hmut0 B hB0 e he ℓ v heq hv
        refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty ?_⟩
        · unfold loanMutEraseTyCompat at hcomp_m ⊢; simp only [Bool.and_eq_true, List.all_eq_true, SymState.pushAbs] at hcomp_m ⊢
          refine ⟨hcomp_m.1, fun C hC => ?_⟩; rcases List.mem_append.mp hC with hC0 | hC1; exact hcomp_m.2 C hC0; rw [List.mem_singleton.mp hC1]; simp [A]
        · rcases hty with h1 | h2 | ⟨C, hC, e', he', hsub⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · rcases List.mem_append.mp hC with hC0 | hC1; exact Or.inr (Or.inr ⟨C, hC0, e', he', hsub⟩); rw [List.mem_singleton.mp hC1] at he'; cases he'
      · rw [List.mem_singleton.mp hB1] at he; cases he
    have hloans_sub : ∀ ℓ ∈ (Ω.pushAbs A).allLoans, ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
      rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
      rcases hℓ with h1 | h2 | h3 | ⟨B, hB, hc⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · rcases List.mem_append.mp hB with hB0 | hB1; exact Or.inr (Or.inr (Or.inr ⟨B, hB0, hc⟩)); rw [List.mem_singleton.mp hB1] at hc; simp [A, RegionAbs.containsLoan] at hc
    have hsr' := SlotResEraseCoherent.mono_active hloans_sub hsr0
    have hloansA : ∀ ℓ ∈ loansInAbs A, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins := fun _ hℓ => by simp [A, loansInAbs] at hℓ
    have hsb_sub : ∀ σ, (Ω.pushAbs A).containsSymB σ → Ω.containsSymB σ := by
      rintro σ (h | h | ⟨B, hB, hb⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases List.mem_append.mp hB with hB0 | hB1; exact Or.inr (Or.inr ⟨B, hB0, hb⟩); rw [List.mem_singleton.mp hB1] at hb; simp [A, RegionAbs.containsSymB] at hb
    have hsym_sub : ∀ s ∈ (Ω.pushAbs A).allSyms, s ∈ Ω.allSyms :=
      sm_allSyms_sub_of_loc_an_abs rfl rfl fun B hB s hs => by
        rcases List.mem_append.mp hB with hB0 | hB1; exact ⟨B, hB0, hs⟩; rw [List.mem_singleton.mp hB1] at hs; simp [A, RegionAbs.containsSym] at hs
    have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        (Ω.pushAbs A) wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans :=
      sm_symEnvCoherence_abs_upd rfl rfl rfl rfl hsb_sub
        (fun B hB e he => by
          rcases List.mem_append.mp hB with hB0 | hB1; exact ⟨B, hB0, he⟩
          rw [List.mem_singleton.mp hB1] at he; cases he)
        (fun ℓ aid₀ idx₀ C₀ sn₀ hf0 hr0 => by
          refine os_findLoanShr?_abs_preserve rfl rfl hwf'.partialWF.allUniqueAbs hwf'.partialWF.uniqueLoanDefs hf0 ?_
          simp only [SymReadTarget.read?] at hr0
          cases hfa : Ω.findAbs? aid₀ <;> simp only [hfa] at hr0 <;> try contradiction
          rename_i A₀
          exact ⟨A₀, List.mem_append_left _ (List.mem_of_find?_eq_some hfa), idx₀, C₀, hr0⟩)
        hcoh
    have hsbLeaf' := sm_symBLeafCoherent_abs_upd hsym_sub hsb_sub rfl hsbLeaf
    have hinj' : ExtRootLoanMapInj sc.ext (Ω.pushAbs A) sc.sglob wit.L :=
      ExtRootLoanMapInj.mono hinj (fun _ _ _ h => h)
        (fun ℓ hr => by
          rcases hr with ⟨sh, sn, hr⟩ | ⟨eg, heg, heq, hst⟩ | ⟨sh, ty, hr⟩ | ⟨hex, hbm⟩
          · exact Or.inl ⟨sh, sn, by cases sh <;> simpa using hr⟩
          · exact Or.inr (Or.inl ⟨eg, heg, heq, hst⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨sh, ty, by cases sh <;> simpa using hr⟩))
          · refine Or.inr (Or.inr (Or.inr ⟨hex, ?_⟩))
            rcases hbm with h | h | ⟨B, hB, hb⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · rcases List.mem_append.mp hB with hB0 | hB1; exact Or.inr (Or.inr ⟨B, hB0, hb⟩)
              rw [List.mem_singleton.mp hB1] at hb; simp [A, RegionAbs.containsBorrowMut] at hb)
        (fun ℓ hns => by
          rcases hns with ⟨sh, sn, hr⟩ | ⟨sh, ty, hr⟩ | ⟨hex, hbm⟩
          · exact Or.inl ⟨sh, sn, by cases sh <;> simpa using hr⟩
          · exact Or.inr (Or.inl ⟨sh, ty, by cases sh <;> simpa using hr⟩)
          · refine Or.inr (Or.inr ⟨hex, ?_⟩)
            rcases hbm with h | h | ⟨B, hB, hb⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · rcases List.mem_append.mp hB with hB0 | hB1; exact Or.inr (Or.inr ⟨B, hB0, hb⟩)
              rw [List.mem_singleton.mp hB1] at hb; simp [A, RegionAbs.containsBorrowMut] at hb)
        (fun ℓ ⟨sh, sn, hr⟩ => ⟨sh, sn, by cases sh <;> simpa using hr⟩)
        (fun ℓ ⟨B, hB, sn, hs⟩ => by
          rcases List.mem_append.mp hB with hB0 | hB1; exact ⟨B, hB0, sn, hs⟩
          rw [List.mem_singleton.mp hB1] at hs; cases hs)
    let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A.id then [] else wit.F_abs id
    let F_abs_free' : AbsId → List AbsEntryFrac := fun id => if id == A.id then [] else wit.F_abs_free id
    have hsum_eq : ∀ o L₀ ℓ_p, stateShrFracSumPhys o sc.env.krate (Ω.pushAbs A) wit.Γ_symB L₀ wit.F_loc wit.F_anon F_abs' ℓ_p wit.complSyms =
        stateShrFracSumPhys o sc.env.krate Ω wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := by
      intro o L₀ ℓ_p; unfold stateShrFracSumPhys; dsimp only [SymState.pushAbs]
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hF_rem : (Ω.abs.map fun B => absEntriesShrFracSum o L₀ B.entries (F_abs' B.id) ℓ_p +
          absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p B.entries + absEntriesSymBShrFracSum o wit.Γ_symB L₀ B.entries (F_abs' B.id) ℓ_p) =
          (Ω.abs.map fun B => absEntriesShrFracSum o L₀ B.entries (wit.F_abs B.id) ℓ_p +
          absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p B.entries + absEntriesSymBShrFracSum o wit.Γ_symB L₀ B.entries (wit.F_abs B.id) ℓ_p) := by
        refine List.map_congr_left fun B hB => ?_; simp [F_abs', beq_false_of_ne (fun he => hfresh ⟨B, hB, he⟩)]
      rw [hF_rem]; simp [A, absEntriesShrFracSum, absProjBorrowsShrFracSum, absEntriesSymBShrFracSum]
    have hres_eq : ∀ o L₀ ℓ_p, stateResOnlyFracSum o (Ω.pushAbs A) L₀ wit.F_loc wit.F_anon F_abs' ℓ_p =
        stateResOnlyFracSum o Ω L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p := by
      intro o L₀ ℓ_p; unfold stateResOnlyFracSum; dsimp only [SymState.pushAbs]
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hF_rem : (Ω.abs.map fun B => absEntriesResFracSum o L₀ B.entries (F_abs' B.id) ℓ_p) =
          (Ω.abs.map fun B => absEntriesResFracSum o L₀ B.entries (wit.F_abs B.id) ℓ_p) := by
        refine List.map_congr_left fun B hB => ?_; simp [F_abs', beq_false_of_ne (fun he => hfresh ⟨B, hB, he⟩)]
      rw [hF_rem]; simp [A, absEntriesResFracSum]
    have hshr_iff : ∀ ℓ_r, SymStateContainsBorrowShr (Ω.pushAbs A) ℓ_r ↔ SymStateContainsBorrowShr Ω ℓ_r := fun ℓ_r => by
      constructor <;> rintro (h | h | ⟨B, hB, e, he, hm⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases List.mem_append.mp hB with hB0 | hB1; exact Or.inr (Or.inr ⟨B, hB0, e, he, hm⟩); rw [List.mem_singleton.mp hB1] at he; cases he
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨B, List.mem_append_left _ hB, e, he, hm⟩)
    have hsh_tr : ∀ ℓ_r ℓ_p, RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms →
        RootShrShadowed sc.env.krate wit.S.ownsSnapFn (Ω.pushAbs A) wit.Γ_symB wit.L wit.F_loc wit.F_anon F_abs' ℓ_r ℓ_p wit.complSyms :=
      fun ℓ_r ℓ_p ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩ =>
      ⟨⟨fun x v hx => (hl x v hx).imp id (hshr_iff ℓ_r).mpr, fun u v hu => (ha u v hu).imp id (hshr_iff ℓ_r).mpr,
        fun B hB => by
          rcases List.mem_append.mp hB with hB0 | hB1
          · simpa [F_abs', beq_false_of_ne (fun he => hfresh ⟨B, hB0, he⟩)] using (hab B hB0).imp id (hshr_iff ℓ_r).mpr
          · rw [List.mem_singleton.mp hB1]; exact Or.inl (by simp [A, absProjBorrowsShrFracSum, absEntriesSymBShrFracSum]),
        hcp.imp id (hshr_iff ℓ_r).mpr⟩,
       ⟨fun ℓ_v hne hL => by
          rw [show stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate (Ω.pushAbs A) wit.Γ_symB wit.F_loc wit.F_anon F_abs' ℓ_v wit.complSyms =
            stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms from hsum_eq _ id ℓ_v]
          exact (hs ℓ_v hne hL).imp id (hshr_iff ℓ_r).mpr,
        fun ℓ_v hne hL => by rw [hres_eq _ id ℓ_v]; exact hr ℓ_v hne hL⟩⟩
    icases HshrDag with ⟨%⟨hnd_s, hmem_s, hfr_s⟩, HshrList⟩
    have hshr_nil : wit.shrReqs A.id = [] := wit.shrReqsNil A.id
    ihave HdagA := (OwnAbsDagEntry_empty sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx env_exec wit.edges A [] rfl rfl
        (wit.ectx.outWiresOf_eq_nil_of_isClearedAt hclr) (fun cid hc _ => by rw [hclr.1] at hc; cases hc)
        (by
          have : ∀ e ∈ wit.edges, e.prodId ≠ A.id := fun e he heq => by
            obtain ⟨_, ⟨B, hB, hid⟩, _⟩ := hwf_e e he; exact hfresh ⟨B, hB, hid.trans heq⟩
          simp [edgesExtraOut, List.filter_eq_nil_iff, beq_iff_eq]; exact this)
        (hfr0 A.id hfresh)) $$ []
    have hno_child : ∀ C ∈ Ω.abs, A.id ∉ C.parents := fun C hC hm => by
      obtain ⟨P, hP, hid⟩ := hwf.partialWF.parentsWF.targets_exist C hC A.id hm; exact hfresh ⟨P, hP, hid⟩
    ihave Hd1 := (InterpAbsDag_congr_F_len (F_abs₁ := wit.F_abs) (F_abs₂ := F_abs')
      (fun B hB => by simp [F_abs', beq_false_of_ne (fun he => hfresh ⟨B, hB, he⟩)])).1 $$ Hdag0
    ihave Hdag_fin := InterpAbsDag_pushAbs hfresh rfl hno_child hcoh_p' hmut_p' hsr' hloansA $$ Hd1 [HdagA]
    · simp only [F_abs', beq_self_eq_true, ↓reduceIte]; iexact HdagA
    have hshr_repack : ([∗list] B ∈ Ω.abs, OwnAbsShrEntryEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt (wit.shrReqs B.id) B (wit.F_abs_free B.id)) ⊢@{IProp GF}
        InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt
          (fun id => if id == A.id then [] else wit.shrReqs id) F_abs_free' Ω := by
      iintro Hl; unfold InterpAbsShrDagEager
      have heq_f : (Ω.abs.flatMap fun B => if B.id == A.id then [] else wit.shrReqs B.id) = (Ω.abs.flatMap fun B => wit.shrReqs B.id) := by
        congr 1; refine List.map_congr_left fun B hB => ?_; simp [beq_false_of_ne (fun he => hfresh ⟨B, hB, he⟩)]
      isplitr
      · ipureintro; refine ⟨by rwa [heq_f], fun B hB p hp => hmem_s B hB p (by simpa [beq_false_of_ne (fun he => hfresh ⟨B, hB, he⟩)] using hp),
          fun id hid => by split; exact rfl; exact hfr_s id hid⟩
      · iapply (BigSepL.bigSepL_mono (Φ := fun _ B => OwnAbsShrEntryEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt (wit.shrReqs B.id) B (wit.F_abs_free B.id))
          fun {_} {B} hB => by
            simp [F_abs_free', beq_false_of_ne (fun he => hfresh ⟨B, List.mem_of_getElem? hB, he⟩)]; exact .rfl)
        iexact Hl
    ihave HshrA : OwnAbsShrEntryEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt (wit.shrReqs A.id) A (F_abs_free' A.id) $$ []
    · simp only [hshr_nil, F_abs_free', beq_self_eq_true, ↓reduceIte]
      iapply (sm_ownAbsShrEntryEager_nil sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt A []).2
      iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    ihave Hshr_rem := hshr_repack $$ HshrList
    ihave Hshr_fin := sm_interpAbsShrDagEager_pushAbs hfresh $$ Hshr_rem HshrA
    have hshr_id : (fun id => if id == A.id then ([] : List (LLBC.Loan × Qp)) else wit.shrReqs id) = wit.shrReqs := by
      funext id; rw [wit.shrReqsNil id]; cases id == A.id <;> rfl
    irevert Hshr_fin; rw [hshr_id]; iintro Hshr_fin
    obtain ⟨ledger', hLed, hsn_led, hled_tr⟩ := os_localLedger_transport_full wit.ledger
      (fun e _ => { e with hsum := by rw [hsum_eq]; exact e.hsum, hshadow := hsh_tr e.ℓ_root e.ℓ_phys e.hshadow })
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => h)
    have hqret' : ∀ e ∈ ledger'.entries, e.q_ret.isSome = true := fun e' he' => by
      obtain ⟨e, he, rfl⟩ := hled_tr e' he'; exact hqret e he
    have hlocSide' : wit.localShrSide.Covers ledger' (some wit.callShrBag.addrPins) :=
      LocalShrSidecar.Covers.of_addrPins
        (fun e' he' => by obtain ⟨e, he, rfl⟩ := hled_tr e' he'; exact hlocSide.1 e he)
        hlocSide.2
    obtain ⟨absLedger', hAbs, habs_tr⟩ := wit.absLedger.transport_congr_full
      (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω.pushAbs A)
      (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := F_abs')
      (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms) (cancelledSym₂ := wit.callShrBag.cancelledFracSym)
      (fun _ ⟨B, hB, sn, hs⟩ => by
        rcases List.mem_append.mp hB with hB0 | hB1; exact ⟨B, hB0, sn, hs⟩; rw [List.mem_singleton.mp hB1] at hs; cases hs)
      (fun e _ => e.hL) (fun e _ => e.hS)
      (fun e _ ⟨B, hB, hid, sn, hs⟩ => ⟨B, List.mem_append_left _ hB, hid, sn, hs⟩)
      (fun e _ B hB hid hc q hqt => by
        rcases List.mem_append.mp hB with hB0 | hB1
        · exact e.hq_tot B hB0 hid hc q hqt
        · rw [wit.shrReqsNil e.aid] at hqt; cases hqt)
      (fun e _ => by rw [hsum_eq])
    have habsSide' : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) (some wit.callShrBag.addrPins) :=
      AbsShrSidecar.Covers.of_addrPins (fun p' hp' => by
        simp only [List.mem_map] at hp'; rcases hp' with ⟨e', he', rfl⟩
        obtain ⟨e, he, haid, hr, hp, hpin⟩ := habs_tr e' he'
        obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide.1 (e.aid, e.ℓ_root, e.ℓ_phys, e.pin) (List.mem_map_of_mem he)
        exact ⟨s, hs, s1.trans haid.symm, s2.trans hr.symm, s3.trans hp.symm, s4.trans hpin.symm⟩) habsSide.2
    have hfAbsFree' : CallShrWandsBag.fAbsFreeCoherent (Ω.pushAbs A) F_abs' F_abs_free' wit.callShrBag :=
      sm_fAbsFreeCoherent_pushEmptyAbs hfresh hfAbsFree
    have hwire' : CharonWireCoherent (Ω.pushAbs A) env_exec.innerOrigin wit.ectx :=
      { outerPipeIn_backed := fun C hC x hx => by
          rcases List.mem_append.mp hC with hC0 | hC1
          · obtain ⟨P, hP, hp1, hp2⟩ := hwire.outerPipeIn_backed C hC0 x hx; exact ⟨P, List.mem_append_left _ hP, hp1, hp2⟩
          · rw [List.mem_singleton.mp hC1, hclr.2.2.2.1] at hx; cases hx
        innerIn_backed := fun C hC o r τ hm => by
          rcases List.mem_append.mp hC with hC0 | hC1
          · obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerIn_backed C hC0 o r τ hm; refine ⟨hr1, hr2, ?_⟩
            rcases hdisj with ⟨P, hP, hp⟩ | ⟨M, hM, hmpar, hcM⟩
            · exact Or.inl ⟨P, List.mem_append_left _ hP, hp⟩
            · exact Or.inr ⟨M, List.mem_append_left _ hM, hmpar, hcM⟩
          · rw [List.mem_singleton.mp hC1, hclr.2.1] at hm; cases hm
        innerOut_backed := fun P hP o r τ hm => by
          rcases List.mem_append.mp hP with hP0 | hP1
          · obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerOut_backed P hP0 o r τ hm; refine ⟨hr1, hr2, ?_⟩
            rcases hdisj with ⟨Al, hAl, hrest⟩ | ⟨M, hM, hmpar, hcM⟩
            · exact Or.inl ⟨Al, List.mem_append_left _ hAl, hrest⟩
            · exact Or.inr ⟨M, List.mem_append_left _ hM, hmpar, hcM⟩
          · rw [List.mem_singleton.mp hP1, hclr.2.2.1] at hm; cases hm
        loanMut_origin_ty_compat := fun A₁ hA₁ ℓ₁ ty₁ he₁ A₂ hA₂ ℓ₂ ty₂ he₂ => by
          rcases List.mem_append.mp hA₁ with hA₁0 | hA₁1 <;> rcases List.mem_append.mp hA₂ with hA₂0 | hA₂1
          · exact hwire.loanMut_origin_ty_compat A₁ hA₁0 ℓ₁ ty₁ he₁ A₂ hA₂0 ℓ₂ ty₂ he₂
          · rw [List.mem_singleton.mp hA₂1] at he₂; cases he₂
          · rw [List.mem_singleton.mp hA₁1] at he₁; cases he₁
          · rw [List.mem_singleton.mp hA₁1] at he₁; cases he₁
        borrowMut_origin_inj := fun A₁ hA₁ hc₁ ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ A₂ hA₂ hc₂ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ => by
          rcases List.mem_append.mp hA₁ with hA₁0 | hA₁1 <;> rcases List.mem_append.mp hA₂ with hA₂0 | hA₂1
          · exact hwire.borrowMut_origin_inj A₁ hA₁0 hc₁ ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ A₂ hA₂0 hc₂ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂
          · rw [List.mem_singleton.mp hA₂1] at he₂; cases he₂
          · rw [List.mem_singleton.mp hA₁1] at he₁; cases he₁
          · rw [List.mem_singleton.mp hA₁1] at he₁; cases he₁
        innerOut_unsplit_complete_exact := fun Ao hAo ℓ ty_in he htb r τ hne hcr hgb ⟨P₀, hP₀, hp0, hr0⟩ => by
          rcases List.mem_append.mp hAo with hAo0 | hAo1
          · have hP₀0 : P₀ ∈ Ω.abs := by
              rcases List.mem_append.mp hP₀ with h | h; exact h
              rw [List.mem_singleton.mp h] at hp0; cases hp0
            obtain ⟨Pt, hPt, hp_t, hr_t, hin_t, hex_t⟩ :=
              hwire.innerOut_unsplit_complete_exact Ao hAo0 ℓ ty_in he htb r τ hne hcr hgb ⟨P₀, hP₀0, hp0, hr0⟩
            exact ⟨Pt, List.mem_append_left _ hPt, hp_t, hr_t, hin_t, hex_t⟩
          · rw [List.mem_singleton.mp hAo1] at he; cases he
        innerIn_unreleased_complete_exact := fun P hP hcP ℓ v₀ ty₀ he hpt htb r τ hne hcr hgb ⟨C₀, hC₀, hp0, hr0⟩ => by
          rcases List.mem_append.mp hP with hP0 | hP1
          · have hC₀0 : C₀ ∈ Ω.abs := by
              rcases List.mem_append.mp hC₀ with h | h; exact h
              rw [List.mem_singleton.mp h] at hp0; cases hp0
            obtain ⟨Ct, hCt, hp_t, hr_t, hin_t, hex_t⟩ :=
              hwire.innerIn_unreleased_complete_exact P hP0 hcP ℓ v₀ ty₀ he hpt htb r τ hne hcr hgb ⟨C₀, hC₀0, hp0, hr0⟩
            exact ⟨Ct, List.mem_append_left _ hCt, hp_t, hr_t, hin_t, hex_t⟩
          · rw [List.mem_singleton.mp hP1] at he; cases he }
    have hpin_all' : AllShrRefLoansPinned (Ω.pushAbs A) wit.Γ_symB wit.S wit.L (ledger'.entries.map (·.snap)) wit.complSyms :=
      ⟨hpin_all.1, hpin_all.2.1, fun B hB e he => by
        rcases List.mem_append.mp hB with hB0 | hB1; exact hpin_all.2.2.1 B hB0 e he; rw [List.mem_singleton.mp hB1] at he; cases he,
       fun σ e hc hg => hpin_all.2.2.2.1 σ e (hc.imp hsb_sub id) hg, hsn_led ▸ hpin_all.2.2.2.2⟩
    have hlm_at_sub : ∀ ℓ₀ ty₀, hasLoanMutAt (Ω.pushAbs A) ℓ₀ ty₀ → hasLoanMutAt Ω ℓ₀ ty₀ := by
      rintro ℓ₀ ty₀ (h1 | h2 | ⟨B, hB, e, he, hm⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rcases List.mem_append.mp hB with hB0 | hB1; exact Or.inr (Or.inr ⟨B, hB0, e, he, hm⟩); rw [List.mem_singleton.mp hB1] at he; cases he
    have huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U (Ω.pushAbs A) :=
      ⟨fun ℓ₀ e₁ e₂ len ⟨hℓ, ℓ_arr, e_arr, len_arr, hm_arr, hL⟩ =>
         huns.1 ℓ₀ e₁ e₂ len ⟨hloans_sub ℓ₀ hℓ, ℓ_arr, e_arr, len_arr, hlm_at_sub _ _ hm_arr, hL⟩,
       fun ℓ_arr e_arr len_arr hm hu B hB => by
         rcases List.mem_append.mp hB with hB0 | hB1; exact huns.2.1 ℓ_arr e_arr len_arr (hlm_at_sub _ _ hm) hu B hB0
         rw [List.mem_singleton.mp hB1]; exact ⟨fun _ _ _ he => by cases he, fun _ _ _ _ he => by cases he⟩,
       fun ℓ₀ e_arr len_arr n hm => huns.2.2.1 ℓ₀ e_arr len_arr n (hlm_at_sub _ _ hm),
       fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ hm₁ hm₂ => huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ (hlm_at_sub _ _ hm₁) (hlm_at_sub _ _ hm₂)⟩
    let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt ((Ω.pushAbs A).crateStaticView sc.sglobSig) :=
      { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
        inView := wit.statRes.inView, covers := wit.statRes.covers }
    obtain ⟨dynStatRes', hDyn⟩ := wit.dynStatRes.transport_congr
      (fun _ _ h _ => h) (fun _ _ _ => rfl) (fun _ _ h => h.hpin) (fun _ _ h => h.hstat)
    let wit' : CharonStateWit sc γt (Ω.pushAbs A) env_exec :=
      { wit with
          F_abs := F_abs', F_abs_free := F_abs_free', ledger := ledger', absLedger := absLedger',
          statRes := statRes', dynStatRes := dynStatRes' }
    have hp6' : CharonPass6Coh sc γt (Ω.pushAbs A) env_exec wit' :=
      { slotResWitSome := hp6.slotResWitSome
        ledgerPolyCompat := fun e' he' => by obtain ⟨e, he, rfl⟩ := hled_tr e' he'; exact hp6.ledgerPolyCompat e he
        absShrAligned := fun B hB ℓ sn hsn => by
          rcases List.mem_append.mp hB with hB0 | hB1
          · exact hp6.absShrAligned B hB0 ℓ sn hsn
          · rw [List.mem_singleton.mp hB1] at hsn; cases hsn
        endableFlatMut := fun B hB hce ℓ v₀ ty₀ hm => by
          rcases List.mem_append.mp hB with hB0 | hB1
          · exact hp6.endableFlatMut B hB0 hce ℓ v₀ ty₀ hm
          · rw [List.mem_singleton.mp hB1] at hm; cases hm
        opaqueBagCoh := hp6.opaqueBagCoh }
    imodintro; iexists env_exec
    iframe Hpool Hψ
    iapply (CharonStateInterp_intro wit'); unfold CharonStateInterpBody
    isplitr; { ipureintro; exact hwf' }; isplitr; { ipureintro; exact hcoh' }; isplitr; { ipureintro; exact hinj' }
    isplitr; · ipureintro; exact ⟨hwire', hpin_all', huns', hsbLeaf', hqret', hlocSide', habsSide', hsymBFree, hfAbsFree', hp6', hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired hextPin⟩
    isplitr; { iexact Hsglob }; isplitl [Hloc]; { iexact Hloc }; isplitl [Han]; { iexact Han }
    isplitl [Hpoly]; { iexact Hpoly }; isplitl [HanonMut]; { iexact HanonMut }
    isplitr; · iapply (os_boxDerefPtrCoherence_congr_loc_an sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon rfl rfl); iexact Hbdp
    isplitl [Hdag_fin]; { iexact Hdag_fin }; isplitl [Hshr_fin]; { iexact Hshr_fin }; isplitl [Hbag]; { iexact Hbag }
    isplitl [Hled]; { iapply hLed; iexact Hled }; isplitl [HabsLed]; { iapply hAbs; iexact HabsLed }
    isplitl [Hstat]; { iexact Hstat }; isplitl [Hdyn]; { iapply hDyn; iexact Hdyn }; iframe Hcomp Hlb Hret

/-- Phase-2 unconditional soundness of `.absPerm aid es'` with `extPin₁ → extPin₂`. -/
theorem StateRelSound_absPerm_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {A : RegionAbs} {es' : List AbsProjEntry}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.absPerm A.id es') (Ω.updateAbsEntries A.id es'))
    (hExtPin : StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes U edges ectx F_abs shrReqs extShrRetired fs',
      (es'.zip fs').Perm (A.entries.zip (F_abs A.id)) →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
      extPin₂ (Ω.updateAbsEntries A.id es') L S slotRes U edges ectx
        (fun id => if id == A.id then fs' else F_abs id) shrReqs extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
      NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr (Ω.updateAbsEntries A.id es') env' extPin₂ ∗
      Ψ env' := by
  cases hstep with
  | absPerm hA huniq hperm =>
    iintro Hint Hpool Hwp
    irevert Hwp; rw [Aeneas.ITree.wpWith_pure]; iintro Hwp
    imod Hwp with Hψ
    icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hint with ⟨%wit, Hbody⟩
    iunfold CharonStateInterpBody at Hbody
    icases Hbody with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
      #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
    have hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.updateAbsEntries A.id es') :=
      hwf.stateRelStep (.absPerm hA huniq hperm)
    let A' : RegionAbs := { A with entries := es' }
    have hupd_eq : Ω.updateAbsEntries A.id es' = Ω.updateAbs A.id (fun _ => A') :=
      sm_updateAbsEntries_eq_updateAbs es' hwf.partialWF.allUniqueAbs hA
    have hsub_abs : ∀ B ∈ (Ω.updateAbs A.id (fun _ => A')).abs, B ∈ Ω.abs ∨ (B = A' ∧ A ∈ Ω.abs) := fun B hB => by
      simp only [SymState.updateAbs, List.mem_map] at hB; rcases hB with ⟨C, hC, rfl⟩
      by_cases hid : C.id = A.id
      · simp only [beq_iff_eq.mpr hid, ↓reduceIte]; exact Or.inr ⟨rfl, hA_mem⟩
      · simp [beq_false_of_ne hid, hC]
    have hmem_ent_iff : ∀ e, e ∈ A'.entries ↔ e ∈ A.entries := fun e => hperm.symm.mem_iff
    have hsb_sub : ∀ σ, (Ω.updateAbsEntries A.id es').containsSymB σ → Ω.containsSymB σ := by
      rw [hupd_eq]; exact sm_containsSymB_sub_of_loc_an_abs rfl rfl fun B hB σ hb => by
        rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact ⟨B, hB0, hb⟩
        simp only [RegionAbs.containsSymB, List.any_eq_true] at hb ⊢
        rcases hb with ⟨e, he, hce⟩; exact ⟨A, hA0, e, (hmem_ent_iff e).mp he, hce⟩
    have hsym_sub : ∀ s ∈ (Ω.updateAbsEntries A.id es').allSyms, s ∈ Ω.allSyms := by
      rw [hupd_eq]; exact sm_allSyms_sub_of_loc_an_abs rfl rfl fun B hB s hs => by
        rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact ⟨B, hB0, hs⟩
        simp only [RegionAbs.containsSym, List.any_eq_true] at hs ⊢
        rcases hs with ⟨e, he, hce⟩; exact ⟨A, hA0, e, (hmem_ent_iff e).mp he, hce⟩
    have hcoh' := sm_symEnvCoherence_abs_upd rfl rfl rfl rfl hsb_sub
      (fun B hB e he => by
        rw [hupd_eq] at hB; rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
        · exact ⟨B, hB0, he⟩
        · exact ⟨A, hA0, (hmem_ent_iff e).mp he⟩)
      (fun ℓ₀ aid₀ idx₀ C₀ sn₀ hf0 hr0 => by
        refine os_findLoanShr?_abs_preserve rfl rfl hwf'.partialWF.allUniqueAbs hwf'.partialWF.uniqueLoanDefs hf0 ?_
        simp only [SymReadTarget.read?] at hr0
        cases hfa : Ω.findAbs? aid₀ <;> simp only [hfa] at hr0 <;> try contradiction
        rename_i A₀; cases hent : A₀.entries[idx₀]? <;> simp only [hent] at hr0 <;> try contradiction
        rename_i e₀
        have hA₀_mem := List.mem_of_find?_eq_some hfa
        by_cases ha : A₀.id = A.id
        · have hA_eq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hA₀_mem ha; subst hA_eq
          obtain ⟨idx₁, hi₁, hget₁⟩ := List.mem_iff_getElem.mp (hperm.subset (List.mem_of_getElem? hent))
          have hA'_mem : A' ∈ (Ω.updateAbsEntries A₀.id es').abs := by
            rw [hupd_eq]; exact List.mem_map.mpr ⟨A₀, hA₀_mem, by simp [A']⟩
          refine ⟨A', hA'_mem, idx₁, C₀, ?_⟩
          dsimp only [A']; rw [List.getElem?_eq_getElem hi₁, hget₁]; exact hr0
        · have hA₀_mem' : A₀ ∈ (Ω.updateAbsEntries A.id es').abs := by
            rw [hupd_eq]; exact List.mem_map.mpr ⟨A₀, hA₀_mem, by simp [beq_false_of_ne ha]⟩
          exact ⟨A₀, hA₀_mem', idx₀, C₀, by rw [hent]; exact hr0⟩)
      hcoh
    have hsbLeaf' := sm_symBLeafCoherent_abs_upd hsym_sub hsb_sub rfl hsbLeaf
    have hinj' : ExtRootLoanMapInj sc.ext (Ω.updateAbs A.id (fun _ => A')) sc.sglob wit.L :=
      ExtRootLoanMapInj.mono hinj (fun _ _ _ h => h)
        (fun ℓ hr => by
          rcases hr with ⟨sh, sn, hr⟩ | ⟨eg, heg, heq, hst⟩ | ⟨sh, ty, hr⟩ | ⟨hex, hbm⟩
          · exact Or.inl ⟨sh, sn, by cases sh <;> simpa using hr⟩
          · exact Or.inr (Or.inl ⟨eg, heg, heq, hst⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨sh, ty, by cases sh <;> simpa using hr⟩))
          · refine Or.inr (Or.inr (Or.inr ⟨hex, ?_⟩))
            rcases hbm with h | h | ⟨B, hB, hb⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact Or.inr (Or.inr ⟨B, hB0, hb⟩)
              simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hb
              rcases hb with ⟨e, he, hce⟩; exact Or.inr (Or.inr ⟨A, hA0, List.any_eq_true.mpr ⟨e, (hmem_ent_iff e).mp he, hce⟩⟩))
        (fun ℓ hns => by
          rcases hns with ⟨sh, sn, hr⟩ | ⟨sh, ty, hr⟩ | ⟨hex, hbm⟩
          · exact Or.inl ⟨sh, sn, by cases sh <;> simpa using hr⟩
          · exact Or.inr (Or.inl ⟨sh, ty, by cases sh <;> simpa using hr⟩)
          · refine Or.inr (Or.inr ⟨hex, ?_⟩)
            rcases hbm with h | h | ⟨B, hB, hb⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact Or.inr (Or.inr ⟨B, hB0, hb⟩)
              simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hb
              rcases hb with ⟨e, he, hce⟩; exact Or.inr (Or.inr ⟨A, hA0, List.any_eq_true.mpr ⟨e, (hmem_ent_iff e).mp he, hce⟩⟩))
        (fun ℓ ⟨sh, sn, hr⟩ => ⟨sh, sn, by cases sh <;> simpa using hr⟩)
        (fun ℓ ⟨B, hB, sn, hs⟩ => by
          rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact ⟨B, hB0, sn, hs⟩; exact ⟨A, hA0, sn, (hmem_ent_iff _).mp hs⟩)
    icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF_len, Hdag⟩
    have hlen_A : (wit.F_abs A.id).length = A.entries.length := (hF_len A hA_mem).symm
    obtain ⟨fs', gs', bag', hp_zip, hp_gzip, hlen_fs', hlen_gs', hBagIff, hBagCanc, hbagRet', hbagParked', hbagSubEq, hbagAddrEq, hbagRelEq, hfAbsFree'⟩ :=
      sm_callShrBag_absPerm wit.callShrBag hA hwf.partialWF.allUniqueAbs hperm
        wit.callShrBagRetPinned wit.callShrBagParkedPinned hfAbsFree
    have hbagSub' : ∀ s ∈ bag'.subpins,
        (∀ ℓ, s.e_half.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
        (∀ ℓ, (s.e_half.inner.containsLoanShr ℓ = true ∨ s.e_half.inner.containsBorrowShrRes ℓ = true) →
          (wit.S.get? (wit.L ℓ)).isSome = true) := hbagSubEq ▸ wit.callShrSubpinsPinned
    have hsymBFree' : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free bag' :=
      ⟨hbagSubEq ▸ hsymBFree.1, hbagSubEq ▸ hsymBFree.2.1, hbagSubEq ▸ hsymBFree.2.2⟩
    have hfs'_perm : fs'.Perm (wit.F_abs A.id) := by
      have hpz := hp_zip.symm.map Prod.snd
      rwa [List.map_snd_zip (by omega), List.map_snd_zip (by omega)] at hpz
    let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A.id then fs' else wit.F_abs id
    let F_abs_free' : AbsId → List AbsEntryFrac := fun id => if id == A.id then gs' else wit.F_abs_free id
    irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwc, hwe, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
    have hdag_repack : ([∗list] B ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB
          wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges B (wit.F_abs B.id)) ⊢@{IProp GF}
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec := by
      iintro Hl; unfold InterpAbsDag; isplitr; { ipureintro; exact ⟨hwc, hwe, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩ }; iexact Hl
    ihave Hdag0 := hdag_repack $$ HdagL
    icases (InterpAbsDag_focus_abs_update_F hA huniq) $$ Hdag0 with ⟨HA_dag, Hdag_close⟩
    have hcoh_upd : ProjSlotTyCoherent (Ω.updateAbs A.id (fun _ => A')) := fun σ r τ₁ τ₂ h1 h2 => by
      have hsub : ∀ τ, SymStateProjTyAt (Ω.updateAbs A.id (fun _ => A')) σ r τ → SymStateProjTyAt Ω σ r τ := fun τ hp => by
        rcases hp with ⟨B, hB, e, he, hm⟩ | ⟨hb, hreg⟩
        · rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact Or.inl ⟨B, hB0, e, he, hm⟩; exact Or.inl ⟨A, hA0, e, (hmem_ent_iff e).mp he, hm⟩
        · refine Or.inr ⟨?_, hreg⟩; rcases hb with h1' | h2' | ⟨B, hB, e, he, hsub'⟩
          · exact Or.inl h1'
          · exact Or.inr (Or.inl h2')
          · rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact Or.inr (Or.inr ⟨B, hB0, e, he, hsub'⟩)
            exact Or.inr (Or.inr ⟨A, hA0, e, (hmem_ent_iff e).mp he, hsub'⟩)
      exact hcoh_d σ r τ₁ τ₂ (hsub τ₁ h1) (hsub τ₂ h2)
    have hmut_upd : MutLoanSlotTyCoherent sc.env wit.L wit.U (Ω.updateAbs A.id (fun _ => A')) := fun B hB e he ℓ₀ v₀ heq hv => by
      obtain ⟨B0, hB0, he0⟩ : ∃ B0 ∈ Ω.abs, e ∈ B0.entries :=
        (hsub_abs B hB).elim (fun h => ⟨B, h, he⟩) (fun ⟨h1, h2⟩ => ⟨A, h2, h1 ▸ (hmem_ent_iff e).mp he⟩)
      obtain ⟨τ₂, hpt, hcomp_m, hwf_sl, hmatch⟩ := hmut_d B0 hB0 e he0 ℓ₀ v₀ heq hv
      refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty ?_⟩
      · unfold loanMutEraseTyCompat at hcomp_m ⊢; simp only [Bool.and_eq_true, List.all_eq_true] at hcomp_m ⊢
        refine ⟨hcomp_m.1, fun C hC => ?_⟩; rcases hsub_abs C hC with hC0 | ⟨rfl, hA0⟩; exact hcomp_m.2 C hC0
        simp only [AbsProjEntry.loanMutEraseTyCompat, List.all_eq_true]
        exact fun e₁ he₁ => (List.all_eq_true.mp (hcomp_m.2 A hA0)) e₁ ((hmem_ent_iff e₁).mp he₁)
      · rcases hty with h1 | h2 | ⟨C, hC, e₁, he₁, hsub'⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · rcases hsub_abs C hC with hC0 | ⟨rfl, hA0⟩; exact Or.inr (Or.inr ⟨C, hC0, e₁, he₁, hsub'⟩)
          exact Or.inr (Or.inr ⟨A, hA0, e₁, (hmem_ent_iff e₁).mp he₁, hsub'⟩)
    have hloans_sub : ∀ ℓ ∈ loansInAbs A', ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
      rw [mem_loansInAbs_iff] at hℓ; rw [mem_allLoans_iff_containsLoan]
      simp only [RegionAbs.containsLoan, List.any_eq_true] at hℓ; rcases hℓ with ⟨e, he, hce⟩
      exact Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, (hmem_ent_iff e).mp he, hce⟩⟩))
    have hio_upd : ∀ ℓ ∈ (Ω.updateAbs A.id (fun _ => A')).allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins := fun ℓ hℓ => by
      apply hio_d ℓ; rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
      rcases hℓ with h1 | h2 | h3 | ⟨B, hB, hc⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · simp only [RegionAbs.containsLoan, List.any_eq_true] at hc; rcases hc with ⟨e, he, hce⟩
        rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact Or.inr (Or.inr (Or.inr ⟨B, hB0, List.any_eq_true.mpr ⟨e, he, hce⟩⟩))
        exact Or.inr (Or.inr (Or.inr ⟨A, hA0, List.any_eq_true.mpr ⟨e, (hmem_ent_iff e).mp he, hce⟩⟩))
    ihave hA'_dag := (OwnAbsDagEntry_entries_perm rfl rfl hperm hlen_A.symm hp_zip).1 $$ HA_dag
    ihave Hdag' := Hdag_close $$ %A' %fs' %env_exec %⟨rfl, rfl, hcoh_upd, hmut_upd, hloans_sub, hio_upd, (fun _ h => h), (fun _ _ => rfl)⟩ hA'_dag
    have hshr_mem_peek : InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ⊢@{IProp GF}
        ⌜∀ B ∈ Ω.abs, ∀ p ∈ wit.shrReqs B.id, ∃ snap, .loanShr p.1 snap ∈ B.entries⌝ ∗
        InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω := by
      unfold InterpAbsShrDagEager; iintro ⟨%hh, Hl⟩; isplitr; { ipureintro; exact hh.2.1 }; isplitr; { ipureintro; exact hh }; iexact Hl
    icases hshr_mem_peek $$ HshrDag with ⟨%hmem_s, HshrDag⟩
    icases (sm_interpAbsShrDagEager_focus_abs_update_F hA huniq) $$ HshrDag with ⟨HA_shr, Hshr_close⟩
    have hglen_A : (wit.F_abs_free A.id).length = A.entries.length := (hfAbsFree.2.2.1 A hA_mem).2.2.1
    ihave hA'_shr := (sm_ownAbsShrEntryEager_entries_perm sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt (wit.shrReqs A.id)
      hperm.length_eq hglen_A.symm hp_gzip).1 $$ HA_shr
    have hshr_mem' : ∀ p ∈ wit.shrReqs A.id, ∃ snap, .loanShr p.1 snap ∈ A'.entries := fun p hp => by
      obtain ⟨sn, hsn⟩ := hmem_s A hA_mem p hp; exact ⟨sn, hperm.subset hsn⟩
    ihave Hshr' := Hshr_close $$ %A' %gs' %⟨rfl, hshr_mem'⟩ hA'_shr
    have hsum_eq : ∀ o L₀ ℓ_p, stateShrFracSumPhys o sc.env.krate (Ω.updateAbs A.id (fun _ => A')) wit.Γ_symB L₀ wit.F_loc wit.F_anon F_abs' ℓ_p wit.complSyms =
        stateShrFracSumPhys o sc.env.krate Ω wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := by
      intro o L₀ ℓ_p; have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
      have hpΩ' : (Ω.updateAbs A.id (fun _ => A')).abs.Perm (A' :: (Ω.removeAbs A.id).abs) := by
        simpa [← hupd_eq] using cntPerm_updateAbsEntries_of_findAbs? es' hA huniq
      unfold stateShrFracSumPhys
      rw [show (Ω.updateAbs A.id (fun _ => A')).locals = Ω.locals from hupd_eq ▸ rfl,
          show (Ω.updateAbs A.id (fun _ => A')).anons = Ω.anons from hupd_eq ▸ rfl]
      congr 1; congr 1
      rw [os_rat_perm_sum_eq (hpΩ'.map _), os_rat_perm_sum_eq (hpΩ.map _),
          List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      have hrem_eq : ((Ω.removeAbs A.id).abs.map fun B => absEntriesShrFracSum o L₀ B.entries (F_abs' B.id) ℓ_p +
          absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p B.entries + absEntriesSymBShrFracSum o wit.Γ_symB L₀ B.entries (F_abs' B.id) ℓ_p) =
          ((Ω.removeAbs A.id).abs.map fun B => absEntriesShrFracSum o L₀ B.entries (wit.F_abs B.id) ℓ_p +
          absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p B.entries + absEntriesSymBShrFracSum o wit.Γ_symB L₀ B.entries (wit.F_abs B.id) ℓ_p) := by
        refine List.map_congr_left fun B hB => ?_; simp [F_abs', beq_false_of_ne (bne_iff_ne.mp (List.mem_filter.mp hB).2)]
      rw [hrem_eq]; have hsums := sm_absEntries_perm_sums o sc.env.krate wit.Γ_symB L₀ ℓ_p hperm hp_zip
      simp only [F_abs', A', beq_self_eq_true, ↓reduceIte, hsums.1, hsums.2.1, hsums.2.2.1]
    have hres_eq : ∀ o L₀ ℓ_p, stateResOnlyFracSum o (Ω.updateAbs A.id (fun _ => A')) L₀ wit.F_loc wit.F_anon F_abs' ℓ_p =
        stateResOnlyFracSum o Ω L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p := by
      intro o L₀ ℓ_p; have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
      have hpΩ' : (Ω.updateAbs A.id (fun _ => A')).abs.Perm (A' :: (Ω.removeAbs A.id).abs) := by
        simpa [← hupd_eq] using cntPerm_updateAbsEntries_of_findAbs? es' hA huniq
      unfold stateResOnlyFracSum
      rw [show (Ω.updateAbs A.id (fun _ => A')).locals = Ω.locals from hupd_eq ▸ rfl,
          show (Ω.updateAbs A.id (fun _ => A')).anons = Ω.anons from hupd_eq ▸ rfl]
      congr 1
      rw [os_rat_perm_sum_eq (hpΩ'.map _), os_rat_perm_sum_eq (hpΩ.map _),
          List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      have hrem_eq : ((Ω.removeAbs A.id).abs.map fun B => absEntriesResFracSum o L₀ B.entries (F_abs' B.id) ℓ_p) =
          ((Ω.removeAbs A.id).abs.map fun B => absEntriesResFracSum o L₀ B.entries (wit.F_abs B.id) ℓ_p) := by
        refine List.map_congr_left fun B hB => ?_; simp [F_abs', beq_false_of_ne (bne_iff_ne.mp (List.mem_filter.mp hB).2)]
      rw [hrem_eq]; have hsums := sm_absEntries_perm_sums o sc.env.krate wit.Γ_symB L₀ ℓ_p hperm hp_zip
      simp only [F_abs', A', beq_self_eq_true, ↓reduceIte, hsums.2.2.2]
    have hshr_iff : ∀ ℓ_r, SymStateContainsBorrowShr (Ω.updateAbs A.id (fun _ => A')) ℓ_r ↔ SymStateContainsBorrowShr Ω ℓ_r := by
      rw [← hupd_eq]; intro ℓ_r; constructor <;> rintro (h | h | ⟨B, hB, e, he, hm⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rw [hupd_eq] at hB; rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
        · exact Or.inr (Or.inr ⟨B, hB0, e, he, hm⟩)
        · exact Or.inr (Or.inr ⟨A, hA0, e, (hmem_ent_iff e).mp he, hm⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · by_cases hid : B.id = A.id
        · have hBA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hB hid; subst hBA
          rw [hupd_eq]; exact Or.inr (Or.inr ⟨A', by simp only [SymState.updateAbs, List.mem_map]; exact ⟨A, hA_mem, by simp⟩, e, (hmem_ent_iff e).mpr he, hm⟩)
        · rw [hupd_eq]; exact Or.inr (Or.inr ⟨B, by simp only [SymState.updateAbs, List.mem_map]; exact ⟨B, hB, by simp [beq_false_of_ne hid]⟩, e, he, hm⟩)
    have hsh_tr : ∀ ℓ_r ℓ_p, RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms →
        RootShrShadowed sc.env.krate wit.S.ownsSnapFn (Ω.updateAbs A.id (fun _ => A')) wit.Γ_symB wit.L wit.F_loc wit.F_anon F_abs' ℓ_r ℓ_p wit.complSyms :=
      fun ℓ_r ℓ_p ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩ =>
      ⟨⟨fun x v hx => (hl x v (by simpa [hupd_eq] using hx)).imp id (hshr_iff ℓ_r).mpr,
        fun u v hu => (ha u v (by simpa [hupd_eq] using hu)).imp id (hshr_iff ℓ_r).mpr,
        fun B hB => by
          rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
          · by_cases hid : B.id = A.id
            · have hBA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hB0 hid; subst hBA
              have hsums := sm_absEntries_perm_sums wit.S.ownsSnapFn sc.env.krate wit.Γ_symB wit.L ℓ_p hperm hp_zip
              simp only [F_abs', beq_self_eq_true, ↓reduceIte, ← hsums.2.1, ← hsums.2.2.1]; exact (hab B hB0).imp id (hshr_iff ℓ_r).mpr
            · simpa [F_abs', beq_false_of_ne hid] using (hab B hB0).imp id (hshr_iff ℓ_r).mpr
          · have hsums := sm_absEntries_perm_sums wit.S.ownsSnapFn sc.env.krate wit.Γ_symB wit.L ℓ_p hperm hp_zip
            simp only [F_abs', A', beq_self_eq_true, ↓reduceIte, ← hsums.2.1, ← hsums.2.2.1]; exact (hab A hA0).imp id (hshr_iff ℓ_r).mpr,
        hcp.imp id (hshr_iff ℓ_r).mpr⟩,
       ⟨fun ℓ_v hne hL => by
          rw [show stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate (Ω.updateAbs A.id (fun _ => A')) wit.Γ_symB wit.F_loc wit.F_anon F_abs' ℓ_v wit.complSyms =
            stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms from hsum_eq _ id ℓ_v]
          exact (hs ℓ_v hne hL).imp id (hshr_iff ℓ_r).mpr,
        fun ℓ_v hne hL => by rw [hres_eq _ id ℓ_v]; exact hr ℓ_v hne hL⟩⟩
    obtain ⟨ledger', hLed, hsn_led, hled_tr⟩ := os_localLedger_transport_full wit.ledger
      (fun e _ =>
        { e with
            hosted := (let ⟨h, hr⟩ := e.hosted; ⟨h, by cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hupd_eq] using hr⟩),
            hsum := by rw [hsum_eq]; exact e.hsum,
            hshadow := hsh_tr e.ℓ_root e.ℓ_phys e.hshadow })
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ ⟨h, sn, hr⟩ => ⟨h, sn, by cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hupd_eq] using hr⟩)
    have hqret' : ∀ e ∈ ledger'.entries, e.q_ret.isSome = true := fun e' he' => by
      obtain ⟨e, he, rfl⟩ := hled_tr e' he'; exact hqret e he
    have hlocSide' : wit.localShrSide.Covers ledger' (some bag'.addrPins) :=
      LocalShrSidecar.Covers.of_addrPins
        (fun e' he' => by obtain ⟨e, he, rfl⟩ := hled_tr e' he'; exact hlocSide.1 e he)
        (hbagAddrEq ▸ hlocSide.2)
    obtain ⟨absLedger', hAbsLed, habs_tr⟩ := wit.absLedger.transport_congr_full
      (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω.updateAbs A.id (fun _ => A'))
      (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := F_abs')
      (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms) (cancelledSym₂ := bag'.cancelledFracSym)
      (fun _ ⟨B, hB, sn, hs⟩ => by rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact ⟨B, hB0, sn, hs⟩; exact ⟨A, hA0, sn, (hmem_ent_iff _).mp hs⟩)
      (fun e _ => e.hL) (fun e _ => e.hS)
      (fun e _ ⟨B, hB, hid, sn, hs⟩ => by
        by_cases hBA : B.id = A.id
        · have hEq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hB hBA; subst hEq
          refine ⟨A', ?_, hid, sn, (hmem_ent_iff _).mpr hs⟩; simp only [SymState.updateAbs, List.mem_map]; exact ⟨A, hA_mem, by simp⟩
        · refine ⟨B, ?_, hid, sn, hs⟩; simp only [SymState.updateAbs, List.mem_map]; exact ⟨B, hB, by simp [beq_false_of_ne hBA]⟩)
      (fun e _ B hB hid hc q hqt => by
        rw [wit.shrReqsNil e.aid] at hqt; cases hqt)
      (fun e _ => by rw [hsum_eq, hBagCanc])
    have habsSide' : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) (some bag'.addrPins) :=
      AbsShrSidecar.Covers.of_addrPins (fun p' hp' => by
        simp only [List.mem_map] at hp'; rcases hp' with ⟨e', he', rfl⟩
        obtain ⟨e, he, haid, hr, hp, hpin⟩ := habs_tr e' he'
        obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide.1 (e.aid, e.ℓ_root, e.ℓ_phys, e.pin) (List.mem_map_of_mem he)
        exact ⟨s, hs, s1.trans haid.symm, s2.trans hr.symm, s3.trans hp.symm, s4.trans hpin.symm⟩) (hbagAddrEq ▸ habsSide.2)
    have hwpu := sm_wire_pin_uns_updateEntries hwf.partialWF.allUniqueAbs hA
      (fun e he => (hmem_ent_iff e).mp he) (fun ℓ₀ v₀ => hmem_ent_iff (.borrowMut ℓ₀ v₀))
      (fun ℓ₀ ty₀ => hmem_ent_iff (.loanMut ℓ₀ ty₀)) hsn_led hwire hpin_all huns
    ihave HanonMut' := sm_anonMutPayloads_abs_upd wit.anonTy? wit.placePin wit.anonApp?
      rfl rfl rfl (fun _ _ _ _ _ hf0 hr0 => ⟨_, sm_findLoanShr?_hole_congr rfl rfl hf0, rfl, hr0⟩)
      rfl rfl wit.llbcAnon $$ HanonMut
    let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt ((Ω.updateAbs A.id (fun _ => A')).crateStaticView sc.sglobSig) :=
      { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
        inView := fun x hx => by simpa [SymState.getStaticLoan?, ← hupd_eq] using wit.statRes.inView x hx
        covers := fun ℓ τ hs => wit.statRes.covers ℓ τ (by simpa [SymState.crateStaticView, SymState.getStaticLoan?, ← hupd_eq] using hs) }
    obtain ⟨dynStatRes', hDyn⟩ := wit.dynStatRes.transport_congr
      (fun _ _ h _ => by simpa [SymState.getStaticLoan?, ← hupd_eq] using h) (fun _ _ _ => rfl) (fun _ _ h => h.hpin) (fun _ _ h => h.hstat)
    let wit' : CharonStateWit sc γt (Ω.updateAbs A.id (fun _ => A')) env_exec :=
      { wit with F_abs := F_abs', F_abs_free := F_abs_free',
        callShrBag := bag', callShrBagRetPinned := hbagRet', callShrBagParkedPinned := hbagParked',
        callShrSubpinsPinned := hbagSub',
        ledger := ledger', absLedger := absLedger', statRes := statRes', dynStatRes := dynStatRes' }
    have hp6' : CharonPass6Coh sc γt (Ω.updateAbs A.id (fun _ => A')) env_exec wit' :=
      { slotResWitSome := hp6.slotResWitSome
        ledgerPolyCompat := fun e' he' => by obtain ⟨e, he, rfl⟩ := hled_tr e' he'; exact hp6.ledgerPolyCompat e he
        absShrAligned := fun B hB ℓ sn hsn => by
          rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
          · exact hp6.absShrAligned B hB0 ℓ sn hsn
          · exact hp6.absShrAligned A hA0 ℓ sn ((hmem_ent_iff _).mp hsn)
        endableFlatMut := fun B hB hce ℓ v₀ ty₀ hm => by
          rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
          · exact hp6.endableFlatMut B hB0 hce ℓ v₀ ty₀ hm
          · exact hp6.endableFlatMut A hA0 hce ℓ v₀ ty₀ ((hmem_ent_iff _).mp hm)
        opaqueBagCoh := ⟨hp6.opaqueBagCoh.1, fun e he =>
          let ⟨hid, ⟨h, hr⟩, hu⟩ := hp6.opaqueBagCoh.2 e he
          ⟨hid, ⟨h, by cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hupd_eq] using hr⟩,
           fun h' τ' hr' => hu h' τ' (by cases h' <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hupd_eq] using hr')⟩⟩ }
    imodintro; iexists env_exec; iframe Hpool Hψ; rw [hupd_eq]
    iapply (CharonStateInterp_intro wit'); unfold CharonStateInterpBody
    isplitr; { ipureintro; exact hupd_eq ▸ hwf' }; isplitr; { ipureintro; exact hupd_eq ▸ hcoh' }; isplitr; { ipureintro; exact hupd_eq ▸ hinj' }
    isplitr; · ipureintro; exact ⟨hwpu.1, hwpu.2.1, hwpu.2.2, hupd_eq ▸ hsbLeaf',
      hqret', hlocSide', habsSide', hsymBFree', hupd_eq ▸ hfAbsFree', hp6',
      by simpa only [← hupd_eq] using hExtPin hwf wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired fs' hp_zip.symm hextPin⟩
    isplitr; { iexact Hsglob }; isplitl [Hloc]; { unfold OwnLocalSlots; iexact Hloc }; isplitl [Han]; { unfold OwnAnonSlots; iexact Han }
    isplitl [Hpoly]; { iexact Hpoly }; isplitl [HanonMut']; { iexact HanonMut' }
    isplitr; · iapply (os_boxDerefPtrCoherence_congr_loc_an sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon (hupd_eq ▸ rfl) (hupd_eq ▸ rfl)); iexact Hbdp
    isplitl [Hdag']; { iexact Hdag' }; isplitl [Hshr']; { iexact Hshr' }; isplitl [Hbag]; { iapply hBagIff.1; iexact Hbag }
    isplitl [Hled]; { iapply hLed; iexact Hled }; isplitl [HabsLed]; { iapply hAbsLed; iexact HabsLed }
    isplitl [Hstat]; { iexact Hstat }; isplitl [Hdyn]; { iapply hDyn; iexact Hdyn }
    dsimp only [wit']; rw [hbagRelEq]; iframe Hcomp Hlb Hret

/-- Phase-2 unconditional soundness of `.absEndDupSharedBorrow aid idx` on `OwnAbsShrEntryEager`
    (preserving `extPin₁ → extPin₂`, `CallShrWandsBag.dupSharedBorrow`, and `fAbsFreeCoherent`). -/
theorem StateRelSound_absEndDupSharedBorrow_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    {aid : AbsId} {idx : Nat}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.absEndDupSharedBorrow aid idx) Ω')
    (hExtPin : StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes U edges ectx F_abs shrReqs extShrRetired fs',
      (∀ ℓ₀ τ₀ q₀,
        (.borrowShr ℓ₀ τ₀, .shr q₀) ∈
          ((Ω.findAbs? aid).map (·.entries) |>.getD []).zip (F_abs aid) →
        ¬ Ω.containsLoanShr ℓ₀ →
        (.borrowShr ℓ₀ τ₀, .shr q₀) ∈
          ((Ω'.findAbs? aid).map (·.entries) |>.getD []).zip fs') →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
      extPin₂ Ω' L S slotRes U edges ectx (fun id => if id == aid then fs' else F_abs id) shrReqs extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
      NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr Ω' env' extPin₂ ∗
      Ψ env' := by
  cases hstep with
  | @absEndDupSharedBorrow A _ ℓ ty₁ ty₂ pre suf hA huniq hes hlen _hloan_s =>
    iintro Hint Hpool Hwp; irevert Hwp; rw [Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
    icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hint with ⟨%wit, Hbody⟩
    iunfold CharonStateInterpBody at Hbody
    icases Hbody with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
      #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    have hAid := sm_findAbs?_id hA; have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
    have hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.updateAbsEntries A.id (pre ++ [.borrowShr ℓ ty₁] ++ suf)) :=
      hwf.stateRelStep (.absEndDupSharedBorrow hA huniq hes hlen _hloan_s)
    let es' := pre ++ [.borrowShr ℓ ty₁] ++ suf
    let A' : RegionAbs := { A with entries := es' }
    have hupd_eq : Ω.updateAbsEntries A.id es' = Ω.updateAbs A.id (fun _ => A') :=
      sm_updateAbsEntries_eq_updateAbs es' hwf.partialWF.allUniqueAbs hA
    have hsub_abs : ∀ B ∈ (Ω.updateAbs A.id (fun _ => A')).abs, B ∈ Ω.abs ∨ (B = A' ∧ A ∈ Ω.abs) := fun B hB => by
      simp only [SymState.updateAbs, List.mem_map] at hB; rcases hB with ⟨C, hC, rfl⟩
      by_cases hid : C.id = A.id; { exact Or.inr ⟨by simp [hid], hA_mem⟩ }; exact Or.inl (by simpa [beq_false_of_ne hid] using hC)
    have hsub_ent : ∀ e ∈ A'.entries, e ∈ A.entries := fun e he => by
      dsimp only [A', es'] at he; rw [hes]; simp only [List.mem_append, List.mem_cons, List.mem_singleton] at he ⊢
      rcases he with (h1 | (rfl | h2)) | h3; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr (Or.inl rfl)); cases h2; exact Or.inr h3
    have hsb_sub : ∀ σ, (Ω.updateAbsEntries A.id es').containsSymB σ → Ω.containsSymB σ := by
      rw [hupd_eq]; exact sm_containsSymB_sub_of_loc_an_abs rfl rfl fun B hB σ hb => by
        rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact ⟨B, hB0, hb⟩
        simp only [RegionAbs.containsSymB, List.any_eq_true] at hb ⊢; rcases hb with ⟨e, he, hce⟩
        exact ⟨A, hA0, e, hsub_ent e he, hce⟩
    have hsym_sub : ∀ s ∈ (Ω.updateAbsEntries A.id es').allSyms, s ∈ Ω.allSyms := by
      rw [hupd_eq]; exact sm_allSyms_sub_of_loc_an_abs rfl rfl fun B hB s hs => by
        rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact ⟨B, hB0, hs⟩
        simp only [RegionAbs.containsSym, List.any_eq_true] at hs ⊢; rcases hs with ⟨e, he, hce⟩
        exact ⟨A, hA0, e, hsub_ent e he, hce⟩
    have hcoh' := sm_symEnvCoherence_abs_upd rfl rfl rfl rfl hsb_sub
      (fun B hB e he => by
        rw [hupd_eq] at hB; rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact ⟨B, hB0, he⟩; exact ⟨A, hA0, hsub_ent e he⟩)
      (fun ℓ₀ aid₀ idx₀ C₀ sn₀ hf0 hr0 => by
        refine os_findLoanShr?_abs_preserve rfl rfl hwf'.partialWF.allUniqueAbs hwf'.partialWF.uniqueLoanDefs hf0 ?_
        simp only [SymReadTarget.read?] at hr0
        cases hfa : Ω.findAbs? aid₀ <;> simp only [hfa] at hr0 <;> try contradiction
        rename_i A₀; cases hent : A₀.entries[idx₀]? <;> simp only [hent] at hr0 <;> try contradiction
        rename_i e₀
        have hA₀_mem := List.mem_of_find?_eq_some hfa
        by_cases ha : A₀.id = A.id
        · have hA_eq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hA₀_mem ha; subst hA_eq
          have hne_b1 : e₀ ≠ .borrowShr ℓ ty₁ := fun h => by subst h; cases hr0
          have hne_b2 : e₀ ≠ .borrowShr ℓ ty₂ := fun h => by subst h; cases hr0
          have he₀_A' : e₀ ∈ A'.entries := by
            have hm := List.mem_of_getElem? hent
            rw [hes, List.mem_append, List.mem_append, List.mem_cons, List.mem_singleton] at hm
            dsimp only [A', es']; rcases hm with (h1 | (h2 | h3)) | h4
            · exact List.mem_append_left _ (List.mem_append_left _ h1)
            · exact absurd h2 hne_b1
            · exact absurd h3 hne_b2
            · exact List.mem_append_right _ h4
          obtain ⟨idx₁, hi₁, hget₁⟩ := List.mem_iff_getElem.mp he₀_A'
          have hA'_mem : A' ∈ (Ω.updateAbsEntries A₀.id es').abs := by
            rw [hupd_eq]; exact List.mem_map.mpr ⟨A₀, hA₀_mem, by simp [A']⟩
          refine ⟨A', hA'_mem, idx₁, C₀, ?_⟩
          dsimp only [A']; rw [List.getElem?_eq_getElem hi₁, hget₁]; exact hr0
        · have hA₀_mem' : A₀ ∈ (Ω.updateAbsEntries A.id es').abs := by
            rw [hupd_eq]; exact List.mem_map.mpr ⟨A₀, hA₀_mem, by simp [beq_false_of_ne ha]⟩
          exact ⟨A₀, hA₀_mem', idx₀, C₀, by rw [hent]; exact hr0⟩)
      hcoh
    have hsbLeaf' := sm_symBLeafCoherent_abs_upd hsym_sub hsb_sub rfl hsbLeaf
    have hinj' : ExtRootLoanMapInj sc.ext (Ω.updateAbs A.id (fun _ => A')) sc.sglob wit.L :=
      ExtRootLoanMapInj.mono hinj (fun _ _ _ h => h)
        (fun ℓ₀ hr => by
          rcases hr with ⟨sh, sn, hr⟩ | ⟨eg, heg, heq, hst⟩ | ⟨sh, ty, hr⟩ | ⟨hex, hbm⟩
          · exact Or.inl ⟨sh, sn, by cases sh <;> simpa using hr⟩
          · exact Or.inr (Or.inl ⟨eg, heg, heq, hst⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨sh, ty, by cases sh <;> simpa using hr⟩))
          · refine Or.inr (Or.inr (Or.inr ⟨hex, ?_⟩))
            rcases hbm with h | h | ⟨B, hB, hb⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact Or.inr (Or.inr ⟨B, hB0, hb⟩)
              obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hb
              exact Or.inr (Or.inr ⟨A, hA0, List.any_eq_true.mpr ⟨e, hsub_ent e he, hce⟩⟩))
        (fun ℓ₀ hns => by
          rcases hns with ⟨sh, sn, hr⟩ | ⟨sh, ty, hr⟩ | ⟨hex, hbm⟩
          · exact Or.inl ⟨sh, sn, by cases sh <;> simpa using hr⟩
          · exact Or.inr (Or.inl ⟨sh, ty, by cases sh <;> simpa using hr⟩)
          · refine Or.inr (Or.inr ⟨hex, ?_⟩)
            rcases hbm with h | h | ⟨B, hB, hb⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact Or.inr (Or.inr ⟨B, hB0, hb⟩)
              obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hb
              exact Or.inr (Or.inr ⟨A, hA0, List.any_eq_true.mpr ⟨e, hsub_ent e he, hce⟩⟩))
        (fun ℓ₀ ⟨sh, sn, hr⟩ => ⟨sh, sn, by cases sh <;> simpa using hr⟩)
        (fun ℓ₀ ⟨B, hB, sn, hs⟩ => by
          rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact ⟨B, hB0, sn, hs⟩; exact ⟨A, hA0, sn, hsub_ent _ hs⟩)
    icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF_len, Hdag⟩
    have hlen_A : A.entries.length = (wit.F_abs A.id).length := hF_len A hA_mem
    have hn_lt : pre.length + 1 < (wit.F_abs A.id).length := by rw [← hlen_A, hes]; simp; omega
    let fsp := (wit.F_abs A.id).take pre.length
    let f₁ := (wit.F_abs A.id)[pre.length]
    let f₂ := (wit.F_abs A.id)[pre.length + 1]
    let fss := (wit.F_abs A.id).drop (pre.length + 2)
    have hfs_full : wit.F_abs A.id = fsp ++ [f₁, f₂] ++ fss := by
      have h1 := (List.take_append_drop pre.length (wit.F_abs A.id)).symm
      have h2 := List.drop_eq_getElem_cons (by omega : pre.length < (wit.F_abs A.id).length)
      have h3 := List.drop_eq_getElem_cons hn_lt
      rw [h1, h2, h3]; simp [fsp, f₁, f₂, fss, List.append_assoc]
    have hlen_pre : pre.length = fsp.length := by simp [fsp]; omega
    have hlen_suf : suf.length = fss.length := by
      have hc1 := congrArg List.length hfs_full; have he1 := congrArg List.length hes
      rw [← hlen_A] at hc1; simp only [List.length_append, List.length_cons, List.length_nil] at hc1 he1; omega
    -- Also split `wit.F_abs_free A.id`
    have hglen_A : A.entries.length = (wit.F_abs_free A.id).length := (hfAbsFree.2.2.1 A hA_mem).2.2.1.symm
    have hgn_lt : pre.length + 1 < (wit.F_abs_free A.id).length := by rw [← hglen_A, hes]; simp; omega
    let gsp := (wit.F_abs_free A.id).take pre.length
    let g₁ := (wit.F_abs_free A.id)[pre.length]
    let g₂ := (wit.F_abs_free A.id)[pre.length + 1]
    let gss := (wit.F_abs_free A.id).drop (pre.length + 2)
    have hgs_full : wit.F_abs_free A.id = gsp ++ [g₁, g₂] ++ gss := by
      have h1 := (List.take_append_drop pre.length (wit.F_abs_free A.id)).symm
      have h2 := List.drop_eq_getElem_cons (by omega : pre.length < (wit.F_abs_free A.id).length)
      have h3 := List.drop_eq_getElem_cons hgn_lt
      rw [h1, h2, h3]; simp [gsp, g₁, g₂, gss, List.append_assoc]
    have hglen_pre : pre.length = gsp.length := by simp [gsp]; omega
    have hglen_suf : suf.length = gss.length := by
      have hc1 := congrArg List.length hgs_full; have he1 := congrArg List.length hes
      rw [← hglen_A] at hc1; simp only [List.length_append, List.length_cons, List.length_nil] at hc1 he1; omega
    -- Extract `InterpAbsDag` and `InterpAbsShrDagEager` so `g₁, g₂` and `f₁, f₂` are `.shr _` or `.parked`
    irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwc, hwe, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
    have hdag_repack : ([∗list] B ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB
          wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges B (wit.F_abs B.id)) ⊢@{IProp GF}
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec := by
      iintro Hl; unfold InterpAbsDag; isplitr; { ipureintro; exact ⟨hwc, hwe, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩ }; iexact Hl
    ihave Hdag0 := hdag_repack $$ HdagL
    icases (InterpAbsDag_focus_abs_update_F hA huniq) $$ Hdag0 with ⟨HA_dag, Hdag_close⟩
    have hshr_mem_peek : InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ⊢@{IProp GF}
        ⌜∀ B ∈ Ω.abs, ∀ p ∈ wit.shrReqs B.id, ∃ snap, .loanShr p.1 snap ∈ B.entries⌝ ∗
        InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω := by
      unfold InterpAbsShrDagEager; iintro ⟨%hh, Hl⟩; isplitr; { ipureintro; exact hh.2.1 }; isplitr; { ipureintro; exact hh }; iexact Hl
    icases hshr_mem_peek $$ HshrDag with ⟨%hmem_s, HshrDag⟩
    icases (sm_interpAbsShrDagEager_focus_abs_update_F hA huniq) $$ HshrDag with ⟨HA_shr, Hshr_close⟩
    have hshr_nil_A : wit.shrReqs A.id = [] := wit.shrReqsNil A.id
    irevert HA_shr; rw [hshr_nil_A]; unfold OwnAbsShrEntryEager; iintro ⟨%_, HA_l, HA_nl⟩
    have hzip_g : (A.entries.zip (wit.F_abs_free A.id)).filter (fun p => !p.1.isLoanShr) =
        (pre.zip gsp).filter (fun p => !p.1.isLoanShr) ++ [(.borrowShr ℓ ty₁, g₁), (.borrowShr ℓ ty₂, g₂)] ++
        (suf.zip gss).filter (fun p => !p.1.isLoanShr) := by
      rw [hes, hgs_full, List.append_assoc, List.append_assoc, List.zip_append hglen_pre, List.zip_cons_cons,
          List.zip_cons_cons, List.filter_append, List.filter_cons, List.filter_cons, List.append_assoc]; simp [AbsProjEntry.isLoanShr]
    irevert HA_nl; rw [hzip_g]; iintro HA_nl
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ HA_nl with ⟨Hgp_s, Hgsuf⟩
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hgp_s with ⟨Hgpre, Hgb2⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hgb2 with ⟨Hg1, Hgb2'⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hgb2' with ⟨Hg2, _⟩
    have hg_shape : ∀ (ty : SymTy) (g : AbsEntryFrac),
        InterpAbsEntryF sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt (.borrowShr ℓ ty) g ⊢@{IProp GF}
          ⌜(g = .parked ∨ ∃ q : Qp, g = .shr q)⌝ ∗
          InterpAbsEntryF sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt (.borrowShr ℓ ty) g := by
      intro ty g; unfold InterpAbsEntryF; dsimp only
      cases wit.S.get? (wit.L ℓ) with
      | none => cases g <;> (iintro %hf; cases hf)
      | some pin =>
        cases g with
        | none | sub _ => iintro %hf; cases hf
        | parked => iintro H; isplitr; { ipureintro; exact Or.inl rfl }; iexact H
        | shr q => iintro H; isplitr; { ipureintro; exact Or.inr ⟨q, rfl⟩ }; iexact H
    icases hg_shape ty₁ g₁ $$ Hg1 with ⟨%hg1_sh, Hg1⟩
    icases hg_shape ty₂ g₂ $$ Hg2 with ⟨%hg2_sh, Hg2⟩
    have hg1_nsub : ∀ F_in, g₁ ≠ .sub F_in := fun F_in h => by
      rcases hg1_sh with rfl | ⟨_, rfl⟩ <;> cases h
    have hg2_nsub : ∀ F_in, g₂ ≠ .sub F_in := fun F_in h => by
      rcases hg2_sh with rfl | ⟨_, rfl⟩ <;> cases h
    have hf_shape : ∀ (j : Nat) (ty : SymTy) (f_j g_j : AbsEntryFrac),
        A.entries[j]? = some (.borrowShr ℓ ty) →
        (wit.F_abs A.id)[j]? = some f_j → (wit.F_abs_free A.id)[j]? = some g_j →
        (g_j = .parked ∨ ∃ q : Qp, g_j = .shr q) →
        f_j = .parked ∨ ∃ q : Qp, f_j = .shr q := by
      intro j ty f_j g_j he hf_j hg_j hg_sh
      have h0 := (hfAbsFree.2.2.1 A hA_mem).2.2.2 j (.borrowShr ℓ ty) he
      dsimp only at h0; rcases h0.2 with ⟨_, hfg⟩ | ⟨_, q₀, hfa, _⟩
      · rw [hf_j, hg_j, Option.some.injEq] at hfg; exact hfg ▸ hg_sh
      · rw [hf_j, Option.some.injEq] at hfa; exact Or.inr ⟨q₀, hfa⟩
    have hf1_sh : f₁ = .parked ∨ ∃ q₁ : Qp, f₁ = .shr q₁ :=
      hf_shape pre.length ty₁ f₁ g₁
        (by rw [hes, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp)
        (by rw [hfs_full, List.append_assoc, List.getElem?_append_right (by omega), hlen_pre]; simp)
        (by rw [hgs_full, List.append_assoc, List.getElem?_append_right (by omega), hglen_pre]; simp)
        hg1_sh
    have hf2_sh : f₂ = .parked ∨ ∃ q₂ : Qp, f₂ = .shr q₂ :=
      hf_shape (pre.length + 1) ty₂ f₂ g₂
        (by rw [hes, List.append_assoc, List.getElem?_append_right (by omega)]; simp)
        (by rw [hfs_full, List.append_assoc, List.getElem?_append_right (by omega)]; simp [hlen_pre])
        (by rw [hgs_full, List.append_assoc, List.getElem?_append_right (by omega)]; simp [hglen_pre])
        hg2_sh
    have hmerge_entry : ∀ g₁ g₂ : AbsEntryFrac,
        (g₁ = .parked ∨ ∃ q₁ : Qp, g₁ = .shr q₁) → (g₂ = .parked ∨ ∃ q₂ : Qp, g₂ = .shr q₂) →
        InterpAbsEntryF sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt (.borrowShr ℓ ty₁) g₁ -∗
        InterpAbsEntryF sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt (.borrowShr ℓ ty₂) g₂ -∗
        InterpAbsEntryF sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt (.borrowShr ℓ ty₁) (smDupMergeFrac g₁ g₂) := by
      intro x₁ x₂ hx₁ hx₂
      rcases hx₁ with rfl | ⟨q₁, rfl⟩ <;> rcases hx₂ with rfl | ⟨q₂, rfl⟩
      · iintro H1 _; iexact H1
      · iintro _ H2; irevert H2; unfold InterpAbsEntryF; dsimp only
        cases wit.S.get? (wit.L ℓ) with | none => iintro H2; iexact H2 | some pin => iintro H2; iexact H2
      · iintro H1 _; iexact H1
      · unfold InterpAbsEntryF; dsimp only [smDupMergeFrac]
        cases wit.S.get? (wit.L ℓ) with
        | none => iintro %hf; cases hf
        | some pin => iintro H1 H2; iapply ((pin.instFractionalTokOf γt (wit.L ℓ)).fractional q₁ q₂).2; iframe H1 H2
    ihave Hg_merged := hmerge_entry g₁ g₂ hg1_sh hg2_sh $$ Hg1 Hg2
    let f' := smDupMergeFrac f₁ f₂
    let g' := smDupMergeFrac g₁ g₂
    let fs' := fsp ++ [f'] ++ fss
    let gs' := gsp ++ [g'] ++ gss
    let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A.id then fs' else wit.F_abs id
    let F_abs_free' : AbsId → List AbsEntryFrac := fun id => if id == A.id then gs' else wit.F_abs_free id
    ihave hA'_shr : OwnAbsShrEntryEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt (wit.shrReqs A.id) A' gs' $$ [HA_l Hgpre Hg_merged Hgsuf]
    · rw [hshr_nil_A]; unfold OwnAbsShrEntryEager
      have hlen_g' : A'.entries.length = gs'.length := by dsimp only [A', es', gs']; simp [hglen_pre, hglen_suf]
      have hzip_l' : (A'.entries.zip gs').filter (fun p => p.1.isLoanShr) =
          (A.entries.zip (wit.F_abs_free A.id)).filter (fun p => p.1.isLoanShr) := by
        rw [hes, hgs_full]; dsimp only [A', es', gs']
        rw [List.append_assoc, List.append_assoc, List.zip_append hglen_pre, List.zip_cons_cons, List.zip_cons_cons,
            List.append_assoc, List.zip_append hglen_pre, List.zip_cons_cons]
        simp [List.filter_append, AbsProjEntry.isLoanShr]
      have hzip_nl' : (A'.entries.zip gs').filter (fun p => !p.1.isLoanShr) =
          (pre.zip gsp).filter (fun p => !p.1.isLoanShr) ++ [(.borrowShr ℓ ty₁, g')] ++
          (suf.zip gss).filter (fun p => !p.1.isLoanShr) := by
        dsimp only [A', es', gs']
        rw [List.append_assoc, List.zip_append hglen_pre, List.zip_cons_cons, List.filter_append, List.filter_cons, List.append_assoc]
        simp [AbsProjEntry.isLoanShr]
      isplitr; · ipureintro; exact hlen_g'
      isplitl [HA_l]; · rw [hzip_l']; iexact HA_l
      rw [hzip_nl']
      iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitr [Hgsuf]
      · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [Hgpre]; · iexact Hgpre
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hg_merged]; · iexact Hg_merged
        iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hgsuf
    have hshr_mem' : ∀ p ∈ wit.shrReqs A.id, ∃ snap, .loanShr p.1 snap ∈ A'.entries := fun p hp => by
      rw [wit.shrReqsNil A.id] at hp; cases hp
    ihave Hshr' := Hshr_close $$ %A' %gs' %⟨rfl, hshr_mem'⟩ hA'_shr
    -- `OwnAbsDagEntry`: `InterpAbsOutEntries` does not inspect `f_i : AbsEntryFrac`!
    have hlen_f' : A'.entries.length = fs'.length := by dsimp only [A', es', fs']; simp [hlen_pre, hlen_suf]
    have hcoh_upd : ProjSlotTyCoherent (Ω.updateAbs A.id (fun _ => A')) := fun σ r τ₁ τ₂ h1 h2 => by
      have hsub : ∀ τ, SymStateProjTyAt (Ω.updateAbs A.id (fun _ => A')) σ r τ → SymStateProjTyAt Ω σ r τ := fun τ hp => by
        rcases hp with ⟨B, hB, e, he, hm⟩ | ⟨hb, hreg⟩
        · rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact Or.inl ⟨B, hB0, e, he, hm⟩; exact Or.inl ⟨A, hA0, e, hsub_ent e he, hm⟩
        · refine Or.inr ⟨?_, hreg⟩; rcases hb with h1' | h2' | ⟨B, hB, e, he, hsub'⟩
          · exact Or.inl h1'
          · exact Or.inr (Or.inl h2')
          · rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact Or.inr (Or.inr ⟨B, hB0, e, he, hsub'⟩)
            exact Or.inr (Or.inr ⟨A, hA0, e, hsub_ent e he, hsub'⟩)
      exact hcoh_d σ r τ₁ τ₂ (hsub τ₁ h1) (hsub τ₂ h2)
    have hmut_upd : MutLoanSlotTyCoherent sc.env wit.L wit.U (Ω.updateAbs A.id (fun _ => A')) := fun B hB e he ℓ₀ v₀ heq hv => by
      obtain ⟨B0, hB0, he0⟩ : ∃ B0 ∈ Ω.abs, e ∈ B0.entries :=
        (hsub_abs B hB).elim (fun h => ⟨B, h, he⟩) (fun ⟨h1, h2⟩ => ⟨A, h2, h1 ▸ hsub_ent e he⟩)
      obtain ⟨τ₂, hpt, hcomp_m, hwf_sl, hmatch⟩ := hmut_d B0 hB0 e he0 ℓ₀ v₀ heq hv
      refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty ?_⟩
      · unfold loanMutEraseTyCompat at hcomp_m ⊢; simp only [Bool.and_eq_true, List.all_eq_true] at hcomp_m ⊢
        refine ⟨hcomp_m.1, fun C hC => ?_⟩; rcases hsub_abs C hC with hC0 | ⟨rfl, hA0⟩; exact hcomp_m.2 C hC0
        simp only [AbsProjEntry.loanMutEraseTyCompat, List.all_eq_true]
        exact fun e₁ he₁ => (List.all_eq_true.mp (hcomp_m.2 A hA0)) e₁ (hsub_ent e₁ he₁)
      · rcases hty with h1 | h2 | ⟨C, hC, e₁, he₁, hsub'⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · rcases hsub_abs C hC with hC0 | ⟨rfl, hA0⟩; exact Or.inr (Or.inr ⟨C, hC0, e₁, he₁, hsub'⟩)
          exact Or.inr (Or.inr ⟨A, hA0, e₁, hsub_ent e₁ he₁, hsub'⟩)
    have hloans_sub : ∀ ℓ₀ ∈ loansInAbs A', ℓ₀ ∈ Ω.allLoans := fun ℓ₀ hℓ₀ => by
      rw [mem_loansInAbs_iff] at hℓ₀; rw [mem_allLoans_iff_containsLoan]
      simp only [RegionAbs.containsLoan, List.any_eq_true] at hℓ₀; rcases hℓ₀ with ⟨e, he, hce⟩
      exact Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, hsub_ent e he, hce⟩⟩))
    have hio_upd : ∀ ℓ₀ ∈ (Ω.updateAbs A.id (fun _ => A')).allLoans, env_exec.innerOrigin ℓ₀ ∈ env_exec.usedOrigins := fun ℓ₀ hℓ₀ => by
      apply hio_d ℓ₀; rw [mem_allLoans_iff_containsLoan] at hℓ₀ ⊢
      rcases hℓ₀ with h1 | h2 | h3 | ⟨B, hB, hc⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · simp only [RegionAbs.containsLoan, List.any_eq_true] at hc; rcases hc with ⟨e, he, hce⟩
        rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact Or.inr (Or.inr (Or.inr ⟨B, hB0, List.any_eq_true.mpr ⟨e, he, hce⟩⟩))
        exact Or.inr (Or.inr (Or.inr ⟨A, hA0, List.any_eq_true.mpr ⟨e, hsub_ent e he, hce⟩⟩))
    ihave hA'_dag : OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx env_exec wit.edges A' fs' $$ [HA_dag]
    · irevert HA_dag; unfold OwnAbsDagEntry InterpAbsDagWand
      iintro ⟨%held, Hheld, %_, Hw⟩
      iexists held; isplitl [Hheld]; · iexact Hheld
      isplitr; · ipureintro; exact hlen_f'
      iintro %m_in %TermPost %Ψ Hh Hpool_i Hin Hwin Hpar HexIn Hwp
      have Hin_full : InterpAbsInEntries sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U m_in A'.entries ⊢@{IProp GF}
          InterpAbsInEntries sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U m_in A.entries := by
        rw [hes]; dsimp only [A', es']; unfold InterpAbsInEntries
        iintro H; icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ H with ⟨H12, H3⟩
        icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ H12 with ⟨H1, H2⟩
        iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitr [H3]
        · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [H1]; · iexact H1
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitl [H2]; { icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H2 with ⟨H2_hd, _⟩; iexact H2_hd }
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitl []; · unfold InterpAbsInEntry; itrivial
          iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
        · iexact H3
      irevert Hpar HexIn; dsimp only [A']; iintro Hpar HexIn
      ihave Hin' := Hin_full $$ Hin
      imod Hw $$ %m_in %TermPost %Ψ Hh Hpool_i Hin' Hwin Hpar HexIn Hwp with
        ⟨%m_out, %hdom, Hpool_o, Hout, Hwout, Hcons, HexOut, Hψ⟩
      imodintro; iexists m_out
      have hdom' : OutputKeyDom A' (wit.ectx.outWiresOf A'.id) (wit.ectx.retiredWires A'.id) m_out :=
        OutputKeyDom_mono (A := A) (A' := A') rfl (fun k hk => by
          have hout_eq : absOutKeys A = absOutKeys A' := by
            dsimp only [absOutKeys, A', es']; rw [hes]; simp [List.flatMap_append, absOutKeysOfEntry]
          rwa [← hout_eq]) hdom
      isplitr; · ipureintro; exact hdom'
      iframe Hpool_o Hwout Hcons HexOut Hψ
      irevert Hout; rw [hes, hfs_full]; iintro Hout
      icases (InterpAbsOutEntries_append sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes
          (U := wit.U) m_out (pre ++ [.borrowShr ℓ ty₁, .borrowShr ℓ ty₂]) suf (fsp ++ [f₁, f₂]) fss (by simp [hlen_pre])).1 $$ Hout with ⟨H12, H3⟩
      icases (InterpAbsOutEntries_append sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes
          (U := wit.U) m_out pre [.borrowShr ℓ ty₁, .borrowShr ℓ ty₂] fsp [f₁, f₂] hlen_pre).1 $$ H12 with ⟨H1, _⟩
      dsimp only [A', es', fs']
      iapply (InterpAbsOutEntries_append sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes
        (U := wit.U) m_out (pre ++ [.borrowShr ℓ ty₁]) suf (fsp ++ [f']) fss (by simp [hlen_pre])).2
      isplitr [H3]
      · iapply (InterpAbsOutEntries_append sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes
          (U := wit.U) m_out pre [.borrowShr ℓ ty₁] fsp [f'] hlen_pre).2
        isplitl [H1]; · iexact H1
        unfold InterpAbsOutEntries; isplitr; · ipureintro; rfl
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl []; · unfold InterpAbsOutEntry; itrivial
        iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact H3
    ihave Hdag' := Hdag_close $$ %A' %fs' %env_exec %⟨rfl, rfl, hcoh_upd, hmut_upd, hloans_sub, hio_upd, (fun _ h => h), (fun _ _ => rfl)⟩ hA'_dag
    -- `absEntryFracVal` conservation for `smDupMergeFrac f₁ f₂`
    have hf_val_sum : ∀ owns₀ L₀ ℓ_p,
        absEntryFracVal owns₀ L₀ ℓ_p (.borrowShr ℓ ty₁) f₁ + absEntryFracVal owns₀ L₀ ℓ_p (.borrowShr ℓ ty₂) f₂ =
        absEntryFracVal owns₀ L₀ ℓ_p (.borrowShr ℓ ty₁) f' := fun owns₀ L₀ ℓ_p => by
      dsimp only [f']
      rcases hf1_sh with rfl | ⟨q₁, rfl⟩ <;> rcases hf2_sh with rfl | ⟨q₂, rfl⟩
      · simp [smDupMergeFrac, absEntryFracVal]
      · simp [smDupMergeFrac, absEntryFracVal]
      · simp [smDupMergeFrac, absEntryFracVal]
      · dsimp only [smDupMergeFrac, absEntryFracVal]; by_cases hl : L₀ ℓ = ℓ_p <;> simp [hl, Qp.val_add]
    have hf_res_sum : ∀ owns₀ L₀ ℓ_p,
        absEntryResFracVal owns₀ L₀ ℓ_p (.borrowShr ℓ ty₁) f₁ + absEntryResFracVal owns₀ L₀ ℓ_p (.borrowShr ℓ ty₂) f₂ =
        absEntryResFracVal owns₀ L₀ ℓ_p (.borrowShr ℓ ty₁) f' := fun owns₀ L₀ ℓ_p => by
      cases f₁ <;> cases f₂ <;> simp [absEntryResFracVal, f', smDupMergeFrac]
    have hf_sb_sum : ∀ owns₀ L₀ ℓ_p,
        absEntrySymBShrFracVal owns₀ wit.Γ_symB L₀ ℓ_p (.borrowShr ℓ ty₁) f₁ + absEntrySymBShrFracVal owns₀ wit.Γ_symB L₀ ℓ_p (.borrowShr ℓ ty₂) f₂ =
        absEntrySymBShrFracVal owns₀ wit.Γ_symB L₀ ℓ_p (.borrowShr ℓ ty₁) f' := fun owns₀ L₀ ℓ_p => by
      cases f₁ <;> cases f₂ <;> simp [absEntrySymBShrFracVal, f', smDupMergeFrac]
    have hsum_eq : ∀ o L₀ ℓ_p, stateShrFracSumPhys o sc.env.krate (Ω.updateAbs A.id (fun _ => A')) wit.Γ_symB L₀ wit.F_loc wit.F_anon F_abs' ℓ_p wit.complSyms =
        stateShrFracSumPhys o sc.env.krate Ω wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := by
      intro o L₀ ℓ_p
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
      have hpΩ' : (Ω.updateAbs A.id (fun _ => A')).abs.Perm (A' :: (Ω.removeAbs A.id).abs) := by
        simpa [← hupd_eq] using cntPerm_updateAbsEntries_of_findAbs? es' hA huniq
      unfold stateShrFracSumPhys
      rw [show (Ω.updateAbs A.id (fun _ => A')).locals = Ω.locals from hupd_eq ▸ rfl,
          show (Ω.updateAbs A.id (fun _ => A')).anons = Ω.anons from hupd_eq ▸ rfl]
      congr 1; congr 1
      rw [os_rat_perm_sum_eq (hpΩ'.map _), os_rat_perm_sum_eq (hpΩ.map _),
          List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      have hrem_eq : ((Ω.removeAbs A.id).abs.map fun B => absEntriesShrFracSum o L₀ B.entries (F_abs' B.id) ℓ_p +
          absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p B.entries + absEntriesSymBShrFracSum o wit.Γ_symB L₀ B.entries (F_abs' B.id) ℓ_p) =
          ((Ω.removeAbs A.id).abs.map fun B => absEntriesShrFracSum o L₀ B.entries (wit.F_abs B.id) ℓ_p +
          absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p B.entries + absEntriesSymBShrFracSum o wit.Γ_symB L₀ B.entries (wit.F_abs B.id) ℓ_p) := by
        refine List.map_congr_left fun B hB => ?_; simp [F_abs', beq_false_of_ne (bne_iff_ne.mp (List.mem_filter.mp hB).2)]
      rw [hrem_eq]; congr 1
      have h1 : absEntriesShrFracSum o L₀ A'.entries (F_abs' A'.id) ℓ_p = absEntriesShrFracSum o L₀ A.entries (wit.F_abs A.id) ℓ_p := by
        dsimp only [A', es', F_abs', fs']; simp only [beq_self_eq_true, ↓reduceIte]
        rw [hes, hfs_full]
        have hlen_p2 : (pre ++ [.borrowShr ℓ ty₁, .borrowShr ℓ ty₂]).length = (fsp ++ [f₁, f₂]).length := by simp [hlen_pre]
        have hlen_p1 : (pre ++ [.borrowShr ℓ ty₁]).length = (fsp ++ [f']).length := by simp [hlen_pre]
        rw [absEntriesShrFracSum_append o L₀ _ suf _ fss hlen_p1, absEntriesShrFracSum_append o L₀ _ suf _ fss hlen_p2,
            absEntriesShrFracSum_append o L₀ pre _ fsp _ hlen_pre, absEntriesShrFracSum_append o L₀ pre _ fsp _ hlen_pre]
        simp only [absEntriesShrFracSum_cons, absEntriesShrFracSum_nil, Rat.add_zero]
        rw [← hf_val_sum o L₀ ℓ_p]; grind
      have h2 : absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p A'.entries = absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p A.entries := by
        dsimp only [A', es']; rw [hes]; simp [absProjBorrowsShrFracSum, Rat.add_zero]
      have h3 : absEntriesSymBShrFracSum o wit.Γ_symB L₀ A'.entries (F_abs' A'.id) ℓ_p =
          absEntriesSymBShrFracSum o wit.Γ_symB L₀ A.entries (wit.F_abs A.id) ℓ_p := by
        dsimp only [A', es', F_abs', fs']; simp only [beq_self_eq_true, ↓reduceIte]
        rw [hes, hfs_full]
        have hlen_p2 : (pre ++ [.borrowShr ℓ ty₁, .borrowShr ℓ ty₂]).length = (fsp ++ [f₁, f₂]).length := by simp [hlen_pre]
        have hlen_p1 : (pre ++ [.borrowShr ℓ ty₁]).length = (fsp ++ [f']).length := by simp [hlen_pre]
        rw [absEntriesSymBShrFracSum_append o wit.Γ_symB L₀ _ suf _ fss hlen_p1,
            absEntriesSymBShrFracSum_append o wit.Γ_symB L₀ _ suf _ fss hlen_p2,
            absEntriesSymBShrFracSum_append o wit.Γ_symB L₀ pre _ fsp _ hlen_pre,
            absEntriesSymBShrFracSum_append o wit.Γ_symB L₀ pre _ fsp _ hlen_pre]
        simp only [absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_nil, Rat.add_zero]
        rw [← hf_sb_sum o L₀ ℓ_p]; grind
      rw [h1, h2, h3]
    have hres_eq : ∀ o L₀ ℓ_p, stateResOnlyFracSum o (Ω.updateAbs A.id (fun _ => A')) L₀ wit.F_loc wit.F_anon F_abs' ℓ_p =
        stateResOnlyFracSum o Ω L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p := by
      intro o L₀ ℓ_p
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
      have hpΩ' : (Ω.updateAbs A.id (fun _ => A')).abs.Perm (A' :: (Ω.removeAbs A.id).abs) := by
        simpa [← hupd_eq] using cntPerm_updateAbsEntries_of_findAbs? es' hA huniq
      unfold stateResOnlyFracSum
      rw [show (Ω.updateAbs A.id (fun _ => A')).locals = Ω.locals from hupd_eq ▸ rfl,
          show (Ω.updateAbs A.id (fun _ => A')).anons = Ω.anons from hupd_eq ▸ rfl]
      congr 1
      rw [os_rat_perm_sum_eq (hpΩ'.map _), os_rat_perm_sum_eq (hpΩ.map _),
          List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      have hrem_eq : ((Ω.removeAbs A.id).abs.map fun B => absEntriesResFracSum o L₀ B.entries (F_abs' B.id) ℓ_p) =
          ((Ω.removeAbs A.id).abs.map fun B => absEntriesResFracSum o L₀ B.entries (wit.F_abs B.id) ℓ_p) := by
        refine List.map_congr_left fun B hB => ?_; simp [F_abs', beq_false_of_ne (bne_iff_ne.mp (List.mem_filter.mp hB).2)]
      rw [hrem_eq]; congr 1
      dsimp only [A', es', F_abs', fs']; simp only [beq_self_eq_true, ↓reduceIte]
      rw [hes, hfs_full]
      have hlen_p2 : (pre ++ [.borrowShr ℓ ty₁, .borrowShr ℓ ty₂]).length = (fsp ++ [f₁, f₂]).length := by simp [hlen_pre]
      have hlen_p1 : (pre ++ [.borrowShr ℓ ty₁]).length = (fsp ++ [f']).length := by simp [hlen_pre]
      rw [absEntriesResFracSum_append o L₀ _ suf _ fss hlen_p1,
          absEntriesResFracSum_append o L₀ _ suf _ fss hlen_p2,
          absEntriesResFracSum_append o L₀ pre _ fsp _ hlen_pre,
          absEntriesResFracSum_append o L₀ pre _ fsp _ hlen_pre]
      simp only [absEntriesResFracSum_cons, absEntriesResFracSum_nil, Rat.add_zero]
      rw [← hf_res_sum o L₀ ℓ_p]; grind
    have hshr_iff : ∀ ℓ_r, SymStateContainsBorrowShr (Ω.updateAbs A.id (fun _ => A')) ℓ_r ↔ SymStateContainsBorrowShr Ω ℓ_r := by
      rw [← hupd_eq]; intro ℓ_r; constructor <;> rintro (h | h | ⟨B, hB, e, he, hm⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rw [hupd_eq] at hB; rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
        · exact Or.inr (Or.inr ⟨B, hB0, e, he, hm⟩)
        · exact Or.inr (Or.inr ⟨A, hA0, e, hsub_ent e he, hm⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · by_cases hid : B.id = A.id
        · have hBA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hB hid; subst B
          rw [hes, List.mem_append, List.mem_append, List.mem_cons, List.mem_singleton] at he
          rw [hupd_eq]
          have hA'_mem : A' ∈ Ω.abs.map (fun B => if B.id == A.id then A' else B) :=
            List.mem_map.mpr ⟨A, hA_mem, by simp⟩
          rcases he with (h1 | (rfl | rfl)) | h2
          · exact Or.inr (Or.inr ⟨A', hA'_mem, e, List.mem_append_left _ (List.mem_append_left _ h1), hm⟩)
          · exact Or.inr (Or.inr ⟨A', hA'_mem, .borrowShr ℓ ty₁, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), hm⟩)
          · exact Or.inr (Or.inr ⟨A', hA'_mem, .borrowShr ℓ ty₁, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), hm⟩)
          · exact Or.inr (Or.inr ⟨A', hA'_mem, e, List.mem_append_right _ h2, hm⟩)
        · rw [hupd_eq]; exact Or.inr (Or.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hid]⟩, e, he, hm⟩)
    have hsh_tr : ∀ ℓ_r ℓ_p, RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms →
        RootShrShadowed sc.env.krate wit.S.ownsSnapFn (Ω.updateAbs A.id (fun _ => A')) wit.Γ_symB wit.L wit.F_loc wit.F_anon F_abs' ℓ_r ℓ_p wit.complSyms := by
      intro ℓ_r ℓ_p ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩
      refine ⟨⟨fun x v hx => (hl x v (by simpa [hupd_eq] using hx)).imp id (hshr_iff ℓ_r).mpr,
        fun u v hu => (ha u v (by simpa [hupd_eq] using hu)).imp id (hshr_iff ℓ_r).mpr,
        fun B hB => ?_, hcp.imp id (hshr_iff ℓ_r).mpr⟩,
       ⟨fun ℓ_v hne hL => by
          rw [show stateShrFracSumSym (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) sc.env.krate (Ω.updateAbs A.id (fun _ => A')) wit.Γ_symB
                wit.F_loc wit.F_anon F_abs' ℓ_v wit.complSyms =
              stateShrFracSumSym (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) sc.env.krate Ω wit.Γ_symB
                wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms from hsum_eq _ id ℓ_v]
          exact (hs ℓ_v hne hL).imp id (hshr_iff ℓ_r).mpr,
        fun ℓ_v hne hL => by rw [hres_eq _ id ℓ_v]; exact hr ℓ_v hne hL⟩⟩
      rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
      · by_cases hid : B.id = A.id
        · have hBA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hB0 hid; subst hBA
          rcases hab A hA0 with h0 | hsh
          · left; have hpb0 : absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p A.entries = 0 := by grind
            have hsb0 : absEntriesSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L A.entries (wit.F_abs A.id) ℓ_p = 0 := by grind
            have hpb' : absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p A'.entries = 0 := by
              dsimp only [A', es']; rw [hes] at hpb0; simp [absProjBorrowsShrFracSum] at hpb0 ⊢; exact hpb0
            have hsb' : absEntriesSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L A'.entries (F_abs' A.id) ℓ_p = 0 := by
              dsimp only [A', es', F_abs', fs']; simp only [beq_self_eq_true, ↓reduceIte]
              rw [hes, hfs_full] at hsb0
              have hlen_p2 : (pre ++ [.borrowShr ℓ ty₁, .borrowShr ℓ ty₂]).length = (fsp ++ [f₁, f₂]).length := by simp [hlen_pre]
              have hlen_p1 : (pre ++ [.borrowShr ℓ ty₁]).length = (fsp ++ [f']).length := by simp [hlen_pre]
              rw [absEntriesSymBShrFracSum_append _ _ _ _ suf _ fss hlen_p2,
                  absEntriesSymBShrFracSum_append _ _ _ pre _ fsp _ hlen_pre] at hsb0
              rw [absEntriesSymBShrFracSum_append _ _ _ _ suf _ fss hlen_p1,
                  absEntriesSymBShrFracSum_append _ _ _ pre _ fsp _ hlen_pre]
              simp only [absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_nil, Rat.add_zero] at hsb0 ⊢
              rw [← hf_sb_sum wit.S.ownsSnapFn wit.L ℓ_p]; grind
            rw [hpb', hsb', Rat.add_zero]
          · exact Or.inr ((hshr_iff ℓ_r).mpr hsh)
        · simpa [F_abs', beq_false_of_ne hid] using (hab B hB0).imp id (hshr_iff ℓ_r).mpr
      · rcases hab A hA0 with h0 | hsh
        · left
          have hpb0 : absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p A.entries = 0 := by grind
          have hsb0 : absEntriesSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L A.entries (wit.F_abs A.id) ℓ_p = 0 := by grind
          have hpb' : absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p A'.entries = 0 := by
            dsimp only [A', es']; rw [hes] at hpb0; simp [absProjBorrowsShrFracSum] at hpb0 ⊢; exact hpb0
          have hsb' : absEntriesSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L A'.entries (F_abs' A'.id) ℓ_p = 0 := by
            dsimp only [A', es', F_abs', fs']; simp only [beq_self_eq_true, ↓reduceIte]
            rw [hes, hfs_full] at hsb0
            have hlen_p2 : (pre ++ [.borrowShr ℓ ty₁, .borrowShr ℓ ty₂]).length = (fsp ++ [f₁, f₂]).length := by simp [hlen_pre]
            have hlen_p1 : (pre ++ [.borrowShr ℓ ty₁]).length = (fsp ++ [f']).length := by simp [hlen_pre]
            rw [absEntriesSymBShrFracSum_append _ _ _ _ suf _ fss hlen_p2,
                absEntriesSymBShrFracSum_append _ _ _ pre _ fsp _ hlen_pre] at hsb0
            rw [absEntriesSymBShrFracSum_append _ _ _ _ suf _ fss hlen_p1,
                absEntriesSymBShrFracSum_append _ _ _ pre _ fsp _ hlen_pre]
            simp only [absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_nil, Rat.add_zero] at hsb0 ⊢
            rw [← hf_sb_sum wit.S.ownsSnapFn wit.L ℓ_p]; grind
          rw [hpb', hsb', Rat.add_zero]
        · exact Or.inr ((hshr_iff ℓ_r).mpr hsh)
    obtain ⟨ledger', hLed, hsn_led, hled_tr⟩ := os_localLedger_transport_full wit.ledger
      (fun e _ =>
        { e with
            hosted := (let ⟨h, hr⟩ := e.hosted; ⟨h, by cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hupd_eq] using hr⟩),
            hsum := by rw [hsum_eq]; exact e.hsum,
            hshadow := hsh_tr e.ℓ_root e.ℓ_phys e.hshadow })
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ ⟨h, sn, hr⟩ => ⟨h, sn, by cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hupd_eq] using hr⟩)
    have hqret' : ∀ e ∈ ledger'.entries, e.q_ret.isSome = true := fun e' he' => by
      obtain ⟨e, he, rfl⟩ := hled_tr e' he'; exact hqret e he
    have hlocSide' : wit.localShrSide.Covers ledger' (some wit.callShrBag.addrPins) :=
      LocalShrSidecar.Covers.of_addrPins
        (fun e' he' => by obtain ⟨e, he, rfl⟩ := hled_tr e' he'; exact hlocSide.1 e he)
        hlocSide.2
    obtain ⟨hbagRet', hbagParked', hfAbsFree'⟩ := sm_callShrBag_dupSharedBorrow wit.callShrBag
      hA hwf.partialWF.allUniqueAbs hes wit.callShrBagRetPinned wit.callShrBagParkedPinned hfAbsFree
      hfs_full hlen_pre hgs_full hglen_pre hg1_nsub hg2_nsub
    let bag' := wit.callShrBag.dupSharedBorrow A.id pre.length
    have hbagSub' : ∀ s ∈ bag'.subpins,
        (∀ ℓ₀, s.e_half.valSym.containsBorrowShrRes ℓ₀ = true → (wit.S.get? (wit.L ℓ₀)).isSome = true) ∧
        (∀ ℓ₀, (s.e_half.inner.containsLoanShr ℓ₀ = true ∨ s.e_half.inner.containsBorrowShrRes ℓ₀ = true) →
          (wit.S.get? (wit.L ℓ₀)).isSome = true) := wit.callShrSubpinsPinned
    have hsymBFree' : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free bag' := hsymBFree
    have hbag_canc : ∀ ℓ_r, bag'.cancelledFracSym ℓ_r = wit.callShrBag.cancelledFracSym ℓ_r :=
      wit.callShrBag.dupSharedBorrow_cancelledFracSym A.id pre.length
    obtain ⟨absLedger', hAbsLed, habs_tr⟩ := wit.absLedger.transport_congr_full
      (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω.updateAbs A.id (fun _ => A'))
      (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := F_abs')
      (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms) (cancelledSym₂ := bag'.cancelledFracSym)
      (fun _ ⟨B, hB, sn, hs⟩ => by rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact ⟨B, hB0, sn, hs⟩; exact ⟨A, hA0, sn, hsub_ent _ hs⟩)
      (fun e _ => e.hL) (fun e _ => e.hS)
      (fun e _ ⟨B, hB, hid, sn, hs⟩ => by
        by_cases hBA : B.id = A.id
        · have hEq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hB hBA; subst hEq
          have hs' : .loanShr e.ℓ_root sn ∈ A'.entries := by
            rw [hes, List.mem_append, List.mem_append, List.mem_cons, List.mem_singleton] at hs
            dsimp only [A', es']; rcases hs with (h1 | (hc | hc)) | h2
            · exact List.mem_append_left _ (List.mem_append_left _ h1)
            · cases hc
            · cases hc
            · exact List.mem_append_right _ h2
          exact ⟨A', by simp only [SymState.updateAbs, List.mem_map]; exact ⟨A, hA_mem, by simp⟩, hid, sn, hs'⟩
        · exact ⟨B, by simp only [SymState.updateAbs, List.mem_map]; exact ⟨B, hB, by simp [beq_false_of_ne hBA]⟩, hid, sn, hs⟩)
      (fun e _ B hB hid hc q hqt => by rw [wit.shrReqsNil e.aid] at hqt; cases hqt)
      (fun e _ => by rw [hsum_eq, hbag_canc])
    have habsSide' : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) (some bag'.addrPins) :=
      AbsShrSidecar.Covers.of_addrPins (fun p' hp' => by
        simp only [List.mem_map] at hp'; rcases hp' with ⟨e', he', rfl⟩
        obtain ⟨e, he, haid, hr, hp, hpin⟩ := habs_tr e' he'
        obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide.1 (e.aid, e.ℓ_root, e.ℓ_phys, e.pin) (List.mem_map_of_mem he)
        exact ⟨s, hs, s1.trans haid.symm, s2.trans hr.symm, s3.trans hp.symm, s4.trans hpin.symm⟩) habsSide.2
    have hwpu := sm_wire_pin_uns_updateEntries hwf.partialWF.allUniqueAbs hA
      hsub_ent (fun ℓ₀ v₀ => ⟨fun h => hsub_ent _ h, fun h => by
        rw [hes, List.mem_append, List.mem_append, List.mem_cons, List.mem_singleton] at h
        dsimp only [es']; rcases h with (h1 | (hc | hc)) | h2
        · exact List.mem_append_left _ (List.mem_append_left _ h1)
        · cases hc
        · cases hc
        · exact List.mem_append_right _ h2⟩)
      (fun ℓ₀ ty₀ => ⟨fun h => hsub_ent _ h, fun h => by
        rw [hes, List.mem_append, List.mem_append, List.mem_cons, List.mem_singleton] at h
        dsimp only [es']; rcases h with (h1 | (hc | hc)) | h2
        · exact List.mem_append_left _ (List.mem_append_left _ h1)
        · cases hc
        · cases hc
        · exact List.mem_append_right _ h2⟩)
      hsn_led hwire hpin_all huns
    ihave HanonMut' := sm_anonMutPayloads_abs_upd wit.anonTy? wit.placePin wit.anonApp?
      rfl rfl rfl (fun _ _ _ _ _ hf0 hr0 => ⟨_, sm_findLoanShr?_hole_congr rfl rfl hf0, rfl, hr0⟩)
      rfl rfl wit.llbcAnon $$ HanonMut
    let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt ((Ω.updateAbs A.id (fun _ => A')).crateStaticView sc.sglobSig) :=
      { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
        inView := fun x hx => by simpa [SymState.getStaticLoan?, ← hupd_eq] using wit.statRes.inView x hx
        covers := fun ℓ₀ τ₀ hs => wit.statRes.covers ℓ₀ τ₀ (by simpa [SymState.crateStaticView, SymState.getStaticLoan?, ← hupd_eq] using hs) }
    obtain ⟨dynStatRes', hDyn⟩ := wit.dynStatRes.transport_congr
      (fun _ _ h _ => by simpa [SymState.getStaticLoan?, ← hupd_eq] using h) (fun _ _ _ => rfl) (fun _ _ h => h.hpin) (fun _ _ h => h.hstat)
    let wit' : CharonStateWit sc γt (Ω.updateAbs A.id (fun _ => A')) env_exec :=
      { wit with F_abs := F_abs', F_abs_free := F_abs_free',
        callShrBag := bag', callShrBagRetPinned := hbagRet', callShrBagParkedPinned := hbagParked',
        callShrSubpinsPinned := hbagSub',
        ledger := ledger', absLedger := absLedger', statRes := statRes', dynStatRes := dynStatRes' }
    have hExt_dup_ok : ∀ ℓ₀ τ₀ q₀,
        (.borrowShr ℓ₀ τ₀, .shr q₀) ∈
          ((Ω.findAbs? aid).map (·.entries) |>.getD []).zip (wit.F_abs aid) →
        ¬ Ω.containsLoanShr ℓ₀ →
        (.borrowShr ℓ₀ τ₀, .shr q₀) ∈
          (((Ω.updateAbs A.id (fun _ => A')).findAbs? aid).map (·.entries) |>.getD []).zip fs' := by
      intro ℓ₀ τ₀ q₀ hmem hno_l
      have hne_ℓ : ℓ₀ ≠ ℓ := fun heq => hno_l (heq ▸ _hloan_s)
      have hfind_A' : (Ω.updateAbs A.id (fun _ => A')).findAbs? aid = some A' := by
        rw [← hupd_eq]
        suffices aux : ∀ (xs : List RegionAbs), xs.find? (·.id == aid) = some A →
            (xs.map fun B => if B.id == aid then { B with entries := es' } else B).find? (·.id == aid) = some A' from
          aux Ω.abs hA
        intro xs hA0; induction xs with
        | nil => simp at hA0
        | cons B Bs ih =>
          simp only [List.find?_cons, List.map_cons] at hA0 ⊢
          cases hb : B.id == aid
          · simp only [hb] at hA0 ⊢; exact ih hA0
          · simp only [hb, Option.some.injEq] at hA0; subst hA0; simp [A', es', hAid, beq_iff_eq.mp hb]
      rw [hA, hfind_A'] at hmem ⊢
      dsimp only [Option.map, Option.getD] at hmem ⊢
      rw [← hAid] at hmem
      rw [hes, hfs_full, List.append_assoc, List.append_assoc, List.zip_append hlen_pre] at hmem
      rw [List.zip_cons_cons, List.zip_cons_cons] at hmem
      dsimp only [A', es', fs']
      rw [List.append_assoc, List.zip_append hlen_pre, List.zip_cons_cons]
      rcases List.mem_append.mp hmem with h1 | h2
      · exact List.mem_append_left _ h1
      · rcases List.mem_cons.mp h2 with heq1 | h2'
        · injection heq1 with ha _; injection ha with hℓ _; exact absurd hℓ hne_ℓ
        · rcases List.mem_cons.mp h2' with heq2 | h3
          · injection heq2 with ha _; injection ha with hℓ _; exact absurd hℓ hne_ℓ
          · exact List.mem_append_right _ (.tail _ h3)
    imodintro; iexists env_exec; iframe Hpool Hψ
    have hp6' : CharonPass6Coh sc γt (Ω.updateAbs A.id (fun _ => A')) env_exec wit' :=
      { slotResWitSome := hp6.slotResWitSome
        ledgerPolyCompat := fun e' he' => by obtain ⟨e, he, rfl⟩ := hled_tr e' he'; exact hp6.ledgerPolyCompat e he
        absShrAligned := fun B hB ℓ₀ sn hsn => by
          rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
          · exact hp6.absShrAligned B hB0 ℓ₀ sn hsn
          · exact hp6.absShrAligned A hA0 ℓ₀ sn (hsub_ent _ hsn)
        endableFlatMut := fun B hB hce ℓ₀ v₀ ty₀ hm => by
          rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
          · exact hp6.endableFlatMut B hB0 hce ℓ₀ v₀ ty₀ hm
          · exact hp6.endableFlatMut A hA0 hce ℓ₀ v₀ ty₀ (hsub_ent _ hm)
        opaqueBagCoh := ⟨hp6.opaqueBagCoh.1, fun e he =>
          let ⟨hid, ⟨h, hr⟩, hu⟩ := hp6.opaqueBagCoh.2 e he
          ⟨hid, ⟨h, by cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hupd_eq] using hr⟩,
           fun h' τ' hr' => hu h' τ' (by cases h' <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hupd_eq] using hr')⟩⟩ }
    have hAid_eq : Ω.updateAbsEntries aid (pre ++ [.borrowShr ℓ ty₁] ++ suf) = Ω.updateAbs A.id (fun _ => A') := by
      rw [← hAid, ← hupd_eq]
    rw [hAid_eq]
    iapply (CharonStateInterp_intro wit'); unfold CharonStateInterpBody
    isplitr; { ipureintro; exact hupd_eq ▸ hwf' }; isplitr; { ipureintro; exact hupd_eq ▸ hcoh' }; isplitr; { ipureintro; exact hupd_eq ▸ hinj' }
    isplitr; · ipureintro; exact ⟨hwpu.1, hwpu.2.1, hwpu.2.2, hupd_eq ▸ hsbLeaf',
      hqret', hlocSide', habsSide', hsymBFree', hupd_eq ▸ hfAbsFree', hp6',
      by simpa only [← hAid, ← hupd_eq] using hExtPin hwf wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired fs' (by simpa only [hAid_eq] using hExt_dup_ok) hextPin⟩
    isplitr; { iexact Hsglob }; isplitl [Hloc]; { iexact Hloc }; isplitl [Han]; { iexact Han }
    isplitl [Hpoly]; { iexact Hpoly }; isplitl [HanonMut']; { iexact HanonMut' }
    isplitr; · iapply (os_boxDerefPtrCoherence_congr_loc_an sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon (hupd_eq ▸ rfl) (hupd_eq ▸ rfl)); iexact Hbdp
    isplitl [Hdag']; { iexact Hdag' }; isplitl [Hshr']; { iexact Hshr' }; isplitl [Hbag]; { iapply (wit.callShrBag.dupSharedBorrow_inv A.id pre.length).1; iexact Hbag }
    isplitl [Hled]; { iapply hLed; iexact Hled }; isplitl [HabsLed]; { iapply hAbsLed; iexact HabsLed }
    isplitl [Hstat]; { iexact Hstat }; isplitl [Hdyn]; { iapply hDyn; iexact Hdyn }; iframe Hcomp Hlb Hret

/-- Phase-2 soundness of `.clearAbs aid` via `CharonStateInterp_clearAbs_fire_withExtPin`. -/
theorem StateRelSound_clearAbs_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extPin : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω : SymState} {A : RegionAbs}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hempty : A.entries = []) (hparents : A.parents = []) (hcanEnd : A.canEnd = true)
    (hnoWaiter : ∀ C ∈ Ω.abs, A.id ∉ C.parents)
    (hExtPin : StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes U edges ectx F_abs shrReqs extShrRetired,
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
      extPin (Ω.removeAbs A.id) L S slotRes U edges (ectx.clearAbs A.id) F_abs shrReqs extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (execEndAbsBack sc.ctx A.id [] [] [] env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
      NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr (Ω.removeAbs A.id) env' extPin ∗
      Ψ env' := by
  iintro Hint Hpool Hwp
  icases (CharonStateInterp_stateWF sc γt γf fr Ω env_exec extPin) $$ Hint with ⟨%hwf, Hint⟩
  have hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.removeAbs A.id) :=
    hwf.stateRelStep (.clearAbs hA huniq hempty hparents hcanEnd hnoWaiter)
  iapply (CharonStateInterp_clearAbs_fire_withExtPin sc γt γf fr Ω env_exec hA huniq hempty hparents
    hcanEnd hnoWaiter hwf' extPin (hExtPin hwf)) $$ Hint Hpool Hwp

end UnconditionalPhase2Merge

/-! ## Section 2: Phase-2 DAG Merge Rules (`mergeAbs` & `mergeParentChild`) -/

section Phase2MergeStepSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sm_rat_sum_eq_zero {α : Type _} (xs : List α) (f : α → Rat)
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, h x (.head _),
      ih (fun y hy => h y (.tail _ hy)), Rat.zero_add]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sm_rat_sum_map_add {α : Type _} (xs : List α) (f g : α → Rat) :
    (xs.map fun a => f a + g a).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sm_map_attach_shrBorrowsInVal (fs : List SymVal) :
    (fs.attach.flatMap fun ⟨f, _⟩ => shrBorrowsInVal f) = fs.flatMap shrBorrowsInVal := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [List.attach_cons, List.flatMap_map, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem typedValShrFracSumList_nonneg (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (F : BorShrFracMap) (ℓ_p : LLBC.Loan) :
    ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy),
      0 ≤ typedValShrFracSumList krate L R F ℓ_p k fs τs := by
  intro k fs τs; induction fs generalizing k τs with
  | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] <;> exact (Rat.le_refl : (0 : Rat) ≤ 0)
  | cons f fs ih =>
    cases τs with
    | nil => rw [typedValShrFracSumList.eq_def]; exact (Rat.le_refl : (0 : Rat) ≤ 0)
    | cons t ts =>
      rw [typedValShrFracSumList.eq_def]
      exact Rat.add_nonneg (typedValShrFracSum_nonneg krate L R ℓ_p f (F.atIdx k) t) (ih (k + 1) ts)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem absProjBorrowsShrFracSum_nonneg (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) (es : List AbsProjEntry) :
    0 ≤ absProjBorrowsShrFracSum krate Γ_symB L ℓ_p es :=
  sm_rat_sum_nonneg_loc es _ fun e _ => by
    cases e with
    | projBorrows σ _ R =>
      dsimp only
      cases Γ_symB.get? σ with
      | none => exact (Rat.le_refl : (0 : Rat) ≤ 0)
      | some entry =>
        exact Rat.add_nonneg (typedValShrFracSum_nonneg krate L R ℓ_p _ _ _)
          (symBInnerFracSum_nonneg krate L R ℓ_p _)
    | _ => exact (Rat.le_refl : (0 : Rat) ≤ 0)

/-- Collect all `.borrowShr` root loan IDs inside a `SymBInnerSnap` tree. -/
def smSymBInnerLoans : SymBInnerSnap → List LLBC.Loan
  | .none => []
  | .shr v_in _ sub _ _ _ => shrBorrowsInVal v_in ++ smSymBInnerLoans sub
  | .fields ss => ss.attach.flatMap fun ⟨s, hs⟩ =>
      have := list_mem_sizeOf_lt hs
      smSymBInnerLoans s
termination_by s => sizeOf s

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sm_map_attach_symBInnerLoans (ss : List SymBInnerSnap) :
    (ss.attach.flatMap fun ⟨s, _⟩ => smSymBInnerLoans s) = ss.flatMap smSymBInnerLoans := by
  induction ss with | nil => rfl | cons s ss ih => simp [List.attach_cons, List.flatMap_map, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sm_mem_symBInnerLoans_of_symBInnerFracSumCore_pos (krate : Crate)
    (R : List RegionVar) (ℓ_r : LLBC.Loan) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      0 < symBInnerFracSumCore krate id R ℓ_r snap v_sym τ →
      ℓ_r ∈ smSymBInnerLoans snap := by
  intro snap v_sym τ hpos
  induction snap using SymBInnerSnap.ind generalizing v_sym τ with
  | none => rw [symBInnerFracSumCore.eq_def] at hpos; exact absurd hpos (by decide)
  | shr v_in F_in sub _ _ _ ih =>
    rw [symBInnerFracSumCore.eq_def] at hpos; dsimp only at hpos
    cases ovsStripPatterns τ with
    | ref _ innerTy k =>
      cases k with
      | Mut => exact absurd hpos (by decide)
      | Shared =>
        rw [smSymBInnerLoans.eq_def, List.mem_append]
        have h1 := typedValShrFracSum_nonneg krate id R ℓ_r v_in F_in innerTy
        have h2 := symBInnerFracSumCore_nonneg krate id R ℓ_r sub v_in innerTy
        by_cases hp1 : 0 < typedValShrFracSum krate id R F_in ℓ_r v_in innerTy
        · left
          suffices aux : ∀ (v_in : SymVal) (F_in : BorShrFracMap) (innerTy : SymTy),
              0 < typedValShrFracSum krate id R F_in ℓ_r v_in innerTy → ℓ_r ∈ shrBorrowsInVal v_in from
            aux v_in F_in innerTy hp1
          intro v_in F_in innerTy hp1
          induction v_in using SymVal.ind generalizing F_in innerTy with
          | borrowShr ℓ₀ _ =>
            rw [typedValShrFracSum.eq_def] at hp1; dsimp only at hp1
            cases ovsStripPatterns innerTy with
            | ref ρ₀ _ rk =>
              cases rk with
              | Mut => exact absurd hp1 (by decide)
              | Shared =>
                split at hp1
                · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; subst hc; simp [shrBorrowsInVal]
                · exact absurd hp1 (by decide)
            | _ => exact absurd hp1 (by decide)
          | box _ ihv =>
            rw [typedValShrFracSum.eq_def] at hp1; dsimp only at hp1
            cases ovsStripPatterns innerTy with
            | box innerTy' => simpa [shrBorrowsInVal] using ihv F_in.atInner innerTy' hp1
            | _ => exact absurd hp1 (by decide)
          | tuple fs ihv =>
            rw [typedValShrFracSum.eq_def] at hp1; dsimp only at hp1
            have hfl : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
                (∀ g ∈ gs, ∀ F' t', 0 < typedValShrFracSum krate id R F' ℓ_r g t' → ℓ_r ∈ shrBorrowsInVal g) →
                0 < typedValShrFracSumList krate id R F_in ℓ_r k gs τs → ℓ_r ∈ gs.flatMap shrBorrowsInVal := by
              intro k gs τs hih hlp; induction gs generalizing k τs with
              | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] at hlp <;> exact absurd hlp (by decide)
              | cons g gs ihg =>
                cases τs with
                | nil => rw [typedValShrFracSumList.eq_def] at hlp; exact absurd hlp (by decide)
                | cons t ts =>
                  rw [typedValShrFracSumList.eq_def] at hlp
                  have ha := typedValShrFracSum_nonneg krate id R ℓ_r g (F_in.atIdx k) t
                  have hb := typedValShrFracSumList_nonneg krate id R F_in ℓ_r (k + 1) gs ts
                  rw [List.flatMap_cons, List.mem_append]
                  by_cases hga : 0 < typedValShrFracSum krate id R (F_in.atIdx k) ℓ_r g t
                  · exact Or.inl (hih g (.head _) _ _ hga)
                  · exact Or.inr (ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) (by grind))
            simp only [shrBorrowsInVal, sm_map_attach_shrBorrowsInVal]
            cases ovsStripPatterns innerTy with
            | tuple τs => exact hfl 0 fs τs ihv hp1
            | adt id rs ts cs trs =>
              dsimp only at hp1; cases structFieldSymTys? krate id rs ts cs trs with
              | none => exact absurd hp1 (by decide)
              | some fTys => exact hfl 0 fs fTys ihv hp1
            | _ => exact absurd hp1 (by decide)
          | variant tyId vid disc fs ihv =>
            rw [typedValShrFracSum.eq_def] at hp1; dsimp only at hp1
            have hfl : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
                (∀ g ∈ gs, ∀ F' t', 0 < typedValShrFracSum krate id R F' ℓ_r g t' → ℓ_r ∈ shrBorrowsInVal g) →
                0 < typedValShrFracSumList krate id R F_in ℓ_r k gs τs → ℓ_r ∈ gs.flatMap shrBorrowsInVal := by
              intro k gs τs hih hlp; induction gs generalizing k τs with
              | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] at hlp <;> exact absurd hlp (by decide)
              | cons g gs ihg =>
                cases τs with
                | nil => rw [typedValShrFracSumList.eq_def] at hlp; exact absurd hlp (by decide)
                | cons t ts =>
                  rw [typedValShrFracSumList.eq_def] at hlp
                  have ha := typedValShrFracSum_nonneg krate id R ℓ_r g (F_in.atIdx k) t
                  have hb := typedValShrFracSumList_nonneg krate id R F_in ℓ_r (k + 1) gs ts
                  rw [List.flatMap_cons, List.mem_append]
                  by_cases hga : 0 < typedValShrFracSum krate id R (F_in.atIdx k) ℓ_r g t
                  · exact Or.inl (hih g (.head _) _ _ hga)
                  · exact Or.inr (ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) (by grind))
            simp only [shrBorrowsInVal, sm_map_attach_shrBorrowsInVal]
            cases ovsStripPatterns innerTy with
            | adt tyId' rs ts cs trs =>
              dsimp only at hp1; split at hp1
              · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
                | none => exact absurd hp1 (by decide)
                | some vTys => exact hfl 0 fs vTys ihv hp1
              · exact absurd hp1 (by decide)
            | _ => exact absurd hp1 (by decide)
          | array _ es ihv | slice _ es ihv =>
            rw [typedValShrFracSum.eq_def] at hp1; dsimp only at hp1
            have hfl : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
                (∀ g ∈ gs, ∀ F' t', 0 < typedValShrFracSum krate id R F' ℓ_r g t' → ℓ_r ∈ shrBorrowsInVal g) →
                0 < typedValShrFracSumList krate id R F_in ℓ_r k gs τs → ℓ_r ∈ gs.flatMap shrBorrowsInVal := by
              intro k gs τs hih hlp; induction gs generalizing k τs with
              | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] at hlp <;> exact absurd hlp (by decide)
              | cons g gs ihg =>
                cases τs with
                | nil => rw [typedValShrFracSumList.eq_def] at hlp; exact absurd hlp (by decide)
                | cons t ts =>
                  rw [typedValShrFracSumList.eq_def] at hlp
                  have ha := typedValShrFracSum_nonneg krate id R ℓ_r g (F_in.atIdx k) t
                  have hb := typedValShrFracSumList_nonneg krate id R F_in ℓ_r (k + 1) gs ts
                  rw [List.flatMap_cons, List.mem_append]
                  by_cases hga : 0 < typedValShrFracSum krate id R (F_in.atIdx k) ℓ_r g t
                  · exact Or.inl (hih g (.head _) _ _ hga)
                  · exact Or.inr (ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) (by grind))
            simp only [shrBorrowsInVal, sm_map_attach_shrBorrowsInVal]
            cases ovsStripPatterns innerTy with
            | array elemTy' _ | slice elemTy' =>
              try (exact hfl 0 es _ ihv hp1)
              all_goals exact absurd hp1 (by decide)
            | _ => exact absurd hp1 (by decide)
          | _ => rw [typedValShrFracSum.eq_def] at hp1; exact absurd hp1 (by decide)
        · right; exact ih v_in innerTy (by grind)
    | _ => exact absurd hpos (by decide)
  | fields ss ih =>
    have hlist : ∀ (ss' : List SymBInnerSnap) (fs' : List SymVal) (τs' : List SymTy),
        (∀ s ∈ ss', s ∈ ss) → 0 < symBInnerFracSumListCore krate id R ℓ_r ss' fs' τs' →
        ℓ_r ∈ ss.flatMap smSymBInnerLoans := by
      intro ss' fs' τs' hsub hl; induction ss' generalizing fs' τs' with
      | nil => cases fs' <;> cases τs' <;> rw [symBInnerFracSumListCore.eq_def] at hl <;> exact absurd hl (by decide)
      | cons s ss₀ ihs =>
        cases fs' with | nil => rw [symBInnerFracSumListCore.eq_def] at hl; exact absurd hl (by decide) | cons f fs₀ =>
        cases τs' with | nil => rw [symBInnerFracSumListCore.eq_def] at hl; exact absurd hl (by decide) | cons t ts₀ =>
        rw [symBInnerFracSumListCore.eq_def] at hl
        have h1 := symBInnerFracSumCore_nonneg krate id R ℓ_r s f t
        have h2 := symBInnerFracSumListCore_nonneg krate id R ℓ_r ss₀ fs₀ ts₀
        by_cases hp1 : 0 < symBInnerFracSumCore krate id R ℓ_r s f t
        · exact List.mem_flatMap.mpr ⟨s, hsub s (.head _), ih s (hsub s (.head _)) f t hp1⟩
        · exact ihs fs₀ ts₀ (fun z hz => hsub z (.tail _ hz)) (by grind)
    rw [symBInnerFracSumCore.eq_def] at hpos; dsimp only at hpos
    rw [smSymBInnerLoans.eq_def, sm_map_attach_symBInnerLoans]
    cases v_sym <;> cases ovsStripPatterns τ <;> try exact absurd hpos (by decide)
    · rename_i inner innerTy; cases ss with | nil => exact absurd hpos (by decide) | cons s ss' =>
      cases ss' with | nil => simpa using ih s (.head _) inner innerTy hpos | cons _ _ => exact absurd hpos (by decide)
    · rename_i _ inner _ innerTy k; cases k
      · exact absurd hpos (by decide)
      · cases ss with | nil => exact absurd hpos (by decide) | cons s ss' =>
        cases ss' with | nil => simpa using ih s (.head _) inner innerTy hpos | cons _ _ => exact absurd hpos (by decide)
    · rename_i fs τs; dsimp only at hpos; split at hpos
      · exact hlist ss fs τs (fun _ h => h) hpos
      · exact absurd hpos (by decide)
    · rename_i fs id rs ts cs trs; dsimp only at hpos; cases structFieldSymTys? krate id rs ts cs trs with
      | none => exact absurd hpos (by decide)
      | some fTys =>
        dsimp only at hpos; split at hpos
        · exact hlist ss fs fTys (fun _ h => h) hpos
        · exact absurd hpos (by decide)
    · rename_i tyId vid disc fs tyId' rs ts cs trs; dsimp only at hpos; split at hpos
      · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none => exact absurd hpos (by decide)
        | some vTys =>
          dsimp only at hpos; split at hpos
          · exact hlist ss fs vTys (fun _ h => h) hpos
          · exact absurd hpos (by decide)
      · exact absurd hpos (by decide)
    · rename_i _ es elemTy' _; dsimp only at hpos; split at hpos
      · exact hlist ss es _ (fun _ h => h) hpos
      · exact absurd hpos (by decide)
    · rename_i _ es elemTy' _; dsimp only at hpos; split at hpos
      · exact hlist ss es _ (fun _ h => h) hpos
      · exact absurd hpos (by decide)
    · rename_i _ es elemTy'; dsimp only at hpos; split at hpos
      · exact hlist ss es _ (fun _ h => h) hpos
      · exact absurd hpos (by decide)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sm_rat_sum_filter_nodup_eq {α : Type _} [DecidableEq α] (f : α → Rat) (P : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (∀ a, 0 ≤ f a) → (∀ a, 0 < f a → P a = true → a ∈ xs) →
      (xs.map fun a => if P a then f a else 0).sum =
        ((xs.filter P).map f).sum := by
  intro xs _ _ _
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hpx : P x = true <;> simp [hpx, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sm_rat_sum_unique_mem {α : Type _} [DecidableEq α] (a₀ : α) (q : Rat) :
    ∀ {xs : List α}, xs.Nodup → a₀ ∈ xs →
      (xs.map fun a => if a == a₀ then q else (0 : Rat)).sum = q := by
  intro xs hnd hm
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · have hz : (xs.map fun a => if a == a₀ then q else (0 : Rat)).sum = 0 :=
        sm_rat_sum_eq_zero xs _ fun y hy => by
          simp [beq_false_of_ne (fun h => hnd.1 (h ▸ hy))]
      simp [hz]
    · have hne : (x == a₀) = false := beq_false_of_ne fun h => hnd.1 (h ▸ htl)
      simp [hne, ih hnd.2 htl]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sm_rat_sum_map_swap_list {α β : Type _} (xs : List α) (ys : List β) (f : α → β → Rat) :
    (xs.map fun a => (ys.map fun b => f a b).sum).sum =
      (ys.map fun b => (xs.map fun a => f a b).sum).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil]; exact (sm_rat_sum_eq_zero ys _ fun _ _ => rfl).symm
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih; induction ys with
    | nil => rfl
    | cons y ys ihy => simp only [List.map_cons, List.sum_cons, ihy]; grind

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sm_typedValShrFracSum_filter_eq_L (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) (R : List RegionVar) (xs : List LLBC.Loan) (hnd : xs.Nodup) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      (∀ ℓ_r, 0 < typedValShrFracSum krate id R F ℓ_r v τ → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
      (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r v τ else 0).sum =
        typedValShrFracSum krate L R F ℓ_p v τ := by
  intro F v τ hcov
  induction v using SymVal.ind generalizing F τ with
  | borrowShr ℓ₀ _ =>
    rw [typedValShrFracSum.eq_def]
    cases hst : ovsStripPatterns τ with
    | ref ρ₀ _ rk =>
      cases rk with
      | Mut =>
        exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; rfl
      | Shared =>
        dsimp only
        by_cases hc : R.contains ρ₀ = true ∧ L ℓ₀ = ℓ_p
        · have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r (.borrowShr ℓ₀ _) τ else 0) =
              xs.map fun ℓ_r => if ℓ_r == ℓ₀ then optQpVal (F.get? [] ℓ₀) else 0 := by
            refine List.map_congr_left fun ℓ_r _ => ?_
            rw [typedValShrFracSum.eq_def, hst]; dsimp only
            by_cases h1 : ℓ_r = ℓ₀
            · subst h1; simp [hc.1, hc.2]
            · simp [beq_false_of_ne h1, hc.1]; split <;> rfl
          rw [heq]; simp only [hc.1, hc.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          by_cases hpos : 0 < optQpVal (F.get? [] ℓ₀)
          · have hm : ℓ₀ ∈ xs := hcov ℓ₀ (by rw [typedValShrFracSum.eq_def, hst]; simp [hc.1, hpos]) hc.2
            exact sm_rat_sum_unique_mem ℓ₀ _ hnd hm
          · have hz : optQpVal (F.get? [] ℓ₀) = 0 := by cases hq : F.get? [] ℓ₀ with | none => rfl | some q => exfalso; exact hpos q.2
            rw [hz]; exact sm_rat_sum_eq_zero xs _ fun _ _ => by split <;> rfl
        · simp only [Bool.and_eq_true, beq_iff_eq]
          have hcond : (R.contains ρ₀ && (L ℓ₀ == ℓ_p)) = false :=
            Bool.eq_false_iff.mpr fun h => hc (by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h)
          rw [hcond]; dsimp only
          exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by
            rw [typedValShrFracSum.eq_def, hst]; dsimp only
            by_cases h1 : ℓ_r = ℓ₀
            · subst h1; by_cases hL : L ℓ_r = ℓ_p
              · have hnr : R.contains ρ₀ = false := Bool.eq_false_iff.mpr fun hr => hc ⟨hr, hL⟩
                simp [hnr]
              · simp [beq_false_of_ne hL]
            · simp [beq_false_of_ne h1]; split <;> rfl
    | _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; rfl
  | box inner ih =>
    rw [typedValShrFracSum.eq_def]
    cases hst : ovsStripPatterns τ with
    | box innerTy =>
      have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r (.box inner) τ else 0) =
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F.atInner ℓ_r inner innerTy else 0) :=
        List.map_congr_left fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; rfl
      rw [heq]; exact ih F.atInner innerTy fun ℓ_r hp hL => hcov ℓ_r (by rw [typedValShrFracSum.eq_def, hst]; exact hp) hL
    | _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; rfl
  | tuple fs ih =>
    have hlist : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' t', (∀ ℓ_r, 0 < typedValShrFracSum krate id R F' ℓ_r g t' → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F' ℓ_r g t' else 0).sum =
            typedValShrFracSum krate L R F' ℓ_p g t') →
        (∀ ℓ_r, 0 < typedValShrFracSumList krate id R F ℓ_r k gs τs → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
        (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r k gs τs else 0).sum =
          typedValShrFracSumList krate L R F ℓ_p k gs τs := by
      intro k gs τs hih hlc; induction gs generalizing k τs with
      | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] <;> exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSumList.eq_def] }; rfl
      | cons g gs ihg =>
        cases τs with
        | nil => rw [typedValShrFracSumList.eq_def]; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSumList.eq_def] }; rfl
        | cons t ts =>
          rw [typedValShrFracSumList.eq_def]
          have ha : ∀ ℓ_r, 0 ≤ typedValShrFracSum krate id R (F.atIdx k) ℓ_r g t := fun ℓ_r => typedValShrFracSum_nonneg krate id R ℓ_r g (F.atIdx k) t
          have hb : ∀ ℓ_r, 0 ≤ typedValShrFracSumList krate id R F ℓ_r (k + 1) gs ts := fun ℓ_r => typedValShrFracSumList_nonneg krate id R F ℓ_r (k + 1) gs ts
          have h1 := hih g (.head _) (F.atIdx k) t fun ℓ_r hp hL => hlc ℓ_r (by rw [typedValShrFracSumList.eq_def]; have := hb ℓ_r; grind) hL
          have h2 := ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) fun ℓ_r hp hL => hlc ℓ_r (by rw [typedValShrFracSumList.eq_def]; have := ha ℓ_r; grind) hL
          rw [← h1, ← h2, ← sm_rat_sum_map_add]
          congr 1; refine List.map_congr_left fun ℓ_r _ => ?_
          by_cases hL : L ℓ_r = ℓ_p
          · simp [hL, typedValShrFracSumList.eq_def]
          · simp [beq_false_of_ne hL]
    rw [typedValShrFracSum.eq_def]
    cases hst : ovsStripPatterns τ with
    | tuple τs =>
      have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r (.tuple fs) τ else 0) =
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r 0 fs τs else 0) :=
        List.map_congr_left fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; rfl
      rw [heq]; exact hlist 0 fs τs ih fun ℓ_r hp hL => hcov ℓ_r (by rw [typedValShrFracSum.eq_def, hst]; exact hp) hL
    | adt id rs ts cs trs =>
      dsimp only; cases hsf : structFieldSymTys? krate id rs ts cs trs with
      | none => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst]; simp [hsf] }; rfl
      | some fTys =>
        have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r (.tuple fs) τ else 0) =
            (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r 0 fs fTys else 0) :=
          List.map_congr_left fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst]; simp [hsf] }; rfl
        rw [heq]; exact hlist 0 fs fTys ih fun ℓ_r hp hL => hcov ℓ_r (by rw [typedValShrFracSum.eq_def, hst]; simp [hsf, hp]) hL
    | _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; rfl
  | variant tyId vid disc fs ih =>
    have hlist : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' t', (∀ ℓ_r, 0 < typedValShrFracSum krate id R F' ℓ_r g t' → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F' ℓ_r g t' else 0).sum =
            typedValShrFracSum krate L R F' ℓ_p g t') →
        (∀ ℓ_r, 0 < typedValShrFracSumList krate id R F ℓ_r k gs τs → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
        (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r k gs τs else 0).sum =
          typedValShrFracSumList krate L R F ℓ_p k gs τs := by
      intro k gs τs hih hlc; induction gs generalizing k τs with
      | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] <;> exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSumList.eq_def] }; rfl
      | cons g gs ihg =>
        cases τs with
        | nil => rw [typedValShrFracSumList.eq_def]; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSumList.eq_def] }; rfl
        | cons t ts =>
          rw [typedValShrFracSumList.eq_def]
          have ha : ∀ ℓ_r, 0 ≤ typedValShrFracSum krate id R (F.atIdx k) ℓ_r g t := fun ℓ_r => typedValShrFracSum_nonneg krate id R ℓ_r g (F.atIdx k) t
          have hb : ∀ ℓ_r, 0 ≤ typedValShrFracSumList krate id R F ℓ_r (k + 1) gs ts := fun ℓ_r => typedValShrFracSumList_nonneg krate id R F ℓ_r (k + 1) gs ts
          have h1 := hih g (.head _) (F.atIdx k) t fun ℓ_r hp hL => hlc ℓ_r (by rw [typedValShrFracSumList.eq_def]; have := hb ℓ_r; grind) hL
          have h2 := ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) fun ℓ_r hp hL => hlc ℓ_r (by rw [typedValShrFracSumList.eq_def]; have := ha ℓ_r; grind) hL
          rw [← h1, ← h2, ← sm_rat_sum_map_add]
          congr 1; refine List.map_congr_left fun ℓ_r _ => ?_
          by_cases hL : L ℓ_r = ℓ_p
          · simp [hL, typedValShrFracSumList.eq_def]
          · simp [beq_false_of_ne hL]
    rw [typedValShrFracSum.eq_def]
    cases hst : ovsStripPatterns τ with
    | adt tyId' rs ts cs trs =>
      dsimp only; split
      · rename_i htid; cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst]; simp [htid, hen] }; rfl
        | some vTys =>
          have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r (.variant tyId vid disc fs) τ else 0) =
              (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r 0 fs vTys else 0) :=
            List.map_congr_left fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst]; simp [htid, hen] }; rfl
          rw [heq]; exact hlist 0 fs vTys ih fun ℓ_r hp hL => hcov ℓ_r (by rw [typedValShrFracSum.eq_def, hst]; simp [htid, hen, hp]) hL
      · rename_i htid; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst]; simp [htid] }; rfl
    | _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; rfl
  | array _ es ih =>
    have hlist : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' t', (∀ ℓ_r, 0 < typedValShrFracSum krate id R F' ℓ_r g t' → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F' ℓ_r g t' else 0).sum =
            typedValShrFracSum krate L R F' ℓ_p g t') →
        (∀ ℓ_r, 0 < typedValShrFracSumList krate id R F ℓ_r k gs τs → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
        (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r k gs τs else 0).sum =
          typedValShrFracSumList krate L R F ℓ_p k gs τs := by
      intro k gs τs hih hlc; induction gs generalizing k τs with
      | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] <;> exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSumList.eq_def] }; rfl
      | cons g gs ihg =>
        cases τs with
        | nil => rw [typedValShrFracSumList.eq_def]; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSumList.eq_def] }; rfl
        | cons t ts =>
          rw [typedValShrFracSumList.eq_def]
          have ha : ∀ ℓ_r, 0 ≤ typedValShrFracSum krate id R (F.atIdx k) ℓ_r g t := fun ℓ_r => typedValShrFracSum_nonneg krate id R ℓ_r g (F.atIdx k) t
          have hb : ∀ ℓ_r, 0 ≤ typedValShrFracSumList krate id R F ℓ_r (k + 1) gs ts := fun ℓ_r => typedValShrFracSumList_nonneg krate id R F ℓ_r (k + 1) gs ts
          have h1 := hih g (.head _) (F.atIdx k) t fun ℓ_r hp hL => hlc ℓ_r (by rw [typedValShrFracSumList.eq_def]; have := hb ℓ_r; grind) hL
          have h2 := ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) fun ℓ_r hp hL => hlc ℓ_r (by rw [typedValShrFracSumList.eq_def]; have := ha ℓ_r; grind) hL
          rw [← h1, ← h2, ← sm_rat_sum_map_add]
          congr 1; refine List.map_congr_left fun ℓ_r _ => ?_
          by_cases hL : L ℓ_r = ℓ_p
          · simp [hL, typedValShrFracSumList.eq_def]
          · simp [beq_false_of_ne hL]
    rw [typedValShrFracSum.eq_def]
    cases hst : ovsStripPatterns τ with
    | array elemTy' _ =>
      have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r (.array _ es) τ else 0) =
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r 0 es _ else 0) :=
        List.map_congr_left fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; rfl
      rw [heq]; exact hlist 0 es _ ih fun ℓ_r hp hL => hcov ℓ_r (by rw [typedValShrFracSum.eq_def, hst]; exact hp) hL
    | _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; rfl
  | slice _ es ih =>
    have hlist : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' t', (∀ ℓ_r, 0 < typedValShrFracSum krate id R F' ℓ_r g t' → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F' ℓ_r g t' else 0).sum =
            typedValShrFracSum krate L R F' ℓ_p g t') →
        (∀ ℓ_r, 0 < typedValShrFracSumList krate id R F ℓ_r k gs τs → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
        (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r k gs τs else 0).sum =
          typedValShrFracSumList krate L R F ℓ_p k gs τs := by
      intro k gs τs hih hlc; induction gs generalizing k τs with
      | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] <;> exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSumList.eq_def] }; rfl
      | cons g gs ihg =>
        cases τs with
        | nil => rw [typedValShrFracSumList.eq_def]; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSumList.eq_def] }; rfl
        | cons t ts =>
          rw [typedValShrFracSumList.eq_def]
          have ha : ∀ ℓ_r, 0 ≤ typedValShrFracSum krate id R (F.atIdx k) ℓ_r g t := fun ℓ_r => typedValShrFracSum_nonneg krate id R ℓ_r g (F.atIdx k) t
          have hb : ∀ ℓ_r, 0 ≤ typedValShrFracSumList krate id R F ℓ_r (k + 1) gs ts := fun ℓ_r => typedValShrFracSumList_nonneg krate id R F ℓ_r (k + 1) gs ts
          have h1 := hih g (.head _) (F.atIdx k) t fun ℓ_r hp hL => hlc ℓ_r (by rw [typedValShrFracSumList.eq_def]; have := hb ℓ_r; grind) hL
          have h2 := ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) fun ℓ_r hp hL => hlc ℓ_r (by rw [typedValShrFracSumList.eq_def]; have := ha ℓ_r; grind) hL
          rw [← h1, ← h2, ← sm_rat_sum_map_add]
          congr 1; refine List.map_congr_left fun ℓ_r _ => ?_
          by_cases hL : L ℓ_r = ℓ_p
          · simp [hL, typedValShrFracSumList.eq_def]
          · simp [beq_false_of_ne hL]
    rw [typedValShrFracSum.eq_def]
    cases hst : ovsStripPatterns τ with
    | slice elemTy' =>
      have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r (.slice _ es) τ else 0) =
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r 0 es _ else 0) :=
        List.map_congr_left fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; rfl
      rw [heq]; exact hlist 0 es _ ih fun ℓ_r hp hL => hcov ℓ_r (by rw [typedValShrFracSum.eq_def, hst]; exact hp) hL
    | array elemTy' _ =>
      have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r (.slice _ es) τ else 0) =
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r 0 es _ else 0) :=
        List.map_congr_left fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; rfl
      rw [heq]; exact hlist 0 es _ ih fun ℓ_r hp hL => hcov ℓ_r (by rw [typedValShrFracSum.eq_def, hst]; exact hp) hL
    | _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; rfl
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | borrowMut _ _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def] }; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sm_symBInnerFracSumCore_filter_eq_L (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) (R : List RegionVar) (xs : List LLBC.Loan) (hnd : xs.Nodup) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      (∀ ℓ_r, 0 < symBInnerFracSumCore krate id R ℓ_r snap v_sym τ → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
      (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r snap v_sym τ else 0).sum =
        symBInnerFracSumCore krate L R ℓ_p snap v_sym τ := by
  intro snap v_sym τ hcov
  induction snap using SymBInnerSnap.ind generalizing v_sym τ with
  | none => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def] }; rfl
  | shr v_in F_in sub _ _ _ ih =>
    rw [symBInnerFracSumCore.eq_def]
    cases hst : ovsStripPatterns τ with
    | ref _ innerTy rk =>
      cases rk with
      | Mut => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; rfl
      | Shared =>
        dsimp only
        have ha : ∀ ℓ_r, 0 ≤ typedValShrFracSum krate id R F_in ℓ_r v_in innerTy := fun ℓ_r =>
          typedValShrFracSum_nonneg krate id R ℓ_r v_in F_in innerTy
        have hb : ∀ ℓ_r, 0 ≤ symBInnerFracSumCore krate id R ℓ_r sub v_in innerTy := fun ℓ_r =>
          symBInnerFracSumCore_nonneg krate id R ℓ_r sub v_in innerTy
        have h1 := sm_typedValShrFracSum_filter_eq_L krate L ℓ_p R xs hnd F_in v_in innerTy fun ℓ_r hp hL =>
          hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; have := hb ℓ_r; grind) hL
        have h2 := ih v_in innerTy fun ℓ_r hp hL =>
          hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; have := ha ℓ_r; grind) hL
        rw [← h1, ← h2, ← sm_rat_sum_map_add]
        congr 1; refine List.map_congr_left fun ℓ_r _ => ?_
        by_cases hL : L ℓ_r = ℓ_p
        · simp [hL, symBInnerFracSumCore.eq_def, hst]
        · simp [beq_false_of_ne hL]
    | _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; rfl
  | fields ss ih =>
    have hlist : ∀ (ss' : List SymBInnerSnap) (fs' : List SymVal) (τs' : List SymTy),
        (∀ s ∈ ss', ∀ v_s t_s, (∀ ℓ_r, 0 < symBInnerFracSumCore krate id R ℓ_r s v_s t_s → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r s v_s t_s else 0).sum =
            symBInnerFracSumCore krate L R ℓ_p s v_s t_s) →
        (∀ ℓ_r, 0 < symBInnerFracSumListCore krate id R ℓ_r ss' fs' τs' → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
        (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumListCore krate id R ℓ_r ss' fs' τs' else 0).sum =
          symBInnerFracSumListCore krate L R ℓ_p ss' fs' τs' := by
      intro ss' fs' τs' hih hlc; induction ss' generalizing fs' τs' with
      | nil =>
        cases fs' <;> cases τs' <;> rw [symBInnerFracSumListCore.eq_def] <;>
          exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumListCore.eq_def] }; rfl
      | cons s ss₀ ihs =>
        cases fs' with
        | nil => rw [symBInnerFracSumListCore.eq_def]; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumListCore.eq_def] }; rfl
        | cons f fs₀ =>
          cases τs' with
          | nil => rw [symBInnerFracSumListCore.eq_def]; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumListCore.eq_def] }; rfl
          | cons t ts₀ =>
            rw [symBInnerFracSumListCore.eq_def]
            have ha := fun ℓ_r => symBInnerFracSumCore_nonneg krate id R ℓ_r s f t
            have hb := fun ℓ_r => symBInnerFracSumListCore_nonneg krate id R ℓ_r ss₀ fs₀ ts₀
            have h1 := hih s (.head _) f t fun ℓ_r hp hL => hlc ℓ_r (by rw [symBInnerFracSumListCore.eq_def]; have := hb ℓ_r; grind) hL
            have h2 := ihs fs₀ ts₀ (fun z hz => hih z (.tail _ hz)) fun ℓ_r hp hL => hlc ℓ_r (by rw [symBInnerFracSumListCore.eq_def]; have := ha ℓ_r; grind) hL
            rw [← h1, ← h2, ← sm_rat_sum_map_add]
            congr 1; refine List.map_congr_left fun ℓ_r _ => ?_
            by_cases hL : L ℓ_r = ℓ_p
            · simp [hL, symBInnerFracSumListCore.eq_def]
            · simp [beq_false_of_ne hL]
    rw [symBInnerFracSumCore.eq_def]
    cases hv : v_sym <;> cases hst : ovsStripPatterns τ
    all_goals try exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def]; simp [hv, hst] }; rfl
    · rename_i inner innerTy
      cases ss with
      | nil => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; rfl
      | cons s ss' => cases ss' with
        | nil =>
          have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r (.fields [s]) (.box inner) τ else 0) =
              (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r s inner innerTy else 0) :=
            List.map_congr_left fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; rfl
          rw [heq]; exact ih s (.head _) inner innerTy fun ℓ_r hp hL => hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; exact hp) hL
        | cons _ _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; rfl
    · rename_i _ inner _ innerTy rk
      cases rk with
      | Shared => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; rfl
      | Mut => cases ss with
        | nil => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; rfl
        | cons s ss' => cases ss' with
          | nil =>
            have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r (.fields [s]) (.borrowMut _ inner) τ else 0) =
                (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r s inner innerTy else 0) :=
              List.map_congr_left fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; rfl
            rw [heq]; exact ih s (.head _) inner innerTy fun ℓ_r hp hL => hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; exact hp) hL
          | cons _ _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; rfl
    · rename_i fs τs; dsimp only; split
      · rename_i hlen
        have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.tuple fs) τ else 0) =
            (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumListCore krate id R ℓ_r ss fs τs else 0) :=
          List.map_congr_left fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen] }; rfl
        rw [heq]; exact hlist ss fs τs ih fun ℓ_r hp hL => hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen, hp]) hL
      · rename_i hlen; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen] }; rfl
    · rename_i fs id rs ts cs trs; dsimp only; cases hsf : structFieldSymTys? krate id rs ts cs trs with
      | none => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [hsf] }; rfl
      | some fTys =>
        dsimp only; split
        · rename_i hlen
          have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.tuple fs) τ else 0) =
              (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumListCore krate id R ℓ_r ss fs fTys else 0) :=
            List.map_congr_left fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [hsf]; simp [hlen] }; rfl
          rw [heq]; exact hlist ss fs fTys ih fun ℓ_r hp hL => hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [hsf]; simp [hlen, hp]) hL
        · rename_i hlen; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [hsf]; simp [hlen] }; rfl
    · rename_i tyId vid disc fs tyId' rs ts cs trs; dsimp only; split
      · rename_i htid; cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [htid]; dsimp only; rw [hen] }; rfl
        | some vTys =>
          dsimp only; split
          · rename_i hlen
            have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.variant tyId vid disc fs) τ else 0) =
                (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumListCore krate id R ℓ_r ss fs vTys else 0) :=
              List.map_congr_left fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [htid]; dsimp only; rw [hen]; simp [hlen] }; rfl
            rw [heq]; exact hlist ss fs vTys ih fun ℓ_r hp hL => hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [htid]; dsimp only; rw [hen]; simp [hlen, hp]) hL
          · rename_i hlen; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [htid]; dsimp only; rw [hen]; simp [hlen] }; rfl
      · rename_i htid; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [htid] }; rfl
    · rename_i _ es elemTy' _; dsimp only; split
      · rename_i hlen
        have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.array _ es) τ else 0) =
            (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumListCore krate id R ℓ_r ss es _ else 0) :=
          List.map_congr_left fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen] }; rfl
        rw [heq]; exact hlist ss es _ ih fun ℓ_r hp hL => hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen, hp]) hL
      · rename_i hlen; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen] }; rfl
    · rename_i _ es elemTy' _; dsimp only; split
      · rename_i hlen
        have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.slice _ es) τ else 0) =
            (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumListCore krate id R ℓ_r ss es _ else 0) :=
          List.map_congr_left fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen] }; rfl
        rw [heq]; exact hlist ss es _ ih fun ℓ_r hp hL => hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen, hp]) hL
      · rename_i hlen; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen] }; rfl
    · rename_i _ es elemTy'; dsimp only; split
      · rename_i hlen
        have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.slice _ es) τ else 0) =
            (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumListCore krate id R ℓ_r ss es _ else 0) :=
          List.map_congr_left fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen] }; rfl
        rw [heq]; exact hlist ss es _ ih fun ℓ_r hp hL => hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen, hp]) hL
      · rename_i hlen; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen] }; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sm_mergeCancelled_spec :
    ∀ {B₁ A₂ A_merged : RegionAbs} {cancelled : List AbsProjEntry},
      MergeCancelledEntries B₁ A₂ A_merged cancelled →
      ∀ e ∈ cancelled, (∃ ℓ ty snap, e = .borrowShr ℓ ty ∧ .loanShr ℓ snap ∈ B₁.entries) ∨
        (∃ σ τ R, e = .projBorrows σ τ R)
  | _, _, _, _, .union _ _ _ _ _ _, _, h => by cases h
  | _, _, _, _, .mutCancel _ _ _ hrest, e, h => sm_mergeCancelled_spec hrest e h
  | _, _, _, _, .shrCancel hloan _ hrest, e, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact Or.inl ⟨_, _, _, rfl, hloan⟩
    · exact sm_mergeCancelled_spec hrest e htl
  | _, _, _, _, .projCancel hes₁ _ _ hrest, e, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact Or.inr ⟨_, _, _, rfl⟩
    · rcases sm_mergeCancelled_spec hrest e htl with ⟨ℓ, ty, snap, rfl, hm⟩ | hpb
      · exact Or.inl ⟨ℓ, ty, snap, rfl, by
          rw [hes₁]; exact (List.mem_append.mp hm).elim (fun a => List.mem_append_left _ (List.mem_append_left _ a))
            (fun b => List.mem_append_right _ b)⟩
      · exact Or.inr hpb

private def smCancelledEntryRoots (Γ_symB : SymBValEnv) : AbsProjEntry → List LLBC.Loan
  | .borrowShr ℓ _ => [ℓ]
  | .projBorrows σ _ _ =>
    match Γ_symB.get? σ with
    | some entry => shrBorrowsInVal entry.valSym ++ smSymBInnerLoans entry.inner
    | none => []
  | _ => []

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sm_mem_shrBorrowsInVal_of_typedValShrFracSum_pos (krate : Crate)
    (R : List RegionVar) (ℓ_r : LLBC.Loan) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      0 < typedValShrFracSum krate id R F ℓ_r v τ →
      ℓ_r ∈ shrBorrowsInVal v := by
  intro F v τ hpos; induction v using SymVal.ind generalizing F τ with
  | borrowShr ℓ₀ _ =>
    rw [typedValShrFracSum.eq_def] at hpos; dsimp only at hpos
    cases ovsStripPatterns τ with
    | ref _ _ rk =>
      cases rk with
      | Mut => exact absurd hpos (by decide)
      | Shared =>
        split at hpos
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; subst hc; simp [shrBorrowsInVal]
        · exact absurd hpos (by decide)
    | _ => exact absurd hpos (by decide)
  | box _ ih =>
    rw [typedValShrFracSum.eq_def] at hpos; dsimp only at hpos
    cases ovsStripPatterns τ with
    | box innerTy => simpa [shrBorrowsInVal] using ih F.atInner innerTy hpos
    | _ => exact absurd hpos (by decide)
  | tuple fs ih =>
    rw [typedValShrFracSum.eq_def] at hpos; dsimp only at hpos
    have hfl : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' t', 0 < typedValShrFracSum krate id R F' ℓ_r g t' → ℓ_r ∈ shrBorrowsInVal g) →
        0 < typedValShrFracSumList krate id R F ℓ_r k gs τs → ℓ_r ∈ gs.flatMap shrBorrowsInVal := by
      intro k gs τs hih hlp; induction gs generalizing k τs with
      | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] at hlp <;> exact absurd hlp (by decide)
      | cons g gs ihg =>
        cases τs with
        | nil => rw [typedValShrFracSumList.eq_def] at hlp; exact absurd hlp (by decide)
        | cons t ts =>
          rw [typedValShrFracSumList.eq_def] at hlp
          have ha := typedValShrFracSum_nonneg krate id R ℓ_r g (F.atIdx k) t
          have hb := typedValShrFracSumList_nonneg krate id R F ℓ_r (k + 1) gs ts
          rw [List.flatMap_cons, List.mem_append]
          by_cases hga : 0 < typedValShrFracSum krate id R (F.atIdx k) ℓ_r g t
          · exact Or.inl (hih g (.head _) _ _ hga)
          · exact Or.inr (ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) (by grind))
    simp only [shrBorrowsInVal, sm_map_attach_shrBorrowsInVal]
    cases ovsStripPatterns τ with
    | tuple τs => exact hfl 0 fs τs ih hpos
    | adt id rs ts cs trs =>
      dsimp only at hpos; cases structFieldSymTys? krate id rs ts cs trs with
      | none => exact absurd hpos (by decide) | some fTys => exact hfl 0 fs fTys ih hpos
    | _ => exact absurd hpos (by decide)
  | variant tyId vid disc fs ih =>
    rw [typedValShrFracSum.eq_def] at hpos; dsimp only at hpos
    have hfl : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' t', 0 < typedValShrFracSum krate id R F' ℓ_r g t' → ℓ_r ∈ shrBorrowsInVal g) →
        0 < typedValShrFracSumList krate id R F ℓ_r k gs τs → ℓ_r ∈ gs.flatMap shrBorrowsInVal := by
      intro k gs τs hih hlp; induction gs generalizing k τs with
      | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] at hlp <;> exact absurd hlp (by decide)
      | cons g gs ihg =>
        cases τs with
        | nil => rw [typedValShrFracSumList.eq_def] at hlp; exact absurd hlp (by decide)
        | cons t ts =>
          rw [typedValShrFracSumList.eq_def] at hlp
          have ha := typedValShrFracSum_nonneg krate id R ℓ_r g (F.atIdx k) t
          have hb := typedValShrFracSumList_nonneg krate id R F ℓ_r (k + 1) gs ts
          rw [List.flatMap_cons, List.mem_append]
          by_cases hga : 0 < typedValShrFracSum krate id R (F.atIdx k) ℓ_r g t
          · exact Or.inl (hih g (.head _) _ _ hga)
          · exact Or.inr (ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) (by grind))
    simp only [shrBorrowsInVal, sm_map_attach_shrBorrowsInVal]
    cases ovsStripPatterns τ with
    | adt tyId' rs ts cs trs =>
      dsimp only at hpos; split at hpos
      · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none => exact absurd hpos (by decide) | some vTys => exact hfl 0 fs vTys ih hpos
      · exact absurd hpos (by decide)
    | _ => exact absurd hpos (by decide)
  | array _ es ih | slice _ es ih =>
    rw [typedValShrFracSum.eq_def] at hpos; dsimp only at hpos
    have hfl : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' t', 0 < typedValShrFracSum krate id R F' ℓ_r g t' → ℓ_r ∈ shrBorrowsInVal g) →
        0 < typedValShrFracSumList krate id R F ℓ_r k gs τs → ℓ_r ∈ gs.flatMap shrBorrowsInVal := by
      intro k gs τs hih hlp; induction gs generalizing k τs with
      | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] at hlp <;> exact absurd hlp (by decide)
      | cons g gs ihg =>
        cases τs with
        | nil => rw [typedValShrFracSumList.eq_def] at hlp; exact absurd hlp (by decide)
        | cons t ts =>
          rw [typedValShrFracSumList.eq_def] at hlp
          have ha := typedValShrFracSum_nonneg krate id R ℓ_r g (F.atIdx k) t
          have hb := typedValShrFracSumList_nonneg krate id R F ℓ_r (k + 1) gs ts
          rw [List.flatMap_cons, List.mem_append]
          by_cases hga : 0 < typedValShrFracSum krate id R (F.atIdx k) ℓ_r g t
          · exact Or.inl (hih g (.head _) _ _ hga)
          · exact Or.inr (ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) (by grind))
    simp only [shrBorrowsInVal, sm_map_attach_shrBorrowsInVal]
    cases ovsStripPatterns τ with
    | array elemTy' _ | slice elemTy' =>
      try (exact hfl 0 es _ ih hpos)
      all_goals exact absurd hpos (by decide)
    | _ => exact absurd hpos (by decide)
  | _ => rw [typedValShrFracSum.eq_def] at hpos; exact absurd hpos (by decide)

private theorem sm_mem_cancelledRoots_of_pos
    (krate : Crate) (Γ_symB : SymBValEnv) (owns₀ : LLBC.Loan → Bool)
    {B₁ A₂ A_merged : RegionAbs} {cancelled : List AbsProjEntry}
    (hmc : MergeCancelledEntries B₁ A₂ A_merged cancelled) (gs_c : List AbsEntryFrac) (ℓ_r : LLBC.Loan)
    (hpos : 0 < absEntriesShrFracSum owns₀ id cancelled gs_c ℓ_r + absProjBorrowsShrFracSum krate Γ_symB id ℓ_r cancelled) :
    ℓ_r ∈ cancelled.flatMap (smCancelledEntryRoots Γ_symB) := by
  have hall : ∀ e ∈ cancelled, (∃ ℓ ty, e = .borrowShr ℓ ty) ∨ (∃ σ τ R, e = .projBorrows σ τ R) :=
    fun e he => (sm_mergeCancelled_spec hmc e he).imp (fun ⟨ℓ, ty, _, h, _⟩ => ⟨ℓ, ty, h⟩) id
  have ha := absEntriesShrFracSum_nonneg owns₀ id ℓ_r cancelled gs_c
  have hb := absProjBorrowsShrFracSum_nonneg krate Γ_symB id ℓ_r cancelled
  by_cases hpa : 0 < absEntriesShrFracSum owns₀ id cancelled gs_c ℓ_r
  · clear hb ha hpos
    induction cancelled generalizing gs_c with
    | nil => simp [absEntriesShrFracSum] at hpa
    | cons e es ih =>
      cases gs_c with
      | nil => simp [absEntriesShrFracSum] at hpa
      | cons g gs =>
        rw [absEntriesShrFracSum_cons] at hpa
        have h1 := absEntryFracVal_nonneg owns₀ id ℓ_r e g
        have h2 := absEntriesShrFracSum_nonneg owns₀ id ℓ_r es gs
        rw [List.flatMap_cons, List.mem_append]
        by_cases hp1 : 0 < absEntryFracVal owns₀ id ℓ_r e g
        · left; rcases hall e (.head _) with ⟨ℓ, ty, rfl⟩ | ⟨σ, τ, R, rfl⟩
          · cases g <;> simp [absEntryFracVal] at hp1
            rw [hp1.1]; simp [smCancelledEntryRoots]
          · cases g <;> simp [absEntryFracVal] at hp1
        · right; exact ih (fun z hz => hall z (.tail _ hz)) gs (by grind)
  · have hpb : 0 < absProjBorrowsShrFracSum krate Γ_symB id ℓ_r cancelled := by grind
    clear hpa ha hb hpos
    induction cancelled with
    | nil => simp [absProjBorrowsShrFracSum] at hpb
    | cons e es ih =>
      simp only [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons] at hpb
      have h1 : 0 ≤ match e with
          | .projBorrows σ _ R => match Γ_symB.get? σ with
            | none => (0 : Rat) | some entry => typedValShrFracSum krate id R entry.fracMap ℓ_r entry.valSym entry.origTy + symBInnerFracSum krate id R ℓ_r entry
          | _ => 0 := by
        cases e with
        | projBorrows σ _ R =>
          dsimp only; cases Γ_symB.get? σ with | none => exact Rat.le_refl | some entry =>
            exact Rat.add_nonneg (typedValShrFracSum_nonneg krate id R ℓ_r _ _ _) (symBInnerFracSum_nonneg krate id R ℓ_r _)
        | _ => exact Rat.le_refl
      have h2 := absProjBorrowsShrFracSum_nonneg krate Γ_symB id ℓ_r es
      rw [List.flatMap_cons, List.mem_append]
      by_cases hp1 : 0 < match e with
          | .projBorrows σ _ R => match Γ_symB.get? σ with
            | none => (0 : Rat) | some entry => typedValShrFracSum krate id R entry.fracMap ℓ_r entry.valSym entry.origTy + symBInnerFracSum krate id R ℓ_r entry
          | _ => 0
      · left; cases e with
        | projBorrows σ τ R =>
          dsimp only at hp1; cases hg : Γ_symB.get? σ with
          | none => rw [hg] at hp1; exact absurd hp1 (by decide)
          | some entry =>
            rw [hg] at hp1; simp only [smCancelledEntryRoots, hg, List.mem_append]
            have ht1 := typedValShrFracSum_nonneg krate id R ℓ_r entry.valSym entry.fracMap entry.origTy
            have ht2 := symBInnerFracSum_nonneg krate id R ℓ_r entry
            by_cases hpt : 0 < typedValShrFracSum krate id R entry.fracMap ℓ_r entry.valSym entry.origTy
            · exact Or.inl (sm_mem_shrBorrowsInVal_of_typedValShrFracSum_pos krate R ℓ_r entry.fracMap entry.valSym entry.origTy hpt)
            · exact Or.inr (sm_mem_symBInnerLoans_of_symBInnerFracSumCore_pos krate R ℓ_r entry.inner entry.valSym entry.origTy (by grind))
        | _ => simp at hp1
      · right; exact ih (fun z hz => hall z (.tail _ hz)) (by grind)

private theorem sm_absProjBorrowsShrFracSum_filter_eq_L (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) (xs : List LLBC.Loan) (hnd : xs.Nodup) :
    ∀ es : List AbsProjEntry,
      (∀ e ∈ es, ∀ ℓ_r, (match e with
        | .projBorrows σ _ R => match Γ_symB.get? σ with
          | none => (0 : Rat)
          | some entry => typedValShrFracSum krate id R entry.fracMap ℓ_r entry.valSym entry.origTy + symBInnerFracSum krate id R ℓ_r entry
        | _ => 0) > 0 → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
      (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then absProjBorrowsShrFracSum krate Γ_symB id ℓ_r es else 0).sum =
        absProjBorrowsShrFracSum krate Γ_symB L ℓ_p es := by
  intro es hcov
  induction es with
  | nil => exact sm_rat_sum_eq_zero xs _ fun _ _ => by split; { simp [absProjBorrowsShrFracSum] }; rfl
  | cons e es ih =>
    simp only [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons] at ih ⊢
    have hhd : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then
        (match e with
         | .projBorrows σ _ R => match Γ_symB.get? σ with
           | none => (0 : Rat)
           | some entry => typedValShrFracSum krate id R entry.fracMap ℓ_r entry.valSym entry.origTy + symBInnerFracSum krate id R ℓ_r entry
         | _ => 0) else 0).sum =
        (match e with
         | .projBorrows σ _ R => match Γ_symB.get? σ with
           | none => (0 : Rat)
           | some entry => typedValShrFracSum krate L R entry.fracMap ℓ_p entry.valSym entry.origTy + symBInnerFracSum krate L R ℓ_p entry
         | _ => 0) := by
      cases e with
      | projBorrows σ τ R =>
        dsimp only; cases hg : Γ_symB.get? σ with
        | none => exact sm_rat_sum_eq_zero xs _ fun _ _ => by split <;> rfl
        | some entry =>
          have ht1 := sm_typedValShrFracSum_filter_eq_L krate L ℓ_p R xs hnd entry.fracMap entry.valSym entry.origTy
            fun ℓ_r hp hL => hcov e (.head _) ℓ_r (by simp [hg]; have := symBInnerFracSum_nonneg krate id R ℓ_r entry; grind) hL
          have ht2 := sm_symBInnerFracSumCore_filter_eq_L krate L ℓ_p R xs hnd entry.inner entry.valSym entry.origTy
            fun ℓ_r hp hL => hcov e (.head _) ℓ_r (by simp [hg]; have := typedValShrFracSum_nonneg krate id R ℓ_r entry.valSym entry.fracMap entry.origTy; grind) hL
          rw [← ht1, ← ht2, ← sm_rat_sum_map_add]
          congr 1; refine List.map_congr_left fun ℓ_r _ => ?_
          by_cases hL : L ℓ_r = ℓ_p <;> simp [hL, symBInnerFracSum]
      | _ => exact sm_rat_sum_eq_zero xs _ fun _ _ => by split <;> rfl
    have htl := ih fun z hz ℓ_r hp hL => hcov z (.tail _ hz) ℓ_r hp hL
    rw [← hhd, ← htl, ← sm_rat_sum_map_add]
    congr 1; refine List.map_congr_left fun ℓ_r _ => ?_
    by_cases hL : L ℓ_r = ℓ_p <;> simp [hL, absProjBorrowsShrFracSum]

private theorem sm_optPinToks_by_root_expand {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (f : LLBC.Loan → Rat) (hf_nn : ∀ ℓ_r, 0 ≤ f ℓ_r) :
    ∀ (all_r sub_r : List LLBC.Loan), all_r.Nodup → sub_r.Nodup →
      (∀ ℓ_r ∈ all_r, 0 < f ℓ_r → ℓ_r ∈ sub_r) →
      ([∗list] ℓ_r ∈ sub_r, smOptPinTokByRoot L S γt ℓ_r (f ℓ_r)) ⊢@{IProp GF}
        ([∗list] ℓ_r ∈ all_r, smOptPinTokByRoot L S γt ℓ_r (f ℓ_r))
  | [], _, _, _, _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | ℓ_r :: rest, sub_r, hnd_all, hnd_sub, hcov => by
    rw [List.nodup_cons] at hnd_all
    by_cases hpos : 0 < f ℓ_r
    · have hm : ℓ_r ∈ sub_r := hcov ℓ_r (.head _) hpos
      obtain ⟨pre, post, hsp⟩ := List.append_of_mem hm
      have hperm : sub_r.Perm (ℓ_r :: (pre ++ post)) := hsp ▸ List.perm_middle
      have hnd_sub' : (pre ++ post).Nodup := (List.nodup_cons.mp (hperm.nodup_iff.mp hnd_sub)).2
      have hcov' : ∀ x ∈ rest, 0 < f x → x ∈ pre ++ post := fun x hx hpx => by
        have hx_sub := hcov x (.tail _ hx) hpx
        rw [hsp, List.mem_append, List.mem_cons] at hx_sub
        rcases hx_sub with h1 | rfl | h2
        · exact List.mem_append_left _ h1
        · exact absurd hx hnd_all.1
        · exact List.mem_append_right _ h2
      iintro H
      icases (BigSepL.bigSepL_perm (PROP := IProp GF) hperm).1 $$ H with H1
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H1 with ⟨Hhd, Htl⟩
      ihave Htl' := sm_optPinToks_by_root_expand L S γt f hf_nn rest (pre ++ post) hnd_all.2 hnd_sub' hcov' $$ Htl
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hhd Htl'
    · have hz : f ℓ_r = 0 := sm_optPinTok_nonneg_of_not_pos (hf_nn ℓ_r) hpos
      iintro H
      ihave Htl' := sm_optPinToks_by_root_expand L S γt f hf_nn rest sub_r hnd_all.2 hnd_sub
        (fun x hx hpx => hcov x (.tail _ hx) hpx) $$ H
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr [Htl']
      · unfold smOptPinTokByRoot; rw [hz]; iapply (sm_optPinTokByPhys_zero S γt (L ℓ_r)).2; itrivial
      · iexact Htl'

private theorem sm_mergeCancelled_entries_sub :
    ∀ {B₁ A₂ A_merged : RegionAbs} {cancelled : List AbsProjEntry},
      MergeCancelledEntries B₁ A₂ A_merged cancelled →
      ∀ e ∈ A_merged.entries, e ∈ B₁.entries ∨ e ∈ A₂.entries
  | _, _, _, _, .union _ _ _ _ _ _ => fun _ he => List.mem_append.mp he
  | _, _, _, _, .mutCancel hes₁ hes₂ _ hrest => fun e he => by
    rcases sm_mergeCancelled_entries_sub hrest e he with h1 | h2
    · rw [hes₁]; simp only [List.mem_append] at h1 ⊢; exact Or.inl (h1.elim (fun a => Or.inl (Or.inl a)) Or.inr)
    · rw [hes₂]; simp only [List.mem_append] at h2 ⊢; exact Or.inr (h2.elim (fun a => Or.inl (Or.inl a)) Or.inr)
  | _, _, _, _, .shrCancel _ hes₂ hrest => fun e he => by
    rcases sm_mergeCancelled_entries_sub hrest e he with h1 | h2
    · exact Or.inl h1
    · rw [hes₂]; simp only [List.mem_append] at h2 ⊢; exact Or.inr (h2.elim (fun a => Or.inl (Or.inl a)) Or.inr)
  | _, _, _, _, .projCancel hes₁ hes₂ _ hrest => fun e he => by
    rcases sm_mergeCancelled_entries_sub hrest e he with h1 | h2
    · rw [hes₁]; simp only [List.mem_append] at h1 ⊢; exact Or.inl (h1.elim (fun a => Or.inl (Or.inl a)) Or.inr)
    · rw [hes₂]; simp only [List.mem_append] at h2 ⊢; exact Or.inr (h2.elim (fun a => Or.inl (Or.inl a)) Or.inr)

private theorem sm_merge_reconcile_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hinj : ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L)
    (hqret : ∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true)
    (hlocSide : wit.localShrSide.Covers wit.ledger)
    {A₁ A₂ B₁ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hB₁_ent : B₁.entries = A₁.entries)
    (fs_m fs_c gs_c : List AbsEntryFrac) (cancelled : List AbsProjEntry)
    (bag' : CallShrWandsBag T GF Eff pc wit.S wit.L γt) :
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
    let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
      if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
      else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
    MergeCancelledEntries B₁ A₂ A_merged cancelled →
    A_merged.entries.length = fs_m.length → cancelled.length = fs_c.length → cancelled.length = gs_c.length →
    (∀ e ∈ cancelled, e.isLoanShr = false) →
    (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
        absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
      absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
        absEntriesShrFracSum ownsSnap L cancelled fs_c ℓ_p) →
    (∀ ownsSnap ℓ_r, absEntriesShrFracSum ownsSnap id B₁.entries (wit.F_abs A₁.id) ℓ_r +
        absEntriesShrFracSum ownsSnap id A₂.entries (wit.F_abs A₂.id) ℓ_r + wit.callShrBag.cancelledFracSym ℓ_r =
      absEntriesShrFracSum ownsSnap id A_merged.entries fs_m ℓ_r +
        absEntriesShrFracSum ownsSnap id cancelled gs_c ℓ_r + bag'.cancelledFracSym ℓ_r) →
    (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p B₁.entries +
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
      absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries +
        absProjBorrowsShrFracSum kr ΓB L ℓ_p cancelled) →
    (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L B₁.entries (wit.F_abs A₁.id) ℓ_p +
        absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
      absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p +
        absEntriesSymBShrFracSum ownsSnap ΓB L cancelled fs_c ℓ_p) →
    (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
        absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
      absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
        absEntriesResFracSum ownsSnap L cancelled fs_c ℓ_p) →
    (cancelled = [] → bag'.cancelledFracSym = wit.callShrBag.cancelledFracSym) →
    InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt cancelled gs_c -∗
    wit.ledger.inv -∗ wit.absLedger.inv -∗
    |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
      (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms bag'.cancelledFracSym),
      ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
       (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
       wit.localShrSide.Covers ledger' ∧
       (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
         e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
         e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
       (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
      ledger'.inv ∗ absLedger'.inv := by
  intro Ω' F_abs' shrReqs' hmc _hlm _hlc _hlg _hno_ls hsum_shr hsum_sym hsum_pb hsum_sb hsum_res _hcanc_nil
  iintro Hcan Hled HabsLed
  have hA₁_mem : A₁ ∈ Ω.abs := List.mem_of_find?_eq_some hA₁
  have hA₂_mem : A₂ ∈ Ω.abs := List.mem_of_find?_eq_some hA₂
  have huniq₁ := hwf.partialWF.allUniqueAbs.uniqueAt hA₁_mem
  have huniq₂ := hwf.partialWF.allUniqueAbs.uniqueAt hA₂_mem
  have hp1 := cntPerm_cons_removeAbs_of_findAbs? hA₁ huniq₁
  have hA₂' : (Ω.removeAbs A₁.id).findAbs? A₂.id = some A₂ := by
    rw [SymState.findAbs?_removeAbs_ne Ω hne.symm]; exact hA₂
  have huniq₂' : (Ω.removeAbs A₁.id).UniqueAbsAt A₂.id := by
    have hpeq := List.Perm.countP_eq (fun B : RegionAbs => B.id == A₂.id) hp1
    simp only [List.countP_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at hpeq
    dsimp only [SymState.UniqueAbsAt] at huniq₂ ⊢; omega
  have hp2 := cntPerm_cons_removeAbs_of_findAbs? hA₂' huniq₂'
  let Ω_rem := (Ω.removeAbs A₁.id).removeAbs A₂.id
  have hp_Ω : Ω.abs.Perm (A₁ :: A₂ :: Ω_rem.abs) := hp1.trans (.cons A₁ hp2)
  have hΩ'_eq : { Ω_rem with abs := Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id A_merged.id) }.pushAbs A_merged = Ω' := by
    dsimp only [Ω', Ω_rem, SymState.rewriteParentAll, SymState.dedupParentsAll, SymState.pushAbs, dagCompose_updRemAbs]
    rw [List.map_map, List.map_map]; rfl
  have hp_Ω' : Ω'.abs.Perm (A_merged :: (Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id A_merged.id))) := by
    rw [← hΩ'_eq]; exact List.perm_append_singleton A_merged _ |>.symm
  have hsub_abs' : ∀ B' ∈ Ω'.abs, B' = A_merged ∨ ∃ B ∈ Ω_rem.abs, B' = dagCompose_updRemAbs A₁.id A₂.id A_merged.id B := fun B' hB' => by
    rcases List.mem_cons.mp (hp_Ω'.subset hB') with rfl | hm
    · exact Or.inl rfl
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hm; exact Or.inr ⟨B, hB, rfl⟩
  have hrem_mem : ∀ B ∈ Ω_rem.abs, B ∈ Ω.abs ∧ B.id ≠ A₁.id ∧ B.id ≠ A₂.id := fun B hB =>
    dagCompose_mem_removeAbs2_iff.mp hB
  have hcan_sub : ∀ e ∈ cancelled, (∃ ℓ ty, e = .borrowShr ℓ ty) ∨ (∃ σ τ R, e = .projBorrows σ τ R) ∨
      (∃ ℓ v, e = .borrowMut ℓ v ∧ v.hasNoLoansOrBorrows = true) := fun e he =>
    (sm_mergeCancelled_spec hmc e he).imp (fun ⟨ℓ, ty, _, h, _⟩ => ⟨ℓ, ty, h⟩) (fun h => Or.inl h)
  have hcan_sb0 : ∀ owns₀ ΓB L₀ ℓ_p, absEntriesSymBShrFracSum owns₀ ΓB L₀ cancelled fs_c ℓ_p = 0 := by
    intro owns₀ ΓB L₀ ℓ_p; unfold absEntriesSymBShrFracSum
    refine sm_rat_sum_eq_zero _ _ fun p hp => ?_
    obtain ⟨he, _⟩ := List.of_mem_zip hp
    rcases sm_mergeCancelled_spec hmc p.1 he with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;> cases p.2 <;> rfl
  have hcan_res0 : ∀ owns₀ L₀ ℓ_p, absEntriesResFracSum owns₀ L₀ cancelled fs_c ℓ_p = 0 := by
    intro owns₀ L₀ ℓ_p; unfold absEntriesResFracSum
    refine sm_rat_sum_eq_zero _ _ fun p hp => ?_
    obtain ⟨he, _⟩ := List.of_mem_zip hp
    rcases sm_mergeCancelled_spec hmc p.1 he with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;> cases p.2 <;> rfl
  let owns₀ : LLBC.Loan → Bool := fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)
  let fCan : LLBC.Loan → Rat := fun ℓ_r =>
    absEntriesShrFracSum owns₀ id cancelled gs_c ℓ_r + absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB id ℓ_r cancelled
  have hfCan_nn : ∀ ℓ_r, 0 ≤ fCan ℓ_r := fun ℓ_r => Rat.add_nonneg
    (absEntriesShrFracSum_nonneg owns₀ id ℓ_r cancelled gs_c) (absProjBorrowsShrFracSum_nonneg sc.env.krate wit.Γ_symB id ℓ_r cancelled)
  let p_loc := wit.ledger.entries.map (·.ℓ_phys)
  have hnd_p_loc : p_loc.Nodup := by
    suffices aux : ∀ (es : List _), (es.map (·.ℓ_root)).Nodup → (es.map (·.ℓ_phys)).Nodup from
      aux wit.ledger.entries wit.ledger.nodupRoot
    intro es hnd_r; induction es with
    | nil => exact .nil
    | cons e es ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd_r ⊢
      refine ⟨fun ⟨e', he', heq⟩ => ?_, ih hnd_r.2⟩
      have h1 : IsExtPhysicalRootLoan sc.ext Ω sc.sglob e.ℓ_root := Or.inl e.hosted
      have h2 : IsExtPhysicalRootLoan sc.ext Ω sc.sglob e'.ℓ_root := Or.inl e'.hosted
      have hroot_eq := hinj.rootInj e'.ℓ_root e.ℓ_root h2 h1 (e'.hL.trans (heq.trans e.hL.symm))
      exact hnd_r.1 ⟨e', he', hroot_eq⟩
  let allCanRoots := (cancelled.flatMap (smCancelledEntryRoots wit.Γ_symB)).eraseDups
  have hnd_allCan : allCanRoots.Nodup := nodup_eraseDups_local _
  let r_loc := allCanRoots.filter (fun ℓ_r => p_loc.contains (wit.L ℓ_r))
  let r_abs := allCanRoots.filter (fun ℓ_r => !p_loc.contains (wit.L ℓ_r) && (wit.absLedger.entries.map (·.ℓ_root)).contains ℓ_r)
  have hnd_loc : r_loc.Nodup := hnd_allCan.filter _
  have hnd_abs : r_abs.Nodup := hnd_allCan.filter _
  have hdisj_la : r_loc.Disjoint r_abs := fun x h1 h2 => by
    simp only [r_loc, r_abs, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
    rw [h1.2] at h2; cases h2.2.1
  have hnd_la : (r_loc ++ r_abs).Nodup := List.nodup_append.mpr ⟨hnd_loc, hnd_abs, hdisj_la⟩
  icases (sm_absEntries_cancelled_extract_optPinToks_by_root sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
      (r_loc ++ r_abs) hnd_la owns₀ cancelled gs_c hcan_sub) $$ Hcan with Htoks_la
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Htoks_la with ⟨Htoks_loc, Htoks_abs⟩
  have hr_loc_in : ∀ ℓ_r ∈ r_loc, wit.L ℓ_r ∈ p_loc := fun ℓ_r hr => by
    simp only [r_loc, List.mem_filter, List.contains_eq_mem] at hr; exact hr.2
  ihave Hphys_loc := sm_collect_optPinToks_by_phys wit.L wit.S γt fCan hfCan_nn p_loc hnd_p_loc r_loc hr_loc_in $$ Htoks_loc
  let fp_all : LLBC.Loan → Rat := fun ℓ_p =>
    absEntriesShrFracSum wit.S.ownsSnapFn wit.L cancelled fs_c ℓ_p + absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p cancelled
  have hfp_nn : ∀ ℓ_p, 0 ≤ fp_all ℓ_p := fun ℓ_p => Rat.add_nonneg
    (absEntriesShrFracSum_nonneg wit.S.ownsSnapFn wit.L ℓ_p cancelled fs_c)
    (absProjBorrowsShrFracSum_nonneg sc.env.krate wit.Γ_symB wit.L ℓ_p cancelled)
  have hloc_match : ∀ ℓ_p ∈ p_loc,
      (r_loc.map fun ℓ_v => if wit.L ℓ_v == ℓ_p then fCan ℓ_v else 0).sum = fp_all ℓ_p := by
    intro ℓ_p hp
    obtain ⟨e_loc, he_loc, rfl⟩ := List.mem_map.mp hp
    have hcan_es0 : absEntriesShrFracSum wit.S.ownsSnapFn wit.L cancelled fs_c e_loc.ℓ_phys = 0 := by
      unfold absEntriesShrFracSum; refine sm_rat_sum_eq_zero _ _ fun ⟨ec, fc⟩ hp => ?_
      have hec := (List.of_mem_zip hp).1
      rcases sm_mergeCancelled_spec hmc ec hec with ⟨ℓ, ty, snap, rfl, hloan⟩ | ⟨σ, τ, R, rfl⟩
      · cases fc <;> try rfl
        dsimp only [absEntryFracVal]; split
        · rename_i hLeq; exfalso
          have hL_eq : wit.L ℓ = wit.L e_loc.ℓ_root := (beq_iff_eq.mp hLeq).trans e_loc.hL.symm
          exact hinj.symAbsPhysDisj e_loc.ℓ_root ℓ e_loc.hosted ⟨A₁, hA₁_mem, snap, hB₁_ent ▸ hloan⟩ hL_eq.symm
        · rfl
      · cases fc <;> rfl
    have hcan_id_es0 : ∀ ℓ_v, wit.L ℓ_v = e_loc.ℓ_phys → absEntriesShrFracSum owns₀ id cancelled gs_c ℓ_v = 0 := by
      intro ℓ_v hLv; unfold absEntriesShrFracSum; refine sm_rat_sum_eq_zero _ _ fun ⟨ec, gc⟩ hp => ?_
      have hec := (List.of_mem_zip hp).1
      rcases sm_mergeCancelled_spec hmc ec hec with ⟨ℓ, ty, snap, rfl, hloan⟩ | ⟨σ, τ, R, rfl⟩
      · cases gc <;> try rfl
        dsimp only [absEntryFracVal]; split
        · rename_i hLeq; exfalso; have hll : ℓ = ℓ_v := beq_iff_eq.mp hLeq; subst hll
          exact hinj.symAbsPhysDisj e_loc.ℓ_root ℓ e_loc.hosted ⟨A₁, hA₁_mem, snap, hB₁_ent ▸ hloan⟩ (e_loc.hL.trans hLv.symm)
        · rfl
      · cases gc <;> rfl
    have hmap_eq : (r_loc.map fun ℓ_v => if wit.L ℓ_v == e_loc.ℓ_phys then fCan ℓ_v else 0) =
        (r_loc.map fun ℓ_v => if wit.L ℓ_v == e_loc.ℓ_phys then absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB id ℓ_v cancelled else 0) := by
      refine List.map_congr_left fun ℓ_v _ => ?_
      by_cases hLv : wit.L ℓ_v = e_loc.ℓ_phys
      · simp [hLv, fCan, hcan_id_es0 ℓ_v hLv]
      · simp [beq_false_of_ne hLv]
    rw [hmap_eq, sm_absProjBorrowsShrFracSum_filter_eq_L sc.env.krate wit.Γ_symB wit.L e_loc.ℓ_phys r_loc hnd_loc cancelled]
    · dsimp only [fp_all]; rw [hcan_es0, Rat.zero_add]
    · intro ec hec ℓ_v hpv hLv
      have hpos_all : 0 < fCan ℓ_v := by
        dsimp only [fCan]; have ha := absEntriesShrFracSum_nonneg owns₀ id ℓ_v cancelled gs_c
        cases ec with
        | projBorrows σ τ R =>
          have hm : (match (.projBorrows σ τ R : AbsProjEntry) with
              | .projBorrows σ' _ R' => match wit.Γ_symB.get? σ' with
                | none => (0 : Rat) | some entry => typedValShrFracSum sc.env.krate id R' entry.fracMap ℓ_v entry.valSym entry.origTy + symBInnerFracSum sc.env.krate id R' ℓ_v entry
              | _ => 0) ≤ absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB id ℓ_v cancelled := by
            suffices aux : ∀ (cs : List AbsProjEntry), .projBorrows σ τ R ∈ cs →
                (match (.projBorrows σ τ R : AbsProjEntry) with
                  | .projBorrows σ' _ R' => match wit.Γ_symB.get? σ' with
                    | none => (0 : Rat) | some entry => typedValShrFracSum sc.env.krate id R' entry.fracMap ℓ_v entry.valSym entry.origTy + symBInnerFracSum sc.env.krate id R' ℓ_v entry
                  | _ => 0) ≤ absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB id ℓ_v cs from
              aux cancelled hec
            intro cs hec; induction cs with
            | nil => cases hec
            | cons x xs ih =>
              simp only [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons]
              have hx_nn : 0 ≤ match x with
                  | .projBorrows σ' _ R' => match wit.Γ_symB.get? σ' with
                    | none => (0 : Rat) | some entry => typedValShrFracSum sc.env.krate id R' entry.fracMap ℓ_v entry.valSym entry.origTy + symBInnerFracSum sc.env.krate id R' ℓ_v entry
                  | _ => 0 := by
                cases x with | projBorrows σ' _ R' => dsimp only; cases wit.Γ_symB.get? σ' with | none => exact Rat.le_refl | some _ => exact Rat.add_nonneg (typedValShrFracSum_nonneg ..) (symBInnerFracSum_nonneg ..) | _ => exact Rat.le_refl
              have hxs_nn := absProjBorrowsShrFracSum_nonneg sc.env.krate wit.Γ_symB id ℓ_v xs
              rcases List.mem_cons.mp hec with rfl | htl
              · grind
              · have := ih htl; grind
          grind
        | _ => simp at hpv
      have hm_can : ℓ_v ∈ allCanRoots := List.mem_eraseDups.mpr (sm_mem_cancelledRoots_of_pos sc.env.krate wit.Γ_symB owns₀ hmc gs_c ℓ_v hpos_all)
      exact List.mem_filter.mpr ⟨hm_can, List.contains_iff_mem.mpr (hLv ▸ List.mem_map_of_mem he_loc)⟩
  ihave Hphys_loc' := sm_optPinToks_congr_fn_phys_mem wit.S γt p_loc _ fp_all hloc_match $$ Hphys_loc
  have hsum_phys_eq : ∀ ℓ_p,
      stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω' wit.Γ_symB wit.L wit.F_loc wit.F_anon F_abs' ℓ_p wit.complSyms + fp_all ℓ_p =
      stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := by
    intro ℓ_p; unfold stateShrFracSumPhys
    have hloc_eq : Ω'.locals = Ω.locals := by rw [← hΩ'_eq]; rfl
    have han_eq : Ω'.anons = Ω.anons := by rw [← hΩ'_eq]; rfl
    rw [hloc_eq, han_eq]
    have hrem_eq : (Ω_rem.abs.map fun B => absEntriesShrFracSum wit.S.ownsSnapFn wit.L B.entries (wit.F_abs B.id) ℓ_p +
          absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p B.entries +
          absEntriesSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L B.entries (wit.F_abs B.id) ℓ_p) =
        ((Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id A_merged.id)).map fun B =>
          absEntriesShrFracSum wit.S.ownsSnapFn wit.L B.entries (F_abs' B.id) ℓ_p +
          absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p B.entries +
          absEntriesSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L B.entries (F_abs' B.id) ℓ_p) := by
      rw [List.map_map]; refine List.map_congr_left fun B hB => ?_
      have hne_m : B.id ≠ A_merged.id := fun h => hfresh ⟨B, hB, h⟩
      simp [dagCompose_updRemAbs, F_abs', hne_m]
    rw [os_rat_perm_sum_eq (hp_Ω'.map _), os_rat_perm_sum_eq (hp_Ω.map _),
        List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ← hrem_eq]
    simp only [F_abs', beq_self_eq_true, ↓reduceIte]
    have h1 := hsum_shr wit.S.ownsSnapFn wit.L ℓ_p; rw [hB₁_ent] at h1
    have h2 := hsum_pb sc.env.krate wit.Γ_symB wit.L ℓ_p; rw [hB₁_ent] at h2
    have h3 := hsum_sb wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p; rw [hB₁_ent, hcan_sb0] at h3
    dsimp only [fp_all]; grind
  have hsum_res_le : ∀ ℓ_p,
      stateResOnlyFracSum wit.S.ownsSnapFn Ω' wit.L wit.F_loc wit.F_anon F_abs' ℓ_p ≤
      stateResOnlyFracSum wit.S.ownsSnapFn Ω wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p := by
    intro ℓ_p; unfold stateResOnlyFracSum
    have hloc_eq : Ω'.locals = Ω.locals := by rw [← hΩ'_eq]; rfl
    have han_eq : Ω'.anons = Ω.anons := by rw [← hΩ'_eq]; rfl
    rw [hloc_eq, han_eq]
    have hrem_eq : (Ω_rem.abs.map fun B => absEntriesResFracSum wit.S.ownsSnapFn wit.L B.entries (wit.F_abs B.id) ℓ_p) =
        ((Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id A_merged.id)).map fun B =>
          absEntriesResFracSum wit.S.ownsSnapFn wit.L B.entries (F_abs' B.id) ℓ_p) := by
      rw [List.map_map]; refine List.map_congr_left fun B hB => ?_
      have hne_m : B.id ≠ A_merged.id := fun h => hfresh ⟨B, hB, h⟩
      simp [dagCompose_updRemAbs, F_abs', hne_m]
    rw [os_rat_perm_sum_eq (hp_Ω'.map _), os_rat_perm_sum_eq (hp_Ω.map _),
        List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ← hrem_eq]
    simp only [F_abs', beq_self_eq_true, ↓reduceIte]
    have h4 := hsum_res wit.S.ownsSnapFn wit.L ℓ_p; rw [hB₁_ent, hcan_res0] at h4; grind
  have hsum_sym_eq : ∀ ℓ_r,
      stateShrFracSumSym owns₀ sc.env.krate Ω' wit.Γ_symB wit.F_loc wit.F_anon F_abs' ℓ_r wit.complSyms +
        bag'.cancelledFracSym ℓ_r + fCan ℓ_r =
      stateShrFracSumSym owns₀ sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms +
        wit.callShrBag.cancelledFracSym ℓ_r := by
    intro ℓ_r; unfold stateShrFracSumSym stateShrFracSumPhys
    have hloc_eq : Ω'.locals = Ω.locals := by rw [← hΩ'_eq]; rfl
    have han_eq : Ω'.anons = Ω.anons := by rw [← hΩ'_eq]; rfl
    rw [hloc_eq, han_eq]
    have hrem_eq : (Ω_rem.abs.map fun B => absEntriesShrFracSum owns₀ id B.entries (wit.F_abs B.id) ℓ_r +
          absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB id ℓ_r B.entries +
          absEntriesSymBShrFracSum owns₀ wit.Γ_symB id B.entries (wit.F_abs B.id) ℓ_r) =
        ((Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id A_merged.id)).map fun B =>
          absEntriesShrFracSum owns₀ id B.entries (F_abs' B.id) ℓ_r +
          absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB id ℓ_r B.entries +
          absEntriesSymBShrFracSum owns₀ wit.Γ_symB id B.entries (F_abs' B.id) ℓ_r) := by
      rw [List.map_map]; refine List.map_congr_left fun B hB => ?_
      have hne_m : B.id ≠ A_merged.id := fun h => hfresh ⟨B, hB, h⟩
      simp [dagCompose_updRemAbs, F_abs', hne_m]
    rw [os_rat_perm_sum_eq (hp_Ω'.map _), os_rat_perm_sum_eq (hp_Ω.map _),
        List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ← hrem_eq]
    simp only [F_abs', beq_self_eq_true, ↓reduceIte]
    have h1 := hsum_sym owns₀ ℓ_r; rw [hB₁_ent] at h1
    have h2 := hsum_pb sc.env.krate wit.Γ_symB id ℓ_r; rw [hB₁_ent] at h2
    have h3 := hsum_sb owns₀ wit.Γ_symB id ℓ_r; rw [hB₁_ent, hcan_sb0] at h3
    dsimp only [fCan]; grind
  have hshr_pres_ledger : ∀ ℓ_r, SymHoleHostedLoanShr Ω ℓ_r → SymStateContainsBorrowShr Ω ℓ_r → SymStateContainsBorrowShr Ω' ℓ_r := by
    intro ℓ_r hhost hsh
    rcases hsh with h1 | h2 | ⟨B, hB, e, he, hm⟩
    · exact Or.inl (by simpa [SymState.getLocal?, ← hΩ'_eq] using h1)
    · exact Or.inr (Or.inl (by simpa [SymState.getAnon?, ← hΩ'_eq] using h2))
    · by_cases h1 : B.id = A₁.id
      · have hBA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₁ hB h1; subst hBA
        have he_am : e ∈ A_merged.entries := by
          cases e with
          | borrowShr ℓ₀ ty₀ =>
            suffices aux : ∀ {es₁ es₂ es_m can : List AbsProjEntry},
                MergeCancel es₁ es₂ es_m can → .borrowShr ℓ₀ ty₀ ∈ es₁ → .borrowShr ℓ₀ ty₀ ∈ es_m from
              aux hmc (hB₁_ent ▸ he)
            intro es₁ es₂ es_m can hmc' h0; induction hmc' with
            | union => exact List.mem_append_left _ h0
            | mutCancel hes₁ _ _ _ ih =>
              apply ih; rw [hes₁, List.mem_append, List.mem_append, List.mem_singleton] at h0
              rcases h0 with (ha | hc) | hb; exact List.mem_append_left _ ha; cases hc; exact List.mem_append_right _ hb
            | shrCancel _ _ _ ih => exact ih h0
            | projCancel hes₁ _ _ _ ih =>
              apply ih; rw [hes₁, List.mem_append, List.mem_append, List.mem_singleton] at h0
              rcases h0 with (ha | hc) | hb; exact List.mem_append_left _ ha; cases hc; exact List.mem_append_right _ hb
          | borrowMut _ _ | loanShr _ _ =>
            dsimp only at hm
            suffices aux : ∀ {es₁ es₂ es_m can : List AbsProjEntry},
                MergeCancel es₁ es₂ es_m can → e ∈ es₁ → e ∈ es_m from
              aux hmc (hB₁_ent ▸ he)
            intro es₁ es₂ es_m can hmc' h0; induction hmc' with
            | union => exact List.mem_append_left _ h0
            | mutCancel hes₁ _ _ _ ih =>
              apply ih; rw [hes₁, List.mem_append, List.mem_append, List.mem_singleton] at h0
              rcases h0 with (ha | rfl) | hb; exact List.mem_append_left _ ha; cases hm; exact List.mem_append_right _ hb
            | shrCancel _ _ _ ih => exact ih h0
            | projCancel hes₁ _ _ _ ih =>
              apply ih; rw [hes₁, List.mem_append, List.mem_append, List.mem_singleton] at h0
              rcases h0 with (ha | rfl) | hb; exact List.mem_append_left _ ha; cases hm; exact List.mem_append_right _ hb
          | _ => exact False.elim hm
        exact Or.inr (Or.inr ⟨A_merged, hp_Ω'.symm.subset (.head _), e, he_am, hm⟩)
      · by_cases h2 : B.id = A₂.id
        · have hBA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hB h2; subst hBA
          have he_am : e ∈ A_merged.entries := by
            cases e with
            | borrowShr ℓ₀ ty₀ =>
              dsimp only at hm; subst hm
              have hne_loan : ∀ sn, .loanShr ℓ_r sn ∉ B₁.entries := fun sn hs =>
                hinj.symAbsPhysDisj ℓ_r ℓ_r hhost ⟨A₁, hA₁_mem, sn, hB₁_ent ▸ hs⟩ rfl
              suffices aux : ∀ {es₁ es₂ es_m can : List AbsProjEntry},
                  MergeCancel es₁ es₂ es_m can → .borrowShr ℓ_r ty₀ ∈ es₂ →
                  (∀ sn, .loanShr ℓ_r sn ∉ es₁) → .borrowShr ℓ_r ty₀ ∈ es_m from
                aux hmc he hne_loan
              intro es₁ es₂ es_m can hmc' he' hne_l; induction hmc' with
              | union => exact List.mem_append_right _ he'
              | mutCancel hes₁ hes₂ _ _ ih =>
                refine ih (by rw [hes₂, List.mem_append, List.mem_append, List.mem_singleton] at he'; rcases he' with (ha | hc) | hb; exact List.mem_append_left _ ha; cases hc; exact List.mem_append_right _ hb)
                  (fun sn h => hne_l sn (by rw [hes₁]; simp only [List.mem_append]; exact (List.mem_append.mp h).elim (Or.inl ∘ Or.inl) Or.inr))
              | shrCancel hloan hes₂ _ ih =>
                rw [hes₂, List.mem_append, List.mem_append, List.mem_singleton] at he'
                rcases he' with (ha | hc) | hb
                · exact ih (List.mem_append_left _ ha) hne_l
                · cases hc; exact absurd hloan (hne_l _)
                · exact ih (List.mem_append_right _ hb) hne_l
              | projCancel hes₁ hes₂ _ _ ih =>
                refine ih (by rw [hes₂, List.mem_append, List.mem_append, List.mem_singleton] at he'; rcases he' with (ha | hc) | hb; exact List.mem_append_left _ ha; cases hc; exact List.mem_append_right _ hb)
                  (fun sn h => hne_l sn (by rw [hes₁]; simp only [List.mem_append]; exact (List.mem_append.mp h).elim (Or.inl ∘ Or.inl) Or.inr))
            | borrowMut _ _ | loanShr _ _ =>
              dsimp only at hm
              suffices aux : ∀ {es₁ es₂ es_m can : List AbsProjEntry},
                  MergeCancel es₁ es₂ es_m can → e ∈ es₂ → e ∈ es_m from
                aux hmc he
              intro es₁ es₂ es_m can hmc' he'; induction hmc' with
              | union => exact List.mem_append_right _ he'
              | mutCancel _ hes₂ hplain _ ih =>
                apply ih; rw [hes₂, List.mem_append, List.mem_append, List.mem_singleton] at he'
                rcases he' with (ha | rfl) | hb
                · exact List.mem_append_left _ ha
                · exfalso; have hnb := (SymVal.hasNoLoansOrBorrows_iff _).mp hplain
                  have hbt : (SymVal.hasBorrows _) = true := by
                    suffices hbv : ∀ {w : SymVal}, symValContainsBorrowShrLeaf ℓ_r w → w.hasBorrows = true from hbv hm
                    intro w hw; induction hw with
                    | borrowShr => simp [SymVal.hasBorrows]
                    | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.hasBorrows] using ih
                    | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
                      simp only [SymVal.hasBorrows, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
                      exact ⟨_, hf, ih⟩
                  rw [hnb.2] at hbt; cases hbt
                · exact List.mem_append_right _ hb
              | shrCancel _ hes₂ _ ih =>
                apply ih; rw [hes₂, List.mem_append, List.mem_append, List.mem_singleton] at he'
                rcases he' with (ha | hc) | hb; exact List.mem_append_left _ ha; cases hc; exact List.mem_append_right _ hb
              | projCancel _ hes₂ _ _ ih =>
                apply ih; rw [hes₂, List.mem_append, List.mem_append, List.mem_singleton] at he'
                rcases he' with (ha | hc) | hb; exact List.mem_append_left _ ha; cases hc; exact List.mem_append_right _ hb
            | _ => exact False.elim hm
          exact Or.inr (Or.inr ⟨A_merged, hp_Ω'.symm.subset (.head _), e, he_am, hm⟩)
        · have hBrem : B ∈ Ω_rem.abs := dagCompose_mem_removeAbs2_iff.mpr ⟨hB, h1, h2⟩
          exact Or.inr (Or.inr ⟨dagCompose_updRemAbs A₁.id A₂.id A_merged.id B,
            hp_Ω'.symm.subset (.tail _ (List.mem_map_of_mem hBrem)), e, he, hm⟩)
  have hsh_pres : ∀ ℓ_r ℓ_p, SymHoleHostedLoanShr Ω ℓ_r →
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms →
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω' wit.Γ_symB wit.L wit.F_loc wit.F_anon F_abs' ℓ_r ℓ_p wit.complSyms := by
    intro ℓ_r ℓ_p hh ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩
    refine ⟨⟨fun x v hx => (hl x v (by simpa [SymState.getLocal?, ← hΩ'_eq] using hx)).imp id (hshr_pres_ledger ℓ_r hh),
      fun u v hu => (ha u v (by simpa [SymState.getAnon?, ← hΩ'_eq] using hu)).imp id (hshr_pres_ledger ℓ_r hh),
      fun B' hB' => ?_, hcp.imp id (hshr_pres_ledger ℓ_r hh)⟩,
     ⟨fun ℓ_v hne hL => ?_, fun ℓ_v hne hL => ?_⟩⟩
    · rcases hsub_abs' B' hB' with rfl | ⟨B, hB, rfl⟩
      · rcases hab A₁ hA₁_mem with h01 | hs1 <;> rcases hab A₂ hA₂_mem with h02 | hs2
        · left
          have hpb1 : absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p A₁.entries = 0 := by grind
          have hsb1 : absEntriesSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L A₁.entries (wit.F_abs A₁.id) ℓ_p = 0 := by grind
          have hpb2 : absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p A₂.entries = 0 := by grind
          have hsb2 : absEntriesSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L A₂.entries (wit.F_abs A₂.id) ℓ_p = 0 := by grind
          have hp_m := hsum_pb sc.env.krate wit.Γ_symB wit.L ℓ_p
          have hs_m := hsum_sb wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p
          rw [hB₁_ent] at hp_m hs_m; rw [hcan_sb0] at hs_m
          have h1 := absProjBorrowsShrFracSum_nonneg sc.env.krate wit.Γ_symB wit.L ℓ_p A_merged.entries
          have h2 := absProjBorrowsShrFracSum_nonneg sc.env.krate wit.Γ_symB wit.L ℓ_p cancelled
          have h3 := absEntriesSymBShrFracSum_nonneg wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p A_merged.entries fs_m
          simp only [F_abs', beq_self_eq_true, ↓reduceIte]; grind
        · exact Or.inr (hshr_pres_ledger ℓ_r hh hs2)
        · exact Or.inr (hshr_pres_ledger ℓ_r hh hs1)
        · exact Or.inr (hshr_pres_ledger ℓ_r hh hs1)
      · obtain ⟨hB0, _, _⟩ := hrem_mem B hB
        have hne_m : B.id ≠ A_merged.id := fun h => hfresh ⟨B, hB, h⟩
        simp only [dagCompose_updRemAbs_id, dagCompose_updRemAbs_entries, F_abs', beq_false_of_ne hne_m, Bool.false_eq_true, ↓reduceIte]
        exact (hab B hB0).imp id (hshr_pres_ledger ℓ_r hh)
    · rcases hs ℓ_v hne hL with h0 | hsh
      · left; unfold stateShrFracSumSym stateShrFracSumPhys at h0 ⊢
        have hloc_eq : Ω'.locals = Ω.locals := by rw [← hΩ'_eq]; rfl
        have han_eq : Ω'.anons = Ω.anons := by rw [← hΩ'_eq]; rfl
        rw [hloc_eq, han_eq]
        have hrem_eq : (Ω_rem.abs.map fun B => absEntriesShrFracSum owns₀ id B.entries (wit.F_abs B.id) ℓ_v +
              absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB id ℓ_v B.entries +
              absEntriesSymBShrFracSum owns₀ wit.Γ_symB id B.entries (wit.F_abs B.id) ℓ_v) =
            ((Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id A_merged.id)).map fun B =>
              absEntriesShrFracSum owns₀ id B.entries (F_abs' B.id) ℓ_v +
              absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB id ℓ_v B.entries +
              absEntriesSymBShrFracSum owns₀ wit.Γ_symB id B.entries (F_abs' B.id) ℓ_v) := by
          rw [List.map_map]; refine List.map_congr_left fun B hB => ?_
          have hne_m : B.id ≠ A_merged.id := fun h => hfresh ⟨B, hB, h⟩
          simp [dagCompose_updRemAbs, F_abs', hne_m]
        rw [os_rat_perm_sum_eq (hp_Ω'.map _), List.map_cons, List.sum_cons, ← hrem_eq]
        rw [os_rat_perm_sum_eq (hp_Ω.map _), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at h0
        simp only [F_abs', beq_self_eq_true, ↓reduceIte]
        have ha1 := hsum_shr owns₀ id ℓ_v; have ha2 := hsum_pb sc.env.krate wit.Γ_symB id ℓ_v; have ha3 := hsum_sb owns₀ wit.Γ_symB id ℓ_v
        rw [hB₁_ent] at ha1 ha2 ha3; rw [hcan_sb0] at ha3
        have hn_shr := absEntriesShrFracSum_nonneg owns₀ id ℓ_v cancelled fs_c
        have hn_pb := absProjBorrowsShrFracSum_nonneg sc.env.krate wit.Γ_symB id ℓ_v cancelled
        have hn_m1 := absEntriesShrFracSum_nonneg owns₀ id ℓ_v A_merged.entries fs_m
        have hn_m2 := absProjBorrowsShrFracSum_nonneg sc.env.krate wit.Γ_symB id ℓ_v A_merged.entries
        have hn_m3 := absEntriesSymBShrFracSum_nonneg owns₀ wit.Γ_symB id ℓ_v A_merged.entries fs_m
        have hn_rem : 0 ≤ (Ω_rem.abs.map fun B => absEntriesShrFracSum owns₀ id B.entries (wit.F_abs B.id) ℓ_v +
            absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB id ℓ_v B.entries +
            absEntriesSymBShrFracSum owns₀ wit.Γ_symB id B.entries (wit.F_abs B.id) ℓ_v).sum :=
          sm_rat_sum_nonneg_loc _ _ fun _ _ => Rat.add_nonneg (Rat.add_nonneg (absEntriesShrFracSum_nonneg ..) (absProjBorrowsShrFracSum_nonneg ..)) (absEntriesSymBShrFracSum_nonneg ..)
        have hn_loc : 0 ≤ (Ω.locals.toList.map fun (p : LocalId × LocalSlot) => match p.2 with | .dead _ => 0 | .live w => valShrFracSum owns₀ id (wit.F_loc p.1) ℓ_v w + valSymBShrFracSum owns₀ wit.Γ_symB id ℓ_v w).sum :=
          sm_rat_sum_nonneg_loc _ _ fun ⟨_, s⟩ _ => by cases s with | dead _ => exact Rat.le_refl | live _ => exact Rat.add_nonneg (valShrFracSum_nonneg ..) (valSymBShrFracSum_nonneg ..)
        have hn_an : 0 ≤ (Ω.anons.toList.map fun (p : LLBC.Unnamed × SymVal) => valShrFracSum owns₀ id (wit.F_anon p.1) ℓ_v p.2 + valSymBShrFracSum owns₀ wit.Γ_symB id ℓ_v p.2).sum :=
          sm_rat_sum_nonneg_loc _ _ fun _ _ => Rat.add_nonneg (valShrFracSum_nonneg ..) (valSymBShrFracSum_nonneg ..)
        have hn_cp : 0 ≤ complSymsShrFracSum sc.env.krate wit.Γ_symB id ℓ_v wit.complSyms :=
          sm_rat_sum_nonneg_loc _ _ fun σ _ => by cases wit.Γ_symB.get? σ with | none => exact Rat.le_refl | some _ => exact Rat.add_nonneg (typedValShrFracSum_nonneg ..) (symBInnerFracSum_nonneg ..)
        grind
      · exact Or.inr (hshr_pres_ledger ℓ_r hh hsh)
    · have h0 := hr ℓ_v hne hL
      have hnn : 0 ≤ stateResOnlyFracSum wit.S.ownsSnapFn Ω' id wit.F_loc wit.F_anon F_abs' ℓ_v := by
        unfold stateResOnlyFracSum; refine Rat.add_nonneg (Rat.add_nonneg ?_ ?_) ?_
        · exact sm_rat_sum_nonneg_loc _ _ fun ⟨_, s⟩ _ => by cases s with | dead _ => exact Rat.le_refl | live _ => exact valResFracSum_nonneg ..
        · exact sm_rat_sum_nonneg_loc _ _ fun _ _ => valResFracSum_nonneg ..
        · exact sm_rat_sum_nonneg_loc _ _ fun _ _ => absEntriesResFracSum_nonneg ..
      have hres_le_id : stateResOnlyFracSum wit.S.ownsSnapFn Ω' id wit.F_loc wit.F_anon F_abs' ℓ_v ≤
          stateResOnlyFracSum wit.S.ownsSnapFn Ω id wit.F_loc wit.F_anon wit.F_abs ℓ_v := by
        unfold stateResOnlyFracSum
        have hloc_eq : Ω'.locals = Ω.locals := by rw [← hΩ'_eq]; rfl
        have han_eq : Ω'.anons = Ω.anons := by rw [← hΩ'_eq]; rfl
        rw [hloc_eq, han_eq]
        have hrem_eq : (Ω_rem.abs.map fun B => absEntriesResFracSum wit.S.ownsSnapFn id B.entries (wit.F_abs B.id) ℓ_v) =
            ((Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id A_merged.id)).map fun B =>
              absEntriesResFracSum wit.S.ownsSnapFn id B.entries (F_abs' B.id) ℓ_v) := by
          rw [List.map_map]; refine List.map_congr_left fun B hB => ?_
          have hne_m : B.id ≠ A_merged.id := fun h => hfresh ⟨B, hB, h⟩
          simp [dagCompose_updRemAbs, F_abs', hne_m]
        rw [os_rat_perm_sum_eq (hp_Ω'.map _), os_rat_perm_sum_eq (hp_Ω.map _), List.map_cons, List.map_cons, List.map_cons,
            List.sum_cons, List.sum_cons, List.sum_cons, ← hrem_eq]
        simp only [F_abs', beq_self_eq_true, ↓reduceIte]
        have h4 := hsum_res wit.S.ownsSnapFn id ℓ_v; rw [hB₁_ent, hcan_res0] at h4; grind
      grind
  have hhost_loc : ∀ ℓ_r, SymHoleHostedLoanShr Ω ℓ_r → SymHoleHostedLoanShr Ω' ℓ_r := fun ℓ_r ⟨h, sn, hr⟩ =>
    ⟨h, sn, by cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hΩ'_eq] using hr⟩
  icases sm_localLedger_deposit_list_by_phys fp_all hfp_nn hsum_phys_eq
      (fun ℓ_r ℓ_p h1 h2 => hsh_pres ℓ_r ℓ_p ⟨h1.choose, h1.choose_spec.1, h1.choose_spec.2⟩ h2)
      hhost_loc wit.ledger.entries $$ Hphys_loc' Hled with ⟨%led_entries', %⟨hmr_l, hms_l, hsub_l⟩, Hled'⟩
  have hr_abs_cov : ∀ ℓ_r ∈ wit.absLedger.entries.map (·.ℓ_root), 0 < fCan ℓ_r → ℓ_r ∈ r_abs := fun ℓ_r hm hpos => by
    obtain ⟨e_a, he_a, rfl⟩ := List.mem_map.mp hm
    have hnot_loc : ¬ p_loc.contains (wit.L e_a.ℓ_root) := by
      rw [List.contains_eq_mem]; intro hmem_p
      obtain ⟨e_l, he_l, hLp⟩ := List.mem_map.mp hmem_p
      have hhost_a : AbsHostedLoanShr Ω e_a.ℓ_root := let ⟨A, hA, _, sn, hs⟩ := e_a.hosted; ⟨A, hA, sn, hs⟩
      exact hinj.symAbsPhysDisj e_l.ℓ_root e_a.ℓ_root e_l.hosted hhost_a (e_l.hL.trans (hLp.symm.trans e_a.hL.symm))
    exact List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (sm_mem_cancelledRoots_of_pos sc.env.krate wit.Γ_symB owns₀ hmc gs_c e_a.ℓ_root hpos),
      by simp [hnot_loc, List.contains_iff_mem.mpr (List.mem_map_of_mem he_a)]⟩
  ihave Hroot_abs := sm_optPinToks_by_root_expand wit.L wit.S γt fCan hfCan_nn (wit.absLedger.entries.map (·.ℓ_root))
    r_abs wit.absLedger.nodupRoot hnd_abs hr_abs_cov $$ Htoks_abs
  let aidMap : AbsId → AbsId := fun id => if (id == A₁.id) || (id == A₂.id) then A_merged.id else id
  have hhost_abs : ∀ e_aid ℓ_r, (∃ A ∈ Ω.abs, A.id = e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ A.entries) →
      ∃ A' ∈ Ω'.abs, A'.id = aidMap e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ A'.entries := by
    intro e_aid ℓ_r ⟨A, hA, rfl, sn, hs⟩
    by_cases h1 : A.id = A₁.id
    · have hBA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₁ hA h1; subst hBA
      have hs_m : .loanShr ℓ_r sn ∈ A_merged.entries := by
        suffices aux : ∀ {es₁ es₂ es_m can : List AbsProjEntry},
            MergeCancel es₁ es₂ es_m can → .loanShr ℓ_r sn ∈ es₁ → .loanShr ℓ_r sn ∈ es_m from
          aux hmc (hB₁_ent ▸ hs)
        intro es₁ es₂ es_m can hmc' h0; induction hmc' with
        | union => exact List.mem_append_left _ h0
        | mutCancel hes₁ _ _ _ ih =>
          apply ih; rw [hes₁, List.mem_append, List.mem_append, List.mem_singleton] at h0
          rcases h0 with (ha | hc) | hb; exact List.mem_append_left _ ha; cases hc; exact List.mem_append_right _ hb
        | shrCancel _ _ _ ih => exact ih h0
        | projCancel hes₁ _ _ _ ih =>
          apply ih; rw [hes₁, List.mem_append, List.mem_append, List.mem_singleton] at h0
          rcases h0 with (ha | hc) | hb; exact List.mem_append_left _ ha; cases hc; exact List.mem_append_right _ hb
      exact ⟨A_merged, hp_Ω'.symm.subset (.head _), by simp [aidMap], sn, hs_m⟩
    · by_cases h2 : A.id = A₂.id
      · have hBA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hA h2; subst hBA
        have hs_m : .loanShr ℓ_r sn ∈ A_merged.entries := by
          suffices aux : ∀ {es₁ es₂ es_m can : List AbsProjEntry},
              MergeCancel es₁ es₂ es_m can → .loanShr ℓ_r sn ∈ es₂ → .loanShr ℓ_r sn ∈ es_m from
            aux hmc hs
          intro es₁ es₂ es_m can hmc' hs'; induction hmc' with
          | union => exact List.mem_append_right _ hs'
          | mutCancel _ hes₂ _ _ ih =>
            apply ih; rw [hes₂, List.mem_append, List.mem_append, List.mem_singleton] at hs'
            rcases hs' with (ha | hc) | hb; exact List.mem_append_left _ ha; cases hc; exact List.mem_append_right _ hb
          | shrCancel _ hes₂ _ ih =>
            apply ih; rw [hes₂, List.mem_append, List.mem_append, List.mem_singleton] at hs'
            rcases hs' with (ha | hc) | hb; exact List.mem_append_left _ ha; cases hc; exact List.mem_append_right _ hb
          | projCancel _ hes₂ _ _ ih =>
            apply ih; rw [hes₂, List.mem_append, List.mem_append, List.mem_singleton] at hs'
            rcases hs' with (ha | hc) | hb; exact List.mem_append_left _ ha; cases hc; exact List.mem_append_right _ hb
        exact ⟨A_merged, hp_Ω'.symm.subset (.head _), by simp [aidMap], sn, hs_m⟩
      · have hArem : A ∈ Ω_rem.abs := dagCompose_mem_removeAbs2_iff.mpr ⟨hA, h1, h2⟩
        exact ⟨dagCompose_updRemAbs A₁.id A₂.id A_merged.id A,
          hp_Ω'.symm.subset (.tail _ (List.mem_map_of_mem hArem)), by simp [aidMap, h1, h2], sn, hs⟩
  have hqt_abs : ∀ e_aid ℓ_r q_tot,
      (∀ A ∈ Ω.abs, A.id = e_aid → A.canEnd = true → ∀ q, shrReqsLookup (wit.shrReqs e_aid) ℓ_r = some q → q = q_tot) →
      ∀ A ∈ Ω'.abs, A.id = aidMap e_aid → A.canEnd = true → ∀ q, shrReqsLookup (shrReqs' (aidMap e_aid)) ℓ_r = some q → q = q_tot := by
    intro e_aid ℓ_r q_tot _ A _ _ _ q hlu
    dsimp only [shrReqs'] at hlu
    split at hlu
    · simp [wit.shrReqsNil A₁.id, wit.shrReqsNil A₂.id, shrReqsLookup] at hlu
    · split at hlu
      · simp [shrReqsLookup] at hlu
      · rw [wit.shrReqsNil] at hlu; simp [shrReqsLookup] at hlu
  icases sm_absLedger_deposit_list_by_root aidMap fCan hfCan_nn hsum_sym_eq hhost_abs hqt_abs wit.absLedger.entries
      $$ Hroot_abs HabsLed with ⟨%abs_entries', %⟨hmr_a, hsub_a⟩, HabsLed'⟩
  let ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms :=
    { entries := led_entries'
      nodupRoot := hmr_l ▸ wit.ledger.nodupRoot
      covers := fun ℓ_r ⟨h, sn, hr⟩ => by
        have hr0 : h.read? Ω = some (.loanShr ℓ_r sn) := by
          cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hΩ'_eq] using hr
        obtain ⟨e, he, rfl⟩ := wit.ledger.covers ℓ_r ⟨h, sn, hr0⟩
        have hm : e.ℓ_root ∈ wit.ledger.entries.map (·.ℓ_root) := List.mem_map_of_mem he
        rw [← hmr_l, List.mem_map] at hm; rcases hm with ⟨e', he', heq⟩
        exact ⟨e', he', heq⟩ }
  let absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms bag'.cancelledFracSym :=
    { entries := abs_entries'
      nodupRoot := hmr_a ▸ wit.absLedger.nodupRoot
      covers := fun ℓ_r ⟨A', hA', sn, hs⟩ => by
        have hhost0 : AbsHostedLoanShr Ω ℓ_r := by
          rcases hsub_abs' A' hA' with rfl | ⟨B, hB, rfl⟩
          · rcases sm_mergeCancelled_entries_sub hmc (.loanShr ℓ_r sn) hs with h1 | h2
            · exact ⟨A₁, hA₁_mem, sn, hB₁_ent ▸ h1⟩
            · exact ⟨A₂, hA₂_mem, sn, h2⟩
          · exact ⟨B, (hrem_mem B hB).1, sn, hs⟩
        obtain ⟨e, he, rfl⟩ := wit.absLedger.covers ℓ_r hhost0
        have hm : e.ℓ_root ∈ wit.absLedger.entries.map (·.ℓ_root) := List.mem_map_of_mem he
        rw [← hmr_a, List.mem_map] at hm; rcases hm with ⟨e', he', heq⟩
        exact ⟨e', he', heq⟩ }
  imodintro; iexists ledger', absLedger'
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro sn hsn; rcases List.mem_map.mp hsn with ⟨e', he', rfl⟩
      obtain ⟨e, he, _, _, _, _, he_sn, _, _, _, _⟩ := hsub_l e' he'
      rw [← he_sn]; exact List.mem_map_of_mem he
    · intro e' he'; obtain ⟨e, he, _, _, _, _, _, _, _, _, hq, _⟩ := hsub_l e' he'
      exact hq (hqret e he)
    · exact LocalShrSidecar.Covers.transport_ledger hlocSide fun e' he' => by
        obtain ⟨e, he, hr, hp, hpl, hτ, hsn, hF, hpin, hrel, _⟩ := hsub_l e' he'
        exact ⟨e, he, hr, hp, hpl, hτ, hsn, hF, hpin, hrel⟩
    · exact hsub_a
    · intro e' he'
      obtain ⟨e, he, _, _, _, hτ, _, _, _, _, _, hpty⟩ := hsub_l e' he'
      exact ⟨e, he, hτ.symm, hpty.symm⟩
  iframe Hled' HabsLed'

private theorem sm_body_dagWF (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜EdgeResCtxWF Ω wit.ectx ∧ HandoffEdgesWF Ω wit.edges⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody InterpAbsDag
  iintro ⟨H1, H2, H3, H4, H5, Hloc, Han, Hpoly, HanonMut, Hbdp, ⟨%hp, Hdag⟩, Hrest⟩
  isplitr; · { ipureintro; exact ⟨hp.1, hp.2.1⟩ }
  iframe H1 H2 H3 H4 H5 Hloc Han Hpoly HanonMut Hbdp Hrest
  isplitr; · { ipureintro; exact hp }
  iexact Hdag

/-- Phase-2 soundness of `.mergeAbs A₁.id A₂.id A_merged.id` (`CharonStateInterpBody_mergeAbs_withExtPin`). -/
theorem StateRelSound_mergeAbs_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extPin : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω : SymState} {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.mergeAbs A₁.id A₂.id A_merged.id)
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
        A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (_hcanEnd_ne : (!A₁.canEnd && !A₂.canEnd) = false)
    (_hnonEnd₁ : !A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents)
    (_hnonEnd₂ : !A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hExtPin : ∀ (wit : CharonStateWit sc γt Ω env_exec) (fs_m : List AbsEntryFrac),
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      StateWF krate sc.opaqueAdts sc.ext Ω →
      HandoffEdgesWF Ω wit.edges →
      EdgeResCtxWF Ω wit.ectx →
      A_merged.entries.length = fs_m.length →
      let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      (∀ id, id ≠ A₁.id → id ≠ A₂.id → id ≠ A_merged.id → F_abs' id = wit.F_abs id) →
      (∀ ℓ₀ τ₀ q₀,
        ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₁.entries.zip (wit.F_abs A₁.id) ∨
         ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₂.entries.zip (wit.F_abs A₂.id) ∧
           ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries)) →
        (.borrowShr ℓ₀ τ₀, q₀) ∈ A_merged.entries.zip (F_abs' A_merged.id)) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' wit.L wit.S wit.slotRes wit.U (dagCompose_edges A₁.id A₂.id A_merged.id wit.edges)
        (dagCompose_ectx wit.ectx A₁ A₂ A_merged.id) F_abs' shrReqs' wit.extShrRetired) :
    let childIds := ((Ω.abs.filter (fun B =>
      B.id != A₁.id && B.id != A₂.id &&
      (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter
      (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
      A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (pure (env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged))) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
      NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr Ω' env' extPin ∗
      Ψ env' := by
  intro childIds parentIds Ω'
  cases hstep with
  | @mergeAbs _ B₁ B₂ B_m hB₁ hB₂ hne huniq₁ huniq₂ hacyc hfresh hmerge hnoUncancMut hnoUncancProj hnoDupMut hnoDupShr =>
    rename_i hid₁ hid₂ _hid_m htarget
    have hAm_eq : B_m = A_merged := by
      have hlen_eq : (((((Ω.removeAbs B₁.id).removeAbs B₂.id).rewriteParentAll B_m.id B₁.id).rewriteParentAll B_m.id B₂.id).dedupParentsAll.abs).length =
          (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.abs).length := by
        simp [SymState.dedupParentsAll, SymState.rewriteParentAll, SymState.removeAbs, hid₁, hid₂]
      have habs := congrArg SymState.abs htarget
      simp only [SymState.pushAbs] at habs
      exact List.singleton_inj.mp (List.append_inj habs hlen_eq).2
    subst hAm_eq
    iintro Hint Hpool Hwp
    irevert Hwp; rw [Aeneas.ITree.wpWith_pure]; iintro Hwp
    imod Hwp with Hψ
    icases (CharonStateInterp_stateWF sc γt γf fr Ω env_exec extPin) $$ Hint with ⟨%hwf, Hint⟩
    have hB₁_eq : B₁ = A₁ := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₁ (List.mem_of_find?_eq_some hB₁) hid₁
    have hB₂_eq : B₂ = A₂ := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ (List.mem_of_find?_eq_some hB₂) hid₂
    subst hB₁_eq hB₂_eq
    icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin).1 $$ Hint with ⟨%wit, Hbody⟩
    icases CharonStateInterpBody_extRootLoanMapInj sc γt γf fr Ω env_exec wit extPin $$ Hbody with ⟨%hinj, Hbody⟩
    icases CharonStateInterpBody_localLedger_qRet_some sc γt γf fr Ω env_exec wit extPin $$ Hbody with ⟨%hqret, Hbody⟩
    icases CharonStateInterpBody_localShrSide_covers sc γt γf fr Ω env_exec wit extPin $$ Hbody with ⟨%hlocSide, Hbody⟩
    icases sm_body_dagWF sc γt γf fr Ω env_exec wit extPin $$ Hbody with ⟨%⟨hwf_c, hwf_e⟩, Hbody⟩
    have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' :=
      hwf.stateRelStep (.mergeAbs hA₁ hA₂ hne huniq₁ huniq₂ hacyc hfresh hmerge hnoUncancMut hnoUncancProj hnoDupMut hnoDupShr)
    have hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid := hwf.partialWF.parentsWF.targets_exist
    have hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup := fun B hB => hwf.partialWF.parentsWF.nodup_parents B hB
    have hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents := fun B hB => hwf.partialWF.parentsWF.irrefl B hB
    have hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup :=
      sm_merge_proj_nd hwf.countingWF
    have hdisj_cp := sm_mergeAbs_disj_cp hwf.partialWF.allUniqueAbs hwf.partialWF.parentsWF hA₁ hA₂ hacyc
    have hdisj_out1_out2 := sm_merge_disj_out1_out2 hwf.countingWF hA₁ hA₂ hne huniq₁ huniq₂ (A_merged := A_merged)
    imod (CharonStateInterpBody_mergeAbs_withExtPin sc γt γf fr Ω env_exec wit hA₁ hA₂ hne huniq₁ huniq₂ hfresh
        hmerge hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut.1 hnoUncancProj.1
        (fun ℓ h1 h2 => (hnoDupMut ℓ h1 h2).2) hnoConflict hdisj_out1_out2 hnoOrphan
        hnoCrossWire hnoDualBor hwf' extPin (fun fs_m => hExtPin wit fs_m hwf hwf_e hwf_c)
        (fun fs_m fs_c gs_c cancelled bag' =>
          sm_merge_reconcile_p2 sc γt Ω env_exec wit hwf hinj hqret hlocSide hA₁ hA₂ hne hfresh rfl
            fs_m fs_c gs_c cancelled bag'))
        $$ Hbody with ⟨%wit', _, Hbody'⟩
    imodintro; iexists (env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged))
    iframe Hpool Hψ
    iapply (CharonStateInterp_intro wit'); iexact Hbody'

/-- Phase-2 soundness of `.mergeParentChild A₁.id A₂.id A_merged.id` (`CharonStateInterpBody_mergeParentChild_withExtPin`). -/
theorem StateRelSound_mergeParentChild_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extPin : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω : SymState} {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.mergeParentChild A₁.id A₂.id A_merged.id)
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
        A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hnoNestedParent : noUnsplitParentNestedFor A₁.regions A₂ = true)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hparentCanEnd : A₂.canEnd = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (_hcanEnd_ne : (!A₁.canEnd && !A₂.canEnd) = false)
    (_hnonEnd₁ : !A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents)
    (_hnonEnd₂ : !A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hExtPin : ∀ (wit : CharonStateWit sc γt Ω env_exec) (fs_m : List AbsEntryFrac),
      let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      StateWF krate sc.opaqueAdts sc.ext Ω →
      HandoffEdgesWF Ω wit.edges →
      EdgeResCtxWF Ω wit.ectx →
      A_merged.entries.length = fs_m.length →
      let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      (∀ id, id ≠ A₁.id → id ≠ A₂.id → id ≠ A_merged.id → F_abs' id = wit.F_abs id) →
      (∀ ℓ₀ τ₀ q₀,
        ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₁.entries.zip (wit.F_abs A₁.id) ∨
         ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₂.entries.zip (wit.F_abs A₂.id) ∧
           ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries)) →
        (.borrowShr ℓ₀ τ₀, q₀) ∈ A_merged.entries.zip (F_abs' A_merged.id)) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' wit.L wit.S wit.slotRes wit.U (dagCompose_edges A₁.id A₂.id A_merged.id wit.edges)
        (dagCompose_ectx wit.ectx B₁ A₂ A_merged.id) F_abs' shrReqs' wit.extShrRetired) :
    let childIds := ((Ω.abs.filter (fun B =>
      B.id != A₁.id && B.id != A₂.id &&
      (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter
      (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
      A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (pure (env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged))) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
      NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr Ω' env' extPin ∗
      Ψ env' := by
  intro childIds parentIds Ω'
  cases hstep with
  | @mergeParentChild _ B₁ B₂ B_m hB₁ hB₂ hne hchild hnoRev huniq₁ huniq₂ hnoBack hnoIndirect
      hfresh hmerge hnoUncancMut hnoUncancProj hnoDupMut hnoDupShr =>
    rename_i hid₁ hid₂ _hid_m htarget
    have hAm_eq : B_m = A_merged := by
      have hlen_eq : (((((Ω.removeAbs B₁.id).removeAbs B₂.id).rewriteParentAll B_m.id B₁.id).rewriteParentAll B_m.id B₂.id).dedupParentsAll.abs).length =
          (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.abs).length := by
        simp [SymState.dedupParentsAll, SymState.rewriteParentAll, SymState.removeAbs, hid₁, hid₂]
      have habs := congrArg SymState.abs htarget
      simp only [SymState.pushAbs] at habs
      exact List.singleton_inj.mp (List.append_inj habs hlen_eq).2
    subst hAm_eq
    iintro Hint Hpool Hwp
    irevert Hwp; rw [Aeneas.ITree.wpWith_pure]; iintro Hwp
    imod Hwp with Hψ
    icases (CharonStateInterp_stateWF sc γt γf fr Ω env_exec extPin) $$ Hint with ⟨%hwf, Hint⟩
    have hB₁_eq : B₁ = A₁ := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₁ (List.mem_of_find?_eq_some hB₁) hid₁
    have hB₂_eq : B₂ = A₂ := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ (List.mem_of_find?_eq_some hB₂) hid₂
    subst hB₁_eq hB₂_eq
    icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin).1 $$ Hint with ⟨%wit, Hbody⟩
    icases CharonStateInterpBody_extRootLoanMapInj sc γt γf fr Ω env_exec wit extPin $$ Hbody with ⟨%hinj, Hbody⟩
    icases CharonStateInterpBody_localLedger_qRet_some sc γt γf fr Ω env_exec wit extPin $$ Hbody with ⟨%hqret, Hbody⟩
    icases CharonStateInterpBody_localShrSide_covers sc γt γf fr Ω env_exec wit extPin $$ Hbody with ⟨%hlocSide, Hbody⟩
    icases sm_body_dagWF sc γt γf fr Ω env_exec wit extPin $$ Hbody with ⟨%⟨hwf_c, hwf_e⟩, Hbody⟩
    have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' :=
      hwf.stateRelStep (.mergeParentChild hA₁ hA₂ hne hchild hnoRev huniq₁ huniq₂ hnoBack hnoIndirect
        hfresh hmerge hnoUncancMut hnoUncancProj hnoDupMut hnoDupShr)
    have hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid := hwf.partialWF.parentsWF.targets_exist
    have hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup := fun B hB => hwf.partialWF.parentsWF.nodup_parents B hB
    have hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents := fun B hB => hwf.partialWF.parentsWF.irrefl B hB
    have hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup :=
      sm_merge_proj_nd hwf.countingWF
    have hdisj_cp := sm_mergeParentChild_disj_cp hwf.partialWF.allUniqueAbs hwf.partialWF.parentsWF hA₁ hA₂ hnoBack hnoIndirect
    have hdisj_out1_out2 := sm_merge_disj_out1_out2 hwf.countingWF hA₁ hA₂ hne huniq₁ huniq₂ (A_merged := A_merged)
    imod (CharonStateInterpBody_mergeParentChild_withExtPin sc γt γf fr Ω env_exec wit hA₁ hA₂ hne huniq₁ huniq₂ hfresh
        hmerge hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut.1 hnoUncancProj
        (fun ℓ h1 h2 => (hnoDupMut ℓ h1 h2).2) hnoConflict hdisj_out1_out2 hnoOrphan hnoNestedParent hparentCanEnd
        hnoCrossWire hnoDualBor hwf' extPin (fun fs_m => hExtPin wit fs_m hwf hwf_e hwf_c)
        (fun fs_m fs_c gs_c cancelled bag' =>
          sm_merge_reconcile_p2 sc γt Ω env_exec wit hwf hinj hqret hlocSide hA₁ hA₂ hne hfresh rfl
            fs_m fs_c gs_c cancelled bag'))
        $$ Hbody with ⟨%wit', _, Hbody'⟩
    imodintro; iexists (env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged))
    iframe Hpool Hψ
    iapply (CharonStateInterp_intro wit'); iexact Hbody'

end Phase2MergeStepSound

/-! ## Section 3: Uniform `LUpd1` Wrappers (`StateRelLeafHandlers` Contract) -/

section Phase2MergeLUpd1Wrappers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem sm_fupd_to_lupd1_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
  (xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    (hfupd :
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      NaPool γt (↑unsyncN) -∗
      Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
      |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
        NaPool γt (↑unsyncN) ∗
        CharonStateInterp sc γt γf fr Ω' env' extHook ∗
        Ψ env') :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) := by
  unfold LUpd1 LUpd
  iintro Hst Hwp Hframe Hpool
  imod hfupd $$ Hst Hpool Hwp with ⟨%env', Hpool', Hst', Hψ⟩
  imodintro; iframe Hframe Hpool'; iexists env'; iframe Hψ Hst'

/-- Pure 9-field `CharonExtPinHook` preservation bundle across all 6 `StateRelSoundMerge` rules
    (`pushEmptyAbs`, `absPerm`, `absEndDupSharedBorrow`, `clearAbs`, `mergeAbs`, `mergeParentChild`). -/
structure StateRelMergeExtPinStable
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc) : Prop where
  pushEmptyAbs_ok :
    ∀ Ω (aid : AbsId) (regions : List RegionVar),
      Ω.AbsIdFresh aid → regions.all (· != .erased) = true →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook (Ω.pushAbs { id := aid, regions }) L S slotRes U edges ectx
          (fun id => if id == aid then [] else F_abs id) shrReqs extRet
  absPerm_ok :
    ∀ Ω (A : RegionAbs) (es' : List AbsProjEntry),
      Ω.findAbs? A.id = some A → Ω.UniqueAbsAt A.id → es'.Perm A.entries →
      StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet fs',
        (es'.zip fs').Perm (A.entries.zip (F_abs A.id)) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook (Ω.updateAbsEntries A.id es') L S slotRes U edges ectx
          (fun id => if id == A.id then fs' else F_abs id) shrReqs extRet
  absEndDupSharedBorrow_ok :
    ∀ Ω Ω' (aid : AbsId) (idx : Nat),
      StateRelStepRel krate sc.opaqueAdts Ω (.absEndDupSharedBorrow aid idx) Ω' →
      StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet fs',
        (∀ ℓ₀ τ₀ q₀,
          (.borrowShr ℓ₀ τ₀, .shr q₀) ∈
            ((Ω.findAbs? aid).map (·.entries) |>.getD []).zip (F_abs aid) →
          ¬ Ω.containsLoanShr ℓ₀ →
          (.borrowShr ℓ₀ τ₀, .shr q₀) ∈
            ((Ω'.findAbs? aid).map (·.entries) |>.getD []).zip fs') →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω' L S slotRes U edges ectx
          (fun id => if id == aid then fs' else F_abs id) shrReqs extRet
  clearAbs_ok :
    ∀ Ω (A : RegionAbs),
      Ω.findAbs? A.id = some A → Ω.UniqueAbsAt A.id →
      A.entries = [] → A.parents = [] → A.canEnd = true → (∀ C ∈ Ω.abs, A.id ∉ C.parents) →
      StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook (Ω.removeAbs A.id) L S slotRes U edges (ectx.clearAbs A.id) F_abs shrReqs extRet
  mergeAbs_ok :
    ∀ Ω (A₁ A₂ A_merged : RegionAbs),
      Ω.findAbs? A₁.id = some A₁ → Ω.findAbs? A₂.id = some A₂ →
      StateRelStepRel krate sc.opaqueAdts Ω (.mergeAbs A₁.id A₂.id A_merged.id)
        (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged) →
      (!A₁.canEnd && !A₂.canEnd) = false →
      (!A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents) →
      (!A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents) →
      ∀ L S slotRes U (edges : List (HandoffEdge sc.ctx GF)) (ectx : EdgeResCtx sc.ctx GF)
          F_abs shrReqs extRet fs_m,
        let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
        let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
          if id == A_merged.id then shrReqs A₁.id ++ shrReqs A₂.id
          else if (id == A₁.id) || (id == A₂.id) then [] else shrReqs id
        StateWF krate sc.opaqueAdts sc.ext Ω →
        HandoffEdgesWF Ω edges →
        EdgeResCtxWF Ω ectx →
        (∀ id, shrReqs id = []) →
        A_merged.entries.length = fs_m.length →
        let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else F_abs id
        (∀ id, id ≠ A₁.id → id ≠ A₂.id → id ≠ A_merged.id → F_abs' id = F_abs id) →
        (∀ ℓ₀ τ₀ q₀,
          ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₁.entries.zip (F_abs A₁.id) ∨
           ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₂.entries.zip (F_abs A₂.id) ∧
             ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries)) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ A_merged.entries.zip (F_abs' A_merged.id)) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω' L S slotRes U (dagCompose_edges A₁.id A₂.id A_merged.id edges)
          (dagCompose_ectx ectx A₁ A₂ A_merged.id) F_abs' shrReqs' extRet
  mergeParentChild_ok :
    ∀ Ω (A₁ A₂ A_merged : RegionAbs),
      Ω.findAbs? A₁.id = some A₁ → Ω.findAbs? A₂.id = some A₂ →
      StateRelStepRel krate sc.opaqueAdts Ω (.mergeParentChild A₁.id A₂.id A_merged.id)
        (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged) →
      (!A₁.canEnd && !A₂.canEnd) = false →
      (!A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents) →
      (!A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents) →
      ∀ L S slotRes U (edges : List (HandoffEdge sc.ctx GF)) (ectx : EdgeResCtx sc.ctx GF)
          F_abs shrReqs extRet fs_m,
        let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
        let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
        let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
          if id == A_merged.id then shrReqs A₁.id ++ shrReqs A₂.id
          else if (id == A₁.id) || (id == A₂.id) then [] else shrReqs id
        StateWF krate sc.opaqueAdts sc.ext Ω →
        HandoffEdgesWF Ω edges →
        EdgeResCtxWF Ω ectx →
        (∀ id, shrReqs id = []) →
        A_merged.entries.length = fs_m.length →
        let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else F_abs id
        (∀ id, id ≠ A₁.id → id ≠ A₂.id → id ≠ A_merged.id → F_abs' id = F_abs id) →
        (∀ ℓ₀ τ₀ q₀,
          ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₁.entries.zip (F_abs A₁.id) ∨
           ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₂.entries.zip (F_abs A₂.id) ∧
             ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries)) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ A_merged.entries.zip (F_abs' A_merged.id)) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω' L S slotRes U (dagCompose_edges A₁.id A₂.id A_merged.id edges)
          (dagCompose_ectx ectx B₁ A₂ A_merged.id) F_abs' shrReqs' extRet

theorem StateRelMergeExtPinStable.trivial (sc : CharonStateCtx T GF Eff pc krate fd) :
    StateRelMergeExtPinStable sc (fun _ _ _ _ _ _ _ _ _ _ => True) where
  pushEmptyAbs_ok := by intros; trivial
  absPerm_ok := by intros; trivial
  absEndDupSharedBorrow_ok := by intros; trivial
  clearAbs_ok := by intros; trivial
  mergeAbs_ok := by intros; trivial
  mergeParentChild_ok := by intros; trivial

theorem StateRelSound_pushEmptyAbs_lupd1_p2_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (hpin : StateRelMergeExtPinStable sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {aid : AbsId} {regions : List RegionVar}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.pushEmptyAbs aid regions) Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) := by
  cases hstep with
  | pushEmptyAbs hfresh hnoEr =>
    exact sm_fupd_to_lupd1_ext sc extHook γt γf fr Ω _ env_exec TermPost Ψ _
      (StateRelSound_pushEmptyAbs_p2 sc extHook extHook γt γf fr Ω env_exec (.pushEmptyAbs hfresh hnoEr)
        (hpin.pushEmptyAbs_ok Ω aid regions hfresh hnoEr))

theorem StateRelSound_pushEmptyAbs_lupd1_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {aid : AbsId} {regions : List RegionVar}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.pushEmptyAbs aid regions) Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  StateRelSound_pushEmptyAbs_lupd1_p2_ext sc _ (StateRelMergeExtPinStable.trivial sc) γt γf fr env_exec TermPost Ψ hstep

theorem StateRelSound_absPerm_lupd1_p2_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (hpin : StateRelMergeExtPinStable sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {aid : AbsId} {es' : List AbsProjEntry}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.absPerm aid es') Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) := by
  cases hstep with
  | @absPerm A _ hA huniq hperm =>
    exact sm_fupd_to_lupd1_ext sc extHook γt γf fr Ω _ env_exec TermPost Ψ _
      (StateRelSound_absPerm_p2 sc extHook extHook γt γf fr Ω env_exec (.absPerm hA huniq hperm)
        (hpin.absPerm_ok Ω A es' hA huniq hperm.symm))

theorem StateRelSound_absPerm_lupd1_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {aid : AbsId} {es' : List AbsProjEntry}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.absPerm aid es') Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  StateRelSound_absPerm_lupd1_p2_ext sc _ (StateRelMergeExtPinStable.trivial sc) γt γf fr env_exec TermPost Ψ hstep

theorem StateRelSound_absEndDupSharedBorrow_lupd1_p2_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (hpin : StateRelMergeExtPinStable sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {aid : AbsId} {idx : Nat}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.absEndDupSharedBorrow aid idx) Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) :=
  sm_fupd_to_lupd1_ext sc extHook γt γf fr Ω Ω' env_exec TermPost Ψ _
    (StateRelSound_absEndDupSharedBorrow_p2 sc extHook extHook γt γf fr Ω Ω' env_exec hstep
      (hpin.absEndDupSharedBorrow_ok Ω Ω' aid idx hstep))

theorem StateRelSound_absEndDupSharedBorrow_lupd1_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {aid : AbsId} {idx : Nat}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.absEndDupSharedBorrow aid idx) Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  StateRelSound_absEndDupSharedBorrow_lupd1_p2_ext sc _ (StateRelMergeExtPinStable.trivial sc) γt γf fr env_exec TermPost Ψ hstep

theorem StateRelSound_clearAbs_lupd1_p2_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (hpin : StateRelMergeExtPinStable sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω : SymState} {A : RegionAbs}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hempty : A.entries = []) (hparents : A.parents = []) (hcanEnd : A.canEnd = true)
    (hnoWaiter : ∀ C ∈ Ω.abs, A.id ∉ C.parents) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (execEndAbsBack sc.ctx A.id [] [] [] env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
        CharonStateInterp sc γt γf fr (Ω.removeAbs A.id) env' extHook) :=
  sm_fupd_to_lupd1_ext sc extHook γt γf fr Ω (Ω.removeAbs A.id) env_exec TermPost Ψ _
    (StateRelSound_clearAbs_p2 sc extHook γt γf fr env_exec TermPost Ψ hA huniq hempty hparents hcanEnd hnoWaiter
      (hpin.clearAbs_ok Ω A hA huniq hempty hparents hcanEnd hnoWaiter))

theorem StateRelSound_clearAbs_lupd1_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω : SymState} {A : RegionAbs}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hempty : A.entries = []) (hparents : A.parents = []) (hcanEnd : A.canEnd = true)
    (hnoWaiter : ∀ C ∈ Ω.abs, A.id ∉ C.parents) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (execEndAbsBack sc.ctx A.id [] [] [] env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
        CharonStateInterp sc γt γf fr (Ω.removeAbs A.id) env') :=
  StateRelSound_clearAbs_lupd1_p2_ext sc _ (StateRelMergeExtPinStable.trivial sc) γt γf fr env_exec TermPost Ψ hA huniq hempty hparents hcanEnd hnoWaiter

theorem StateRelSound_mergeAbs_lupd1_p2_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (hpin : StateRelMergeExtPinStable sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω : SymState} {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.mergeAbs A₁.id A₂.id A_merged.id)
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
        A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (_hcanEnd_ne : (!A₁.canEnd && !A₂.canEnd) = false)
    (_hnonEnd₁ : !A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents)
    (_hnonEnd₂ : !A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true) :
    let childIds := ((Ω.abs.filter fun B => B.id != A₁.id && B.id != A₂.id &&
      (B.parents.contains A₁.id || B.parents.contains A₂.id)).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter fun pid => pid != A₁.id && pid != A₂.id).eraseDups
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
      A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost
      (pure (env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged))) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) :=
  sm_fupd_to_lupd1_ext sc extHook γt γf fr Ω _ env_exec TermPost Ψ _
    (StateRelSound_mergeAbs_p2 sc extHook γt γf fr env_exec TermPost Ψ hA₁ hA₂ hstep hnoConflict hnoOrphan
      hnoCrossWire _hcanEnd_ne _hnonEnd₁ _hnonEnd₂ hnoDualBor fun wit fs_m hwf hwf_e hwf_c =>
        hpin.mergeAbs_ok Ω A₁ A₂ A_merged hA₁ hA₂ hstep _hcanEnd_ne _hnonEnd₁ _hnonEnd₂
          wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired fs_m
          hwf hwf_e hwf_c wit.shrReqsNil)

theorem StateRelSound_mergeAbs_lupd1_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF) {Ω : SymState} {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.mergeAbs A₁.id A₂.id A_merged.id)
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
        A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (_hcanEnd_ne : (!A₁.canEnd && !A₂.canEnd) = false)
    (_hnonEnd₁ : !A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents)
    (_hnonEnd₂ : !A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true) :
    let childIds := ((Ω.abs.filter fun B => B.id != A₁.id && B.id != A₂.id &&
      (B.parents.contains A₁.id || B.parents.contains A₂.id)).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter fun pid => pid != A₁.id && pid != A₂.id).eraseDups
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
      A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost
      (pure (env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged))) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  StateRelSound_mergeAbs_lupd1_p2_ext sc _ (StateRelMergeExtPinStable.trivial sc) γt γf fr env_exec TermPost Ψ
    hA₁ hA₂ hstep hnoConflict hnoOrphan hnoCrossWire _hcanEnd_ne _hnonEnd₁ _hnonEnd₂ hnoDualBor

theorem StateRelSound_mergeParentChild_lupd1_p2_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc) (hpin : StateRelMergeExtPinStable sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF) {Ω : SymState} {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.mergeParentChild A₁.id A₂.id A_merged.id)
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
        A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hnoNestedParent : noUnsplitParentNestedFor A₁.regions A₂ = true)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hparentCanEnd : A₂.canEnd = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (_hcanEnd_ne : (!A₁.canEnd && !A₂.canEnd) = false)
    (_hnonEnd₁ : !A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents)
    (_hnonEnd₂ : !A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true) :
    let childIds := ((Ω.abs.filter fun B => B.id != A₁.id && B.id != A₂.id &&
      (B.parents.contains A₁.id || B.parents.contains A₂.id)).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter fun pid => pid != A₁.id && pid != A₂.id).eraseDups
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
      A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost
      (pure (env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged))) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) :=
  sm_fupd_to_lupd1_ext sc extHook γt γf fr Ω _ env_exec TermPost Ψ _
    (StateRelSound_mergeParentChild_p2 sc extHook γt γf fr env_exec TermPost Ψ hA₁ hA₂ hstep hnoConflict
      hnoNestedParent hnoOrphan hparentCanEnd hnoCrossWire _hcanEnd_ne _hnonEnd₁ _hnonEnd₂ hnoDualBor
      fun wit fs_m hwf hwf_e hwf_c =>
        hpin.mergeParentChild_ok Ω A₁ A₂ A_merged hA₁ hA₂ hstep _hcanEnd_ne _hnonEnd₁ _hnonEnd₂
          wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired fs_m
          hwf hwf_e hwf_c wit.shrReqsNil)

theorem StateRelSound_mergeParentChild_lupd1_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF) {Ω : SymState} {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.mergeParentChild A₁.id A₂.id A_merged.id)
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
        A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hnoNestedParent : noUnsplitParentNestedFor A₁.regions A₂ = true)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hparentCanEnd : A₂.canEnd = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (_hcanEnd_ne : (!A₁.canEnd && !A₂.canEnd) = false)
    (_hnonEnd₁ : !A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents)
    (_hnonEnd₂ : !A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true) :
    let childIds := ((Ω.abs.filter fun B => B.id != A₁.id && B.id != A₂.id &&
      (B.parents.contains A₁.id || B.parents.contains A₂.id)).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter fun pid => pid != A₁.id && pid != A₂.id).eraseDups
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
      A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost
      (pure (env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged))) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  StateRelSound_mergeParentChild_lupd1_p2_ext sc _ (StateRelMergeExtPinStable.trivial sc) γt γf fr env_exec TermPost Ψ
    hA₁ hA₂ hstep hnoConflict hnoNestedParent hnoOrphan hparentCanEnd hnoCrossWire _hcanEnd_ne _hnonEnd₁ _hnonEnd₂ hnoDualBor

end Phase2MergeLUpd1Wrappers

end Aeneas.IrisWP

