/-
  Phase-2 Core Step & WF-Preserving 1-Hole Focusing Helpers for Cleanup, Move, & Join Soundness
  (`Aeneas.IrisWP.StateRelSoundJoinCore`, Milestone `M56` Part 1b).

  Imports `Proofs.Aeneas.IrisWP.StateRelSoundJoinBase` (Section 1 conservation & 20-conjunct
  transport) and provides Section 2 step-level helpers for `StateRelSoundJoin`:
  - `hasNoLoansOrBorrows` leaf elimination, `SymValCtx` plug/extract disjointness,
    `PlugLeafPred`, `srj_write_bot_sub_props`, `srj_leaf_monos_of_sub_P`,
  - Mode-A/Mode-B `AnonMutPayloads` slot update & `moveToAnon` transport,
  - WF-preserving placed & unaddressed (`hasAddrHop`) 1-hole focusing
    (`srj_ownLocalHole_focus_acc_wf`, `srj_ownValNoAddr_addrHop_focus_acc_wf`, `[P1-1]`),
  - `LocalHoleDeinitOk`, `srj_deinit_localHole`, `srj_localHole_deinit_lupd`,
    `LocalHoleMovePayloadOk`, Mode-B `OwnValLoanFrac` unpack helpers, and
    `AnonModeBWeakenDeinitOk` (with zero `hcompatWf`).
-/
import Proofs.Aeneas.IrisWP.StateRelSoundJoinBase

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

/-! ## Section 2: `hasNoLoansOrBorrows`, `SymValCtx` Disjointness, `LocalHoleDeinitOk`, & Mode-A/B Anon Helpers -/

section JoinCoreStepHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_hasNoSymB_of_noLB :
    ∀ v : SymVal, v.hasNoLoansOrBorrows = true → v.hasNoSymB = true
  | .symB _ _, h | .borrowMut _ _, h => by simp [SymVal.hasNoLoansOrBorrows, SymVal.hasBorrows] at h
  | .loanShr _ _, h => by simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans] at h
  | .box inner, h => by
    obtain ⟨hl, hb⟩ := (SymVal.hasNoLoansOrBorrows_iff _).mp h
    simp only [SymVal.hasLoans, SymVal.hasBorrows] at hl hb
    simpa [SymVal.hasNoSymB] using srj_hasNoSymB_of_noLB inner ((SymVal.hasNoLoansOrBorrows_iff _).mpr ⟨hl, hb⟩)
  | .tuple fs, h | .variant _ _ _ fs, h | .array _ fs, h | .slice _ fs, h => by
    obtain ⟨hl, hb⟩ := (SymVal.hasNoLoansOrBorrows_iff _).mp h
    simp only [SymVal.hasLoans, SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hl hb
    simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false]
    intro ⟨f, hf⟩ _
    have hs := srj_hasNoSymB_of_noLB f ((SymVal.hasNoLoansOrBorrows_iff f).mpr
      ⟨Bool.eq_false_iff.mpr fun hc => hl ⟨f, hf⟩ hc, Bool.eq_false_iff.mpr fun hc => hb ⟨f, hf⟩ hc⟩)
    simp [hs]
  | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _
  | .bot _, _ | .loanMut _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _
  | .borrowFake _, _ | .sym _ _, _ | .ignored _, _ => by simp [SymVal.hasNoSymB]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem srj_containsSymB_false_of_hasNoSymB (v : SymVal)
    (hns : v.hasNoSymB = true) (σ : SymId) : v.containsSymB σ = false := by
  induction v using SymVal.ind with
  | symB _ _ => simp [SymVal.hasNoSymB] at hns
  | box inner ih | borrowMut _ inner ih | loanShr _ inner ih =>
    simpa [SymVal.containsSymB] using ih (by simpa [SymVal.hasNoSymB] using hns)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, Bool.not_eq_false, true_implies] at hns
    simp only [SymVal.containsSymB, List.any_eq_false, List.mem_attach, true_implies]
    intro ⟨f, hf⟩; simp [ih f hf (hns ⟨f, hf⟩)]
  | _ => simp [SymVal.containsSymB]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_plug_containsSymB (w : SymVal) (σ : SymId) (hw : w.containsSymB σ = true) :
    ∀ C : SymValCtx, (C.plug w).containsSymB σ = true
  | .hole => hw
  | .box C | .borrowMut _ C | .loanShr _ C => by
    simpa [SymValCtx.plug, SymVal.containsSymB] using srj_plug_containsSymB w σ hw C
  | .tuple _ C _ | .variant _ _ _ _ C _ | .array _ _ C _ | .slice _ _ C _ => by
    simp only [SymValCtx.plug, SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨C.plug w, List.mem_append_right _ (.head _), srj_plug_containsSymB w σ hw C⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_extract?_symB_false_of_hasNoSymB {C : SymValCtx} {v : SymVal} {σ : SymId} {τ : SymTy}
    (hns : v.hasNoSymB = true) (hex : C.extract? v = some (.symB σ τ)) : False := by
  have h1 : v.containsSymB σ = true :=
    SymValCtx.extract?_eq_some_iff.mp hex ▸ srj_plug_containsSymB (.symB σ τ) σ (by simp [SymVal.containsSymB]) C
  rw [srj_containsSymB_false_of_hasNoSymB v hns σ] at h1; cases h1

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_val_no_leaves_of_noLB (v : SymVal) (hnoLB : v.hasNoLoansOrBorrows = true) :
    (∀ σ τ, ¬ symValContainsSymBTy σ τ v) ∧
    (∀ ℓ, ¬ symValContainsBorrowShrLeaf ℓ v) ∧
    (∀ ℓ ty_b, ¬ symValContainsBorrowShrTy ℓ ty_b v) ∧
    (∀ ℓ, v.containsBorrowRes ℓ = false) ∧
    (∀ ℓ ty_b, ¬ symValContainsBorrowResTy ℓ ty_b v) ∧
    (∀ ℓ, v.containsLoanShr ℓ = false) ∧
    (∀ ℓ, v.containsBorrowShrRes ℓ = false) ∧
    (∀ ℓ, v.containsLoanMut ℓ = false) ∧
    (∀ ℓ, v.containsBorrowShr ℓ = false) ∧
    (∀ ℓ, v.containsBorrowMut ℓ = false) ∧
    (∀ ℓ ty, ¬ SymValHasLoanMutAt ℓ ty v) ∧
    (∀ ℓ, v.containsLoan ℓ = false) ∧
    (∀ ℓ τ₂, valLoanMutCompat ℓ τ₂ v = true) := by
  obtain ⟨hnl, hnb⟩ := (SymVal.hasNoLoansOrBorrows_iff v).mp hnoLB
  have hcl : ∀ w : SymVal, w.hasLoans = false → w.hasBorrows = false → ∀ ℓ, w.containsLoan ℓ = false := fun w hlw hbw ℓ =>
    Bool.eq_false_iff.mpr fun hc => by induction w using SymVal.ind with
      | loanMut _ _ | loanShr _ _ _ => simp [SymVal.hasLoans] at hlw
      | borrowShr _ _ | borrowRes _ _ | borrowMut _ _ _ => simp [SymVal.hasBorrows] at hbw
      | box _ ih => simp [SymVal.hasLoans, SymVal.hasBorrows] at hlw hbw; exact ih hlw hbw (by simpa [SymVal.containsLoan] using hc)
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        simp only [SymVal.hasLoans, SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hlw hbw
        simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc; rcases hc with ⟨f, hf, hcf⟩
        exact ih f hf (Bool.eq_false_iff.mpr fun hm => hlw ⟨f, hf⟩ hm) (Bool.eq_false_iff.mpr fun hm => hbw ⟨f, hf⟩ hm) hcf
      | _ => simp [SymVal.containsLoan] at hc
  have hcl_v := hcl v hnl hnb
  have hcb_sr : ∀ ℓ, v.containsBorrowShrRes ℓ = false := fun ℓ => Bool.eq_false_iff.mpr fun hb => by have := SymVal.containsLoan_of_containsBorrowShrRes hb; rw [hcl_v ℓ] at this; cases this
  have hcb_shr : ∀ ℓ, v.containsLoanShr ℓ = false := fun ℓ => Bool.eq_false_iff.mpr fun hb => by have := SymVal.containsLoan_of_containsLoanShr hb; rw [hcl_v ℓ] at this; cases this
  have hcb_mut : ∀ ℓ, v.containsLoanMut ℓ = false := fun ℓ => Bool.eq_false_iff.mpr fun hb => by have := SymVal.containsLoan_of_containsLoanMut hb; rw [hcl_v ℓ] at this; cases this
  have hcb_bm : ∀ ℓ, v.containsBorrowMut ℓ = false := fun ℓ => Bool.eq_false_iff.mpr fun hb => by have := SymVal.containsLoan_of_containsBorrowMut hb; rw [hcl_v ℓ] at this; cases this
  have hn_symB : ∀ σ τ, ¬ symValContainsSymBTy σ τ v := fun σ τ hs => by
    have h1 := os_containsSymB_of_symValContains hs
    have h2 := srj_containsSymB_false_of_hasNoSymB v (srj_hasNoSymB_of_noLB v hnoLB) σ
    rw [h1] at h2; cases h2
  have hn_leaf : ∀ ℓ, ¬ symValContainsBorrowShrLeaf ℓ v := fun ℓ hs => by
    have aux : ∀ w, symValContainsBorrowShrLeaf ℓ w → w.containsBorrowShrRes ℓ = true := fun w h0 => by
      induction h0 with
      | borrowShr => simp [SymVal.containsBorrowShrRes]
      | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsBorrowShrRes] using ih
      | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, hm, ih⟩
    have hc := aux v hs; rw [hcb_sr ℓ] at hc; cases hc
  have hn_shr_ty : ∀ ℓ ty_b, ¬ symValContainsBorrowShrTy ℓ ty_b v := fun ℓ ty_b h =>
    hn_leaf ℓ (symValContainsBorrowShrLeaf_iff_exists_ty.mpr ⟨ty_b, h⟩)
  have hbr : ∀ ℓ, v.containsBorrowRes ℓ = false := fun ℓ => Bool.eq_false_iff.mpr fun h => by
    have := SymVal.containsBorrowShrRes_of_containsBorrowRes h; rw [hcb_sr ℓ] at this; cases this
  have hn_res_ty : ∀ ℓ ty_b, ¬ symValContainsBorrowResTy ℓ ty_b v := fun ℓ ty_b h => by
    have h1 := containsBorrowRes_eq_true_iff_exists_ty.mpr ⟨ty_b, h⟩
    rw [hbr ℓ] at h1; cases h1
  have hbs : ∀ ℓ, v.containsBorrowShr ℓ = false := fun ℓ => Bool.eq_false_iff.mpr fun h =>
    hn_leaf ℓ (by
      have aux : ∀ w : SymVal, w.hasNoLoansOrBorrows = true → w.containsBorrowShr ℓ = true → symValContainsBorrowShrLeaf ℓ w := fun w hw hc => by
        obtain ⟨hlw, hbw⟩ := (SymVal.hasNoLoansOrBorrows_iff w).mp hw; induction w using SymVal.ind with
        | borrowShr _ _ => simp only [SymVal.containsBorrowShr, beq_iff_eq] at hc; subst hc; exact .borrowShr
        | borrowMut _ _ _ => simp [SymVal.hasBorrows] at hbw
        | loanShr _ _ _ => simp [SymVal.hasLoans] at hlw
        | box inner ih =>
          simp only [SymVal.hasLoans, SymVal.hasBorrows] at hlw hbw
          exact .box (ih ((SymVal.hasNoLoansOrBorrows_iff inner).mpr ⟨hlw, hbw⟩) (by simpa [SymVal.containsBorrowShr] using hc) hlw hbw)
        | tuple fs ih =>
          simp only [SymVal.hasLoans, SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hlw hbw
          simp only [SymVal.containsBorrowShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc; rcases hc with ⟨f, hf, hcf⟩
          have hfl := Bool.eq_false_iff.mpr fun hm => hlw ⟨f, hf⟩ hm
          have hfb := Bool.eq_false_iff.mpr fun hm => hbw ⟨f, hf⟩ hm
          exact .tuple hf (ih f hf ((SymVal.hasNoLoansOrBorrows_iff f).mpr ⟨hfl, hfb⟩) hcf hfl hfb)
        | variant _ _ _ fs ih =>
          simp only [SymVal.hasLoans, SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hlw hbw
          simp only [SymVal.containsBorrowShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc; rcases hc with ⟨f, hf, hcf⟩
          have hfl := Bool.eq_false_iff.mpr fun hm => hlw ⟨f, hf⟩ hm
          have hfb := Bool.eq_false_iff.mpr fun hm => hbw ⟨f, hf⟩ hm
          exact .variant hf (ih f hf ((SymVal.hasNoLoansOrBorrows_iff f).mpr ⟨hfl, hfb⟩) hcf hfl hfb)
        | array _ fs ih =>
          simp only [SymVal.hasLoans, SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hlw hbw
          simp only [SymVal.containsBorrowShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc; rcases hc with ⟨f, hf, hcf⟩
          have hfl := Bool.eq_false_iff.mpr fun hm => hlw ⟨f, hf⟩ hm
          have hfb := Bool.eq_false_iff.mpr fun hm => hbw ⟨f, hf⟩ hm
          exact .array hf (ih f hf ((SymVal.hasNoLoansOrBorrows_iff f).mpr ⟨hfl, hfb⟩) hcf hfl hfb)
        | slice _ fs ih =>
          simp only [SymVal.hasLoans, SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hlw hbw
          simp only [SymVal.containsBorrowShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc; rcases hc with ⟨f, hf, hcf⟩
          have hfl := Bool.eq_false_iff.mpr fun hm => hlw ⟨f, hf⟩ hm
          have hfb := Bool.eq_false_iff.mpr fun hm => hbw ⟨f, hf⟩ hm
          exact .slice hf (ih f hf ((SymVal.hasNoLoansOrBorrows_iff f).mpr ⟨hfl, hfb⟩) hcf hfl hfb)
        | _ => simp [SymVal.containsBorrowShr] at hc
      exact aux v hnoLB h)
  have hlm : ∀ ℓ ty, ¬ SymValHasLoanMutAt ℓ ty v := fun ℓ ty h => by
    have aux : ∀ w, SymValHasLoanMutAt ℓ ty w → w.containsLoanMut ℓ = true := fun w h0 => by
      induction h0 with
      | loanMut => simp [SymVal.containsLoanMut]
      | borrowMut _ ih | loanShr _ ih | box _ ih => simpa [SymVal.containsLoanMut] using ih
      | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
        simp only [SymVal.containsLoanMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, hf, ih⟩
    have hc := aux v h; rw [hcb_mut ℓ] at hc; cases hc
  have hvc : ∀ ℓ τ₂, valLoanMutCompat ℓ τ₂ v = true := fun ℓ τ₂ => by
    have aux : ∀ w : SymVal, w.hasLoans = false → valLoanMutCompat ℓ τ₂ w = true := fun w hlw => by
      induction w using SymVal.ind with
      | loanMut _ _ | loanShr _ _ _ => simp [SymVal.hasLoans] at hlw
      | borrowMut _ _ ih | box _ ih =>
        simp [SymVal.hasLoans] at hlw; rw [valLoanMutCompat.eq_def]; exact ih hlw
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies] at hlw; rw [valLoanMutCompat.eq_def]
        suffices ∀ gs : List SymVal, (∀ g ∈ gs, valLoanMutCompat ℓ τ₂ g = true) → valListLoanMutCompat ℓ τ₂ gs = true from
          this fs fun f hf => ih f hf (Bool.eq_false_iff.mpr fun hm => hlw ⟨f, hf⟩ hm)
        intro gs hgs; induction gs with
        | nil => rw [valListLoanMutCompat.eq_def]
        | cons g gs ihg => rw [valListLoanMutCompat.eq_def]; simp [hgs g (.head _), ihg fun z hz => hgs z (.tail _ hz)]
      | _ => rw [valLoanMutCompat.eq_def]
    exact aux v hnl
  exact ⟨hn_symB, hn_leaf, hn_shr_ty, hbr, hn_res_ty, hcb_shr, hcb_sr, hcb_mut, hbs, hcb_bm, hlm, hcl_v, hvc⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem srj_plug_extract?_list_eq {v_hole : SymVal} {ty : SymTy} {target : SymVal}
    {pre₁ post₁ pre₂ post₂ : List SymVal} {C₁' C₂' : SymValCtx}
    (ih : (C₂'.extract? (C₁'.plug (.bot ty)) = some target →
        ∃ (C₂_in : SymValCtx), C₂_in.extract? (C₁'.plug v_hole) = some target ∧
          ∀ w_llbc, symValCtxLLBC? C₂_in w_llbc = symValCtxLLBC? C₂' w_llbc) ∧
      (C₂'.extract? (C₁'.plug v_hole) = some target →
        (∃ (C₂_in : SymValCtx), C₂_in.extract? (C₁'.plug (.bot ty)) = some target ∧
          ∀ w_llbc, symValCtxLLBC? C₂_in w_llbc = symValCtxLLBC? C₂' w_llbc) ∨
        ∃ (C_in : SymValCtx), C_in.extract? v_hole = some target)) :
    (pre₁ ++ C₁'.plug (.bot ty) :: post₁ = pre₂ ++ C₂'.plug target :: post₂ →
      ∃ (pre₂' post₂' : List SymVal) (C₂_in : SymValCtx),
        pre₂'.length = pre₂.length ∧
        pre₁ ++ C₁'.plug v_hole :: post₁ = pre₂' ++ C₂_in.plug target :: post₂' ∧
        ∀ w_llbc, symValCtxLLBC? C₂_in w_llbc = symValCtxLLBC? C₂' w_llbc) ∧
    (pre₁ ++ C₁'.plug v_hole :: post₁ = pre₂ ++ C₂'.plug target :: post₂ →
      (∃ (pre₂' post₂' : List SymVal) (C₂_in : SymValCtx),
        pre₂'.length = pre₂.length ∧
        pre₁ ++ C₁'.plug (.bot ty) :: post₁ = pre₂' ++ C₂_in.plug target :: post₂' ∧
        ∀ w_llbc, symValCtxLLBC? C₂_in w_llbc = symValCtxLLBC? C₂' w_llbc) ∨
      ∃ (C_in : SymValCtx), C_in.extract? v_hole = some target) := by
  constructor
  · intro hex
    rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
    · obtain ⟨mid, hpre₂, _⟩ := srj_list_append_cons_split hex.symm hlt
      have hpost₁ : post₁ = mid ++ C₂'.plug target :: post₂ := by
        rw [hpre₂] at hex; simp only [List.append_assoc, List.cons_append] at hex
        exact (List.cons.inj (List.append_cancel_left hex)).2
      refine ⟨pre₁ ++ C₁'.plug v_hole :: mid, post₂, C₂', ?_, ?_, fun _ => rfl⟩
      · rw [hpre₂]; simp
      · rw [hpost₁]; simp [List.append_assoc]
    · have h2 := List.append_inj hex heq
      obtain ⟨C₂_in, h0, hll⟩ := ih.1 (SymValCtx.extract?_eq_some_iff.mpr (List.cons.inj h2.2).1)
      refine ⟨pre₂, post₂, C₂_in, rfl, ?_, hll⟩
      rw [← h2.1, ← (List.cons.inj h2.2).2, SymValCtx.extract?_eq_some_iff.mp h0]
    · obtain ⟨mid, hpre₁, _⟩ := srj_list_append_cons_split hex hgt
      refine ⟨pre₂, mid ++ C₁'.plug v_hole :: post₁, C₂', rfl, ?_, fun _ => rfl⟩
      rw [hpre₁]; simp [List.append_assoc]
  · intro hex
    rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
    · obtain ⟨mid, hpre₂, _⟩ := srj_list_append_cons_split hex.symm hlt
      have hpost₁ : post₁ = mid ++ C₂'.plug target :: post₂ := by
        rw [hpre₂] at hex; simp only [List.append_assoc, List.cons_append] at hex
        exact (List.cons.inj (List.append_cancel_left hex)).2
      refine Or.inl ⟨pre₁ ++ C₁'.plug (.bot ty) :: mid, post₂, C₂', ?_, ?_, fun _ => rfl⟩
      · rw [hpre₂]; simp
      · rw [hpost₁]; simp [List.append_assoc]
    · have h2 := List.append_inj hex heq
      refine (ih.2 (SymValCtx.extract?_eq_some_iff.mpr (List.cons.inj h2.2).1)).imp_left ?_
      rintro ⟨C₂_in, h0, hll⟩
      refine ⟨pre₂, post₂, C₂_in, rfl, ?_, hll⟩
      rw [← h2.1, ← (List.cons.inj h2.2).2, SymValCtx.extract?_eq_some_iff.mp h0]
    · obtain ⟨mid, hpre₁, _⟩ := srj_list_append_cons_split hex hgt
      refine Or.inl ⟨pre₂, mid ++ C₁'.plug (.bot ty) :: post₁, C₂', rfl, ?_, fun _ => rfl⟩
      rw [hpre₁]; simp [List.append_assoc]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_plug_extract?_disjoint {v_hole : SymVal} {ty : SymTy} {target : SymVal}
    (hnot_tgt : ∀ (C₀ : SymValCtx) (w : SymVal), C₀.insideLoanShr = false → (C₀ = .hole → w = .bot ty) → C₀.plug w ≠ target) :
    ∀ (C₁ C₂ : SymValCtx), C₁.insideLoanShr = false →
      ((C₂.extract? (C₁.plug (.bot ty)) = some target →
        ∃ (C₂' : SymValCtx), C₂'.extract? (C₁.plug v_hole) = some target ∧
          ∀ w_llbc, symValCtxLLBC? C₂' w_llbc = symValCtxLLBC? C₂ w_llbc) ∧
       (C₂.extract? (C₁.plug v_hole) = some target →
        (∃ (C₂' : SymValCtx), C₂'.extract? (C₁.plug (.bot ty)) = some target ∧
          ∀ w_llbc, symValCtxLLBC? C₂' w_llbc = symValCtxLLBC? C₂ w_llbc) ∨
        ∃ (C_in : SymValCtx), C_in.extract? v_hole = some target))
  | .hole, C₂, _ => by
    refine ⟨fun h => ?_, fun h => Or.inr ⟨C₂, h⟩⟩
    cases C₂ with
    | hole =>
      rw [SymValCtx.extract?_hole, Option.some.injEq] at h
      exact absurd h (hnot_tgt .hole (.bot ty) rfl fun _ => rfl)
    | _ => rw [SymValCtx.extract?_eq_some_iff] at h; simp [SymValCtx.plug] at h
  | .loanShr _ _, _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .box C₁', C₂, hns => by
    have hns' : C₁'.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    cases C₂ with
    | hole =>
      refine ⟨fun hex => ?_, fun hex => ?_⟩ <;>
        (rw [SymValCtx.extract?_hole, Option.some.injEq] at hex; exact absurd hex (hnot_tgt (.box C₁') _ hns fun h => by cases h))
    | box C₂_in =>
      have ih := srj_plug_extract?_disjoint (v_hole := v_hole) hnot_tgt C₁' C₂_in hns'
      refine ⟨fun hex => ?_, fun hex => ?_⟩
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex
        obtain ⟨C₂_in', h0, hll⟩ := ih.1 hex
        exact ⟨.box C₂_in', by simpa [SymValCtx.plug, SymValCtx.extract?] using h0, fun w => by cases w <;> simp [symValCtxLLBC?, hll]⟩
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex
        refine (ih.2 hex).imp_left ?_
        rintro ⟨C₂_in', h0, hll⟩
        exact ⟨.box C₂_in', by simpa [SymValCtx.plug, SymValCtx.extract?] using h0, fun w => by cases w <;> simp [symValCtxLLBC?, hll]⟩
    | _ => refine ⟨fun hex => ?_, fun hex => ?_⟩ <;> simp [SymValCtx.plug, SymValCtx.extract?] at hex
  | .borrowMut ℓ₁ C₁', C₂, hns => by
    have hns' : C₁'.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    cases C₂ with
    | hole =>
      refine ⟨fun hex => ?_, fun hex => ?_⟩ <;>
        (rw [SymValCtx.extract?_hole, Option.some.injEq] at hex; exact absurd hex (hnot_tgt (.borrowMut ℓ₁ C₁') _ hns fun h => by cases h))
    | borrowMut ℓ₂ C₂_in =>
      have ih := srj_plug_extract?_disjoint (v_hole := v_hole) hnot_tgt C₁' C₂_in hns'
      refine ⟨fun hex => ?_, fun hex => ?_⟩
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex
        split at hex <;> try cases hex
        rename_i hℓ
        obtain ⟨C₂_in', h0, hll⟩ := ih.1 hex
        exact ⟨.borrowMut ℓ₂ C₂_in', by simp [SymValCtx.plug, SymValCtx.extract?, hℓ, h0], fun w => by cases w <;> simp [symValCtxLLBC?, hll]⟩
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex
        split at hex <;> try cases hex
        rename_i hℓ
        refine (ih.2 hex).imp_left ?_
        rintro ⟨C₂_in', h0, hll⟩
        exact ⟨.borrowMut ℓ₂ C₂_in', by simp [SymValCtx.plug, SymValCtx.extract?, hℓ, h0], fun w => by cases w <;> simp [symValCtxLLBC?, hll]⟩
    | _ => refine ⟨fun hex => ?_, fun hex => ?_⟩ <;> simp [SymValCtx.plug, SymValCtx.extract?] at hex
  | .tuple pre₁ C₁' post₁, C₂, hns => by
    have hns' : C₁'.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    cases C₂ with
    | hole =>
      refine ⟨fun hex => ?_, fun hex => ?_⟩ <;>
        (rw [SymValCtx.extract?_hole, Option.some.injEq] at hex; exact absurd hex (hnot_tgt _ _ hns fun h => by cases h))
    | tuple pre₂ C₂' post₂ =>
      have hl := srj_plug_extract?_list_eq (pre₁ := pre₁) (post₁ := post₁) (pre₂ := pre₂) (post₂ := post₂)
        (srj_plug_extract?_disjoint (v_hole := v_hole) hnot_tgt C₁' C₂' hns')
      refine ⟨fun hex => ?_, fun hex => ?_⟩
      · rw [SymValCtx.extract?_eq_some_iff] at hex
        simp only [SymValCtx.plug, SymVal.tuple.injEq] at hex
        obtain ⟨pre₂', post₂', C₂_in, hlen, heqL, hll⟩ := hl.1 hex
        refine ⟨.tuple pre₂' C₂_in post₂', SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, heqL]), fun w => ?_⟩
        cases w with
        | tuple vs => simp only [symValCtxLLBC?, hlen]; cases vs[pre₂.length]? <;> simp [hll]
        | _ => rfl
      · rw [SymValCtx.extract?_eq_some_iff] at hex
        simp only [SymValCtx.plug, SymVal.tuple.injEq] at hex
        refine (hl.2 hex).imp_left ?_
        rintro ⟨pre₂', post₂', C₂_in, hlen, heqL, hll⟩
        refine ⟨.tuple pre₂' C₂_in post₂', SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, heqL]), fun w => ?_⟩
        cases w with
        | tuple vs => simp only [symValCtxLLBC?, hlen]; cases vs[pre₂.length]? <;> simp [hll]
        | _ => rfl
    | _ => refine ⟨fun hex => ?_, fun hex => ?_⟩ <;> (rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex)
  | .variant ti₁ vi₁ d₁ pre₁ C₁' post₁, C₂, hns => by
    have hns' : C₁'.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    cases C₂ with
    | hole =>
      refine ⟨fun hex => ?_, fun hex => ?_⟩ <;>
        (rw [SymValCtx.extract?_hole, Option.some.injEq] at hex; exact absurd hex (hnot_tgt _ _ hns fun h => by cases h))
    | variant ti₂ vi₂ d₂ pre₂ C₂' post₂ =>
      have hl := srj_plug_extract?_list_eq (pre₁ := pre₁) (post₁ := post₁) (pre₂ := pre₂) (post₂ := post₂)
        (srj_plug_extract?_disjoint (v_hole := v_hole) hnot_tgt C₁' C₂' hns')
      refine ⟨fun hex => ?_, fun hex => ?_⟩
      · rw [SymValCtx.extract?_eq_some_iff] at hex
        simp only [SymValCtx.plug, SymVal.variant.injEq] at hex
        rcases hex with ⟨rfl, rfl, rfl, hexL⟩
        obtain ⟨pre₂', post₂', C₂_in, hlen, heqL, hll⟩ := hl.1 hexL
        refine ⟨.variant ti₁ vi₁ d₁ pre₂' C₂_in post₂', SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, heqL]), fun w => ?_⟩
        cases w with
        | variant d' vs =>
          simp only [symValCtxLLBC?, hlen]
          by_cases hd : (d₁ == d') = true
          · simp only [hd, ↓reduceIte]; cases vs[pre₂.length]? <;> simp [hll]
          · simp [hd]
        | _ => rfl
      · rw [SymValCtx.extract?_eq_some_iff] at hex
        simp only [SymValCtx.plug, SymVal.variant.injEq] at hex
        rcases hex with ⟨rfl, rfl, rfl, hexL⟩
        refine (hl.2 hexL).imp_left ?_
        rintro ⟨pre₂', post₂', C₂_in, hlen, heqL, hll⟩
        refine ⟨.variant ti₁ vi₁ d₁ pre₂' C₂_in post₂', SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, heqL]), fun w => ?_⟩
        cases w with
        | variant d' vs =>
          simp only [symValCtxLLBC?, hlen]
          by_cases hd : (d₁ == d') = true
          · simp only [hd, ↓reduceIte]; cases vs[pre₂.length]? <;> simp [hll]
          · simp [hd]
        | _ => rfl
    | _ => refine ⟨fun hex => ?_, fun hex => ?_⟩ <;> (rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex)
  | .array et₁ pre₁ C₁' post₁, C₂, hns => by
    have hns' : C₁'.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    cases C₂ with
    | hole =>
      refine ⟨fun hex => ?_, fun hex => ?_⟩ <;>
        (rw [SymValCtx.extract?_hole, Option.some.injEq] at hex; exact absurd hex (hnot_tgt _ _ hns fun h => by cases h))
    | array et₂ pre₂ C₂' post₂ =>
      have hl := srj_plug_extract?_list_eq (pre₁ := pre₁) (post₁ := post₁) (pre₂ := pre₂) (post₂ := post₂)
        (srj_plug_extract?_disjoint (v_hole := v_hole) hnot_tgt C₁' C₂' hns')
      refine ⟨fun hex => ?_, fun hex => ?_⟩
      · rw [SymValCtx.extract?_eq_some_iff] at hex
        simp only [SymValCtx.plug, SymVal.array.injEq] at hex
        rcases hex with ⟨rfl, hexL⟩
        obtain ⟨pre₂', post₂', C₂_in, hlen, heqL, hll⟩ := hl.1 hexL
        refine ⟨.array et₁ pre₂' C₂_in post₂', SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, heqL]), fun w => ?_⟩
        cases w with
        | array vs => simp only [symValCtxLLBC?, hlen]; cases vs[pre₂.length]? <;> simp [hll]
        | _ => rfl
      · rw [SymValCtx.extract?_eq_some_iff] at hex
        simp only [SymValCtx.plug, SymVal.array.injEq] at hex
        rcases hex with ⟨rfl, hexL⟩
        refine (hl.2 hexL).imp_left ?_
        rintro ⟨pre₂', post₂', C₂_in, hlen, heqL, hll⟩
        refine ⟨.array et₁ pre₂' C₂_in post₂', SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, heqL]), fun w => ?_⟩
        cases w with
        | array vs => simp only [symValCtxLLBC?, hlen]; cases vs[pre₂.length]? <;> simp [hll]
        | _ => rfl
    | _ => refine ⟨fun hex => ?_, fun hex => ?_⟩ <;> (rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex)
  | .slice et₁ pre₁ C₁' post₁, C₂, hns => by
    have hns' : C₁'.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    cases C₂ with
    | hole =>
      refine ⟨fun hex => ?_, fun hex => ?_⟩ <;>
        (rw [SymValCtx.extract?_hole, Option.some.injEq] at hex; exact absurd hex (hnot_tgt _ _ hns fun h => by cases h))
    | slice et₂ pre₂ C₂' post₂ =>
      have hl := srj_plug_extract?_list_eq (pre₁ := pre₁) (post₁ := post₁) (pre₂ := pre₂) (post₂ := post₂)
        (srj_plug_extract?_disjoint (v_hole := v_hole) hnot_tgt C₁' C₂' hns')
      refine ⟨fun hex => ?_, fun hex => ?_⟩
      · rw [SymValCtx.extract?_eq_some_iff] at hex
        simp only [SymValCtx.plug, SymVal.slice.injEq] at hex
        rcases hex with ⟨rfl, hexL⟩
        obtain ⟨pre₂', post₂', C₂_in, hlen, heqL, hll⟩ := hl.1 hexL
        refine ⟨.slice et₁ pre₂' C₂_in post₂', SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, heqL]), fun w => ?_⟩
        cases w with
        | slice vs => simp only [symValCtxLLBC?, hlen]; cases vs[pre₂.length]? <;> simp [hll]
        | _ => rfl
      · rw [SymValCtx.extract?_eq_some_iff] at hex
        simp only [SymValCtx.plug, SymVal.slice.injEq] at hex
        rcases hex with ⟨rfl, hexL⟩
        refine (hl.2 hexL).imp_left ?_
        rintro ⟨pre₂', post₂', C₂_in, hlen, heqL, hll⟩
        refine ⟨.slice et₁ pre₂' C₂_in post₂', SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, heqL]), fun w => ?_⟩
        cases w with
        | slice vs => simp only [symValCtxLLBC?, hlen]; cases vs[pre₂.length]? <;> simp [hll]
        | _ => rfl
    | _ => refine ⟨fun hex => ?_, fun hex => ?_⟩ <;> (rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex)

/-- Preserving `BoxDerefPtrCoherence` when overwriting a hole `h` with `.bot ty`
    (existential pre-step source hole `h_src₀` with matching `holeLLBCVal?`). -/
theorem srj_boxDerefPtrCoherence_write_bot_path (env : HiTypeEnv T GF Eff pc)
    (fr : StackFrame (BasicMem T)) (localPty? : LocalId → Option PolyTyId)
    {llbcLoc llbcLoc' : LocalId → LLBCVal} {llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal}
    {Ω Ω₁ Ω' : SymState} {h_upd : SymHole} {ty : SymTy}
    (hwrite : h_upd.write? Ω (.bot ty) = some Ω₁) (halive' : Ω'.boxDerefPtrsAlive)
    (hsub_all : ∀ bp ∈ Ω'.allBoxDerefPtrPlaces, bp ∈ Ω₁.allBoxDerefPtrPlaces)
    (hread_src_pres : ∀ (h_src : SymHole) (bp : SymPlace) (it : SymTy),
      h_src.read? Ω' = some (.boxDerefPtr bp it) →
      ∃ h_src₀ : SymHole, h_src₀.read? Ω = some (.boxDerefPtr bp it) ∧
        holeLLBCVal? llbcLoc llbcAnon h_src₀ = holeLLBCVal? llbcLoc llbcAnon h_src)
    (hres_pres : ∀ (bp : SymPlace) (hb : SymHole) (inner : SymVal),
      ResolvePlace Ω bp hb → hb.read? Ω = some (.box inner) → bp ∈ Ω'.allBoxDerefPtrPlaces →
      ∃ inner', ResolvePlace Ω' bp hb ∧ hb.read? Ω' = some (.box inner'))
    (hll_hb : ∀ (bp : SymPlace) (hb : SymHole) (inner : SymVal) (p_heap : MrPlace) (inner_v : LLBCVal),
      ResolvePlace Ω bp hb → hb.read? Ω = some (.box inner) →
      holeLLBCVal? llbcLoc llbcAnon hb = some (.box p_heap inner_v) →
      ∃ inner_v', holeLLBCVal? llbcLoc' llbcAnon' hb = some (.box p_heap inner_v'))
    (hll_src : ∀ (h_src : SymHole) (bp : SymPlace) (it : SymTy) (p_heap : MrPlace),
      h_src.read? Ω' = some (.boxDerefPtr bp it) →
      holeLLBCVal? llbcLoc llbcAnon h_src = some (.rawPtr p_heap.ptr) →
      holeLLBCVal? llbcLoc' llbcAnon' h_src = some (.rawPtr p_heap.ptr))
    (han : ∀ (u : LLBC.Unnamed) (C : SymValCtx) {inner : SymVal},
      (SymHole.anonHole u C).read? Ω = some (.box inner) → (Ω'.getAnon? u).isSome) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc' llbcAnon' Ω' :=
  BoxDerefPtrCoherence_of_preserve env (fr := fr) (fr' := fr) localPty? halive'
    (fun bp hm => by
      rcases allBoxDerefPtrPlaces_write?_sub hwrite bp (hsub_all bp hm) with hw | hold
      · simp [boxDerefPtrPlacesInVal] at hw
      · exact hold)
    (fun bp hb inner p_heap inner_v hm hres hread hll hraw => by
      obtain ⟨inner', hres', hread'⟩ := hres_pres bp hb inner hres hread hm
      obtain ⟨inner_v', hll'⟩ := hll_hb bp hb inner p_heap inner_v hres hread hll
      exact ⟨inner', inner_v', hres', hread', hll',
        fun h_src it hs' =>
          let ⟨h_src₀, hs₀, hll_eq⟩ := hread_src_pres h_src bp it hs'
          hll_src h_src bp it p_heap hs' (hll_eq ▸ hraw h_src₀ it hs₀),
        fun _ _ _ => ⟨rfl, rfl⟩, fun u C hhb => han u C (hhb ▸ hread)⟩)

structure PlugLeafPred (P : SymVal → Prop) : Prop where
  boxE : ∀ w, P (.box w) → P w
  boxI : ∀ w, P w → P (.box w)
  bmE : ∀ ℓ w, P (.borrowMut ℓ w) → P w ∨ ∀ u, P (.borrowMut ℓ u)
  bmI : ∀ ℓ w, P w → P (.borrowMut ℓ w)
  tupE : ∀ fs, P (.tuple fs) → ∃ f ∈ fs, P f
  tupI : ∀ f fs, f ∈ fs → P f → P (.tuple fs)
  varE : ∀ ti vi di fs, P (.variant ti vi di fs) → ∃ f ∈ fs, P f
  varI : ∀ ti vi di f fs, f ∈ fs → P f → P (.variant ti vi di fs)
  arrE : ∀ et fs, P (.array et fs) → ∃ f ∈ fs, P f
  arrI : ∀ et f fs, f ∈ fs → P f → P (.array et fs)
  sliE : ∀ et fs, P (.slice et fs) → ∃ f ∈ fs, P f
  sliI : ∀ et f fs, f ∈ fs → P f → P (.slice et fs)

theorem PlugLeafPred.of_bool (f : SymVal → Bool) (hb : ∀ w, f (.box w) = f w) (hbm : ∀ ℓ w, f (.borrowMut ℓ w) = f w)
    (hcol : ∀ fs, (f (.tuple fs) = fs.attach.any fun ⟨g, _⟩ => f g) ∧ (∀ t i d, f (.variant t i d fs) = fs.attach.any fun ⟨g, _⟩ => f g) ∧
      (∀ e, f (.array e fs) = fs.attach.any fun ⟨g, _⟩ => f g) ∧ (∀ e, f (.slice e fs) = fs.attach.any fun ⟨g, _⟩ => f g)) :
    PlugLeafPred (fun w => f w = true) :=
  ⟨fun _ h => by simpa [hb] using h, fun _ h => by simpa [hb] using h, fun _ _ h => Or.inl (by simpa [hbm] using h), fun _ _ h => by simpa [hbm] using h,
   fun fs h => by rw [(hcol fs).1, List.any_eq_true] at h; rcases h with ⟨⟨g, hg⟩, _, hfg⟩; exact ⟨g, hg, hfg⟩, fun g fs hg hfg => by rw [(hcol fs).1, List.any_eq_true]; exact ⟨⟨g, hg⟩, List.mem_attach _ _, hfg⟩,
   fun _ _ _ fs h => by rw [(hcol fs).2.1, List.any_eq_true] at h; rcases h with ⟨⟨g, hg⟩, _, hfg⟩; exact ⟨g, hg, hfg⟩, fun _ _ _ g fs hg hfg => by rw [(hcol fs).2.1, List.any_eq_true]; exact ⟨⟨g, hg⟩, List.mem_attach _ _, hfg⟩,
   fun _ fs h => by rw [(hcol fs).2.2.1, List.any_eq_true] at h; rcases h with ⟨⟨g, hg⟩, _, hfg⟩; exact ⟨g, hg, hfg⟩, fun _ g fs hg hfg => by rw [(hcol fs).2.2.1, List.any_eq_true]; exact ⟨⟨g, hg⟩, List.mem_attach _ _, hfg⟩,
   fun _ fs h => by rw [(hcol fs).2.2.2, List.any_eq_true] at h; rcases h with ⟨⟨g, hg⟩, _, hfg⟩; exact ⟨g, hg, hfg⟩, fun _ g fs hg hfg => by rw [(hcol fs).2.2.2, List.any_eq_true]; exact ⟨⟨g, hg⟩, List.mem_attach _ _, hfg⟩⟩

theorem PlugLeafPred.of_col (P : SymVal → Prop)
    (hb : ∀ w, P (.box w) ↔ P w) (hbm : ∀ ℓ w, P (.borrowMut ℓ w) → P w ∨ ∀ u, P (.borrowMut ℓ u)) (hbmI : ∀ ℓ w, P w → P (.borrowMut ℓ w))
    (ht : ∀ fs, P (.tuple fs) ↔ ∃ f ∈ fs, P f) (hv : ∀ ti vi di fs, P (.variant ti vi di fs) ↔ ∃ f ∈ fs, P f)
    (ha : ∀ et fs, P (.array et fs) ↔ ∃ f ∈ fs, P f) (hs : ∀ et fs, P (.slice et fs) ↔ ∃ f ∈ fs, P f) : PlugLeafPred P :=
  ⟨fun _ => (hb _).mp, fun _ => (hb _).mpr, hbm, hbmI, fun _ => (ht _).mp, fun _ _ hm h => (ht _).mpr ⟨_, hm, h⟩,
   fun _ _ _ _ => (hv _ _ _ _).mp, fun _ _ _ _ _ hm h => (hv _ _ _ _).mpr ⟨_, hm, h⟩,
   fun _ _ => (ha _ _).mp, fun _ _ _ hm h => (ha _ _).mpr ⟨_, hm, h⟩, fun _ _ => (hs _ _).mp, fun _ _ _ hm h => (hs _ _).mpr ⟨_, hm, h⟩⟩

theorem PlugLeafPred.borrowShrLeaf (ℓ : LLBC.Loan) : PlugLeafPred (symValContainsBorrowShrLeaf ℓ) :=
  ⟨fun _ h => by cases h with | box h => exact h, fun _ => .box,
   fun _ _ h => Or.inl (by cases h with | borrowMut h => exact h), fun _ _ => .borrowMut,
   fun _ h => by cases h with | tuple hm h => exact ⟨_, hm, h⟩, fun _ _ => .tuple,
   fun _ _ _ _ h => by cases h with | variant hm h => exact ⟨_, hm, h⟩, fun _ _ _ _ _ => .variant,
   fun _ _ h => by cases h with | array hm h => exact ⟨_, hm, h⟩, fun _ _ _ => .array,
   fun _ _ h => by cases h with | slice hm h => exact ⟨_, hm, h⟩, fun _ _ _ => .slice⟩

theorem PlugLeafPred.borrowShrTy (ℓ : LLBC.Loan) (ty_b : SymTy) : PlugLeafPred (symValContainsBorrowShrTy ℓ ty_b) :=
  ⟨fun _ h => by cases h with | box h => exact h, fun _ => .box,
   fun _ _ h => Or.inl (by cases h with | borrowMut h => exact h), fun _ _ => .borrowMut,
   fun _ h => by cases h with | tuple hm h => exact ⟨_, hm, h⟩, fun _ _ => .tuple,
   fun _ _ _ _ h => by cases h with | variant hm h => exact ⟨_, hm, h⟩, fun _ _ _ _ _ => .variant,
   fun _ _ h => by cases h with | array hm h => exact ⟨_, hm, h⟩, fun _ _ _ => .array,
   fun _ _ h => by cases h with | slice hm h => exact ⟨_, hm, h⟩, fun _ _ _ => .slice⟩

theorem PlugLeafPred.borrowResTy (ℓ : LLBC.Loan) (ty_b : SymTy) : PlugLeafPred (symValContainsBorrowResTy ℓ ty_b) :=
  ⟨fun _ h => by cases h with | box h => exact h, fun _ => .box,
   fun _ _ h => Or.inl (by cases h with | borrowMut h => exact h), fun _ _ => .borrowMut,
   fun _ h => by cases h with | tuple hm h => exact ⟨_, hm, h⟩, fun _ _ => .tuple,
   fun _ _ _ _ h => by cases h with | variant hm h => exact ⟨_, hm, h⟩, fun _ _ _ _ _ => .variant,
   fun _ _ h => by cases h with | array hm h => exact ⟨_, hm, h⟩, fun _ _ _ => .array,
   fun _ _ h => by cases h with | slice hm h => exact ⟨_, hm, h⟩, fun _ _ _ => .slice⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_plug_pred_split {P : SymVal → Prop} {w₁ w₂ : SymVal} (hp : PlugLeafPred P) :
    ∀ (C : SymValCtx), C.insideLoanShr = false → P (C.plug w₁) → P w₁ ∨ P (C.plug w₂)
  | .hole, _, h => Or.inl h
  | .loanShr _ _, hns, _ => by simp [SymValCtx.insideLoanShr] at hns
  | .box C, hns, h => (srj_plug_pred_split hp C (by simpa [SymValCtx.insideLoanShr] using hns) (hp.boxE _ h)).imp_right (hp.boxI _)
  | .borrowMut ℓ C, hns, h => (hp.bmE _ _ h).elim (fun h1 => (srj_plug_pred_split hp C (by simpa [SymValCtx.insideLoanShr] using hns) h1).imp_right (hp.bmI _ _)) (fun hall => Or.inr (hall _))
  | .tuple _ C _, hns, h => by obtain ⟨f, hf, hpf⟩ := hp.tupE _ h; rcases List.mem_append.mp hf with h1 | h2; exact Or.inr (hp.tupI f _ (List.mem_append_left _ h1) hpf); rcases List.mem_cons.mp h2 with rfl | h3; exact (srj_plug_pred_split hp C (by simpa [SymValCtx.insideLoanShr] using hns) hpf).imp_right (hp.tupI _ _ (List.mem_append_right _ (.head _))); exact Or.inr (hp.tupI f _ (List.mem_append_right _ (.tail _ h3)) hpf)
  | .variant ti vi di _ C _, hns, h => by obtain ⟨f, hf, hpf⟩ := hp.varE _ _ _ _ h; rcases List.mem_append.mp hf with h1 | h2; exact Or.inr (hp.varI ti vi di f _ (List.mem_append_left _ h1) hpf); rcases List.mem_cons.mp h2 with rfl | h3; exact (srj_plug_pred_split hp C (by simpa [SymValCtx.insideLoanShr] using hns) hpf).imp_right (hp.varI ti vi di _ _ (List.mem_append_right _ (.head _))); exact Or.inr (hp.varI ti vi di f _ (List.mem_append_right _ (.tail _ h3)) hpf)
  | .array et _ C _, hns, h => by obtain ⟨f, hf, hpf⟩ := hp.arrE _ _ h; rcases List.mem_append.mp hf with h1 | h2; exact Or.inr (hp.arrI et f _ (List.mem_append_left _ h1) hpf); rcases List.mem_cons.mp h2 with rfl | h3; exact (srj_plug_pred_split hp C (by simpa [SymValCtx.insideLoanShr] using hns) hpf).imp_right (hp.arrI et _ _ (List.mem_append_right _ (.head _))); exact Or.inr (hp.arrI et f _ (List.mem_append_right _ (.tail _ h3)) hpf)
  | .slice et _ C _, hns, h => by obtain ⟨f, hf, hpf⟩ := hp.sliE _ _ h; rcases List.mem_append.mp hf with h1 | h2; exact Or.inr (hp.sliI et f _ (List.mem_append_left _ h1) hpf); rcases List.mem_cons.mp h2 with rfl | h3; exact (srj_plug_pred_split hp C (by simpa [SymValCtx.insideLoanShr] using hns) hpf).imp_right (hp.sliI et _ _ (List.mem_append_right _ (.head _))); exact Or.inr (hp.sliI et f _ (List.mem_append_right _ (.tail _ h3)) hpf)

theorem srj_write_bot_sub_props {Ω Ω₁ : SymState} {h : SymHole} {v : SymVal} {ty : SymTy}
    (hread : h.read? Ω = some v) (hnotInShr : h.insideLoanShr = false) (hwrite : h.write? Ω (.bot ty) = some Ω₁) :
    Ω₁.staticLoans = Ω.staticLoans ∧ Ω₁.abs = Ω.abs ∧
    (∀ {P : SymVal → Prop}, (¬ P (.bot ty)) → PlugLeafPred P →
      ((∃ x w, Ω₁.getLocal? x = some (.live w) ∧ P w) ∨ (∃ u w, Ω₁.getAnon? u = some w ∧ P w)) →
      ((∃ x w, Ω.getLocal? x = some (.live w) ∧ P w) ∨ (∃ u w, Ω.getAnon? u = some w ∧ P w))) ∧
    (∀ {P : SymVal → Prop}, (¬ P v) → PlugLeafPred P →
      ((∃ x w, Ω.getLocal? x = some (.live w) ∧ P w) ∨ (∃ u w, Ω.getAnon? u = some w ∧ P w)) →
      ((∃ x w, Ω₁.getLocal? x = some (.live w) ∧ P w) ∨ (∃ u w, Ω₁.getAnon? u = some w ∧ P w))) ∧
    (∀ ℓ sn, (∃ h' : SymHole, h'.read? Ω₁ = some (.loanShr ℓ sn)) → ∃ h' : SymHole, h'.read? Ω = some (.loanShr ℓ sn)) ∧
    (∀ ℓ sn, (∃ h' : SymHole, h'.read? Ω = some (.loanShr ℓ sn)) →
      (∃ h' : SymHole, h'.read? Ω₁ = some (.loanShr ℓ sn)) ∨ ∃ (C_in : SymValCtx), C_in.extract? v = some (.loanShr ℓ sn)) ∧
    (∀ ℓ ty', (∃ h' : SymHole, h'.read? Ω₁ = some (.loanMut ℓ ty')) → ∃ h' : SymHole, h'.read? Ω = some (.loanMut ℓ ty')) := by
  have hdisj := fun {tgt : SymVal} (hb : ∀ (C₀ : SymValCtx) (w : SymVal), C₀.insideLoanShr = false → (C₀ = .hole → w = .bot ty) → C₀.plug w ≠ tgt) (C₁ C₂ : SymValCtx) => srj_plug_extract?_disjoint (v_hole := v) hb C₁ C₂
  cases h with
  | localHole x C =>
    simp only [SymHole.write?] at hwrite; cases hx : Ω.getLocal? x <;> simp [hx] at hwrite; rename_i sl; cases sl <;> simp at hwrite; rename_i v_old
    rcases hwrite with ⟨hex, rfl⟩; obtain ⟨v_mid, hv_mid⟩ := Option.isSome_iff_exists.mp hex; have hfold := SymValCtx.extract?_eq_some_iff.mp hv_mid
    simp only [SymHole.read?, hx, hv_mid, Option.some.injEq] at hread; subst hread; have hns : C.insideLoanShr = false := hnotInShr
    have hread_back : ∀ {tgt : SymVal}, (∀ (C₀ : SymValCtx) (w : SymVal), C₀.insideLoanShr = false → (C₀ = .hole → w = .bot ty) → C₀.plug w ≠ tgt) →
        (∃ h' : SymHole, h'.read? (Ω.setLocal x (.live (C.plug (.bot ty)))) = some tgt) → ∃ h' : SymHole, h'.read? Ω = some tgt := fun hb ⟨h', hr'⟩ => by
      cases h' with
      | anonHole u' C' => exact ⟨.anonHole u' C', hr'⟩
      | localHole y C' =>
        by_cases hyx : y = x
        · subst y; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr'
          obtain ⟨C'', hr'', _⟩ := (hdisj hb C C' hns).1 hr'
          exact ⟨.localHole x C'', by simp only [SymHole.read?, hx]; rw [hfold]; exact hr''⟩
        · exact ⟨.localHole y C', by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hr'⟩
    refine ⟨rfl, rfl, fun hnb hp hc => hc.elim (fun ⟨y, w, hy, hw⟩ => by
        by_cases hyx : y = x
        · subst y; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy; exact Or.inl ⟨x, v_old, hx, hfold ▸ (srj_plug_pred_split hp C hns hw).resolve_left hnb⟩
        · exact Or.inl ⟨y, w, by simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hy, hw⟩) Or.inr,
      fun hnv hp hc => hc.elim (fun ⟨y, w, hy, hw⟩ => by
        by_cases hyx : y = x
        · subst y; rw [hx] at hy; cases hy; exact Or.inl ⟨x, C.plug (.bot ty), SymState.getLocal?_setLocal_self .., (srj_plug_pred_split hp C hns (hfold.symm ▸ hw)).resolve_left hnv⟩
        · exact Or.inl ⟨y, w, by simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hy, hw⟩) Or.inr,
      fun ℓ sn => hread_back (fun C₀ w hns₀ h0 => by cases C₀ <;> simp_all [SymValCtx.insideLoanShr, SymValCtx.plug]),
      fun ℓ sn ⟨h', hr'⟩ => by
        cases h' with
        | anonHole u' C' => exact Or.inl ⟨.anonHole u' C', hr'⟩
        | localHole y C' =>
          by_cases hyx : y = x
          · subst y; simp only [SymHole.read?, hx] at hr'; rw [hfold] at hr'
            exact ((hdisj (fun C₀ w hns₀ h0 => by cases C₀ <;> simp_all [SymValCtx.insideLoanShr, SymValCtx.plug]) C C' hns).2 hr').imp_left
              fun ⟨C'', hb, _⟩ => ⟨.localHole x C'', by simpa [SymHole.read?, SymState.getLocal?_setLocal_self] using hb⟩
          · exact Or.inl ⟨.localHole y C', by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hr'⟩,
      fun ℓ ty' => hread_back (fun C₀ w hns₀ h0 => by cases C₀ <;> simp_all [SymValCtx.insideLoanShr, SymValCtx.plug])⟩
  | anonHole u C =>
    simp only [SymHole.write?] at hwrite; cases hu : Ω.getAnon? u <;> simp [hu] at hwrite; rename_i v_old
    rcases hwrite with ⟨hex, rfl⟩; obtain ⟨v_mid, hv_mid⟩ := Option.isSome_iff_exists.mp hex; have hfold := SymValCtx.extract?_eq_some_iff.mp hv_mid
    simp only [SymHole.read?, hu, hv_mid, Option.some.injEq] at hread; subst hread; have hns : C.insideLoanShr = false := hnotInShr
    have hread_back : ∀ {tgt : SymVal}, (∀ (C₀ : SymValCtx) (w : SymVal), C₀.insideLoanShr = false → (C₀ = .hole → w = .bot ty) → C₀.plug w ≠ tgt) →
        (∃ h' : SymHole, h'.read? (Ω.setAnon u (C.plug (.bot ty))) = some tgt) → ∃ h' : SymHole, h'.read? Ω = some tgt := fun hb ⟨h', hr'⟩ => by
      cases h' with
      | localHole y C' => exact ⟨.localHole y C', hr'⟩
      | anonHole u' C' =>
        by_cases huu : u' = u
        · subst u'; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr'
          obtain ⟨C'', hr'', _⟩ := (hdisj hb C C' hns).1 hr'
          exact ⟨.anonHole u C'', by simp only [SymHole.read?, hu]; rw [hfold]; exact hr''⟩
        · exact ⟨.anonHole u' C', by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hr'⟩
    refine ⟨rfl, rfl, fun hnb hp hc => hc.elim Or.inl fun ⟨u', w, hu', hw⟩ => by
        by_cases huu : u' = u
        · subst u'; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; exact Or.inr ⟨u, v_old, hu, hfold ▸ (srj_plug_pred_split hp C hns hw).resolve_left hnb⟩
        · exact Or.inr ⟨u', w, by simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hu', hw⟩,
      fun hnv hp hc => hc.elim Or.inl fun ⟨u', w, hu', hw⟩ => by
        by_cases huu : u' = u
        · subst u'; rw [hu] at hu'; cases hu'; exact Or.inr ⟨u, C.plug (.bot ty), SymState.getAnon?_setAnon_self .., (srj_plug_pred_split hp C hns (hfold.symm ▸ hw)).resolve_left hnv⟩
        · exact Or.inr ⟨u', w, by simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hu', hw⟩,
      fun ℓ sn => hread_back (fun C₀ w hns₀ h0 => by cases C₀ <;> simp_all [SymValCtx.insideLoanShr, SymValCtx.plug]),
      fun ℓ sn ⟨h', hr'⟩ => by
        cases h' with
        | localHole y C' => exact Or.inl ⟨.localHole y C', hr'⟩
        | anonHole u' C' =>
          by_cases huu : u' = u
          · subst u'; simp only [SymHole.read?, hu] at hr'; rw [hfold] at hr'
            exact ((hdisj (fun C₀ w hns₀ h0 => by cases C₀ <;> simp_all [SymValCtx.insideLoanShr, SymValCtx.plug]) C C' hns).2 hr').imp_left
              fun ⟨C'', hb, _⟩ => ⟨.anonHole u C'', by simpa [SymHole.read?, SymState.getAnon?_setAnon_self] using hb⟩
          · exact Or.inl ⟨.anonHole u' C', by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hr'⟩,
      fun ℓ ty' => hread_back (fun C₀ w hns₀ h0 => by cases C₀ <;> simp_all [SymValCtx.insideLoanShr, SymValCtx.plug])⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_plug_valLoanMutCompat_pres {ℓ : LLBC.Loan} {τ₂ : SymTy} {v_old : SymVal} {ty : SymTy} :
    ∀ (C : SymValCtx), C.insideLoanShr = false → valLoanMutCompat ℓ τ₂ (C.plug v_old) = true → valLoanMutCompat ℓ τ₂ (C.plug (.bot ty)) = true
  | .hole, _, _ => by rw [SymValCtx.plug_hole, valLoanMutCompat.eq_def]
  | .loanShr _ _, hns, _ => by simp [SymValCtx.insideLoanShr] at hns
  | .box C, hns, h | .borrowMut _ C, hns, h => by rw [SymValCtx.plug, valLoanMutCompat.eq_def] at h ⊢; exact srj_plug_valLoanMutCompat_pres C (by simpa [SymValCtx.insideLoanShr] using hns) h
  | .tuple pre C post, hns, h | .variant _ _ _ pre C post, hns, h | .array _ pre C post, hns, h | .slice _ pre C post, hns, h => by
    rw [SymValCtx.plug, valLoanMutCompat.eq_def] at h ⊢
    suffices hl : ∀ p : List SymVal, valListLoanMutCompat ℓ τ₂ (p ++ C.plug v_old :: post) = true → valListLoanMutCompat ℓ τ₂ (p ++ C.plug (.bot ty) :: post) = true from hl pre h
    intro p; induction p with
    | nil => intro h0; rw [List.nil_append, valListLoanMutCompat.eq_def, Bool.and_eq_true] at h0 ⊢; exact ⟨srj_plug_valLoanMutCompat_pres C (by simpa [SymValCtx.insideLoanShr] using hns) h0.1, h0.2⟩
    | cons _ _ ih => intro h0; rw [List.cons_append, valListLoanMutCompat.eq_def, Bool.and_eq_true] at h0 ⊢; exact ⟨h0.1, ih h0.2⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem srj_getElem?_append_cons_ne {α : Type _} (xs ys : List α) (a b : α) {i : Nat} (hne : i ≠ xs.length) :
    (xs ++ a :: ys)[i]? = (xs ++ b :: ys)[i]? := by
  rcases Nat.lt_trichotomy i xs.length with hlt | heq | hgt
  · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · exact absurd heq hne
  · rw [List.getElem?_append_right (Nat.le_of_lt hgt), List.getElem?_append_right (Nat.le_of_lt hgt)]
    obtain ⟨k, _⟩ := Nat.exists_eq_add_of_lt hgt; rw [(show i - xs.length = k + 1 by omega), List.getElem?_cons_succ, List.getElem?_cons_succ]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem srj_list_getElem?_append_cons {α : Type _} (l₁ l₂ : List α) (x : α) (n : Nat)
    (hn : l₁.length = n) : (l₁ ++ x :: l₂)[n]? = some x := by
  subst hn; simp

def srjIsAtomicLeaf : SymVal → Bool
  | .boxDerefPtr _ _ | .symB _ _ => true
  | _ => false

private theorem srj_list_llbc_disjoint {pre post pre₂ post₂ : List SymVal} {C₁' C₂' : SymValCtx}
    {vs_pre vs_post : List LLBCVal} {v_mid : SymVal} {ty : SymTy} {repl' : LLBCVal → LLBCVal} {w_mid : LLBCVal}
    (hvp : vs_pre.length = pre.length)
    (ih : (∀ v_leaf, srjIsAtomicLeaf v_leaf = true → C₂'.extract? (C₁'.plug (.bot ty)) = some v_leaf → symValCtxLLBC? C₂' (repl' .bot) = symValCtxLLBC? C₂' w_mid) ∧
      (∀ inner p_heap inner_v, C₂'.extract? (C₁'.plug (.bot ty)) = some (.box inner) → symValCtxLLBC? C₂' w_mid = some (.box p_heap inner_v) → ∃ iv', symValCtxLLBC? C₂' (repl' .bot) = some (.box p_heap iv')))
    (hm : matchListAround? pre₂ (pre ++ C₁'.plug (.bot ty) :: post) post₂ = some v_mid) :
    (∀ v_leaf, srjIsAtomicLeaf v_leaf = true → C₂'.extract? v_mid = some v_leaf →
       (vs_pre ++ repl' .bot :: vs_post)[pre₂.length]?.bind (symValCtxLLBC? C₂') = (vs_pre ++ w_mid :: vs_post)[pre₂.length]?.bind (symValCtxLLBC? C₂')) ∧
    (∀ inner p_heap inner_v, C₂'.extract? v_mid = some (.box inner) →
       (vs_pre ++ w_mid :: vs_post)[pre₂.length]?.bind (symValCtxLLBC? C₂') = some (.box p_heap inner_v) →
       ∃ iv', (vs_pre ++ repl' .bot :: vs_post)[pre₂.length]?.bind (symValCtxLLBC? C₂') = some (.box p_heap iv')) := by
  refine ⟨fun v_leaf hl hex => ?_, fun inner p_heap inner_v hex hll => ?_⟩
  · by_cases heq : pre₂.length = pre.length
    · rw [matchListAround?_eq_some_iff] at hm; simp only [srj_list_getElem?_append_cons _ _ _ _ (hvp.trans heq.symm), Option.bind_some]
      exact ih.1 v_leaf hl (by rw [(List.cons.inj (List.append_inj hm heq.symm).2).1]; exact hex)
    · rw [srj_getElem?_append_cons_ne _ _ _ _ (hvp ▸ heq)]
  · by_cases heq : pre₂.length = pre.length
    · rw [matchListAround?_eq_some_iff] at hm; simp only [srj_list_getElem?_append_cons _ _ _ _ (hvp.trans heq.symm), Option.bind_some] at hll ⊢
      exact ih.2 inner p_heap inner_v (by rw [(List.cons.inj (List.append_inj hm heq.symm).2).1]; exact hex) hll
    · rw [srj_getElem?_append_cons_ne vs_pre vs_post (repl' .bot) w_mid (hvp ▸ heq)]; exact ⟨inner_v, hll⟩

theorem srj_symValCtxLLBC?_disjoint_repl (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) {ty : SymTy} :
    ∀ {C₁ : SymValCtx} {τ : SymTy} {v_llbc τ_sub v_sub : _} {repl : LLBCVal → LLBCVal} (C₂ : SymValCtx),
      OwnValCtxShape env L S C₁ τ v_llbc τ_sub v_sub repl → C₁.insideLoanShr = false →
      (∀ v_leaf, srjIsAtomicLeaf v_leaf = true → C₂.extract? (C₁.plug (.bot ty)) = some v_leaf → symValCtxLLBC? C₂ (repl .bot) = symValCtxLLBC? C₂ v_llbc) ∧
      (∀ inner p_heap inner_v, C₂.extract? (C₁.plug (.bot ty)) = some (.box inner) → symValCtxLLBC? C₂ v_llbc = some (.box p_heap inner_v) →
        ∃ inner_v', symValCtxLLBC? C₂ (repl .bot) = some (.box p_heap inner_v')) := by
  intro C₁ τ v_llbc τ_sub v_sub repl C₂ hsh hns
  induction hsh generalizing C₂ with
  | hole => exact ⟨fun _ hl hex => by cases C₂ <;> simp [SymValCtx.extract?] at hex; subst hex; simp [srjIsAtomicLeaf] at hl,
    fun _ _ _ hex => by cases C₂ <;> simp [SymValCtx.extract?] at hex⟩
  | loanShrUnpinned => simp [SymValCtx.insideLoanShr] at hns
  | pattern _ _ _ ih => exact ih C₂ hns
  | @box C₁' _ _ _ _ _ repl' _ ih =>
    cases C₂ with
    | hole => exact ⟨fun _ hl hex => by simp only [SymValCtx.plug, SymValCtx.extract?, Option.some.injEq] at hex; subst hex; simp [srjIsAtomicLeaf] at hl,
      fun _ p_heap _ _ hll => by simp only [symValCtxLLBC?, Option.some.injEq, LLBCVal.box.injEq] at hll; exact ⟨repl' .bot, by simp [symValCtxLLBC?, hll]⟩⟩
    | box C₂' => obtain ⟨h1, h2⟩ := ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns); exact ⟨fun vl hl hex => h1 vl hl (by simpa [SymValCtx.plug, SymValCtx.extract?] using hex), fun inner p_heap inner_v hex hll => h2 inner p_heap inner_v (by simpa [SymValCtx.plug, SymValCtx.extract?] using hex) hll⟩
    | _ => exact ⟨fun _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex, fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
  | borrowMut _ _ ih =>
    cases C₂ with
    | hole => exact ⟨fun _ hl hex => by simp only [SymValCtx.plug, SymValCtx.extract?, Option.some.injEq] at hex; subst hex; simp [srjIsAtomicLeaf] at hl,
      fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
    | borrowMut _ C₂' =>
      obtain ⟨h1, h2⟩ := ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns)
      refine ⟨fun vl hl hex => ?_, fun inner p_heap inner_v hex hll => ?_⟩
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex; split at hex <;> try cases hex
        simpa only [symValCtxLLBC?] using h1 vl hl hex
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex; split at hex <;> try cases hex
        simpa only [symValCtxLLBC?] using h2 inner p_heap inner_v hex (by simpa only [symValCtxLLBC?] using hll)
    | _ => exact ⟨fun _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex, fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
  | tuple _ _ hvp _ _ ih | struct _ _ _ hvp _ _ ih =>
    cases C₂ with
    | hole => exact ⟨fun _ hl hex => by simp only [SymValCtx.plug, SymValCtx.extract?, Option.some.injEq] at hex; subst hex; simp [srjIsAtomicLeaf] at hl,
      fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
    | tuple pre₂ C₂' _ =>
      refine ⟨fun vl hl hex => ?_, fun inner p_heap inner_v hex hll => ?_⟩
      · simp only [SymValCtx.plug, SymValCtx.extract?, Option.bind_eq_some_iff] at hex
        rcases hex with ⟨_, hm, hex'⟩
        exact (srj_list_llbc_disjoint hvp (ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns)) hm).1 vl hl hex'
      · simp only [SymValCtx.plug, SymValCtx.extract?, Option.bind_eq_some_iff] at hex
        rcases hex with ⟨_, hm, hex'⟩
        exact (srj_list_llbc_disjoint hvp (ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns)) hm).2 inner p_heap inner_v hex' hll
    | _ => exact ⟨fun _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex, fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
  | variant _ _ _ hvp _ _ ih =>
    cases C₂ with
    | hole => exact ⟨fun _ hl hex => by simp only [SymValCtx.plug, SymValCtx.extract?, Option.some.injEq] at hex; subst hex; simp [srjIsAtomicLeaf] at hl,
      fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
    | variant _ _ d₂ pre₂ C₂' _ =>
      refine ⟨fun vl hl hex => ?_, fun inner p_heap inner_v hex hll => ?_⟩
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex; split at hex <;> try cases hex
        rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨_, rfl⟩
        simp only [Option.bind_eq_some_iff] at hex; rcases hex with ⟨_, hm, hex'⟩
        simp only [symValCtxLLBC?, beq_self_eq_true, ↓reduceIte]
        exact (srj_list_llbc_disjoint hvp (ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns)) hm).1 vl hl hex'
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex; split at hex <;> try cases hex
        rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨_, rfl⟩
        simp only [Option.bind_eq_some_iff] at hex; rcases hex with ⟨_, hm, hex'⟩
        simp only [symValCtxLLBC?, beq_self_eq_true, ↓reduceIte] at hll ⊢
        exact (srj_list_llbc_disjoint hvp (ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns)) hm).2 inner p_heap inner_v hex' hll
    | _ => exact ⟨fun _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex, fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
  | array hvp _ _ ih =>
    cases C₂ with
    | hole => exact ⟨fun _ hl hex => by simp only [SymValCtx.plug, SymValCtx.extract?, Option.some.injEq] at hex; subst hex; simp [srjIsAtomicLeaf] at hl,
      fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
    | array _ pre₂ C₂' _ =>
      refine ⟨fun vl hl hex => ?_, fun inner p_heap inner_v hex hll => ?_⟩
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex; split at hex <;> try cases hex
        simp only [Option.bind_eq_some_iff] at hex; rcases hex with ⟨_, hm, hex'⟩
        exact (srj_list_llbc_disjoint hvp (ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns)) hm).1 vl hl hex'
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex; split at hex <;> try cases hex
        simp only [Option.bind_eq_some_iff] at hex; rcases hex with ⟨_, hm, hex'⟩
        exact (srj_list_llbc_disjoint hvp (ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns)) hm).2 inner p_heap inner_v hex' hll
    | _ => exact ⟨fun _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex, fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
  | slice hvp _ _ ih =>
    cases C₂ with
    | hole => exact ⟨fun _ hl hex => by simp only [SymValCtx.plug, SymValCtx.extract?, Option.some.injEq] at hex; subst hex; simp [srjIsAtomicLeaf] at hl,
      fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
    | slice _ pre₂ C₂' _ =>
      refine ⟨fun vl hl hex => ?_, fun inner p_heap inner_v hex hll => ?_⟩
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex; split at hex <;> try cases hex
        simp only [Option.bind_eq_some_iff] at hex; rcases hex with ⟨_, hm, hex'⟩
        exact (srj_list_llbc_disjoint hvp (ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns)) hm).1 vl hl hex'
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex; split at hex <;> try cases hex
        simp only [Option.bind_eq_some_iff] at hex; rcases hex with ⟨_, hm, hex'⟩
        exact (srj_list_llbc_disjoint hvp (ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns)) hm).2 inner p_heap inner_v hex' hll
    | _ => exact ⟨fun _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex, fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩

theorem srj_symValCtxLLBC?_disjoint_repl_anon (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) {ty : SymTy} :
    ∀ {C₁ : SymValCtx} {τ : SymTy} {v_llbc τ_sub v_sub : _} {repl : LLBCVal → LLBCVal} (C₂ : SymValCtx),
      SrjAnonCtxShape env L S C₁ τ v_llbc τ_sub v_sub repl → C₁.insideLoanShr = false →
      (∀ v_leaf, srjIsAtomicLeaf v_leaf = true → C₂.extract? (C₁.plug (.bot ty)) = some v_leaf → symValCtxLLBC? C₂ (repl .bot) = symValCtxLLBC? C₂ v_llbc) ∧
      (∀ inner p_heap inner_v, C₂.extract? (C₁.plug (.bot ty)) = some (.box inner) → symValCtxLLBC? C₂ v_llbc = some (.box p_heap inner_v) →
        ∃ inner_v', symValCtxLLBC? C₂ (repl .bot) = some (.box p_heap inner_v')) := by
  intro C₁ τ v_llbc τ_sub v_sub repl C₂ hsh hns
  induction hsh generalizing C₂ with
  | ofShape h0 => exact srj_symValCtxLLBC?_disjoint_repl env L S C₂ h0 hns
  | pattern _ _ _ ih => exact ih C₂ hns
  | @box C₁' _ _ _ _ _ repl' _ ih =>
    cases C₂ with
    | hole => exact ⟨fun _ hl hex => by simp only [SymValCtx.plug, SymValCtx.extract?, Option.some.injEq] at hex; subst hex; simp [srjIsAtomicLeaf] at hl,
      fun _ p_heap _ _ hll => by simp only [symValCtxLLBC?, Option.some.injEq, LLBCVal.box.injEq] at hll; exact ⟨repl' .bot, by simp [symValCtxLLBC?, hll]⟩⟩
    | box C₂' => obtain ⟨h1, h2⟩ := ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns); exact ⟨fun vl hl hex => h1 vl hl (by simpa [SymValCtx.plug, SymValCtx.extract?] using hex), fun inner p_heap inner_v hex hll => h2 inner p_heap inner_v (by simpa [SymValCtx.plug, SymValCtx.extract?] using hex) hll⟩
    | _ => exact ⟨fun _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex, fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
  | tuple _ _ hvp _ _ ih | struct _ _ _ hvp _ _ ih =>
    cases C₂ with
    | hole => exact ⟨fun _ hl hex => by simp only [SymValCtx.plug, SymValCtx.extract?, Option.some.injEq] at hex; subst hex; simp [srjIsAtomicLeaf] at hl,
      fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
    | tuple pre₂ C₂' _ =>
      refine ⟨fun vl hl hex => ?_, fun inner p_heap inner_v hex hll => ?_⟩
      · simp only [SymValCtx.plug, SymValCtx.extract?, Option.bind_eq_some_iff] at hex
        rcases hex with ⟨_, hm, hex'⟩
        exact (srj_list_llbc_disjoint hvp (ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns)) hm).1 vl hl hex'
      · simp only [SymValCtx.plug, SymValCtx.extract?, Option.bind_eq_some_iff] at hex
        rcases hex with ⟨_, hm, hex'⟩
        exact (srj_list_llbc_disjoint hvp (ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns)) hm).2 inner p_heap inner_v hex' hll
    | _ => exact ⟨fun _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex, fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
  | variant _ _ _ hvp _ _ ih =>
    cases C₂ with
    | hole => exact ⟨fun _ hl hex => by simp only [SymValCtx.plug, SymValCtx.extract?, Option.some.injEq] at hex; subst hex; simp [srjIsAtomicLeaf] at hl,
      fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
    | variant _ _ d₂ pre₂ C₂' _ =>
      refine ⟨fun vl hl hex => ?_, fun inner p_heap inner_v hex hll => ?_⟩
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex; split at hex <;> try cases hex
        rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨_, rfl⟩
        simp only [Option.bind_eq_some_iff] at hex; rcases hex with ⟨_, hm, hex'⟩
        simp only [symValCtxLLBC?, beq_self_eq_true, ↓reduceIte]
        exact (srj_list_llbc_disjoint hvp (ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns)) hm).1 vl hl hex'
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex; split at hex <;> try cases hex
        rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨_, rfl⟩
        simp only [Option.bind_eq_some_iff] at hex; rcases hex with ⟨_, hm, hex'⟩
        simp only [symValCtxLLBC?, beq_self_eq_true, ↓reduceIte] at hll ⊢
        exact (srj_list_llbc_disjoint hvp (ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns)) hm).2 inner p_heap inner_v hex' hll
    | _ => exact ⟨fun _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex, fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
  | array hvp _ _ ih =>
    cases C₂ with
    | hole => exact ⟨fun _ hl hex => by simp only [SymValCtx.plug, SymValCtx.extract?, Option.some.injEq] at hex; subst hex; simp [srjIsAtomicLeaf] at hl,
      fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
    | array _ pre₂ C₂' _ =>
      refine ⟨fun vl hl hex => ?_, fun inner p_heap inner_v hex hll => ?_⟩
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex; split at hex <;> try cases hex
        simp only [Option.bind_eq_some_iff] at hex; rcases hex with ⟨_, hm, hex'⟩
        exact (srj_list_llbc_disjoint hvp (ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns)) hm).1 vl hl hex'
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex; split at hex <;> try cases hex
        simp only [Option.bind_eq_some_iff] at hex; rcases hex with ⟨_, hm, hex'⟩
        exact (srj_list_llbc_disjoint hvp (ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns)) hm).2 inner p_heap inner_v hex' hll
    | _ => exact ⟨fun _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex, fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
  | slice hvp _ _ ih =>
    cases C₂ with
    | hole => exact ⟨fun _ hl hex => by simp only [SymValCtx.plug, SymValCtx.extract?, Option.some.injEq] at hex; subst hex; simp [srjIsAtomicLeaf] at hl,
      fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
    | slice _ pre₂ C₂' _ =>
      refine ⟨fun vl hl hex => ?_, fun inner p_heap inner_v hex hll => ?_⟩
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex; split at hex <;> try cases hex
        simp only [Option.bind_eq_some_iff] at hex; rcases hex with ⟨_, hm, hex'⟩
        exact (srj_list_llbc_disjoint hvp (ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns)) hm).1 vl hl hex'
      · simp only [SymValCtx.plug, SymValCtx.extract?] at hex; split at hex <;> try cases hex
        simp only [Option.bind_eq_some_iff] at hex; rcases hex with ⟨_, hm, hex'⟩
        exact (srj_list_llbc_disjoint hvp (ih C₂' (by simpa [SymValCtx.insideLoanShr] using hns)) hm).2 inner p_heap inner_v hex' hll
    | _ => exact ⟨fun _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex, fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
  | sliceAtArray =>
    cases C₂ with
    | hole => exact ⟨fun _ hl hex => by simp only [SymValCtx.plug, SymValCtx.extract?, Option.some.injEq] at hex; subst hex; simp [srjIsAtomicLeaf] at hl,
      fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩
    | slice _ _ _ _ => exact ⟨fun _ _ _ => rfl, fun _ _ _ _ hll => by simp [symValCtxLLBC?] at hll⟩
    | _ => exact ⟨fun _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex, fun _ _ _ hex => by simp [SymValCtx.plug, SymValCtx.extract?] at hex⟩

theorem srj_leaf_monos_of_sub_P {ext : ExtSigEnv} {Ω Ω' : SymState} {ty : SymTy}
    (hstat : Ω'.staticLoans = Ω.staticLoans) (habs : Ω'.abs = Ω.abs)
    (hsub_P : ∀ {P : SymVal → Prop}, (¬ P (.bot ty)) → PlugLeafPred P →
      ((∃ x w, Ω'.getLocal? x = some (.live w) ∧ P w) ∨ (∃ u w, Ω'.getAnon? u = some w ∧ P w)) →
      ((∃ x w, Ω.getLocal? x = some (.live w) ∧ P w) ∨ (∃ u w, Ω.getAnon? u = some w ∧ P w))) :
    (∀ σ τ, SymStateContainsEnvSymTy Ω' σ τ → SymStateContainsEnvSymTy Ω σ τ) ∧
    (∀ σ τ, SymStateContainsEnvSymBTy Ω' σ τ → SymStateContainsEnvSymBTy Ω σ τ) ∧
    (∀ ℓ, ((∃ x v, Ω'.getLocal? x = some (.live v) ∧ symValContainsBorrowShrLeaf ℓ v) ∨ (∃ u v, Ω'.getAnon? u = some v ∧ symValContainsBorrowShrLeaf ℓ v)) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrLeaf ℓ v) ∨ (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrLeaf ℓ v)) ∧
    (∀ ℓ ty_b, ((∃ x v, Ω'.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨ (∃ u v, Ω'.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v)) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨ (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v)) ∧
    (∀ ℓ ty_b, ((∃ x v, Ω'.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ ty_b v) ∨ (∃ u v, Ω'.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ ty_b v)) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ ty_b v) ∨ (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ ty_b v)) ∧
    (∀ σ τ, SymStateHasSymBTy Ω' σ τ → SymStateHasSymBTy Ω σ τ) ∧
    (∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ) ∧
    (∀ s ∈ Ω'.allSyms, s ∈ Ω.allSyms) ∧
    (∀ ℓ ty', hasLoanMutAt Ω' ℓ ty' → hasLoanMutAt Ω ℓ ty') ∧
    (∀ ℓ ∈ Ω'.allLoans, ℓ ∈ Ω.allLoans) ∧
    (∀ ℓ, ExtMutInState ext Ω' ℓ → ExtMutInState ext Ω ℓ) ∧
    (∀ ℓ, ((∃ x v, Ω'.getLocal? x = some (.live v) ∧ (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true)) ∨
        (∃ u v, Ω'.getAnon? u = some v ∧ (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true))) →
      ((∃ x v, Ω.getLocal? x = some (.live v) ∧ (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true)) ∨
        (∃ u v, Ω.getAnon? u = some v ∧ (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true)))) := by
  have hsub_bool := fun (f : SymVal → Bool) (h0 : f (.bot ty) = false) (hb : ∀ w, f (.box w) = f w) (hbm : ∀ ℓ w, f (.borrowMut ℓ w) = f w)
      (hcol : ∀ fs, (f (.tuple fs) = fs.attach.any fun ⟨g, _⟩ => f g) ∧ (∀ t i d, f (.variant t i d fs) = fs.attach.any fun ⟨g, _⟩ => f g) ∧
        (∀ e, f (.array e fs) = fs.attach.any fun ⟨g, _⟩ => f g) ∧ (∀ e, f (.slice e fs) = fs.attach.any fun ⟨g, _⟩ => f g)) =>
    hsub_P (P := fun w => f w = true) (by simp [h0]) (PlugLeafPred.of_bool f hb hbm hcol)
  have h3_elim : ∀ {P : SymVal → Prop} {Q : Prop},
      ((∃ x w, Ω'.getLocal? x = some (.live w) ∧ P w) ∨ (∃ u w, Ω'.getAnon? u = some w ∧ P w) →
       (∃ x w, Ω.getLocal? x = some (.live w) ∧ P w) ∨ (∃ u w, Ω.getAnon? u = some w ∧ P w)) →
      ((∃ x w, Ω'.getLocal? x = some (.live w) ∧ P w) ∨ (∃ u w, Ω'.getAnon? u = some w ∧ P w) ∨ Q) →
      ((∃ x w, Ω.getLocal? x = some (.live w) ∧ P w) ∨ (∃ u w, Ω.getAnon? u = some w ∧ P w) ∨ Q) := fun hp hc =>
    hc.elim (fun h1 => (hp (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl)) (fun hc => hc.elim (fun h2 => (hp (Or.inr h2)).elim Or.inl (Or.inr ∘ Or.inl)) (fun h3 => Or.inr (Or.inr h3)))
  have hsym_sub : ∀ σ τ, SymStateContainsEnvSymTy Ω' σ τ → SymStateContainsEnvSymTy Ω σ τ := fun σ τ hc =>
    h3_elim (hsub_P (fun h => by cases h) ⟨fun _ h => by cases h with | box h => exact h, fun _ => .box, fun _ _ h => Or.inl (by cases h with | borrowMut h => exact h), fun _ _ => .borrowMut,
      fun _ h => by cases h with | tuple hm h => exact ⟨_, hm, h⟩, fun _ _ => .tuple, fun _ _ _ _ h => by cases h with | variant hm h => exact ⟨_, hm, h⟩, fun _ _ _ _ _ => .variant,
      fun _ _ h => by cases h with | array hm h => exact ⟨_, hm, h⟩, fun _ _ _ => .array, fun _ _ h => by cases h with | slice hm h => exact ⟨_, hm, h⟩, fun _ _ _ => .slice⟩)
      (hc.imp_right (Or.imp_right (habs ▸ ·)))
  have hsymb_pred : ∀ σ τ, PlugLeafPred (symValContainsSymBTy σ τ) := fun _ _ =>
    ⟨fun _ h => by cases h with | box h => exact h, fun _ => .box, fun _ _ h => Or.inl (by cases h with | borrowMut h => exact h), fun _ _ => .borrowMut,
      fun _ h => by cases h with | tuple hm h => exact ⟨_, hm, h⟩, fun _ _ => .tuple, fun _ _ _ _ h => by cases h with | variant hm h => exact ⟨_, hm, h⟩, fun _ _ _ _ _ => .variant,
      fun _ _ h => by cases h with | array hm h => exact ⟨_, hm, h⟩, fun _ _ _ => .array, fun _ _ h => by cases h with | slice hm h => exact ⟨_, hm, h⟩, fun _ _ _ => .slice⟩
  have hsymb_sub : ∀ σ τ, SymStateContainsEnvSymBTy Ω' σ τ → SymStateContainsEnvSymBTy Ω σ τ := fun σ τ hc =>
    h3_elim (hsub_P (fun h => by cases h) (hsymb_pred σ τ)) (hc.imp_right (Or.imp_right (habs ▸ ·)))
  refine ⟨hsym_sub, hsymb_sub,
    fun ℓ => hsub_P (fun h => by cases h) (.borrowShrLeaf ℓ),
    fun ℓ ty_b => hsub_P (fun h => by cases h) (.borrowShrTy ℓ ty_b),
    fun ℓ ty_b => hsub_P (fun h => by cases h) (.borrowResTy ℓ ty_b),
    fun σ τ hc => h3_elim (hsub_P (fun h => by cases h) (hsymb_pred σ τ)) (hc.imp_right (Or.imp_right (habs ▸ ·))),
    fun σ hc => h3_elim (hsub_bool (·.containsSymB σ) (by simp [SymVal.containsSymB]) (fun _ => by simp [SymVal.containsSymB]) (fun _ _ => by simp [SymVal.containsSymB])
      (fun _ => ⟨by simp [SymVal.containsSymB], fun _ _ _ => by simp [SymVal.containsSymB], fun _ => by simp [SymVal.containsSymB], fun _ => by simp [SymVal.containsSymB]⟩))
      (hc.imp_right (Or.imp_right (habs ▸ ·))),
    fun s hs => by
      rw [mem_allSyms_iff_containsSym] at hs ⊢
      exact h3_elim (hsub_bool (·.containsSym s) (by simp [SymVal.containsSym]) (fun _ => by simp [SymVal.containsSym]) (fun _ _ => by simp [SymVal.containsSym])
        (fun _ => ⟨by simp [SymVal.containsSym], fun _ _ _ => by simp [SymVal.containsSym], fun _ => by simp [SymVal.containsSym], fun _ => by simp [SymVal.containsSym]⟩))
        (hs.imp_right (Or.imp_right (habs ▸ ·))),
    fun ℓ ty' hc => h3_elim (hsub_P (P := SymValHasLoanMutAt ℓ ty') (fun h => by cases h) ⟨fun _ h => by cases h with | box h => exact h, fun _ => .box,
        fun _ _ h => Or.inl (by cases h with | borrowMut h => exact h), fun _ _ => .borrowMut, fun _ h => by cases h with | tuple hm h => exact ⟨_, hm, h⟩, fun _ _ => .tuple,
        fun _ _ _ _ h => by cases h with | variant hm h => exact ⟨_, hm, h⟩, fun _ _ _ _ _ => .variant, fun _ _ h => by cases h with | array hm h => exact ⟨_, hm, h⟩, fun _ _ _ => .array,
        fun _ _ h => by cases h with | slice hm h => exact ⟨_, hm, h⟩, fun _ _ _ => .slice⟩) (hc.imp_right (Or.imp_right (habs ▸ ·))),
    fun ℓ hℓ => by
      rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
      have hl_p := hsub_P (P := fun w => w.containsLoan ℓ = true) (by simp [SymVal.containsLoan])
        (.of_col _ (fun _ => by simp [SymVal.containsLoan])
          (fun _ _ h => by simp only [SymVal.containsLoan, Bool.or_eq_true, beq_iff_eq] at h; exact h.elim (fun he => Or.inr fun _ => by simp [SymVal.containsLoan, he]) Or.inl)
          (fun _ _ h => by simp [SymVal.containsLoan, h]) (fun _ => by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, exists_prop])
          (fun _ _ _ _ => by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, exists_prop])
          (fun _ _ => by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, exists_prop])
          (fun _ _ => by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, exists_prop]))
      rcases hℓ with h1 | h2 | h3 | h4
      · exact (hl_p (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl)
      · exact (hl_p (Or.inr h2)).elim Or.inl (Or.inr ∘ Or.inl)
      · exact Or.inr (Or.inr (Or.inl (by simpa only [SymState.getStaticLoan?, hstat] using h3)))
      · exact Or.inr (Or.inr (Or.inr (habs ▸ h4))),
    fun ℓ ⟨hex, hbm⟩ => by
      refine ⟨hex, ?_⟩
      have hbm_p := hsub_P (P := fun w => w.containsBorrowMut ℓ = true) (by simp [SymVal.containsBorrowMut])
        (.of_col _ (fun _ => by simp [SymVal.containsBorrowMut])
          (fun _ _ h => by simp only [SymVal.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at h; exact h.elim (fun he => Or.inr fun _ => by simp [SymVal.containsBorrowMut, he]) Or.inl)
          (fun _ _ h => by simp [SymVal.containsBorrowMut, h]) (fun _ => by simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, exists_prop])
          (fun _ _ _ _ => by simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, exists_prop])
          (fun _ _ => by simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, exists_prop])
          (fun _ _ => by simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, exists_prop]))
      rcases hbm with h1 | h2 | h3
      · exact (hbm_p (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl)
      · exact (hbm_p (Or.inr h2)).elim Or.inl (Or.inr ∘ Or.inl)
      · exact Or.inr (Or.inr (habs ▸ h3)),
    fun ℓ =>
      have h_or : ∀ fs : List SymVal, (SymVal.containsLoanShr ℓ (.tuple fs) = true ∨ SymVal.containsBorrowShrRes ℓ (.tuple fs) = true) ↔ ∃ f ∈ fs, f.containsLoanShr ℓ = true ∨ f.containsBorrowShrRes ℓ = true := fun fs => by
        simp only [SymVal.containsLoanShr, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨fun h => h.elim (fun ⟨g, hg, h0⟩ => ⟨g, hg, Or.inl h0⟩) (fun ⟨g, hg, h0⟩ => ⟨g, hg, Or.inr h0⟩), fun ⟨g, hg, h0⟩ => h0.elim (fun h => Or.inl ⟨g, hg, h⟩) (fun h => Or.inr ⟨g, hg, h⟩)⟩
      hsub_P (P := fun w => w.containsLoanShr ℓ = true ∨ w.containsBorrowShrRes ℓ = true) (by simp [SymVal.containsLoanShr, SymVal.containsBorrowShrRes])
        (.of_col _ (fun _ => by simp [SymVal.containsLoanShr, SymVal.containsBorrowShrRes])
          (fun _ _ h => Or.inl (by simpa [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using h)) (fun _ _ h => by simpa [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using h)
          h_or (fun _ _ _ fs => by simpa [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using h_or fs) (fun _ fs => by simpa [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using h_or fs) (fun _ fs => by simpa [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using h_or fs))⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_valLoanMutCompat_plug {ℓ : LLBC.Loan} {τ₂ : SymTy} :
    ∀ (C₀ : SymValCtx) (w₀ : SymVal), valLoanMutCompat ℓ τ₂ (C₀.plug w₀) = true → valLoanMutCompat ℓ τ₂ w₀ = true
  | .hole, _, h => h
  | .box C, w₀, h | .borrowMut _ C, w₀, h | .loanShr _ C, w₀, h => by
    rw [SymValCtx.plug, valLoanMutCompat.eq_def] at h; exact srj_valLoanMutCompat_plug C w₀ h
  | .tuple pre C post, w₀, h | .variant _ _ _ pre C post, w₀, h | .array _ pre C post, w₀, h | .slice _ pre C post, w₀, h => by
    rw [SymValCtx.plug, valLoanMutCompat.eq_def] at h
    have aux : ∀ p : List SymVal, valListLoanMutCompat ℓ τ₂ (p ++ C.plug w₀ :: post) = true → valLoanMutCompat ℓ τ₂ (C.plug w₀) = true := fun p => by
      induction p with
      | nil => intro hx; rw [List.nil_append, valListLoanMutCompat.eq_def, Bool.and_eq_true] at hx; exact hx.1
      | cons _ _ ihp => intro hx; rw [List.cons_append, valListLoanMutCompat.eq_def, Bool.and_eq_true] at hx; exact ihp hx.2
    exact srj_valLoanMutCompat_plug C w₀ (aux pre h)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_extTreeMap_erase_cons_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v : β} (hm : m[k]? = some v) :
    m.toList.Perm ((k, v) :: (m.erase k).toList) := by
  have hnd1 := cntExtTreeMap_toList_nodup m
  have hnd_er := cntExtTreeMap_toList_nodup (m.erase k)
  have hnotin : (k, v) ∉ (m.erase k).toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]; simp
  have hnd2 : ((k, v) :: (m.erase k).toList).Nodup := List.nodup_cons.mpr ⟨hnotin, hnd_er⟩
  apply cntPerm_of_nodup_iff hnd1 hnd2
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_cons,
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro hk'
    by_cases heq : k' = k
    · subst heq; rw [hm] at hk'; cases hk'; exact Or.inl rfl
    · exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm heq, hk'])
  · rintro (heq | hmem)
    · cases heq; exact hm
    · split at hmem <;> first | cases hmem | exact hmem

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_extTreeMap_insert_none_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} (v : β) (hnone : m[k]? = none) :
    (m.insert k v).toList.Perm ((k, v) :: m.toList) := by
  have hnd1 := cntExtTreeMap_toList_nodup (m.insert k v)
  have hnd_m := cntExtTreeMap_toList_nodup m
  have hnotin : (k, v) ∉ m.toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, hnone]; intro h; cases h
  have hnd2 : ((k, v) :: m.toList).Nodup := List.nodup_cons.mpr ⟨hnotin, hnd_m⟩
  apply cntPerm_of_nodup_iff hnd1 hnd2
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
    List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
  constructor
  · intro hk'
    by_cases heq : k = k'
    · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq] at hk'
      subst hk'; exact Or.inl rfl
    · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      simp only [hc, ↓reduceIte] at hk'; exact Or.inr hk'
  · rintro (heq | hmem)
    · cases heq; simp [Std.ReflCmp.compare_self]
    · by_cases heq : k = k'
      · subst heq; rw [hnone] at hmem; cases hmem
      · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
        simp only [hc, ↓reduceIte]; exact hmem

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_extTreeMap_insert_some_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v_old : β} (v_new : β) (_hsome : m[k]? = some v_old) :
    (m.insert k v_new).toList.Perm ((k, v_new) :: (m.erase k).toList) := by
  have hnd1 := cntExtTreeMap_toList_nodup (m.insert k v_new)
  have hnd_er := cntExtTreeMap_toList_nodup (m.erase k)
  have hnotin : (k, v_new) ∉ (m.erase k).toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]; simp
  have hnd2 : ((k, v_new) :: (m.erase k).toList).Nodup := List.nodup_cons.mpr ⟨hnotin, hnd_er⟩
  apply cntPerm_of_nodup_iff hnd1 hnd2
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
    List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro hk'
    by_cases heq : k = k'
    · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq] at hk'
      subst hk'; exact Or.inl rfl
    · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      simp only [hc, ↓reduceIte] at hk'
      exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, heq, hk'])
  · rintro (heq | hmem)
    · cases heq; simp [Std.ReflCmp.compare_self]
    · by_cases heq : k = k'
      · subst heq; simp at hmem
      · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
        simp only [hc, ↓reduceIte]
        simp only [Std.LawfulEqCmp.compare_eq_iff_eq, heq, ↓reduceIte] at hmem
        exact hmem

/-- Anon-slot `AnonMutPayloads` update helper for overwriting `u` (`Ω.getAnon? u = some v_old`)
    to `v_new` (`Ω' = Ω.setAnon u v_new`), without requiring `v_old.containsLoanShr ℓ = false`. -/
theorem srj_anonMutPayloads_update_slot
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (anonApp? : LLBC.Unnamed → Option TyApp)
    {Ω Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {u : LLBC.Unnamed} {v_old v_new : SymVal}
    {llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal}
    (hu : Ω.getAnon? u = some v_old)
    (hΩ' : Ω' = Ω.setAnon u v_new)
    (hll_ne : ∀ w, w ≠ u → llbcAnon' w = llbcAnon w)
    (hstat : Ω'.staticLoans = Ω.staticLoans)
    (hfind_tr : ∀ ℓ t_loan snap, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω = some (.loanShr ℓ snap) →
      ∃ t_loan', findLoanShr? Ω' ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧
        t_loan'.read? Ω' = some (.loanShr ℓ snap))
    (hslot_u : AnonMutSlot sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
        anonTy? placePin Ω env_exec anonApp? u v_old (llbcAnon u) ⊢@{IProp GF}
      AnonMutSlot sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
        anonTy? placePin Ω' env_exec anonApp? u v_new (llbcAnon' u)) :
    AnonMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
        anonTy? placePin Ω env_exec anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
        anonTy? placePin Ω' env_exec anonApp? llbcAnon' := by
  subst hΩ'
  have hev : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w τ_in a_in →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.setAnon u v_new) env_exec.vals w τ_in a_in :=
    fun _ _ _ h => srj_evalSymVal_mono_findLoanShr? hstat hfind_tr h
  have hperm_old := srj_extTreeMap_erase_cons_perm Ω.anons hu
  have hperm_new := srj_extTreeMap_insert_some_perm Ω.anons v_new hu
  let Φ_old : LLBC.Unnamed × SymVal → IProp GF := fun p =>
    AnonMutSlot sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
      anonTy? placePin Ω env_exec anonApp? p.1 p.2 (llbcAnon p.1)
  let Φ_new : LLBC.Unnamed × SymVal → IProp GF := fun p =>
    AnonMutSlot sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
      anonTy? placePin (Ω.setAnon u v_new) env_exec anonApp? p.1 p.2 (llbcAnon' p.1)
  change ([∗list] p ∈ Ω.anons.toList, Φ_old p) ⊢ ([∗list] p ∈ (Ω.anons.insert u v_new).toList, Φ_new p)
  iintro Hbag
  icases (BigSepL.bigSepL_perm (Φ := Φ_old) hperm_old).1 $$ Hbag with Hbag'
  icases (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ p => Φ_old p)).1 $$ Hbag' with ⟨Hu, Hrest⟩
  iapply (BigSepL.bigSepL_perm (Φ := Φ_new) hperm_new).2
  iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ p => Φ_new p)).2
  isplitl [Hu]; · { dsimp only [Φ_old, Φ_new]; iapply hslot_u; iexact Hu }
  iapply (BigSepL.bigSepL_mono (Φ := fun _ p => Φ_old p) (Ψ := fun _ p => Φ_new p) fun {_} {p} hm => by
    rcases p with ⟨w, vw⟩; dsimp only [Φ_old, Φ_new]
    have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
    rw [Std.ExtTreeMap.getElem?_erase] at hm'
    have hne : w ≠ u := fun h => by subst h; simp at hm'
    rw [hll_ne w hne]
    unfold AnonMutSlot; cases anonTy? w <;> cases anonApp? w <;> try exact .rfl
    exact AnonValMutPayloads_congr_eval sc.env sc.ctx sc.bridge γt U sc.opaqueAdts sc.sglobSig _ (llbcAnon w)
      (fun _ _ => rfl) (fun _ _ _ => .rfl) hev (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl))
  iexact Hrest

/-- Anon-slot `AnonMutPayloads` update helper for `moveToAnon`: preserves existing slots (updating
    `u₀` when `.anonHole u₀ C`) and inserts fresh `u ↦ v` with `AnonMutSlot ... u`. -/
theorem srj_anonMutPayloads_moveToAnon
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (anonTy? anonTy?' : LLBC.Unnamed → Option SymTy)
    (placePin : BackSlotKey → List MrPlace)
    (anonApp? anonApp?' : LLBC.Unnamed → Option TyApp)
    {Ω Ω₁ Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {h : SymHole} {u : LLBC.Unnamed} {v : SymVal} {ty : SymTy}
    {llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal}
    (hfresh : Ω.AnonFresh u)
    (hwrite : h.write? Ω (.bot ty) = some Ω₁)
    (hΩ' : Ω' = Ω₁.setAnon u v)
    (hτ_ne : ∀ w, w ≠ u → anonTy?' w = anonTy? w)
    (happ_ne : ∀ w, w ≠ u → anonApp?' w = anonApp? w)
    (hll_other : ∀ w, w ≠ u → (∀ u₀ C, h = .anonHole u₀ C → w ≠ u₀) → llbcAnon' w = llbcAnon w)
    (hstat : Ω'.staticLoans = Ω.staticLoans)
    (hfind_tr : ∀ ℓ t_loan snap, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω = some (.loanShr ℓ snap) →
      ∃ t_loan', findLoanShr? Ω' ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧
        t_loan'.read? Ω' = some (.loanShr ℓ snap))
    (hslot_u₀ : ∀ u₀ C v_old, h = .anonHole u₀ C → Ω.getAnon? u₀ = some v_old →
      AnonMutSlot sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
          anonTy? placePin Ω env_exec anonApp? u₀ v_old (llbcAnon u₀) ⊢@{IProp GF}
        AnonMutSlot sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
          anonTy?' placePin Ω' env_exec anonApp?' u₀ (C.plug (.bot ty)) (llbcAnon' u₀)) :
    AnonMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
        anonTy? placePin Ω env_exec anonApp? llbcAnon ∗
      AnonMutSlot sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
        anonTy?' placePin Ω' env_exec anonApp?' u v (llbcAnon' u) ⊢@{IProp GF}
      AnonMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
        anonTy?' placePin Ω' env_exec anonApp?' llbcAnon' := by
  subst hΩ'
  have hev : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w τ_in a_in →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω₁.setAnon u v) env_exec.vals w τ_in a_in :=
    fun _ _ _ h => srj_evalSymVal_mono_findLoanShr? hstat hfind_tr h
  cases h with
  | localHole x C =>
    have han₁ : Ω₁.anons = Ω.anons := by
      simp only [SymHole.write?] at hwrite
      cases hx : Ω.getLocal? x <;> simp [hx] at hwrite
      cases ‹LocalSlot› <;> simp at hwrite
      rcases hwrite with ⟨_, rfl⟩; rfl
    let Φ_old : LLBC.Unnamed × SymVal → IProp GF := fun p =>
      AnonMutSlot sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
        anonTy? placePin Ω env_exec anonApp? p.1 p.2 (llbcAnon p.1)
    let Φ_new : LLBC.Unnamed × SymVal → IProp GF := fun p =>
      AnonMutSlot sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
        anonTy?' placePin (Ω₁.setAnon u v) env_exec anonApp?' p.1 p.2 (llbcAnon' p.1)
    have hnone_u : Ω.anons[u]? = none := hfresh
    have hperm_ins := srj_extTreeMap_insert_none_perm Ω.anons v hnone_u
    unfold AnonMutPayloads
    have han_set : (Ω₁.setAnon u v).anons = Ω.anons.insert u v := by
      change Ω₁.anons.insert u v = Ω.anons.insert u v; rw [han₁]
    rw [han_set]
    iintro ⟨Hbag, Hu⟩
    iapply (BigSepL.bigSepL_perm (Φ := Φ_new) hperm_ins).2
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ p => Φ_new p)).2
    isplitl [Hu]; · iexact Hu
    iapply (BigSepL.bigSepL_mono (Φ := fun _ p => Φ_old p) (Ψ := fun _ p => Φ_new p) fun {_} {p} hm => by
      rcases p with ⟨w, vw⟩; dsimp only [Φ_old, Φ_new]
      have hw_get := (Ω.getAnon?_eq_some_iff_mem_toList w vw).mpr (List.mem_of_getElem? hm)
      have hne : w ≠ u := fun he => by subst he; rw [hfresh] at hw_get; cases hw_get
      rw [hll_other w hne (fun _ _ h0 => by cases h0)]
      unfold AnonMutSlot; rw [hτ_ne w hne, happ_ne w hne]
      cases anonTy? w <;> cases anonApp? w <;> try exact .rfl
      exact AnonValMutPayloads_congr_eval sc.env sc.ctx sc.bridge γt U sc.opaqueAdts sc.sglobSig _ (llbcAnon w)
        (fun _ _ => rfl) (fun _ _ _ => .rfl) hev (fun _ _ _ => rfl) (fun _ _ _ _ h0 => h0) (fun _ _ _ _ => .rfl))
    iexact Hbag
  | anonHole u₀ C =>
    simp only [SymHole.write?] at hwrite
    cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hwrite; rename_i v_old
    rcases hwrite with ⟨hex, rfl⟩
    obtain ⟨v_mid, hv_mid⟩ := Option.isSome_iff_exists.mp hex
    let Ω_fin := (Ω.setAnon u₀ (C.plug (.bot ty))).setAnon u v
    let Φ_old : LLBC.Unnamed × SymVal → IProp GF := fun p =>
      AnonMutSlot sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
        anonTy? placePin Ω env_exec anonApp? p.1 p.2 (llbcAnon p.1)
    let Φ_new : LLBC.Unnamed × SymVal → IProp GF := fun p =>
      AnonMutSlot sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
        anonTy?' placePin Ω_fin env_exec anonApp?' p.1 p.2 (llbcAnon' p.1)
    have hne_uu₀ : u ≠ u₀ := fun he => by subst he; rw [hfresh] at hu₀; cases hu₀
    have hnone_u : (Ω.setAnon u₀ (C.plug (.bot ty))).anons[u]? = none := by
      change (Ω.setAnon u₀ (C.plug (.bot ty))).getAnon? u = none
      rw [SymState.getAnon?_setAnon_ne _ _ hne_uu₀.symm]; exact hfresh
    have hperm_ins := srj_extTreeMap_insert_none_perm (Ω.setAnon u₀ (C.plug (.bot ty))).anons v hnone_u
    have hperm_u₀ := srj_extTreeMap_insert_some_perm Ω.anons (C.plug (.bot ty)) hu₀
    have hperm_old := srj_extTreeMap_erase_cons_perm Ω.anons hu₀
    unfold AnonMutPayloads
    have han_set : Ω_fin.anons = (Ω.setAnon u₀ (C.plug (.bot ty))).anons.insert u v := rfl
    have han_set₀ : (Ω.setAnon u₀ (C.plug (.bot ty))).anons = Ω.anons.insert u₀ (C.plug (.bot ty)) := rfl
    change ([∗list] p ∈ Ω.anons.toList, Φ_old p) ∗ Φ_new (u, v) ⊢ ([∗list] p ∈ Ω_fin.anons.toList, Φ_new p)
    rw [han_set]
    iintro ⟨Hbag, Hu⟩
    iapply (BigSepL.bigSepL_perm (Φ := Φ_new) hperm_ins).2
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ p => Φ_new p)).2
    isplitl [Hu]; · iexact Hu
    rw [han_set₀]
    iapply (BigSepL.bigSepL_perm (Φ := Φ_new) hperm_u₀).2
    icases (BigSepL.bigSepL_perm (Φ := Φ_old) hperm_old).1 $$ Hbag with Hbag'
    icases (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ p => Φ_old p)).1 $$ Hbag' with ⟨Hu₀, Hrest⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ p => Φ_new p)).2
    isplitl [Hu₀]; · { dsimp only [Φ_old, Φ_new]; iapply (hslot_u₀ u₀ C v_old rfl hu₀); iexact Hu₀ }
    iapply (BigSepL.bigSepL_mono (Φ := fun _ p => Φ_old p) (Ψ := fun _ p => Φ_new p) fun {_} {p} hm => by
      rcases p with ⟨w, vw⟩; dsimp only [Φ_old, Φ_new]
      have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
      rw [Std.ExtTreeMap.getElem?_erase] at hm'
      have hne_u0 : w ≠ u₀ := fun h => by subst h; simp at hm'
      have hw_get : Ω.getAnon? w = some vw := by
        change Ω.anons[w]? = some vw; simpa [Std.LawfulEqCmp.compare_eq_iff_eq, hne_u0.symm] using hm'
      have hne_u : w ≠ u := fun h => by subst h; rw [hfresh] at hw_get; cases hw_get
      rw [hll_other w hne_u (fun _ _ h0 => by cases h0; exact hne_u0)]
      unfold AnonMutSlot; rw [hτ_ne w hne_u, happ_ne w hne_u]
      cases anonTy? w <;> cases anonApp? w <;> try exact .rfl
      exact AnonValMutPayloads_congr_eval sc.env sc.ctx sc.bridge γt U sc.opaqueAdts sc.sglobSig _ (llbcAnon w)
        (fun _ _ => rfl) (fun _ _ _ => .rfl) hev (fun _ _ _ => rfl) (fun _ _ _ _ h0 => h0) (fun _ _ _ _ => .rfl))
    iexact Hrest

/-- If `C ≠ .hole` and `C.insideLoanShr = false`, `OwnValCtxShape` cannot match `v_llbc = .bot`. -/
theorem srj_ownValCtxShape_ne_bot_of_ne_hole {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hne : C ≠ .hole) (hns : C.insideLoanShr = false)
    (hsh : OwnValCtxShape env L S C τ .bot τ_sub v_sub repl) : False := by
  have aux : ∀ {C₀ τ₀ v₀ τ_s v_s r₀},
      OwnValCtxShape env L S C₀ τ₀ v₀ τ_s v_s r₀ → C₀ ≠ .hole → C₀.insideLoanShr = false → v₀ = .bot → False := by
    intro C₀ τ₀ v₀ τ_s v_s r₀ hsh₀
    induction hsh₀ with
    | hole => intro hne₀ _ _; exact hne₀ rfl
    | loanShrUnpinned => intro _ hns₀ _; simp [SymValCtx.insideLoanShr] at hns₀
    | pattern _ _ _ ih => intro hne₀ hns₀ heq; exact ih hne₀ hns₀ heq
    | box | borrowMut | tuple | struct | variant | array | slice => intro _ _ heq; cases heq
  exact aux hsh hne hns rfl

theorem srj_symCtxTraversesSized_of_ownValCtxShape {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal}
    {repl : LLBCVal → LLBCVal}
    (hsh : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl)
    (hns : C.insideLoanShr = false) (hnsl : C.hasNoSlice = true) :
    SymCtxTraversesSized env C τ := by
  induction hsh with
  | hole => unfold SymCtxTraversesSized; trivial
  | loanShrUnpinned => simp [SymValCtx.insideLoanShr] at hns
  | slice => simp [SymValCtx.hasNoSlice] at hnsl
  | pattern hne _ _ ih => rw [symCtxTraversesSized_pattern_iff env hne]; exact ih hns hnsl
  | box _ ih =>
    unfold SymCtxTraversesSized; simp only [ovsStripPatternsCore]
    exact ih (by simpa [SymValCtx.insideLoanShr] using hns) (by simpa [SymValCtx.hasNoSlice] using hnsl)
  | borrowMut hsized _ ih =>
    unfold SymCtxTraversesSized; simp only [ovsStripPatternsCore]
    exact ⟨hsized, ih (by simpa [SymValCtx.insideLoanShr] using hns) (by simpa [SymValCtx.hasNoSlice] using hnsl)⟩
  | tuple hτp _ _ _ _ ih =>
    unfold SymCtxTraversesSized; simp only [ovsStripPatternsCore, srj_list_getElem?_append_cons _ _ _ _ hτp]
    exact ih (by simpa [SymValCtx.insideLoanShr] using hns) (by simpa [SymValCtx.hasNoSlice] using hnsl)
  | struct hst hτp _ _ _ _ ih =>
    unfold SymCtxTraversesSized; simp only [ovsStripPatternsCore, hst, srj_list_getElem?_append_cons _ _ _ _ hτp]
    exact ih (by simpa [SymValCtx.insideLoanShr] using hns) (by simpa [SymValCtx.hasNoSlice] using hnsl)
  | variant hen hτp _ _ _ _ ih =>
    unfold SymCtxTraversesSized; simp only [ovsStripPatternsCore, ↓reduceIte, hen, srj_list_getElem?_append_cons _ _ _ _ hτp]
    exact ih (by simpa [SymValCtx.insideLoanShr] using hns) (by simpa [SymValCtx.hasNoSlice] using hnsl)
  | array _ _ _ ih =>
    unfold SymCtxTraversesSized; simp only [ovsStripPatternsCore]
    exact ih (by simpa [SymValCtx.insideLoanShr] using hns) (by simpa [SymValCtx.hasNoSlice] using hnsl)

theorem srj_extract_symCtxTraversesSized (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C : SymValCtx} {τ : SymTy} {F : BorShrFracMap} {v_hole : SymVal} {v_llbc : LLBCVal}
    (hns : C.insideLoanShr = false)
    (hsz_or : SymCtxTraversesSized env C τ ∨ (C.insideBorrowMut = false ∧ C.hasNoSlice = true)) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
      ⌜SymCtxTraversesSized env C τ⌝ ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc := by
  rcases hsz_or with hsz | ⟨hnb, hnsl⟩
  · iintro H; isplitr; · { ipureintro; exact hsz }; iexact H
  · iintro H
    icases (srj_ownValCtxShape_of_noBorShr env L Γ Γ_symB S γt C τ F v_hole v_llbc hnb hns hnsl) $$ H with
      ⟨⟨%_, %_, %_, %hsh⟩, H⟩
    isplitr; · { ipureintro; exact srj_symCtxTraversesSized_of_ownValCtxShape hsh hns hnsl }; iexact H

/-! ### 2.2 WF-Preserving Placed & Unaddressed (`hasAddrHop`) 1-Hole Focusing (`[P1-1]`) -/

theorem srj_poly_same_args_wf {id inner : PolyTyId} {tyApps : List TyApp}
    {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hwf : TyApp.TraitRefsWf T pc.env.prog (.poly id tyApps cArgs trArgs) ∧
      TyAppNoCycleStubs (.poly id tyApps cArgs trArgs)) :
    TyApp.TraitRefsWf T pc.env.prog (.poly inner tyApps cArgs trArgs) ∧
      TyAppNoCycleStubs (.poly inner tyApps cArgs trArgs) :=
  ⟨TyApp.traitRefsWf_poly.mpr (TyApp.traitRefsWf_poly.mp hwf.1),
   tyAppNoCycleStubs_poly.mpr (tyAppNoCycleStubs_poly.mp hwf.2)⟩

theorem srj_adt_sub_wf {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id fid : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {adt : PolyAdtDecl} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (hwf : TyApp.TraitRefsWf T pc.env.prog (.poly id tyApps cArgs trArgs) ∧
      TyAppNoCycleStubs (.poly id tyApps cArgs trArgs))
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits')) :
    TyApp.TraitRefsWf T pc.env.prog
      (.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) ∧
    TyAppNoCycleStubs
      (.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) := by
  have htr_p := TyApp.traitRefsWf_poly.mp hwf.1
  have hnc_p := tyAppNoCycleStubs_poly.mp hwf.2
  have hmonoWf : LLBC.Poly.MonoEnvWf T pc.env.prog { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } :=
    LLBC.Poly.MonoEnvWf.of_empty_parents rfl (TyApp.resolveList?_wf pc κ htr_p.1 hrl)
      (TyApp.resolveTraitArgs?_wf pc κ htr_p.2 htrs) (fun _ h => by cases h)
  have henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } :=
    LLBC.Poly.MonoEnvAll.of_empty_parents rfl (TyApp.resolveList?_isCycleStub_false κ hnc_p.1 hrl)
      (TyApp.resolveTraitArgs?_noCycleStubs κ hnc_p.2 htrs) (fun _ h => by cases h)
  exact ⟨TyApp.traitRefsWf_poly.mpr
      ⟨mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htr_p.1 htr_p.2 true (cArgs := cArgs),
       buildTraitArgs_traitRefsWf (bundle := pc.bundle) (cArgs := cArgs) (trIds := trArgs')
         htr_p.1 htr_p.2 (resolveConstsAndTraitsLocal_traitsWf _ hmonoWf cArgs' trArgs' mConsts' rTraits' hct)⟩,
    tyAppNoCycleStubs_poly.mpr
      ⟨mkAdtSubApps_noCycleStubs pc.bundle adt tArgs hnc_p.1 hnc_p.2 true (cArgs := cArgs),
       buildTraitArgs_noCycleStubs (bundle := pc.bundle) (cArgs := cArgs) (trIds := trArgs')
         hnc_p.1 hnc_p.2 (resolveConstsAndTraitsLocal_traitsNoCycleStubs henv_nc hct)⟩⟩

theorem srj_adt_field_getElem?_wf {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {adt : PolyAdtDecl} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {fields : List PolyTyId} {i : Nat} {ti : TyApp}
    (hwf : TyApp.TraitRefsWf T pc.env.prog (.poly id tyApps cArgs trArgs) ∧
      TyAppNoCycleStubs (.poly id tyApps cArgs trArgs))
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hti : (fields.map (fun fid => TyApp.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti) :
    TyApp.TraitRefsWf T pc.env.prog ti ∧ TyAppNoCycleStubs ti := by
  obtain ⟨fid, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hti)
  exact srj_adt_sub_wf κ hwf hrl htrs hct

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_split_list_eq {α : Type} {xs : List α} {i : Nat} {x : α} (hget : xs[i]? = some x) :
    ∃ pre post, xs = pre ++ x :: post ∧ pre.length = i := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hget
  refine ⟨xs.take i, xs.drop (i + 1), ?_, by simp [Nat.min_eq_left (Nat.le_of_lt hlt)]⟩
  have hsp := List.take_append_drop i xs; conv => lhs; rw [← hsp]
  rw [List.drop_eq_getElem_cons hlt]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_plug_not_outer_of_ne_hole {C : SymValCtx} {v_hole : SymVal}
    (hne : C ≠ .hole) (hns : C.insideLoanShr = false) :
    ∀ t ℓ σ snap, C.plug v_hole ≠ .bot t ∧ C.plug v_hole ≠ .loanMut ℓ t ∧
      C.plug v_hole ≠ .ignored t ∧ C.plug v_hole ≠ .sym σ t ∧
      C.plug v_hole ≠ .symB σ t ∧ C.plug v_hole ≠ .loanShr ℓ snap := by
  intro t ℓ σ snap; cases C with
  | hole => exact absurd rfl hne
  | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
  | _ => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; cases h)

theorem srj_ownValLoanFrac_variant_disc_eq
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (tid : TypeDeclId) (vid : VariantId) (disc d' : Int)
    (fs : List SymVal) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) (vs : List LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.variant tid vid disc fs) (.adt tid rs ts cs trs) (.variant d' vs) ⊢@{IProp GF} ⌜disc = d'⌝ := by
  by_cases hd : disc = d'
  · iintro _; ipureintro; exact hd
  · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne hd]; iintro %hf; ipureintro; exact False.elim hf

theorem srj_ownValLoanFrac_tuple_of_not_tuple
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (fs : List SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hnot_pat : ∀ base pat, τ ≠ .pattern base pat) (hnot_v : ∀ vs, v_llbc ≠ .tuple vs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.tuple fs) τ v_llbc ⊢@{IProp GF} ⌜False⌝ := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
  cases τ with
  | pattern base pat => exact absurd rfl (hnot_pat base pat)
  | tuple _ | adt _ _ _ _ _ => cases v_llbc with | tuple _ => exact absurd rfl (hnot_v _) | _ => iintro %hf; ipureintro; exact hf
  | _ => iintro %hf; ipureintro; exact hf

theorem srj_ownValLoanFrac_variant_of_not_variant
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (tid : TypeDeclId) (vid : VariantId) (disc : Int)
    (fs : List SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hnot_pat : ∀ base pat, τ ≠ .pattern base pat) (hnot_v : ∀ d vs, v_llbc ≠ .variant d vs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.variant tid vid disc fs) τ v_llbc ⊢@{IProp GF} ⌜False⌝ := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
  cases τ with
  | pattern base pat => exact absurd rfl (hnot_pat base pat)
  | adt _ _ _ _ _ => cases v_llbc with | variant _ _ => exact absurd rfl (hnot_v _ _) | _ => iintro %hf; ipureintro; exact hf
  | _ => iintro %hf; ipureintro; exact hf

theorem srj_ownValLoanFrac_array_of_not_array
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (et : SymTy) (es : List SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hnot_pat : ∀ base pat, τ ≠ .pattern base pat) (hnot_v : ∀ vs, v_llbc ≠ .array vs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.array et es) τ v_llbc ⊢@{IProp GF} ⌜False⌝ := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
  cases τ with
  | pattern base pat => exact absurd rfl (hnot_pat base pat)
  | array _ _ => cases v_llbc with | array _ => exact absurd rfl (hnot_v _) | _ => iintro %hf; ipureintro; exact hf
  | _ => iintro %hf; ipureintro; exact hf

theorem srj_ownValLoanFrac_box_of_not_box
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (inner : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hnot_pat : ∀ base pat, τ ≠ .pattern base pat) (hnot_v : ∀ p v, v_llbc ≠ .box p v) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.box inner) τ v_llbc ⊢@{IProp GF} ⌜False⌝ := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
  cases τ with
  | pattern base pat => exact absurd rfl (hnot_pat base pat)
  | box _ => cases v_llbc with | box _ _ => exact absurd rfl (hnot_v _ _) | _ => iintro %hf; ipureintro; exact hf
  | _ => iintro %hf; ipureintro; exact hf

private theorem srj_evalOwnPlace_struct_aligned_of_nonPacked {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sizedFields : List (Offset × _root_.MiniRust.Ty)} {head : TupleHeadLayout}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys) (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt) (hkind : adt.kind = .Struct fields)
    (hct : resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none) (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (htup : rty.ty = .Tuple sizedFields head none) (hnp : NonPackedTy T rty.ty = true)
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal) (hlen : vs.length = sizedFields.length ∧ vs.length = fields.length) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.tuple vs) ⊢@{IProp GF} ⌜tupleFieldsAligned T p sizedFields = true⌝ := by
  by_cases hal : tupleFieldsAligned T p sizedFields = true
  · iintro _; ipureintro; exact hal
  · have hfal : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr hal
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; conv => lhs; unfold evalOwnPlacePoly
    have h2 : sizedFields.length = fields.length := hlen.1.symm.trans hlen.2
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC,
      htup, Bool.false_eq_true, ↓reduceIte, hlen.1, h2, List.length_map, beq_self_eq_true, Bool.and_self, hfal]
    iintro ⟨%mvs, _, Hpts, _⟩
    icases live_place_pts_tuple_aligned pc.env p (.own 1) (.Tuple mvs) sizedFields head $$ Hpts with %hhead
    ipureintro; exact absurd (tupleFieldsAligned_of_nonPacked T p sizedFields head (htup ▸ hnp) hhead) hal

private theorem srj_evalOwnPlace_enum_splittable_of_nonPacked {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator} {size : Size} {align : Align}
    {d : Int} {vName : String} {vFields : List PolyTyId} {var : Variant}
    {vSized : List (Offset × _root_.MiniRust.Ty)} {vHead : TupleHeadLayout}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys) (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt) (hkind : adt.kind = .Enum variants)
    (hct : resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none) (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (henum : rty.ty = .Enum vmap dt disc size align) (hnp : NonPackedTy T rty.ty = true)
    (hvf : variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields))
    (hvm : vmap.get d = some var) (hvty : var.ty = _root_.MiniRust.Ty.Tuple vSized vHead none)
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal) (hlen : vs.length = vSized.length ∧ vs.length = vFields.length) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.variant d vs) ⊢@{IProp GF}
      ⌜intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true ∧ tupleFieldsAligned T p vSized = true⌝ := by
  by_cases hsp : (intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized) = true
  · iintro _; ipureintro; exact Bool.and_eq_true _ _ |>.mp hsp
  · have hfal : (intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized) = false := Bool.eq_false_iff.mpr hsp
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; conv => lhs; unfold evalOwnPlacePoly
    have h2 : vSized.length = vFields.length := hlen.1.symm.trans hlen.2
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC,
      henum, hvf, hvm, hvty, Bool.false_eq_true, ↓reduceIte, hlen.1, h2, List.length_map, beq_self_eq_true, Bool.and_self, hfal]
    iintro ⟨%mvs, _, Hpts, _⟩
    icases live_place_pts_enum_aligned pc.env p (.own 1) (.Variant d (.Tuple mvs)) vmap dt disc size align $$ Hpts with %hal
    ipureintro; exact absurd (enumVariant_splittable_of_nonPacked T p vmap dt disc size align d var vSized vHead (henum ▸ hnp) hal hvm hvty) hsp

abbrev SrjSizedApp (env : HiTypeEnv T GF Eff pc) (t : TyApp) : Prop :=
  ∃ rty sz al, TyApp.resolve? T pc env.hκ.toInstCtx t false 64 = .ok rty ∧
    rty.ty.layout? T = some (.Sized sz al)

private abbrev SrjPlaceFocusOut (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (C : SymValCtx) (p_root : MrPlace) (F : BorShrFracMap)
    (v_hole : SymVal) (v_llbc : LLBCVal) (τ_c : SymTy) (t_c : TyApp) : Prop :=
  (evalTyAppPreds env.hκ.toInstCtx t_c).ownPlace γt p_root v_llbc ∗
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ_c v_llbc ⊢@{IProp GF}
  ∃ (t' : TyApp) (p' : MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
    ⌜SymTyAppCompat env τ_sub t' ∧
      (TyApp.TraitRefsWf T pc.env.prog t' ∧ TyAppNoCycleStubs t') ∧
      SrjSizedApp env t' ∧ OwnValCtxShape env L S C τ_c v_llbc τ_sub v_sub repl⌝ ∗
    (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub ∗
    (∀ u, (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' u -∗
      (evalTyAppPreds env.hκ.toInstCtx t_c).ownPlace γt p_root (repl u)) ∗
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ_c v_llbc

private theorem srj_place_focus_peel_wf (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C : SymValCtx} (hne : C ≠ .hole) (hns : C.insideLoanShr = false)
    (p_root : MrPlace) (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal)
    (hstruct : ∀ {τ_c : SymTy} {fTys : List SymTy} {id : PolyTyId} {tyApps : List TyApp}
        {cArgs : List Int} {trArgs : List (TraitArg TyApp)} {rty : ResolvedTy}
        {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {declId : Nat}
        {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
        {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int}
        {rTraits' : List ResolvedTraitRef} {sizedFields : List (Offset × _root_.MiniRust.Ty)}
        {head : TupleHeadLayout},
      (∀ b pt, τ_c ≠ .pattern b pt) →
      ((∀ pre C_i post, C ≠ .tuple pre C_i post) → False) →
      (∀ pre C_i post τ_mid, C = .tuple pre C_i post → fTys[pre.length]? = some τ_mid → SymCtxTraversesSized env C_i τ_mid) →
      (∀ es vs, OwnValLoanFrac env L Γ Γ_symB S γt F (.tuple es) τ_c (.tuple vs) ⊣⊢@{IProp GF}
        ⌜es.length = fTys.length ∧ vs.length = es.length⌝ ∗ OwnValLoanFracList env L Γ Γ_symB S γt F 0 es fTys vs) →
      (∀ {pre C_i post τ_pre τ_mid τ_post vs_pre v_mid vs_post τ_sub v_sub repl_i},
        fTys = τ_pre ++ τ_mid :: τ_post → τ_pre.length = pre.length → τ_post.length = post.length →
        vs_pre.length = pre.length → vs_post.length = post.length →
        OwnValCtxShape env L S C_i τ_mid v_mid τ_sub v_sub repl_i →
        OwnValCtxShape env L S (.tuple pre C_i post) τ_c (.tuple (vs_pre ++ v_mid :: vs_post))
          τ_sub v_sub (fun u => .tuple (vs_pre ++ repl_i u :: vs_post))) →
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      findAdt? pc.bundle declId = .ok adt → adt.kind = .Struct fields →
      resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits') →
      (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none →
      adt.isBox = false → (adt.isUnsafeCell || adt.isUnsafePinned) = false →
      rty.ty = .Tuple sizedFields head none → NonPackedTy T rty.ty = true →
      fTys.length = sizedFields.length → fTys.length = fields.length →
      (∀ (i : Nat) (ti : TyApp) (off : Offset) (fty : _root_.MiniRust.Ty),
        (fields.map (fun fid => TyApp.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti →
        sizedFields[i]? = some (off, fty) →
        ∃ rty_i subSz subAl, TyApp.resolve? T pc env.hκ.toInstCtx ti false 64 = .ok rty_i ∧
          rty_i.ty = fty ∧ fty.layout? T = some (.Sized subSz subAl) ∧ off.raw + subSz.raw ≤ head.headSizeAndAlign.1.raw) →
      (∀ (i : Nat) (τᵢ : SymTy) (ti : TyApp), fTys[i]? = some τᵢ →
        (fields.map (fun fid => TyApp.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti →
        SymTyAppCompat env τᵢ ti) →
      (TyApp.TraitRefsWf T pc.env.prog (.poly id tyApps cArgs trArgs) ∧ TyAppNoCycleStubs (.poly id tyApps cArgs trArgs)) →
      SrjPlaceFocusOut env L Γ Γ_symB S γt C p_root F v_hole v_llbc τ_c (.poly id tyApps cArgs trArgs))
    (henum : ∀ {id_s : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
        {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)},
      SymCtxTraversesSized env C (.adt id_s rs ts cs trs) →
      SymTyAppCompat env (.adt id_s rs ts cs trs) (.poly id tyApps cArgs trArgs) →
      structFieldSymTys? env.krate id_s rs ts cs trs = none →
      (∀ vid d, (enumVariantFieldSymTys? env.krate id_s vid d rs ts cs trs).isSome = false) = False ∨ True →
      (∃ rty rTys rTrs declId tArgs cArgs' trArgs' adt variants mConsts' rTraits' vmap dt disc_m size align,
        TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty ∧
        TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys ∧
        TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs ∧
        getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') ∧
        findAdt? pc.bundle declId = .ok adt ∧ adt.kind = .Enum variants ∧
        resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits') ∧
        (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none ∧
        adt.isBox = false ∧ (adt.isUnsafeCell || adt.isUnsafePinned) = false ∧
        rty.ty = .Enum vmap dt disc_m size align ∧ NonPackedTy T rty.ty = true ∧
        (∀ vid d vTys, enumVariantFieldSymTys? env.krate id_s vid d rs ts cs trs = some vTys →
          ∃ vName vFields var vSized vHead,
            variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields) ∧
            vmap.get d = some var ∧ var.ty = _root_.MiniRust.Ty.Tuple vSized vHead none ∧
            vTys.length = vSized.length ∧ vTys.length = vFields.length ∧
            (∀ (i : Nat) (ti : TyApp) (off : Offset) (fty : _root_.MiniRust.Ty),
              (vFields.map (fun fid => TyApp.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti →
              vSized[i]? = some (off, fty) →
              ∃ rty_i subSz subAl, TyApp.resolve? T pc env.hκ.toInstCtx ti false 64 = .ok rty_i ∧
                rty_i.ty = fty ∧ fty.layout? T = some (.Sized subSz subAl)) ∧
            (∀ (i : Nat) (τᵢ : SymTy) (ti : TyApp), vTys[i]? = some τᵢ →
              (vFields.map (fun fid => TyApp.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti →
              SymTyAppCompat env τᵢ ti))) →
      (TyApp.TraitRefsWf T pc.env.prog (.poly id tyApps cArgs trArgs) ∧ TyAppNoCycleStubs (.poly id tyApps cArgs trArgs)) →
      SrjPlaceFocusOut env L Γ Γ_symB S γt C p_root F v_hole v_llbc (.adt id_s rs ts cs trs) (.poly id tyApps cArgs trArgs))
    (harray : ∀ {elemTy : SymTy} {len : Nat} {id elem : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
        {trArgs : List (TraitArg TyApp)} {rty rty_el : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
        {count : PolyConst} {mElem : _root_.MiniRust.Ty} {mCount : Int} {elemSz : Size} {elemAl : Align},
      SymCtxTraversesSized env C (.array elemTy len) →
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Array elem count) → rty.ty = .Array mElem mCount →
      mElem.layout? T = some (.Sized elemSz elemAl) →
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly elem tyApps cArgs trArgs) false 64 = .ok rty_el →
      rty_el.ty = mElem → len = mCount.toNat →
      SymTyAppCompat env elemTy (.poly elem tyApps cArgs trArgs) →
      (TyApp.TraitRefsWf T pc.env.prog (.poly elem tyApps cArgs trArgs) ∧ TyAppNoCycleStubs (.poly elem tyApps cArgs trArgs)) →
      SrjPlaceFocusOut env L Γ Γ_symB S γt C p_root F v_hole v_llbc (.array elemTy len) (.poly id tyApps cArgs trArgs))
    (hrefMut : ∀ {ρ : RegionVar} {innerTy : SymTy} {id inner : PolyTyId} {tyApps : List TyApp}
        {cArgs : List Int} {trArgs : List (TraitArg TyApp)} {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef},
      SymCtxTraversesSized env C (.ref ρ innerTy .Mut) →
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner) →
      SymTyAppCompat env innerTy (.poly inner tyApps cArgs trArgs) →
      (TyApp.TraitRefsWf T pc.env.prog (.poly inner tyApps cArgs trArgs) ∧ TyAppNoCycleStubs (.poly inner tyApps cArgs trArgs)) →
      SrjPlaceFocusOut env L Γ Γ_symB S γt C p_root F v_hole v_llbc (.ref ρ innerTy .Mut) (.poly id tyApps cArgs trArgs))
    (hbox : ∀ {innerTy : SymTy} {t_c t_in : TyApp},
      SymCtxTraversesSized env C (.box innerTy) →
      SymTyAppCompat env innerTy t_in →
      (TyApp.TraitRefsWf T pc.env.prog t_in ∧ TyAppNoCycleStubs t_in) →
      (∀ p_heap inner_v, (evalTyAppPreds env.hκ.toInstCtx t_c).ownPlace γt p_root (.box p_heap inner_v) ⊢@{IProp GF}
        ⌜SrjSizedApp env t_in⌝ ∗ (evalTyAppPreds env.hκ.toInstCtx t_in).ownPlace γt p_heap inner_v ∗
        (∀ u, (evalTyAppPreds env.hκ.toInstCtx t_in).ownPlace γt p_heap u -∗
          (evalTyAppPreds env.hκ.toInstCtx t_c).ownPlace γt p_root (.box p_heap u))) →
      SrjPlaceFocusOut env L Γ Γ_symB S γt C p_root F v_hole v_llbc (.box innerTy) t_c)
    {τ : SymTy} {t_root : TyApp}
    (hsz : SymCtxTraversesSized env C τ) (hcomp : SymTyAppCompat env τ t_root)
    (hwf_root : TyApp.TraitRefsWf T pc.env.prog t_root ∧ TyAppNoCycleStubs t_root) :
    SrjPlaceFocusOut env L Γ Γ_symB S γt C p_root F v_hole v_llbc τ t_root := by
  have hnoLS : ∀ ℓ C', C ≠ .loanShr ℓ C' := fun ℓ C' h => by subst h; simp [SymValCtx.insideLoanShr] at hns
  have hnot := srj_plug_not_outer_of_ne_hole (v_hole := v_hole) hne hns
  induction hcomp with
  | typeVar hres hrl htrs hgp harg hres_a hsized _ ih =>
    have hwf_a : TyApp.TraitRefsWf T pc.env.prog _ ∧ TyAppNoCycleStubs _ :=
      ⟨(TyApp.traitRefsWf_poly.mp hwf_root.1).1 _ (List.mem_of_getElem? harg),
       (tyAppNoCycleStubs_poly.mp hwf_root.2).1 _ (List.mem_of_getElem? harg)⟩
    iintro ⟨Hown, Hfrac⟩
    have hown_a := evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt p_root v_llbc
    icases ih hsz hwf_a $$ [Hown Hfrac] with ⟨%t', %p', %τ_sub, %v_sub, %repl, %hpure, Ht', Hw, Hfrac'⟩
    · isplitl [Hown]; · { iapply hown_a.mp; iexact Hown }; iexact Hfrac
    iexists t', p', τ_sub, v_sub, repl; isplitr; · { ipureintro; exact hpure }
    isplitl [Ht']; · { iexact Ht' }; isplitl [Hw]
    · iintro %u Hu; iapply (evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt p_root (repl u)).mpr; iapply Hw; iexact Hu
    · iexact Hfrac'
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid hfuelOwn _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    have hown_eq := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt p_root v_llbc
    dsimp only at hown_eq
    icases ih hsz (srj_adt_sub_wf env.hκ.toInstCtx hwf_root hrl htrs hct) $$ [Hown Hfrac] with ⟨%t', %p', %τ_sub, %v_sub, %repl, %hpure, Ht', Hw, Hfrac'⟩
    · isplitl [Hown]; · { iapply (hfuelOwn γt p_root v_llbc).mp; rw [← hown_eq]; iexact Hown }; iexact Hfrac
    iexists t', p', τ_sub, v_sub, repl; isplitr; · { ipureintro; exact hpure }
    isplitl [Ht']; · { iexact Ht' }; isplitl [Hw]
    · iintro %u Hu; have hown_u := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt p_root (repl u)
      dsimp only at hown_u; rw [hown_u]; iapply (hfuelOwn γt p_root (repl u)).mpr; iapply Hw; iexact Hu
    · iexact Hfrac'
  | patternPoly _ _ _ _ _ _ hfOwn _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    icases ih hsz (srj_poly_same_args_wf hwf_root) $$ [Hown Hfrac] with ⟨%t', %p', %τ_sub, %v_sub, %repl, %hpure, Ht', Hw, Hfrac'⟩
    · isplitl [Hown]; · { iapply (hfOwn γt p_root v_llbc).mp; iexact Hown }; iexact Hfrac
    iexists t', p', τ_sub, v_sub, repl; isplitr; · { ipureintro; exact hpure }
    isplitl [Ht']; · { iexact Ht' }; isplitl [Hw]
    · iintro %u Hu; iapply (hfOwn γt p_root (repl u)).mpr; iapply Hw; iexact Hu
    · iexact Hfrac'
  | @patternSym base pat _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩; rw [symCtxTraversesSized_pattern_iff env hne] at hsz
    icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat v_llbc hnot).mp $$ Hfrac with Hfrac_b
    icases ih hsz hwf_root $$ [Hown Hfrac_b] with ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨hc', hwf', hsz', hsh'⟩, Ht', Hw, Hfrac_b'⟩
    · iframe Hown Hfrac_b
    iexists t', p', τ_sub, v_sub, repl; isplitr; · { ipureintro; exact ⟨hc', hwf', hsz', .pattern hne hnoLS hsh'⟩ }
    isplitl [Ht']; · { iexact Ht' }; isplitl [Hw]; · { iexact Hw }
    · iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat v_llbc hnot).mpr; iexact Hfrac_b'
  | @structTuple τs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hnp hlen1 hlen2 hlay hcf _ =>
    exact hstruct (fun _ _ h => by cases h)
      (fun hnt => by cases C <;> first | exact absurd rfl hne | exact absurd rfl (hnt _ _ _) | (unfold SymCtxTraversesSized at hsz; simp [ovsStripPatternsCore] at hsz))
      (by rintro pre C_i post τ_mid rfl hτm; unfold SymCtxTraversesSized at hsz; simpa [ovsStripPatternsCore, hτm] using hsz)
      (fun es vs => OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F es τs vs)
      (fun hft h1 h2 h3 h4 h5 => hft ▸ .tuple h1 h2 h3 h4 h5)
      hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hnp hlen1 hlen2 hlay hcf hwf_root
  | structAdt hst hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hnp hlen1 hlen2 hno_e hlay hcf _ =>
    exact hstruct (fun _ _ h => by cases h)
      (fun hnt => by
        cases C with
        | hole => exact absurd rfl hne
        | tuple _ _ _ => exact absurd rfl (hnt _ _ _)
        | variant _ _ _ _ _ _ =>
          unfold SymCtxTraversesSized at hsz; dsimp only [ovsStripPatternsCore] at hsz
          split at hsz; { rename_i he; subst he; rw [hno_e] at hsz; exact hsz }; exact hsz
        | _ => unfold SymCtxTraversesSized at hsz; simp [ovsStripPatternsCore] at hsz)
      (by rintro pre C_i post τ_mid rfl hτm; exact symCtxTraversesSized_tuple_adt_step env hsz hst hτm)
      (fun es vs => OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F es _ _ _ _ _ vs hst)
      (fun hft h1 h2 h3 h4 h5 => .struct (hft ▸ hst) h1 h2 h3 h4 h5)
      hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hnp hlen1 hlen2 hlay hcf hwf_root
  | enumAdt hres hrl htrs hgp hadt hkind hct hnone hnb hnu henum_ty hnp hno_s hex_v hlay_v hcompat_v _ =>
    exact henum hsz (.enumAdt hres hrl htrs hgp hadt hkind hct hnone hnb hnu henum_ty hnp hno_s hex_v hlay_v hcompat_v) hno_s (Or.inr trivial)
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hres, hrl, htrs, hgp, hadt, hkind, hct, hnone, hnb, hnu, henum_ty, hnp,
        fun vid d vTys hen =>
          let ⟨vName, vFields, var, vSized, vHead, hvf, hvm, hvty, hl1, hl2⟩ := hex_v vid d vTys hen
          ⟨vName, vFields, var, vSized, vHead, hvf, hvm, hvty, hl1, hl2,
            fun i ti off fty hti hsfi => let ⟨rty_i, sSz, sAl, hr, hty, hl, _⟩ := hlay_v vid d vTys vName vFields var vSized vHead hen hvf hvm hvty i ti off fty hti hsfi; ⟨rty_i, sSz, sAl, hr, hty, hl⟩,
            hcompat_v vid d vTys vName vFields var vSized vHead hen hvf hvm hvty⟩⟩ hwf_root
  | array hres hrl htrs hgp harr _ hlay_e _ _ hres_el hty_el hlen hcomp_el _ =>
    exact harray hsz hres hrl htrs hgp harr hlay_e hres_el hty_el hlen hcomp_el (srj_poly_same_args_wf hwf_root)
  | refMut hres hrl htrs hgp _ hcomp_in _ =>
    exact hrefMut hsz hres hrl htrs hgp hcomp_in (srj_poly_same_args_wf hwf_root)
  | box hres hrl htrs hgp _ hcomp_in _ =>
    obtain ⟨rty_c, hrc⟩ := hcomp_in.resolve?_ok
    refine hbox hsz hcomp_in (srj_poly_same_args_wf hwf_root) fun p_heap inner_v => ?_
    rw [evalTyAppPreds_poly_ownPlace_box env.hκ.toInstCtx hres hrl htrs hgp γt p_root p_heap inner_v]
    iintro ⟨%bid, %subSz, %subAl, %hpure, Hpts, Htok, Hin⟩
    have hlay_c : rty_c.ty.layout? T = some (.Sized subSz subAl) := by have hm := hpure.2.2.2.2.2; rw [hrc] at hm; exact hm
    isplitr; · { ipureintro; exact ⟨rty_c, subSz, subAl, hrc, hlay_c⟩ }
    isplitl [Hin]; · iexact Hin
    iintro %u Hu; rw [evalTyAppPreds_poly_ownPlace_box env.hκ.toInstCtx hres hrl htrs hgp γt p_root p_heap u]
    iexists bid, subSz, subAl; isplitr [Hpts Htok Hu]; · { ipureintro; exact hpure }; iframe Hpts Htok Hu
  | adtBox hres hrl htrs hgp hadt hna hct hnone hbx ht0 _ hcomp_in _ =>
    obtain ⟨rty_c, hrc⟩ := hcomp_in.resolve?_ok
    refine hbox hsz hcomp_in (srj_poly_same_args_wf hwf_root) fun p_heap inner_v => ?_
    rw [evalTyAppPreds_poly_ownPlace_adtBox env.hκ.toInstCtx hres hrl htrs hgp hadt hna hct hnone hbx ht0 γt p_root p_heap inner_v]
    iintro ⟨%bid, %subSz, %subAl, %hpure, Hpts, Htok, Hin⟩
    have hlay_c : rty_c.ty.layout? T = some (.Sized subSz subAl) := by have hm := hpure.2.2.2.2.2; rw [hrc] at hm; exact hm
    isplitr; · { ipureintro; exact ⟨rty_c, subSz, subAl, hrc, hlay_c⟩ }
    isplitl [Hin]; · iexact Hin
    iintro %u Hu; rw [evalTyAppPreds_poly_ownPlace_adtBox env.hκ.toInstCtx hres hrl htrs hgp hadt hna hct hnone hbx ht0 γt p_root p_heap u]
    iexists bid, subSz, subAl; isplitr [Hpts Htok Hu]; · { ipureintro; exact hpure }; iframe Hpts Htok Hu
  | hiResolved hleaf₀ heq₀ => exact False.elim (symCtxTraversesSized_leafOrOpaque_false env hne (hleaf₀.of_regionShapeEq heq₀) hsz)
  | refShr | rawPtr | fnPtr | never | slice => exact False.elim (symCtxTraversesSized_nonContainer_false env hne trivial hsz)
  | unsafeCell hno_s hno_e => exact False.elim (symCtxTraversesSized_leafOrOpaque_false env hne (τ := .adt _ _ _ _ _) ⟨hno_s, hno_e⟩ hsz)

private def SrjPlaceFocusWfGoal (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (C : SymValCtx) : Prop :=
  ∀ (τ : SymTy) (t_root : TyApp) (p_root : MrPlace) (F : BorShrFracMap) (v_llbc : LLBCVal),
    C.insideLoanShr = false → SymCtxTraversesSized env C τ → SymTyAppCompat env τ t_root →
    (TyApp.TraitRefsWf T pc.env.prog t_root ∧ TyAppNoCycleStubs t_root) →
    SrjSizedApp env t_root →
    SrjPlaceFocusOut env L Γ Γ_symB S γt C p_root F v_hole v_llbc τ t_root

private theorem srj_place_step_tuple_wf (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
    (ih_c : SrjPlaceFocusWfGoal env L Γ Γ_symB S γt v_hole C_i) :
    SrjPlaceFocusWfGoal env L Γ Γ_symB S γt v_hole (.tuple pre C_i post) :=
  fun τ t_root p_root F v_llbc hns hsz hcomp hwf_root _ => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine srj_place_focus_peel_wf env L Γ Γ_symB S γt (by simp) hns p_root F v_hole v_llbc
      (fun {τ_c fTys id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt fields
          mConsts' rTraits' sizedFields head}
          hnoPat _ hsz_step hfrac_iff hsh_mk hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
          htup hnp hlen1 hlen2 hlay_fields hcompat_fields hwf_c => ?_)
      (fun hsz_c _ hno_s _ _ _ => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore, hno_s] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      hsz hcomp hwf_root
    iintro ⟨Hown, Hfrac⟩
    cases hv : v_llbc with
    | tuple vs =>
      irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      icases (hfrac_iff (pre ++ C_i.plug v_hole :: post) vs).mp $$ Hfrac with ⟨%⟨hf_len, hvs_len⟩, Hlist⟩
      have hlt : pre.length < fTys.length := by rw [← hf_len]; simp
      obtain ⟨τ_mid, hτ_mid⟩ : ∃ m, fTys[pre.length]? = some m := ⟨fTys[pre.length], List.getElem?_eq_getElem hlt⟩
      obtain ⟨τ_pre, τ_post, hft_eq, hτ_pre⟩ := srj_split_list_eq hτ_mid
      have hτ_post : τ_post.length = post.length := by
        rw [hft_eq] at hf_len; simp only [List.length_append, List.length_cons] at hf_len; omega
      have hlt_v : pre.length < vs.length := by rw [hvs_len]; simp
      obtain ⟨v_mid, hv_mid⟩ : ∃ m, vs[pre.length]? = some m := ⟨vs[pre.length], List.getElem?_eq_getElem hlt_v⟩
      obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := srj_split_list_eq hv_mid
      have hvs_post : vs_post.length = post.length := by
        simp only [List.length_append, List.length_cons] at hvs_len; omega
      have hlen_p : (vs_pre ++ v_mid :: vs_post).length = sizedFields.length ∧
          (vs_pre ++ v_mid :: vs_post).length = fields.length :=
        ⟨hvs_len.trans (hf_len.trans hlen1), hvs_len.trans (hf_len.trans hlen2)⟩
      icases (srj_evalOwnPlace_struct_aligned_of_nonPacked env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
        hnone hnotBox hnotUC htup hnp γt p_root (vs_pre ++ v_mid :: vs_post) hlen_p) $$ Hown with %hal
      have hlt_sf : pre.length < sizedFields.length := hlen1 ▸ hlt
      let off := sizedFields[pre.length].1
      let fty := sizedFields[pre.length].2
      have hsfi : sizedFields[pre.length]? = some (off, fty) := List.getElem?_eq_getElem hlt_sf
      have hlt_f : pre.length < fields.length := hlen2 ▸ hlt
      let fieldApps := fields.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
      have hlt_fa : pre.length < fieldApps.length := by simp [fieldApps, hlt_f]
      let ti := fieldApps[pre.length]
      have hti : fieldApps[pre.length]? = some ti := List.getElem?_eq_getElem hlt_fa
      obtain ⟨rty_i, subSz, subAl, hr_i, hty_i, hlay_i, _⟩ := hlay_fields pre.length ti off fty hti hsfi
      have hcomp_i := hcompat_fields pre.length τ_mid ti hτ_mid hti
      have hwf_i := srj_adt_field_getElem?_wf env.hκ.toInstCtx hwf_c hrl htrs hct hti
      have hsz_app_i : SrjSizedApp env ti := ⟨rty_i, subSz, subAl, hr_i, hty_i ▸ hlay_i⟩
      have hsz_i := hsz_step pre C_i post τ_mid rfl hτ_mid
      have hvi : (vs_pre ++ v_mid :: vs_post)[pre.length]? = some v_mid := by simp [hvs_pre]
      icases (evalTyAppPreds_field_focus_own env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
        hnone hnotBox hnotUC htup γt p_root (vs_pre ++ v_mid :: vs_post) hlen_p hal hti hsfi hvi) $$
        Hown with ⟨Hown_mid, Hwand_outer⟩
      irevert Hlist; rw [hft_eq]; iintro Hlist
      icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
        τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mp $$ Hlist with
        ⟨Hfrac_mid, Hfrac_pre, Hfrac_post⟩
      irevert Hfrac_mid; rw [Nat.zero_add]; iintro Hfrac_mid
      icases (ih_c τ_mid ti (placeOffset p_root off) (F.atIdx pre.length) v_mid hns_i hsz_i hcomp_i hwf_i hsz_app_i) $$
        [Hown_mid Hfrac_mid] with ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hwf', hsz', hsh'⟩, Ht', Hw_i, Hfrac_mid'⟩
      · iframe Hown_mid Hfrac_mid
      iexists t', p', τ_sub, v_sub, (fun u => .tuple (vs_pre ++ repl_i u :: vs_post))
      isplitr; · { ipureintro; exact ⟨hc', hwf', hsz', hsh_mk hft_eq hτ_pre hτ_post hvs_pre hvs_post hsh'⟩ }
      isplitl [Ht']; · iexact Ht'
      isplitl [Hwand_outer Hw_i]
      · iintro %u Hu
        ihave Hu_mid := Hw_i $$ %u Hu
        ihave Hu_out := Hwand_outer $$ %(repl_i u) Hu_mid
        irevert Hu_out
        rw [(show (vs_pre ++ v_mid :: vs_post).set pre.length (repl_i u) =
          vs_pre ++ repl_i u :: vs_post from by simp [hvs_pre])]
        iintro Hu_out; iexact Hu_out
      · iapply (hfrac_iff (pre ++ C_i.plug v_hole :: post) (vs_pre ++ v_mid :: vs_post)).mpr
        isplitr; · { ipureintro; exact ⟨hf_len, hvs_len⟩ }
        rw [hft_eq]
        iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mpr
        rw [Nat.zero_add]; iframe Hfrac_mid' Hfrac_pre Hfrac_post
    | _ =>
      iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      iapply (srj_ownValLoanFrac_tuple_of_not_tuple env L Γ Γ_symB S γt F _ τ_c v_llbc hnoPat
        (fun vs h => by rw [hv] at h; cases h))
      rw [hv]; iexact Hfrac

private theorem srj_place_step_variant_wf (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (tid : TypeDeclId) (vid : VariantId) (disc : Int)
    (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
    (ih_c : SrjPlaceFocusWfGoal env L Γ Γ_symB S γt v_hole C_i) :
    SrjPlaceFocusWfGoal env L Γ Γ_symB S γt v_hole (.variant tid vid disc pre C_i post) :=
  fun τ t_root p_root F v_llbc hns hsz hcomp hwf_root _ => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine srj_place_focus_peel_wf env L Γ Γ_symB S γt (by simp) hns p_root F v_hole v_llbc
      (fun _ hnot_tup => False.elim (hnot_tup (fun _ _ _ h => by cases h)))
      (fun {id_s rs ts cs trs id tyApps cArgs trArgs} hsz_c _ _ _ hex_enum hwf_c => ?_)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      hsz hcomp hwf_root
    obtain ⟨rty, rTys, rTrs, declId, tArgs, cArgs', trArgs', adt, variants, mConsts', rTraits',
      vmap, dt, disc_m, size, align, hres, hrl, htrs, hgp, hadt, hkind, hct, hnone, hnotBox, hnotUC,
      henum, hnp, hv_all⟩ := hex_enum
    iintro ⟨Hown, Hfrac⟩
    have hid_eq : tid = id_s := by
      unfold SymCtxTraversesSized at hsz_c; dsimp only [ovsStripPatternsCore] at hsz_c
      by_cases h : tid = id_s
      · exact h
      · simp [h] at hsz_c
    subst hid_eq
    have henum_some : ∃ vTys, enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs = some vTys := by
      unfold SymCtxTraversesSized at hsz_c; dsimp only [ovsStripPatternsCore] at hsz_c
      simp only [↓reduceIte] at hsz_c
      cases he : enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs with
      | none => simp [he] at hsz_c
      | some vTys => exact ⟨vTys, rfl⟩
    obtain ⟨vTys, henum_ty⟩ := henum_some
    obtain ⟨vName, vFields, var, vSized, vHead, hvf, hvm, hvty, hlen1, hlen2, hlay_v, hcompat_v⟩ :=
      hv_all vid disc vTys henum_ty
    cases hv : v_llbc with
    | variant d' vs =>
      irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      icases (srj_ownValLoanFrac_variant_disc_eq env L Γ Γ_symB S γt F tid vid disc d'
        (pre ++ C_i.plug v_hole :: post) rs ts cs trs vs) $$ Hfrac with %hdisc_eq
      subst hdisc_eq
      icases (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc
        (pre ++ C_i.plug v_hole :: post) rs ts cs trs vs henum_ty).mp $$ Hfrac with
        ⟨%⟨hf_len, hvs_len⟩, Hlist⟩
      have hlt : pre.length < vTys.length := by rw [← hf_len]; simp
      obtain ⟨τ_mid, hτ_mid⟩ : ∃ m, vTys[pre.length]? = some m := ⟨vTys[pre.length], List.getElem?_eq_getElem hlt⟩
      obtain ⟨τ_pre, τ_post, hvt_eq, hτ_pre⟩ := srj_split_list_eq hτ_mid
      have henum_ty' := henum_ty; rw [hvt_eq] at henum_ty'
      have hτ_post : τ_post.length = post.length := by
        rw [hvt_eq] at hf_len; simp only [List.length_append, List.length_cons] at hf_len; omega
      have hlt_v : pre.length < vs.length := by rw [hvs_len]; simp
      obtain ⟨v_mid, hv_mid⟩ : ∃ m, vs[pre.length]? = some m := ⟨vs[pre.length], List.getElem?_eq_getElem hlt_v⟩
      obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := srj_split_list_eq hv_mid
      have hvs_post : vs_post.length = post.length := by
        simp only [List.length_append, List.length_cons] at hvs_len; omega
      have hlen_p : (vs_pre ++ v_mid :: vs_post).length = vSized.length ∧
          (vs_pre ++ v_mid :: vs_post).length = vFields.length :=
        ⟨hvs_len.trans (hf_len.trans hlen1), hvs_len.trans (hf_len.trans hlen2)⟩
      icases (srj_evalOwnPlace_enum_splittable_of_nonPacked env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
        hnone hnotBox hnotUC henum hnp hvf hvm hvty γt p_root (vs_pre ++ v_mid :: vs_post) hlen_p) $$
        Hown with %⟨hdisj, hal⟩
      have hlt_sf : pre.length < vSized.length := hlen1 ▸ hlt
      let off := vSized[pre.length].1
      let fty := vSized[pre.length].2
      have hsfi : vSized[pre.length]? = some (off, fty) := List.getElem?_eq_getElem hlt_sf
      have hlt_f : pre.length < vFields.length := hlen2 ▸ hlt
      let vFieldApps := vFields.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
      have hlt_fa : pre.length < vFieldApps.length := by simp [vFieldApps, hlt_f]
      let ti := vFieldApps[pre.length]
      have hti : vFieldApps[pre.length]? = some ti := List.getElem?_eq_getElem hlt_fa
      obtain ⟨rty_i, subSz, subAl, hr_i, hty_i, hlay_i⟩ := hlay_v pre.length ti off fty hti hsfi
      have hcomp_i := hcompat_v pre.length τ_mid ti hτ_mid hti
      have hwf_i := srj_adt_field_getElem?_wf env.hκ.toInstCtx hwf_c hrl htrs hct hti
      have hsz_app_i : SrjSizedApp env ti := ⟨rty_i, subSz, subAl, hr_i, hty_i ▸ hlay_i⟩
      have hsz_i : SymCtxTraversesSized env C_i τ_mid :=
        symCtxTraversesSized_variant_adt_step env hsz_c henum_ty hτ_mid
      have hvi : (vs_pre ++ v_mid :: vs_post)[pre.length]? = some v_mid := by simp [hvs_pre]
      icases (evalTyAppPreds_enumField_focus_own env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
        hnone hnotBox hnotUC henum hvf hvm hvty γt p_root (vs_pre ++ v_mid :: vs_post)
        hlen_p hdisj hal hti hsfi hvi) $$ Hown with ⟨Hown_mid, Hwand_outer⟩
      irevert Hlist; rw [hvt_eq]; iintro Hlist
      icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
        τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mp $$ Hlist with
        ⟨Hfrac_mid, Hfrac_pre, Hfrac_post⟩
      irevert Hfrac_mid; rw [Nat.zero_add]; iintro Hfrac_mid
      icases (ih_c τ_mid ti (placeOffset p_root off) (F.atIdx pre.length) v_mid hns_i hsz_i hcomp_i hwf_i hsz_app_i) $$
        [Hown_mid Hfrac_mid] with ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hwf', hsz', hsh'⟩, Ht', Hw_i, Hfrac_mid'⟩
      · iframe Hown_mid Hfrac_mid
      iexists t', p', τ_sub, v_sub, (fun u => .variant disc (vs_pre ++ repl_i u :: vs_post))
      isplitr; · { ipureintro; exact ⟨hc', hwf', hsz', .variant henum_ty' hτ_pre hτ_post hvs_pre hvs_post hsh'⟩ }
      isplitl [Ht']; · iexact Ht'
      isplitl [Hwand_outer Hw_i]
      · iintro %u Hu
        ihave Hu_mid := Hw_i $$ %u Hu
        ihave Hu_out := Hwand_outer $$ %(repl_i u) Hu_mid
        irevert Hu_out
        rw [(show (vs_pre ++ v_mid :: vs_post).set pre.length (repl_i u) =
          vs_pre ++ repl_i u :: vs_post from by simp [hvs_pre])]
        iintro Hu_out; iexact Hu_out
      · iapply (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc
          (pre ++ C_i.plug v_hole :: post) rs ts cs trs (vs_pre ++ v_mid :: vs_post) henum_ty').mpr
        isplitr; · { ipureintro; exact ⟨by simpa [hvt_eq] using hf_len, hvs_len⟩ }
        iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mpr
        rw [Nat.zero_add]; iframe Hfrac_mid' Hfrac_pre Hfrac_post
    | _ =>
      iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      iapply (srj_ownValLoanFrac_variant_of_not_variant env L Γ Γ_symB S γt F tid vid disc _
        (.adt _ _ _ _ _) v_llbc (fun _ _ h => by cases h) (fun d vs h => by rw [hv] at h; cases h))
      rw [hv]; iexact Hfrac

private theorem srj_place_step_array_wf (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (et : SymTy) (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
    (ih_c : SrjPlaceFocusWfGoal env L Γ Γ_symB S γt v_hole C_i) :
    SrjPlaceFocusWfGoal env L Γ Γ_symB S γt v_hole (.array et pre C_i post) :=
  fun τ t_root p_root F v_llbc hns hsz hcomp hwf_root _ => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine srj_place_focus_peel_wf env L Γ Γ_symB S γt (by simp) hns p_root F v_hole v_llbc
      (fun _ hnot_tup => False.elim (hnot_tup (fun _ _ _ h => by cases h)))
      (fun hsz_c _ _ _ _ _ => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun {elemTy len id elem tyApps cArgs trArgs rty rty_el rTys rTrs count mElem mCount elemSz elemAl}
          hsz_c hres hrl htrs hgp harr hlay_e hres_el hty_el hlen_eq hcomp_el hwf_el => ?_)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      hsz hcomp hwf_root
    iintro ⟨Hown, Hfrac⟩
    cases hv : v_llbc with
    | array vs =>
      irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et elemTy
        (pre ++ C_i.plug v_hole :: post) len vs).mp $$ Hfrac with ⟨%⟨hlen_es, hvs_len⟩, Hlist⟩
      have hlen_p : vs.length = mCount.toNat := by rw [hvs_len, hlen_es, hlen_eq]
      have hlt_v : pre.length < vs.length := by rw [hvs_len]; simp
      obtain ⟨v_mid, hv_mid⟩ : ∃ m, vs[pre.length]? = some m := ⟨vs[pre.length], List.getElem?_eq_getElem hlt_v⟩
      obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := srj_split_list_eq hv_mid
      have hvs_post : vs_post.length = post.length := by
        simp only [List.length_append, List.length_cons] at hvs_len; omega
      have hvi : (vs_pre ++ v_mid :: vs_post)[pre.length]? = some v_mid := by simp [hvs_pre]
      icases (evalTyAppPreds_index_focus_own env.hκ.toInstCtx hres hrl htrs hgp harr hlay_e γt p_root
        (vs_pre ++ v_mid :: vs_post) hlen_p hvi) $$ Hown with ⟨Hown_mid, Hwand_outer⟩
      have hlen_rep : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
      have hlen_eq' : len = pre.length + 1 + post.length := hlen_es.symm.trans hlen_rep
      irevert Hlist; rw [hlen_rep, ovs_replicate_split elemTy pre.length post.length]; iintro Hlist
      icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
        (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
        vs_pre v_mid vs_post (by simp) hvs_pre).mp $$ Hlist with ⟨Hfrac_mid, Hfrac_pre, Hfrac_post⟩
      irevert Hfrac_mid; rw [Nat.zero_add]; iintro Hfrac_mid
      have hsz_i : SymCtxTraversesSized env C_i elemTy := symCtxTraversesSized_array_step env hsz_c
      have hsz_app_el : SrjSizedApp env (.poly elem tyApps cArgs trArgs) :=
        ⟨rty_el, elemSz, elemAl, hres_el, hty_el ▸ hlay_e⟩
      icases (ih_c elemTy (.poly elem tyApps cArgs trArgs) (placeOffset p_root ⟨pre.length * elemSz.raw⟩)
        (F.atIdx pre.length) v_mid hns_i hsz_i hcomp_el hwf_el hsz_app_el) $$ [Hown_mid Hfrac_mid] with
        ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hwf', hsz', hsh'⟩, Ht', Hw_i, Hfrac_mid'⟩
      · iframe Hown_mid Hfrac_mid
      iexists t', p', τ_sub, v_sub, (fun u => .array (vs_pre ++ repl_i u :: vs_post))
      isplitr
      · ipureintro; refine ⟨hc', hwf', hsz', ?_⟩; rw [hlen_eq']; exact .array hvs_pre hvs_post hsh'
      isplitl [Ht']; · iexact Ht'
      isplitl [Hwand_outer Hw_i]
      · iintro %u Hu
        ihave Hu_mid := Hw_i $$ %u Hu
        ihave Hu_out := Hwand_outer $$ %(repl_i u) Hu_mid
        irevert Hu_out
        rw [(show (vs_pre ++ v_mid :: vs_post).set pre.length (repl_i u) =
          vs_pre ++ repl_i u :: vs_post from by simp [hvs_pre])]
        iintro Hu_out; iexact Hu_out
      · iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et elemTy
          (pre ++ C_i.plug v_hole :: post) len (vs_pre ++ v_mid :: vs_post)).mpr
        isplitr; · { ipureintro; exact ⟨hlen_es, hvs_len⟩ }
        rw [hlen_rep, ovs_replicate_split elemTy pre.length post.length]
        iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
          vs_pre v_mid vs_post (by simp) hvs_pre).mpr
        rw [Nat.zero_add]; iframe Hfrac_mid' Hfrac_pre Hfrac_post
    | _ =>
      iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      iapply (srj_ownValLoanFrac_array_of_not_array env L Γ Γ_symB S γt F et _ (.array _ _) v_llbc
        (fun _ _ h => by cases h) (fun vs h => by rw [hv] at h; cases h))
      rw [hv]; iexact Hfrac

private theorem srj_place_step_box_wf (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (C_i : SymValCtx)
    (ih_c : SrjPlaceFocusWfGoal env L Γ Γ_symB S γt v_hole C_i) :
    SrjPlaceFocusWfGoal env L Γ Γ_symB S γt v_hole (.box C_i) :=
  fun τ t_root p_root F v_llbc hns hsz hcomp hwf_root _ => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine srj_place_focus_peel_wf env L Γ Γ_symB S γt (by simp) hns p_root F v_hole v_llbc
      (fun _ hnot_tup => False.elim (hnot_tup (fun _ _ _ h => by cases h)))
      (fun hsz_c _ _ _ _ _ => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun {innerTy t_c t_in} hsz_c hcomp_in hwf_in hbox_acc => ?_)
      hsz hcomp hwf_root
    iintro ⟨Hown, Hfrac⟩
    cases hv : v_llbc with
    | box p_heap inner_v =>
      irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      icases (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).mp $$
        Hfrac with Hfrac_in
      icases (hbox_acc p_heap inner_v) $$ Hown with ⟨%hsz_app_in, Hown_in, Hwand_outer⟩
      have hsz_i : SymCtxTraversesSized env C_i innerTy := by
        simpa [SymCtxTraversesSized, ovsStripPatternsCore] using hsz_c
      icases (ih_c innerTy t_in p_heap F.atInner inner_v hns_i hsz_i hcomp_in hwf_in hsz_app_in) $$
        [Hown_in Hfrac_in] with ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hwf', hsz', hsh'⟩, Ht', Hw_i, Hfrac_in'⟩
      · iframe Hown_in Hfrac_in
      iexists t', p', τ_sub, v_sub, (fun u => .box p_heap (repl_i u))
      isplitr; · { ipureintro; exact ⟨hc', hwf', hsz', .box hsh'⟩ }
      isplitl [Ht']; · iexact Ht'
      isplitl [Hwand_outer Hw_i]
      · iintro %u Hu; iapply Hwand_outer; iapply Hw_i; iexact Hu
      · iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).mpr
        iexact Hfrac_in'
    | _ =>
      iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      iapply (srj_ownValLoanFrac_box_of_not_box env L Γ Γ_symB S γt F _ (.box _) v_llbc
        (fun _ _ h => by cases h) (fun p v h => by rw [hv] at h; cases h))
      rw [hv]; iexact Hfrac

private theorem srj_place_step_borrowMut_wf (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (ℓ : LLBC.Loan) (C_i : SymValCtx)
    (ih_c : SrjPlaceFocusWfGoal env L Γ Γ_symB S γt v_hole C_i) :
    SrjPlaceFocusWfGoal env L Γ Γ_symB S γt v_hole (.borrowMut ℓ C_i) :=
  fun τ t_root p_root F v_llbc hns hsz hcomp hwf_root _ => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine srj_place_focus_peel_wf env L Γ Γ_symB S γt (by simp) hns p_root F v_hole v_llbc
      (fun _ hnot_tup => False.elim (hnot_tup (fun _ _ _ h => by cases h)))
      (fun hsz_c _ _ _ _ _ => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun {ρ innerTy id inner tyApps cArgs trArgs rty rTys rTrs}
          hsz_c hres hrl htrs hgp hcomp_in hwf_in => ?_)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      hsz hcomp hwf_root
    iintro ⟨Hown, Hfrac⟩
    have hsz_pair : isUnsizedTarget env innerTy = false ∧ SymCtxTraversesSized env C_i innerTy := by
      unfold SymCtxTraversesSized at hsz_c; simp only [ovsStripPatternsCore] at hsz_c; exact hsz_c
    irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
    icases (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ
        (C_i.plug v_hole) ρ innerTy v_llbc hsz_pair.1).mp $$ Hfrac with ⟨%v_in, %hv_eq, Hfrac_in⟩
    subst hv_eq
    icases (evalTyAppPreds_borrowMut_acc_own env.hκ.toInstCtx hres hrl htrs hgp γt p_root (L ℓ) v_in) $$
      Hown with ⟨%p_mid, _, Hown_in, Hwand_outer⟩
    icases (ih_c innerTy (.poly inner tyApps cArgs trArgs) p_mid F.atInner v_in
      hns_i hsz_pair.2 hcomp_in hwf_in (hcomp_in.sized_layout hsz_pair.1)) $$
      [Hown_in Hfrac_in] with ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hwf', hsz', hsh'⟩, Ht', Hw_i, Hfrac_in'⟩
    · iframe Hown_in Hfrac_in
    iexists t', p', τ_sub, v_sub, (fun u => .borrowMut (L ℓ) (repl_i u))
    isplitr; · { ipureintro; exact ⟨hc', hwf', hsz', .borrowMut hsz_pair.1 hsh'⟩ }
    isplitl [Ht']; · iexact Ht'
    isplitl [Hwand_outer Hw_i]
    · iintro %u Hu; iapply Hwand_outer; iapply Hw_i; iexact Hu
    · iapply (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ
        (C_i.plug v_hole) ρ innerTy (.borrowMut (L ℓ) v_in) hsz_pair.1).mpr
      iexists v_in; isplitr; · { ipureintro; rfl }; iexact Hfrac_in'

private theorem srj_ownValPlace_focus_and_shape_wf (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (C : SymValCtx) (τ : SymTy) (t_root : TyApp) (p_root : MrPlace)
    (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal)
    (hns : C.insideLoanShr = false) (hsz : SymCtxTraversesSized env C τ)
    (hcomp : SymTyAppCompat env τ t_root)
    (hwf_root : TyApp.TraitRefsWf T pc.env.prog t_root ∧ TyAppNoCycleStubs t_root)
    (hsz_root : SrjSizedApp env t_root) :
    SrjPlaceFocusOut env L Γ Γ_symB S γt C p_root F v_hole v_llbc τ t_root := by
  suffices h : SrjPlaceFocusWfGoal env L Γ Γ_symB S γt v_hole C from
    h τ t_root p_root F v_llbc hns hsz hcomp hwf_root hsz_root
  clear hns hsz hcomp hwf_root hsz_root τ t_root p_root F v_llbc
  induction C with
  | hole =>
    intro τ t_root p_root _ v_llbc _ _ hcomp hwf_root hsz_root
    iintro ⟨Hown, Hfrac⟩; iexists t_root, p_root, τ, v_llbc, id
    isplitr; · { ipureintro; exact ⟨hcomp, hwf_root, hsz_root, .hole τ v_llbc⟩ }
    isplitl [Hown]; · iexact Hown
    isplitl []; · { iintro %u Hu; dsimp only [id]; iexact Hu }; iexact Hfrac
  | loanShr _ _ _ => intro _ _ _ _ _ hns' _ _ _ _; simp [SymValCtx.insideLoanShr] at hns'
  | slice _ _ _ _ _ => intro _ _ _ _ _ _ hsz' _ _ _; exact False.elim (symCtxTraversesSized_slice_false env hsz')
  | tuple pre C_i post ih_c => exact srj_place_step_tuple_wf env L Γ Γ_symB S γt v_hole pre C_i post ih_c
  | variant tid vid disc pre C_i post ih_c =>
    exact srj_place_step_variant_wf env L Γ Γ_symB S γt v_hole tid vid disc pre C_i post ih_c
  | array et pre C_i post ih_c => exact srj_place_step_array_wf env L Γ Γ_symB S γt v_hole et pre C_i post ih_c
  | box C_i ih_c => exact srj_place_step_box_wf env L Γ Γ_symB S γt v_hole C_i ih_c
  | borrowMut ℓ C_i ih_c => exact srj_place_step_borrowMut_wf env L Γ Γ_symB S γt v_hole ℓ C_i ih_c

/-- `[P1-1]` Placed 1-hole focusing theorem threading `TraitRefsWf ∧ TyAppNoCycleStubs` and
    `SrjSizedApp` down from `(t_root, p_root)` to `(t', p')` without `hcompatWf`. -/
theorem srj_ownLocalHole_focus_acc_wf (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C : SymValCtx} {τ : SymTy} {t_root : TyApp} {p_root : MrPlace}
    {F : BorShrFracMap} {v_sym v_hole : SymVal} {v_llbc : LLBCVal}
    (hns : C.insideLoanShr = false) (hsz : SymCtxTraversesSized env C τ)
    (hcomp : SymTyAppCompat env τ t_root)
    (hwf_root : TyApp.TraitRefsWf T pc.env.prog t_root ∧ TyAppNoCycleStubs t_root)
    (hsz_root : SrjSizedApp env t_root) (hplug : v_sym = C.plug v_hole) :
    (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
      ∃ (t' : TyApp) (p' : MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
        ⌜SymTyAppCompat env τ_sub t' ∧
          (TyApp.TraitRefsWf T pc.env.prog t' ∧ TyAppNoCycleStubs t') ∧
          SrjSizedApp env t' ∧ OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl⌝ ∗
        (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub' -∗
          (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root (repl v_sub') ∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') τ (repl v_sub')) := by
  subst hplug; iintro H
  icases (srj_ownValPlace_focus_and_shape_wf env L Γ Γ_symB S γt C τ t_root p_root F v_hole v_llbc
    hns hsz hcomp hwf_root hsz_root) $$ H with
    ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨hc', hwf', hsz', hsh'⟩, Ht', Hwand_pl, Hfrac⟩
  icases (OwnValLoanFrac_focus_ctx hsh' Γ Γ_symB γt F v_hole) $$ Hfrac with ⟨Hfrac_sub, Hwand_fr⟩
  iexists t', p', τ_sub, v_sub, repl
  isplitr; · { ipureintro; exact ⟨hc', hwf', hsz', hsh'⟩ }
  isplitl [Ht']; · iexact Ht'
  isplitl [Hfrac_sub]; · iexact Hfrac_sub
  iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hu_pl Hu_fr
  isplitl [Hwand_pl Hu_pl]; · { iapply Hwand_pl; iexact Hu_pl }
  · iapply Hwand_fr; · { ipureintro; exact hctx }; · iexact Hu_fr

/-- Whether `C : SymValCtx` crosses at least one `.box` or `.borrowMut` indirection hop. -/
def _root_.Aeneas.Sym.SymValCtx.hasAddrHop : SymValCtx → Bool
  | .hole => false
  | .box _ | .borrowMut _ _ => true
  | .tuple _ C_i _ | .variant _ _ _ _ C_i _ | .array _ _ C_i _
  | .slice _ _ C_i _ | .loanShr _ C_i => C_i.hasAddrHop

private theorem srj_evalOwnNoAddrList_cons {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (t : TyApp) (ts : List TyApp) (γt : LLBCThreadId) (v : LLBCVal) (vs : List LLBCVal) (af : Nat) :
    evalOwnNoAddrList κ Φ (t :: ts) γt (v :: vs) af =
      iprop(evalOwnNoAddr κ Φ t γt v af ∗ evalOwnNoAddrList κ Φ ts γt vs af) := by
  rw [evalOwnNoAddrList.eq_2]

private theorem srj_evalOwnNoAddrList_focus {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) :
    ∀ {ts_pre : List TyApp} {ti : TyApp} {ts_post : List TyApp}
      {vs_pre : List LLBCVal} {vi : LLBCVal} {vs_post : List LLBCVal},
      ts_pre.length = vs_pre.length →
      evalOwnNoAddrList κ (evalTyAppPreds κ) (ts_pre ++ ti :: ts_post) γt (vs_pre ++ vi :: vs_post) 64 ⊢@{IProp GF}
        (evalTyAppPreds κ ti).ownNoAddr γt vi ∗
        (∀ u, (evalTyAppPreds κ ti).ownNoAddr γt u -∗
          evalOwnNoAddrList κ (evalTyAppPreds κ) (ts_pre ++ ti :: ts_post) γt (vs_pre ++ u :: vs_post) 64)
  | [], ti, ts_post, [], vi, vs_post, _ => by
    simp only [List.nil_append]; rw [srj_evalOwnNoAddrList_cons, evalTyAppPreds_ownNoAddr]
    iintro ⟨Hi, Htail⟩; isplitl [Hi]; · iexact Hi
    · iintro %u Hu; rw [srj_evalOwnNoAddrList_cons, evalTyAppPreds_ownNoAddr]; iframe Hu Htail
  | _ :: _, _, _, [], _, _, hlen => by simp at hlen
  | [], _, _, _ :: _, _, _, hlen => by simp at hlen
  | t :: ts_pre, ti, ts_post, v :: vs_pre, vi, vs_post, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; simp only [List.cons_append]
    rw [srj_evalOwnNoAddrList_cons]; iintro ⟨Hhead, Htail⟩
    icases srj_evalOwnNoAddrList_focus κ γt hlen $$ Htail with ⟨Hi, Hwand⟩
    isplitl [Hi]; · iexact Hi
    · iintro %u Hu; rw [srj_evalOwnNoAddrList_cons]
      isplitl [Hhead]
      · iexact Hhead
      · iapply Hwand; iexact Hu

private theorem srj_ownValCtxShape_repl_ne_outer {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hne : C ≠ .hole) (hns : C.insideLoanShr = false)
    (hsh : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl) :
    ∀ u, repl u ≠ .bot ∧ (∀ ℓ, repl u ≠ .loanMut ℓ) ∧ (∀ ℓ s, repl u ≠ .loanShr ℓ s) := by
  induction hsh with
  | hole => exact absurd rfl hne
  | loanShrUnpinned => simp [SymValCtx.insideLoanShr] at hns
  | pattern hne' _ _ ih => exact ih hne' hns
  | tuple | struct | variant | array | slice | box | borrowMut =>
    intro u; exact ⟨(by intro h; cases h), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩

private theorem srj_ownValLoanFrac_ne_outer_nonPat
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) {C : SymValCtx} {v_hole : SymVal}
    (hne : C ≠ .hole) (hns : C.insideLoanShr = false) (v_llbc : LLBCVal)
    (hbad : v_llbc = .bot ∨ (∃ ℓ, v_llbc = .loanMut ℓ) ∨ (∃ ℓ s, v_llbc = .loanShr ℓ s))
    (τ : SymTy) (hno_pat : ∀ base pat, τ ≠ .pattern base pat) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF} ⌜False⌝ := by
  have hbad_tup : ∀ vs, v_llbc ≠ .tuple vs := fun vs hv => by rcases hbad with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hv
  have hbad_var : ∀ d vs, v_llbc ≠ .variant d vs := fun d vs hv => by rcases hbad with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hv
  have hbad_arr : ∀ vs, v_llbc ≠ .array vs := fun vs hv => by rcases hbad with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hv
  have hbad_box : ∀ p v, v_llbc ≠ .box p v := fun p v hv => by rcases hbad with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hv
  cases C with
  | hole => exact absurd rfl hne
  | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
  | tuple _ _ _ => iintro H; iexfalso; irevert H; dsimp only [SymValCtx.plug]; iintro H; iapply (srj_ownValLoanFrac_tuple_of_not_tuple env L Γ Γ_symB S γt F _ τ v_llbc hno_pat hbad_tup); iexact H
  | variant tid vid disc _ _ _ => iintro H; iexfalso; irevert H; dsimp only [SymValCtx.plug]; iintro H; iapply (srj_ownValLoanFrac_variant_of_not_variant env L Γ Γ_symB S γt F tid vid disc _ τ v_llbc hno_pat hbad_var); iexact H
  | array et _ _ _ => iintro H; iexfalso; irevert H; dsimp only [SymValCtx.plug]; iintro H; iapply (srj_ownValLoanFrac_array_of_not_array env L Γ Γ_symB S γt F et _ τ v_llbc hno_pat hbad_arr); iexact H
  | box _ => iintro H; iexfalso; irevert H; dsimp only [SymValCtx.plug]; iintro H; iapply (srj_ownValLoanFrac_box_of_not_box env L Γ Γ_symB S γt F _ τ v_llbc hno_pat hbad_box); iexact H
  | slice _ _ _ _ =>
    cases τ with
    | pattern b pt => exact absurd rfl (hno_pat b pt)
    | _ => iintro H; iexfalso; irevert H; dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; rcases hbad with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> (iintro %hf; ipureintro; exact hf)
  | borrowMut _ _ =>
    cases τ with
    | pattern b pt => exact absurd rfl (hno_pat b pt)
    | ref _ _ rk =>
      cases rk with
      | Shared => iintro H; iexfalso; irevert H; dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; iintro %hf; ipureintro; exact hf
      | Mut =>
        iintro H; iexfalso; irevert H; dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; split
        · cases _ : env.resolveSem? _ with
          | none => iintro %hf; ipureintro; exact hf
          | some _ => iintro ⟨%_, %_, %_, %h_eq, _⟩; ipureintro; rcases hbad with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h_eq
        · rcases hbad with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> (iintro %hf; ipureintro; exact hf)
    | _ => iintro H; iexfalso; irevert H; dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; iintro %hf; ipureintro; exact hf

private theorem srj_ownValLoanFrac_ne_outer_core
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) {C : SymValCtx} {v_hole : SymVal}
    (hne : C ≠ .hole) (hns : C.insideLoanShr = false) (v_llbc : LLBCVal)
    (hbad : v_llbc = .bot ∨ (∃ ℓ, v_llbc = .loanMut ℓ) ∨ (∃ ℓ s, v_llbc = .loanShr ℓ s)) :
    ∀ (τ : SymTy), OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF} ⌜False⌝
  | .pattern base pat => by
    have hnot := srj_plug_not_outer_of_ne_hole (v_hole := v_hole) hne hns
    iintro Hfrac; icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat v_llbc hnot).mp $$ Hfrac with Hbase
    iapply (srj_ownValLoanFrac_ne_outer_core env L Γ Γ_symB S γt F hne hns v_llbc hbad base); iexact Hbase
  | .scalar _ | .tuple _ | .adt _ _ _ _ _ | .array _ _ | .slice _ | .ref _ _ _
  | .rawPtr _ _ | .box _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never =>
    srj_ownValLoanFrac_ne_outer_nonPat env L Γ Γ_symB S γt F hne hns v_llbc hbad _ (fun _ _ h => by cases h)

private theorem srj_ownValLoanFrac_ne_outer_peek
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) {C : SymValCtx} {v_hole : SymVal}
    (hne : C ≠ .hole) (hns : C.insideLoanShr = false) (τ : SymTy) (F : BorShrFracMap) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
      ⌜v_llbc ≠ .bot ∧ (∀ ℓ, v_llbc ≠ .loanMut ℓ) ∧ (∀ ℓ s, v_llbc ≠ .loanShr ℓ s)⌝ ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc := by
  by_cases h1 : v_llbc = .bot
  · iintro Hfrac; iexfalso; iapply srj_ownValLoanFrac_ne_outer_core env L Γ Γ_symB S γt F hne hns v_llbc (.inl h1) τ; iexact Hfrac
  · by_cases h2 : ∃ ℓ, v_llbc = .loanMut ℓ
    · iintro Hfrac; iexfalso; iapply srj_ownValLoanFrac_ne_outer_core env L Γ Γ_symB S γt F hne hns v_llbc (.inr (.inl h2)) τ; iexact Hfrac
    · by_cases h3 : ∃ ℓ s, v_llbc = .loanShr ℓ s
      · iintro Hfrac; iexfalso; iapply srj_ownValLoanFrac_ne_outer_core env L Γ Γ_symB S γt F hne hns v_llbc (.inr (.inr h3)) τ; iexact Hfrac
      · iintro Hfrac; isplitr; · { ipureintro; exact ⟨h1, fun ℓ hv => h2 ⟨ℓ, hv⟩, fun ℓ s hv => h3 ⟨ℓ, s, hv⟩⟩ }; iexact Hfrac

private theorem srj_poly_ownNoAddr_struct {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sizedFields : List (Offset × _root_.MiniRust.Ty)} {head : TupleHeadLayout}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt) (hkind : adt.kind = .Struct fields)
    (hct : resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none) (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (htup : rty.ty = .Tuple sizedFields head none) (γt : LLBCThreadId) (vs : List LLBCVal) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.tuple vs) =
      iprop(⌜vs.length = fields.length⌝ ∗ evalOwnNoAddrList κ (evalTyAppPreds κ) fieldApps γt vs 64) := by
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC, htup, Bool.false_eq_true, ↓reduceIte]

private theorem srj_poly_ownNoAddr_enum {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator} {size : Size} {align : Align}
    {d : Int} {vName : String} {vFields : List PolyTyId} {var : Variant}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt) (hkind : adt.kind = .Enum variants)
    (hct : resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none) (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (henum : rty.ty = .Enum vmap dt disc size align)
    (hvf : variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields))
    (hvm : vmap.get d = some var) (γt : LLBCThreadId) (vs : List LLBCVal) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.variant d vs) =
      iprop(⌜vs.length = vFields.length⌝ ∗ evalOwnNoAddrList κ (evalTyAppPreds κ) vFieldApps γt vs 64) := by
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC, henum, hvf, hvm, Bool.false_eq_true, ↓reduceIte]

private theorem srj_poly_ownNoAddr_array {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {elem : PolyTyId} {count : PolyConst} {mElem : _root_.MiniRust.Ty} {mCount : Int}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Array elem count))
    (harr : rty.ty = .Array mElem mCount) (γt : LLBCThreadId) (vs : List LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.array vs) =
      iprop(⌜vs.length = mCount.toNat⌝ ∗
        evalOwnNoAddrList κ (evalTyAppPreds κ) (List.replicate vs.length (.poly elem tyApps cArgs trArgs)) γt vs 64) := by
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, harr]

private abbrev SrjNoAddrAddrHopOut (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (C : SymValCtx) (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal)
    (τ_c : SymTy) (t_c : TyApp) : Prop :=
  (evalTyAppPreds env.hκ.toInstCtx t_c).ownNoAddr γt v_llbc ∗
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ_c v_llbc ⊢@{IProp GF}
  ∃ (t' : TyApp) (p' : MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
    ⌜SymTyAppCompat env τ_sub t' ∧
      (TyApp.TraitRefsWf T pc.env.prog t' ∧ TyAppNoCycleStubs t') ∧
      SrjSizedApp env t' ∧ OwnValCtxShape env L S C τ_c v_llbc τ_sub v_sub repl⌝ ∗
    (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub ∗
    (∀ u, (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' u -∗
      (evalTyAppPreds env.hκ.toInstCtx t_c).ownNoAddr γt (repl u)) ∗
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ_c v_llbc

private theorem srj_noAddr_focus_peel_wf (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C : SymValCtx} (hne : C ≠ .hole) (hns : C.insideLoanShr = false)
    (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal)
    (hstruct : ∀ {τ_c : SymTy} {fTys : List SymTy} {id : PolyTyId} {tyApps : List TyApp}
        {cArgs : List Int} {trArgs : List (TraitArg TyApp)} {rty : ResolvedTy}
        {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {declId : Nat}
        {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
        {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int}
        {rTraits' : List ResolvedTraitRef} {sizedFields : List (Offset × _root_.MiniRust.Ty)}
        {head : TupleHeadLayout},
      (∀ b pt, τ_c ≠ .pattern b pt) →
      ((∀ pre C_i post, C ≠ .tuple pre C_i post) → False) →
      (∀ pre C_i post τ_mid, C = .tuple pre C_i post → fTys[pre.length]? = some τ_mid → SymCtxTraversesSized env C_i τ_mid) →
      (∀ es vs, OwnValLoanFrac env L Γ Γ_symB S γt F (.tuple es) τ_c (.tuple vs) ⊣⊢@{IProp GF}
        ⌜es.length = fTys.length ∧ vs.length = es.length⌝ ∗ OwnValLoanFracList env L Γ Γ_symB S γt F 0 es fTys vs) →
      (∀ {pre C_i post τ_pre τ_mid τ_post vs_pre v_mid vs_post τ_sub v_sub repl_i},
        fTys = τ_pre ++ τ_mid :: τ_post → τ_pre.length = pre.length → τ_post.length = post.length →
        vs_pre.length = pre.length → vs_post.length = post.length →
        OwnValCtxShape env L S C_i τ_mid v_mid τ_sub v_sub repl_i →
        OwnValCtxShape env L S (.tuple pre C_i post) τ_c (.tuple (vs_pre ++ v_mid :: vs_post))
          τ_sub v_sub (fun u => .tuple (vs_pre ++ repl_i u :: vs_post))) →
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      findAdt? pc.bundle declId = .ok adt → adt.kind = .Struct fields →
      resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits') →
      (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none →
      adt.isBox = false → (adt.isUnsafeCell || adt.isUnsafePinned) = false →
      rty.ty = .Tuple sizedFields head none → fTys.length = fields.length →
      (∀ (i : Nat) (τᵢ : SymTy) (ti : TyApp), fTys[i]? = some τᵢ →
        (fields.map (fun fid => TyApp.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti →
        SymTyAppCompat env τᵢ ti) →
      (TyApp.TraitRefsWf T pc.env.prog (.poly id tyApps cArgs trArgs) ∧ TyAppNoCycleStubs (.poly id tyApps cArgs trArgs)) →
      SrjNoAddrAddrHopOut env L Γ Γ_symB S γt C F v_hole v_llbc τ_c (.poly id tyApps cArgs trArgs))
    (henum : ∀ {id_s : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
        {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)},
      SymCtxTraversesSized env C (.adt id_s rs ts cs trs) →
      structFieldSymTys? env.krate id_s rs ts cs trs = none →
      (∃ rty rTys rTrs declId tArgs cArgs' trArgs' adt variants mConsts' rTraits' vmap dt disc_m size align,
        TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty ∧
        TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys ∧
        TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs ∧
        getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') ∧
        findAdt? pc.bundle declId = .ok adt ∧ adt.kind = .Enum variants ∧
        resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits') ∧
        (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none ∧
        adt.isBox = false ∧ (adt.isUnsafeCell || adt.isUnsafePinned) = false ∧
        rty.ty = .Enum vmap dt disc_m size align ∧
        (∀ vid d vTys, enumVariantFieldSymTys? env.krate id_s vid d rs ts cs trs = some vTys →
          ∃ vName vFields var,
            variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields) ∧
            vmap.get d = some var ∧ vTys.length = vFields.length ∧
            (∀ (i : Nat) (τᵢ : SymTy) (ti : TyApp), vTys[i]? = some τᵢ →
              (vFields.map (fun fid => TyApp.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti →
              SymTyAppCompat env τᵢ ti))) →
      (TyApp.TraitRefsWf T pc.env.prog (.poly id tyApps cArgs trArgs) ∧ TyAppNoCycleStubs (.poly id tyApps cArgs trArgs)) →
      SrjNoAddrAddrHopOut env L Γ Γ_symB S γt C F v_hole v_llbc (.adt id_s rs ts cs trs) (.poly id tyApps cArgs trArgs))
    (harray : ∀ {elemTy : SymTy} {len : Nat} {id elem : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
        {trArgs : List (TraitArg TyApp)} {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
        {count : PolyConst} {mElem : _root_.MiniRust.Ty} {mCount : Int},
      SymCtxTraversesSized env C (.array elemTy len) →
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Array elem count) → rty.ty = .Array mElem mCount →
      SymTyAppCompat env elemTy (.poly elem tyApps cArgs trArgs) →
      (TyApp.TraitRefsWf T pc.env.prog (.poly elem tyApps cArgs trArgs) ∧ TyAppNoCycleStubs (.poly elem tyApps cArgs trArgs)) →
      SrjNoAddrAddrHopOut env L Γ Γ_symB S γt C F v_hole v_llbc (.array elemTy len) (.poly id tyApps cArgs trArgs))
    (hrefMut : ∀ {ρ : RegionVar} {innerTy : SymTy} {id inner : PolyTyId} {tyApps : List TyApp}
        {cArgs : List Int} {trArgs : List (TraitArg TyApp)} {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef},
      SymCtxTraversesSized env C (.ref ρ innerTy .Mut) →
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner) →
      SymTyAppCompat env innerTy (.poly inner tyApps cArgs trArgs) →
      (TyApp.TraitRefsWf T pc.env.prog (.poly inner tyApps cArgs trArgs) ∧ TyAppNoCycleStubs (.poly inner tyApps cArgs trArgs)) →
      SrjNoAddrAddrHopOut env L Γ Γ_symB S γt C F v_hole v_llbc (.ref ρ innerTy .Mut) (.poly id tyApps cArgs trArgs))
    (hbox : ∀ {innerTy : SymTy} {t_c t_in : TyApp},
      SymCtxTraversesSized env C (.box innerTy) →
      SymTyAppCompat env innerTy t_in →
      (TyApp.TraitRefsWf T pc.env.prog t_in ∧ TyAppNoCycleStubs t_in) →
      (∀ p_heap inner_v, (evalTyAppPreds env.hκ.toInstCtx t_c).ownNoAddr γt (.box p_heap inner_v) ⊢@{IProp GF}
        ⌜SrjSizedApp env t_in⌝ ∗ (evalTyAppPreds env.hκ.toInstCtx t_in).ownPlace γt p_heap inner_v ∗
        (∀ u, (evalTyAppPreds env.hκ.toInstCtx t_in).ownPlace γt p_heap u -∗
          (evalTyAppPreds env.hκ.toInstCtx t_c).ownNoAddr γt (.box p_heap u))) →
      SrjNoAddrAddrHopOut env L Γ Γ_symB S γt C F v_hole v_llbc (.box innerTy) t_c)
    {τ : SymTy} {t_root : TyApp}
    (hsz : SymCtxTraversesSized env C τ) (hcomp : SymTyAppCompat env τ t_root)
    (hwf_root : TyApp.TraitRefsWf T pc.env.prog t_root ∧ TyAppNoCycleStubs t_root) :
    SrjNoAddrAddrHopOut env L Γ Γ_symB S γt C F v_hole v_llbc τ t_root := by
  have hnoLS : ∀ ℓ C', C ≠ .loanShr ℓ C' := fun ℓ C' h => by subst h; simp [SymValCtx.insideLoanShr] at hns
  have hnot := srj_plug_not_outer_of_ne_hole (v_hole := v_hole) hne hns
  induction hcomp with
  | typeVar hres hrl htrs hgp harg _ _ _ ih =>
    have hwf_a : TyApp.TraitRefsWf T pc.env.prog _ ∧ TyAppNoCycleStubs _ :=
      ⟨(TyApp.traitRefsWf_poly.mp hwf_root.1).1 _ (List.mem_of_getElem? harg),
       (tyAppNoCycleStubs_poly.mp hwf_root.2).1 _ (List.mem_of_getElem? harg)⟩
    iintro ⟨Hown, Hfrac⟩
    icases (srj_ownValLoanFrac_ne_outer_peek env L Γ Γ_symB S γt hne hns _ F v_llbc) $$ Hfrac with
      ⟨%⟨hne_v, hno_v⟩, Hfrac⟩
    irevert Hown
    rw [evalTyAppPreds_poly_ownNoAddr_typeVar_core env.hκ.toInstCtx hres hrl htrs hgp harg γt hne_v hno_v]
    iintro Hown
    icases ih hsz hwf_a $$ [Hown Hfrac] with ⟨%t', %p', %τ_sub, %v_sub, %repl, %hpure, Ht', Hw, Hfrac'⟩
    · iframe Hown Hfrac
    iexists t', p', τ_sub, v_sub, repl; isplitr; · { ipureintro; exact hpure }
    isplitl [Ht']; · iexact Ht'
    isplitl [Hw]
    · iintro %u Hu
      have hrepl := srj_ownValCtxShape_repl_ne_outer hne hns hpure.2.2.2 u
      rw [evalTyAppPreds_poly_ownNoAddr_typeVar_core env.hκ.toInstCtx hres hrl htrs hgp harg γt hrepl.1 hrepl.2]
      iapply Hw; iexact Hu
    · iexact Hfrac'
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid _ hfuelNA _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    icases (srj_ownValLoanFrac_ne_outer_peek env L Γ Γ_symB S γt hne hns _ F v_llbc) $$ Hfrac with
      ⟨%⟨hne_v, hno_v⟩, Hfrac⟩
    have hown_eq := evalTyAppPreds_poly_ownNoAddr_adtAlias_core env.hκ.toInstCtx
      hres hrl htrs hgp hadt hkind hct hres_mid γt hne_v hno_v
    dsimp only at hown_eq
    icases ih hsz (srj_adt_sub_wf env.hκ.toInstCtx hwf_root hrl htrs hct) $$ [Hown Hfrac] with
      ⟨%t', %p', %τ_sub, %v_sub, %repl, %hpure, Ht', Hw, Hfrac'⟩
    · isplitl [Hown]; · { iapply (hfuelNA γt v_llbc).mp; rw [← hown_eq]; iexact Hown }; iexact Hfrac
    iexists t', p', τ_sub, v_sub, repl; isplitr; · { ipureintro; exact hpure }
    isplitl [Ht']; · iexact Ht'
    isplitl [Hw]
    · iintro %u Hu
      have hrepl := srj_ownValCtxShape_repl_ne_outer hne hns hpure.2.2.2 u
      have hown_u := evalTyAppPreds_poly_ownNoAddr_adtAlias_core env.hκ.toInstCtx
        hres hrl htrs hgp hadt hkind hct hres_mid γt hrepl.1 hrepl.2
      dsimp only at hown_u; rw [hown_u]
      iapply (hfuelNA γt (repl u)).mpr; iapply Hw; iexact Hu
    · iexact Hfrac'
  | patternPoly _ _ _ _ _ _ _ hfNA _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    icases ih hsz (srj_poly_same_args_wf hwf_root) $$ [Hown Hfrac] with
      ⟨%t', %p', %τ_sub, %v_sub, %repl, %hpure, Ht', Hw, Hfrac'⟩
    · isplitl [Hown]; · { iapply (hfNA γt v_llbc).mp; iexact Hown }; iexact Hfrac
    iexists t', p', τ_sub, v_sub, repl; isplitr; · { ipureintro; exact hpure }
    isplitl [Ht']; · { iexact Ht' }; isplitl [Hw]
    · iintro %u Hu; iapply (hfNA γt (repl u)).mpr; iapply Hw; iexact Hu
    · iexact Hfrac'
  | @patternSym base pat _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩; rw [symCtxTraversesSized_pattern_iff env hne] at hsz
    icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat v_llbc hnot).mp $$ Hfrac with Hfrac_b
    icases ih hsz hwf_root $$ [Hown Hfrac_b] with ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨hc', hwf', hsz', hsh'⟩, Ht', Hw, Hfrac_b'⟩
    · iframe Hown Hfrac_b
    iexists t', p', τ_sub, v_sub, repl; isplitr; · { ipureintro; exact ⟨hc', hwf', hsz', .pattern hne hnoLS hsh'⟩ }
    isplitl [Ht']; · { iexact Ht' }; isplitl [Hw]; · { iexact Hw }
    · iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat v_llbc hnot).mpr; iexact Hfrac_b'
  | @structTuple τs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup _ _ hlen2 _ hcf _ =>
    exact hstruct (fun _ _ h => by cases h)
      (fun hnt => by cases C <;> first | exact absurd rfl hne | exact absurd rfl (hnt _ _ _) | (unfold SymCtxTraversesSized at hsz; simp [ovsStripPatternsCore] at hsz))
      (by rintro pre C_i post τ_mid rfl hτm; unfold SymCtxTraversesSized at hsz; simpa [ovsStripPatternsCore, hτm] using hsz)
      (fun es vs => OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F es τs vs)
      (fun hft h1 h2 h3 h4 h5 => hft ▸ .tuple h1 h2 h3 h4 h5)
      hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hlen2 hcf hwf_root
  | structAdt hst hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup _ _ hlen2 hno_e _ hcf _ =>
    exact hstruct (fun _ _ h => by cases h)
      (fun hnt => by
        cases C with
        | hole => exact absurd rfl hne
        | tuple _ _ _ => exact absurd rfl (hnt _ _ _)
        | variant _ _ _ _ _ _ =>
          unfold SymCtxTraversesSized at hsz; dsimp only [ovsStripPatternsCore] at hsz
          split at hsz; { rename_i he; subst he; rw [hno_e] at hsz; exact hsz }; exact hsz
        | _ => unfold SymCtxTraversesSized at hsz; simp [ovsStripPatternsCore] at hsz)
      (by rintro pre C_i post τ_mid rfl hτm; exact symCtxTraversesSized_tuple_adt_step env hsz hst hτm)
      (fun es vs => OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F es _ _ _ _ _ vs hst)
      (fun hft h1 h2 h3 h4 h5 => .struct (hft ▸ hst) h1 h2 h3 h4 h5)
      hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hlen2 hcf hwf_root
  | enumAdt hres hrl htrs hgp hadt hkind hct hnone hnb hnu henum_ty _ hno_s hex_v _ hcompat_v _ =>
    exact henum hsz hno_s
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hres, hrl, htrs, hgp, hadt, hkind, hct, hnone, hnb, hnu, henum_ty,
        fun vid d vTys hen =>
          let ⟨vName, vFields, var, vSized, vHead, hvf, hvm, hvty, _, hl2⟩ := hex_v vid d vTys hen
          ⟨vName, vFields, var, hvf, hvm, hl2, hcompat_v vid d vTys vName vFields var vSized vHead hen hvf hvm hvty⟩⟩ hwf_root
  | array hres hrl htrs hgp harr _ _ _ _ _ _ _ hcomp_el _ =>
    exact harray hsz hres hrl htrs hgp harr hcomp_el (srj_poly_same_args_wf hwf_root)
  | refMut hres hrl htrs hgp _ hcomp_in _ =>
    exact hrefMut hsz hres hrl htrs hgp hcomp_in (srj_poly_same_args_wf hwf_root)
  | box hres hrl htrs hgp _ hcomp_in _ =>
    obtain ⟨rty_c, hrc⟩ := hcomp_in.resolve?_ok
    refine hbox hsz hcomp_in (srj_poly_same_args_wf hwf_root) fun p_heap inner_v => ?_
    rw [evalTyAppPreds_poly_ownNoAddr_box env.hκ.toInstCtx hres hrl htrs hgp γt p_heap inner_v]
    iintro ⟨%bid, %subSz, %subAl, %hpure, Htok, Hin⟩
    have hlay_c : rty_c.ty.layout? T = some (.Sized subSz subAl) := by have hm := hpure.2.2.2.2.2; rw [hrc] at hm; exact hm
    isplitr; · { ipureintro; exact ⟨rty_c, subSz, subAl, hrc, hlay_c⟩ }
    isplitl [Hin]; · iexact Hin
    iintro %u Hu; rw [evalTyAppPreds_poly_ownNoAddr_box env.hκ.toInstCtx hres hrl htrs hgp γt p_heap u]
    iexists bid, subSz, subAl; isplitr [Htok Hu]; · { ipureintro; exact hpure }; iframe Htok Hu
  | adtBox hres hrl htrs hgp hadt hna hct hnone hbx ht0 _ hcomp_in _ =>
    obtain ⟨rty_c, hrc⟩ := hcomp_in.resolve?_ok
    refine hbox hsz hcomp_in (srj_poly_same_args_wf hwf_root) fun p_heap inner_v => ?_
    rw [evalTyAppPreds_poly_ownNoAddr_adtBox env.hκ.toInstCtx hres hrl htrs hgp hadt hna hct hnone hbx ht0 γt p_heap inner_v]
    iintro ⟨%bid, %subSz, %subAl, %hpure, Htok, Hin⟩
    have hlay_c : rty_c.ty.layout? T = some (.Sized subSz subAl) := by have hm := hpure.2.2.2.2.2; rw [hrc] at hm; exact hm
    isplitr; · { ipureintro; exact ⟨rty_c, subSz, subAl, hrc, hlay_c⟩ }
    isplitl [Hin]; · iexact Hin
    iintro %u Hu; rw [evalTyAppPreds_poly_ownNoAddr_adtBox env.hκ.toInstCtx hres hrl htrs hgp hadt hna hct hnone hbx ht0 γt p_heap u]
    iexists bid, subSz, subAl; isplitr [Htok Hu]; · { ipureintro; exact hpure }; iframe Htok Hu
  | hiResolved hleaf₀ heq₀ => exact False.elim (symCtxTraversesSized_leafOrOpaque_false env hne (hleaf₀.of_regionShapeEq heq₀) hsz)
  | refShr | rawPtr | fnPtr | never | slice => exact False.elim (symCtxTraversesSized_nonContainer_false env hne trivial hsz)
  | unsafeCell hno_s hno_e => exact False.elim (symCtxTraversesSized_leafOrOpaque_false env hne (τ := .adt _ _ _ _ _) ⟨hno_s, hno_e⟩ hsz)

private def SrjNoAddrAddrHopGoal (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (C : SymValCtx) : Prop :=
  ∀ (τ : SymTy) (t_root : TyApp) (F : BorShrFracMap) (v_llbc : LLBCVal),
    C.hasAddrHop = true → C.insideLoanShr = false →
    SymCtxTraversesSized env C τ → SymTyAppCompat env τ t_root →
    (TyApp.TraitRefsWf T pc.env.prog t_root ∧ TyAppNoCycleStubs t_root) →
    SrjNoAddrAddrHopOut env L Γ Γ_symB S γt C F v_hole v_llbc τ t_root

private theorem srj_ownValNoAddr_addrHop_focus_and_shape_wf (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (C : SymValCtx) (τ : SymTy) (t_root : TyApp) (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal)
    (haddr : C.hasAddrHop = true) (hns : C.insideLoanShr = false)
    (hsz : SymCtxTraversesSized env C τ) (hcomp : SymTyAppCompat env τ t_root)
    (hwf_root : TyApp.TraitRefsWf T pc.env.prog t_root ∧ TyAppNoCycleStubs t_root) :
    SrjNoAddrAddrHopOut env L Γ Γ_symB S γt C F v_hole v_llbc τ t_root := by
  suffices h : SrjNoAddrAddrHopGoal env L Γ Γ_symB S γt v_hole C from
    h τ t_root F v_llbc haddr hns hsz hcomp hwf_root
  clear haddr hns hsz hcomp hwf_root τ t_root F v_llbc
  induction C with
  | hole => intro _ _ _ _ haddr; simp [SymValCtx.hasAddrHop] at haddr
  | loanShr _ _ _ => intro _ _ _ _ _ hns'; simp [SymValCtx.insideLoanShr] at hns'
  | slice _ _ _ _ _ => intro _ _ _ _ _ _ hsz'; exact False.elim (symCtxTraversesSized_slice_false env hsz')
  | tuple pre C_i post ih_c =>
    intro τ t_root F v_llbc haddr hns hsz hcomp hwf_root
    have haddr_i : C_i.hasAddrHop = true := by simpa [SymValCtx.hasAddrHop] using haddr
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine srj_noAddr_focus_peel_wf env L Γ Γ_symB S γt (by simp) hns F v_hole v_llbc
      (fun {τ_c fTys id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt fields
          mConsts' rTraits' sizedFields head}
          hnoPat _ hsz_step hfrac_iff hsh_mk hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
          htup hlen2 hcompat_fields hwf_c => ?_)
      (fun hsz_c hno_s _ _ => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore, hno_s] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      hsz hcomp hwf_root
    iintro ⟨Hown, Hfrac⟩
    cases hv : v_llbc with
    | tuple vs =>
      irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      icases (hfrac_iff (pre ++ C_i.plug v_hole :: post) vs).mp $$ Hfrac with ⟨%⟨hf_len, hvs_len⟩, Hlist⟩
      have hlt : pre.length < fTys.length := by rw [← hf_len]; simp
      obtain ⟨τ_mid, hτ_mid⟩ : ∃ m, fTys[pre.length]? = some m := ⟨fTys[pre.length], List.getElem?_eq_getElem hlt⟩
      obtain ⟨τ_pre, τ_post, hft_eq, hτ_pre⟩ := srj_split_list_eq hτ_mid
      have hτ_post : τ_post.length = post.length := by
        rw [hft_eq] at hf_len; simp only [List.length_append, List.length_cons] at hf_len; omega
      have hlt_v : pre.length < vs.length := by rw [hvs_len]; simp
      obtain ⟨v_mid, hv_mid⟩ : ∃ m, vs[pre.length]? = some m := ⟨vs[pre.length], List.getElem?_eq_getElem hlt_v⟩
      obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := srj_split_list_eq hv_mid
      have hvs_post : vs_post.length = post.length := by
        simp only [List.length_append, List.length_cons] at hvs_len; omega
      have hlt_f : pre.length < fields.length := hlen2 ▸ hlt
      let fieldApps := fields.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
      have hlt_fa : pre.length < fieldApps.length := by simp [fieldApps, hlt_f]
      obtain ⟨ti, hti⟩ : ∃ t, fieldApps[pre.length]? = some t := ⟨fieldApps[pre.length], List.getElem?_eq_getElem hlt_fa⟩
      obtain ⟨f_pre, f_post, hfa_eq, hf_pre⟩ := srj_split_list_eq hti
      have hcomp_i := hcompat_fields pre.length τ_mid ti hτ_mid hti
      have hwf_i := srj_adt_field_getElem?_wf env.hκ.toInstCtx hwf_c hrl htrs hct hti
      have hsz_i := hsz_step pre C_i post τ_mid rfl hτ_mid
      irevert Hown
      rw [srj_poly_ownNoAddr_struct env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup γt (vs_pre ++ v_mid :: vs_post)]
      iintro ⟨%hlen_fvs, HnoList⟩
      irevert HnoList
      rw [(show fields.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) = fieldApps from rfl), hfa_eq]
      iintro HnoList
      icases (srj_evalOwnNoAddrList_focus env.hκ.toInstCtx γt (hf_pre.trans hvs_pre.symm)) $$ HnoList with ⟨Hown_mid, Hwand_outer⟩
      irevert Hlist; rw [hft_eq]; iintro Hlist
      icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
        τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mp $$ Hlist with ⟨Hfrac_mid, Hfrac_pre, Hfrac_post⟩
      irevert Hfrac_mid; rw [Nat.zero_add]; iintro Hfrac_mid
      icases (ih_c τ_mid ti (F.atIdx pre.length) v_mid haddr_i hns_i hsz_i hcomp_i hwf_i) $$ [Hown_mid Hfrac_mid] with
        ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hwf', hsz', hsh'⟩, Ht', Hw_i, Hfrac_mid'⟩
      · iframe Hown_mid Hfrac_mid
      iexists t', p', τ_sub, v_sub, (fun u => .tuple (vs_pre ++ repl_i u :: vs_post))
      isplitr; · { ipureintro; exact ⟨hc', hwf', hsz', hsh_mk hft_eq hτ_pre hτ_post hvs_pre hvs_post hsh'⟩ }
      isplitl [Ht']; · iexact Ht'
      isplitl [Hwand_outer Hw_i]
      · iintro %u Hu
        rw [srj_poly_ownNoAddr_struct env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup γt (vs_pre ++ repl_i u :: vs_post)]
        isplitr; · { ipureintro; simpa [hvs_pre] using hlen_fvs }
        rw [(show fields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) = fieldApps from rfl), hfa_eq]
        iapply Hwand_outer; iapply Hw_i; iexact Hu
      · iapply (hfrac_iff (pre ++ C_i.plug v_hole :: post) (vs_pre ++ v_mid :: vs_post)).mpr
        isplitr; · { ipureintro; exact ⟨hf_len, hvs_len⟩ }
        rw [hft_eq]
        iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mpr
        rw [Nat.zero_add]; iframe Hfrac_mid' Hfrac_pre Hfrac_post
    | _ =>
      iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      iapply (srj_ownValLoanFrac_tuple_of_not_tuple env L Γ Γ_symB S γt F _ τ_c v_llbc hnoPat
        (fun vs h => by rw [hv] at h; cases h))
      rw [hv]; iexact Hfrac
  | variant tid vid disc pre C_i post ih_c =>
    intro τ t_root F v_llbc haddr hns hsz hcomp hwf_root
    have haddr_i : C_i.hasAddrHop = true := by simpa [SymValCtx.hasAddrHop] using haddr
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine srj_noAddr_focus_peel_wf env L Γ Γ_symB S γt (by simp) hns F v_hole v_llbc
      (fun _ hnot_tup => False.elim (hnot_tup (fun _ _ _ h => by cases h)))
      (fun {id_s rs ts cs trs id tyApps cArgs trArgs} hsz_c _ hex_enum hwf_c => ?_)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      hsz hcomp hwf_root
    obtain ⟨rty, rTys, rTrs, declId, tArgs, cArgs', trArgs', adt, variants, mConsts', rTraits',
      vmap, dt, disc_m, size, align, hres, hrl, htrs, hgp, hadt, hkind, hct, hnone, hnotBox, hnotUC,
      henum, hv_all⟩ := hex_enum
    iintro ⟨Hown, Hfrac⟩
    have hid_eq : tid = id_s := by
      unfold SymCtxTraversesSized at hsz_c; dsimp only [ovsStripPatternsCore] at hsz_c
      by_cases h : tid = id_s
      · exact h
      · simp [h] at hsz_c
    subst hid_eq
    have henum_some : ∃ vTys, enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs = some vTys := by
      unfold SymCtxTraversesSized at hsz_c; dsimp only [ovsStripPatternsCore] at hsz_c
      simp only [↓reduceIte] at hsz_c
      cases he : enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs with
      | none => simp [he] at hsz_c
      | some vTys => exact ⟨vTys, rfl⟩
    obtain ⟨vTys, henum_ty⟩ := henum_some
    obtain ⟨vName, vFields, var, hvf, hvm, hlen2, hcompat_v⟩ := hv_all vid disc vTys henum_ty
    cases hv : v_llbc with
    | variant d' vs =>
      irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      icases (srj_ownValLoanFrac_variant_disc_eq env L Γ Γ_symB S γt F tid vid disc d'
        (pre ++ C_i.plug v_hole :: post) rs ts cs trs vs) $$ Hfrac with %hdisc_eq
      subst hdisc_eq
      icases (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc
        (pre ++ C_i.plug v_hole :: post) rs ts cs trs vs henum_ty).mp $$ Hfrac with ⟨%⟨hf_len, hvs_len⟩, Hlist⟩
      have hlt : pre.length < vTys.length := by rw [← hf_len]; simp
      obtain ⟨τ_mid, hτ_mid⟩ : ∃ m, vTys[pre.length]? = some m := ⟨vTys[pre.length], List.getElem?_eq_getElem hlt⟩
      obtain ⟨τ_pre, τ_post, hvt_eq, hτ_pre⟩ := srj_split_list_eq hτ_mid
      have henum_ty' := henum_ty; rw [hvt_eq] at henum_ty'
      have hτ_post : τ_post.length = post.length := by
        rw [hvt_eq] at hf_len; simp only [List.length_append, List.length_cons] at hf_len; omega
      have hlt_v : pre.length < vs.length := by rw [hvs_len]; simp
      obtain ⟨v_mid, hv_mid⟩ : ∃ m, vs[pre.length]? = some m := ⟨vs[pre.length], List.getElem?_eq_getElem hlt_v⟩
      obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := srj_split_list_eq hv_mid
      have hvs_post : vs_post.length = post.length := by
        simp only [List.length_append, List.length_cons] at hvs_len; omega
      have hlt_f : pre.length < vFields.length := hlen2 ▸ hlt
      let vFieldApps := vFields.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
      have hlt_fa : pre.length < vFieldApps.length := by simp [vFieldApps, hlt_f]
      obtain ⟨ti, hti⟩ : ∃ t, vFieldApps[pre.length]? = some t := ⟨vFieldApps[pre.length], List.getElem?_eq_getElem hlt_fa⟩
      obtain ⟨f_pre, f_post, hfa_eq, hf_pre⟩ := srj_split_list_eq hti
      have hcomp_i := hcompat_v pre.length τ_mid ti hτ_mid hti
      have hwf_i := srj_adt_field_getElem?_wf env.hκ.toInstCtx hwf_c hrl htrs hct hti
      have hsz_i : SymCtxTraversesSized env C_i τ_mid :=
        symCtxTraversesSized_variant_adt_step env hsz_c henum_ty hτ_mid
      irevert Hown
      rw [srj_poly_ownNoAddr_enum env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC henum hvf hvm γt (vs_pre ++ v_mid :: vs_post)]
      iintro ⟨%hlen_fvs, HnoList⟩
      irevert HnoList
      rw [(show vFields.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) = vFieldApps from rfl), hfa_eq]
      iintro HnoList
      icases (srj_evalOwnNoAddrList_focus env.hκ.toInstCtx γt (hf_pre.trans hvs_pre.symm)) $$ HnoList with ⟨Hown_mid, Hwand_outer⟩
      irevert Hlist; rw [hvt_eq]; iintro Hlist
      icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
        τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mp $$ Hlist with ⟨Hfrac_mid, Hfrac_pre, Hfrac_post⟩
      irevert Hfrac_mid; rw [Nat.zero_add]; iintro Hfrac_mid
      icases (ih_c τ_mid ti (F.atIdx pre.length) v_mid haddr_i hns_i hsz_i hcomp_i hwf_i) $$ [Hown_mid Hfrac_mid] with
        ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hwf', hsz', hsh'⟩, Ht', Hw_i, Hfrac_mid'⟩
      · iframe Hown_mid Hfrac_mid
      iexists t', p', τ_sub, v_sub, (fun u => .variant disc (vs_pre ++ repl_i u :: vs_post))
      isplitr; · { ipureintro; exact ⟨hc', hwf', hsz', .variant henum_ty' hτ_pre hτ_post hvs_pre hvs_post hsh'⟩ }
      isplitl [Ht']; · iexact Ht'
      isplitl [Hwand_outer Hw_i]
      · iintro %u Hu
        rw [srj_poly_ownNoAddr_enum env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC henum hvf hvm γt (vs_pre ++ repl_i u :: vs_post)]
        isplitr; · { ipureintro; simpa [hvs_pre] using hlen_fvs }
        rw [(show vFields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) = vFieldApps from rfl), hfa_eq]
        iapply Hwand_outer; iapply Hw_i; iexact Hu
      · iapply (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc
          (pre ++ C_i.plug v_hole :: post) rs ts cs trs (vs_pre ++ v_mid :: vs_post) henum_ty').mpr
        isplitr; · { ipureintro; exact ⟨by simpa [hvt_eq] using hf_len, hvs_len⟩ }
        iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mpr
        rw [Nat.zero_add]; iframe Hfrac_mid' Hfrac_pre Hfrac_post
    | _ =>
      iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      iapply (srj_ownValLoanFrac_variant_of_not_variant env L Γ Γ_symB S γt F tid vid disc _
        (.adt _ _ _ _ _) v_llbc (fun _ _ h => by cases h) (fun d vs h => by rw [hv] at h; cases h))
      rw [hv]; iexact Hfrac
  | array et pre C_i post ih_c =>
    intro τ t_root F v_llbc haddr hns hsz hcomp hwf_root
    have haddr_i : C_i.hasAddrHop = true := by simpa [SymValCtx.hasAddrHop] using haddr
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine srj_noAddr_focus_peel_wf env L Γ Γ_symB S γt (by simp) hns F v_hole v_llbc
      (fun _ hnot_tup => False.elim (hnot_tup (fun _ _ _ h => by cases h)))
      (fun hsz_c _ _ _ => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun {elemTy len id elem tyApps cArgs trArgs rty rTys rTrs count mElem mCount}
          hsz_c hres hrl htrs hgp harr hcomp_el hwf_el => ?_)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      hsz hcomp hwf_root
    iintro ⟨Hown, Hfrac⟩
    cases hv : v_llbc with
    | array vs =>
      irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et elemTy
        (pre ++ C_i.plug v_hole :: post) len vs).mp $$ Hfrac with ⟨%⟨hlen_es, hvs_len⟩, Hlist⟩
      have hlt_v : pre.length < vs.length := by rw [hvs_len]; simp
      obtain ⟨v_mid, hv_mid⟩ : ∃ m, vs[pre.length]? = some m := ⟨vs[pre.length], List.getElem?_eq_getElem hlt_v⟩
      obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := srj_split_list_eq hv_mid
      have hvs_post : vs_post.length = post.length := by
        simp only [List.length_append, List.length_cons] at hvs_len; omega
      have hlen_rep : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
      have hlen_eq' : len = pre.length + 1 + post.length := hlen_es.symm.trans hlen_rep
      have hvs_len' : (vs_pre ++ v_mid :: vs_post).length = pre.length + 1 + post.length := by
        simp [hvs_pre, hvs_post]; omega
      irevert Hown
      rw [srj_poly_ownNoAddr_array env.hκ.toInstCtx hres hrl htrs hgp harr γt (vs_pre ++ v_mid :: vs_post)]
      iintro ⟨%hlen_mC, HnoList⟩
      irevert HnoList
      rw [hvs_len', ovs_replicate_split (TyApp.poly elem tyApps cArgs trArgs) pre.length post.length]
      iintro HnoList
      icases (srj_evalOwnNoAddrList_focus env.hκ.toInstCtx γt (by simp [hvs_pre])) $$ HnoList with ⟨Hown_mid, Hwand_outer⟩
      irevert Hlist; rw [hlen_rep, ovs_replicate_split elemTy pre.length post.length]; iintro Hlist
      icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
        (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
        vs_pre v_mid vs_post (by simp) hvs_pre).mp $$ Hlist with ⟨Hfrac_mid, Hfrac_pre, Hfrac_post⟩
      irevert Hfrac_mid; rw [Nat.zero_add]; iintro Hfrac_mid
      have hsz_i : SymCtxTraversesSized env C_i elemTy := symCtxTraversesSized_array_step env hsz_c
      icases (ih_c elemTy (.poly elem tyApps cArgs trArgs) (F.atIdx pre.length) v_mid haddr_i hns_i hsz_i hcomp_el hwf_el) $$
        [Hown_mid Hfrac_mid] with ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hwf', hsz', hsh'⟩, Ht', Hw_i, Hfrac_mid'⟩
      · iframe Hown_mid Hfrac_mid
      iexists t', p', τ_sub, v_sub, (fun u => .array (vs_pre ++ repl_i u :: vs_post))
      isplitr
      · ipureintro; refine ⟨hc', hwf', hsz', ?_⟩; rw [hlen_eq']; exact .array hvs_pre hvs_post hsh'
      isplitl [Ht']; · iexact Ht'
      isplitl [Hwand_outer Hw_i]
      · iintro %u Hu
        rw [srj_poly_ownNoAddr_array env.hκ.toInstCtx hres hrl htrs hgp harr γt (vs_pre ++ repl_i u :: vs_post)]
        isplitr; · { ipureintro; simpa [hvs_pre] using hlen_mC }
        have hlen_u : (vs_pre ++ repl_i u :: vs_post).length = pre.length + 1 + post.length := by
          simp [hvs_pre, hvs_post]; omega
        rw [hlen_u, ovs_replicate_split (TyApp.poly elem tyApps cArgs trArgs) pre.length post.length]
        iapply Hwand_outer; iapply Hw_i; iexact Hu
      · iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et elemTy
          (pre ++ C_i.plug v_hole :: post) len (vs_pre ++ v_mid :: vs_post)).mpr
        isplitr; · { ipureintro; exact ⟨hlen_es, hvs_len⟩ }
        rw [hlen_rep, ovs_replicate_split elemTy pre.length post.length]
        iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
          vs_pre v_mid vs_post (by simp) hvs_pre).mpr
        rw [Nat.zero_add]; iframe Hfrac_mid' Hfrac_pre Hfrac_post
    | _ =>
      iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      iapply (srj_ownValLoanFrac_array_of_not_array env L Γ Γ_symB S γt F et _ (.array _ _) v_llbc
        (fun _ _ h => by cases h) (fun vs h => by rw [hv] at h; cases h))
      rw [hv]; iexact Hfrac
  | box C_i _ =>
    intro τ t_root F v_llbc _ hns hsz hcomp hwf_root
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine srj_noAddr_focus_peel_wf env L Γ Γ_symB S γt (by simp) hns F v_hole v_llbc
      (fun _ hnot_tup => False.elim (hnot_tup (fun _ _ _ h => by cases h)))
      (fun hsz_c _ _ _ => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun {innerTy t_c t_in} hsz_c hcomp_in hwf_in hbox_acc => ?_)
      hsz hcomp hwf_root
    iintro ⟨Hown, Hfrac⟩
    cases hv : v_llbc with
    | box p_heap inner_v =>
      irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      icases (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).mp $$ Hfrac with Hfrac_in
      icases (hbox_acc p_heap inner_v) $$ Hown with ⟨%hsz_app_in, Hown_in, Hwand_outer⟩
      have hsz_i : SymCtxTraversesSized env C_i innerTy := by
        simpa [SymCtxTraversesSized, ovsStripPatternsCore] using hsz_c
      icases (srj_ownValPlace_focus_and_shape_wf env L Γ Γ_symB S γt C_i innerTy t_in p_heap F.atInner
        v_hole inner_v hns_i hsz_i hcomp_in hwf_in hsz_app_in) $$ [Hown_in Hfrac_in] with
        ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hwf', hsz', hsh'⟩, Ht', Hw_i, Hfrac_in'⟩
      · iframe Hown_in Hfrac_in
      iexists t', p', τ_sub, v_sub, (fun u => .box p_heap (repl_i u))
      isplitr; · { ipureintro; exact ⟨hc', hwf', hsz', .box hsh'⟩ }
      isplitl [Ht']; · iexact Ht'
      isplitl [Hwand_outer Hw_i]
      · iintro %u Hu; iapply Hwand_outer; iapply Hw_i; iexact Hu
      · iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).mpr
        iexact Hfrac_in'
    | _ =>
      iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      iapply (srj_ownValLoanFrac_box_of_not_box env L Γ Γ_symB S γt F _ (.box _) v_llbc
        (fun _ _ h => by cases h) (fun p v h => by rw [hv] at h; cases h))
      rw [hv]; iexact Hfrac
  | borrowMut ℓ C_i _ =>
    intro τ t_root F v_llbc _ hns hsz hcomp hwf_root
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine srj_noAddr_focus_peel_wf env L Γ Γ_symB S γt (by simp) hns F v_hole v_llbc
      (fun _ hnot_tup => False.elim (hnot_tup (fun _ _ _ h => by cases h)))
      (fun hsz_c _ _ _ => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      (fun {ρ innerTy id inner tyApps cArgs trArgs rty rTys rTrs}
          hsz_c hres hrl htrs hgp hcomp_in hwf_in => ?_)
      (fun hsz_c => by unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c)
      hsz hcomp hwf_root
    iintro ⟨Hown, Hfrac⟩
    have hsz_pair : isUnsizedTarget env innerTy = false ∧ SymCtxTraversesSized env C_i innerTy := by
      unfold SymCtxTraversesSized at hsz_c; simp only [ovsStripPatternsCore] at hsz_c; exact hsz_c
    irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
    icases (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ
        (C_i.plug v_hole) ρ innerTy v_llbc hsz_pair.1).mp $$ Hfrac with ⟨%v_in, %hv_eq, Hfrac_in⟩
    subst hv_eq
    irevert Hown; rw [evalTyAppPreds_poly_ownNoAddr_refMut env.hκ.toInstCtx hres hrl htrs hgp γt (L ℓ) v_in]
    iintro ⟨%p_mid, #Haddr, Hown_in⟩
    icases (srj_ownValPlace_focus_and_shape_wf env L Γ Γ_symB S γt C_i innerTy (.poly inner tyApps cArgs trArgs)
      p_mid F.atInner v_hole v_in hns_i hsz_pair.2 hcomp_in hwf_in (hcomp_in.sized_layout hsz_pair.1)) $$
      [Hown_in Hfrac_in] with ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hwf', hsz', hsh'⟩, Ht', Hw_i, Hfrac_in'⟩
    · iframe Hown_in Hfrac_in
    iexists t', p', τ_sub, v_sub, (fun u => .borrowMut (L ℓ) (repl_i u))
    isplitr; · { ipureintro; exact ⟨hc', hwf', hsz', .borrowMut hsz_pair.1 hsh'⟩ }
    isplitl [Ht']; · iexact Ht'
    isplitr [Hfrac_in']
    · iintro %u Hu
      rw [evalTyAppPreds_poly_ownNoAddr_refMut env.hκ.toInstCtx hres hrl htrs hgp γt (L ℓ) (repl_i u)]
      iexists p_mid; isplitr; · { iexact Haddr }; iapply Hw_i; iexact Hu
    · iapply (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ
        (C_i.plug v_hole) ρ innerTy (.borrowMut (L ℓ) v_in) hsz_pair.1).mpr
      iexists v_in; isplitr; · { ipureintro; rfl }; iexact Hfrac_in'

/-- `[P1-1]` Unaddressed (`ownNoAddr`) 1-hole focusing across at least one `.box` / `.borrowMut` hop
    (`C.hasAddrHop = true`), threading `TraitRefsWf ∧ TyAppNoCycleStubs` and `SrjSizedApp` down
    to the concrete placed sub-value `(t', p')` without `hcompatWf`. -/
theorem srj_ownValNoAddr_addrHop_focus_acc_wf (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C : SymValCtx} {τ : SymTy} {t_root : TyApp}
    {F : BorShrFracMap} {v_sym v_hole : SymVal} {v_llbc : LLBCVal}
    (haddr : C.hasAddrHop = true) (hns : C.insideLoanShr = false)
    (hsz : SymCtxTraversesSized env C τ) (hcomp : SymTyAppCompat env τ t_root)
    (hwf_root : TyApp.TraitRefsWf T pc.env.prog t_root ∧ TyAppNoCycleStubs t_root)
    (hplug : v_sym = C.plug v_hole) :
    (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
      ∃ (t' : TyApp) (p' : MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
        ⌜SymTyAppCompat env τ_sub t' ∧
          (TyApp.TraitRefsWf T pc.env.prog t' ∧ TyAppNoCycleStubs t') ∧
          SrjSizedApp env t' ∧ OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl⌝ ∗
        (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub' -∗
          (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt (repl v_sub') ∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') τ (repl v_sub')) := by
  subst hplug; iintro H
  icases (srj_ownValNoAddr_addrHop_focus_and_shape_wf env L Γ Γ_symB S γt C τ t_root F v_hole v_llbc
    haddr hns hsz hcomp hwf_root) $$ H with
    ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨hc', hwf', hsz', hsh'⟩, Ht', Hwand_pl, Hfrac⟩
  icases (OwnValLoanFrac_focus_ctx hsh' Γ Γ_symB γt F v_hole) $$ Hfrac with ⟨Hfrac_sub, Hwand_fr⟩
  iexists t', p', τ_sub, v_sub, repl
  isplitr; · { ipureintro; exact ⟨hc', hwf', hsz', hsh'⟩ }
  isplitl [Ht']; · iexact Ht'
  isplitl [Hfrac_sub]; · iexact Hfrac_sub
  iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hu_pl Hu_fr
  isplitl [Hwand_pl Hu_pl]; · { iapply Hwand_pl; iexact Hu_pl }
  · iapply Hwand_fr; · { ipureintro; exact hctx }; · iexact Hu_fr

/-! ### 2.3 `LocalHoleDeinitOk`, `AnonModeBWeakenDeinitOk`, & Mode-A/B `LocalHoleMovePayloadOk` (`[P1-1]`) -/

theorem srj_ownPlace_deinit_to_bot
    (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc SemCtx.empty)
    (hDeinit : InstCtxDeinitOk κ)
    {t' : TyApp} {rty' : ResolvedTy} {sz' : Size} {al' : Align}
    (htr' : TyApp.TraitRefsWf T pc.env.prog t') (hnc' : TyAppNoCycleStubs t')
    (hres₀' : TyApp.resolve? T pc κ t' false 64 = .ok rty')
    (hlay' : rty'.ty.layout? T = some (.Sized sz' al'))
    (γt : LLBCThreadId) (p' : MrPlace) {v_sub : LLBCVal} (hno_sub : v_sub.hasNoLoans = true) :
    (evalTyAppPreds κ t').ownPlace γt p' v_sub ⊢@{IProp GF}
      (evalTyAppPreds κ t').ownPlace γt p' .bot := by
  have hwf' := TyApp.resolve?_wf pc κ htr' hres₀'
  have hsized' : rty'.pointee.layout.isSized = true := by
    have hl := hwf'.layout_eq; rw [hlay'] at hl; rw [(Option.some.inj hl).symm]; rfl
  conv => lhs; rw [evalTyAppPreds_ownPlace]
  exact (deinit_evalOwnPlace_with hFuel κ hDeinit t' rty' htr' hnc'
    (TyApp.resolve?_allowPo_mono pc κ hres₀') γt p' v_sub hno_sub 64).trans
    (evalTyAppPreds_ownPlace_bot κ hres₀' γt p' hsized').mpr

/-- Non-vacuous stack-hole deinitialization witness for `.localHole x C` (`[P1-1]`):
    carries `BundleFuelStable`, `InstCtxDeinitOk`, and either `C = .hole` or
    `(SymCtxTraversesSized ∨ (insideBorrowMut = false ∧ hasNoSlice = true)) ∧ SymPolyTyCompat`,
    with ZERO `hcompatWf` universal quantification. -/
structure LocalHoleDeinitOk (sc : CharonStateCtx T GF Eff pc krate fd)
    (C : SymValCtx) (τ_x : SymTy) (pty : PolyTyId) : Prop where
  hFuel : BundleFuelStable T pc.bundle
  hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx
  nested : C = .hole ∨
    ((SymCtxTraversesSized sc.env C τ_x ∨ (C.insideBorrowMut = false ∧ C.hasNoSlice = true)) ∧
     SymPolyTyCompat sc.env τ_x pty)

theorem LocalHoleDeinitOk.of_hole (sc : CharonStateCtx T GF Eff pc krate fd)
    (hFuel : BundleFuelStable T pc.bundle) (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (τ_x : SymTy) (pty : PolyTyId) : LocalHoleDeinitOk sc .hole τ_x pty :=
  ⟨hFuel, hDeinit, Or.inl rfl⟩

/-- `weakenToBot` `BoxDerefPtrCoherence` liveness side-condition (`[P1-2]`). -/
structure WriteBotBoxDerefOk (_env : HiTypeEnv T GF Eff pc) (_fr : StackFrame (BasicMem T))
    (_localPty? : LocalId → Option PolyTyId) (_Ω Ω' : SymState) (_h : SymHole) : Prop where
  alive' : Ω'.boxDerefPtrsAlive

theorem WriteBotBoxDerefOk.of_anon (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId) {Ω Ω' : SymState} (u : LLBC.Unnamed) (C : SymValCtx)
    (halive' : Ω'.boxDerefPtrsAlive) :
    WriteBotBoxDerefOk env fr localPty? Ω Ω' (.anonHole u C) :=
  ⟨halive'⟩

/-- `moveToAnon (.localHole x C)` `BoxDerefPtrCoherence` liveness & root/no-ptr side-condition. -/
structure MoveLocalToAnonBoxDerefOk (_env : HiTypeEnv T GF Eff pc) (_fr : StackFrame (BasicMem T))
    (_localPty? : LocalId → Option PolyTyId) (_Ω Ω' : SymState)
    (_x : LocalId) (C : SymValCtx) (v : SymVal) (_u : LLBC.Unnamed) : Prop where
  alive' : Ω'.boxDerefPtrsAlive
  hole_or_no_bdp : C = .hole ∨ boxDerefPtrPlacesInVal v = []

/-- Mode-B nested `.anonHole u C` (`C ≠ .hole`) deinitialization witness parameterized directly
    by the concrete root `t_u : TyApp` (`[P1-1]`, zero universal `TyApp` quantification). -/
structure AnonModeBWeakenDeinitOk (sc : CharonStateCtx T GF Eff pc krate fd)
    (C : SymValCtx) (τ_u : SymTy) (t_u : TyApp) : Prop where
  hFuel : BundleFuelStable T pc.bundle
  hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx
  haddr : C.hasAddrHop = true
  hsz : SymCtxTraversesSized sc.env C τ_u ∨ (C.insideBorrowMut = false ∧ C.hasNoSlice = true)
  hRootWf : TyApp.TraitRefsWf T pc.env.prog t_u ∧ TyAppNoCycleStubs t_u

theorem srj_ndg_of_localHole
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {x : LocalId} {C : SymValCtx} {v_mid : SymVal}
    (hread : (SymHole.localHole x C).read? Ω = some v_mid)
    (hnotInBor : (SymHole.localHole x C).insideBorrowMut = false)
    (hnotBot : C ≠ .hole ∨ v_mid.isBot = false)
    (hnotBM : C ≠ .hole ∨ v_mid.hasBorrows = false ∨
      ((mutBorrowsInVal v_mid).all Ω.hasLoanMut = true ∧
        ∀ cfg, sc.dropRoot? = some cfg → ¬ Ω.containsLoanMut cfg.ptrLoan)) :
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ⊢@{IProp GF}
      ⌜x ≠ 1 ∨ sc.dropRoot? = none⌝ ∗
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω := by
  by_cases hndg : x ≠ 1 ∨ sc.dropRoot? = none
  · iintro Hloc; isplitr; · { ipureintro; exact hndg }; iexact Hloc
  · have hx1 : x = 1 := Decidable.byContradiction fun hne => hndg (Or.inl hne)
    subst hx1
    cases hdg : sc.dropRoot? with
    | none => exact False.elim (hndg (Or.inr hdg))
    | some cfg =>
      simp only [SymHole.read?] at hread
      cases hx : Ω.getLocal? 1 <;> simp [hx] at hread
      rename_i sl; cases sl <;> simp at hread
      rename_i v_old
      have hfold := SymValCtx.extract?_eq_some_iff.mp hread
      have hns_bor : C.insideBorrowMut = false := hnotInBor
      iintro Hloc
      icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount wit.F_loc (some cfg) wit.llbcLoc Ω hx).1 $$ Hloc with ⟨H1, _⟩
      irevert H1; rw [OwnLocalSlot_dropRoot_eq]; unfold DropGlueRootSlot
      cases hv_old : v_old with
      | bot t₀ =>
        exfalso; rw [hv_old] at hfold
        cases C with
        | hole =>
          simp only [SymValCtx.plug_hole] at hfold; subst hfold
          rcases hnotBot with hne | hnb
          · exact hne rfl
          · simp [SymVal.isBot] at hnb
        | _ => simp [SymValCtx.plug] at hfold
      | borrowMut ℓ₀ v_in =>
        rw [hv_old] at hfold
        cases C with
        | hole =>
          simp only [SymValCtx.plug_hole] at hfold; subst hfold
          dsimp only; iintro ⟨_, _, _, %hℓ_eq, _⟩; subst hℓ_eq; iexfalso; ipureintro
          rcases hnotBM with hne | hnb | ⟨hall, hdisj⟩
          · exact hne rfl
          · simp [SymVal.hasBorrows] at hnb
          · have hm : cfg.ptrLoan ∈ mutBorrowsInVal (.borrowMut cfg.ptrLoan v_in) := by
              simp [mutBorrowsInVal]
            have hhas : Ω.hasLoanMut cfg.ptrLoan = true := List.all_eq_true.mp hall _ hm
            exact hdisj cfg hdg ((SymState.hasLoanMut_iff_containsLoanMut Ω cfg.ptrLoan).mp hhas)
        | borrowMut _ _ => simp [SymValCtx.insideBorrowMut] at hns_bor
        | _ => simp [SymValCtx.plug] at hfold
      | _ => dsimp only; iintro ⟨_, _, _, %hf⟩; exact False.elim hf

theorem srj_ndg_of_localHole_noLB
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {x : LocalId} {C : SymValCtx} {v_mid : SymVal}
    (hread : (SymHole.localHole x C).read? Ω = some v_mid)
    (hnotInBor : (SymHole.localHole x C).insideBorrowMut = false)
    (hnotBot : C ≠ .hole ∨ v_mid.isBot = false)
    (hnoLB : v_mid.hasNoLoansOrBorrows = true) :
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ⊢@{IProp GF}
      ⌜x ≠ 1 ∨ sc.dropRoot? = none⌝ ∗
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω :=
  srj_ndg_of_localHole sc γt γf fr Ω env_exec wit hread hnotInBor hnotBot
    (Or.inr (Or.inl ((SymVal.hasNoLoansOrBorrows_iff v_mid).mp hnoLB).2))

theorem srj_deinit_localHole (sc : CharonStateCtx T GF Eff pc krate fd)
    {γt : LLBCThreadId} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec) {F : BorShrFracMap}
    {C : SymValCtx} {τ_x : SymTy} {pty : PolyTyId} {p : MrPlace} {id_a : AllocId}
    {ba : Address} {sz : Size} {al : Align} {rty : ResolvedTy}
    {v_full v_hole : SymVal} {v_llbc : LLBCVal} (ty_b : SymTy)
    (hp : p = stackPlace id_a ba)
    (hres : sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hns : C.insideLoanShr = false) (hplug : v_full = C.plug v_hole)
    (hno : v_hole.hasNoLoans = true) (hnoIgn : v_hole.hasIgnored = false)
    (hdeinit : LocalHoleDeinitOk sc C τ_x pty) :
    OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F p v_full τ_x pty v_llbc ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
        ⌜(C = .hole → v_sub = v_llbc) ∧ OwnValCtxShape sc.env wit.L wit.S C τ_x v_llbc τ_sub v_sub repl⌝ ∗
        OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F p (C.plug (.bot ty_b)) τ_x pty (repl .bot) ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (F.atCtx C) v_hole τ_sub v_sub := by
  subst hp; by_cases hC : C = .hole
  · subst hC; rw [SymValCtx.plug_hole] at hplug; subst v_full; unfold OwnValPlace; iintro ⟨Hfrac, Hown⟩
    icases (srj_hasNoLoans_of_ownValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F v_hole τ_x v_llbc hno hnoIgn) $$ Hfrac with %hno_v
    have hwf := TyApp.resolve?_wf pc sc.env.hκ.toInstCtx (TyApp.traitRefsWf_ofPoly sc.env.hκ.toInstCtx pty)
      ((TyApp.resolve?_ofPoly pc sc.env.hκ.toInstCtx pty false 64).trans hres)
    have hsized : rty.pointee.layout.isSized = true := by
      have hl := hwf.layout_eq; rw [hlay] at hl; rw [(Option.some.inj hl).symm]; rfl
    ihave Hun := (deinit_ownValPlace hdeinit.hFuel sc.env.hκ.toInstCtx hdeinit.hDeinit hres γt (stackPlace id_a ba) v_llbc hno_v) $$ Hown
    ihave Hbot := (ownValPlace_bot_iff_uninit sc.env.hκ.toInstCtx hres γt (stackPlace id_a ba) hsized).mpr $$ Hun
    iexists τ_x, v_llbc, id
    isplitr; · { ipureintro; exact ⟨fun _ => rfl, .hole τ_x v_llbc⟩ }
    isplitr [Hfrac]
    · dsimp only [SymValCtx.plug, id]; isplitr; · { iapply OwnValLoanFrac_bot_zero_res; itrivial }; iexact Hbot
    · simp only [BorShrFracMap.atCtx_hole]; iexact Hfrac
  · rcases hdeinit.nested with rfl | ⟨hsz_or, hcomp⟩
    · exact absurd rfl hC
    · unfold OwnValPlace ownValPlace; iintro ⟨Hfrac, Hown⟩
      irevert Hfrac; rw [hplug]; iintro Hfrac
      icases (srj_extract_symCtxTraversesSized sc.env wit.L wit.Γ wit.Γ_symB wit.S γt hns hsz_or) $$ Hfrac with ⟨%hsz, Hfrac⟩
      have hwf_root : TyApp.TraitRefsWf T pc.env.prog (TyApp.ofPoly sc.env.hκ.toInstCtx pty) ∧
          TyAppNoCycleStubs (TyApp.ofPoly sc.env.hκ.toInstCtx pty) :=
        ⟨TyApp.traitRefsWf_ofPoly sc.env.hκ.toInstCtx pty, tyAppNoCycleStubs_ofPoly sc.env.hκ.toInstCtx pty⟩
      have hsz_root : SrjSizedApp sc.env (TyApp.ofPoly sc.env.hκ.toInstCtx pty) :=
        ⟨rty, sz, al, (TyApp.resolve?_ofPoly pc sc.env.hκ.toInstCtx pty false 64).trans hres, hlay⟩
      icases (srj_ownLocalHole_focus_acc_wf sc.env wit.L wit.Γ wit.Γ_symB wit.S γt hns hsz hcomp hwf_root hsz_root rfl) $$
        [Hown Hfrac] with ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨_, ⟨htr', hnc'⟩, ⟨rty', sz', al', hres₀', hlay'⟩, hsh'⟩, Ht', Hfrac_sub, Hwand⟩
      · iframe Hown Hfrac
      icases (srj_hasNoLoans_of_ownValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (F.atCtx C) v_hole τ_sub v_sub hno hnoIgn) $$ Hfrac_sub with %hno_sub
      ihave Ht_bot := (srj_ownPlace_deinit_to_bot hdeinit.hFuel sc.env.hκ.toInstCtx hdeinit.hDeinit htr' hnc' hres₀' hlay' γt p' hno_sub) $$ Ht'
      ihave Hfrac_bot := OwnValLoanFrac_bot_zero_res sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (F.atCtx C) ty_b τ_sub $$ []
      · itrivial
      ihave Hfin := Hwand $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %(F.atCtx C) %(.bot ty_b) %.bot
        %⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩ Ht_bot Hfrac_bot
      icases Hfin with ⟨Hpl', Hfr'⟩
      iexists τ_sub, v_sub, repl
      isplitr; · { ipureintro; exact ⟨fun h => absurd h hC, hsh'⟩ }
      isplitl [Hpl' Hfr']
      · isplitl [Hfr']
        · iapply (OwnValLoanFrac_fracMap_ext sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (C.plug (.bot ty_b)) τ_x (repl .bot) (BorShrFracMap.plugCtx_atCtx_self C F)).mp; iexact Hfr'
        · iexact Hpl'
      · iexact Hfrac_sub

theorem srj_localHole_deinit_lupd
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {x : LocalId} {C : SymValCtx} {v_old v_mid : SymVal} (ty : SymTy)
    (hx : Ω.getLocal? x = some (.live v_old)) (hfold : C.plug v_mid = v_old)
    (hns_C : C.insideLoanShr = false) (hno_loans : v_mid.hasNoLoans = true)
    (hno_ign : v_mid.hasIgnored = false) (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hdeinit : ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty → LocalHoleDeinitOk sc C τ_x pty) :
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ⊢@{IProp GF}
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ (τ_x τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
          ⌜(C = .hole → v_sub = wit.llbcLoc x) ∧
            OwnValCtxShape sc.env wit.L wit.S C τ_x (wit.llbcLoc x) τ_sub v_sub repl⌝ ∗
          OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot?
            (fun y => if y = x then repl .bot else wit.llbcLoc y) (Ω.setLocal x (.live (C.plug (.bot ty)))) ∗
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_loc x).atCtx C) v_mid τ_sub v_sub) := by
  have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨h1, hd⟩ => hndg.elim (fun hn => hn h1) (fun hn => by rw [hn] at hd; cases hd)
  iintro Hloc; cases hty_x : sc.localTy? x with
  | none =>
    icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).1 $$ Hloc with ⟨Hx, _⟩
    irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hneg, hty_x]; iintro %hf; cases hf
  | some τ_x => cases hpty_x : sc.localPty? x with
    | none =>
      icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).1 $$ Hloc with ⟨Hx, _⟩
      irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hneg, hty_x, hpty_x]; iintro %hf; cases hf
    | some pty =>
      icases (OwnLocalSlots_lupd_live_ownValPlace_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr wit.F_loc wit.llbcLoc (E := ⊤) (F := ↑unsyncN) Ω hndg hx hty_x hpty_x) $$ Hloc with Hupd
      iapply (LUpd_bind sc.env.hκ.toInstCtx γt γf) $$ Hupd
      iintro ⟨%id_a, %ba, %sz, %al, %rty, %⟨hres_p, hlay_p, _, _, _⟩, _, _, Hvp, Hloc_wand⟩
      icases (srj_deinit_localHole sc wit ty rfl hres_p hlay_p hns_C hfold.symm hno_loans hno_ign (hdeinit τ_x pty hty_x hpty_x)) $$ Hvp with
        ⟨%τ_sub, %v_sub, %repl, %⟨hv_eq, hsh'⟩, Hvp', Hfrac_mid⟩
      ihave Hloc_upd := Hloc_wand $$ %(C.plug (.bot ty)) %(repl .bot) %(wit.F_loc x) %⊤ %(↑unsyncN) Hvp'
      iapply (LUpd_bind sc.env.hκ.toInstCtx γt γf) $$ Hloc_upd
      have hF_loc_eq : (fun y => if y = x then wit.F_loc x else wit.F_loc y) = wit.F_loc :=
        funext fun y => by by_cases h : y = x <;> simp [h]
      rw [hF_loc_eq]; iintro Hloc'
      iapply LUpd_intro; iexists τ_x, τ_sub, v_sub, repl
      isplitr; · { ipureintro; exact ⟨hv_eq, hsh'⟩ }
      iframe Hloc' Hfrac_mid

/-- Phase-2 `moveToAnon` local-hole payload extraction bundle (`hloc_ok`), exposing
    `(τ_x, τ_sub, app_u, v_sub, repl)` and `OwnValCtxShape` for internal `BoxDerefPtrCoherence`. -/
structure LocalHoleMovePayloadOk (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    (x : LocalId) (C : SymValCtx) (v : SymVal) (u : LLBC.Unnamed) (ty : SymTy) : Type 2 where
  no_loans : v.hasNoLoans = true
  ndg : x ≠ 1 ∨ sc.dropRoot? = none
  bdp : MoveLocalToAnonBoxDerefOk sc.env fr sc.localPty? Ω (Ω₁.setAnon u v) x C v u
  extract : ∀ (wit : CharonStateWit sc γt Ω env_exec) (v_old : SymVal),
    Ω.getLocal? x = some (.live v_old) → C.plug v = v_old → C.insideLoanShr = false →
    v.hasIgnored = false →
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount
      wit.F_loc sc.dropRoot? wit.llbcLoc Ω ⊢@{IProp GF}
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ (τ_x τ_sub : SymTy) (app_u : Option TyApp) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
          ⌜(C = .hole → v_sub = wit.llbcLoc x) ∧
            OwnValCtxShape sc.env wit.L wit.S C τ_x (wit.llbcLoc x) τ_sub v_sub repl⌝ ∗
          OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount
            wit.F_loc sc.dropRoot? (fun y => if y = x then repl .bot else wit.llbcLoc y)
            (Ω.setLocal x (.live (C.plug (.bot ty)))) ∗
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_loc x).atCtx C) v τ_sub v_sub ∗
          (let anonTy?' := fun w => if w = u then some τ_sub else wit.anonTy? w
           let anonApp?' := fun w => if w = u then app_u else wit.anonApp? w
           let llbcAnon' := fun w => if w = u then v_sub else wit.llbcAnon w
           iprop(OwnAnonPolySlot sc.env γt anonTy?' anonApp?' llbcAnon' u v ∗
             AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
               anonTy?' wit.placePin (Ω₁.setAnon u v) env_exec anonApp?' u v (llbcAnon' u))))

/-- Automatic Mode-A constructor of `LocalHoleMovePayloadOk` when `∀ ℓ, v.containsBorrowMut ℓ = false`. -/
def LocalHoleMovePayloadOk.of_noBorrowMut (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    {x : LocalId} {C : SymValCtx} {v : SymVal} {u : LLBC.Unnamed} {ty : SymTy}
    (hno_loans : v.hasNoLoans = true)
    (hno_bm : ∀ ℓ, v.containsBorrowMut ℓ = false)
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hdeinit : ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty → LocalHoleDeinitOk sc C τ_x pty)
    (hbdp : MoveLocalToAnonBoxDerefOk sc.env fr sc.localPty? Ω (Ω₁.setAnon u v) x C v u) :
    LocalHoleMovePayloadOk sc γt γf fr Ω Ω₁ env_exec x C v u ty where
  no_loans := hno_loans
  ndg := hndg
  bdp := hbdp
  extract wit v_old hx hfold hns_C hno_ign := by
    refine (srj_localHole_deinit_lupd sc γt γf fr Ω env_exec wit ty hx hfold hns_C hno_loans hno_ign hndg hdeinit).trans ?_
    refine LUpd_mono' sc.env.hκ.toInstCtx γt γf ?_
    iintro ⟨%τ_x, %τ_sub, %v_sub, %repl, %⟨hv_eq, hsh'⟩, Hloc', Hfrac⟩
    iexists τ_x, τ_sub, none, v_sub, repl
    isplitr; · { ipureintro; exact ⟨hv_eq, hsh'⟩ }
    isplitl [Hloc']; · iexact Hloc'
    isplitl [Hfrac]; · iexact Hfrac
    dsimp only; isplitr
    · rw [OwnAnonPolySlot_eq_emp_of_anonApp_none sc.env γt _ (τ_u := τ_sub) (by simp) (by simp) v]; itrivial
    · unfold AnonMutSlot; simp only [↓reduceIte]
      iapply (srj_anonValMutPayloads_emp_of_noBorrowMut sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig (Ω₁.setAnon u v) env_exec wit.placePin v τ_sub v_sub hno_bm).2
      itrivial

/-! ### 2.4 Mode-B `OwnValLoanFrac` Unpack Helpers -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_noBorrowMut_of_mutBorrowsInVal_isEmpty {v : SymVal}
    (hempty : (mutBorrowsInVal v).isEmpty = true) :
    ∀ ℓ, v.containsBorrowMut ℓ = false := by
  have hnil : mutBorrowsInVal v = [] := List.isEmpty_iff.mp hempty
  intro ℓ; apply Bool.eq_false_iff.mpr; intro hc
  have hm : ℓ ∈ mutBorrowsInVal v := (mem_mutBorrowsInVal_iff ℓ v).mpr hc
  rw [hnil] at hm; cases hm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_not_outer_sym_of_modeBOk {v_sym : SymVal} (hv : v_sym.isMoveToAnonModeBOk = true) :
    ∀ t ℓ σ snap, v_sym ≠ .bot t ∧ v_sym ≠ .loanMut ℓ t ∧
      v_sym ≠ .ignored t ∧ v_sym ≠ .sym σ t ∧
      v_sym ≠ .symB σ t ∧ v_sym ≠ .loanShr ℓ snap := by
  intro t ℓ σ snap; cases v_sym <;> simp [SymVal.isMoveToAnonModeBOk] at hv ⊢

def srjModeBLlbcGood : LLBCVal → Bool
  | .bool _ | .int _ | .char _ | .fnDef | .tuple _ | .box _ _
  | .borrowMut _ _ | .borrowRes _ | .borrowShr _ => true
  | _ => false

def srjModeBLlbcLeafShape : LLBCVal → Prop
  | .bool _ | .int _ | .char _ | .fnDef | .borrowShr _ | .tuple [] => True
  | _ => False

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_outerOk_of_good {v : LLBCVal} (hg : srjModeBLlbcGood v = true) :
    v ≠ .bot ∧ (∀ ℓ, v ≠ .loanMut ℓ) ∧ (∀ ℓ s, v ≠ .loanShr ℓ s) := by
  cases v <;> simp [srjModeBLlbcGood] at hg
  all_goals exact ⟨(by intro h; cases h), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_leafShape_props {v : LLBCVal} (h : srjModeBLlbcLeafShape v) :
    v ≠ .bot ∧ v.hasOuterLoan = false ∧ v.hasNoBot = true ∧
      v.hasNoOuterUnsafeCell = true ∧ v.hasNoOuterAdt = true := by
  cases v with
  | bool _ | int _ | char _ | fnDef | borrowShr _ =>
    exact ⟨(by intro h; cases h), rfl, rfl,
      by simp [LLBCVal.hasNoOuterUnsafeCell], by simp [LLBCVal.hasNoOuterAdt]⟩
  | tuple vs =>
    cases vs with
    | nil =>
      exact ⟨(by intro h; cases h), rfl, rfl,
        by simp [LLBCVal.hasNoOuterUnsafeCell], by simp [LLBCVal.hasNoOuterAdt]⟩
    | cons _ _ => exact False.elim h
  | _ => exact False.elim h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_leafOrOpaque_of_regionShapeEq {krate : Crate} {τ₀ τ : SymTy}
    (hlo : SymTyIsLeafOrOpaque krate τ₀) (hsh : RegionShapeEq τ₀ τ) :
    SymTyIsLeafOrOpaque krate τ := by
  unfold RegionShapeEq at hsh
  cases τ₀ with
  | pattern _ _ | array _ _ | box _ => exact False.elim hlo
  | ref _ _ rk₀ =>
    cases rk₀ with
    | Mut => exact False.elim hlo
    | Shared =>
      cases τ <;> (rw [ophShapeErase.eq_def] at hsh; rw [ophShapeErase.eq_def] at hsh) <;> try cases hsh
      injection hsh with _ _ hrk; subst hrk; trivial
  | tuple ts₀ =>
    cases ts₀ with
    | cons _ _ => exact False.elim hlo
    | nil =>
      cases τ <;> (rw [ophShapeErase.eq_def] at hsh; rw [ophShapeErase.eq_def] at hsh) <;> try cases hsh
      rename_i ts; cases ts with
      | nil => trivial
      | cons _ _ => simp [List.attach_cons] at hsh
  | adt id₀ rs₀ ts₀ cs₀ trs₀ =>
    cases τ <;> (rw [ophShapeErase.eq_def] at hsh; rw [ophShapeErase.eq_def] at hsh) <;> try cases hsh
    injection hsh with hid _ _ hcs _; subst hid; subst hcs
    obtain ⟨hs₀, he₀⟩ := hlo
    refine ⟨?_, fun vid d => ?_⟩
    · unfold Aeneas.IrisWP.structFieldSymTys? at hs₀ ⊢
      cases htd : (krate.typeDecls[id₀]?).join with
      | none => rfl
      | some td =>
        simp only [htd] at hs₀; dsimp only at hs₀ ⊢
        cases hk : td.kind with
        | Struct fields =>
          simp only [hk] at hs₀; dsimp only at hs₀ ⊢
          cases hraw : SymTy.ofLLBCTyList? krate 16 (fields.map fun f => substLLBCConstsSym cs₀ f.ty) 0 with
          | none => rfl
          | some _ => simp [hraw] at hs₀
        | _ => rfl
    · specialize he₀ vid d
      unfold Aeneas.IrisWP.enumVariantFieldSymTys? at he₀ ⊢
      cases htd : (krate.typeDecls[id₀]?).join with
      | none => rfl
      | some td =>
        simp only [htd] at he₀; dsimp only at he₀ ⊢
        cases hk : td.kind with
        | Enum variants =>
          simp only [hk] at he₀; dsimp only at he₀ ⊢
          cases hvar : variants[vid]? with
          | none => rfl
          | some vd =>
            simp only [hvar] at he₀; dsimp only at he₀ ⊢
            by_cases hdisc : vd.discriminant.value == d
            · simp only [hdisc, ↓reduceIte] at he₀ ⊢
              cases hraw : SymTy.ofLLBCTyList? krate 16 (vd.fields.map fun f => substLLBCConstsSym cs₀ f.ty) 0 with
              | none => rfl
              | some _ => simp [hraw] at he₀
            · simp [hdisc]
        | _ => rfl
  | scalar _ | fnDef _ _ | typeVar _ | traitType _ _ | rawPtr _ _ | fnPtr _ _ | never | slice _ =>
    cases τ <;> first | trivial | (rw [ophShapeErase.eq_def] at hsh; rw [ophShapeErase.eq_def] at hsh; cases hsh)

end JoinCoreStepHelpers

end Aeneas.IrisWP
