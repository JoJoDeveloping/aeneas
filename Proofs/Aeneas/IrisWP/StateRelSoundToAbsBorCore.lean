/-
  Phase-2 Wave-3B Core Soundness of `valToSymB`, `BorHoleTyped`, & `LUpd1` Leaf Wrappers
  (`Aeneas.IrisWP.StateRelSoundToAbsBorCore`, Milestone `M53` Part 3a/3).
-/
import Proofs.Aeneas.IrisWP.StateRelSoundToAbs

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

/-! ## Section 1: Dual-`L₀` Fraction Splitting & `StateRelStepWithEnv.valToSymB` Soundness -/

section ValToSymBSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Normalized outer `.array ↦ .slice` view for `[P2-OV-1]` (`OwnValCore`: `ownValLoanFracCore`
    at `ovsStripPatterns innerTy = .slice et'` expects `.slice et es`, preserving `hasNoSymB`,
    `hasLoans = false`, `canMove = true`, and `BorShrFracMap` paths identically). -/
def normalizeSymBSnapForInnerTy (innerTy : SymTy) (v_snap : SymVal) : SymVal :=
  match ovsStripPatterns innerTy, v_snap with
  | .slice _, .array et es => .slice et es
  | _, _ => v_snap

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem normalizeSymBSnapForInnerTy_preserves (innerTy : SymTy) (v_snap : SymVal) :
    (normalizeSymBSnapForInnerTy innerTy v_snap).hasNoSymB = v_snap.hasNoSymB ∧
    (normalizeSymBSnapForInnerTy innerTy v_snap).hasLoans = v_snap.hasLoans ∧
    (normalizeSymBSnapForInnerTy innerTy v_snap).canMove = v_snap.canMove ∧
    ∀ owns L F ℓ_p,
      valShrFracSum owns L F ℓ_p (normalizeSymBSnapForInnerTy innerTy v_snap) =
        valShrFracSum owns L F ℓ_p v_snap := by
  unfold normalizeSymBSnapForInnerTy
  split
  · refine ⟨by simp [SymVal.hasNoSymB], by simp [SymVal.hasLoans], by simp [SymVal.canMove], fun owns L F ℓ_p => ?_⟩
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
  · exact ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BorShrFracMap_plugCtx_atCtx_eq (C : SymValCtx) (F : BorShrFracMap) :
    F.plugCtx C (F.atCtx C) = F := by
  cases F with
  | mk fn =>
    apply congrArg BorShrFracMap.mk
    funext p ℓ
    exact BorShrFracMap.plugCtx_atCtx_self C ⟨fn⟩ p ℓ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem complSymsShrFracSum_insert_fresh (krate : Crate) (Γ_symB : SymBValEnv)
    (σ : SymId) (e_new : SymBValEntry) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan)
    {complSyms : List SymId} (hnot : σ ∉ complSyms) :
    complSymsShrFracSum krate (Γ_symB.insert σ e_new) L₀ ℓ_p complSyms =
      complSymsShrFracSum krate Γ_symB L₀ ℓ_p complSyms := by
  unfold complSymsShrFracSum
  congr 1
  apply List.map_congr_left
  intro s hs
  have hne : s ≠ σ := fun heq => hnot (heq ▸ hs)
  rw [SymBValEnv.get?_insert_ne _ hne e_new]

theorem ComplSymsTokBag_insert_fresh (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (σ : SymId) (e_new : SymBValEntry)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {complSyms : List SymId} (hnot : σ ∉ complSyms) :
    ComplSymsTokBag krate L Γ_symB S γt complSyms ⊢@{IProp GF}
      ComplSymsTokBag krate L (Γ_symB.insert σ e_new) S γt complSyms := by
  unfold ComplSymsTokBag
  refine BigSepL.bigSepL_mono fun {_} {s} hm => ?_
  have hs := List.mem_of_getElem? hm
  have hne : s ≠ σ := fun heq => hnot (heq ▸ hs)
  unfold ComplSymTokEntry
  rw [SymBValEnv.get?_insert_ne _ hne e_new]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem valResFracSum_eq_zero_of_noBorrowRes (o : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) :
    ∀ (F₁ : BorShrFracMap) (u : SymVal), (∀ ℓ, u.containsBorrowRes ℓ = false) →
      valResFracSum o L₀ F₁ ℓ_p u = 0 := by
  intro F₁ u; induction u using SymVal.ind generalizing F₁ with
  | borrowRes ℓ _ => intro hno; have := hno ℓ; simp [SymVal.containsBorrowRes] at this
  | loanShr _ _ ih =>
    intro hno; rw [valResFracSum.eq_def]; dsimp only; split; rfl
    exact ih F₁.atInner fun ℓ => by simpa [SymVal.containsBorrowRes] using hno ℓ
  | box _ ih | borrowMut _ _ ih =>
    intro hno; rw [valResFracSum.eq_def]; exact ih F₁.atInner fun ℓ => by simpa [SymVal.containsBorrowRes] using hno ℓ
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro hno; rw [valResFracSum.eq_def]
    have hm : ∀ f ∈ fs, ∀ ℓ, f.containsBorrowRes ℓ = false := fun f hf ℓ => Bool.eq_false_iff.mpr fun hc => by
      have ht : (SymVal.tuple fs).containsBorrowRes ℓ = true := by
        simp only [SymVal.containsBorrowRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hc⟩
      have h0 := hno ℓ; simp only [SymVal.containsBorrowRes] at ht h0; rw [h0] at ht; cases ht
    suffices hl : ∀ (k : Nat) (xs : List SymVal),
        (∀ f ∈ xs, ∀ F', (∀ ℓ, f.containsBorrowRes ℓ = false) → valResFracSum o L₀ F' ℓ_p f = 0) →
        (∀ f ∈ xs, ∀ ℓ, f.containsBorrowRes ℓ = false) → valResFracSumList o L₀ F₁ ℓ_p k xs = 0 from hl 0 fs ih hm
    intro k xs hxs hmx; induction xs generalizing k with
    | nil => rw [valResFracSumList.eq_def]
    | cons x xs' ihl =>
      rw [valResFracSumList.eq_def]; dsimp only
      rw [hxs x (.head _) (F₁.atIdx k) (hmx x (.head _)),
          ihl (k + 1) (fun g hg => hxs g (.tail _ hg)) (fun g hg => hmx g (.tail _ hg)), Rat.add_zero]
  | _ => intro _; rw [valResFracSum.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem absEntriesResFracSum_eq_zero_of_noBorrowRes (o : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, resBorrowsInAbsEntry e = []) →
      absEntriesResFracSum o L₀ es fs ℓ_p = 0
  | [], _, _ => by simp [absEntriesResFracSum]
  | _ :: _, [], _ => by simp [absEntriesResFracSum]
  | e :: es, f :: fs, hes => by
    rw [absEntriesResFracSum_cons, absEntriesResFracSum_eq_zero_of_noBorrowRes o L₀ ℓ_p es fs (fun g hg => hes g (.tail _ hg)), Rat.add_zero]
    have he0 := hes e (.head _)
    cases e with
    | borrowMut _ w =>
      cases f with
      | none | parked | shr _ => rfl
      | sub F_s =>
        dsimp only [absEntryResFracVal]
        cases w <;> first | rfl | exact valResFracSum_eq_zero_of_noBorrowRes o L₀ ℓ_p F_s _ (fun ℓ' => Bool.eq_false_iff.mpr fun hc => by
          have hm := (mem_resBorrowsInVal_iff ℓ' _).mpr hc
          dsimp only [resBorrowsInAbsEntry] at he0; rw [he0] at hm; cases hm)
    | loanShr ℓ w =>
      cases f with
      | none | parked | shr _ => rfl
      | sub F_s =>
        dsimp only [absEntryResFracVal]; split; rfl
        exact valResFracSum_eq_zero_of_noBorrowRes o L₀ ℓ_p F_s w (fun ℓ' => Bool.eq_false_iff.mpr fun hc => by
          have hm := (mem_resBorrowsInVal_iff ℓ' w).mpr hc
          dsimp only [resBorrowsInAbsEntry] at he0; rw [he0] at hm; cases hm)
    | _ => cases f <;> rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem hasResBorrow_false_of_noBorrowRes :
    ∀ u : SymVal, (∀ ℓ, u.containsBorrowRes ℓ = false) → u.hasResBorrow = false := by
  intro u; induction u using SymVal.ind with
  | borrowRes ℓ _ => intro h; have := h ℓ; simp [SymVal.containsBorrowRes] at this
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; simpa [SymVal.hasResBorrow] using ih fun ℓ => by simpa [SymVal.containsBorrowRes] using h ℓ
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; apply Bool.eq_false_iff.mpr; intro hc
    simp only [SymVal.hasResBorrow, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hc
    rcases hc with ⟨f, hf, hcf⟩
    have hf0 : f.hasResBorrow = false := ih f hf fun ℓ => Bool.eq_false_iff.mpr fun hc' => by
      have ht : (SymVal.tuple fs).containsBorrowRes ℓ = true := by
        simp only [SymVal.containsBorrowRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact ⟨f, hf, hc'⟩
      have h0 := h ℓ; simp only [SymVal.containsBorrowRes] at ht h0; rw [h0] at ht; cases ht
    rw [hf0] at hcf; cases hcf
  | _ => intro _; simp [SymVal.hasResBorrow]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem plug_symValContainsBorrowShrLeaf_split {ℓ : LLBC.Loan} {v : SymVal} (w_new : SymVal)
    (C : SymValCtx) (h : symValContainsBorrowShrLeaf ℓ (C.plug v)) :
    symValContainsBorrowShrLeaf ℓ v ∨ symValContainsBorrowShrLeaf ℓ (C.plug w_new) :=
  plug_pred_rev (fun | .box h => h) (fun | .borrowMut h => h) (fun | .loanShr h => h)
    (by
      rintro _ _ (rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) h
      · cases h with | tuple hm hp => exact ⟨_, hm, hp⟩
      · cases h with | variant hm hp => exact ⟨_, hm, hp⟩
      · cases h with | array hm hp => exact ⟨_, hm, hp⟩
      · cases h with | slice hm hp => exact ⟨_, hm, hp⟩)
    .box .borrowMut .loanShr .tuple .variant .array .slice C h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem findLoanShr?_pushAbsList_pres {Ω_mid : SymState} {As : List RegionAbs}
    (hu' : (Ω_mid.pushAbsList As).UniqueLoanDefs) (_hfr : ∀ A ∈ As, Ω_mid.AbsIdFresh A.id)
    {ℓ : LLBC.Loan} {sn : SymVal} {t_m : SymReadTarget}
    (hfl_m : findLoanShr? Ω_mid ℓ = some t_m) (ht_m : t_m.isHoleTarget = true)
    (hrd_m : t_m.read? Ω_mid = some (.loanShr ℓ sn)) :
    ∃ t', findLoanShr? (Ω_mid.pushAbsList As) ℓ = some t' ∧ t'.isHoleTarget = true ∧
      t'.read? (Ω_mid.pushAbsList As) = some (.loanShr ℓ sn) := by
  cases t_m with
  | global _ _ | staticLoan _ _ _ => simp [SymReadTarget.isHoleTarget] at ht_m
  | symHole h₀ =>
    have hrd' : h₀.read? (Ω_mid.pushAbsList As) = some (.loanShr ℓ sn) := by
      cases h₀ <;> exact hrd_m
    exact findLoanShr?_of_symHole_read?_pres hu' hrd'
  | absHole bid idx C_a =>
    simp only [SymReadTarget.read?] at hrd_m
    cases hfb : Ω_mid.findAbs? bid <;> simp [hfb] at hrd_m
    rename_i B
    have hfb' : (Ω_mid.pushAbsList As).findAbs? bid = some B := by
      unfold SymState.findAbs? at hfb ⊢
      simp only [SymState.pushAbsList, List.find?_append, hfb]; rfl
    refine ⟨.absHole bid idx C_a, ?_, rfl, by simpa [SymReadTarget.read?, hfb'] using hrd_m⟩
    unfold findLoanShr? at hfl_m ⊢
    have hloc_eq : (Ω_mid.pushAbsList As).locals = Ω_mid.locals := rfl
    have han_eq : (Ω_mid.pushAbsList As).anons = Ω_mid.anons := rfl
    have hget_loc : ∀ x, (Ω_mid.pushAbsList As).getLocal? x = Ω_mid.getLocal? x := fun _ => rfl
    have hget_an : ∀ u, (Ω_mid.pushAbsList As).getAnon? u = Ω_mid.getAnon? u := fun _ => rfl
    simp only [hloc_eq, han_eq, hget_loc, hget_an]
    cases hl0 : Ω_mid.locals.toList.findSome? _ <;> simp only [hl0] at hfl_m ⊢
    · cases ha0 : Ω_mid.anons.toList.findSome? _ <;> simp only [ha0] at hfl_m ⊢
      · have hab_eq : (Ω_mid.pushAbsList As).abs = Ω_mid.abs ++ As := rfl
        simp only [hab_eq, List.findSome?_append]
        have hsame : ∀ A ∈ Ω_mid.abs, (Ω_mid.pushAbsList As).findAbs? A.id = Ω_mid.findAbs? A.id := fun A hA => by
          unfold SymState.findAbs?; simp only [SymState.pushAbsList, List.find?_append]
          cases h0 : Ω_mid.abs.find? (fun x => x.id == A.id) with
          | some _ => rfl
          | none => exact False.elim ((List.find?_eq_none.mp h0 A hA) (beq_self_eq_true A.id))
        have hcongr : ∀ {α β : Type} (l : List α) (f₁ f₂ : α → Option β),
            (∀ a ∈ l, f₁ a = f₂ a) → l.findSome? f₁ = l.findSome? f₂ := by
          intro α β l f₁ f₂ h; induction l with
          | nil => rfl
          | cons x xs ih => simp only [List.findSome?_cons, h x (.head _), ih fun y hy => h y (.tail _ hy)]
        rw [hcongr Ω_mid.abs _ _ fun A hA => by rw [hsame A hA]]
        cases hab0 : Ω_mid.abs.findSome? _ <;> simp only [hab0] at hfl_m ⊢
        · cases hst : Ω_mid.getStaticLoan? ℓ <;> simp [hst] at hfl_m
        · exact hfl_m
      · exact hfl_m
    · exact hfl_m

mutual
  private theorem split_valToSymB_toAbsF_dual_aux (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (F : BorShrFracMap) {opaqueAdts : List TypeDeclId}
      {v : SymVal} {As : List RegionAbs} (hto : ToAbs krate opaqueAdts v As)
      (τ : SymTy) (v_llbc : LLBCVal)
      (hnsb : v.hasNoSymB = true) (hnl : v.hasNoLoans = true)
      (hmp : v.mutBorrowPayloadsPlain = true) :
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
        ∃ fs_new : List AbsEntryFrac,
          ⌜(∀ f ∈ fs_new, f ≠ .parked) ∧
            ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
            valShrFracSum owns' L' F ℓ_p v =
              valShrFracSum owns' L' F.half ℓ_p v +
                absEntriesShrFracSum owns' L' (As.flatMap RegionAbs.entries) fs_new ℓ_p⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt F.half v τ v_llbc ∗
          InterpAbsEntriesF env L Γ Γ_symB S γt (As.flatMap RegionAbs.entries) fs_new := by
    cases hto with
    | empty hplain =>
      simp only [List.flatMap_nil]
      rw [ovs_OwnValLoanFrac_frac_irrel_of_noLB env L Γ Γ_symB S γt F F.half _ τ v_llbc hplain]
      iintro H
      iexists []
      isplitr
      · ipureintro; refine ⟨(fun _ h => by cases h), fun owns' L' ℓ_p => ?_⟩
        simp [valShrFracSum_zero_of_noLB owns' L' ℓ_p _ _ hplain, absEntriesShrFracSum]
      isplitl [H]; · iexact H
      iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    | borrowFake ty_b =>
      simp only [List.flatMap_nil]
      have hnot : ∀ t ℓ' σ snap, SymVal.borrowFake ty_b ≠ .bot t ∧ SymVal.borrowFake ty_b ≠ .loanMut ℓ' t ∧
          SymVal.borrowFake ty_b ≠ .ignored t ∧ SymVal.borrowFake ty_b ≠ .sym σ t ∧
          SymVal.borrowFake ty_b ≠ .symB σ t ∧ SymVal.borrowFake ty_b ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowFake ty_b) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k =>
        iintro H
        icases (OwnValLoanFrac_borrowFake_iff env L Γ Γ_symB S γt F ty_b ρ innerTy k v_llbc).1 $$ H with
          ⟨%ℓ_f, %p_f, %hv, #Haddr⟩
        iexists []
        isplitr
        · ipureintro; refine ⟨(fun _ h => by cases h), fun owns' L' ℓ_p => ?_⟩
          rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp [absEntriesShrFracSum]
        isplitl []
        · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.borrowFake ty_b) v_llbc hnot τ).2
          rw [hs]
          iapply (OwnValLoanFrac_borrowFake_iff env L Γ Γ_symB S γt F.half ty_b ρ innerTy k v_llbc).2
          iexists ℓ_f, p_f; isplitr; · { ipureintro; exact hv }; iexact Haddr
        · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | sharedLoan _ _ _ _ _ _ => simp [SymVal.hasNoLoans, SymVal.hasLoans] at hnl
    | mutLoan _ _ _ _ _ => simp [SymVal.hasNoLoans, SymVal.hasLoans] at hnl
    | symB _ _ _ _ _ _ _ => simp [SymVal.hasNoSymB] at hnsb
    | sharedBorrow aid regions ℓ ty_b _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hnot : ∀ t ℓ' σ snap, SymVal.borrowShr ℓ ty_b ≠ .bot t ∧ SymVal.borrowShr ℓ ty_b ≠ .loanMut ℓ' t ∧
          SymVal.borrowShr ℓ ty_b ≠ .ignored t ∧ SymVal.borrowShr ℓ ty_b ≠ .sym σ t ∧
          SymVal.borrowShr ℓ ty_b ≠ .symB σ t ∧ SymVal.borrowShr ℓ ty_b ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k =>
        cases k with
        | Mut => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | Shared =>
          cases hp : S.get? (L ℓ) with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hp]; iintro %hf; cases hf
          | some pin =>
            refine (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hp).1.trans ?_
            iintro ⟨%ℓ_w, %q, %⟨hv, hq⟩, Hdisj, Htok⟩
            icases (pin.tokOf_half γt q (L ℓ)).1 $$ Htok with ⟨H1, H2⟩
            have hqh : F.half.get? [] ℓ = some q.half := by simp [BorShrFracMap.half, hq]
            iexists [.shr q.half]
            isplitr
            · ipureintro; refine ⟨by simp, fun owns' L' ℓ_p => ?_⟩
              rw [valShrFracSum.eq_def, valShrFracSum.eq_def, absEntriesShrFracSum_cons]
              dsimp only [absEntryFracVal, absEntriesShrFracSum]
              rw [hq, hqh]
              split
              · have hq2 := (optQpVal_half q).symm
                simp only [optQpVal_some] at hq2
                simpa using hq2
              · simp
            isplitl [Hdisj H1]
            · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.borrowShr ℓ ty_b) v_llbc hnot τ).2
              rw [hs]
              iapply (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F.half ℓ ty_b ρ innerTy v_llbc hp).2
              iexists ℓ_w, q.half
              isplitr; · ipureintro; exact ⟨hv, hqh⟩
              isplitl [Hdisj]; · iexact Hdisj
              iexact H1
            · iapply (InterpAbsEntriesF_cons ..).mpr
              isplitl [H2]
              · unfold InterpAbsEntryF; dsimp only; rw [hp]; iexact H2
              · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | @box v_in As_in hinner =>
      have hnot : ∀ t ℓ' σ snap, SymVal.box v_in ≠ .bot t ∧ SymVal.box v_in ≠ .loanMut ℓ' t ∧
          SymVal.box v_in ≠ .ignored t ∧ SymVal.box v_in ≠ .sym σ t ∧
          SymVal.box v_in ≠ .symB σ t ∧ SymVal.box v_in ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.box v_in) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | box innerTy =>
        cases v_llbc with
        | box p_heap inner_v =>
          refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F v_in innerTy p_heap inner_v).1.trans ?_
          iintro Hbox
          icases (split_valToSymB_toAbsF_dual_aux env L Γ Γ_symB S γt F.atInner hinner innerTy inner_v
            (by simpa [SymVal.hasNoSymB] using hnsb)
            (by simpa [SymVal.hasNoLoans, SymVal.hasLoans] using hnl)
            (by simpa [SymVal.mutBorrowPayloadsPlain] using hmp)) $$ Hbox with ⟨%fs_new, %⟨hnp, hsum⟩, Hin', Habs⟩
          iexists fs_new
          isplitr
          · ipureintro; refine ⟨hnp, fun owns' L' ℓ_p => ?_⟩
            rw [valShrFracSum.eq_def, valShrFracSum.eq_def (F := F.half)]
            simpa [BorShrFracMap.half_atInner] using hsum owns' L' ℓ_p
          isplitl [Hin']
          · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.box v_in) (.box p_heap inner_v) hnot τ).2
            rw [hs]
            iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F.half v_in innerTy p_heap inner_v).2
            irevert Hin'; rw [BorShrFracMap.half_atInner]; iintro Hin'; iexact Hin'
          · iexact Habs
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | @mutBorrow ℓ v_in As_in aid regions ty_in hinner _ _ _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hplain : v_in.isPlain = true := by simpa [SymVal.mutBorrowPayloadsPlain] using hmp
      have hnolb : v_in.hasNoLoansOrBorrows = true := SymVal.isPlain_imp_hasNoLoansOrBorrows v_in hplain
      have hnil : As_in.flatMap RegionAbs.entries = [] := ovs_toAbs_flatMap_nil_of_noLB hinner hnolb
      rw [hnil]
      have hnot : ∀ t ℓ' σ snap, SymVal.borrowMut ℓ v_in ≠ .bot t ∧ SymVal.borrowMut ℓ v_in ≠ .loanMut ℓ' t ∧
          SymVal.borrowMut ℓ v_in ≠ .ignored t ∧ SymVal.borrowMut ℓ v_in ≠ .sym σ t ∧
          SymVal.borrowMut ℓ v_in ≠ .symB σ t ∧ SymVal.borrowMut ℓ v_in ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      have hsum_mut : ∀ owns' L' ℓ_p,
          valShrFracSum owns' L' F ℓ_p (.borrowMut ℓ v_in) =
            valShrFracSum owns' L' F.half ℓ_p (.borrowMut ℓ v_in) +
              absEntriesShrFracSum owns' L' [.borrowMut ℓ (.ignored ty_in)] [.none] ℓ_p := fun owns' L' ℓ_p => by
        rw [valShrFracSum.eq_def, valShrFracSum.eq_def, absEntriesShrFracSum_cons, absEntriesShrFracSum_nil]
        simp [absEntryFracVal, valShrFracSum_zero_of_noLB owns' L' ℓ_p _ v_in hnolb]
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowMut ℓ v_in) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k =>
        cases k with
        | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | Mut =>
          have hirr : ∀ v_v,
              OwnValLoanFrac env L Γ Γ_symB S γt F.atInner v_in innerTy v_v =
                OwnValLoanFrac env L Γ Γ_symB S γt F.half.atInner v_in innerTy v_v :=
            fun v_v => ovs_OwnValLoanFrac_frac_irrel_of_noLB env L Γ Γ_symB S γt F.atInner F.half.atInner v_in innerTy v_v hnolb
          cases hsz : isUnsizedTarget env innerTy with
          | false =>
            iintro H
            iexists [.none]
            isplitr; · ipureintro; exact ⟨by simp, hsum_mut⟩
            isplitl [H]
            · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.borrowMut ℓ v_in) v_llbc hnot τ).2
              rw [hs]
              icases (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ v_in ρ innerTy v_llbc hsz).1 $$ H with
                ⟨%v_in_v, %hv, Hin⟩
              iapply (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F.half ℓ v_in ρ innerTy v_llbc hsz).2
              iexists v_in_v; isplitr; · { ipureintro; exact hv }
              rw [← hirr v_in_v]; iexact Hin
            · iapply (InterpAbsEntriesF_cons ..).mpr
              isplitl []; · { unfold InterpAbsEntryF; ipureintro; rfl }
              · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
          | true =>
            cases hsem : env.resolveSem? innerTy with
            | none =>
              unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hsz, hsem]; iintro %hf; cases hf
            | some I =>
              have huns' : I.resolvedTy.pointee.layout.isSized = false := by
                simp [isUnsizedTarget, hsem] at hsz; exact hsz
              iintro H
              iexists [.none]
              isplitr; · ipureintro; exact ⟨by simp, hsum_mut⟩
              isplitl [H]
              · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.borrowMut ℓ v_in) v_llbc hnot τ).2
                rw [hs]
                icases (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ v_in ρ innerTy v_llbc hsem huns').1 $$ H with
                  ⟨%ℓ_w, %p', %v_in_v, %hv, #Ha, Hdisj, Hpl, Hin⟩
                iapply (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F.half ℓ v_in ρ innerTy v_llbc hsem huns').2
                iexists ℓ_w, p', v_in_v; isplitr; · { ipureintro; exact hv }; isplitr; · iexact Ha
                isplitl [Hdisj]; · iexact Hdisj
                isplitl [Hpl]; · iexact Hpl
                rw [← hirr v_in_v]; iexact Hin
              · iapply (InterpAbsEntriesF_cons ..).mpr
                isplitl []; · { unfold InterpAbsEntryF; ipureintro; rfl }
                · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | @container _ fs _ hfs hinner =>
      have hnot : ∀ t ℓ' σ snap, v ≠ .bot t ∧ v ≠ .loanMut ℓ' t ∧ v ≠ .ignored t ∧
          v ≠ .sym σ t ∧ v ≠ .symB σ t ∧ v ≠ .loanShr ℓ' snap := by
        rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F v v_llbc hnot τ).1.trans ?_
      have hm_nsb : ∀ f ∈ fs, f.hasNoSymB = true := by
        rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hnsb)
      have hm_nl : ∀ f ∈ fs, f.hasNoLoans = true := by
        rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact fun f hf => by simp [SymVal.hasNoLoans, ovs_hasLoans_false_list_mem (by simpa [SymVal.hasNoLoans, SymVal.hasLoans] using hnl) f hf]
      have hm_mp : ∀ f ∈ fs, f.mutBorrowPayloadsPlain = true := by
        rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact fun f hf => by
            simp only [SymVal.mutBorrowPayloadsPlain, List.all_eq_true, List.mem_attach, true_implies] at hmp
            exact hmp ⟨f, hf⟩
      rcases hfs with rfl | ⟨tid, vid, disc, rfl⟩ | ⟨elemTy, rfl⟩ | ⟨elemTy, rfl⟩
      · cases hs : ovsStripPatterns τ with
        | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
        | tuple τs =>
          cases v_llbc with
          | tuple vs =>
            refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).1.trans ?_
            iintro ⟨%hl, Hlist⟩
            icases (splitList_valToSymB_toAbsF_dual_aux env L Γ Γ_symB S γt F 0 hinner τs vs hm_nsb hm_nl hm_mp) $$ Hlist with
              ⟨%qs_new, %⟨hnp, hsum⟩, Hlist', Habs⟩
            iexists qs_new
            isplitr; · { ipureintro; exact ⟨hnp, fun owns' L' ℓ_p => by simpa [valShrFracSum] using hsum owns' L' ℓ_p⟩ }
            isplitl [Hlist']
            · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.tuple fs) (.tuple vs) hnot τ).2
              rw [hs]; iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F.half fs τs vs).2
              isplitr; · { ipureintro; exact hl }; iexact Hlist'
            · iexact Habs
          | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | adt id rs ts cs trs =>
          cases v_llbc with
          | tuple vs =>
            cases hst : structFieldSymTys? env.krate id rs ts cs trs with
            | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hst]; iintro %hf; cases hf
            | some fTys =>
              refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).1.trans ?_
              iintro ⟨%hl, Hlist⟩
              icases (splitList_valToSymB_toAbsF_dual_aux env L Γ Γ_symB S γt F 0 hinner fTys vs hm_nsb hm_nl hm_mp) $$ Hlist with
                ⟨%qs_new, %⟨hnp, hsum⟩, Hlist', Habs⟩
              iexists qs_new
              isplitr; · { ipureintro; exact ⟨hnp, fun owns' L' ℓ_p => by simpa [valShrFracSum] using hsum owns' L' ℓ_p⟩ }
              isplitl [Hlist']
              · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.tuple fs) (.tuple vs) hnot τ).2
                rw [hs]; iapply (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F.half fs id rs ts cs trs vs hst).2
                isplitr; · { ipureintro; exact hl }; iexact Hlist'
              · iexact Habs
          | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      · cases hs : ovsStripPatterns τ with
        | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
        | adt id rs ts cs trs =>
          cases v_llbc with
          | variant d' vs =>
            by_cases h12 : tid = id ∧ disc = d'
            · rcases h12 with ⟨rfl, rfl⟩
              cases hen : enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs with
              | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]; iintro %hf; cases hf
              | some vTys =>
                refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc fs rs ts cs trs vs hen).1.trans ?_
                iintro ⟨%hl, Hlist⟩
                icases (splitList_valToSymB_toAbsF_dual_aux env L Γ Γ_symB S γt F 0 hinner vTys vs hm_nsb hm_nl hm_mp) $$ Hlist with
                  ⟨%qs_new, %⟨hnp, hsum⟩, Hlist', Habs⟩
                iexists qs_new
                isplitr; · { ipureintro; exact ⟨hnp, fun owns' L' ℓ_p => by simpa [valShrFracSum] using hsum owns' L' ℓ_p⟩ }
                isplitl [Hlist']
                · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.variant tid vid disc fs) (.variant disc vs) hnot τ).2
                  rw [hs]; iapply (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F.half tid vid disc fs rs ts cs trs vs hen).2
                  isplitr; · { ipureintro; exact hl }; iexact Hlist'
                · iexact Habs
            · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
              have hbf : ((tid == id) && (disc == d')) = false := Bool.eq_false_iff.mpr fun h => by
                simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h12 h
              simp only [hbf, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
          | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      · cases hs : ovsStripPatterns τ with
        | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
        | array et' len =>
          cases v_llbc with
          | array vs =>
            refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy et' fs len vs).1.trans ?_
            iintro ⟨%hl, Hlist⟩
            icases (splitList_valToSymB_toAbsF_dual_aux env L Γ Γ_symB S γt F 0 hinner (List.replicate fs.length et') vs hm_nsb hm_nl hm_mp) $$ Hlist with
              ⟨%qs_new, %⟨hnp, hsum⟩, Hlist', Habs⟩
            iexists qs_new
            isplitr; · { ipureintro; exact ⟨hnp, fun owns' L' ℓ_p => by simpa [valShrFracSum] using hsum owns' L' ℓ_p⟩ }
            isplitl [Hlist']
            · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.array elemTy fs) (.array vs) hnot τ).2
              rw [hs]; iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F.half elemTy et' fs len vs).2
              isplitr; · { ipureintro; exact hl }; iexact Hlist'
            · iexact Habs
          | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      · cases hs : ovsStripPatterns τ with
        | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
        | slice et' =>
          cases v_llbc with
          | slice vs =>
            refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy et' fs vs).1.trans ?_
            iintro ⟨%hl, Hlist⟩
            icases (splitList_valToSymB_toAbsF_dual_aux env L Γ Γ_symB S γt F 0 hinner (List.replicate fs.length et') vs hm_nsb hm_nl hm_mp) $$ Hlist with
              ⟨%qs_new, %⟨hnp, hsum⟩, Hlist', Habs⟩
            iexists qs_new
            isplitr; · { ipureintro; exact ⟨hnp, fun owns' L' ℓ_p => by simpa [valShrFracSum] using hsum owns' L' ℓ_p⟩ }
            isplitl [Hlist']
            · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.slice elemTy fs) (.slice vs) hnot τ).2
              rw [hs]; iapply (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F.half elemTy et' fs vs).2
              isplitr; · { ipureintro; exact hl }; iexact Hlist'
            · iexact Habs
          | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | array et' len =>
          cases v_llbc with
          | array vs =>
            refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy et' fs len vs).1.trans ?_
            iintro ⟨%hl, Hlist⟩
            icases (splitList_valToSymB_toAbsF_dual_aux env L Γ Γ_symB S γt F 0 hinner (List.replicate fs.length et') vs hm_nsb hm_nl hm_mp) $$ Hlist with
              ⟨%qs_new, %⟨hnp, hsum⟩, Hlist', Habs⟩
            iexists qs_new
            isplitr; · { ipureintro; exact ⟨hnp, fun owns' L' ℓ_p => by simpa [valShrFracSum] using hsum owns' L' ℓ_p⟩ }
            isplitl [Hlist']
            · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.slice elemTy fs) (.array vs) hnot τ).2
              rw [hs]; iapply (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F.half elemTy et' fs len vs).2
              isplitr; · { ipureintro; exact hl }; iexact Hlist'
            · iexact Habs
          | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

  private theorem splitList_valToSymB_toAbsF_dual_aux (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (F : BorShrFracMap) (k : Nat) {opaqueAdts : List TypeDeclId}
      {fs : List SymVal} {As : List RegionAbs} (hto : ToAbsList krate opaqueAdts fs As)
      (τs : List SymTy) (vs : List LLBCVal)
      (hnsb : ∀ f ∈ fs, f.hasNoSymB = true) (hnl : ∀ f ∈ fs, f.hasNoLoans = true)
      (hmp : ∀ f ∈ fs, f.mutBorrowPayloadsPlain = true) :
      OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs ⊢@{IProp GF}
        ∃ fs_new : List AbsEntryFrac,
          ⌜(∀ f ∈ fs_new, f ≠ .parked) ∧
            ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
            valShrFracSumList owns' L' F ℓ_p k fs =
              valShrFracSumList owns' L' F.half ℓ_p k fs +
                absEntriesShrFracSum owns' L' (As.flatMap RegionAbs.entries) fs_new ℓ_p⌝ ∗
          OwnValLoanFracList env L Γ Γ_symB S γt F.half k fs τs vs ∗
          InterpAbsEntriesF env L Γ Γ_symB S γt (As.flatMap RegionAbs.entries) fs_new := by
    cases hto with
    | nil =>
      cases τs with
      | cons _ _ =>
        refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] _ vs (by simp)).1.trans ?_
        iintro %hf; cases hf
      | nil =>
        cases vs with
        | cons _ _ =>
          refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] [] _ (by simp)).1.trans ?_
          iintro %hf; cases hf
        | nil =>
          iintro _
          iexists []
          isplitr
          · ipureintro; refine ⟨(fun _ h => by cases h), fun owns' L' ℓ_p => ?_⟩
            rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; simp [absEntriesShrFracSum]
          isplitl []
          · iapply (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F.half k).2; ipureintro; trivial
          · simp only [List.flatMap_nil]; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    | @cons f fs' As₁ As₂ hd tl _ =>
      cases τs with
      | nil =>
        refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs') [] vs (by simp)).1.trans ?_
        iintro %hf; cases hf
      | cons t ts =>
        cases vs with
        | nil =>
          refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs') (t :: ts) [] (by simp)).1.trans ?_
          iintro %hf; cases hf
        | cons v vs' =>
          simp only [List.flatMap_append]
          refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs' t ts v vs').1.trans ?_
          iintro ⟨Hhd, Htl⟩
          icases (split_valToSymB_toAbsF_dual_aux env L Γ Γ_symB S γt (F.atIdx k) hd t v
            (hnsb f (.head _)) (hnl f (.head _)) (hmp f (.head _))) $$ Hhd with
            ⟨%fs1, %⟨hnp1, hsum1⟩, Hhd', Habs1⟩
          icases (splitList_valToSymB_toAbsF_dual_aux env L Γ Γ_symB S γt F (k + 1) tl ts vs'
            (fun g hg => hnsb g (.tail _ hg)) (fun g hg => hnl g (.tail _ hg)) (fun g hg => hmp g (.tail _ hg))) $$ Htl with
            ⟨%fs2, %⟨hnp2, hsum2⟩, Htl', Habs2⟩
          ihave %hlen1 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt
            (As₁.flatMap RegionAbs.entries) fs1 $$ Habs1
          iexists (fs1 ++ fs2)
          isplitr
          · ipureintro; refine ⟨fun x hx => (List.mem_append.mp hx).elim (hnp1 x) (hnp2 x), fun owns' L' ℓ_p => ?_⟩
            rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def (F := F.half)]
            rw [absEntriesShrFracSum_append owns' L' _ _ _ _ ℓ_p hlen1]
            have h1 := hsum1 owns' L' ℓ_p
            have h2 := hsum2 owns' L' ℓ_p
            rw [BorShrFracMap.half_atIdx] at h1
            dsimp only
            rw [h1, h2]; grind
          isplitl [Hhd' Htl']
          · iapply (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F.half k f fs' t ts v vs').2
            rw [BorShrFracMap.half_atIdx]; iframe Hhd' Htl'
          · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt _ _ fs1 fs2 hlen1).mpr
            iframe Habs1 Habs2
end

/-- Dual-`(owns', L')` fraction-conserving `valToSymB` split (`[P1-1]`):
    splits `F ↦ F.half + fs_new` while proving conservation simultaneously for BOTH
    `stateShrFracSumPhys` (`L' = wit.L`) AND `stateShrFracSumSym` (`L' = id`)! -/
theorem OwnValLoanFrac_valToSymB_toAbsF_dual (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (v : SymVal) (σ : SymId) (τ_b ty : SymTy)
    (v_llbc : LLBCVal) {opaqueAdts : List TypeDeclId} {As : List RegionAbs}
    (hnoSymB : v.hasNoSymB = true) (hnoLoans : v.hasNoLoans = true) (hnl_false : v.hasLoans = false)
    (hcanMove : v.canMove = true) (hmutPlain : v.mutBorrowPayloadsPlain = true)
    (hto : ToAbs krate opaqueAdts v As) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v ty v_llbc ⊢@{IProp GF}
      ∃ fs_new : List AbsEntryFrac,
        ⌜(∀ f ∈ fs_new, f ≠ .parked) ∧
          ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
          valShrFracSum owns' L' F ℓ_p v =
            valShrFracSum owns' L' F.half ℓ_p v +
              absEntriesShrFracSum owns' L' (As.flatMap RegionAbs.entries) fs_new ℓ_p⌝ ∗
        OwnValLoanFrac env L Γ (Γ_symB.insert σ ⟨v, ty, F.half, hnoSymB, hnl_false, hcanMove, .none⟩) S γt F' (.symB σ τ_b) ty v_llbc ∗
        InterpAbsEntriesF env L Γ (Γ_symB.insert σ ⟨v, ty, F.half, hnoSymB, hnl_false, hcanMove, .none⟩) S γt (As.flatMap RegionAbs.entries) fs_new := by
  refine (split_valToSymB_toAbsF_dual_aux env L Γ Γ_symB S γt F hto ty v_llbc hnoSymB hnoLoans hmutPlain).trans ?_
  iintro ⟨%fs_new, %⟨hnp, hsum⟩, Hv, Habs⟩
  iexists fs_new
  isplitr; · ipureintro; exact ⟨hnp, hsum⟩
  isplitl [Hv]
  · iapply (OwnValLoanFrac_valToSymB env L Γ Γ_symB S γt F.half F' v σ τ_b ty v_llbc hnoSymB hnl_false hcanMove)
    iexact Hv
  · iapply (InterpAbsEntriesF_congr_ctx env γt fs_new
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun e he σ' hs' => by simp [ovs_toAbs_noSymB_entries hto hnoSymB e he σ'] at hs')
      (fun e he σ' _ hs' _ => by simp [ovs_toAbs_noSymB_entries hto hnoSymB e he σ'] at hs')
      (fun _ _ _ _ => rfl)).mpr
    iexact Habs

/-- Typed hole focus side-condition for `valToSymB` & `borToAbs` (`[P1-7]`):
    asserts that at the active non-`.borrowMut`, non-`.loanShr` root of `h`,
    `toAbsCtxSubTy?` extracts a sub-type `τ_sub` with `ty.eqUpToErasedRegions τ_sub = true`,
    and `dropRoot?` carries an external mutable loan (`cfg.ptrLoan ∈ sc.ext.mutLoans`). -/
structure BorHoleTyped (sc : CharonStateCtx T GF Eff pc krate fd)
    {γt : LLBCThreadId} {env_exec : SymExecEnv sc.ctx}
    (Ω : SymState) (wit : CharonStateWit sc γt Ω env_exec) (h : SymHole) (ty : SymTy) : Prop where
  dropLoanExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans
  local_ok :
    ∀ (x : LocalId) (C : SymValCtx) (τ_x : SymTy),
      h = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) → sc.localTy? x = some τ_x →
      ∃ τ_sub, toAbsCtxSubTy? sc.env.krate C τ_x = some τ_sub ∧ ty.eqUpToErasedRegions τ_sub = true
  anon_ok :
    ∀ (u : LLBC.Unnamed) (C : SymValCtx) (τ_u : SymTy),
      h = .anonHole u C → wit.anonTy? u = some τ_u →
      ∃ τ_sub, toAbsCtxSubTy? sc.env.krate C τ_u = some τ_sub ∧ ty.eqUpToErasedRegions τ_sub = true

/-- Derive `BorHoleTyped` unconditionally from `CharonFunStaticHoleWf`, `h.insideBorrowMut = false`,
    `dropLoanExt`, and 5-arg `fdHoleMatchesStaticTy` (`[P1-B112-2,3,5]`). -/
theorem BorHoleTyped.of_fdHoleMatchesStaticTy
    {sc : CharonStateCtx T GF Eff pc krate fd} (hstat : CharonFunStaticHoleWf sc)
    (hdropExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans)
    {γt : LLBCThreadId} {env_exec : SymExecEnv sc.ctx}
    {Ω : SymState} (wit : CharonStateWit sc γt Ω env_exec) {h : SymHole} {ty : SymTy}
    (hnotInBor : h.insideBorrowMut = false)
    (hmatch : fdHoleMatchesStaticTy krate sc.ctx.aliasFuel fd h ty = true) :
    BorHoleTyped sc Ω wit h ty where
  dropLoanExt := hdropExt
  local_ok x C τ_x hh hndg hty_x :=
    (ValToSymHoleTyped.of_fdHoleMatchesStaticTy hstat wit hmatch).local_ok x C τ_x hh hndg hty_x
      (fun ℓ C_in _ hC => by subst hh hC; dsimp only [SymHole.insideBorrowMut, SymHole.ctx] at hnotInBor; simp [SymValCtx.insideBorrowMut] at hnotInBor)
  anon_ok u C τ_u hh hty_u :=
    (ValToSymHoleTyped.of_fdHoleMatchesStaticTy hstat wit hmatch).anon_ok u C τ_u hh hty_u

/-- Concrete `[P1-7]` `ValToSymBBridge.sub_ty_own` discharge from `ToAbsEnvCoherent sc`. -/
theorem sub_ty_own_of_toAbsEnvCoherent
    (sc : CharonStateCtx T GF Eff pc krate fd) (henv : ToAbsEnvCoherent sc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (σ : SymId) (ty : SymTy) (v : SymVal) :
    ∀ (F : BorShrFracMap) (τ_sub : SymTy) (v_sub : LLBCVal),
      ty.eqUpToErasedRegions τ_sub = true →
      (OwnValLoanFrac sc.env L Γ Γ_symB S γt F v τ_sub v_sub ⊢@{IProp GF}
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F v ty v_sub) ∧
      (∀ (e_new : SymBValEntry), e_new.valSym = v → e_new.fracMap = F.half → e_new.inner = .none →
        OwnValLoanFrac sc.env L Γ (Γ_symB.insert σ e_new) S γt F (.symB σ ty) ty v_sub ⊢@{IProp GF}
          OwnValLoanFrac sc.env L Γ (Γ_symB.insert σ e_new) S γt F (.symB σ ty) τ_sub v_sub) :=
  fun F τ_sub v_sub heq =>
    ⟨(OwnValLoanFrac_eqUpToErasedRegions_iff sc.env L Γ Γ_symB S γt henv.hEraseRes henv.hEraseSem F v ty τ_sub v_sub heq).mpr,
     fun e_new _ _ _ =>
       (OwnValLoanFrac_eqUpToErasedRegions_iff sc.env L Γ (Γ_symB.insert σ e_new) S γt henv.hEraseRes henv.hEraseSem F (.symB σ ty) ty τ_sub v_sub heq).mp⟩

/-- Concrete constructor for `ValToSymBBridge` (`[P1-7]`) discharging `sub_ty_own` from `ToAbsEnvCoherent sc`. -/
noncomputable def mkValToSymBBridge
    (sc : CharonStateCtx T GF Eff pc krate fd) (henv : ToAbsEnvCoherent sc)
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {U : LLBC.Loan → Option Nat}
    {Ω Ω' : SymState} {env_exec : SymExecEnv sc.ctx}
    {σ : SymId} {ty : SymTy} {v : SymVal} {As : List RegionAbs}
    (_hno_erased : ty.allRegions.all (· != .erased) = true)
    (heval_ex : ∃ a_l1 : sc.ctx.carrier ty, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v ty a_l1)
    (hMutErase : MutLoanSlotTyCoherent sc.env L U Ω')
    (hUnsize : ∀ sr : SlotResMap sc.ctx GF, UnsizeReadyInv sc.ctx sr L U Ω → UnsizeReadyInv sc.ctx sr L U Ω')
    (hOriginInj :
      ∀ ℓ₁ v₁ ty₁, .borrowMut ℓ₁ v₁ ∈ As.flatMap RegionAbs.entries →
        v₁.absBorrowMutPointeeTy? = some ty₁ → ty₁.hasBorrows = true →
      ∀ ℓ₂ v₂ ty₂, .borrowMut ℓ₂ v₂ ∈ As.flatMap RegionAbs.entries →
        v₂.absBorrowMutPointeeTy? = some ty₂ → ty₂.hasBorrows = true →
        ℓ₁ ≠ ℓ₂ → env_exec.innerOrigin ℓ₁ ≠ env_exec.innerOrigin ℓ₂)
    (hEndableFlatMut :
      ∀ ℓ₀ v₀ ty₀, .borrowMut ℓ₀ v₀ ∈ As.flatMap RegionAbs.entries →
        v₀.absBorrowMutPointeeTy? = some ty₀ →
        ty₀.hasBorrows = false → Nonempty (sc.ctx.carrier ty₀) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? ty₀ = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore ty₀ = .slice e_sl) → isUnsizedTarget sc.env ty₀ = true))
    (slotResExt : SlotResMap sc.ctx GF → SlotResMap sc.ctx GF)
    (slotResExt_ne : ∀ sr k, (∀ r, k ≠ .proj σ r) → slotResExt sr k = sr k)
    (slotResExt_erase : ∀ sr, SlotResEraseCoherent sc.ctx sr L U (· ∈ Ω.allLoans) →
      SlotResEraseCoherent sc.ctx (slotResExt sr) L U (· ∈ Ω'.allLoans))
    (slotResWitExt : ∀ sr, CharonSlotResWit sc.env sc.ctx sc.bridge L γt sr →
      CharonSlotResWit sc.env sc.ctx sc.bridge L γt (slotResExt sr))
    (relay_dom : ∀ (aid : AbsId) (regions : List RegionVar) m_in,
      OutputKeyDom { id := aid, regions, entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
        [] [] (valToSymBRelay sc.opaqueAdts sc.ctx σ ty v m_in))
    (relay_trans : ∀ (sr : SlotResMap sc.ctx GF) (_aid : AbsId) (_regions : List RegionVar) fs_new m_in,
      let entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r])
      entries.length = fs_new.length →
      InterpAbsInEntries sc.env sc.ctx sc.bridge L γt (slotResExt sr) U m_in entries -∗
      InterpAbsOutEntries sc.env sc.ctx sc.bridge L Γ Γ_symB S γt (slotResExt sr) U
        (valToSymBRelay sc.opaqueAdts sc.ctx σ ty v m_in) entries fs_new) :
    ValToSymBBridge krate sc.opaqueAdts sc.env sc.ctx sc.bridge L Γ Γ_symB S γt U Ω Ω' sc.sglobSig env_exec σ ty v As where
  eval_exists := heval_ex
  sub_ty_own := sub_ty_own_of_toAbsEnvCoherent sc henv L Γ Γ_symB S γt σ ty v
  hMutEraseCoherent := hMutErase
  hUnsizeReady := hUnsize
  hBorrowMutOriginInj := hOriginInj
  hEndableFlatMut := hEndableFlatMut
  slotResExt := slotResExt
  slotResExt_ne := slotResExt_ne
  slotResExt_erase := slotResExt_erase
  slotResWitExt := slotResWitExt
  relay_dom := relay_dom
  relay_trans := relay_trans

/-- Ruling out `drop_glue` root slot (`x = 1`, `sc.dropRoot? = some cfg`) at any non-`.borrowMut`,
    non-`.bot` hole whose mutable borrows are backed inside `Ω`. -/
theorem DropGlueRootSlot_elim_of_backedMut
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {Ω : SymState} (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (F_1 : BorShrFracMap) (cfg : DropGlueRootSlotCfg sc.env)
    {C : SymValCtx} {v : SymVal}
    (hcfg : sc.dropRoot? = some cfg)
    (hdropExt : ∀ cfg₀, sc.dropRoot? = some cfg₀ → cfg₀.ptrLoan ∈ sc.ext.mutLoans)
    (hnotInBor : C.insideBorrowMut = false)
    (hnotBot : ∀ t, v ≠ .bot t)
    (hbackedMut : (mutBorrowsInVal v).all Ω.hasLoanMut = true) :
    DropGlueRootSlot sc.env L Γ Γ_symB S γt γf fr F_1 cfg (.live (C.plug v)) ⊢@{IProp GF} ⌜False⌝ := by
  cases C with
  | borrowMut _ _ => simp [SymValCtx.insideBorrowMut] at hnotInBor
  | box _ | loanShr _ _ | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _ =>
    exact DropGlueRootSlot_elim_of_not_borrowMut_not_bot sc.env L Γ Γ_symB S γt γf fr F_1 cfg
      (fun _ _ h => by cases h) (fun _ h => by cases h)
  | hole =>
    simp only [SymValCtx.plug]
    cases v with
    | bot t => exact absurd rfl (hnotBot t)
    | borrowMut ℓ w =>
      icases (DropGlueRootSlot_live_borrowMut_iff sc.env L Γ Γ_symB S γt γf fr F_1 cfg ℓ w).1 with Hiff
      iintro Hdg
      icases Hiff $$ Hdg with ⟨_, _, %hℓ_eq, _⟩
      exfalso
      have hhas : Ω.hasLoanMut ℓ = true := by
        simp only [List.all_eq_true] at hbackedMut
        exact hbackedMut ℓ (by rw [mem_mutBorrowsInVal_iff]; simp [SymVal.containsBorrowMut])
      have hcont : Ω.containsLoanMut ℓ := by
        unfold SymState.hasLoanMut at hhas
        simp only [Bool.or_eq_true, List.any_eq_true] at hhas
        rcases hhas with (⟨⟨y, sl⟩, hm, hsl⟩ | ⟨⟨u, w'⟩, hm, hw'⟩) | ⟨A, hA, hAc⟩
        · have hy := (Ω.getLocal?_eq_some_iff_mem_toList y sl).mpr hm
          cases sl with
          | dead _ => cases hsl
          | live w' => exact Or.inl ⟨y, w', hy, hsl⟩
        · exact Or.inr (Or.inl ⟨u, w', (Ω.getAnon?_eq_some_iff_mem_toList u w').mpr hm, hw'⟩)
        · exact Or.inr (Or.inr ⟨A, hA, hAc⟩)
      exact hwf.countingWF.mutCons.extDisjMut ℓ (hℓ_eq ▸ hdropExt cfg hcfg) hcont
    | _ =>
      exact DropGlueRootSlot_elim_of_not_borrowMut_not_bot sc.env L Γ Γ_symB S γt γf fr F_1 cfg
        (fun _ _ h => by cases h) (fun _ h => by cases h)

mutual
  private theorem toAbs_containsSym_aux {opaqueAdts : List TypeDeclId} {s : SymId} :
      ∀ {w : SymVal} {As' : List RegionAbs}, ToAbs krate opaqueAdts w As' →
        ∀ B ∈ As', ∀ e ∈ B.entries, e.containsSym s = true → w.containsSym s = true
    | _, _, .empty _, _, hB, _, _, _ | _, _, .borrowFake _, _, hB, _, _, _ => by cases hB
    | _, _, .box hinner, B, hB, e, he, hc => by
      simpa [SymVal.containsSym] using toAbs_containsSym_aux hinner B hB e he hc
    | _, _, .sharedBorrow _ _ _ _ _, B, hB, e, he, hc
    | _, _, .mutLoan _ _ _ _ _, B, hB, e, he, hc => by
      simp only [List.mem_singleton] at hB; subst hB; simp only [List.mem_singleton] at he; subst he; cases hc
    | _, _, .sharedLoan _ _ _ _ _ _, B, hB, e, he, hc => by
      simp only [List.mem_singleton] at hB; subst hB; simp only [List.mem_singleton] at he; subst he
      simpa [SymVal.containsSym, AbsProjEntry.containsSym] using hc
    | _, _, .symB _ _ _ _ _ _ _, B, hB, e, he, hc => by
      simp only [List.mem_singleton] at hB; subst hB
      rw [List.mem_map] at he; rcases he with ⟨_, _, rfl⟩
      simpa [SymVal.containsSym, AbsProjEntry.containsSym] using hc
    | _, _, .mutBorrow _ _ _ hinner _ _ _, B, hB, e, he, hc => by
      simp only [List.mem_singleton] at hB; subst hB
      rcases List.mem_cons.mp he with rfl | htl
      · simp [AbsProjEntry.containsSym, SymVal.containsSym] at hc
      · obtain ⟨B₂, hB₂, hm₂⟩ := List.mem_flatMap.mp htl
        simpa [SymVal.containsSym] using toAbs_containsSym_aux hinner B₂ hB₂ e hm₂ hc
    | _, _, .container hfs hlist, B, hB, e, he, hc => by
      obtain ⟨f, hf, hcf⟩ := toAbsList_containsSym_aux hlist B hB e he hc
      rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        (simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hcf⟩)

  private theorem toAbsList_containsSym_aux {opaqueAdts : List TypeDeclId} {s : SymId} :
      ∀ {ws : List SymVal} {As' : List RegionAbs}, ToAbsList krate opaqueAdts ws As' →
        ∀ B ∈ As', ∀ e ∈ B.entries, e.containsSym s = true → ∃ f ∈ ws, f.containsSym s = true
    | _, _, .nil, _, hB, _, _, _ => by cases hB
    | _, _, .cons hd tl _, B, hB, e, he, hc => by
      rcases List.mem_append.mp hB with h1 | h2
      · exact ⟨_, .head _, toAbs_containsSym_aux hd B h1 e he hc⟩
      · obtain ⟨f, hf, hcf⟩ := toAbsList_containsSym_aux tl B h2 e he hc
        exact ⟨f, .tail _ hf, hcf⟩
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem toAbs_containsSym_imp {opaqueAdts : List TypeDeclId} {s : SymId}
    {w : SymVal} {As' : List RegionAbs} (hto : ToAbs krate opaqueAdts w As') :
    ∀ B ∈ As', ∀ e ∈ B.entries, e.containsSym s = true → w.containsSym s = true :=
  toAbs_containsSym_aux hto

mutual
  private theorem toAbs_containsSymB_aux {opaqueAdts : List TypeDeclId} {s : SymId} :
      ∀ {w : SymVal} {As' : List RegionAbs}, ToAbs krate opaqueAdts w As' →
        ∀ B ∈ As', ∀ e ∈ B.entries, e.containsSymB s = true → w.containsSymB s = true
    | _, _, .empty _, _, hB, _, _, _ | _, _, .borrowFake _, _, hB, _, _, _ => by cases hB
    | _, _, .box hinner, B, hB, e, he, hc => by
      simpa [SymVal.containsSymB] using toAbs_containsSymB_aux hinner B hB e he hc
    | _, _, .sharedBorrow _ _ _ _ _, B, hB, e, he, hc
    | _, _, .mutLoan _ _ _ _ _, B, hB, e, he, hc => by
      simp only [List.mem_singleton] at hB; subst hB; simp only [List.mem_singleton] at he; subst he; cases hc
    | _, _, .sharedLoan _ _ _ _ _ _, B, hB, e, he, hc => by
      simp only [List.mem_singleton] at hB; subst hB; simp only [List.mem_singleton] at he; subst he
      simpa [SymVal.containsSymB, AbsProjEntry.containsSymB] using hc
    | _, _, .symB _ _ _ _ _ _ _, B, hB, e, he, hc => by
      simp only [List.mem_singleton] at hB; subst hB
      rw [List.mem_map] at he; rcases he with ⟨_, _, rfl⟩
      simpa [SymVal.containsSymB, AbsProjEntry.containsSymB] using hc
    | _, _, .mutBorrow _ _ _ hinner _ _ _, B, hB, e, he, hc => by
      simp only [List.mem_singleton] at hB; subst hB
      rcases List.mem_cons.mp he with rfl | htl
      · simp [AbsProjEntry.containsSymB, SymVal.containsSymB] at hc
      · obtain ⟨B₂, hB₂, hm₂⟩ := List.mem_flatMap.mp htl
        simpa [SymVal.containsSymB] using toAbs_containsSymB_aux hinner B₂ hB₂ e hm₂ hc
    | _, _, .container hfs hlist, B, hB, e, he, hc => by
      obtain ⟨f, hf, hcf⟩ := toAbsList_containsSymB_aux hlist B hB e he hc
      rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        (simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hcf⟩)

  private theorem toAbsList_containsSymB_aux {opaqueAdts : List TypeDeclId} {s : SymId} :
      ∀ {ws : List SymVal} {As' : List RegionAbs}, ToAbsList krate opaqueAdts ws As' →
        ∀ B ∈ As', ∀ e ∈ B.entries, e.containsSymB s = true → ∃ f ∈ ws, f.containsSymB s = true
    | _, _, .nil, _, hB, _, _, _ => by cases hB
    | _, _, .cons hd tl _, B, hB, e, he, hc => by
      rcases List.mem_append.mp hB with h1 | h2
      · exact ⟨_, .head _, toAbs_containsSymB_aux hd B h1 e he hc⟩
      · obtain ⟨f, hf, hcf⟩ := toAbsList_containsSymB_aux tl B h2 e he hc
        exact ⟨f, .tail _ hf, hcf⟩
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem toAbs_containsSymB_imp {opaqueAdts : List TypeDeclId} {s : SymId}
    {w : SymVal} {As' : List RegionAbs} (hto : ToAbs krate opaqueAdts w As') :
    ∀ B ∈ As', ∀ e ∈ B.entries, e.containsSymB s = true → w.containsSymB s = true :=
  toAbs_containsSymB_aux hto

mutual
  private theorem toAbs_containsEnvSymTy_aux {opaqueAdts : List TypeDeclId} {s : SymId} {τ' : SymTy} :
      ∀ {w : SymVal} {As' : List RegionAbs}, ToAbs krate opaqueAdts w As' →
        (∃ B ∈ As', (∃ ℓ u, .borrowMut ℓ u ∈ B.entries ∧ symValContainsSymTy s τ' u) ∨
          (∃ ℓ sn, .loanShr ℓ sn ∈ B.entries ∧ symValContainsSymTy s τ' sn)) →
        symValContainsSymTy s τ' w
    | _, _, .empty _, ⟨_, hB, _⟩ | _, _, .borrowFake _, ⟨_, hB, _⟩ => by cases hB
    | _, _, .box hinner, hm => .box (toAbs_containsEnvSymTy_aux hinner hm)
    | _, _, .sharedBorrow _ _ _ _ _, ⟨B, hB, hm⟩
    | _, _, .mutLoan _ _ _ _ _, ⟨B, hB, hm⟩ => by
      simp only [List.mem_singleton] at hB; subst hB
      rcases hm with ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ <;> simp at h0
    | _, _, .sharedLoan _ _ _ _ _ _, ⟨B, hB, hm⟩ => by
      simp only [List.mem_singleton] at hB; subst hB
      rcases hm with ⟨_, _, h0, _⟩ | ⟨_, _, h0, hw⟩ <;> simp only [List.mem_singleton] at h0
      · cases h0
      · injection h0 with _ hwe; exact .loanShr (hwe ▸ hw)
    | _, _, .symB _ _ _ _ _ _ _, ⟨B, hB, hm⟩ => by
      simp only [List.mem_singleton] at hB; subst hB
      rcases hm with ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ <;> rw [List.mem_map] at h0 <;> rcases h0 with ⟨_, _, h1⟩ <;> cases h1
    | _, _, .mutBorrow _ _ _ hinner _ _ _, ⟨B, hB, hm⟩ => by
      simp only [List.mem_singleton] at hB; subst hB
      rcases hm with ⟨ℓ₀, u₀, h0, hu⟩ | ⟨ℓ₀, sn₀, h0, hsn⟩ <;> rcases List.mem_cons.mp h0 with h1 | htl
      · simp at h1; rcases h1 with ⟨_, rfl⟩; cases hu
      · obtain ⟨B₂, hB₂, hm₂⟩ := List.mem_flatMap.mp htl
        exact .borrowMut (toAbs_containsEnvSymTy_aux hinner ⟨B₂, hB₂, Or.inl ⟨ℓ₀, u₀, hm₂, hu⟩⟩)
      · cases h1
      · obtain ⟨B₂, hB₂, hm₂⟩ := List.mem_flatMap.mp htl
        exact .borrowMut (toAbs_containsEnvSymTy_aux hinner ⟨B₂, hB₂, Or.inr ⟨ℓ₀, sn₀, hm₂, hsn⟩⟩)
    | _, _, .container hfs hlist, hm => by
      obtain ⟨f, hf, hcf⟩ := toAbsList_containsEnvSymTy_aux hlist hm
      rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact .tuple hf hcf
      · exact .variant hf hcf
      · exact .array hf hcf
      · exact .slice hf hcf

  private theorem toAbsList_containsEnvSymTy_aux {opaqueAdts : List TypeDeclId} {s : SymId} {τ' : SymTy} :
      ∀ {ws : List SymVal} {As' : List RegionAbs}, ToAbsList krate opaqueAdts ws As' →
        (∃ B ∈ As', (∃ ℓ u, .borrowMut ℓ u ∈ B.entries ∧ symValContainsSymTy s τ' u) ∨
          (∃ ℓ sn, .loanShr ℓ sn ∈ B.entries ∧ symValContainsSymTy s τ' sn)) →
        ∃ f ∈ ws, symValContainsSymTy s τ' f
    | _, _, .nil, ⟨_, hB, _⟩ => by cases hB
    | _, _, .cons hd tl _, ⟨B, hB, hm⟩ => by
      rcases List.mem_append.mp hB with h1 | h2
      · exact ⟨_, .head _, toAbs_containsEnvSymTy_aux hd ⟨B, h1, hm⟩⟩
      · obtain ⟨f, hf, hcf⟩ := toAbsList_containsEnvSymTy_aux tl ⟨B, h2, hm⟩
        exact ⟨f, .tail _ hf, hcf⟩
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem toAbs_containsEnvSymTy_imp {opaqueAdts : List TypeDeclId} {s : SymId} {τ' : SymTy}
    {w : SymVal} {As' : List RegionAbs} (hto : ToAbs krate opaqueAdts w As') :
    (∃ B ∈ As', (∃ ℓ u, .borrowMut ℓ u ∈ B.entries ∧ symValContainsSymTy s τ' u) ∨
      (∃ ℓ sn, .loanShr ℓ sn ∈ B.entries ∧ symValContainsSymTy s τ' sn)) →
    symValContainsSymTy s τ' w :=
  toAbs_containsEnvSymTy_aux hto

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem toAbs_containsSym_of_containsSymB {σ : SymId} :
    ∀ {w : SymVal}, w.containsSymB σ = true → w.containsSym σ = true := by
  intro w; induction w using SymVal.ind with
  | symB _ _ => intro h; simpa [SymVal.containsSymB, SymVal.containsSym] using h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; simpa [SymVal.containsSym] using ih (by simpa [SymVal.containsSymB] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h
    simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨f, hf, ih f hf hcf⟩
  | _ => intro h; simp [SymVal.containsSymB] at h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem toAbs_snap_containsPlainSym_imp_ty {σ : SymId} :
    ∀ (s : SymBInnerSnap), s.containsPlainSym σ = true → ∃ τ₀, s.ContainsPlainSymTy σ τ₀ := by
  have hval_ty : ∀ w : SymVal, w.hasNoSymB = true → w.containsSym σ = true → ∃ τ₀, symValContainsSymTy σ τ₀ w := by
    intro w; induction w using SymVal.ind with
    | sym s τ₀ => intro _ hs; simp only [SymVal.containsSym, beq_iff_eq] at hs; subst hs; exact ⟨τ₀, .sym⟩
    | symB _ _ => intro hns; simp [SymVal.hasNoSymB] at hns
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      intro hns hs; obtain ⟨τ₀, ht⟩ := ih (by simpa [SymVal.hasNoSymB] using hns) (by simpa [SymVal.containsSym] using hs)
      exact ⟨τ₀, by first | exact .box ht | exact .borrowMut ht | exact .loanShr ht⟩
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro hns hs; have hns' := ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hns)
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hs
      rcases hs with ⟨f, hf, hsf⟩; obtain ⟨τ₀, ht⟩ := ih f hf (hns' f hf) hsf
      exact ⟨τ₀, by first | exact .tuple hf ht | exact .variant hf ht | exact .array hf ht | exact .slice hf ht⟩
    | _ => intro _ hs; simp [SymVal.containsSym] at hs
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro hs; simp at hs
  | shr v_in _ sub hns _ _ ih =>
    intro hs; simp only [SymBInnerSnap.containsPlainSym, Bool.or_eq_true] at hs
    rcases hs with hv | hsub
    · obtain ⟨τ₀, ht⟩ := hval_ty v_in hns hv
      exact ⟨τ₀, by unfold SymBInnerSnap.ContainsPlainSymTy; rw [SymBInnerContainsSymTy]; exact Or.inl ht⟩
    · obtain ⟨τ₀, ht⟩ := ih hsub
      exact ⟨τ₀, by unfold SymBInnerSnap.ContainsPlainSymTy; rw [SymBInnerContainsSymTy]; exact Or.inr ht⟩
  | fields ss ih =>
    intro hs; simp only [SymBInnerSnap.containsPlainSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hs
    rcases hs with ⟨s', hs', hc'⟩; obtain ⟨τ₀, ht⟩ := ih s' hs' hc'
    exact ⟨τ₀, by unfold SymBInnerSnap.ContainsPlainSymTy; rw [SymBInnerContainsSymTy]; exact ⟨s', hs', ht⟩⟩

private theorem OwnLocalSlots_erase_insert_symB
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (F_loc : LocalId → BorShrFracMap) (llbcLoc : LocalId → LLBCVal)
    (Ω : SymState) (σ : SymId) (e_new : SymBValEntry) (x₀ : LocalId)
    (hσB_not_loc : ∀ y w, Ω.getLocal? y = some (.live w) → w.containsSymB σ = false) :
    iprop([∗list] p ∈ (Ω.locals.erase x₀).toList, OwnLocalSlot sc.env L Γ Γ_symB S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc p.1 p.2) ⊢@{IProp GF}
    iprop([∗list] p ∈ (Ω.locals.erase x₀).toList, OwnLocalSlot sc.env L Γ (Γ_symB.insert σ e_new) S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc p.1 p.2) := by
  apply BigSepL.bigSepL_mono; intro _ ⟨y, s⟩ hm
  have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
  rw [Std.ExtTreeMap.getElem?_erase] at hm'
  by_cases hyx : y = x₀
  · subst hyx; simp at hm'
  · have hy : Ω.getLocal? y = some s := by simpa [SymState.getLocal?, Ne.symm hyx] using hm'
    exact (OwnLocalSlot_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? llbcLoc y s
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun σ' w hw hs' => SymBValEnv.get?_insert_ne _ (fun heq => by subst heq; rw [hσB_not_loc y w (hw ▸ hy)] at hs'; cases hs') e_new)
      (fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
      (fun _ _ _ _ => rfl) (fun _ _ => rfl)).2

private theorem OwnAnonSlots_erase_insert_symB
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (anonTy? : LLBC.Unnamed → Option SymTy)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) (σ : SymId) (e_new : SymBValEntry) (u : LLBC.Unnamed)
    (hσB_not_anon : ∀ u' w, Ω.getAnon? u' = some w → w.containsSymB σ = false) :
    OwnAnonSlots sc.env L Γ Γ_symB S γt anonTy? F_anon llbcAnon (Ω.eraseAnon u) ⊢@{IProp GF}
    OwnAnonSlots sc.env L Γ (Γ_symB.insert σ e_new) S γt anonTy? F_anon llbcAnon (Ω.eraseAnon u) := by
  unfold OwnAnonSlots
  apply BigSepL.bigSepL_mono; intro _ ⟨u', w⟩ hm
  have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
  dsimp only [SymState.eraseAnon] at hm'; rw [Std.ExtTreeMap.getElem?_erase] at hm'
  by_cases huu : u' = u
  · subst huu; simp at hm'
  · have hu' : Ω.getAnon? u' = some w := by simpa [SymState.getAnon?, Ne.symm huu] using hm'
    exact (OwnAnonSlot_congr_ctx sc.env γt llbcAnon u' w rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun σ' hs' => SymBValEnv.get?_insert_ne _ (fun heq => by subst heq; rw [hσB_not_anon u' w hu'] at hs'; cases hs') e_new)
      (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)).2

private theorem symStateHasSymBTy_of_containsEnvSymBTy {Ω : SymState} {s : SymId} {τ : SymTy}
    (h : SymStateContainsEnvSymBTy Ω s τ) : SymStateHasSymBTy Ω s τ := by
  rcases h with h1 | h2 | ⟨B, hB, ⟨ℓ, w, hm, hw⟩ | ⟨ℓ, w, hm, hw⟩⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨B, hB, _, hm, Or.inl ⟨ℓ, w, rfl, hw⟩⟩)
  · exact Or.inr (Or.inr ⟨B, hB, _, hm, Or.inr ⟨ℓ, w, rfl, hw⟩⟩)

/-- Hole-root `BorShrFracMap` projection (`(F_loc x).atCtx C` or `(F_anon u).atCtx C`). -/
def borHoleFrac (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap) :
    SymHole → BorShrFracMap
  | .localHole x C => (F_loc x).atCtx C
  | .anonHole u C => (F_anon u).atCtx C

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem projLoans_zip_replicate_none_sum_zero
    (owns' : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L' : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) (σ : SymId) (ty : SymTy) :
    ∀ rs : List RegionVar,
      ((List.zip (rs.map fun r => AbsProjEntry.projLoans σ ty [r]) (List.replicate rs.length AbsEntryFrac.none)).map
        (fun p => absEntrySymBShrFracVal owns' Γ_symB L' ℓ_p p.1 p.2)).sum = 0
  | [] => rfl
  | r :: rs => by
    simp only [List.map_cons, List.length_cons, List.replicate_succ, List.zip_cons_cons, List.sum_cons, absEntrySymBShrFracVal, Rat.zero_add]
    exact projLoans_zip_replicate_none_sum_zero owns' Γ_symB L' ℓ_p σ ty rs

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem valToSymB_fracSum_conservation
    {opaqueAdts : List TypeDeclId} {Ω Ω_mid : SymState} {h : SymHole} {v : SymVal}
    {σ : SymId} {ty : SymTy} {aid : AbsId} {regions : List RegionVar} {As : List RegionAbs}
    (Γ_symB : SymBValEnv) (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (complSyms : List SymId) (fs_as : List AbsEntryFrac)
    (hread : h.read? Ω = some v) (hnotInShr : h.insideLoanShr = false)
    (hnoSymB : v.hasNoSymB = true) (hnl_false : v.hasLoans = false) (hcanMove : v.canMove = true)
    (hfreshAbs : Ω.AbsIdFresh aid) (hnot_comp : σ ∉ complSyms)
    (htoAbs : ToAbs krate opaqueAdts v As) (hwrite : h.write? Ω (.symB σ ty) = some Ω_mid)
    (hlen_as : (As.flatMap RegionAbs.entries).length = fs_as.length)
    (hsum_as : ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      valShrFracSum owns' L' (borHoleFrac F_loc F_anon h) ℓ_p v =
        valShrFracSum owns' L' (borHoleFrac F_loc F_anon h).half ℓ_p v +
          absEntriesShrFracSum owns' L' (As.flatMap RegionAbs.entries) fs_as ℓ_p)
    (hσB_not_loc : ∀ y w, Ω.getLocal? y = some (.live w) → w.containsSymB σ = false)
    (hσB_not_anon : ∀ u' w, Ω.getAnon? u' = some w → w.containsSymB σ = false)
    (hσB_not_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ovsAbsEntryContainsSymB e σ = false) :
    let A_new : RegionAbs :=
      { id := aid, regions
        entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
    let Ω' := Ω_mid.pushAbs A_new
    let e_new : SymBValEntry := ⟨v, ty, (borHoleFrac F_loc F_anon h).half, hnoSymB, hnl_false, hcanMove, .none⟩
    let Γ_symB' := Γ_symB.insert σ e_new
    let fs_new := fs_as ++ List.replicate ty.projRegions.length .none
    let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == aid then fs_new else F_abs id
    (∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      stateShrFracSumPhys owns' krate Ω' Γ_symB' L' F_loc F_anon F_abs' ℓ_p complSyms =
        stateShrFracSumPhys owns' krate Ω Γ_symB L' F_loc F_anon F_abs ℓ_p complSyms) ∧
    (∀ o L₀ ℓ_phys,
      stateResOnlyFracSum o Ω' L₀ F_loc F_anon F_abs' ℓ_phys =
        stateResOnlyFracSum o Ω L₀ F_loc F_anon F_abs ℓ_phys) := by
  intro A_new Ω' e_new Γ_symB' fs_new F_abs'
  have habs_mid : Ω_mid.abs = Ω.abs := SymHole.write?_abs_eq hwrite
  have hnoRes_v : ∀ ℓ, v.containsBorrowRes ℓ = false := toAbs_noBorrowRes htoAbs
  have hF_abs_old : ∀ B ∈ Ω.abs, F_abs' B.id = F_abs B.id := fun B hB => by
    have hne : B.id ≠ aid := fun heq => hfreshAbs ⟨B, hB, heq⟩
    simp [F_abs', hne]
  let fs_proj : List AbsEntryFrac := List.replicate ty.projRegions.length .none
  refine ⟨fun owns' L' ℓ_p => ?_, fun o L₀ ℓ_phys => ?_⟩
  · unfold stateShrFracSumPhys
    rw [complSymsShrFracSum_insert_fresh krate Γ_symB σ e_new L' ℓ_p hnot_comp]
    have hAnew_abs_sum :
        absEntriesShrFracSum owns' L' A_new.entries (F_abs' A_new.id) ℓ_p +
          absProjBorrowsShrFracSum krate Γ_symB' L' ℓ_p A_new.entries +
          absEntriesSymBShrFracSum owns' Γ_symB' L' A_new.entries (F_abs' A_new.id) ℓ_p =
        absEntriesShrFracSum owns' L' (As.flatMap RegionAbs.entries) fs_as ℓ_p := by
      have hF_aid : F_abs' A_new.id = fs_as ++ fs_proj := by simp [F_abs', A_new, fs_new, fs_proj]
      rw [hF_aid]; dsimp only [A_new]
      rw [absEntriesShrFracSum_append owns' L' _ _ fs_as fs_proj ℓ_p hlen_as]
      have hpr_zero : absEntriesShrFracSum owns' L' (ty.projRegions.map fun r => .projLoans σ ty [r]) fs_proj ℓ_p = 0 := by
        dsimp only [fs_proj]
        rw [← List.length_map (f := fun r => AbsProjEntry.projLoans σ ty [r])]
        exact absEntriesShrFracSum_replicate_none owns' L' _ ℓ_p
      have hpb_zero : absProjBorrowsShrFracSum krate Γ_symB' L' ℓ_p
          (As.flatMap RegionAbs.entries ++ ty.projRegions.map fun r => .projLoans σ ty [r]) = 0 := by
        unfold absProjBorrowsShrFracSum; rw [List.map_append, List.sum_append]
        have h1 := (symVal_hasNoSymB_absEntries_zero owns' Γ_symB' L' ℓ_p htoAbs hnoSymB).1
        unfold absProjBorrowsShrFracSum at h1; rw [h1, Rat.zero_add]
        refine os_rat_sum_eq_zero _ _ fun x hx => ?_
        rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
      have hsb_zero : absEntriesSymBShrFracSum owns' Γ_symB' L'
          (As.flatMap RegionAbs.entries ++ ty.projRegions.map fun r => .projLoans σ ty [r]) (fs_as ++ fs_proj) ℓ_p = 0 := by
        unfold absEntriesSymBShrFracSum; rw [List.zip_append hlen_as, List.map_append, List.sum_append]
        have h1 := (symVal_hasNoSymB_absEntries_zero owns' Γ_symB' L' ℓ_p htoAbs hnoSymB).2 fs_as
        unfold absEntriesSymBShrFracSum at h1; rw [h1, Rat.zero_add]
        exact projLoans_zip_replicate_none_sum_zero owns' Γ_symB' L' ℓ_p σ ty ty.projRegions
      rw [hpr_zero, hpb_zero, hsb_zero]; simp
    have hΩ_abs_sum :
        (Ω'.abs.map fun B =>
          absEntriesShrFracSum owns' L' B.entries (F_abs' B.id) ℓ_p +
            absProjBorrowsShrFracSum krate Γ_symB' L' ℓ_p B.entries +
            absEntriesSymBShrFracSum owns' Γ_symB' L' B.entries (F_abs' B.id) ℓ_p).sum =
        (Ω.abs.map fun B =>
          absEntriesShrFracSum owns' L' B.entries (F_abs B.id) ℓ_p +
            absProjBorrowsShrFracSum krate Γ_symB L' ℓ_p B.entries +
            absEntriesSymBShrFracSum owns' Γ_symB L' B.entries (F_abs B.id) ℓ_p).sum +
          absEntriesShrFracSum owns' L' (As.flatMap RegionAbs.entries) fs_as ℓ_p := by
      simp only [Ω', SymState.pushAbs, habs_mid, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hAnew_abs_sum]
      congr 1; congr 1; apply List.map_congr_left; intro B hB
      rw [hF_abs_old B hB]
      have hpr := absProj_absSymB_eq_of_not_containsSymB krate owns' Γ_symB σ e_new L' ℓ_p B (F_abs B.id) (hσB_not_abs B hB)
      rw [hpr.1, hpr.2]
    rw [hΩ_abs_sum]
    have hplug_delta : ∀ (C_i : SymValCtx) (F₀ : BorShrFracMap),
        C_i.insideLoanShr = false → borHoleFrac F_loc F_anon h = F₀.atCtx C_i →
        (C_i.plug v).containsSymB σ = false →
        valShrFracSum owns' L' F₀ ℓ_p (C_i.plug (.symB σ ty)) +
          valSymBShrFracSum owns' Γ_symB' L' ℓ_p (C_i.plug (.symB σ ty)) +
          absEntriesShrFracSum owns' L' (As.flatMap RegionAbs.entries) fs_as ℓ_p =
        valShrFracSum owns' L' F₀ ℓ_p (C_i.plug v) +
          valSymBShrFracSum owns' Γ_symB L' ℓ_p (C_i.plug v) := fun C_i F₀ hns_i hFh hnc_v => by
      have h1 := plug_valShrFracSum_add_comm (ownsSnap := owns') (L := L') (ℓ_phys := ℓ_p)
        (w₁ := .symB σ ty) (w₂ := v) C_i F₀ hns_i
      have hz1 : valShrFracSum owns' L' (F₀.atCtx C_i) ℓ_p (.symB σ ty) = 0 := by rw [valShrFracSum.eq_def]
      rw [hz1, Rat.add_zero] at h1
      have h2 := plug_valSymBShrFracSum_add_comm (ownsSnap := owns') (Γ_symB := Γ_symB') (L := L') (ℓ_phys := ℓ_p)
        (w₁ := .symB σ ty) (w₂ := v) C_i hns_i
      have hz2 : valSymBShrFracSum owns' Γ_symB' L' ℓ_p v = 0 :=
        symValHasNoSymB_valSymBShrFracSum_zero owns' Γ_symB' L' ℓ_p v hnoSymB
      have hsb_new : valSymBShrFracSum owns' Γ_symB' L' ℓ_p (.symB σ ty) =
          valShrFracSum owns' L' (borHoleFrac F_loc F_anon h).half ℓ_p v := by
        rw [valSymBShrFracSum.eq_def]; dsimp only [Γ_symB']
        rw [SymBValEnv.get?_insert_self]; dsimp only [e_new]
        rw [SymBInnerSnap.shrFracSum_none, Rat.add_zero]
      rw [hz2, Rat.add_zero, hsb_new] at h2
      dsimp only [Γ_symB'] at h2
      rw [valSymBShrFracSum_insert_eq_of_not_containsSymB owns' Γ_symB σ e_new L' ℓ_p (C_i.plug v) hnc_v] at h2
      have h3 := hsum_as owns' L' ℓ_p
      rw [hFh] at h2 h3; grind
    have hns_c : h.ctx.insideLoanShr = false := by cases h <;> exact hnotInShr
    rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, hhx, hx₀, hr_eq, hΩm⟩ | ⟨u₀, v_root, hhu, hu₀, hr_eq, hΩm⟩
    · have hFh : borHoleFrac F_loc F_anon h = (F_loc x₀).atCtx h.ctx := by rw [hhx]; rfl
      have hloc_Ω' : Ω'.locals = Ω.locals.insert x₀ (.live (h.ctx.plug (.symB σ ty))) := by
        dsimp only [Ω', SymState.pushAbs]; rw [hΩm]; rfl
      have han_Ω' : Ω'.anons = Ω.anons := by dsimp only [Ω', SymState.pushAbs]; rw [hΩm]; rfl
      rw [hloc_Ω', han_Ω']
      have han_eq : (Ω.anons.toList.map fun (u, w) => valShrFracSum owns' L' (F_anon u) ℓ_p w + valSymBShrFracSum owns' Γ_symB' L' ℓ_p w).sum =
          (Ω.anons.toList.map fun (u, w) => valShrFracSum owns' L' (F_anon u) ℓ_p w + valSymBShrFracSum owns' Γ_symB L' ℓ_p w).sum := by
        congr 1; apply List.map_congr_left; intro ⟨u, w⟩ hm; dsimp only [Γ_symB']
        rw [valSymBShrFracSum_insert_eq_of_not_containsSymB owns' Γ_symB σ e_new L' ℓ_p w
          (hσB_not_anon u w ((Ω.getAnon?_eq_some_iff_mem_toList u w).mpr hm))]
      let f_new : LocalId × LocalSlot → Rat := fun (y, s) => match s with
        | .dead _ => 0 | .live w => valShrFracSum owns' L' (F_loc y) ℓ_p w + valSymBShrFracSum owns' Γ_symB' L' ℓ_p w
      let f_old : LocalId × LocalSlot → Rat := fun (y, s) => match s with
        | .dead _ => 0 | .live w => valShrFracSum owns' L' (F_loc y) ℓ_p w + valSymBShrFracSum owns' Γ_symB L' ℓ_p w
      have hs1 : ((Ω.locals.insert x₀ (.live (h.ctx.plug (.symB σ ty)))).toList.map f_new).sum =
          f_new (x₀, .live (h.ctx.plug (.symB σ ty))) + ((Ω.locals.erase x₀).toList.map f_new).sum := by
        rw [os_rat_perm_sum_eq ((toAbs_extTreeMap_insert_some_perm Ω.locals (k := x₀) (.live (h.ctx.plug (.symB σ ty)))).map f_new)]; rfl
      have hs0 : (Ω.locals.toList.map f_old).sum = f_old (x₀, .live v_root) + ((Ω.locals.erase x₀).toList.map f_old).sum := by
        rw [os_rat_perm_sum_eq ((toAbs_extTreeMap_erase_cons_perm Ω.locals hx₀).map f_old)]; rfl
      have hrest_eq : ((Ω.locals.erase x₀).toList.map f_new).sum = ((Ω.locals.erase x₀).toList.map f_old).sum := by
        congr 1; apply List.map_congr_left; intro ⟨y, s⟩ hm
        have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm
        rw [Std.ExtTreeMap.getElem?_erase] at hm'
        by_cases hyx : y = x₀; · subst hyx; simp at hm'
        · have hy : Ω.getLocal? y = some s := by simpa [SymState.getLocal?, Ne.symm hyx] using hm'
          cases s with
          | dead _ => rfl
          | live w => dsimp only [f_new, f_old, Γ_symB']; rw [valSymBShrFracSum_insert_eq_of_not_containsSymB owns' Γ_symB σ e_new L' ℓ_p w (hσB_not_loc y w hy)]
      change ((Ω.locals.insert x₀ (.live (h.ctx.plug (.symB σ ty)))).toList.map f_new).sum + _ + _ + _ =
        (Ω.locals.toList.map f_old).sum + _ + _ + _
      rw [hs1, hs0, hrest_eq, han_eq]
      have hd := hplug_delta h.ctx (F_loc x₀) hns_c hFh (hr_eq ▸ hσB_not_loc x₀ v_root hx₀)
      dsimp only [f_new, f_old] at *; rw [hr_eq]; grind
    · have hFh : borHoleFrac F_loc F_anon h = (F_anon u₀).atCtx h.ctx := by rw [hhu]; rfl
      have hloc_Ω' : Ω'.locals = Ω.locals := by dsimp only [Ω', SymState.pushAbs]; rw [hΩm]; rfl
      have han_Ω' : Ω'.anons = (Ω.eraseAnon u₀).anons.insert u₀ (h.ctx.plug (.symB σ ty)) := by
        dsimp only [Ω', SymState.pushAbs]; rw [hΩm, ← eraseAnon_setAnon_eq Ω u₀ _]; rfl
      rw [hloc_Ω', han_Ω']
      have hloc_eq : (Ω.locals.toList.map fun (y, s) => match s with | .dead _ => 0 | .live w => valShrFracSum owns' L' (F_loc y) ℓ_p w + valSymBShrFracSum owns' Γ_symB' L' ℓ_p w).sum =
          (Ω.locals.toList.map fun (y, s) => match s with | .dead _ => 0 | .live w => valShrFracSum owns' L' (F_loc y) ℓ_p w + valSymBShrFracSum owns' Γ_symB L' ℓ_p w).sum := by
        congr 1; apply List.map_congr_left; intro ⟨y, s⟩ hm
        cases s with
        | dead _ => rfl
        | live w => dsimp only [Γ_symB']; rw [valSymBShrFracSum_insert_eq_of_not_containsSymB owns' Γ_symB σ e_new L' ℓ_p w (hσB_not_loc y w ((Ω.getLocal?_eq_some_iff_mem_toList y (.live w)).mpr hm))]
      let g_new : LLBC.Unnamed × SymVal → Rat := fun (u, w) => valShrFracSum owns' L' (F_anon u) ℓ_p w + valSymBShrFracSum owns' Γ_symB' L' ℓ_p w
      let g_old : LLBC.Unnamed × SymVal → Rat := fun (u, w) => valShrFracSum owns' L' (F_anon u) ℓ_p w + valSymBShrFracSum owns' Γ_symB L' ℓ_p w
      have hs1 : (((Ω.eraseAnon u₀).anons.insert u₀ (h.ctx.plug (.symB σ ty))).toList.map g_new).sum =
          g_new (u₀, h.ctx.plug (.symB σ ty)) + ((Ω.eraseAnon u₀).anons.toList.map g_new).sum := by
        rw [os_rat_perm_sum_eq ((toAbs_extTreeMap_insert_none_perm (Ω.eraseAnon u₀).anons (h.ctx.plug (.symB σ ty)) (SymState.getAnon?_eraseAnon_self Ω u₀)).map g_new)]; rfl
      have hs0 : (Ω.anons.toList.map g_old).sum = g_old (u₀, v_root) + ((Ω.eraseAnon u₀).anons.toList.map g_old).sum := by
        rw [os_rat_perm_sum_eq ((toAbs_extTreeMap_erase_cons_perm Ω.anons hu₀).map g_old)]; rfl
      have hrest_eq : ((Ω.eraseAnon u₀).anons.toList.map g_new).sum = ((Ω.eraseAnon u₀).anons.toList.map g_old).sum := by
        congr 1; apply List.map_congr_left; intro ⟨u', w⟩ hm
        have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm
        dsimp only [SymState.eraseAnon] at hm'; rw [Std.ExtTreeMap.getElem?_erase] at hm'
        by_cases huu : u' = u₀; · subst huu; simp at hm'
        · have hu' : Ω.getAnon? u' = some w := by simpa [SymState.getAnon?, Ne.symm huu] using hm'
          dsimp only [g_new, g_old, Γ_symB']; rw [valSymBShrFracSum_insert_eq_of_not_containsSymB owns' Γ_symB σ e_new L' ℓ_p w (hσB_not_anon u' w hu')]
      change ((Ω.locals.toList.map fun (y, s) => match s with | .dead _ => 0 | .live w => valShrFracSum owns' L' (F_loc y) ℓ_p w + valSymBShrFracSum owns' Γ_symB' L' ℓ_p w).sum) +
          (((Ω.eraseAnon u₀).anons.insert u₀ (h.ctx.plug (.symB σ ty))).toList.map g_new).sum + _ + _ =
        ((Ω.locals.toList.map fun (y, s) => match s with | .dead _ => 0 | .live w => valShrFracSum owns' L' (F_loc y) ℓ_p w + valSymBShrFracSum owns' Γ_symB L' ℓ_p w).sum) +
          (Ω.anons.toList.map g_old).sum + _ + _
      rw [hloc_eq, hs1, hs0, hrest_eq]
      have hd := hplug_delta h.ctx (F_anon u₀) hns_c hFh (hr_eq ▸ hσB_not_anon u₀ v_root hu₀)
      dsimp only [g_new, g_old] at *; rw [hr_eq]; grind
  · unfold stateResOnlyFracSum
    have habs_res : (Ω'.abs.map fun B => absEntriesResFracSum o L₀ B.entries (F_abs' B.id) ℓ_phys).sum =
        (Ω.abs.map fun B => absEntriesResFracSum o L₀ B.entries (F_abs B.id) ℓ_phys).sum := by
      simp only [Ω', SymState.pushAbs, habs_mid, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hA0 : absEntriesResFracSum o L₀ A_new.entries (F_abs' A_new.id) ℓ_phys = 0 := by
        refine absEntriesResFracSum_eq_zero_of_noBorrowRes o L₀ ℓ_phys _ _ fun e he => ?_
        rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨B, hB, hmB⟩ := List.mem_flatMap.mp h1
          apply List.eq_nil_iff_forall_not_mem.mpr; intro ℓ' hmem
          have hcnt := (ToAbs.counts htoAbs).2.2.2.2.1 ℓ'
          unfold resBorrowsInAbs at hcnt
          have hpos : 0 < (As.flatMap fun A => A.entries.flatMap resBorrowsInAbsEntry).count ℓ' :=
            List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨B, hB, List.mem_flatMap.mpr ⟨e, hmB, hmem⟩⟩)
          rw [hcnt] at hpos
          have := (mem_resBorrowsInVal_iff ℓ' v).mp (List.count_pos_iff.mp hpos)
          rw [hnoRes_v ℓ'] at this; cases this
        · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, rfl⟩; rfl
      rw [hA0, Rat.add_zero]
      congr 1; apply List.map_congr_left; intro B hB; rw [hF_abs_old B hB]
    rw [habs_res]
    have hplug_r : ∀ (C_i : SymValCtx) (F₀ : BorShrFracMap), valResFracSum o L₀ F₀ ℓ_phys (C_i.plug (.symB σ ty)) =
        valResFracSum o L₀ F₀ ℓ_phys (C_i.plug v) := fun C_i F₀ =>
      plug_valResFracSum_eq (w₁ := .symB σ ty) (w₂ := v) C_i F₀ fun F' => by
        rw [valResFracSum.eq_def (v := .symB σ ty), valResFracSum_eq_zero_of_noBorrowRes o L₀ ℓ_phys F' v hnoRes_v]
    rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩm⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩm⟩
    · have hloc_Ω' : Ω'.locals = Ω.locals.insert x₀ (.live (h.ctx.plug (.symB σ ty))) := by
        dsimp only [Ω', SymState.pushAbs]; rw [hΩm]; rfl
      have han_Ω' : Ω'.anons = Ω.anons := by dsimp only [Ω', SymState.pushAbs]; rw [hΩm]; rfl
      rw [hloc_Ω', han_Ω']
      let fr_l : LocalId × LocalSlot → Rat := fun p => match p.2 with | .dead _ => 0 | .live w => valResFracSum o L₀ (F_loc p.1) ℓ_phys w
      change ((Ω.locals.insert x₀ (.live (h.ctx.plug (.symB σ ty)))).toList.map fr_l).sum + _ + _ =
        (Ω.locals.toList.map fr_l).sum + _ + _
      rw [os_rat_perm_sum_eq ((toAbs_extTreeMap_insert_some_perm Ω.locals (k := x₀) (.live (h.ctx.plug (.symB σ ty)))).map fr_l),
          os_rat_perm_sum_eq ((toAbs_extTreeMap_erase_cons_perm Ω.locals hx₀).map fr_l)]
      simp only [List.map_cons, List.sum_cons, fr_l]; rw [hr_eq, hplug_r]
    · have hloc_Ω' : Ω'.locals = Ω.locals := by dsimp only [Ω', SymState.pushAbs]; rw [hΩm]; rfl
      have han_Ω' : Ω'.anons = (Ω.eraseAnon u₀).anons.insert u₀ (h.ctx.plug (.symB σ ty)) := by
        dsimp only [Ω', SymState.pushAbs]; rw [hΩm, ← eraseAnon_setAnon_eq Ω u₀ _]; rfl
      rw [hloc_Ω', han_Ω']
      let fr_a : LLBC.Unnamed × SymVal → Rat := fun p => valResFracSum o L₀ (F_anon p.1) ℓ_phys p.2
      change _ + (((Ω.eraseAnon u₀).anons.insert u₀ (h.ctx.plug (.symB σ ty))).toList.map fr_a).sum + _ =
        _ + (Ω.anons.toList.map fr_a).sum + _
      rw [os_rat_perm_sum_eq ((toAbs_extTreeMap_insert_none_perm (Ω.eraseAnon u₀).anons (h.ctx.plug (.symB σ ty)) (SymState.getAnon?_eraseAnon_self Ω u₀)).map fr_a),
          os_rat_perm_sum_eq ((toAbs_extTreeMap_erase_cons_perm Ω.anons hu₀).map fr_a)]
      simp only [List.map_cons, List.sum_cons, SymState.eraseAnon, fr_a]; rw [hr_eq, hplug_r]

private theorem valToSymB_symEnvCoherence_step
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {Ω Ω_mid : SymState} {env_exec : SymExecEnv sc.ctx}
    {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy}
    {aid : AbsId} {regions : List RegionVar} {As : List RegionAbs}
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (vals_symB : SymValEnv sc.ctx)
    (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (a_l1 : sc.ctx.carrier ty) (e_new : SymBValEntry)
    (he_new : e_new.valSym = v ∧ e_new.origTy = ty ∧ e_new.inner = .none)
    (hread : h.read? Ω = some v) (hnotInShr : h.insideLoanShr = false)
    (hnoSymB : v.hasNoSymB = true) (hnoShr_v : ∀ ℓ, v.containsLoanShr ℓ = false)
    (hnoMut_v : ∀ ℓ, v.containsLoanMut ℓ = false)
    (hfreshSym : Ω.SymFresh σ) (htoAbs : ToAbs krate sc.opaqueAdts v As)
    (hwrite : h.write? Ω (.symB σ ty) = some Ω_mid)
    (ha_ev : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v ty a_l1)
    (hfr_sb : ∀ σ₀ e₀, Γ_symB.get? σ₀ = some e₀ →
      e₀.valSym.containsSym σ = false ∧ ∀ τ₀, ¬ e₀.inner.ContainsPlainSymTy σ τ₀)
    (hfind_pres : ∀ ℓ sn t_loan, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω = some (.loanShr ℓ sn) →
      let A_new : RegionAbs :=
        { id := aid, regions
          entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
      ∃ t_loan', findLoanShr? (Ω_mid.pushAbs A_new) ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧
        t_loan'.read? (Ω_mid.pushAbs A_new) = some (.loanShr ℓ sn))
    (hsbLeaf : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω Γ Γ_symB vals_symB env_exec)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans) :
    let A_new : RegionAbs :=
      { id := aid, regions
        entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
    let Ω' := Ω_mid.pushAbs A_new
    let env' := (env_exec.insertVal σ ty a_l1).insertBack aid
      (fun m => pure (valToSymBRelay sc.opaqueAdts sc.ctx σ ty v m))
    let vals_symB' := vals_symB.syncAndInsert env_exec.vals σ ty a_l1
    let Γ_symB' := Γ_symB.insert σ e_new
    (∀ σ₀, σ₀ ≠ σ → Ω'.containsSymB σ₀ → Ω.containsSymB σ₀) ∧
    SymBLeafCoherent sc.env sc.ctx sc.bridge Ω' Γ Γ_symB' vals_symB' env' ∧
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω' Γ Γ_symB' S L env' vals_symB' extShrLoans := by
  intro A_new Ω' env' vals_symB' Γ_symB'
  have habs_mid : Ω_mid.abs = Ω.abs := SymHole.write?_abs_eq hwrite
  have hstatic_mid : Ω_mid.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hwrite
  have hstatic_eq : Ω'.staticLoans = Ω.staticLoans := hstatic_mid
  have hσ_not_v : v.containsSym σ = false := Bool.eq_false_iff.mpr fun hc =>
    symHole_read?_containsSym_fresh hfreshSym (t := .symHole h) hread hc rfl rfl
  have hvals_ne : ∀ s, s ≠ σ → ∀ τ' a', env_exec.vals s τ' = some a' → env'.vals s τ' = some a' :=
    fun s hs τ' a' hg => by
      dsimp only [env', SymExecEnv.insertBack, SymExecEnv.insertVal]
      rw [SymValEnv.insert_ne _ ty τ' a_l1 (Or.inl hs), hg]
  have hpres_loans_mid := write?_preserve_loans hread hwrite hnotInShr
    (fun _ => by simp [SymVal.containsLoanShr]) (fun _ => by simp [SymVal.containsLoanMut])
  have hev_exec : ∀ {w : SymVal} {t₀ : SymTy} {a₀ : sc.ctx.carrier t₀},
      (∀ s', w.containsSym s' = true → s' ≠ σ) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w t₀ a₀ →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w t₀ a₀ := fun hns hev =>
    EvalSymVal_congr sc.ctx sc.sglobSig (· ≠ σ) (fun s hs => hvals_ne s hs)
      (fun _ _ _ _ h => h) (fun ℓ ty_s _ hst => by simpa [Ω', SymState.pushAbs, SymState.getStaticLoan?, hstatic_mid] using hst)
      (fun _ _ _ _ ht hrd _ hs => symHole_read?_containsSym_fresh hfreshSym hrd (by simpa [SymVal.containsSym] using hs) ht)
      hfind_pres hev hns
  have hΩ'_allSyms : ∀ s ∈ Ω'.allSyms, s = σ ∨ s ∈ Ω.allSyms := fun s hs => by
    rw [mem_allSyms_iff_containsSym] at hs ⊢
    rcases hs with ⟨y, w', hy, hc⟩ | ⟨u', w', hu', hc⟩ | ⟨B, hB, hBc⟩
    · rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩm⟩ | ⟨_, _, _, _, _, hΩm⟩
      · rw [show Ω'.getLocal? y = Ω_mid.getLocal? y from rfl, hΩm] at hy
        by_cases hyx : y = x₀
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          rw [← mem_symsInVal_iff, mem_symsInVal_plug] at hc
          rcases hc with hm | hs0
          · exact Or.inr (Or.inl ⟨y, v_root, hx₀, hr_eq ▸ containsSym_plug_of_mem_symsInCtx v hm⟩)
          · simp only [symsInVal, collectInVal, List.mem_singleton] at hs0; exact Or.inl hs0
        · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy
          exact Or.inr (Or.inl ⟨y, w', hy, hc⟩)
      · rw [show Ω'.getLocal? y = Ω_mid.getLocal? y from rfl, hΩm] at hy
        exact Or.inr (Or.inl ⟨y, w', hy, hc⟩)
    · rcases cntWrite?_root_replace hread hwrite with ⟨_, _, _, _, _, hΩm⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩm⟩
      · rw [show Ω'.getAnon? u' = Ω_mid.getAnon? u' from rfl, hΩm] at hu'
        exact Or.inr (Or.inr (Or.inl ⟨u', w', hu', hc⟩))
      · rw [show Ω'.getAnon? u' = Ω_mid.getAnon? u' from rfl, hΩm] at hu'
        by_cases huu : u' = u₀
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
          rw [← mem_symsInVal_iff, mem_symsInVal_plug] at hc
          rcases hc with hm | hs0
          · exact Or.inr (Or.inr (Or.inl ⟨u', v_root, hu₀, hr_eq ▸ containsSym_plug_of_mem_symsInCtx v hm⟩))
          · simp only [symsInVal, collectInVal, List.mem_singleton] at hs0; exact Or.inl hs0
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'
          exact Or.inr (Or.inr (Or.inl ⟨u', w', hu', hc⟩))
    · simp only [Ω', SymState.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB₀ | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨B, hB₀, hBc⟩))
      · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hBc
        rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨B₀, hB₀, hmB⟩ := List.mem_flatMap.mp h1
          exact Or.inr ((mem_allSyms_iff_containsSym Ω s).mp
            (symHole_read?_containsSym_mem_allSyms hread (toAbs_containsSym_imp htoAbs B₀ hB₀ e hmB hce)))
        · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, rfl⟩
          simp only [AbsProjEntry.containsSym, beq_iff_eq] at hce; exact Or.inl hce
  have hsub_symB_ne : ∀ σ₀, σ₀ ≠ σ → Ω'.containsSymB σ₀ → Ω.containsSymB σ₀ := fun σ₀ hne hcs => by
    rcases hcs with ⟨y, w', hy, hbw⟩ | ⟨u', w', hu', hbw⟩ | ⟨B, hB, hBb⟩
    · rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩm⟩ | ⟨_, _, _, _, _, hΩm⟩
      · rw [show Ω'.getLocal? y = Ω_mid.getLocal? y from rfl, hΩm] at hy
        by_cases hyx : y = x₀
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          exact Or.inl ⟨y, v_root, hx₀, hr_eq ▸ containsSymB_plug_rev (by simp [SymVal.containsSymB, beq_false_of_ne hne]) h.ctx hbw⟩
        · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy
          exact Or.inl ⟨y, w', hy, hbw⟩
      · rw [show Ω'.getLocal? y = Ω_mid.getLocal? y from rfl, hΩm] at hy
        exact Or.inl ⟨y, w', hy, hbw⟩
    · rcases cntWrite?_root_replace hread hwrite with ⟨_, _, _, _, _, hΩm⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩm⟩
      · rw [show Ω'.getAnon? u' = Ω_mid.getAnon? u' from rfl, hΩm] at hu'
        exact Or.inr (Or.inl ⟨u', w', hu', hbw⟩)
      · rw [show Ω'.getAnon? u' = Ω_mid.getAnon? u' from rfl, hΩm] at hu'
        by_cases huu : u' = u₀
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
          exact Or.inr (Or.inl ⟨u', v_root, hu₀, hr_eq ▸ containsSymB_plug_rev (by simp [SymVal.containsSymB, beq_false_of_ne hne]) h.ctx hbw⟩)
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'
          exact Or.inr (Or.inl ⟨u', w', hu', hbw⟩)
    · simp only [Ω', SymState.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB₀ | rfl
      · exact Or.inr (Or.inr ⟨B, hB₀, hBb⟩)
      · exfalso
        obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hBb
        rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨B₀, hB₀, hmB⟩ := List.mem_flatMap.mp h1
          have hv_sb := toAbs_containsSymB_imp htoAbs B₀ hB₀ e hmB hce
          rw [ovs_containsSymB_false_of_hasNoSymB v hnoSymB σ₀] at hv_sb; cases hv_sb
        · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, rfl⟩
          simp [AbsProjEntry.containsSymB, beq_false_of_ne hne] at hce
  have hsync_ne : ∀ {s : SymId} (τ₀ : SymTy), s ≠ σ → vals_symB' s τ₀ = vals_symB s τ₀ := fun {s} τ₀ hne => by
    change (({ vals_symB with sym := fun s' τ' => if s' == σ then env_exec.vals s' τ' else vals_symB s' τ' }).insert σ ty a_l1) s τ₀ = vals_symB s τ₀
    rw [SymValEnv.insert_ne _ ty τ₀ a_l1 (Or.inl hne)]
    simp [beq_false_of_ne hne]
  have hbind_ne : ∀ {s : SymId} {τ₀ : SymTy}, s ≠ σ →
      SymBindingCoherent sc.env sc.ctx sc.bridge Γ vals_symB s τ₀ →
      SymBindingCoherent sc.env sc.ctx sc.bridge Γ vals_symB' s τ₀ := fun {s τ₀} hne hbc => by
    rcases hbc with ⟨H₀, hr₀, ah₀, al₀, hb, hv, hrel⟩ | ⟨el, len, H₀, hr₀, ah₀, asl, aarr, rfl, hb, hsl, harr, hl1, hc1, hrel⟩
    · exact Or.inl ⟨H₀, hr₀, ah₀, al₀, hb, (hsync_ne τ₀ hne).trans hv, hrel⟩
    · exact Or.inr ⟨el, len, H₀, hr₀, ah₀, asl, aarr, rfl, hb,
        (hsync_ne (.slice el) hne).trans hsl, (hsync_ne (.array el len) hne).trans harr, hl1, hc1, hrel⟩
  have hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω' Γ Γ_symB' vals_symB' env' := by
    refine ⟨fun s hs τ₀ => ?_, fun ℓ t hst => hsbLeaf.2.1 ℓ t (by simpa [SymState.getStaticLoan?, hstatic_eq] using hst), fun σ₀ e hσ₀ hg => ?_⟩
    · by_cases hne : s = σ
      · subst hne
        by_cases hτ : τ₀ = ty
        · subst hτ; simp [vals_symB', env', SymValEnv.syncAndInsert, SymExecEnv.insertBack, SymExecEnv.insertVal, SymValEnv.insert_self]
        · dsimp only [env', SymExecEnv.insertBack, SymExecEnv.insertVal]
          change (({ vals_symB with sym := fun s' τ' => if s' == s then env_exec.vals s' τ' else vals_symB s' τ' }).insert s ty a_l1) s τ₀ =
            (env_exec.vals.insert s ty a_l1) s τ₀
          rw [SymValEnv.insert_ne _ ty τ₀ a_l1 (Or.inr hτ), SymValEnv.insert_ne _ ty τ₀ a_l1 (Or.inr hτ)]; simp
      · have hsΩ := (hΩ'_allSyms s hs).resolve_left hne
        dsimp only [env', SymExecEnv.insertBack, SymExecEnv.insertVal]
        rw [hsync_ne τ₀ hne, SymValEnv.insert_ne _ ty τ₀ a_l1 (Or.inl hne)]
        exact hsbLeaf.1 s hsΩ τ₀
    · by_cases hne : σ₀ = σ
      · subst hne; dsimp only [Γ_symB'] at hg; rw [SymBValEnv.get?_insert_self] at hg; cases hg
        rw [he_new.1, he_new.2.2]
        refine ⟨fun s τ₀ hs => ?_, fun _ _ hs => by
          unfold SymBInnerSnap.ContainsPlainSymTy at hs; rw [SymBInnerContainsSymTy] at hs; exact False.elim hs⟩
        have hsv : v.containsSym s = true := symValContainsSymTy_containsSym hs
        have hne_s : s ≠ σ₀ := fun heq => by subst heq; rw [hσ_not_v] at hsv; cases hsv
        have hsΩ : s ∈ Ω.allSyms := symHole_read?_containsSym_mem_allSyms hread hsv
        have hce : SymStateContainsEnvSymTy Ω s τ₀ := symHole_read?_containsEnvSymTy hread hs
        apply hbind_ne hne_s
        rcases hcoh.symCoherent s τ₀ hce with ⟨H₀, hr₀, ah₀, al₀, hb, hv, hrel⟩ | ⟨el, len, H₀, hr₀, ah₀, asl, aarr, rfl, hb, hsl, harr, hl1, hc1, hrel⟩
        · exact Or.inl ⟨H₀, hr₀, ah₀, al₀, hb, (hsbLeaf.1 s hsΩ τ₀).trans hv, hrel⟩
        · exact Or.inr ⟨el, len, H₀, hr₀, ah₀, asl, aarr, rfl, hb, (hsbLeaf.1 s hsΩ _).trans hsl, (hsbLeaf.1 s hsΩ _).trans harr, hl1, hc1, hrel⟩
      · dsimp only [Γ_symB'] at hg; rw [SymBValEnv.get?_insert_ne _ hne e_new] at hg
        have hb0 := hsbLeaf.2.2 σ₀ e (hsub_symB_ne σ₀ hne hσ₀) hg
        have hf0 := hfr_sb σ₀ e hg
        exact ⟨fun s τ₀ hs => hbind_ne (fun heq => by subst heq; have hc := symValContainsSymTy_containsSym hs; rw [hf0.1] at hc; cases hc) (hb0.1 s τ₀ hs),
               fun s τ₀ hs => hbind_ne (fun heq => by subst heq; exact absurd hs (hf0.2 τ₀)) (hb0.2 s τ₀ hs)⟩
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω' Γ Γ_symB' S L env' vals_symB' extShrLoans := by
    have hstat_ghost : ∀ ℓ ty_s, (Ω.withGhostStaticLoans extShrLoans).getStaticLoan? ℓ = some ty_s →
        (Ω'.withGhostStaticLoans extShrLoans).getStaticLoan? ℓ = some ty_s := fun ℓ ty_s hst => by
      cases h0 : Ω.getStaticLoan? ℓ with
      | some ty₀ =>
        rw [SymState.withGhostStaticLoans_getStaticLoan?_preserved Ω extShrLoans h0] at hst; cases hst
        exact SymState.withGhostStaticLoans_getStaticLoan?_preserved Ω' extShrLoans (by simpa [SymState.getStaticLoan?, hstatic_eq] using h0)
      | none =>
        cases hext0 : extShrLoans[ℓ]? with
        | none => rw [SymState.withGhostStaticLoans_getStaticLoan?_none Ω extShrLoans h0 hext0] at hst; cases hst
        | some ty₀ =>
          rw [SymState.withGhostStaticLoans_getStaticLoan?_of_mem Ω extShrLoans h0 hext0] at hst; cases hst
          exact SymState.withGhostStaticLoans_getStaticLoan?_of_mem Ω' extShrLoans (by simpa [SymState.getStaticLoan?, hstatic_eq] using h0) hext0
    have hfind_pres_ghost : ∀ ℓ snap t_loan,
        findLoanShr? (Ω.withGhostStaticLoans extShrLoans) ℓ = some t_loan →
        t_loan.isHoleTarget = true →
        t_loan.read? (Ω.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ snap) →
        ∃ t_loan', findLoanShr? (Ω'.withGhostStaticLoans extShrLoans) ℓ = some t_loan' ∧
          t_loan'.isHoleTarget = true ∧
          t_loan'.read? (Ω'.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ snap) := by
      intro ℓ snap t_loan hfl ht hrd
      rw [SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff _ _ _ ht] at hfl
      rw [SymState.withGhostStaticLoans_readTarget_read? _ _ ht] at hrd
      obtain ⟨t', hfl', ht', hrd'⟩ := hfind_pres ℓ snap t_loan hfl ht hrd
      exact ⟨t', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff _ _ _ ht').mpr hfl', ht',
        (SymState.withGhostStaticLoans_readTarget_read? _ _ ht').trans hrd'⟩
    have hev_ghost : ∀ {w : SymVal} {t₀ : SymTy} {a₀ : sc.ctx.carrier t₀},
        (∀ s', w.containsSym s' = true → s' ≠ σ) →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB w t₀ a₀ →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans extShrLoans) vals_symB' w t₀ a₀ :=
      fun hns hev =>
        EvalSymVal_congr sc.ctx sc.sglobSig (· ≠ σ)
          (fun s' hs' τ₀ a₀ hg₀ => (hsync_ne τ₀ hs').trans hg₀)
          (fun _ _ _ _ h => h) (fun ℓ ty_s _ hst => hstat_ghost ℓ ty_s hst)
          (fun ℓ sn t_l hfl ht hrd s' hs' => by
            rw [SymState.withGhostStaticLoans_readTarget_read? _ _ ht] at hrd
            exact symHole_read?_containsSym_fresh hfreshSym hrd (by simpa [SymVal.containsSym] using hs') ht)
          hfind_pres_ghost hev hns
    have hev_v_ghost : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        (Ω'.withGhostStaticLoans extShrLoans) vals_symB' v ty a_l1 :=
      EvalSymVal_congr sc.ctx sc.sglobSig (fun s' => s' ≠ σ ∧ s' ∈ Ω.allSyms)
        (fun s' ⟨hs', hm⟩ τ₀ a₀ hg₀ => (hsync_ne τ₀ hs').trans ((hsbLeaf.1 s' hm τ₀).trans hg₀))
        (fun ℓ ty_s a₀ hst hg₀ => (hsbLeaf.2.1 ℓ ty_s hst).trans hg₀)
        (fun ℓ ty_s _ hst => SymState.withGhostStaticLoans_getStaticLoan?_preserved Ω' extShrLoans
          (by simpa [SymState.getStaticLoan?, hstatic_eq] using hst))
        (fun _ _ _ _ ht hrd s' hs' =>
          ⟨symHole_read?_containsSym_fresh hfreshSym hrd (by simpa [SymVal.containsSym] using hs') ht,
           readTarget_read?_containsSym_mem_allSyms hrd (by simpa [SymVal.containsSym] using hs')⟩)
        (fun ℓ sn t_l hfl ht hrd =>
          let ⟨t', hfl', ht', hrd'⟩ := hfind_pres ℓ sn t_l hfl ht hrd
          ⟨t', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff _ _ _ ht').mpr hfl', ht',
            (SymState.withGhostStaticLoans_readTarget_read? _ _ ht').trans hrd'⟩)
        ha_ev
        (fun s' hs' => ⟨(fun heq => by subst heq; rw [hσ_not_v] at hs'; cases hs'),
          symHole_read?_containsSym_mem_allSyms hread hs'⟩)
    refine { staticSigValid := fun gid entry hg => by simpa [StaticGlobalSigValid, SymState.getStaticLoan?, hstatic_eq] using hcoh.staticSigValid gid entry hg
             staticLoansWf := by simpa [SymState.getStaticLoan?, hstatic_eq] using hcoh.staticLoansWf
             symCoherent := fun s τ' hc => ?_
             symBCoherent := fun s τ' hc => ?_
             symBPlainSymCoherent := fun σ₀ e s τ₀ hc hg hs => hs.elim ((hsbLeaf'.2.2 σ₀ e hc hg).1 s τ₀) ((hsbLeaf'.2.2 σ₀ e hc hg).2 s τ₀)
             symBInnerCoherent := fun σ₀ e hσ₀ hg => ?_
             pinCoherent := ?_
             sglobCoherent := hcoh.sglobCoherent
             shrLoanSnapEval := ?_
             resLoanSnapEval := ?_ }
    · have hc0 : SymStateContainsEnvSymTy Ω s τ' := by
        rcases hc with ⟨y, w', hy, hw⟩ | ⟨u', w', hu', hw⟩ | ⟨B, hB, hBe⟩
        · exact (write?_symStateContainsEnvSymTy_rev hread hwrite (fun _ _ h => by cases h) s τ' (Or.inl ⟨y, w', hy, hw⟩)).resolve_left (fun h => by cases h)
        · exact (write?_symStateContainsEnvSymTy_rev hread hwrite (fun _ _ h => by cases h) s τ' (Or.inr (Or.inl ⟨u', w', hu', hw⟩))).resolve_left (fun h => by cases h)
        · simp only [Ω', SymState.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB₀ | rfl
          · exact Or.inr (Or.inr ⟨B, hB₀, hBe⟩)
          · rcases hBe with ⟨ℓ', u₀, hm, hu₀⟩ | ⟨ℓ', sn₀, hm, hsn₀⟩
            · rcases List.mem_append.mp hm with h1 | h2
              · obtain ⟨B₀, hB₀, hmB⟩ := List.mem_flatMap.mp h1
                exact symHole_read?_containsEnvSymTy hread (toAbs_containsEnvSymTy_imp htoAbs ⟨B₀, hB₀, Or.inl ⟨ℓ', u₀, hmB, hu₀⟩⟩)
              · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, hEq⟩; cases hEq
            · rcases List.mem_append.mp hm with h1 | h2
              · obtain ⟨B₀, hB₀, hmB⟩ := List.mem_flatMap.mp h1
                exact symHole_read?_containsEnvSymTy hread (toAbs_containsEnvSymTy_imp htoAbs ⟨B₀, hB₀, Or.inr ⟨ℓ', sn₀, hmB, hsn₀⟩⟩)
              · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, hEq⟩; cases hEq
      have hne : s ≠ σ := fun heq => hfreshSym (by
        subst heq
        rcases hc0 with ⟨y, w', hy, hw⟩ | ⟨u', w', hu', hw⟩ | ⟨B, hB, ⟨ℓ', w', hm, hw⟩ | ⟨ℓ', w', hm, hw⟩⟩
        · exact Or.inl ⟨y, w', hy, symValContainsSymTy_containsSym hw⟩
        · exact Or.inr (Or.inl ⟨u', w', hu', symValContainsSymTy_containsSym hw⟩)
        · exact Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨_, hm, by simpa [AbsProjEntry.containsSym] using symValContainsSymTy_containsSym hw⟩⟩)
        · exact Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨_, hm, by simpa [AbsProjEntry.containsSym] using symValContainsSymTy_containsSym hw⟩⟩))
      rcases hcoh.symCoherent s τ' hc0 with ⟨H₀, hr₀, ah₀, al₀, hb, hg, hr⟩ | ⟨el, len, H₀, hr₀, ah₀, asl, aarr, hτ, hb, hg1, hg2, hl, hc_eq, hr⟩
      · exact Or.inl ⟨H₀, hr₀, ah₀, al₀, hb, hvals_ne s hne _ _ hg, hr⟩
      · exact Or.inr ⟨el, len, H₀, hr₀, ah₀, asl, aarr, hτ, hb, hvals_ne s hne _ _ hg1, hvals_ne s hne _ _ hg2, hl, hc_eq, hr⟩
    · have hrev : SymVal.symB σ ty = .symB s τ' ∨ SymStateContainsEnvSymBTy Ω s τ' := by
        rcases hc with ⟨y, w', hy, hw⟩ | ⟨u', w', hu', hw⟩ | ⟨B, hB, hBe⟩
        · exact write?_symStateContainsEnvSymBTy_rev hread hwrite (fun _ _ hs => by cases hs; rfl) s τ' (Or.inl ⟨y, w', hy, hw⟩)
        · exact write?_symStateContainsEnvSymBTy_rev hread hwrite (fun _ _ hs => by cases hs; rfl) s τ' (Or.inr (Or.inl ⟨u', w', hu', hw⟩))
        · simp only [Ω', SymState.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB₀ | rfl
          · exact Or.inr (Or.inr (Or.inr ⟨B, hB₀, hBe⟩))
          · exfalso
            rcases hBe with ⟨ℓ', w', hm, hw⟩ | ⟨ℓ', w', hm, hw⟩ <;> rcases List.mem_append.mp hm with h1 | h2
            · have h0 := ovs_toAbs_noSymB_entries htoAbs hnoSymB (.borrowMut ℓ' w') h1 s
              simp [ovsAbsEntryContainsSymB, os_containsSymB_of_symValContains hw] at h0
            · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, hEq⟩; cases hEq
            · have h0 := ovs_toAbs_noSymB_entries htoAbs hnoSymB (.loanShr ℓ' w') h1 s
              simp [ovsAbsEntryContainsSymB, os_containsSymB_of_symValContains hw] at h0
            · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, hEq⟩; cases hEq
      rcases hrev with heq_sb | hc0
      · injection heq_sb with hs hτ; subst hs hτ
        refine Or.inl ⟨e_new, a_l1, by rw [he_new.2.1], SymBValEnv.get?_insert_self _ σ e_new, he_new.2.1,
          by simp [env', SymExecEnv.insertBack, SymExecEnv.insertVal, SymValEnv.insert_self], ?_⟩
        rcases e_new with ⟨vs₀, ot₀, _, _, _, _, _⟩
        dsimp only at he_new ⊢
        rcases he_new with ⟨rfl, rfl, _⟩
        exact hev_v_ghost
      · have hne : s ≠ σ := fun heq => hfreshSym (by
          subst heq
          rcases hc0 with ⟨y, w', hy, hw⟩ | ⟨u', w', hu', hw⟩ | ⟨B, hB, ⟨ℓ', w', hm, hw⟩ | ⟨ℓ', w', hm, hw⟩⟩
          · exact Or.inl ⟨y, w', hy, symValContainsSymBTy_containsSym hw⟩
          · exact Or.inr (Or.inl ⟨u', w', hu', symValContainsSymBTy_containsSym hw⟩)
          · exact Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨_, hm, by simpa [AbsProjEntry.containsSym] using symValContainsSymBTy_containsSym hw⟩⟩)
          · exact Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨_, hm, by simpa [AbsProjEntry.containsSym] using symValContainsSymBTy_containsSym hw⟩⟩))
        have hg_ne : ∀ e, Γ_symB.get? s = some e → Γ_symB'.get? s = some e := fun e hg => by
          dsimp only [Γ_symB']; rwa [SymBValEnv.get?_insert_ne _ hne e_new]
        have hev_sb : ∀ {e : SymBValEntry} {t₀ : SymTy} {a₀ : sc.ctx.carrier t₀}, Γ_symB.get? s = some e →
            EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB e.valSym t₀ a₀ →
            EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans extShrLoans) vals_symB' e.valSym t₀ a₀ :=
          fun hgB hev => hev_ghost (fun s' hs' heq' => by subst heq'; rw [(hfr_sb s _ hgB).1] at hs'; cases hs') hev
        rcases hcoh.symBCoherent s τ' hc0 with
          ⟨e, al, heq, hgB, heqo, hgv, hev⟩ | ⟨el, len, e, asl, aarr, heq, rfl, heqo, hgB, hsl, harr, hlen, hca, hev⟩
        · exact Or.inl ⟨e, al, heq, hg_ne e hgB, heqo, hvals_ne s hne _ _ hgv, hev_sb hgB hev⟩
        · exact Or.inr ⟨el, len, e, asl, aarr, heq, rfl, heqo, hg_ne e hgB,
            hvals_ne s hne _ _ hsl, hvals_ne s hne _ _ harr, hlen, hca, hev_sb hgB hev⟩
    · by_cases hne : σ₀ = σ
      · subst hne; dsimp only [Γ_symB'] at hg; rw [SymBValEnv.get?_insert_self] at hg; cases hg
        rw [he_new.2.2, SymBInnerCoherent.eq_def]; trivial
      · dsimp only [Γ_symB'] at hg; rw [SymBValEnv.get?_insert_ne _ hne e_new] at hg
        exact SymBInnerCoherent_congr (· ≠ σ) (fun _ _ _ hns hev => hev_ghost hns hev) e.inner e.valSym e.origTy
          (fun s hs heq => by subst heq; obtain ⟨τ₀, hcp⟩ := toAbs_snap_containsPlainSym_imp_ty e.inner hs; exact absurd hcp ((hfr_sb σ₀ e hg).2 τ₀))
          (hcoh.symBInnerCoherent σ₀ e (hsub_symB_ne σ₀ hne hσ₀) hg)
    · intro ℓ_root snap H₀ ah₀ w₀ u₀ ⟨h', hh'⟩ hpin
      have hh_m : h'.read? Ω_mid = some (.loanShr ℓ_root snap) := by cases h' <;> exact hh'
      obtain ⟨h₀, hh₀⟩ := hpres_loans_mid.1 ℓ_root snap h' hh_m
      obtain ⟨τ_s, hres_s, a_s, hbr_s, hev_s⟩ := hcoh.pinCoherent ℓ_root snap H₀ ah₀ w₀ u₀ ⟨h₀, hh₀⟩ hpin
      exact ⟨τ_s, hres_s, a_s, hbr_s,
        hev_exec (fun _ hs => symHole_read?_containsSym_fresh hfreshSym (t := .symHole h₀) hh₀ (by simpa [SymVal.containsSym] using hs) rfl) hev_s⟩
    · intro ℓ ty_b τ hc' heq hcar
      have hshrTy := (write?_shrTy_and_resTy_rev hread hwrite (fun _ _ h => by cases h) (fun _ _ h => by cases h)).1 ℓ ty_b
      have hc0 : (∃ x w', Ω.getLocal? x = some (.live w') ∧ symValContainsBorrowShrTy ℓ ty_b w') ∨
          (∃ u w', Ω.getAnon? u = some w' ∧ symValContainsBorrowShrTy ℓ ty_b w') ∨
          (∃ B ∈ Ω.abs, (.borrowShr ℓ ty_b ∈ B.entries) ∨
            (∃ ℓ' w', .loanShr ℓ' w' ∈ B.entries ∧ symValContainsBorrowShrTy ℓ ty_b w') ∨
            (∃ ℓ' w', .borrowMut ℓ' w' ∈ B.entries ∧ symValContainsBorrowShrTy ℓ ty_b w')) := by
        rcases hc' with h1 | h2 | ⟨B, hB, h3⟩
        · exact (hshrTy (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl)
        · exact (hshrTy (Or.inr h2)).elim Or.inl (Or.inr ∘ Or.inl)
        · simp only [Ω', SymState.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB₀ | rfl
          · exact Or.inr (Or.inr ⟨B, hB₀, h3⟩)
          · have hv_shr : symValContainsBorrowShrTy ℓ ty_b v := by
              rcases h3 with hm | ⟨ℓ', w', hm, hw⟩ | ⟨ℓ', w', hm, hw⟩ <;> rcases List.mem_append.mp hm with h1 | h2
              · obtain ⟨B₀, hB₀, hmB⟩ := List.mem_flatMap.mp h1
                exact toAbs_borrowShrTy_mem_imp.1 htoAbs ⟨B₀, hB₀, Or.inl hmB⟩
              · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, hEq⟩; cases hEq
              · obtain ⟨B₀, hB₀, hmB⟩ := List.mem_flatMap.mp h1
                exact toAbs_borrowShrTy_mem_imp.1 htoAbs ⟨B₀, hB₀, Or.inr (Or.inl ⟨ℓ', w', hmB, hw⟩)⟩
              · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, hEq⟩; cases hEq
              · obtain ⟨B₀, hB₀, hmB⟩ := List.mem_flatMap.mp h1
                exact toAbs_borrowShrTy_mem_imp.1 htoAbs ⟨B₀, hB₀, Or.inr (Or.inr ⟨ℓ', w', hmB, hw⟩)⟩
              · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, hEq⟩; cases hEq
            cases h with
            | localHole x₀ C₀ =>
              simp only [SymHole.read?] at hread; cases hx₀ : Ω.getLocal? x₀ <;> simp [hx₀] at hread
              rename_i sl₀; cases sl₀ <;> simp at hread; obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread
              exact Or.inl ⟨x₀, _, hx₀, symValContainsBorrowShrTy_plug_fwd v hv_shr C₀⟩
            | anonHole u₀ C₀ =>
              simp only [SymHole.read?] at hread; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hread
              obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread
              exact Or.inr (Or.inl ⟨u₀, _, hu₀, symValContainsBorrowShrTy_plug_fwd v hv_shr C₀⟩)
      rcases hcoh.shrLoanSnapEval ℓ ty_b τ hc0 heq hcar with ⟨t_loan, snap, hfl, ht, hrd, a_snap, hev⟩ | hst | ⟨ty_s, a_st, hst, hnot, hget, heq_reg, hcar'⟩
      · obtain ⟨t', hfl', ht', hrd'⟩ := hfind_pres ℓ snap t_loan hfl ht hrd
        exact Or.inl ⟨t', snap, hfl', ht', hrd', a_snap,
          hev_exec (fun _ hs => symHole_read?_containsSym_fresh hfreshSym hrd (by simpa [SymVal.containsSym] using hs) ht) hev⟩
      · exact Or.inr (Or.inl hst)
      · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, hstatic_eq] using hst, hnot, hget, heq_reg, hcar'⟩)
    · intro ℓ ty_b τ hc' heq hcar
      have hc0 := (write?_shrTy_and_resTy_rev hread hwrite (fun _ _ h => by cases h) (fun _ _ h => by cases h)).2 ℓ ty_b hc'
      obtain ⟨t_loan, snap, hfl, ht, hrd, a_snap, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ hc0 heq hcar
      obtain ⟨t', hfl', ht', hrd'⟩ := hfind_pres ℓ snap t_loan hfl ht hrd
      exact ⟨t', snap, hfl', ht', hrd', a_snap,
        hev_exec (fun _ hs => symHole_read?_containsSym_fresh hfreshSym hrd (by simpa [SymVal.containsSym] using hs) ht) hev⟩
  exact ⟨hsub_symB_ne, hsbLeaf', hcoh'⟩

private theorem valToSymB_peek_body_pure
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω ∧
        SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans ∧
        ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L ∧
        CharonWireCoherent Ω env_exec.innerOrigin wit.ectx ∧
        UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω ∧
        HiEnvEraseCoherent sc.env sc.ctx sc.bridge ∧
        MutLoanSlotTyCoherent sc.env wit.L wit.U Ω ∧
        SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ Ω.allLoans)⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %hExtra, #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  icases dsr_interpAbsDag_peek_pure $$ Hdag with ⟨%⟨_, _, hEnv, _, hmut, hsr, _, _, _, _⟩, Hdag⟩
  isplitr
  · ipureintro; exact ⟨hwf, hcoh, hinj, hExtra.1, hExtra.2.2.1, hEnv, hmut, hsr⟩
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; exact hExtra
  iframe Hsglob Hloc Han Hpoly HanonMut Hbdp Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret

private theorem CharonStateInterp_valToSymB_withExtPin_of_wit
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy}
    {aid : AbsId} {regions : List RegionVar} {As : List RegionAbs}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (hread : h.read? Ω = some v) (hnotInBor : h.insideBorrowMut = false)
    (hnotInShr : h.insideLoanShr = false) (hnoLoans : v.hasNoLoans = true)
    (hnoSymB : v.hasNoSymB = true) (hmutPlain : v.mutBorrowPayloadsPlain = true)
    (hcanMove : v.canMove = true) (hbor : ty.hasBorrows = true)
    (hproj : ty.projRegions ≠ []) (hflat : ty.flatMut = true)
    (_hno_erased : ty.allRegions.all (· != .erased) = true)
    (hnoErased : regions.all (· != .erased) = true)
    (hty : valMatchesErasedTy krate sc.opaqueAdts v ty = true)
    (hbackedMut : (mutBorrowsInVal v).all Ω.hasLoanMut = true)
    (hfreshSym : Ω.SymFresh σ) (hfreshAbs : Ω.AbsIdFresh aid)
    (htoAbs : ToAbs krate sc.opaqueAdts v As)
    (hwrite : h.write? Ω (.symB σ ty) = some Ω_mid)
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v ty a)
    (_hcompat : absListLoanCompat Ω_mid As = true)
    (wit : CharonStateWit sc γt Ω env_exec)
    (hnot_comp : σ ∉ wit.complSyms)
    (hfr_sb : ∀ σ₀ e₀, wit.Γ_symB.get? σ₀ = some e₀ →
      e₀.valSym.containsSym σ = false ∧ ∀ τ₀, ¬ e₀.inner.ContainsPlainSymTy σ τ₀)
    (br : ValToSymBBridge krate sc.opaqueAdts sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.U
      Ω (Ω_mid.pushAbs { id := aid, regions, entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) })
      sc.sglobSig env_exec σ ty v As)
    (hsub_w : BorHoleTyped sc Ω wit h ty)
    (hbdp_w : BoxDerefTargetPreserved wit.llbcLoc wit.llbcLoc wit.llbcAnon wit.llbcAnon Ω Ω_mid)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes slotRes' U edges ectx F_abs fs_new shrReqs extShrRetired,
        let A_new : RegionAbs :=
          { id := aid, regions
            entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
        A_new.entries.length = fs_new.length →
        (∀ k, (∀ r, k ≠ .proj σ r) → slotRes' k = slotRes k) →
        extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
        extPin (Ω_mid.pushAbs A_new) L S slotRes' U edges ectx
          (fun id => if id == aid then fs_new else F_abs id) shrReqs extShrRetired)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    let A_new : RegionAbs :=
      { id := aid, regions
        entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match valOf env_exec with
       | some a => pure ((env_exec.insertVal σ ty a).insertBack aid
           (fun m => pure (valToSymBRelay sc.opaqueAdts sc.ctx σ ty v m)))
       | none => Aeneas.ITree.ub "missing valToSymB value") Ψ -∗
    |={⊤}=> ∃ env', NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr (Ω_mid.pushAbs A_new) env' extPin ∗ Ψ env' := by
  intro A_new
  iintro Hbody Hpool Hwp
  obtain ⟨a_l1, ha_ev⟩ := br.eval_exists
  rw [(hval env_exec a_l1).mpr ha_ev, Aeneas.ITree.wpWith_pure] at *
  imod Hwp with Hψ
  let Ω' := Ω_mid.pushAbs A_new
  have hpush_eq : Ω' = Ω_mid.pushAbsList [A_new] := rfl
  let env' := (env_exec.insertVal σ ty a_l1).insertBack aid
    (fun m => pure (valToSymBRelay sc.opaqueAdts sc.ctx σ ty v m))
  let vals_symB' := wit.vals_symB.syncAndInsert env_exec.vals σ ty a_l1
  let slotRes' := br.slotResExt wit.slotRes
  have hwf_rel : StateRelStepRel krate sc.opaqueAdts Ω (.valToSymB h σ ty aid regions) Ω' :=
    .valToSymB hread hnotInBor hnotInShr hnoLoans hnoSymB hmutPlain hcanMove hbor hproj hflat
      hnoErased hty hfreshSym hfreshAbs htoAbs hwrite
  unfold CharonStateInterpBody
  icases Hbody with ⟨%hwf, %hcoh, %hinj,
    %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have hwf' := StateWF.stateRelStep hwf hwf_rel
  have hnl_false : v.hasLoans = false := by simpa [SymVal.hasNoLoans] using hnoLoans
  have hno_v_loans := (SymVal.hasLoans_false_iff v).mp hnl_false
  have hnoShr_v : ∀ ℓ, v.containsLoanShr ℓ = false := fun ℓ =>
    Bool.eq_false_iff.mpr fun hc => by rw [← mem_shrLoansInVal_iff, hno_v_loans.2] at hc; cases hc
  have hnoMut_v : ∀ ℓ, v.containsLoanMut ℓ = false := fun ℓ =>
    Bool.eq_false_iff.mpr fun hc => by rw [← mem_mutLoansInVal_iff, hno_v_loans.1] at hc; cases hc
  have hnoRes_v : ∀ ℓ, v.containsBorrowRes ℓ = false := toAbs_noBorrowRes htoAbs
  have hnotBot_v : ∀ t, v ≠ .bot t := fun t heq => by subst heq; simp [SymVal.canMove] at hcanMove
  have hno_symB_leaf : ∀ ℓ, (SymVal.symB σ ty).containsLoanShr ℓ = false ∧
      (SymVal.symB σ ty).containsLoanMut ℓ = false ∧
      (SymVal.symB σ ty).containsBorrowShr ℓ = false ∧
      (SymVal.symB σ ty).containsBorrowRes ℓ = false ∧
      (SymVal.symB σ ty).containsLoan ℓ = false ∧
      (SymVal.symB σ ty).containsBorrowMut ℓ = false :=
    fun _ => ⟨by simp [SymVal.containsLoanShr], by simp [SymVal.containsLoanMut],
      by simp [SymVal.containsBorrowShr], by simp [SymVal.containsBorrowRes],
      by simp [SymVal.containsLoan], by simp [SymVal.containsBorrowMut]⟩
  have habs_mid : Ω_mid.abs = Ω.abs := SymHole.write?_abs_eq hwrite
  have hstatic_mid : Ω_mid.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hwrite
  have hstatic_eq : Ω'.staticLoans = Ω.staticLoans := hstatic_mid
  have hfreshAbs_mid : Ω_mid.AbsIdFresh aid := by
    unfold SymState.AbsIdFresh SymState.containsAbsId at hfreshAbs ⊢; rwa [habs_mid]
  have hσ_not_slot : ∀ y (s : LocalSlot), Ω.getLocal? y = some s → s.containsSym σ = false := fun y s hy =>
    Bool.eq_false_iff.mpr fun hc => hfreshSym (by cases s with | dead _ => cases hc | live w => exact Or.inl ⟨y, w, hy, hc⟩)
  have hσ_not_anon : ∀ u' w, Ω.getAnon? u' = some w → w.containsSym σ = false := fun u' w hu =>
    Bool.eq_false_iff.mpr fun hc => hfreshSym (Or.inr (Or.inl ⟨u', w, hu, hc⟩))
  have hσ_not_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.containsSym σ = false := fun A hA e he =>
    Bool.eq_false_iff.mpr fun hc => hfreshSym (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩))
  have hσB_not_loc : ∀ y w, Ω.getLocal? y = some (.live w) → w.containsSymB σ = false := fun y w hy =>
    Bool.eq_false_iff.mpr fun hc => by
      have hs := toAbs_containsSym_of_containsSymB hc
      have hslot := hσ_not_slot y (.live w) hy; dsimp only [LocalSlot.containsSym] at hslot
      rw [hslot] at hs; cases hs
  have hσB_not_anon : ∀ u' w, Ω.getAnon? u' = some w → w.containsSymB σ = false := fun u' w hu =>
    Bool.eq_false_iff.mpr fun hc => by
      have hs := toAbs_containsSym_of_containsSymB hc
      rw [hσ_not_anon u' w hu] at hs; cases hs
  have hσB_not_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ovsAbsEntryContainsSymB e σ = false := fun A hA e he =>
    Bool.eq_false_iff.mpr fun hc => by
      have hs : e.containsSym σ = true := by
        cases e with
        | projBorrows s _ _ =>
          dsimp only [ovsAbsEntryContainsSymB] at hc; simp only [beq_iff_eq] at hc; subst hc; simp [AbsProjEntry.containsSym]
        | borrowMut _ w | loanShr _ w =>
          dsimp only [ovsAbsEntryContainsSymB] at hc
          simpa [AbsProjEntry.containsSym] using toAbs_containsSym_of_containsSymB hc
        | _ => simp [ovsAbsEntryContainsSymB] at hc
      rw [hσ_not_abs A hA e he] at hs; cases hs
  have hσB_not_ctx : σ ∉ symBsInCtx h.ctx := fun hm => by
    have hcs_aux : ∀ C₀ : SymValCtx, σ ∈ symBsInCtx C₀ → σ ∈ symsInCtx C₀ := fun C₀ hm₀ => by
      induction C₀ with
      | hole => cases hm₀
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        exact ih (by simpa [symBsInCtx, collectInCtx] using hm₀)
      | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
        simp only [symBsInCtx, symsInCtx, collectInCtx, List.mem_append, List.mem_flatMap] at hm₀ ⊢
        rcases hm₀ with (⟨x, hx, hmx⟩ | hm_c) | ⟨x, hx, hmx⟩
        · exact Or.inl (Or.inl ⟨x, hx, (mem_symsInVal_iff σ x).mpr (toAbs_containsSym_of_containsSymB ((mem_symBsInVal_iff σ x).mp hmx))⟩)
        · exact Or.inl (Or.inr (ih hm_c))
        · exact Or.inr ⟨x, hx, (mem_symsInVal_iff σ x).mpr (toAbs_containsSym_of_containsSymB ((mem_symBsInVal_iff σ x).mp hmx))⟩
    have hcs := hcs_aux h.ctx hm
    apply hfreshSym
    rcases cntWrite?_root_replace hread hwrite with ⟨x₀, _, _, hx₀, hr_eq, _⟩ | ⟨u₀, _, _, hu₀, hr_eq, _⟩
    · exact Or.inl ⟨x₀, _, hx₀, hr_eq ▸ containsSym_plug_of_mem_symsInCtx v hcs⟩
    · exact Or.inr (Or.inl ⟨u₀, _, hu₀, hr_eq ▸ containsSym_plug_of_mem_symsInCtx v hcs⟩)
  have hσ_not_v : v.containsSym σ = false := Bool.eq_false_iff.mpr fun hc =>
    symHole_read?_containsSym_fresh hfreshSym (t := .symHole h) hread hc rfl rfl
  have hvals_ne : ∀ s, s ≠ σ → ∀ τ' a', env_exec.vals s τ' = some a' → env'.vals s τ' = some a' :=
    fun s hs τ' a' hg => by
      dsimp only [env', SymExecEnv.insertBack, SymExecEnv.insertVal]
      rw [SymValEnv.insert_ne _ ty τ' a_l1 (Or.inl hs), hg]
  have hpres_loans_mid := write?_preserve_loans hread hwrite hnotInShr
    (fun ℓ => (hno_symB_leaf ℓ).1) (fun ℓ => (hno_symB_leaf ℓ).2.1)
  have hmid_u : Ω_mid.UniqueLoanDefs := by
    rw [SymState.uniqueLoanDefs_iff_atMostOneLoanDef]
    intro ℓ₀
    have hat := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω').mp hwf'.partialWF.uniqueLoanDefs ℓ₀
    have hc1 := SymState.count_allLoanDefs_eq Ω' ℓ₀
    have hc2 := SymState.count_allLoanDefs_eq Ω_mid ℓ₀
    unfold SymState.AtMostOneLoanDef at hat ⊢
    rw [hc1] at hat; rw [hc2]
    have hle : (Ω_mid.abs.flatMap shrLoansInAbs).count ℓ₀ ≤ (Ω'.abs.flatMap shrLoansInAbs).count ℓ₀ := by
      simp [Ω', SymState.pushAbs, List.flatMap_append, List.count_append]
    have hle_m : (Ω_mid.abs.flatMap mutLoansInAbs).count ℓ₀ ≤ (Ω'.abs.flatMap mutLoansInAbs).count ℓ₀ := by
      simp [Ω', SymState.pushAbs, List.flatMap_append, List.count_append]
    have hst_eq : Ω'.getStaticLoan? ℓ₀ = Ω_mid.getStaticLoan? ℓ₀ := rfl
    have hloc_eq : Ω'.locals = Ω_mid.locals := rfl
    have han_eq : Ω'.anons = Ω_mid.anons := rfl
    rw [hst_eq, hloc_eq, han_eq] at hat
    omega
  have hfind_mid := write?_findLoanShr?_pres hmid_u hread hwrite hnotInShr hnoShr_v
  have hnoShr_Anew : ∀ e ∈ A_new.entries, ∀ ℓ', e.containsLoanShr ℓ' = false := fun e he ℓ' => by
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨B, hB, hmB⟩ := List.mem_flatMap.mp h1
      exact Bool.eq_false_iff.mpr fun hc => by
        rcases (toAbs_counts_implies htoAbs).2.1 ℓ' ⟨B, hB, e, hmB, Or.inl hc⟩ with hs | _
        · rw [hnoShr_v ℓ'] at hs; cases hs
        · have hcnt := (ToAbs.counts htoAbs).2.2.1 ℓ'
          have hm_abs : ℓ' ∈ shrLoansInAbs B := by
            unfold shrLoansInAbs; apply List.mem_flatMap.mpr; refine ⟨e, hmB, ?_⟩
            cases e with
            | borrowMut _ w =>
              dsimp only [AbsProjEntry.containsLoanShr] at hc
              simpa [shrLoansInAbsEntry] using (mem_shrLoansInVal_iff ℓ' w).mpr hc
            | loanShr ℓ₀ w =>
              simp only [AbsProjEntry.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
              dsimp only [shrLoansInAbsEntry]; simp only [List.mem_cons]
              exact hc.imp id (mem_shrLoansInVal_iff ℓ' w).mpr
            | _ => simp [AbsProjEntry.containsLoanShr] at hc
          have hpos : 0 < (As.flatMap shrLoansInAbs).count ℓ' :=
            List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨B, hB, hm_abs⟩)
          rw [hcnt, hno_v_loans.2] at hpos; cases hpos
    · rw [List.mem_map] at h2; rcases h2 with ⟨r, _, rfl⟩; rfl
  have hfind_pres : ∀ ℓ sn t_loan, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω = some (.loanShr ℓ sn) →
      ∃ t_loan', findLoanShr? Ω' ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧
        t_loan'.read? Ω' = some (.loanShr ℓ sn) := fun ℓ sn t_loan hfl ht hrd => by
    obtain ⟨t', hfl_m, ht_m, hrd_m⟩ := hfind_mid ℓ sn t_loan hfl ht hrd
    exact findLoanShr?_pushAbsList_pres (As := [A_new]) hwf'.partialWF.uniqueLoanDefs
      (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact hfreshAbs_mid) hfl_m ht_m hrd_m
  have hev_exec : ∀ {w : SymVal} {t₀ : SymTy} {a₀ : sc.ctx.carrier t₀},
      (∀ s', w.containsSym s' = true → s' ≠ σ) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w t₀ a₀ →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w t₀ a₀ := fun hns hev =>
    EvalSymVal_congr sc.ctx sc.sglobSig (· ≠ σ) (fun s hs => hvals_ne s hs)
      (fun _ _ _ _ h => h) (fun ℓ ty_s _ hst => by simpa [Ω', SymState.pushAbs, SymState.getStaticLoan?, hstatic_mid] using hst)
      (fun _ _ _ _ ht hrd _ hs => symHole_read?_containsSym_fresh hfreshSym hrd (by simpa [SymVal.containsSym] using hs) ht)
      hfind_pres hev hns
  have hev_mid : ∀ {w : SymVal} {t₀ : SymTy} {a₀ : sc.ctx.carrier t₀},
      (∀ s', w.containsSym s' = true → s' ≠ σ) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w t₀ a₀ →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_mid env'.vals w t₀ a₀ := fun hns hev =>
    EvalSymVal_congr sc.ctx sc.sglobSig (· ≠ σ) (fun s hs => hvals_ne s hs)
      (fun _ _ _ _ h => h) (fun ℓ ty_s _ hst => by simpa [SymState.getStaticLoan?, hstatic_mid] using hst)
      (fun _ _ _ _ ht hrd _ hs => symHole_read?_containsSym_fresh hfreshSym hrd (by simpa [SymVal.containsSym] using hs) ht)
      hfind_mid hev hns
  have hctx_pres_symB : ∀ (e_new : SymBValEntry) (C_i : SymValCtx), σ ∉ symBsInCtx C_i →
      OvsCtxPreserves C_i wit.L wit.L wit.Γ wit.Γ wit.Γ_symB (wit.Γ_symB.insert σ e_new) wit.S wit.S :=
    fun e_new C_i hnc =>
      ⟨fun _ _ => rfl, fun _ _ => rfl,
       fun s hs => SymBValEnv.get?_insert_ne _ (fun heq => by subst heq; exact hnc hs) e_new,
       fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
       fun _ _ => rfl⟩
  have hvals_anon_bwd : ∀ s τ₀, (∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true) →
      env'.vals s τ₀ = env_exec.vals s τ₀ := fun s τ₀ ⟨u₀, v₀, hu₀, hs₀⟩ => by
    have hne : s ≠ σ := fun heq => by subst heq; rw [hσ_not_anon u₀ v₀ hu₀] at hs₀; cases hs₀
    dsimp only [env', SymExecEnv.insertBack, SymExecEnv.insertVal]
    exact SymValEnv.insert_ne _ ty τ₀ a_l1 (Or.inl hne)
  have hvalsB_anon_bwd : ∀ σ₀ τ_b a_b,
      (∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ v₀.containsSymB σ₀ = true) →
      env'.vals σ₀ τ_b = some a_b → env_exec.vals σ₀ τ_b = some a_b := fun σ₀ τ_b a_b ⟨u₀, v₀, hu₀, hb₀⟩ hg => by
    have hne : σ₀ ≠ σ := fun heq => by subst heq; rw [hσB_not_anon u₀ v₀ hu₀] at hb₀; cases hb₀
    dsimp only [env', SymExecEnv.insertBack, SymExecEnv.insertVal] at hg
    rwa [SymValEnv.insert_ne _ ty τ_b a_l1 (Or.inl hne)] at hg
  have hvalsB_ty_bwd : ∀ σ₀ τ_b a_b,
      (∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ symValContainsSymBTy σ₀ τ_b v₀) →
      env'.vals σ₀ τ_b = some a_b → env_exec.vals σ₀ τ_b = some a_b := fun σ₀ τ_b a_b ⟨u₀, v₀, hu₀, hb₀⟩ =>
    hvalsB_anon_bwd σ₀ τ_b a_b ⟨u₀, v₀, hu₀, os_containsSymB_of_symValContains hb₀⟩
  have hsr_loan_eq : ∀ ℓ τ a, wit.slotRes (.loan ℓ) τ a ⊢@{IProp GF} slotRes' (.loan ℓ) τ a := fun ℓ τ a => by
    dsimp only [slotRes']; rw [br.slotResExt_ne wit.slotRes (.loan ℓ) (fun _ h => by cases h)]
  let F_hole : BorShrFracMap := borHoleFrac wit.F_loc wit.F_anon h
  let e_new : SymBValEntry := ⟨v, ty, F_hole.half, hnoSymB, hnl_false, hcanMove, .none⟩
  let Γ_symB' := wit.Γ_symB.insert σ e_new
  let Γ_symB_free' := wit.Γ_symB_free.insert σ e_new
  have hplug_symB : ∀ (C_i : SymValCtx) (F₀ : BorShrFracMap) (τ₀ : SymTy) (v_llbc : LLBCVal),
      C_i.insideBorrowMut = false → C_i.insideLoanShr = false →
      (∃ τ_expect, toAbsCtxSubTy? sc.env.krate C_i τ₀ = some τ_expect ∧ ty.eqUpToErasedRegions τ_expect = true) →
      σ ∉ symBsInCtx C_i → F_hole = F₀.atCtx C_i →
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F₀ (C_i.plug v) τ₀ v_llbc ⊢@{IProp GF}
        ∃ fs_as : List AbsEntryFrac,
          ⌜(∀ f ∈ fs_as, f ≠ .parked) ∧
            ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
            valShrFracSum owns' L' F_hole ℓ_p v =
              valShrFracSum owns' L' F_hole.half ℓ_p v +
                absEntriesShrFracSum owns' L' (As.flatMap RegionAbs.entries) fs_as ℓ_p⌝ ∗
          OwnValLoanFrac sc.env wit.L wit.Γ Γ_symB' wit.S γt F₀ (C_i.plug (.symB σ ty)) τ₀ v_llbc ∗
          InterpAbsEntriesF sc.env wit.L wit.Γ Γ_symB' wit.S γt (As.flatMap RegionAbs.entries) fs_as := by
    intro C_i F₀ τ₀ v_llbc hnb_i hns_i ⟨τ_exp, hsub_eq, heq_er⟩ hnc hFh
    iintro Hroot
    icases (OwnValLoanFrac_focus_hole_unrestricted sc.env wit.L wit.Γ wit.Γ_symB wit.S γt hnb_i hns_i) $$ Hroot with
      ⟨%τ_sub, %v_sub, %hsub_eq', Hsub, Hclose⟩
    have hτ_eq : τ_sub = τ_exp := Option.some.inj (hsub_eq'.symm.trans hsub_eq)
    subst hτ_eq
    have htr := br.sub_ty_own (F₀.atCtx C_i) τ_sub v_sub heq_er
    ihave Hsub_ty := htr.1 $$ Hsub
    irevert Hsub_ty; rw [← hFh]; iintro Hsub_ty
    icases (OwnValLoanFrac_valToSymB_toAbsF_dual sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
      F_hole (F₀.atCtx C_i) v σ ty ty v_sub hnoSymB hnoLoans hnl_false hcanMove hmutPlain htoAbs) $$ Hsub_ty with
      ⟨%fs_as, %⟨hnp_as, hsum_as⟩, HsymB_ty, Habs_as⟩
    ihave HsymB_sub := (htr.2 e_new rfl (by dsimp only [e_new]; rw [hFh]) rfl) $$ HsymB_ty
    ihave Hplugged := Hclose $$ %wit.Γ %Γ_symB' %(F₀.atCtx C_i) %(.symB σ ty)
      %(hctx_pres_symB e_new C_i hnc) HsymB_sub
    irevert Hplugged; rw [BorShrFracMap_plugCtx_atCtx_eq C_i F₀]; iintro Hplugged
    iexists fs_as
    isplitr; · ipureintro; exact ⟨hnp_as, hsum_as⟩
    iframe Hplugged Habs_as
  have hsymBFree_eq : ∀ s, Γ_symB_free'.get? s = Γ_symB'.get? s := fun s => by
    by_cases hs : s = σ
    · subst hs; simp [Γ_symB', Γ_symB_free', SymBValEnv.get?_insert_self]
    · simp only [Γ_symB', Γ_symB_free', SymBValEnv.get?_insert_ne _ hs e_new]
      exact (hsymBFree.2.2 s).1 (fun _ hm => by rw [hsymBFree.1] at hm; cases hm)
  have hloc_rest_step : ∀ (x₀ : LocalId),
      iprop([∗list] p ∈ (Ω.locals.erase x₀).toList, OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc p.1 p.2) ⊢@{IProp GF}
      iprop([∗list] p ∈ (Ω.locals.erase x₀).toList, OwnLocalSlot sc.env wit.L wit.Γ Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc p.1 p.2) :=
    fun x₀ => OwnLocalSlots_erase_insert_symB sc γt γf fr wit.L wit.Γ wit.Γ_symB wit.S wit.F_loc wit.llbcLoc Ω σ e_new x₀ hσB_not_loc
  have hslot_step :
      iprop(OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
        OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon) ⊢@{IProp GF}
      ∃ fs_as : List AbsEntryFrac,
        ⌜(∀ f ∈ fs_as, f ≠ .parked) ∧
          ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
          valShrFracSum owns' L' F_hole ℓ_p v =
            valShrFracSum owns' L' F_hole.half ℓ_p v +
              absEntriesShrFracSum owns' L' (As.flatMap RegionAbs.entries) fs_as ℓ_p⌝ ∗
        OwnLocalSlots sc.env wit.L wit.Γ Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω' ∗
        OwnAnonSlots sc.env wit.L wit.Γ Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω' ∗
        OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω' ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? (fun _ => []) Ω' env' wit.anonApp? wit.llbcAnon ∗
        InterpAbsEntriesF sc.env wit.L wit.Γ Γ_symB' wit.S γt (As.flatMap RegionAbs.entries) fs_as := by
    iintro ⟨Hloc', Han', Hpoly', HanonMut'⟩
    have hev_an' : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
        (∀ s, w.containsSym s = true → ∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true) →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w τ_in a_in →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w τ_in a_in :=
      fun w _ _ hsym he1 => hev_exec (fun s hs heq => by
        subst heq; obtain ⟨u₀, v₀, hu₀, hs₀⟩ := hsym s hs; rw [hσ_not_anon u₀ v₀ hu₀] at hs₀; cases hs₀) he1
    have hev_an_mid : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
        (∀ s, w.containsSym s = true → ∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true) →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w τ_in a_in →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_mid env'.vals w τ_in a_in :=
      fun w _ _ hsym he1 => hev_mid (fun s hs heq => by
        subst heq; obtain ⟨u₀, v₀, hu₀, hs₀⟩ := hsym s hs; rw [hσ_not_anon u₀ v₀ hu₀] at hs₀; cases hs₀) he1
    have hnb_c : h.ctx.insideBorrowMut = false := by cases h <;> exact hnotInBor
    have hns_c : h.ctx.insideLoanShr = false := by cases h <;> exact hnotInShr
    rcases cntWrite?_root_replace hread hwrite with ⟨x, v_root, hhx, hx, hr_eq, hΩm⟩ | ⟨u, v_root, hhu, hu, hr_eq, hΩm⟩
    · have hFh : F_hole = (wit.F_loc x).atCtx h.ctx := by dsimp only [F_hole]; rw [hhx]; rfl
      have hloc_Ω' : Ω'.locals = (Ω.setLocal x (.live (h.ctx.plug (.symB σ ty)))).locals := by
        dsimp only [Ω', SymState.pushAbs]; rw [hΩm]
      have han_Ω' : Ω'.anons = Ω.anons := by dsimp only [Ω', SymState.pushAbs]; rw [hΩm]; rfl
      icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).1 $$ Hloc' with ⟨Hx, Hloc_rest⟩
      by_cases hdg : x = 1 ∧ sc.dropRoot?.isSome = true
      · obtain ⟨rfl, hdr⟩ := hdg
        cases hcfg : sc.dropRoot? with
        | none => rw [hcfg] at hdr; cases hdr
        | some cfg =>
          irevert Hx; rw [OwnLocalSlot_dropRoot_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc cfg wit.llbcLoc (.live v_root), hr_eq]
          iintro ⟨_, Hdg⟩
          iexfalso
          iapply DropGlueRootSlot_elim_of_backedMut sc hwf wit.L wit.Γ wit.Γ_symB wit.S γt γf fr (wit.F_loc 1) cfg
            hcfg hsub_w.dropLoanExt hnb_c hnotBot_v hbackedMut
          iexact Hdg
      · have hndg_x : x ≠ 1 ∨ sc.dropRoot? = none := by
          by_cases hx1 : x = 1
          · subst hx1; right
            cases hdr : sc.dropRoot? with
            | none => rfl
            | some _ => exact absurd ⟨rfl, by simp [hdr]⟩ hdg
          · exact Or.inl hx1
        cases hty_x : sc.localTy? x with
        | none => irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hdg, hty_x]; iintro %hf; cases hf
        | some τ_x =>
          cases hpty_x : sc.localPty? x with
          | none => irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hdg, hty_x, hpty_x]; iintro %hf; cases hf
          | some pty_x =>
            irevert Hx; rw [OwnLocalSlot_live_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.argCount wit.F_loc wit.llbcLoc hndg_x hty_x hpty_x _, hr_eq]
            iintro ⟨%id, %ba, %sz, %al, %rty, %hmeta, #Hpl, Hown, Hfrac⟩
            icases (hplug_symB h.ctx (wit.F_loc x) τ_x (wit.llbcLoc x)
              hnb_c hns_c (hsub_w.local_ok x h.ctx τ_x hhx hndg_x hty_x) hσB_not_ctx hFh) $$ Hfrac with
              ⟨%fs_as, %⟨hnp_as, hsum_as⟩, Hfrac_new, Habs_as⟩
            ihave Hloc_rest' := (hloc_rest_step x) $$ Hloc_rest
            ihave Hloc_mid := (OwnLocalSlots_update_of_erased sc.env wit.L wit.Γ Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω (.live (h.ctx.plug (.symB σ ty))) hx).1 $$ [Hown Hfrac_new Hloc_rest']
            · isplitl [Hown Hfrac_new]
              · rw [OwnLocalSlot_live_eq sc.env wit.L wit.Γ Γ_symB' wit.S γt γf fr sc.argCount wit.F_loc wit.llbcLoc hndg_x hty_x hpty_x _]
                iexists id, ba, sz, al, rty
                isplitr; · { ipureintro; exact hmeta }
                isplitr; · iexact Hpl
                iframe Hown Hfrac_new
              · iexact Hloc_rest'
            iexists fs_as
            isplitr; · ipureintro; exact ⟨hnp_as, hsum_as⟩
            isplitl [Hloc_mid]
            · rw [show OwnLocalSlots sc.env wit.L wit.Γ Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω' =
                  OwnLocalSlots sc.env wit.L wit.Γ Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc (Ω.setLocal x (.live (h.ctx.plug (.symB σ ty)))) from by unfold OwnLocalSlots; rw [hloc_Ω']]
              iexact Hloc_mid
            isplitl [Han']
            · rw [show OwnAnonSlots sc.env wit.L wit.Γ Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω' =
                  OwnAnonSlots sc.env wit.L wit.Γ Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω from by unfold OwnAnonSlots; rw [han_Ω']]
              iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon Ω (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
                (fun u' w hu' σ' hs' => SymBValEnv.get?_insert_ne _ (fun heq => by subst heq; rw [hσB_not_anon u' w hu'] at hs'; cases hs') e_new)
                (fun _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
                (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).2; iexact Han'
            isplitl [Hpoly']
            · rw [← OwnAnonPolyVals_absPerm sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon (Ω₁ := Ω) (Ω₂ := Ω') han_Ω'.symm]; iexact Hpoly'
            isplitl [HanonMut']
            · iapply (AnonMutPayloads_transport_same_anons sc.env sc.ctx sc.bridge wit.L γt (slotRes₁ := wit.slotRes) (slotRes₂ := slotRes') wit.U sc.opaqueAdts sc.sglobSig
                wit.anonTy? wit.placePin (fun _ => []) (Ω₁ := Ω) (Ω₂ := Ω') (env₁ := env_exec) (env₂ := env') wit.anonApp? wit.llbcAnon han_Ω'
                (fun ℓ w τ_in => (NestedInnerAddrPins_to_empty_placePin krate wit.L env_exec.innerOrigin env'.innerOrigin wit.placePin ℓ (fun _ => 0) w τ_in).2)
                hsr_loan_eq hev_an' hvals_anon_bwd hvalsB_ty_bwd)
              iexact HanonMut'
            · iexact Habs_as
    · have hFh : F_hole = (wit.F_anon u).atCtx h.ctx := by dsimp only [F_hole]; rw [hhu]; rfl
      have hloc_Ω' : Ω'.locals = Ω.locals := by dsimp only [Ω', SymState.pushAbs]; rw [hΩm]; rfl
      have han_Ω' : Ω'.anons = (Ω.setAnon u (h.ctx.plug (.symB σ ty))).anons := by
        dsimp only [Ω', SymState.pushAbs]; rw [hΩm]
      icases (OwnAnonSlots_extract sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hu).1 $$ Han' with ⟨Hu, Han_rest⟩
      cases hτu : wit.anonTy? u with
      | none => irevert Hu; unfold OwnAnonSlot; rw [hτu]; iintro %hf; cases hf
      | some τ_u =>
        irevert Hu; rw [OwnAnonSlot_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.F_anon wit.llbcAnon hτu _, hr_eq]; iintro Hu
        icases (hplug_symB h.ctx (wit.F_anon u) τ_u (wit.llbcAnon u)
          hnb_c hns_c (hsub_w.anon_ok u h.ctx τ_u hhu hτu) hσB_not_ctx hFh) $$ Hu with
          ⟨%fs_as, %⟨hnp_as, hsum_as⟩, Hfrac_new, Habs_as⟩
        iexists fs_as
        isplitr; · ipureintro; exact ⟨hnp_as, hsum_as⟩
        isplitl [Hloc']
        · rw [show OwnLocalSlots sc.env wit.L wit.Γ Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω' =
              OwnLocalSlots sc.env wit.L wit.Γ Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω from by unfold OwnLocalSlots; rw [hloc_Ω']]
          iapply (OwnLocalSlots_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? wit.llbcLoc Ω
            (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
            (fun y w hy σ' hs' => SymBValEnv.get?_insert_ne _ (fun heq => by subst heq; rw [hσB_not_loc y w hy] at hs'; cases hs') e_new)
            (fun _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
            (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).2; iexact Hloc'
        isplitl [Hfrac_new Han_rest]
        · rw [show OwnAnonSlots sc.env wit.L wit.Γ Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω' =
              OwnAnonSlots sc.env wit.L wit.Γ Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.setAnon u (h.ctx.plug (.symB σ ty))) from by unfold OwnAnonSlots; rw [han_Ω']]
          rw [← eraseAnon_setAnon_eq Ω u _]
          iapply (OwnAnonSlots_alloc sc.env wit.L wit.Γ Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.eraseAnon u) _ (SymState.getAnon?_eraseAnon_self Ω u)).mpr
          isplitl [Hfrac_new]
          · rw [OwnAnonSlot_eq sc.env wit.L wit.Γ Γ_symB' wit.S γt wit.F_anon wit.llbcAnon hτu _]; iexact Hfrac_new
          · iapply (OwnAnonSlots_erase_insert_symB sc γt wit.L wit.Γ wit.Γ_symB wit.S wit.anonTy? wit.F_anon wit.llbcAnon Ω σ e_new u hσB_not_anon)
            iexact Han_rest
        isplitl [Hpoly']
        · icases (OwnAnonPolyVals_extract sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu).1 $$ Hpoly' with ⟨Hpu, Hprest⟩
          rw [← OwnAnonPolyVals_absPerm sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon
            (Ω₁ := (Ω.setAnon u (h.ctx.plug (.symB σ ty)))) (Ω₂ := Ω') han_Ω'.symm]
          rw [← eraseAnon_setAnon_eq Ω u _]
          iapply (OwnAnonPolyVals_insert_fresh sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon (Ω.eraseAnon u) _ (SymState.getAnon?_eraseAnon_self Ω u)).2
          isplitl [Hpu]
          · irevert Hpu; unfold OwnAnonPolySlot; iintro Hpu; iexact Hpu
          · iexact Hprest
        isplitl [HanonMut']
        · have hhead_mut :
              AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? u v_root (wit.llbcAnon u) ⊢@{IProp GF}
              AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? (fun _ => []) Ω_mid env' wit.anonApp? u (h.ctx.plug (.symB σ ty)) (wit.llbcAnon u) := by
            unfold AnonMutSlot; rw [hτu]
            cases wit.anonApp? u with
            | some _ => exact .rfl
            | none =>
              rw [hr_eq]
              exact AnonValMutPayloads_plug_leaf_of_not_insideBorrowMut sc.env sc.ctx sc.bridge wit.L γt
                (slotRes₁ := wit.slotRes) (slotRes₂ := slotRes') wit.U sc.opaqueAdts sc.sglobSig
                (Ω₁ := Ω) (Ω₂ := Ω_mid) (env₁ := env_exec) (env₂ := env')
                wit.placePin (fun _ => [])
                (fun ℓ w τ_in => (NestedInnerAddrPins_to_empty_placePin krate wit.L env_exec.innerOrigin env'.innerOrigin wit.placePin ℓ (fun _ => 0) w τ_in).2)
                (wit.llbcAnon u) (v_old := v) (v_new := .symB σ ty)
                ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
                 (fun _ _ _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                hsr_loan_eq hev_an_mid (fun _ s τ₀ _ => hvals_anon_bwd s τ₀) hvalsB_anon_bwd h.ctx τ_u
                hnb_c
                (fun s hs => ⟨u, v_root, hu, hr_eq ▸ hs⟩)
                (fun σ₀ τ_b hb => ⟨u, v_root, hu, hr_eq ▸ os_containsSymB_of_symValContains hb⟩)
          ihave Hanon_mid := (AnonMutPayloads_update_setAnon sc.env sc.ctx sc.bridge wit.L γt
            (slotRes₁ := wit.slotRes) (slotRes₂ := slotRes') wit.U sc.opaqueAdts sc.sglobSig
            wit.anonTy? wit.placePin (fun _ => []) Ω (env₁ := env_exec) (env₂ := env')
            wit.anonApp? wit.llbcAnon hu (hΩm ▸ hhead_mut)
            (fun ℓ w τ_in => (NestedInnerAddrPins_to_empty_placePin krate wit.L env_exec.innerOrigin env'.innerOrigin wit.placePin ℓ (fun _ => 0) w τ_in).2)
            hsr_loan_eq (hΩm ▸ hev_an_mid) hvals_anon_bwd hvalsB_ty_bwd) $$ HanonMut'
          irevert Hanon_mid; rw [← hΩm]; iintro Hanon_mid
          iapply (AnonMutPayloads_transport_same_anons sc.env sc.ctx sc.bridge wit.L γt
            (slotRes₁ := slotRes') (slotRes₂ := slotRes') wit.U sc.opaqueAdts sc.sglobSig
            wit.anonTy? (fun _ => []) (fun _ => [])
            (Ω₁ := Ω_mid) (Ω₂ := Ω') (env₁ := env') (env₂ := env')
            wit.anonApp? wit.llbcAnon rfl
            (fun _ _ _ => .rfl) (fun _ _ _ => .rfl)
            (fun w τ_in a_in _ hev_m =>
              EvalSymVal_congr sc.ctx sc.sglobSig (Ω₁ := Ω_mid) (Ω₂ := Ω') (fun _ => True)
                (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ h => h)
                (fun _ _ _ _ _ _ _ _ => trivial)
                (fun ℓ sn t_l hfl ht hrd =>
                  findLoanShr?_pushAbsList_pres (Ω_mid := Ω_mid) (As := [A_new])
                    hwf'.partialWF.uniqueLoanDefs
                    (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact hfreshAbs_mid) hfl ht hrd)
                hev_m fun _ _ => trivial)
            (fun _ _ _ => rfl) (fun _ _ _ _ hg => hg))
          iexact Hanon_mid
        · iexact Habs_as
  icases hslot_step $$ [Hloc Han Hpoly HanonMut] with
    ⟨%fs_as, %⟨hnp_as, hsum_as⟩, Hloc', Han', Hpoly', HanonMut', Habs_as⟩
  · iframe Hloc Han Hpoly HanonMut
  ihave %hlen_as := InterpAbsEntriesF_length_eq sc.env wit.L wit.Γ Γ_symB' wit.S γt
    (As.flatMap RegionAbs.entries) fs_as $$ Habs_as
  let fs_proj : List AbsEntryFrac := List.replicate ty.projRegions.length .none
  let fs_new : List AbsEntryFrac := fs_as ++ fs_proj
  have hno_park_new : ∀ f ∈ fs_new, f ≠ .parked := fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact hnp_as f h1
    · rw [List.mem_replicate] at h2; rw [h2.2]; simp
  have hlen_new : A_new.entries.length = fs_new.length := by
    dsimp only [A_new, fs_new, fs_proj]; simp [hlen_as]
  let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == aid then fs_new else wit.F_abs id
  let F_abs_free' : AbsId → List AbsEntryFrac := fun id => if id == aid then fs_new else wit.F_abs_free id
  have hF_abs_old : ∀ B ∈ Ω.abs, F_abs' B.id = wit.F_abs B.id ∧ F_abs_free' B.id = wit.F_abs_free B.id := fun B hB => by
    have hne : B.id ≠ aid := fun heq => hfreshAbs ⟨B, hB, heq⟩
    exact ⟨by simp [F_abs', hne], by simp [F_abs_free', hne]⟩
  -- `InterpAbsEntriesF` & `InterpAbsShrDagEager` for `A_new`
  have hproj_nil : ⊢@{IProp GF}
      InterpAbsEntriesF sc.env wit.L wit.Γ Γ_symB' wit.S γt
        (ty.projRegions.map fun r => .projLoans σ ty [r]) fs_proj := by
    dsimp only [fs_proj]
    generalize ty.projRegions = rs
    induction rs with
    | nil => exact (InterpAbsEntriesF_nil ..).mpr
    | cons r rs ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ]
      iapply (InterpAbsEntriesF_cons ..).mpr
      isplitl []
      · unfold InterpAbsEntryF InterpAbsEntry; isplitr; · { ipureintro; rfl }; itrivial
      · iapply ih
  have hAnew_entries_step :
      InterpAbsEntriesF sc.env wit.L wit.Γ Γ_symB' wit.S γt (As.flatMap RegionAbs.entries) fs_as ⊢@{IProp GF}
      InterpAbsEntriesF sc.env wit.L wit.Γ Γ_symB_free' wit.S γt A_new.entries fs_new := by
    iintro Has
    ihave Hpr := hproj_nil
    ihave Htot := (InterpAbsEntriesF_append sc.env wit.L wit.Γ Γ_symB' wit.S γt
      (As.flatMap RegionAbs.entries) (ty.projRegions.map fun r => .projLoans σ ty [r]) fs_as fs_proj hlen_as).mpr $$ [Has Hpr]
    · iframe Has Hpr
    iapply (InterpAbsEntriesF_congr_ctx sc.env (L₁ := wit.L) (L₂ := wit.L) (Γ₁ := wit.Γ) (Γ₂ := wit.Γ)
      (Γ_symB₁ := Γ_symB') (Γ_symB₂ := Γ_symB_free') (S₁ := wit.S) (S₂ := wit.S) γt (es := A_new.entries) fs_new
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ s _ => (hsymBFree_eq s).symm)
      (fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
      (fun _ _ _ _ => rfl)).mp
    iexact Htot
  ihave Habs_Anew := hAnew_entries_step $$ Habs_as
  irevert HshrDag; unfold InterpAbsShrDagEager; iintro ⟨_, Hshr_list⟩
  have hshr_step :
      iprop(([∗list] B ∈ Ω.abs, OwnAbsShrEntryEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt (wit.shrReqs B.id) B (wit.F_abs_free B.id)) ∗
        InterpAbsEntriesF sc.env wit.L wit.Γ Γ_symB_free' wit.S γt A_new.entries fs_new) ⊢@{IProp GF}
      InterpAbsShrDagEager sc.env wit.L wit.Γ Γ_symB_free' wit.S γt wit.shrReqs F_abs_free' Ω' := by
    unfold InterpAbsShrDagEager
    iintro ⟨Hold, Hnew⟩
    isplitr
    · ipureintro
      have hnil_all : (Ω'.abs.flatMap fun B => wit.shrReqs B.id) = [] := by
        induction Ω'.abs with
        | nil => rfl
        | cons B Bs ih => rw [List.flatMap_cons, wit.shrReqsNil B.id, List.nil_append]; exact ih
      exact ⟨by rw [hnil_all, List.map_nil]; exact .nil,
        (fun B _ p hp => by rw [wit.shrReqsNil B.id] at hp; cases hp),
        fun bid _ => wit.shrReqsNil bid⟩
    simp only [Ω', SymState.pushAbs, habs_mid]
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hold]
    · have hold_mono :
          ([∗list] B ∈ Ω.abs, OwnAbsShrEntryEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt (wit.shrReqs B.id) B (wit.F_abs_free B.id)) ⊢@{IProp GF}
          ([∗list] B ∈ Ω.abs, OwnAbsShrEntryEager sc.env wit.L wit.Γ Γ_symB_free' wit.S γt (wit.shrReqs B.id) B (F_abs_free' B.id)) := by
        apply BigSepL.bigSepL_mono; intro _ B hm
        have hB := List.mem_of_getElem? hm
        rw [(hF_abs_old B hB).2]
        exact (OwnAbsShrEntryEager_congr_ctx sc.env γt (wit.shrReqs B.id) B (wit.F_abs_free B.id)
          (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
          (fun e he s hs => by
            have hne : s ≠ σ := fun heq => by subst heq; rw [hσB_not_abs B hB e he] at hs; cases hs
            exact (SymBValEnv.get?_insert_ne _ hne e_new).symm)
          (fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
          (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).1
      iapply hold_mono; iexact Hold
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hnew]
      · dsimp only [F_abs_free']; simp only [A_new, beq_self_eq_true, ↓reduceIte]
        iapply OwnAbsShrEntryEager_of_toAbs_entriesF; iexact Hnew
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  ihave Hshr' := hshr_step $$ [Hshr_list Habs_Anew]
  · iframe Hshr_list Habs_Anew
  -- Loans subset: `Ω'.allLoans ⊆ Ω.allLoans`
  have hv_loan_in_Ω : ∀ ℓ, v.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun ℓ hvl => by
    rw [mem_allLoans_iff_containsLoan]
    cases h with
    | localHole x C =>
      simp only [SymHole.read?] at hread; cases hx : Ω.getLocal? x <;> simp [hx] at hread
      rename_i sl; cases sl <;> simp at hread; obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread
      exact Or.inl ⟨x, _, hx, by rw [← mem_loansInVal_iff, mem_loansInVal_plug]; exact Or.inr ((mem_loansInVal_iff ℓ v).mpr hvl)⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hread; cases hu : Ω.getAnon? u <;> simp [hu] at hread
      obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread
      exact Or.inr (Or.inl ⟨u, _, hu, by rw [← mem_loansInVal_iff, mem_loansInVal_plug]; exact Or.inr ((mem_loansInVal_iff ℓ v).mpr hvl)⟩)
  have hmid_loans_sub := write?_allLoans_sub hread hwrite (fun ℓ => (hno_symB_leaf ℓ).2.2.2.2.1)
  have hAnew_loans_sub : ∀ ℓ ∈ loansInAbs A_new, ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
    rw [loansInAbs, List.mem_flatMap] at hℓ
    rcases hℓ with ⟨e, he, hle⟩
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨B, hB, hmB⟩ := List.mem_flatMap.mp h1
      exact hv_loan_in_Ω ℓ ((toAbs_counts_implies htoAbs).2.2.1 ℓ ⟨B, hB, e, hmB, (mem_loansInAbsEntry_iff ℓ e).mp hle⟩)
    · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, rfl⟩; simp [loansInAbsEntry] at hle
  have hloans_sub : ∀ ℓ ∈ Ω'.allLoans, ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ
    rcases hℓ with ⟨y, w, hy, hc⟩ | ⟨u', w, hu', hc⟩ | hstat | ⟨B, hB, hBc⟩
    · exact hmid_loans_sub ℓ ((mem_allLoans_iff_containsLoan Ω_mid ℓ).mpr (Or.inl ⟨y, w, hy, hc⟩))
    · exact hmid_loans_sub ℓ ((mem_allLoans_iff_containsLoan Ω_mid ℓ).mpr (Or.inr (Or.inl ⟨u', w, hu', hc⟩)))
    · have hst0 : (Ω.getStaticLoan? ℓ).isSome = true := by simpa [SymState.getStaticLoan?, hstatic_eq] using hstat
      exact (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inl hst0)))
    · simp only [Ω', SymState.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB₀ | rfl
      · exact hmid_loans_sub ℓ ((mem_allLoans_iff_containsLoan Ω_mid ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨B, habs_mid.symm ▸ hB₀, hBc⟩))))
      · obtain ⟨e, he, hle⟩ := List.any_eq_true.mp hBc
        exact hAnew_loans_sub ℓ (List.mem_flatMap.mpr ⟨e, he, (mem_loansInAbsEntry_iff ℓ e).mpr hle⟩)
  have hno_child_aid : ∀ C ∈ Ω.abs, aid ∉ C.parents := fun C hC hm =>
    let ⟨P, hP, hid⟩ := hwf.partialWF.parentsWF.targets_exist C hC aid hm
    hfreshAbs ⟨P, hP, hid⟩
  -- `ProjSlotTyCoherent Ω'`
  have hproj_coh' : ProjSlotTyCoherent Ω → ProjSlotTyCoherent Ω' := fun hcoh_d s r τ₁ τ₂ hp₁ hp₂ heq_r => by
    have hinv : ∀ {τ}, SymStateProjTyAt Ω' s r τ → (s = σ ∧ τ = ty) ∨ SymStateProjTyAt Ω s r τ := fun {τ} hp => by
      rcases hp with ⟨B, hB, e, he, hm⟩ | ⟨hb, hreg⟩
      · simp only [Ω', SymState.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB₀ | rfl
        · exact Or.inr (Or.inl ⟨B, hB₀, e, he, hm⟩)
        · rcases List.mem_append.mp he with h1 | h2
          · obtain ⟨B₀, hB₀, hmB⟩ := List.mem_flatMap.mp h1
            obtain ⟨_, _, rfl⟩ := (toAbs_noProjLoans_or_symProj.1 htoAbs) B₀ hB₀ e hmB hm
            have h0 := ovs_toAbs_noSymB_entries htoAbs hnoSymB _ h1 s
            simp [ovsAbsEntryContainsSymB] at h0
          · rw [List.mem_map] at h2; rcases h2 with ⟨r', _, rfl⟩
            rcases hm with ⟨hs_eq, _, hτ_eq⟩; exact Or.inl ⟨hs_eq.symm, hτ_eq.symm⟩
      · rcases hb with ⟨y, w, hy, hvw⟩ | ⟨u', w, hu', hvw⟩ | ⟨B, hB, e, he, hsub⟩
        · rcases write?_symStateContainsEnvSymBTy_rev hread hwrite (fun _ _ hs => by cases hs; rfl) s τ (Or.inl ⟨y, w, hy, hvw⟩) with heq_sb | hc0
          · cases heq_sb; exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr ⟨symStateHasSymBTy_of_containsEnvSymBTy hc0, hreg⟩)
        · rcases write?_symStateContainsEnvSymBTy_rev hread hwrite (fun _ _ hs => by cases hs; rfl) s τ (Or.inr (Or.inl ⟨u', w, hu', hvw⟩)) with heq_sb | hc0
          · cases heq_sb; exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr ⟨symStateHasSymBTy_of_containsEnvSymBTy hc0, hreg⟩)
        · simp only [Ω', SymState.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB₀ | rfl
          · exact Or.inr (Or.inr ⟨Or.inr (Or.inr ⟨B, hB₀, e, he, hsub⟩), hreg⟩)
          · rcases List.mem_append.mp he with h1 | h2
            · have h0 := ovs_toAbs_noSymB_entries htoAbs hnoSymB e h1 s
              rcases hsub with ⟨ℓ, w, rfl, hw⟩ | ⟨ℓ, w, rfl, hw⟩ <;>
                (have hc := os_containsSymB_of_symValContains hw; simp [ovsAbsEntryContainsSymB, hc] at h0)
            · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, rfl⟩
              rcases hsub with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
    rcases hinv hp₁ with ⟨hs₁, rfl⟩ | h1 <;> rcases hinv hp₂ with ⟨hs₂, rfl⟩ | h2
    · rfl
    · subst hs₁; exfalso
      rcases h2 with ⟨B, hB, e, he, hm⟩ | ⟨hc, _⟩
      · have hs_e : e.containsSym s = true := by
          cases e with
          | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
            rcases hm with ⟨rfl, _, _⟩; simp [AbsProjEntry.containsSym]
          | _ => cases hm
        rw [hσ_not_abs B hB e he] at hs_e; cases hs_e
      · apply hfreshSym
        rcases hc with ⟨y, w, hy, hw⟩ | ⟨u', w, hu', hw⟩ | ⟨B, hB, e, hm, ⟨ℓ, w, rfl, hw⟩ | ⟨ℓ, w, rfl, hw⟩⟩
        · exact Or.inl ⟨y, w, hy, symValContainsSymBTy_containsSym hw⟩
        · exact Or.inr (Or.inl ⟨u', w, hu', symValContainsSymBTy_containsSym hw⟩)
        · exact Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨_, hm, by simpa [AbsProjEntry.containsSym] using symValContainsSymBTy_containsSym hw⟩⟩)
        · exact Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨_, hm, by simpa [AbsProjEntry.containsSym] using symValContainsSymBTy_containsSym hw⟩⟩)
    · subst hs₂; exfalso
      rcases h1 with ⟨B, hB, e, he, hm⟩ | ⟨hc, _⟩
      · have hs_e : e.containsSym s = true := by
          cases e with
          | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
            rcases hm with ⟨rfl, _, _⟩; simp [AbsProjEntry.containsSym]
          | _ => cases hm
        rw [hσ_not_abs B hB e he] at hs_e; cases hs_e
      · apply hfreshSym
        rcases hc with ⟨y, w, hy, hw⟩ | ⟨u', w, hu', hw⟩ | ⟨B, hB, e, hm, ⟨ℓ, w, rfl, hw⟩ | ⟨ℓ, w, rfl, hw⟩⟩
        · exact Or.inl ⟨y, w, hy, symValContainsSymBTy_containsSym hw⟩
        · exact Or.inr (Or.inl ⟨u', w, hu', symValContainsSymBTy_containsSym hw⟩)
        · exact Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨_, hm, by simpa [AbsProjEntry.containsSym] using symValContainsSymBTy_containsSym hw⟩⟩)
        · exact Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨_, hm, by simpa [AbsProjEntry.containsSym] using symValContainsSymBTy_containsSym hw⟩⟩)
    · exact hcoh_d s r τ₁ τ₂ h1 h2 heq_r
  -- `InterpAbsDag` transition (`Ω → Ω'`)
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_d, _, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, Hdag_list⟩
  have hclr_aid := hwf_c.fresh_isClearedAt aid hfreshAbs
  have hout_aid_nil : wit.ectx.outWiresOf aid = [] := wit.ectx.outWiresOf_eq_nil_of_isClearedAt hclr_aid
  have hexOut_aid_nil : edgesExtraOut wit.edges aid = [] := by
    unfold edgesExtraOut
    suffices hf : wit.edges.filter (fun e => e.prodId == aid) = [] by rw [hf]; rfl
    apply List.filter_eq_nil_iff.mpr
    intro e he; simp only [beq_iff_eq]
    rintro rfl
    obtain ⟨_, ⟨P, hP, hid⟩, _⟩ := hwf_e e he
    exact hfreshAbs ⟨P, hP, hid⟩
  have hdag_step :
      ([∗list] B ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges B (wit.F_abs B.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ Γ_symB' wit.S γt slotRes' wit.U wit.ectx wit.edges F_abs' Ω' env' := by
    unfold InterpAbsDag
    iintro Hold
    isplitr
    · ipureintro
      have hwf_c_mid : EdgeResCtxWF Ω_mid wit.ectx := EdgeResCtxWF_of_abs_eq habs_mid hwf_c
      have hwf_c' : EdgeResCtxWF Ω' wit.ectx :=
        EdgeResCtxWF_pushAbs_fresh hwf_c_mid hfreshAbs_mid rfl (fun C hC => hno_child_aid C (habs_mid ▸ hC))
      have hwf_e' : HandoffEdgesWF Ω' wit.edges := fun e he => by
        obtain ⟨hsc, ⟨P, hP, hp⟩, ⟨C, hC, hc1, hc2⟩⟩ := hwf_e e he
        exact ⟨hsc, ⟨P, by simp [Ω', SymState.pushAbs, habs_mid, hP], hp⟩,
          ⟨C, by simp [Ω', SymState.pushAbs, habs_mid, hC], hc1, hc2⟩⟩
      refine ⟨hwf_c', hwf_e', hEnv, hproj_coh' hcoh_d, br.hMutEraseCoherent,
        br.slotResExt_erase wit.slotRes hsr_d,
        fun bid hfr' => ?_,
        fun ℓ hl => hio_d ℓ (hloans_sub ℓ hl),
        fun B hB o r τ hm => ?_,
        fun B hB k hk o r => ?_⟩
      · have hne : bid ≠ aid := fun heq => hfr' ⟨A_new, by simp [Ω', SymState.pushAbs], heq.symm⟩
        have hfr₀ : Ω.AbsIdFresh bid := fun ⟨B, hB, hid⟩ => hfr' ⟨B, by simp [Ω', SymState.pushAbs, habs_mid, hB], hid⟩
        dsimp only [env', SymExecEnv.insertBack, SymExecEnv.insertVal]
        simp [beq_false_of_ne hne, hfr_d bid hfr₀]
      · simp only [Ω', SymState.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB₀ | rfl
        · exact hwu_d B hB₀ o r τ hm
        · simp [A_new, hclr_aid.2.1, hclr_aid.2.2.1, hclr_aid.2.2.2.1, hclr_aid.2.2.2.2.1] at hm
      · simp only [Ω', SymState.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB₀ | rfl
        · exact hru_d B hB₀ k hk o r
        · simp [A_new, hclr_aid.2.2.2.2.2] at hk
    simp only [Ω', SymState.pushAbs, habs_mid]
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hold]
    · have hold_dag_mono :
          ([∗list] B ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges B (wit.F_abs B.id)) ⊢@{IProp GF}
          ([∗list] B ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ Γ_symB' wit.S γt slotRes' wit.U wit.ectx env' wit.edges B (F_abs' B.id)) := by
        apply BigSepL.bigSepL_mono; intro _ B hm
        have hB := List.mem_of_getElem? hm
        have hne_aid : B.id ≠ aid := fun heq => hfreshAbs ⟨B, hB, heq⟩
        have hno_proj_B : ∀ p ∈ absInKeys B ++ wit.ectx.inWiresOf B.id ++ absOutKeys B ++ wit.ectx.outWiresOf B.id,
            ∀ r, p.1 ≠ .proj σ r := fun p hp r heq => by
          have hnot_entry : ∀ e ∈ B.entries, p ∈ absInKeysOfEntry e ++ absOutKeysOfEntry e → False := fun e he hpe => by
            have hs_e : e.containsSym σ = true := by
              rcases List.mem_append.mp hpe with hi | ho
              · cases e with
                | loanMut ℓ τ => simp [absInKeysOfEntry] at hi; rw [hi] at heq; cases heq
                | projLoans s' τ' rs =>
                  simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hi
                  rcases hi with ⟨_, _, _, _, hEq⟩; rw [← hEq] at heq; injection heq with hs _; subst hs; simp [AbsProjEntry.containsSym]
                | symProj s' τ' rs b =>
                  cases b <;> simp only [absInKeysOfEntry, List.not_mem_nil, List.mem_filterMap, Option.map_eq_some_iff] at hi
                  rcases hi with ⟨_, _, _, _, hEq⟩; rw [← hEq] at heq; injection heq with hs _; subst hs; simp [AbsProjEntry.containsSym]
                | _ => simp [absInKeysOfEntry] at hi
              · cases e with
                | borrowMut ℓ w =>
                  simp only [absOutKeysOfEntry, List.mem_map] at ho
                  rcases ho with ⟨_, _, hEq⟩; rw [← hEq] at heq; cases heq
                | projBorrows s' τ' rs =>
                  simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at ho
                  rcases ho with ⟨_, _, _, _, hEq⟩; rw [← hEq] at heq; injection heq with hs _; subst hs; simp [AbsProjEntry.containsSym]
                | symProj s' τ' rs b =>
                  cases b <;> simp only [absOutKeysOfEntry, List.not_mem_nil, List.mem_filterMap, Option.map_eq_some_iff] at ho
                  rcases ho with ⟨_, _, _, _, hEq⟩; rw [← hEq] at heq; injection heq with hs _; subst hs; simp [AbsProjEntry.containsSym]
                | _ => simp [absOutKeysOfEntry] at ho
            rw [hσ_not_abs B hB e he] at hs_e; cases hs_e
          rcases List.mem_append.mp hp with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · obtain ⟨e, he, hi⟩ := List.mem_flatMap.mp h1
                exact hnot_entry e he (List.mem_append_left _ hi)
              · unfold EdgeResCtx.inWiresOf at h2
                rcases List.mem_append.mp h2 with hm | hm <;> rw [List.mem_map] at hm <;>
                  rcases hm with ⟨⟨_, _, _⟩, _, hEq⟩ <;> rw [← hEq] at heq <;> cases heq
            · obtain ⟨e, he, ho⟩ := List.mem_flatMap.mp h3
              exact hnot_entry e he (List.mem_append_right _ ho)
          · unfold EdgeResCtx.outWiresOf at h4
            rcases List.mem_append.mp h4 with hm | hm <;> rw [List.mem_map] at hm <;>
              rcases hm with ⟨⟨_, _, _⟩, _, hEq⟩ <;> rw [← hEq] at heq <;> cases heq
        rw [(hF_abs_old B hB).1]
        have h1 :
            OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges B (wit.F_abs B.id) ⊢@{IProp GF}
            OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges B (wit.F_abs B.id) :=
          (OwnAbsDagEntry_congr_ctx (L₁ := wit.L) (L₂ := wit.L) (Γ₁ := wit.Γ) (Γ₂ := wit.Γ)
            (Γ_symB₁ := wit.Γ_symB) (Γ_symB₂ := Γ_symB') (S₁ := wit.S) (S₂ := wit.S)
            (U₁ := wit.U) (U₂ := wit.U) (env_exec := env_exec)
            (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)).1
        have h2 :
            OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges B (wit.F_abs B.id) ⊢@{IProp GF}
            OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ Γ_symB' wit.S γt slotRes' wit.U wit.ectx env_exec wit.edges B (wit.F_abs B.id) :=
          (OwnAbsDagEntry_congr_slotRes (slotRes₁ := wit.slotRes) (slotRes₂ := slotRes')
            (fun p hp a => by dsimp only [slotRes']; rw [br.slotResExt_ne wit.slotRes p.1 (hno_proj_B p hp)]; exact .rfl)).1
        have h3 :
            OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ Γ_symB' wit.S γt slotRes' wit.U wit.ectx env_exec wit.edges B (wit.F_abs B.id) ⊢@{IProp GF}
            OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ Γ_symB' wit.S γt slotRes' wit.U wit.ectx env' wit.edges B (wit.F_abs B.id) :=
          OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env') (A := B)
            (by dsimp only [env', SymExecEnv.insertBack, SymExecEnv.insertVal]; simp [beq_false_of_ne hne_aid])
        exact h1.trans (h2.trans h3)
      iapply hold_dag_mono; iexact Hold
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl []
      · dsimp only [F_abs']; simp only [A_new, beq_self_eq_true, ↓reduceIte]
        unfold OwnAbsDagEntry InterpAbsDagWand
        iexists iprop(emp)
        isplitl []; · itrivial
        isplitr; · ipureintro; exact hlen_new
        iintro %m_in %TP₀ %Ψ₀ _ Hpool₀ Hin₀ _ _ _ Hwp₀
        irevert Hwp₀; dsimp only [env', SymExecEnv.insertBack]
        simp only [beq_self_eq_true, ↓reduceIte, Aeneas.ITree.wpWith_pure]; iintro Hwp₀
        imod Hwp₀ with Hψ₀
        ihave Hout₀ := (br.relay_trans wit.slotRes aid regions fs_new m_in hlen_new) $$ Hin₀
        have hout_eq :
            InterpAbsOutEntries sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt slotRes' wit.U
              (valToSymBRelay sc.opaqueAdts sc.ctx σ ty v m_in) A_new.entries fs_new =
            InterpAbsOutEntries sc.env sc.ctx sc.bridge wit.L wit.Γ Γ_symB' wit.S γt slotRes' wit.U
              (valToSymBRelay sc.opaqueAdts sc.ctx σ ty v m_in) A_new.entries fs_new := rfl
        irevert Hout₀; rw [hout_eq]; iintro Hout₀
        imodintro
        iexists (valToSymBRelay sc.opaqueAdts sc.ctx σ ty v m_in)
        isplitr
        · ipureintro
          rw [hout_aid_nil, hclr_aid.2.2.2.2.2]
          exact br.relay_dom aid regions m_in
        isplitl [Hpool₀]; · iexact Hpool₀
        isplitl [Hout₀]; · iexact Hout₀
        isplitl []; · { rw [hout_aid_nil, WireSlotBag_nil]; itrivial }
        isplitl []; · { rw [hclr_aid.1]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
        isplitl []; · { rw [hexOut_aid_nil]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
        iexact Hψ₀
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  ihave Hdag' := hdag_step $$ Hdag_list
  -- `BoxDerefPtrCoherence` transition (`Ω → Ω_mid → Ω'`)
  ihave #Hbdp_mid := (BoxDerefPtrCoherence_write_nonBox sc.env sc.localPty? hwrite
    (by rw [boxDerefPtrPlacesInVal.eq_def]) hbdp_w.1
    fun bp hb inner p_heap inner_v hm hres hrd hll hraw =>
      let ⟨i', iv', h1, h2, h3, h4, h5⟩ := hbdp_w.2 bp hb inner p_heap inner_v hm hres hrd hll hraw
      ⟨i', iv', h1, h2, h3, h4, fun _ _ _ => ⟨rfl, rfl⟩, h5⟩) $$ Hbdp
  have hbdp_push :
      BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω_mid ⊢@{IProp GF}
      BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω' := by
    have hres_iff : ∀ p h₀, ResolvePlace Ω' p h₀ ↔ ResolvePlace Ω_mid p h₀ := fun p h₀ => by
      constructor <;> intro hr <;> induction hr with
      | loc hl => exact .loc hl
      | fieldTuple _ hrd hlen ih => exact .fieldTuple ih (by cases ‹SymHole› <;> exact hrd) hlen
      | fieldVariant _ hrd hlen ih => exact .fieldVariant ih (by cases ‹SymHole› <;> exact hrd) hlen
      | indexArray _ hrd hidx ih => exact .indexArray ih (by cases ‹SymHole› <;> exact hrd) hidx
      | indexSlice _ hrd hidx ih => exact .indexSlice ih (by cases ‹SymHole› <;> exact hrd) hidx
      | derefMut _ hrd ih => exact .derefMut ih (by cases ‹SymHole› <;> exact hrd)
      | derefBox _ hrd ih => exact .derefBox ih (by cases ‹SymHole› <;> exact hrd)
      | @derefBoxPtr _ _ h₁ h₂ _ _ _ hrd_s _ hrd_b ih_s ih_b =>
        exact .derefBoxPtr ih_s (by cases h₁ <;> exact hrd_s) ih_b (by cases h₂ <;> exact hrd_b)
    have halive' : Ω'.boxDerefPtrsAlive := fun bp hm => by
      obtain ⟨hb, inner, hres, hrd⟩ := hbdp_w.1 bp hm
      exact ⟨hb, inner, (hres_iff bp hb).mpr hres, by cases hb <;> exact hrd⟩
    refine BoxDerefPtrCoherence_of_preserve sc.env sc.localPty? halive' (fun _ h => h) fun bp hb inner p_heap inner_v _ hres' hrd hll hraw => ?_
    exact ⟨inner, inner_v, (hres_iff bp hb).mpr hres', by cases hb <;> exact hrd, hll,
      fun h_s it hs => hraw h_s it (by cases h_s <;> exact hs),
      fun _ _ _ => ⟨rfl, rfl⟩,
      fun u' C heq => by
        subst heq
        cases hg : Ω_mid.getAnon? u' with
        | none => simp [SymHole.read?, hg] at hrd
        | some _ => change (Ω_mid.getAnon? u').isSome = true; simp [hg]⟩
  ihave #Hbdp' := hbdp_push $$ Hbdp_mid
  -- Dual fraction-sum conservation (`stateShrFracSumPhys`, `stateShrFracSumSym`, `stateResOnlyFracSum`)
  obtain ⟨hsum_gen_k, hres_sum_eq⟩ := valToSymB_fracSum_conservation wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs wit.complSyms fs_as
    hread hnotInShr hnoSymB hnl_false hcanMove hfreshAbs hnot_comp htoAbs hwrite hlen_as hsum_as
    hσB_not_loc hσB_not_anon hσB_not_abs
  have hsum_gen : ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      stateShrFracSumPhys owns' sc.env.krate Ω' Γ_symB' L' wit.F_loc wit.F_anon F_abs' ℓ_p wit.complSyms =
        stateShrFracSumPhys owns' sc.env.krate Ω wit.Γ_symB L' wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := by
    rw [sc.henv_krate]; exact hsum_gen_k
  -- `LocalShrLoanLedger`, `AbsShrLoanLedger`, `StaticShrLoanReserve`, `DynStaticShrLoanReserve`, `ComplSymsTokBag`
  have hns_ctx : h.ctx.insideLoanShr = false := by cases h <;> exact hnotInShr
  have hhosted_fwd : ∀ e ∈ wit.ledger.entries, ∃ h' : SymHole, h'.read? Ω' = some (.loanShr e.ℓ_root e.snap) := fun e _ => by
    have hh₀ := e.hosted.choose_spec
    rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩm⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩm⟩
    · cases h_e : e.hosted.choose with
      | localHole y C₂ =>
        rw [h_e] at hh₀
        by_cases hyx : y = x₀
        · subst hyx; simp only [SymHole.read?, hx₀, hr_eq] at hh₀
          obtain ⟨C', hC'⟩ := plug_extract?_loanShr_of_not_in hnoShr_v h.ctx C₂ (.symB σ ty) hns_ctx hh₀
          exact ⟨.localHole y C', by
            rw [show (SymHole.localHole y C').read? Ω' = (SymHole.localHole y C').read? Ω_mid from rfl, hΩm]
            simp [SymHole.read?, SymState.getLocal?_setLocal_self, hC']⟩
        · exact ⟨.localHole y C₂, by
            rw [show (SymHole.localHole y C₂).read? Ω' = (SymHole.localHole y C₂).read? Ω_mid from rfl, hΩm]
            simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hh₀⟩
      | anonHole u' C₂ =>
        rw [h_e] at hh₀
        exact ⟨.anonHole u' C₂, by
          rw [show (SymHole.anonHole u' C₂).read? Ω' = (SymHole.anonHole u' C₂).read? Ω_mid from rfl, hΩm]
          exact hh₀⟩
    · cases h_e : e.hosted.choose with
      | localHole y C₂ =>
        rw [h_e] at hh₀
        exact ⟨.localHole y C₂, by
          rw [show (SymHole.localHole y C₂).read? Ω' = (SymHole.localHole y C₂).read? Ω_mid from rfl, hΩm]
          exact hh₀⟩
      | anonHole u' C₂ =>
        rw [h_e] at hh₀
        by_cases huu : u' = u₀
        · subst huu; simp only [SymHole.read?, hu₀, hr_eq] at hh₀
          obtain ⟨C', hC'⟩ := plug_extract?_loanShr_of_not_in hnoShr_v h.ctx C₂ (.symB σ ty) hns_ctx hh₀
          exact ⟨.anonHole u' C', by
            rw [show (SymHole.anonHole u' C').read? Ω' = (SymHole.anonHole u' C').read? Ω_mid from rfl, hΩm]
            simp [SymHole.read?, SymState.getAnon?_setAnon_self, hC']⟩
        · exact ⟨.anonHole u' C₂, by
            rw [show (SymHole.anonHole u' C₂).read? Ω' = (SymHole.anonHole u' C₂).read? Ω_mid from rfl, hΩm]
            simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hh₀⟩
  have hv_bshr : ∀ ℓ, symValContainsBorrowShrLeaf ℓ v → SymStateContainsBorrowShr Ω' ℓ := fun ℓ hv =>
    let ⟨B₀, hB₀, e₀, he₀, hm⟩ := (toAbs_counts_implies htoAbs).1 ℓ hv
    Or.inr (Or.inr ⟨A_new, by simp [Ω', SymState.pushAbs], e₀, List.mem_append_left _ (List.mem_flatMap.mpr ⟨B₀, hB₀, he₀⟩), hm⟩)
  have hbshr_bwd : ∀ ℓ, SymStateContainsBorrowShr Ω ℓ → SymStateContainsBorrowShr Ω' ℓ := fun ℓ hb => by
    rcases hb with ⟨y, w, hy, hbw⟩ | ⟨u', w, hu', hbw⟩ | ⟨B, hB, e₀, he₀, hBb⟩
    · rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩm⟩ | ⟨_, _, _, _, _, hΩm⟩
      · by_cases hyx : y = x₀
        · subst hyx; simp only [hx₀, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          exact (plug_symValContainsBorrowShrLeaf_split (.symB σ ty) h.ctx (hr_eq ▸ hbw)).elim (hv_bshr ℓ)
            fun h' => Or.inl ⟨y, _, by
              rw [show Ω'.getLocal? y = Ω_mid.getLocal? y from rfl, hΩm]
              exact SymState.getLocal?_setLocal_self Ω y _, h'⟩
        · exact Or.inl ⟨y, w, by
            rw [show Ω'.getLocal? y = Ω_mid.getLocal? y from rfl, hΩm, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)]
            exact hy, hbw⟩
      · exact Or.inl ⟨y, w, by rw [show Ω'.getLocal? y = Ω_mid.getLocal? y from rfl, hΩm]; exact hy, hbw⟩
    · rcases cntWrite?_root_replace hread hwrite with ⟨_, _, _, _, _, hΩm⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩm⟩
      · exact Or.inr (Or.inl ⟨u', w, by rw [show Ω'.getAnon? u' = Ω_mid.getAnon? u' from rfl, hΩm]; exact hu', hbw⟩)
      · by_cases huu : u' = u₀
        · subst huu; simp only [hu₀, Option.some.injEq] at hu'; subst hu'
          exact (plug_symValContainsBorrowShrLeaf_split (.symB σ ty) h.ctx (hr_eq ▸ hbw)).elim (hv_bshr ℓ)
            fun h' => Or.inr (Or.inl ⟨u', _, by
              rw [show Ω'.getAnon? u' = Ω_mid.getAnon? u' from rfl, hΩm]
              exact SymState.getAnon?_setAnon_self Ω u' _, h'⟩)
        · exact Or.inr (Or.inl ⟨u', w, by
            rw [show Ω'.getAnon? u' = Ω_mid.getAnon? u' from rfl, hΩm, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)]
            exact hu', hbw⟩)
    · exact Or.inr (Or.inr ⟨B, by simp [Ω', SymState.pushAbs, habs_mid, hB], e₀, he₀, hBb⟩)
  have hsb_plug_split : ∀ (o' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan)
      (C_i : SymValCtx), C_i.insideLoanShr = false → (C_i.plug v).containsSymB σ = false →
      valSymBShrFracSum o' Γ_symB' L' ℓ_p (C_i.plug (.symB σ ty)) =
        valSymBShrFracSum o' wit.Γ_symB L' ℓ_p (C_i.plug v) + valShrFracSum o' L' F_hole.half ℓ_p v :=
    fun o' L' ℓ_p C_i hns_i hnc_v => by
      have h2 := plug_valSymBShrFracSum_add_comm (ownsSnap := o') (Γ_symB := Γ_symB') (L := L') (ℓ_phys := ℓ_p)
        (w₁ := .symB σ ty) (w₂ := v) C_i hns_i
      rw [symValHasNoSymB_valSymBShrFracSum_zero o' Γ_symB' L' ℓ_p v hnoSymB, Rat.add_zero,
          valSymBShrFracSum_insert_eq_of_not_containsSymB o' wit.Γ_symB σ e_new L' ℓ_p (C_i.plug v) hnc_v] at h2
      have hsb_new : valSymBShrFracSum o' Γ_symB' L' ℓ_p (.symB σ ty) = valShrFracSum o' L' F_hole.half ℓ_p v := by
        rw [valSymBShrFracSum.eq_def]; dsimp only [Γ_symB']
        rw [SymBValEnv.get?_insert_self]; dsimp only [e_new]; rw [SymBInnerSnap.shrFracSum_none, Rat.add_zero]
      rw [hsb_new] at h2; exact h2
  have hv_pos_shadow : ∀ e : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω wit.F_loc wit.F_anon wit.F_abs wit.complSyms,
      0 < valShrFracSum wit.S.ownsSnapFn wit.L F_hole.half e.ℓ_phys v →
      SymStateContainsBorrowShr Ω' e.ℓ_root := fun e hpos => by
    obtain ⟨ℓ_v, hLv, hleaf_v, hpos_id⟩ :=
      valShrFracSum_pos_exists_leaf F_hole.half v hnoLoans (hasResBorrow_false_of_noBorrowRes v hnoRes_v) hpos
    by_cases heq_v : ℓ_v = e.ℓ_root
    · exact hv_bshr e.ℓ_root (heq_v ▸ hleaf_v)
    · rcases e.hshadow.2.1 ℓ_v heq_v hLv with hz | hb0
      · exfalso
        let o₀ : LLBC.Loan → Bool := fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)
        have htot : 0 < stateShrFracSumSym o₀ sc.env.krate Ω' Γ_symB' wit.F_loc wit.F_anon F_abs' ℓ_v wit.complSyms := by
          unfold stateShrFracSumSym stateShrFracSumPhys
          let fl : LocalId × LocalSlot → Rat := fun p => match p.2 with
            | .dead _ => 0 | .live w => valShrFracSum o₀ id (wit.F_loc p.1) ℓ_v w + valSymBShrFracSum o₀ Γ_symB' id ℓ_v w
          let fa : LLBC.Unnamed × SymVal → Rat := fun p =>
            valShrFracSum o₀ id (wit.F_anon p.1) ℓ_v p.2 + valSymBShrFracSum o₀ Γ_symB' id ℓ_v p.2
          have hnn_loc : ∀ xs : List (LocalId × LocalSlot), 0 ≤ (xs.map fl).sum :=
            fun xs => os_rat_sum_nonneg _ _ fun p _ => by
              dsimp only [fl]; cases p.2 with | dead _ => exact Rat.le_refl | live w => exact Rat.add_nonneg (valShrFracSum_nonneg o₀ id ℓ_v _ w) (valSymBShrFracSum_nonneg o₀ Γ_symB' id ℓ_v w)
          have hnn_an : ∀ xs : List (LLBC.Unnamed × SymVal), 0 ≤ (xs.map fa).sum :=
            fun xs => os_rat_sum_nonneg _ _ fun p _ => Rat.add_nonneg (valShrFracSum_nonneg o₀ id ℓ_v _ p.2) (valSymBShrFracSum_nonneg o₀ Γ_symB' id ℓ_v p.2)
          have hnn_abs : 0 ≤ (Ω'.abs.map fun B => absEntriesShrFracSum o₀ id B.entries (F_abs' B.id) ℓ_v +
              absProjBorrowsShrFracSum sc.env.krate Γ_symB' id ℓ_v B.entries +
              absEntriesSymBShrFracSum o₀ Γ_symB' id B.entries (F_abs' B.id) ℓ_v).sum :=
            os_rat_sum_nonneg _ _ fun B _ => Rat.add_nonneg (Rat.add_nonneg (absEntriesShrFracSum_nonneg o₀ id ℓ_v _ _)
              (os_rat_sum_nonneg _ _ fun en _ => by
                cases en with
                | projBorrows _ _ _ => dsimp only; split; { exact Rat.add_nonneg (typedValShrFracSum_nonneg _ id _ _ _ _ _) (symBInnerFracSum_nonneg _ id _ _ _) }; { exact Rat.le_refl }
                | _ => exact Rat.le_refl))
              (absEntriesSymBShrFracSum_nonneg o₀ Γ_symB' id ℓ_v _ _)
          have hnn_comp : 0 ≤ complSymsShrFracSum sc.env.krate Γ_symB' id ℓ_v wit.complSyms :=
            os_rat_sum_nonneg _ _ fun _ _ => by split; { exact Rat.add_nonneg (typedValShrFracSum_nonneg _ id _ _ _ _ _) (symBInnerFracSum_nonneg _ id _ _ _) }; { exact Rat.le_refl }
          rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩm⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩm⟩
          · have hloc_Ω' : Ω'.locals = Ω.locals.insert x₀ (.live (h.ctx.plug (.symB σ ty))) := by
              dsimp only [Ω', SymState.pushAbs]; rw [hΩm]; rfl
            have han_Ω' : Ω'.anons = Ω.anons := by dsimp only [Ω', SymState.pushAbs]; rw [hΩm]; rfl
            rw [hloc_Ω', han_Ω']
            change 0 < ((Ω.locals.insert x₀ (.live (h.ctx.plug (.symB σ ty)))).toList.map fl).sum + (Ω.anons.toList.map fa).sum + _ + _
            rw [os_rat_perm_sum_eq ((toAbs_extTreeMap_insert_some_perm Ω.locals (k := x₀) (.live (h.ctx.plug (.symB σ ty)))).map fl)]
            have h1 := hsb_plug_split o₀ id ℓ_v h.ctx hns_ctx (hr_eq ▸ hσB_not_loc x₀ v_root hx₀)
            have h2 := valShrFracSum_nonneg o₀ id ℓ_v (wit.F_loc x₀) (h.ctx.plug (.symB σ ty))
            have h3 := valSymBShrFracSum_nonneg o₀ wit.Γ_symB id ℓ_v (h.ctx.plug v)
            have h4 := hnn_loc (Ω.locals.erase x₀).toList
            have h5 := hnn_an Ω.anons.toList
            simp only [List.map_cons, List.sum_cons, fl, h1]; grind
          · have hloc_Ω' : Ω'.locals = Ω.locals := by dsimp only [Ω', SymState.pushAbs]; rw [hΩm]; rfl
            have han_Ω' : Ω'.anons = (Ω.eraseAnon u₀).anons.insert u₀ (h.ctx.plug (.symB σ ty)) := by
              dsimp only [Ω', SymState.pushAbs]; rw [hΩm, ← eraseAnon_setAnon_eq Ω u₀ _]; rfl
            rw [hloc_Ω', han_Ω']
            change 0 < (Ω.locals.toList.map fl).sum + (((Ω.eraseAnon u₀).anons.insert u₀ (h.ctx.plug (.symB σ ty))).toList.map fa).sum + _ + _
            rw [os_rat_perm_sum_eq ((toAbs_extTreeMap_insert_none_perm (Ω.eraseAnon u₀).anons (h.ctx.plug (.symB σ ty)) (SymState.getAnon?_eraseAnon_self Ω u₀)).map fa)]
            have h1 := hsb_plug_split o₀ id ℓ_v h.ctx hns_ctx (hr_eq ▸ hσB_not_anon u₀ v_root hu₀)
            have h2 := valShrFracSum_nonneg o₀ id ℓ_v (wit.F_anon u₀) (h.ctx.plug (.symB σ ty))
            have h3 := valSymBShrFracSum_nonneg o₀ wit.Γ_symB id ℓ_v (h.ctx.plug v)
            have h4 := hnn_loc Ω.locals.toList
            have h5 := hnn_an (Ω.eraseAnon u₀).anons.toList
            simp only [List.map_cons, List.sum_cons, fa, h1]; grind
        unfold stateShrFracSumSym at hz htot
        rw [hsum_gen o₀ id ℓ_v, hz] at htot; exact absurd htot (by decide)
      · exact hbshr_bwd e.ℓ_root hb0
  let tr_led : ∀ e ∈ wit.ledger.entries, LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ Γ_symB' wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms :=
    fun e he =>
      have hsn_nσB : e.snap.containsSymB σ = false := Bool.eq_false_iff.mpr fun hc =>
        symHole_read?_containsSym_fresh hfreshSym (t := .symHole e.hosted.choose) e.hosted.choose_spec
          (by simpa [SymVal.containsSym] using toAbs_containsSym_of_containsSymB hc) rfl rfl
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy, place := e.place, ℓ_phys := e.ℓ_phys
        pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
        hosted := hhosted_fwd e he, hL := e.hL, hS := e.hS
        hsum := by rw [hsum_gen wit.S.ownsSnapFn wit.L e.ℓ_phys]; exact e.hsum
        hshadow := by
          rcases e.hshadow with ⟨⟨hs1, hs2, hs3, hs4⟩, ⟨ha1, ha2⟩⟩
          refine ⟨⟨fun y w' hy => ?_, fun u' w' hu' => ?_, fun B hB => ?_, ?_⟩,
            ⟨fun ℓ_v hne hLv => by
               unfold stateShrFracSumSym
               rw [hsum_gen (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id ℓ_v]
               exact (ha1 ℓ_v hne hLv).imp_right (hbshr_bwd e.ℓ_root),
             fun ℓ_v hne hLv => by
               rw [hres_sum_eq (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id ℓ_v]
               exact ha2 ℓ_v hne hLv⟩⟩
          · rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩm⟩ | ⟨_, _, _, _, _, hΩm⟩
            · rw [show Ω'.getLocal? y = Ω_mid.getLocal? y from rfl, hΩm] at hy
              by_cases hyx : y = x₀
              · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
                rw [hsb_plug_split wit.S.ownsSnapFn wit.L e.ℓ_phys h.ctx hns_ctx (hr_eq ▸ hσB_not_loc y v_root hx₀), ← hr_eq]
                rcases hs1 y v_root hx₀ with hz1 | hb1
                · by_cases hpos : 0 < valShrFracSum wit.S.ownsSnapFn wit.L F_hole.half e.ℓ_phys v
                  · exact Or.inr (hv_pos_shadow e hpos)
                  · have hz2 : valShrFracSum wit.S.ownsSnapFn wit.L F_hole.half e.ℓ_phys v = 0 := by
                      have := valShrFracSum_nonneg wit.S.ownsSnapFn wit.L e.ℓ_phys F_hole.half v; grind
                    exact Or.inl (by rw [hz1, hz2]; simp)
                · exact Or.inr (hbshr_bwd e.ℓ_root hb1)
              · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy
                dsimp only [Γ_symB']
                rw [valSymBShrFracSum_insert_eq_of_not_containsSymB _ _ _ _ _ _ _ (hσB_not_loc y w' hy)]
                exact (hs1 y w' hy).imp_right (hbshr_bwd e.ℓ_root)
            · rw [show Ω'.getLocal? y = Ω_mid.getLocal? y from rfl, hΩm] at hy
              dsimp only [Γ_symB']
              rw [valSymBShrFracSum_insert_eq_of_not_containsSymB _ _ _ _ _ _ _ (hσB_not_loc y w' hy)]
              exact (hs1 y w' hy).imp_right (hbshr_bwd e.ℓ_root)
          · rcases cntWrite?_root_replace hread hwrite with ⟨_, _, _, _, _, hΩm⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩm⟩
            · rw [show Ω'.getAnon? u' = Ω_mid.getAnon? u' from rfl, hΩm] at hu'
              dsimp only [Γ_symB']
              rw [valSymBShrFracSum_insert_eq_of_not_containsSymB _ _ _ _ _ _ _ (hσB_not_anon u' w' hu')]
              exact (hs2 u' w' hu').imp_right (hbshr_bwd e.ℓ_root)
            · rw [show Ω'.getAnon? u' = Ω_mid.getAnon? u' from rfl, hΩm] at hu'
              by_cases huu : u' = u₀
              · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
                rw [hsb_plug_split wit.S.ownsSnapFn wit.L e.ℓ_phys h.ctx hns_ctx (hr_eq ▸ hσB_not_anon u' v_root hu₀), ← hr_eq]
                rcases hs2 u' v_root hu₀ with hz1 | hb1
                · by_cases hpos : 0 < valShrFracSum wit.S.ownsSnapFn wit.L F_hole.half e.ℓ_phys v
                  · exact Or.inr (hv_pos_shadow e hpos)
                  · have hz2 : valShrFracSum wit.S.ownsSnapFn wit.L F_hole.half e.ℓ_phys v = 0 := by
                      have := valShrFracSum_nonneg wit.S.ownsSnapFn wit.L e.ℓ_phys F_hole.half v; grind
                    exact Or.inl (by rw [hz1, hz2]; simp)
                · exact Or.inr (hbshr_bwd e.ℓ_root hb1)
              · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'
                dsimp only [Γ_symB']
                rw [valSymBShrFracSum_insert_eq_of_not_containsSymB _ _ _ _ _ _ _ (hσB_not_anon u' w' hu')]
                exact (hs2 u' w' hu').imp_right (hbshr_bwd e.ℓ_root)
          · simp only [Ω', SymState.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
            rcases hB with hB₀ | rfl
            · rw [(hF_abs_old B hB₀).1]
              have hpr := absProj_absSymB_eq_of_not_containsSymB sc.env.krate wit.S.ownsSnapFn wit.Γ_symB σ e_new wit.L e.ℓ_phys B (wit.F_abs B.id) (hσB_not_abs B hB₀)
              rw [hpr.1, hpr.2]; exact (hs3 B hB₀).imp_right (hbshr_bwd e.ℓ_root)
            · left
              have hF_aid : F_abs' A_new.id = fs_as ++ fs_proj := by simp [F_abs', A_new, fs_new]
              rw [hF_aid]; dsimp only [A_new]
              have hp1 : absProjBorrowsShrFracSum sc.env.krate Γ_symB' wit.L e.ℓ_phys (As.flatMap RegionAbs.entries ++ ty.projRegions.map fun r => .projLoans σ ty [r]) = 0 := by
                rw [sc.henv_krate]; unfold absProjBorrowsShrFracSum
                rw [List.map_append, List.sum_append]
                have h1 := (symVal_hasNoSymB_absEntries_zero wit.S.ownsSnapFn Γ_symB' wit.L e.ℓ_phys htoAbs hnoSymB).1
                unfold absProjBorrowsShrFracSum at h1; rw [h1, Rat.zero_add]
                refine os_rat_sum_eq_zero _ _ fun x hx => ?_
                rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
              have hp2 : absEntriesSymBShrFracSum wit.S.ownsSnapFn Γ_symB' wit.L (As.flatMap RegionAbs.entries ++ ty.projRegions.map fun r => .projLoans σ ty [r]) (fs_as ++ fs_proj) e.ℓ_phys = 0 := by
                unfold absEntriesSymBShrFracSum; rw [List.zip_append hlen_as, List.map_append, List.sum_append]
                have h1 := (symVal_hasNoSymB_absEntries_zero wit.S.ownsSnapFn Γ_symB' wit.L e.ℓ_phys htoAbs hnoSymB).2 fs_as
                unfold absEntriesSymBShrFracSum at h1; rw [h1, Rat.zero_add]
                exact projLoans_zip_replicate_none_sum_zero wit.S.ownsSnapFn Γ_symB' wit.L e.ℓ_phys σ ty ty.projRegions
              rw [hp1, hp2]; simp
          · rw [complSymsShrFracSum_insert_fresh sc.env.krate wit.Γ_symB σ e_new wit.L e.ℓ_phys hnot_comp]
            exact hs4.imp_right (hbshr_bwd e.ℓ_root)
        unshareWand := e.unshareWand
        ownSnapToFrac := fun v' => (e.ownSnapToFrac v').trans
          (OwnValLoanFrac_congr_ctx sc.env γt (fun _ _ => rfl) (fun _ _ => rfl)
            (fun s hs => (SymBValEnv.get?_insert_ne _ (fun heq => by subst heq; rw [hsn_nσB] at hs; cases hs) e_new).symm)
            (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
            (fun _ _ => rfl) (fun _ _ => rfl)).1 }
  obtain ⟨ledger', hLed', hled_ent⟩ := valToSym_transport_localLedger wit.ledger tr_led (fun _ _ => rfl) (fun _ _ => rfl)
    (fun ℓ ⟨h', sn, hh'⟩ => by
      have hh_m : h'.read? Ω_mid = some (.loanShr ℓ sn) := by cases h' <;> exact hh'
      exact hpres_loans_mid.2.1 ℓ ⟨h', sn, hh_m⟩)
  obtain ⟨absLedger', hAbsLed', habs_ent⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := Γ_symB') (S₂ := wit.S) (Ω₂ := Ω')
    (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := F_abs') (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms)
    (fun ℓ ⟨B, hB, sn, hsn⟩ => by
      simp only [Ω', SymState.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB₀ | rfl
      · exact ⟨B, hB₀, sn, hsn⟩
      · exfalso; have h0 := hnoShr_Anew (.loanShr ℓ sn) hsn ℓ; simp [AbsProjEntry.containsLoanShr] at h0)
    (fun e _ => e.hL) (fun e _ => e.hS)
    (fun e _ _ => let ⟨B, hB, h1, h2⟩ := e.hosted; ⟨B, by simp [Ω', SymState.pushAbs, habs_mid, hB], h1, h2⟩)
    (fun e _ _ _ _ _ q hq => by rw [wit.shrReqsNil e.aid] at hq; simp [shrReqsLookup] at hq)
    (fun e _ => by
      unfold stateShrFracSumSym
      rw [hsum_gen (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id e.ℓ_root])
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => by simpa [SymState.crateStaticView, SymState.getStaticLoan?, hstatic_eq] using wit.statRes.inView x hx
      covers := fun ℓ τ hst => wit.statRes.covers ℓ τ (by simpa [SymState.crateStaticView, SymState.getStaticLoan?, hstatic_eq] using hst) }
  obtain ⟨dynStatRes', hDyn'⟩ := wit.dynStatRes.transport_congr
    (S₂ := wit.S) (L₂ := wit.L) (vals₂ := env'.vals) (Ω₂ := Ω')
    (fun _ _ hst _ => by simpa [SymState.getStaticLoan?, hstatic_eq] using hst)
    (fun _ _ _ => rfl) (fun _ d _ => d.hpin)
    (fun p d _ => by dsimp only [env', SymExecEnv.insertBack, SymExecEnv.insertVal]; exact d.hstat)
    (fun ℓ τ₁ τ₂ h1 h2 => wit.dynStatRes.statUniq ℓ τ₁ τ₂ h1 h2)
  ihave Hled_n := hLed' $$ Hled
  ihave Habs_n := hAbsLed' $$ HabsLed
  ihave Hstat_n := (show wit.statRes.inv ⊢@{IProp GF} statRes'.inv from .rfl) $$ Hstat
  ihave Hdyn_n := hDyn' $$ Hdyn
  ihave Hcomp' := (ComplSymsTokBag_insert_fresh sc.env.krate wit.L wit.Γ_symB σ e_new wit.S γt hnot_comp) $$ Hcomp
  -- `SymBLeafCoherent` & `SymEnvCoherence`
  obtain ⟨hsub_symB_ne, hsbLeaf', hcoh'⟩ :=
    valToSymB_symEnvCoherence_step sc (aid := aid) (regions := regions)
      wit.L wit.Γ wit.Γ_symB wit.S wit.vals_symB wit.extShrLoans a_l1 e_new ⟨rfl, rfl, rfl⟩
      hread hnotInShr hnoSymB hnoShr_v hnoMut_v hfreshSym htoAbs hwrite ha_ev hfr_sb hfind_pres hsbLeaf hcoh
  -- `ExtRootLoanMapInj`, `CharonWireCoherent`, `AllShrRefLoansPinned`, sidecars, & 20-conjunct assembly
  have hsubNonStat : ∀ ℓ,
      (SymHoleHostedLoanShr Ω' ℓ ∨ SymHoleHostedLoanMut Ω' ℓ ∨ ExtMutInState sc.ext Ω' ℓ) →
      (SymHoleHostedLoanShr Ω ℓ ∨ SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState sc.ext Ω ℓ) := fun ℓ hns => by
    rcases hns with ⟨h', sn, hh'⟩ | ⟨h', t, hh'⟩ | ⟨hext, hbm⟩
    · exact Or.inl (hpres_loans_mid.2.1 ℓ ⟨h', sn, by cases h' <;> exact hh'⟩)
    · exact Or.inr (Or.inl (hpres_loans_mid.2.2.1 ℓ ⟨h', t, by cases h' <;> exact hh'⟩))
    · refine Or.inr (Or.inr ⟨hext, ?_⟩)
      rcases hbm with ⟨y, w', hy, hb⟩ | ⟨u', w', hu', hb⟩ | ⟨B, hB, hBb⟩
      · exact write?_containsBorrowMut_rev hread hwrite (fun ℓ' => (hno_symB_leaf ℓ').2.2.2.2.2) ℓ (Or.inl ⟨y, w', hy, hb⟩)
      · exact write?_containsBorrowMut_rev hread hwrite (fun ℓ' => (hno_symB_leaf ℓ').2.2.2.2.2) ℓ (Or.inr (Or.inl ⟨u', w', hu', hb⟩))
      · simp only [Ω', SymState.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB₀ | rfl
        · exact Or.inr (Or.inr ⟨B, hB₀, hBb⟩)
        · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hBb
          rcases List.mem_append.mp he with h1 | h2
          · obtain ⟨B₀, hB₀, hmB⟩ := List.mem_flatMap.mp h1
            have hv_bm : v.containsBorrowMut ℓ = true := (mem_mutBorrowsInVal_iff ℓ v).mp (List.count_pos_iff.mp (by
              rw [← (ToAbs.counts htoAbs).2.1 ℓ]
              exact List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨B₀, hB₀, (mem_mutBorrowsInAbs_iff ℓ B₀).mpr (List.any_eq_true.mpr ⟨e, hmB, hce⟩)⟩)))
            cases h with
            | localHole x₀ C₀ =>
              simp only [SymHole.read?] at hread; cases hx₀ : Ω.getLocal? x₀ <;> simp [hx₀] at hread
              rename_i sl₀; cases sl₀ <;> simp at hread; obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread
              exact Or.inl ⟨x₀, _, hx₀, (mem_mutBorrowsInVal_iff ℓ _).mp ((mem_mutBorrowsInVal_plug C₀ v ℓ).mpr (Or.inr ((mem_mutBorrowsInVal_iff ℓ v).mpr hv_bm)))⟩
            | anonHole u₀ C₀ =>
              simp only [SymHole.read?] at hread; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hread
              obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread
              exact Or.inr (Or.inl ⟨u₀, _, hu₀, (mem_mutBorrowsInVal_iff ℓ _).mp ((mem_mutBorrowsInVal_plug C₀ v ℓ).mpr (Or.inr ((mem_mutBorrowsInVal_iff ℓ v).mpr hv_bm)))⟩)
          · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, rfl⟩; cases hce
  have hsubRoot : ∀ ℓ, IsExtPhysicalRootLoan sc.ext Ω' sc.sglob ℓ → IsExtPhysicalRootLoan sc.ext Ω sc.sglob ℓ := fun ℓ hr => by
    rcases hr with h1 | ⟨eg, heg, rfl, hst⟩ | h3 | h4
    · exact (hsubNonStat ℓ (Or.inl h1)).elim Or.inl (·.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))
    · exact Or.inr (Or.inl ⟨eg, heg, rfl, by simpa [SymState.getStaticLoan?, hstatic_eq] using hst⟩)
    · exact (hsubNonStat ℓ (Or.inr (Or.inl h3))).elim Or.inl (·.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))
    · exact (hsubNonStat ℓ (Or.inr (Or.inr h4))).elim Or.inl (·.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))
  have hinj' : ExtRootLoanMapInj sc.ext Ω' sc.sglob wit.L :=
    hinj.mono (fun _ _ _ hst => by simpa [SymState.getStaticLoan?, hstatic_eq] using hst) hsubRoot hsubNonStat
      (fun ℓ ⟨h', sn, hh'⟩ => hpres_loans_mid.2.1 ℓ ⟨h', sn, by cases h' <;> exact hh'⟩)
      (fun ℓ ⟨B, hB, sn, hsn⟩ => by
        simp only [Ω', SymState.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB₀ | rfl
        · exact ⟨B, hB₀, sn, hsn⟩
        · exfalso; have h0 := hnoShr_Anew (.loanShr ℓ sn) hsn ℓ; simp [AbsProjEntry.containsLoanShr] at h0)
  have hno_lm_Anew : ∀ ℓ₁ ty₁, .loanMut ℓ₁ ty₁ ∉ A_new.entries := fun ℓ₁ ty₁ hm => by
    rcases List.mem_append.mp hm with h1 | h2
    · obtain ⟨B₀, hB₀, hmB⟩ := List.mem_flatMap.mp h1
      exact (toAbs_counts_implies htoAbs).2.2.2 ℓ₁ ty₁ hnoLoans ⟨B₀, hB₀, .loanMut ℓ₁ ty₁, hmB, Or.inl rfl⟩
    · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, hEq⟩; cases hEq
  have hwire' : CharonWireCoherent Ω' env'.innerOrigin wit.ectx :=
    charonWireCoherent_pushAbsList_of_sw (Ω₁ := Ω_mid) (As := [A_new]) (sw := id)
      (CharonWireCoherent_of_abs_eq habs_mid hwire)
      (EdgeResCtxWF_of_abs_eq habs_mid hwf_c)
      (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact hfreshAbs_mid)
      (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; rfl)
      (fun A hA C hC => by simp only [List.mem_singleton] at hA; subst hA; exact hno_child_aid C (habs_mid ▸ hC))
      Function.injective_id
      (fun _ => ⟨by simp, by simp, by simp, by simp⟩)
      (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ _ => rfl)
      (fun A₁ hA₁ ℓ₁ ty₁ he₁ A₂ hA₂ ℓ₂ ty₂ he₂ hio => by
        have h1 : A₁ ∈ Ω.abs := by
          rcases (by simpa [SymState.pushAbsList, SymState.pushAbs] using hA₁ : A₁ ∈ Ω_mid.abs ∨ A₁ = A_new) with h0 | rfl
          · exact habs_mid ▸ h0
          · exact False.elim (hno_lm_Anew ℓ₁ ty₁ he₁)
        have h2 : A₂ ∈ Ω.abs := by
          rcases (by simpa [SymState.pushAbsList, SymState.pushAbs] using hA₂ : A₂ ∈ Ω_mid.abs ∨ A₂ = A_new) with h0 | rfl
          · exact habs_mid ▸ h0
          · exact False.elim (hno_lm_Anew ℓ₂ ty₂ he₂)
        exact hwire.loanMut_origin_ty_compat A₁ h1 ℓ₁ ty₁ he₁ A₂ h2 ℓ₂ ty₂ he₂ hio)
      (fun A hA _ ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hne => by
        simp only [List.mem_singleton] at hA; subst hA
        have he1' : .borrowMut ℓ₁ v₁ ∈ As.flatMap RegionAbs.entries := by
          rcases List.mem_append.mp he₁ with h | h2; exact h; rw [List.mem_map] at h2; rcases h2 with ⟨_, _, hEq⟩; cases hEq
        have he2' : .borrowMut ℓ₂ v₂ ∈ As.flatMap RegionAbs.entries := by
          rcases List.mem_append.mp he₂ with h | h2; exact h; rw [List.mem_map] at h2; rcases h2 with ⟨_, _, hEq⟩; cases hEq
        exact br.hBorrowMutOriginInj ℓ₁ v₁ ty₁ he1' hpt₁ htb₁ ℓ₂ v₂ ty₂ he2' hpt₂ htb₂ hne)
  have hv_pin_in_Ω : ∀ ℓ, (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) →
      (wit.S.get? (wit.L ℓ)).isSome = true := fun ℓ hlr => by
    cases h with
    | localHole x₀ C₀ =>
      simp only [SymHole.read?] at hread; cases hx₀ : Ω.getLocal? x₀ <;> simp [hx₀] at hread
      rename_i sl₀; cases sl₀ <;> simp at hread; obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread
      exact hpin_all.1 x₀ _ hx₀ ℓ (hlr.imp
        (fun hs => (mem_shrLoansInVal_iff ℓ _).mp ((mem_shrLoansInVal_plug C₀ v ℓ).mpr (Or.inr ((mem_shrLoansInVal_iff ℓ v).mpr hs))))
        (fun hr => (mem_shrOrResBorrowsInVal_iff ℓ (C₀.plug v)).mp (by
          rcases (mem_shrOrResBorrowsInVal_iff ℓ v).mpr hr with hs | hrs
          · exact Or.inl ((mem_shrBorrowsInVal_plug C₀ v ℓ).mpr (Or.inr hs))
          · exact Or.inr ((mem_resBorrowsInVal_plug C₀ v ℓ).mpr (Or.inr hrs)))))
    | anonHole u₀ C₀ =>
      simp only [SymHole.read?] at hread; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hread
      obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread
      exact hpin_all.2.1 u₀ _ hu₀ ℓ (hlr.imp
        (fun hs => (mem_shrLoansInVal_iff ℓ _).mp ((mem_shrLoansInVal_plug C₀ v ℓ).mpr (Or.inr ((mem_shrLoansInVal_iff ℓ v).mpr hs))))
        (fun hr => (mem_shrOrResBorrowsInVal_iff ℓ (C₀.plug v)).mp (by
          rcases (mem_shrOrResBorrowsInVal_iff ℓ v).mpr hr with hs | hrs
          · exact Or.inl ((mem_shrBorrowsInVal_plug C₀ v ℓ).mpr (Or.inr hs))
          · exact Or.inr ((mem_resBorrowsInVal_plug C₀ v ℓ).mpr (Or.inr hrs)))))
  have hplug_pin_rev : ∀ (C₀ : SymValCtx) (ℓ : LLBC.Loan),
      ((C₀.plug (.symB σ ty)).containsLoanShr ℓ = true ∨ (C₀.plug (.symB σ ty)).containsBorrowShrRes ℓ = true) →
      ((C₀.plug v).containsLoanShr ℓ = true ∨ (C₀.plug v).containsBorrowShrRes ℓ = true) := fun C₀ ℓ hlr =>
    hlr.imp
      (fun hs => by
        rw [← mem_shrLoansInVal_iff, mem_shrLoansInVal_plug] at hs ⊢
        exact hs.imp id fun h0 => by simp [shrLoansInVal, collectInVal] at h0)
      (fun hr => (mem_shrOrResBorrowsInVal_iff ℓ (C₀.plug v)).mp (by
        rcases (mem_shrOrResBorrowsInVal_iff ℓ (C₀.plug (.symB σ ty))).mpr hr with hs | hrs
        · rw [mem_shrBorrowsInVal_plug] at hs
          exact Or.inl ((mem_shrBorrowsInVal_plug C₀ v ℓ).mpr (hs.imp id fun h0 => by simp [shrBorrowsInVal, collectInVal] at h0))
        · rw [mem_resBorrowsInVal_plug] at hrs
          exact Or.inr ((mem_resBorrowsInVal_plug C₀ v ℓ).mpr (hrs.imp id fun h0 => by simp [resBorrowsInVal, collectInVal] at h0))))
  have hpin_all' : AllShrRefLoansPinned Ω' Γ_symB' wit.S wit.L (ledger'.entries.map (·.snap)) wit.complSyms := by
    refine ⟨?_, ?_, ?_, ?_, fun sn' hsn' ℓ hlr => ?_⟩
    · rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩm⟩ | ⟨_, _, _, _, _, hΩm⟩
      · intro y w' hy ℓ hlr
        rw [show Ω'.getLocal? y = Ω_mid.getLocal? y from rfl, hΩm] at hy
        by_cases hyx : y = x₀
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          exact hpin_all.1 y v_root hx₀ ℓ (hr_eq ▸ hplug_pin_rev h.ctx ℓ hlr)
        · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy
          exact hpin_all.1 y w' hy ℓ hlr
      · intro y w' hy ℓ hlr
        rw [show Ω'.getLocal? y = Ω_mid.getLocal? y from rfl, hΩm] at hy
        exact hpin_all.1 y w' hy ℓ hlr
    · rcases cntWrite?_root_replace hread hwrite with ⟨_, _, _, _, _, hΩm⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩm⟩
      · intro u' w' hu' ℓ hlr
        rw [show Ω'.getAnon? u' = Ω_mid.getAnon? u' from rfl, hΩm] at hu'
        exact hpin_all.2.1 u' w' hu' ℓ hlr
      · intro u' w' hu' ℓ hlr
        rw [show Ω'.getAnon? u' = Ω_mid.getAnon? u' from rfl, hΩm] at hu'
        by_cases huu : u' = u₀
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
          exact hpin_all.2.1 u' v_root hu₀ ℓ (hr_eq ▸ hplug_pin_rev h.ctx ℓ hlr)
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'
          exact hpin_all.2.1 u' w' hu' ℓ hlr
    · intro B hB e he ℓ hlr
      simp only [Ω', SymState.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB₀ | rfl
      · exact hpin_all.2.2.1 B hB₀ e he ℓ hlr
      · rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨B₀, hB₀, hmB⟩ := List.mem_flatMap.mp h1
          exact hv_pin_in_Ω ℓ ((toAbs_counts_implies htoAbs).2.1 ℓ ⟨B₀, hB₀, e, hmB, hlr⟩)
        · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, rfl⟩
          rcases hlr with h0 | h0 <;> cases h0
    · intro σ' e' hc' hg'
      by_cases hne : σ' = σ
      · subst hne; dsimp only [Γ_symB'] at hg'; rw [SymBValEnv.get?_insert_self] at hg'; cases hg'
        exact ⟨fun ℓ hb => hv_pin_in_Ω ℓ (Or.inr hb), fun _ h0 => by simp [e_new] at h0⟩
      · dsimp only [Γ_symB'] at hg'; rw [SymBValEnv.get?_insert_ne _ hne e_new] at hg'
        exact hpin_all.2.2.2.1 σ' e' (hc'.imp (hsub_symB_ne σ' hne) id) hg'
    · rw [List.mem_map] at hsn'; rcases hsn' with ⟨e', he', rfl⟩
      obtain ⟨e, he, rfl⟩ := hled_ent e' he'
      exact hpin_all.2.2.2.2 e.snap (List.mem_map_of_mem he) ℓ hlr
  have huns' : UnsizeReadyInv sc.ctx slotRes' wit.L wit.U Ω' := by
    have hu0 := br.hUnsizeReady wit.slotRes huns
    exact ⟨fun ℓ e₁ e₂ len hact hU => by
      dsimp only [slotRes']; rw [br.slotResExt_ne wit.slotRes (.loan ℓ) (fun _ h => by cases h)]
      exact hu0.1 ℓ e₁ e₂ len hact hU, hu0.2⟩
  have hlocSide' : wit.localShrSide.Covers ledger' (some wit.callShrBag.addrPins) :=
    ⟨fun e' he' => by
      obtain ⟨e, he, rfl⟩ := hled_ent e' he'
      exact hlocSide.lookup he,
     fun s' hs' => hlocSide.mem_addrPins hs'⟩
  have habsSide' : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) :=
    ⟨fun p hp => by
      simp only [List.mem_map] at hp; rcases hp with ⟨e', he', rfl⟩
      obtain ⟨e, he, a1, a2, a3, a4, _⟩ := habs_ent e' he'
      obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide.lookup (List.mem_map_of_mem he)
      exact ⟨s, hs, s1.trans a1.symm, s2.trans a2.symm, s3.trans a3.symm, s4.trans a4.symm⟩,
     fun _ hs _ hq => habsSide.mem_addrPins hs hq⟩
  have hsymBFree' : CallShrWandsBag.symBFreeCoherent Γ_symB' Γ_symB_free' wit.callShrBag :=
    ⟨hsymBFree.1, hsymBFree.2.1, fun s => ⟨fun _ => hsymBFree_eq s, fun x hx => by rw [hsymBFree.1] at hx; cases hx⟩⟩
  have hfAbsFree' : CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' wit.callShrBag :=
    CallShrWandsBag_fAbsFreeCoherent_pushAbsList_p2 (As := [A_new]) hfAbsFree habs_mid
      (fun ℓ hl => (mem_allLoans_iff_containsLoan Ω ℓ).mp (hloans_sub ℓ ((mem_allLoans_iff_containsLoan Ω' ℓ).mpr hl)))
      (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact hfreshAbs)
      hF_abs_old
      (fun A hA => by
        simp only [List.mem_singleton] at hA; subst hA
        exact ⟨by simpa [F_abs', A_new] using hno_park_new,
          by simp [F_abs', F_abs_free', A_new],
          by simpa [F_abs', A_new] using hlen_new.symm⟩)
  have hextPin' := hExtPin hwf wit.L wit.S wit.slotRes slotRes' wit.U wit.edges wit.ectx wit.F_abs fs_new
    wit.shrReqs wit.extShrRetired hlen_new (br.slotResExt_ne wit.slotRes) hextPin
  have hp6_fields :
      (wit.slotResWit.map (br.slotResWitExt wit.slotRes)).isSome = true ∧
      (∀ e' ∈ ledger'.entries, SymTyAppCompat sc.env e'.τ_snap (TyApp.ofPoly sc.env.hκ.toInstCtx e'.polyTy)) ∧
      AbsShrSidecarStateAligned Ω' wit.L wit.Γ Γ_symB' wit.S wit.absShrSide ∧
      CharonEndableFlatMutResolvable sc Ω' ∧
      OpaqueSymBBagCoherent sc Ω' wit.llbcLoc wit.llbcAnon wit.opaqueSymBBag := by
    refine ⟨by simp [Option.isSome_map, hp6.slotResWitSome],
      fun e' he' => by obtain ⟨e, he, rfl⟩ := hled_ent e' he'; exact hp6.ledgerPolyCompat e he,
      fun B hB ℓ sn hsn s hs hsr => ?_,
      fun B hB hce ℓ₀ v₀ ty₀ hm => ?_,
      ?_⟩
    · simp only [Ω', SymState.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB₀ | rfl
      · obtain ⟨h1, hno_sb, htop⟩ := hp6.absShrAligned B hB₀ ℓ sn hsn s hs hsr
        refine ⟨h1, hno_sb, fun ht => ?_⟩
        obtain ⟨c1, c2, c3, c4, c5, _, c7⟩ := htop ht
        exact ⟨c1, c2, c3, c4, c5,
          fun σ' hσ' => by rw [symValHasNoSymB_containsSymB_false sn hno_sb σ'] at hσ'; cases hσ', c7⟩
      · exfalso; have h0 := hnoShr_Anew (.loanShr ℓ sn) hsn ℓ; simp [AbsProjEntry.containsLoanShr] at h0
    · simp only [Ω', SymState.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB₀ | rfl
      · exact hp6.endableFlatMut B hB₀ hce ℓ₀ v₀ ty₀ hm
      · rcases List.mem_append.mp hm with h1 | h2
        · exact br.hEndableFlatMut ℓ₀ v₀ ty₀ h1
        · rw [List.mem_map] at h2; rcases h2 with ⟨_, _, hEq⟩; cases hEq
    · have hop_mid : OpaqueSymBBagCoherent sc Ω_mid wit.llbcLoc wit.llbcAnon wit.opaqueSymBBag :=
        opaqueSymBBagCoherent_of_write_disj hread hwrite
          (fun e _ => symValHasNoSymB_containsSymB_false v hnoSymB e.σ)
          (fun e he => by
            simp only [SymVal.containsSymB, beq_eq_false_iff_ne]
            intro heq; subst heq
            obtain ⟨_, ⟨h₀, hr₀⟩, _⟩ := hp6.opaqueBagCoh.2 e he
            exact symHole_read?_containsSym_fresh hfreshSym (t := .symHole h₀) hr₀ (by simp [SymVal.containsSym]) rfl rfl)
          hp6.opaqueBagCoh
      exact ⟨hop_mid.1, fun e he =>
        let ⟨hid, ⟨h₀, hr₀⟩, hu⟩ := hop_mid.2 e he
        ⟨hid, ⟨h₀, by cases h₀ <;> exact hr₀⟩, fun h' τ' hr' => hu h' τ' (by cases h' <;> exact hr')⟩⟩
  have hbody_step :
      iprop(sc.sglob.inv ∗
        OwnLocalSlots sc.env wit.L wit.Γ Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω' ∗
        OwnAnonSlots sc.env wit.L wit.Γ Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω' ∗
        OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω' ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? (fun _ => []) Ω' env' wit.anonApp? wit.llbcAnon ∗
        BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω' ∗
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ Γ_symB' wit.S γt slotRes' wit.U wit.ectx wit.edges F_abs' Ω' env' ∗
        InterpAbsShrDagEager sc.env wit.L wit.Γ Γ_symB_free' wit.S γt wit.shrReqs F_abs_free' Ω' ∗
        wit.callShrBag.inv ∗
        ledger'.inv ∗ absLedger'.inv ∗ statRes'.inv ∗ dynStatRes'.inv ∗
        ComplSymsTokBag sc.env.krate wit.L Γ_symB' wit.S γt wit.complSyms ∗
        LoanPlaceBounds T wit.loanTy? ∗
        CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx wit.opaqueSymBBag) ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω' env',
        CharonStateInterpBody sc γt γf fr Ω' env' wit' extPin :=
    CharonStateInterpBody_pushAbsList_p2 sc γt γf fr Ω Ω_mid env_exec env' [A_new] wit
      F_abs' F_abs_free' wit.shrReqs wit.shrReqsNil wit.Γ Γ_symB' Γ_symB_free' vals_symB' wit.complSyms
      wit.F_loc wit.F_anon wit.anonTy? wit.anonApp? wit.llbcLoc wit.llbcAnon slotRes' wit.ectx
      (fun _ => []) wit.localShrSide wit.absShrSide wit.callShrBag
      wit.callShrBagRetPinned wit.callShrBagParkedPinned wit.callShrSubpinsPinned
      ledger' absLedger' statRes' dynStatRes' extPin hwf' hcoh' hinj'
      ⟨hwire', hpin_all', huns', hsbLeaf',
        fun e' he' => let ⟨e, he, heq⟩ := hled_ent e' he'; heq ▸ hqret e he,
        hlocSide', habsSide', hsymBFree', hfAbsFree', hextPin'⟩
      (wit.slotResWit.map (br.slotResWitExt wit.slotRes))
      hp6_fields
  ihave ⟨%wit', Hbody'⟩ := hbody_step $$
    [Hsglob Hloc' Han' Hpoly' HanonMut' Hbdp' Hdag' Hshr' Hbag Hled_n Habs_n Hstat_n Hdyn_n Hcomp' Hlb Hret]
  · iframe Hsglob Hloc' Han' Hpoly' HanonMut' Hbdp' Hdag' Hshr' Hbag Hled_n Habs_n Hstat_n Hdyn_n Hcomp' Hlb Hret
  imodintro
  iexists env'
  isplitl [Hpool]; · iexact Hpool
  isplitl [Hbody']
  · iapply (CharonStateInterp_intro wit'); iexact Hbody'
  · iexact Hψ

/-- Full 20-conjunct Phase-2 soundness of `StateRelStepWithEnv.valToSymB` preserving `extPin`
    (`[P1-G2-2]`, `[P1-7]`, `[P1-B159-2,3]`, zero `h.ctx.noSlice = true` premise). -/
theorem CharonStateInterp_valToSymB_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy}
    {aid : AbsId} {regions : List RegionVar} {As : List RegionAbs}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (hread : h.read? Ω = some v) (hnotInBor : h.insideBorrowMut = false)
    (hnotInShr : h.insideLoanShr = false) (hnoLoans : v.hasNoLoans = true)
    (hnoSymB : v.hasNoSymB = true) (hmutPlain : v.mutBorrowPayloadsPlain = true)
    (hcanMove : v.canMove = true) (hbor : ty.hasBorrows = true)
    (hproj : ty.projRegions ≠ []) (hflat : ty.flatMut = true)
    (hno_erased : ty.allRegions.all (· != .erased) = true)
    (hnoErased : regions.all (· != .erased) = true)
    (hty : valMatchesErasedTy krate sc.opaqueAdts v ty = true)
    (hbackedMut : (mutBorrowsInVal v).all Ω.hasLoanMut = true)
    (hfreshSym : Ω.SymFresh σ) (hfreshAbs : Ω.AbsIdFresh aid)
    (htoAbs : ToAbs krate sc.opaqueAdts v As)
    (hwrite : h.write? Ω (.symB σ ty) = some Ω_mid)
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v ty a)
    (hcompat : absListLoanCompat Ω_mid As = true)
    (hbr : ∀ wit : CharonStateWit sc γt Ω env_exec,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
      ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L →
      CharonWireCoherent Ω env_exec.innerOrigin wit.ectx →
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω →
      HiEnvEraseCoherent sc.env sc.ctx sc.bridge →
      MutLoanSlotTyCoherent sc.env wit.L wit.U Ω →
      SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ Ω.allLoans) →
      let A_new : RegionAbs :=
        { id := aid, regions
          entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
      ValToSymBBridge krate sc.opaqueAdts sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.U
        Ω (Ω_mid.pushAbs A_new) sc.sglobSig env_exec σ ty v As)
    (hsub_ty : ∀ wit : CharonStateWit sc γt Ω env_exec, BorHoleTyped sc Ω wit h ty)
    (hbdp : ∀ (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal),
      BoxDerefTargetPreserved llbcLoc llbcLoc llbcAnon llbcAnon Ω Ω_mid)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes slotRes' U edges ectx F_abs fs_new shrReqs extShrRetired,
        let A_new : RegionAbs :=
          { id := aid, regions
            entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
        A_new.entries.length = fs_new.length →
        (∀ k, (∀ r, k ≠ .proj σ r) → slotRes' k = slotRes k) →
        extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
        extPin (Ω_mid.pushAbs A_new) L S slotRes' U edges ectx
          (fun id => if id == aid then fs_new else F_abs id) shrReqs extShrRetired)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    let A_new : RegionAbs :=
      { id := aid, regions
        entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match valOf env_exec with
       | some a => pure ((env_exec.insertVal σ ty a).insertBack aid
           (fun m => pure (valToSymBRelay sc.opaqueAdts sc.ctx σ ty v m)))
       | none => Aeneas.ITree.ub "missing valToSymB value") Ψ -∗
    |={⊤}=> ∃ env', NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr (Ω_mid.pushAbs A_new) env' extPin ∗ Ψ env' := by
  intro A_new
  iintro Hinterp Hpool Hwp
  icases (CharonStateInterp_evacuateComplSym sc γt γf fr Ω env_exec hfreshSym extPin) $$ Hinterp with ⟨%wit₀, %hnot_comp0, Hbody₀⟩
  icases (CharonStateInterpBody_evacuateSyms sc γt γf fr Ω env_exec wit₀ [σ] extPin) $$ Hbody₀ with
    ⟨%wit, %⟨hevac_sb, _, _, _, _, _, _, _, _, _, hcomp_eq, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, Hbody⟩
  icases (valToSymB_peek_body_pure sc γt γf fr Ω env_exec wit extPin) $$ Hbody with
    ⟨%⟨hwf, hcoh, hinj, hwire, huns, hEnv, hmut, hsr⟩, Hbody⟩
  iapply (CharonStateInterp_valToSymB_withExtPin_of_wit sc γt γf fr Ω Ω_mid env_exec valOf
    hread hnotInBor hnotInShr hnoLoans hnoSymB hmutPlain hcanMove hbor hproj hflat hno_erased
    hnoErased hty hbackedMut hfreshSym hfreshAbs htoAbs hwrite hval hcompat wit
    (hcomp_eq ▸ hnot_comp0) (fun σ₀ e₀ hg => hevac_sb σ₀ e₀ hg σ (.head _))
    (hbr wit hwf hcoh hinj hwire huns hEnv hmut hsr) (hsub_ty wit) (hbdp wit.llbcLoc wit.llbcAnon)
    extPin hExtPin TermPost Ψ) $$ Hbody Hpool Hwp

/-- Default-`extPin` corollary of `CharonStateInterp_valToSymB_withExtPin`. -/
theorem CharonStateInterp_valToSymB
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy}
    {aid : AbsId} {regions : List RegionVar} {As : List RegionAbs}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (hread : h.read? Ω = some v) (hnotInBor : h.insideBorrowMut = false)
    (hnotInShr : h.insideLoanShr = false) (hnoLoans : v.hasNoLoans = true)
    (hnoSymB : v.hasNoSymB = true) (hmutPlain : v.mutBorrowPayloadsPlain = true)
    (hcanMove : v.canMove = true) (hbor : ty.hasBorrows = true)
    (hproj : ty.projRegions ≠ []) (hflat : ty.flatMut = true)
    (hno_erased : ty.allRegions.all (· != .erased) = true)
    (hnoErased : regions.all (· != .erased) = true)
    (hty : valMatchesErasedTy krate sc.opaqueAdts v ty = true)
    (hbackedMut : (mutBorrowsInVal v).all Ω.hasLoanMut = true)
    (hfreshSym : Ω.SymFresh σ) (hfreshAbs : Ω.AbsIdFresh aid)
    (htoAbs : ToAbs krate sc.opaqueAdts v As)
    (hwrite : h.write? Ω (.symB σ ty) = some Ω_mid)
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v ty a)
    (hcompat : absListLoanCompat Ω_mid As = true)
    (hbr : ∀ wit : CharonStateWit sc γt Ω env_exec,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
      ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L →
      CharonWireCoherent Ω env_exec.innerOrigin wit.ectx →
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω →
      HiEnvEraseCoherent sc.env sc.ctx sc.bridge →
      MutLoanSlotTyCoherent sc.env wit.L wit.U Ω →
      SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ Ω.allLoans) →
      let A_new : RegionAbs :=
        { id := aid, regions
          entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
      ValToSymBBridge krate sc.opaqueAdts sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.U
        Ω (Ω_mid.pushAbs A_new) sc.sglobSig env_exec σ ty v As)
    (hsub_ty : ∀ wit : CharonStateWit sc γt Ω env_exec, BorHoleTyped sc Ω wit h ty)
    (hbdp : ∀ (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal),
      BoxDerefTargetPreserved llbcLoc llbcLoc llbcAnon llbcAnon Ω Ω_mid)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    let A_new : RegionAbs :=
      { id := aid, regions
        entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
    CharonStateInterp sc γt γf fr Ω env_exec -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match valOf env_exec with
       | some a => pure ((env_exec.insertVal σ ty a).insertBack aid
           (fun m => pure (valToSymBRelay sc.opaqueAdts sc.ctx σ ty v m)))
       | none => Aeneas.ITree.ub "missing valToSymB value") Ψ -∗
    |={⊤}=> ∃ env', NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr (Ω_mid.pushAbs A_new) env' ∗ Ψ env' :=
  CharonStateInterp_valToSymB_withExtPin sc γt γf fr Ω Ω_mid env_exec valOf
    hread hnotInBor hnotInShr hnoLoans hnoSymB hmutPlain hcanMove hbor hproj hflat hno_erased
    hnoErased hty hbackedMut hfreshSym hfreshAbs htoAbs hwrite hval hcompat hbr hsub_ty hbdp
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) TermPost Ψ

/-- Lift `NaPool -∗ wpWith -∗ |={⊤}=> ∃ env', NaPool ∗ CharonStateInterp ∗ Ψ` into uniform `LUpd1`. -/
theorem toAbs_fupd_to_lupd1_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook₁ extHook₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    (xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    (hfupd :
      CharonStateInterp sc γt γf fr Ω env_exec extHook₁ -∗
      NaPool γt (↑unsyncN) -∗
      Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
      |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
        NaPool γt (↑unsyncN) ∗
        CharonStateInterp sc γt γf fr Ω' env' extHook₂ ∗
        Ψ env') :
    CharonStateInterp sc γt γf fr Ω env_exec extHook₁ -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook₂) := by
  unfold LUpd1 LUpd
  iintro Hst Hwp Hframe Hpool
  imod hfupd $$ Hst Hpool Hwp with ⟨%env', Hpool', Hst', Hψ⟩
  imodintro; iframe Hframe Hpool'; iexists env'; iframe Hψ Hst'

/-- Direct `LUpd1` adapter for `CharonStateInterp_valToSymB_withExtPin`. -/
theorem valToSymB_lupd1_of_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy}
    {aid : AbsId} {regions : List RegionVar} {As : List RegionAbs}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (hread : h.read? Ω = some v) (hnotInBor : h.insideBorrowMut = false)
    (hnotInShr : h.insideLoanShr = false) (hnoLoans : v.hasNoLoans = true)
    (hnoSymB : v.hasNoSymB = true) (hmutPlain : v.mutBorrowPayloadsPlain = true)
    (hcanMove : v.canMove = true) (hbor : ty.hasBorrows = true)
    (hproj : ty.projRegions ≠ []) (hflat : ty.flatMut = true)
    (hno_erased : ty.allRegions.all (· != .erased) = true)
    (hnoErased : regions.all (· != .erased) = true)
    (hty : valMatchesErasedTy krate sc.opaqueAdts v ty = true)
    (hbackedMut : (mutBorrowsInVal v).all Ω.hasLoanMut = true)
    (hfreshSym : Ω.SymFresh σ) (hfreshAbs : Ω.AbsIdFresh aid)
    (htoAbs : ToAbs krate sc.opaqueAdts v As)
    (hwrite : h.write? Ω (.symB σ ty) = some Ω_mid)
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v ty a)
    (hcompat : absListLoanCompat Ω_mid As = true)
    (hbr : ∀ wit : CharonStateWit sc γt Ω env_exec,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
      ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L →
      CharonWireCoherent Ω env_exec.innerOrigin wit.ectx →
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω →
      HiEnvEraseCoherent sc.env sc.ctx sc.bridge →
      MutLoanSlotTyCoherent sc.env wit.L wit.U Ω →
      SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ Ω.allLoans) →
      let A_new : RegionAbs :=
        { id := aid, regions
          entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
      ValToSymBBridge krate sc.opaqueAdts sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.U
        Ω (Ω_mid.pushAbs A_new) sc.sglobSig env_exec σ ty v As)
    (hsub_ty : ∀ wit : CharonStateWit sc γt Ω env_exec, BorHoleTyped sc Ω wit h ty)
    (hbdp : ∀ (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal),
      BoxDerefTargetPreserved llbcLoc llbcLoc llbcAnon llbcAnon Ω Ω_mid)
    (hExtPin : StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes slotRes' U edges ectx F_abs fs_new shrReqs extShrRetired,
        let A_new : RegionAbs :=
          { id := aid, regions
            entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
        A_new.entries.length = fs_new.length →
        (∀ k, (∀ r, k ≠ .proj σ r) → slotRes' k = slotRes k) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
        extHook (Ω_mid.pushAbs A_new) L S slotRes' U edges ectx
          (fun id => if id == aid then fs_new else F_abs id) shrReqs extShrRetired)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    let A_new : RegionAbs :=
      { id := aid, regions
        entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match valOf env_exec with
       | some a => pure ((env_exec.insertVal σ ty a).insertBack aid
           (fun m => pure (valToSymBRelay sc.opaqueAdts sc.ctx σ ty v m)))
       | none => Aeneas.ITree.ub "missing valToSymB value") Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env', Ψ env' ∗ CharonStateInterp sc γt γf fr (Ω_mid.pushAbs A_new) env' extHook) := by
  intro A_new
  exact toAbs_fupd_to_lupd1_ext sc extHook extHook γt γf fr Ω (Ω_mid.pushAbs A_new) env_exec TermPost Ψ
    (fun env => match valOf env with
     | some a => pure ((env.insertVal σ ty a).insertBack aid
         (fun m => pure (valToSymBRelay sc.opaqueAdts sc.ctx σ ty v m)))
     | none => Aeneas.ITree.ub "missing valToSymB value")
    (CharonStateInterp_valToSymB_withExtPin sc γt γf fr Ω Ω_mid env_exec valOf
      hread hnotInBor hnotInShr hnoLoans hnoSymB hmutPlain hcanMove hbor hproj hflat hno_erased
      hnoErased hty hbackedMut hfreshSym hfreshAbs htoAbs hwrite hval hcompat hbr hsub_ty hbdp
      extHook hExtPin TermPost Ψ)

end ValToSymBSound

section StateRelSoundToAbsBorCoreCanaries
private noncomputable example := @BorHoleTyped.of_fdHoleMatchesStaticTy
private noncomputable example := @mkValToSymBBridge
private noncomputable example := @CharonStateInterp_valToSymB_withExtPin
private noncomputable example := @valToSymB_lupd1_of_ext
end StateRelSoundToAbsBorCoreCanaries

end Aeneas.IrisWP
