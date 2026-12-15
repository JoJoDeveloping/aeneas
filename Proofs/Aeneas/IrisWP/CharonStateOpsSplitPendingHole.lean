/-
  Phase-2 `finishSplitPending` & Unconditional `splitPending_mutLoanCoherentFin` over Native
  20-Conjunct `CharonStateInterpBody` (`Aeneas.IrisWP.CharonStateOpsSplitPendingHole`, Milestone `M50`).

  Companion module importing `Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingCore`
  (`≤ 2,900` LoC, `0` `sorry`, `0` banned tokens):
  - **Section 1 (`finishSplitPending` & `splitPending_mutLoanCoherentFin`)**:
      Pure invariant preservation (`SymEnvCoherence`, `ExtRootLoanMapInj`, `CharonWireCoherent`,
      `AllShrRefLoansPinned`, `UnsizeReadyInv`, `SymBLeafCoherent`), ledger/reserve updates,
      `splitPending_finishSplitPending`, and unconditional `splitPending_mutLoanCoherentFin`
      (imported by `CharonStateOpsSplitPendingRelay` for `detachMutBorrowHole`, `relaySingle`,
      `relayMulti`, and `splitPendingB3aSupply_of_wf`).
  - **Section 2**: Silent kernel sanity canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `finishSplitPending` & Unconditional `splitPending_mutLoanCoherentFin` -/

section FinishSplitPendingAndCoherent

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem cspi_ovsStripPatterns_eq : ∀ τ : SymTy, ovsStripPatterns τ = ovsStripPatternsCore τ
  | .pattern base _ => by
    rw [ovsStripPatterns, ovsStripPatternsCore]; exact cspi_ovsStripPatterns_eq base
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _
  | .box _ | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _
  | .typeVar _ | .traitType _ _ | .never => rfl

mutual
  /-- Leaf pinning and fraction readiness for `ownValShrOnlyCore ... false ⊢ typedValShrTokBag`. -/
  def cspiValShrTokReady (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (R : List RegionVar)
      (F : BorShrFracMap) (v : SymVal) (τ : SymTy) : Prop :=
    match v with
    | .borrowShr ℓ _ =>
      match ovsStripPatternsCore τ with
      | .ref ρ _ .Shared =>
        R.contains ρ = true → (S.get? (L ℓ)).isSome = true ∧ (F.get? [] ℓ).isSome = true
      | _ => True
    | .box inner =>
      match ovsStripPatternsCore τ with
      | .box innerTy => cspiValShrTokReady krate L S R F.atInner inner innerTy
      | _ => True
    | .tuple fs =>
      match ovsStripPatternsCore τ with
      | .tuple τs => cspiValShrTokReadyList krate L S R F 0 fs τs
      | .adt id rs ts cs trs =>
        match structFieldSymTys? krate id rs ts cs trs with
        | some fTys => cspiValShrTokReadyList krate L S R F 0 fs fTys
        | none => True
      | _ => True
    | .variant tyId vid disc fs =>
      match ovsStripPatternsCore τ with
      | .adt tyId' rs ts cs trs =>
        if tyId == tyId' then
          match enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | some vTys => cspiValShrTokReadyList krate L S R F 0 fs vTys
          | none => True
        else True
      | _ => True
    | .array _ es =>
      match ovsStripPatternsCore τ with
      | .array elemTy' _ => cspiValShrTokReadyList krate L S R F 0 es (List.replicate es.length elemTy')
      | _ => True
    | .slice _ es =>
      match ovsStripPatternsCore τ with
      | .slice elemTy' | .array elemTy' _ =>
        cspiValShrTokReadyList krate L S R F 0 es (List.replicate es.length elemTy')
      | _ => True
    | _ => True
  termination_by (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  def cspiValShrTokReadyList (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (R : List RegionVar)
      (F : BorShrFracMap) (k : Nat) : List SymVal → List SymTy → Prop
    | f :: fs, t :: ts =>
      cspiValShrTokReady krate L S R (F.atIdx k) f t ∧
      cspiValShrTokReadyList krate L S R F (k + 1) fs ts
    | _, _ => True
  termination_by fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  /-- Inner snapshot pinning and fraction readiness for `ownSymBInnerShrOnlyCore ⊢ symBInnerTokBagCore`. -/
  def cspiInnerShrTokReady (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (R : List RegionVar)
      (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy) : Prop :=
    match snap with
    | .none => True
    | .shr v_in F_in sub _ _ _ =>
      match ovsStripPatternsCore τ with
      | .ref _ innerTy .Shared =>
        cspiValShrTokReady krate L S R F_in v_in innerTy ∧
        cspiInnerShrTokReady krate L S R sub v_in innerTy
      | _ => True
    | .fields ss =>
      match v_sym, ovsStripPatternsCore τ with
      | .box inner, .box innerTy =>
        match ss with
        | [s] => cspiInnerShrTokReady krate L S R s inner innerTy
        | _ => True
      | .borrowMut _ inner, .ref _ innerTy .Mut =>
        match ss with
        | [s] => cspiInnerShrTokReady krate L S R s inner innerTy
        | _ => True
      | .tuple fs, .tuple τs =>
        if ss.length == fs.length && fs.length == τs.length then
          cspiInnerShrTokReadyList krate L S R ss fs τs
        else True
      | .tuple fs, .adt id rs ts cs trs =>
        match structFieldSymTys? krate id rs ts cs trs with
        | some fTys =>
          if ss.length == fs.length && fs.length == fTys.length then
            cspiInnerShrTokReadyList krate L S R ss fs fTys
          else True
        | none => True
      | .variant tyId vid disc fs, .adt tyId' rs ts cs trs =>
        if tyId == tyId' then
          match enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | some vTys =>
            if ss.length == fs.length && fs.length == vTys.length then
              cspiInnerShrTokReadyList krate L S R ss fs vTys
            else True
          | none => True
        else True
      | .array _ es, .array elemTy' _ =>
        if ss.length == es.length then
          cspiInnerShrTokReadyList krate L S R ss es (List.replicate es.length elemTy')
        else True
      | .slice _ es, .slice elemTy' | .slice _ es, .array elemTy' _ =>
        if ss.length == es.length then
          cspiInnerShrTokReadyList krate L S R ss es (List.replicate es.length elemTy')
        else True
      | _, _ => True
  termination_by (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  def cspiInnerShrTokReadyList (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (R : List RegionVar) :
      List SymBInnerSnap → List SymVal → List SymTy → Prop
    | s :: ss, f :: fs, t :: ts =>
      cspiInnerShrTokReady krate L S R s f t ∧
      cspiInnerShrTokReadyList krate L S R ss fs ts
    | _, _, _ => True
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  /-- Combined leaf pinning, fraction, and `.symB` readiness for `OwnValShrOnly ⊢ SplitPendingValShrOnly`. -/
  def cspiSplitPendingShrReady (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (F : BorShrFracMap) (v : SymVal) (τ : SymTy) : Prop :=
    match v with
    | .borrowShr ℓ _ =>
      match ovsStripPatternsCore τ with
      | .ref _ _ .Shared => (S.get? (L ℓ)).isSome = true ∧ (F.get? [] ℓ).isSome = true
      | _ => False
    | .symB σ _ =>
      ∃ e : SymBValEntry, Γ_symB.get? σ = some e ∧
        e.origTy = τ ∧
        cspiValShrTokReady krate L S (spEntryAllRegions krate e) e.fracMap e.valSym e.origTy ∧
        cspiInnerShrTokReady krate L S (spEntryAllRegions krate e) e.inner e.valSym e.origTy
    | .box inner =>
      match ovsStripPatternsCore τ with
      | .box innerTy => cspiSplitPendingShrReady krate L Γ_symB S F.atInner inner innerTy
      | _ => False
    | .borrowMut _ inner =>
      match ovsStripPatternsCore τ with
      | .ref _ innerTy .Mut => cspiSplitPendingShrReady krate L Γ_symB S F.atInner inner innerTy
      | _ => False
    | .tuple fs =>
      match ovsStripPatternsCore τ with
      | .tuple τs =>
        fs.length = τs.length ∧ cspiSplitPendingShrReadyList krate L Γ_symB S F 0 fs τs
      | _ => False
    | .array _ fs =>
      match ovsStripPatternsCore τ with
      | .array elemTy _ =>
        cspiSplitPendingShrReadyList krate L Γ_symB S F 0 fs (List.replicate fs.length elemTy)
      | _ => False
    | .slice _ fs =>
      match ovsStripPatternsCore τ with
      | .slice elemTy =>
        cspiSplitPendingShrReadyList krate L Γ_symB S F 0 fs (List.replicate fs.length elemTy)
      | _ => False
    | _ => True
  termination_by (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  def cspiSplitPendingShrReadyList (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (F : BorShrFracMap) (k : Nat) : List SymVal → List SymTy → Prop
    | [], [] => True
    | f :: fs, t :: ts =>
      cspiSplitPendingShrReady krate L Γ_symB S (F.atIdx k) f t ∧
      cspiSplitPendingShrReadyList krate L Γ_symB S F (k + 1) fs ts
    | _, _ => False
  termination_by fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem sp_stateSymBShrFracSum_write_mut_eq
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    {Ω Ω₁ : SymState} {h_bor : SymHole} {ℓ : LLBC.Loan} {v_inner : SymVal} {ty_bot : SymTy}
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner)) (hns : h_bor.insideLoanShr = false)
    (hupd₁ : h_bor.write? Ω (.bot ty_bot) = some Ω₁) (ℓ_p : LLBC.Loan) :
    valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v_inner +
      (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v).sum +
      (Ω₁.anons.toList.map fun p => valSymBShrFracSum ownsSnap Γ_symB L ℓ_p p.2).sum =
    (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v).sum +
      (Ω.anons.toList.map fun p => valSymBShrFracSum ownsSnap Γ_symB L ℓ_p p.2).sum := by
  have heq := sp_valSymBShrFracSum_plug_mut_eq ownsSnap Γ_symB L ℓ_p ℓ v_inner ty_bot h_bor.ctx hns
  rcases cntWrite?_root_replace hbor hupd₁ with ⟨x, _, _, hx, hr, rfl⟩ | ⟨u, _, _, hu, hr, rfl⟩
  · have hs := cb_extTreeMap_insert_sum_eq Ω.locals hx (fun _ s => match s with
      | .dead _ => 0 | .live v => valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v)
    dsimp only [SymState.setLocal] at hs ⊢; rw [hr] at heq; grind
  · have hs := cb_extTreeMap_insert_sum_eq Ω.anons hu (fun _ v => valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v)
    dsimp only [SymState.setAnon] at hs ⊢; rw [hr] at heq; grind

theorem sp_stateShrFracSum_fin_core
    {krate : Crate} (hadt : AdtFieldRegionsClosed krate) (Γ_symB : SymBValEnv)
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    {F_loc F_loc' : LocalId → BorShrFracMap} {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {F_bor : BorShrFracMap}
    {Ω Ω₁ Ω_fin : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {outerEs : List AbsProjEntry} {fs_out : List AbsEntryFrac}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    {ts : List SplitPendingTarget} {complSyms : List SymId}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup) (hF_len : ∀ A ∈ Ω.abs, A.entries.length = (F_abs A.id).length)
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner)) (hns : h_bor.insideLoanShr = false)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hvalid : v_inner.canSplitPendingMut = true) (hOrig : SymBOrigTyOk krate Γ_symB v_inner ty_in)
    (hPlain : ∀ σ, Ω.containsSymB σ → SymBEntryMutPlainOk krate Γ_symB σ)
    (isDag : Bool) (htargets_disj : ts.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hR_ne : ∀ t ∈ ts, .erased ∉ t.R_reg)
    (hok : (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in
      else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in) = true)
    (hve : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1
      else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1) = some outerEs)
    (hpipes_ts : pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
      ∀ p ∈ pipes, ∃ t ∈ ts, p.1 = t.pipeId ∧ p.2.1 = (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2
        else (splitPendingByTy t.R_reg v_inner ty_in).2))
    (hout_len : outerEs.length = fs_out.length) (hp_len : ∀ p ∈ pipes, p.2.1.length = p.2.2.length)
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hpipes_nd : (pipes.map Prod.fst).Nodup) (hpipes_ne : ∀ p ∈ pipes, outerId ≠ p.1)
    (hpipe_ex : ∀ p ∈ pipes, ∃ A_p, Ω.findAbs? p.1 = some A_p)
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 })
    (hF_outer : F_abs' outerId = (F_abs outerId).take idx ++ fs_out ++ (F_abs outerId).drop (idx + 1))
    (hF_pipes : ∀ p ∈ pipes, F_abs' p.1 = F_abs p.1 ++ p.2.2)
    (hF_other : ∀ bid, bid ≠ outerId → (∀ p ∈ pipes, bid ≠ p.1) → F_abs' bid = F_abs bid)
    (ℓ_p : LLBC.Loan)
    (hbor_f : valShrFracSum ownsSnap L F_bor ℓ_p v_inner +
      (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum ownsSnap L (F_loc' p.1) ℓ_p v).sum +
      (Ω₁.anons.toList.map fun p => valShrFracSum ownsSnap L (F_anon' p.1) ℓ_p p.2).sum =
      (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum ownsSnap L (F_loc p.1) ℓ_p v).sum +
      (Ω.anons.toList.map fun p => valShrFracSum ownsSnap L (F_anon p.1) ℓ_p p.2).sum)
    (hsplit_f : valShrFracSum ownsSnap L F_bor ℓ_p v_inner =
      absEntriesShrFracSum ownsSnap L outerEs fs_out ℓ_p +
      (pipes.map fun p => absEntriesShrFracSum ownsSnap L p.2.1 p.2.2 ℓ_p).sum) :
    stateShrFracSumPhys ownsSnap krate Ω_fin Γ_symB L F_loc' F_anon' F_abs' ℓ_p (complSyms ++ spComplSyms v_inner) =
    stateShrFracSumPhys ownsSnap krate Ω Γ_symB L F_loc F_anon F_abs ℓ_p complSyms := by
  have hsymB_loc := sp_stateSymBShrFracSum_write_mut_eq ownsSnap Γ_symB L hbor hns hupd₁ ℓ_p
  have hPlain_vin : ∀ σ τ_s, symValContainsSymBTy σ τ_s v_inner → SymBEntryMutPlainOk krate Γ_symB σ := fun σ τ_s hs => by
    apply hPlain σ
    have hs' := cb_plug_symValContainsSymBTy_sub (C := .hole) (v_old := .borrowMut ℓ v_inner) (.borrowMut hs)
    rcases cntWrite?_root_replace hbor (SymHole.write?_read?_self hbor) with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · exact Or.inl ⟨x, _, hx, symValContainsSymBTy_plug_hole _ _ _ ▸ symValContainsSymB_of_containsSymBTy (symValContainsSymBTy_plug_hole _ _ h_bor.ctx |> fun f => by
        exact cb_plug_symValContainsSymBTy_sub (C := h_bor.ctx) (v_old := .borrowMut ℓ v_inner) (ty_bot := .never) (by
          clear f; induction h_bor.ctx with
          | hole => exact .borrowMut hs
          | box _ ih => exact .box ih
          | borrowMut _ _ ih => exact .borrowMut ih
          | loanShr _ _ ih => exact .loanShr ih
          | tuple _ _ _ ih => exact .tuple (by simp) ih
          | variant _ _ _ _ _ _ ih => exact .variant (by simp) ih
          | array _ _ _ _ ih => exact .array (by simp) ih
          | slice _ _ _ _ ih => exact .slice (by simp) ih))⟩
    · exact Or.inr (Or.inl ⟨u, _, hu, symValContainsSymB_of_containsSymBTy (by
        induction h_bor.ctx with
        | hole => exact .borrowMut hs
        | box _ ih => exact .box ih
        | borrowMut _ _ ih => exact .borrowMut ih
        | loanShr _ _ ih => exact .loanShr ih
        | tuple _ _ _ ih => exact .tuple (by simp) ih
        | variant _ _ _ _ _ _ ih => exact .variant (by simp) ih
        | array _ _ _ _ ih => exact .array (by simp) ih
        | slice _ _ _ _ ih => exact .slice (by simp) ih)⟩)
  have hsb_sp := sp_splitPending_symB_frac_eq krate hadt Γ_symB ownsSnap L isDag ts htargets_disj hR_ne ℓ_p
    v_inner ty_in outerEs hvalid hok hOrig hPlain_vin hve
  have hsp1 := sp_abs_map_sum_split (fun e f => absEntryShrFracVal ownsSnap L ℓ_p e f)
    (fun e => absEntryProjBorrowsShrFrac krate Γ_symB L ℓ_p e)
    (fun _ _ => rfl) (fun _ _ _ => rfl) hnd hF_len hout_len hp_len houter_loan
    hpipes_nd hpipes_ne hpipe_ex hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe hF_outer hF_pipes hF_other
  have hsp2 := sp_abs_map_sum_split (fun e f => absEntrySymBShrFracVal ownsSnap Γ_symB L ℓ_p e f)
    (fun _ => 0) (fun _ _ => rfl) (fun _ _ _ => rfl) hnd hF_len hout_len hp_len houter_loan
    hpipes_nd hpipes_ne hpipe_ex hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe hF_outer hF_pipes hF_other
  have hprops := sp_splitPending_entries_props isDag (ts.flatMap SplitPendingTarget.R_reg)
  have hsb_out0 : absEntriesSymBShrFracSum ownsSnap Γ_symB L outerEs fs_out ℓ_p = 0 :=
    sp_absEntriesSymBShrFracSum_zero_of_no_mutOrShr ownsSnap Γ_symB L ℓ_p outerEs fs_out
      fun e he => ((hprops _ v_inner ty_in).1 hok outerEs hve e he).1
  have hsb_pipes0 : ∀ p ∈ pipes, absEntriesSymBShrFracSum ownsSnap Γ_symB L p.2.1 p.2.2 ℓ_p = 0 := fun p hp => by
    obtain ⟨t, _, _, hpt⟩ := hpipes_ts.2 p hp
    exact sp_absEntriesSymBShrFracSum_zero_of_no_mutOrShr ownsSnap Γ_symB L ℓ_p p.2.1 p.2.2
      fun e he => ((hprops t.R_reg v_inner ty_in).2 e (hpt ▸ he)).1
  have hpipes_proj_eq : (pipes.map fun p => absProjBorrowsShrFracSum krate Γ_symB L ℓ_p p.2.1).sum =
      (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_p
        (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2 else (splitPendingByTy t.R_reg v_inner ty_in).2)).sum := by
    obtain ⟨hm_fst, hmem⟩ := hpipes_ts
    clear hsp1 hsp2 hsb_sp hbor_f hsplit_f hsymB_loc
    induction pipes generalizing ts with
    | nil => cases ts with | nil => rfl | cons _ _ => simp at hm_fst
    | cons p ps ih =>
      cases ts with | nil => simp at hm_fst | cons t ts =>
        simp only [List.map_cons, List.sum_cons, List.cons.injEq] at hm_fst ⊢
        obtain ⟨t₀, ht₀, hp1, hp2⟩ := hmem p (.head _)
        have hnd_t : (ts.map SplitPendingTarget.pipeId).Nodup := by
          have : (p.1 :: ps.map Prod.fst).Nodup := hpipes_nd; rw [hm_fst.1, List.map_cons] at this; exact (List.nodup_cons.mp this).2
        have ht_eq : t₀ = t := by
          rcases List.mem_cons.mp ht₀ with rfl | hm; rfl
          exfalso; have := hpipes_nd; rw [List.map_cons, List.nodup_cons] at this
          exact this.1 (hm_fst.2 ▸ hp1 ▸ List.mem_map_of_mem hm)
        subst ht_eq; rw [hp2]
        have ih' := ih (List.nodup_cons.mp hpipes_nd).2 hm_fst.2 (fun q hq => by
          obtain ⟨u, hu, hu1, hu2⟩ := hmem q (.tail _ hq)
          rcases List.mem_cons.mp hu with rfl | hu'
          · exfalso; have := hpipes_nd; rw [List.map_cons, List.nodup_cons] at this
            exact this.1 (hm_fst.1 ▸ hu1 ▸ List.mem_map_of_mem hq)
          · exact ⟨u, hu', hu1, hu2⟩)
        rw [ih']
  have hsum2 : ∀ {α : Type _} (xs : List α) (f g : α → Rat),
      (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
    intro α xs f g; induction xs with | nil => simp | cons _ _ ih => simp [ih]; grind
  have hadd_p : ∀ xs : List (AbsId × List AbsProjEntry × List AbsEntryFrac),
      (∀ p ∈ xs, absEntriesSymBShrFracSum ownsSnap Γ_symB L p.2.1 p.2.2 ℓ_p = 0) →
      (xs.map fun p => absEntriesSymBShrFracSum ownsSnap Γ_symB L p.2.1 p.2.2 ℓ_p + 0).sum = 0 := by
    intro xs hx; induction xs with | nil => simp | cons p xs ih => simp [hx p (.head _), ih fun q hq => hx q (.tail _ hq)]
  have hloc_d : ∀ (m : Std.ExtTreeMap LocalId LocalSlot compare) (F_l : LocalId → BorShrFracMap),
      (m.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum ownsSnap L (F_l p.1) ℓ_p v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v).sum =
      (m.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum ownsSnap L (F_l p.1) ℓ_p v).sum +
      (m.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v).sum := by
    intro m F_l; induction m.toList with | nil => simp | cons p ps ih => cases p.2 <;> simp [ih] <;> grind
  have habs_fn : ∀ (As : List RegionAbs) (Fa : AbsId → List AbsEntryFrac),
      (As.map fun A => absEntriesShrFracSum ownsSnap L A.entries (Fa A.id) ℓ_p +
        absProjBorrowsShrFracSum krate Γ_symB L ℓ_p A.entries + absEntriesSymBShrFracSum ownsSnap Γ_symB L A.entries (Fa A.id) ℓ_p).sum =
      (As.map fun A => ((A.entries.zip (Fa A.id)).map fun q => absEntryShrFracVal ownsSnap L ℓ_p q.1 q.2).sum +
        (A.entries.map fun e => absEntryProjBorrowsShrFrac krate Γ_symB L ℓ_p e).sum).sum +
      (As.map fun A => ((A.entries.zip (Fa A.id)).map fun q => absEntrySymBShrFracVal ownsSnap Γ_symB L ℓ_p q.1 q.2).sum +
        (A.entries.map fun _ => (0 : Rat)).sum).sum := by
    intro As Fa; rw [← hsum2]; congr 1; apply List.map_congr_left; intro A _
    have h0 : (A.entries.map fun _ => (0 : Rat)).sum = 0 := by induction A.entries with | nil => rfl | cons _ _ ih => simp [ih]
    rw [absEntriesShrFracSum, absProjBorrowsShrFracSum, absEntriesSymBShrFracSum, h0]; grind
  unfold stateShrFracSumPhys
  rw [hloc_fin, han_fin, hloc_d, hloc_d, hsum2, hsum2, sp_complSyms_shrFracSum_app, habs_fn, habs_fn, hsp1, hsp2, hadd_p pipes hsb_pipes0, hpipes_proj_eq]
  have hz0 : (outerEs.map fun _ => (0 : Rat)).sum = 0 := by induction outerEs with | nil => rfl | cons _ _ ih => simp [ih]
  rw [show ((outerEs.zip fs_out).map fun q => absEntrySymBShrFracVal ownsSnap Γ_symB L ℓ_p q.1 q.2).sum + (outerEs.map fun _ => (0 : Rat)).sum = 0 by
    rw [hz0]; exact Rat.add_zero _ |>.trans hsb_out0]
  rw [show (pipes.map fun p => ((p.2.1.zip p.2.2).map fun q => absEntryShrFracVal ownsSnap L ℓ_p q.1 q.2).sum +
      (p.2.1.map fun e => absEntryProjBorrowsShrFrac krate Γ_symB L ℓ_p e).sum).sum =
      (pipes.map fun p => absEntriesShrFracSum ownsSnap L p.2.1 p.2.2 ℓ_p).sum +
      (pipes.map fun p => absProjBorrowsShrFracSum krate Γ_symB L ℓ_p p.2.1).sum from hsum2 pipes _ _]
  rw [hpipes_proj_eq]; dsimp only [absEntriesShrFracSum, absProjBorrowsShrFracSum] at hbor_f hsplit_f hsb_sp hsymB_loc ⊢
  grind

theorem sp_stateResOnlyFracSum_fin
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    {F_loc F_loc' : LocalId → BorShrFracMap} {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {Ω Ω₁ Ω_fin : SymState} {outerId : AbsId} {idx : Nat}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {outerEs : List AbsProjEntry} {fs_out : List AbsEntryFrac}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    {ts : List SplitPendingTarget}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup) (hF_len : ∀ A ∈ Ω.abs, A.entries.length = (F_abs A.id).length)
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons)
    (isDag : Bool) (hok : (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in
      else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in) = true)
    (hve : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1
      else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1) = some outerEs)
    (hpipes_ts : pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
      ∀ p ∈ pipes, ∃ t ∈ ts, p.1 = t.pipeId ∧ p.2.1 = (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2
        else (splitPendingByTy t.R_reg v_inner ty_in).2))
    (hout_len : outerEs.length = fs_out.length) (hp_len : ∀ p ∈ pipes, p.2.1.length = p.2.2.length)
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hpipes_nd : (pipes.map Prod.fst).Nodup) (hpipes_ne : ∀ p ∈ pipes, outerId ≠ p.1)
    (hpipe_ex : ∀ p ∈ pipes, ∃ A_p, Ω.findAbs? p.1 = some A_p)
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 })
    (hF_outer : F_abs' outerId = (F_abs outerId).take idx ++ fs_out ++ (F_abs outerId).drop (idx + 1))
    (hF_pipes : ∀ p ∈ pipes, F_abs' p.1 = F_abs p.1 ++ p.2.2)
    (hF_other : ∀ bid, bid ≠ outerId → (∀ p ∈ pipes, bid ≠ p.1) → F_abs' bid = F_abs bid)
    (ℓ_p : LLBC.Loan)
    (hres_f :
      (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valResFracSum ownsSnap L (F_loc' p.1) ℓ_p v).sum +
      (Ω₁.anons.toList.map fun p => valResFracSum ownsSnap L (F_anon' p.1) ℓ_p p.2).sum =
      (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valResFracSum ownsSnap L (F_loc p.1) ℓ_p v).sum +
      (Ω.anons.toList.map fun p => valResFracSum ownsSnap L (F_anon p.1) ℓ_p p.2).sum) :
    stateResOnlyFracSum ownsSnap Ω_fin L F_loc' F_anon' F_abs' ℓ_p =
    stateResOnlyFracSum ownsSnap Ω L F_loc F_anon F_abs ℓ_p := by
  have hsp := sp_abs_map_sum_split (fun e f => absEntryResFracVal ownsSnap L ℓ_p e f) (fun _ => 0)
    (fun _ _ => rfl) (fun _ _ _ => rfl) hnd hF_len hout_len hp_len houter_loan
    hpipes_nd hpipes_ne hpipe_ex hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe hF_outer hF_pipes hF_other
  have hprops := sp_splitPending_entries_props isDag (ts.flatMap SplitPendingTarget.R_reg)
  have h0_out : absEntriesResFracSum ownsSnap L outerEs fs_out ℓ_p = 0 :=
    sp_absEntriesResFracSum_zero_of_no_mutOrShr ownsSnap L ℓ_p outerEs fs_out
      fun e he => ((hprops _ v_inner ty_in).1 hok outerEs hve e he).1
  have h0_p : (pipes.map fun p => ((p.2.1.zip p.2.2).map fun q => absEntryResFracVal ownsSnap L ℓ_p q.1 q.2).sum + (p.2.1.map fun _ => (0 : Rat)).sum).sum = 0 := by
    clear hsp hres_f
    induction pipes with | nil => simp | cons p ps ih =>
      obtain ⟨t, _, _, hpt⟩ := hpipes_ts.2 p (.head _)
      have hp0 := sp_absEntriesResFracSum_zero_of_no_mutOrShr ownsSnap L ℓ_p p.2.1 p.2.2
        fun e he => ((hprops t.R_reg v_inner ty_in).2 e (hpt ▸ he)).1
      have hz : (p.2.1.map fun _ => (0 : Rat)).sum = 0 := by induction p.2.1 with | nil => rfl | cons _ _ ih' => simp [ih']
      rw [List.map_cons, List.sum_cons, hz, Rat.add_zero, absEntriesResFracSum] at *; rw [hp0]
      simp [ih (fun q hq => hpipes_ts.2 q (.tail _ hq))]
  have hz_out : (outerEs.map fun _ => (0 : Rat)).sum = 0 := by induction outerEs with | nil => rfl | cons _ _ ih => simp [ih]
  unfold stateResOnlyFracSum absEntriesResFracSum at h0_out hsp ⊢
  rw [hloc_fin, han_fin]
  have habs_eq : (Ω_fin.abs.map fun A => ((A.entries.zip (F_abs' A.id)).map fun q => absEntryResFracVal ownsSnap L ℓ_p q.1 q.2).sum).sum =
      (Ω.abs.map fun A => ((A.entries.zip (F_abs A.id)).map fun q => absEntryResFracVal ownsSnap L ℓ_p q.1 q.2).sum).sum := by
    have hz1 : ∀ (xs : List RegionAbs) (F : AbsId → List AbsEntryFrac),
        (xs.map fun A => ((A.entries.zip (F A.id)).map fun q => absEntryResFracVal ownsSnap L ℓ_p q.1 q.2).sum + (A.entries.map fun _ => (0 : Rat)).sum).sum =
        (xs.map fun A => ((A.entries.zip (F A.id)).map fun q => absEntryResFracVal ownsSnap L ℓ_p q.1 q.2).sum).sum := by
      intro xs F; congr 1; apply List.map_congr_left; intro A _
      have hz : (A.entries.map fun _ => (0 : Rat)).sum = 0 := by induction A.entries with | nil => rfl | cons _ _ ih => simp [ih]
      rw [hz, Rat.add_zero]
    rw [← hz1 Ω_fin.abs F_abs', ← hz1 Ω.abs F_abs, hsp, hz_out, h0_out, h0_p]; grind
  rw [habs_eq]; grind

theorem sp_list_mem_find?_id {xs : List RegionAbs} {A : RegionAbs}
    (hnd : (xs.map RegionAbs.id).Nodup) (hA : A ∈ xs) :
    xs.find? (fun B => B.id == A.id) = some A := by
  induction xs with | nil => cases hA | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd; simp only [List.find?_cons]
    rcases List.mem_cons.mp hA with rfl | htl
    · simp
    · have hne : (x.id == A.id) = false := beq_false_of_ne fun he => hnd.1 (he ▸ List.mem_map_of_mem htl)
      simp only [hne]; exact ih hnd.2 htl

private theorem sp_findAbs_id_eq {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (h : Ω.findAbs? aid = some A) : A.id = aid := os_findAbs?_id h

theorem sp_abs_of_fin_mem {Ω Ω_fin : SymState} {outerId : AbsId} {idx : Nat}
    {outerEs : List AbsProjEntry} {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    {A_o : RegionAbs}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup) (hfa_o : Ω.findAbs? outerId = some A_o)
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A', Ω.findAbs? outerId = some A' →
      Ω_fin.findAbs? outerId = some { A' with entries := A'.entries.take idx ++ outerEs ++ A'.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 }) :
    ∀ B ∈ Ω_fin.abs, ∃ A ∈ Ω.abs, B.id = A.id ∧ B.parents = A.parents ∧ B.regions = A.regions ∧ B.canEnd = A.canEnd ∧
      ((A.id = outerId ∧ A = A_o ∧ B.entries = A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1)) ∨
       (∃ p ∈ pipes, A.id = p.1 ∧ B.entries = A.entries ++ p.2.1) ∨
       (A.id ≠ outerId ∧ (∀ p ∈ pipes, A.id ≠ p.1) ∧ B = A)) := by
  intro B hB
  have hnd_fin : (Ω_fin.abs.map RegionAbs.id).Nodup := hΩ_fin_ids ▸ hnd
  have hmem_id : B.id ∈ Ω.abs.map RegionAbs.id := by rw [← hΩ_fin_ids]; exact List.mem_map_of_mem hB
  rcases List.mem_map.mp hmem_id with ⟨A, hA, hid⟩
  have hfin_B := sp_list_mem_find?_id hnd_fin hB
  have hfa_A := sp_list_mem_find?_id hnd hA
  rw [← hid] at hfa_A
  refine ⟨A, hA, hid.symm, ?_⟩
  by_cases hao : A.id = outerId
  · have hA_eq : A = A_o := by rw [hao, hfa_o] at hfa_A; injection hfa_A
    subst hA_eq; have hB_eq := hΩ_fin_outer A_o hfa_o
    rw [← hid, hao, hfin_B] at hB_eq; injection hB_eq with hB_e; subst hB_e
    exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · cases hfp : pipes.find? (fun p => p.1 == A.id) with
    | some p =>
      have hp_m := List.mem_of_find?_eq_some hfp
      have hpid : p.1 = A.id := beq_iff_eq.mp (List.find?_some hfp)
      have hB_eq := hΩ_fin_pipe p hp_m A (hpid.symm ▸ hfa_A)
      rw [← hid, hpid, hfin_B] at hB_eq; injection hB_eq with hB_e; subst hB_e
      exact ⟨rfl, rfl, rfl, Or.inr (Or.inl ⟨p, hp_m, hpid.symm, rfl⟩)⟩
    | none =>
      have hnot : ∀ p ∈ pipes, A.id ≠ p.1 := fun p hp he => by
        have hf := List.find?_eq_none.mp hfp p hp; simp [he] at hf
      have hB_eq := hΩ_fin_other A.id hao hnot
      rw [← hid, hfin_B, hfa_A] at hB_eq; injection hB_eq with hB_e; subst hB_e
      exact ⟨rfl, rfl, rfl, Or.inr (Or.inr ⟨hao, hnot, rfl⟩)⟩

theorem sp_abs_of_old_mem {Ω Ω_fin : SymState} {outerId : AbsId} {idx : Nat}
    {outerEs : List AbsProjEntry} {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 }) :
    ∀ A ∈ Ω.abs, ∃ B ∈ Ω_fin.abs, B.id = A.id ∧ B.parents = A.parents ∧ B.regions = A.regions ∧ B.canEnd = A.canEnd ∧
      ((A.id = outerId ∧ B.entries = A.entries.take idx ++ outerEs ++ A.entries.drop (idx + 1)) ∨
       (∃ p ∈ pipes, A.id = p.1 ∧ B.entries = A.entries ++ p.2.1) ∨
       (A.id ≠ outerId ∧ (∀ p ∈ pipes, A.id ≠ p.1) ∧ B = A)) := by
  intro A hA
  have hfa := sp_list_mem_find?_id hnd hA
  by_cases hao : A.id = outerId
  · obtain ⟨B, hBm, hBeq⟩ := List.exists_of_mem_find?_eq_some (hΩ_fin_outer A (hao ▸ hfa))
    have hB_def : B = { A with entries := A.entries.take idx ++ outerEs ++ A.entries.drop (idx + 1) } := by
      have h0 := hΩ_fin_outer A (hao ▸ hfa); rw [← h0]; exact (sp_list_mem_find?_id (hΩ_fin_ids ▸ hnd) hBm).symm.trans (by
        have hBid := os_findAbs?_id (hΩ_fin_outer A (hao ▸ hfa)); rw [hBid]; exact h0)
    have hB_def' := hΩ_fin_outer A (hao ▸ hfa)
    refine ⟨{ A with entries := A.entries.take idx ++ outerEs ++ A.entries.drop (idx + 1) },
      List.mem_of_find?_eq_some hB_def', rfl, rfl, rfl, rfl, Or.inl ⟨hao, rfl⟩⟩
  · cases hfp : pipes.find? (fun p => p.1 == A.id) with
    | some p =>
      have hp_m := List.mem_of_find?_eq_some hfp
      have hpid : p.1 = A.id := beq_iff_eq.mp (List.find?_some hfp)
      exact ⟨{ A with entries := A.entries ++ p.2.1 },
        List.mem_of_find?_eq_some (hΩ_fin_pipe p hp_m A (hpid.symm ▸ hfa)), rfl, rfl, rfl, rfl,
        Or.inr (Or.inl ⟨p, hp_m, hpid.symm, rfl⟩)⟩
    | none =>
      have hnot : ∀ p ∈ pipes, A.id ≠ p.1 := fun p hp he => by
        have hf := List.find?_eq_none.mp hfp p hp; simp [he] at hf
      exact ⟨A, List.mem_of_find?_eq_some ((hΩ_fin_other A.id hao hnot).trans hfa), rfl, rfl, rfl, rfl,
        Or.inr (Or.inr ⟨hao, hnot, rfl⟩)⟩

private theorem sp_noBorrowShrLeaf_of_ok_noBorrows (R : List RegionVar) (ℓ_root : LLBC.Loan) :
    ∀ (w : SymVal) (ty' : SymTy),
      splitPendingArgOK R w ty' = true → ty'.hasBorrows = false → ¬ symValContainsBorrowShrLeaf ℓ_root w := by
  intro w; induction w using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | loanShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro _ _ _ hl; cases hl
  | borrowShr _ _ => intro ty' hok hnb _; cases ty' <;> simp [splitPendingArgOK, SymTy.hasBorrows] at hok hnb
  | borrowMut _ _ => intro ty' hok hnb _; cases ty' <;> simp [splitPendingArgOK, SymTy.hasBorrows] at hok hnb
  | box w_i ih =>
    intro ty' hok hnb hl; cases ty' with
    | box ty_i => cases hl with | box h' => exact ih ty_i (by simpa [splitPendingArgOK] using hok) (by simpa [SymTy.hasBorrows] using hnb) h'
    | _ => simp [splitPendingArgOK] at hok
  | tuple fs ih =>
    intro ty' hok hnb hl; cases ty' with
    | tuple ts =>
      cases hl with | tuple hf hl' =>
      simp only [splitPendingArgOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
      simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hnb
      obtain ⟨k, hk, hkt, hget_f, hget_t⟩ := by
        have hm := List.mem_iff_getElem.mp hf; rcases hm with ⟨k, hk, hkf⟩
        have hkt : k < ts.length := hok.1 ▸ hk
        exact ⟨k, hk, hkt, List.getElem?_eq_some_iff.mpr ⟨hk, hkf⟩, List.getElem?_eq_some_iff.mpr ⟨hkt, rfl⟩⟩
      have hm_z : (⟨fs[k], List.getElem_mem hk⟩, ts[k]) ∈ fs.attach.zip ts :=
        List.mem_zip_of_getElem? (by simp [List.getElem?_attach, hget_f]) hget_t
      have hok_k := hok.2 _ hm_z; simp only [hget_f] at hok_k
      have hnb_k := hnb ⟨ts[k], List.getElem_mem hkt⟩
      exact ih _ hf ts[k] (by simpa [(List.getElem?_eq_some_iff.mp hget_f).2] using hok_k) (Bool.eq_false_iff.mpr hnb_k) hl'
    | _ => simp [splitPendingArgOK] at hok
  | variant _ _ _ _ _ => intro ty' hok; cases ty' <;> simp [splitPendingArgOK] at hok
  | array _ fs ih =>
    intro ty' hok hnb hl; cases ty' with
    | array ty_i _ =>
      cases hl with | array hf hl' =>
      simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at hok
      exact ih _ hf ty_i (hok.2 ⟨_, hf⟩ (List.mem_attach _ _)) (by simpa [SymTy.hasBorrows] using hnb) hl'
    | _ => simp [splitPendingArgOK] at hok
  | slice _ fs ih =>
    intro ty' hok hnb hl; cases ty' with
    | slice ty_i =>
      cases hl with | slice hf hl' =>
      simp only [splitPendingArgOK, List.all_eq_true] at hok
      exact ih _ hf ty_i (hok ⟨_, hf⟩ (List.mem_attach _ _)) (by simpa [SymTy.hasBorrows] using hnb) hl'
    | _ => simp [splitPendingArgOK] at hok

private theorem sp_borrowShrLeaf_in_splitPending (isDag : Bool) (ts : List SplitPendingTarget) :
    ∀ (v : SymVal) (ty : SymTy) (outerEs : List AbsProjEntry) (ℓ_root : LLBC.Loan),
      v.canSplitPendingMut = true →
      (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v ty
        else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v ty) = true →
      valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v ty).1
        else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) v ty).1) = some outerEs →
      symValContainsBorrowShrLeaf ℓ_root v →
      (∃ ty_b, .borrowShr ℓ_root ty_b ∈ outerEs) ∨
      (∃ t ∈ ts, ∃ ty_b, .borrowShr ℓ_root ty_b ∈
        (if isDag then (splitPendingByTyDag t.R_reg v ty).2 else (splitPendingByTy t.R_reg v ty).2)) := by
  have hvalList_split : ∀ {α : Type _} (g : α → SymVal × SymTy) (xs : List α) (es : List AbsProjEntry) (a : α),
      a ∈ xs →
      valListToAbsEntries? (xs.map fun x =>
        if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) (g x).1 (g x).2).1
        else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) (g x).1 (g x).2).1) = some es →
      ∃ es_a, valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) (g a).1 (g a).2).1
        else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) (g a).1 (g a).2).1) = some es_a ∧
        ∀ e ∈ es_a, e ∈ es := by
    intro α g xs; induction xs with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
      intro es a hm hv
      simp only [List.map_cons] at hv; rw [valListToAbsEntries?.eq_def] at hv
      cases hx : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) (g x).1 (g x).2).1
          else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) (g x).1 (g x).2).1) with
      | none => simp [hx] at hv
      | some ex =>
        cases hxs : valListToAbsEntries? _ with
        | none => simp [hx, hxs] at hv
        | some exs =>
          simp only [hx, hxs, Option.bind_some, Pure.pure, Option.pure_def, Option.some.injEq] at hv; subst hv
          rcases List.mem_cons.mp hm with rfl | htl
          · exact ⟨ex, hx, fun e he => List.mem_append_left _ he⟩
          · obtain ⟨esa, hvea, hsub⟩ := ih exs a htl hxs
            exact ⟨esa, hvea, fun e he => List.mem_append_right _ (hsub e he)⟩
  intro v ty outerEs ℓ_root hcan hok hve hleaf
  induction v using SymVal.ind generalizing ty outerEs with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ => cases hleaf
  | loanShr _ _ => simp [SymVal.canSplitPendingMut] at hcan
  | borrowShr ℓ_s ty_v =>
    cases hleaf
    cases ty with
    | ref ρ' ty' rk =>
      cases rk <;> cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
      · have hm : ∃ t ∈ ts, ρ' ∈ t.R_reg := by
          have hc := hok.1.1; simp only [List.contains_iff_mem, List.mem_flatMap] at hc; exact hc
        rcases hm with ⟨t, ht, hr⟩
        exact Or.inr ⟨t, ht, ty_v, by simp [splitPendingByTy, hr]⟩
      · have hm : ∃ t ∈ ts, ρ' ∈ t.R_reg := by
          have hc := hok.1.1; simp only [List.contains_iff_mem, List.mem_flatMap] at hc; exact hc
        rcases hm with ⟨t, ht, hr⟩
        exact Or.inr ⟨t, ht, ty_v, by simp [splitPendingByTyDag, hr]⟩
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | box w ih =>
    cases ty with
    | box ty' =>
      cases hleaf with | box h' =>
      have hres := ih ty' outerEs (by simpa [SymVal.canSplitPendingMut] using hcan)
        (by cases isDag <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using hok)
        (by cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag, valToAbsEntries?] using hve) h'
      rcases hres with h1 | ⟨t, ht, tb, hm⟩
      · exact Or.inl h1
      · exact Or.inr ⟨t, ht, tb, by cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag] using hm⟩
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | borrowMut ℓ_b w ih =>
    cases ty with
    | ref ρ' ty' rk =>
      cases rk with
      | Shared => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
      | Mut =>
        cases hleaf with | borrowMut h' =>
        cases isDag
        · simp only [Bool.false_eq_true, ↓reduceIte, splitPendingArgOK, Bool.and_eq_true, Bool.not_eq_true'] at hok
          exact absurd h' (sp_noBorrowShrLeaf_of_ok_noBorrows _ ℓ_root w ty' hok.2 hok.1.2)
        · simp only [↓reduceIte, splitPendingArgOKDag, Bool.and_eq_true] at hok
          have hve' : valToAbsEntries? (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) w ty').1 = some outerEs := by
            simpa [splitPendingByTyDag, hok.1.1] using hve
          rcases ih ty' outerEs (by simpa [SymVal.canSplitPendingMut] using hcan) hok.2 hve' h' with h1 | ⟨t, ht, tb, hm⟩
          · exact Or.inl h1
          · refine Or.inr ⟨t, ht, tb, ?_⟩
            simp only [↓reduceIte, splitPendingByTyDag]; split
            · exact .tail _ hm
            · exact hm
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | tuple vs ih =>
    cases ty with
    | tuple ts_t =>
      cases hleaf with | tuple hf hl' =>
      have hcan_f : _ := by rw [SymVal.canSplitPendingMut] at hcan; exact List.all_eq_true.mp hcan ⟨_, hf⟩ (List.mem_attach _ _)
      have hok_d : (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) _ _
          else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) _ _) = true ∧ ∃ tᵢ, (⟨_, hf⟩, tᵢ) ∈ vs.attach.zip ts_t := by
        have hl_eq : vs.length = ts_t.length := by
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag,
            Bool.and_eq_true, beq_iff_eq] at hok <;> exact hok.1
        obtain ⟨k, hk, hget_v⟩ := List.mem_iff_getElem.mp hf
        have hkt : k < ts_t.length := hl_eq ▸ hk
        have hm_z : (⟨vs[k], List.getElem_mem hk⟩, ts_t[k]) ∈ vs.attach.zip ts_t :=
          List.mem_zip_of_getElem? (by simp [List.getElem?_attach, List.getElem?_eq_some_iff.mpr ⟨hk, rfl⟩])
            (List.getElem?_eq_some_iff.mpr ⟨hkt, rfl⟩)
        subst hget_v
        refine ⟨?_, ts_t[k], hm_z⟩
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag,
          Bool.and_eq_true, List.all_eq_true] at hok
        · exact hok.2 _ hm_z
        · exact hok.2 _ hm_z
      obtain ⟨hok_f, tᵢ, hm_z⟩ := hok_d
      have hve_l : valListToAbsEntries? ((vs.attach.zip ts_t).map fun p =>
          if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) p.1.1 p.2).1
          else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) p.1.1 p.2).1) = some outerEs := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve <;>
          (rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def] using hve)
      obtain ⟨es_p, hve_p, hsub⟩ := hvalList_split (fun p : {x // x ∈ vs} × SymTy => (p.1.1, p.2)) (vs.attach.zip ts_t) outerEs (⟨_, hf⟩, tᵢ) hm_z hve_l
      rcases ih _ hf tᵢ es_p hcan_f hok_f hve_p hl' with ⟨tb, htb⟩ | ⟨t, ht, tb, hm_t⟩
      · exact Or.inl ⟨tb, hsub _ htb⟩
      · refine Or.inr ⟨t, ht, tb, ?_⟩
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag, List.mem_flatten, List.mem_map]
        · exact ⟨_, ⟨(⟨_, hf⟩, tᵢ), hm_z, rfl⟩, hm_t⟩
        · exact ⟨_, ⟨(⟨_, hf⟩, tᵢ), hm_z, rfl⟩, hm_t⟩
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | variant _ _ _ _ _ => cases isDag <;> cases ty <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | array et vs ih =>
    cases ty with
    | array ty' len =>
      cases hleaf with | array hf hl' =>
      have hcan_f : _ := by rw [SymVal.canSplitPendingMut] at hcan; exact List.all_eq_true.mp hcan ⟨_, hf⟩ (List.mem_attach _ _)
      have hok_f : (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) _ ty'
          else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) _ ty') = true := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag,
          Bool.and_eq_true, List.all_eq_true] at hok
        · exact hok.2 ⟨_, hf⟩ (List.mem_attach _ _)
        · exact hok.2 ⟨_, hf⟩ (List.mem_attach _ _)
      have hve_l : valListToAbsEntries? (vs.attach.map fun p =>
          if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) p.1 ty').1
          else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) p.1 ty').1) = some outerEs := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve <;>
          (rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def] using hve)
      obtain ⟨es_p, hve_p, hsub⟩ := hvalList_split (fun p : {x // x ∈ vs} => (p.1, ty')) vs.attach outerEs ⟨_, hf⟩ (List.mem_attach _ _) hve_l
      rcases ih _ hf ty' es_p hcan_f hok_f hve_p hl' with ⟨tb, htb⟩ | ⟨t, ht, tb, hm_t⟩
      · exact Or.inl ⟨tb, hsub _ htb⟩
      · refine Or.inr ⟨t, ht, tb, ?_⟩
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag, List.mem_flatten, List.mem_map]
        · exact ⟨_, ⟨⟨_, hf⟩, List.mem_attach _ _, rfl⟩, hm_t⟩
        · exact ⟨_, ⟨⟨_, hf⟩, List.mem_attach _ _, rfl⟩, hm_t⟩
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | slice et vs ih =>
    cases ty with
    | slice ty' =>
      cases hleaf with | slice hf hl' =>
      have hcan_f : _ := by rw [SymVal.canSplitPendingMut] at hcan; exact List.all_eq_true.mp hcan ⟨_, hf⟩ (List.mem_attach _ _)
      have hok_f : (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) _ ty'
          else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) _ ty') = true := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag,
          List.all_eq_true] at hok
        · exact hok ⟨_, hf⟩ (List.mem_attach _ _)
        · exact hok ⟨_, hf⟩ (List.mem_attach _ _)
      have hve_l : valListToAbsEntries? (vs.attach.map fun p =>
          if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) p.1 ty').1
          else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) p.1 ty').1) = some outerEs := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve <;>
          (rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def] using hve)
      obtain ⟨es_p, hve_p, hsub⟩ := hvalList_split (fun p : {x // x ∈ vs} => (p.1, ty')) vs.attach outerEs ⟨_, hf⟩ (List.mem_attach _ _) hve_l
      rcases ih _ hf ty' es_p hcan_f hok_f hve_p hl' with ⟨tb, htb⟩ | ⟨t, ht, tb, hm_t⟩
      · exact Or.inl ⟨tb, hsub _ htb⟩
      · refine Or.inr ⟨t, ht, tb, ?_⟩
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag, List.mem_flatten, List.mem_map]
        · exact ⟨_, ⟨⟨_, hf⟩, List.mem_attach _ _, rfl⟩, hm_t⟩
        · exact ⟨_, ⟨⟨_, hf⟩, List.mem_attach _ _, rfl⟩, hm_t⟩
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok

private theorem sp_symStateContainsBorrowShr_fwd
    {Ω Ω₁ Ω_fin : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {outerEs : List AbsProjEntry}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    {ts : List SplitPendingTarget}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons)
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hvalid : v_inner.canSplitPendingMut = true)
    (isDag : Bool)
    (hok : (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in
      else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in) = true)
    (hve : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1
      else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1) = some outerEs)
    (hpipes_ts : pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
      ∀ p ∈ pipes, ∃ t ∈ ts, p.1 = t.pipeId ∧ p.2.1 = (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2
        else (splitPendingByTy t.R_reg v_inner ty_in).2))
    (hts_nd : (ts.map SplitPendingTarget.pipeId).Nodup)
    (hpipe_ex : ∀ p ∈ pipes, ∃ A_p, Ω.findAbs? p.1 = some A_p)
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 })
    {ℓ_root : LLBC.Loan} :
    SymStateContainsBorrowShr Ω ℓ_root → SymStateContainsBorrowShr Ω_fin ℓ_root := by
  have houter_fa : ∃ A_o, Ω.findAbs? outerId = some A_o ∧ A_o.entries[idx]? = some (.loanMut ℓ ty_in) := by
    dsimp only [SymLoanTarget.read?] at houter_loan
    cases hfa : Ω.findAbs? outerId with | none => simp [hfa] at houter_loan | some A_o =>
      rw [hfa] at houter_loan; cases he : A_o.entries[idx]? with | none => simp [he] at houter_loan | some e =>
        rw [he] at houter_loan; cases e with
        | loanMut ℓ' ty' =>
          simp only [AbsProjEntry.loanVal?, SymValCtx.extract?, Option.bind_some, Option.some.injEq, SymVal.loanMut.injEq] at houter_loan
          obtain ⟨rfl, rfl⟩ := houter_loan; exact ⟨A_o, rfl, he⟩
        | _ => simp [AbsProjEntry.loanVal?] at houter_loan
  obtain ⟨A_o, hfa_o, hget_o⟩ := houter_fa
  have hlt_o : idx < A_o.entries.length := (List.getElem?_eq_some_iff.mp hget_o).1
  have habs_fwd := sp_abs_of_old_mem hnd hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  have hloc_set : ∀ y vy, Ω₁.getLocal? y = some (.live vy) → Ω_fin.getLocal? y = some (.live vy) := fun y vy hy => by
    simpa [SymState.getLocal?, hloc_fin] using hy
  have han_set : ∀ u vu, Ω₁.getAnon? u = some vu → Ω_fin.getAnon? u = some vu := fun u vu hu => by
    simpa [SymState.getAnon?, han_fin] using hu
  have hts_inj : ∀ t₁ ∈ ts, ∀ t₂ ∈ ts, t₁.pipeId = t₂.pipeId → t₁ = t₂ := fun t₁ ht₁ t₂ ht₂ he => by
    obtain ⟨a, b, hsp⟩ := List.append_of_mem ht₁
    have hn := hts_nd; rw [hsp, List.map_append, List.map_cons] at hn
    have hpm := List.perm_middle.nodup_iff.mp hn
    rw [hsp, List.mem_append, List.mem_cons] at ht₂
    rcases ht₂ with h1 | rfl | h2
    · exfalso; exact (List.nodup_cons.mp hpm).1 (he ▸ List.mem_append_left _ (List.mem_map_of_mem h1))
    · rfl
    · exfalso; exact (List.nodup_cons.mp hpm).1 (he ▸ List.mem_append_right _ (List.mem_map_of_mem h2))
  have hfrom_vin : symValContainsBorrowShrLeaf ℓ_root v_inner → SymStateContainsBorrowShr Ω_fin ℓ_root := fun hl => by
    rcases sp_borrowShrLeaf_in_splitPending isDag ts v_inner ty_in outerEs ℓ_root hvalid hok hve hl with
      ⟨ty_b, hmem⟩ | ⟨t, ht, ty_b, hmem⟩
    · have hB' := List.mem_of_find?_eq_some (hΩ_fin_outer A_o hfa_o)
      exact Or.inr (Or.inr ⟨_, hB', .borrowShr ℓ_root ty_b, by simp [List.mem_append, hmem], rfl⟩)
    · have hmt : t.pipeId ∈ ts.map SplitPendingTarget.pipeId := List.mem_map_of_mem ht
      rw [← hpipes_ts.1, List.mem_map] at hmt; rcases hmt with ⟨p, hp, hpe⟩
      obtain ⟨t', ht', hp1, hp2⟩ := hpipes_ts.2 p hp
      obtain rfl := hts_inj t ht t' ht' (hpe.symm.trans hp1)
      obtain ⟨A_p, hfa_p⟩ := hpipe_ex p hp
      have hB' := List.mem_of_find?_eq_some (hΩ_fin_pipe p hp A_p hfa_p)
      exact Or.inr (Or.inr ⟨_, hB', .borrowShr ℓ_root ty_b, List.mem_append_right _ (hp2 ▸ hmem), rfl⟩)
  rintro (⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩ | ⟨A, hA, e, he, hm⟩)
  · rcases cntWrite?_root_replace hbor hupd₁ with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩
    · by_cases hyx : y = x
      · subst hyx; rw [hx] at hy; injection hy with hy'; injection hy' with rfl
        by_cases hvi : symValContainsBorrowShrLeaf ℓ_root v_inner
        · exact hfrom_vin hvi
        · have hno_old : ¬ symValContainsBorrowShrLeaf ℓ_root (.borrowMut ℓ v_inner) := fun h => by
            cases h with | borrowMut h' => exact hvi h'
          exact Or.inl ⟨y, _, hloc_set y _ (SymState.getLocal?_setLocal_self _ _ _),
            cb_plug_symValContainsBorrowShrLeaf_fwd_of_ne hno_old hvy⟩
      · exact Or.inl ⟨y, vy, hloc_set y vy (by rwa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)]), hvy⟩
    · exact Or.inl ⟨y, vy, hloc_set y vy hy, hvy⟩
  · rcases cntWrite?_root_replace hbor hupd₁ with ⟨_, _, _, _, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨u', vu, han_set u' vu hu', hvu⟩)
    · by_cases huu : u' = u
      · subst huu; rw [hu] at hu'; injection hu' with rfl
        by_cases hvi : symValContainsBorrowShrLeaf ℓ_root v_inner
        · exact hfrom_vin hvi
        · have hno_old : ¬ symValContainsBorrowShrLeaf ℓ_root (.borrowMut ℓ v_inner) := fun h => by
            cases h with | borrowMut h' => exact hvi h'
          exact Or.inr (Or.inl ⟨u', _, han_set u' _ (SymState.getAnon?_setAnon_self _ _ _),
            cb_plug_symValContainsBorrowShrLeaf_fwd_of_ne hno_old hvu⟩)
      · exact Or.inr (Or.inl ⟨u', vu, han_set u' vu (by rwa [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)]), hvu⟩)
  · obtain ⟨B, hBm, _, _, _, _, hcase⟩ := habs_fwd A hA
    rcases hcase with ⟨hao, hBe⟩ | ⟨p, hp, hap, hBe⟩ | ⟨_, _, rfl⟩
    · have hA_eq : A = A_o := by
        have h1 := sp_list_mem_find?_id hnd hA; rw [hao, hfa_o] at h1; cases h1; rfl
      subst hA_eq
      have hsp := List.take_append_drop idx A_o.entries
      have hdp : A_o.entries.drop idx = .loanMut ℓ ty_in :: A_o.entries.drop (idx + 1) := by
        rw [List.drop_eq_getElem_cons hlt_o, (List.getElem?_eq_some_iff.mp hget_o).2]
      rw [← hsp, hdp, List.mem_append, List.mem_cons] at he
      rcases he with h_l | rfl | h_r
      · exact Or.inr (Or.inr ⟨B, hBm, e, hBe ▸ List.mem_append_left _ (List.mem_append_left _ h_l), hm⟩)
      · simp at hm
      · exact Or.inr (Or.inr ⟨B, hBm, e, hBe ▸ List.mem_append_right _ h_r, hm⟩)
    · exact Or.inr (Or.inr ⟨B, hBm, e, hBe ▸ List.mem_append_left _ he, hm⟩)
    · exact Or.inr (Or.inr ⟨A, hBm, e, he, hm⟩)

private theorem sp_absProjBorrows_nonneg (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (es : List AbsProjEntry) :
    0 ≤ absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es := by
  induction es with
  | nil => simp [absProjBorrowsShrFracSum]
  | cons e es ih =>
    simp only [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons] at ih ⊢
    refine Rat.add_nonneg ?_ ih
    cases e with
    | projBorrows σ _ R =>
      simp only [absEntryProjBorrowsShrFrac]; split
      · exact Rat.add_nonneg (typedValShrFracSum_nonneg _ _ _ _ _ _) (symBInnerFracSum_nonneg _ _ _ _ _)
      · exact Rat.le_refl
    | _ => exact Rat.le_refl

private theorem sp_complSyms_nonneg (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (cs : List SymId) :
    0 ≤ complSymsShrFracSum krate Γ_symB L ℓ_phys cs := by
  induction cs with
  | nil => simp [complSymsShrFracSum]
  | cons σ cs ih =>
    simp only [complSymsShrFracSum, List.map_cons, List.sum_cons] at ih ⊢
    refine Rat.add_nonneg ?_ ih
    split
    · exact Rat.add_nonneg (typedValShrFracSum_nonneg _ _ _ _ _ _) (symBInnerFracSum_nonneg _ _ _ _ _)
    · exact Rat.le_refl

private theorem sp_valSymB_slot_nonneg_le_hole
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) {Ω : SymState} {h_bor : SymHole} {ℓ : LLBC.Loan} {v_inner : SymVal}
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hns : h_bor.insideLoanShr = false)
    (hsymB_root0 : ∀ v, (∃ x, Ω.getLocal? x = some (.live v)) ∨ (∃ u, Ω.getAnon? u = some v) →
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v = 0 ∨ False) :
    valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v_inner = 0 := by
  rcases cntWrite?_root_replace hbor (SymHole.write?_read?_self hbor) with
    ⟨x, v_r, _, hx, rfl, _⟩ | ⟨u, v_r, _, hu, rfl, _⟩
  · have h0 := (hsymB_root0 _ (Or.inl ⟨x, hx⟩)).resolve_right id
    have heq := sp_valSymBShrFracSum_plug_mut_eq ownsSnap Γ_symB L ℓ_p ℓ v_inner .never h_bor.ctx hns
    have hn1 := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_p (h_bor.ctx.plug (.bot .never))
    have hn2 := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_p v_inner
    grind
  · have h0 := (hsymB_root0 _ (Or.inr ⟨u, hu⟩)).resolve_right id
    have heq := sp_valSymBShrFracSum_plug_mut_eq ownsSnap Γ_symB L ℓ_p ℓ v_inner .never h_bor.ctx hns
    have hn1 := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_p (h_bor.ctx.plug (.bot .never))
    have hn2 := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_p v_inner
    grind

private theorem sp_rootShrShadowed_fin
    {krate : Crate} (hadt : AdtFieldRegionsClosed krate) (ownsSnap : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    {F_loc F_loc' : LocalId → BorShrFracMap} {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {F_bor : BorShrFracMap}
    {Ω Ω₁ Ω_fin : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {outerEs : List AbsProjEntry} {fs_out : List AbsEntryFrac}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    {ts : List SplitPendingTarget} {complSyms : List SymId}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup) (hF_len : ∀ A ∈ Ω.abs, A.entries.length = (F_abs A.id).length)
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons)
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner)) (hns : h_bor.insideLoanShr = false)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hvalid : v_inner.canSplitPendingMut = true) (hOrig : SymBOrigTyOk krate Γ_symB v_inner ty_in)
    (hPlain : ∀ σ, Ω.containsSymB σ → SymBEntryMutPlainOk krate Γ_symB σ)
    (isDag : Bool) (htargets_disj : ts.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hR_ne : ∀ t ∈ ts, .erased ∉ t.R_reg) (hts_nd : (ts.map SplitPendingTarget.pipeId).Nodup)
    (hok : (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in
      else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in) = true)
    (hve : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1
      else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1) = some outerEs)
    (hpipes_ts : pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
      ∀ p ∈ pipes, ∃ t ∈ ts, p.1 = t.pipeId ∧ p.2.1 = (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2
        else (splitPendingByTy t.R_reg v_inner ty_in).2))
    (hout_len : outerEs.length = fs_out.length) (hp_len : ∀ p ∈ pipes, p.2.1.length = p.2.2.length)
    (hpipes_nd : (pipes.map Prod.fst).Nodup) (hpipes_ne : ∀ p ∈ pipes, outerId ≠ p.1)
    (hpipe_ex : ∀ p ∈ pipes, ∃ A_p, Ω.findAbs? p.1 = some A_p)
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 })
    (hF_outer : F_abs' outerId = (F_abs outerId).take idx ++ fs_out ++ (F_abs outerId).drop (idx + 1))
    (hF_pipes : ∀ p ∈ pipes, F_abs' p.1 = F_abs p.1 ++ p.2.2)
    (hF_other : ∀ bid, bid ≠ outerId → (∀ p ∈ pipes, bid ≠ p.1) → F_abs' bid = F_abs bid)
    (hbor_sym : ∀ ℓ_sym,
      valShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id F_bor ℓ_sym v_inner +
      (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_loc' p.1) ℓ_sym v).sum +
      (Ω₁.anons.toList.map fun p => valShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_anon' p.1) ℓ_sym p.2).sum =
      (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_loc p.1) ℓ_sym v).sum +
      (Ω.anons.toList.map fun p => valShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_anon p.1) ℓ_sym p.2).sum)
    (hsplit_sym : ∀ ℓ_sym,
      valShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id F_bor ℓ_sym v_inner =
      absEntriesShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id outerEs fs_out ℓ_sym +
      (pipes.map fun p => absEntriesShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id p.2.1 p.2.2 ℓ_sym).sum)
    (hres_sym : ∀ ℓ_sym,
      (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_loc' p.1) ℓ_sym v).sum +
      (Ω₁.anons.toList.map fun p => valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_anon' p.1) ℓ_sym p.2).sum =
      (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_loc p.1) ℓ_sym v).sum +
      (Ω.anons.toList.map fun p => valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_anon p.1) ℓ_sym p.2).sum)
    {ℓ_root ℓ_phys : LLBC.Loan}
    (hs : RootShrShadowed krate ownsSnap Ω Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms) :
    RootShrShadowed krate ownsSnap Ω_fin Γ_symB L F_loc' F_anon' F_abs' ℓ_root ℓ_phys (complSyms ++ spComplSyms v_inner) := by
  have hfwd := sp_symStateContainsBorrowShr_fwd hnd hloc_fin han_fin houter_loan hbor hupd₁ hvalid isDag
    hok hve hpipes_ts hts_nd hpipe_ex hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe (ℓ_root := ℓ_root)
  obtain ⟨⟨hs_loc, hs_an, hs_abs, hs_cmp⟩, ⟨hal_s, hal_r⟩⟩ := hs
  have hvin_0 : ¬ SymStateContainsBorrowShr Ω ℓ_root → valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v_inner = 0 := fun hno =>
    sp_valSymB_slot_nonneg_le_hole ownsSnap Γ_symB L ℓ_phys hbor hns fun v hm => by
      rcases hm with ⟨x, hx⟩ | ⟨u, hu⟩
      · exact (hs_loc x v hx).elim Or.inl fun h => absurd h hno
      · exact (hs_an u v hu).elim Or.inl fun h => absurd h hno
  have hPlain_vin : ∀ σ τ_s, symValContainsSymBTy σ τ_s v_inner → SymBEntryMutPlainOk krate Γ_symB σ := fun σ τ_s hs => by
    apply hPlain σ
    rcases cntWrite?_root_replace hbor (SymHole.write?_read?_self hbor) with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · exact Or.inl ⟨x, _, hx, symValContainsSymB_of_containsSymBTy (by
        induction h_bor.ctx with
        | hole => exact .borrowMut hs
        | box _ ih => exact .box ih
        | borrowMut _ _ ih => exact .borrowMut ih
        | loanShr _ _ ih => exact .loanShr ih
        | tuple _ _ _ ih => exact .tuple (by simp) ih
        | variant _ _ _ _ _ _ ih => exact .variant (by simp) ih
        | array _ _ _ _ ih => exact .array (by simp) ih
        | slice _ _ _ _ ih => exact .slice (by simp) ih)⟩
    · exact Or.inr (Or.inl ⟨u, _, hu, symValContainsSymB_of_containsSymBTy (by
        induction h_bor.ctx with
        | hole => exact .borrowMut hs
        | box _ ih => exact .box ih
        | borrowMut _ _ ih => exact .borrowMut ih
        | loanShr _ _ ih => exact .loanShr ih
        | tuple _ _ _ ih => exact .tuple (by simp) ih
        | variant _ _ _ _ _ _ ih => exact .variant (by simp) ih
        | array _ _ _ _ ih => exact .array (by simp) ih
        | slice _ _ _ _ ih => exact .slice (by simp) ih)⟩)
  have hsp_vin := sp_splitPending_symB_frac_eq krate hadt Γ_symB ownsSnap L isDag ts htargets_disj hR_ne ℓ_phys
    v_inner ty_in outerEs hvalid hok hOrig hPlain_vin hve
  have hvin_parts0 : ¬ SymStateContainsBorrowShr Ω ℓ_root →
      complSymsShrFracSum krate Γ_symB L ℓ_phys (spComplSyms v_inner) = 0 ∧
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys outerEs = 0 ∧
      ∀ p ∈ pipes, absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys p.2.1 = 0 := fun hno => by
    have h0 := hvin_0 hno; rw [h0] at hsp_vin
    have hnn1 := sp_complSyms_nonneg krate Γ_symB L ℓ_phys (spComplSyms v_inner)
    have hnn2 := sp_absProjBorrows_nonneg krate Γ_symB L ℓ_phys outerEs
    have hnn3 : ∀ t ∈ ts, 0 ≤ absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
        (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2 else (splitPendingByTy t.R_reg v_inner ty_in).2) :=
      fun t _ => sp_absProjBorrows_nonneg _ _ _ _ _
    have hs3_nn : 0 ≤ (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
        (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2 else (splitPendingByTy t.R_reg v_inner ty_in).2)).sum := by
      clear hsp_vin h0 hnn1 hnn2; induction ts with | nil => exact Rat.le_refl | cons t ts' ih =>
        simp only [List.map_cons, List.sum_cons]; exact Rat.add_nonneg (hnn3 t (.head _)) (ih fun u hu => hnn3 u (.tail _ hu))
    have hc0 : complSymsShrFracSum krate Γ_symB L ℓ_phys (spComplSyms v_inner) = 0 := by grind
    have ho0 : absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys outerEs = 0 := by grind
    have hp0_ts : ∀ t ∈ ts, absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
        (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2 else (splitPendingByTy t.R_reg v_inner ty_in).2) = 0 := by
      have hts0 : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
          (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2 else (splitPendingByTy t.R_reg v_inner ty_in).2)).sum = 0 := by grind
      clear hsp_vin h0 hnn1 hnn2 hs3_nn hc0 ho0
      intro t ht; induction ts with | nil => cases ht | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons] at hts0
        have hx0 : 0 ≤ absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
            (if isDag then (splitPendingByTyDag x.R_reg v_inner ty_in).2 else (splitPendingByTy x.R_reg v_inner ty_in).2) := hnn3 x (.head _)
        have hxs0 : 0 ≤ (xs.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
            (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2 else (splitPendingByTy t.R_reg v_inner ty_in).2)).sum := by
          clear hx0 hts0 ht ih; induction xs with | nil => exact Rat.le_refl | cons y ys ihy =>
            simp only [List.map_cons, List.sum_cons]; exact Rat.add_nonneg (hnn3 y (.tail _ (.head _)))
              (ihy fun z hz => hnn3 z (.tail _ (.tail _ hz)))
        rcases List.mem_cons.mp ht with rfl | htl
        · grind
        · exact ih (fun u hu => hnn3 u (.tail _ hu)) htl (by grind)
    refine ⟨hc0, ho0, fun p hp => ?_⟩
    obtain ⟨t, ht, _, hpt⟩ := hpipes_ts.2 p hp; rw [hpt]; exact hp0_ts t ht
  have houter_fa : ∃ A_o, Ω.findAbs? outerId = some A_o ∧ A_o.entries[idx]? = some (.loanMut ℓ ty_in) := by
    dsimp only [SymLoanTarget.read?] at houter_loan
    cases hfa : Ω.findAbs? outerId with | none => simp [hfa] at houter_loan | some A_o =>
      rw [hfa] at houter_loan; cases he : A_o.entries[idx]? with | none => simp [he] at houter_loan | some e =>
        rw [he] at houter_loan; cases e with
        | loanMut ℓ' ty' =>
          simp only [AbsProjEntry.loanVal?, SymValCtx.extract?, Option.bind_some, Option.some.injEq, SymVal.loanMut.injEq] at houter_loan
          obtain ⟨rfl, rfl⟩ := houter_loan; exact ⟨A_o, rfl, he⟩
        | _ => simp [AbsProjEntry.loanVal?] at houter_loan
  obtain ⟨A_o, hfa_o, hget_o⟩ := houter_fa
  have hfin_abs_m := sp_abs_of_fin_mem hnd hfa_o hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  have hprops := sp_splitPending_entries_props isDag (ts.flatMap SplitPendingTarget.R_reg)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro y vy hy
    by_cases hsh : SymStateContainsBorrowShr Ω ℓ_root
    · exact Or.inr (hfwd hsh)
    · left
      rw [SymState.getLocal?, hloc_fin, ← SymState.getLocal?] at hy
      rcases cntWrite?_root_replace hbor hupd₁ with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩
      · by_cases hyx : y = x
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          have h0 := (hs_loc y _ hx).elim id fun h => absurd h hsh
          have heq := sp_valSymBShrFracSum_plug_mut_eq ownsSnap Γ_symB L ℓ_phys ℓ v_inner (.ref .erased ty_in .Mut) h_bor.ctx hns
          have hnn1 := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys (h_bor.ctx.plug (.bot (.ref .erased ty_in .Mut)))
          have hnn2 := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys v_inner
          grind
        · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy
          exact (hs_loc y vy hy).elim id fun h => absurd h hsh
      · exact (hs_loc y vy hy).elim id fun h => absurd h hsh
  · intro u' vu' hu'
    by_cases hsh : SymStateContainsBorrowShr Ω ℓ_root
    · exact Or.inr (hfwd hsh)
    · left
      rw [SymState.getAnon?, han_fin, ← SymState.getAnon?] at hu'
      rcases cntWrite?_root_replace hbor hupd₁ with ⟨_, _, _, _, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
      · exact (hs_an u' vu' hu').elim id fun h => absurd h hsh
      · by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
          have h0 := (hs_an u' _ hu).elim id fun h => absurd h hsh
          have heq := sp_valSymBShrFracSum_plug_mut_eq ownsSnap Γ_symB L ℓ_phys ℓ v_inner (.ref .erased ty_in .Mut) h_bor.ctx hns
          have hnn1 := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys (h_bor.ctx.plug (.bot (.ref .erased ty_in .Mut)))
          have hnn2 := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys v_inner
          grind
        · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'
          exact (hs_an u' vu' hu').elim id fun h => absurd h hsh
  · intro B hB
    by_cases hsh : SymStateContainsBorrowShr Ω ℓ_root
    · exact Or.inr (hfwd hsh)
    · left
      obtain ⟨A, hA, hid, _, _, _, hcase⟩ := hfin_abs_m B hB
      have h0A := (hs_abs A hA).elim id fun h => absurd h hsh
      have hvp := hvin_parts0 hsh
      have ⟨hlt_o, hget_eq⟩ := List.getElem?_eq_some_iff.mp hget_o
      have hF_A := hF_len A hA
      have hsum_app : ∀ (es₁ es₂ : List AbsProjEntry) (fs₁ fs₂ : List AbsEntryFrac),
          es₁.length = fs₁.length →
          absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys (es₁ ++ es₂) =
            absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es₁ + absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es₂ ∧
          absEntriesSymBShrFracSum ownsSnap Γ_symB L (es₁ ++ es₂) (fs₁ ++ fs₂) ℓ_phys =
            absEntriesSymBShrFracSum ownsSnap Γ_symB L es₁ fs₁ ℓ_phys + absEntriesSymBShrFracSum ownsSnap Γ_symB L es₂ fs₂ ℓ_phys := fun es₁ es₂ fs₁ fs₂ hl => by
        refine ⟨by simp [absProjBorrowsShrFracSum, List.map_append, List.sum_append], ?_⟩
        simp only [absEntriesSymBShrFracSum, List.zip_append hl, List.map_append, List.sum_append]
      rcases hcase with ⟨hao, rfl, hBe⟩ | ⟨p, hp, hap, hBe⟩ | ⟨_, _, rfl⟩
      · rw [hid, hao, hBe, hF_outer]
        have hlt_f : idx < (F_abs outerId).length := hao ▸ hF_A ▸ hlt_o
        have hlen_t : (A_o.entries.take idx).length = ((F_abs outerId).take idx).length := by
          simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt_o), Nat.min_eq_left (Nat.le_of_lt hlt_f)]
        have hsplit_e : A_o.entries = A_o.entries.take idx ++ [.loanMut ℓ ty_in] ++ A_o.entries.drop (idx + 1) := by
          have h1 := List.take_append_drop idx A_o.entries
          have h2 : A_o.entries.drop idx = .loanMut ℓ ty_in :: A_o.entries.drop (idx + 1) := by
            rw [List.drop_eq_getElem_cons hlt_o, hget_eq]
          rw [h2] at h1; simpa [List.append_assoc] using h1.symm
        have hsplit_f : F_abs outerId = (F_abs outerId).take idx ++ [(F_abs outerId)[idx]'hlt_f] ++ (F_abs outerId).drop (idx + 1) := by
          have h1 := List.take_append_drop idx (F_abs outerId)
          have h2 : (F_abs outerId).drop idx = (F_abs outerId)[idx]'hlt_f :: (F_abs outerId).drop (idx + 1) := List.drop_eq_getElem_cons hlt_f
          rw [h2] at h1; simpa [List.append_assoc] using h1.symm
        have h0_sb : absEntriesSymBShrFracSum ownsSnap Γ_symB L outerEs fs_out ℓ_phys = 0 :=
          sp_absEntriesSymBShrFracSum_zero_of_no_mutOrShr ownsSnap Γ_symB L ℓ_phys outerEs fs_out
            fun e he => ((hprops _ v_inner ty_in).1 hok outerEs hve e he).1
        have h1 := hsum_app (A_o.entries.take idx ++ outerEs) (A_o.entries.drop (idx + 1)) ((F_abs outerId).take idx ++ fs_out) ((F_abs outerId).drop (idx + 1)) (by simp [hlen_t, hout_len])
        have h2 := hsum_app (A_o.entries.take idx) outerEs ((F_abs outerId).take idx) fs_out hlen_t
        have h3 := hsum_app (A_o.entries.take idx ++ [.loanMut ℓ ty_in]) (A_o.entries.drop (idx + 1)) ((F_abs outerId).take idx ++ [(F_abs outerId)[idx]'hlt_f]) ((F_abs outerId).drop (idx + 1)) (by simp [hlen_t])
        have h4 := hsum_app (A_o.entries.take idx) [.loanMut ℓ ty_in] ((F_abs outerId).take idx) [(F_abs outerId)[idx]'hlt_f] hlen_t
        rw [hao] at h0A; conv at h0A => rw [hsplit_e, hsplit_f]
        rw [h3.1, h3.2, h4.1, h4.2] at h0A
        have hmid1 : absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys [.loanMut ℓ ty_in] = 0 := by simp [absProjBorrowsShrFracSum, absEntryProjBorrowsShrFrac]
        have hmid2 : absEntriesSymBShrFracSum ownsSnap Γ_symB L [.loanMut ℓ ty_in] [(F_abs outerId)[idx]'hlt_f] ℓ_phys = 0 := by simp [absEntriesSymBShrFracSum, absEntrySymBShrFracVal]
        rw [h1.1, h1.2, h2.1, h2.2, hvp.2.1, h0_sb]; rw [hmid1, hmid2] at h0A; grind
      · rw [hid, hap, hBe, hF_pipes p hp]
        have hsp := hsum_app A.entries p.2.1 (F_abs p.1) p.2.2 (hap ▸ hF_A)
        obtain ⟨t, _, _, hpt⟩ := hpipes_ts.2 p hp
        have h0_sb : absEntriesSymBShrFracSum ownsSnap Γ_symB L p.2.1 p.2.2 ℓ_phys = 0 :=
          sp_absEntriesSymBShrFracSum_zero_of_no_mutOrShr ownsSnap Γ_symB L ℓ_phys p.2.1 p.2.2
            fun e he => ((hprops t.R_reg v_inner ty_in).2 e (hpt ▸ he)).1
        rw [hap] at h0A; rw [hsp.1, hsp.2, hvp.2.2 p hp, h0_sb]; grind
      · exact h0A
  · by_cases hsh : SymStateContainsBorrowShr Ω ℓ_root
    · exact Or.inr (hfwd hsh)
    · left
      rw [sp_complSyms_shrFracSum_app]
      have h1 := hs_cmp.elim id fun h => absurd h hsh
      have h2 := (hvin_parts0 hsh).1
      rw [h1, h2, Rat.add_zero]
  · intro ℓ_v hne hLv
    by_cases hsh : SymStateContainsBorrowShr Ω ℓ_root
    · exact Or.inr (hfwd hsh)
    · left
      have h0 := (hal_s ℓ_v hne hLv).elim id fun h => absurd h hsh
      rw [← h0]; exact sp_stateShrFracSum_fin_core hadt Γ_symB (fun ℓ' => ownsSnap (L ℓ')) id
        hnd hF_len hloc_fin han_fin hbor hns hupd₁ hvalid hOrig hPlain isDag htargets_disj hR_ne
        hok hve hpipes_ts hout_len hp_len houter_loan hpipes_nd hpipes_ne hpipe_ex hΩ_fin_ids
        hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe hF_outer hF_pipes hF_other ℓ_v (hbor_sym ℓ_v) (hsplit_sym ℓ_v)
  · intro ℓ_v hne hLv
    rw [← hal_r ℓ_v hne hLv]
    exact sp_stateResOnlyFracSum_fin (fun ℓ' => ownsSnap (L ℓ')) id hnd hF_len hloc_fin han_fin
      isDag hok hve hpipes_ts hout_len hp_len houter_loan hpipes_nd hpipes_ne hpipe_ex hΩ_fin_ids
      hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe hF_outer hF_pipes hF_other ℓ_v (hres_sym ℓ_v)

theorem sp_findLoanShr_preserves_snap_fin
    {krate : Crate} {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv}
    {Ω Ω₁ Ω_fin : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {outerEs : List AbsProjEntry}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    {ts : List SplitPendingTarget}
    (hwf_fin : StateWF krate opaqueAdts ext Ω_fin)
    (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons)
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner)) (hns : h_bor.insideLoanShr = false)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hnoloan_vin : v_inner.hasLoans = false)
    (isDag : Bool)
    (hok : (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in
      else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in) = true)
    (hve : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1
      else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1) = some outerEs)
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 }) :
    ∀ ℓ' t₁ snap,
      findLoanShr? Ω ℓ' = some t₁ → t₁.isHoleTarget = true →
      t₁.read? Ω = some (.loanShr ℓ' snap) →
      ∃ t₂, findLoanShr? Ω_fin ℓ' = some t₂ ∧ t₂.isHoleTarget = true ∧
        t₂.read? Ω_fin = some (.loanShr ℓ' snap) := by
  have hold_nol : (SymVal.borrowMut ℓ v_inner).hasLoans = false := by simpa [SymVal.hasLoans] using hnoloan_vin
  have hbot_nol : (SymVal.bot (.ref .erased ty_in .Mut)).hasLoans = false := rfl
  have habs1 : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hupd₁
  have habs_fwd := sp_abs_of_old_mem hnd hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  have houter_fa : ∃ A_o, Ω.findAbs? outerId = some A_o ∧ A_o.entries[idx]? = some (.loanMut ℓ ty_in) := by
    dsimp only [SymLoanTarget.read?] at houter_loan
    cases hfa : Ω.findAbs? outerId with | none => simp [hfa] at houter_loan | some A_o =>
      rw [hfa] at houter_loan; cases he : A_o.entries[idx]? with | none => simp [he] at houter_loan | some e =>
        rw [he] at houter_loan; cases e with
        | loanMut ℓ'' ty'' =>
          simp only [AbsProjEntry.loanVal?, SymValCtx.extract?, Option.bind_some, Option.some.injEq, SymVal.loanMut.injEq] at houter_loan
          obtain ⟨rfl, rfl⟩ := houter_loan; exact ⟨A_o, rfl, he⟩
        | _ => simp [AbsProjEntry.loanVal?] at houter_loan
  obtain ⟨A_o, hfa_o, hget_o⟩ := houter_fa
  have hlt_o : idx < A_o.entries.length := (List.getElem?_eq_some_iff.mp hget_o).1
  intro ℓ' t₁ snap hf ht hr
  obtain ⟨t_mid, hf_mid, ht_mid, hr_mid⟩ := cb_findLoanShr_preserves_snap_of_noLoans_write hns hbor hold_nol hbot_nol hupd₁ ℓ' t₁ snap hf ht hr
  cases t_mid with
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht_mid
  | symHole h_m =>
    refine ⟨.symHole h_m, ?_, rfl, ?_⟩
    · have hcon : Ω₁.locals = Ω_fin.locals ∧ Ω₁.anons = Ω_fin.anons := ⟨hloc_fin.symm, han_fin.symm⟩
      have hmem_fs : ∀ {α β : Type _} {xs : List α} {f : α → Option β} {y : β}, xs.findSome? f = some y → ∃ x ∈ xs, f x = some y := by
        intro α β xs f y h; induction xs with | nil => simp at h | cons x xs ih =>
          simp only [List.findSome?_cons] at h; cases fx : f x with | some z => simp [fx] at h; subst h; exact ⟨x, .head _, fx⟩
          | none => simp [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩
      simp only [findLoanShr?, SymState.getLocal?, SymState.getAnon?, hcon.1, hcon.2] at hf_mid ⊢
      split at hf_mid
      · exact hf_mid
      · split at hf_mid
        · exact hf_mid
        · exfalso; split at hf_mid
          · rename_i t3 h3; obtain ⟨A, _, hfa'⟩ := hmem_fs h3
            cases hfa'' : Ω₁.findAbs? A.id <;> simp [hfa''] at hfa'
            rcases hfa' with ⟨_, _, _, heq⟩; rw [← heq] at hf_mid; cases hf_mid
          · simp only [Option.map_eq_some_iff] at hf_mid; rcases hf_mid with ⟨_, _, hk⟩; cases hk
    · cases h_m <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_fin, han_fin] using hr_mid
  | absHole aid k C_k =>
    dsimp only [SymReadTarget.read?] at hr_mid
    cases hfa1 : Ω₁.findAbs? aid with | none => simp [hfa1] at hr_mid | some A =>
      rw [hfa1] at hr_mid; cases hget_k : A.entries[k]? with | none => simp [hget_k] at hr_mid | some e =>
        rw [hget_k] at hr_mid
        have hfa : Ω.findAbs? aid = some A := by simpa [SymState.findAbs?, habs1] using hfa1
        have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hfa
        obtain ⟨B, hBm, _, _, _, _, hcase⟩ := habs_fwd A hA_mem
        have hex2 : ∃ B₂ ∈ Ω_fin.abs, ∃ (idx₂ : Nat) (C₂ : SymValCtx),
            (B₂.entries[idx₂]?.bind (fun (e' : AbsProjEntry) => e'.val?.bind C₂.extract?)) = some (.loanShr ℓ' snap) := by
          rcases hcase with ⟨hao, hBe⟩ | ⟨p, hp, hap, hBe⟩ | ⟨_, _, rfl⟩
          · have hA_eq : A = A_o := by rw [hao, hfa_o] at hfa; cases hfa; rfl
            subst hA_eq
            have hne_k : k ≠ idx := fun heq => by subst heq; rw [hget_o] at hget_k; injection hget_k with he; subst he; simp [AbsProjEntry.val?] at hr_mid
            let idx₂ := if idx < k then k - 1 + outerEs.length else k
            have hget₂ : B.entries[idx₂]? = some e := by
              rw [hBe]; by_cases hlt_k : idx < k
              · simp only [hlt_k, ↓reduceIte, idx₂, List.append_assoc]
                rw [List.getElem?_append_right (by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt_o)]; omega)]
                have hsub : k - 1 + outerEs.length - (A_o.entries.take idx).length = outerEs.length + (k - idx - 1) := by
                  simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt_o)]; omega
                rw [hsub, List.getElem?_append_right (by omega), show outerEs.length + (k - idx - 1) - outerEs.length = k - idx - 1 by omega,
                  List.getElem?_drop, show idx + 1 + (k - idx - 1) = k by omega, hget_k]
              · have hlt2 : k < idx := by omega
                simp only [hlt_k, ↓reduceIte, idx₂, List.append_assoc, List.getElem?_append_left (by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt_o), hlt2])]
                rw [List.getElem?_take_of_lt hlt2, hget_k]
            exact ⟨B, hBm, idx₂, C_k, by simp [hget₂, hr_mid]⟩
          · exact ⟨B, hBm, k, C_k, by rw [hBe, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hget_k).1, hget_k]; exact hr_mid⟩
          · exact ⟨A, hBm, k, C_k, by simp [hget_k, hr_mid]⟩
        exact os_findLoanShr?_abs_preserve hloc_fin.symm han_fin.symm hwf_fin.partialWF.allUniqueAbs hwf_fin.partialWF.uniqueLoanDefs hf_mid hex2

theorem sp_state_sub_preds
    {Ω Ω₁ Ω_fin : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {outerEs : List AbsProjEntry}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    {ts : List SplitPendingTarget}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons)
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hnoloan_vin : v_inner.hasLoans = false)
    (isDag : Bool)
    (hok : (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in
      else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in) = true)
    (hve : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1
      else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1) = some outerEs)
    (hpipes_ts : pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
      ∀ p ∈ pipes, ∃ t ∈ ts, p.1 = t.pipeId ∧ p.2.1 = (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2
        else (splitPendingByTy t.R_reg v_inner ty_in).2))
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 }) :
    (∀ B ∈ Ω_fin.abs, ∀ e ∈ B.entries, (∃ A ∈ Ω.abs, e ∈ A.entries) ∨ e ∈ outerEs ∨ ∃ p ∈ pipes, e ∈ p.2.1) ∧
    (∀ s ∈ Ω_fin.allSyms, s ∈ Ω.allSyms) ∧
    (∀ σ τ', SymStateContainsEnvSymTy Ω_fin σ τ' → SymStateContainsEnvSymTy Ω σ τ') ∧
    (∀ σ τ', SymStateContainsEnvSymBTy Ω_fin σ τ' → SymStateContainsEnvSymBTy Ω σ τ') ∧
    (∀ σ, Ω_fin.containsSymB σ → Ω.containsSymB σ) ∧
    (∀ ℓ', SymHoleHostedLoanShr Ω_fin ℓ' → SymHoleHostedLoanShr Ω ℓ') ∧
    (∀ ℓ', AbsHostedLoanShr Ω_fin ℓ' → AbsHostedLoanShr Ω ℓ') ∧
    (∀ ℓ', SymHoleHostedLoanMut Ω_fin ℓ' → SymHoleHostedLoanMut Ω ℓ') ∧
    (∀ ℓ', Ω_fin.containsBorrowMut ℓ' → Ω.containsBorrowMut ℓ') := by
  have hold_nol : (SymVal.borrowMut ℓ v_inner).hasLoans = false := by simpa [SymVal.hasLoans] using hnoloan_vin
  have hsub1 := cb_endShrBorHole_write_bot_sub hbor hupd₁ (os_containsLoanShr_imp_hasLoans_false hold_nol)
  have houter_fa : ∃ A_o, Ω.findAbs? outerId = some A_o := by
    dsimp only [SymLoanTarget.read?] at houter_loan
    cases hfa : Ω.findAbs? outerId with | none => simp [hfa] at houter_loan | some A_o => exact ⟨A_o, rfl⟩
  obtain ⟨A_o, hfa_o⟩ := houter_fa
  have habs_back := sp_abs_of_fin_mem hnd hfa_o hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  have hprops := sp_splitPending_entries_props isDag (ts.flatMap SplitPendingTarget.R_reg)
  have hfin_entry : ∀ B ∈ Ω_fin.abs, ∀ e ∈ B.entries, (∃ A ∈ Ω.abs, e ∈ A.entries) ∨ e ∈ outerEs ∨ ∃ p ∈ pipes, e ∈ p.2.1 := by
    intro B hB e he
    obtain ⟨A, hA, _, _, _, _, hcase⟩ := habs_back B hB
    rcases hcase with ⟨_, rfl, hBe⟩ | ⟨p, hp, _, hBe⟩ | ⟨_, _, rfl⟩
    · rw [hBe] at he; simp only [List.mem_append] at he
      rcases he with (h1 | h2) | h3
      · exact Or.inl ⟨A, hA, List.take_subset idx _ h1⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inl ⟨A, hA, List.drop_subset (idx + 1) _ h3⟩
    · rw [hBe, List.mem_append] at he
      exact he.elim (fun h => Or.inl ⟨A, hA, h⟩) (fun h => Or.inr (Or.inr ⟨p, hp, h⟩))
    · exact Or.inl ⟨A, hA, he⟩
  have hvin_symB : ∀ σ, v_inner.containsSymB σ = true → Ω.containsSymB σ := fun σ hs => by
    have hce : (h_bor.ctx.plug (.borrowMut ℓ v_inner)).containsSymB σ = true := by
      have : ∀ C : SymValCtx, (SymVal.borrowMut ℓ v_inner).containsSymB σ = true → (C.plug (.borrowMut ℓ v_inner)).containsSymB σ = true := by
        intro C h; induction C with
        | hole => exact h
        | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, SymVal.containsSymB] using ih
        | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
          rw [SymValCtx.plug, SymVal.containsSymB, List.any_eq_true]
          exact ⟨⟨_, by simp⟩, List.mem_attach _ _, ih⟩
      exact this h_bor.ctx (by simpa [SymVal.containsSymB] using hs)
    rcases cntWrite?_root_replace hbor (SymHole.write?_read?_self hbor) with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · exact Or.inl ⟨x, _, hx, hce⟩
    · exact Or.inr (Or.inl ⟨u, _, hu, hce⟩)
  have hvin_bm : ∀ ℓ', v_inner.containsBorrowMut ℓ' = true → Ω.containsBorrowMut ℓ' := fun ℓ' hb => by
    have hce : (h_bor.ctx.plug (.borrowMut ℓ v_inner)).containsBorrowMut ℓ' = true := by
      have : ∀ C : SymValCtx, (SymVal.borrowMut ℓ v_inner).containsBorrowMut ℓ' = true → (C.plug (.borrowMut ℓ v_inner)).containsBorrowMut ℓ' = true := by
        intro C h; induction C with
        | hole => exact h
        | box _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, SymVal.containsBorrowMut] using ih
        | borrowMut _ _ ih => simp [SymValCtx.plug, SymVal.containsBorrowMut, ih]
        | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
          rw [SymValCtx.plug, SymVal.containsBorrowMut, List.any_eq_true]
          exact ⟨⟨_, by simp⟩, List.mem_attach _ _, ih⟩
      exact this h_bor.ctx (by simp [SymVal.containsBorrowMut, hb])
    rcases cntWrite?_root_replace hbor (SymHole.write?_read?_self hbor) with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · exact Or.inl ⟨x, _, hx, hce⟩
    · exact Or.inr (Or.inl ⟨u, _, hu, hce⟩)
  have he_prop : ∀ e, (e ∈ outerEs ∨ ∃ p ∈ pipes, e ∈ p.2.1) →
      (∀ s, e.containsSym s = false) ∧ (∀ ℓ', e.containsLoanShr ℓ' = false) ∧
      (∀ σ, e.containsSymB σ = true → v_inner.containsSymB σ = true) ∧
      (∀ s τ₀, e.val?.elim False (symValContainsSymTy s τ₀) → False) ∧
      (∀ s τ₀, e.val?.elim False (symValContainsSymBTy s τ₀) → False) ∧
      (∀ ℓ', e.containsBorrowMut ℓ' = true → ℓ' ∈ mutBorrowsInVal v_inner) := by
    intro e he; rcases he with he_o | ⟨p, hp, he_p⟩
    · have hp_o := (hprops _ v_inner ty_in).1 hok outerEs hve e he_o
      refine ⟨hp_o.2.2.2.2.2.1, hp_o.2.2.2.2.2.2.1, hp_o.2.2.1,
        fun s τ₀ hm => by cases e with | borrowMut ℓ₀ v₀ => obtain ⟨ty_i, rfl⟩ := hp_o.1.1 ℓ₀ v₀ rfl; cases hm | loanShr ℓ₀ s₀ => exact hp_o.1.2 ℓ₀ s₀ rfl | _ => cases hm,
        hp_o.2.2.2.2.2.2.2.2, fun ℓ' hb => ?_⟩
      cases e with
      | borrowMut ℓ₀ v₀ => obtain ⟨ty_i, rfl⟩ := hp_o.1.1 ℓ₀ v₀ rfl; simp [AbsProjEntry.containsBorrowMut, SymVal.containsBorrowMut] at hb
      | loanShr ℓ₀ s₀ => exact absurd rfl (hp_o.1.2 ℓ₀ s₀)
      | _ => simp [AbsProjEntry.containsBorrowMut] at hb
    · obtain ⟨t, _, _, hpt⟩ := hpipes_ts.2 p hp
      have hp_p := (hprops t.R_reg v_inner ty_in).2 e (hpt ▸ he_p)
      refine ⟨hp_p.2.2.2.2.2.1, hp_p.2.2.2.2.2.2.1, hp_p.2.2.1,
        fun s τ₀ hm => by cases e with | borrowMut ℓ₀ v₀ => obtain ⟨ty_i, rfl⟩ := hp_p.1.1 ℓ₀ v₀ rfl; cases hm | loanShr ℓ₀ s₀ => exact hp_p.1.2 ℓ₀ s₀ rfl | _ => cases hm,
        hp_p.2.2.2.2.2.2.2.2, fun ℓ' hb => ?_⟩
      cases e with
      | borrowMut ℓ₀ v₀ =>
        obtain ⟨ty_i, rfl⟩ := hp_p.1.1 ℓ₀ v₀ rfl
        simp only [AbsProjEntry.containsBorrowMut, SymVal.containsBorrowMut, Bool.or_false, beq_iff_eq] at hb; subst hb
        exact sp_pipeEntries_borrowMut_inVal isDag t.R_reg v_inner ty_in (hpt ▸ he_p)
      | loanShr ℓ₀ s₀ => exact absurd rfl (hp_p.1.2 ℓ₀ s₀)
      | _ => simp [AbsProjEntry.containsBorrowMut] at hb
  have hloc_an_1 : ∀ x v, Ω_fin.getLocal? x = some (.live v) → Ω₁.getLocal? x = some (.live v) := fun x v hx => by
    simpa [SymState.getLocal?, hloc_fin] using hx
  have han_1 : ∀ u v, Ω_fin.getAnon? u = some v → Ω₁.getAnon? u = some v := fun u v hu => by
    simpa [SymState.getAnon?, han_fin] using hu
  have hloanMut_of_ctx : ∀ (ℓ' : LLBC.Loan) (ty : SymTy) (v_old : SymVal) (ty_b : SymTy) (C C_y : SymValCtx),
      C.plug (.bot ty_b) = C_y.plug (.loanMut ℓ' ty) → ∃ C', C'.extract? (C.plug v_old) = some (.loanMut ℓ' ty) := by
    have h1 : ∀ (ℓ' : LLBC.Loan) (ty : SymTy) (v_old : SymVal) (ty_b : SymTy) (C : SymValCtx),
        SymValHasLoanMutAt ℓ' ty (C.plug (.bot ty_b)) → SymValHasLoanMutAt ℓ' ty (C.plug v_old) := by
      intro ℓ' ty v_old ty_b C h; induction C with
      | hole => cases h
      | box _ ih => cases h with | box h' => exact .box (ih h')
      | borrowMut _ _ ih => cases h with | borrowMut h' => exact .borrowMut (ih h')
      | loanShr _ _ ih => cases h with | loanShr h' => exact .loanShr (ih h')
      | tuple pre _ post ih =>
        cases h with | tuple hm h' => rcases List.mem_append.mp hm with h1 | h2
        · exact .tuple (List.mem_append_left _ h1) h'
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact .tuple (by simp) (ih h')
          · exact .tuple (List.mem_append_right _ (.tail _ h3)) h'
      | variant _ _ _ pre _ post ih =>
        cases h with | variant hm h' => rcases List.mem_append.mp hm with h1 | h2
        · exact .variant (List.mem_append_left _ h1) h'
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact .variant (by simp) (ih h')
          · exact .variant (List.mem_append_right _ (.tail _ h3)) h'
      | array _ pre _ post ih =>
        cases h with | array hm h' => rcases List.mem_append.mp hm with h1 | h2
        · exact .array (List.mem_append_left _ h1) h'
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact .array (by simp) (ih h')
          · exact .array (List.mem_append_right _ (.tail _ h3)) h'
      | slice _ pre _ post ih =>
        cases h with | slice hm h' => rcases List.mem_append.mp hm with h1 | h2
        · exact .slice (List.mem_append_left _ h1) h'
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact .slice (by simp) (ih h')
          · exact .slice (List.mem_append_right _ (.tail _ h3)) h'
    have h2 : ∀ (ℓ' : LLBC.Loan) (ty : SymTy) (v : SymVal),
        SymValHasLoanMutAt ℓ' ty v → ∃ C', C'.extract? v = some (.loanMut ℓ' ty) := by
      intro ℓ' ty v hv; induction hv with
      | here => exact ⟨.hole, rfl⟩
      | box _ ih => obtain ⟨C', hC⟩ := ih; exact ⟨.box C', by simp [SymValCtx.extract?, hC]⟩
      | borrowMut _ ih => obtain ⟨C', hC⟩ := ih; exact ⟨.borrowMut _ C', by simp [SymValCtx.extract?, hC]⟩
      | loanShr _ ih => obtain ⟨C', hC⟩ := ih; exact ⟨.loanShr _ C', by simp [SymValCtx.extract?, hC]⟩
      | tuple hm _ ih =>
        obtain ⟨pre, post, rfl⟩ := List.append_of_mem hm; obtain ⟨C', hC⟩ := ih
        exact ⟨.tuple pre C' post, by simp [SymValCtx.extract?, List.getElem?_append_right (Nat.le_refl _), hC]⟩
      | variant hm _ ih =>
        obtain ⟨pre, post, rfl⟩ := List.append_of_mem hm; obtain ⟨C', hC⟩ := ih
        exact ⟨.variant _ _ _ pre C' post, by simp [SymValCtx.extract?, List.getElem?_append_right (Nat.le_refl _), hC]⟩
      | array hm _ ih =>
        obtain ⟨pre, post, rfl⟩ := List.append_of_mem hm; obtain ⟨C', hC⟩ := ih
        exact ⟨.array _ pre C' post, by simp [SymValCtx.extract?, List.getElem?_append_right (Nat.le_refl _), hC]⟩
      | slice hm _ ih =>
        obtain ⟨pre, post, rfl⟩ := List.append_of_mem hm; obtain ⟨C', hC⟩ := ih
        exact ⟨.slice _ pre C' post, by simp [SymValCtx.extract?, List.getElem?_append_right (Nat.le_refl _), hC]⟩
    have h3 : ∀ (ℓ' : LLBC.Loan) (ty : SymTy) (C_y : SymValCtx) (v : SymVal),
        C_y.extract? v = some (.loanMut ℓ' ty) → SymValHasLoanMutAt ℓ' ty v := by
      intro ℓ' ty C_y; induction C_y with
      | hole => intro v hv; simp [SymValCtx.extract?] at hv; subst hv; exact .here
      | box _ ih => intro v hv; cases v <;> simp [SymValCtx.extract?] at hv; exact .box (ih _ hv)
      | borrowMut _ _ ih =>
        intro v hv; cases v <;> simp [SymValCtx.extract?] at hv
        rcases hv with ⟨rfl, h⟩; exact .borrowMut (ih _ h)
      | loanShr _ _ ih =>
        intro v hv; cases v <;> simp [SymValCtx.extract?] at hv
        rcases hv with ⟨rfl, h⟩; exact .loanShr (ih _ h)
      | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
        intro v hv; cases v <;> simp [SymValCtx.extract?] at hv
        all_goals
          rename_i fs; cases hg : fs[pre.length]? with | none => simp [hg] at hv | some f =>
            rw [hg] at hv
            first | (rcases hv with ⟨_, _, _, hv⟩; exact .tuple (List.mem_of_getElem? hg) (ih _ hv))
                  | (rcases hv with ⟨_, _, _, _, _, _, hv⟩; exact .variant (List.mem_of_getElem? hg) (ih _ hv))
                  | (rcases hv with ⟨_, _, _, hv⟩; exact .array (List.mem_of_getElem? hg) (ih _ hv))
                  | (rcases hv with ⟨_, _, _, hv⟩; exact .slice (List.mem_of_getElem? hg) (ih _ hv))
    intro ℓ' ty v_old ty_b C C_y heq
    exact h2 ℓ' ty (C.plug v_old) (h1 ℓ' ty v_old ty_b C (h3 ℓ' ty C_y _ (heq ▸ SymValCtx.extract?_plug_self C_y (.loanMut ℓ' ty))))
  have hbm_plug : ∀ (ℓ' : LLBC.Loan) (C : SymValCtx) (ty_b : SymTy) (v_old : SymVal),
      (C.plug (.bot ty_b)).containsBorrowMut ℓ' = true → (C.plug v_old).containsBorrowMut ℓ' = true := by
    intro ℓ' C ty_b v_old hb
    rw [← mem_mutBorrowsInVal_iff, mem_mutBorrowsInVal_plug] at hb ⊢
    exact hb.elim Or.inl fun h => by simp [mutBorrowsInVal, collectInVal] at h
  refine ⟨hfin_entry, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs; rw [mem_allSyms_iff_containsSym] at hs ⊢
    rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hb⟩
    · exact hsub1.2.2.1 s ((mem_allSyms_iff_containsSym Ω₁ s).mpr (Or.inl ⟨x, v, hloc_an_1 x v hx, hv⟩))
    · exact hsub1.2.2.1 s ((mem_allSyms_iff_containsSym Ω₁ s).mpr (Or.inr (Or.inl ⟨u, v, han_1 u v hu, hv⟩)))
    · rw [RegionAbs.containsSym, List.any_eq_true] at hb; rcases hb with ⟨e, he, hes⟩
      rcases hfin_entry B hB e he with ⟨A, hA, heA⟩ | hnew
      · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, heA, hes⟩⟩)
      · exact absurd ((he_prop e hnew).1 s) (by simp [hes])
  · intro σ τ' hst
    rcases hst with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hr⟩
    · exact hsub1.2.2.2.1 σ τ' (Or.inl ⟨x, v, hloc_an_1 x v hx, hv⟩)
    · exact hsub1.2.2.2.1 σ τ' (Or.inr (Or.inl ⟨u, v, han_1 u v hu, hv⟩))
    · rcases hr with ⟨ℓ_b, v_b, he, hm⟩ | ⟨ℓ_s, sn_s, he, hm⟩
      · rcases hfin_entry B hB (.borrowMut ℓ_b v_b) he with ⟨A, hA, heA⟩ | hnew
        · exact Or.inr (Or.inr ⟨A, hA, Or.inl ⟨ℓ_b, v_b, heA, hm⟩⟩)
        · exact False.elim ((he_prop _ hnew).2.2.2.1 σ τ' hm)
      · rcases hfin_entry B hB (.loanShr ℓ_s sn_s) he with ⟨A, hA, heA⟩ | hnew
        · exact Or.inr (Or.inr ⟨A, hA, Or.inr ⟨ℓ_s, sn_s, heA, hm⟩⟩)
        · exact False.elim ((he_prop _ hnew).2.2.2.1 σ τ' hm)
  · intro σ τ' hst
    rcases hst with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hr⟩
    · exact hsub1.2.2.2.2.1 σ τ' (Or.inl ⟨x, v, hloc_an_1 x v hx, hv⟩)
    · exact hsub1.2.2.2.2.1 σ τ' (Or.inr (Or.inl ⟨u, v, han_1 u v hu, hv⟩))
    · rcases hr with ⟨ℓ_b, v_b, he, hm⟩ | ⟨ℓ_s, sn_s, he, hm⟩
      · rcases hfin_entry B hB (.borrowMut ℓ_b v_b) he with ⟨A, hA, heA⟩ | hnew
        · exact Or.inr (Or.inr ⟨A, hA, Or.inl ⟨ℓ_b, v_b, heA, hm⟩⟩)
        · exact False.elim ((he_prop _ hnew).2.2.2.2.1 σ τ' hm)
      · rcases hfin_entry B hB (.loanShr ℓ_s sn_s) he with ⟨A, hA, heA⟩ | hnew
        · exact Or.inr (Or.inr ⟨A, hA, Or.inr ⟨ℓ_s, sn_s, heA, hm⟩⟩)
        · exact False.elim ((he_prop _ hnew).2.2.2.2.1 σ τ' hm)
  · intro σ hs
    rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hb⟩
    · exact hsub1.2.2.2.2.2.1 σ (Or.inl ⟨x, v, hloc_an_1 x v hx, hv⟩)
    · exact hsub1.2.2.2.2.2.1 σ (Or.inr (Or.inl ⟨u, v, han_1 u v hu, hv⟩))
    · rw [RegionAbs.containsSymB, List.any_eq_true] at hb; rcases hb with ⟨e, he, hes⟩
      rcases hfin_entry B hB e he with ⟨A, hA, heA⟩ | hnew
      · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, heA, hes⟩⟩)
      · exact hvin_symB σ ((he_prop e hnew).2.2.1 σ hes)
  · intro ℓ' ⟨h, sn, hr⟩
    apply hsub1.2.2.2.2.2.2.2.2.1 ℓ'
    refine ⟨h, sn, ?_⟩
    cases h with | localHole x C => simpa [SymHole.read?, SymState.getLocal?, hloc_fin] using hr
    | anonHole u C => simpa [SymHole.read?, SymState.getAnon?, han_fin] using hr
  · intro ℓ' ⟨B, hB, sn, he⟩
    rcases hfin_entry B hB (.loanShr ℓ' sn) he with ⟨A, hA, heA⟩ | hnew
    · exact ⟨A, hA, sn, heA⟩
    · have := (he_prop (.loanShr ℓ' sn) hnew).2.1 ℓ'; simp [AbsProjEntry.containsLoanShr] at this
  · intro ℓ' ⟨h, ty, hr⟩
    have hr1 : h.read? Ω₁ = some (.loanMut ℓ' ty) := by
      cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_fin, han_fin] using hr
    rcases cntWrite?_root_replace hbor hupd₁ with ⟨x, _, _, hx, heq, h1⟩ | ⟨u, _, _, hu, heq, h1⟩
    · cases h with
      | localHole y Cy =>
        by_cases hyx : y = x
        · subst hyx; rw [h1] at hr1; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr1
          rw [SymValCtx.extract?_eq_some_iff] at hr1
          obtain ⟨C', hC'⟩ := hloanMut_of_ctx ℓ' ty (.borrowMut ℓ v_inner) (.ref .erased ty_in .Mut) h_bor.ctx Cy hr1
          exact ⟨.localHole y C', ty, by simp [SymHole.read?, hx, hC']⟩
        · exact ⟨.localHole y Cy, ty, by rwa [SymHole.read?, h1, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr1⟩
      | anonHole u Cu => exact ⟨.anonHole u Cu, ty, by rw [h1] at hr1; exact hr1⟩
    · cases h with
      | localHole y Cy => exact ⟨.localHole y Cy, ty, by rw [h1] at hr1; exact hr1⟩
      | anonHole w Cw =>
        by_cases hwu : w = u
        · subst hwu; rw [h1] at hr1; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr1
          rw [SymValCtx.extract?_eq_some_iff] at hr1
          obtain ⟨C', hC'⟩ := hloanMut_of_ctx ℓ' ty (.borrowMut ℓ v_inner) (.ref .erased ty_in .Mut) h_bor.ctx Cw hr1
          exact ⟨.anonHole w C', ty, by simp [SymHole.read?, hu, hC']⟩
        · exact ⟨.anonHole w Cw, ty, by rwa [SymHole.read?, h1, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hwu)] at hr1⟩
  · intro ℓ' hb
    rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hb⟩
    · rcases cntWrite?_root_replace hbor hupd₁ with ⟨y, _, _, hy, rfl, h1⟩ | ⟨_, _, _, _, rfl, h1⟩
      · have hx1 := hloc_an_1 x v hx; rw [h1] at hx1
        by_cases hxy : x = y
        · subst hxy; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hx1; subst hx1
          exact Or.inl ⟨x, _, hy, hbm_plug ℓ' h_bor.ctx (.ref .erased ty_in .Mut) (.borrowMut ℓ v_inner) hv⟩
        · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hxy)] at hx1; exact Or.inl ⟨x, v, hx1, hv⟩
      · exact Or.inl ⟨x, v, h1 ▸ hloc_an_1 x v hx, hv⟩
    · rcases cntWrite?_root_replace hbor hupd₁ with ⟨_, _, _, _, rfl, h1⟩ | ⟨w, _, _, hw, rfl, h1⟩
      · exact Or.inr (Or.inl ⟨u, v, h1 ▸ han_1 u v hu, hv⟩)
      · have hu1 := han_1 u v hu; rw [h1] at hu1
        by_cases huw : u = w
        · subst huw; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu1; subst hu1
          exact Or.inr (Or.inl ⟨u, _, hw, hbm_plug ℓ' h_bor.ctx (.ref .erased ty_in .Mut) (.borrowMut ℓ v_inner) hv⟩)
        · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huw)] at hu1; exact Or.inr (Or.inl ⟨u, v, hu1, hv⟩)
    · rw [RegionAbs.containsBorrowMut, List.any_eq_true] at hb; rcases hb with ⟨e, he, heb⟩
      rcases hfin_entry B hB e he with ⟨A, hA, heA⟩ | hnew
      · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, heA, heb⟩⟩)
      · exact hvin_bm ℓ' ((mem_mutBorrowsInVal_iff ℓ' v_inner).mp ((he_prop e hnew).2.2.2.2.2 ℓ' heb))

theorem sp_evalSymVal_fin_congr
    {opaqueAdts : List TypeDeclId} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω_fin : SymState} {vals₁ vals₂ : SymValEnv ctx}
    (hshr : ∀ ℓ' t₁ snap, findLoanShr? Ω ℓ' = some t₁ → t₁.isHoleTarget = true →
      t₁.read? Ω = some (.loanShr ℓ' snap) →
      ∃ t₂, findLoanShr? Ω_fin ℓ' = some t₂ ∧ t₂.isHoleTarget = true ∧
        t₂.read? Ω_fin = some (.loanShr ℓ' snap))
    (hstat : Ω_fin.staticLoans = Ω.staticLoans)
    (hv1 : ∀ ℓ ty a, vals₁.stat ℓ ty = some a → vals₂.stat ℓ ty = some a)
    (hv2 : ∀ σ τ a, vals₁ σ τ = some a → vals₂ σ τ = some a) :
    ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals₁ v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω_fin vals₂ v τ a :=
  cb_evalSymVal_congr_loanShr_pres hshr (fun ℓ ty_s _ hs => by simpa [SymState.getStaticLoan?, hstat] using hs) hv1 hv2


private theorem sp_borrowShrEntry_mem_containsBorrowShrTy (isDag : Bool) (R : List RegionVar)
    (ℓ' : LLBC.Loan) (ty_b : SymTy) :
    ∀ (v : SymVal) (ty : SymTy),
      (.borrowShr ℓ' ty_b ∈ (if isDag then (splitPendingByTyDag R v ty).2 else (splitPendingByTy R v ty).2) →
        symValContainsBorrowShrTy ℓ' ty_b v) ∧
      (∀ outerEs, valToAbsEntries? (if isDag then (splitPendingByTyDag R v ty).1 else (splitPendingByTy R v ty).1) = some outerEs →
        .borrowShr ℓ' ty_b ∈ outerEs → symValContainsBorrowShrTy ℓ' ty_b v) := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | sym _ _ | loanMut _ _ =>
    intro ty; refine ⟨fun h => by cases isDag <;> cases ty <;> simp [splitPendingByTy, splitPendingByTyDag] at h,
      fun outerEs hve hm => by
        have hve' : valToAbsEntries? _ = some outerEs := by cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag] using hve
        cases ‹SymVal› <;> simp [valToAbsEntries?] at hve' <;> subst hve' <;> rcases hm with h | h <;> cases h⟩
  | boxDerefPtr _ _ | bot _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ | variant _ _ _ _ =>
    intro ty; refine ⟨fun h => by cases isDag <;> cases ty <;> simp [splitPendingByTy, splitPendingByTyDag] at h,
      fun outerEs hve hm => by cases isDag <;> cases ty <;> simp [splitPendingByTy, splitPendingByTyDag, valToAbsEntries?] at hve <;> subst hve <;> cases hm⟩
  | borrowShr ℓ_s ty_v =>
    intro ty; refine ⟨fun h => ?_, fun outerEs hve hm => ?_⟩
    · cases ty with
      | ref ρ' ty' rk =>
        cases rk <;> cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at h
        · split at h; simp only [List.mem_singleton, AbsProjEntry.borrowShr.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact .borrowShr
          cases h
        · split at h; simp only [List.mem_singleton, AbsProjEntry.borrowShr.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact .borrowShr
          cases h
      | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at h
    · cases ty with
      | ref ρ' ty' rk =>
        cases rk <;> cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve <;>
          try (split at hve) <;> simp only [valToAbsEntries?, Option.some.injEq] at hve <;> subst hve <;>
          try (rcases hm with h | h <;> first | exact (by injection h with rfl rfl; exact .borrowShr) | cases h)
        all_goals cases hm
      | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, valToAbsEntries?] at hve <;> subst hve <;>
          rcases hm with h | h <;> first | (injection h with rfl rfl; exact .borrowShr) | cases h
  | symB _ _ =>
    intro ty; refine ⟨fun h => by cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at h <;> split at h <;> simp at h,
      fun outerEs hve hm => by cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at hve <;> split at hve <;>
        simp [valToAbsEntries?] at hve <;> try (split at hve) <;> subst hve <;> rcases hm with h | h <;> cases h⟩
  | box w ih =>
    intro ty; refine ⟨fun h => ?_, fun outerEs hve hm => ?_⟩
    · cases ty with
      | box ty' => exact .box ((ih ty').1 (by cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag] using h))
      | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at h
    · cases ty with
      | box ty' => exact .box ((ih ty').2 outerEs (by cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag, valToAbsEntries?] using hve) hm)
      | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, valToAbsEntries?] at hve <;> cases hve
  | borrowMut _ w ih =>
    intro ty; refine ⟨fun h => ?_, fun outerEs hve hm => ?_⟩
    · cases ty with
      | ref ρ' ty' rk =>
        cases rk with
        | Shared => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at h
        | Mut =>
          have hm' : .borrowShr ℓ' ty_b ∈ (if isDag then (splitPendingByTyDag R w ty').2 else (splitPendingByTy R w ty').2) := by
            cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at h <;>
              split at h <;> first | exact h | rcases List.mem_cons.mp h with hc | hc; cases hc; exact hc
          exact .borrowMut ((ih ty').1 hm')
      | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at h
    · cases ty with
      | ref ρ' ty' rk =>
        cases rk with
        | Shared => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, valToAbsEntries?] at hve <;> cases hve
        | Mut =>
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve <;> split at hve
          · exact .borrowMut ((ih ty').2 outerEs hve hm)
          · simp [valToAbsEntries?] at hve; subst hve; rcases hm with h | h <;> cases h
          · exact .borrowMut ((ih ty').2 outerEs hve hm)
          · simp [valToAbsEntries?] at hve; subst hve; rcases hm with h | h <;> cases h
      | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, valToAbsEntries?] at hve <;> cases hve
  | tuple vs ih =>
    intro ty; refine ⟨fun h => ?_, fun outerEs hve hm => ?_⟩
    · cases ty with
      | tuple ts =>
        have hmem : ∃ vᵢ tᵢ, vᵢ ∈ vs ∧ .borrowShr ℓ' ty_b ∈ (if isDag then (splitPendingByTyDag R vᵢ tᵢ).2 else (splitPendingByTy R vᵢ tᵢ).2) := by
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag, List.mem_flatten, List.mem_map] at h <;>
            (rcases h with ⟨_, ⟨⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩, _, rfl⟩, h'⟩; exact ⟨vᵢ, tᵢ, hvᵢ, h'⟩)
        rcases hmem with ⟨vᵢ, tᵢ, hvᵢ, h'⟩; exact .tuple hvᵢ ((ih vᵢ hvᵢ tᵢ).1 h')
      | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at h
    · cases ty with
      | tuple ts =>
        have hmem : ∃ vᵢ tᵢ, vᵢ ∈ vs ∧ ∃ es_i, valToAbsEntries? (if isDag then (splitPendingByTyDag R vᵢ tᵢ).1 else (splitPendingByTy R vᵢ tᵢ).1) = some es_i ∧ .borrowShr ℓ' ty_b ∈ es_i := by
          have aux : ∀ (xs : List ({x // x ∈ vs} × SymTy)) (es : List AbsProjEntry),
              valListToAbsEntries? (xs.map fun p => if isDag then (splitPendingByTyDag R p.1.1 p.2).1 else (splitPendingByTy R p.1.1 p.2).1) = some es →
              .borrowShr ℓ' ty_b ∈ es →
              ∃ p ∈ xs, ∃ es_i, valToAbsEntries? (if isDag then (splitPendingByTyDag R p.1.1 p.2).1 else (splitPendingByTy R p.1.1 p.2).1) = some es_i ∧ .borrowShr ℓ' ty_b ∈ es_i := by
            intro xs; induction xs with | nil => intro es hv he; simp [valListToAbsEntries?] at hv; subst hv; cases he | cons p ps ihp =>
              intro es hv he; simp only [List.map_cons] at hv; rw [valListToAbsEntries?.eq_def] at hv
              cases hx : valToAbsEntries? _ with | none => simp [hx] at hv | some ex =>
                cases hxs : valListToAbsEntries? _ with | none => simp [hx, hxs] at hv | some exs =>
                  simp only [hx, hxs, Option.bind_some, Pure.pure, Option.pure_def, Option.some.injEq] at hv; subst hv
                  rcases List.mem_append.mp he with h1 | h2
                  · exact ⟨p, .head _, ex, hx, h1⟩
                  · obtain ⟨q, hq, es_q, hq_v, hq_m⟩ := ihp exs hxs h2; exact ⟨q, .tail _ hq, es_q, hq_v, hq_m⟩
          have hve_l : valListToAbsEntries? ((vs.attach.zip ts).map fun p =>
              if isDag then (splitPendingByTyDag R p.1.1 p.2).1 else (splitPendingByTy R p.1.1 p.2).1) = some outerEs := by
            cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve <;>
              (rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def] using hve)
          obtain ⟨⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩, _, es_i, hve_i, he_i⟩ := aux (vs.attach.zip ts) outerEs hve_l hm
          exact ⟨vᵢ, tᵢ, hvᵢ, es_i, hve_i, he_i⟩
        rcases hmem with ⟨vᵢ, tᵢ, hvᵢ, es_i, hve_i, he_i⟩; exact .tuple hvᵢ ((ih vᵢ hvᵢ tᵢ).2 es_i hve_i he_i)
      | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, valToAbsEntries?] at hve <;> cases hve
  | array _ vs ih | slice _ vs ih =>
    intro ty; refine ⟨fun h => ?_, fun outerEs hve hm => ?_⟩
    · cases ty <;> try (cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at h; done)
      all_goals
        have hmem : ∃ vᵢ ∈ vs, .borrowShr ℓ' ty_b ∈ (if isDag then (splitPendingByTyDag R vᵢ _).2 else (splitPendingByTy R vᵢ _).2) := by
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag, List.mem_flatten, List.mem_map] at h <;>
            (rcases h with ⟨_, ⟨⟨vᵢ, hvᵢ⟩, _, rfl⟩, h'⟩; exact ⟨vᵢ, hvᵢ, h'⟩)
        rcases hmem with ⟨vᵢ, hvᵢ, h'⟩
        first | exact .array hvᵢ ((ih vᵢ hvᵢ _).1 h') | exact .slice hvᵢ ((ih vᵢ hvᵢ _).1 h')
    · cases ty <;> try (cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, valToAbsEntries?] at hve <;> cases hve; done)
      all_goals
        rename_i ty'
        have aux : ∀ (xs : List {x // x ∈ vs}) (es : List AbsProjEntry),
            valListToAbsEntries? (xs.map fun p => if isDag then (splitPendingByTyDag R p.1 ty').1 else (splitPendingByTy R p.1 ty').1) = some es →
            .borrowShr ℓ' ty_b ∈ es →
            ∃ p ∈ xs, ∃ es_i, valToAbsEntries? (if isDag then (splitPendingByTyDag R p.1 ty').1 else (splitPendingByTy R p.1 ty').1) = some es_i ∧ .borrowShr ℓ' ty_b ∈ es_i := by
          intro xs; induction xs with | nil => intro es hv he; simp [valListToAbsEntries?] at hv; subst hv; cases he | cons p ps ihp =>
            intro es hv he; simp only [List.map_cons] at hv; rw [valListToAbsEntries?.eq_def] at hv
            cases hx : valToAbsEntries? _ with | none => simp [hx] at hv | some ex =>
              cases hxs : valListToAbsEntries? _ with | none => simp [hx, hxs] at hv | some exs =>
                simp only [hx, hxs, Option.bind_some, Pure.pure, Option.pure_def, Option.some.injEq] at hv; subst hv
                rcases List.mem_append.mp he with h1 | h2
                · exact ⟨p, .head _, ex, hx, h1⟩
                · obtain ⟨q, hq, es_q, hq_v, hq_m⟩ := ihp exs hxs h2; exact ⟨q, .tail _ hq, es_q, hq_v, hq_m⟩
        have hve_l : valListToAbsEntries? (vs.attach.map fun p =>
            if isDag then (splitPendingByTyDag R p.1 ty').1 else (splitPendingByTy R p.1 ty').1) = some outerEs := by
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve <;>
            (rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def] using hve)
        obtain ⟨⟨vᵢ, hvᵢ⟩, _, es_i, hve_i, he_i⟩ := aux vs.attach outerEs hve_l hm
        first | exact .array hvᵢ ((ih vᵢ hvᵢ ty').2 es_i hve_i he_i) | exact .slice hvᵢ ((ih vᵢ hvᵢ ty').2 es_i hve_i he_i)

private theorem sp_symEnvCoherence_fin
    {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {sglob : StaticGlobalEnv T GF Eff pc}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω₁ Ω_fin : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec env_fin : SymExecEnv ctx} {vals_symB : SymValEnv ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {outerEs : List AbsProjEntry}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    {ts : List SplitPendingTarget}
    (hwf_fin : StateWF krate opaqueAdts ext Ω_fin)
    (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons)
    (hstat_fin : Ω_fin.staticLoans = Ω.staticLoans)
    (henv_vals : env_fin.vals = env_exec.vals)
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner)) (hns : h_bor.insideLoanShr = false)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hnoloan_vin : v_inner.hasLoans = false)
    (isDag : Bool)
    (hok : (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in
      else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in) = true)
    (hve : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1
      else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1) = some outerEs)
    (hpipes_ts : pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
      ∀ p ∈ pipes, ∃ t ∈ ts, p.1 = t.pipeId ∧ p.2.1 = (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2
        else (splitPendingByTy t.R_reg v_inner ty_in).2))
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 })
    (hcoh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans) :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω_fin Γ Γ_symB S L env_fin vals_symB extShrLoans := by
  have hsub := sp_state_sub_preds hnd hloc_fin han_fin houter_loan hbor hupd₁ hnoloan_vin
    isDag hok hve hpipes_ts hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  have hshr_pres := sp_findLoanShr_preserves_snap_fin hwf_fin hnd hloc_fin han_fin houter_loan hbor hns hupd₁ hnoloan_vin
    isDag hok hve hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  have heval_Ω : ∀ {v τ a},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω_fin env_fin.vals v τ a :=
    sp_evalSymVal_fin_congr hshr_pres hstat_fin (fun _ _ _ h => by rw [henv_vals]; exact h)
      (fun _ _ _ h => by rw [henv_vals]; exact h)
  have hshr_pres_g : ∀ ℓ' t₁ snap,
      findLoanShr? (Ω.withGhostStaticLoans extShrLoans) ℓ' = some t₁ → t₁.isHoleTarget = true →
      t₁.read? (Ω.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ' snap) →
      ∃ t₂, findLoanShr? (Ω_fin.withGhostStaticLoans extShrLoans) ℓ' = some t₂ ∧ t₂.isHoleTarget = true ∧
        t₂.read? (Ω_fin.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ' snap) := by
    have hfl_strip : ∀ (Ω₀ : SymState) ℓ' (t : SymReadTarget),
        findLoanShr? (Ω₀.withGhostStaticLoans extShrLoans) ℓ' = some t → t.isHoleTarget = true →
        findLoanShr? Ω₀ ℓ' = some t := by
      intro Ω₀ ℓ' t hf ht
      have hloc_g : (Ω₀.withGhostStaticLoans extShrLoans).getLocal? = Ω₀.getLocal? := rfl
      have han_g : (Ω₀.withGhostStaticLoans extShrLoans).getAnon? = Ω₀.getAnon? := rfl
      have hab_g : (Ω₀.withGhostStaticLoans extShrLoans).findAbs? = Ω₀.findAbs? := rfl
      have hlo_g : (Ω₀.withGhostStaticLoans extShrLoans).locals = Ω₀.locals := rfl
      have ha_g : (Ω₀.withGhostStaticLoans extShrLoans).anons = Ω₀.anons := rfl
      have habs_g : (Ω₀.withGhostStaticLoans extShrLoans).abs = Ω₀.abs := rfl
      unfold findLoanShr? at hf ⊢
      rw [hlo_g, ha_g, habs_g, hloc_g, han_g, hab_g] at hf
      split at hf
      · exact hf
      · split at hf
        · exact hf
        · split at hf
          · exact hf
          · simp only [Option.map_eq_some_iff] at hf; rcases hf with ⟨_, _, rfl⟩; simp [SymReadTarget.isHoleTarget] at ht
    have hfl_lift : ∀ (Ω₀ : SymState) ℓ' (t : SymReadTarget),
        findLoanShr? Ω₀ ℓ' = some t → t.isHoleTarget = true →
        findLoanShr? (Ω₀.withGhostStaticLoans extShrLoans) ℓ' = some t := by
      intro Ω₀ ℓ' t hf ht
      have hloc_g : (Ω₀.withGhostStaticLoans extShrLoans).getLocal? = Ω₀.getLocal? := rfl
      have han_g : (Ω₀.withGhostStaticLoans extShrLoans).getAnon? = Ω₀.getAnon? := rfl
      have hab_g : (Ω₀.withGhostStaticLoans extShrLoans).findAbs? = Ω₀.findAbs? := rfl
      unfold findLoanShr? at hf ⊢
      change _ at hf
      rw [show (Ω₀.withGhostStaticLoans extShrLoans).locals = Ω₀.locals from rfl,
          show (Ω₀.withGhostStaticLoans extShrLoans).anons = Ω₀.anons from rfl,
          show (Ω₀.withGhostStaticLoans extShrLoans).abs = Ω₀.abs from rfl, hloc_g, han_g, hab_g]
      split at hf
      · exact hf
      · split at hf
        · exact hf
        · split at hf
          · exact hf
          · simp only [Option.map_eq_some_iff] at hf; rcases hf with ⟨_, _, rfl⟩; simp [SymReadTarget.isHoleTarget] at ht
    have hr_strip : ∀ (Ω₀ : SymState) (t : SymReadTarget) ℓ' snap, t.isHoleTarget = true →
        t.read? (Ω₀.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ' snap) →
        t.read? Ω₀ = some (.loanShr ℓ' snap) := fun Ω₀ t ℓ' snap ht hr => by
      cases t with
      | symHole sh => cases sh <;> exact hr
      | absHole _ _ _ => exact hr
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
    have hr_lift : ∀ (Ω₀ : SymState) (t : SymReadTarget) ℓ' snap, t.isHoleTarget = true →
        t.read? Ω₀ = some (.loanShr ℓ' snap) →
        t.read? (Ω₀.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ' snap) := fun Ω₀ t ℓ' snap ht hr => by
      cases t with
      | symHole sh => cases sh <;> exact hr
      | absHole _ _ _ => exact hr
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
    intro ℓ' t₁ snap hf ht hr
    obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres ℓ' t₁ snap (hfl_strip Ω ℓ' t₁ hf ht) ht (hr_strip Ω t₁ ℓ' snap ht hr)
    exact ⟨t₂, hfl_lift Ω_fin ℓ' t₂ hf₂ ht₂, ht₂, hr_lift Ω_fin t₂ ℓ' snap ht₂ hr₂⟩
  have heval_g : ∀ {v τ a},
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω_fin.withGhostStaticLoans extShrLoans) vals_symB v τ a :=
    sp_evalSymVal_fin_congr hshr_pres_g (by simp [SymState.withGhostStaticLoans, hstat_fin])
      (fun _ _ _ h => h) (fun _ _ _ h => h)
  have hplug_bsh : ∀ (ℓ' : LLBC.Loan) (ty_b : SymTy) (C : SymValCtx) (v_old : SymVal),
      symValContainsBorrowShrTy ℓ' ty_b v_old → symValContainsBorrowShrTy ℓ' ty_b (C.plug v_old) := by
    intro ℓ' ty_b C v_old h; induction C with
    | hole => exact h
    | box _ ih => exact .box ih
    | borrowMut _ _ ih => exact .borrowMut ih
    | loanShr _ _ ih => exact .loanShr ih
    | tuple pre _ post ih => exact .tuple (by simp) ih
    | variant _ _ _ pre _ post ih => exact .variant (by simp) ih
    | array _ pre _ post ih => exact .array (by simp) ih
    | slice _ pre _ post ih => exact .slice (by simp) ih
  have hprops := sp_splitPending_entries_props isDag (ts.flatMap SplitPendingTarget.R_reg)
  have hvin_bsh : ∀ ℓ' ty_b, (AbsProjEntry.borrowShr ℓ' ty_b ∈ outerEs ∨ ∃ p ∈ pipes, AbsProjEntry.borrowShr ℓ' ty_b ∈ p.2.1) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
      (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ' ty_b v) := by
    intro ℓ' ty_b hm
    have hty_v : symValContainsBorrowShrTy ℓ' ty_b v_inner := by
      rcases hm with ho | ⟨p, hp, hpe⟩
      · exact (sp_borrowShrEntry_mem_containsBorrowShrTy isDag (ts.flatMap SplitPendingTarget.R_reg) ℓ' ty_b v_inner ty_in).2 outerEs hve ho
      · obtain ⟨t, _, _, hpt⟩ := hpipes_ts.2 p hp
        exact (sp_borrowShrEntry_mem_containsBorrowShrTy isDag t.R_reg ℓ' ty_b v_inner ty_in).1 (hpt ▸ hpe)
    rcases cntWrite?_root_replace hbor (SymHole.write?_read?_self hbor) with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · exact Or.inl ⟨x, _, hx, hplug_bsh ℓ' ty_b h_bor.ctx (.borrowMut ℓ v_inner) (.borrowMut hty_v)⟩
    · exact Or.inr ⟨u, _, hu, hplug_bsh ℓ' ty_b h_bor.ctx (.borrowMut ℓ v_inner) (.borrowMut hty_v)⟩
  refine
    { staticSigValid := fun gid entry hsg => by simpa [SymState.getStaticLoan?, hstat_fin] using hcoh.staticSigValid gid entry hsg
      staticLoansWf := by simpa [hstat_fin] using hcoh.staticLoansWf
      symCoherent := fun σ τ' h => hcoh.symCoherent σ τ' (hsub.2.2.1 σ τ' h)
      symBCoherent := fun σ τ' h => by
        rcases hcoh.symBCoherent σ τ' (hsub.2.2.2.1 σ τ' h) with
          ⟨e, a_l1, heq, hg, horig, hval, hev⟩ |
          ⟨el, len, e, a_sl, a_arr, heq, ht, heq_er, hg, hsl, harr, hl, hc, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, hg, horig, hval, heval_g hev⟩
        · exact Or.inr ⟨el, len, e, a_sl, a_arr, heq, ht, heq_er, hg, hsl, harr, hl, hc, heval_g hev⟩
      symBPlainSymCoherent := fun σ_b e σ τ₀ hcb hg hm =>
        hcoh.symBPlainSymCoherent σ_b e σ τ₀ (hsub.2.2.2.2.1 σ_b hcb) hg hm
      symBInnerCoherent := fun σ_b e hcb hg =>
        cb_symBInnerCoherent_congr_eval heval_g e.inner e.valSym e.origTy
          (hcoh.symBInnerCoherent σ_b e (hsub.2.2.2.2.1 σ_b hcb) hg)
      pinCoherent := fun ℓ_root snap H a_hi w u ⟨sh, hr⟩ hpin => by
        have hr1 : sh.read? Ω₁ = some (.loanShr ℓ_root snap) := by
          cases sh <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_fin, han_fin] using hr
        obtain ⟨sh₀, snap₀, hr₀⟩ := hsub.2.2.2.2.2.1 ℓ_root ⟨sh, snap, hr⟩
        obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ_root snap₀ H a_hi w u ⟨sh₀, hr₀⟩ hpin
        exact ⟨τ_s, hres, a_l1, hrel, heval_Ω hev⟩
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ' ty_b τ hocc heq hcar => by
        have hocc_Ω :
            (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
            (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
            (∃ A ∈ Ω.abs, (.borrowShr ℓ' ty_b ∈ A.entries) ∨
              (∃ ℓ₀ v, .loanShr ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
              (∃ ℓ₀ v, .borrowMut ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ' ty_b v)) := by
          rcases hocc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hb⟩
          · rcases cntWrite?_root_replace hbor hupd₁ with ⟨y, _, _, hy, rfl, h1⟩ | ⟨_, _, _, _, rfl, h1⟩
            · have hx1 : Ω₁.getLocal? x = some (.live v) := by simpa [SymState.getLocal?, hloc_fin] using hx
              rw [h1] at hx1; by_cases hxy : x = y
              · subst hxy; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hx1; subst hx1
                exact Or.inl ⟨x, _, hy, cb_plug_ind_sub (symValContainsBorrowShrTy ℓ' ty_b)
                  (fun | .box h => h) (fun | .borrowMut h => h) (fun | .loanShr h => h)
                  (fun | .tuple hm h => ⟨_, hm, h⟩) (fun | .variant hm h => ⟨_, hm, h⟩)
                  (fun | .array hm h => ⟨_, hm, h⟩) (fun | .slice hm h => ⟨_, hm, h⟩)
                  .box .borrowMut .loanShr .tuple .variant .array .slice (fun h => by cases h) h_bor.ctx hv⟩
              · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hxy)] at hx1; exact Or.inl ⟨x, v, hx1, hv⟩
            · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc_fin, h1] using hx, hv⟩
          · rcases cntWrite?_root_replace hbor hupd₁ with ⟨_, _, _, _, rfl, h1⟩ | ⟨w, _, _, hw, rfl, h1⟩
            · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, han_fin, h1] using hu, hv⟩)
            · have hu1 : Ω₁.getAnon? u = some v := by simpa [SymState.getAnon?, han_fin] using hu
              rw [h1] at hu1; by_cases huw : u = w
              · subst huw; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu1; subst hu1
                exact Or.inr (Or.inl ⟨u, _, hw, cb_plug_ind_sub (symValContainsBorrowShrTy ℓ' ty_b)
                  (fun | .box h => h) (fun | .borrowMut h => h) (fun | .loanShr h => h)
                  (fun | .tuple hm h => ⟨_, hm, h⟩) (fun | .variant hm h => ⟨_, hm, h⟩)
                  (fun | .array hm h => ⟨_, hm, h⟩) (fun | .slice hm h => ⟨_, hm, h⟩)
                  .box .borrowMut .loanShr .tuple .variant .array .slice (fun h => by cases h) h_bor.ctx hv⟩)
              · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huw)] at hu1; exact Or.inr (Or.inl ⟨u, v, hu1, hv⟩)
          · rcases hb with h_bs | ⟨ℓ₀, v₀, he, hm⟩ | ⟨ℓ₀, v₀, he, hm⟩
            · rcases hsub.1 B hB (.borrowShr ℓ' ty_b) h_bs with ⟨A, hA, heA⟩ | hnew
              · exact Or.inr (Or.inr ⟨A, hA, Or.inl heA⟩)
              · rcases hvin_bsh ℓ' ty_b hnew with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (Or.inl h2)
            · rcases hsub.1 B hB (.loanShr ℓ₀ v₀) he with ⟨A, hA, heA⟩ | hnew
              · exact Or.inr (Or.inr ⟨A, hA, Or.inr (Or.inl ⟨ℓ₀, v₀, heA, hm⟩)⟩)
              · exfalso
                rcases hnew with ho | ⟨p, hp, hpe⟩
                · exact ((hprops _ v_inner ty_in).1 hok outerEs hve _ ho).1.2 ℓ₀ v₀ rfl
                · obtain ⟨t, _, _, hpt⟩ := hpipes_ts.2 p hp
                  exact ((hprops t.R_reg v_inner ty_in).2 _ (hpt ▸ hpe)).1.2 ℓ₀ v₀ rfl
            · rcases hsub.1 B hB (.borrowMut ℓ₀ v₀) he with ⟨A, hA, heA⟩ | hnew
              · exact Or.inr (Or.inr ⟨A, hA, Or.inr (Or.inr ⟨ℓ₀, v₀, heA, hm⟩)⟩)
              · exfalso
                have he_ig : ∃ ty_i, v₀ = .ignored ty_i := by
                  rcases hnew with ho | ⟨p, hp, hpe⟩
                  · exact ((hprops _ v_inner ty_in).1 hok outerEs hve _ ho).1.1 ℓ₀ v₀ rfl
                  · obtain ⟨t, _, _, hpt⟩ := hpipes_ts.2 p hp
                    exact ((hprops t.R_reg v_inner ty_in).2 _ (hpt ▸ hpe)).1.1 ℓ₀ v₀ rfl
                obtain ⟨ty_i, rfl⟩ := he_ig; cases hm
        rcases hcoh.shrLoanSnapEval ℓ' ty_b τ hocc_Ω heq hcar with
          ⟨t_loan, snap, hf, ht, hr, a_sn, hev⟩ | hglob | ⟨ty_s, a_st, hs, hng, hgt, heqr, hcr⟩
        · obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres ℓ' t_loan snap hf ht hr
          exact Or.inl ⟨t₂, snap, hf₂, ht₂, hr₂, a_sn, heval_Ω hev⟩
        · exact Or.inr (Or.inl hglob)
        · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, hstat_fin] using hs, hng,
            by rw [henv_vals]; exact hgt, heqr, hcr⟩)
      resLoanSnapEval := fun ℓ' ty_b τ hocc heq hcar => by
        have hocc_Ω :
            (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ' ty_b v) ∨
            (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ' ty_b v) := by
          rcases hocc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩
          · rcases cntWrite?_root_replace hbor hupd₁ with ⟨y, _, _, hy, rfl, h1⟩ | ⟨_, _, _, _, rfl, h1⟩
            · have hx1 : Ω₁.getLocal? x = some (.live v) := by simpa [SymState.getLocal?, hloc_fin] using hx
              rw [h1] at hx1; by_cases hxy : x = y
              · subst hxy; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hx1; subst hx1
                exact Or.inl ⟨x, _, hy, cb_plug_ind_sub (symValContainsBorrowResTy ℓ' ty_b)
                  (fun | .box h => h) (fun | .borrowMut h => h) (fun | .loanShr h => h)
                  (fun | .tuple hm h => ⟨_, hm, h⟩) (fun | .variant hm h => ⟨_, hm, h⟩)
                  (fun | .array hm h => ⟨_, hm, h⟩) (fun | .slice hm h => ⟨_, hm, h⟩)
                  .box .borrowMut .loanShr .tuple .variant .array .slice (fun h => by cases h) h_bor.ctx hv⟩
              · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hxy)] at hx1; exact Or.inl ⟨x, v, hx1, hv⟩
            · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc_fin, h1] using hx, hv⟩
          · rcases cntWrite?_root_replace hbor hupd₁ with ⟨_, _, _, _, rfl, h1⟩ | ⟨w, _, _, hw, rfl, h1⟩
            · exact Or.inr ⟨u, v, by simpa [SymState.getAnon?, han_fin, h1] using hu, hv⟩
            · have hu1 : Ω₁.getAnon? u = some v := by simpa [SymState.getAnon?, han_fin] using hu
              rw [h1] at hu1; by_cases huw : u = w
              · subst huw; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu1; subst hu1
                exact Or.inr ⟨u, _, hw, cb_plug_ind_sub (symValContainsBorrowResTy ℓ' ty_b)
                  (fun | .box h => h) (fun | .borrowMut h => h) (fun | .loanShr h => h)
                  (fun | .tuple hm h => ⟨_, hm, h⟩) (fun | .variant hm h => ⟨_, hm, h⟩)
                  (fun | .array hm h => ⟨_, hm, h⟩) (fun | .slice hm h => ⟨_, hm, h⟩)
                  .box .borrowMut .loanShr .tuple .variant .array .slice (fun h => by cases h) h_bor.ctx hv⟩
              · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huw)] at hu1; exact Or.inr ⟨u, v, hu1, hv⟩
        obtain ⟨t_loan, snap, hf, ht, hr, a_sn, hev⟩ := hcoh.resLoanSnapEval ℓ' ty_b τ hocc_Ω heq hcar
        obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres ℓ' t_loan snap hf ht hr
        exact ⟨t₂, snap, hf₂, ht₂, hr₂, a_sn, heval_Ω hev⟩ }

private theorem sp_extRootLoanMapInj_fin
    {ext : ExtSigEnv} {Ω Ω₁ Ω_fin : SymState} {sglob : StaticGlobalEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {outerEs : List AbsProjEntry}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    {ts : List SplitPendingTarget}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons)
    (hstat_fin : Ω_fin.staticLoans = Ω.staticLoans)
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hnoloan_vin : v_inner.hasLoans = false)
    (isDag : Bool)
    (hok : (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in
      else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in) = true)
    (hve : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1
      else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1) = some outerEs)
    (hpipes_ts : pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
      ∀ p ∈ pipes, ∃ t ∈ ts, p.1 = t.pipeId ∧ p.2.1 = (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2
        else (splitPendingByTy t.R_reg v_inner ty_in).2))
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 })
    (hinj : ExtRootLoanMapInj ext Ω sglob L) :
    ExtRootLoanMapInj ext Ω_fin sglob L := by
  have hsub := sp_state_sub_preds hnd hloc_fin han_fin houter_loan hbor hupd₁ hnoloan_vin
    isDag hok hve hpipes_ts hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  refine hinj.mono (fun _ _ ty h => by simpa [SymState.getStaticLoan?, hstat_fin] using h) ?_ ?_ hsub.2.2.2.2.2.1 hsub.2.2.2.2.2.2.1
  · intro ℓ' hr; rcases hr with h1 | ⟨e, he, hid, hs⟩ | h3 | ⟨hl, hm⟩
    · exact Or.inl (hsub.2.2.2.2.2.1 ℓ' h1)
    · exact Or.inr (Or.inl ⟨e, he, hid, by simpa [SymState.getStaticLoan?, hstat_fin] using hs⟩)
    · exact Or.inr (Or.inr (Or.inl (hsub.2.2.2.2.2.2.2.1 ℓ' h3)))
    · exact Or.inr (Or.inr (Or.inr ⟨hl, hsub.2.2.2.2.2.2.2.2 ℓ' hm⟩))
  · intro ℓ' hr; rcases hr with h1 | h2 | ⟨hl, hm⟩
    · exact Or.inl (hsub.2.2.2.2.2.1 ℓ' h1)
    · exact Or.inr (Or.inl (hsub.2.2.2.2.2.2.2.1 ℓ' h2))
    · exact Or.inr (Or.inr ⟨hl, hsub.2.2.2.2.2.2.2.2 ℓ' hm⟩)

private theorem sp_unique_loanMut_in_abs {krate : Crate} {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv}
    {Ω : SymState} (hwf : StateWF krate opaqueAdts ext Ω)
    {A₁ A₂ : RegionAbs} (hA₁ : A₁ ∈ Ω.abs) (hA₂ : A₂ ∈ Ω.abs)
    {ℓ : LLBC.Loan} {ty₁ ty₂ : SymTy}
    (hm₁ : .loanMut ℓ ty₁ ∈ A₁.entries) (hm₂ : .loanMut ℓ ty₂ ∈ A₂.entries) :
    A₁.id = A₂.id ∧ ty₁ = ty₂ := by
  have hle := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.partialWF.uniqueLoanDefs ℓ
  rw [SymState.count_allLoanDefs_eq] at hle
  have hsub_A : ∀ A : RegionAbs, (A.entries.flatMap (fun e => match e with | .loanMut ℓ₀ _ => [ℓ₀] | _ => [])).count ℓ ≤ (loansInAbs A).count ℓ := by
    intro A; dsimp only [loansInAbs]; induction A.entries with | nil => simp | cons e es ih =>
      cases e <;> simp only [List.flatMap_cons, List.count_append, loansInAbsEntry] at ih ⊢ <;> omega
  by_cases hid : A₁.id = A₂.id
  · have hA_eq : A₁ = A₂ := by
      have h1 := sp_list_mem_find?_id hwf.partialWF.allUniqueAbs hA₁
      have h2 := sp_list_mem_find?_id hwf.partialWF.allUniqueAbs hA₂
      rw [hid, h2] at h1; cases h1; rfl
    subst hA_eq
    refine ⟨hid, ?_⟩
    by_cases hty : ty₁ = ty₂
    · exact hty
    · exfalso
      obtain ⟨p₁, p₂, hsp⟩ := List.append_of_mem hm₁
      have hmem₂ : AbsProjEntry.loanMut ℓ ty₂ ∈ p₁ ++ p₂ := by
        rw [hsp, List.mem_append, List.mem_cons] at hm₂
        rcases hm₂ with h1 | h_eq | h2
        · exact List.mem_append_left _ h1
        · injection h_eq with _ heq; exact absurd heq.symm hty
        · exact List.mem_append_right _ h2
      have hc : 2 ≤ (A₁.entries.flatMap (fun e => match e with | .loanMut ℓ₀ _ => [ℓ₀] | _ => [])).count ℓ := by
        rw [hsp, List.flatMap_append, List.flatMap_cons, List.count_append, List.count_append]
        have hpos : 1 ≤ ((p₁ ++ p₂).flatMap (fun e => match e with | .loanMut ℓ₀ _ => [ℓ₀] | _ => [])).count ℓ := by
          obtain ⟨q₁, q₂, hsp'⟩ := List.append_of_mem hmem₂
          rw [hsp', List.flatMap_append, List.flatMap_cons, List.count_append, List.count_append]; simp
        have hc1 : (p₁.flatMap (fun e => match e with | .loanMut ℓ₀ _ => [ℓ₀] | _ => [])).count ℓ +
            (p₂.flatMap (fun e => match e with | .loanMut ℓ₀ _ => [ℓ₀] | _ => [])).count ℓ =
            ((p₁ ++ p₂).flatMap (fun e => match e with | .loanMut ℓ₀ _ => [ℓ₀] | _ => [])).count ℓ := by
          rw [List.flatMap_append, List.count_append]
        have hself : ([ℓ] : List LLBC.Loan).count ℓ = 1 := by simp
        dsimp only; rw [hself]; omega
      obtain ⟨q₁, q₂, hspA⟩ := List.append_of_mem hA₁
      have hsub1 := hsub_A A₁
      rw [hspA, List.flatMap_append, List.flatMap_cons, List.count_append, List.count_append] at hle; omega
  · exfalso
    obtain ⟨q₁, q₂, hspA⟩ := List.append_of_mem hA₁
    have hA₂_in : A₂ ∈ q₁ ++ q₂ := by
      rw [hspA, List.mem_append, List.mem_cons] at hA₂
      rcases hA₂ with h1 | rfl | h2
      · exact List.mem_append_left _ h1
      · exact absurd rfl hid
      · exact List.mem_append_right _ h2
    obtain ⟨r₁, r₂, hspB⟩ := List.append_of_mem hA₂_in
    have hcnt_1 : 1 ≤ (loansInAbs A₁).count ℓ := by
      have h1 : 1 ≤ (A₁.entries.flatMap (fun e => match e with | .loanMut ℓ₀ _ => [ℓ₀] | _ => [])).count ℓ := by
        obtain ⟨p₁, p₂, hsp⟩ := List.append_of_mem hm₁
        rw [hsp, List.flatMap_append, List.flatMap_cons, List.count_append, List.count_append]; simp
      have := hsub_A A₁; omega
    have hcnt_2 : 1 ≤ (loansInAbs A₂).count ℓ := by
      have h1 : 1 ≤ (A₂.entries.flatMap (fun e => match e with | .loanMut ℓ₀ _ => [ℓ₀] | _ => [])).count ℓ := by
        obtain ⟨p₁, p₂, hsp⟩ := List.append_of_mem hm₂
        rw [hsp, List.flatMap_append, List.flatMap_cons, List.count_append, List.count_append]; simp
      have := hsub_A A₂; omega
    have hsum_q : ((q₁ ++ q₂).flatMap loansInAbs).count ℓ = (q₁.flatMap loansInAbs).count ℓ + (q₂.flatMap loansInAbs).count ℓ := by
      rw [List.flatMap_append, List.count_append]
    have hpos_q : 1 ≤ ((q₁ ++ q₂).flatMap loansInAbs).count ℓ := by
      rw [hspB, List.flatMap_append, List.flatMap_cons, List.count_append, List.count_append]; omega
    rw [hspA, List.flatMap_append, List.flatMap_cons, List.count_append, List.count_append] at hle; omega

theorem sp_outerEs_no_borrowMut (isDag : Bool) (R : List RegionVar) :
    ∀ (v : SymVal) (ty : SymTy) {outerEs : List AbsProjEntry},
      (if isDag then splitPendingArgOKDag R v ty else splitPendingArgOK R v ty) = true →
      valToAbsEntries? (if isDag then (splitPendingByTyDag R v ty).1 else (splitPendingByTy R v ty).1) = some outerEs →
      ∀ ℓ₀ v₀, AbsProjEntry.borrowMut ℓ₀ v₀ ∉ outerEs := by
  have hvalList : ∀ {α : Type _} (g : α → SymVal × SymTy) (xs : List α) (es : List AbsProjEntry) ℓ₀ v₀,
      (∀ x ∈ xs, ∀ es_x, valToAbsEntries? (if isDag then (splitPendingByTyDag R (g x).1 (g x).2).1
        else (splitPendingByTy R (g x).1 (g x).2).1) = some es_x → AbsProjEntry.borrowMut ℓ₀ v₀ ∉ es_x) →
      valListToAbsEntries? (xs.map fun x => if isDag then (splitPendingByTyDag R (g x).1 (g x).2).1
        else (splitPendingByTy R (g x).1 (g x).2).1) = some es →
      AbsProjEntry.borrowMut ℓ₀ v₀ ∉ es := by
    intro α g xs; induction xs with
    | nil => intro es _ _ _ h hm; simp [valListToAbsEntries?] at h; subst h; cases hm
    | cons x xs ih =>
      intro es ℓ₀ v₀ hind h hm; simp only [List.map_cons] at h; rw [valListToAbsEntries?.eq_def] at h
      cases hx : valToAbsEntries? _ with | none => simp [hx] at h | some ex =>
        cases hxs : valListToAbsEntries? _ with | none => simp [hx, hxs] at h | some exs =>
          simp only [hx, hxs, Option.bind_some, Pure.pure, Option.pure_def, Option.some.injEq] at h; subst h
          rcases List.mem_append.mp hm with h1 | h2
          · exact hind x (.head _) ex hx h1
          · exact ih exs ℓ₀ v₀ (fun z hz => hind z (.tail _ hz)) hxs h2
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | sym _ _ | loanMut _ _ =>
    intro ty outerEs _ hve ℓ₀ v₀ hm
    have hve' : valToAbsEntries? _ = some outerEs := by cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag] using hve
    cases ‹SymVal› <;> simp [valToAbsEntries?] at hve' <;> subst hve' <;> rcases hm with h | h <;> cases h
  | boxDerefPtr _ _ | bot _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ | variant _ _ _ _ =>
    intro ty _ hok; cases ty <;> cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | borrowShr _ _ =>
    intro ty outerEs hok hve _ _ hm; cases ty with
    | ref _ _ rk =>
      cases rk <;> cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
      · simp [splitPendingByTy, hok.1.1, valToAbsEntries?] at hve; subst hve; cases hm
      · simp [splitPendingByTyDag, hok.1.1, valToAbsEntries?] at hve; subst hve; cases hm
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | symB _ _ =>
    intro ty outerEs _ hve _ _ hm
    cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve <;>
      split at hve <;> simp only [valToAbsEntries?] at hve <;> try (split at hve) <;>
      subst hve <;> rcases hm with h | h <;> cases h
  | box w ih =>
    intro ty outerEs hok hve ℓ₀ v₀ hm; cases ty with
    | box ty' =>
      exact ih ty' (by cases isDag <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using hok)
        (by cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag, valToAbsEntries?] using hve) ℓ₀ v₀ hm
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | borrowMut _ w ih =>
    intro ty outerEs hok hve ℓ₀ v₀ hm; cases ty with
    | ref _ ty' rk =>
      cases rk with
      | Shared => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
      | Mut =>
        have hok' : R.contains _ = true ∧ (if isDag then splitPendingArgOKDag R w ty' else splitPendingArgOK R w ty') = true := by
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at hok <;>
            exact ⟨hok.1.1, hok.2⟩
        exact ih ty' hok'.2 (by cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag, hok'.1] using hve) ℓ₀ v₀ hm
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | tuple vs ih =>
    intro ty outerEs hok hve ℓ₀ v₀ hm; cases ty with
    | tuple ts =>
      have hve_l : valListToAbsEntries? ((vs.attach.zip ts).map fun p =>
          if isDag then (splitPendingByTyDag R p.1.1 p.2).1 else (splitPendingByTy R p.1.1 p.2).1) = some outerEs := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve <;>
          (rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def] using hve)
      refine hvalList (fun p : {x // x ∈ vs} × SymTy => (p.1.1, p.2)) (vs.attach.zip ts) outerEs ℓ₀ v₀ ?_ hve_l hm
      intro ⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩ hmem es_x hv_x
      have hok_x : (if isDag then splitPendingArgOKDag R vᵢ tᵢ else splitPendingArgOK R vᵢ tᵢ) = true := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at hok
        · exact hok.2 _ hmem
        · exact hok.2 _ hmem
      exact ih vᵢ hvᵢ tᵢ hok_x hv_x ℓ₀ v₀
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | array _ vs ih =>
    intro ty outerEs hok hve ℓ₀ v₀ hm; cases ty with
    | array ty' _ =>
      have hve_l : valListToAbsEntries? (vs.attach.map fun p =>
          if isDag then (splitPendingByTyDag R p.1 ty').1 else (splitPendingByTy R p.1 ty').1) = some outerEs := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve <;>
          (rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def] using hve)
      refine hvalList (fun p : {x // x ∈ vs} => (p.1, ty')) vs.attach outerEs ℓ₀ v₀ ?_ hve_l hm
      intro ⟨vᵢ, hvᵢ⟩ hmem es_x hv_x
      have hok_x : (if isDag then splitPendingArgOKDag R vᵢ ty' else splitPendingArgOK R vᵢ ty') = true := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at hok
        · exact hok.2 _ hmem
        · exact hok.2 _ hmem
      exact ih vᵢ hvᵢ ty' hok_x hv_x ℓ₀ v₀
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | slice _ vs ih =>
    intro ty outerEs hok hve ℓ₀ v₀ hm; cases ty with
    | slice ty' =>
      have hve_l : valListToAbsEntries? (vs.attach.map fun p =>
          if isDag then (splitPendingByTyDag R p.1 ty').1 else (splitPendingByTy R p.1 ty').1) = some outerEs := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve <;>
          (rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def] using hve)
      refine hvalList (fun p : {x // x ∈ vs} => (p.1, ty')) vs.attach outerEs ℓ₀ v₀ ?_ hve_l hm
      intro ⟨vᵢ, hvᵢ⟩ hmem es_x hv_x
      have hok_x : (if isDag then splitPendingArgOKDag R vᵢ ty' else splitPendingArgOK R vᵢ ty') = true := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at hok
        · exact hok _ hmem
        · exact hok _ hmem
      exact ih vᵢ hvᵢ ty' hok_x hv_x ℓ₀ v₀
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok

private theorem sp_charonWireCoherent_fin
    {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {Ω Ω₁ Ω_fin : SymState} {env_exec env_fin : SymExecEnv ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    {srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes}
    (hsrCoh : CharonSlotResWitCoherent sc γt Ω env_exec wit srWit)
    (hwf : StateWF krate opaqueAdts ext Ω)
    {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {outerEs : List AbsProjEntry}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    {ts : List SplitPendingTarget} {ectx' : EdgeResCtx sc.ctx GF}
    (henv_orig : env_fin.innerOrigin = env_exec.innerOrigin)
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hborTy : ty_in.hasBorrows = true)
    (hvalid : v_inner.canSplitPendingMut = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hnoloan_vin : v_inner.hasLoans = false)
    (isDag : Bool) (hts_nd : (ts.map SplitPendingTarget.pipeId).Nodup)
    (hok : (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in
      else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in) = true)
    (hve : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1
      else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1) = some outerEs)
    (hpipes_ts : pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
      ∀ p ∈ pipes, ∃ t ∈ ts, p.1 = t.pipeId ∧ p.2.1 = (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2
        else (splitPendingByTy t.R_reg v_inner ty_in).2))
    (hcount_pipes : ∀ t ∈ ts, ∀ r ∈ t.R_reg, Ω.abs.countP (fun A_c => A_c.parents.contains outerId && A_c.regions.contains r) == 1)
    (hpipe_regs : ∀ t ∈ ts, ∃ A_p, Ω.findAbs? t.pipeId = some A_p ∧ (∀ r ∈ t.R_reg, r ∈ A_p.regions) ∧ outerId ∈ A_p.parents)
    (hcover_regs : ∃ A_outer, Ω.findAbs? outerId = some A_outer ∧
      ∀ r ∈ ty_in.allRegions, r ≠ .erased → (ty_in.giveBackSlotTy? [r]).isSome → r ∈ A_outer.regions ++ ts.flatMap SplitPendingTarget.R_reg)
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 })
    (hectxs : ectx' = dagSplitPending_ectx_removeInner wit.ectx (env_exec.innerOrigin ℓ) ts (some ty_in))
    (hwire : CharonWireCoherent Ω env_exec.innerOrigin wit.ectx) :
    CharonWireCoherent Ω_fin env_fin.innerOrigin ectx' := by
  have hnd := hwf.partialWF.allUniqueAbs
  have houter_fa : ∃ A_o, Ω.findAbs? outerId = some A_o ∧ A_o.entries[idx]? = some (.loanMut ℓ ty_in) := by
    dsimp only [SymLoanTarget.read?] at houter_loan
    cases hfa : Ω.findAbs? outerId with | none => simp [hfa] at houter_loan | some A_o =>
      rw [hfa] at houter_loan; cases he : A_o.entries[idx]? with | none => simp [he] at houter_loan | some e =>
        rw [he] at houter_loan; cases e with
        | loanMut ℓ' ty' =>
          simp only [AbsProjEntry.loanVal?, SymValCtx.extract?, Option.bind_some, Option.some.injEq, SymVal.loanMut.injEq] at houter_loan
          obtain ⟨rfl, rfl⟩ := houter_loan; exact ⟨A_o, rfl, he⟩
        | _ => simp [AbsProjEntry.loanVal?] at houter_loan
  obtain ⟨A_o, hfa_o, hget_o⟩ := houter_fa
  have hlt_o : idx < A_o.entries.length := (List.getElem?_eq_some_iff.mp hget_o).1
  have habs_back := sp_abs_of_fin_mem hnd hfa_o hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  have habs_fwd := sp_abs_of_old_mem hnd hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  have hprops := sp_splitPending_entries_props isDag (ts.flatMap SplitPendingTarget.R_reg)
  have hloan_back : ∀ B ∈ Ω_fin.abs, ∀ ℓ₁ ty₁, .loanMut ℓ₁ ty₁ ∈ B.entries →
      ∃ A ∈ Ω.abs, A.id = B.id ∧ A.parents = B.parents ∧ A.regions = B.regions ∧ .loanMut ℓ₁ ty₁ ∈ A.entries ∧
        (A.id = outerId → ℓ₁ ≠ ℓ) := fun B hB ℓ₁ ty₁ hm => by
    obtain ⟨A, hA, hid, hpar, hreg, _, hcase⟩ := habs_back B hB
    rcases hcase with ⟨hao, rfl, hBe⟩ | ⟨p, hp, hap, hBe⟩ | ⟨hao, _, rfl⟩
    · rw [hBe, List.mem_append, List.mem_append] at hm
      rcases hm with (h1 | h2) | h3
      · refine ⟨A_o, hA, hid.symm, hpar.symm, hreg.symm, List.take_subset idx _ h1, fun _ he => ?_⟩
        subst he
        have hle := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.partialWF.uniqueLoanDefs ℓ
        rw [SymState.count_allLoanDefs_eq] at hle
        have hm1 : ℓ ∈ (A_o.entries.take idx).flatMap mutLoansInAbsEntry := List.mem_flatMap.mpr ⟨.loanMut ℓ ty₁, h1, by simp [mutLoansInAbsEntry]⟩
        have hdrop : A_o.entries.drop idx = .loanMut ℓ ty_in :: A_o.entries.drop (idx + 1) := by
          rw [List.drop_eq_getElem_cons hlt_o, (List.getElem?_eq_some_iff.mp hget_o).2]
        have hm2 : ℓ ∈ (A_o.entries.drop idx).flatMap mutLoansInAbsEntry := by rw [hdrop]; simp [mutLoansInAbsEntry]
        have hc : 2 ≤ (A_o.entries.flatMap mutLoansInAbsEntry).count ℓ := by
          conv => rhs; rw [← List.take_append_drop idx A_o.entries, List.flatMap_append, List.count_append]
          have := List.count_pos_iff.mpr hm1; have := List.count_pos_iff.mpr hm2; omega
        have hc_abs : 2 ≤ (Ω.abs.flatMap loansInAbs).count ℓ := by
          obtain ⟨q1, q2, hsp⟩ := List.append_of_mem hA
          have hsub : (A_o.entries.flatMap mutLoansInAbsEntry).count ℓ ≤ (loansInAbs A_o).count ℓ := by
            dsimp only [loansInAbs]; clear hc hm1 hm2 hdrop; induction A_o.entries with | nil => simp | cons e es ih =>
              cases e <;> simp only [List.flatMap_cons, List.count_append, loansInAbsEntry, mutLoansInAbsEntry] at ih ⊢ <;> omega
          rw [hsp, List.flatMap_append, List.flatMap_cons, List.count_append, List.count_append]; omega
        omega
      · exact absurd h2 (fun hm' => ((hprops _ v_inner ty_in).1 hok outerEs hve _ hm').2.1 hnoloan_vin ℓ₁ ty₁ rfl)
      · refine ⟨A_o, hA, hid.symm, hpar.symm, hreg.symm, List.drop_subset (idx + 1) _ h3, fun _ he => ?_⟩
        subst he
        have hle := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.partialWF.uniqueLoanDefs ℓ
        rw [SymState.count_allLoanDefs_eq] at hle
        have hget_m : A_o.entries[idx]? = some (.loanMut ℓ ty_in) := hget_o
        have htake : (A_o.entries.take (idx + 1)).flatMap mutLoansInAbsEntry =
            (A_o.entries.take idx).flatMap mutLoansInAbsEntry ++ [ℓ] := by
          rw [List.take_add_one, hget_o]; simp [List.flatMap_append, mutLoansInAbsEntry]
        have hm1 : ℓ ∈ (A_o.entries.take (idx + 1)).flatMap mutLoansInAbsEntry := by rw [htake]; simp
        have hm2 : ℓ ∈ (A_o.entries.drop (idx + 1)).flatMap mutLoansInAbsEntry := List.mem_flatMap.mpr ⟨.loanMut ℓ ty₁, h3, by simp [mutLoansInAbsEntry]⟩
        have hc : 2 ≤ (A_o.entries.flatMap mutLoansInAbsEntry).count ℓ := by
          conv => rhs; rw [← List.take_append_drop (idx + 1) A_o.entries, List.flatMap_append, List.count_append]
          have := List.count_pos_iff.mpr hm1; have := List.count_pos_iff.mpr hm2; omega
        have hc_abs : 2 ≤ (Ω.abs.flatMap loansInAbs).count ℓ := by
          obtain ⟨q1, q2, hsp⟩ := List.append_of_mem hA
          have hsub : (A_o.entries.flatMap mutLoansInAbsEntry).count ℓ ≤ (loansInAbs A_o).count ℓ := by
            dsimp only [loansInAbs]; clear hc hm1 hm2 htake; induction A_o.entries with | nil => simp | cons e es ih =>
              cases e <;> simp only [List.flatMap_cons, List.count_append, loansInAbsEntry, mutLoansInAbsEntry] at ih ⊢ <;> omega
          rw [hsp, List.flatMap_append, List.flatMap_cons, List.count_append, List.count_append]; omega
        omega
    · rw [hBe, List.mem_append] at hm
      rcases hm with h1 | h2
      · exact ⟨A, hA, hid.symm, hpar.symm, hreg.symm, h1, fun h => absurd h hao⟩
      · obtain ⟨t, _, _, hpt⟩ := hpipes_ts.2 p hp
        exact absurd h2 (fun hm' => ((hprops t.R_reg v_inner ty_in).2 _ (hpt ▸ hm')).2.1 ℓ₁ ty₁ rfl)
    · exact ⟨A, hA, hid.symm, hpar.symm, hreg.symm, hm, fun h => absurd h hao⟩
  have hbor_fwd : ∀ A ∈ Ω.abs, ∀ ℓ₀ v₀, .borrowMut ℓ₀ v₀ ∈ A.entries →
      ∃ B ∈ Ω_fin.abs, B.id = A.id ∧ B.parents = A.parents ∧ B.regions = A.regions ∧ B.canEnd = A.canEnd ∧ .borrowMut ℓ₀ v₀ ∈ B.entries := by
    intro A hA ℓ₀ v₀ hm
    obtain ⟨B, hBm, hid, hpar, hreg, hcan, hcase⟩ := habs_fwd A hA
    refine ⟨B, hBm, hid, hpar, hreg, hcan, ?_⟩
    rcases hcase with ⟨hao, hBe⟩ | ⟨_, _, _, hBe⟩ | ⟨_, _, rfl⟩
    · have hA_eq : A = A_o := by have h1 := sp_list_mem_find?_id hnd hA; rw [hao, hfa_o] at h1; cases h1; rfl
      subst hA_eq
      have hsp := List.take_append_drop idx A_o.entries
      have hdp : A_o.entries.drop idx = .loanMut ℓ ty_in :: A_o.entries.drop (idx + 1) := by
        rw [List.drop_eq_getElem_cons hlt_o, (List.getElem?_eq_some_iff.mp hget_o).2]
      rw [← hsp, hdp, List.mem_append, List.mem_cons] at hm
      rcases hm with h1 | hc | h2
      · exact hBe ▸ List.mem_append_left _ (List.mem_append_left _ h1)
      · cases hc
      · exact hBe ▸ List.mem_append_right _ h2
    · exact hBe ▸ List.mem_append_left _ hm
    · exact hm
  have hts_inj : ∀ t₁ ∈ ts, ∀ t₂ ∈ ts, t₁.pipeId = t₂.pipeId → t₁ = t₂ := fun t₁ ht₁ t₂ ht₂ he => by
    obtain ⟨a, b, hsp⟩ := List.append_of_mem ht₁
    have hn := hts_nd; rw [hsp, List.map_append, List.map_cons] at hn
    have hpm := List.perm_middle.nodup_iff.mp hn
    rw [hsp, List.mem_append, List.mem_cons] at ht₂
    rcases ht₂ with h1 | rfl | h2
    · exfalso; exact (List.nodup_cons.mp hpm).1 (he ▸ List.mem_append_left _ (List.mem_map_of_mem h1))
    · rfl
    · exfalso; exact (List.nodup_cons.mp hpm).1 (he ▸ List.mem_append_right _ (List.mem_map_of_mem h2))
  have hectxs_other : ∀ aid o r τ, (o, r, τ) ∈ ectx'.innerOut aid → (o, r, τ) ∈ wit.ectx.innerOut aid := by
    intro aid o r τ hm; rw [hectxs] at hm; dsimp only [dagSplitPending_ectx_removeInner] at hm
    split at hm; exact (List.mem_filter.mp hm).1; exact hm
  have hfind_t : ∀ t ∈ ts, ts.find? (fun t' => t'.pipeId == t.pipeId) = some t := fun t ht => by
    cases hf : ts.find? (fun t' => t'.pipeId == t.pipeId) with
    | none => exact absurd (List.find?_eq_none.mp hf t ht) (by simp)
    | some t' => exact congrArg some (hts_inj t' (List.mem_of_find?_eq_some hf) t ht (beq_iff_eq.mp (List.find?_some hf))).symm
  rw [henv_orig]
  refine
    { outerPipeIn_backed := fun C hC x hx => by
        obtain ⟨A_c, hAc, hidc, _, _, _, _⟩ := habs_back C hC
        have hx' : x ∈ wit.ectx.outerPipeIn A_c.id := by rw [← hidc]; rw [hectxs] at hx; exact hx
        obtain ⟨P, hP, hp1, hp2⟩ := hwire.outerPipeIn_backed A_c hAc x hx'
        obtain ⟨B_p, hBp, hidp, hparp, _, _, _⟩ := habs_fwd P hP
        exact ⟨B_p, hBp, hidp ▸ hidc ▸ hp1, by rw [hectxs, hidp]; exact hp2⟩
      innerIn_backed := fun C hC o r τ hm => by
        obtain ⟨A_c, hAc, hidc, _, hregc, _, _⟩ := habs_back C hC
        have hm' : (o, r, τ) ∈ wit.ectx.innerIn A_c.id := by rw [← hidc]; rw [hectxs] at hm; exact hm
        obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerIn_backed A_c hAc o r τ hm'
        refine ⟨hregc ▸ hr1, hr2, ?_⟩
        rcases hdisj with ⟨P, hP, hp1, ℓ₀, v₀, ty₀, he_p, hpt, htb, hio, hgb⟩ | ⟨M, hM, hm1, hm2⟩
        · obtain ⟨B_p, hBp, hidp, _, _, _, he_b⟩ := hbor_fwd P hP ℓ₀ v₀ he_p
          exact Or.inl ⟨B_p, hBp, hidp ▸ hidc ▸ hp1, ℓ₀, v₀, ty₀, he_b, hpt, htb, hio, hgb⟩
        · obtain ⟨B_m, hBm, hidm, _, _, hcanm, _⟩ := habs_fwd M hM
          exact Or.inr ⟨B_m, hBm, hidm ▸ hidc ▸ hm1, hcanm ▸ hm2⟩
      innerOut_backed := fun P hP o r τ hm => by
        obtain ⟨A_p, hAp, hidp, hparp, hregp, _, _⟩ := habs_back P hP
        have hm_old : (o, r, τ) ∈ wit.ectx.innerOut A_p.id := by rw [← hidp]; exact hectxs_other P.id o r τ hm
        obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerOut_backed A_p hAp o r τ hm_old
        refine ⟨hregp ▸ hr1, hr2, ?_⟩
        rcases hdisj with ⟨A_l, hAl, hal1, ℓ₁, ty₁, hm_l, htb, hio, hgb⟩ | ⟨M, hM, hm1, hm2⟩
        · by_cases heq_pair : A_l.id = outerId ∧ ℓ₁ = ℓ
          · exfalso
            obtain ⟨hao, rfl⟩ := heq_pair
            have hAl_eq : A_l = A_o := by have h1 := sp_list_mem_find?_id hnd hAl; rw [hao, hfa_o] at h1; cases h1; rfl
            subst hAl_eq
            have hty_eq : ty₁ = ty_in :=
              (sp_unique_loanMut_in_abs hwf hAl (List.mem_of_find?_eq_some hfa_o) hm_l (List.mem_of_getElem? hget_o)).2
            subst hty_eq
            obtain ⟨A_outer, hfa_out, hcov⟩ := hcover_regs
            have hAo_eq : A_outer = A_o := by rw [hfa_o] at hfa_out; cases hfa_out; rfl
            subst hAo_eq
            have hr_all : r ∈ ty_in.allRegions := os_containsRegion_of_giveBackSlotTy?_some r hgb
            have hgb_s : (ty_in.giveBackSlotTy? [r]).isSome = true := by simp [hgb]
            have hr_notin := hsrCoh.innerOut_childFresh outerId idx ℓ ty_in A_o houter_loan hfa_o A_p hAp
              (by rw [← os_findAbs?_id hfa_o]; exact hal1) r τ (hio ▸ hm_old)
            have hr_ts : r ∈ ts.flatMap SplitPendingTarget.R_reg := by
              rcases List.mem_append.mp (hcov r hr_all hr2 hgb_s) with h1 | h2
              · exact absurd h1 hr_notin
              · exact h2
            rw [List.mem_flatMap] at hr_ts; rcases hr_ts with ⟨t, ht, hr_t⟩
            obtain ⟨A_t, hfa_t, hr_At, hpar_At⟩ := hpipe_regs t ht
            have hAt_mem := List.mem_of_find?_eq_some hfa_t
            have hcnt_1 := beq_iff_eq.mp (hcount_pipes t ht r hr_t)
            have hAp_eq_At : A_p = A_t := sp_eq_of_countP_eq_one
              (fun A_c : RegionAbs => A_c.parents.contains outerId && A_c.regions.contains r) hcnt_1 hAp hAt_mem
              (by simp [List.contains_iff_mem, (os_findAbs?_id hfa_o) ▸ hal1, hr1])
              (by simp [List.contains_iff_mem, hpar_At, hr_At])
            have hPid_eq : P.id = t.pipeId := by rw [hidp, hAp_eq_At]; exact os_findAbs?_id hfa_t
            rw [hectxs, hPid_eq] at hm; dsimp only [dagSplitPending_ectx_removeInner] at hm
            rw [hfind_t t ht, List.mem_filter] at hm
            simp [← hio, List.contains_iff_mem.mpr hr_t, hgb_s] at hm
          · have hsurv : ∃ B_l ∈ Ω_fin.abs, B_l.id = A_l.id ∧ .loanMut ℓ₁ ty₁ ∈ B_l.entries := by
              obtain ⟨B_l, hBl, hidl, _, _, _, hcase⟩ := habs_fwd A_l hAl
              rcases hcase with ⟨hao, hBl_e⟩ | ⟨p, hp, hap, hBl_e⟩ | ⟨_, _, rfl⟩
              · have hne1 : ℓ₁ ≠ ℓ := fun he => heq_pair ⟨hao, he⟩
                have hAl_eq : A_l = A_o := by have h1 := sp_list_mem_find?_id hnd hAl; rw [hao, hfa_o] at h1; cases h1; rfl
                subst hAl_eq
                have hsp := List.take_append_drop idx A_o.entries
                have hdp : A_o.entries.drop idx = .loanMut ℓ ty_in :: A_o.entries.drop (idx + 1) := by
                  rw [List.drop_eq_getElem_cons hlt_o, (List.getElem?_eq_some_iff.mp hget_o).2]
                rw [← hsp, hdp, List.mem_append, List.mem_cons] at hm_l
                rcases hm_l with h1 | hc | h2
                · exact ⟨B_l, hBl, hidl, hBl_e ▸ List.mem_append_left _ (List.mem_append_left _ h1)⟩
                · injection hc with heq_l; exact absurd heq_l hne1
                · exact ⟨B_l, hBl, hidl, hBl_e ▸ List.mem_append_right _ h2⟩
              · exact ⟨B_l, hBl, hidl, hBl_e ▸ List.mem_append_left _ hm_l⟩
              · exact ⟨A_l, hBl, hidl, hm_l⟩
            obtain ⟨B_l, hBl, hidl, hBm_l⟩ := hsurv
            exact Or.inl ⟨B_l, hBl, hidl ▸ hidp ▸ hal1, ℓ₁, ty₁, hBm_l, htb, hio, hgb⟩
        · obtain ⟨B_m, hBm, hidm, _, _, hcanm, _⟩ := habs_fwd M hM
          exact Or.inr ⟨B_m, hBm, hidm ▸ hidp ▸ hm1, hcanm ▸ hm2⟩
      loanMut_origin_ty_compat := fun B₁ hB₁ ℓ₁ ty₁ he₁ B₂ hB₂ ℓ₂ ty₂ he₂ ho => by
        obtain ⟨A₁, hA₁, _, _, _, h1, _⟩ := hloan_back B₁ hB₁ ℓ₁ ty₁ he₁
        obtain ⟨A₂, hA₂, _, _, _, h2, _⟩ := hloan_back B₂ hB₂ ℓ₂ ty₂ he₂
        exact hwire.loanMut_origin_ty_compat A₁ hA₁ ℓ₁ ty₁ h1 A₂ hA₂ ℓ₂ ty₂ h2 ho
      borrowMut_origin_inj := fun B hB hcB ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hne => by
        obtain ⟨A, hA, _, _, _, hcanA, hcase⟩ := habs_back B hB
        have hcA : A.canEnd = true := hcanA.symm.trans hcB
        have hnested_case : ∀ ℓ_x v_x ty_x, .borrowMut ℓ_x v_x ∈ B.entries →
            v_x.absBorrowMutPointeeTy? = some ty_x →
            (.borrowMut ℓ_x v_x ∈ A.entries) ∨
            (v_x = .ignored ty_x ∧ SpNestedBorrowMutAt ℓ_x ty_x v_inner ty_in ∧ outerId ∈ A.parents) := fun ℓ_x v_x ty_x hx hptx => by
          rcases hcase with ⟨_, rfl, hBe⟩ | ⟨p, hp, hap, hBe⟩ | ⟨_, _, rfl⟩
          · rw [hBe, List.mem_append, List.mem_append] at hx
            rcases hx with (h1 | h2) | h3
            · exact Or.inl (List.take_subset idx _ h1)
            · exact absurd h2 (sp_outerEs_no_borrowMut isDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in hok hve ℓ_x v_x)
            · exact Or.inl (List.drop_subset (idx + 1) _ h3)
          · rw [hBe, List.mem_append] at hx
            rcases hx with h1 | h2
            · exact Or.inl h1
            · obtain ⟨t, ht, hp1, hpt⟩ := hpipes_ts.2 p hp
              have ⟨ty', hty_eq, hsp⟩ := sp_pipeEntries_borrowMut_nested isDag t.R_reg v_inner ty_in (hpt ▸ h2)
              subst hty_eq; simp [SymVal.absBorrowMutPointeeTy?] at hptx; subst hptx
              obtain ⟨A_p, hfa_p, _, hpar⟩ := hpipe_regs t ht
              have hA_eq : A = A_p := by have h1 := sp_list_mem_find?_id hnd hA; rw [hap, hp1, hfa_p] at h1; cases h1; rfl
              exact Or.inr ⟨rfl, hsp, hA_eq ▸ hpar⟩
          · exact Or.inl hx
        have hnst := (hsrCoh.splitPending_redex_coh outerId idx h_bor ℓ ty_in v_inner
          houter_loan hbor hborTy hvalid ⟨ts.flatMap SplitPendingTarget.R_reg,
            by cases isDag <;> [left; right] <;> exact hok⟩).2.2.2.2.2.2.2.2.2.2.2
        rcases hnested_case ℓ₁ v₁ ty₁ he₁ hpt₁ with h1 | ⟨rfl, hn1, hpar1⟩ <;>
          rcases hnested_case ℓ₂ v₂ ty₂ he₂ hpt₂ with h2 | ⟨rfl, hn2, hpar2⟩
        · exact hwire.borrowMut_origin_inj A hA hcA ℓ₁ v₁ ty₁ h1 hpt₁ htb₁ ℓ₂ v₂ ty₂ h2 hpt₂ htb₂ hne
        · exact (hnst.2 A hA hcA hpar2 ℓ₂ ty₂ hn2 htb₂).1 ℓ₁ v₁ ty₁ h1 hpt₁ htb₁ hne
        · exact ((hnst.2 A hA hcA hpar1 ℓ₁ ty₁ hn1 htb₁).1 ℓ₂ v₂ ty₂ h2 hpt₂ htb₂ hne.symm).symm
        · exact hnst.1 ℓ₁ ty₁ ℓ₂ ty₂ hn1 htb₁ hn2 htb₂ hne
      innerOut_unsplit_complete_exact := fun B_outer hBo ℓ₁ ty₁ hm_l htb r τ hr_ne hr_con hgb ⟨B₀, hB₀, hpar0, hreg0⟩ => by
        obtain ⟨A_outer, hAo, hido, _, _, hm_old, hne_ℓ⟩ := hloan_back B_outer hBo ℓ₁ ty₁ hm_l
        obtain ⟨A₀, hA₀, hid0, hpar0', hreg0', _, _⟩ := habs_back B₀ hB₀
        have hne_loan : ℓ₁ ≠ ℓ := fun heq =>
          hne_ℓ ((sp_unique_loanMut_in_abs hwf hAo (List.mem_of_find?_eq_some hfa_o)
            (heq ▸ hm_old) (List.mem_of_getElem? hget_o)).1.trans (os_findAbs?_id hfa_o))
        obtain ⟨P_t, hPt, hpar_t, hreg_t, hm_out, hex⟩ := hwire.innerOut_unsplit_complete_exact A_outer hAo ℓ₁ ty₁ hm_old htb r τ hr_ne hr_con hgb
          ⟨A₀, hA₀, hpar0' ▸ hid0 ▸ hido ▸ hpar0, hreg0' ▸ hreg0⟩
        obtain ⟨B_t, hBt, hidt, hpart, hregt, _, _⟩ := habs_fwd P_t hPt
        refine ⟨B_t, hBt, hpart.symm ▸ hidt ▸ hido ▸ hpar_t, hregt.symm ▸ hreg_t, ?_, ?_⟩
        · rw [hectxs, hidt]; dsimp only [dagSplitPending_ectx_removeInner]
          split
          · rename_i t hft
            have ht : t ∈ ts := List.mem_of_find?_eq_some hft
            obtain ⟨A_p, hfa_p, _, hpar_p⟩ := hpipe_regs t ht
            have hPt_eq : P_t = A_p := by
              have h1 := sp_list_mem_find?_id hnd hPt
              rw [← hidt, beq_iff_eq.mp (List.find?_some hft), hfa_p] at h1; cases h1; rfl
            have hpar_Ao : (A_o.id ∈ P_t.parents) := by
              rw [hPt_eq, os_findAbs?_id hfa_o]; exact hpar_p
            have horig_ne : env_exec.innerOrigin ℓ₁ ≠ env_exec.innerOrigin ℓ :=
              hsrCoh.innerOut_noAlias A_o (List.mem_of_find?_eq_some hfa_o) idx h_bor ℓ ty_in v_inner
                (by simpa [os_findAbs?_id hfa_o] using houter_loan) hbor hborTy hvalid
                A_outer hAo ℓ₁ ty₁ hm_old hne_loan P_t hPt hpar_Ao hpar_t r hreg_t τ hm_out
            exact List.mem_filter.mpr ⟨hm_out, by simp [horig_ne]⟩
          · exact hm_out
        · intro τ₀ hm₀; exact hex τ₀ (hidt ▸ hectxs_other B_t.id _ r τ₀ hm₀)
      innerIn_unreleased_complete_exact := fun P hP hcP ℓ₀ v₀ ty₀ hm_p hpt htb r τ hr_ne hr_con hgb ⟨C₀, hC₀, hpar0, hreg0⟩ => by
        obtain ⟨A_p, hAp, hidp, _, _, hcanp, hcase⟩ := habs_back P hP
        have hcAp : A_p.canEnd = true := hcanp.symm.trans hcP
        obtain ⟨A_c0, hAc0, hid0, hpar0', hreg0', _, _⟩ := habs_back C₀ hC₀
        have hpar_ok : A_p.id ∈ A_c0.parents ∧ r ∈ A_c0.regions := ⟨hid0 ▸ hidp ▸ hpar0' ▸ hpar0, hreg0' ▸ hreg0⟩
        have hfrom_old_or_nested : (.borrowMut ℓ₀ v₀ ∈ A_p.entries) ∨ (v₀ = .ignored ty₀ ∧ SpNestedBorrowMutAt ℓ₀ ty₀ v_inner ty_in ∧ outerId ∈ A_p.parents) := by
          rcases hcase with ⟨_, rfl, hPe⟩ | ⟨p, hp, hap, hPe⟩ | ⟨_, _, rfl⟩
          · rw [hPe, List.mem_append, List.mem_append] at hm_p
            rcases hm_p with (h1 | h2) | h3
            · exact Or.inl (List.take_subset idx _ h1)
            · exact absurd h2 (sp_outerEs_no_borrowMut isDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in hok hve ℓ₀ v₀)
            · exact Or.inl (List.drop_subset (idx + 1) _ h3)
          · rw [hPe, List.mem_append] at hm_p
            rcases hm_p with h1 | h2
            · exact Or.inl h1
            · obtain ⟨t, ht, hp1, hpt'⟩ := hpipes_ts.2 p hp
              have ⟨ty', hty_eq, hsp⟩ := sp_pipeEntries_borrowMut_nested isDag t.R_reg v_inner ty_in (hpt' ▸ h2)
              subst hty_eq; simp [SymVal.absBorrowMutPointeeTy?] at hpt; subst hpt
              obtain ⟨A_t, hfa_t, _, hpar_t⟩ := hpipe_regs t ht
              have hAp_eq : A_p = A_t := by have h1 := sp_list_mem_find?_id hnd hAp; rw [hap, hp1, hfa_t] at h1; cases h1; rfl
              exact Or.inr ⟨rfl, hsp, hAp_eq ▸ hpar_t⟩
          · exact Or.inl hm_p
        obtain ⟨C_t, hCt, hpart, hregt, hm_in, hex⟩ : ∃ C_t ∈ Ω.abs, A_p.id ∈ C_t.parents ∧ r ∈ C_t.regions ∧
            (env_exec.innerOrigin ℓ₀, r, τ) ∈ wit.ectx.innerIn C_t.id ∧
            ∀ τ₀, (env_exec.innerOrigin ℓ₀, r, τ₀) ∈ wit.ectx.innerIn C_t.id → τ₀ = τ := by
          rcases hfrom_old_or_nested with h_old | ⟨_, hsp, hpar_Ap⟩
          · exact hwire.innerIn_unreleased_complete_exact A_p hAp hcAp ℓ₀ v₀ ty₀ h_old hpt htb r τ hr_ne hr_con hgb
              ⟨A_c0, hAc0, hpar_ok⟩
          · exact ((hsrCoh.splitPending_redex_coh outerId idx h_bor ℓ ty_in v_inner
              houter_loan hbor hborTy hvalid ⟨ts.flatMap SplitPendingTarget.R_reg,
                by cases isDag <;> [left; right] <;> exact hok⟩).2.2.2.2.2.2.2.2.2.2.2).2
              A_p hAp hcAp hpar_Ap ℓ₀ ty₀ hsp htb r τ hr_ne hr_con hgb ⟨A_c0, hAc0, hpar_ok⟩
        obtain ⟨B_t, hBt, hidt, hpar_bt, hreg_bt, _, _⟩ := habs_fwd C_t hCt
        refine ⟨B_t, hBt, hpar_bt.symm ▸ hidt ▸ hidp ▸ hpart, hreg_bt.symm ▸ hregt, ?_, ?_⟩
        · rw [hectxs, hidt]; exact hm_in
        · intro τ₀ hm₀; rw [hectxs, hidt] at hm₀; exact hex τ₀ hm₀ }

private theorem sp_allShrRefLoansPinned_fin
    {Ω Ω₁ Ω_fin : SymState} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {snaps : List SymVal} {complSyms : List SymId}
    {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {outerEs : List AbsProjEntry}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    {ts : List SplitPendingTarget}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons)
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hnoloan_vin : v_inner.hasLoans = false)
    (isDag : Bool)
    (hok : (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in
      else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in) = true)
    (hve : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1
      else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1) = some outerEs)
    (hpipes_ts : pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
      ∀ p ∈ pipes, ∃ t ∈ ts, p.1 = t.pipeId ∧ p.2.1 = (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2
        else (splitPendingByTy t.R_reg v_inner ty_in).2))
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 })
    (hpin : AllShrRefLoansPinned Ω Γ_symB S L snaps complSyms) :
    AllShrRefLoansPinned Ω_fin Γ_symB S L snaps (complSyms ++ spComplSyms v_inner) := by
  have hsub := sp_state_sub_preds hnd hloc_fin han_fin houter_loan hbor hupd₁ hnoloan_vin
    isDag hok hve hpipes_ts hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  have hpin1 := cb_allShrRefLoansPinned_endShrBorHole hpin hbor
    (os_containsLoanShr_imp_hasLoans_false (by simpa [SymVal.hasLoans] using hnoloan_vin)) hupd₁
  have hprops := sp_splitPending_entries_props isDag (ts.flatMap SplitPendingTarget.R_reg)
  have hvin_pinned : ∀ σ, v_inner.containsSymB σ = true → Ω.containsSymB σ := fun σ hs => by
    have hce : (h_bor.ctx.plug (.borrowMut ℓ v_inner)).containsSymB σ = true := by
      have : ∀ C : SymValCtx, (SymVal.borrowMut ℓ v_inner).containsSymB σ = true → (C.plug (.borrowMut ℓ v_inner)).containsSymB σ = true := by
        intro C h; induction C with
        | hole => exact h
        | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, SymVal.containsSymB] using ih
        | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
          rw [SymValCtx.plug, SymVal.containsSymB, List.any_eq_true]; exact ⟨⟨_, by simp⟩, List.mem_attach _ _, ih⟩
      exact this h_bor.ctx (by simpa [SymVal.containsSymB] using hs)
    rcases cntWrite?_root_replace hbor (SymHole.write?_read?_self hbor) with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · exact Or.inl ⟨x, _, hx, hce⟩
    · exact Or.inr (Or.inl ⟨u, _, hu, hce⟩)
  have hvin_bshr : ∀ ℓ_b ty_b, symValContainsBorrowShrTy ℓ_b ty_b v_inner → (S.get? (L ℓ_b)).isSome = true := fun ℓ_b ty_b hm => by
    have hb_res : (SymVal.borrowMut ℓ v_inner).containsBorrowShrRes ℓ_b = true := by
      have : ∀ {w : SymVal}, symValContainsBorrowShrTy ℓ_b ty_b w → w.containsBorrowShrRes ℓ_b = true := by
        intro w hw; induction hw with
        | borrowShr => simp [SymVal.containsBorrowShrRes]
        | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsBorrowShrRes] using ih
        | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
          rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨_, hf⟩, List.mem_attach _ _, ih⟩
      simpa [SymVal.containsBorrowShrRes] using this hm
    have hce : (h_bor.ctx.plug (.borrowMut ℓ v_inner)).containsBorrowShrRes ℓ_b = true := by
      have : ∀ C : SymValCtx, (SymVal.borrowMut ℓ v_inner).containsBorrowShrRes ℓ_b = true → (C.plug (.borrowMut ℓ v_inner)).containsBorrowShrRes ℓ_b = true := by
        intro C h; induction C with
        | hole => exact h
        | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, SymVal.containsBorrowShrRes] using ih
        | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
          rw [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨_, by simp⟩, List.mem_attach _ _, ih⟩
      exact this h_bor.ctx hb_res
    rcases cntWrite?_root_replace hbor (SymHole.write?_read?_self hbor) with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · exact hpin.1 x _ hx ℓ_b (Or.inr hce)
    · exact hpin.2.1 u _ hu ℓ_b (Or.inr hce)
  refine ⟨fun x v hx => hpin1.1 x v (by simpa [SymState.getLocal?, hloc_fin] using hx),
    fun u v hu => hpin1.2.1 u v (by simpa [SymState.getAnon?, han_fin] using hu),
    fun B hB e he ℓ' hlr => ?_, fun σ e hc hg => ?_, hpin.2.2.2.2⟩
  · rcases hsub.1 B hB e he with ⟨A, hA, heA⟩ | hnew
    · exact hpin.2.2.1 A hA e heA ℓ' hlr
    · rcases hlr with hls | hbr
      · exfalso; rcases hnew with ho | ⟨p, hp, hpe⟩
        · have := ((hprops _ v_inner ty_in).1 hok outerEs hve e ho).2.2.2.2.2.2.1 ℓ'; rw [this] at hls; cases hls
        · obtain ⟨t, _, _, hpt⟩ := hpipes_ts.2 p hp
          have := ((hprops t.R_reg v_inner ty_in).2 e (hpt ▸ hpe)).2.2.2.2.2.2.1 ℓ'; rw [this] at hls; cases hls
      · rcases hnew with ho | ⟨p, hp, hpe⟩
        · obtain ⟨ty_b, htb⟩ := ((hprops _ v_inner ty_in).1 hok outerEs hve e ho).2.2.2.2.1 ℓ' hbr
          exact hvin_bshr ℓ' ty_b htb
        · obtain ⟨t, _, _, hpt⟩ := hpipes_ts.2 p hp
          obtain ⟨ty_b, htb⟩ := ((hprops t.R_reg v_inner ty_in).2 e (hpt ▸ hpe)).2.2.2.2.1 ℓ' hbr
          exact hvin_bshr ℓ' ty_b htb
  · apply hpin.2.2.2.1 σ e _ hg
    rcases hc with hcΩ | hcmp
    · exact Or.inl (hsub.2.2.2.2.1 σ hcΩ)
    · rcases List.mem_append.mp hcmp with hc1 | hc2
      · exact Or.inr hc1
      · exact Or.inl (hvin_pinned σ (spComplSyms_mem_containsSymB hc2))

private theorem sp_unsizeReadyInv_fin
    {ctx : PolyTyCtx Eff krate fd} {slotRes : SlotResMap ctx GF}
    {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {Ω Ω₁ Ω_fin : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {outerEs : List AbsProjEntry}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    {ts : List SplitPendingTarget}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons)
    (hloans_sub : ∀ ℓ' ∈ Ω_fin.allLoans, ℓ' ∈ Ω.allLoans)
    (hmut_sub : ∀ ℓ' ty', hasLoanMutAt Ω_fin ℓ' ty' → hasLoanMutAt Ω ℓ' ty')
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hnoloan_vin : v_inner.hasLoans = false)
    (isDag : Bool)
    (hok : (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in
      else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in) = true)
    (hve : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1
      else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1) = some outerEs)
    (hpipes_ts : pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
      ∀ p ∈ pipes, ∃ t ∈ ts, p.1 = t.pipeId ∧ p.2.1 = (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2
        else (splitPendingByTy t.R_reg v_inner ty_in).2))
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 })
    (huns : UnsizeReadyInv ctx slotRes L U Ω) :
    UnsizeReadyInv ctx slotRes L U Ω_fin := by
  have hsub := sp_state_sub_preds hnd hloc_fin han_fin houter_loan hbor hupd₁ hnoloan_vin
    isDag hok hve hpipes_ts hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  have hprops := sp_splitPending_entries_props isDag (ts.flatMap SplitPendingTarget.R_reg)
  refine ⟨fun ℓ' e₁ e₂ len ⟨hm, ℓ_arr, e_arr, len_arr, hm', hL⟩ =>
      huns.1 ℓ' e₁ e₂ len ⟨hloans_sub ℓ' hm, ℓ_arr, e_arr, len_arr, hmut_sub _ _ hm', hL⟩,
    fun ℓ_arr e_arr len_arr hm hU B hB τ₂ hm_B => ?_,
    fun ℓ' e_arr len_arr n hm hU => huns.2.2.1 ℓ' e_arr len_arr n (hmut_sub _ _ hm) hU,
    fun ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ hm₁ hm₂ hL => huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ (hmut_sub _ _ hm₁) (hmut_sub _ _ hm₂) hL⟩
  rcases hsub.1 B hB (.loanMut ℓ_arr τ₂) hm_B with ⟨A, hA, heA⟩ | hnew
  · exact huns.2.1 ℓ_arr e_arr len_arr (hmut_sub _ _ hm) hU A hA τ₂ heA
  · rcases hnew with ho | ⟨p, hp, hpe⟩
    · exact ((hprops _ v_inner ty_in).1 hok outerEs hve _ ho).2.1 hnoloan_vin ℓ_arr τ₂ rfl
    · obtain ⟨t, _, _, hpt⟩ := hpipes_ts.2 p hp
      exact ((hprops t.R_reg v_inner ty_in).2 _ (hpt ▸ hpe)).2.1 ℓ_arr τ₂ rfl

private theorem sp_symBLeafCoherent_fin
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {Ω Ω₁ Ω_fin : SymState}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {vals_symB : SymValEnv ctx} {env_exec env_fin : SymExecEnv ctx}
    {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {outerEs : List AbsProjEntry}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    {ts : List SplitPendingTarget}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons)
    (hstat_fin : Ω_fin.staticLoans = Ω.staticLoans) (henv_vals : env_fin.vals = env_exec.vals)
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hnoloan_vin : v_inner.hasLoans = false)
    (isDag : Bool)
    (hok : (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in
      else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in) = true)
    (hve : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1
      else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1) = some outerEs)
    (hpipes_ts : pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
      ∀ p ∈ pipes, ∃ t ∈ ts, p.1 = t.pipeId ∧ p.2.1 = (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2
        else (splitPendingByTy t.R_reg v_inner ty_in).2))
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 })
    (hsb : SymBLeafCoherent env ctx bridge Ω Γ Γ_symB vals_symB env_exec) :
    SymBLeafCoherent env ctx bridge Ω_fin Γ Γ_symB vals_symB env_fin := by
  have hsub := sp_state_sub_preds hnd hloc_fin han_fin houter_loan hbor hupd₁ hnoloan_vin
    isDag hok hve hpipes_ts hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  exact ⟨fun s hs τ => by rw [henv_vals]; exact hsb.1 s (hsub.2.1 s hs) τ,
    fun ℓ' ty hs => by rw [henv_vals]; exact hsb.2.1 ℓ' ty (by simpa [SymState.getStaticLoan?, hstat_fin] using hs),
    fun σ e hc hg => hsb.2.2 σ e (hsub.2.2.2.2.1 σ hc) hg⟩

private theorem sp_complSymsTokBag_append
    (krate : Crate) (L : LLBC.Loan → LLBC.Loan) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (cs₁ cs₂ : List SymId) :
    ComplSymsTokBag krate L Γ_symB S γt cs₁ ∗ ComplSymsTokBag krate L Γ_symB S γt cs₂ ⊢@{IProp GF}
      ComplSymsTokBag krate L Γ_symB S γt (cs₁ ++ cs₂) := by
  unfold ComplSymsTokBag; exact (BigSepL.bigSepL_append (PROP := IProp GF)).mpr

/-- Complete **Phase-2 `finishSplitPending` transport** directly over native 20-conjunct
    `CharonStateWit` / `CharonStateInterpBody` (`M50`), repackaging `CharonStateInterp`. -/
theorem splitPending_finishSplitPending
    (sc : CharonStateCtx T GF Eff pc krate fd) (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    {γt : LLBCThreadId} {γf : GName} {fr : StackFrame (BasicMem T)}
    {Ω Ω₁ Ω_fin : SymState} {env_exec env_fin : SymExecEnv sc.ctx} (wit : CharonStateWit sc γt Ω env_exec)
    {srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes}
    (hsrCoh : CharonSlotResWitCoherent sc γt Ω env_exec wit srWit)
    (hstaticWf : SplitPendingStaticWf sc)
    {h_bor : SymHole}
    {F_loc' : LocalId → BorShrFracMap} {F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs' : AbsId → List AbsEntryFrac} {F_bor : BorShrFracMap}
    {llbcLoc' : LocalId → LLBCVal} {llbcAnon' : LLBC.Unnamed → LLBCVal}
    {anonApp?' : LLBC.Unnamed → Option TyApp}
    {ectx' : EdgeResCtx sc.ctx GF} {outerId : AbsId} {idx : Nat}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {outerEs : List AbsProjEntry} {fs_out : List AbsEntryFrac}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)} {ts : List SplitPendingTarget}
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hwf_fin : StateWF krate sc.opaqueAdts sc.ext Ω_fin)
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons)
    (hstat_fin : Ω_fin.staticLoans = Ω.staticLoans) (henv_vals : env_fin.vals = env_exec.vals)
    (henv_orig : env_fin.innerOrigin = env_exec.innerOrigin)
    (hloans_sub : ∀ ℓ' ∈ Ω_fin.allLoans, ℓ' ∈ Ω.allLoans)
    (hmut_sub : ∀ ℓ' ty', hasLoanMutAt Ω_fin ℓ' ty' → hasLoanMutAt Ω ℓ' ty')
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hborTy : ty_in.hasBorrows = true)
    (hvalid : v_inner.canSplitPendingMut = true)
    (hnoloan_vin : v_inner.hasLoans = false)
    (hOrig : SymBOrigTyOk sc.env.krate wit.Γ_symB v_inner ty_in)
    (hsplit_coupled :
      (∃ pipeId R_reg fs_pipe,
        splitPendingArgOK R_reg v_inner ty_in = true ∧ R_reg.Nodup ∧ .erased ∉ R_reg ∧
        valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs ∧
        pipes = [(pipeId, (splitPendingByTy R_reg v_inner ty_in).2, fs_pipe)] ∧
        ts = [{ pipeId := pipeId, R_reg := R_reg }]) ∨
      (ts ≠ [] ∧ (ts.map SplitPendingTarget.pipeId).Nodup ∧
        ts.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg) ∧ (∀ t ∈ ts, t.R_reg.Nodup ∧ .erased ∉ t.R_reg) ∧
        splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true ∧
        valToAbsEntries? (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some outerEs ∧
        pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
        ∀ p ∈ pipes, ∃ t ∈ ts, p.1 = t.pipeId ∧ p.2.1 = (splitPendingByTyDag t.R_reg v_inner ty_in).2))
    (hbor_frac : ∀ ℓ_phys,
      valShrFracSum wit.S.ownsSnapFn wit.L F_bor ℓ_phys v_inner +
      (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum wit.S.ownsSnapFn wit.L (F_loc' p.1) ℓ_phys v).sum +
      (Ω₁.anons.toList.map fun p => valShrFracSum wit.S.ownsSnapFn wit.L (F_anon' p.1) ℓ_phys p.2).sum =
      (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_loc p.1) ℓ_phys v).sum +
      (Ω.anons.toList.map fun p => valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_anon p.1) ℓ_phys p.2).sum)
    (hbor_frac_sym : ∀ ℓ_sym,
      valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id F_bor ℓ_sym v_inner +
      (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (F_loc' p.1) ℓ_sym v).sum +
      (Ω₁.anons.toList.map fun p => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (F_anon' p.1) ℓ_sym p.2).sum =
      (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_loc p.1) ℓ_sym v).sum +
      (Ω.anons.toList.map fun p => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_anon p.1) ℓ_sym p.2).sum)
    (hsplit_frac : ∀ ℓ_phys,
      valShrFracSum wit.S.ownsSnapFn wit.L F_bor ℓ_phys v_inner =
        absEntriesShrFracSum wit.S.ownsSnapFn wit.L outerEs fs_out ℓ_phys +
          (pipes.map fun p => absEntriesShrFracSum wit.S.ownsSnapFn wit.L p.2.1 p.2.2 ℓ_phys).sum)
    (hsplit_frac_sym : ∀ ℓ_sym,
      valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id F_bor ℓ_sym v_inner =
        absEntriesShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id outerEs fs_out ℓ_sym +
          (pipes.map fun p => absEntriesShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id p.2.1 p.2.2 ℓ_sym).sum)
    (hres_frac_sym : ∀ ℓ_sym,
      (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (F_loc' p.1) ℓ_sym v).sum +
      (Ω₁.anons.toList.map fun p => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (F_anon' p.1) ℓ_sym p.2).sum =
      (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_loc p.1) ℓ_sym v).sum +
      (Ω.anons.toList.map fun p => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_anon p.1) ℓ_sym p.2).sum)
    (hnp_out : ∀ f ∈ fs_out, f ≠ .parked)
    (hnp_pipes : ∀ p ∈ pipes, ∀ f ∈ p.2.2, f ≠ .parked)
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hcount_pipes : ∀ t ∈ ts, ∀ r ∈ t.R_reg,
      Ω.abs.countP (fun A_c => A_c.parents.contains outerId && A_c.regions.contains r) == 1)
    (hpipe_regs : ∀ t ∈ ts, ∃ A_p, Ω.findAbs? t.pipeId = some A_p ∧ (∀ r ∈ t.R_reg, r ∈ A_p.regions) ∧ outerId ∈ A_p.parents)
    (hcover_regs : ∃ A_outer, Ω.findAbs? outerId = some A_outer ∧
      ∀ r ∈ ty_in.allRegions, r ≠ .erased → (ty_in.giveBackSlotTy? [r]).isSome → r ∈ A_outer.regions ++ ts.flatMap SplitPendingTarget.R_reg)
    (hpipes_nd : (pipes.map Prod.fst).Nodup) (hpipes_ne : ∀ p ∈ pipes, outerId ≠ p.1)
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 })
    (hF_outer : F_abs' outerId = (wit.F_abs outerId).take idx ++ fs_out ++ (wit.F_abs outerId).drop (idx + 1))
    (hF_pipes : ∀ p ∈ pipes, F_abs' p.1 = wit.F_abs p.1 ++ p.2.2)
    (hF_other : ∀ bid, bid ≠ outerId → (∀ p ∈ pipes, bid ≠ p.1) → F_abs' bid = wit.F_abs bid)
    (hectxs : ectx' = dagSplitPending_ectx_removeInner wit.ectx (env_exec.innerOrigin ℓ) ts (some ty_in))
    (hanonApp_sub : ∀ u t_u, anonApp?' u = some t_u → wit.anonApp? u = some t_u)
    (hextPin : extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin₂ Ω_fin wit.L wit.S wit.slotRes wit.U wit.edges ectx' F_abs' wit.shrReqs wit.extShrRetired)
    (slotResWit' : Option (CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes) := wit.slotResWit) :
    InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt outerEs fs_out -∗
    ([∗list] p ∈ pipes, InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt p.2.1 p.2.2) -∗
    symValErasedComplBag sc.env.krate wit.L wit.S γt wit.Γ_symB v_inner -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U ectx' wit.edges F_abs' Ω_fin env_fin -∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω -∗
    wit.callShrBag.inv -∗
    wit.ledger.inv -∗ wit.absLedger.inv -∗ wit.statRes.inv -∗ wit.dynStatRes.inv -∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms -∗
    LoanPlaceBounds T wit.loanTy? -∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired ectx' -∗
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω_fin -∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon' Ω_fin -∗
    OwnAnonPolyVals sc.env γt wit.anonTy? anonApp?' llbcAnon' Ω₁ -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₁ env_exec anonApp?' llbcAnon' -∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω_fin -∗
    sc.sglob.inv -∗
    ⌜SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans ∧
      ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L ∧
      CharonWireCoherent Ω env_exec.innerOrigin wit.ectx ∧
      AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω ∧
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec ∧
      (∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true) ∧
      wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins) ∧
      wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit.callShrBag.addrPins) ∧
      CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag ∧
      CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag ∧
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired⌝ -∗
    |={⊤}=> CharonStateInterp sc γt γf fr Ω_fin env_fin extPin₂ := by
  have hnd := hwf.partialWF.allUniqueAbs
  have hcoupled_ex : ∃ (isDag : Bool),
      (ts.map SplitPendingTarget.pipeId).Nodup ∧
      ts.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg) ∧
      (∀ t ∈ ts, t.R_reg.Nodup ∧ .erased ∉ t.R_reg) ∧
      (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in
        else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in) = true ∧
      valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1
        else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1) = some outerEs ∧
      pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
      ∀ p ∈ pipes, ∃ t ∈ ts, p.1 = t.pipeId ∧ p.2.1 = (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2
        else (splitPendingByTy t.R_reg v_inner ty_in).2) := by
    rcases hsplit_coupled with ⟨pipeId, R_reg, fs_pipe, hok, hndR, hneR, hve, rfl, rfl⟩ |
      ⟨_, hnd_ts, hdisj_ts, hreg_ts, hok, hve, hfst, hmem⟩
    · refine ⟨false, List.nodup_singleton _, List.pairwise_singleton _ _, fun _ h => by simp at h; subst h; exact ⟨hndR, hneR⟩,
        by simpa using hok, by simpa using hve, rfl, fun p hp => by simp at hp; subst hp; exact ⟨_, .head _, rfl, rfl⟩⟩
    · exact ⟨true, hnd_ts, hdisj_ts, hreg_ts, hok, hve, hfst, hmem⟩
  obtain ⟨isDag, hts_nd, htargets_disj, htargets_reg, hok, hve, hpipes_ts⟩ := hcoupled_ex
  have hR_ne : ∀ t ∈ ts, .erased ∉ t.R_reg := fun t ht => (htargets_reg t ht).2
  have hpipe_ex : ∀ p ∈ pipes, ∃ A_p, Ω.findAbs? p.1 = some A_p := fun p hp => by
    obtain ⟨t, ht, hp1, _⟩ := hpipes_ts.2 p hp
    obtain ⟨A_p, hfa_p, _⟩ := hpipe_regs t ht; exact ⟨A_p, hp1 ▸ hfa_p⟩
  iintro Hout Hpipes Hcompl Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp #Hlb Hret
    Hloc Han Hpoly HanPay #Hbdp #Hsglob %⟨hcoh, hinj, hwire, hpin, huns, hsb, hqret, hlocCov, habsCov, hsymBFree, hfAbsFree, hex⟩
  ihave %hout_len := InterpAbsEntriesF_length_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt outerEs fs_out $$ Hout
  have hpipes_len_step :
      ([∗list] p ∈ pipes, InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt p.2.1 p.2.2) ⊢@{IProp GF}
        ⌜∀ p ∈ pipes, p.2.1.length = p.2.2.length⌝ ∗
        ([∗list] p ∈ pipes, InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt p.2.1 p.2.2) := by
    induction pipes with
    | nil => iintro H; isplitr; · ipureintro; intro _ h; cases h; · iexact H
    | cons p ps ih =>
      iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hp, Hps⟩
      ihave %hlp := InterpAbsEntriesF_length_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt p.2.1 p.2.2 $$ Hp
      icases ih $$ Hps with ⟨%hlps, Hps'⟩
      isplitr; · ipureintro; intro q hq; rcases List.mem_cons.mp hq with rfl | htl; exact hlp; exact hlps q htl
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hp Hps'
  icases hpipes_len_step $$ Hpipes with ⟨%hp_len, Hpipes⟩
  ihave ⟨%hF_len, Hdag⟩ := InterpAbsDag_F_abs_len_eq $$ Hdag
  have hF_len_old : ∀ A ∈ Ω.abs, A.entries.length = (wit.F_abs A.id).length := by
    have habs_fwd := sp_abs_of_old_mem hnd hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
    intro A hA; obtain ⟨B, hB, hid, _, _, _, hcase⟩ := habs_fwd A hA
    have hFB := hF_len B hB; rw [hid] at hFB
    rcases hcase with ⟨hao, hBe⟩ | ⟨p, hp, hap, hBe⟩ | ⟨hao, hap, rfl⟩
    · rw [hao, hBe, hF_outer] at hFB
      have houter_fa : ∃ A_o, Ω.findAbs? outerId = some A_o ∧ A_o.entries[idx]? = some (.loanMut ℓ ty_in) := by
        dsimp only [SymLoanTarget.read?] at houter_loan
        cases hfa : Ω.findAbs? outerId with | none => simp [hfa] at houter_loan | some A_o =>
          rw [hfa] at houter_loan; cases he : A_o.entries[idx]? with | none => simp [he] at houter_loan | some e =>
            rw [he] at houter_loan; cases e with
            | loanMut ℓ' ty' =>
              simp only [AbsProjEntry.loanVal?, SymValCtx.extract?, Option.bind_some, Option.some.injEq, SymVal.loanMut.injEq] at houter_loan
              obtain ⟨rfl, rfl⟩ := houter_loan; exact ⟨A_o, rfl, he⟩
            | _ => simp [AbsProjEntry.loanVal?] at houter_loan
      obtain ⟨A_o, hfa_o, hget_o⟩ := houter_fa
      have hA_eq : A = A_o := by have h1 := sp_list_mem_find?_id hnd hA; rw [hao, hfa_o] at h1; cases h1; rfl
      subst hA_eq; have hlt := (List.getElem?_eq_some_iff.mp hget_o).1
      simp only [List.length_append, List.length_take, List.length_drop, hout_len] at hFB
      by_cases hltF : idx < (wit.F_abs outerId).length <;> simp [Nat.min_eq_left (Nat.le_of_lt hlt)] at hFB <;> omega
    · rw [hap, hBe, hF_pipes p hp] at hFB
      simp only [List.length_append, hp_len p hp] at hFB; omega
    · rw [hF_other A.id hao hap] at hFB; exact hFB
  have hPlain : ∀ σ, Ω.containsSymB σ → SymBEntryMutPlainOk sc.env.krate wit.Γ_symB σ := hsrCoh.symB_ok
  have hphys_eq : ∀ ℓ_p,
      stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω_fin wit.Γ_symB wit.L F_loc' F_anon' F_abs' ℓ_p
        (wit.complSyms ++ spComplSyms v_inner) =
      stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p
        wit.complSyms := fun ℓ_p =>
    sp_stateShrFracSum_fin_core hstaticWf.adtClosed wit.Γ_symB wit.S.ownsSnapFn wit.L hnd hF_len_old
      hloc_fin han_fin hbor hnotInBor.2 hupd₁ hvalid hOrig hPlain isDag htargets_disj hR_ne hok hve hpipes_ts
      hout_len hp_len houter_loan hpipes_nd hpipes_ne hpipe_ex hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
      hF_outer hF_pipes hF_other ℓ_p (hbor_frac ℓ_p) (hsplit_frac ℓ_p)
  have hsym_eq : ∀ ℓ_r,
      stateShrFracSumSym (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) sc.env.krate Ω_fin wit.Γ_symB F_loc' F_anon' F_abs' ℓ_r
        (wit.complSyms ++ spComplSyms v_inner) =
      stateShrFracSumSym (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_r
        wit.complSyms := fun ℓ_r =>
    sp_stateShrFracSum_fin_core hstaticWf.adtClosed wit.Γ_symB (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id hnd hF_len_old
      hloc_fin han_fin hbor hnotInBor.2 hupd₁ hvalid hOrig hPlain isDag htargets_disj hR_ne hok hve hpipes_ts
      hout_len hp_len houter_loan hpipes_nd hpipes_ne hpipe_ex hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
      hF_outer hF_pipes hF_other ℓ_r (hbor_frac_sym ℓ_r) (hsplit_frac_sym ℓ_r)
  have hsub := sp_state_sub_preds hnd hloc_fin han_fin houter_loan hbor hupd₁ hnoloan_vin
    isDag hok hve hpipes_ts hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  have hshr_pres := sp_findLoanShr_preserves_snap_fin hwf_fin hnd hloc_fin han_fin houter_loan hbor hnotInBor.2 hupd₁ hnoloan_vin
    isDag hok hve hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  have hhost_pres : ∀ e : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
      wit.F_loc wit.F_anon wit.F_abs wit.complSyms, ∃ h : SymHole, h.read? Ω_fin = some (.loanShr e.ℓ_root e.snap) := fun e => by
    obtain ⟨h_l, hr_l⟩ := e.hosted
    have hold_nol : (SymVal.borrowMut ℓ v_inner).hasLoans = false := by simpa [SymVal.hasLoans] using hnoloan_vin
    have hbot_nol : (SymVal.bot (.ref .erased ty_in .Mut)).hasLoans = false := rfl
    rcases cb_holeAdapt_read? rfl hbor hupd₁ h_l (.loanShr e.ℓ_root e.snap) hr_l with
      ⟨hr_new, _⟩ | ⟨Ct, hv, _, _⟩
    · refine ⟨cbHoleAdapt (.bot (.ref .erased ty_in .Mut)) h_bor h_l, ?_⟩
      cases cbHoleAdapt (.bot (.ref .erased ty_in .Mut)) h_bor h_l with
      | localHole x C => simpa [SymHole.read?, SymState.getLocal?, hloc_fin] using hr_new
      | anonHole u C => simpa [SymHole.read?, SymState.getAnon?, han_fin] using hr_new
    · cases Ct with
      | hole => cases hv
      | borrowMut ℓ' C_i =>
        simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hv; rcases hv with ⟨_, hv_i⟩
        exfalso; have hc : (C_i.plug (.loanShr e.ℓ_root e.snap)).hasLoans = false := hv_i ▸ hnoloan_vin
        have hpos : 0 < (shrLoansInVal (C_i.plug (.loanShr e.ℓ_root e.snap))).length := by
          have := (mem_shrLoansInVal_plug C_i (.loanShr e.ℓ_root e.snap) e.ℓ_root).mpr (Or.inr (by simp [shrLoansInVal, collectInVal]))
          exact List.length_pos_of_mem this
        have h0 : shrLoansInVal (C_i.plug (.loanShr e.ℓ_root e.snap)) = [] := by
          have : ∀ w : SymVal, w.hasLoans = false → shrLoansInVal w = [] := by
            intro w hw; apply List.eq_nil_iff_forall_not_mem.mpr; intro ℓ₀ hm
            have := (mem_shrLoansInVal_iff ℓ₀ w).mp hm
            rw [os_containsLoanShr_imp_hasLoans_false hw ℓ₀] at this; cases this
          exact this _ hc
        omega
      | _ => simp [SymValCtx.plug] at hv
  let bag' := spRemapBag wit.callShrBag outerId idx outerEs.length
  let F_abs_free' : AbsId → List AbsEntryFrac := fun bid =>
    if bid == outerId then (wit.F_abs_free outerId).take idx ++ fs_out ++ (wit.F_abs_free outerId).drop (idx + 1)
    else match pipes.find? (fun p => p.1 == bid) with
      | some p => wit.F_abs_free bid ++ p.2.2
      | none => wit.F_abs_free bid
  have hFf_outer : F_abs_free' outerId = (wit.F_abs_free outerId).take idx ++ fs_out ++ (wit.F_abs_free outerId).drop (idx + 1) := by
    simp [F_abs_free']
  have hFf_pipes : ∀ p ∈ pipes, F_abs_free' p.1 = wit.F_abs_free p.1 ++ p.2.2 := fun p hp => by
    have hfind : pipes.find? (fun q => q.1 == p.1) = some p := by
      cases hf : pipes.find? (fun q => q.1 == p.1) with
      | none => exact absurd (List.find?_eq_none.mp hf p hp) (by simp)
      | some q =>
        have hq := List.mem_of_find?_eq_some hf; have hqid := beq_iff_eq.mp (List.find?_some hf)
        obtain ⟨a, b, hsp⟩ := List.append_of_mem hp
        have hn := hpipes_nd; rw [hsp, List.map_append, List.map_cons] at hn
        have hpm := List.perm_middle.nodup_iff.mp hn
        rw [hsp, List.mem_append, List.mem_cons] at hq
        rcases hq with h1 | rfl | h2
        · exfalso; exact (List.nodup_cons.mp hpm).1 (hqid ▸ List.mem_append_left _ (List.mem_map_of_mem h1))
        · rfl
        · exfalso; exact (List.nodup_cons.mp hpm).1 (hqid ▸ List.mem_append_right _ (List.mem_map_of_mem h2))
    simp [F_abs_free', beq_false_of_ne (hpipes_ne p hp).symm, hfind]
  have hFf_other : ∀ bid, bid ≠ outerId → (∀ p ∈ pipes, bid ≠ p.1) → F_abs_free' bid = wit.F_abs_free bid := fun bid hb hp => by
    simp [F_abs_free', beq_false_of_ne hb, List.find?_eq_none.mpr fun p hm heq => hp p hm (beq_iff_eq.mp heq).symm]
  have hfa_free' : CallShrWandsBag.fAbsFreeCoherent Ω_fin F_abs' F_abs_free' bag' :=
    spRemapBag_fAbsFreeCoherent hfAbsFree hnd hloans_sub houter_loan hout_len hp_len hnp_out hnp_pipes
      hpipes_nd hpipes_ne hpipe_ex hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe hF_outer hF_pipes hF_other
      hFf_outer hFf_pipes hFf_other
  have hsb_free_eq : ∀ σ, wit.Γ_symB_free.get? σ = wit.Γ_symB.get? σ := fun σ =>
    (hsymBFree.2.2 σ).1 (fun _ h => by rw [hsymBFree.1] at h; cases h)
  have hcon_out := InterpAbsEntriesF_congr_ctx sc.env γt fs_out
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ σ _ => (hsb_free_eq σ).symm)
    (fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ _ _ => rfl)
  have hcon_pipes : ([∗list] p ∈ pipes, InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt p.2.1 p.2.2) ⊢@{IProp GF}
      ([∗list] p ∈ pipes, InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt p.2.1 p.2.2) := by
    iapply BigSepL.bigSepL_mono; intro _ p _
    exact (InterpAbsEntriesF_congr_ctx sc.env γt p.2.2
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ σ _ => (hsb_free_eq σ).symm)
      (fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ _ _ => rfl)).1
  ihave Hout_free := hcon_out.1 $$ Hout
  ihave Hpipes_free := hcon_pipes $$ Hpipes
  ihave HshrDag' := (sp_interpAbsShrDagEager_fin wit.shrReqsNil hnd houter_loan hpipes_nd hpipes_ne hpipe_ex
    hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe hFf_outer hFf_pipes hFf_other) $$ Hout_free Hpipes_free HshrDag
  have hbag_can : ∀ ℓ_r, bag'.cancelledFracSym ℓ_r = wit.callShrBag.cancelledFracSym ℓ_r :=
    spRemapBag_cancelledFracSym wit.callShrBag outerId idx outerEs.length
  let complSyms' := wit.complSyms ++ spComplSyms v_inner
  let ledgerTr : ∀ e ∈ wit.ledger.entries,
      LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω_fin F_loc' F_anon' F_abs' complSyms' :=
    fun e _ =>
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
        F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
        hosted := hhost_pres e, hL := e.hL, hS := e.hS
        hsum := by rw [hphys_eq e.ℓ_phys]; exact e.hsum
        hshadow := sp_rootShrShadowed_fin hstaticWf.adtClosed wit.S.ownsSnapFn wit.Γ_symB wit.L hnd hF_len_old
          hloc_fin han_fin houter_loan hbor hnotInBor.2 hupd₁ hvalid hOrig hPlain isDag htargets_disj hR_ne hts_nd
          hok hve hpipes_ts hout_len hp_len hpipes_nd hpipes_ne hpipe_ex hΩ_fin_ids hΩ_fin_other hΩ_fin_outer
          hΩ_fin_pipe hF_outer hF_pipes hF_other hbor_frac_sym hsplit_frac_sym hres_frac_sym e.hshadow
        unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac }
  let entries' := wit.ledger.entries.attach.map fun p => ledgerTr p.1 p.2
  have hmap_root : entries'.map (·.ℓ_root) = wit.ledger.entries.map (·.ℓ_root) :=
    cb_attach_map_eq wit.ledger.entries ledgerTr (·.ℓ_root) (·.ℓ_root) (fun _ _ => rfl)
  have hmap_snap : entries'.map (·.snap) = wit.ledger.entries.map (·.snap) :=
    cb_attach_map_eq wit.ledger.entries ledgerTr (·.snap) (·.snap) (fun _ _ => rfl)
  let ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω_fin F_loc' F_anon' F_abs' complSyms' :=
    { entries := entries', nodupRoot := hmap_root ▸ wit.ledger.nodupRoot
      covers := fun ℓ_r hr => by
        obtain ⟨e, he, rfl⟩ := wit.ledger.covers ℓ_r (hsub.2.2.2.2.2.1 ℓ_r hr)
        exact ⟨ledgerTr e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, rfl⟩ }
  let absTr : ∀ e ∈ wit.absLedger.entries,
      AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω_fin F_loc' F_anon' F_abs' wit.shrReqs complSyms' bag'.cancelledFracSym :=
    fun e _ =>
      { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
        q_ret := e.q_ret, q_tot := e.q_tot
        hosted := hsub.2.2.2.2.2.2.1 e.ℓ_root |> fun _ => by
          obtain ⟨A, hA, sn, he⟩ := e.hosted
          obtain ⟨B, hB, _, _, _, _, hcase⟩ := sp_abs_of_old_mem hnd hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe A hA
          refine ⟨B, hB, sn, ?_⟩
          rcases hcase with ⟨hao, hBe⟩ | ⟨p, hp, _, hBe⟩ | ⟨_, _, rfl⟩
          · have houter_fa : ∃ A_o, Ω.findAbs? outerId = some A_o ∧ A_o.entries[idx]? = some (.loanMut ℓ ty_in) := by
              dsimp only [SymLoanTarget.read?] at houter_loan
              cases hfa : Ω.findAbs? outerId with | none => simp [hfa] at houter_loan | some A_o =>
                rw [hfa] at houter_loan; cases he' : A_o.entries[idx]? with | none => simp [he'] at houter_loan | some e' =>
                  rw [he'] at houter_loan; cases e' with
                  | loanMut ℓ' ty' =>
                    simp only [AbsProjEntry.loanVal?, SymValCtx.extract?, Option.bind_some, Option.some.injEq, SymVal.loanMut.injEq] at houter_loan
                    obtain ⟨rfl, rfl⟩ := houter_loan; exact ⟨A_o, rfl, he'⟩
                  | _ => simp [AbsProjEntry.loanVal?] at houter_loan
            obtain ⟨A_o, hfa_o, hget_o⟩ := houter_fa
            have hA_eq : A = A_o := by have h1 := sp_list_mem_find?_id hnd hA; rw [hao, hfa_o] at h1; cases h1; rfl
            subst hA_eq; have hlt := (List.getElem?_eq_some_iff.mp hget_o).1
            have hsp := List.take_append_drop idx A_o.entries
            have hdp : A_o.entries.drop idx = .loanMut ℓ ty_in :: A_o.entries.drop (idx + 1) := by
              rw [List.drop_eq_getElem_cons hlt, (List.getElem?_eq_some_iff.mp hget_o).2]
            rw [← hsp, hdp, List.mem_append, List.mem_cons] at he
            rcases he with h1 | hc | h2
            · exact hBe ▸ List.mem_append_left _ (List.mem_append_left _ h1)
            · cases hc
            · exact hBe ▸ List.mem_append_right _ h2
          · exact hBe ▸ List.mem_append_left _ he
          · exact he
        hL := e.hL, hS := e.hS
        hq_tot := fun B hB => by
          obtain ⟨A, hA, hid, _, _, _, _⟩ := by
            have hfa : ∃ A_o, Ω.findAbs? outerId = some A_o := by
              dsimp only [SymLoanTarget.read?] at houter_loan
              cases hf : Ω.findAbs? outerId with | none => simp [hf] at houter_loan | some Ao => exact ⟨Ao, rfl⟩
            exact sp_abs_of_fin_mem hnd hfa.choose_spec hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe B hB
          exact fun hid' hc' q hq => e.hq_tot A hA (hid.symm.trans hid') (by
            have hcan_eq : B.canEnd = A.canEnd := by
              obtain ⟨_, hA', hid', _, _, hcan', _⟩ := by
                have hfa : ∃ A_o, Ω.findAbs? outerId = some A_o := by
                  dsimp only [SymLoanTarget.read?] at houter_loan
                  cases hf : Ω.findAbs? outerId with | none => simp [hf] at houter_loan | some Ao => exact ⟨Ao, rfl⟩
                exact sp_abs_of_fin_mem hnd hfa.choose_spec hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe B hB
              have hA_eq : A = A' := by
                have h1 := sp_list_mem_find?_id hnd hA; have h2 := sp_list_mem_find?_id hnd hA'
                rw [← hid, hid'] at h1; rw [h2] at h1; cases h1; rfl
              subst hA_eq; exact hcan'
            exact hcan_eq ▸ hc') q hq
        hscaledQtot := e.hscaledQtot
        hsum := by rw [hbag_can e.ℓ_root, hsym_eq e.ℓ_root]; exact e.hsum }
  let absEntries' := wit.absLedger.entries.attach.map fun p => absTr p.1 p.2
  have hmap_abs_root : absEntries'.map (·.ℓ_root) = wit.absLedger.entries.map (·.ℓ_root) :=
    cb_attach_map_eq wit.absLedger.entries absTr (·.ℓ_root) (·.ℓ_root) (fun _ _ => rfl)
  have hmap_abs_tup : (absEntries'.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) =
      (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) :=
    cb_attach_map_eq wit.absLedger.entries absTr (fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) (fun _ _ => rfl)
  let absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω_fin
      F_loc' F_anon' F_abs' wit.shrReqs complSyms' bag'.cancelledFracSym :=
    { entries := absEntries', nodupRoot := hmap_abs_root ▸ wit.absLedger.nodupRoot
      covers := fun ℓ_r hr => by
        obtain ⟨e, he, rfl⟩ := wit.absLedger.covers ℓ_r (hsub.2.2.2.2.2.2.1 ℓ_r hr)
        exact ⟨absTr e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, rfl⟩ }
  have hstat_view : ∀ ℓ', (Ω_fin.crateStaticView sc.sglobSig).getStaticLoan? ℓ' =
      (Ω.crateStaticView sc.sglobSig).getStaticLoan? ℓ' := fun ℓ' => by
    simp only [crateStaticView_getStaticLoan?, SymState.getStaticLoan?, hstat_fin]
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω_fin.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => by rw [hstat_view]; exact wit.statRes.inView x hx
      covers := fun ℓ' ty' hst => wit.statRes.covers ℓ' ty' (hstat_view ℓ' ▸ hst) }
  obtain ⟨dynStatRes', hdyn_upd⟩ := DynStaticShrLoanReserve.transport_congr wit.dynStatRes
    (fun ℓ' ty' hst _ => by simpa [SymState.getStaticLoan?, hstat_fin] using hst)
    (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun _ e _ => e.hstat)
  have hshr_1_to_fin : ∀ ℓ' t₁ snap, findLoanShr? Ω₁ ℓ' = some t₁ → t₁.isHoleTarget = true →
      t₁.read? Ω₁ = some (.loanShr ℓ' snap) →
      ∃ t₂, findLoanShr? Ω_fin ℓ' = some t₂ ∧ t₂.isHoleTarget = true ∧
        t₂.read? Ω_fin = some (.loanShr ℓ' snap) := by
    have habs1 : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hupd₁
    have houter_fa : ∃ A_o, Ω.findAbs? outerId = some A_o ∧ A_o.entries[idx]? = some (.loanMut ℓ ty_in) := by
      dsimp only [SymLoanTarget.read?] at houter_loan
      cases hf : Ω.findAbs? outerId with | none => simp [hf] at houter_loan | some Ao =>
        rw [hf] at houter_loan; cases he' : Ao.entries[idx]? with | none => simp [he'] at houter_loan | some e' =>
          rw [he'] at houter_loan; cases e' with
          | loanMut ℓ'' ty'' =>
            simp only [AbsProjEntry.loanVal?, SymValCtx.extract?, Option.bind_some, Option.some.injEq, SymVal.loanMut.injEq] at houter_loan
            obtain ⟨rfl, rfl⟩ := houter_loan; exact ⟨Ao, rfl, he'⟩
          | _ => simp [AbsProjEntry.loanVal?] at houter_loan
    obtain ⟨A_o, hfa_o, hget_o⟩ := houter_fa
    have hlt_o : idx < A_o.entries.length := (List.getElem?_eq_some_iff.mp hget_o).1
    have habs_fwd := sp_abs_of_old_mem hnd hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
    intro ℓ' t₁ snap hf ht hr
    cases t₁ with
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
    | symHole h_m =>
      refine ⟨.symHole h_m, ?_, rfl, ?_⟩
      · have hmem_fs : ∀ {α β : Type _} {xs : List α} {f : α → Option β} {y : β}, xs.findSome? f = some y → ∃ x ∈ xs, f x = some y := by
          intro α β xs f y h; induction xs with | nil => simp at h | cons x xs ih =>
            simp only [List.findSome?_cons] at h; cases fx : f x with | some z => simp [fx] at h; subst h; exact ⟨x, .head _, fx⟩
            | none => simp [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩
        simp only [findLoanShr?, SymState.getLocal?, SymState.getAnon?, ← hloc_fin, ← han_fin] at hf ⊢
        split at hf
        · exact hf
        · split at hf
          · exact hf
          · exfalso; split at hf
            · rename_i t3 h3; obtain ⟨A, _, hfa'⟩ := hmem_fs h3
              cases hfa'' : Ω₁.findAbs? A.id <;> simp [hfa''] at hfa'
              rcases hfa' with ⟨_, _, _, heq⟩; rw [← heq] at hf; cases hf
            · simp only [Option.map_eq_some_iff] at hf; rcases hf with ⟨_, _, hk⟩; cases hk
      · cases h_m <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_fin, han_fin] using hr
    | absHole aid k C_k =>
      dsimp only [SymReadTarget.read?] at hr
      cases hfa1 : Ω₁.findAbs? aid with | none => simp [hfa1] at hr | some A =>
        rw [hfa1] at hr; cases hget_k : A.entries[k]? with | none => simp [hget_k] at hr | some e =>
          rw [hget_k] at hr
          have hfa : Ω.findAbs? aid = some A := by simpa [SymState.findAbs?, habs1] using hfa1
          obtain ⟨B, hBm, _, _, _, _, hcase⟩ := habs_fwd A (List.mem_of_find?_eq_some hfa)
          have hex2 : ∃ B₂ ∈ Ω_fin.abs, ∃ (idx₂ : Nat) (C₂ : SymValCtx),
              (B₂.entries[idx₂]?.bind (fun (e' : AbsProjEntry) => e'.val?.bind C₂.extract?)) = some (.loanShr ℓ' snap) := by
            rcases hcase with ⟨hao, hBe⟩ | ⟨p, hp, hap, hBe⟩ | ⟨_, _, rfl⟩
            · have hA_eq : A = A_o := by have h1 := sp_list_mem_find?_id hnd (List.mem_of_find?_eq_some hfa); rw [hao, hfa_o] at h1; cases h1; rfl
              subst hA_eq
              have hne_k : k ≠ idx := fun heq => by subst heq; rw [hget_o] at hget_k; injection hget_k with he; subst he; simp [AbsProjEntry.val?] at hr
              let idx₂ := if idx < k then k - 1 + outerEs.length else k
              have hget₂ : B.entries[idx₂]? = some e := by
                rw [hBe]; by_cases hlt_k : idx < k
                · simp only [hlt_k, ↓reduceIte, idx₂, List.append_assoc]
                  rw [List.getElem?_append_right (by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt_o)]; omega)]
                  have hsub' : k - 1 + outerEs.length - (A_o.entries.take idx).length = outerEs.length + (k - idx - 1) := by
                    simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt_o)]; omega
                  rw [hsub', List.getElem?_append_right (by omega), show outerEs.length + (k - idx - 1) - outerEs.length = k - idx - 1 by omega,
                    List.getElem?_drop, show idx + 1 + (k - idx - 1) = k by omega, hget_k]
                · have hlt2 : k < idx := by omega
                  simp only [hlt_k, ↓reduceIte, idx₂, List.append_assoc, List.getElem?_append_left (by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt_o), hlt2])]
                  rw [List.getElem?_take_of_lt hlt2, hget_k]
              exact ⟨B, hBm, idx₂, C_k, by simp [hget₂, hr]⟩
            · exact ⟨B, hBm, k, C_k, by rw [hBe, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hget_k).1, hget_k]; exact hr⟩
            · exact ⟨A, hBm, k, C_k, by simp [hget_k, hr]⟩
          exact os_findLoanShr?_abs_preserve hloc_fin.symm han_fin.symm hwf_fin.partialWF.allUniqueAbs hwf_fin.partialWF.uniqueLoanDefs hf hex2
  have hev_1_to_fin : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env_exec.vals w τ_in a_in →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_fin env_fin.vals w τ_in a_in :=
    sp_evalSymVal_fin_congr hshr_1_to_fin (by rw [hstat_fin, SymHole.write?_staticLoans_eq hupd₁])
      (fun _ _ _ h => by rw [henv_vals]; exact h) (fun _ _ _ h => by rw [henv_vals]; exact h)
  let wit' : CharonStateWit sc γt Ω_fin env_fin :=
    { L := wit.L, Γ := wit.Γ, Γ_symB := wit.Γ_symB, vals_symB := wit.vals_symB, S := wit.S
      anonTy? := wit.anonTy?, anonApp? := anonApp?', F_loc := F_loc', F_anon := F_anon'
      F_abs := F_abs', complSyms := complSyms', llbcLoc := llbcLoc', llbcAnon := llbcAnon'
      slotRes := wit.slotRes, U := wit.U, ectx := ectx', edges := wit.edges
      shrReqs := wit.shrReqs, shrReqsNil := wit.shrReqsNil, loanTy? := wit.loanTy?
      ledger := ledger', callShrBag := bag'
      callShrBagRetPinned := fun w hw => by
        dsimp only [bag', spRemapBag] at hw; rw [List.mem_map] at hw; rcases hw with ⟨w₀, hw₀, rfl⟩
        exact wit.callShrBagRetPinned w₀ hw₀
      callShrBagParkedPinned := fun w hw p hp => by
        dsimp only [bag', spRemapBag] at hw; rw [List.mem_map] at hw; rcases hw with ⟨w₀, hw₀, rfl⟩
        dsimp only at hp; rw [List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
        have hℓ : (if !p₀.isCancelled && (p₀.aid == outerId) && (idx < p₀.idx) then
            { p₀ with idx := p₀.idx - 1 + outerEs.length } else p₀).ℓ_in = p₀.ℓ_in := by split <;> rfl
        rw [hℓ]; exact wit.callShrBagParkedPinned w₀ hw₀ p₀ hp₀
      callShrSubpinsPinned := wit.callShrSubpinsPinned
      absLedger := absLedger', statRes := statRes', dynStatRes := dynStatRes'
      extShrRetired := wit.extShrRetired, localShrSide := wit.localShrSide, absShrSide := wit.absShrSide
      placePin := wit.placePin, slotResWit := slotResWit', Γ_symB_free := wit.Γ_symB_free
      F_abs_free := F_abs_free', extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub }
  iapply (CharonStateInterp_intro wit')
  unfold CharonStateInterpBody; dsimp only [wit']
  isplitr; · ipureintro; exact hwf_fin
  isplitr; · ipureintro; exact sp_symEnvCoherence_fin hwf_fin hnd hloc_fin han_fin hstat_fin henv_vals
    houter_loan hbor hnotInBor.2 hupd₁ hnoloan_vin isDag hok hve hpipes_ts hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe hcoh
  isplitr; · ipureintro; exact sp_extRootLoanMapInj_fin hnd hloc_fin han_fin hstat_fin
    houter_loan hbor hupd₁ hnoloan_vin isDag hok hve hpipes_ts hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe hinj
  isplitr
  · ipureintro
    refine ⟨sp_charonWireCoherent_fin hsrCoh hwf henv_orig houter_loan hbor hborTy hvalid hupd₁ hnoloan_vin
        isDag hts_nd hok hve hpipes_ts hcount_pipes hpipe_regs hcover_regs
        hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe hectxs hwire,
      ?_, ?_, ?_, ?_, ?_, ?_, hsymBFree, hfa_free', hextPin hex⟩
    · rw [hmap_snap]; exact sp_allShrRefLoansPinned_fin hnd hloc_fin han_fin
        houter_loan hbor hupd₁ hnoloan_vin isDag hok hve hpipes_ts hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe hpin
    · exact sp_unsizeReadyInv_fin hnd hloc_fin han_fin hloans_sub hmut_sub
        houter_loan hbor hupd₁ hnoloan_vin isDag hok hve hpipes_ts hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe huns
    · exact sp_symBLeafCoherent_fin hnd hloc_fin han_fin hstat_fin henv_vals
        houter_loan hbor hupd₁ hnoloan_vin isDag hok hve hpipes_ts hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe hsb
    · intro e' he'; simp only [ledger', entries', List.mem_map, List.mem_attach, true_and, Subtype.exists] at he'
      rcases he' with ⟨e, he, rfl⟩; exact hqret e he
    · refine ⟨fun e' he' => ?_, hlocCov.2⟩
      simp only [ledger', entries', List.mem_map, List.mem_attach, true_and, Subtype.exists] at he'
      rcases he' with ⟨e, he, rfl⟩; exact hlocCov.1 e he
    · rw [hmap_abs_tup]; exact habsCov
  isplitr; · iexact Hsglob
  isplitl [Hloc]; · iexact Hloc
  isplitl [Han]; · iexact Han
  isplitl [Hpoly]; · unfold OwnAnonPolyVals; rw [han_fin]; iexact Hpoly
  isplitl [HanPay]
  · iapply (AnonMutPayloads_congr_eval sc.env sc.ctx sc.bridge wit.L γt wit.U sc.opaqueAdts sc.sglobSig wit.anonTy?
      (fun _ _ => rfl) (fun _ _ _ _ => .rfl) hev_1_to_fin (fun _ _ _ => by rw [henv_vals])
      (fun _ _ _ _ h => by rw [henv_vals] at h; exact h) (fun _ _ _ _ => .rfl) han_fin.symm anonApp?' llbcAnon')
    iexact HanPay
  isplitr; · iexact Hbdp
  isplitl [Hdag]; · iexact Hdag
  isplitl [HshrDag']; · iexact HshrDag'
  isplitl [Hbag]; · iapply (spRemapBag_inv wit.callShrBag outerId idx outerEs.length).mpr; iexact Hbag
  isplitl [Hled]
  · unfold LocalShrLoanLedger.inv
    refine (cb_bigSepL_attach_map_eq wit.ledger.entries ledgerTr (·.retTok) (·.retTok) fun _ _ => rfl) $$ Hled
  isplitl [HabsLed]
  · unfold AbsShrLoanLedger.inv
    refine (cb_bigSepL_attach_map_eq wit.absLedger.entries absTr (·.retTok) (·.retTok) fun _ _ => rfl) $$ HabsLed
  isplitl [Hstat]; · iexact Hstat
  isplitl [Hdyn]; · iapply hdyn_upd; iexact Hdyn
  isplitl [Hcomp Hcompl]
  · iapply sp_complSymsTokBag_append
    isplitl [Hcomp]; · iexact Hcomp
    · iapply sp_symValErasedComplBag_to_ComplSymsTokBag; iexact Hcompl
  isplitr; · iexact Hlb
  · exact Hret

private theorem sp_valLoanMutCompat_iff (ℓ₀ : LLBC.Loan) (τ₂ : SymTy) :
    ∀ v : SymVal, valLoanMutCompat ℓ₀ τ₂ v = true ↔
      ∀ τ_l, SymValHasLoanMutAt ℓ₀ τ_l v → mutBorrowLoanTyCompat τ₂ τ_l = true := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    simp only [valLoanMutCompat, true_iff]; intro τ_l h; cases h
  | loanMut ℓ' τ' =>
    simp only [valLoanMutCompat]; constructor
    · intro h τ_l hl; cases hl; simp at h; exact h
    · intro h; by_cases he : ℓ' = ℓ₀
      · subst he; simp [h τ' .here]
      · simp [beq_false_of_ne he]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [valLoanMutCompat, ih]; constructor
    · intro h τ_l hl; cases hl with | box hl' => exact h τ_l hl' | borrowMut hl' => exact h τ_l hl' | loanShr hl' => exact h τ_l hl'
    · intro h τ_l hl; first | exact h τ_l (.box hl) | exact h τ_l (.borrowMut hl) | exact h τ_l (.loanShr hl)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hlist : ∀ gs : List SymVal,
        (∀ g ∈ gs, valLoanMutCompat ℓ₀ τ₂ g = true ↔ ∀ τ_l, SymValHasLoanMutAt ℓ₀ τ_l g → mutBorrowLoanTyCompat τ₂ τ_l = true) →
        valListLoanMutCompat ℓ₀ τ₂ gs = true ↔
          ∀ g ∈ gs, ∀ τ_l, SymValHasLoanMutAt ℓ₀ τ_l g → mutBorrowLoanTyCompat τ₂ τ_l = true := by
      intro gs hgs; induction gs with
      | nil => simp [valListLoanMutCompat]
      | cons g gs ihg =>
        simp only [valListLoanMutCompat, Bool.and_eq_true, (hgs g (.head _)), ihg fun z hz => hgs z (.tail _ hz)]
        exact ⟨fun ⟨h1, h2⟩ z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ h1) (h2 z),
          fun h => ⟨h g (.head _), fun z hz => h z (.tail _ hz)⟩⟩
    rw [valLoanMutCompat, hlist fs ih]; constructor
    · intro h τ_l hl
      first | (cases hl with | tuple hf hl' => exact h _ hf τ_l hl')
            | (cases hl with | variant hf hl' => exact h _ hf τ_l hl')
            | (cases hl with | array hf hl' => exact h _ hf τ_l hl')
            | (cases hl with | slice hf hl' => exact h _ hf τ_l hl')
    · intro h f hf τ_l hl
      first | exact h τ_l (.tuple hf hl) | exact h τ_l (.variant hf hl)
            | exact h τ_l (.array hf hl) | exact h τ_l (.slice hf hl)

private theorem sp_loanMutEraseTyCompat_mono {Ω₁ Ω₂ : SymState} {ℓ₀ : LLBC.Loan} {τ₂ : SymTy}
    (hsub : ∀ τ_l, hasLoanMutAt Ω₂ ℓ₀ τ_l → hasLoanMutAt Ω₁ ℓ₀ τ_l)
    (hc : loanMutEraseTyCompat Ω₁ ℓ₀ τ₂ = true) :
    loanMutEraseTyCompat Ω₂ ℓ₀ τ₂ = true := by
  have hall : ∀ τ_l, hasLoanMutAt Ω₁ ℓ₀ τ_l → mutBorrowLoanTyCompat τ₂ τ_l = true := by
    intro τ_l hm
    unfold loanMutEraseTyCompat at hc; simp only [Bool.and_eq_true, List.all_eq_true] at hc
    rcases hm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hm⟩
    · have h1 := hc.1.1 (x, .live v) ((Ω₁.getLocal?_eq_some_iff_mem_toList x _).mp hx)
      exact (sp_valLoanMutCompat_iff ℓ₀ τ₂ v).mp h1 τ_l hv
    · have h1 := hc.1.2 (u, v) ((Ω₁.getAnon?_eq_some_iff_mem_toList u v).mp hu)
      exact (sp_valLoanMutCompat_iff ℓ₀ τ₂ v).mp h1 τ_l hv
    · have h1 := hc.2 A hA e he
      cases e with
      | loanMut ℓ' τ' =>
        simp only at h1; rcases hm with ⟨rfl, rfl⟩; simp at h1; exact h1
      | borrowMut _ v | loanShr _ v => exact (sp_valLoanMutCompat_iff ℓ₀ τ₂ v).mp h1 τ_l hm
      | _ => cases hm
  have hall2 : ∀ τ_l, hasLoanMutAt Ω₂ ℓ₀ τ_l → mutBorrowLoanTyCompat τ₂ τ_l = true := fun τ_l hm => hall τ_l (hsub τ_l hm)
  unfold loanMutEraseTyCompat; simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun ⟨x, s⟩ hx => ?_, fun ⟨u, v⟩ hu => ?_⟩, fun A hA e he => ?_⟩
  · cases s with | dead _ => rfl | live v =>
      exact (sp_valLoanMutCompat_iff ℓ₀ τ₂ v).mpr fun τ_l hv => hall2 τ_l (Or.inl ⟨x, v, (Ω₂.getLocal?_eq_some_iff_mem_toList x _).mpr hx, hv⟩)
  · exact (sp_valLoanMutCompat_iff ℓ₀ τ₂ v).mpr fun τ_l hv => hall2 τ_l (Or.inr (Or.inl ⟨u, v, (Ω₂.getAnon?_eq_some_iff_mem_toList u v).mpr hu, hv⟩))
  · cases e with
    | loanMut ℓ' τ' =>
      dsimp only; by_cases heq : ℓ' = ℓ₀
      · subst heq; simp [hall2 τ' (Or.inr (Or.inr ⟨A, hA, .loanMut ℓ' τ', he, rfl, rfl⟩))]
      · simp [beq_false_of_ne heq]
    | borrowMut ℓ' v =>
      exact (sp_valLoanMutCompat_iff ℓ₀ τ₂ v).mpr fun τ_l hv => hall2 τ_l (Or.inr (Or.inr ⟨A, hA, .borrowMut ℓ' v, he, hv⟩))
    | loanShr ℓ' v =>
      exact (sp_valLoanMutCompat_iff ℓ₀ τ₂ v).mpr fun τ_l hv => hall2 τ_l (Or.inr (Or.inr ⟨A, hA, .loanShr ℓ' v, he, hv⟩))
    | _ => rfl

/-- Transfer `MutLoanSlotTyCoherent`'s 4-part witness for any `.borrowMut ℓ₀ v₀` entry that
    already existed in `C ∈ Ω.abs` along `hasLoanMutAt` monotonicity and `loanMutEraseTyCompat`
    preservation (`mutLoanCoherentFin`). -/
theorem splitPending_mutLoanCoherent_preserved_entry
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {Ω Ω_fin : SymState}
    (hmut_old : MutLoanSlotTyCoherent sc.env L U Ω)
    (hmut_sub : ∀ ℓ' ty', hasLoanMutAt Ω_fin ℓ' ty' → hasLoanMutAt Ω ℓ' ty')
    {C : RegionAbs} (hC : C ∈ Ω.abs) {e₁ : AbsProjEntry} (he₁ : e₁ ∈ C.entries)
    {ℓ₀ : LLBC.Loan} {v₀ : SymVal}
    (heq : e₁ = .borrowMut ℓ₀ v₀) (hv : v₀.hasNoLoansOrBorrows = true)
    (hcomp_tr : ∀ τ₂, loanMutEraseTyCompat Ω ℓ₀ τ₂ = true →
      loanMutEraseTyCompat Ω_fin ℓ₀ τ₂ = true) :
    ∃ τ₂, v₀.absBorrowMutPointeeTy? = some τ₂ ∧
      loanMutEraseTyCompat Ω_fin ℓ₀ τ₂ = true ∧
      (∀ e_sl, ovsStripPatternsCore τ₂ = .slice e_sl → U (L ℓ₀) = none ∨
        ∃ len, U (L ℓ₀) = some len ∧
          ∀ H_elem, sc.env.resolve? e_sl = some H_elem →
            (_root_.MiniRust.Ty.Array H_elem.semInterp.resolvedTy.ty (Int.ofNat len)).Wf T pc.env.prog) ∧
      (∀ ty, hasLoanMutAt Ω_fin ℓ₀ ty →
        (τ₂.eqUpToRegions ty = true ∧ τ₂.eraseSlotTy = ty.eraseSlotTy) ∨
        (∃ e₁' e₂ len, τ₂ = .slice e₁' ∧ ty = .array e₂ len ∧
          e₁'.eqUpToRegions e₂ = true ∧ e₁'.eraseSlotTy = e₂.eraseSlotTy ∧ U (L ℓ₀) = some len)) := by
  obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut_old C hC e₁ he₁ ℓ₀ v₀ heq hv
  exact ⟨τ₂, hpt, hcomp_tr τ₂ hcomp, hwf_sl, fun ty hty => hmatch ty (hmut_sub ℓ₀ ty hty)⟩

/-- Unconditional **Phase-2 `mutLoanCoherentFin`** (`MutLoanSlotTyCoherent sc.env wit.L wit.U Ω_fin`). -/
theorem splitPending_mutLoanCoherentFin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {γt : LLBCThreadId} {Ω Ω_fin : SymState} {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec) {v_inner : SymVal} {ty_in : SymTy}
    (hmut : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω)
    (hInnerCoh : SpInnerBorrowMutCoherent sc wit.L wit.U Ω v_inner ty_in)
    (hent : ∀ B ∈ Ω_fin.abs, ∀ e₁ ∈ B.entries, ∀ ℓ₀ v₀, e₁ = .borrowMut ℓ₀ v₀ → v₀.hasNoLoansOrBorrows = true →
      (∃ C ∈ Ω.abs, e₁ ∈ C.entries) ∨
      (∃ ℓ_in ty', e₁ = .borrowMut ℓ_in (.ignored ty') ∧ SpNestedBorrowMutAt ℓ_in ty' v_inner ty_in))
    (hmut_sub : ∀ ℓ' ty', hasLoanMutAt Ω_fin ℓ' ty' → hasLoanMutAt Ω ℓ' ty') :
    MutLoanSlotTyCoherent sc.env wit.L wit.U Ω_fin := by
  intro B hB e₁ he₁ ℓ₀ v₀ heq hv
  rcases hent B hB e₁ he₁ ℓ₀ v₀ heq hv with ⟨C, hC, heC⟩ | ⟨ℓ_in, ty', heq_i, hsp⟩
  · exact splitPending_mutLoanCoherent_preserved_entry sc hmut hmut_sub hC heC heq hv
      (fun τ₂ hc => sp_loanMutEraseTyCompat_mono (hmut_sub ℓ₀) hc)
  · rw [heq] at heq_i; injection heq_i with rfl rfl
    refine ⟨ty', rfl, ?_, (hInnerCoh ℓ_in ty' hsp).1, fun ty hty => (hInnerCoh ℓ_in ty' hsp).2 ty (hmut_sub ℓ_in ty hty)⟩
    have hall : ∀ τ_l, hasLoanMutAt Ω_fin ℓ_in τ_l → mutBorrowLoanTyCompat ty' τ_l = true := fun τ_l hm => by
      rcases (hInnerCoh ℓ_in ty' hsp).2 τ_l (hmut_sub ℓ_in τ_l hm) with ⟨heq_r, _⟩ | ⟨e₁, e₂, _, rfl, rfl, heq_r, _⟩
      · simp [mutBorrowLoanTyCompat, heq_r]
      · simp [mutBorrowLoanTyCompat, heq_r]
    exact sp_loanMutEraseTyCompat_mono (Ω₁ := Ω_fin) (Ω₂ := Ω_fin) (fun _ h => h) (by
      unfold loanMutEraseTyCompat; simp only [Bool.and_eq_true, List.all_eq_true]
      refine ⟨⟨fun ⟨x, s⟩ hx => ?_, fun ⟨u, v⟩ hu => ?_⟩, fun A hA e he => ?_⟩
      · cases s with | dead _ => rfl | live v =>
          exact (sp_valLoanMutCompat_iff ℓ_in ty' v).mpr fun τ_l hv' => hall τ_l (Or.inl ⟨x, v, (Ω_fin.getLocal?_eq_some_iff_mem_toList x _).mpr hx, hv'⟩)
      · exact (sp_valLoanMutCompat_iff ℓ_in ty' v).mpr fun τ_l hv' => hall τ_l (Or.inr (Or.inl ⟨u, v, (Ω_fin.getAnon?_eq_some_iff_mem_toList u v).mpr hu, hv'⟩))
      · cases e with
        | loanMut ℓ' τ' =>
          dsimp only; by_cases heq' : ℓ' = ℓ_in
          · subst heq'; simp [hall τ' (Or.inr (Or.inr ⟨A, hA, .loanMut ℓ' τ', he, rfl, rfl⟩))]
          · simp [beq_false_of_ne heq']
        | borrowMut ℓ' v => exact (sp_valLoanMutCompat_iff ℓ_in ty' v).mpr fun τ_l hv' => hall τ_l (Or.inr (Or.inr ⟨A, hA, .borrowMut ℓ' v, he, hv'⟩))
        | loanShr ℓ' v => exact (sp_valLoanMutCompat_iff ℓ_in ty' v).mpr fun τ_l hv' => hall τ_l (Or.inr (Or.inr ⟨A, hA, .loanShr ℓ' v, he, hv'⟩))
        | _ => rfl)

theorem sph_ownNestedMutTargetValCore_mono_ticket_loan
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket₁ subTicket₂ : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ℓ₁ ℓ₂ : LLBC.Loan)
    (htk : ∀ ρ k p, subTicket₁ ρ ℓ₁ k p ⊢@{IProp GF} subTicket₂ ρ ℓ₂ k p) :
    ∀ (fuel : Nat) (τ : SymTy) (a : sc.ctx.carrier τ) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
      (nextIdx : RegionVar → Nat),
      ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool subTicket₁ γt ℓ₁ fuel τ a mv ty_mr nextIdx ⊢@{IProp GF}
        ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool subTicket₂ γt ℓ₂ fuel τ a mv ty_mr nextIdx := by
  intro fuel; induction fuel with
  | zero => intro τ a mv ty_mr nextIdx; rw [ownNestedMutTargetValCore.eq_def, ownNestedMutTargetValCore.eq_def]; exact .rfl
  | succ fuel' ih =>
    have hlist : ∀ (τs : List SymTy) (as' : List (Σ τ, sc.ctx.carrier τ)) (mrs : List (MrValue × _root_.MiniRust.Ty)) (ni : RegionVar → Nat),
        (∀ t ∈ τs, ∀ a' mv' ty' ni',
          ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool subTicket₁ γt ℓ₁ (fuel' + 1) t a' mv' ty' ni' ⊢@{IProp GF}
            ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool subTicket₂ γt ℓ₂ (fuel' + 1) t a' mv' ty' ni') →
        ownNestedMutTargetValCoreList sc.env sc.ctx sc.bridge opaqueSpec shrPool subTicket₁ γt ℓ₁ (fuel' + 1) τs as' mrs ni ⊢@{IProp GF}
          ownNestedMutTargetValCoreList sc.env sc.ctx sc.bridge opaqueSpec shrPool subTicket₂ γt ℓ₂ (fuel' + 1) τs as' mrs ni := by
      intro τs; induction τs with
      | nil => intro as' mrs ni _; cases as' <;> cases mrs <;> (rw [ownNestedMutTargetValCoreList.eq_def, ownNestedMutTargetValCoreList.eq_def]; exact .rfl)
      | cons t τs ihl =>
        intro as' mrs ni hih; cases as' with
        | nil => rw [ownNestedMutTargetValCoreList.eq_def, ownNestedMutTargetValCoreList.eq_def]; exact .rfl
        | cons va as' => cases mrs with
          | nil => rw [ownNestedMutTargetValCoreList.eq_def, ownNestedMutTargetValCoreList.eq_def]; exact .rfl
          | cons mr mrs =>
            rw [ownNestedMutTargetValCoreList.eq_def, ownNestedMutTargetValCoreList.eq_def]; dsimp only; split
            · exact BI.sep_mono (hih t (.head _) _ _ _ ni) (ihl as' mrs _ fun z hz => hih z (.tail _ hz))
            · exact .rfl
    have helem : ∀ (el : SymTy) (xs : List (sc.ctx.carrier el)) (mvs : List MrValue) (em : _root_.MiniRust.Ty) (ni : RegionVar → Nat),
        (∀ a' mv' ni',
          ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool subTicket₁ γt ℓ₁ (fuel' + 1) el a' mv' em ni' ⊢@{IProp GF}
            ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool subTicket₂ γt ℓ₂ (fuel' + 1) el a' mv' em ni') →
        ownNestedMutTargetValCoreElemList sc.env sc.ctx sc.bridge opaqueSpec shrPool subTicket₁ γt ℓ₁ (fuel' + 1) el xs mvs em ni ⊢@{IProp GF}
          ownNestedMutTargetValCoreElemList sc.env sc.ctx sc.bridge opaqueSpec shrPool subTicket₂ γt ℓ₂ (fuel' + 1) el xs mvs em ni := by
      intro el xs; induction xs with
      | nil => intro mvs em ni _; cases mvs <;> (rw [ownNestedMutTargetValCoreElemList.eq_def, ownNestedMutTargetValCoreElemList.eq_def]; exact .rfl)
      | cons x xs ihx =>
        intro mvs em ni hih; cases mvs with
        | nil => rw [ownNestedMutTargetValCoreElemList.eq_def, ownNestedMutTargetValCoreElemList.eq_def]; exact .rfl
        | cons mv mvs =>
          rw [ownNestedMutTargetValCoreElemList.eq_def, ownNestedMutTargetValCoreElemList.eq_def]; dsimp only
          exact BI.sep_mono (hih x mv ni) (ihx mvs em _ hih)
    intro τ; induction τ using SymTy.ind with
    | pattern b p ihp =>
      intro a mv ty_mr ni; rw [ownNestedMutTargetValCore.eq_def, ownNestedMutTargetValCore.eq_def]; dsimp only
      split; · exact .rfl; · exact ihp _ mv ty_mr ni
    | box i ihi =>
      intro a mv ty_mr ni; rw [ownNestedMutTargetValCore.eq_def, ownNestedMutTargetValCore.eq_def]; dsimp only
      split; · exact .rfl
      · exact BI.exist_mono fun _ => BI.exist_mono fun _ => BI.exist_mono fun _ => BI.exist_mono fun _ =>
          BI.sep_mono .rfl (BI.sep_mono .rfl (ihi _ _ _ ni))
    | ref ρ i rk ihi =>
      intro a mv ty_mr ni; cases rk with
      | Shared => rw [ownNestedMutTargetValCore.eq_def, ownNestedMutTargetValCore.eq_def]; exact .rfl
      | Mut =>
        rw [ownNestedMutTargetValCore.eq_def, ownNestedMutTargetValCore.eq_def]; dsimp only
        split; · exact .rfl; · split; · exact .rfl; · split
          · split; · exact BI.exist_mono fun _ => BI.exist_mono fun _ => BI.exist_mono fun _ =>
                BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl (htk ρ (ni ρ) _))); · exact .rfl
          · exact BI.exist_mono fun _ => BI.exist_mono fun _ => BI.exist_mono fun _ => BI.exist_mono fun _ => BI.exist_mono fun _ =>
              BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono (htk ρ (ni ρ) _) (ihi _ _ _ _))))
    | tuple elems ihe =>
      intro a mv ty_mr ni; rw [ownNestedMutTargetValCore.eq_def, ownNestedMutTargetValCore.eq_def]; dsimp only
      split; · exact .rfl; · cases mrTupleParts? mv ty_mr with | none => exact .rfl | some mrParts =>
          dsimp only; split; exact hlist elems _ mrParts ni ihe; exact .rfl
    | array el len ihel =>
      intro a mv ty_mr ni; rw [ownNestedMutTargetValCore.eq_def, ownNestedMutTargetValCore.eq_def]; dsimp only
      split; · exact .rfl; · cases mrArrayParts? mv ty_mr with | none => exact .rfl | some ⟨mvs, em⟩ =>
          dsimp only; split; exact helem el _ mvs em ni fun a' mv' ni' => ihel a' mv' em ni'; exact .rfl
    | slice el ihel =>
      intro a mv ty_mr ni; rw [ownNestedMutTargetValCore.eq_def, ownNestedMutTargetValCore.eq_def]; dsimp only
      split; · exact .rfl; · cases mrSliceParts? mv ty_mr with | none => exact .rfl | some ⟨mvs, em⟩ =>
          dsimp only; split; exact helem el _ mvs em ni fun a' mv' ni' => ihel a' mv' em ni'; exact .rfl
    | adt id rs ts cs trs _ =>
      intro a mv ty_mr ni; rw [ownNestedMutTargetValCore.eq_def, ownNestedMutTargetValCore.eq_def]; dsimp only
      split; · exact .rfl; · cases opaqueSpec.ownAdt? sc.ctx γt id rs ts cs trs a mv ty_mr {} with
        | some _ => exact .rfl
        | none => cases structFieldSymTys? sc.env.krate id rs ts cs trs with
          | some fTys =>
            cases sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fTys a <;> cases mrTupleParts? mv ty_mr <;> dsimp only
            all_goals first | exact .rfl | (split; exact hlist _ _ _ ni fun _ _ => ih _ _ _ _ _; exact .rfl)
          | none =>
            cases sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a <;> cases mrEnumParts? mv ty_mr <;> dsimp only
            all_goals first | exact .rfl | (split; cases enumAdtVariantFields? sc.env.krate [] id rs ts cs trs _ (some _) sc.ctx.aliasFuel with
              | none => exact .rfl | some ⟨_, vFT⟩ => dsimp only; split; split; exact hlist _ _ _ ni fun _ _ => ih _ _ _ _ _; exact .rfl; exact .rfl; exact .rfl)
    | _ => intro a mv ty_mr ni; rw [ownNestedMutTargetValCore.eq_def, ownNestedMutTargetValCore.eq_def]; exact .rfl

end FinishSplitPendingAndCoherent

/-! ## Section 2: Silent Kernel Sanity Canaries (`private example`) -/

section SplitPendingHoleCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {γt : LLBCThreadId} {Ω Ω_fin : SymState} {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec) {v_inner : SymVal} {ty_in : SymTy}
    (hmut : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω)
    (hInnerCoh : SpInnerBorrowMutCoherent sc wit.L wit.U Ω v_inner ty_in)
    (hent : ∀ B ∈ Ω_fin.abs, ∀ e₁ ∈ B.entries, ∀ ℓ₀ v₀, e₁ = .borrowMut ℓ₀ v₀ → v₀.hasNoLoansOrBorrows = true →
      (∃ C ∈ Ω.abs, e₁ ∈ C.entries) ∨
      (∃ ℓ_in ty', e₁ = .borrowMut ℓ_in (.ignored ty') ∧ SpNestedBorrowMutAt ℓ_in ty' v_inner ty_in))
    (hmut_sub : ∀ ℓ' ty', hasLoanMutAt Ω_fin ℓ' ty' → hasLoanMutAt Ω ℓ' ty') :
    MutLoanSlotTyCoherent sc.env wit.L wit.U Ω_fin :=
  splitPending_mutLoanCoherentFin sc wit hmut hInnerCoh hent hmut_sub

end SplitPendingHoleCanaries

end Aeneas.IrisWP