/-
  Wave-3B Soundness of `ReorgOneWithEnv.splitPendingMutBorrow` &
  `ReorgOneWithEnv.splitPendingMutBorrowMulti` (`Aeneas.IrisWP.ReorgSoundSplitPending`, Module `M50`).

  Pre-staged for Barrier `B3a` (`OwnState.olean`) promotion into
  `Proofs/Aeneas/IrisWP/ReorgSoundSplitPending.lean` (building on
  `Proofs/Aeneas/IrisWP/ReorgSoundSplitPendingCore.lean`):
  - **Section 1 (`PureSplitPendingHelpers` & `SplitPendingB3aHooks`)**:
      `OwnValShrOnly_splitPendingByTy_absF` / `OwnValShrOnly_splitPendingByTyDag_multiF`
      shared-loan fraction conservation (zero `OwnValLoanFrac` / `v_in_llbc` / `ownRel` duplication),
      plus modular `SplitPendingB3aHooks` isolating `B3a` hooks.
  - **Section 2 (`ReorgOneWithEnv_splitPendingMutBorrow_sound`)**:
      Uniform `LUpd1` ghost-step soundness of `ReorgOneWithEnv.splitPendingMutBorrow`.
  - **Section 3 (`ReorgOneWithEnv_splitPendingMutBorrowMulti_sound` & Dispatcher)**:
      Uniform `LUpd1` ghost-step soundness of `ReorgOneWithEnv.splitPendingMutBorrowMulti`
      and combined `ReorgOneWithEnv_splitPending_sound{_ext}` dispatchers.
  - **Section 4**: Silent kernel sanity canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.OwnState
import Proofs.Aeneas.IrisWP.OwnStateDagSplitPending
import Proofs.Aeneas.IrisWP.OwnStatePlaceAndAnon
import Proofs.Aeneas.IrisWP.OwnStateSlotRes
import Proofs.Aeneas.IrisWP.ReorgSoundSplitPendingCore
import Proofs.Aeneas.Sym.SemanticsITreeStmts
import Proofs.Aeneas.Sym.StateWF.ReorgWF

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

/-! ## Section 1: `OwnValShrOnly` Splitting & `B3a` Integration Hooks -/

section PureSplitPendingHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem sp_findAbs?_mem {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (h : Ω.findAbs? aid = some A) : A ∈ Ω.abs := by
  dsimp only [SymState.findAbs?] at h; exact List.mem_of_find?_eq_some h

private theorem sp_findAbs?_map_preserve {xs : List RegionAbs} {f : RegionAbs → RegionAbs}
    (hf : ∀ B, (f B).id = B.id) (aid : AbsId) :
    (xs.map f).find? (fun B => B.id == aid) = (xs.find? (fun B => B.id == aid)).map f := by
  induction xs with
  | nil => rfl
  | cons B Bs ih => simp only [List.map_cons, List.find?_cons, hf B]; cases B.id == aid <;> simp [ih]

private theorem sp_updateAbsEntries_find_ne {Ω : SymState} {aid bid : AbsId}
    {es' : List AbsProjEntry} (hne : bid ≠ aid) :
    (Ω.updateAbsEntries aid es').findAbs? bid = Ω.findAbs? bid := by
  dsimp only [SymState.findAbs?, SymState.updateAbsEntries]
  rw [sp_findAbs?_map_preserve (fun B => by split <;> rfl)]
  cases hf : Ω.abs.find? (fun B => B.id == bid) with
  | none => rfl
  | some B =>
    have hBid : B.id = bid := os_findAbs?_id (by simpa [SymState.findAbs?] using hf)
    have hneq : (B.id == aid) = false := beq_false_of_ne (hBid ▸ hne)
    dsimp only [Option.map]; rw [hneq]; rfl

private theorem sp_updateAbsEntries_find_self {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    {es' : List AbsProjEntry} (hfa : Ω.findAbs? aid = some A) :
    (Ω.updateAbsEntries aid es').findAbs? aid = some { A with entries := es' } := by
  have hAid : A.id = aid := os_findAbs?_id hfa
  dsimp only [SymState.findAbs?, SymState.updateAbsEntries] at hfa ⊢
  rw [sp_findAbs?_map_preserve (fun B => by split <;> rfl), hfa]
  simp [hAid]

private theorem sp_zip_pipes_aux (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_inner : SymVal) (ty_in : SymTy) :
    ∀ (ts : List SplitPendingTarget) (fss : List (List AbsEntryFrac)), fss.length = ts.length →
      let pipes := (ts.zip fss).map fun p => (p.1.pipeId, (splitPendingByTyDag p.1.R_reg v_inner ty_in).2, p.2)
      pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
      (∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ₀ : LLBC.Loan),
        (pipes.map fun p => absEntriesShrFracSum owns' L' p.2.1 p.2.2 ℓ₀).sum =
        ovsTargetsFracSum owns' L' (fun t => (splitPendingByTyDag t.R_reg v_inner ty_in).2) ts fss ℓ₀) ∧
      ((∀ fs ∈ fss, ∀ f ∈ fs, f ≠ .parked) → ∀ p ∈ pipes, ∀ f ∈ p.2.2, f ≠ .parked) ∧
      (([∗list] p ∈ ts.zip fss, InterpAbsEntriesF env L Γ Γ_symB S γt (splitPendingByTyDag p.1.R_reg v_inner ty_in).2 p.2) ⊢@{IProp GF}
        ([∗list] p ∈ pipes, InterpAbsEntriesF env L Γ Γ_symB S γt p.2.1 p.2.2))
  | [], [], _ => by
      refine ⟨rfl, fun _ _ _ => rfl, (fun _ _ hp => by cases hp), ?_⟩
      iintro _; simp only [List.zip_nil_left, List.map_nil]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | _ :: _, [], hl | [], _ :: _, hl => by simp at hl
  | t :: ts, fs :: fss, hl => by
    simp only [List.length_cons, Nat.succ.injEq] at hl
    have ⟨hfst, hsum, hnp, Hsep⟩ := sp_zip_pipes_aux env L Γ Γ_symB S γt v_inner ty_in ts fss hl
    refine ⟨by simpa [List.zip_cons_cons] using hfst, fun owns' L' ℓ₀ => ?_, fun hnp_all p hp => ?_, ?_⟩
    · simp only [ovsTargetsFracSum, List.zip_cons_cons, List.map_cons, List.sum_cons] at hsum ⊢; congr 1; exact hsum owns' L' ℓ₀
    · simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hp
      rcases hp with rfl | htl
      · exact hnp_all fs (.head _)
      · exact hnp (fun g hg => hnp_all g (.tail _ hg)) p htl
    · simp only [List.zip_cons_cons, List.map_cons]; iintro H
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨H1, H2⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; ihave H2' := Hsep $$ H2; iframe H1 H2'

private theorem sp_zip_mem_find? (v_inner : SymVal) (ty_in : SymTy) :
    ∀ (ts : List SplitPendingTarget) (fss : List (List AbsEntryFrac)), (ts.map SplitPendingTarget.pipeId).Nodup →
      ∀ t ∈ ts, ∀ fs_p, (t, fs_p) ∈ ts.zip fss → ((ts.zip fss).find? (fun q => q.1 == t)).elim [] Prod.snd = fs_p
  | [], _, _, _, ht, _, _ => by cases ht
  | _ :: _, [], _, _, _, _, hm => by simp at hm
  | x :: xs, fs :: fss, hnd, t, ht, fs_p, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd; simp only [List.zip_cons_cons, List.mem_cons, List.find?_cons] at hm ⊢
    rcases hm with h_eq | h_tl
    · cases h_eq; simp
    · have hne_x : (x == t) = false := beq_false_of_ne fun h => by
        subst h; exact hnd.1 (List.mem_map.mpr ⟨x, (List.mem_cons.mp ht).resolve_left (fun _ =>
          hnd.1 (List.mem_map.mpr ⟨x, (List.of_mem_zip h_tl).1, rfl⟩)), rfl⟩)
      simp only [hne_x]; exact sp_zip_mem_find? v_inner ty_in xs fss hnd.2 t
        ((List.mem_cons.mp ht).resolve_left (fun he => by subst he; simp at hne_x)) fs_p h_tl

/-! ### 1.2b Linear Shared-Only Value Token Bag (`OwnValShrOnly`) & Fraction Splitting (`[P1-RSP-2]`, `[P1-XM-1]`) -/

private theorem sp_valShrFracSumList_shift (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) :
    ∀ (k : Nat) (fs : List SymVal),
      valShrFracSumList ownsSnap L F ℓ_phys (k + 1) fs =
        valShrFracSumList ownsSnap L (ovsShiftFrac 1 F) ℓ_phys k fs
  | _, [] => by rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]
  | k, f :: fs => by
    rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only
    have heq : (ovsShiftFrac 1 F).atIdx k = F.atIdx (k + 1) := by
      cases F; apply congrArg BorShrFracMap.mk; funext p ℓ; simp [ovsShiftFrac, Nat.add_comm]
    rw [heq, sp_valShrFracSumList_shift ownsSnap L F ℓ_phys (k + 1) fs]

private theorem sp_valShrFracSum_zero_of_noBorrows
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (R : List RegionVar)
    (ℓ_phys : LLBC.Loan) :
    ∀ (v : SymVal) (ty : SymTy) (F : BorShrFracMap),
      splitPendingArgOK R v ty = true →
      ty.hasBorrows = false →
      valShrFracSum ownsSnap L F ℓ_phys v = 0
  | .bool _, _, F, _, _ | .int _ _, _, F, _, _ | .char _, _, F, _, _
  | .fnDef _, _, F, _, _ | .sym _ _, _, F, _, _ | .loanMut _ _, _, F, _, _
  | .symB _ _, _, F, _, _ => by rw [valShrFracSum.eq_def]
  | .borrowMut _ _, ty, _, hok, hnb | .borrowShr _ _, ty, _, hok, hnb => by
    cases ty with
    | ref _ _ k => cases k <;> (simp [splitPendingArgOK] at hok; try simp [SymTy.hasBorrows] at hnb)
    | _ => simp [splitPendingArgOK] at hok
  | .box w, ty, F, hok, hnb => by
    cases ty with
    | box ty' =>
      rw [valShrFracSum.eq_def]; dsimp only
      exact sp_valShrFracSum_zero_of_noBorrows ownsSnap L R ℓ_phys w ty' F.atInner
        (by simpa [splitPendingArgOK] using hok) (by simpa [SymTy.hasBorrows] using hnb)
    | _ => simp [splitPendingArgOK] at hok
  | .tuple vs, ty, F, hok, hnb => by
    cases ty with
    | tuple ts =>
      cases vs with
      | nil => rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]
      | cons v vs' =>
        cases ts with
        | nil => simp [splitPendingArgOK] at hok
        | cons t ts' =>
          have hok_split : splitPendingArgOK R v t = true ∧ splitPendingArgOK R (.tuple vs') (.tuple ts') = true := by
            rw [splitPendingArgOK] at hok
            simp only [Bool.and_eq_true, List.length_cons, Nat.succ.injEq, beq_iff_eq, List.all_eq_true] at hok
            refine ⟨hok.2 (⟨v, .head _⟩, t) (by rw [List.attach_cons, List.zip_cons_cons]; exact .head _), ?_⟩
            rw [splitPendingArgOK]; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
            refine ⟨hok.1, fun ⟨⟨x, hx⟩, y⟩ hxy => hok.2 (⟨x, .tail _ hx⟩, y)
              (by rw [List.attach_cons, List.zip_cons_cons, List.zip_map_left]; exact .tail _ (List.mem_map.mpr ⟨(⟨x, hx⟩, y), hxy, rfl⟩))⟩
          have hnb_split : t.hasBorrows = false ∧ (SymTy.tuple ts').hasBorrows = false := by
            simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hnb ⊢
            exact ⟨Bool.eq_false_iff.mpr (hnb ⟨t, .head _⟩), fun ⟨x, hx⟩ => hnb ⟨x, .tail _ hx⟩⟩
          rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; dsimp only
          have h1 := sp_valShrFracSum_zero_of_noBorrows ownsSnap L R ℓ_phys v t (F.atIdx 0) hok_split.1 hnb_split.1
          have h2 := sp_valShrFracSum_zero_of_noBorrows ownsSnap L R ℓ_phys (.tuple vs') (.tuple ts') (ovsShiftFrac 1 F) hok_split.2 hnb_split.2
          rw [valShrFracSum.eq_def] at h2; dsimp only at h2; rw [← sp_valShrFracSumList_shift] at h2; rw [h1, h2, Rat.add_zero]
    | _ => simp [splitPendingArgOK] at hok
  | .array elemTy vs, ty, F, hok, hnb => by
    cases ty with
    | array ty' len =>
      cases vs with
      | nil => rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]
      | cons v vs' =>
        have hok_split : splitPendingArgOK R v ty' = true ∧ splitPendingArgOK R (.array elemTy vs') (.array ty' vs'.length) = true := by
          rw [splitPendingArgOK] at hok; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach, true_implies] at hok
          refine ⟨hok.2 ⟨v, .head _⟩, ?_⟩
          rw [splitPendingArgOK]; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach, true_implies]
          exact ⟨trivial, fun ⟨x, hx⟩ => hok.2 ⟨x, .tail _ hx⟩⟩
        have hnb' : ty'.hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb
        rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; dsimp only
        have h1 := sp_valShrFracSum_zero_of_noBorrows ownsSnap L R ℓ_phys v ty' (F.atIdx 0) hok_split.1 hnb'
        have h2 := sp_valShrFracSum_zero_of_noBorrows ownsSnap L R ℓ_phys (.array elemTy vs') (.array ty' vs'.length) (ovsShiftFrac 1 F) hok_split.2 (by simpa [SymTy.hasBorrows] using hnb')
        rw [valShrFracSum.eq_def] at h2; dsimp only at h2; rw [← sp_valShrFracSumList_shift] at h2; rw [h1, h2, Rat.add_zero]
    | _ => simp [splitPendingArgOK] at hok
  | .slice elemTy vs, ty, F, hok, hnb => by
    cases ty with
    | slice ty' =>
      cases vs with
      | nil => rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]
      | cons v vs' =>
        have hok_split : splitPendingArgOK R v ty' = true ∧ splitPendingArgOK R (.slice elemTy vs') (.slice ty') = true := by
          rw [splitPendingArgOK] at hok; simp only [List.all_eq_true, List.mem_attach, true_implies] at hok
          exact ⟨hok ⟨v, .head _⟩, by rw [splitPendingArgOK, List.all_eq_true]; exact fun ⟨x, hx⟩ _ => hok ⟨x, .tail _ hx⟩⟩
        have hnb' : ty'.hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb
        rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; dsimp only
        have h1 := sp_valShrFracSum_zero_of_noBorrows ownsSnap L R ℓ_phys v ty' (F.atIdx 0) hok_split.1 hnb'
        have h2 := sp_valShrFracSum_zero_of_noBorrows ownsSnap L R ℓ_phys (.slice elemTy vs') (.slice ty') (ovsShiftFrac 1 F) hok_split.2 (by simpa [SymTy.hasBorrows] using hnb')
        rw [valShrFracSum.eq_def] at h2; dsimp only at h2; rw [← sp_valShrFracSumList_shift] at h2; rw [h1, h2, Rat.add_zero]
    | _ => simp [splitPendingArgOK] at hok
  | .boxDerefPtr _ _, _, _, hok, _ | .variant _ _ _ _, _, _, hok, _
  | .bot _, _, _, hok, _ | .loanShr _ _, _, _, hok, _ | .borrowRes _ _, _, _, hok, _
  | .ignored _, _, _, hok, _ => by simp [splitPendingArgOK] at hok
  | .borrowFake _, ty, _, hok, _ => by cases ty <;> simp [splitPendingArgOK] at hok
termination_by v _ _ => sizeOf v

mutual
  /-- Exact region list consulted by `typedValShrTokBag` for `(v, τ)`. -/
  def spValAllRegions (krate : Crate) (v : SymVal) (τ : SymTy) : List RegionVar :=
    match v with
    | .borrowShr _ _ => match ovsStripPatterns τ with | .ref ρ _ .Shared => [ρ] | _ => []
    | .box inner => match ovsStripPatterns τ with | .box innerTy => spValAllRegions krate inner innerTy | _ => []
    | .tuple fs =>
      match ovsStripPatterns τ with
      | .tuple τs => spValAllRegionsList krate fs τs
      | .adt id rs ts cs trs =>
        match structFieldSymTys? krate id rs ts cs trs with
        | some fTys => spValAllRegionsList krate fs fTys | none => []
      | _ => []
    | .variant tyId vid disc fs =>
      match ovsStripPatterns τ with
      | .adt tyId' rs ts cs trs =>
        if tyId == tyId' then
          match enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | some vTys => spValAllRegionsList krate fs vTys | none => []
        else []
      | _ => []
    | .array _ es => match ovsStripPatterns τ with | .array elemTy' _ => spValAllRegionsList krate es (List.replicate es.length elemTy') | _ => []
    | .slice _ es => match ovsStripPatterns τ with | .slice elemTy' | .array elemTy' _ => spValAllRegionsList krate es (List.replicate es.length elemTy') | _ => []
    | _ => []
  termination_by (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  def spValAllRegionsList (krate : Crate) : List SymVal → List SymTy → List RegionVar
    | f :: fs, t :: ts => spValAllRegions krate f t ++ spValAllRegionsList krate fs ts
    | _, _ => []
  termination_by fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  /-- Exact region list consulted by `symBInnerTokBagCore` for `(snap, v_sym, τ)`. -/
  def spInnerAllRegions (krate : Crate) (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy) : List RegionVar :=
    match snap with
    | .none => []
    | .shr v_in _ sub _ _ _ =>
      match ovsStripPatterns τ with
      | .ref _ innerTy .Shared => spValAllRegions krate v_in innerTy ++ spInnerAllRegions krate sub v_in innerTy
      | _ => []
    | .fields ss =>
      match v_sym, ovsStripPatterns τ with
      | .box inner, .box innerTy => match ss with | [s] => spInnerAllRegions krate s inner innerTy | _ => []
      | .borrowMut _ inner, .ref _ innerTy .Mut => match ss with | [s] => spInnerAllRegions krate s inner innerTy | _ => []
      | .tuple fs, .tuple τs => if ss.length == fs.length && fs.length == τs.length then spInnerAllRegionsList krate ss fs τs else []
      | .tuple fs, .adt id rs ts cs trs =>
        match structFieldSymTys? krate id rs ts cs trs with
        | some fTys => if ss.length == fs.length && fs.length == fTys.length then spInnerAllRegionsList krate ss fs fTys else [] | none => []
      | .variant tyId vid disc fs, .adt tyId' rs ts cs trs =>
        if tyId == tyId' then match enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | some vTys => if ss.length == fs.length && fs.length == vTys.length then spInnerAllRegionsList krate ss fs vTys else [] | none => []
        else []
      | .array _ es, .array elemTy' _ => if ss.length == es.length then spInnerAllRegionsList krate ss es (List.replicate es.length elemTy') else []
      | .slice _ es, .slice elemTy' | .slice _ es, .array elemTy' _ => if ss.length == es.length then spInnerAllRegionsList krate ss es (List.replicate es.length elemTy') else []
      | _, _ => []
  termination_by (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  def spInnerAllRegionsList (krate : Crate) : List SymBInnerSnap → List SymVal → List SymTy → List RegionVar
    | s :: ss, f :: fs, t :: ts => spInnerAllRegions krate s f t ++ spInnerAllRegionsList krate ss fs ts
    | _, _, _ => []
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

def spEntryAllRegions (krate : Crate) (e : SymBValEntry) : List RegionVar :=
  .erased :: (spValAllRegions krate e.valSym e.origTy ++ spInnerAllRegions krate e.inner e.valSym e.origTy)

private theorem sp_typedValShrTokBag_sub_eq (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) {R₁ R₂ : List RegionVar} (F : BorShrFracMap) :
    ∀ (v : SymVal) (τ : SymTy),
      (∀ r ∈ spValAllRegions krate v τ, R₁.contains r = R₂.contains r) →
      typedValShrTokBag krate L S γt R₁ F v τ = typedValShrTokBag krate L S γt R₂ F v τ := by
  have aux : ∀ (F₀ : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy),
      (∀ r ∈ spValAllRegionsList krate fs τs, R₁.contains r = R₂.contains r) →
      (∀ (f : SymVal) (t : SymTy) (F₁ : BorShrFracMap),
        f ∈ fs → (∀ r ∈ spValAllRegions krate f t, R₁.contains r = R₂.contains r) →
        typedValShrTokBag krate L S γt R₁ F₁ f t = typedValShrTokBag krate L S γt R₂ F₁ f t) →
      typedValShrTokBagList krate L S γt R₁ F₀ k fs τs = typedValShrTokBagList krate L S γt R₂ F₀ k fs τs := by
    intro F₀ k fs; induction fs generalizing k F₀ with
    | nil => intro τs _ _; cases τs <;> rw [typedValShrTokBagList.eq_def, typedValShrTokBagList.eq_def]
    | cons f fs ih =>
      intro τs hcov hrec; cases τs with
      | nil => rw [typedValShrTokBagList.eq_def, typedValShrTokBagList.eq_def]
      | cons t ts =>
        rw [typedValShrTokBagList.eq_def, typedValShrTokBagList.eq_def]; dsimp only
        rw [spValAllRegionsList] at hcov
        congr 1
        · exact hrec f t (F₀.atIdx k) (.head _) (fun r hr => hcov r (List.mem_append_left _ hr))
        · exact ih (F₀ := F₀) (k + 1) ts (fun r hr => hcov r (List.mem_append_right _ hr)) (fun g t' F' hg => hrec g t' F' (.tail _ hg))
  intro v τ hcov
  induction v using SymVal.ind generalizing τ F with
  | borrowShr ℓ _ =>
    rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]; rw [spValAllRegions.eq_def] at hcov
    cases hst : ovsStripPatterns τ with
    | ref ρ _ k =>
      cases k <;> try rfl
      rw [hst] at hcov; dsimp only at hcov ⊢; rw [hcov ρ (List.mem_singleton_self _)]
    | _ => rfl
  | box inner ih =>
    rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]; rw [spValAllRegions.eq_def] at hcov
    cases hst : ovsStripPatterns τ with | box innerTy => rw [hst] at hcov; exact ih F.atInner innerTy hcov | _ => rfl
  | tuple fs ih =>
    rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]; rw [spValAllRegions.eq_def] at hcov
    cases hst : ovsStripPatterns τ with
    | tuple τs => rw [hst] at hcov; exact aux F 0 fs τs hcov (fun f t F' hf => ih f hf F' t)
    | adt id rs ts cs trs =>
      rw [hst] at hcov; dsimp only at hcov ⊢; cases hsf : structFieldSymTys? krate id rs ts cs trs with
      | none => rfl | some fTys => rw [hsf] at hcov; exact aux F 0 fs fTys hcov (fun f t F' hf => ih f hf F' t)
    | _ => rfl
  | variant tyId vid disc fs ih =>
    rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]; rw [spValAllRegions.eq_def] at hcov
    cases hst : ovsStripPatterns τ with
    | adt tyId' rs ts cs trs =>
      rw [hst] at hcov; dsimp only at hcov ⊢; split
      · rename_i htid; simp only [htid, ↓reduceIte] at hcov
        cases hev : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none => rfl | some vTys => rw [hev] at hcov; exact aux F 0 fs vTys hcov (fun f t F' hf => ih f hf F' t)
      · rfl
    | _ => rfl
  | array _ es ih =>
    rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]; rw [spValAllRegions.eq_def] at hcov
    cases hst : ovsStripPatterns τ with
    | array elemTy' _ => rw [hst] at hcov; exact aux F 0 es _ hcov (fun f t F' hf => ih f hf F' t) | _ => rfl
  | slice _ es ih =>
    rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]; rw [spValAllRegions.eq_def] at hcov
    cases hst : ovsStripPatterns τ with
    | slice elemTy' | array elemTy' _ => rw [hst] at hcov; exact aux F 0 es _ hcov (fun f t F' hf => ih f hf F' t) | _ => rfl
  | _ => rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]

private theorem sp_symBInnerTokBagCore_sub_eq (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) {R₁ R₂ : List RegionVar} :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      (∀ r ∈ spInnerAllRegions krate snap v_sym τ, R₁.contains r = R₂.contains r) →
      symBInnerTokBagCore krate L S γt R₁ snap v_sym τ = symBInnerTokBagCore krate L S γt R₂ snap v_sym τ := by
  have aux : ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
      (∀ r ∈ spInnerAllRegionsList krate ss fs τs, R₁.contains r = R₂.contains r) →
      (∀ (s : SymBInnerSnap) (f : SymVal) (t : SymTy), s ∈ ss →
        (∀ r ∈ spInnerAllRegions krate s f t, R₁.contains r = R₂.contains r) →
        symBInnerTokBagCore krate L S γt R₁ s f t = symBInnerTokBagCore krate L S γt R₂ s f t) →
      symBInnerTokBagListCore krate L S γt R₁ ss fs τs = symBInnerTokBagListCore krate L S γt R₂ ss fs τs := by
    intro ss; induction ss with
    | nil => intro fs τs _ _; cases fs <;> cases τs <;> rw [symBInnerTokBagListCore.eq_def, symBInnerTokBagListCore.eq_def]
    | cons s ss ih =>
      intro fs τs hcov hrec; cases fs with | nil => rw [symBInnerTokBagListCore.eq_def, symBInnerTokBagListCore.eq_def] | cons f fs =>
      cases τs with | nil => rw [symBInnerTokBagListCore.eq_def, symBInnerTokBagListCore.eq_def] | cons t ts =>
      rw [symBInnerTokBagListCore.eq_def, symBInnerTokBagListCore.eq_def]; dsimp only
      rw [spInnerAllRegionsList] at hcov
      congr 1
      · exact hrec s f t (.head _) (fun r hr => hcov r (List.mem_append_left _ hr))
      · exact ih fs ts (fun r hr => hcov r (List.mem_append_right _ hr)) (fun g f' t' hg => hrec g f' t' (.tail _ hg))
  intro snap; induction snap using SymBInnerSnap.ind with
  | none => intro _ _ _; rw [symBInnerTokBagCore.eq_def, symBInnerTokBagCore.eq_def]
  | shr v_in F_in sub _ _ _ ih =>
    intro _ τ hcov; rw [symBInnerTokBagCore.eq_def, symBInnerTokBagCore.eq_def]; rw [spInnerAllRegions.eq_def] at hcov
    cases hst : ovsStripPatterns τ with
    | ref _ innerTy k =>
      cases k <;> try rfl
      rw [hst] at hcov; dsimp only at hcov ⊢; congr 1
      · exact sp_typedValShrTokBag_sub_eq krate L S γt F_in v_in innerTy (fun r hr => hcov r (List.mem_append_left _ hr))
      · exact ih v_in innerTy (fun r hr => hcov r (List.mem_append_right _ hr))
    | _ => rfl
  | fields ss ih =>
    intro v_sym τ hcov; rw [symBInnerTokBagCore.eq_def, symBInnerTokBagCore.eq_def]; rw [spInnerAllRegions.eq_def] at hcov
    cases hv : v_sym <;> cases hst : ovsStripPatterns τ <;> try rfl
    · rw [hv, hst] at hcov; dsimp only at hcov ⊢; split
      · rename_i hlen; simp only [hlen, ↓reduceIte] at hcov; exact aux ss _ _ hcov (fun s f t hs => ih s hs f t)
      · rfl
    · rw [hv, hst] at hcov; dsimp only at hcov ⊢; cases hsf : structFieldSymTys? krate _ _ _ _ _ <;> try rfl
      rw [hsf] at hcov; dsimp only at hcov ⊢; split
      · rename_i hlen; simp only [hlen, ↓reduceIte] at hcov; exact aux ss _ _ hcov (fun s f t hs => ih s hs f t)
      · rfl
    · rw [hv, hst] at hcov; dsimp only at hcov ⊢; split <;> try rfl
      rename_i htid; simp only [htid, ↓reduceIte] at hcov
      cases hev : enumVariantFieldSymTys? krate _ _ _ _ _ _ _ <;> try rfl
      rw [hev] at hcov; dsimp only at hcov ⊢; split
      · rename_i hlen; simp only [hlen, ↓reduceIte] at hcov; exact aux ss _ _ hcov (fun s f t hs => ih s hs f t)
      · rfl
    · rw [hv, hst] at hcov; dsimp only at hcov ⊢; split
      · rename_i hlen; simp only [hlen, ↓reduceIte] at hcov; exact aux ss _ _ hcov (fun s f t hs => ih s hs f t)
      · rfl
    · rw [hv, hst] at hcov; dsimp only at hcov ⊢; split
      · rename_i hlen; simp only [hlen, ↓reduceIte] at hcov; exact aux ss _ _ hcov (fun s f t hs => ih s hs f t)
      · rfl
    · rw [hv, hst] at hcov; dsimp only at hcov ⊢; split
      · rename_i hlen; simp only [hlen, ↓reduceIte] at hcov; exact aux ss _ _ hcov (fun s f t hs => ih s hs f t)
      · rfl
    · rw [hv, hst] at hcov; cases ss with | nil => rfl | cons s ss' => cases ss' with | nil => exact ih s (.head _) _ _ hcov | cons _ _ => rfl
    · rename_i k; cases k <;> try rfl
      rw [hv, hst] at hcov; cases ss with | nil => rfl | cons s ss' => cases ss' with | nil => exact ih s (.head _) _ _ hcov | cons _ _ => rfl

private theorem sp_entry_split_regions (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (e : SymBValEntry)
    (R : List RegionVar) (hR_ne : .erased ∉ R) :
    typedValShrTokBag krate L S γt (spEntryAllRegions krate e) e.fracMap e.valSym e.origTy ∗
      symBInnerTokBag krate L S γt (spEntryAllRegions krate e) e ⊢@{IProp GF}
      typedValShrTokBag krate L S γt [.erased] e.fracMap e.valSym e.origTy ∗
      symBInnerTokBag krate L S γt [.erased] e ∗
      typedValShrTokBag krate L S γt R e.fracMap e.valSym e.origTy ∗
      symBInnerTokBag krate L S γt R e := by
  let U := spValAllRegions krate e.valSym e.origTy ++ spInnerAllRegions krate e.inner e.valSym e.origTy
  let R₁ := R.filter U.contains
  let R₂ := U.filter (fun r => r != .erased && !R₁.contains r)
  have hne1 : .erased ∉ R₁ := fun h => hR_ne (List.mem_filter.mp h).1
  have hdisj : ([RegionVar.erased] ++ R₁).Disjoint R₂ := by
    intro x hx1 hx2
    simp only [R₂, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hx2
    rcases List.mem_append.mp hx1 with h1 | h2
    · exact hx2.2.1 (List.mem_singleton.mp h1)
    · exact absurd (List.contains_iff_mem.mpr h2) (by rw [hx2.2.2]; decide)
  have hdisj_er : [RegionVar.erased].Disjoint R₁ := fun x hx1 hx2 => hne1 ((List.mem_singleton.mp hx1) ▸ hx2)
  have hcov : ∀ r, (spEntryAllRegions krate e).contains r = (([RegionVar.erased] ++ R₁).contains r || R₂.contains r) := by
    intro r; simp only [spEntryAllRegions, List.contains_eq_mem,
      R₂, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
    by_cases hre : r = .erased; · subst hre; simp
    by_cases hrm : r ∈ U
    · by_cases hr1 : r ∈ R₁ <;> simp [hre, hrm, hr1, U]
    · have hr1 : r ∉ R₁ := fun h => hrm (List.contains_iff_mem.mp (List.mem_filter.mp h).2)
      simp [hre, hrm, hr1, U]
  have hfil_v : typedValShrTokBag krate L S γt R₁ e.fracMap e.valSym e.origTy =
      typedValShrTokBag krate L S γt R e.fracMap e.valSym e.origTy :=
    sp_typedValShrTokBag_sub_eq krate L S γt e.fracMap e.valSym e.origTy fun r hr => by
      simp [R₁, U, hr]
  have hfil_i : symBInnerTokBag krate L S γt R₁ e = symBInnerTokBag krate L S γt R e :=
    sp_symBInnerTokBagCore_sub_eq krate L S γt e.inner e.valSym e.origTy fun r hr => by
      simp [R₁, U, hr]
  iintro ⟨Hv, Hi⟩
  icases (typedValShrTokBag_split_of_set_union krate L S γt e.fracMap e.valSym e.origTy hdisj hcov).1 $$ Hv with ⟨Hv1, _⟩
  icases (typedValShrTokBag_split_append krate L S γt hdisj_er e.fracMap e.valSym e.origTy).1 $$ Hv1 with ⟨Hve, Hvr⟩
  icases (symBInnerTokBag_split_of_set_union krate L S γt e hdisj hcov).1 $$ Hi with ⟨Hi1, _⟩
  icases (symBInnerTokBag_split_append krate L S γt hdisj_er e).1 $$ Hi1 with ⟨Hie, Hir⟩
  irevert Hvr Hir; rw [hfil_v, hfil_i]; iintro Hvr Hir
  iframe Hve Hie Hvr Hir

mutual
  /-- Shared-borrow and `.symB` token-bag ownership for detached `detachMutBorrowHole` payloads,
      carrying ZERO `v_in_llbc`, `Γ`, or `H.ownRel` ownership (`[P1-RSP-2]`). -/
  noncomputable def SplitPendingValShrOnly (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (F : BorShrFracMap) (v : SymVal) (τ : SymTy) : IProp GF :=
    match v with
    | .borrowShr ℓ _ =>
      match ovsStripPatterns τ with
      | .ref _ _ .Shared =>
        match S.get? (L ℓ), F.get? [] ℓ with
        | some pin, some q => pin.tokOf γt q (L ℓ)
        | _, _ => iprop(⌜False⌝)
      | _ => iprop(⌜False⌝)
    | .symB σ _ =>
      match Γ_symB.get? σ with
      | some e =>
        iprop(typedValShrTokBag krate L S γt (spEntryAllRegions krate e) e.fracMap e.valSym e.origTy ∗
          symBInnerTokBag krate L S γt (spEntryAllRegions krate e) e)
      | none => iprop(⌜False⌝)
    | .box inner =>
      match ovsStripPatterns τ with
      | .box innerTy => SplitPendingValShrOnly krate L Γ_symB S γt F.atInner inner innerTy
      | _ => iprop(⌜False⌝)
    | .borrowMut _ inner =>
      match ovsStripPatterns τ with
      | .ref _ innerTy .Mut => SplitPendingValShrOnly krate L Γ_symB S γt F.atInner inner innerTy
      | _ => iprop(⌜False⌝)
    | .tuple fs =>
      match ovsStripPatterns τ with
      | .tuple τs => SplitPendingValShrOnlyList krate L Γ_symB S γt F 0 fs τs
      | _ => iprop(⌜False⌝)
    | .array _ fs =>
      match ovsStripPatterns τ with
      | .array elemTy _ => SplitPendingValShrOnlyList krate L Γ_symB S γt F 0 fs (List.replicate fs.length elemTy)
      | _ => iprop(⌜False⌝)
    | .slice _ fs =>
      match ovsStripPatterns τ with
      | .slice elemTy => SplitPendingValShrOnlyList krate L Γ_symB S γt F 0 fs (List.replicate fs.length elemTy)
      | _ => iprop(⌜False⌝)
    | _ => iprop(emp)
  termination_by (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  noncomputable def SplitPendingValShrOnlyList (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (F : BorShrFracMap) (k : Nat) : List SymVal → List SymTy → IProp GF
    | [], [] => iprop(emp)
    | f :: fs, t :: ts =>
      iprop(SplitPendingValShrOnly krate L Γ_symB S γt (F.atIdx k) f t ∗
        SplitPendingValShrOnlyList krate L Γ_symB S γt F (k + 1) fs ts)
    | _, _ => iprop(⌜False⌝)
  termination_by fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem sp_OwnValShrOnlyList_shift (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) :
    ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy),
      SplitPendingValShrOnlyList krate L Γ_symB S γt F (k + 1) fs τs ⊢@{IProp GF}
        SplitPendingValShrOnlyList krate L Γ_symB S γt (ovsShiftFrac 1 F) k fs τs
  | _, [], [] => by rw [SplitPendingValShrOnlyList.eq_def, SplitPendingValShrOnlyList.eq_def]
  | k, f :: fs, t :: ts => by
    rw [SplitPendingValShrOnlyList.eq_def, SplitPendingValShrOnlyList.eq_def]; iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · have heq : (ovsShiftFrac 1 F).atIdx k = F.atIdx (k + 1) := by
        cases F; apply congrArg BorShrFracMap.mk; funext p ℓ; simp [ovsShiftFrac, Nat.add_comm]
      rw [heq]; iexact Hhd
    · iapply sp_OwnValShrOnlyList_shift; iexact Htl
  | _, [], _ :: _ | _, _ :: _, [] => by rw [SplitPendingValShrOnlyList.eq_def, SplitPendingValShrOnlyList.eq_def]

private theorem sp_not_leaf (v : SymVal)
    (h1 : ∀ t, v ≠ .bot t) (h2 : ∀ ℓ t, v ≠ .loanMut ℓ t) (h3 : ∀ t, v ≠ .ignored t)
    (h4 : ∀ σ t, v ≠ .sym σ t) (h5 : ∀ σ t, v ≠ .symB σ t) (h6 : ∀ ℓ s, v ≠ .loanShr ℓ s) :
    ∀ t ℓ' σ snap, v ≠ .bot t ∧ v ≠ .loanMut ℓ' t ∧ v ≠ .ignored t ∧ v ≠ .sym σ t ∧ v ≠ .symB σ t ∧ v ≠ .loanShr ℓ' snap :=
  fun t ℓ' σ snap => ⟨h1 t, h2 ℓ' t, h3 t, h4 σ t, h5 σ t, h6 ℓ' snap⟩

private def spTyNoPattern : SymTy → Bool
  | .ref _ inner _ => spTyNoPattern inner
  | .box inner => spTyNoPattern inner
  | .rawPtr inner _ => spTyNoPattern inner
  | .tuple ts => ts.attach.all fun ⟨t, _⟩ => spTyNoPattern t
  | .array t _ => spTyNoPattern t
  | .slice t => spTyNoPattern t
  | .adt _ _ ts _ _ => ts.attach.all fun ⟨t, _⟩ => spTyNoPattern t
  | .pattern _ _ => false
  | _ => true
termination_by τ => sizeOf τ
decreasing_by all_goals simp_wf; all_goals (try have := list_mem_sizeOf_lt ‹_ ∈ _›); all_goals omega

private theorem sp_ovsStripPatterns_of_noPattern {τ : SymTy} (h : spTyNoPattern τ = true) :
    ovsStripPatterns τ = τ := by
  cases τ with
  | pattern _ _ => simp [spTyNoPattern] at h
  | _ => rfl

mutual
  theorem OwnValLoanFrac_to_SplitPendingValShrOnly (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) :
      ∀ (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        SymBOrigTyOk env.krate Γ_symB v τ →
        spTyNoPattern τ = true →
        (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
        OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
          SplitPendingValShrOnly env.krate L Γ_symB S γt F v τ
    | .borrowShr ℓ tb, τ, v_llbc, _, _, _ => by
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowShr ℓ tb) v_llbc
        (sp_not_leaf _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) τ).1.trans ?_
      rw [SplitPendingValShrOnly.eq_def]
      cases hs : ovsStripPatterns τ with
      | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
      | ref ρ innerTy k =>
        cases k with
        | Mut => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
        | Shared =>
          dsimp only; cases hp : S.get? (L ℓ) with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hp]; iintro Hf; iexfalso; iexact Hf
          | some pin =>
            refine (OwnValLoanFrac_borrowShr_tokOf env L Γ Γ_symB S γt F ℓ tb ρ innerTy v_llbc hp).trans ?_
            iintro ⟨%ℓ_w, %q, %⟨_, hq⟩, Htok⟩; rw [hq]; dsimp only; iexact Htok
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
    | .symB σ ty_s, τ, v_llbc, hOrig, _, _ => by
      rw [SplitPendingValShrOnly.eq_def]
      refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ ty_s τ v_llbc).1.trans ?_
      iintro ⟨%e, %hget, Hval, Hinner⟩; dsimp only; rw [hget]; dsimp only
      have horig : τ = e.origTy := (by rw [SymBOrigTyOk] at hOrig; exact (hOrig e hget).symm)
      isplitl [Hval]
      · rw [← horig]; iapply (ownValLoanFracCore_to_typedValShrTokBag env L Γ Γ_symB S γt false (spEntryAllRegions env.krate e) e.fracMap e.valSym τ v_llbc); iexact Hval
      · iapply OwnSymBInner_to_symBInnerTokBag; iexact Hinner
    | .box inner, τ, v_llbc, hOrig, hnp, hok => by
      have hs : ovsStripPatterns τ = τ := sp_ovsStripPatterns_of_noPattern hnp
      cases τ with
      | box innerTy =>
        have hOrig' : SymBOrigTyOk env.krate Γ_symB inner innerTy := by rw [SymBOrigTyOk, hs] at hOrig; exact hOrig
        have hnp' : spTyNoPattern innerTy = true := by simpa [spTyNoPattern] using hnp
        have hok' : ∃ R, splitPendingArgOK R inner innerTy = true ∨ splitPendingArgOKDag R inner innerTy = true := by
          rcases hok with ⟨R, h1 | h1⟩
          · exact ⟨R, Or.inl (by simpa [splitPendingArgOK] using h1)⟩
          · exact ⟨R, Or.inr (by simpa [splitPendingArgOKDag] using h1)⟩
        rw [SplitPendingValShrOnly.eq_def, hs]; dsimp only
        cases v_llbc with
        | box _ inner_v =>
          refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy _ inner_v).1.trans ?_
          exact OwnValLoanFrac_to_SplitPendingValShrOnly env L Γ Γ_symB S γt F.atInner inner innerTy inner_v hOrig' hnp' hok'
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; iintro Hf; iexfalso; iexact Hf
      | _ => rcases hok with ⟨R, h1 | h1⟩ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h1
    | .borrowMut ℓ inner, τ, v_llbc, hOrig, hnp, hok => by
      have hs : ovsStripPatterns τ = τ := sp_ovsStripPatterns_of_noPattern hnp
      cases τ with
      | ref ρ innerTy k =>
        cases k with
        | Shared => rcases hok with ⟨R, h1 | h1⟩ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h1
        | Mut =>
          have hOrig' : SymBOrigTyOk env.krate Γ_symB inner innerTy := by rw [SymBOrigTyOk, hs] at hOrig; exact hOrig
          have hnp' : spTyNoPattern innerTy = true := by simpa [spTyNoPattern] using hnp
          have hok' : ∃ R, splitPendingArgOK R inner innerTy = true ∨ splitPendingArgOKDag R inner innerTy = true := by
            rcases hok with ⟨R, h1 | h1⟩ <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h1
            · exact ⟨R, Or.inl h1.2⟩
            · exact ⟨R, Or.inr h1.2⟩
          rw [SplitPendingValShrOnly.eq_def, hs]; dsimp only
          refine (ovs_OwnValLoanFrac_borrowMut_inner env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc).trans ?_
          iintro ⟨%v_in, Hw⟩; iapply (OwnValLoanFrac_to_SplitPendingValShrOnly env L Γ Γ_symB S γt F.atInner inner innerTy v_in hOrig' hnp' hok'); iexact Hw
      | _ => rcases hok with ⟨R, h1 | h1⟩ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h1
    | .tuple fs, τ, v_llbc, hOrig, hnp, hok => by
      have hs : ovsStripPatterns τ = τ := sp_ovsStripPatterns_of_noPattern hnp
      cases τ with
      | tuple τs =>
        have hOrig_l : SymBOrigTyOkList env.krate Γ_symB fs τs := by rw [SymBOrigTyOk, hs] at hOrig; exact hOrig
        have hnp_l : ∀ p ∈ fs.zip τs, spTyNoPattern p.2 = true := by
          intro ⟨_, tᵢ⟩ hmem; simp only [spTyNoPattern, List.all_eq_true] at hnp
          exact hnp ⟨tᵢ, (List.of_mem_zip hmem).2⟩ (List.mem_attach _ _)
        have hok_l : ∀ p ∈ fs.zip τs, ∃ R, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true := by
          intro ⟨fᵢ, tᵢ⟩ hmem
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
          simp only [List.getElem?_eq_some_iff, List.length_zip, Nat.lt_min] at hi
          obtain ⟨⟨hlt_f, hlt_t⟩, heq⟩ := hi; rw [List.getElem_zip] at heq
          have hf_eq : fs[i] = fᵢ := congrArg Prod.fst heq
          have ht_eq : τs[i] = tᵢ := congrArg Prod.snd heq
          rcases hok with ⟨R, h1 | h1⟩ <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h1
          · refine ⟨R, Or.inl (h1.2 (⟨fᵢ, hf_eq ▸ List.getElem_mem hlt_f⟩, tᵢ) ?_)⟩
            rw [List.mem_iff_getElem?]; refine ⟨i, ?_⟩
            simp only [List.getElem?_eq_some_iff, List.length_zip, List.length_attach, Nat.lt_min]
            refine ⟨⟨hlt_f, hlt_t⟩, ?_⟩; rw [List.getElem_zip, List.getElem_attach]; simp [hf_eq, ht_eq]
          · refine ⟨R, Or.inr (h1.2 (⟨fᵢ, hf_eq ▸ List.getElem_mem hlt_f⟩, tᵢ) ?_)⟩
            rw [List.mem_iff_getElem?]; refine ⟨i, ?_⟩
            simp only [List.getElem?_eq_some_iff, List.length_zip, List.length_attach, Nat.lt_min]
            refine ⟨⟨hlt_f, hlt_t⟩, ?_⟩; rw [List.getElem_zip, List.getElem_attach]; simp [hf_eq, ht_eq]
        rw [SplitPendingValShrOnly.eq_def, hs]; dsimp only
        cases v_llbc with
        | tuple vs =>
          refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).1.trans ?_
          iintro ⟨_, Hlist⟩; iapply (OwnValLoanFracList_to_SplitPendingValShrOnlyList env L Γ Γ_symB S γt F 0 fs τs vs hOrig_l hnp_l hok_l); iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; iintro Hf; iexfalso; iexact Hf
      | _ => rcases hok with ⟨R, h1 | h1⟩ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h1
    | .array elemTy es, τ, v_llbc, hOrig, hnp, hok => by
      have hs : ovsStripPatterns τ = τ := sp_ovsStripPatterns_of_noPattern hnp
      cases τ with
      | array elemTy' len =>
        have hOrig_l : SymBOrigTyOkList env.krate Γ_symB es (List.replicate es.length elemTy') := by rw [SymBOrigTyOk, hs] at hOrig; exact hOrig
        have hnp_l : ∀ p ∈ es.zip (List.replicate es.length elemTy'), spTyNoPattern p.2 = true := by
          intro ⟨_, tᵢ⟩ hmem; rw [List.eq_of_mem_replicate (List.of_mem_zip hmem).2]; simpa [spTyNoPattern] using hnp
        have hok_l : ∀ p ∈ es.zip (List.replicate es.length elemTy'), ∃ R, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true := by
          intro ⟨eᵢ, tᵢ⟩ hmem
          have ht_eq : tᵢ = elemTy' := List.eq_of_mem_replicate (List.of_mem_zip hmem).2
          have he_m : eᵢ ∈ es := (List.of_mem_zip hmem).1; subst ht_eq
          rcases hok with ⟨R, h1 | h1⟩ <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h1
          · exact ⟨R, Or.inl (h1.2 ⟨eᵢ, he_m⟩ (List.mem_attach _ _))⟩
          · exact ⟨R, Or.inr (h1.2 ⟨eᵢ, he_m⟩ (List.mem_attach _ _))⟩
        rw [SplitPendingValShrOnly.eq_def, hs]; dsimp only
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).1.trans ?_
          iintro ⟨_, Hlist⟩; iapply (OwnValLoanFracList_to_SplitPendingValShrOnlyList env L Γ Γ_symB S γt F 0 es _ vs hOrig_l hnp_l hok_l); iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; iintro Hf; iexfalso; iexact Hf
      | _ => rcases hok with ⟨R, h1 | h1⟩ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h1
    | .slice elemTy es, τ, v_llbc, hOrig, hnp, hok => by
      have hs : ovsStripPatterns τ = τ := sp_ovsStripPatterns_of_noPattern hnp
      cases τ with
      | slice elemTy' =>
        have hOrig_l : SymBOrigTyOkList env.krate Γ_symB es (List.replicate es.length elemTy') := by rw [SymBOrigTyOk, hs] at hOrig; exact hOrig
        have hnp_l : ∀ p ∈ es.zip (List.replicate es.length elemTy'), spTyNoPattern p.2 = true := by
          intro ⟨_, tᵢ⟩ hmem; rw [List.eq_of_mem_replicate (List.of_mem_zip hmem).2]; simpa [spTyNoPattern] using hnp
        have hok_l : ∀ p ∈ es.zip (List.replicate es.length elemTy'), ∃ R, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true := by
          intro ⟨eᵢ, tᵢ⟩ hmem
          have ht_eq : tᵢ = elemTy' := List.eq_of_mem_replicate (List.of_mem_zip hmem).2
          have he_m : eᵢ ∈ es := (List.of_mem_zip hmem).1; subst ht_eq
          rcases hok with ⟨R, h1 | h1⟩ <;> simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h1
          · exact ⟨R, Or.inl (h1 ⟨eᵢ, he_m⟩ (List.mem_attach _ _))⟩
          · exact ⟨R, Or.inr (h1 ⟨eᵢ, he_m⟩ (List.mem_attach _ _))⟩
        rw [SplitPendingValShrOnly.eq_def, hs]; dsimp only
        cases v_llbc with
        | slice vs =>
          refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' es vs).1.trans ?_
          iintro ⟨_, Hlist⟩; iapply (OwnValLoanFracList_to_SplitPendingValShrOnlyList env L Γ Γ_symB S γt F 0 es _ vs hOrig_l hnp_l hok_l); iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; iintro Hf; iexfalso; iexact Hf
      | _ => rcases hok with ⟨R, h1 | h1⟩ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h1
    | .bool _, _, _, _, _, _ | .int _ _, _, _, _, _, _ | .char _, _, _, _, _, _ | .fnDef _, _, _, _, _, _ | .boxDerefPtr _ _, _, _, _, _, _
    | .bot _, _, _, _, _, _ | .loanMut _ _, _, _, _, _, _ | .loanShr _ _, _, _, _, _, _ | .variant _ _ _ _, _, _, _, _, _
    | .borrowRes _ _, _, _, _, _, _ | .borrowFake _, _, _, _, _, _ | .sym _ _, _, _, _, _, _ | .ignored _, _, _, _, _, _ => by
      rw [SplitPendingValShrOnly.eq_def]; iintro _; itrivial
  termination_by v _ _ _ _ _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem OwnValLoanFracList_to_SplitPendingValShrOnlyList (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        SymBOrigTyOkList env.krate Γ_symB fs τs →
        (∀ p ∈ fs.zip τs, spTyNoPattern p.2 = true) →
        (∀ p ∈ fs.zip τs, ∃ R, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true) →
        OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs ⊢@{IProp GF}
          SplitPendingValShrOnlyList env.krate L Γ_symB S γt F k fs τs
    | _, [], [], [], _, _, _ => by rw [SplitPendingValShrOnlyList.eq_def]; iintro _; itrivial
    | k, f :: fs, t :: ts, v :: vs, hOrig, hnp, hok => by
      rw [SplitPendingValShrOnlyList.eq_def]
      rw [SymBOrigTyOkList.eq_def] at hOrig
      refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs t ts v vs).1.trans ?_
      iintro ⟨Hhd, Htl⟩; isplitl [Hhd]
      · iapply (OwnValLoanFrac_to_SplitPendingValShrOnly env L Γ Γ_symB S γt (F.atIdx k) f t v hOrig.1 (hnp (f, t) (.head _)) (hok (f, t) (.head _))); iexact Hhd
      · iapply (OwnValLoanFracList_to_SplitPendingValShrOnlyList env L Γ Γ_symB S γt F (k + 1) fs ts vs hOrig.2 (fun p hp => hnp p (.tail _ hp)) fun p hp => hok p (.tail _ hp)); iexact Htl
    | k, [], t :: ts, vs, _, _, _ => by
      iintro H; iexfalso; iapply (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] (t :: ts) vs (by simp)).1; iexact H
    | k, [], [], v :: vs, _, _, _ => by
      iintro H; iexfalso; iapply (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] [] (v :: vs) (by simp)).1; iexact H
    | k, f :: fs, [], vs, _, _, _ => by
      iintro H; iexfalso; iapply (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs) [] vs (by simp)).1; iexact H
    | k, f :: fs, t :: ts, [], _, _, _ => by
      iintro H; iexfalso; iapply (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs) (t :: ts) [] (by simp)).1; iexact H
  termination_by _ fs _ _ _ _ _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private abbrev spSplit (isDag : Bool) (R : List RegionVar) (v : SymVal) (ty : SymTy) : SymVal × List AbsProjEntry :=
  if isDag then splitPendingByTyDag R v ty else splitPendingByTy R v ty

private abbrev spArgOK (isDag : Bool) (R : List RegionVar) (v : SymVal) (ty : SymTy) : Bool :=
  if isDag then splitPendingArgOKDag R v ty else splitPendingArgOK R v ty

private theorem sp_zip_absEntriesShrFracSum_nonneg (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (f : SplitPendingTarget → List AbsProjEntry)
    (ℓ_phys : LLBC.Loan) :
    ∀ (ts : List SplitPendingTarget) (fss : List (List AbsEntryFrac)),
      0 ≤ (List.map (fun p => absEntriesShrFracSum ownsSnap L (f p.1) p.2 ℓ_phys) (ts.zip fss)).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: ts, _ :: fss => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    exact Rat.add_nonneg (absEntriesShrFracSum_nonneg _ _ _ _ _)
      (sp_zip_absEntriesShrFracSum_nonneg ownsSnap L f ℓ_phys ts fss)

private theorem sp_zip_mem_exists {α β : Type} :
    ∀ {xs : List α} {ys : List β} {x : α}, ys.length = xs.length → x ∈ xs → ∃ y, (x, y) ∈ xs.zip ys
  | [], _, _, _, hx => by cases hx
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _, hl, hx => by
    rcases List.mem_cons.mp hx with rfl | htl
    · exact ⟨_, .head _⟩
    · obtain ⟨y, hy⟩ := sp_zip_mem_exists (Nat.succ.inj hl) htl; exact ⟨y, .tail _ hy⟩

private theorem sp_targets_find_uniq :
    ∀ {ts : List SplitPendingTarget} {t : SplitPendingTarget},
      (ts.map SplitPendingTarget.pipeId).Nodup → t ∈ ts →
      ts.find? (fun t' => t'.pipeId == t.pipeId) = some t
  | [], _, _, ht => by cases ht
  | x :: xs, t, hnd, ht => by
    rw [List.map_cons, List.nodup_cons] at hnd; simp only [List.find?_cons]
    rcases List.mem_cons.mp ht with rfl | htl
    · simp
    · have hne_x : x.pipeId ≠ t.pipeId := fun he => hnd.1 (List.mem_map.mpr ⟨t, htl, he.symm⟩)
      simp only [beq_false_of_ne hne_x]; exact sp_targets_find_uniq hnd.2 htl

private theorem sp_absEntriesShrFracSum_mem_zero_of_targets_zero
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (f : SplitPendingTarget → List AbsProjEntry) (targets : List SplitPendingTarget)
    (fss : List (List AbsEntryFrac)) (ℓ_phys : LLBC.Loan)
    (hz : ovsTargetsFracSum ownsSnap L f targets fss ℓ_phys = 0) :
    ∀ t fs, (t, fs) ∈ targets.zip fss → absEntriesShrFracSum ownsSnap L (f t) fs ℓ_phys = 0 := by
  dsimp only [ovsTargetsFracSum] at hz
  induction targets generalizing fss with
  | nil => intro _ _ hm; cases hm
  | cons t ts ih =>
    cases fss with
    | nil => intro _ _ hm; cases hm
    | cons fs fss' =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons] at hz
      have h0 := absEntriesShrFracSum_nonneg ownsSnap L ℓ_phys (f t) fs
      have htail : 0 ≤ (List.map (fun p => absEntriesShrFracSum ownsSnap L (f p.1) p.2 ℓ_phys) (ts.zip fss')).sum :=
        sp_zip_absEntriesShrFracSum_nonneg ownsSnap L f ℓ_phys ts fss'
      have hhd_z : absEntriesShrFracSum ownsSnap L (f t) fs ℓ_phys = 0 := by grind
      have htl_z : (List.map (fun p => absEntriesShrFracSum ownsSnap L (f p.1) p.2 ℓ_phys) (ts.zip fss')).sum = 0 := by grind
      intro t' fs' hm; rcases List.mem_cons.mp hm with heq | htl
      · cases heq; exact hhd_z
      · exact ih fss' htl_z t' fs' htl

private def spEmpFracss (f : SplitPendingTarget → List AbsProjEntry)
    (targets : List SplitPendingTarget) : List (List AbsEntryFrac) :=
  targets.map fun t => List.replicate (f t).length .none

private theorem sp_bigSepL_targetsF_emp (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (targets : List SplitPendingTarget)
    (f : SplitPendingTarget → List AbsProjEntry)
    (hemp : ∀ t ∈ targets, ⊢@{IProp GF} InterpAbsEntriesF env L Γ Γ_symB S γt (f t) (List.replicate (f t).length .none)) :
    ⊢@{IProp GF}
      ⌜(spEmpFracss f targets).length = targets.length ∧
        (∀ fs ∈ spEmpFracss f targets, ∀ f₀ ∈ fs, f₀ ≠ .parked) ∧
        (∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) ℓ₀,
          ovsTargetsFracSum owns' L' f targets (spEmpFracss f targets) ℓ₀ = 0)⌝ ∗
      [∗list] p ∈ targets.zip (spEmpFracss f targets), InterpAbsEntriesF env L Γ Γ_symB S γt (f p.1) p.2 := by
  isplitr
  · ipureintro; refine ⟨by simp [spEmpFracss], fun fs hfs f₀ hf₀ => ?_, fun owns' L' ℓ₀ => ?_⟩
    · simp only [spEmpFracss, List.mem_map] at hfs; rcases hfs with ⟨t, _, rfl⟩
      rw [List.eq_of_mem_replicate hf₀]; intro h; cases h
    · clear hemp
      induction targets with
      | nil => simp [ovsTargetsFracSum, spEmpFracss]
      | cons t ts ih =>
        simp only [spEmpFracss, List.map_cons, List.zip_cons_cons, ovsTargetsFracSum, List.sum_cons] at ih ⊢
        rw [absEntriesShrFracSum_replicate_none owns' L' (f t) ℓ₀, ih, Rat.add_zero]
  · induction targets with
    | nil => simp only [spEmpFracss, List.map_nil, List.zip_nil_left]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons t ts ih =>
      simp only [spEmpFracss, List.map_cons, List.zip_cons_cons]
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl []
      · iapply (hemp t (.head _))
      · exact ih fun t' ht' => hemp t' (.tail _ ht')

private theorem sp_bigSepL_targetsF_append (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (f₁ f₂ : SplitPendingTarget → List AbsProjEntry) :
    ∀ (targets : List SplitPendingTarget) (fss₁ fss₂ : List (List AbsEntryFrac)),
      ⌜fss₁.length = targets.length ∧ fss₂.length = targets.length ∧
        (∀ fs ∈ fss₁, ∀ f₀ ∈ fs, f₀ ≠ .parked) ∧
        (∀ fs ∈ fss₂, ∀ f₀ ∈ fs, f₀ ≠ .parked)⌝ ∗
        ([∗list] p ∈ targets.zip fss₁, InterpAbsEntriesF env L Γ Γ_symB S γt (f₁ p.1) p.2) ∗
        ([∗list] p ∈ targets.zip fss₂, InterpAbsEntriesF env L Γ Γ_symB S γt (f₂ p.1) p.2) ⊢@{IProp GF}
        ⌜(List.zipWith (· ++ ·) fss₁ fss₂).length = targets.length ∧
          (∀ fs ∈ List.zipWith (· ++ ·) fss₁ fss₂, ∀ f₀ ∈ fs, f₀ ≠ .parked) ∧
          (∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) ℓ₀,
            ovsTargetsFracSum owns' L' (fun t => f₁ t ++ f₂ t) targets (List.zipWith (· ++ ·) fss₁ fss₂) ℓ₀ =
              ovsTargetsFracSum owns' L' f₁ targets fss₁ ℓ₀ +
                ovsTargetsFracSum owns' L' f₂ targets fss₂ ℓ₀)⌝ ∗
        [∗list] p ∈ targets.zip (List.zipWith (· ++ ·) fss₁ fss₂), InterpAbsEntriesF env L Γ Γ_symB S γt (f₁ p.1 ++ f₂ p.1) p.2
  | [], [], [] => by
    iintro ⟨_, _, _⟩; isplitr; · ipureintro; exact ⟨rfl, (fun _ h => by cases h), fun _ _ _ => by simp [ovsTargetsFracSum, Rat.add_zero]⟩
    simp only [List.zipWith_nil_left, List.zip_nil_left]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | [], _ :: _, _ | [], _, _ :: _ | _ :: _, [], _ | _ :: _, _, [] => by
    iintro ⟨%⟨h1, h2, _⟩, _, _⟩; simp at h1 h2
  | t :: ts, fs1 :: fss₁, fs2 :: fss₂ => by
    iintro ⟨%⟨hl1, hl2, hnp1, hnp2⟩, H1, H2⟩
    simp only [List.length_cons, Nat.succ.injEq] at hl1 hl2
    irevert H1 H2; simp only [List.zip_cons_cons]; iintro H1 H2
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H1 with ⟨H1h, H1t⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H2 with ⟨H2h, H2t⟩
    ihave %hl_f1 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt (f₁ t) fs1 $$ H1h
    icases (sp_bigSepL_targetsF_append env L Γ Γ_symB S γt f₁ f₂ ts fss₁ fss₂) $$ [H1t H2t] with
      ⟨%⟨hlt, hnp_tl, hsum_tl⟩, Htl⟩
    · isplitr; · ipureintro; exact ⟨hl1, hl2, fun fs h => hnp1 fs (.tail _ h), fun fs h => hnp2 fs (.tail _ h)⟩
      iframe H1t H2t
    simp only [List.zipWith_cons_cons, List.zip_cons_cons]
    isplitr
    · ipureintro; refine ⟨by simp [hlt], fun fs hfs f₀ hf₀ => ?_, fun owns' L' ℓ₀ => ?_⟩
      · rcases List.mem_cons.mp hfs with rfl | htl_m
        · rcases List.mem_append.mp hf₀ with h | h; exact hnp1 fs1 (.head _) f₀ h; exact hnp2 fs2 (.head _) f₀ h
        · exact hnp_tl fs htl_m f₀ hf₀
      · simp only [ovsTargetsFracSum, List.zip_cons_cons, List.map_cons, List.sum_cons] at hsum_tl ⊢
        rw [absEntriesShrFracSum_append owns' L' (f₁ t) (f₂ t) fs1 fs2 ℓ₀ hl_f1, hsum_tl owns' L' ℓ₀]; grind
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [H1h H2h]
      · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt (f₁ t) (f₂ t) fs1 fs2 hl_f1).mpr; iframe H1h H2h
      · iexact Htl

private theorem sp_bigSepL_targetsF_mono (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (f₁ f₂ : SplitPendingTarget → List AbsProjEntry)
    (hmono : ∀ t fs,
      (∀ f₀ ∈ fs, f₀ ≠ .parked) →
      InterpAbsEntriesF env L Γ Γ_symB S γt (f₁ t) fs ⊢@{IProp GF}
      ∃ fs', ⌜(∀ f₀ ∈ fs', f₀ ≠ .parked) ∧ ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) ℓ₀,
          absEntriesShrFracSum owns' L' (f₁ t) fs ℓ₀ =
          absEntriesShrFracSum owns' L' (f₂ t) fs' ℓ₀⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (f₂ t) fs') :
    ∀ (targets : List SplitPendingTarget) (fss : List (List AbsEntryFrac)),
      ⌜fss.length = targets.length ∧ ∀ fs ∈ fss, ∀ f₀ ∈ fs, f₀ ≠ .parked⌝ ∗
        ([∗list] p ∈ targets.zip fss, InterpAbsEntriesF env L Γ Γ_symB S γt (f₁ p.1) p.2) ⊢@{IProp GF}
        ∃ fss' : List (List AbsEntryFrac),
          ⌜fss'.length = targets.length ∧
            (∀ fs ∈ fss', ∀ f₀ ∈ fs, f₀ ≠ .parked) ∧
            ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) ℓ₀,
              ovsTargetsFracSum owns' L' f₁ targets fss ℓ₀ =
              ovsTargetsFracSum owns' L' f₂ targets fss' ℓ₀⌝ ∗
          ([∗list] p ∈ targets.zip fss', InterpAbsEntriesF env L Γ Γ_symB S γt (f₂ p.1) p.2)
  | [], [] => by
    iintro ⟨_, _⟩; iexists []; isplitr; · ipureintro; exact ⟨rfl, (fun _ h => by cases h), fun _ _ _ => rfl⟩
    simp only [List.zip_nil_left]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | [], _ :: _ | _ :: _, [] => by iintro ⟨%⟨hl, _⟩, _⟩; simp at hl
  | t :: ts, fs :: fss => by
    iintro ⟨%⟨hl, hnp⟩, H⟩; simp only [List.length_cons, Nat.succ.injEq] at hl
    irevert H; simp only [List.zip_cons_cons]; iintro H
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hh, Ht⟩
    icases (hmono t fs (hnp fs (.head _))) $$ Hh with ⟨%fs', %⟨hnp_h, hsum_h⟩, Hh'⟩
    icases (sp_bigSepL_targetsF_mono env L Γ Γ_symB S γt f₁ f₂ hmono ts fss) $$ [Ht] with ⟨%fss', %⟨hl', hnp_t, hsum_t⟩, Ht'⟩
    · isplitr; · ipureintro; exact ⟨hl, fun g hg => hnp g (.tail _ hg)⟩
      iexact Ht
    iexists (fs' :: fss')
    isplitr
    · ipureintro; refine ⟨by simp [hl'], fun g hg => (List.mem_cons.mp hg).elim (fun heq => by subst heq; exact hnp_h) (hnp_t g), fun owns' L' ℓ₀ => ?_⟩
      simp only [ovsTargetsFracSum, List.zip_cons_cons, List.map_cons, List.sum_cons] at hsum_t ⊢
      rw [hsum_h owns' L' ℓ₀, hsum_t owns' L' ℓ₀]
    · simp only [List.zip_cons_cons]; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hh' Ht'

private theorem sp_bigSepL_disjoint_borrowShrF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (isDag : Bool) (ℓ : LLBC.Loan) (ty_v ty' : SymTy)
    (ρ' : RegionVar) (q : Qp) :
    ∀ targets : List SplitPendingTarget,
      targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg) →
      (targets.flatMap SplitPendingTarget.R_reg).contains ρ' = true →
      InterpAbsEntryF env L Γ Γ_symB S γt (.borrowShr ℓ ty_v) (.shr q) ⊢@{IProp GF}
        ∃ fss : List (List AbsEntryFrac),
          ⌜fss.length = targets.length ∧
            (∀ fs ∈ fss, ∀ f₀ ∈ fs, f₀ ≠ .parked) ∧
            ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) ℓ₀,
              ovsTargetsFracSum owns' L'
                (fun t => (spSplit isDag t.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2)
                targets fss ℓ₀ = (if L' ℓ == ℓ₀ then q.val else 0)⌝ ∗
          [∗list] p ∈ targets.zip fss,
            InterpAbsEntriesF env L Γ Γ_symB S γt
              (spSplit isDag p.1.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2 p.2
  | [], _, hr => by simp at hr
  | t :: ts, hp, hr => by
    rw [List.pairwise_cons] at hp
    by_cases hc : t.R_reg.contains ρ' = true
    · have hsp : spSplit isDag t.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared) =
          (.ignored (.ref ρ' ty' .Shared), [.borrowShr ℓ ty_v]) := by
        cases isDag <;> simp only [spSplit, splitPendingByTy, splitPendingByTyDag, hc, Bool.false_eq_true, ↓reduceIte]
      have hemp_ts : ∀ t' ∈ ts, ⊢@{IProp GF} InterpAbsEntriesF env L Γ Γ_symB S γt
          (spSplit isDag t'.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2
          (List.replicate (spSplit isDag t'.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2.length .none) := by
        intro t' hmem
        have hnc : t'.R_reg.contains ρ' = false := by
          cases hc' : t'.R_reg.contains ρ' with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc') (hp.1 t' hmem (List.contains_iff_mem.mp hc))
        have hsp' : (spSplit isDag t'.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2 = [] := by
          cases isDag <;> simp only [spSplit, splitPendingByTy, splitPendingByTyDag, hnc, Bool.false_eq_true, ↓reduceIte]
        rw [hsp']; simp only [List.length_nil, List.replicate_zero]; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      iintro H
      have hemp_p := sp_bigSepL_targetsF_emp env L Γ Γ_symB S γt ts
        (fun t' => (spSplit isDag t'.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2) hemp_ts
      icases hemp_p with ⟨%⟨hl, hnp_ts, hsum⟩, Hts⟩
      iexists ([.shr q] :: spEmpFracss
        (fun t' => (spSplit isDag t'.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2) ts)
      isplitr
      · ipureintro; refine ⟨by simp [hl], fun g hg => (List.mem_cons.mp hg).elim (fun heq f hf => by cases heq; cases List.mem_singleton.mp hf; intro h; cases h) (hnp_ts g), fun owns' L' ℓ₀ => ?_⟩
        dsimp only [ovsTargetsFracSum] at hsum ⊢
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, hsp,
          absEntriesShrFracSum_cons, absEntriesShrFracSum_nil, absEntryFracVal, Rat.add_zero]
        rw [hsum owns' L' ℓ₀, Rat.add_zero]
      · simp only [List.zip_cons_cons]; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [H]
        · rw [hsp]; iapply (InterpAbsEntriesF_cons ..).mpr
          isplitl [H]
          · iexact H
          · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        · iexact Hts
    · have hcf : t.R_reg.contains ρ' = false := Bool.eq_false_iff.mpr hc
      have hr' : (ts.flatMap SplitPendingTarget.R_reg).contains ρ' = true := by
        simp only [List.flatMap_cons, List.contains_eq_mem, List.mem_append, decide_eq_true_eq] at hr ⊢
        exact hr.resolve_left (fun h => hc (List.contains_iff_mem.mpr h))
      have hsp : (spSplit isDag t.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2 = [] := by
        cases isDag <;> simp only [spSplit, splitPendingByTy, splitPendingByTyDag, hcf, Bool.false_eq_true, ↓reduceIte]
      iintro H
      icases (sp_bigSepL_disjoint_borrowShrF env L Γ Γ_symB S γt isDag ℓ ty_v ty' ρ' q ts hp.2 hr') $$ H with ⟨%fss, %⟨hl, hnp_ts, hsum⟩, Hts⟩
      iexists ([] :: fss)
      isplitr
      · ipureintro; refine ⟨by simp [hl], fun g hg => (List.mem_cons.mp hg).elim (fun heq _ hf => by cases heq; cases hf) (hnp_ts g), fun owns' L' ℓ₀ => ?_⟩
        dsimp only [ovsTargetsFracSum] at hsum ⊢
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, hsp, absEntriesShrFracSum_nil, Rat.zero_add]
        exact hsum owns' L' ℓ₀
      · simp only [List.zip_cons_cons]; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl []
        · rw [hsp]; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        · iexact Hts

private theorem sp_bigSepL_symB_targetsF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (isDag : Bool) (σ : SymId) (ty_s ty : SymTy)
    {e : SymBValEntry} (hget : Γ_symB.get? σ = some e) :
    ∀ targets : List SplitPendingTarget,
      ([∗list] t ∈ targets, typedValShrTokBag env.krate L S γt (t.R_reg.filter ty.containsRegion) e.fracMap e.valSym e.origTy) ∗
      ([∗list] t ∈ targets, symBInnerTokBag env.krate L S γt (t.R_reg.filter ty.containsRegion) e) ⊢@{IProp GF}
        ∃ fss : List (List AbsEntryFrac),
          ⌜fss.length = targets.length ∧
            (∀ fs ∈ fss, ∀ f₀ ∈ fs, f₀ ≠ .parked) ∧
            ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) ℓ₀,
              ovsTargetsFracSum owns' L'
                (fun t => (spSplit isDag t.R_reg (.symB σ ty_s) ty).2) targets fss ℓ₀ = 0⌝ ∗
          [∗list] p ∈ targets.zip fss,
            InterpAbsEntriesF env L Γ Γ_symB S γt (spSplit isDag p.1.R_reg (.symB σ ty_s) ty).2 p.2
  | [] => by
    iintro ⟨_, _⟩; iexists []; isplitr; · ipureintro; exact ⟨rfl, (fun _ h => by cases h), fun _ _ _ => rfl⟩
    simp only [List.zip_nil_left]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | t :: ts => by
    iintro ⟨H1, H2⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H1 with ⟨Hh1, Ht1⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H2 with ⟨Hh2, Ht2⟩
    icases (sp_bigSepL_symB_targetsF env L Γ Γ_symB S γt isDag σ ty_s ty hget ts) $$ [Ht1 Ht2] with ⟨%fss_ts, %⟨hl_ts, hnp_ts, hsum_ts⟩, Hts⟩
    · iframe Ht1 Ht2
    have hsp : spSplit isDag t.R_reg (.symB σ ty_s) ty =
        (if ty.containsAnyRegion t.R_reg then (.ignored ty, [.projBorrows σ ty (t.R_reg.filter ty.containsRegion)])
         else (.symB σ ty, [])) := by
      cases isDag <;> cases ty <;> simp [spSplit, splitPendingByTy, splitPendingByTyDag]
    by_cases hreg : ty.containsAnyRegion t.R_reg = true
    · iexists ([.none] :: fss_ts)
      isplitr
      · ipureintro; refine ⟨by simp [hl_ts], fun g hg => (List.mem_cons.mp hg).elim (fun heq f hf => by cases heq; cases List.mem_singleton.mp hf; intro h; cases h) (hnp_ts g), fun owns' L' ℓ₀ => ?_⟩
        simp only [ovsTargetsFracSum, List.zip_cons_cons, List.map_cons, List.sum_cons, hsp,
          hreg, ↓reduceIte, absEntriesShrFracSum_cons, absEntriesShrFracSum_nil, absEntryFracVal, Rat.zero_add] at hsum_ts ⊢
        exact hsum_ts owns' L' ℓ₀
      · simp only [List.zip_cons_cons]; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [Hh1 Hh2]
        · rw [hsp]; simp only [hreg, ↓reduceIte]; iapply (InterpAbsEntriesF_cons ..).mpr
          isplitl [Hh1 Hh2]
          · unfold InterpAbsEntryF InterpAbsEntry; dsimp only; rw [hget]; dsimp only
            isplitr; · ipureintro; rfl
            iframe Hh1 Hh2
          · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        · iexact Hts
    · iexists ([] :: fss_ts)
      isplitr
      · ipureintro; refine ⟨by simp [hl_ts], fun g hg => (List.mem_cons.mp hg).elim (fun heq _ hf => by cases heq; cases hf) (hnp_ts g), fun owns' L' ℓ₀ => ?_⟩
        simp only [ovsTargetsFracSum, List.zip_cons_cons, List.map_cons, List.sum_cons, hsp,
          Bool.eq_false_iff.mpr hreg, Bool.false_eq_true, ↓reduceIte, absEntriesShrFracSum_nil, Rat.zero_add] at hsum_ts ⊢
        exact hsum_ts owns' L' ℓ₀
      · simp only [List.zip_cons_cons]; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl []
        · rw [hsp]; simp only [Bool.eq_false_iff.mpr hreg, Bool.false_eq_true, ↓reduceIte]
          iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        · iexact Hts

private theorem sp_OwnValShrOnly_leaf_emp (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (isDag : Bool) (targets : List SplitPendingTarget)
    (v : SymVal) (ty : SymTy) (F : BorShrFracMap)
    (hsp : ∀ R', spSplit isDag R' v ty = (v, []))
    (hve : valToAbsEntries? v = some [])
    (hsum0 : ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) ℓ₀, valShrFracSum owns' L' F ℓ₀ v = 0)
    (hc : symValErasedComplBag env.krate L S γt Γ_symB v = iprop(emp)) :
    SplitPendingValShrOnly env.krate L Γ_symB S γt F v ty ⊢@{IProp GF}
      ∃ (outerEs : List AbsProjEntry) (fs_out : List AbsEntryFrac) (fss_pipes : List (List AbsEntryFrac)),
        ⌜valToAbsEntries? (spSplit isDag (targets.flatMap SplitPendingTarget.R_reg) v ty).1 = some outerEs ∧
          fss_pipes.length = targets.length ∧
          (∀ f₀ ∈ fs_out, f₀ ≠ .parked) ∧
          (∀ fs ∈ fss_pipes, ∀ f₀ ∈ fs, f₀ ≠ .parked) ∧
          (∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ₀ : LLBC.Loan),
            valShrFracSum owns' L' F ℓ₀ v =
              absEntriesShrFracSum owns' L' outerEs fs_out ℓ₀ +
                ovsTargetsFracSum owns' L' (fun t => (spSplit isDag t.R_reg v ty).2) targets fss_pipes ℓ₀)⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt outerEs fs_out ∗
        ([∗list] p ∈ targets.zip fss_pipes,
          InterpAbsEntriesF env L Γ Γ_symB S γt (spSplit isDag p.1.R_reg v ty).2 p.2) ∗
        symValErasedComplBag env.krate L S γt Γ_symB v := by
  have hemp_p := sp_bigSepL_targetsF_emp env L Γ Γ_symB S γt targets (fun t => (spSplit isDag t.R_reg v ty).2)
    (fun t _ => by rw [hsp t.R_reg]; simp; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial)
  iintro _; icases hemp_p with ⟨%⟨hl, hnp, hsum⟩, Hts⟩; iexists [], [], _
  isplitr
  · ipureintro; refine ⟨by rw [hsp, hve], hl, (fun _ h => by cases h), hnp, fun owns' L' ℓ₀ => ?_⟩
    rw [hsum0 owns' L' ℓ₀, absEntriesShrFracSum_nil, hsum owns' L' ℓ₀, Rat.add_zero]
  isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
  isplitl [Hts]; · iexact Hts
  rw [hc]; itrivial

private theorem sp_OwnValShrOnly_unified_coreF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (isDag : Bool) (targets : List SplitPendingTarget)
    (hdisj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hR_ne : ∀ t ∈ targets, .erased ∉ t.R_reg) :
    ∀ (v : SymVal) (ty : SymTy) (F : BorShrFracMap),
      v.canSplitPendingMut = true →
      spArgOK isDag (targets.flatMap SplitPendingTarget.R_reg) v ty = true →
      SymBOrigTyOk env.krate Γ_symB v ty →
      SplitPendingValShrOnly env.krate L Γ_symB S γt F v ty ⊢@{IProp GF}
        ∃ (outerEs : List AbsProjEntry) (fs_out : List AbsEntryFrac) (fss_pipes : List (List AbsEntryFrac)),
          ⌜valToAbsEntries? (spSplit isDag (targets.flatMap SplitPendingTarget.R_reg) v ty).1 =
              some outerEs ∧
            fss_pipes.length = targets.length ∧
            (∀ f₀ ∈ fs_out, f₀ ≠ .parked) ∧
            (∀ fs ∈ fss_pipes, ∀ f₀ ∈ fs, f₀ ≠ .parked) ∧
            (∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ₀ : LLBC.Loan),
              valShrFracSum owns' L' F ℓ₀ v =
                absEntriesShrFracSum owns' L' outerEs fs_out ℓ₀ +
                  ovsTargetsFracSum owns' L' (fun t => (spSplit isDag t.R_reg v ty).2) targets fss_pipes ℓ₀)⌝ ∗
          InterpAbsEntriesF env L Γ Γ_symB S γt outerEs fs_out ∗
          ([∗list] p ∈ targets.zip fss_pipes,
            InterpAbsEntriesF env L Γ Γ_symB S γt (spSplit isDag p.1.R_reg v ty).2 p.2) ∗
          symValErasedComplBag env.krate L S γt Γ_symB v
  | .bool b, ty, F, _, hok, _ => by
    cases ty with
    | scalar sk =>
      cases sk with
      | Bool =>
        exact sp_OwnValShrOnly_leaf_emp env L Γ Γ_symB S γt isDag targets (.bool b) (.scalar .Bool) F
          (fun R' => by
            cases isDag
            · dsimp only [spSplit]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [splitPendingByTy.eq_def]
            · dsimp only [spSplit]; simp only [↓reduceIte]; rw [splitPendingByTyDag.eq_def])
          (by rw [valToAbsEntries?]) (fun _ _ _ => by rw [valShrFracSum.eq_def])
          (by rw [symValErasedComplBag, symValErasedComplBagWith.eq_def])
      | _ => cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
    | _ => cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
  | .int ik x, ty, F, _, hok, _ => by
    cases ty with
    | scalar sk =>
      cases sk with
      | Integer _ =>
        exact sp_OwnValShrOnly_leaf_emp env L Γ Γ_symB S γt isDag targets (.int ik x) (.scalar (.Integer _)) F
          (fun R' => by
            cases isDag
            · dsimp only [spSplit]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [splitPendingByTy.eq_def]
            · dsimp only [spSplit]; simp only [↓reduceIte]; rw [splitPendingByTyDag.eq_def])
          (by rw [valToAbsEntries?]) (fun _ _ _ => by rw [valShrFracSum.eq_def])
          (by rw [symValErasedComplBag, symValErasedComplBagWith.eq_def])
      | _ => cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
    | _ => cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
  | .char c, ty, F, _, hok, _ => by
    cases ty with
    | scalar sk =>
      cases sk with
      | Char =>
        exact sp_OwnValShrOnly_leaf_emp env L Γ Γ_symB S γt isDag targets (.char c) (.scalar .Char) F
          (fun R' => by
            cases isDag
            · dsimp only [spSplit]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [splitPendingByTy.eq_def]
            · dsimp only [spSplit]; simp only [↓reduceIte]; rw [splitPendingByTyDag.eq_def])
          (by rw [valToAbsEntries?]) (fun _ _ _ => by rw [valShrFracSum.eq_def])
          (by rw [symValErasedComplBag, symValErasedComplBagWith.eq_def])
      | _ => cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
    | _ => cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
  | .fnDef fn, ty, F, _, hok, _ => by
    cases ty with
    | fnDef _ _ =>
      exact sp_OwnValShrOnly_leaf_emp env L Γ Γ_symB S γt isDag targets (.fnDef fn) (.fnDef _ _) F
        (fun R' => by
          cases isDag
          · dsimp only [spSplit]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [splitPendingByTy.eq_def]
          · dsimp only [spSplit]; simp only [↓reduceIte]; rw [splitPendingByTyDag.eq_def])
        (by rw [valToAbsEntries?]) (fun _ _ _ => by rw [valShrFracSum.eq_def])
        (by rw [symValErasedComplBag, symValErasedComplBagWith.eq_def])
    | _ => cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
  | .sym σ ty_s, ty, F, _, _, _ =>
    sp_OwnValShrOnly_leaf_emp env L Γ Γ_symB S γt isDag targets (.sym σ ty_s) ty F
      (fun R' => by cases isDag <;> cases ty <;> simp [spSplit, splitPendingByTy, splitPendingByTyDag])
      (by rw [valToAbsEntries?]) (fun _ _ _ => by rw [valShrFracSum.eq_def])
      (by rw [symValErasedComplBag, symValErasedComplBagWith.eq_def])
  | .loanMut ℓ ty_r, ty, _, _, _, _ => by
    have hsp (R' : List RegionVar) : spSplit isDag R' (.loanMut ℓ ty_r) ty = (.loanMut ℓ ty_r, []) := by
      cases isDag <;> cases ty <;> simp [spSplit, splitPendingByTy, splitPendingByTyDag]
    rw [hsp]; iintro _
    have hemp_p := sp_bigSepL_targetsF_emp env L Γ Γ_symB S γt targets (fun t => (spSplit isDag t.R_reg (.loanMut ℓ ty_r) ty).2)
      (fun t _ => by rw [hsp t.R_reg]; simp; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial)
    icases hemp_p with ⟨%⟨hl, hnp, hsum⟩, Hts⟩
    iexists [.loanMut ℓ ty_r], [.none], _
    isplitr
    · ipureintro; refine ⟨by rw [valToAbsEntries?], hl, (fun _ hm => by cases List.mem_singleton.mp hm; intro h; cases h), hnp, fun owns' L' ℓ₀ => by
        rw [valShrFracSum.eq_def]; dsimp only; rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_nil]
        simpa [absEntryFracVal, Rat.zero_add] using (hsum owns' L' ℓ₀).symm⟩
    isplitl []
    · iapply (InterpAbsEntriesF_cons ..).mpr; isplitl []
      · unfold InterpAbsEntryF InterpAbsEntry; isplitr; · { ipureintro; rfl }; · itrivial
      · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    isplitl [Hts]; · iexact Hts
    rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; itrivial
  | .borrowShr ℓ ty_v, ty, F, _, hok, _ => by
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Mut => cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
      | Shared =>
        have hok' : (targets.flatMap SplitPendingTarget.R_reg).contains ρ' = true := by
          cases isDag <;> simp only [spArgOK, splitPendingArgOK, splitPendingArgOKDag, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok <;> exact hok.1.1
        have hsp : spSplit isDag (targets.flatMap SplitPendingTarget.R_reg)
            (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared) = (.ignored (.ref ρ' ty' .Shared), [.borrowShr ℓ ty_v]) := by
          cases isDag <;> simp only [spSplit, splitPendingByTy, splitPendingByTyDag, hok', Bool.false_eq_true, ↓reduceIte]
        rw [hsp, SplitPendingValShrOnly.eq_def]; dsimp only [ovsStripPatterns]
        cases hp : S.get? (L ℓ) with
        | none => dsimp only; iintro Hf; iexfalso; iexact Hf
        | some pin =>
          cases hq : F.get? [] ℓ with
          | none => dsimp only; iintro Hf; iexfalso; iexact Hf
          | some q =>
            iintro Htok
            ihave Hent : InterpAbsEntryF env L Γ Γ_symB S γt (.borrowShr ℓ ty_v) (.shr q) $$ [Htok]
            · unfold InterpAbsEntryF; dsimp only; rw [hp]; iexact Htok
            icases (sp_bigSepL_disjoint_borrowShrF env L Γ Γ_symB S γt isDag ℓ ty_v ty' ρ' q targets hdisj hok') $$ Hent with
              ⟨%fss, %⟨hl, hnp_p, hsum⟩, Hts⟩
            iexists [], [], fss
            isplitr
            · ipureintro; refine ⟨by rw [valToAbsEntries?], hl, (fun _ hm => by cases hm), hnp_p, fun owns' L' ℓ₀ => by
                rw [valShrFracSum.eq_def]; simp only [hq, absEntriesShrFracSum_nil, Rat.zero_add]; exact (hsum owns' L' ℓ₀).symm⟩
            isplitl []
            · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
            isplitl [Hts]
            · iexact Hts
            · rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; itrivial
    | _ => cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
  | .symB σ ty_s, ty, F, _, _, hOrig => by
    have hsp (R' : List RegionVar) : spSplit isDag R' (.symB σ ty_s) ty =
        (if ty.containsAnyRegion R' then (.ignored ty, [.projBorrows σ ty (R'.filter ty.containsRegion)])
         else (.symB σ ty, [])) := by
      cases isDag <;> cases ty <;> simp [spSplit, splitPendingByTy, splitPendingByTyDag]
    rw [hsp, SplitPendingValShrOnly.eq_def]; dsimp only
    cases hget : Γ_symB.get? σ with
    | none => dsimp only; iintro Hf; iexfalso; iexact Hf
    | some e =>
      dsimp only; iintro ⟨Hval, Hinner⟩
      rw [SymBOrigTyOk] at hOrig; have horig : e.origTy = ty := hOrig e hget
      cases hreg : ty.containsAnyRegion (targets.flatMap SplitPendingTarget.R_reg)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hemp_p : ∀ t ∈ targets, ⊢@{IProp GF} InterpAbsEntriesF env L Γ Γ_symB S γt
            (spSplit isDag t.R_reg (.symB σ ty_s) ty).2
            (List.replicate (spSplit isDag t.R_reg (.symB σ ty_s) ty).2.length .none) := by
          intro t ht
          have hrf : ty.containsAnyRegion t.R_reg = false := by
            cases hrt : ty.containsAnyRegion t.R_reg with
            | false => rfl
            | true =>
              simp only [SymTy.containsAnyRegion, List.any_eq_true] at hrt
              rcases hrt with ⟨r, hr, hrm⟩
              rw [SymTy.containsAnyRegion, List.any_eq_false] at hreg
              exact absurd hrm (by simpa using hreg r (List.mem_flatMap.mpr ⟨t, ht, hr⟩))
          rw [hsp t.R_reg]; simp only [hrf, Bool.false_eq_true, ↓reduceIte, List.length_nil, List.replicate_zero]
          iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        icases (sp_bigSepL_targetsF_emp env L Γ Γ_symB S γt targets
          (fun t => (spSplit isDag t.R_reg (.symB σ ty_s) ty).2) hemp_p) with ⟨%⟨hl_p, hnp_p, hsum_p⟩, Hts⟩
        by_cases hem : (ty.allRegions.eraseDups.filter (· != .erased)).isEmpty = true
        · icases (sp_entry_split_regions env.krate L S γt e [] (by simp)) $$ [Hval Hinner] with ⟨Hcomp, Hcomp_i, _, _⟩
          · iframe Hval Hinner
          iexists [], [], _
          isplitr
          · ipureintro; refine ⟨by rw [valToAbsEntries?]; simp only [hem, ↓reduceIte], hl_p, (fun _ hm => by cases hm), hnp_p, fun owns' L' ℓ₀ => by
              rw [valShrFracSum.eq_def]; dsimp only; rw [absEntriesShrFracSum_nil, hsum_p owns' L' ℓ₀, Rat.add_zero]⟩
          isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
          isplitl [Hts]; · iexact Hts
          · rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; dsimp only; rw [hget]; dsimp only; iframe Hcomp Hcomp_i
        · have hnem : (ty.allRegions.eraseDups.filter (· != .erased)).isEmpty = false := Bool.eq_false_iff.mpr hem
          let R_ne := ty.allRegions.eraseDups.filter (· != .erased)
          have hne_Rne : .erased ∉ R_ne := by simp [R_ne]
          icases (sp_entry_split_regions env.krate L S γt e R_ne hne_Rne) $$ [Hval Hinner] with ⟨Hcomp, Hcomp_i, Hproj, Hproj_i⟩
          · iframe Hval Hinner
          iexists [.projBorrows σ ty R_ne], [.none], _
          isplitr
          · ipureintro; refine ⟨by rw [valToAbsEntries?]; simp only [hnem, Bool.false_eq_true, ↓reduceIte]; rfl, hl_p,
              (fun _ hm => by cases List.mem_singleton.mp hm; intro h; cases h), hnp_p, fun owns' L' ℓ₀ => by
              rw [valShrFracSum.eq_def]; dsimp only; rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_nil, hsum_p owns' L' ℓ₀]
              simp [absEntryFracVal, Rat.add_zero]⟩
          isplitl [Hproj Hproj_i]
          · iapply (InterpAbsEntriesF_cons ..).mpr; isplitl [Hproj Hproj_i]
            · unfold InterpAbsEntryF InterpAbsEntry; dsimp only; rw [hget]; dsimp only
              isplitr; · ipureintro; rfl
              iframe Hproj Hproj_i
            · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
          isplitl [Hts]; · iexact Hts
          · rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; dsimp only; rw [hget]; dsimp only; iframe Hcomp Hcomp_i
      · simp only [↓reduceIte]
        have hdisj_regs : (targets.map fun t => t.R_reg.filter ty.containsRegion).Pairwise List.Disjoint :=
          List.pairwise_map.mpr (hdisj.imp fun h r hr1 hr2 => h (List.mem_filter.mp hr1).1 (List.mem_filter.mp hr2).1)
        let R_flat := (targets.map fun t => t.R_reg.filter ty.containsRegion).flatten
        have hne_flat : .erased ∉ R_flat := by
          simp only [R_flat, List.mem_flatten, List.mem_map]; rintro ⟨_, ⟨t, ht, rfl⟩, hm⟩
          exact hR_ne t ht (List.mem_filter.mp hm).1
        icases (sp_entry_split_regions env.krate L S γt e R_flat hne_flat) $$ [Hval Hinner] with ⟨Hcomp, Hcomp_i, Hproj_all, Hproj_i_all⟩
        · iframe Hval Hinner
        ihave Hproj_v_list : ([∗list] t ∈ targets, typedValShrTokBag env.krate L S γt (t.R_reg.filter ty.containsRegion) e.fracMap e.valSym e.origTy) $$ [Hproj_all]
        · rw [← BigSepL.bigSepL_map (f := fun t : SplitPendingTarget => t.R_reg.filter ty.containsRegion)
            (Φ := fun _ R => typedValShrTokBag env.krate L S γt R e.fracMap e.valSym e.origTy)]
          iapply (typedValShrTokBag_split_pairwise env.krate L S γt e.fracMap e.valSym e.origTy
            (targets.map fun t => t.R_reg.filter ty.containsRegion) hdisj_regs).1
          iexact Hproj_all
        ihave Hproj_i_list : ([∗list] t ∈ targets, symBInnerTokBag env.krate L S γt (t.R_reg.filter ty.containsRegion) e) $$ [Hproj_i_all]
        · rw [← BigSepL.bigSepL_map (f := fun t : SplitPendingTarget => t.R_reg.filter ty.containsRegion)
            (Φ := fun _ R => symBInnerTokBag env.krate L S γt R e)]
          iapply (symBInnerTokBag_split_pairwise env.krate L S γt e
            (targets.map fun t => t.R_reg.filter ty.containsRegion) hdisj_regs).1
          iexact Hproj_i_all
        icases (sp_bigSepL_symB_targetsF env L Γ Γ_symB S γt isDag σ ty_s ty hget targets) $$ [Hproj_v_list Hproj_i_list] with
          ⟨%fss, %⟨hl_p, hnp_p, hsum_p⟩, Hts⟩
        · iframe Hproj_v_list Hproj_i_list
        iexists [], [], fss
        isplitr
        · ipureintro; refine ⟨by rw [valToAbsEntries?], hl_p, (fun _ hm => by cases hm), hnp_p, fun owns' L' ℓ₀ => by
            rw [valShrFracSum.eq_def]; dsimp only; rw [absEntriesShrFracSum_nil, hsum_p owns' L' ℓ₀, Rat.add_zero]⟩
        isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        isplitl [Hts]; · iexact Hts
        · rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; dsimp only; rw [hget]; dsimp only; iframe Hcomp Hcomp_i
  | .box w, ty, F, hcan, hok, hOrig => by
    cases ty with
    | box ty' =>
      simp only [SymVal.canSplitPendingMut] at hcan
      have hok' : spArgOK isDag (targets.flatMap SplitPendingTarget.R_reg) w ty' = true := by
        cases isDag <;> simpa [spArgOK, splitPendingArgOK, splitPendingArgOKDag] using hok
      have hOrig' : SymBOrigTyOk env.krate Γ_symB w ty' := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
      have hbox (R' : List RegionVar) : spSplit isDag R' (.box w) (.box ty') =
          ((spSplit isDag R' w ty').1.box, (spSplit isDag R' w ty').2) := by
        cases isDag <;> simp only [spSplit, splitPendingByTy, splitPendingByTyDag, Bool.false_eq_true, ↓reduceIte]
      rw [hbox, SplitPendingValShrOnly.eq_def]; dsimp only [ovsStripPatterns]
      refine (sp_OwnValShrOnly_unified_coreF env L Γ Γ_symB S γt isDag targets hdisj hR_ne w ty' F.atInner hcan hok' hOrig').trans ?_
      iintro ⟨%outerEs, %fs_out, %fss_pipes, %⟨hve, hl_p, hnp_o, hnp_p, hsum⟩, Hout, Hpipe, Hc⟩
      iexists outerEs, fs_out, fss_pipes
      isplitr
      · ipureintro; refine ⟨by rw [valToAbsEntries?]; exact hve, hl_p, hnp_o, hnp_p, fun owns' L' ℓ₀ => by
          rw [valShrFracSum.eq_def]; dsimp only; simpa [hbox] using hsum owns' L' ℓ₀⟩
      isplitl [Hout]; · iexact Hout
      isplitl [Hpipe]
      · irevert Hpipe; simp only [hbox]; iintro Hpipe; iexact Hpipe
      · conv => rhs; rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]
        iexact Hc
    | _ => cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
  | .borrowMut ℓ w, ty, F, hcan, hok, hOrig => by
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Shared => cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
      | Mut =>
        simp only [SymVal.canSplitPendingMut] at hcan
        have hOrig' : SymBOrigTyOk env.krate Γ_symB w ty' := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
        rw [SplitPendingValShrOnly.eq_def]; dsimp only [ovsStripPatterns]
        cases isDag with
        | true =>
          simp only [spArgOK, ↓reduceIte, splitPendingArgOKDag, Bool.and_eq_true] at hok
          refine (sp_OwnValShrOnly_unified_coreF env L Γ Γ_symB S γt true targets hdisj hR_ne w ty' F.atInner hcan hok.2 hOrig').trans ?_
          iintro ⟨%outerEs, %fs_out, %fss_pipes, %⟨hve, hl_p, hnp_o, hnp_p, hsum⟩, Hout, Hpipe, Hc⟩
          have hmono_b : ∀ (t : SplitPendingTarget) (fs : List AbsEntryFrac),
              (∀ f₀ ∈ fs, f₀ ≠ .parked) →
              InterpAbsEntriesF env L Γ Γ_symB S γt (spSplit true t.R_reg w ty').2 fs ⊢@{IProp GF}
              ∃ fs', ⌜(∀ f₀ ∈ fs', f₀ ≠ .parked) ∧
                  ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) ℓ₀,
                  absEntriesShrFracSum owns' L' (spSplit true t.R_reg w ty').2 fs ℓ₀ =
                  absEntriesShrFracSum owns' L' (spSplit true t.R_reg (.borrowMut ℓ w) (.ref ρ' ty' .Mut)).2 fs' ℓ₀⌝ ∗
                InterpAbsEntriesF env L Γ Γ_symB S γt (spSplit true t.R_reg (.borrowMut ℓ w) (.ref ρ' ty' .Mut)).2 fs' := by
            intro t fs hnp_fs; dsimp only [spSplit]
            cases hsp_w : splitPendingByTyDag t.R_reg w ty' with | mk wo ws =>
            rw [splitPendingByTyDag, hsp_w]; dsimp only
            by_cases hρ : t.R_reg.contains ρ' = true
            · simp only [hρ, ↓reduceIte]; iintro H; iexists (.none :: fs); isplitr
              · ipureintro; refine ⟨fun f₀ hf₀ => (List.mem_cons.mp hf₀).elim (fun he h => by cases he; cases h) (hnp_fs f₀), fun owns' L' ℓ₀ => by
                  rw [List.singleton_append, absEntriesShrFracSum_cons]; simp [absEntryFracVal, Rat.zero_add]⟩
              · rw [List.singleton_append]; iapply (InterpAbsEntriesF_cons ..).mpr
                isplitl []
                · unfold InterpAbsEntryF; ipureintro; rfl
                · iexact H
            · simp only [hρ, Bool.false_eq_true, ↓reduceIte]; iintro H; iexists fs; isplitr
              · ipureintro; exact ⟨hnp_fs, fun _ _ _ => rfl⟩
              · iexact H
          icases (sp_bigSepL_targetsF_mono env L Γ Γ_symB S γt _ _ hmono_b targets fss_pipes) $$ [Hpipe] with ⟨%fss', %⟨hl', hnp_p', hsum'⟩, Hpipes'⟩
          · isplitr
            · ipureintro; exact ⟨hl_p, hnp_p⟩
            · iexact Hpipe
          have hsp_out : (spSplit true (targets.flatMap SplitPendingTarget.R_reg) (.borrowMut ℓ w) (.ref ρ' ty' .Mut)).1 =
              (spSplit true (targets.flatMap SplitPendingTarget.R_reg) w ty').1 := by
            simp only [spSplit, ↓reduceIte]; rw [splitPendingByTyDag]; simp only [hok.1.1, ↓reduceIte]
          iexists outerEs, fs_out, fss'
          isplitr
          · ipureintro; refine ⟨by rw [hsp_out]; exact hve, hl', hnp_o, hnp_p', fun owns' L' ℓ₀ => by
              rw [valShrFracSum.eq_def]; dsimp only; rw [hsum owns' L' ℓ₀, hsum' owns' L' ℓ₀]⟩
          isplitl [Hout]; · iexact Hout
          isplitl [Hpipes']; · iexact Hpipes'
          · conv => rhs; rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; simp only [↓reduceIte]; rw [← symValErasedComplBag]
            iexact Hc
        | false =>
          simp only [spArgOK, Bool.false_eq_true, ↓reduceIte, splitPendingArgOK, Bool.and_eq_true] at hok
          have hw0 : ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) ℓ₀,
              valShrFracSum owns' L' F.atInner ℓ₀ w = 0 := fun owns' L' ℓ₀ =>
            sp_valShrFracSum_zero_of_noBorrows owns' L' (targets.flatMap SplitPendingTarget.R_reg) ℓ₀ w ty' F.atInner hok.2 (by simpa using hok.1.2)
          refine (sp_OwnValShrOnly_unified_coreF env L Γ Γ_symB S γt false targets hdisj hR_ne w ty' F.atInner hcan hok.2 hOrig').trans ?_
          iintro ⟨%outerEs, %fs_out, %fss_pipes, %⟨hve, hl_p, hnp_o, hnp_p, hsum⟩, Hout, Hpipe, Hc⟩
          have hsum_w0 : ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) ℓ₀,
              ovsTargetsFracSum owns' L' (fun t => (spSplit false t.R_reg w ty').2) targets fss_pipes ℓ₀ = 0 := by
            intro owns' L' ℓ₀; have h0 := hsum owns' L' ℓ₀; rw [hw0 owns' L' ℓ₀] at h0
            have h1 := absEntriesShrFracSum_nonneg owns' L' ℓ₀ outerEs fs_out
            have hnn : 0 ≤ ovsTargetsFracSum owns' L' (fun t => (spSplit false t.R_reg w ty').2) targets fss_pipes ℓ₀ :=
              sp_zip_absEntriesShrFracSum_nonneg owns' L' (fun t => (spSplit false t.R_reg w ty').2) ℓ₀ targets fss_pipes
            grind
          have hbuild : ∀ (ts : List SplitPendingTarget) (fss : List (List AbsEntryFrac)),
              fss.length = ts.length →
              (∀ fs ∈ fss, ∀ f₀ ∈ fs, f₀ ≠ .parked) →
              (∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) ℓ₀,
                ovsTargetsFracSum owns' L' (fun t => (spSplit false t.R_reg w ty').2) ts fss ℓ₀ = 0) →
              ([∗list] p ∈ ts.zip fss, InterpAbsEntriesF env L Γ Γ_symB S γt (spSplit false p.1.R_reg w ty').2 p.2) ⊢@{IProp GF}
              ∃ fss' : List (List AbsEntryFrac),
                ⌜fss'.length = ts.length ∧
                  (∀ fs ∈ fss', ∀ f₀ ∈ fs, f₀ ≠ .parked) ∧
                  ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) ℓ₀, ovsTargetsFracSum owns' L'
                    (fun t => (spSplit false t.R_reg (.borrowMut ℓ w) (.ref ρ' ty' .Mut)).2) ts fss' ℓ₀ = 0⌝ ∗
                [∗list] p ∈ ts.zip fss', InterpAbsEntriesF env L Γ Γ_symB S γt
                  (spSplit false p.1.R_reg (.borrowMut ℓ w) (.ref ρ' ty' .Mut)).2 p.2 := by
            intro ts; induction ts with
            | nil =>
              intro fss hl _ _; cases fss with
              | cons _ _ => simp at hl
              | nil =>
                iintro H; iexists []; isplitr
                · ipureintro; exact ⟨rfl, (fun _ h => by cases h), fun _ _ _ => rfl⟩
                · simp only [List.zip, List.zipWith_nil_left]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
            | cons t ts ih =>
              intro fss hl hnp_f hz; cases fss with | nil => simp at hl | cons fs fss =>
              simp only [List.length_cons, Nat.succ.injEq] at hl
              have hz_hd : ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) ℓ₀,
                  absEntriesShrFracSum owns' L' (spSplit false t.R_reg w ty').2 fs ℓ₀ = 0 :=
                fun owns' L' ℓ₀ => sp_absEntriesShrFracSum_mem_zero_of_targets_zero owns' L' _ (t :: ts) (fs :: fss) ℓ₀ (hz owns' L' ℓ₀) t fs (.head _)
              have hz_tl : ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) ℓ₀,
                  ovsTargetsFracSum owns' L' (fun t' => (spSplit false t'.R_reg w ty').2) ts fss ℓ₀ = 0 := by
                intro owns' L' ℓ₀; have h0 := hz owns' L' ℓ₀
                simp only [ovsTargetsFracSum, List.zip_cons_cons, List.map_cons, List.sum_cons, hz_hd owns' L' ℓ₀, Rat.zero_add] at h0; exact h0
              rw [List.zip_cons_cons]; iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hh, Ht⟩
              icases (ih fss hl (fun g hg => hnp_f g (.tail _ hg)) hz_tl) $$ Ht with ⟨%fss', %⟨hl', hnp_tl', hz'⟩, Ht'⟩
              irevert Hh; simp only [spSplit, Bool.false_eq_true, ↓reduceIte]; iintro Hh
              cases hsp_w : splitPendingByTy t.R_reg w ty' with | mk wo ws =>
              by_cases hρ : t.R_reg.contains ρ' = true
              · iexists ([.none] :: fss'); isplitr
                · ipureintro; refine ⟨by simp [hl'], fun g hg => (List.mem_cons.mp hg).elim (fun heq f₀ hf₀ => by cases heq; cases List.mem_singleton.mp hf₀; intro h; cases h) (hnp_tl' g), fun owns' L' ℓ₀ => by
                    dsimp only [ovsTargetsFracSum, List.zip_cons_cons, spSplit]
                    simp only [List.map_cons, List.sum_cons]
                    rw [splitPendingByTy.eq_def]; dsimp only; rw [hsp_w]; dsimp only
                    simp only [hρ, ↓reduceIte, absEntriesShrFracSum_cons, absEntriesShrFracSum_nil, absEntryFracVal]
                    have h2 := hz' owns' L' ℓ₀; simp only [ovsTargetsFracSum, spSplit, Bool.false_eq_true, ↓reduceIte] at h2
                    rw [h2, Rat.zero_add, Rat.add_zero]⟩
                · simp only [List.zip_cons_cons]; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
                  isplitl []
                  · dsimp only [spSplit]; rw [splitPendingByTy.eq_def]; dsimp only; rw [hsp_w]; dsimp only; simp only [hρ, ↓reduceIte]
                    iapply (InterpAbsEntriesF_cons ..).mpr; isplitl []
                    · unfold InterpAbsEntryF; ipureintro; rfl
                    · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
                  · iexact Ht'
              · iexists (fs :: fss'); isplitr
                · ipureintro; refine ⟨by simp [hl'], fun g hg => (List.mem_cons.mp hg).elim (fun heq => by cases heq; exact hnp_f fs (.head _)) (hnp_tl' g), fun owns' L' ℓ₀ => by
                    dsimp only [ovsTargetsFracSum, List.zip_cons_cons, spSplit]
                    simp only [List.map_cons, List.sum_cons]
                    rw [splitPendingByTy.eq_def]; dsimp only; rw [hsp_w]; dsimp only
                    simp only [hρ, Bool.false_eq_true, ↓reduceIte]
                    have h1 := hz_hd owns' L' ℓ₀; simp only [spSplit, Bool.false_eq_true, ↓reduceIte, hsp_w] at h1
                    have h2 := hz' owns' L' ℓ₀; simp only [ovsTargetsFracSum, spSplit, Bool.false_eq_true, ↓reduceIte] at h2
                    rw [h1, h2, Rat.zero_add]⟩
                · simp only [List.zip_cons_cons]; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
                  isplitl [Hh]
                  · dsimp only [spSplit]; rw [splitPendingByTy.eq_def]; dsimp only; rw [hsp_w]; dsimp only; simp only [hρ, Bool.false_eq_true, ↓reduceIte]
                    iexact Hh
                  · iexact Ht'
          icases (hbuild targets fss_pipes hl_p hnp_p hsum_w0) $$ Hpipe with ⟨%fss', %⟨hl', hnp', hsum'⟩, Hpipes'⟩
          have hsp_out : (spSplit false (targets.flatMap SplitPendingTarget.R_reg) (.borrowMut ℓ w) (.ref ρ' ty' .Mut)).1 =
              (spSplit false (targets.flatMap SplitPendingTarget.R_reg) w ty').1 := by
            simp only [spSplit, Bool.false_eq_true, ↓reduceIte]; rw [splitPendingByTy]; simp only [hok.1.1, ↓reduceIte]
          iexists outerEs, fs_out, fss'
          isplitr
          · ipureintro; refine ⟨by rw [hsp_out]; exact hve, hl', hnp_o, hnp', fun owns' L' ℓ₀ => by
              have h0 := hsum owns' L' ℓ₀; have h1 := hsum_w0 owns' L' ℓ₀; have h2 := hsum' owns' L' ℓ₀
              rw [valShrFracSum.eq_def]; dsimp only; rw [h0, h1, h2]⟩
          isplitl [Hout]; · iexact Hout
          isplitl [Hpipes']; · iexact Hpipes'
          · conv => rhs; rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; simp only [↓reduceIte]; rw [← symValErasedComplBag]
            iexact Hc
    | _ => cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
  | .tuple vs, ty, F, hcan, hok, hOrig => by
    cases ty with
    | tuple ts =>
      cases hvs : vs with
      | nil =>
        subst hvs; cases ts with
        | nil =>
          have hemp_p := sp_bigSepL_targetsF_emp env L Γ Γ_symB S γt targets (fun t => (spSplit isDag t.R_reg (.tuple []) (.tuple [])).2)
            (fun t _ => by cases isDag <;> simp [spSplit, Bool.false_eq_true, ↓reduceIte, ovs_splitPendingByTy_tuple_unfold, ovs_splitPendingByTyDag_tuple_unfold]; all_goals (iapply (InterpAbsEntriesF_nil ..).mpr; itrivial))
          iintro _; icases hemp_p with ⟨%⟨hl, hnp, hsum⟩, Hts⟩; iexists [], [], _
          isplitr
          · ipureintro; refine ⟨by cases isDag <;> simp [spSplit, Bool.false_eq_true, ↓reduceIte, ovs_splitPendingByTy_tuple_unfold, ovs_splitPendingByTyDag_tuple_unfold, ovs_valToAbsEntries_tuple_eq]; all_goals rw [valListToAbsEntries?.eq_def], hl, (fun _ hm => by cases hm), hnp, fun owns' L' ℓ₀ => by
              rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def, absEntriesShrFracSum_nil, hsum owns' L' ℓ₀, Rat.add_zero]⟩
          isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
          isplitl [Hts]; · iexact Hts
          rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; dsimp only; rw [symValErasedComplBagListWith.eq_def]; itrivial
        | cons _ _ => cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
      | cons v vs' =>
        subst hvs; cases ts with
        | nil => cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
        | cons t ts' =>
          have hcan_split : v.canSplitPendingMut = true ∧ (SymVal.tuple vs').canSplitPendingMut = true := by
            rw [SymVal.canSplitPendingMut] at hcan; simp only [List.all_eq_true, List.mem_attach, true_implies] at hcan
            exact ⟨hcan ⟨v, .head _⟩, by rw [SymVal.canSplitPendingMut, List.all_eq_true]; rintro ⟨x, hx⟩ _; exact hcan ⟨x, .tail _ hx⟩⟩
          have hok_split : spArgOK isDag (targets.flatMap SplitPendingTarget.R_reg) v t = true ∧
              spArgOK isDag (targets.flatMap SplitPendingTarget.R_reg) (.tuple vs') (.tuple ts') = true := by
            cases isDag <;> simp only [spArgOK, Bool.false_eq_true, ↓reduceIte, splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.length_cons, Nat.succ.injEq, beq_iff_eq, List.all_eq_true] at hok ⊢ <;>
              exact ⟨hok.2 (⟨v, .head _⟩, t) (by rw [List.attach_cons, List.zip_cons_cons]; exact .head _),
                ⟨hok.1, fun ⟨⟨x, hx⟩, y⟩ hxy => hok.2 (⟨x, .tail _ hx⟩, y) (by rw [List.attach_cons, List.zip_cons_cons, List.zip_map_left]; exact .tail _ (List.mem_map.mpr ⟨(⟨x, hx⟩, y), hxy, rfl⟩))⟩⟩
          have hOrig_split : SymBOrigTyOk env.krate Γ_symB v t ∧ SymBOrigTyOk env.krate Γ_symB (.tuple vs') (.tuple ts') := by
            have hOrig' : SymBOrigTyOkList env.krate Γ_symB (v :: vs') (t :: ts') := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
            rw [SymBOrigTyOkList.eq_def] at hOrig'; exact ⟨hOrig'.1, by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig'.2⟩
          rw [SplitPendingValShrOnly.eq_def]; dsimp only [ovsStripPatterns]; rw [SplitPendingValShrOnlyList.eq_def]; iintro ⟨Hhd, Htl⟩
          ihave Hsh := sp_OwnValShrOnlyList_shift env.krate L Γ_symB S γt F 0 vs' ts' $$ Htl
          have htail_eq : SplitPendingValShrOnly env.krate L Γ_symB S γt (ovsShiftFrac 1 F) (.tuple vs') (.tuple ts') =
              SplitPendingValShrOnlyList env.krate L Γ_symB S γt (ovsShiftFrac 1 F) 0 vs' ts' := by rw [SplitPendingValShrOnly.eq_def]; rfl
          irevert Hsh; rw [← htail_eq]; iintro Hsh
          icases (sp_OwnValShrOnly_unified_coreF env L Γ Γ_symB S γt isDag targets hdisj hR_ne v t (F.atIdx 0) hcan_split.1 hok_split.1 hOrig_split.1) $$ Hhd with
            ⟨%es0, %fso0, %fss0, %⟨hve0, hl0, hnp_o0, hnp_p0, hsum0⟩, Hout0, Hpipe0, Hc0⟩
          icases (sp_OwnValShrOnly_unified_coreF env L Γ Γ_symB S γt isDag targets hdisj hR_ne (.tuple vs') (.tuple ts') (ovsShiftFrac 1 F) hcan_split.2 hok_split.2 hOrig_split.2) $$ Hsh with
            ⟨%es_tl, %fso_tl, %fss_tl, %⟨hve_tl, hl_tl, hnp_otl, hnp_ptl, hsum_tl⟩, Hout_tl, Hpipe_tl, Hc_tl⟩
          ihave %hlo0 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt es0 fso0 $$ Hout0
          icases (sp_bigSepL_targetsF_append env L Γ Γ_symB S γt
            (fun t' => (spSplit isDag t'.R_reg v t).2) (fun t' => (spSplit isDag t'.R_reg (.tuple vs') (.tuple ts')).2) targets fss0 fss_tl) $$ [Hpipe0 Hpipe_tl] with
            ⟨%⟨hl_app, hnp_app, hsum_app⟩, Hcomb⟩
          · isplitr
            · ipureintro; exact ⟨hl0, hl_tl, hnp_p0, hnp_ptl⟩
            · iframe Hpipe0 Hpipe_tl
          have htup_fst (R' : List RegionVar) : (spSplit isDag R' (.tuple (v :: vs')) (.tuple (t :: ts'))).1 =
              .tuple ((spSplit isDag R' v t).1 ::
                ((vs'.zip ts').map fun p => (spSplit isDag R' p.1 p.2).1)) := by
            cases isDag <;> simp [spSplit, Bool.false_eq_true, ↓reduceIte, ovs_splitPendingByTy_tuple_unfold, ovs_splitPendingByTyDag_tuple_unfold]
          have htup_eq (t' : SplitPendingTarget) :
              (spSplit isDag t'.R_reg v t).2 ++ (spSplit isDag t'.R_reg (.tuple vs') (.tuple ts')).2 =
              (spSplit isDag t'.R_reg (.tuple (v :: vs')) (.tuple (t :: ts'))).2 := by
            cases isDag <;> simp [spSplit, Bool.false_eq_true, ↓reduceIte, ovs_splitPendingByTy_tuple_unfold, ovs_splitPendingByTyDag_tuple_unfold]
          iexists (es0 ++ es_tl), (fso0 ++ fso_tl), (List.zipWith (· ++ ·) fss0 fss_tl)
          isplitr
          · ipureintro; refine ⟨?_, hl_app, fun f₀ hf₀ => (List.mem_append.mp hf₀).elim (hnp_o0 f₀) (hnp_otl f₀), hnp_app, fun owns' L' ℓ₀ => by
              rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; dsimp only
              simp only [absEntriesShrFracSum_append owns' L' es0 es_tl fso0 fso_tl ℓ₀ hlo0]
              have h_ov : ovsTargetsFracSum owns' L' (fun t' => (spSplit isDag t'.R_reg (.tuple (v :: vs')) (.tuple (t :: ts'))).2)
                  targets (List.zipWith (· ++ ·) fss0 fss_tl) ℓ₀ =
                  ovsTargetsFracSum owns' L' (fun t' => (spSplit isDag t'.R_reg v t).2 ++ (spSplit isDag t'.R_reg (.tuple vs') (.tuple ts')).2)
                  targets (List.zipWith (· ++ ·) fss0 fss_tl) ℓ₀ := by
                simp only [ovsTargetsFracSum, htup_eq]
              rw [h_ov, hsum_app owns' L' ℓ₀]
              have h1 := hsum0 owns' L' ℓ₀; have h2 := hsum_tl owns' L' ℓ₀
              rw [valShrFracSum.eq_def] at h2; dsimp only at h2; rw [← sp_valShrFracSumList_shift] at h2; rw [h1, h2]; grind⟩
            · rw [htup_fst, ovs_valToAbsEntries_tuple_eq, valListToAbsEntries?.eq_def]; simp only [hve0]
              cases isDag
              · simp only [spSplit, Bool.false_eq_true, ↓reduceIte, ovs_splitPendingByTy_tuple_unfold, ovs_valToAbsEntries_tuple_eq, List.map_map, Function.comp_def] at hve_tl ⊢
                rw [hve_tl]; rfl
              · simp only [spSplit, ↓reduceIte, ovs_splitPendingByTyDag_tuple_unfold, ovs_valToAbsEntries_tuple_eq, List.map_map, Function.comp_def] at hve_tl ⊢
                rw [hve_tl]; rfl
          isplitl [Hout0 Hout_tl]; · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt es0 es_tl fso0 fso_tl hlo0).mpr; iframe Hout0 Hout_tl
          isplitl [Hcomb]; · simp only [htup_eq]; iexact Hcomb
          · conv => rhs; rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; dsimp only; rw [symValErasedComplBagListWith.eq_def]; dsimp only
            have hct : symValErasedComplBag env.krate L S γt Γ_symB (.tuple vs') = symValErasedComplBagListWith true env.krate L S γt Γ_symB vs' := by
              rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]
            rw [← symValErasedComplBag, ← hct]; iframe Hc0 Hc_tl
    | _ => cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
  | .array elemTy vs, ty, F, hcan, hok, hOrig => by
    cases ty with
    | array ty' len =>
      cases hvs : vs with
      | nil =>
        subst hvs
        have hemp_p := sp_bigSepL_targetsF_emp env L Γ Γ_symB S γt targets (fun t => (spSplit isDag t.R_reg (.array elemTy []) (.array ty' len)).2)
          (fun t _ => by cases isDag <;> simp [spSplit, Bool.false_eq_true, ↓reduceIte, ovs_splitPendingByTy_array_unfold, ovs_splitPendingByTyDag_array_unfold]; all_goals (iapply (InterpAbsEntriesF_nil ..).mpr; itrivial))
        iintro _; icases hemp_p with ⟨%⟨hl, hnp, hsum⟩, Hts⟩; iexists [], [], _
        isplitr
        · ipureintro; refine ⟨by cases isDag <;> simp [spSplit, Bool.false_eq_true, ↓reduceIte, ovs_splitPendingByTy_array_unfold, ovs_splitPendingByTyDag_array_unfold, ovs_valToAbsEntries_array_eq]; all_goals rw [valListToAbsEntries?.eq_def], hl, (fun _ hm => by cases hm), hnp, fun owns' L' ℓ₀ => by
            rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def, absEntriesShrFracSum_nil, hsum owns' L' ℓ₀, Rat.add_zero]⟩
        isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        isplitl [Hts]; · iexact Hts
        rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; dsimp only; rw [symValErasedComplBagListWith.eq_def]; itrivial
      | cons v vs' =>
        subst hvs
        have hcan_split : v.canSplitPendingMut = true ∧ (SymVal.array elemTy vs').canSplitPendingMut = true := by
          rw [SymVal.canSplitPendingMut] at hcan; simp only [List.all_eq_true, List.mem_attach, true_implies] at hcan
          exact ⟨hcan ⟨v, .head _⟩, by rw [SymVal.canSplitPendingMut, List.all_eq_true]; rintro ⟨x, hx⟩ _; exact hcan ⟨x, .tail _ hx⟩⟩
        have hok_split : spArgOK isDag (targets.flatMap SplitPendingTarget.R_reg) v ty' = true ∧
            spArgOK isDag (targets.flatMap SplitPendingTarget.R_reg) (.array elemTy vs') (.array ty' vs'.length) = true := by
          cases isDag <;> simp only [spArgOK, Bool.false_eq_true, ↓reduceIte, splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach, true_implies] at hok ⊢ <;>
            exact ⟨hok.2 ⟨v, .head _⟩, trivial, fun ⟨x, hx⟩ => hok.2 ⟨x, .tail _ hx⟩⟩
        have hOrig_split : SymBOrigTyOk env.krate Γ_symB v ty' ∧ SymBOrigTyOk env.krate Γ_symB (.array elemTy vs') (.array ty' vs'.length) := by
          have hOrig' : SymBOrigTyOkList env.krate Γ_symB (v :: vs') (List.replicate (v :: vs').length ty') := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
          rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hOrig'; exact ⟨hOrig'.1, by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig'.2⟩
        rw [SplitPendingValShrOnly.eq_def]; dsimp only [ovsStripPatterns]; rw [List.length_cons, List.replicate_succ, SplitPendingValShrOnlyList.eq_def]; iintro ⟨Hhd, Htl⟩
        ihave Hsh := sp_OwnValShrOnlyList_shift env.krate L Γ_symB S γt F 0 vs' (List.replicate vs'.length ty') $$ Htl
        have htail_eq : SplitPendingValShrOnly env.krate L Γ_symB S γt (ovsShiftFrac 1 F) (.array elemTy vs') (.array ty' vs'.length) =
            SplitPendingValShrOnlyList env.krate L Γ_symB S γt (ovsShiftFrac 1 F) 0 vs' (List.replicate vs'.length ty') := by rw [SplitPendingValShrOnly.eq_def]; rfl
        irevert Hsh; rw [← htail_eq]; iintro Hsh
        icases (sp_OwnValShrOnly_unified_coreF env L Γ Γ_symB S γt isDag targets hdisj hR_ne v ty' (F.atIdx 0) hcan_split.1 hok_split.1 hOrig_split.1) $$ Hhd with
          ⟨%es0, %fso0, %fss0, %⟨hve0, hl0, hnp_o0, hnp_p0, hsum0⟩, Hout0, Hpipe0, Hc0⟩
        icases (sp_OwnValShrOnly_unified_coreF env L Γ Γ_symB S γt isDag targets hdisj hR_ne (.array elemTy vs') (.array ty' vs'.length) (ovsShiftFrac 1 F) hcan_split.2 hok_split.2 hOrig_split.2) $$ Hsh with
          ⟨%es_tl, %fso_tl, %fss_tl, %⟨hve_tl, hl_tl, hnp_otl, hnp_ptl, hsum_tl⟩, Hout_tl, Hpipe_tl, Hc_tl⟩
        ihave %hlo0 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt es0 fso0 $$ Hout0
        icases (sp_bigSepL_targetsF_append env L Γ Γ_symB S γt
          (fun t' => (spSplit isDag t'.R_reg v ty').2) (fun t' => (spSplit isDag t'.R_reg (.array elemTy vs') (.array ty' vs'.length)).2) targets fss0 fss_tl) $$ [Hpipe0 Hpipe_tl] with
          ⟨%⟨hl_app, hnp_app, hsum_app⟩, Hcomb⟩
        · isplitr
          · ipureintro; exact ⟨hl0, hl_tl, hnp_p0, hnp_ptl⟩
          · iframe Hpipe0 Hpipe_tl
        have harr_fst (R' : List RegionVar) : (spSplit isDag R' (.array elemTy (v :: vs')) (.array ty' len)).1 =
            .array elemTy ((spSplit isDag R' v ty').1 ::
              (vs'.map fun p => (spSplit isDag R' p ty').1)) := by
          cases isDag <;> simp [spSplit, Bool.false_eq_true, ↓reduceIte, ovs_splitPendingByTy_array_unfold, ovs_splitPendingByTyDag_array_unfold]
        have harr_eq (t' : SplitPendingTarget) :
            (spSplit isDag t'.R_reg v ty').2 ++ (spSplit isDag t'.R_reg (.array elemTy vs') (.array ty' vs'.length)).2 =
            (spSplit isDag t'.R_reg (.array elemTy (v :: vs')) (.array ty' len)).2 := by
          cases isDag <;> simp [spSplit, Bool.false_eq_true, ↓reduceIte, ovs_splitPendingByTy_array_unfold, ovs_splitPendingByTyDag_array_unfold]
        iexists (es0 ++ es_tl), (fso0 ++ fso_tl), (List.zipWith (· ++ ·) fss0 fss_tl)
        isplitr
        · ipureintro; refine ⟨?_, hl_app, fun f₀ hf₀ => (List.mem_append.mp hf₀).elim (hnp_o0 f₀) (hnp_otl f₀), hnp_app, fun owns' L' ℓ₀ => by
            rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; dsimp only
            simp only [absEntriesShrFracSum_append owns' L' es0 es_tl fso0 fso_tl ℓ₀ hlo0]
            have h_ov : ovsTargetsFracSum owns' L' (fun t' => (spSplit isDag t'.R_reg (.array elemTy (v :: vs')) (.array ty' len)).2)
                targets (List.zipWith (· ++ ·) fss0 fss_tl) ℓ₀ =
                ovsTargetsFracSum owns' L' (fun t' => (spSplit isDag t'.R_reg v ty').2 ++ (spSplit isDag t'.R_reg (.array elemTy vs') (.array ty' vs'.length)).2)
                targets (List.zipWith (· ++ ·) fss0 fss_tl) ℓ₀ := by
              simp only [ovsTargetsFracSum, harr_eq]
            rw [h_ov, hsum_app owns' L' ℓ₀]
            have h1 := hsum0 owns' L' ℓ₀; have h2 := hsum_tl owns' L' ℓ₀
            rw [valShrFracSum.eq_def] at h2; dsimp only at h2; rw [← sp_valShrFracSumList_shift] at h2; rw [h1, h2]; grind⟩
          · rw [harr_fst, ovs_valToAbsEntries_array_eq, valListToAbsEntries?.eq_def]; simp only [hve0]
            cases isDag
            · simp only [spSplit, Bool.false_eq_true, ↓reduceIte, ovs_splitPendingByTy_array_unfold, ovs_valToAbsEntries_array_eq, List.map_map, Function.comp_def] at hve_tl ⊢
              rw [hve_tl]; rfl
            · simp only [spSplit, ↓reduceIte, ovs_splitPendingByTyDag_array_unfold, ovs_valToAbsEntries_array_eq, List.map_map, Function.comp_def] at hve_tl ⊢
              rw [hve_tl]; rfl
        isplitl [Hout0 Hout_tl]; · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt es0 es_tl fso0 fso_tl hlo0).mpr; iframe Hout0 Hout_tl
        isplitl [Hcomb]; · simp only [harr_eq]; iexact Hcomb
        · conv => rhs; rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; dsimp only; rw [symValErasedComplBagListWith.eq_def]; dsimp only
          have hct : symValErasedComplBag env.krate L S γt Γ_symB (.array elemTy vs') = symValErasedComplBagListWith true env.krate L S γt Γ_symB vs' := by
            rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]
          rw [← symValErasedComplBag, ← hct]; iframe Hc0 Hc_tl
    | _ => cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
  | .slice elemTy vs, ty, F, hcan, hok, hOrig => by
    cases ty with
    | slice ty' =>
      cases hvs : vs with
      | nil =>
        subst hvs
        have hemp_p := sp_bigSepL_targetsF_emp env L Γ Γ_symB S γt targets (fun t => (spSplit isDag t.R_reg (.slice elemTy []) (.slice ty')).2)
          (fun t _ => by cases isDag <;> simp [spSplit, Bool.false_eq_true, ↓reduceIte, ovs_splitPendingByTy_slice_unfold, ovs_splitPendingByTyDag_slice_unfold]; all_goals (iapply (InterpAbsEntriesF_nil ..).mpr; itrivial))
        iintro _; icases hemp_p with ⟨%⟨hl, hnp, hsum⟩, Hts⟩; iexists [], [], _
        isplitr
        · ipureintro; refine ⟨by cases isDag <;> simp [spSplit, Bool.false_eq_true, ↓reduceIte, ovs_splitPendingByTy_slice_unfold, ovs_splitPendingByTyDag_slice_unfold, ovs_valToAbsEntries_slice_eq]; all_goals rw [valListToAbsEntries?.eq_def], hl, (fun _ hm => by cases hm), hnp, fun owns' L' ℓ₀ => by
            rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def, absEntriesShrFracSum_nil, hsum owns' L' ℓ₀, Rat.add_zero]⟩
        isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        isplitl [Hts]; · iexact Hts
        rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; dsimp only; rw [symValErasedComplBagListWith.eq_def]; itrivial
      | cons v vs' =>
        subst hvs
        have hcan_split : v.canSplitPendingMut = true ∧ (SymVal.slice elemTy vs').canSplitPendingMut = true := by
          rw [SymVal.canSplitPendingMut] at hcan; simp only [List.all_eq_true, List.mem_attach, true_implies] at hcan
          exact ⟨hcan ⟨v, .head _⟩, by rw [SymVal.canSplitPendingMut, List.all_eq_true]; rintro ⟨x, hx⟩ _; exact hcan ⟨x, .tail _ hx⟩⟩
        have hok_split : spArgOK isDag (targets.flatMap SplitPendingTarget.R_reg) v ty' = true ∧
            spArgOK isDag (targets.flatMap SplitPendingTarget.R_reg) (.slice elemTy vs') (.slice ty') = true := by
          cases isDag <;> simp only [spArgOK, Bool.false_eq_true, ↓reduceIte, splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true, List.mem_attach, true_implies] at hok ⊢ <;>
            exact ⟨hok ⟨v, .head _⟩, fun ⟨x, hx⟩ => hok ⟨x, .tail _ hx⟩⟩
        have hOrig_split : SymBOrigTyOk env.krate Γ_symB v ty' ∧ SymBOrigTyOk env.krate Γ_symB (.slice elemTy vs') (.slice ty') := by
          have hOrig' : SymBOrigTyOkList env.krate Γ_symB (v :: vs') (List.replicate (v :: vs').length ty') := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
          rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hOrig'; exact ⟨hOrig'.1, by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig'.2⟩
        rw [SplitPendingValShrOnly.eq_def]; dsimp only [ovsStripPatterns]; rw [List.length_cons, List.replicate_succ, SplitPendingValShrOnlyList.eq_def]; iintro ⟨Hhd, Htl⟩
        ihave Hsh := sp_OwnValShrOnlyList_shift env.krate L Γ_symB S γt F 0 vs' (List.replicate vs'.length ty') $$ Htl
        have htail_eq : SplitPendingValShrOnly env.krate L Γ_symB S γt (ovsShiftFrac 1 F) (.slice elemTy vs') (.slice ty') =
            SplitPendingValShrOnlyList env.krate L Γ_symB S γt (ovsShiftFrac 1 F) 0 vs' (List.replicate vs'.length ty') := by rw [SplitPendingValShrOnly.eq_def]; rfl
        irevert Hsh; rw [← htail_eq]; iintro Hsh
        icases (sp_OwnValShrOnly_unified_coreF env L Γ Γ_symB S γt isDag targets hdisj hR_ne v ty' (F.atIdx 0) hcan_split.1 hok_split.1 hOrig_split.1) $$ Hhd with
          ⟨%es0, %fso0, %fss0, %⟨hve0, hl0, hnp_o0, hnp_p0, hsum0⟩, Hout0, Hpipe0, Hc0⟩
        icases (sp_OwnValShrOnly_unified_coreF env L Γ Γ_symB S γt isDag targets hdisj hR_ne (.slice elemTy vs') (.slice ty') (ovsShiftFrac 1 F) hcan_split.2 hok_split.2 hOrig_split.2) $$ Hsh with
          ⟨%es_tl, %fso_tl, %fss_tl, %⟨hve_tl, hl_tl, hnp_otl, hnp_ptl, hsum_tl⟩, Hout_tl, Hpipe_tl, Hc_tl⟩
        ihave %hlo0 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt es0 fso0 $$ Hout0
        icases (sp_bigSepL_targetsF_append env L Γ Γ_symB S γt
          (fun t' => (spSplit isDag t'.R_reg v ty').2) (fun t' => (spSplit isDag t'.R_reg (.slice elemTy vs') (.slice ty')).2) targets fss0 fss_tl) $$ [Hpipe0 Hpipe_tl] with
          ⟨%⟨hl_app, hnp_app, hsum_app⟩, Hcomb⟩
        · isplitr
          · ipureintro; exact ⟨hl0, hl_tl, hnp_p0, hnp_ptl⟩
          · iframe Hpipe0 Hpipe_tl
        have hsl_fst (R' : List RegionVar) : (spSplit isDag R' (.slice elemTy (v :: vs')) (.slice ty')).1 =
            .slice elemTy ((spSplit isDag R' v ty').1 ::
              (vs'.map fun p => (spSplit isDag R' p ty').1)) := by
          cases isDag <;> simp [spSplit, Bool.false_eq_true, ↓reduceIte, ovs_splitPendingByTy_slice_unfold, ovs_splitPendingByTyDag_slice_unfold]
        have hsl_eq (t' : SplitPendingTarget) :
            (spSplit isDag t'.R_reg v ty').2 ++ (spSplit isDag t'.R_reg (.slice elemTy vs') (.slice ty')).2 =
            (spSplit isDag t'.R_reg (.slice elemTy (v :: vs')) (.slice ty')).2 := by
          cases isDag <;> simp [spSplit, Bool.false_eq_true, ↓reduceIte, ovs_splitPendingByTy_slice_unfold, ovs_splitPendingByTyDag_slice_unfold]
        iexists (es0 ++ es_tl), (fso0 ++ fso_tl), (List.zipWith (· ++ ·) fss0 fss_tl)
        isplitr
        · ipureintro; refine ⟨?_, hl_app, fun f₀ hf₀ => (List.mem_append.mp hf₀).elim (hnp_o0 f₀) (hnp_otl f₀), hnp_app, fun owns' L' ℓ₀ => by
            rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; dsimp only
            simp only [absEntriesShrFracSum_append owns' L' es0 es_tl fso0 fso_tl ℓ₀ hlo0]
            have h_ov : ovsTargetsFracSum owns' L' (fun t' => (spSplit isDag t'.R_reg (.slice elemTy (v :: vs')) (.slice ty')).2)
                targets (List.zipWith (· ++ ·) fss0 fss_tl) ℓ₀ =
                ovsTargetsFracSum owns' L' (fun t' => (spSplit isDag t'.R_reg v ty').2 ++ (spSplit isDag t'.R_reg (.slice elemTy vs') (.slice ty')).2)
                targets (List.zipWith (· ++ ·) fss0 fss_tl) ℓ₀ := by
              simp only [ovsTargetsFracSum, hsl_eq]
            rw [h_ov, hsum_app owns' L' ℓ₀]
            have h1 := hsum0 owns' L' ℓ₀; have h2 := hsum_tl owns' L' ℓ₀
            rw [valShrFracSum.eq_def] at h2; dsimp only at h2; rw [← sp_valShrFracSumList_shift] at h2; rw [h1, h2]; grind⟩
          · rw [hsl_fst, ovs_valToAbsEntries_slice_eq, valListToAbsEntries?.eq_def]; simp only [hve0]
            cases isDag
            · simp only [spSplit, Bool.false_eq_true, ↓reduceIte, ovs_splitPendingByTy_slice_unfold, ovs_valToAbsEntries_slice_eq, List.map_map, Function.comp_def] at hve_tl ⊢
              rw [hve_tl]; rfl
            · simp only [spSplit, ↓reduceIte, ovs_splitPendingByTyDag_slice_unfold, ovs_valToAbsEntries_slice_eq, List.map_map, Function.comp_def] at hve_tl ⊢
              rw [hve_tl]; rfl
        isplitl [Hout0 Hout_tl]; · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt es0 es_tl fso0 fso_tl hlo0).mpr; iframe Hout0 Hout_tl
        isplitl [Hcomb]; · simp only [hsl_eq]; iexact Hcomb
        · conv => rhs; rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; dsimp only; rw [symValErasedComplBagListWith.eq_def]; dsimp only
          have hct : symValErasedComplBag env.krate L S γt Γ_symB (.slice elemTy vs') = symValErasedComplBagListWith true env.krate L S γt Γ_symB vs' := by
            rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]
          rw [← symValErasedComplBag, ← hct]; iframe Hc0 Hc_tl
    | _ => cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
  | .boxDerefPtr _ _, _, _, _, hok, _ | .variant _ _ _ _, _, _, _, hok, _ => by
    cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
  | .bot _, _, _, hcan, _, _ | .loanShr _ _, _, _, hcan, _, _
  | .borrowRes _ _, _, _, hcan, _, _ | .ignored _, _, _, hcan, _, _ => by
    simp [SymVal.canSplitPendingMut] at hcan
  | .borrowFake _, ty, _, _, hok, _ => by
    cases ty <;> cases isDag <;> simp [spArgOK, splitPendingArgOK, splitPendingArgOKDag] at hok
termination_by v _ _ => sizeOf v
decreasing_by all_goals (try subst_vars); all_goals simp_wf; all_goals omega

theorem OwnValShrOnly_splitPendingByTy_absF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (R : List RegionVar) (v_inner : SymVal) (ty_in : SymTy) (outerEs : List AbsProjEntry)
    (hR_ne : .erased ∉ R) (hcan : v_inner.canSplitPendingMut = true)
    (hok : splitPendingArgOK R v_inner ty_in = true) (hOrig : SymBOrigTyOk env.krate Γ_symB v_inner ty_in)
    (hve : valToAbsEntries? (splitPendingByTy R v_inner ty_in).1 = some outerEs) :
    SplitPendingValShrOnly env.krate L Γ_symB S γt F v_inner ty_in ⊢@{IProp GF}
      ∃ (fs_out fs_pipe : List AbsEntryFrac),
        ⌜(∀ f₀ ∈ fs_out, f₀ ≠ .parked) ∧
          (∀ f₀ ∈ fs_pipe, f₀ ≠ .parked) ∧
          ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ₀ : LLBC.Loan),
          valShrFracSum owns' L' F ℓ₀ v_inner =
            absEntriesShrFracSum owns' L' outerEs fs_out ℓ₀ +
              absEntriesShrFracSum owns' L' (splitPendingByTy R v_inner ty_in).2 fs_pipe ℓ₀⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt outerEs fs_out ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (splitPendingByTy R v_inner ty_in).2 fs_pipe ∗
        symValErasedComplBag env.krate L S γt Γ_symB v_inner := by
  let t₀ : SplitPendingTarget := { pipeId := 0, R_reg := R }
  refine (sp_OwnValShrOnly_unified_coreF env L Γ Γ_symB S γt false [t₀]
    (by simp) (by simpa [t₀] using hR_ne) v_inner ty_in F hcan (by simpa [spArgOK, t₀] using hok) hOrig).trans ?_
  iintro ⟨%es', %fs_out, %fss_pipes, %⟨hve', hl_p, hnp_o, hnp_p, hsum⟩, Hout, Hpipes, Hc⟩
  cases fss_pipes with
  | nil => simp at hl_p
  | cons fs_pipe rest =>
    cases rest with
    | cons _ _ => simp at hl_p
    | nil =>
      simp only [spSplit, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, t₀] at hve' hsum
      rw [hve] at hve'; cases hve'
      irevert Hpipes; simp only [spSplit, Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons, List.zip_nil_left]; iintro ⟨Hpipe, _⟩
      iexists fs_out, fs_pipe
      isplitr; · ipureintro; refine ⟨hnp_o, hnp_p fs_pipe (.head _), fun owns' L' ℓ₀ => ?_⟩; simpa [ovsTargetsFracSum, spSplit, Rat.add_zero] using hsum owns' L' ℓ₀
      iframe Hout Hpipe Hc

theorem OwnValShrOnly_splitPendingByTyDag_multiF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (targets : List SplitPendingTarget) (v_inner : SymVal) (ty_in : SymTy) (outerEs : List AbsProjEntry)
    (hdisj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hR_ne : ∀ t ∈ targets, .erased ∉ t.R_reg) (hcan : v_inner.canSplitPendingMut = true)
    (hok : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
    (hOrig : SymBOrigTyOk env.krate Γ_symB v_inner ty_in)
    (hve : valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some outerEs) :
    SplitPendingValShrOnly env.krate L Γ_symB S γt F v_inner ty_in ⊢@{IProp GF}
      ∃ (fs_out : List AbsEntryFrac) (fss_pipes : List (List AbsEntryFrac)),
        ⌜fss_pipes.length = targets.length ∧
          (∀ f₀ ∈ fs_out, f₀ ≠ .parked) ∧
          (∀ fs ∈ fss_pipes, ∀ f₀ ∈ fs, f₀ ≠ .parked) ∧
          ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ₀ : LLBC.Loan),
            valShrFracSum owns' L' F ℓ₀ v_inner =
              absEntriesShrFracSum owns' L' outerEs fs_out ℓ₀ +
                ovsTargetsFracSum owns' L' (fun t => (splitPendingByTyDag t.R_reg v_inner ty_in).2)
                  targets fss_pipes ℓ₀⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt outerEs fs_out ∗
        ([∗list] p ∈ targets.zip fss_pipes,
          InterpAbsEntriesF env L Γ Γ_symB S γt (splitPendingByTyDag p.1.R_reg v_inner ty_in).2 p.2) ∗
        symValErasedComplBag env.krate L S γt Γ_symB v_inner := by
  refine (sp_OwnValShrOnly_unified_coreF env L Γ Γ_symB S γt true targets hdisj hR_ne v_inner ty_in F hcan hok hOrig).trans ?_
  iintro ⟨%es', %fs_out, %fss_pipes, %⟨hve', hl, hnp_o, hnp_p, hsum⟩, Hout, Hpipes, Hc⟩
  simp only [spSplit, ↓reduceIte] at hve' hsum; rw [hve] at hve'; cases hve'
  irevert Hpipes; simp only [spSplit, ↓reduceIte]; iintro Hpipes
  iexists fs_out, fss_pipes; isplitr; · ipureintro; exact ⟨hl, hnp_o, hnp_p, hsum⟩
  iframe Hout Hpipes Hc

end PureSplitPendingHelpers
end Aeneas.IrisWP
