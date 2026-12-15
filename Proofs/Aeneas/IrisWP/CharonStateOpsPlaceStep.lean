/-
  Phase-2 20-Conjunct `CharonStateInterp` Hole Re-Assembly, `SymEnvCoherence` Transport,
  Fuel-Indexed ITree Stepping, & Synchronous Lockstep `evalPlaceStepWP`
  (`Aeneas.IrisWP.CharonStateOpsPlaceStep`, Wave-3B `M57`/`M58`).

  Target module path: `Proofs.Aeneas.IrisWP.CharonStateOpsPlaceStep`
  Imports: `Proofs.Aeneas.IrisWP.CharonStateOpsPlaceCore`

  Upgrades `CharonStateOpsPlaceStep` to the canonical Phase-2 20-conjunct / 10-pure-header
  `CharonStateInterpBody` (`OwnStateLedgerCore_p2_stage.lean:2206–2249`), `CharonSimInvPending`
  (`PendingRuntimeMatch` coupled inside `∃ wit`), `extPinHook : CharonExtPinHook T GF sc`
  (`[P1-XMOD-1]`), and synchronous lockstep `EvalPlaceExprRange` / `LPlaceWP` (`[P1-B1]`,
  `[P1-SSB-2]`, zero persistent `□ LPlaceWP`):

  - **Section 1**:
      - `ExtTreeMap` permutation helpers, `NaPool`-based mask-disjointness extractors
        (`cspi_lplaceWP_extract_disjoint`, `cspi_lvalWP_extract_disjoint`), and `SymValHasLoanMutAt`
        extraction algebra.
      - Full **20-conjunct** `CharonStateInterpBody` re-assembly across no-loan/no-borrow writes
        to any `h : SymHole` (`.localHole x C` or Mode-B `.anonHole u C`), plus the
        `CharonStateInterp` local-hole specialization (`cspi_reassemble_stateInterp_localHole_noLB`).
      - `cspi_readTarget_loanShr_unique`, `cspi_symEnvCoherence_after_plain_write` (with
        `extShrLoans`), `cspi_symBLeafCoherent_after_plain_write`, and
        `cspi_localHole_write?_comm_pushPendingAnons`.
  - **Section 2**:
      - `.bot`-overwriting move/deinit simulation stepping (`cspi_move_noLB_body_lupd`,
        `cspi_move_noLB_simInv_lupd`, `cspi_move_noLB_simInvPending_lupd`).
      - Range-aware & interval-aware fuel-indexed mutual `EvalPlaceExprAtRange` / `usize`
        `EvalOperandAtRange` ITree stepping over `CharonSimInvPending` and `CharonSimInv`
        (`cspi_evalPlaceExprRange_interval_itree_lupd`,
        `cspi_evalPlaceExprRange_pending_itree_lupd`, `cspi_evalPlaceExpr_itree_lupd`).
  - **Section 3**: Silent kernel sanity canaries (`0` placeholders, `0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsPlaceCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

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
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: 20-Conjunct `CharonStateInterpBody` Hole Re-Assembly & `SymEnvCoherence` Transport -/

section HoleReassemblyAndCoherence

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- Helper predicate for `.loanShr ℓ sn` hosted inside a `SymVal` `w`. -/
def cspiHostedLoanShrInVal (w : SymVal) (ℓ : LLBC.Loan) : Prop :=
  ∃ (C₀ : SymValCtx) (sn : SymVal), C₀.extract? w = some (SymVal.loanShr ℓ sn)

private theorem cspi_hostedLoanShr_imp_hasLoans {w : SymVal} {ℓ : LLBC.Loan}
    (h : cspiHostedLoanShrInVal w ℓ) : w.hasLoans = true := by
  rcases h with ⟨C₀, sn, he⟩
  rw [SymValCtx.extract?_eq_some_iff] at he; subst he
  induction C₀ with
  | hole | loanShr _ _ _ => simp [SymValCtx.plug, SymVal.hasLoans]
  | box _ ih | borrowMut _ _ ih => simpa [SymValCtx.plug, SymVal.hasLoans] using ih
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    simp only [SymValCtx.plug, SymVal.hasLoans, List.any_eq_true, List.mem_attach,
      _root_.true_and, Subtype.exists]
    exact ⟨_, by simp, ih⟩

private theorem cspi_plug_noLB_containsLoan_eq {v_old v_new : SymVal}
    (hold : v_old.hasNoLoansOrBorrows = true) (hnew : v_new.hasNoLoansOrBorrows = true) :
    ∀ (C : SymValCtx) (ℓ : LLBC.Loan),
      (C.plug v_new).containsLoan ℓ = (C.plug v_old).containsLoan ℓ := by
  have hzero : ∀ (w : SymVal), w.hasLoans = false → w.hasBorrows = false →
      ∀ ℓ, w.containsLoan ℓ = false := by
    intro w; induction w using SymVal.ind with
    | loanMut _ _ | loanShr _ _ _ => intro hnl; simp [SymVal.hasLoans] at hnl
    | borrowMut _ _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ =>
      intro _ hnb; simp [SymVal.hasBorrows] at hnb
    | box _ ih =>
      intro hnl hnb ℓ
      simpa [SymVal.containsLoan] using ih (by simpa [SymVal.hasLoans] using hnl)
        (by simpa [SymVal.hasBorrows] using hnb) ℓ
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro hnl hnb ℓ
      simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies] at hnl
      simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hnb
      simp only [SymVal.containsLoan, List.any_eq_false, List.mem_attach, true_implies]
      intro ⟨f, hf⟩
      simp [ih f hf (Bool.eq_false_iff.mpr (hnl ⟨f, hf⟩)) (Bool.eq_false_iff.mpr (hnb ⟨f, hf⟩)) ℓ]
    | _ => intro _ _ _; simp [SymVal.containsLoan]
  simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at hold hnew
  intro C ℓ; induction C with
  | hole => simp [SymValCtx.plug, hzero v_new hnew.1 hnew.2 ℓ, hzero v_old hold.1 hold.2 ℓ]
  | box _ ih => simpa [SymValCtx.plug, SymVal.containsLoan] using ih
  | borrowMut _ _ ih | loanShr _ _ ih => simp [SymValCtx.plug, SymVal.containsLoan, ih]
  | tuple pre C' post ih | variant _ _ _ pre C' post ih
  | array _ pre C' post ih | slice _ pre C' post ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [SymValCtx.plug, SymVal.containsLoan, List.any_eq_true, List.mem_attach,
      _root_.true_and, Subtype.exists, List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨f, h1 | rfl | h2, hf⟩
      · exact ⟨f, Or.inl h1, hf⟩
      · exact ⟨C'.plug v_old, Or.inr (Or.inl rfl), ih ▸ hf⟩
      · exact ⟨f, Or.inr (Or.inr h2), hf⟩
    · rintro ⟨f, h1 | rfl | h2, hf⟩
      · exact ⟨f, Or.inl h1, hf⟩
      · exact ⟨C'.plug v_new, Or.inr (Or.inl rfl), ih.symm ▸ hf⟩
      · exact ⟨f, Or.inr (Or.inr h2), hf⟩

private theorem cspi_plug_list_preserves_loanShr_extract
    {v_src : SymVal} (v_dst : SymVal) {ℓ_root : LLBC.Loan} {snap : SymVal}
    {pre : List SymVal} {C_i : SymValCtx} {post : List SymVal}
    (ih : ∀ {C_e : SymValCtx}, C_e.extract? (C_i.plug v_src) = some (SymVal.loanShr ℓ_root snap) →
      ∃ C_e' : SymValCtx, C_e'.extract? (C_i.plug v_dst) = some (SymVal.loanShr ℓ_root snap))
    {p₀ q₀ : List SymVal} {C_sub : SymValCtx} {mid : SymVal}
    (hsp : matchListAround? p₀ (pre ++ C_i.plug v_src :: post) q₀ = some mid)
    (hex : C_sub.extract? mid = some (SymVal.loanShr ℓ_root snap)) :
    ∃ (p₁ q₁ : List SymVal) (C_sub' : SymValCtx) (mid' : SymVal),
      matchListAround? p₁ (pre ++ C_i.plug v_dst :: post) q₁ = some mid' ∧
      C_sub'.extract? mid' = some (SymVal.loanShr ℓ_root snap) := by
  have hfs_eq := matchListAround?_eq_some_iff.mp hsp
  by_cases hlt : p₀.length < pre.length
  · have hg := congrArg (·[p₀.length]?) hfs_eq
    rw [List.getElem?_append_left hlt, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, List.getElem?_eq_getElem hlt, Option.some.injEq] at hg
    have hpre_eq : pre = pre.take p₀.length ++ pre[p₀.length] :: pre.drop (p₀.length + 1) := by
      rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
    refine ⟨pre.take p₀.length, pre.drop (p₀.length + 1) ++ C_i.plug v_dst :: post, C_sub, mid, ?_, hex⟩
    have hsplit : pre ++ C_i.plug v_dst :: post =
        pre.take p₀.length ++ mid :: (pre.drop (p₀.length + 1) ++ C_i.plug v_dst :: post) := by
      conv => lhs; rw [hpre_eq]
      simp [hg, List.append_assoc]
    rw [hsplit, matchListAround?_plug]
  · by_cases heq_l : p₀.length = pre.length
    · obtain ⟨_, hcons⟩ := List.append_inj hfs_eq heq_l.symm
      injection hcons with hmid_eq _
      subst hmid_eq
      obtain ⟨C_b', h1⟩ := ih hex
      exact ⟨pre, post, C_b', C_i.plug v_dst, matchListAround?_plug _ _ _, h1⟩
    · have hgt : pre.length < p₀.length := by omega
      have hg := congrArg (·[p₀.length]?) hfs_eq
      rw [List.getElem?_append_right (Nat.le_of_lt hgt),
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hg
      obtain ⟨k, hk⟩ : ∃ k, p₀.length - pre.length = k + 1 := ⟨p₀.length - pre.length - 1, by omega⟩
      rw [hk, List.getElem?_cons_succ] at hg
      obtain ⟨hlt_post, hget_post⟩ := List.getElem?_eq_some_iff.mp hg
      have hpost_eq : post = post.take k ++ post[k] :: post.drop (k + 1) := by
        rw [← List.drop_eq_getElem_cons hlt_post, List.take_append_drop]
      refine ⟨pre ++ C_i.plug v_dst :: post.take k, post.drop (k + 1), C_sub, mid, ?_, hex⟩
      have hsplit : pre ++ C_i.plug v_dst :: post =
          (pre ++ C_i.plug v_dst :: post.take k) ++ mid :: post.drop (k + 1) := by
        conv => lhs; rw [hpost_eq]
        simp [hget_post, List.append_assoc]
      rw [hsplit, matchListAround?_plug]

private theorem cspi_plug_preserves_loanShr_extract {v_src : SymVal} (v_dst : SymVal)
    (hnl_src : v_src.hasLoans = false) (ℓ_root : LLBC.Loan) (snap : SymVal) :
    ∀ (C₀ : SymValCtx), C₀.insideLoanShr = false →
      ∀ {C_e : SymValCtx}, C_e.extract? (C₀.plug v_src) = some (SymVal.loanShr ℓ_root snap) →
        ∃ C_e' : SymValCtx, C_e'.extract? (C₀.plug v_dst) = some (SymVal.loanShr ℓ_root snap) := by
  intro C₀ hns₀; induction C₀ with
  | hole =>
    intro C_e he
    have h1 := cspi_hostedLoanShr_imp_hasLoans ⟨C_e, snap, he⟩
    dsimp only [SymValCtx.plug] at h1; rw [hnl_src] at h1; cases h1
  | loanShr _ _ _ => simp [SymValCtx.insideLoanShr] at hns₀
  | box C_i ih =>
    intro C_e he; cases C_e <;> simp [SymValCtx.plug, SymValCtx.extract?] at he
    obtain ⟨C_e', h1⟩ := ih (by simpa [SymValCtx.insideLoanShr] using hns₀) he
    exact ⟨.box C_e', by simp [SymValCtx.plug, SymValCtx.extract?, h1]⟩
  | borrowMut ℓ_m C_i ih =>
    intro C_e he; cases C_e <;> simp [SymValCtx.plug, SymValCtx.extract?] at he
    rename_i ℓ_e _
    rcases he with ⟨rfl, he⟩
    obtain ⟨C_e', h1⟩ := ih (by simpa [SymValCtx.insideLoanShr] using hns₀) he
    exact ⟨.borrowMut ℓ_e C_e', by simp [SymValCtx.plug, SymValCtx.extract?, h1]⟩
  | tuple pre C_i post ih =>
    intro C_e he; cases C_e <;> simp [SymValCtx.plug, SymValCtx.extract?, Option.bind_eq_some_iff] at he
    rcases he with ⟨mid, hsp, hex⟩
    obtain ⟨p₁, q₁, C_sub', _, hsp', hex'⟩ :=
      cspi_plug_list_preserves_loanShr_extract v_dst (ih (by simpa [SymValCtx.insideLoanShr] using hns₀)) hsp hex
    exact ⟨.tuple p₁ C_sub' q₁, by simp [SymValCtx.plug, SymValCtx.extract?, hsp', hex']⟩
  | variant tyId vid disc pre C_i post ih =>
    intro C_e he; cases C_e <;> simp [SymValCtx.plug, SymValCtx.extract?, Option.bind_eq_some_iff] at he
    rename_i tyId' vid' disc' _ _ _
    rcases he with ⟨⟨⟨rfl, rfl⟩, rfl⟩, mid, hsp, hex⟩
    obtain ⟨p₁, q₁, C_sub', _, hsp', hex'⟩ :=
      cspi_plug_list_preserves_loanShr_extract v_dst (ih (by simpa [SymValCtx.insideLoanShr] using hns₀)) hsp hex
    exact ⟨.variant tyId' vid' disc' p₁ C_sub' q₁, by simp [SymValCtx.plug, SymValCtx.extract?, hsp', hex']⟩
  | array elemTy pre C_i post ih =>
    intro C_e he; cases C_e <;> simp [SymValCtx.plug, SymValCtx.extract?, Option.bind_eq_some_iff] at he
    rename_i elemTy' _ _ _
    rcases he with ⟨rfl, mid, hsp, hex⟩
    obtain ⟨p₁, q₁, C_sub', _, hsp', hex'⟩ :=
      cspi_plug_list_preserves_loanShr_extract v_dst (ih (by simpa [SymValCtx.insideLoanShr] using hns₀)) hsp hex
    exact ⟨.array elemTy' p₁ C_sub' q₁, by simp [SymValCtx.plug, SymValCtx.extract?, hsp', hex']⟩
  | slice elemTy pre C_i post ih =>
    intro C_e he; cases C_e <;> simp [SymValCtx.plug, SymValCtx.extract?, Option.bind_eq_some_iff] at he
    rename_i elemTy' _ _ _
    rcases he with ⟨rfl, mid, hsp, hex⟩
    obtain ⟨p₁, q₁, C_sub', _, hsp', hex'⟩ :=
      cspi_plug_list_preserves_loanShr_extract v_dst (ih (by simpa [SymValCtx.insideLoanShr] using hns₀)) hsp hex
    exact ⟨.slice elemTy' p₁ C_sub' q₁, by simp [SymValCtx.plug, SymValCtx.extract?, hsp', hex']⟩

private theorem cspi_valShrResFracSum_congr_F
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) :
    ∀ (w : SymVal) {F₁ F₂ : BorShrFracMap},
      (∀ p ℓ, F₁.get? p ℓ = F₂.get? p ℓ) →
      valShrFracSum ownsSnap L F₁ ℓ_p w = valShrFracSum ownsSnap L F₂ ℓ_p w ∧
      valResFracSum ownsSnap L F₁ ℓ_p w = valResFracSum ownsSnap L F₂ ℓ_p w := by
  intro w; induction w using SymVal.ind with
  | borrowShr ℓ _ =>
    intro F₁ F₂ hF
    exact ⟨by rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [hF [] ℓ],
      by rw [valResFracSum.eq_def, valResFracSum.eq_def]⟩
  | borrowRes ℓ _ =>
    intro F₁ F₂ hF
    exact ⟨by rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only; simp only [hF [] ℓ],
      by rw [valResFracSum.eq_def, valResFracSum.eq_def]; simp only [hF [] ℓ]⟩
  | loanShr ℓ snap ih =>
    intro F₁ F₂ hF
    have hi := ih (F₁ := F₁.atInner) (F₂ := F₂.atInner) (fun p ℓ' => hF (0 :: p) ℓ')
    exact ⟨by rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [hi.1],
      by rw [valResFracSum.eq_def, valResFracSum.eq_def]; simp only [hi.2]⟩
  | box inner ih | borrowMut _ inner ih =>
    intro F₁ F₂ hF
    have hi := ih (F₁ := F₁.atInner) (F₂ := F₂.atInner) (fun p ℓ' => hF (0 :: p) ℓ')
    exact ⟨by rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; exact hi.1,
      by rw [valResFracSum.eq_def, valResFracSum.eq_def]; exact hi.2⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro F₁ F₂ hF
    have hl : ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, ∀ {G₁ G₂ : BorShrFracMap}, (∀ p ℓ, G₁.get? p ℓ = G₂.get? p ℓ) →
          valShrFracSum ownsSnap L G₁ ℓ_p g = valShrFracSum ownsSnap L G₂ ℓ_p g ∧
          valResFracSum ownsSnap L G₁ ℓ_p g = valResFracSum ownsSnap L G₂ ℓ_p g) →
        valShrFracSumList ownsSnap L F₁ ℓ_p k gs = valShrFracSumList ownsSnap L F₂ ℓ_p k gs ∧
        valResFracSumList ownsSnap L F₁ ℓ_p k gs = valResFracSumList ownsSnap L F₂ ℓ_p k gs := by
      intro k gs; induction gs generalizing k with
      | nil =>
        intro _; exact ⟨by rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def],
          by rw [valResFracSumList.eq_def, valResFracSumList.eq_def]⟩
      | cons g gs' ihg =>
        intro hg
        have h1 := hg g (.head _) (G₁ := F₁.atIdx k) (G₂ := F₂.atIdx k) (fun p ℓ' => hF (k :: p) ℓ')
        have h2 := ihg (k + 1) (fun z hz => hg z (.tail _ hz))
        exact ⟨by rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only; rw [h1.1, h2.1],
          by rw [valResFracSumList.eq_def, valResFracSumList.eq_def]; dsimp only; rw [h1.2, h2.2]⟩
    have h0 := hl 0 fs (fun g hg => ih g hg)
    exact ⟨by rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; exact h0.1,
      by rw [valResFracSum.eq_def, valResFracSum.eq_def]; exact h0.2⟩
  | _ =>
    intro F₁ F₂ _
    exact ⟨by rw [valShrFracSum.eq_def, valShrFracSum.eq_def],
      by rw [valResFracSum.eq_def, valResFracSum.eq_def]⟩

/-- Pure occurrence & fraction invariance when overwriting `SymHole.localHole x C`
    (`C.insideLoanShr = false`) from `v_old` (`v_old.hasNoLoansOrBorrows = true`) to `v_new`
    (`v_new.hasNoLoansOrBorrows = true`, `v_new.hasNoSymB = true`) with `F_sub' = .empty`. -/
theorem cspi_plug_noLB_shr_invariance
    {ownsSnap : LLBC.Loan → Bool} {L : LLBC.Loan → LLBC.Loan} {Γ_symB : SymBValEnv}
    (C : SymValCtx) (F : BorShrFracMap) {v_old v_new : SymVal}
    (hns : C.insideLoanShr = false)
    (hold : v_old.hasNoLoansOrBorrows = true)
    (holdSymB : v_old.hasNoSymB = true)
    (hnew : v_new.hasNoLoansOrBorrows = true)
    (hnewSymB : v_new.hasNoSymB = true) :
    (∀ ℓ_phys,
      valShrFracSum ownsSnap L (F.plugCtx C BorShrFracMap.empty) ℓ_phys (C.plug v_new) =
        valShrFracSum ownsSnap L F ℓ_phys (C.plug v_old) ∧
      valResFracSum ownsSnap L (F.plugCtx C BorShrFracMap.empty) ℓ_phys (C.plug v_new) =
        valResFracSum ownsSnap L F ℓ_phys (C.plug v_old) ∧
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (C.plug v_new) =
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (C.plug v_old)) ∧
    (∀ ℓ, (C.plug v_new).containsLoanShr ℓ = (C.plug v_old).containsLoanShr ℓ ∧
      (C.plug v_new).containsBorrowShrRes ℓ = (C.plug v_old).containsBorrowShrRes ℓ ∧
      (symValContainsBorrowShrLeaf ℓ (C.plug v_new) ↔ symValContainsBorrowShrLeaf ℓ (C.plug v_old))) ∧
    (∀ σ, (C.plug v_new).containsSymB σ = (C.plug v_old).containsSymB σ) ∧
    (∀ ℓ ty_m, SymValHasLoanMutAt ℓ ty_m (C.plug v_new) ↔ SymValHasLoanMutAt ℓ ty_m (C.plug v_old)) ∧
    (∀ ℓ, cspiHostedLoanShrInVal (C.plug v_new) ℓ ↔ cspiHostedLoanShrInVal (C.plug v_old) ℓ) := by
  have hleaf_zero : ∀ (w : SymVal),
      w.hasLoans = false → w.hasBorrows = false → w.hasNoSymB = true →
      ∀ (F_w : BorShrFracMap),
      (∀ ℓ_p, valShrFracSum ownsSnap L F_w ℓ_p w = 0 ∧
        valResFracSum ownsSnap L F_w ℓ_p w = 0 ∧
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_p w = 0) ∧
      (∀ ℓ, w.containsLoanShr ℓ = false ∧ w.containsBorrowShrRes ℓ = false ∧
        ¬ symValContainsBorrowShrLeaf ℓ w) ∧
      (∀ σ, w.containsSymB σ = false) ∧
      (∀ ℓ ty_m, ¬ SymValHasLoanMutAt ℓ ty_m w) ∧
      (∀ ℓ, ¬ cspiHostedLoanShrInVal w ℓ) := by
    intro w; induction w using SymVal.ind with
    | loanMut _ _ | loanShr _ _ _ => intro hnl; simp [SymVal.hasLoans] at hnl
    | borrowMut _ _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ =>
      intro _ hnb; simp [SymVal.hasBorrows] at hnb
    | symB _ _ => intro _ _ hsb; simp [SymVal.hasNoSymB] at hsb
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ =>
      intro hnl _ _ F_w
      refine ⟨fun _ => ⟨by rw [valShrFracSum.eq_def], by rw [valResFracSum.eq_def], by rw [valSymBShrFracSum.eq_def]⟩,
        fun _ => ⟨by simp [SymVal.containsLoanShr], by simp [SymVal.containsBorrowShrRes], fun hc => by cases hc⟩,
        fun _ => by simp [SymVal.containsSymB],
        (fun _ _ hc => by cases hc),
        fun _ hc => by rw [cspi_hostedLoanShr_imp_hasLoans hc] at hnl; cases hnl⟩
    | box inner ih =>
      intro hnl hnb hsb F_w
      have hi := ih (by simpa [SymVal.hasLoans] using hnl)
        (by simpa [SymVal.hasBorrows] using hnb) (by simpa [SymVal.hasNoSymB] using hsb) F_w.atInner
      refine ⟨fun ℓ_p => ⟨by rw [valShrFracSum.eq_def]; exact (hi.1 ℓ_p).1,
          by rw [valResFracSum.eq_def]; exact (hi.1 ℓ_p).2.1,
          by rw [valSymBShrFracSum.eq_def]; exact (hi.1 ℓ_p).2.2⟩,
        fun ℓ => ⟨by simpa [SymVal.containsLoanShr] using (hi.2.1 ℓ).1,
          by simpa [SymVal.containsBorrowShrRes] using (hi.2.1 ℓ).2.1,
          fun hc => by cases hc with | box h1 => exact (hi.2.1 ℓ).2.2 h1⟩,
        fun σ => by simpa [SymVal.containsSymB] using hi.2.2.1 σ,
        fun ℓ ty_m hc => by cases hc with | box h1 => exact hi.2.2.2.1 ℓ ty_m h1,
        fun _ hc => by rw [cspi_hostedLoanShr_imp_hasLoans hc] at hnl; cases hnl⟩
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro hnl hnb hsb F_w
      have hfs_nl : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
        simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies] at hnl
        exact Bool.eq_false_iff.mpr (hnl ⟨f, hf⟩)
      have hfs_nb : ∀ f ∈ fs, f.hasBorrows = false := fun f hf => by
        simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hnb
        exact Bool.eq_false_iff.mpr (hnb ⟨f, hf⟩)
      have hfs_sb : ∀ f ∈ fs, f.hasNoSymB = true := fun f hf => by
        simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies,
          Bool.not_eq_false] at hsb
        exact hsb ⟨f, hf⟩
      have hl_sum : ∀ (k : Nat) (gs : List SymVal),
          (∀ g ∈ gs, ∀ Fg ℓ_p, valShrFracSum ownsSnap L Fg ℓ_p g = 0 ∧
            valResFracSum ownsSnap L Fg ℓ_p g = 0 ∧
            valSymBShrFracSum ownsSnap Γ_symB L ℓ_p g = 0) →
          ∀ ℓ_p, valShrFracSumList ownsSnap L F_w ℓ_p k gs = 0 ∧
            valResFracSumList ownsSnap L F_w ℓ_p k gs = 0 ∧
            valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p gs = 0 := by
        intro k gs; induction gs generalizing k with
        | nil =>
          intro _ _; exact ⟨by rw [valShrFracSumList.eq_def], by rw [valResFracSumList.eq_def],
            by rw [valSymBShrFracSumList.eq_def]⟩
        | cons g gs' ihg =>
          intro hg ℓ_p
          have h1 := hg g (.head _) (F_w.atIdx k) ℓ_p
          have h2 := ihg (k + 1) (fun z hz => hg z (.tail _ hz)) ℓ_p
          exact ⟨by rw [valShrFracSumList.eq_def]; dsimp only; rw [h1.1, h2.1, Rat.add_zero],
            by rw [valResFracSumList.eq_def]; dsimp only; rw [h1.2.1, h2.2.1, Rat.add_zero],
            by rw [valSymBShrFracSumList.eq_def]; dsimp only; rw [h1.2.2, h2.2.2, Rat.add_zero]⟩
      have hsums := hl_sum 0 fs (fun g hg Fg ℓ_p => (ih g hg (hfs_nl g hg) (hfs_nb g hg) (hfs_sb g hg) Fg).1 ℓ_p)
      refine ⟨fun ℓ_p => ⟨by rw [valShrFracSum.eq_def]; exact (hsums ℓ_p).1,
          by rw [valResFracSum.eq_def]; exact (hsums ℓ_p).2.1,
          by rw [valSymBShrFracSum.eq_def]; exact (hsums ℓ_p).2.2⟩,
        fun ℓ => ⟨by
            simp only [SymVal.containsLoanShr, List.any_eq_false, List.mem_attach, true_implies]
            intro ⟨f, hf⟩; simp [(ih f hf (hfs_nl f hf) (hfs_nb f hf) (hfs_sb f hf) BorShrFracMap.empty).2.1 ℓ],
          by
            simp only [SymVal.containsBorrowShrRes, List.any_eq_false, List.mem_attach, true_implies]
            intro ⟨f, hf⟩; simp [(ih f hf (hfs_nl f hf) (hfs_nb f hf) (hfs_sb f hf) BorShrFracMap.empty).2.1 ℓ],
          fun hc => by
            cases hc; rename_i h1 hm
            exact ((ih _ hm (hfs_nl _ hm) (hfs_nb _ hm) (hfs_sb _ hm) BorShrFracMap.empty).2.1 ℓ).2.2 h1⟩,
        fun σ => by
          simp only [SymVal.containsSymB, List.any_eq_false, List.mem_attach, true_implies]
          intro ⟨f, hf⟩; simp [(ih f hf (hfs_nl f hf) (hfs_nb f hf) (hfs_sb f hf) BorShrFracMap.empty).2.2.1 σ],
        fun ℓ ty_m hc => by
          cases hc; rename_i h1 hm
          exact (ih _ hm (hfs_nl _ hm) (hfs_nb _ hm) (hfs_sb _ hm) BorShrFracMap.empty).2.2.2.1 ℓ ty_m h1,
        fun _ hc => by rw [cspi_hostedLoanShr_imp_hasLoans hc] at hnl; cases hnl⟩
  have hold' : v_old.hasLoans = false ∧ v_old.hasBorrows = false := by
    simpa [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] using hold
  have hnew' : v_new.hasLoans = false ∧ v_new.hasBorrows = false := by
    simpa [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] using hnew
  have ho := hleaf_zero v_old hold'.1 hold'.2 holdSymB
  have hn := hleaf_zero v_new hnew'.1 hnew'.2 hnewSymB BorShrFracMap.empty
  have hmain :
      (∀ ℓ_phys,
        valShrFracSum ownsSnap L (F.plugCtx C BorShrFracMap.empty) ℓ_phys (C.plug v_new) =
          valShrFracSum ownsSnap L F ℓ_phys (C.plug v_old) ∧
        valResFracSum ownsSnap L (F.plugCtx C BorShrFracMap.empty) ℓ_phys (C.plug v_new) =
          valResFracSum ownsSnap L F ℓ_phys (C.plug v_old) ∧
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (C.plug v_new) =
          valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (C.plug v_old)) ∧
      (∀ ℓ, (C.plug v_new).containsLoanShr ℓ = (C.plug v_old).containsLoanShr ℓ ∧
        (C.plug v_new).containsBorrowShrRes ℓ = (C.plug v_old).containsBorrowShrRes ℓ ∧
        (symValContainsBorrowShrLeaf ℓ (C.plug v_new) ↔ symValContainsBorrowShrLeaf ℓ (C.plug v_old))) ∧
      (∀ σ, (C.plug v_new).containsSymB σ = (C.plug v_old).containsSymB σ) ∧
      (∀ ℓ ty_m, SymValHasLoanMutAt ℓ ty_m (C.plug v_new) ↔ SymValHasLoanMutAt ℓ ty_m (C.plug v_old)) := by
    induction C generalizing F with
    | hole =>
      have hoF := ho F
      have hplugF : F.plugCtx .hole BorShrFracMap.empty = BorShrFracMap.empty := rfl
      refine ⟨fun ℓ_p => ⟨by dsimp [SymValCtx.plug]; rw [hplugF, (hn.1 ℓ_p).1, (hoF.1 ℓ_p).1],
          by dsimp [SymValCtx.plug]; rw [hplugF, (hn.1 ℓ_p).2.1, (hoF.1 ℓ_p).2.1],
          by dsimp [SymValCtx.plug]; rw [(hn.1 ℓ_p).2.2, (hoF.1 ℓ_p).2.2]⟩,
        fun ℓ => ⟨by dsimp [SymValCtx.plug]; rw [(hn.2.1 ℓ).1, (hoF.2.1 ℓ).1],
          by dsimp [SymValCtx.plug]; rw [(hn.2.1 ℓ).2.1, (hoF.2.1 ℓ).2.1],
          ⟨fun h => False.elim ((hn.2.1 ℓ).2.2 h), fun h => False.elim ((hoF.2.1 ℓ).2.2 h)⟩⟩,
        fun σ => by dsimp [SymValCtx.plug]; rw [hn.2.2.1 σ, hoF.2.2.1 σ],
        fun ℓ ty_m => ⟨fun h => False.elim (hn.2.2.2.1 ℓ ty_m h), fun h => False.elim (hoF.2.2.2.1 ℓ ty_m h)⟩⟩
    | loanShr _ _ _ => simp [SymValCtx.insideLoanShr] at hns
    | box C' ih | borrowMut _ C' ih =>
      have hsub := ih F.atInner (by simpa [SymValCtx.insideLoanShr] using hns)
      have hplF : ∀ G : BorShrFracMap, (G.plugPath (0 :: symValCtxPath C') BorShrFracMap.empty).atInner =
          G.atInner.plugCtx C' BorShrFracMap.empty :=
        fun G => BorShrFracMap.plugPath_atIdx_eq_plugCtx 0 C' G BorShrFracMap.empty
      refine ⟨fun ℓ_p => ⟨by simp only [SymValCtx.plug]; rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simpa [BorShrFracMap.plugCtx, symValCtxPath, hplF F] using (hsub.1 ℓ_p).1,
          by simp only [SymValCtx.plug]; rw [valResFracSum.eq_def, valResFracSum.eq_def]; simpa [BorShrFracMap.plugCtx, symValCtxPath, hplF F] using (hsub.1 ℓ_p).2.1,
          by simp only [SymValCtx.plug]; rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; exact (hsub.1 ℓ_p).2.2⟩,
        fun ℓ => ⟨by simpa [SymValCtx.plug, SymVal.containsLoanShr] using (hsub.2.1 ℓ).1,
          by simpa [SymValCtx.plug, SymVal.containsBorrowShrRes] using (hsub.2.1 ℓ).2.1,
          by
            constructor <;> intro hc
            · cases hc; rename_i h1
              first | exact .box (((hsub.2.1 ℓ).2.2).mp h1)
                    | exact .borrowMut (((hsub.2.1 ℓ).2.2).mp h1)
            · cases hc; rename_i h1
              first | exact .box (((hsub.2.1 ℓ).2.2).mpr h1)
                    | exact .borrowMut (((hsub.2.1 ℓ).2.2).mpr h1)⟩,
        fun σ => by simpa [SymValCtx.plug, SymVal.containsSymB] using hsub.2.2.1 σ,
        fun ℓ ty_m => by
          constructor <;> intro hc
          · cases hc; rename_i h1
            first | exact .box ((hsub.2.2.2 ℓ ty_m).mp h1)
                  | exact .borrowMut ((hsub.2.2.2 ℓ ty_m).mp h1)
          · cases hc; rename_i h1
            first | exact .box ((hsub.2.2.2 ℓ ty_m).mpr h1)
                  | exact .borrowMut ((hsub.2.2.2 ℓ ty_m).mpr h1)⟩
    | tuple pre C' post ih | variant _ _ _ pre C' post ih | array _ pre C' post ih | slice _ pre C' post ih =>
      have hsub := ih (F.atIdx pre.length) (by simpa [SymValCtx.insideLoanShr] using hns)
      have hwalk : ∀ (m : Nat) (ps : List SymVal), m + ps.length = pre.length →
          ∀ ℓ_p,
            valShrFracSumList ownsSnap L (F.plugPath (pre.length :: symValCtxPath C') BorShrFracMap.empty) ℓ_p m (ps ++ C'.plug v_new :: post) =
              valShrFracSumList ownsSnap L F ℓ_p m (ps ++ C'.plug v_old :: post) ∧
            valResFracSumList ownsSnap L (F.plugPath (pre.length :: symValCtxPath C') BorShrFracMap.empty) ℓ_p m (ps ++ C'.plug v_new :: post) =
              valResFracSumList ownsSnap L F ℓ_p m (ps ++ C'.plug v_old :: post) ∧
            valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p (ps ++ C'.plug v_new :: post) =
              valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p (ps ++ C'.plug v_old :: post) := by
        intro m ps hm ℓ_p; induction ps generalizing m with
        | nil =>
          simp only [List.length_nil, Nat.add_zero] at hm; subst hm
          have hplm := BorShrFracMap.plugPath_atIdx_eq_plugCtx pre.length C' F BorShrFracMap.empty
          have htail : ∀ (j : Nat) (qs : List SymVal), pre.length < j →
              valShrFracSumList ownsSnap L (F.plugPath (pre.length :: symValCtxPath C') BorShrFracMap.empty) ℓ_p j qs =
                valShrFracSumList ownsSnap L F ℓ_p j qs ∧
              valResFracSumList ownsSnap L (F.plugPath (pre.length :: symValCtxPath C') BorShrFracMap.empty) ℓ_p j qs =
                valResFracSumList ownsSnap L F ℓ_p j qs := by
            intro j qs hj; induction qs generalizing j with
            | nil => exact ⟨by rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def], by rw [valResFracSumList.eq_def, valResFracSumList.eq_def]⟩
            | cons q qs' ihq =>
              have ht := ihq (j + 1) (by omega)
              have hF_ne := fun p ℓ => BorShrFracMap.plugPath_cons_atIdx_ne (by omega : j ≠ pre.length) (symValCtxPath C') F BorShrFracMap.empty p ℓ
              have hcg := cspi_valShrResFracSum_congr_F ownsSnap L ℓ_p q hF_ne
              exact ⟨by rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only; rw [hcg.1, ht.1],
                by rw [valResFracSumList.eq_def, valResFracSumList.eq_def]; dsimp only; rw [hcg.2, ht.2]⟩
          have ht0 := htail (pre.length + 1) post (by omega)
          refine ⟨by simp only [List.nil_append]; rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only; rw [hplm, (hsub.1 ℓ_p).1, ht0.1],
            by simp only [List.nil_append]; rw [valResFracSumList.eq_def, valResFracSumList.eq_def]; dsimp only; rw [hplm, (hsub.1 ℓ_p).2.1, ht0.2],
            by simp only [List.nil_append]; rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only; rw [(hsub.1 ℓ_p).2.2]⟩
        | cons q qs' ihq =>
          simp only [List.cons_append, List.length_cons] at hm ⊢
          have ht := ihq (m + 1) (by omega)
          have hF_ne := fun p ℓ => BorShrFracMap.plugPath_cons_atIdx_ne (by omega : m ≠ pre.length) (symValCtxPath C') F BorShrFracMap.empty p ℓ
          have hcg := cspi_valShrResFracSum_congr_F ownsSnap L ℓ_p q hF_ne
          exact ⟨by rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only; rw [hcg.1, ht.1],
            by rw [valResFracSumList.eq_def, valResFracSumList.eq_def]; dsimp only; rw [hcg.2, ht.2.1],
            by rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only; rw [ht.2.2]⟩
      have hw0 := hwalk 0 pre (by simp)
      have hlist_any_eq : ∀ (P : SymVal → Bool),
          P (C'.plug v_new) = P (C'.plug v_old) →
          ((pre ++ C'.plug v_new :: post).attach.any fun x => P x.1) =
            ((pre ++ C'.plug v_old :: post).attach.any fun x => P x.1) := by
        intro P hP; apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_append, List.mem_cons]
        constructor
        · rintro ⟨f, hf1 | rfl | hf2, hfP⟩
          · exact ⟨f, Or.inl hf1, hfP⟩
          · exact ⟨C'.plug v_old, Or.inr (Or.inl rfl), by rw [← hP]; exact hfP⟩
          · exact ⟨f, Or.inr (Or.inr hf2), hfP⟩
        · rintro ⟨f, hf1 | rfl | hf2, hfP⟩
          · exact ⟨f, Or.inl hf1, hfP⟩
          · exact ⟨C'.plug v_new, Or.inr (Or.inl rfl), by rw [hP]; exact hfP⟩
          · exact ⟨f, Or.inr (Or.inr hf2), hfP⟩
      refine ⟨fun ℓ_p => ⟨by simp only [SymValCtx.plug]; rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; exact (hw0 ℓ_p).1,
          by simp only [SymValCtx.plug]; rw [valResFracSum.eq_def, valResFracSum.eq_def]; exact (hw0 ℓ_p).2.1,
          by simp only [SymValCtx.plug]; rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; exact (hw0 ℓ_p).2.2⟩,
        fun ℓ => ⟨by simp only [SymValCtx.plug, SymVal.containsLoanShr]; exact hlist_any_eq _ (hsub.2.1 ℓ).1,
          by simp only [SymValCtx.plug, SymVal.containsBorrowShrRes]; exact hlist_any_eq _ (hsub.2.1 ℓ).2.1,
          by
            constructor <;> intro hc
            · cases hc; rename_i h1 hm
              rw [List.mem_append, List.mem_cons] at hm; rcases hm with hm1 | rfl | hm2
              · have hm' : _ ∈ pre ++ C'.plug v_old :: post := List.mem_append_left _ hm1
                first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
              · have hm' : C'.plug v_old ∈ pre ++ C'.plug v_old :: post := List.mem_append_right _ (.head _)
                have h1' := ((hsub.2.1 ℓ).2.2).mp h1
                first | exact .tuple hm' h1' | exact .variant hm' h1' | exact .array hm' h1' | exact .slice hm' h1'
              · have hm' : _ ∈ pre ++ C'.plug v_old :: post := List.mem_append_right _ (.tail _ hm2)
                first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
            · cases hc; rename_i h1 hm
              rw [List.mem_append, List.mem_cons] at hm; rcases hm with hm1 | rfl | hm2
              · have hm' : _ ∈ pre ++ C'.plug v_new :: post := List.mem_append_left _ hm1
                first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
              · have hm' : C'.plug v_new ∈ pre ++ C'.plug v_new :: post := List.mem_append_right _ (.head _)
                have h1' := ((hsub.2.1 ℓ).2.2).mpr h1
                first | exact .tuple hm' h1' | exact .variant hm' h1' | exact .array hm' h1' | exact .slice hm' h1'
              · have hm' : _ ∈ pre ++ C'.plug v_new :: post := List.mem_append_right _ (.tail _ hm2)
                first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1⟩,
        fun σ => by simp only [SymValCtx.plug, SymVal.containsSymB]; exact hlist_any_eq _ (hsub.2.2.1 σ),
        fun ℓ ty_m => by
          constructor <;> intro hc
          · cases hc; rename_i h1 hm
            rw [List.mem_append, List.mem_cons] at hm; rcases hm with hm1 | rfl | hm2
            · have hm' : _ ∈ pre ++ C'.plug v_old :: post := List.mem_append_left _ hm1
              first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
            · have hm' : C'.plug v_old ∈ pre ++ C'.plug v_old :: post := List.mem_append_right _ (.head _)
              have h1' := (hsub.2.2.2 ℓ ty_m).mp h1
              first | exact .tuple hm' h1' | exact .variant hm' h1' | exact .array hm' h1' | exact .slice hm' h1'
            · have hm' : _ ∈ pre ++ C'.plug v_old :: post := List.mem_append_right _ (.tail _ hm2)
              first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
          · cases hc; rename_i h1 hm
            rw [List.mem_append, List.mem_cons] at hm; rcases hm with hm1 | rfl | hm2
            · have hm' : _ ∈ pre ++ C'.plug v_new :: post := List.mem_append_left _ hm1
              first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
            · have hm' : C'.plug v_new ∈ pre ++ C'.plug v_new :: post := List.mem_append_right _ (.head _)
              have h1' := (hsub.2.2.2 ℓ ty_m).mpr h1
              first | exact .tuple hm' h1' | exact .variant hm' h1' | exact .array hm' h1' | exact .slice hm' h1'
            · have hm' : _ ∈ pre ++ C'.plug v_new :: post := List.mem_append_right _ (.tail _ hm2)
              first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1⟩
  have hhosted : ∀ ℓ, cspiHostedLoanShrInVal (C.plug v_new) ℓ ↔ cspiHostedLoanShrInVal (C.plug v_old) ℓ :=
    fun ℓ =>
      ⟨fun ⟨C₀, sn, he⟩ =>
        let ⟨C₁, h1⟩ := cspi_plug_preserves_loanShr_extract v_old hnew'.1 ℓ sn C hns he
        ⟨C₁, sn, h1⟩,
       fun ⟨C₀, sn, he⟩ =>
        let ⟨C₁, h1⟩ := cspi_plug_preserves_loanShr_extract v_new hold'.1 ℓ sn C hns he
        ⟨C₁, sn, h1⟩⟩
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2, hhosted⟩

/-- When `v` satisfies `ValWF krate false v` and `v.hasBorrows = false`, `v.hasNoSymB = true`. -/
theorem cspi_valWF_noBorrows_imp_hasNoSymB {v : SymVal}
    (hvwf : ValWF krate false v) : v.hasNoSymB = true ∨ v.hasBorrows = true := by
  induction v using SymVal.ind with
  | symB _ _ =>
    exact Or.inr (by simp [SymVal.hasBorrows])
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | sym _ _ | ignored _ =>
    exact Or.inl (by simp [SymVal.hasNoSymB])
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ =>
    exact Or.inr (by simp [SymVal.hasBorrows])
  | box inner ih =>
    rcases ih ((ValWF.box_iff _).mp hvwf) with h1 | h2
    · exact Or.inl (by simpa [SymVal.hasNoSymB] using h1)
    · exact Or.inr (by simpa [SymVal.hasBorrows] using h2)
  | loanShr ℓ snap ih =>
    rcases ih ((ValWF.loanShr_iff _ _).mp hvwf).2 with h1 | h2
    · exact Or.inl (by simpa [SymVal.hasNoSymB] using h1)
    · exact Or.inr (by simpa [SymVal.hasBorrows] using h2)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hfs : ∀ f ∈ fs, ValWF krate false f := by
      first | exact (ValWF.tuple_iff _).mp hvwf
            | exact ((ValWF.variant_iff _ _ _ _).mp hvwf).2
            | exact (ValWF.array_iff _ _).mp hvwf
            | exact (ValWF.slice_iff _ _).mp hvwf
    by_cases hb : (fs.attach.any fun ⟨f, _⟩ => f.hasBorrows) = true
    · exact Or.inr (by simpa [SymVal.hasBorrows] using hb)
    · refine Or.inl ?_
      simp only [Bool.not_eq_true, List.any_eq_false, List.mem_attach, true_implies] at hb
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_false]
      exact fun ⟨f, hf⟩ => (ih f hf (hfs f hf)).resolve_right (by simp [hb ⟨f, hf⟩])

theorem cspi_extTreeMap_erase_cons_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v : β} (hm : m[k]? = some v) :
    m.toList.Perm ((k, v) :: (m.erase k).toList) := by
  have hnotin : (k, v) ∉ (m.erase k).toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]; simp
  apply cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup m)
    (List.nodup_cons.mpr ⟨hnotin, cntExtTreeMap_toList_nodup (m.erase k)⟩)
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_cons,
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  by_cases heq : k' = k
  · subst heq; simp only [hm, Std.ReflCmp.compare_self, ↓reduceIte, Prod.mk.injEq, true_and, Option.some.injEq]
    exact ⟨fun h => Or.inl h.symm, fun h => h.elim Eq.symm (fun hc => by cases hc)⟩
  · simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm heq, heq]

theorem cspi_extTreeMap_insert_none_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} (v : β) (hnone : m[k]? = none) :
    (m.insert k v).toList.Perm ((k, v) :: m.toList) := by
  have hnotin : (k, v) ∉ m.toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, hnone]; simp
  apply cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup (m.insert k v))
    (List.nodup_cons.mpr ⟨hnotin, cntExtTreeMap_toList_nodup m⟩)
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
    List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
  by_cases heq : k = k'
  · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and, hnone]
    exact ⟨fun h => Or.inl h.symm, fun h => h.elim Eq.symm (fun hc => by cases hc)⟩
  · simp [Std.LawfulEqCmp.compare_eq_iff_eq, heq, Ne.symm heq]

theorem cspi_extTreeMap_insert_some_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v_old : β} (v_new : β) (_hsome : m[k]? = some v_old) :
    (m.insert k v_new).toList.Perm ((k, v_new) :: (m.erase k).toList) := by
  have hnotin : (k, v_new) ∉ (m.erase k).toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]; simp
  apply cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup (m.insert k v_new))
    (List.nodup_cons.mpr ⟨hnotin, cntExtTreeMap_toList_nodup (m.erase k)⟩)
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
    List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  by_cases heq : k = k'
  · subst heq; simp [Std.ReflCmp.compare_self, Eq.comm]
  · simp [Std.LawfulEqCmp.compare_eq_iff_eq, heq, Ne.symm heq]

theorem cspi_hasLoanMutAt_iff_extract {ℓ : LLBC.Loan} {ty_m : SymTy} {w : SymVal} :
    SymValHasLoanMutAt ℓ ty_m w ↔ ∃ C : SymValCtx, C.extract? w = some (.loanMut ℓ ty_m) := by
  constructor
  · intro hm; induction hm with
    | loanMut => exact ⟨.hole, rfl⟩
    | @borrowMut ℓ' _ _ ih => obtain ⟨C, h⟩ := ih; exact ⟨.borrowMut ℓ' C, by simp [SymValCtx.extract?, h]⟩
    | @loanShr ℓ' _ _ ih => obtain ⟨C, h⟩ := ih; exact ⟨.loanShr ℓ' C, by simp [SymValCtx.extract?, h]⟩
    | box _ ih => obtain ⟨C, h⟩ := ih; exact ⟨.box C, by simp [SymValCtx.extract?, h]⟩
    | tuple hmem _ ih =>
      obtain ⟨C, h⟩ := ih; obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
      exact ⟨.tuple pre C post, by simp [SymValCtx.extract?, matchListAround?_plug, h]⟩
    | @variant tyId vid disc _ _ hmem _ ih =>
      obtain ⟨C, h⟩ := ih; obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
      exact ⟨.variant tyId vid disc pre C post, by simp [SymValCtx.extract?, matchListAround?_plug, h]⟩
    | @array et _ _ hmem _ ih =>
      obtain ⟨C, h⟩ := ih; obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
      exact ⟨.array et pre C post, by simp [SymValCtx.extract?, matchListAround?_plug, h]⟩
    | @slice et _ _ hmem _ ih =>
      obtain ⟨C, h⟩ := ih; obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
      exact ⟨.slice et pre C post, by simp [SymValCtx.extract?, matchListAround?_plug, h]⟩
  · rintro ⟨C, he⟩; rw [SymValCtx.extract?_eq_some_iff] at he; subst he
    induction C with
    | hole => exact .loanMut
    | borrowMut _ _ ih => exact .borrowMut ih
    | loanShr _ _ ih => exact .loanShr ih
    | box _ ih => exact .box ih
    | tuple pre _ post ih => exact .tuple (by simp) ih
    | variant _ _ _ pre _ post ih => exact .variant (by simp) ih
    | array _ pre _ post ih => exact .array (by simp) ih
    | slice _ pre _ post ih => exact .slice (by simp) ih

theorem cspi_hasLoanMutAt_of_containsLoanMut {ℓ : LLBC.Loan} :
    ∀ {w : SymVal}, w.containsLoanMut ℓ = true → ∃ ty_m, SymValHasLoanMutAt ℓ ty_m w := by
  intro w hw; induction w using SymVal.ind with
  | loanMut ℓ' ty_m =>
    simp only [SymVal.containsLoanMut, beq_iff_eq] at hw; subst hw; exact ⟨ty_m, .loanMut⟩
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih =>
    obtain ⟨ty_m, h⟩ := ih (by simpa [SymVal.containsLoanMut] using hw)
    first | exact ⟨ty_m, .borrowMut h⟩ | exact ⟨ty_m, .loanShr h⟩ | exact ⟨ty_m, .box h⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsLoanMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hw
    rcases hw with ⟨f, hf, hcf⟩; obtain ⟨ty_m, h⟩ := ih f hf hcf
    first | exact ⟨ty_m, .tuple hf h⟩ | exact ⟨ty_m, .variant hf h⟩
          | exact ⟨ty_m, .array hf h⟩ | exact ⟨ty_m, .slice hf h⟩
  | _ => simp [SymVal.containsLoanMut] at hw

theorem cspi_containsLoan_of_hasLoanMutAt {ℓ : LLBC.Loan} {ty_m : SymTy} :
    ∀ {w : SymVal}, SymValHasLoanMutAt ℓ ty_m w → w.containsLoan ℓ = true
  | _, .loanMut => by simp [SymVal.containsLoan]
  | _, .borrowMut h | _, .loanShr h => by
    simp [SymVal.containsLoan, cspi_containsLoan_of_hasLoanMutAt h]
  | _, .box h => by
    simpa [SymVal.containsLoan] using cspi_containsLoan_of_hasLoanMutAt h
  | _, .tuple hm h | _, .variant hm h | _, .array hm h | _, .slice hm h => by
    simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, cspi_containsLoan_of_hasLoanMutAt h⟩

private theorem cspi_valListLoanMutCompat_iff {ℓ : LLBC.Loan} {τ₂ : SymTy} :
    ∀ (fs : List SymVal), (valListLoanMutCompat ℓ τ₂ fs = true ↔ ∀ f ∈ fs, valLoanMutCompat ℓ τ₂ f = true)
  | [] => by simp [valListLoanMutCompat]
  | f :: fs => by
    simp [valListLoanMutCompat, cspi_valListLoanMutCompat_iff fs, forall_eq_or_imp]

theorem cspi_valLoanMutCompat_noLoans {ℓ : LLBC.Loan} {τ₂ : SymTy} :
    ∀ {w : SymVal}, w.hasLoans = false → valLoanMutCompat ℓ τ₂ w = true := by
  intro w hw; induction w using SymVal.ind with
  | loanMut _ _ | loanShr _ _ _ => simp [SymVal.hasLoans] at hw
  | borrowMut _ _ ih | box _ ih =>
    rw [valLoanMutCompat.eq_def]; exact ih (by simpa [SymVal.hasLoans] using hw)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies] at hw
    rw [valLoanMutCompat.eq_def, cspi_valListLoanMutCompat_iff]
    intro f hf; exact ih f hf (Bool.eq_false_iff.mpr (hw ⟨f, hf⟩))
  | _ => rw [valLoanMutCompat.eq_def]

theorem cspi_valLoanMutCompat_plug_noLoans {ℓ : LLBC.Loan} {τ₂ : SymTy} {v_old v_new : SymVal}
    (hold : v_old.hasLoans = false) (hnew : v_new.hasLoans = false) :
    ∀ (C : SymValCtx),
      valLoanMutCompat ℓ τ₂ (C.plug v_new) = true ↔ valLoanMutCompat ℓ τ₂ (C.plug v_old) = true := by
  intro C; induction C with
  | hole =>
    simp [SymValCtx.plug, cspi_valLoanMutCompat_noLoans hold, cspi_valLoanMutCompat_noLoans hnew]
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih =>
    simp only [SymValCtx.plug]; rw [valLoanMutCompat.eq_def]; symm; rw [valLoanMutCompat.eq_def]
    exact ih.symm
  | tuple pre C' post ih | variant _ _ _ pre C' post ih
  | array _ pre C' post ih | slice _ pre C' post ih =>
    simp only [SymValCtx.plug]
    rw [valLoanMutCompat.eq_def, cspi_valListLoanMutCompat_iff]; symm
    rw [valLoanMutCompat.eq_def, cspi_valListLoanMutCompat_iff]
    simp only [List.mem_append, List.mem_cons]
    exact ⟨fun hall f hf => hf.elim (fun h1 => hall f (Or.inl h1))
        (fun h2 => h2.elim (fun he => he ▸ ih.mpr (hall _ (Or.inr (Or.inl rfl))))
          (fun h3 => hall f (Or.inr (Or.inr h3)))),
      fun hall f hf => hf.elim (fun h1 => hall f (Or.inl h1))
        (fun h2 => h2.elim (fun he => he ▸ ih.mp (hall _ (Or.inr (Or.inl rfl))))
          (fun h3 => hall f (Or.inr (Or.inr h3))))⟩

private theorem cspi_hole_write_preserves_loanShr_read
    {Ω₁ Ω₂ : SymState} {h : SymHole} {v_old v_new : SymVal}
    (hns : h.insideLoanShr = false)
    (hread : h.read? Ω₁ = some v_old)
    (hold_nl : v_old.hasLoans = false)
    (hnew_nl : v_new.hasLoans = false)
    (hwrite : h.write? Ω₁ v_new = some Ω₂)
    (ℓ_root : LLBC.Loan) (snap : SymVal) :
    (∃ h_r : SymHole, h_r.read? Ω₂ = some (SymVal.loanShr ℓ_root snap)) ↔
      (∃ h_r : SymHole, h_r.read? Ω₁ = some (SymVal.loanShr ℓ_root snap)) := by
  cases h with
  | localHole x C =>
    have hx_eq : Ω₁.getLocal? x = some (.live (C.plug v_old)) ∧ Ω₂ = Ω₁.setLocal x (.live (C.plug v_new)) := by
      simp only [SymHole.read?, SymHole.write?] at hread hwrite
      cases hx : Ω₁.getLocal? x <;> simp [hx] at hread hwrite
      rename_i s; cases s <;> simp at hread hwrite
      rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread; exact ⟨rfl, hwrite.2.symm⟩
    rcases hx_eq with ⟨hx₁, rfl⟩
    constructor <;> rintro ⟨⟨y, Cy⟩ | ⟨w, Cw⟩, hr_r⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr_r
        obtain ⟨Cy', h1⟩ := cspi_plug_preserves_loanShr_extract v_old hnew_nl ℓ_root snap C hns hr_r
        exact ⟨.localHole y Cy', by simp [SymHole.read?, hx₁, h1]⟩
      · simp only [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hr_r
        exact ⟨.localHole y Cy, by simp [SymHole.read?, hr_r]⟩
    · exact ⟨.anonHole w Cw, hr_r⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymHole.read?, hx₁] at hr_r
        obtain ⟨Cy', h1⟩ := cspi_plug_preserves_loanShr_extract v_new hold_nl ℓ_root snap C hns hr_r
        exact ⟨.localHole y Cy', by simp [SymHole.read?, SymState.getLocal?_setLocal_self, h1]⟩
      · exact ⟨.localHole y Cy, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hr_r⟩
    · exact ⟨.anonHole w Cw, hr_r⟩
  | anonHole u C =>
    have hu_eq : Ω₁.getAnon? u = some (C.plug v_old) ∧ Ω₂ = Ω₁.setAnon u (C.plug v_new) := by
      simp only [SymHole.read?, SymHole.write?] at hread hwrite
      cases hu : Ω₁.getAnon? u <;> simp [hu] at hread hwrite
      rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread; exact ⟨rfl, hwrite.2.symm⟩
    rcases hu_eq with ⟨hu₁, rfl⟩
    constructor <;> rintro ⟨⟨y, Cy⟩ | ⟨w, Cw⟩, hr_r⟩
    · exact ⟨.localHole y Cy, hr_r⟩
    · by_cases hwu : w = u
      · subst hwu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr_r
        obtain ⟨Cw', h1⟩ := cspi_plug_preserves_loanShr_extract v_old hnew_nl ℓ_root snap C hns hr_r
        exact ⟨.anonHole w Cw', by simp [SymHole.read?, hu₁, h1]⟩
      · simp only [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm hwu)] at hr_r
        exact ⟨.anonHole w Cw, by simp [SymHole.read?, hr_r]⟩
    · exact ⟨.localHole y Cy, hr_r⟩
    · by_cases hwu : w = u
      · subst hwu; simp only [SymHole.read?, hu₁] at hr_r
        obtain ⟨Cw', h1⟩ := cspi_plug_preserves_loanShr_extract v_new hold_nl ℓ_root snap C hns hr_r
        exact ⟨.anonHole w Cw', by simp [SymHole.read?, SymState.getAnon?_setAnon_self, h1]⟩
      · exact ⟨.anonHole w Cw, by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm hwu)] using hr_r⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Full **20-conjunct** Phase-2 `CharonStateInterpBody` re-assembly after replacing `v_old`
    (`hasNoLoansOrBorrows = true`) at `h : SymHole` (`h.insideLoanShr = false`) with `v_new`
    (`hasNoLoansOrBorrows = true`, `hasNoSymB = true`), preserving `wit₂.anonTy? = wit.anonTy?`,
    `wit₂.anonApp? = wit.anonApp?`, `wit₂.llbcAnon = llbcAnon₂`, and `extPinHook`. -/
theorem cspi_reassemble_stateInterpBody_hole_noLB
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω₁ Ω₂ : SymState} (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω₁ env_exec)
    {h : SymHole} {v_old v_new : SymVal}
    {Γ' : SymValTypedEnv T GF Eff pc} {vals_symB' : SymValEnv sc.ctx}
    {llbcLoc₂ : LocalId → LLBCVal} {llbcAnon₂ : LLBC.Unnamed → LLBCVal}
    {extPinHook : CharonExtPinHook T GF sc}
    (hwf₁ : StateWF krate sc.opaqueAdts sc.ext Ω₁)
    (hwf₂ : StateWF krate sc.opaqueAdts sc.ext Ω₂)
    (hcoh₂ : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω₂ Γ' wit.Γ_symB wit.S wit.L env_exec vals_symB' wit.extShrLoans)
    (hleaf₂ : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω₂ Γ' wit.Γ_symB vals_symB' env_exec)
    (hΓ_Ω₁ : ∀ σ, (σ ∈ Ω₁.allSyms ∨
      ∃ s_b entry, (wit.Γ_symB.get? s_b = some entry ∨ wit.Γ_symB_free.get? s_b = some entry) ∧
        (entry.valSym.containsSym σ = true ∨ entry.inner.containsPlainSym σ = true)) →
      Γ'.get? σ = wit.Γ.get? σ)
    (hns : h.insideLoanShr = false)
    (hread : h.read? Ω₁ = some v_old)
    (holdLB : v_old.hasNoLoansOrBorrows = true)
    (hnewLB : v_new.hasNoLoansOrBorrows = true)
    (hnewSymB : v_new.hasNoSymB = true)
    (hwrite : h.write? Ω₁ v_new = some Ω₂)
    (hanonMode : ∀ u, (∃ C, h = .anonHole u C) ∨ llbcAnon₂ u = wit.llbcAnon u)
    (hanonAppModeB : ∀ u C, h = .anonHole u C → ∃ t_u, wit.anonApp? u = some t_u)
    (hinj₁ : ExtRootLoanMapInj sc.ext Ω₁ sc.sglob wit.L)
    (hwire₁ : CharonWireCoherent Ω₁ env_exec.innerOrigin wit.ectx)
    (hpin₁ : AllShrRefLoansPinned Ω₁ wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (huns₁ : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω₁)
    (hqret₁ : ∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true)
    (hlocSide₁ : wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins))
    (habsSide₁ : wit.absShrSide.Covers
      (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins))
    (hsymBFree₁ : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag)
    (hfAbsFree₁ : CallShrWandsBag.fAbsFreeCoherent Ω₁ wit.F_abs wit.F_abs_free wit.callShrBag)
    (hextPin₂ : extPinHook Ω₂ wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    let F_loc₂ : LocalId → BorShrFracMap :=
      match h with
      | .localHole x C => fun y => if y = x then (wit.F_loc x).plugCtx C BorShrFracMap.empty else wit.F_loc y
      | .anonHole _ _ => wit.F_loc
    let F_anon₂ : LLBC.Unnamed → BorShrFracMap :=
      match h with
      | .localHole _ _ => wit.F_anon
      | .anonHole u C => fun w => if w = u then (wit.F_anon u).plugCtx C BorShrFracMap.empty else wit.F_anon w
    ∃ wit₂ : CharonStateWit sc γt Ω₂ env_exec,
      wit₂.anonTy? = wit.anonTy? ∧
      wit₂.anonApp? = wit.anonApp? ∧
      wit₂.llbcAnon = llbcAnon₂ ∧
      (sc.sglob.inv -∗
       OwnLocalSlots sc.env wit.L Γ' wit.Γ_symB wit.S γt γf fr
         sc.localTy? sc.localPty? sc.argCount F_loc₂ sc.dropRoot? llbcLoc₂ Ω₂ -∗
       OwnAnonSlots sc.env wit.L Γ' wit.Γ_symB wit.S γt wit.anonTy? F_anon₂ llbcAnon₂ Ω₂ -∗
       OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon₂ Ω₂ -∗
       AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
         sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₁ env_exec wit.anonApp? wit.llbcAnon -∗
       BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc₂ llbcAnon₂ Ω₂ -∗
       InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
         wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω₁ env_exec -∗
       InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω₁ -∗
       wit.callShrBag.inv -∗
       wit.ledger.inv -∗
       wit.absLedger.inv -∗
       wit.statRes.inv -∗
       wit.dynStatRes.inv -∗
       ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms -∗
       LoanPlaceBounds T wit.loanTy? -∗
       CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx -∗
       CharonStateInterpBody sc γt γf fr Ω₂ env_exec wit₂ extPinHook) := by
  intro F_loc₂ F_anon₂
  have hvwf_old : ValWF krate false v_old := PartialStateWF_read?_hole hwf₁.partialWF hread
  have hold_nl : v_old.hasLoans = false := by
    simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at holdLB; exact holdLB.1
  have hold_nb : v_old.hasBorrows = false := by
    simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at holdLB; exact holdLB.2
  have hnew_nl : v_new.hasLoans = false := by
    simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at hnewLB; exact hnewLB.1
  have hnew_nb : v_new.hasBorrows = false := by
    simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at hnewLB; exact hnewLB.2
  have holdSymB : v_old.hasNoSymB = true :=
    (cspi_valWF_noBorrows_imp_hasNoSymB hvwf_old).resolve_right (by simp [hold_nb])
  have habs_eq : Ω₂.abs = Ω₁.abs := SymHole.write?_abs_eq hwrite
  have hstat_eq : Ω₂.staticLoans = Ω₁.staticLoans := SymHole.write?_staticLoans_eq hwrite
  have hgetStat_eq : ∀ ℓ, Ω₂.getStaticLoan? ℓ = Ω₁.getStaticLoan? ℓ := fun ℓ => by
    simp [SymState.getStaticLoan?, hstat_eq]
  have hno_bm : ∀ (ℓ : LLBC.Loan) (w : SymVal), w.hasBorrows = false → w.containsBorrowMut ℓ = false := by
    intro ℓ w hw; induction w using SymVal.ind with
    | borrowMut _ _ _ => simp [SymVal.hasBorrows] at hw
    | box _ ih | loanShr _ _ ih => simpa [SymVal.containsBorrowMut] using ih (by simpa [SymVal.hasBorrows] using hw)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hw
      simp only [SymVal.containsBorrowMut, List.any_eq_false, List.mem_attach, true_implies]
      intro ⟨f, hf⟩; simp [ih f hf (Bool.eq_false_iff.mpr (hw ⟨f, hf⟩))]
    | _ => simp [SymVal.containsBorrowMut]
  have hbm_plug_sub : ∀ (C₀ : SymValCtx) (ℓ : LLBC.Loan),
      (C₀.plug v_new).containsBorrowMut ℓ = true → (C₀.plug v_old).containsBorrowMut ℓ = true := by
    intro C₀ ℓ hc; induction C₀ with
    | hole => rw [SymValCtx.plug, hno_bm ℓ v_new hnew_nb] at hc; cases hc
    | box _ ih | loanShr _ _ ih =>
      simpa [SymValCtx.plug, SymVal.containsBorrowMut] using ih (by simpa [SymValCtx.plug, SymVal.containsBorrowMut] using hc)
    | borrowMut ℓ' _ ih =>
      simp only [SymValCtx.plug, SymVal.containsBorrowMut, Bool.or_eq_true] at hc ⊢
      exact hc.imp_right ih
    | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
      simp only [SymValCtx.plug, SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and,
        Subtype.exists, List.mem_append, List.mem_cons] at hc ⊢
      rcases hc with ⟨f, h1 | rfl | h2, hcf⟩
      · exact ⟨f, Or.inl h1, hcf⟩
      · exact ⟨_, Or.inr (Or.inl rfl), ih hcf⟩
      · exact ⟨f, Or.inr (Or.inr h2), hcf⟩
  have hhole_invs :
      (∀ ℓ, SymHoleHostedLoanShr Ω₂ ℓ ↔ SymHoleHostedLoanShr Ω₁ ℓ) ∧
      (∀ ℓ, SymHoleHostedLoanMut Ω₂ ℓ ↔ SymHoleHostedLoanMut Ω₁ ℓ) ∧
      (∀ ℓ, ExtMutInState sc.ext Ω₂ ℓ → ExtMutInState sc.ext Ω₁ ℓ) ∧
      (∀ ℓ_phys,
        stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω₂ wit.Γ_symB wit.L F_loc₂ F_anon₂ wit.F_abs ℓ_phys wit.complSyms =
        stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω₁ wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_phys wit.complSyms) ∧
      (∀ ℓ_v,
        stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω₂ wit.Γ_symB F_loc₂ F_anon₂ wit.F_abs ℓ_v wit.complSyms =
        stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω₁ wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms) ∧
      (∀ ℓ_v,
        stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω₂ id F_loc₂ F_anon₂ wit.F_abs ℓ_v =
        stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω₁ id wit.F_loc wit.F_anon wit.F_abs ℓ_v) ∧
      (∀ ℓ_r, SymStateContainsBorrowShr Ω₂ ℓ_r ↔ SymStateContainsBorrowShr Ω₁ ℓ_r) ∧
      (∀ ℓ_root ℓ_phys,
        RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω₁ wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_root ℓ_phys wit.complSyms →
        RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω₂ wit.Γ_symB wit.L F_loc₂ F_anon₂ wit.F_abs ℓ_root ℓ_phys wit.complSyms) ∧
      (∀ y vy, Ω₂.getLocal? y = some (.live vy) → ∀ ℓ,
        (vy.containsLoanShr ℓ = true ∨ vy.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
      (∀ u vu, Ω₂.getAnon? u = some vu → ∀ ℓ,
        (vu.containsLoanShr ℓ = true ∨ vu.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
      (∀ σ, Ω₂.containsSymB σ ↔ Ω₁.containsSymB σ) ∧
      (∀ ℓ ty_m, hasLoanMutAt Ω₂ ℓ ty_m ↔ hasLoanMutAt Ω₁ ℓ ty_m) ∧
      (∀ ℓ ∈ Ω₂.allLoans, ℓ ∈ Ω₁.allLoans) ∧
      (MutLoanSlotTyCoherent sc.env wit.L wit.U Ω₁ → MutLoanSlotTyCoherent sc.env wit.L wit.U Ω₂) ∧
      (ProjSlotTyCoherent Ω₁ → ProjSlotTyCoherent Ω₂) := by
    cases h with
    | localHole x C =>
      have hnsC : C.insideLoanShr = false := hns
      have hx_eq : Ω₁.getLocal? x = some (.live (C.plug v_old)) ∧ Ω₂ = Ω₁.setLocal x (.live (C.plug v_new)) := by
        simp only [SymHole.read?, SymHole.write?] at hread hwrite
        cases hx : Ω₁.getLocal? x <;> simp [hx] at hread hwrite
        rename_i s; cases s <;> simp at hread hwrite
        rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
        exact ⟨rfl, hwrite.2.symm⟩
      rcases hx_eq with ⟨hx₁, rfl⟩
      dsimp only [F_loc₂, F_anon₂]
      have hinv := cspi_plug_noLB_shr_invariance (ownsSnap := wit.S.ownsSnapFn) (L := wit.L) (Γ_symB := wit.Γ_symB)
        C (wit.F_loc x) hnsC holdLB holdSymB hnewLB hnewSymB
      have hinv_sym := fun ℓ_v => (cspi_plug_noLB_shr_invariance
        (ownsSnap := fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) (L := id) (Γ_symB := wit.Γ_symB)
        C (wit.F_loc x) hnsC holdLB holdSymB hnewLB hnewSymB).1 ℓ_v
      have hhs : ∀ ℓ, SymHoleHostedLoanShr (Ω₁.setLocal x (.live (C.plug v_new))) ℓ ↔ SymHoleHostedLoanShr Ω₁ ℓ := by
        intro ℓ; constructor <;> rintro ⟨⟨y, Cy⟩ | ⟨u, Cu⟩, sn, hr⟩
        · by_cases hyx : y = x
          · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr
            obtain ⟨C₁, sn₁, h1⟩ := (hinv.2.2.2.2 ℓ).mp ⟨Cy, sn, hr⟩
            exact ⟨.localHole y C₁, sn₁, by simp [SymHole.read?, hx₁, h1]⟩
          · simp only [SymHole.read?, SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hr
            exact ⟨.localHole y Cy, sn, by simp [SymHole.read?, hr]⟩
        · exact ⟨.anonHole u Cu, sn, hr⟩
        · by_cases hyx : y = x
          · subst hyx; simp only [SymHole.read?, hx₁] at hr
            obtain ⟨C₁, sn₁, h1⟩ := (hinv.2.2.2.2 ℓ).mpr ⟨Cy, sn, hr⟩
            exact ⟨.localHole y C₁, sn₁, by simp [SymHole.read?, SymState.getLocal?_setLocal_self, h1]⟩
          · exact ⟨.localHole y Cy, sn, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] using hr⟩
        · exact ⟨.anonHole u Cu, sn, hr⟩
      have hhm : ∀ ℓ, SymHoleHostedLoanMut (Ω₁.setLocal x (.live (C.plug v_new))) ℓ ↔ SymHoleHostedLoanMut Ω₁ ℓ := by
        intro ℓ; constructor <;> rintro ⟨⟨y, Cy⟩ | ⟨u, Cu⟩, ty_m, hr⟩
        · by_cases hyx : y = x
          · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr
            obtain ⟨C₁, h1⟩ := cspi_hasLoanMutAt_iff_extract.mp ((hinv.2.2.2.1 ℓ ty_m).mp (cspi_hasLoanMutAt_iff_extract.mpr ⟨Cy, hr⟩))
            exact ⟨.localHole y C₁, ty_m, by simp [SymHole.read?, hx₁, h1]⟩
          · simp only [SymHole.read?, SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hr
            exact ⟨.localHole y Cy, ty_m, by simp [SymHole.read?, hr]⟩
        · exact ⟨.anonHole u Cu, ty_m, hr⟩
        · by_cases hyx : y = x
          · subst hyx; simp only [SymHole.read?, hx₁] at hr
            obtain ⟨C₁, h1⟩ := cspi_hasLoanMutAt_iff_extract.mp ((hinv.2.2.2.1 ℓ ty_m).mpr (cspi_hasLoanMutAt_iff_extract.mpr ⟨Cy, hr⟩))
            exact ⟨.localHole y C₁, ty_m, by simp [SymHole.read?, SymState.getLocal?_setLocal_self, h1]⟩
          · exact ⟨.localHole y Cy, ty_m, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] using hr⟩
        · exact ⟨.anonHole u Cu, ty_m, hr⟩
      have hextM : ∀ ℓ, ExtMutInState sc.ext (Ω₁.setLocal x (.live (C.plug v_new))) ℓ → ExtMutInState sc.ext Ω₁ ℓ := by
        rintro ℓ ⟨hm, ⟨y, vy, hy, hvy⟩ | han | hab⟩
        · by_cases hyx : y = x
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
            subst hy; exact ⟨hm, Or.inl ⟨y, C.plug v_old, hx₁, hbm_plug_sub C ℓ hvy⟩⟩
          · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy; exact ⟨hm, Or.inl ⟨y, vy, hy, hvy⟩⟩
        · exact ⟨hm, Or.inr (Or.inl han)⟩
        · exact ⟨hm, Or.inr (Or.inr hab)⟩
      have hphys : ∀ ℓ_phys,
          stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate (Ω₁.setLocal x (.live (C.plug v_new)))
            wit.Γ_symB wit.L (fun y => if y = x then (wit.F_loc x).plugCtx C BorShrFracMap.empty else wit.F_loc y)
            wit.F_anon wit.F_abs ℓ_phys wit.complSyms =
          stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω₁
            wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_phys wit.complSyms := fun ℓ_phys => by
        unfold stateShrFracSumPhys; dsimp only [SymState.setLocal]; congr 1; congr 1; congr 1
        rw [os_rat_perm_sum_eq ((cspi_extTreeMap_insert_some_perm Ω₁.locals (.live (C.plug v_new)) hx₁).map _),
            os_rat_perm_sum_eq ((cspi_extTreeMap_erase_cons_perm Ω₁.locals hx₁).map _)]
        simp only [List.map_cons, List.sum_cons, ↓reduceIte, (hinv.1 ℓ_phys).1, (hinv.1 ℓ_phys).2.2]
        congr 1; refine os_rat_sum_eq (Ω₁.locals.erase x).toList _ _ fun ⟨y, s⟩ hm => ?_
        have hne : y ≠ x := fun heq => by
          subst heq; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
        simp [hne]
      have hsym : ∀ ℓ_v,
          stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate (Ω₁.setLocal x (.live (C.plug v_new)))
            wit.Γ_symB (fun y => if y = x then (wit.F_loc x).plugCtx C BorShrFracMap.empty else wit.F_loc y)
            wit.F_anon wit.F_abs ℓ_v wit.complSyms =
          stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω₁
            wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms := fun ℓ_v => by
        unfold stateShrFracSumSym stateShrFracSumPhys; dsimp only [SymState.setLocal]; congr 1; congr 1; congr 1
        rw [os_rat_perm_sum_eq ((cspi_extTreeMap_insert_some_perm Ω₁.locals (.live (C.plug v_new)) hx₁).map _),
            os_rat_perm_sum_eq ((cspi_extTreeMap_erase_cons_perm Ω₁.locals hx₁).map _)]
        simp only [List.map_cons, List.sum_cons, ↓reduceIte, (hinv_sym ℓ_v).1, (hinv_sym ℓ_v).2.2]
        congr 1; refine os_rat_sum_eq (Ω₁.locals.erase x).toList _ _ fun ⟨y, s⟩ hm => ?_
        have hne : y ≠ x := fun heq => by
          subst heq; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
        simp [hne]
      have hres : ∀ ℓ_v,
          stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) (Ω₁.setLocal x (.live (C.plug v_new)))
            id (fun y => if y = x then (wit.F_loc x).plugCtx C BorShrFracMap.empty else wit.F_loc y)
            wit.F_anon wit.F_abs ℓ_v =
          stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω₁
            id wit.F_loc wit.F_anon wit.F_abs ℓ_v := fun ℓ_v => by
        unfold stateResOnlyFracSum; dsimp only [SymState.setLocal]; congr 1; congr 1
        rw [os_rat_perm_sum_eq ((cspi_extTreeMap_insert_some_perm Ω₁.locals (.live (C.plug v_new)) hx₁).map _),
            os_rat_perm_sum_eq ((cspi_extTreeMap_erase_cons_perm Ω₁.locals hx₁).map _)]
        simp only [List.map_cons, List.sum_cons, ↓reduceIte, (hinv_sym ℓ_v).2.1]
        congr 1; refine os_rat_sum_eq (Ω₁.locals.erase x).toList _ _ fun ⟨y, s⟩ hm => ?_
        have hne : y ≠ x := fun heq => by
          subst heq; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
        simp [hne]
      have hcShr : ∀ ℓ_r, SymStateContainsBorrowShr (Ω₁.setLocal x (.live (C.plug v_new))) ℓ_r ↔
          SymStateContainsBorrowShr Ω₁ ℓ_r := fun ℓ_r => by
        constructor <;> rintro (⟨y, vy, hy, hvy⟩ | ⟨u, vu, hu, hvu⟩ | hab)
        · by_cases hyx : y = x
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
            subst hy; exact Or.inl ⟨y, C.plug v_old, hx₁, ((hinv.2.1 ℓ_r).2.2).mp hvy⟩
          · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
        · exact Or.inr (Or.inl ⟨u, vu, hu, hvu⟩)
        · exact Or.inr (Or.inr hab)
        · by_cases hyx : y = x
          · subst hyx; rw [hx₁] at hy; injection hy with h'; injection h' with h'; subst h'
            exact Or.inl ⟨y, C.plug v_new, SymState.getLocal?_setLocal_self _ _ _, ((hinv.2.1 ℓ_r).2.2).mpr hvy⟩
          · exact Or.inl ⟨y, vy, by simpa [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] using hy, hvy⟩
        · exact Or.inr (Or.inl ⟨u, vu, hu, hvu⟩)
        · exact Or.inr (Or.inr hab)
      have hshad : ∀ ℓ_root ℓ_phys,
          RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω₁ wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_root ℓ_phys wit.complSyms →
          RootShrShadowed sc.env.krate wit.S.ownsSnapFn (Ω₁.setLocal x (.live (C.plug v_new))) wit.Γ_symB wit.L
            (fun y => if y = x then (wit.F_loc x).plugCtx C BorShrFracMap.empty else wit.F_loc y)
            wit.F_anon wit.F_abs ℓ_root ℓ_phys wit.complSyms := by
        intro ℓ_root ℓ_phys ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩
        refine ⟨⟨fun y vy hy => ?_, fun u vu hu => (ha u vu hu).imp_right (hcShr ℓ_root).mpr,
            fun A hA => (hab A hA).imp_right (hcShr ℓ_root).mpr,
            hcp.imp_right (hcShr ℓ_root).mpr⟩,
          ⟨fun ℓ_v hne hL => by rw [hsym ℓ_v]; exact (hs ℓ_v hne hL).imp_right (hcShr ℓ_root).mpr,
           fun ℓ_v hne hL => by rw [hres ℓ_v]; exact hr ℓ_v hne hL⟩⟩
        by_cases hyx : y = x
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
          subst hy; rw [(hinv.1 ℓ_phys).2.2]; exact (hl y (C.plug v_old) hx₁).imp_right (hcShr ℓ_root).mpr
        · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy; exact (hl y vy hy).imp_right (hcShr ℓ_root).mpr
      have hpin_loc : ∀ y vy, (Ω₁.setLocal x (.live (C.plug v_new))).getLocal? y = some (.live vy) → ∀ ℓ,
          (vy.containsLoanShr ℓ = true ∨ vy.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true := by
        intro y vy hy ℓ hlr
        by_cases hyx : y = x
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
          subst hy; rw [(hinv.2.1 ℓ).1, (hinv.2.1 ℓ).2.1] at hlr; exact hpin₁.1 y (C.plug v_old) hx₁ ℓ hlr
        · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy; exact hpin₁.1 y vy hy ℓ hlr
      have hcsb : ∀ σ, (Ω₁.setLocal x (.live (C.plug v_new))).containsSymB σ ↔ Ω₁.containsSymB σ := fun σ => by
        constructor <;> rintro (⟨y, vy, hy, hvy⟩ | han | hab)
        · by_cases hyx : y = x
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
            subst hy; rw [hinv.2.2.1 σ] at hvy; exact Or.inl ⟨y, C.plug v_old, hx₁, hvy⟩
          · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
        · exact Or.inr (Or.inl han)
        · exact Or.inr (Or.inr hab)
        · by_cases hyx : y = x
          · subst hyx; rw [hx₁] at hy; injection hy with h'; injection h' with h'; subst h'
            exact Or.inl ⟨y, C.plug v_new, SymState.getLocal?_setLocal_self _ _ _, (hinv.2.2.1 σ).symm ▸ hvy⟩
          · exact Or.inl ⟨y, vy, by simpa [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] using hy, hvy⟩
        · exact Or.inr (Or.inl han)
        · exact Or.inr (Or.inr hab)
      have hlm : ∀ ℓ ty_m, hasLoanMutAt (Ω₁.setLocal x (.live (C.plug v_new))) ℓ ty_m ↔ hasLoanMutAt Ω₁ ℓ ty_m := by
        intro ℓ ty_m; constructor <;> rintro (⟨y, vy, hy, hvy⟩ | han | hab)
        · by_cases hyx : y = x
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
            subst hy; exact Or.inl ⟨y, C.plug v_old, hx₁, (hinv.2.2.2.1 ℓ ty_m).mp hvy⟩
          · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
        · exact Or.inr (Or.inl han)
        · exact Or.inr (Or.inr hab)
        · by_cases hyx : y = x
          · subst hyx; rw [hx₁] at hy; injection hy with h'; injection h' with h'; subst h'
            exact Or.inl ⟨y, C.plug v_new, SymState.getLocal?_setLocal_self _ _ _, (hinv.2.2.2.1 ℓ ty_m).mpr hvy⟩
          · exact Or.inl ⟨y, vy, by simpa [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] using hy, hvy⟩
        · exact Or.inr (Or.inl han)
        · exact Or.inr (Or.inr hab)
      have hallL : ∀ ℓ ∈ (Ω₁.setLocal x (.live (C.plug v_new))).allLoans, ℓ ∈ Ω₁.allLoans := fun ℓ hmem => by
        rw [mem_allLoans_iff_containsLoan] at hmem ⊢
        rcases hmem with ⟨y, vy, hy, hvy⟩ | han | hab | hst
        · by_cases hyx : y = x
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
            subst hy; rw [cspi_plug_noLB_containsLoan_eq holdLB hnewLB C ℓ] at hvy
            exact Or.inl ⟨y, C.plug v_old, hx₁, hvy⟩
          · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
        · exact Or.inr (Or.inl han)
        · exact Or.inr (Or.inr (Or.inl hab))
        · exact Or.inr (Or.inr (Or.inr hst))
      have hmutSlot : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω₁ →
          MutLoanSlotTyCoherent sc.env wit.L wit.U (Ω₁.setLocal x (.live (C.plug v_new))) := fun hmut A₁ hA₁ e₁ he₁ ℓ v he hv => by
        obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut A₁ hA₁ e₁ he₁ ℓ v he hv
        refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty ((hlm ℓ ty).mp hty)⟩
        unfold loanMutEraseTyCompat at hcomp ⊢
        simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
        refine ⟨⟨fun ⟨y, sy⟩ hy => ?_, hcomp.1.2⟩, hcomp.2⟩
        have hy' := ((Ω₁.setLocal x (.live (C.plug v_new))).getLocal?_eq_some_iff_mem_toList y sy).mpr hy
        by_cases hyx : y = x
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq] at hy'; subst hy'
          have hc0 := hcomp.1.1 (y, .live (C.plug v_old)) ((Ω₁.getLocal?_eq_some_iff_mem_toList y _).mp hx₁)
          dsimp only at hc0 ⊢
          exact (cspi_valLoanMutCompat_plug_noLoans hold_nl hnew_nl C).mpr hc0
        · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy'
          exact hcomp.1.1 (y, sy) ((Ω₁.getLocal?_eq_some_iff_mem_toList y sy).mp hy')
      have hno_symBTy : ∀ {σ τ} {w : SymVal}, w.hasNoSymB = true → ¬ symValContainsSymBTy σ τ w := by
        intro σ τ w hw hc; induction hc with
        | symB => simp [SymVal.hasNoSymB] at hw
        | box _ ih | borrowMut _ ih | loanShr _ ih => exact ih (by simpa [SymVal.hasNoSymB] using hw)
        | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
          simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies,
            Bool.not_eq_false] at hw
          exact ih (hw ⟨_, hm⟩)
      have hplug_symBTy : ∀ {σ τ} (C₀ : SymValCtx),
          symValContainsSymBTy σ τ (C₀.plug v_new) → symValContainsSymBTy σ τ (C₀.plug v_old) := by
        intro σ τ C₀ hc; induction C₀ with
        | hole => exact False.elim (hno_symBTy hnewSymB hc)
        | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
          cases hc; rename_i h1
          first | exact .box (ih h1) | exact .borrowMut (ih h1) | exact .loanShr (ih h1)
        | tuple pre C' post ih | variant _ _ _ pre C' post ih | array _ pre C' post ih | slice _ pre C' post ih =>
          cases hc; rename_i h1 hm
          rw [List.mem_append, List.mem_cons] at hm
          rcases hm with hm1 | rfl | hm2
          · have hm' : _ ∈ pre ++ C'.plug v_old :: post := List.mem_append_left _ hm1
            first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
          · have hm' : C'.plug v_old ∈ pre ++ C'.plug v_old :: post := List.mem_append_right _ (.head _)
            have h1' := ih h1
            first | exact .tuple hm' h1' | exact .variant hm' h1' | exact .array hm' h1' | exact .slice hm' h1'
          · have hm' : _ ∈ pre ++ C'.plug v_old :: post := List.mem_append_right _ (.tail _ hm2)
            first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
      have hprojCoh : ProjSlotTyCoherent Ω₁ → ProjSlotTyCoherent (Ω₁.setLocal x (.live (C.plug v_new))) := by
        intro hp _ _ _ _ h1 h2
        have hsub : ∀ σ r τ, SymStateProjTyAt (Ω₁.setLocal x (.live (C.plug v_new))) σ r τ →
            SymStateProjTyAt Ω₁ σ r τ := by
          rintro σ r τ (hab | ⟨⟨y, vy, hy, hvy⟩ | han | hab, hreg⟩)
          · exact Or.inl hab
          · by_cases hyx : y = x
            · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
              subst hy; exact Or.inr ⟨Or.inl ⟨y, C.plug v_old, hx₁, hplug_symBTy C hvy⟩, hreg⟩
            · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy
              exact Or.inr ⟨Or.inl ⟨y, vy, hy, hvy⟩, hreg⟩
          · exact Or.inr ⟨Or.inr (Or.inl han), hreg⟩
          · exact Or.inr ⟨Or.inr (Or.inr hab), hreg⟩
        exact hp _ _ _ _ (hsub _ _ _ h1) (hsub _ _ _ h2)
      exact ⟨hhs, hhm, hextM, hphys, hsym, hres, hcShr, hshad, hpin_loc, hpin₁.2.1, hcsb, hlm, hallL, hmutSlot, hprojCoh⟩
    | anonHole u C =>
      have hnsC : C.insideLoanShr = false := hns
      have hu_eq : Ω₁.getAnon? u = some (C.plug v_old) ∧ Ω₂ = Ω₁.setAnon u (C.plug v_new) := by
        simp only [SymHole.read?, SymHole.write?] at hread hwrite
        cases hu : Ω₁.getAnon? u <;> simp [hu] at hread hwrite
        rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
        exact ⟨rfl, hwrite.2.symm⟩
      rcases hu_eq with ⟨hu₁, rfl⟩
      dsimp only [F_loc₂, F_anon₂]
      have hinv := cspi_plug_noLB_shr_invariance (ownsSnap := wit.S.ownsSnapFn) (L := wit.L) (Γ_symB := wit.Γ_symB)
        C (wit.F_anon u) hnsC holdLB holdSymB hnewLB hnewSymB
      have hinv_sym := fun ℓ_v => (cspi_plug_noLB_shr_invariance
        (ownsSnap := fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) (L := id) (Γ_symB := wit.Γ_symB)
        C (wit.F_anon u) hnsC holdLB holdSymB hnewLB hnewSymB).1 ℓ_v
      have hhs : ∀ ℓ, SymHoleHostedLoanShr (Ω₁.setAnon u (C.plug v_new)) ℓ ↔ SymHoleHostedLoanShr Ω₁ ℓ := by
        intro ℓ; constructor <;> rintro ⟨⟨y, Cy⟩ | ⟨w, Cw⟩, sn, hr⟩
        · exact ⟨.localHole y Cy, sn, hr⟩
        · by_cases hwu : w = u
          · subst hwu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr
            obtain ⟨C₁, sn₁, h1⟩ := (hinv.2.2.2.2 ℓ).mp ⟨Cw, sn, hr⟩
            exact ⟨.anonHole w C₁, sn₁, by simp [SymHole.read?, hu₁, h1]⟩
          · simp only [SymHole.read?, SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] at hr
            exact ⟨.anonHole w Cw, sn, by simp [SymHole.read?, hr]⟩
        · exact ⟨.localHole y Cy, sn, hr⟩
        · by_cases hwu : w = u
          · subst hwu; simp only [SymHole.read?, hu₁] at hr
            obtain ⟨C₁, sn₁, h1⟩ := (hinv.2.2.2.2 ℓ).mpr ⟨Cw, sn, hr⟩
            exact ⟨.anonHole w C₁, sn₁, by simp [SymHole.read?, SymState.getAnon?_setAnon_self, h1]⟩
          · exact ⟨.anonHole w Cw, sn, by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] using hr⟩
      have hhm : ∀ ℓ, SymHoleHostedLoanMut (Ω₁.setAnon u (C.plug v_new)) ℓ ↔ SymHoleHostedLoanMut Ω₁ ℓ := by
        intro ℓ; constructor <;> rintro ⟨⟨y, Cy⟩ | ⟨w, Cw⟩, ty_m, hr⟩
        · exact ⟨.localHole y Cy, ty_m, hr⟩
        · by_cases hwu : w = u
          · subst hwu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr
            obtain ⟨C₁, h1⟩ := cspi_hasLoanMutAt_iff_extract.mp ((hinv.2.2.2.1 ℓ ty_m).mp (cspi_hasLoanMutAt_iff_extract.mpr ⟨Cw, hr⟩))
            exact ⟨.anonHole w C₁, ty_m, by simp [SymHole.read?, hu₁, h1]⟩
          · simp only [SymHole.read?, SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] at hr
            exact ⟨.anonHole w Cw, ty_m, by simp [SymHole.read?, hr]⟩
        · exact ⟨.localHole y Cy, ty_m, hr⟩
        · by_cases hwu : w = u
          · subst hwu; simp only [SymHole.read?, hu₁] at hr
            obtain ⟨C₁, h1⟩ := cspi_hasLoanMutAt_iff_extract.mp ((hinv.2.2.2.1 ℓ ty_m).mpr (cspi_hasLoanMutAt_iff_extract.mpr ⟨Cw, hr⟩))
            exact ⟨.anonHole w C₁, ty_m, by simp [SymHole.read?, SymState.getAnon?_setAnon_self, h1]⟩
          · exact ⟨.anonHole w Cw, ty_m, by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] using hr⟩
      have hextM : ∀ ℓ, ExtMutInState sc.ext (Ω₁.setAnon u (C.plug v_new)) ℓ → ExtMutInState sc.ext Ω₁ ℓ := by
        rintro ℓ ⟨hm, hloc | ⟨w, vw, hw, hvw⟩ | hab⟩
        · exact ⟨hm, Or.inl hloc⟩
        · by_cases hwu : w = u
          · subst hwu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hw
            subst hw; exact ⟨hm, Or.inr (Or.inl ⟨w, C.plug v_old, hu₁, hbm_plug_sub C ℓ hvw⟩)⟩
          · rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] at hw; exact ⟨hm, Or.inr (Or.inl ⟨w, vw, hw, hvw⟩)⟩
        · exact ⟨hm, Or.inr (Or.inr hab)⟩
      have hphys : ∀ ℓ_phys,
          stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate (Ω₁.setAnon u (C.plug v_new))
            wit.Γ_symB wit.L wit.F_loc
            (fun w => if w = u then (wit.F_anon u).plugCtx C BorShrFracMap.empty else wit.F_anon w)
            wit.F_abs ℓ_phys wit.complSyms =
          stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω₁
            wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_phys wit.complSyms := fun ℓ_phys => by
        unfold stateShrFracSumPhys; dsimp only [SymState.setAnon]; congr 1; congr 1; congr 1
        rw [os_rat_perm_sum_eq ((cspi_extTreeMap_insert_some_perm Ω₁.anons (C.plug v_new) hu₁).map _),
            os_rat_perm_sum_eq ((cspi_extTreeMap_erase_cons_perm Ω₁.anons hu₁).map _)]
        simp only [List.map_cons, List.sum_cons, ↓reduceIte, (hinv.1 ℓ_phys).1, (hinv.1 ℓ_phys).2.2]
        congr 1; refine os_rat_sum_eq (Ω₁.anons.erase u).toList _ _ fun ⟨w, vw⟩ hm => ?_
        have hne : w ≠ u := fun heq => by
          subst heq; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
        simp [hne]
      have hsym : ∀ ℓ_v,
          stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate (Ω₁.setAnon u (C.plug v_new))
            wit.Γ_symB wit.F_loc
            (fun w => if w = u then (wit.F_anon u).plugCtx C BorShrFracMap.empty else wit.F_anon w)
            wit.F_abs ℓ_v wit.complSyms =
          stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω₁
            wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms := fun ℓ_v => by
        unfold stateShrFracSumSym stateShrFracSumPhys; dsimp only [SymState.setAnon]; congr 1; congr 1; congr 1
        rw [os_rat_perm_sum_eq ((cspi_extTreeMap_insert_some_perm Ω₁.anons (C.plug v_new) hu₁).map _),
            os_rat_perm_sum_eq ((cspi_extTreeMap_erase_cons_perm Ω₁.anons hu₁).map _)]
        simp only [List.map_cons, List.sum_cons, ↓reduceIte, (hinv_sym ℓ_v).1, (hinv_sym ℓ_v).2.2]
        congr 1; refine os_rat_sum_eq (Ω₁.anons.erase u).toList _ _ fun ⟨w, vw⟩ hm => ?_
        have hne : w ≠ u := fun heq => by
          subst heq; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
        simp [hne]
      have hres : ∀ ℓ_v,
          stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) (Ω₁.setAnon u (C.plug v_new))
            id wit.F_loc
            (fun w => if w = u then (wit.F_anon u).plugCtx C BorShrFracMap.empty else wit.F_anon w)
            wit.F_abs ℓ_v =
          stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω₁
            id wit.F_loc wit.F_anon wit.F_abs ℓ_v := fun ℓ_v => by
        unfold stateResOnlyFracSum; dsimp only [SymState.setAnon]; congr 1; congr 1
        rw [os_rat_perm_sum_eq ((cspi_extTreeMap_insert_some_perm Ω₁.anons (C.plug v_new) hu₁).map _),
            os_rat_perm_sum_eq ((cspi_extTreeMap_erase_cons_perm Ω₁.anons hu₁).map _)]
        simp only [List.map_cons, List.sum_cons, ↓reduceIte, (hinv_sym ℓ_v).2.1]
        congr 1; refine os_rat_sum_eq (Ω₁.anons.erase u).toList _ _ fun ⟨w, vw⟩ hm => ?_
        have hne : w ≠ u := fun heq => by
          subst heq; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
        simp [hne]
      have hcShr : ∀ ℓ_r, SymStateContainsBorrowShr (Ω₁.setAnon u (C.plug v_new)) ℓ_r ↔
          SymStateContainsBorrowShr Ω₁ ℓ_r := fun ℓ_r => by
        constructor <;> rintro (hloc | ⟨w, vw, hw, hvw⟩ | hab)
        · exact Or.inl hloc
        · by_cases hwu : w = u
          · subst hwu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hw
            subst hw; exact Or.inr (Or.inl ⟨w, C.plug v_old, hu₁, ((hinv.2.1 ℓ_r).2.2).mp hvw⟩)
          · rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] at hw; exact Or.inr (Or.inl ⟨w, vw, hw, hvw⟩)
        · exact Or.inr (Or.inr hab)
        · exact Or.inl hloc
        · by_cases hwu : w = u
          · subst hwu; rw [hu₁] at hw; injection hw with h'; subst h'
            exact Or.inr (Or.inl ⟨w, C.plug v_new, SymState.getAnon?_setAnon_self _ _ _, ((hinv.2.1 ℓ_r).2.2).mpr hvw⟩)
          · exact Or.inr (Or.inl ⟨w, vw, by simpa [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] using hw, hvw⟩)
        · exact Or.inr (Or.inr hab)
      have hshad : ∀ ℓ_root ℓ_phys,
          RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω₁ wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_root ℓ_phys wit.complSyms →
          RootShrShadowed sc.env.krate wit.S.ownsSnapFn (Ω₁.setAnon u (C.plug v_new)) wit.Γ_symB wit.L wit.F_loc
            (fun w => if w = u then (wit.F_anon u).plugCtx C BorShrFracMap.empty else wit.F_anon w)
            wit.F_abs ℓ_root ℓ_phys wit.complSyms := by
        intro ℓ_root ℓ_phys ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩
        refine ⟨⟨fun y vy hy => (hl y vy hy).imp_right (hcShr ℓ_root).mpr, fun w vw hw => ?_,
            fun A hA => (hab A hA).imp_right (hcShr ℓ_root).mpr,
            hcp.imp_right (hcShr ℓ_root).mpr⟩,
          ⟨fun ℓ_v hne hL => by rw [hsym ℓ_v]; exact (hs ℓ_v hne hL).imp_right (hcShr ℓ_root).mpr,
           fun ℓ_v hne hL => by rw [hres ℓ_v]; exact hr ℓ_v hne hL⟩⟩
        by_cases hwu : w = u
        · subst hwu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hw
          subst hw; rw [(hinv.1 ℓ_phys).2.2]; exact (ha w (C.plug v_old) hu₁).imp_right (hcShr ℓ_root).mpr
        · rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] at hw; exact (ha w vw hw).imp_right (hcShr ℓ_root).mpr
      have hpin_an : ∀ w vw, (Ω₁.setAnon u (C.plug v_new)).getAnon? w = some vw → ∀ ℓ,
          (vw.containsLoanShr ℓ = true ∨ vw.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true := by
        intro w vw hw ℓ hlr
        by_cases hwu : w = u
        · subst hwu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hw
          subst hw; rw [(hinv.2.1 ℓ).1, (hinv.2.1 ℓ).2.1] at hlr; exact hpin₁.2.1 w (C.plug v_old) hu₁ ℓ hlr
        · rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] at hw; exact hpin₁.2.1 w vw hw ℓ hlr
      have hcsb : ∀ σ, (Ω₁.setAnon u (C.plug v_new)).containsSymB σ ↔ Ω₁.containsSymB σ := fun σ => by
        constructor <;> rintro (hloc | ⟨w, vw, hw, hvw⟩ | hab)
        · exact Or.inl hloc
        · by_cases hwu : w = u
          · subst hwu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hw
            subst hw; rw [hinv.2.2.1 σ] at hvw; exact Or.inr (Or.inl ⟨w, C.plug v_old, hu₁, hvw⟩)
          · rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] at hw; exact Or.inr (Or.inl ⟨w, vw, hw, hvw⟩)
        · exact Or.inr (Or.inr hab)
        · exact Or.inl hloc
        · by_cases hwu : w = u
          · subst hwu; rw [hu₁] at hw; injection hw with h'; subst h'
            exact Or.inr (Or.inl ⟨w, C.plug v_new, SymState.getAnon?_setAnon_self _ _ _, (hinv.2.2.1 σ).symm ▸ hvw⟩)
          · exact Or.inr (Or.inl ⟨w, vw, by simpa [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] using hw, hvw⟩)
        · exact Or.inr (Or.inr hab)
      have hlm : ∀ ℓ ty_m, hasLoanMutAt (Ω₁.setAnon u (C.plug v_new)) ℓ ty_m ↔ hasLoanMutAt Ω₁ ℓ ty_m := by
        intro ℓ ty_m; constructor <;> rintro (hloc | ⟨w, vw, hw, hvw⟩ | hab)
        · exact Or.inl hloc
        · by_cases hwu : w = u
          · subst hwu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hw
            subst hw; exact Or.inr (Or.inl ⟨w, C.plug v_old, hu₁, (hinv.2.2.2.1 ℓ ty_m).mp hvw⟩)
          · rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] at hw; exact Or.inr (Or.inl ⟨w, vw, hw, hvw⟩)
        · exact Or.inr (Or.inr hab)
        · exact Or.inl hloc
        · by_cases hwu : w = u
          · subst hwu; rw [hu₁] at hw; injection hw with h'; subst h'
            exact Or.inr (Or.inl ⟨w, C.plug v_new, SymState.getAnon?_setAnon_self _ _ _, (hinv.2.2.2.1 ℓ ty_m).mpr hvw⟩)
          · exact Or.inr (Or.inl ⟨w, vw, by simpa [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] using hw, hvw⟩)
        · exact Or.inr (Or.inr hab)
      have hallL : ∀ ℓ ∈ (Ω₁.setAnon u (C.plug v_new)).allLoans, ℓ ∈ Ω₁.allLoans := fun ℓ hmem => by
        rw [mem_allLoans_iff_containsLoan] at hmem ⊢
        rcases hmem with hloc | ⟨w, vw, hw, hvw⟩ | hab | hst
        · exact Or.inl hloc
        · by_cases hwu : w = u
          · subst hwu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hw
            subst hw; rw [cspi_plug_noLB_containsLoan_eq holdLB hnewLB C ℓ] at hvw
            exact Or.inr (Or.inl ⟨w, C.plug v_old, hu₁, hvw⟩)
          · rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] at hw; exact Or.inr (Or.inl ⟨w, vw, hw, hvw⟩)
        · exact Or.inr (Or.inr (Or.inl hab))
        · exact Or.inr (Or.inr (Or.inr hst))
      have hmutSlot : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω₁ →
          MutLoanSlotTyCoherent sc.env wit.L wit.U (Ω₁.setAnon u (C.plug v_new)) := fun hmut A₁ hA₁ e₁ he₁ ℓ v he hv => by
        obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut A₁ hA₁ e₁ he₁ ℓ v he hv
        refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty ((hlm ℓ ty).mp hty)⟩
        unfold loanMutEraseTyCompat at hcomp ⊢
        simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
        refine ⟨⟨hcomp.1.1, fun ⟨w, vw⟩ hw => ?_⟩, hcomp.2⟩
        have hw' := ((Ω₁.setAnon u (C.plug v_new)).getAnon?_eq_some_iff_mem_toList w vw).mpr hw
        by_cases hwu : w = u
        · subst hwu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hw'; subst hw'
          have hc0 := hcomp.1.2 (w, C.plug v_old) ((Ω₁.getAnon?_eq_some_iff_mem_toList w _).mp hu₁)
          exact (cspi_valLoanMutCompat_plug_noLoans hold_nl hnew_nl C).mpr hc0
        · rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] at hw'
          exact hcomp.1.2 (w, vw) ((Ω₁.getAnon?_eq_some_iff_mem_toList w vw).mp hw')
      have hno_symBTy : ∀ {σ τ} {z : SymVal}, z.hasNoSymB = true → ¬ symValContainsSymBTy σ τ z := by
        intro σ τ z hz hc; induction hc with
        | symB => simp [SymVal.hasNoSymB] at hz
        | box _ ih | borrowMut _ ih | loanShr _ ih => exact ih (by simpa [SymVal.hasNoSymB] using hz)
        | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
          simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies,
            Bool.not_eq_false] at hz
          exact ih (hz ⟨_, hm⟩)
      have hplug_symBTy : ∀ {σ τ} (C₀ : SymValCtx),
          symValContainsSymBTy σ τ (C₀.plug v_new) → symValContainsSymBTy σ τ (C₀.plug v_old) := by
        intro σ τ C₀ hc; induction C₀ with
        | hole => exact False.elim (hno_symBTy hnewSymB hc)
        | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
          cases hc; rename_i h1
          first | exact .box (ih h1) | exact .borrowMut (ih h1) | exact .loanShr (ih h1)
        | tuple pre C' post ih | variant _ _ _ pre C' post ih | array _ pre C' post ih | slice _ pre C' post ih =>
          cases hc; rename_i h1 hm
          rw [List.mem_append, List.mem_cons] at hm
          rcases hm with hm1 | rfl | hm2
          · have hm' : _ ∈ pre ++ C'.plug v_old :: post := List.mem_append_left _ hm1
            first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
          · have hm' : C'.plug v_old ∈ pre ++ C'.plug v_old :: post := List.mem_append_right _ (.head _)
            have h1' := ih h1
            first | exact .tuple hm' h1' | exact .variant hm' h1' | exact .array hm' h1' | exact .slice hm' h1'
          · have hm' : _ ∈ pre ++ C'.plug v_old :: post := List.mem_append_right _ (.tail _ hm2)
            first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
      have hprojCoh : ProjSlotTyCoherent Ω₁ → ProjSlotTyCoherent (Ω₁.setAnon u (C.plug v_new)) := by
        intro hp _ _ _ _ h1 h2
        have hsub : ∀ σ r τ, SymStateProjTyAt (Ω₁.setAnon u (C.plug v_new)) σ r τ →
            SymStateProjTyAt Ω₁ σ r τ := by
          rintro σ r τ (hab | ⟨hloc | ⟨w, vw, hw, hvw⟩ | hab, hreg⟩)
          · exact Or.inl hab
          · exact Or.inr ⟨Or.inl hloc, hreg⟩
          · by_cases hwu : w = u
            · subst hwu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hw
              subst hw; exact Or.inr ⟨Or.inr (Or.inl ⟨w, C.plug v_old, hu₁, hplug_symBTy C hvw⟩), hreg⟩
            · rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] at hw
              exact Or.inr ⟨Or.inr (Or.inl ⟨w, vw, hw, hvw⟩), hreg⟩
          · exact Or.inr ⟨Or.inr (Or.inr hab), hreg⟩
        exact hp _ _ _ _ (hsub _ _ _ h1) (hsub _ _ _ h2)
      exact ⟨hhs, hhm, hextM, hphys, hsym, hres, hcShr, hshad, hpin₁.1, hpin_an, hcsb, hlm, hallL, hmutSlot, hprojCoh⟩
  rcases hhole_invs with ⟨hhost_shr_iff, hhost_mut_iff, hextMut_sub, hphys_eq, hsym_eq, _hres_eq,
    _hcontainShr_iff, hshadow_tr, hpin_loc₂, hpin_an₂, hcsb_iff, hloanMutAt_iff, hallLoans_sub,
    hmutSlot_tr, hprojCoh_tr⟩
  have hroot_sub : ∀ ℓ, IsExtPhysicalRootLoan sc.ext Ω₂ sc.sglob ℓ →
      IsExtPhysicalRootLoan sc.ext Ω₁ sc.sglob ℓ := by
    rintro ℓ (hs | ⟨eg, heg, heq_l, hst⟩ | hm | he)
    · exact Or.inl ((hhost_shr_iff ℓ).mp hs)
    · exact Or.inr (Or.inl ⟨eg, heg, heq_l, by rw [← hgetStat_eq ℓ]; exact hst⟩)
    · exact Or.inr (Or.inr (Or.inl ((hhost_mut_iff ℓ).mp hm)))
    · exact Or.inr (Or.inr (Or.inr (hextMut_sub ℓ he)))
  have hinj₂ : ExtRootLoanMapInj sc.ext Ω₂ sc.sglob wit.L :=
    { staticId := fun eg heg ty hst => hinj₁.staticId eg heg ty (by rw [← hgetStat_eq]; exact hst)
      rootInj := fun ℓ₁ ℓ₂ h1 h2 heq => hinj₁.rootInj ℓ₁ ℓ₂ (hroot_sub ℓ₁ h1) (hroot_sub ℓ₂ h2) heq
      nonStaticDisj := fun ℓ hns₀ eg heg =>
        hinj₁.nonStaticDisj ℓ
          (hns₀.elim (fun h1 => Or.inl ((hhost_shr_iff ℓ).mp h1))
            (fun h23 => Or.inr (h23.imp (hhost_mut_iff ℓ).mp (hextMut_sub ℓ)))) eg heg
      symAbsPhysDisj := fun ℓ₁ ℓ₂ hs ha =>
        hinj₁.symAbsPhysDisj ℓ₁ ℓ₂ ((hhost_shr_iff ℓ₁).mp hs) (by simpa [AbsHostedLoanShr, habs_eq] using ha) }
  obtain ⟨ledger₂, hLedTrans, hsn_eq, hled_entries⟩ := cspi_localLedger_transport
    (Γ₂ := Γ') (Ω₂ := Ω₂) (F_loc₂ := F_loc₂) (F_anon₂ := F_anon₂) wit.ledger
    (fun e _ =>
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap
        ownSnapRel := e.ownSnapRel
        hosted := (cspi_hole_write_preserves_loanShr_read hns hread hold_nl hnew_nl hwrite e.ℓ_root e.snap).mpr e.hosted
        hL := e.hL, hS := e.hS
        hsum := by rw [hphys_eq e.ℓ_phys]; exact e.hsum
        hshadow := hshadow_tr e.ℓ_root e.ℓ_phys e.hshadow
        unshareWand := e.unshareWand
        ownSnapToFrac := fun v' =>
          (e.ownSnapToFrac v').trans (OwnValLoanFrac_congr_ctx sc.env γt (fun _ _ => rfl)
            (fun σ hs => by
              obtain ⟨h_e, hr_e⟩ := e.hosted
              exact (hΓ_Ω₁ σ (Or.inl (cspi_symHole_read_containsSym hr_e (by simp only [SymVal.containsSym]; exact hs)))).symm)
            (fun _ _ => rfl)
            (fun σ₀ entry _ hg =>
              ⟨fun _ _ => rfl,
               fun σ' hs' => (hΓ_Ω₁ σ' (Or.inr ⟨σ₀, entry, Or.inl hg, hs'⟩)).symm,
               fun _ _ => rfl⟩)
            (fun _ _ => rfl) (fun _ _ => rfl)).1 })
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun ℓ h => (hhost_shr_iff ℓ).mp h)
  obtain ⟨absLedger₂, hAbsTrans, habs_entries⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω₂)
    (F_loc₂ := F_loc₂) (F_anon₂ := F_anon₂) (F_abs₂ := wit.F_abs)
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms)
    (fun ℓ ha => by simpa [AbsHostedLoanShr, habs_eq] using ha)
    (fun e _ => e.hL) (fun e _ => e.hS)
    (fun e _ ha => by rw [habs_eq]; exact e.hosted)
    (fun e _ A hA => e.hq_tot A (habs_eq ▸ hA))
    (fun e _ => congrArg (· + wit.callShrBag.cancelledFracSym e.ℓ_root) (hsym_eq e.ℓ_root))
  have hqret₂ : ∀ e' ∈ ledger₂.entries, e'.q_ret.isSome = true := fun e' he' => by
    obtain ⟨e, he, rfl⟩ := hled_entries e' he'; exact hqret₁ e he
  have hlocSide₂ : wit.localShrSide.Covers ledger₂ (some wit.callShrBag.addrPins) :=
    hlocSide₁.transport_ledger fun e' he' => by
      obtain ⟨e, he, rfl⟩ := hled_entries e' he'
      exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have habsSide₂ : wit.absShrSide.Covers
      (absLedger₂.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) :=
    ⟨fun p hp => by
      simp only [List.mem_map] at hp; rcases hp with ⟨e', he', rfl⟩
      obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_entries e' he'
      obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide₁.1 (e.aid, e.ℓ_root, e.ℓ_phys, e.pin) (List.mem_map_of_mem he)
      exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩,
     habsSide₁.2⟩
  have hwandWf : ∀ ws, CallShrWandsBag.WandListWf Ω₁ ws wit.callShrBag.relays →
      CallShrWandsBag.WandListWf Ω₂ ws wit.callShrBag.relays := by
    intro ws; induction ws with
    | nil => exact id
    | cons w ws' ih =>
      unfold CallShrWandsBag.WandListWf; rw [habs_eq]
      exact fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, ih h9⟩
  have hfAbsFree₂ : CallShrWandsBag.fAbsFreeCoherent Ω₂ wit.F_abs wit.F_abs_free wit.callShrBag :=
    ⟨by rw [habs_eq]; exact hfAbsFree₁.1,
     ⟨hfAbsFree₁.2.1.1, fun r hr =>
       ⟨fun hc => (hfAbsFree₁.2.1.2 r hr).1
          ((mem_allLoans_iff_containsLoan _ _).mp (hallLoans_sub _ ((mem_allLoans_iff_containsLoan _ _).mpr hc))),
        (hfAbsFree₁.2.1.2 r hr).2⟩⟩,
     by rw [habs_eq]; exact hfAbsFree₁.2.2.1,
     hwandWf _ hfAbsFree₁.2.2.2⟩
  have hpin₂ : AllShrRefLoansPinned Ω₂ wit.Γ_symB wit.S wit.L (ledger₂.entries.map (·.snap)) wit.complSyms :=
    ⟨hpin_loc₂, hpin_an₂, habs_eq ▸ hpin₁.2.2.1,
     fun σ e hc hg => hpin₁.2.2.2.1 σ e (hc.imp_left (hcsb_iff σ).mp) hg,
     hsn_eq ▸ hpin₁.2.2.2.2⟩
  have hwire₂ : CharonWireCoherent Ω₂ env_exec.innerOrigin wit.ectx :=
    hwire₁.perm (habs_eq ▸ List.Perm.rfl)
  have huns₂ : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω₂ :=
    ⟨fun ℓ e₁ e₂ len ⟨hmemL, ℓ_arr, e_arr, len_arr, hm, hL⟩ =>
      huns₁.1 ℓ e₁ e₂ len ⟨hallLoans_sub ℓ hmemL, ℓ_arr, e_arr, len_arr, (hloanMutAt_iff ℓ_arr _).mp hm, hL⟩,
     fun ℓ_arr e_arr len_arr hm hU A hA =>
      huns₁.2.1 ℓ_arr e_arr len_arr ((hloanMutAt_iff ℓ_arr _).mp hm) hU A (by rw [habs_eq] at hA; exact hA),
     fun ℓ e_arr len_arr n hm => huns₁.2.2.1 ℓ e_arr len_arr n ((hloanMutAt_iff ℓ _).mp hm),
     fun ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ h1 h2 =>
      huns₁.2.2.2 ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ ((hloanMutAt_iff ℓ₁ _).mp h1) ((hloanMutAt_iff ℓ₂ _).mp h2)⟩
  obtain ⟨dynStatRes₂, hDynTrans⟩ := wit.dynStatRes.transport_congr
    (vals₂ := env_exec.vals) (Ω₂ := Ω₂) (hstatUniq := wit.dynStatRes.statUniq)
    (fun ℓ ty h _ => by rw [← hgetStat_eq ℓ]; exact h) (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun _ e _ => e.hstat)
  let statRes₂ : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω₂.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries
      nodupLoans := wit.statRes.nodupLoans
      staticL := wit.statRes.staticL
      inView := fun x hx => by
        have h0 := wit.statRes.inView x hx
        rw [crateStaticView_getStaticLoan?_eq_some_iff] at h0 ⊢
        exact ⟨(hgetStat_eq x.1.1).trans h0.1, h0.2⟩
      covers := fun ℓ ty h => wit.statRes.covers ℓ ty (by
        rw [crateStaticView_getStaticLoan?_eq_some_iff] at h ⊢
        exact ⟨(hgetStat_eq ℓ).symm.trans h.1, h.2⟩) }
  let wit₂ : CharonStateWit sc γt Ω₂ env_exec :=
    { L := wit.L, Γ := Γ', Γ_symB := wit.Γ_symB, vals_symB := vals_symB', S := wit.S
      anonTy? := wit.anonTy?, anonApp? := wit.anonApp?
      F_loc := F_loc₂, F_anon := F_anon₂, F_abs := wit.F_abs
      complSyms := wit.complSyms, llbcLoc := llbcLoc₂, llbcAnon := llbcAnon₂
      slotRes := wit.slotRes, U := wit.U, ectx := wit.ectx, edges := wit.edges
      shrReqs := wit.shrReqs, loanTy? := wit.loanTy?
      ledger := ledger₂, absLedger := absLedger₂, statRes := statRes₂
      dynStatRes := dynStatRes₂, extShrRetired := wit.extShrRetired
      localShrSide := wit.localShrSide, absShrSide := wit.absShrSide, placePin := wit.placePin
      slotResWit := wit.slotResWit, Γ_symB_free := wit.Γ_symB_free, F_abs_free := wit.F_abs_free
      callShrBag := wit.callShrBag, callShrBagRetPinned := wit.callShrBagRetPinned
      callShrBagParkedPinned := wit.callShrBagParkedPinned
      callShrSubpinsPinned := wit.callShrSubpinsPinned
      extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub }
  refine ⟨wit₂, rfl, rfl, rfl, ?_⟩
  iintro #Hsglob Hloc₂ Han₂ Hpoly₂ HanMut₁ #Hbdp₂ Hdag₁ Hshr₁ Hbag Hled Habs Hstat Hdyn Hcomp #Hlb Hret
  -- Transport `AnonMutPayloads` from `Ω₁` to `Ω₂`:
  have hanMut_tr :
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₁ env_exec wit.anonApp? wit.llbcAnon ⊢@{IProp GF}
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₂ env_exec wit.anonApp? llbcAnon₂ := by
    have hev_tr : ∀ {w τ a},
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env_exec.vals w τ a →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ env_exec.vals w τ a := fun hev =>
      cspi_evalSymVal_congr_loanShr_pres
        (fun ℓ t₁ snap hf₁ ht₁ hr₁ =>
          cspi_findLoanShr_preserves_snap_of_noLoans_write hns hread hold_nl hnew_nl hwrite ℓ t₁ snap hf₁ ht₁ hr₁)
        (fun ℓ _ _ hs => (hgetStat_eq ℓ).trans hs)
        (fun _ _ _ h' => h') (fun _ _ _ h' => h') hev
    cases h with
    | localHole x C =>
      have han_eq : Ω₂.anons = Ω₁.anons := by
        simp only [SymHole.write?] at hwrite
        cases hx : Ω₁.getLocal? x <;> simp [hx] at hwrite
        rename_i s; cases s <;> simp at hwrite
        rw [← hwrite.2]; rfl
      exact cspi_anonMutPayloads_congr_eval han_eq rfl
        (fun u _ _ => by
          obtain ⟨t_u, hap⟩ | hap : (∃ t_u, wit.anonApp? u = some t_u) ∨ wit.anonApp? u = none := by
            cases wit.anonApp? u with
            | some t => exact Or.inl ⟨t, rfl⟩
            | none => exact Or.inr rfl
          · exact Or.inl ⟨t_u, hap⟩
          · rcases hanonMode u with ⟨C', hC'⟩ | hll
            · cases hC'
            · exact Or.inr ⟨rfl, hap, hap, hll⟩)
        (fun _ hev => hev_tr hev) (fun _ _ _ => rfl)
    | anonHole u C =>
      obtain ⟨t_u, htu⟩ := hanonAppModeB u C rfl
      have hu_eq : ∃ v₀, Ω₁.getAnon? u = some v₀ ∧ Ω₂ = Ω₁.setAnon u (C.plug v_new) := by
        simp only [SymHole.read?, SymHole.write?] at hread hwrite
        cases hu : Ω₁.getAnon? u <;> simp [hu] at hread hwrite
        rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
        exact ⟨C.plug v_old, rfl, hwrite.2.symm⟩
      rcases hu_eq with ⟨v₀, hu₁, rfl⟩
      unfold AnonMutPayloads
      have hp1 := cspi_extTreeMap_erase_cons_perm Ω₁.anons hu₁
      have hp2 := cspi_extTreeMap_insert_some_perm Ω₁.anons (C.plug v_new) hu₁
      refine (BigSepL.bigSepL_perm hp1).mp.trans ((BI.sep_mono
        (by dsimp only; unfold AnonMutSlot; rw [htu]; cases wit.anonTy? u <;> exact .rfl)
        (BigSepL.bigSepL_mono fun {_} {p} hget => ?_)).trans (BigSepL.bigSepL_perm hp2).mpr)
      rcases p with ⟨w, vw⟩
      have hm := List.mem_of_getElem? hget
      have hne : w ≠ u := fun heq => by
        subst heq; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
      cases hap : wit.anonApp? w with
      | some t_w => dsimp only; unfold AnonMutSlot; rw [hap]; cases wit.anonTy? w <;> exact .rfl
      | none =>
        have hll_w : llbcAnon₂ w = wit.llbcAnon w := by
          rcases hanonMode w with ⟨C', hC'⟩ | hll
          · injection hC' with h1 _; exact absurd h1.symm hne
          · exact hll
        dsimp only; unfold AnonMutSlot; rw [hap, hll_w]
        cases wit.anonTy? w with
        | none => exact .rfl
        | some τ_a =>
          exact AnonValMutPayloads_congr_eval sc.env sc.ctx sc.bridge γt wit.U
            sc.opaqueAdts sc.sglobSig (Ω₁ := Ω₁) (Ω₂ := Ω₁.setAnon u (C.plug v_new))
            (env_exec₁ := env_exec) (env_exec₂ := env_exec)
            (slotRes₁ := wit.slotRes) (slotRes₂ := wit.slotRes)
            (placePin₁ := wit.placePin) (placePin₂ := wit.placePin)
            (v := vw) τ_a (wit.llbcAnon w)
            (fun _ _ => rfl) (fun _ _ _ => .rfl) (fun _ _ _ hev => hev_tr hev)
            (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl)
  -- Transport `InterpAbsDag` from `(Ω₁, wit.Γ)` to `(Ω₂, Γ')`:
  irevert Hdag₁; unfold InterpAbsDag; iintro ⟨%⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
  have hdag_repack : ([∗list] A ∈ Ω₁.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω₁ env_exec := by
    iintro Hlist; unfold InterpAbsDag; isplitr
    · ipureintro; exact ⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩
    · iexact Hlist
  ihave Hdag0 := hdag_repack $$ HdagL
  ihave Hdag' := (InterpAbsDag_congr_ctx wit.Γ Γ' wit.Γ_symB wit.Γ_symB wit.S wit.S
    (fun _ _ => rfl) hsr_d) $$ Hdag0
  unfold CharonStateInterpBody
  isplitr; · ipureintro; exact hwf₂
  isplitr; · ipureintro; exact hcoh₂
  isplitr; · ipureintro; exact hinj₂
  isplitr; · ipureintro; exact ⟨hwire₂, hpin₂, huns₂, hleaf₂, hqret₂, hlocSide₂, habsSide₂, hsymBFree₁, hfAbsFree₂, hextPin₂⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc₂]; · iexact Hloc₂
  isplitl [Han₂]; · iexact Han₂
  isplitl [Hpoly₂]; · iexact Hpoly₂
  isplitl [HanMut₁]; · iapply hanMut_tr; iexact HanMut₁
  isplitr; · iexact Hbdp₂
  isplitl [Hdag']
  · irevert Hdag'; unfold InterpAbsDag; iintro ⟨%_, Hl⟩
    isplitr
    · ipureintro
      exact ⟨by dsimp only [wit₂]; unfold EdgeResCtxWF SymState.AbsIdFresh SymState.containsAbsId at hwc_d ⊢; simpa only [habs_eq] using hwc_d,
        by dsimp only [wit₂]; unfold HandoffEdgesWF at hwe_d ⊢; simpa only [habs_eq] using hwe_d,
        hEnv_d, hprojCoh_tr hcoh_d,
        hmutSlot_tr hmut_d, hsr_d.mono_active hallLoans_sub,
        fun aid ha => hfr_d aid (by unfold SymState.AbsIdFresh SymState.containsAbsId at ha ⊢; simpa only [← habs_eq] using ha),
        fun ℓ hm => hio_d ℓ (hallLoans_sub ℓ hm),
        by simpa only [habs_eq] using hwu_d,
        by simpa only [habs_eq] using hru_d⟩
    · rw [habs_eq]; iexact Hl
  isplitl [Hshr₁]
  · ihave Hshr' := (InterpAbsShrDagEager_congr_ctx wit.Γ Γ' wit.Γ_symB_free wit.Γ_symB_free wit.S wit.S
      (fun _ _ => rfl)
      (fun A hA e he σ hs =>
        (hΓ_Ω₁ σ (Or.inl (cspi_containsSym_imp_mem_allSyms (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hs⟩⟩))))).symm)
      (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ σ entry _ hg =>
        ⟨fun _ _ => rfl,
         fun σ' hs' => (hΓ_Ω₁ σ' (Or.inr ⟨σ, entry, Or.inr hg, hs'⟩)).symm,
         fun _ _ => rfl⟩)
      (fun _ _ _ _ _ _ => rfl)).1 $$ Hshr₁
    irevert Hshr'; unfold InterpAbsShrDagEager SymState.AbsIdFresh SymState.containsAbsId; simp only [habs_eq]; dsimp only [wit₂]; iintro H'; iexact H'
  isplitl [Hbag]; · iexact Hbag
  isplitl [Hled]; · iapply hLedTrans; iexact Hled
  isplitl [Habs]; · iapply hAbsTrans; iexact Habs
  isplitl [Hstat]; · dsimp only [wit₂, statRes₂, StaticShrLoanReserve.inv]; iexact Hstat
  isplitl [Hdyn]; · iapply hDynTrans; iexact Hdyn
  iframe Hcomp Hlb Hret

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Sealed `CharonStateInterp` local-hole specialization of `cspi_reassemble_stateInterpBody_hole_noLB`. -/
theorem cspi_reassemble_stateInterp_localHole_noLB
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω₁ Ω₂ : SymState} (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω₁ env_exec)
    {x : LocalId} {C : SymValCtx} {v_old v_new : SymVal}
    {Γ' : SymValTypedEnv T GF Eff pc} {vals_symB' : SymValEnv sc.ctx}
    {llbcLoc₂ : LocalId → LLBCVal} {llbcAnon₂ : LLBC.Unnamed → LLBCVal}
    {extPinHook : CharonExtPinHook T GF sc}
    (hwf₁ : StateWF krate sc.opaqueAdts sc.ext Ω₁)
    (hwf₂ : StateWF krate sc.opaqueAdts sc.ext Ω₂)
    (hcoh₂ : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω₂ Γ' wit.Γ_symB wit.S wit.L env_exec vals_symB' wit.extShrLoans)
    (hleaf₂ : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω₂ Γ' wit.Γ_symB vals_symB' env_exec)
    (hΓ_Ω₁ : ∀ σ, (σ ∈ Ω₁.allSyms ∨
      ∃ s_b entry, (wit.Γ_symB.get? s_b = some entry ∨ wit.Γ_symB_free.get? s_b = some entry) ∧
        (entry.valSym.containsSym σ = true ∨ entry.inner.containsPlainSym σ = true)) →
      Γ'.get? σ = wit.Γ.get? σ)
    (hns : C.insideLoanShr = false)
    (hread : (SymHole.localHole x C).read? Ω₁ = some v_old)
    (holdLB : v_old.hasNoLoansOrBorrows = true)
    (hnewLB : v_new.hasNoLoansOrBorrows = true)
    (hnewSymB : v_new.hasNoSymB = true)
    (hwrite : (SymHole.localHole x C).write? Ω₁ v_new = some Ω₂)
    (hanonEq : ∀ u, llbcAnon₂ u = wit.llbcAnon u)
    (hinj₁ : ExtRootLoanMapInj sc.ext Ω₁ sc.sglob wit.L)
    (hwire₁ : CharonWireCoherent Ω₁ env_exec.innerOrigin wit.ectx)
    (hpin₁ : AllShrRefLoansPinned Ω₁ wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (huns₁ : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω₁)
    (hqret₁ : ∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true)
    (hlocSide₁ : wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins))
    (habsSide₁ : wit.absShrSide.Covers
      (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins))
    (hsymBFree₁ : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag)
    (hfAbsFree₁ : CallShrWandsBag.fAbsFreeCoherent Ω₁ wit.F_abs wit.F_abs_free wit.callShrBag)
    (hextPin₂ : extPinHook Ω₂ wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    let F_loc₂ := fun y => if y = x then (wit.F_loc x).plugCtx C BorShrFracMap.empty else wit.F_loc y
    sc.sglob.inv -∗
    OwnLocalSlots sc.env wit.L Γ' wit.Γ_symB wit.S γt γf fr
      sc.localTy? sc.localPty? sc.argCount F_loc₂ sc.dropRoot? llbcLoc₂ Ω₂ -∗
    OwnAnonSlots sc.env wit.L Γ' wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon₂ Ω₂ -∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon₂ Ω₂ -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₁ env_exec wit.anonApp? wit.llbcAnon -∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc₂ llbcAnon₂ Ω₂ -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω₁ env_exec -∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω₁ -∗
    wit.callShrBag.inv -∗
    wit.ledger.inv -∗
    wit.absLedger.inv -∗
    wit.statRes.inv -∗
    wit.dynStatRes.inv -∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms -∗
    LoanPlaceBounds T wit.loanTy? -∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx -∗
    CharonStateInterp sc γt γf fr Ω₂ env_exec extPinHook := by
  intro F_loc₂
  obtain ⟨wit₂, _, _, _, hwand⟩ :=
    cspi_reassemble_stateInterpBody_hole_noLB (h := .localHole x C) (llbcLoc₂ := llbcLoc₂) (llbcAnon₂ := llbcAnon₂)
      γt γf fr env_exec wit hwf₁ hwf₂ hcoh₂ hleaf₂ hΓ_Ω₁ hns hread holdLB hnewLB hnewSymB hwrite
      (fun u => Or.inr (hanonEq u)) (fun _ _ h => by cases h)
      hinj₁ hwire₁ hpin₁ huns₁ hqret₁ hlocSide₁ habsSide₁ hsymBFree₁ hfAbsFree₁ hextPin₂
  iintro Hs Hloc Han Hpoly HanM Hbdp Hdag Hshr Hbag Hled Habs Hst Hdy Hc Hlb Hret
  iapply (CharonStateInterp_intro wit₂)
  iapply hwand $$ Hs Hloc Han Hpoly HanM Hbdp Hdag Hshr Hbag Hled Habs Hst Hdy Hc Hlb Hret

/-! ### 1.2 `cspi_readTarget_loanShr_unique` & `SymEnvCoherence` Across Plain Hole Writes -/

private theorem cspi_extract_loanShr_count_pos (ℓ : LLBC.Loan) :
    ∀ (C : SymValCtx) (v snap : SymVal),
      C.extract? v = some (.loanShr ℓ snap) →
      1 ≤ (shrLoansInVal v).count ℓ := by
  intro C v snap he; rw [SymValCtx.extract?_eq_some_iff] at he; subst he
  rw [(shrLoansInVal_plug_perm C (.loanShr ℓ snap)).count_eq ℓ, shrLoansInVal_loanShr,
      List.count_append, List.count_cons_self]
  omega

private theorem cspi_extract_loanShr_unique_in_val (ℓ : LLBC.Loan) :
    ∀ (C₁ : SymValCtx) {v s₁ s₂ : SymVal} {C₂ : SymValCtx},
      (shrLoansInVal v).count ℓ ≤ 1 →
      C₁.extract? v = some (.loanShr ℓ s₁) →
      C₂.extract? v = some (.loanShr ℓ s₂) →
      s₁ = s₂ := by
  intro C₁; induction C₁ with
  | hole =>
    intro v s₁ s₂ C₂ hcnt he₁ he₂
    simp only [SymValCtx.extract?, Option.some.injEq] at he₁; subst he₁
    cases C₂ with
    | hole => simp only [SymValCtx.extract?, Option.some.injEq, SymVal.loanShr.injEq] at he₂; exact he₂.2
    | loanShr ℓ₂ C₂' =>
      by_cases hbeq : (ℓ₂ == ℓ) = true
      · simp only [SymValCtx.extract?, hbeq, ↓reduceIte] at he₂
        have hp := cspi_extract_loanShr_count_pos ℓ C₂' s₁ s₂ he₂
        rw [shrLoansInVal_loanShr, List.count_cons_self] at hcnt; omega
      · simp [SymValCtx.extract?, hbeq] at he₂
    | _ => simp [SymValCtx.extract?] at he₂
  | loanShr ℓ' C₁' ih =>
    intro v s₁ s₂ C₂ hcnt he₁ he₂
    cases v <;> simp [SymValCtx.extract?] at he₁
    rename_i ℓ₀ sn₀; rcases he₁ with ⟨rfl, he₁'⟩
    cases C₂ with
    | hole =>
      simp only [SymValCtx.extract?, Option.some.injEq, SymVal.loanShr.injEq] at he₂
      rcases he₂ with ⟨rfl, rfl⟩
      have hp := cspi_extract_loanShr_count_pos ℓ' C₁' sn₀ s₁ he₁'
      rw [shrLoansInVal_loanShr, List.count_cons_self] at hcnt; omega
    | loanShr ℓ₂ C₂' =>
      by_cases hbeq : (ℓ₂ == ℓ') = true
      · simp only [SymValCtx.extract?, hbeq, ↓reduceIte] at he₂
        rw [shrLoansInVal_loanShr, List.count_cons] at hcnt; exact ih (by omega) he₁' he₂
      · simp [SymValCtx.extract?, hbeq] at he₂
    | _ => simp [SymValCtx.extract?] at he₂
  | box C₁' ih | borrowMut _ C₁' ih =>
    intro v s₁ s₂ C₂ hcnt he₁ he₂
    cases v <;> simp [SymValCtx.extract?] at he₁
    all_goals
      try (rcases he₁ with ⟨rfl, he₁⟩)
      cases C₂ <;> simp [SymValCtx.extract?] at he₂
      try (rcases he₂ with ⟨_, he₂⟩)
      exact ih (by simpa [shrLoansInVal] using hcnt) he₁ he₂
  | tuple p₁ C₁' q₁ ih | variant _ _ _ p₁ C₁' q₁ ih
  | array _ p₁ C₁' q₁ ih | slice _ p₁ C₁' q₁ ih =>
    intro v s₁ s₂ C₂ hcnt he₁ he₂
    have hflat_le : ∀ (xs : List SymVal),
        ∀ (pa : List SymVal) (m₁ : SymVal) (qa : List SymVal),
          xs = pa ++ m₁ :: qa →
          (shrLoansInVal m₁).count ℓ ≤ (xs.flatMap shrLoansInVal).count ℓ ∧
          (∀ (pb : List SymVal) (m₂ : SymVal) (qb : List SymVal),
            xs = pb ++ m₂ :: qb → pa.length < pb.length →
            (shrLoansInVal m₁).count ℓ + (shrLoansInVal m₂).count ℓ ≤ (xs.flatMap shrLoansInVal).count ℓ) := by
      intro xs pa m₁ qa h1; subst h1
      refine ⟨by simp [List.flatMap_append, List.flatMap_cons, List.count_append]; omega, ?_⟩
      intro pb m₂ qb h2 hlt
      have hg := congrArg (·[pb.length]?) h2
      obtain ⟨k, hk⟩ : ∃ k, pb.length - pa.length = k + 1 := ⟨pb.length - pa.length - 1, by omega⟩
      rw [List.getElem?_append_right (Nat.le_of_lt hlt), hk, List.getElem?_cons_succ,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hg
      obtain ⟨qa₁, qa₂, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hg)
      simp [List.flatMap_append, List.flatMap_cons, List.count_append]; omega
    cases v <;> simp [SymValCtx.extract?, Option.bind_eq_some_iff] at he₁
    all_goals
      try (replace he₁ := And.right he₁)
      rcases he₁ with ⟨m₁, hsp₁, hex₁⟩
      have hfs₁ := matchListAround?_eq_some_iff.mp hsp₁
      cases C₂ <;> simp [SymValCtx.extract?, Option.bind_eq_some_iff] at he₂
      rename_i p₂ C₂' q₂
      try (replace he₂ := And.right he₂)
      rcases he₂ with ⟨m₂, hsp₂, hex₂⟩
      have hfs₂ := matchListAround?_eq_some_iff.mp hsp₂
      have hcnt_fs : ((p₁ ++ m₁ :: q₁).flatMap shrLoansInVal).count ℓ ≤ 1 := by
        rw [← hfs₁]; simpa [shrLoansInVal] using hcnt
      by_cases hlen_eq : p₁.length = p₂.length
      · have hcomb : p₁ ++ m₁ :: q₁ = p₂ ++ m₂ :: q₂ := hfs₁.symm.trans hfs₂
        obtain ⟨_, hcons⟩ := List.append_inj hcomb hlen_eq
        injection hcons with hm_eq _
        subst hm_eq
        exact ih (Nat.le_trans (hflat_le _ p₁ m₁ q₁ rfl).1 hcnt_fs) hex₁ hex₂
      · exfalso
        have hp₁ := cspi_extract_loanShr_count_pos ℓ C₁' m₁ s₁ hex₁
        have hp₂ := cspi_extract_loanShr_count_pos ℓ C₂' m₂ s₂ hex₂
        rcases Nat.lt_or_gt_of_ne hlen_eq with hlt | hgt
        · have hsum := (hflat_le _ p₁ m₁ q₁ rfl).2 p₂ m₂ q₂ (hfs₁.symm.trans hfs₂) hlt; omega
        · have hsum := (hflat_le _ p₂ m₂ q₂ (hfs₁.symm.trans hfs₂)).2 p₁ m₁ q₁ rfl hgt; omega

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Any two `isHoleTarget` reads of `.loanShr ℓ _` in a `StateWF` state `Ω` agree on `snap`. -/
theorem cspi_readTarget_loanShr_unique
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    {ℓ : LLBC.Loan} {t₁ t₂ : SymReadTarget} {s₁ s₂ : SymVal}
    (ht₁ : t₁.isHoleTarget = true) (ht₂ : t₂.isHoleTarget = true)
    (hr₁ : t₁.read? Ω = some (.loanShr ℓ s₁)) (hr₂ : t₂.read? Ω = some (.loanShr ℓ s₂)) :
    s₁ = s₂ := by
  have hdef : Ω.allLoanDefs.count ℓ ≤ 1 :=
    (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.partialWF.uniqueLoanDefs ℓ
  rw [SymState.count_allLoanDefs_eq] at hdef
  have hloc_pos : ∀ y vy (Cy : SymValCtx) sn, Ω.getLocal? y = some (.live vy) →
      Cy.extract? vy = some (SymVal.loanShr ℓ sn) →
      (shrLoansInVal vy).count ℓ ≥ 1 ∧
      (shrLoansInVal vy).count ℓ + ((Ω.locals.erase y).toList.flatMap (fun p => p.2.shrLoans)).count ℓ =
        (Ω.locals.toList.flatMap (fun p => p.2.shrLoans)).count ℓ := by
    intro y vy Cy sn hy hex
    have hb := count_flatMap_extTreeMap_erase Ω.locals LocalSlot.shrLoans y ℓ
    simp only [SymState.getLocal?] at hy; rw [hy] at hb
    exact ⟨cspi_extract_loanShr_count_pos ℓ Cy vy sn hex, by
      dsimp only at hb
      have hv_eq : (LocalSlot.live vy).shrLoans = shrLoansInVal vy := rfl
      rw [hv_eq] at hb; omega⟩
  have han_pos : ∀ u vu (Cu : SymValCtx) sn, Ω.getAnon? u = some vu →
      Cu.extract? vu = some (SymVal.loanShr ℓ sn) →
      (shrLoansInVal vu).count ℓ ≥ 1 ∧
      (shrLoansInVal vu).count ℓ + ((Ω.anons.erase u).toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ =
        (Ω.anons.toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ := by
    intro u vu Cu sn hu hex
    have hb := count_flatMap_extTreeMap_erase Ω.anons shrLoansInVal u ℓ
    simp only [SymState.getAnon?] at hu; rw [hu] at hb; dsimp only at hb
    exact ⟨cspi_extract_loanShr_count_pos ℓ Cu vu sn hex, by omega⟩
  have habs_entry_shr_le : ∀ (en : AbsProjEntry) (ve : SymVal),
      en.val? = some ve → (shrLoansInVal ve).count ℓ ≤ (shrLoansInAbsEntry en).count ℓ := by
    intro en ve hve; cases en <;> simp [AbsProjEntry.val?] at hve
    all_goals subst hve; simp [shrLoansInAbsEntry, shrLoansInVal]
  have habs_pos : ∀ aid (idx : Nat) (Ca : SymValCtx) sn A (en : AbsProjEntry) ve,
      Ω.findAbs? aid = some A → A.entries[idx]? = some en → en.val? = some ve →
      Ca.extract? ve = some (SymVal.loanShr ℓ sn) →
      (shrLoansInVal ve).count ℓ ≥ 1 ∧
      (shrLoansInVal ve).count ℓ ≤ (shrLoansInAbs A).count ℓ ∧
      (shrLoansInAbs A).count ℓ ≤ (Ω.abs.flatMap shrLoansInAbs).count ℓ := by
    intro aid idx Ca sn A en ve hfa hen hve hex
    obtain ⟨pa, qa, hA_eq⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa)
    obtain ⟨pe, qe, he_eq⟩ := List.append_of_mem (List.mem_of_getElem? hen)
    refine ⟨cspi_extract_loanShr_count_pos ℓ Ca ve sn hex, ?_, ?_⟩
    · unfold shrLoansInAbs; rw [he_eq]
      have hle := habs_entry_shr_le en ve hve
      simp [List.flatMap_append, List.flatMap_cons, List.count_append]; omega
    · rw [hA_eq]; simp [List.flatMap_append, List.flatMap_cons, List.count_append]; omega
  cases t₁ with
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₁
  | symHole h₁ =>
    cases h₁ with
    | localHole y₁ C₁ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr₁
      cases hy₁ : Ω.getLocal? y₁ <;> simp [hy₁] at hr₁
      rename_i sl₁; cases sl₁ <;> simp at hr₁; rename_i v₁
      have hp₁ := hloc_pos y₁ v₁ C₁ s₁ hy₁ hr₁
      cases t₂ with
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₂
      | absHole aid₂ idx₂ C₂ =>
        simp only [SymReadTarget.read?] at hr₂
        cases hfa₂ : Ω.findAbs? aid₂ <;> simp [hfa₂] at hr₂; rename_i A₂
        cases he₂ : A₂.entries[idx₂]? <;> simp [he₂] at hr₂; rename_i en₂
        cases hv₂ : en₂.val? <;> simp [hv₂] at hr₂; rename_i ve₂
        have hp₂ := habs_pos aid₂ idx₂ C₂ s₂ A₂ en₂ ve₂ hfa₂ he₂ hv₂ hr₂; omega
      | symHole h₂ =>
        cases h₂ with
        | anonHole u₂ C₂ =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₂
          cases hu₂ : Ω.getAnon? u₂ <;> simp [hu₂] at hr₂; rename_i vu₂
          have hp₂ := han_pos u₂ vu₂ C₂ s₂ hu₂ hr₂; omega
        | localHole y₂ C₂ =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₂
          cases hy₂ : Ω.getLocal? y₂ <;> simp [hy₂] at hr₂
          rename_i sl₂; cases sl₂ <;> simp at hr₂; rename_i v₂
          by_cases hyy : y₁ = y₂
          · subst hyy; rw [hy₁] at hy₂; injection hy₂ with h'; injection h' with h'; subst h'
            exact cspi_extract_loanShr_unique_in_val ℓ C₁ (by omega) hr₁ hr₂
          · have hb₂ := count_flatMap_extTreeMap_erase (Ω.locals.erase y₁) LocalSlot.shrLoans y₂ ℓ
            have hgy₂ : (Ω.locals.erase y₁)[y₂]? = some (.live v₂) := by
              rw [Std.ExtTreeMap.getElem?_erase]; simp [Std.LawfulEqCmp.compare_eq_iff_eq, hyy]; exact hy₂
            rw [hgy₂] at hb₂; dsimp only at hb₂
            have hv₂_eq : (LocalSlot.live v₂).shrLoans = shrLoansInVal v₂ := rfl
            rw [hv₂_eq] at hb₂
            have hc₂ := cspi_extract_loanShr_count_pos ℓ C₂ v₂ s₂ hr₂; omega
    | anonHole u₁ C₁ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr₁
      cases hu₁ : Ω.getAnon? u₁ <;> simp [hu₁] at hr₁; rename_i v₁
      have hp₁ := han_pos u₁ v₁ C₁ s₁ hu₁ hr₁
      cases t₂ with
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₂
      | absHole aid₂ idx₂ C₂ =>
        simp only [SymReadTarget.read?] at hr₂
        cases hfa₂ : Ω.findAbs? aid₂ <;> simp [hfa₂] at hr₂; rename_i A₂
        cases he₂ : A₂.entries[idx₂]? <;> simp [he₂] at hr₂; rename_i en₂
        cases hv₂ : en₂.val? <;> simp [hv₂] at hr₂; rename_i ve₂
        have hp₂ := habs_pos aid₂ idx₂ C₂ s₂ A₂ en₂ ve₂ hfa₂ he₂ hv₂ hr₂; omega
      | symHole h₂ =>
        cases h₂ with
        | localHole y₂ C₂ =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₂
          cases hy₂ : Ω.getLocal? y₂ <;> simp [hy₂] at hr₂
          rename_i sl₂; cases sl₂ <;> simp at hr₂; rename_i v₂
          have hp₂ := hloc_pos y₂ v₂ C₂ s₂ hy₂ hr₂; omega
        | anonHole u₂ C₂ =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₂
          cases hu₂ : Ω.getAnon? u₂ <;> simp [hu₂] at hr₂; rename_i v₂
          by_cases huu : u₁ = u₂
          · subst huu; rw [hu₁] at hu₂; injection hu₂ with h'; subst h'
            exact cspi_extract_loanShr_unique_in_val ℓ C₁ (by omega) hr₁ hr₂
          · have hb₂ := count_flatMap_extTreeMap_erase (Ω.anons.erase u₁) shrLoansInVal u₂ ℓ
            have hgu₂ : (Ω.anons.erase u₁)[u₂]? = some v₂ := by
              rw [Std.ExtTreeMap.getElem?_erase]; simp [Std.LawfulEqCmp.compare_eq_iff_eq, huu]; exact hu₂
            rw [hgu₂] at hb₂; dsimp only at hb₂
            have hc₂ := cspi_extract_loanShr_count_pos ℓ C₂ v₂ s₂ hr₂; omega
  | absHole aid₁ idx₁ C₁ =>
    simp only [SymReadTarget.read?] at hr₁
    cases hfa₁ : Ω.findAbs? aid₁ <;> simp [hfa₁] at hr₁; rename_i A₁
    cases he₁ : A₁.entries[idx₁]? <;> simp [he₁] at hr₁; rename_i en₁
    cases hv₁ : en₁.val? <;> simp [hv₁] at hr₁; rename_i ve₁
    have hp₁ := habs_pos aid₁ idx₁ C₁ s₁ A₁ en₁ ve₁ hfa₁ he₁ hv₁ hr₁
    cases t₂ with
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₂
    | symHole h₂ =>
      cases h₂ with
      | localHole y₂ C₂ =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr₂
        cases hy₂ : Ω.getLocal? y₂ <;> simp [hy₂] at hr₂
        rename_i sl₂; cases sl₂ <;> simp at hr₂; rename_i v₂
        have hp₂ := hloc_pos y₂ v₂ C₂ s₂ hy₂ hr₂; omega
      | anonHole u₂ C₂ =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr₂
        cases hu₂ : Ω.getAnon? u₂ <;> simp [hu₂] at hr₂; rename_i v₂
        have hp₂ := han_pos u₂ v₂ C₂ s₂ hu₂ hr₂; omega
    | absHole aid₂ idx₂ C₂ =>
      simp only [SymReadTarget.read?] at hr₂
      cases hfa₂ : Ω.findAbs? aid₂ <;> simp [hfa₂] at hr₂; rename_i A₂
      cases he₂ : A₂.entries[idx₂]? <;> simp [he₂] at hr₂; rename_i en₂
      cases hv₂ : en₂.val? <;> simp [hv₂] at hr₂; rename_i ve₂
      have hA₁_id : A₁.id = aid₁ := by simpa [beq_iff_eq] using List.find?_some hfa₁
      have hA₂_id : A₂.id = aid₂ := by simpa [beq_iff_eq] using List.find?_some hfa₂
      by_cases haa : aid₁ = aid₂
      · subst haa; rw [hfa₁] at hfa₂; injection hfa₂ with hA; subst hA
        by_cases hii : idx₁ = idx₂
        · subst hii; rw [he₁] at he₂; injection he₂ with hen; subst hen
          rw [hv₁] at hv₂; injection hv₂ with hve; subst hve
          exact cspi_extract_loanShr_unique_in_val ℓ C₁ (by omega) hr₁ hr₂
        · exfalso
          have htwo : ∀ (es : List AbsProjEntry) {i j : Nat} {ei ej : AbsProjEntry},
              i < j → es[i]? = some ei → es[j]? = some ej →
              (shrLoansInAbsEntry ei).count ℓ + (shrLoansInAbsEntry ej).count ℓ ≤
                (es.flatMap shrLoansInAbsEntry).count ℓ := by
            intro es i j ei ej hij hi hj
            obtain ⟨hlt_i, hget_i⟩ := List.getElem?_eq_some_iff.mp hi
            have hes_eq : es = es.take i ++ ei :: es.drop (i + 1) := by
              rw [← hget_i, ← List.drop_eq_getElem_cons hlt_i, List.take_append_drop]
            have hlen_take : (es.take i).length = i := List.length_take_of_le (Nat.le_of_lt hlt_i)
            obtain ⟨k, hk⟩ : ∃ k, j - i = k + 1 := ⟨j - i - 1, by omega⟩
            rw [hes_eq, List.getElem?_append_right (by rw [hlen_take]; omega), hlen_take, hk,
                List.getElem?_cons_succ] at hj
            obtain ⟨q1a, q1b, hdrop_eq⟩ := List.append_of_mem (List.mem_of_getElem? hj)
            rw [hes_eq, hdrop_eq]; simp [List.flatMap_append, List.flatMap_cons, List.count_append]; omega
          have hc₁ := cspi_extract_loanShr_count_pos ℓ C₁ ve₁ s₁ hr₁
          have hc₂ := cspi_extract_loanShr_count_pos ℓ C₂ ve₂ s₂ hr₂
          have hle₁ := habs_entry_shr_le en₁ ve₁ hv₁
          have hle₂ := habs_entry_shr_le en₂ ve₂ hv₂
          have hA_le : (A₁.entries.flatMap shrLoansInAbsEntry).count ℓ ≤ (Ω.abs.flatMap shrLoansInAbs).count ℓ := hp₁.2.2
          rcases Nat.lt_or_gt_of_ne hii with hlt | hgt
          · have h2 := htwo A₁.entries hlt he₁ he₂; omega
          · have h2 := htwo A₁.entries hgt he₂ he₁; omega
      · exfalso
        have hm₁ := List.mem_of_find?_eq_some hfa₁
        have hm₂ := List.mem_of_find?_eq_some hfa₂
        obtain ⟨pa, qa, hΩ_abs⟩ := List.append_of_mem hm₁
        have hm₂' : A₂ ∈ pa ∨ A₂ ∈ qa := by
          rw [hΩ_abs, List.mem_append, List.mem_cons] at hm₂
          rcases hm₂ with h1 | rfl | h2
          · exact Or.inl h1
          · exact absurd (hA₁_id.symm.trans hA₂_id) haa
          · exact Or.inr h2
        have hp₂ := habs_pos aid₂ idx₂ C₂ s₂ A₂ en₂ ve₂ hfa₂ he₂ hv₂ hr₂
        rcases hm₂' with h_in_pa | h_in_qa
        · obtain ⟨pa₁, pa₂, rfl⟩ := List.append_of_mem h_in_pa
          rw [hΩ_abs] at hdef; simp [List.flatMap_append, List.flatMap_cons, List.count_append] at hdef; omega
        · obtain ⟨qa₁, qa₂, rfl⟩ := List.append_of_mem h_in_qa
          rw [hΩ_abs] at hdef; simp [List.flatMap_append, List.flatMap_cons, List.count_append] at hdef; omega

private theorem cspi_hole_write_sub_val {Ω₁ Ω₂ : SymState} {h : SymHole} {v_old v_new : SymVal}
    (hns : h.insideLoanShr = false) (hread : h.read? Ω₁ = some v_old) (hwrite : h.write? Ω₁ v_new = some Ω₂)
    (P : SymVal → Prop) (hP : ∀ C : SymValCtx, C.insideLoanShr = false → P (C.plug v_new) → P (C.plug v_old))
    (hmem : (∃ y vy, Ω₂.getLocal? y = some (.live vy) ∧ P vy) ∨ (∃ u vu, Ω₂.getAnon? u = some vu ∧ P vu)) :
    (∃ y vy, Ω₁.getLocal? y = some (.live vy) ∧ P vy) ∨ (∃ u vu, Ω₁.getAnon? u = some vu ∧ P vu) := by
  cases h with
  | localHole x C =>
    have hx_eq : Ω₁.getLocal? x = some (.live (C.plug v_old)) ∧ Ω₂ = Ω₁.setLocal x (.live (C.plug v_new)) := by
      simp only [SymHole.read?, SymHole.write?] at hread hwrite
      cases hx : Ω₁.getLocal? x <;> simp [hx] at hread hwrite
      rename_i s; cases s <;> simp at hread hwrite
      rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread; exact ⟨rfl, hwrite.2.symm⟩
    rcases hx_eq with ⟨hx₁, rfl⟩; rcases hmem with ⟨y, vy, hy, hvy⟩ | han
    · by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
        subst hy; exact Or.inl ⟨y, C.plug v_old, hx₁, hP C hns hvy⟩
      · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
    · exact Or.inr han
  | anonHole u C =>
    have hu_eq : Ω₁.getAnon? u = some (C.plug v_old) ∧ Ω₂ = Ω₁.setAnon u (C.plug v_new) := by
      simp only [SymHole.read?, SymHole.write?] at hread hwrite
      cases hu : Ω₁.getAnon? u <;> simp [hu] at hread hwrite
      rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread; exact ⟨rfl, hwrite.2.symm⟩
    rcases hu_eq with ⟨hu₁, rfl⟩; rcases hmem with hloc | ⟨w, vw, hw, hvw⟩
    · exact Or.inl hloc
    · by_cases hwu : w = u
      · subst hwu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hw
        subst hw; exact Or.inr ⟨w, C.plug v_old, hu₁, hP C hns hvw⟩
      · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hwu)] at hw; exact Or.inr ⟨w, vw, hw, hvw⟩

private theorem cspi_hasNoSymB_of_noContainsSym :
    ∀ {w : SymVal}, (∀ σ, w.containsSym σ = false) → w.hasNoSymB = true := by
  intro w; induction w using SymVal.ind with
  | symB σ _ => intro hno; have h := hno σ; simp [SymVal.containsSym] at h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro hno
    simpa [SymVal.hasNoSymB] using ih (fun s => by simpa [SymVal.containsSym] using hno s)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro hno
    simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach,
      true_implies, Bool.not_eq_false]
    intro ⟨f, hf⟩
    refine ih f hf fun s => ?_
    have hs := hno s
    simp only [SymVal.containsSym, List.any_eq_false, List.mem_attach, true_implies] at hs
    exact Bool.eq_false_iff.mpr (hs ⟨f, hf⟩)
  | _ => intro _; simp [SymVal.hasNoSymB]

private theorem cspi_symValContainsSymTy_imp_containsSym {σ : SymId} {τ : SymTy} :
    ∀ {w : SymVal}, symValContainsSymTy σ τ w → w.containsSym σ = true := by
  intro w hc; induction hc with
  | sym => simp [SymVal.containsSym]
  | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
  | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, ih⟩

private theorem cspi_symValContainsSymBTy_imp_containsSym {σ : SymId} {τ : SymTy} :
    ∀ {w : SymVal}, symValContainsSymBTy σ τ w → w.containsSym σ = true := by
  intro w hc; induction hc with
  | symB => simp [SymVal.containsSym]
  | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
  | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, ih⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Phase-2 `SymEnvCoherence` (with `extShrLoans`) transfers unconditionally across overwriting
    any `h : SymHole` (`h.insideLoanShr = false`) from `v_old` (`v_old.hasNoLoansOrBorrows = true`)
    to any symbol-free, loan/borrow-free `v_new` (`.bot τ`, `.variant tid vid disc []`,
    `.tuple []`, scalar literal, `.boxDerefPtr`). -/
theorem cspi_symEnvCoherence_after_plain_write
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω₁ Ω₂ : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv sc.ctx} {vals_symB : SymValEnv sc.ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    {h : SymHole} {v_old v_new : SymVal}
    (hwf₁ : StateWF krate sc.opaqueAdts sc.ext Ω₁)
    (hns : h.insideLoanShr = false)
    (hread : h.read? Ω₁ = some v_old)
    (holdLB : v_old.hasNoLoansOrBorrows = true)
    (hnewLB : v_new.hasNoLoansOrBorrows = true)
    (hnewNoSym : ∀ σ, v_new.containsSym σ = false)
    (hwrite : h.write? Ω₁ v_new = some Ω₂)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω₁ Γ Γ_symB S L env_exec vals_symB extShrLoans) :
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω₂ Γ Γ_symB S L env_exec vals_symB extShrLoans := by
  have hold_nl : v_old.hasLoans = false := by
    simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at holdLB; exact holdLB.1
  have hold_nb : v_old.hasBorrows = false := by
    simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at holdLB; exact holdLB.2
  have hnew_nl : v_new.hasLoans = false := by
    simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at hnewLB; exact hnewLB.1
  have hnew_nb : v_new.hasBorrows = false := by
    simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at hnewLB; exact hnewLB.2
  have hnewSymB : v_new.hasNoSymB = true := cspi_hasNoSymB_of_noContainsSym hnewNoSym
  have hvwf_old : ValWF krate false v_old := PartialStateWF_read?_hole hwf₁.partialWF hread
  have holdSymB : v_old.hasNoSymB = true :=
    (cspi_valWF_noBorrows_imp_hasNoSymB hvwf_old).resolve_right (by simp [hold_nb])
  have habs_eq : Ω₂.abs = Ω₁.abs := SymHole.write?_abs_eq hwrite
  have hstat_eq : Ω₂.staticLoans = Ω₁.staticLoans := SymHole.write?_staticLoans_eq hwrite
  have hgetStat_eq : ∀ ℓ, Ω₂.getStaticLoan? ℓ = Ω₁.getStaticLoan? ℓ := fun ℓ => by
    simp [SymState.getStaticLoan?, hstat_eq]
  have hev_tr : ∀ {vals : SymValEnv sc.ctx} {w : SymVal} {τ_w : SymTy} {a_w : sc.ctx.carrier τ_w},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ vals w τ_w a_w →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ vals w τ_w a_w := fun hev =>
    cspi_evalSymVal_congr_loanShr_pres
      (fun ℓ t₁ snap hf₁ ht₁ hr₁ =>
        cspi_findLoanShr_preserves_snap_of_noLoans_write hns hread hold_nl hnew_nl hwrite ℓ t₁ snap hf₁ ht₁ hr₁)
      (fun ℓ _ _ hs => (hgetStat_eq ℓ).trans hs)
      (fun _ _ _ h' => h') (fun _ _ _ h' => h') hev
  have hgetStat_ghost_eq : ∀ ℓ,
      (Ω₂.withGhostStaticLoans extShrLoans).getStaticLoan? ℓ =
      (Ω₁.withGhostStaticLoans extShrLoans).getStaticLoan? ℓ := fun ℓ => by
    dsimp only [SymState.withGhostStaticLoans, SymState.getStaticLoan?]
    rw [hstat_eq]
  have hev_ghost_tr : ∀ {vals : SymValEnv sc.ctx} {w : SymVal} {τ_w : SymTy} {a_w : sc.ctx.carrier τ_w},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω₁.withGhostStaticLoans extShrLoans) vals w τ_w a_w →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω₂.withGhostStaticLoans extShrLoans) vals w τ_w a_w :=
    fun hev =>
      cspi_evalSymVal_congr_loanShr_pres
        (fun ℓ t₁ snap hf₁ ht₁ hr₁ => by
          have hf₁' := (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω₁ extShrLoans ℓ ht₁).mp hf₁
          have hr₁' := (SymState.withGhostStaticLoans_readTarget_read? Ω₁ extShrLoans ht₁).symm.trans hr₁
          obtain ⟨t₂, hf₂, ht₂, hr₂⟩ :=
            cspi_findLoanShr_preserves_snap_of_noLoans_write hns hread hold_nl hnew_nl hwrite ℓ t₁ snap hf₁' ht₁ hr₁'
          exact ⟨t₂,
            (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω₂ extShrLoans ℓ ht₂).mpr hf₂,
            ht₂, (SymState.withGhostStaticLoans_readTarget_read? Ω₂ extShrLoans ht₂).trans hr₂⟩)
        (fun ℓ _ _ hs => (hgetStat_ghost_eq ℓ).trans hs)
        (fun _ _ _ h' => h') (fun _ _ _ h' => h') hev
  have hplug_sym_sub : ∀ (C : SymValCtx) {σ τ'}, symValContainsSymTy σ τ' (C.plug v_new) →
      symValContainsSymTy σ τ' (C.plug v_old) := by
    intro C σ τ' hc
    have hno : ¬ symValContainsSymTy σ τ' v_new := fun h' => by
      have := cspi_symValContainsSymTy_imp_containsSym h'; rw [hnewNoSym σ] at this; cases this
    induction C with
    | hole => exact False.elim (hno hc)
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      cases hc; rename_i h1
      first | exact .box (ih h1) | exact .borrowMut (ih h1) | exact .loanShr (ih h1)
    | tuple pre C' post ih | variant _ _ _ pre C' post ih | array _ pre C' post ih | slice _ pre C' post ih =>
      cases hc; rename_i h1 hm
      rw [List.mem_append, List.mem_cons] at hm; rcases hm with hm1 | rfl | hm2
      · have hm' : _ ∈ pre ++ C'.plug v_old :: post := List.mem_append_left _ hm1
        first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
      · have hm' : C'.plug v_old ∈ pre ++ C'.plug v_old :: post := List.mem_append_right _ (.head _)
        have h1' := ih h1
        first | exact .tuple hm' h1' | exact .variant hm' h1' | exact .array hm' h1' | exact .slice hm' h1'
      · have hm' : _ ∈ pre ++ C'.plug v_old :: post := List.mem_append_right _ (.tail _ hm2)
        first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
  have hplug_symB_sub : ∀ (C : SymValCtx) {σ τ'}, symValContainsSymBTy σ τ' (C.plug v_new) →
      symValContainsSymBTy σ τ' (C.plug v_old) := by
    intro C σ τ' hc
    have hno : ¬ symValContainsSymBTy σ τ' v_new := fun h' => by
      have := cspi_symValContainsSymBTy_imp_containsSym h'; rw [hnewNoSym σ] at this; cases this
    induction C with
    | hole => exact False.elim (hno hc)
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      cases hc; rename_i h1
      first | exact .box (ih h1) | exact .borrowMut (ih h1) | exact .loanShr (ih h1)
    | tuple pre C' post ih | variant _ _ _ pre C' post ih | array _ pre C' post ih | slice _ pre C' post ih =>
      cases hc; rename_i h1 hm
      rw [List.mem_append, List.mem_cons] at hm; rcases hm with hm1 | rfl | hm2
      · have hm' : _ ∈ pre ++ C'.plug v_old :: post := List.mem_append_left _ hm1
        first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
      · have hm' : C'.plug v_old ∈ pre ++ C'.plug v_old :: post := List.mem_append_right _ (.head _)
        have h1' := ih h1
        first | exact .tuple hm' h1' | exact .variant hm' h1' | exact .array hm' h1' | exact .slice hm' h1'
      · have hm' : _ ∈ pre ++ C'.plug v_old :: post := List.mem_append_right _ (.tail _ hm2)
        first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
  have hplug_shrTy_sub : ∀ (C : SymValCtx) {ℓ ty_b}, symValContainsBorrowShrTy ℓ ty_b (C.plug v_new) →
      symValContainsBorrowShrTy ℓ ty_b (C.plug v_old) := by
    intro C ℓ ty_b hc
    have hno : ∀ {w : SymVal}, w.hasBorrows = false → ¬ symValContainsBorrowShrTy ℓ ty_b w := by
      intro w hw h'; induction h' with
      | borrowShr | borrowMut _ _ => simp [SymVal.hasBorrows] at hw
      | box _ ih | loanShr _ ih => exact ih (by simpa [SymVal.hasBorrows] using hw)
      | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
        simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hw
        exact ih (Bool.eq_false_iff.mpr (hw ⟨_, hm⟩))
    induction C with
    | hole => exact False.elim (hno hnew_nb hc)
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      cases hc; rename_i h1
      first | exact .box (ih h1) | exact .borrowMut (ih h1) | exact .loanShr (ih h1)
    | tuple pre C' post ih | variant _ _ _ pre C' post ih | array _ pre C' post ih | slice _ pre C' post ih =>
      cases hc; rename_i h1 hm
      rw [List.mem_append, List.mem_cons] at hm; rcases hm with hm1 | rfl | hm2
      · have hm' : _ ∈ pre ++ C'.plug v_old :: post := List.mem_append_left _ hm1
        first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
      · have hm' : C'.plug v_old ∈ pre ++ C'.plug v_old :: post := List.mem_append_right _ (.head _)
        have h1' := ih h1
        first | exact .tuple hm' h1' | exact .variant hm' h1' | exact .array hm' h1' | exact .slice hm' h1'
      · have hm' : _ ∈ pre ++ C'.plug v_old :: post := List.mem_append_right _ (.tail _ hm2)
        first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
  have hplug_resTy_sub : ∀ (C : SymValCtx) {ℓ ty_b}, symValContainsBorrowResTy ℓ ty_b (C.plug v_new) →
      symValContainsBorrowResTy ℓ ty_b (C.plug v_old) := by
    intro C ℓ ty_b hc
    have hno : ∀ {w : SymVal}, w.hasBorrows = false → ¬ symValContainsBorrowResTy ℓ ty_b w := by
      intro w hw h'; induction h' with
      | borrowRes | borrowMut _ _ => simp [SymVal.hasBorrows] at hw
      | box _ ih | loanShr _ ih => exact ih (by simpa [SymVal.hasBorrows] using hw)
      | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
        simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hw
        exact ih (Bool.eq_false_iff.mpr (hw ⟨_, hm⟩))
    induction C with
    | hole => exact False.elim (hno hnew_nb hc)
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      cases hc; rename_i h1
      first | exact .box (ih h1) | exact .borrowMut (ih h1) | exact .loanShr (ih h1)
    | tuple pre C' post ih | variant _ _ _ pre C' post ih | array _ pre C' post ih | slice _ pre C' post ih =>
      cases hc; rename_i h1 hm
      rw [List.mem_append, List.mem_cons] at hm; rcases hm with hm1 | rfl | hm2
      · have hm' : _ ∈ pre ++ C'.plug v_old :: post := List.mem_append_left _ hm1
        first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
      · have hm' : C'.plug v_old ∈ pre ++ C'.plug v_old :: post := List.mem_append_right _ (.head _)
        have h1' := ih h1
        first | exact .tuple hm' h1' | exact .variant hm' h1' | exact .array hm' h1' | exact .slice hm' h1'
      · have hm' : _ ∈ pre ++ C'.plug v_old :: post := List.mem_append_right _ (.tail _ hm2)
        first | exact .tuple hm' h1 | exact .variant hm' h1 | exact .array hm' h1 | exact .slice hm' h1
  have hsub_val := cspi_hole_write_sub_val hns hread hwrite
  have hread_shr_back : ∀ ℓ_root snap,
      (∃ h_r : SymHole, h_r.read? Ω₂ = some (SymVal.loanShr ℓ_root snap)) →
      (∃ h_r₁ : SymHole, h_r₁.read? Ω₁ = some (SymVal.loanShr ℓ_root snap)) :=
    fun ℓ_root snap => (cspi_hole_write_preserves_loanShr_read hns hread hold_nl hnew_nl hwrite ℓ_root snap).mp
  refine
    { staticSigValid := fun gid entry hsg => by
        rw [hgetStat_eq]; exact hcoh.staticSigValid gid entry hsg
      staticLoansWf := hstat_eq ▸ hcoh.staticLoansWf
      symCoherent := fun σ τ' hc => by
        refine hcoh.symCoherent σ τ' ?_
        rcases hc with hloc | han | hab
        · exact (hsub_val _ (fun C _ => hplug_sym_sub C) (Or.inl hloc)).elim Or.inl (fun h' => Or.inr (Or.inl h'))
        · exact (hsub_val _ (fun C _ => hplug_sym_sub C) (Or.inr han)).elim Or.inl (fun h' => Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (habs_eq ▸ hab))
      symBCoherent := fun σ τ' hc => by
        have hc₁ : SymStateContainsEnvSymBTy Ω₁ σ τ' := by
          rcases hc with hloc | han | hab
          · exact (hsub_val _ (fun C _ => hplug_symB_sub C) (Or.inl hloc)).elim Or.inl (fun h' => Or.inr (Or.inl h'))
          · exact (hsub_val _ (fun C _ => hplug_symB_sub C) (Or.inr han)).elim Or.inl (fun h' => Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (habs_eq ▸ hab))
        rcases hcoh.symBCoherent σ τ' hc₁ with
          ⟨e, a_l1, heq, hget, her, hvis, hev⟩ |
          ⟨elemTy', len, e, a_sl, a_arr, heq, hτ, her, hget, hsl, harr, hlen, hcast, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, hget, her, hvis, hev_ghost_tr hev⟩
        · exact Or.inr ⟨elemTy', len, e, a_sl, a_arr, heq, hτ, her, hget, hsl, harr, hlen, hcast, hev_ghost_tr hev⟩
      symBPlainSymCoherent := fun σ_b e σ τ₀ hcB hget hcs => by
        have hcB₁ : Ω₁.containsSymB σ_b := by
          have hplug_csb : ∀ C₀ : SymValCtx, C₀.insideLoanShr = false →
              (C₀.plug v_new).containsSymB σ_b = true → (C₀.plug v_old).containsSymB σ_b = true := by
            intro C₀ hns₀ hcb
            rw [← (cspi_plug_noLB_shr_invariance (ownsSnap := S.ownsSnapFn) (L := L) (Γ_symB := Γ_symB)
              C₀ BorShrFracMap.empty hns₀ holdLB holdSymB hnewLB hnewSymB).2.2.1 σ_b]
            exact hcb
          rcases hcB with hloc | han | hab
          · exact (hsub_val _ hplug_csb (Or.inl hloc)).elim Or.inl (fun h' => Or.inr (Or.inl h'))
          · exact (hsub_val _ hplug_csb (Or.inr han)).elim Or.inl (fun h' => Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (habs_eq ▸ hab))
        exact hcoh.symBPlainSymCoherent σ_b e σ τ₀ hcB₁ hget hcs
      symBInnerCoherent := fun σ_b e hcB hget => by
        have hcB₁ : Ω₁.containsSymB σ_b := by
          have hplug_csb : ∀ C₀ : SymValCtx, C₀.insideLoanShr = false →
              (C₀.plug v_new).containsSymB σ_b = true → (C₀.plug v_old).containsSymB σ_b = true := by
            intro C₀ hns₀ hcb
            rw [← (cspi_plug_noLB_shr_invariance (ownsSnap := S.ownsSnapFn) (L := L) (Γ_symB := Γ_symB)
              C₀ BorShrFracMap.empty hns₀ holdLB holdSymB hnewLB hnewSymB).2.2.1 σ_b]
            exact hcb
          rcases hcB with hloc | han | hab
          · exact (hsub_val _ hplug_csb (Or.inl hloc)).elim Or.inl (fun h' => Or.inr (Or.inl h'))
          · exact (hsub_val _ hplug_csb (Or.inr han)).elim Or.inl (fun h' => Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (habs_eq ▸ hab))
        exact cspi_symBInnerCoherent_congr_eval (sc := sc) (fun hev => hev_ghost_tr hev)
          e.inner e.valSym e.origTy (hcoh.symBInnerCoherent σ_b e hcB₁ hget)
      pinCoherent := fun ℓ_root snap H a_hi w u hread₂ hpin => by
        obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ_root snap H a_hi w u
          (hread_shr_back ℓ_root snap hread₂) hpin
        exact ⟨τ_s, hres, a_l1, hrel, hev_tr hev⟩
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ ty_b τ hbr heqEr hcar => by
        have hbr₁ : (∃ x v, Ω₁.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
            (∃ u v, Ω₁.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
            ∃ A ∈ Ω₁.abs,
              (AbsProjEntry.borrowShr ℓ ty_b ∈ A.entries ∨
                (∃ ℓ' v, AbsProjEntry.loanShr ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
                (∃ ℓ' v, AbsProjEntry.borrowMut ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v)) := by
          rcases hbr with hloc | han | hab
          · exact (hsub_val _ (fun C _ => hplug_shrTy_sub C) (Or.inl hloc)).elim Or.inl
              (fun h' => Or.inr (Or.inl h'))
          · exact (hsub_val _ (fun C _ => hplug_shrTy_sub C) (Or.inr han)).elim Or.inl
              (fun h' => Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (habs_eq ▸ hab))
        rcases hcoh.shrLoanSnapEval ℓ ty_b τ hbr₁ heqEr hcar with
          ⟨t_loan, snap, hfind, ht, hread_l, a_snap, hev⟩ | hsg | ⟨ty_s, a_st, hstL, hng, hgst, heqR, hcarS⟩
        · obtain ⟨t_loan', hf', ht', hr'⟩ :=
            cspi_findLoanShr_preserves_snap_of_noLoans_write hns hread hold_nl hnew_nl hwrite ℓ t_loan snap hfind ht hread_l
          exact Or.inl ⟨t_loan', snap, hf', ht', hr', a_snap, hev_tr hev⟩
        · exact Or.inr (Or.inl hsg)
        · exact Or.inr (Or.inr ⟨ty_s, a_st, (hgetStat_eq ℓ).trans hstL, hng, hgst, heqR, hcarS⟩)
      resLoanSnapEval := fun ℓ ty_b τ hbr heqEr hcar => by
        have hbr₁ := hsub_val _ (fun C _ => hplug_resTy_sub C) hbr
        obtain ⟨t_loan, snap, hfind, ht, hread_l, a_snap, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ hbr₁ heqEr hcar
        obtain ⟨t_loan', hf', ht', hr'⟩ :=
          cspi_findLoanShr_preserves_snap_of_noLoans_write hns hread hold_nl hnew_nl hwrite ℓ t_loan snap hfind ht hread_l
        exact ⟨t_loan', snap, hf', ht', hr', a_snap, hev_tr hev⟩ }

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `SymBLeafCoherent` transfers unconditionally across overwriting any `h : SymHole`
    (`h.insideLoanShr = false`) from `v_old` (`v_old.hasNoLoansOrBorrows = true`) to any symbol-free,
    loan/borrow-free `v_new`. -/
theorem cspi_symBLeafCoherent_after_plain_write
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω₁ Ω₂ : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {vals_symB : SymValEnv sc.ctx} {env_exec : SymExecEnv sc.ctx}
    {h : SymHole} {v_old v_new : SymVal}
    (hwf₁ : StateWF krate sc.opaqueAdts sc.ext Ω₁)
    (hns : h.insideLoanShr = false)
    (hread : h.read? Ω₁ = some v_old)
    (holdLB : v_old.hasNoLoansOrBorrows = true)
    (hnewLB : v_new.hasNoLoansOrBorrows = true)
    (hnewNoSym : ∀ σ, v_new.containsSym σ = false)
    (hwrite : h.write? Ω₁ v_new = some Ω₂)
    (hleaf : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω₁ Γ Γ_symB vals_symB env_exec) :
    SymBLeafCoherent sc.env sc.ctx sc.bridge Ω₂ Γ Γ_symB vals_symB env_exec := by
  have habs_eq : Ω₂.abs = Ω₁.abs := SymHole.write?_abs_eq hwrite
  have hstat_eq : Ω₂.staticLoans = Ω₁.staticLoans := SymHole.write?_staticLoans_eq hwrite
  have hplug_sym : ∀ (C : SymValCtx) {s}, (C.plug v_new).containsSym s = true → (C.plug v_old).containsSym s = true := by
    intro C s hc; induction C with
    | hole => rw [SymValCtx.plug, hnewNoSym s] at hc; cases hc
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      simpa [SymValCtx.plug, SymVal.containsSym] using ih (by simpa [SymValCtx.plug, SymVal.containsSym] using hc)
    | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
      simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and,
        Subtype.exists, List.mem_append, List.mem_cons] at hc ⊢
      rcases hc with ⟨f, h1 | rfl | h2, hcf⟩
      · exact ⟨f, Or.inl h1, hcf⟩
      · exact ⟨_, Or.inr (Or.inl rfl), ih hcf⟩
      · exact ⟨f, Or.inr (Or.inr h2), hcf⟩
  have hnewSymB : v_new.hasNoSymB = true := cspi_hasNoSymB_of_noContainsSym hnewNoSym
  have hvwf_old : ValWF krate false v_old := PartialStateWF_read?_hole hwf₁.partialWF hread
  have hold_nb : v_old.hasBorrows = false := by
    simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at holdLB; exact holdLB.2
  have holdSymB : v_old.hasNoSymB = true :=
    (cspi_valWF_noBorrows_imp_hasNoSymB hvwf_old).resolve_right (by simp [hold_nb])
  have hsub_val := cspi_hole_write_sub_val hns hread hwrite
  refine ⟨fun s hs τ => hleaf.1 s ?_ τ,
    fun ℓ ty hst => hleaf.2.1 ℓ ty (by simpa [SymState.getStaticLoan?, hstat_eq] using hst),
    fun σ e hcB hg => hleaf.2.2 σ e ?_ hg⟩
  · rw [mem_allSyms_iff_containsSym] at hs ⊢
    rcases hs with hloc | han | hab
    · exact (hsub_val _ (fun C _ => hplug_sym C) (Or.inl hloc)).elim Or.inl (fun h' => Or.inr (Or.inl h'))
    · exact (hsub_val _ (fun C _ => hplug_sym C) (Or.inr han)).elim Or.inl (fun h' => Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (habs_eq ▸ hab))
  · have hplug_csb : ∀ C₀ : SymValCtx, C₀.insideLoanShr = false →
        (C₀.plug v_new).containsSymB σ = true → (C₀.plug v_old).containsSymB σ = true := by
      intro C₀ hns₀ hcb
      rw [← (cspi_plug_noLB_shr_invariance (ownsSnap := fun _ => false) (L := id) (Γ_symB := Γ_symB)
        C₀ BorShrFracMap.empty hns₀ holdLB holdSymB hnewLB hnewSymB).2.2.1 σ]
      exact hcb
    rcases hcB with hloc | han | hab
    · exact (hsub_val _ hplug_csb (Or.inl hloc)).elim Or.inl (fun h' => Or.inr (Or.inl h'))
    · exact (hsub_val _ hplug_csb (Or.inr han)).elim Or.inl (fun h' => Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (habs_eq ▸ hab))

end HoleReassemblyAndCoherence


/-! ## Section 2: Pending Algebra, `.bot`-Write Stepping, `StateBotOf`, & Lockstep `evalPlaceStepWP` -/

section PlaceStepAndLockstep

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-! ### 2.1 `CharonExtPinStepStable`, `PendingRuntimeMatch` Congruence, & `pushPendingAnons` Lifting -/

/-- Stability of `extPinHook : CharonExtPinHook T GF sc` across intra-procedural place, operand,
    assignment, storage, and drop steps that leave `Ω.abs`, `edges`, `F_abs`, `shrReqs`, and
    `extShrRetired` unchanged, preserve `staticLoans`, `ectx.edgeRes`, and `ectx.consumers`,
    preserve `U` on active/external loans, and preserve `slotRes` on `.loan` (for external/abstracted
    loans), `.proj`, and `.edge` (`[P1-XMOD-1]`). -/
def CharonExtPinStepStable (sc : CharonStateCtx T GF Eff pc krate fd)
    (extPinHook : CharonExtPinHook T GF sc) : Prop :=
  ∀ (Ω₁ Ω₂ : SymState) (L₁ L₂ : LLBC.Loan → LLBC.Loan)
    (S₁ S₂ : ShrLoanPin T GF Eff pc) (sr₁ sr₂ : SlotResMap sc.ctx GF)
    (U₁ U₂ : LLBC.Loan → Option Nat)
    (edges : List (HandoffEdge sc.ctx GF)) (ectx₁ ectx₂ : EdgeResCtx sc.ctx GF)
    (F_abs : AbsId → List AbsEntryFrac) (shrReqs : AbsId → List (LLBC.Loan × Qp))
    (extShrRetired : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)),
    Ω₂.abs = Ω₁.abs →
    (∀ ℓ ty, Ω₁.getStaticLoan? ℓ = some ty → Ω₂.getStaticLoan? ℓ = some ty ∧ L₂ ℓ = L₁ ℓ) →
    (∀ ℓ, (ℓ ∈ sc.ext.shrLoans ∨ ℓ ∈ sc.ext.mutLoans ∨ ∃ A ∈ Ω₁.abs, A.containsLoan ℓ = true) →
      L₂ ℓ = L₁ ℓ) →
    (∀ ℓp pin, S₁.get? ℓp = some pin → S₂.get? ℓp = some pin) →
    (∀ ℓ, (ℓ ∈ sc.ext.mutLoans ∨ ∃ A ∈ Ω₁.abs, A.containsLoan ℓ = true) →
      sr₂ (.loan ℓ) = sr₁ (.loan ℓ)) →
    (∀ σ r, sr₂ (.proj σ r) = sr₁ (.proj σ r)) →
    (∀ p c i, sr₂ (.edge p c i) = sr₁ (.edge p c i)) →
    (∀ ℓ_p, (∃ ℓ₀, (ℓ₀ ∈ Ω₁.allLoans ∨ ℓ₀ ∈ sc.ext.mutLoans) ∧ L₁ ℓ₀ = ℓ_p) →
      U₂ ℓ_p = U₁ ℓ_p) →
    ectx₂.edgeRes = ectx₁.edgeRes →
    ectx₂.consumers = ectx₁.consumers →
    extPinHook Ω₁ L₁ S₁ sr₁ U₁ edges ectx₁ F_abs shrReqs extShrRetired →
    extPinHook Ω₂ L₂ S₂ sr₂ U₂ edges ectx₂ F_abs shrReqs extShrRetired

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem charonExtPinStepStable_true (sc : CharonStateCtx T GF Eff pc krate fd) :
    CharonExtPinStepStable sc (fun _ _ _ _ _ _ _ _ _ _ => True) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem CharonExtPinStepStable.apply_same_ectx_sr_U
    {sc : CharonStateCtx T GF Eff pc krate fd} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinStepStable sc extPinHook)
    {Ω₁ Ω₂ : SymState} {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {sr : SlotResMap sc.ctx GF} {U : LLBC.Loan → Option Nat}
    {edges : List (HandoffEdge sc.ctx GF)} {ectx : EdgeResCtx sc.ctx GF}
    {F_abs : AbsId → List AbsEntryFrac} {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {extShrRetired : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    (habs : Ω₂.abs = Ω₁.abs)
    (hstat : ∀ ℓ ty, Ω₁.getStaticLoan? ℓ = some ty → Ω₂.getStaticLoan? ℓ = some ty)
    (hp : extPinHook Ω₁ L S sr U edges ectx F_abs shrReqs extShrRetired) :
    extPinHook Ω₂ L S sr U edges ectx F_abs shrReqs extShrRetired :=
  hstab Ω₁ Ω₂ L L S S sr sr U U edges ectx ectx F_abs shrReqs extShrRetired habs
    (fun ℓ ty hs => ⟨hstat ℓ ty hs, rfl⟩)
    (fun _ _ => rfl) (fun _ _ h => h)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) rfl rfl hp

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem CharonExtPinStepStable.of_abs_staticLoans_eq
    {sc : CharonStateCtx T GF Eff pc krate fd} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinStepStable sc extPinHook)
    {Ω₁ Ω₂ : SymState} {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {sr : SlotResMap sc.ctx GF} {U : LLBC.Loan → Option Nat}
    {edges : List (HandoffEdge sc.ctx GF)} {ectx : EdgeResCtx sc.ctx GF}
    {F_abs : AbsId → List AbsEntryFrac} {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {extShrRetired : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    (habs : Ω₂.abs = Ω₁.abs) (hstat : Ω₂.staticLoans = Ω₁.staticLoans)
    (hp : extPinHook Ω₁ L S sr U edges ectx F_abs shrReqs extShrRetired) :
    extPinHook Ω₂ L S sr U edges ectx F_abs shrReqs extShrRetired :=
  hstab.apply_same_ectx_sr_U habs (fun _ _ hs => by simpa [SymState.getStaticLoan?, hstat] using hs) hp

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `StateWF` is preserved when overwriting any `h : SymHole` holding `v_old`
    (`v_old.hasNoLoansOrBorrows = true`) with `.bot τ`. -/
theorem cspi_stateWF_hole_write_bot
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω₁ Ω₂ : SymState} {h : SymHole} {v_old : SymVal} {τ : SymTy}
    (hwf₁ : StateWF krate sc.opaqueAdts sc.ext Ω₁)
    (hread : h.read? Ω₁ = some v_old)
    (holdLB : v_old.hasNoLoansOrBorrows = true)
    (hwrite : h.write? Ω₁ (.bot τ) = some Ω₂) :
    StateWF krate sc.opaqueAdts sc.ext Ω₂ := by
  simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at holdLB
  exact (StateWFWithPending.hole_move_out (pending := []) hwf₁ hread hwrite).drop_noBorrows
    holdLB.1 holdLB.2

/-- `.bot`-overwriting deinit/move of a loan/borrow-free value `v` on `CharonStateInterpBody`
    (preserving `wit₂.anonTy? = wit.anonTy?`, `wit₂.anonApp? = wit.anonApp?`,
    `wit₂.llbcAnon = wit.llbcAnon`, and `extPinHook`). -/
theorem cspi_move_noLB_body_lupd
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinStepStable sc extPinHook)
    (γt : LLBCThreadId) (γf : GName) (F_upd : CoPset)
    (fr : StackFrame (BasicMem T))
    {Ω₁ Ω₂ : SymState} (env₁ : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω₁ env₁)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {x : LocalId} {C : SymValCtx} {v : SymVal} {τ : SymTy}
    (hmatch : symPlaceMatchesPlace pl sp = true)
    (hbnd : PlaceBoundsOk Ω₁ sp)
    (hres : ResolvePlace Ω₁ sp (.localHole x C))
    (hbox : noAliasedBoxDerefPtr Ω₁ sp = true ∨
      ∃ s, τ = .scalar s ∧ semValMatchesErasedTy krate sc.opaqueAdts v (.scalar s) = true)
    (hnsC : C.insideLoanShr = false)
    (hread : (SymHole.localHole x C).read? Ω₁ = some v)
    (hnoLoans : v.hasLoans = false) (hnoBor : v.hasBorrows = false)
    (hty : placeSymTy? krate sc.ctx.aliasFuel pl = some τ)
    (hwrite : (SymHole.localHole x C).write? Ω₁ (.bot τ) = some Ω₂) :
    CharonStateInterpBody sc γt γf fr Ω₁ env₁ wit extPinHook ⊢@{IProp GF}
      LUpd1 ctx.κ γt γf ⊤ F_upd
        (iprop(∃ wit₂ : CharonStateWit sc γt Ω₂ env₁,
          ⌜wit₂.anonTy? = wit.anonTy? ∧ wit₂.anonApp? = wit.anonApp? ∧ wit₂.llbcAnon = wit.llbcAnon⌝ ∗
          CharonStateInterpBody sc γt γf fr Ω₂ env₁ wit₂ extPinHook)) := by
  have holdLB : v.hasNoLoansOrBorrows = true := by
    simp [SymVal.hasNoLoansOrBorrows, hnoLoans, hnoBor]
  have hbotLB : (SymVal.bot τ).hasNoLoansOrBorrows = true := by
    simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]
  have hbotSymB : (SymVal.bot τ).hasNoSymB = true := by simp [SymVal.hasNoSymB]
  conv => lhs; unfold CharonStateInterpBody
  iintro ⟨%hwf₁, %hcoh₁, %hinj₁,
    %⟨hwire₁, hpin₁, huns₁, hleaf₁, hqret₁, hlocSide₁, habsSide₁, hsymBFree₁, hfAbsFree₁, hextP₁⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, Hshr, Hbag, Hled, Habs, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have hwf₂ : StateWF krate sc.opaqueAdts sc.ext Ω₂ :=
    cspi_stateWF_hole_write_bot (sc := sc) hwf₁ hread holdLB hwrite
  have hcoh₂ := cspi_symEnvCoherence_after_plain_write (h := .localHole x C) hwf₁ hnsC hread holdLB hbotLB
    (fun _ => by simp [SymVal.containsSym]) hwrite hcoh₁
  have hleaf₂ := cspi_symBLeafCoherent_after_plain_write (sc := sc) (h := .localHole x C) hwf₁ hnsC hread holdLB hbotLB
    (fun _ => by simp [SymVal.containsSym]) hwrite hleaf₁
  have hextP₂ := hstab.of_abs_staticLoans_eq (SymHole.write?_abs_eq hwrite)
    (SymHole.write?_staticLoans_eq hwrite) hextP₁
  ihave Hfoc := hwf.exprWf.resolvePlace_focus_wf fr Ω₁ wit.L wit.Γ wit.Γ_symB wit.S
    wit.anonTy? wit.anonApp? wit.F_loc wit.F_anon wit.llbcLoc wit.llbcAnon wit.loanTy?
    pl sp (.localHole x C) v τ γt γf F_upd hwf₁ hmatch hbnd hres hbox hnsC hread hty $$
    [Hsglob Hloc Han Hpoly Hbdp Hlb]
  · iframe Hsglob Hloc Han Hpoly Hbdp Hlb
  iapply (LUpd_bind ctx.κ γt γf) $$ [Hfoc]
  · iexact Hfoc
  iintro ⟨%p_mr, %t_sub, %rty_sub, %v_sub, %P_pl_ctx,
    %⟨hc_sub, htr_sub, hnc_sub, hres_sub, hsz_sub, _, _, hv_or⟩,
    #_Hinb, #_Hpin, HP_ctx, Hown_sub, _Hfrac_sub, Hclose_loc⟩
  ihave Huninit := cspi_ownPlace_to_uninit hwf.hFuel hwf.hDeinit γt
    htr_sub hnc_sub hres_sub hsz_sub (hv_or hnoLoans) $$ Hown_sub
  ihave Hown_bot := (hwf.exprWf.compat_ownPlace_bot_iff hc_sub hres_sub hsz_sub γt p_mr).mpr $$ Huninit
  have hfrac_bot : ⊢@{IProp GF} emp -∗ OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
      BorShrFracMap.empty (.bot τ) τ .bot := by
    iintro _
    iapply (OwnValLoanFrac_bot_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt BorShrFracMap.empty τ τ .bot).mpr
    ipureintro; rfl
  ihave Hfrac_bot := hfrac_bot $$ []
  · ipureintro; trivial
  ihave Hclosed := Hclose_loc $$ %Ω₂ %(.bot τ) %(.bot) %wit.Γ %BorShrFracMap.empty [] HP_ctx Hown_bot Hfrac_bot
  · ipureintro
    exact ⟨hwrite, (fun _ h => by simp [boxDerefPtrPlacesInVal] at h), (fun _ _ h => by cases h),
      (fun _ _ _ hb => hb), (fun _ _ => rfl), (fun _ _ _ _ _ _ => rfl)⟩
  iapply (LUpd_mono ctx.κ γt γf) $$ [HanonMut Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hret] Hclosed
  iintro ⟨%llbcLoc₂, %llbcAnon₂, %hanonEq, Hloc₂, Han₂, Hpoly₂, #Hbdp₂⟩
  obtain ⟨wit₂, hτ_eq, ht_eq, hl_eq, hwand⟩ :=
    cspi_reassemble_stateInterpBody_hole_noLB (h := .localHole x C) (llbcLoc₂ := llbcLoc₂) (llbcAnon₂ := llbcAnon₂)
      γt γf fr env₁ wit hwf₁ hwf₂ hcoh₂ hleaf₂ (fun _ _ => rfl) hnsC hread holdLB hbotLB hbotSymB hwrite
      (fun u => Or.inr (congrFun hanonEq u)) (fun _ _ h => by cases h)
      hinj₁ hwire₁ hpin₁ huns₁ hqret₁ hlocSide₁ habsSide₁ hsymBFree₁ hfAbsFree₁ hextP₂
  iexists wit₂
  isplitr; · ipureintro; exact ⟨hτ_eq, ht_eq, hl_eq.trans hanonEq⟩
  iapply hwand $$ Hsglob Hloc₂ Han₂ Hpoly₂ HanonMut Hbdp₂ Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hlb Hret

private theorem cspi_move_noLB_simInv_gen_lupd
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinStepStable sc extPinHook)
    (fr : StackFrame (BasicMem T))
    {Ω_pl Ω' : SymState} (env₁ : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {h : SymHole} {v : SymVal} {τ : SymTy}
    (hmatch : symPlaceMatchesPlace pl sp = true)
    (hbnd : PlaceBoundsOk Ω_pl sp) (hres : ResolvePlace Ω_pl sp h)
    (hbox : noAliasedBoxDerefPtr Ω_pl sp = true ∨
      ∃ s, τ = .scalar s ∧ semValMatchesErasedTy krate sc.opaqueAdts v (.scalar s) = true)
    (hnotInShr : h.insideLoanShr = false)
    (hread : h.read? Ω_pl = some v) (hnoLoans : v.hasLoans = false) (hnoBor : v.hasBorrows = false)
    (hty : placeSymTy? krate sc.ctx.aliasFuel pl = some τ)
    (hwrite : h.write? Ω_pl (.bot τ) = some Ω') :
    CharonSimInv sc ci TermPost extPin fr Ω_pl env₁ extPinHook ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (CharonSimInv sc ci TermPost extPin fr Ω' env₁ extPinHook) := by
  have hisLoc : h.isLocal = true := ResolvePlace.isLocal hres
  cases h with
  | anonHole _ _ => simp [SymHole.isLocal] at hisLoc
  | localHole x C =>
    unfold CharonSimInv
    iintro ⟨%hNoUb, Hst, Hpool, Hext⟩
    icases (CharonStateInterp_unfold sc ci.γt ci.γf fr Ω_pl env₁ extPinHook).1 $$ Hst with ⟨%wit, Hbody⟩
    ihave Hupd := cspi_move_noLB_body_lupd hwf hstab ci.γt ci.γf ci.entryMask fr env₁ wit
      hmatch hbnd hres hbox hnotInShr hread hnoLoans hnoBor hty hwrite $$ Hbody
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hpool Hext] Hupd
    iintro ⟨%wit₂, %_, Hbody₂⟩
    isplitr; · ipureintro; exact hNoUb
    isplitl [Hbody₂]
    · iapply (CharonStateInterp_intro wit₂); iexact Hbody₂
    · iframe Hpool Hext

/-- `.bot`-overwriting deinit/move over `CharonSimInv`. -/
theorem cspi_move_noLB_simInv_lupd
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinStepStable sc extPinHook)
    (fr : StackFrame (BasicMem T))
    {Ω_pl Ω' : SymState} (env₁ : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {h : SymHole} {v : SymVal} {τ : SymTy}
    (hmatch : symPlaceMatchesPlace pl sp = true)
    (hbnd : PlaceBoundsOk Ω_pl sp) (hres : ResolvePlace Ω_pl sp h)
    (hbox : noAliasedBoxDerefPtr Ω_pl sp = true) (hnotInShr : h.insideLoanShr = false)
    (hread : h.read? Ω_pl = some v) (hnoLoans : v.hasLoans = false) (hnoBor : v.hasBorrows = false)
    (hty : placeSymTy? krate sc.ctx.aliasFuel pl = some τ)
    (hwrite : h.write? Ω_pl (.bot τ) = some Ω') :
    CharonSimInv sc ci TermPost extPin fr Ω_pl env₁ extPinHook ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (CharonSimInv sc ci TermPost extPin fr Ω' env₁ extPinHook) :=
  cspi_move_noLB_simInv_gen_lupd hwf hstab fr env₁ hmatch hbnd hres (Or.inl hbox) hnotInShr
    hread hnoLoans hnoBor hty hwrite

/-! ### 2.3 Fuel-Indexed Mutual `EvalPlaceExprAtRange` / `usize` `EvalOperandAtRange` ITree Stepping -/

/-- Fuel-indexed mutual ITree stepping of `EvalPlaceExprAtRange` and `usize` `EvalOperandAtRange`
    directly across `CharonSimInv`. -/
private theorem cspi_evalPlaceAndUsizeAtRange_simInv_itree_lupd
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF) {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinStepStable sc extPinHook)
    (fr : StackFrame (BasicMem T)) :
    ∀ (n : Nat),
      (∀ {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
         {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
         {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)},
        EvalPlaceExprAtRange krate sc.ctx sc.sglobSig sc.opaqueAdts n s₀ s₁ Ω pl sp Ω₁ it_pl →
        ∀ (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
            (iprop(∃ env₁, Ψ env₁ ∗
              CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extPinHook))) ∧
      (∀ {s₀ s₁ : SymId} {Ωa Ωb : SymState} (env_a : SymExecEnv sc.ctx)
         {op : MiniRust.LLBC.Reg.Operand} {v_idx : SymVal} {τ : SymTy}
         {it_idx : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
           (SymExecEnv sc.ctx × sc.ctx.carrier τ)},
        EvalOperandAtRange krate sc.opaqueAdts sc.ctx sc.sglobSig n s₀ s₁
          Ωa op v_idx τ Ωb it_idx →
        τ = .scalar (.Integer (.Unsigned .Usize)) →
        ∀ (Ψ_op : (SymExecEnv sc.ctx × sc.ctx.carrier τ) → IProp GF),
          CharonSimInv sc ci TermPost extPin fr Ωa env_a extPinHook -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_idx env_a) Ψ_op -∗
          LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
            (iprop(∃ env_b a_b, Ψ_op (env_b, a_b) ∗
              CharonSimInv sc ci TermPost extPin fr Ωb env_b extPinHook))) := by
  intro n; induction n with
  | zero =>
    refine ⟨(by intro _ _ _ _ _ _ _ _ hp; exact False.elim hp), ?_⟩
    intro s₀ s₁ Ωa Ωb env_a op v_idx τ it_idx hop hτ Ψ_op
    cases hop with
    | copy _ hex | copyStatic hex | copyDynStatic hex | move _ hex => exact False.elim hex
    | constBool | constChar | constFn | constUnit | constRefGlobal | constStr | constSInt => cases hτ
    | constUInt _ uty m ty u _ =>
      iintro Hsim Hwp; rw [wpWith_pure]
      iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
      imod Hwp with Hψ; imodintro
      iexists env_a, (cast (sc.ctx.carrier_uint uty).symm u); iframe Hψ Hsim
  | succ n ih =>
    have hpl : ∀ {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
        {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
        {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)},
        EvalPlaceExprAtRange krate sc.ctx sc.sglobSig sc.opaqueAdts (n + 1) s₀ s₁ Ω pl sp Ω₁ it_pl →
        ∀ (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
            (iprop(∃ env₁, Ψ env₁ ∗
              CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extPinHook)) := by
      intro s₀ s₁ Ω Ω₁ env_exec pl sp it_pl hp Ψ
      induction hp generalizing env_exec Ψ with
      | «local» | global =>
        iintro Hsim Hwp; rw [wpWith_pure]
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        imod Hwp with Hψ; imodintro; iexists env_exec; iframe Hψ Hsim
      | deref _ _ _ _ _ ihp | field _ _ _ _ _ _ _ ihp | ptrMetadata _ _ _ _ _ ihp =>
        exact ihp env_exec Ψ
      | index _hbase hidx _hnat ihp =>
        rename_i it_idx
        iintro Hsim Hwp
        ihave Hwp1 := wpWith_bind_inv _ _ _ $$ Hwp
        ihave H1 := ihp env_exec
          (fun env₁ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let (env₂, _) ← it_idx env₁; pure env₂) Ψ) $$ Hsim Hwp1
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ H1
        iintro ⟨%env₁, Hwp2, Hsim₁⟩
        ihave Hwp2' := wpWith_bind_inv _ _ _ $$ Hwp2
        ihave H2 := ih.2 env₁ hidx rfl
          (fun (env₂, _) => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure env₂) Ψ) $$ Hsim₁ Hwp2'
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ H2
        iintro ⟨%env₂, %_, Hwp3, Hsim₂⟩
        dsimp only; rw [wpWith_pure]
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        imod Hwp3 with Hψ; imodintro
        iexists env₂; iframe Hψ Hsim₂
      | subslice _hbase hfrom hto _hf _ht ihp =>
        rename_i it_from it_to
        iintro Hsim Hwp
        ihave Hwp1 := wpWith_bind_inv _ _ _ $$ Hwp
        ihave H1 := ihp env_exec
          (fun env₁ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do let (env₂, _) ← it_from env₁; let (env₃, _) ← it_to env₂; pure env₃) Ψ) $$ Hsim Hwp1
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ H1
        iintro ⟨%env₁, Hwp2, Hsim₁⟩
        ihave Hwp2' := wpWith_bind_inv _ _ _ $$ Hwp2
        ihave H2 := ih.2 env₁ hfrom rfl
          (fun (env₂, _) => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let (env₃, _) ← it_to env₂; pure env₃) Ψ) $$ Hsim₁ Hwp2'
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ H2
        iintro ⟨%env₂, %_, Hwp3, Hsim₂⟩
        dsimp only
        ihave Hwp3' := wpWith_bind_inv _ _ _ $$ Hwp3
        ihave H3 := ih.2 env₂ hto rfl _ $$ Hsim₂ Hwp3'
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ H3
        iintro ⟨%env₃, %_, Hwp4, Hsim₃⟩
        dsimp only; rw [wpWith_pure]
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        imod Hwp4 with Hψ; imodintro
        iexists env₃; iframe Hψ Hsim₃
    refine ⟨hpl, ?_⟩
    intro s₀ s₁ Ωa Ωb env_a op v_idx τ it_idx hop hτ Ψ_op
    cases hop with
    | copy valOf hexpr _b _r _rd _tp _nl _nm _nb _ct hrefresh _hv =>
      rename_i upd
      obtain ⟨_, hfr_c, hnot_c, hstat_c⟩ := cspi_refreshCopyValRange_laws hrefresh
      iintro Hsim Hwp
      ihave Hwp1 := wpWith_bind_inv _ _ _ $$ Hwp
      ihave Hstep1 := hpl env_a hexpr _ $$ Hsim Hwp1
      iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hstep1
      iintro ⟨%env₁, Hwp2, Hsim₁⟩
      icases CharonSimInv_extract_noUb $$ Hsim₁ with ⟨%hNoUb, Hsim₁⟩
      cases hvo : valOf env₁ with
      | none =>
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        ihave Hub := wpWith_ub_elim_of_noUb (sc.MSpecs ci.γt) TermPost hNoUb _ Ψ_op $$ Hwp2
        imod Hub with %hf
        exact False.elim hf
      | some a_b =>
        rw [wpWith_pure]
        ihave Hsim_upd := CharonSimInv_withVals_on_allSyms
          (fun σ hσ τ₀ => hnot_c env₁.vals
            (fun hm => (hfr_c σ hm).1 ((mem_allSyms_iff_containsSym Ωb σ).mp hσ)) τ₀)
          (hstat_c env₁.vals) extPinHook $$ Hsim₁
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        imod Hwp2 with Hψ; imodintro
        iexists (env₁.withVals upd), a_b; iframe Hψ Hsim_upd
    | copyStatic hexpr _b _r _ht _sg _tp _ct hfresh _hb =>
      rename_i entry σ_new
      iintro Hsim Hwp
      ihave Hwp1 := wpWith_bind_inv _ _ _ $$ Hwp
      ihave Hstep1 := hpl env_a hexpr _ $$ Hsim Hwp1
      iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hstep1
      iintro ⟨%env₁, Hwp2, Hsim₁⟩
      rw [wpWith_pure]
      ihave Hsim_ins := CharonSimInv_insertVal_of_symFresh entry.layer1 hfresh extPinHook $$ Hsim₁
      iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
      imod Hwp2 with Hψ; imodintro
      iexists (env₁.insertVal σ_new entry.symTy entry.layer1), entry.layer1; iframe Hψ Hsim_ins
    | copyDynStatic hexpr _b _r _st _ng _tp _ct hfresh _hb =>
      rename_i ℓ_d σ_new
      iintro Hsim Hwp
      ihave Hwp1 := wpWith_bind_inv _ _ _ $$ Hwp
      ihave Hstep1 := hpl env_a hexpr _ $$ Hsim Hwp1
      iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hstep1
      iintro ⟨%env₁, Hwp2, Hsim₁⟩
      icases CharonSimInv_extract_noUb $$ Hsim₁ with ⟨%hNoUb, Hsim₁⟩
      cases hst : env₁.vals.stat ℓ_d τ with
      | none =>
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        ihave Hub := wpWith_ub_elim_of_noUb (sc.MSpecs ci.γt) TermPost hNoUb _ Ψ_op $$ Hwp2
        imod Hub with %hf
        exact False.elim hf
      | some a_b =>
        rw [wpWith_pure]
        ihave Hsim_ins := CharonSimInv_insertVal_of_symFresh a_b hfresh extPinHook $$ Hsim₁
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        imod Hwp2 with Hψ; imodintro
        iexists (env₁.insertVal σ_new τ a_b), a_b; iframe Hψ Hsim_ins
    | move valOf hexpr hbounds hres _hbox hnotInShr hread hnoLoans _ _ _ hty htym hwrite _ =>
      iintro Hsim Hwp
      ihave Hwp1 := wpWith_bind_inv _ _ _ $$ Hwp
      ihave Hstep1 := hpl env_a hexpr _ $$ Hsim Hwp1
      iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hstep1
      iintro ⟨%env₁, Hwp2, Hsim₁⟩
      icases CharonSimInv_extract_noUb $$ Hsim₁ with ⟨%hNoUb, Hsim₁⟩
      icases CharonSimInv_stateWF $$ Hsim₁ with ⟨%hwf₁, Hsim₁⟩
      cases hvo : valOf env₁ with
      | none =>
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        ihave Hub := wpWith_ub_elim_of_noUb (sc.MSpecs ci.γt) TermPost hNoUb _ Ψ_op $$ Hwp2
        imod Hub with %hf
        exact False.elim hf
      | some a_b =>
        rw [wpWith_pure]
        have hvwf : ValWF krate false v_idx := PartialStateWF_read?_hole hwf₁.partialWF hread
        have htym_u : semValMatchesErasedTy krate sc.opaqueAdts v_idx (.scalar (.Integer (.Unsigned .Usize))) = true :=
          hτ ▸ htym
        have htym_v : valMatchesErasedTy krate sc.opaqueAdts v_idx (.scalar (.Integer (.Unsigned .Usize))) = true := by
          cases v_idx <;> simpa [semValMatchesErasedTy] using htym_u
        have hsc := SymVal.scalar_valMatches_hasNoLoansOrBorrows hvwf hnoLoans htym_v
        ihave Hsim' := cspi_move_noLB_simInv_gen_lupd hwf hstab fr env₁
          (symPlaceMatchesPlace_of_evalPlaceAtRange hexpr)
          hbounds hres (Or.inr ⟨.Integer (.Unsigned .Usize), hτ, htym_u⟩)
          hnotInShr hread hnoLoans hsc.2 hty hwrite $$ Hsim₁
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ [Hsim']
        · iexact Hsim'
        iintro Hsim_out
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        imod Hwp2 with Hψ; imodintro
        iexists env₁, a_b; iframe Hψ Hsim_out
    | constBool | constChar | constFn | constUnit | constRefGlobal | constStr | constSInt => cases hτ
    | constUInt _ uty m ty u _ =>
      iintro Hsim Hwp; rw [wpWith_pure]
      iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
      imod Hwp with Hψ; imodintro
      iexists env_a, (cast (sc.ctx.carrier_uint uty).symm u); iframe Hψ Hsim

/-- Top-level `EvalPlaceExpr` ITree + `CharonSimInv` stepping inside `LUpd1`. -/
theorem cspi_evalPlaceExpr_itree_lupd
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinStepStable sc extPinHook)
    (fr : StackFrame (BasicMem T))
    {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ env₁, Ψ env₁ ∗ CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extPinHook)) := by
  obtain ⟨_, _, _, n, hn⟩ := hexpr
  exact (cspi_evalPlaceAndUsizeAtRange_simInv_itree_lupd hwf ci TermPost extPin hstab fr n).1 env_exec hn Ψ

end PlaceStepAndLockstep

/-! ## Section 3: Silent Kernel Sanity Canaries (`private example`) -/

section PlaceStepSanityCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc SemCtx.empty)
    (hwf : CharonFunStaticWf sc ctx)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (fr : StackFrame (BasicMem T)) (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
    (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ env₁, Ψ env₁ ∗ CharonSimInv sc ci TermPost extPin fr Ω₁ env₁)) :=
  cspi_evalPlaceExpr_itree_lupd hwf (charonExtPinStepStable_true sc) fr env_exec hexpr Ψ

end PlaceStepSanityCanaries

end Aeneas.IrisWP
