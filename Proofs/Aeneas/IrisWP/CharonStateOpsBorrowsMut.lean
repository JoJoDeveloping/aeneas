/-
  Phase-2 Mutable-Loan Lifecycle Concrete Transports (`#8`, `#9`, `#10`, `#11`)
  (`Aeneas.IrisWP.CharonStateOpsBorrowsMut`, Milestone `M48`).

  Imports `Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsMutAux` (`≤ 3,450` LoC, `0` `sorry`,
  `0` banned tokens):
  - **Section 1 (2-Step Hole Focusing Engine)**:
      * `cm_anonValMutPayloads_extract_and_bot` (Mode-A `.borrowMut` leaf extraction + `.bot` overwrite)
      * `cm_focus_borrowMut_step1` (Step 1 `h_bor` focus & `.bot` write across `localHole`,
        Mode-B `anonHole`, and Mode-A `anonHole`, covering sized + unsized `.slice` inner types)
      * `cm_anonMutPayloads_step2_upd` (Step 2 `AnonMutPayloads` update across `hl`, where
        `hl` is never Mode-A)
      * `cm_focus_loanMut_step2` (Step 2 `hl` focus & `v_out` write across `localHole` and Mode-B `anonHole`)
  - **Section 2 (Concrete `#8..#11` Transports)**:
      * `#8`:  `borrows_endMutLoanLocal_plain_transport` (sized, unsized slice, and literal slice-to-array)
      * `#9`:  `borrows_endMutLoanLocal_unsize_sym_transport` (`v_in = .sym σ (.slice elemTy')`)
      * `#10`: `borrows_endMutLoanLocal_unsize_symB_transport` (`v_in = .symB σ (.slice elemTy')`)
      * `#11`: `borrows_endMutLoanAbs_transport` (`absHole aid idx .hole`, plain `v_in`)
  - **Section 3**: Silent kernel sanity canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsMutAux

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Mode-A Leaf Extraction & Two-Step Hole Focus/Update Engine -/

section MutTwoStepFocus

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem cm_hasBorrowMutSlice_false_of_noBorrowMut_noBareSlice :
    ∀ {C : SymValCtx}, C.insideBorrowMut = false → cbNoBareSlice C = true → cbHasBorrowMutSlice C = false
  | .hole, _, _ => rfl
  | .slice _ _ _ _, _, hnbs => by cases hnbs
  | .borrowMut _ _, hnb, _ => by simp [SymValCtx.insideBorrowMut] at hnb
  | .loanShr _ C_i, hnb, hnbs | .box C_i, hnb, hnbs
  | .tuple _ C_i _, hnb, hnbs | .variant _ _ _ _ C_i _, hnb, hnbs
  | .array _ _ C_i _, hnb, hnbs =>
    cm_hasBorrowMutSlice_false_of_noBorrowMut_noBareSlice
      (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [cbNoBareSlice] using hnbs)

private theorem cm_ctxTargetTy?_of_ownValCtxShape
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc} :
    ∀ {C : SymValCtx} {τ₀ : SymTy} {v₀ : LLBCVal} {τ_s : SymTy} {v_s : LLBCVal} {r : LLBCVal → LLBCVal},
      OwnValCtxShape env L S C τ₀ v₀ τ_s v_s r → C.insideLoanShr = false →
      csCtxTargetTy? env.krate C τ₀ = some τ_s
  | _, _, _, _, _, _, .hole, _ => rfl
  | _, _, _, _, _, _, @OwnValCtxShape.pattern _ _ _ _ C_p base pat _ _ _ _ hne_hole hne_lshr hsh, hns => by
    have hpat : csCtxTargetTy? env.krate C_p (.pattern base pat) = csCtxTargetTy? env.krate C_p base := by
      cases C_p <;> first | exact absurd rfl hne_hole | exact absurd rfl (hne_lshr _ _) | simp [csCtxTargetTy?, ovsStripPatternsCore]
    exact hpat ▸ cm_ctxTargetTy?_of_ownValCtxShape hsh hns
  | _, _, _, _, _, _, @OwnValCtxShape.tuple _ _ _ _ pre C_i _ τ_pre τ_mid τ_post _ _ _ _ _ _ hτ_pre _ _ _ hsh, hns => by
    have hget : (τ_pre ++ τ_mid :: τ_post)[pre.length]? = some τ_mid := by simp [hτ_pre]
    simp only [csCtxTargetTy?, ovsStripPatternsCore, hget, Option.bind_some]
    exact cm_ctxTargetTy?_of_ownValCtxShape hsh (by simpa [SymValCtx.insideLoanShr] using hns)
  | _, _, _, _, _, _, @OwnValCtxShape.struct _ _ _ _ _ _ pre C_i _ τ_pre τ_mid τ_post _ _ _ _ _ _ hstruct hτ_pre _ _ _ hsh, hns => by
    have hget : (τ_pre ++ τ_mid :: τ_post)[pre.length]? = some τ_mid := by simp [hτ_pre]
    simp only [csCtxTargetTy?, ovsStripPatternsCore, hstruct, hget, Option.bind_some]
    exact cm_ctxTargetTy?_of_ownValCtxShape hsh (by simpa [SymValCtx.insideLoanShr] using hns)
  | _, _, _, _, _, _, @OwnValCtxShape.variant _ _ _ _ _ _ _ _ pre C_i _ τ_pre τ_mid τ_post _ _ _ _ _ _ henum hτ_pre _ _ _ hsh, hns => by
    have hget : (τ_pre ++ τ_mid :: τ_post)[pre.length]? = some τ_mid := by simp [hτ_pre]
    simp only [csCtxTargetTy?, ovsStripPatternsCore, beq_self_eq_true, ↓reduceIte, henum, hget, Option.bind_some]
    exact cm_ctxTargetTy?_of_ownValCtxShape hsh (by simpa [SymValCtx.insideLoanShr] using hns)
  | _, _, _, _, _, _, .array _ _ _ hsh, hns | _, _, _, _, _, _, .slice _ _ _ hsh, hns
  | _, _, _, _, _, _, .sliceArray _ _ _ hsh, hns | _, _, _, _, _, _, .box hsh, hns
  | _, _, _, _, _, _, .borrowMut _ hsh, hns => by
    simp only [csCtxTargetTy?, ovsStripPatternsCore]
    exact cm_ctxTargetTy?_of_ownValCtxShape hsh (by simpa [SymValCtx.insideLoanShr] using hns)
  | _, _, _, _, _, _, .loanShrUnpinned, hns => by simp [SymValCtx.insideLoanShr] at hns

private theorem cm_ownValLoanFrac_ne_bot_of_ne_hole
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    {C : SymValCtx} (hne : C ≠ .hole) (hns : C.insideLoanShr = false)
    (v_hole : SymVal) :
    ∀ τ : SymTy, OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ .bot ⊢@{IProp GF} ⌜False⌝ := by
  intro τ; induction τ with
  | pattern base pat ih =>
    have hnot : ∀ t ℓ' σ snap, C.plug v_hole ≠ .bot t ∧ C.plug v_hole ≠ .loanMut ℓ' t ∧
        C.plug v_hole ≠ .ignored t ∧ C.plug v_hole ≠ .sym σ t ∧
        C.plug v_hole ≠ .symB σ t ∧ C.plug v_hole ≠ .loanShr ℓ' snap := fun t ℓ' σ snap => by
      cases C with | hole => exact absurd rfl hne | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
      | _ => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; cases h)
    exact (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat .bot hnot).1.trans ih
  | _ =>
    cases C with
    | hole => exact absurd rfl hne
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | box _ | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _ =>
      unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
      all_goals try (iintro %hf; exact False.elim hf)
      all_goals (repeat (first | split | exact (by iintro %hf; exact False.elim hf)))
    | borrowMut ℓ C_i =>
      unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
      repeat (first | split | exact (by iintro %hf; exact False.elim hf))
      iintro ⟨%_, %_, %_, %hf, _⟩; cases hf

private theorem cm_ownValCtxShape_repl_ne_bot
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ τ_sub : SymTy} {v_llbc v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hsh : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl) (hne : C ≠ .hole) (u : LLBCVal) :
    repl u ≠ .bot := by
  induction hsh with
  | hole => exact absurd rfl hne
  | pattern _ _ _ ih => exact ih hne
  | tuple _ _ _ _ _ _ | struct _ _ _ _ _ _ | variant _ _ _ _ _ _
  | array _ _ _ | slice _ _ _ | sliceArray _ _ _
  | box _ | borrowMut _ _ | loanShrUnpinned => intro h; cases h

private theorem cm_peel_ownValLoanFrac_refMut
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ : LLBC.Loan) (v_in : SymVal) (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal) :
    ∀ τ : SymTy, ovsStripPatternsCore τ = .ref ρ innerTy .Mut →
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ v_in) τ v_llbc ⊢@{IProp GF}
        OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ v_in) (.ref ρ innerTy .Mut) v_llbc
  | .pattern base pat, hs => by
    have hnot : ∀ t ℓ' σ sn, SymVal.borrowMut ℓ v_in ≠ .bot t ∧ SymVal.borrowMut ℓ v_in ≠ .loanMut ℓ' t ∧
        SymVal.borrowMut ℓ v_in ≠ .ignored t ∧ SymVal.borrowMut ℓ v_in ≠ .sym σ t ∧
        SymVal.borrowMut ℓ v_in ≠ .symB σ t ∧ SymVal.borrowMut ℓ v_in ≠ .loanShr ℓ' sn :=
      fun _ _ _ _ => ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h,
        by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
    exact (OwnValLoanFrac_pattern_iff _ _ _ _ _ _ _ _ _ _ _ hnot).1.trans
      (cm_peel_ownValLoanFrac_refMut env L Γ Γ_symB S γt F ℓ v_in ρ innerTy v_llbc base
        (by simpa [ovsStripPatternsCore] using hs))
  | .ref _ _ _, hs => by simp only [ovsStripPatternsCore] at hs; rw [hs]; exact .rfl
  | .scalar _, hs | .tuple _, hs | .array _ _, hs | .slice _, hs | .adt _ _ _ _ _, hs
  | .box _, hs | .rawPtr _ _, hs | .fnDef _ _, hs | .fnPtr _ _, hs | .typeVar _, hs
  | .traitType _ _, hs | .never, hs => by simp [ovsStripPatternsCore] at hs

private theorem cm_strip_anonValMutPayloads
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    (v : SymVal) (v_llbc : LLBCVal) :
    ∀ τ : SymTy,
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc =
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
          v (ovsStripPatternsCore τ) v_llbc
  | .pattern base pat => by
    rw [AnonValMutPayloads.eq_def]; simp only [ovsStripPatternsCore]
    exact cm_strip_anonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v v_llbc base
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _ | .box _
  | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never => rfl

private theorem cm_peel_core_slice_nonSym
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolve? τ₁ = env.resolve? τ₂)
    (hEraseSem : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolveSem? τ₁ = env.resolveSem? τ₂)
    {v : SymVal} (hnsym : ∀ σ₀ τ₀, v ≠ .sym σ₀ τ₀) (el_s el' : SymTy) (vs : List LLBCVal)
    (heq_sl : (SymTy.slice el_s).eqUpToErasedRegions (.slice el') = true) :
    ∀ τ : SymTy, ovsStripPatternsCore τ = .slice el_s →
      ownValLoanFracCore env L Γ Γ_symB S γt false F v τ (.slice vs) ⊢@{IProp GF}
        ownValLoanFracCore env L Γ Γ_symB S γt false F v (.slice el') (.slice vs) := by
  intro τ hs
  cases v with
  | ignored _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | sym _ _ => exact False.elim (hnsym _ _ rfl)
  | slice et es =>
    have hpeel : ∀ τ₀ : SymTy, ovsStripPatternsCore τ₀ = .slice el_s →
        ownValLoanFracCore env L Γ Γ_symB S γt false F (.slice et es) τ₀ (.slice vs) ⊢@{IProp GF}
          ownValLoanFracCore env L Γ Γ_symB S γt false F (.slice et es) (.slice el_s) (.slice vs) := by
      intro τ₀ h₀; induction τ₀ with
      | pattern base pat ih =>
        rw [ownValLoanFracCore.eq_def]; exact ih (by simpa [ovsStripPatternsCore] using h₀)
      | slice _ => simp only [ovsStripPatternsCore] at h₀; rw [h₀]; exact .rfl
      | _ => simp [ovsStripPatternsCore] at h₀
    exact (hpeel τ hs).trans (ownValLoanFracCore_eqUpToErasedRegions env L Γ Γ_symB S γt
      hEraseRes hEraseSem false F (.slice et es) (.slice el_s) (.slice el') (.slice vs) heq_sl)
  | symB _ _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | bot _ | loanMut _ _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | loanShr ℓ snap =>
    rw [ownValLoanFracCore.eq_def]; dsimp only
    cases S.get? (L ℓ) with
    | none => iintro ⟨%_, %hf, _⟩; cases hf
    | some e_s =>
      cases e_s.ownsSnap <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · iintro ⟨%hf, _⟩; cases hf
      · iintro %hf; cases hf
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | tuple _ | variant _ _ _ _
  | array _ _ | box _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ =>
    have hpeel : ∀ τ₀ : SymTy, ovsStripPatternsCore τ₀ = .slice el_s →
        ownValLoanFracCore env L Γ Γ_symB S γt false F _ τ₀ (.slice vs) ⊢@{IProp GF} iprop(⌜False⌝) := by
      intro τ₀ h₀; induction τ₀ with
      | pattern base pat ih =>
        rw [ownValLoanFracCore.eq_def]; exact ih (by simpa [ovsStripPatternsCore] using h₀)
      | slice _ => rw [ownValLoanFracCore.eq_def]; exact .rfl
      | _ => simp [ovsStripPatternsCore] at h₀
    exact (hpeel τ hs).trans (by iintro %hf; exact False.elim hf)

/-- Extract the Mode-A leaf `AnonValMutPayloads` at `C` while overwriting the leaf with `.bot ty_bot`
    at `Ω₁, env_exec`. -/
theorem cm_anonValMutPayloads_extract_and_bot
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω Ω₁ : SymState} {env_exec : SymExecEnv ctx} (placePin : BackSlotKey → List MrPlace)
    (hev_congr : ∀ w τ_in (a_in : ctx.carrier τ_in),
      (∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω₁.containsBorrowShrRes ℓ₀) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env_exec.vals w τ_in a_in)
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal}
    {repl : LLBCVal → LLBCVal} {v_old : SymVal} {ty_bot : SymTy}
    (hnb : C.insideBorrowMut = false)
    (hbr_new : ∀ ℓ₀, (C.plug (.bot ty_bot)).containsBorrowShrRes ℓ₀ = true → Ω₁.containsBorrowShrRes ℓ₀)
    (hsh : CbReplShape (krate := env.krate) C τ v_llbc τ_sub v_sub repl) :
    AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
        (C.plug v_old) τ v_llbc ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
        v_old τ_sub v_sub ∗
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω₁ env_exec placePin
        (C.plug (.bot ty_bot)) τ (repl .bot) := by
  have hleaf : AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v_old τ_sub v_sub ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v_old τ_sub v_sub ∗
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω₁ env_exec placePin (.bot ty_bot) τ_sub .bot := by
    rw [AnonValMutPayloads_emp_of_leaf env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω₁ env_exec placePin trivial τ_sub .bot]
    iintro H; isplitl [H]; · iexact H; · itrivial
  have hlist : ∀ (pre post : List SymVal) (m₁ m₂ : SymVal)
      (τ_pre : List SymTy) (τ_mid : SymTy) (τ_post : List SymTy)
      (vs_pre : List LLBCVal) (v_mid v_mid' : LLBCVal) (vs_post : List LLBCVal),
      (∀ w ∈ pre ++ post, ∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω₁.containsBorrowShrRes ℓ₀) →
      τ_pre.length = pre.length → vs_pre.length = pre.length →
      (AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin m₁ τ_mid v_mid ⊢@{IProp GF}
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v_old τ_sub v_sub ∗
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω₁ env_exec placePin m₂ τ_mid v_mid') →
      AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
          (pre ++ m₁ :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post) ⊢@{IProp GF}
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v_old τ_sub v_sub ∗
        AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω₁ env_exec placePin
          (pre ++ m₂ :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid' :: vs_post) := by
    intro pre; induction pre with
    | nil =>
      intro post m₁ m₂ τ_pre τ_mid τ_post vs_pre v_mid v_mid' vs_post hbr_l hτ hvs hmid
      cases τ_pre <;> cases vs_pre <;> try (simp at hτ hvs; done)
      simp only [List.nil_append]; rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
      dsimp only [List.headD, List.tail]; iintro ⟨Hm, Htl⟩
      icases hmid $$ Hm with ⟨Hleaf_out, Hm'⟩
      isplitl [Hleaf_out]; · exact Hleaf_out
      isplitl [Hm']; · exact Hm'
      clear hmid Hm Hm' Hleaf_out m₁ m₂ v_mid v_mid' τ_mid
      induction post generalizing τ_post vs_post with
      | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; iexact Htl
      | cons p ps ih =>
        cases τ_post with
        | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; iexact Htl
        | cons tp tps =>
          rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; irevert Htl; iintro ⟨Hp, Hps⟩
          isplitl [Hp]
          · iapply (AnonValMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig tp _
              (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
              (fun w' τ' a' _ hsub hev => hev_congr w' τ' a' (fun ℓ₀ hc =>
                hbr_l p (.head _) ℓ₀ (SubSymVal.containsBorrowShrRes hsub hc)) hev)
              (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl))
            exact Hp
          · iapply (ih (fun z hz => hbr_l z (.tail _ hz)) tps vs_post.tail); iexact Hps
    | cons p pre' ih =>
      intro post m₁ m₂ τ_pre τ_mid τ_post vs_pre v_mid v_mid' vs_post hbr_l hτ hvs hmid
      cases τ_pre <;> cases vs_pre <;> try (simp at hτ hvs; done)
      simp only [List.cons_append]; rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
      dsimp only [List.headD, List.tail]; iintro ⟨Hp, Htl⟩
      icases (ih post m₁ m₂ _ τ_mid τ_post _ v_mid v_mid' vs_post (fun z hz => hbr_l z (.tail _ hz))
          (by simpa using hτ) (by simpa using hvs) hmid) $$ Htl with ⟨Hleaf_out, Htl'⟩
      isplitl [Hleaf_out]; · exact Hleaf_out
      isplitl [Hp]
      · iapply (AnonValMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig _ _
          (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
          (fun w' τ' a' _ hsub hev => hev_congr w' τ' a' (fun ℓ₀ hc =>
            hbr_l p (.head _) ℓ₀ (SubSymVal.containsBorrowShrRes hsub hc)) hev)
          (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl))
        exact Hp
      · exact Htl'
  induction hsh with
  | hole => exact hleaf
  | pattern _ _ ih =>
    simpa only [show ∀ w bs pat l,
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin w (.pattern bs pat) l =
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin w bs l from fun _ _ _ _ => AnonValMutPayloads.eq_def ..,
      show ∀ w bs pat l,
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω₁ env_exec placePin w (.pattern bs pat) l =
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω₁ env_exec placePin w bs l from fun _ _ _ _ => AnonValMutPayloads.eq_def ..] using
      ih hnb hbr_new hleaf
  | box _ ih =>
    simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    exact ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (fun ℓ₀ hc => hbr_new ℓ₀ (by simpa [SymValCtx.plug, SymVal.containsBorrowShrRes] using hc)) hleaf
  | borrowMut _ => simp [SymValCtx.insideBorrowMut] at hnb
  | @tuple pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hτp _ hvsp _ _ ih =>
    simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    exact hlist pre post (C_i.plug v_old) (C_i.plug (.bot ty_bot)) τ_pre τ_mid τ_post vs_pre v_mid (repl_i .bot) vs_post
      (fun w hw ℓ₀ hc => hbr_new ℓ₀ (by
        simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        rcases List.mem_append.mp hw with ha | hb
        · exact ⟨w, List.mem_append_left _ ha, hc⟩
        · exact ⟨w, List.mem_append_right _ (.tail _ hb), hc⟩))
      hτp hvsp (ih (by simpa [SymValCtx.insideBorrowMut] using hnb)
        (fun ℓ₀ hc => hbr_new ℓ₀ (by
          simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨_, by simp, hc⟩)) hleaf)
  | @struct id rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hst hτp _ hvsp _ _ ih =>
    simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only [hst]; rw [hst]
    exact hlist pre post (C_i.plug v_old) (C_i.plug (.bot ty_bot)) τ_pre τ_mid τ_post vs_pre v_mid (repl_i .bot) vs_post
      (fun w hw ℓ₀ hc => hbr_new ℓ₀ (by
        simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        rcases List.mem_append.mp hw with ha | hb
        · exact ⟨w, List.mem_append_left _ ha, hc⟩
        · exact ⟨w, List.mem_append_right _ (.tail _ hb), hc⟩))
      hτp hvsp (ih (by simpa [SymValCtx.insideBorrowMut] using hnb)
        (fun ℓ₀ hc => hbr_new ℓ₀ (by
          simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨_, by simp, hc⟩)) hleaf)
  | @variant tyId vid disc rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hen hτp _ hvsp _ _ ih =>
    simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    simp only [beq_self_eq_true, ↓reduceIte, hen]
    exact hlist pre post (C_i.plug v_old) (C_i.plug (.bot ty_bot)) τ_pre τ_mid τ_post vs_pre v_mid (repl_i .bot) vs_post
      (fun w hw ℓ₀ hc => hbr_new ℓ₀ (by
        simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        rcases List.mem_append.mp hw with ha | hb
        · exact ⟨w, List.mem_append_left _ ha, hc⟩
        · exact ⟨w, List.mem_append_right _ (.tail _ hb), hc⟩))
      hτp hvsp (ih (by simpa [SymValCtx.insideBorrowMut] using hnb)
        (fun ℓ₀ hc => hbr_new ℓ₀ (by
          simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨_, by simp, hc⟩)) hleaf)
  | @array _ elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvsp _ _ ih
  | @slice _ elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvsp _ _ ih
  | @sliceArray _ elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvsp _ _ ih =>
    simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    rw [show (pre ++ C_i.plug v_old :: post).map (fun _ => elemTy') = List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by simp [List.map_append, List.map_replicate],
      show (pre ++ C_i.plug (.bot ty_bot) :: post).map (fun _ => elemTy') = List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by simp [List.map_append, List.map_replicate]]
    exact hlist pre post (C_i.plug v_old) (C_i.plug (.bot ty_bot)) (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      vs_pre v_mid (repl_i .bot) vs_post
      (fun w hw ℓ₀ hc => hbr_new ℓ₀ (by
        simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        rcases List.mem_append.mp hw with ha | hb
        · exact ⟨w, List.mem_append_left _ ha, hc⟩
        · exact ⟨w, List.mem_append_right _ (.tail _ hb), hc⟩))
      (by simp) hvsp (ih (by simpa [SymValCtx.insideBorrowMut] using hnb)
        (fun ℓ₀ hc => hbr_new ℓ₀ (by
          simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨_, by simp, hc⟩)) hleaf)

/-- Step-1 `h_bor` focus & `.bot` overwrite (`Ω → Ω₁`) over `OwnLocalSlots`, `OwnAnonSlots`,
    `OwnAnonPolyVals`, `AnonMutPayloads`, and `BoxDerefPtrCoherence`, handling `localHole`,
    Mode-B `anonHole`, and Mode-A `anonHole`, for both sized and unsized `innerTy`. -/
theorem cm_focus_borrowMut_step1
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf_st : CharonFunStaticWf sc ac)
    (bswf : BorrowsStaticWf sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω₁ : SymState} {env_exec : SymExecEnv sc.ctx} (wit : CharonStateWit sc γt Ω env_exec)
    {h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in : SymVal}
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hnb_b : h_bor.insideBorrowMut = false) (hns_b : h_bor.insideLoanShr = false)
    (hv_nol : v_in.hasLoans = false)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hno_boxDeref : noBoxDerefIntoMutHole Ω h_bor = true)
    (hno_u_b : ∀ C_o ℓ_s τ_r ρ inT, h_bor.ctx = C_o.comp (.borrowMut ℓ_s .hole) →
      ∀ τ, cbCtxTargetTy? sc.env.krate C_o τ = some τ_r →
      ovsStripPatternsCore τ_r = .ref ρ inT .Mut → isUnsizedTarget sc.env inT = false)
    (hno_bs_b : cbNoBareSlice h_bor.ctx = true)
    (hmodeB_b : ∀ u C τ_u t_u, h_bor = .anonHole u C → C ≠ .hole →
      wit.anonTy? u = some τ_u → wit.anonApp? u = some t_u → cbHasAddrHop C = true)
    (hmodeA_b : ∀ u C, h_bor = .anonHole u C → wit.anonApp? u = none →
      C.insideBorrowMut = false ∧ v_in.hasMutBorrow = false ∧
      ∀ τ_bor ρ innerTy, csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? h_bor = some τ_bor →
        ovsStripPatternsCore τ_bor = .ref ρ innerTy .Mut →
        isUnsizedTarget sc.env innerTy = true ∨ (sc.env.resolve? innerTy).isSome = true)
    (hv_bdp0 : boxDerefPtrPlacesInVal (.borrowMut ℓ v_in) = []) :
    let F_loc₁ := match h_bor with
      | .localHole x C => fun y => if y = x then (wit.F_loc x).plugCtx C .empty else wit.F_loc y
      | .anonHole _ _ => wit.F_loc
    let F_anon₁ := match h_bor with
      | .localHole _ _ => wit.F_anon
      | .anonHole u C => fun w => if w = u then (wit.F_anon u).plugCtx C .empty else wit.F_anon w
    let F_in := (match h_bor with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω ⊢@{IProp GF}
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (∃ (llbcLoc₁ : LocalId → LLBCVal) (llbcAnon₁ : LLBC.Unnamed → LLBCVal)
           (ρ : RegionVar) (innerTy : SymTy),
          ⌜∃ τ_bor, csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? h_bor = some τ_bor ∧
            ovsStripPatternsCore τ_bor = .ref ρ innerTy .Mut⌝ ∗
          ⌜(∀ x_b C_b, h_bor = .localHole x_b C_b →
              llbcAnon₁ = wit.llbcAnon ∧ ∀ y, y ≠ x_b → llbcLoc₁ y = wit.llbcLoc y) ∧
            (∀ u_b C_b, h_bor = .anonHole u_b C_b →
              llbcLoc₁ = wit.llbcLoc ∧ ∀ w, w ≠ u_b → llbcAnon₁ w = wit.llbcAnon w)⌝ ∗
          OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
            sc.localTy? sc.localPty? sc.argCount F_loc₁ sc.dropRoot? llbcLoc₁ Ω₁ ∗
          OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon₁ llbcAnon₁ Ω₁ ∗
          OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon₁ Ω₁ ∗
          AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₁ env_exec wit.anonApp? llbcAnon₁ ∗
          BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc₁ llbcAnon₁ Ω₁ ∗
          ((⌜isUnsizedTarget sc.env innerTy = false⌝ ∗
              ∃ (p_in : MrPlace) (v_in_llbc : LLBCVal),
                ((wit.L ℓ) ↦addr p_in) ∗
                ((∃ H_b : HiTyRel T GF Eff pc, ⌜sc.env.resolve? innerTy = some H_b⌝ ∗
                    H_b.semInterp.ownPlace γt p_in v_in_llbc) ∨
                 (∃ t_in : TyApp, ⌜SymTyAppCompat sc.env innerTy t_in⌝ ∗
                    (evalTyAppPreds sc.env.hκ.toInstCtx t_in).ownPlace γt p_in v_in_llbc)) ∗
                OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in v_in innerTy v_in_llbc) ∨
           (⌜isUnsizedTarget sc.env innerTy = true⌝ ∗
              ∃ (elemTy_s : SymTy) (I_slice : SemTyInterp T GF pc)
                (ℓ_w : LLBC.Loan) (p_wide : MrPlace) (v_slice : LLBCVal),
                ⌜ovsStripPatternsCore innerTy = .slice elemTy_s ∧
                  sc.env.resolveSem? innerTy = some I_slice ∧
                  I_slice.resolvedTy.pointee.layout.isSized = false⌝ ∗
                (ℓ_w ↦addr p_wide) ∗
                (⌜ℓ_w = wit.L ℓ⌝ ∨
                  ∃ (p_thin : MrPlace) (N : Nat) (arrMiniTy : _root_.MiniRust.Ty)
                      (id : AllocId) (off : Offset),
                    (wit.L ℓ ↦addr p_thin) ∗
                    place_meta T p_thin arrMiniTy id off ∗
                    ⌜p_thin.ptr.metadata = none ∧
                      p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                      p_wide.aligned = p_thin.aligned ∧
                      (match v_in with | .slice _ es => es.length = N | _ => True) ∧
                      (∀ elemMiniTy, I_slice.resolvedTy.ty = .Slice elemMiniTy →
                        arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝) ∗
                I_slice.ownPlace γt p_wide v_slice ∗
                OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in v_in innerTy v_slice))) := by
  intro F_loc₁ F_anon₁ F_in
  have hctx_pres_refl : ∀ C : SymValCtx,
      OvsCtxPreserves C wit.L wit.L wit.Γ wit.Γ wit.Γ_symB wit.Γ_symB wit.S wit.S := fun _ =>
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
     fun _ _ => rfl⟩
  have hbot_sub := cb_endShrBorHole_write_bot_sub hbor hupd₁ (os_containsLoanShr_imp_hasLoans_false hv_nol)
  have hev_congr₁ : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
      (∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω₁.containsBorrowShrRes ℓ₀) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w τ_in a_in →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env_exec.vals w τ_in a_in := fun w τ_in a_in hbr hev =>
    cs_evalSymVal_hole_write_guarded hbot_sub.2.1 (fun ℓ' t₁ sn₁ hf ht hr =>
      Or.inl (hbot_sub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ℓ' t₁ sn₁ hf ht hr)) hbr hev
  iintro ⟨Hloc, Han, Hpoly, HanonMut, #Hbdp⟩
  cases h_bor with
  | localHole x C =>
    have hx_dest : ∃ v_r, Ω.getLocal? x = some (.live v_r) ∧ v_r = C.plug (.borrowMut ℓ v_in) ∧
        Ω₁ = Ω.setLocal x (.live (C.plug (.bot (.ref .erased ty .Mut)))) := by
      simp only [SymHole.read?, SymHole.write?] at hbor hupd₁
      cases hx : Ω.getLocal? x <;> simp [hx] at hbor hupd₁
      rename_i sl; cases sl <;> simp at hbor hupd₁
      rw [SymValCtx.extract?_eq_some_iff] at hbor; subst hbor; exact ⟨_, rfl, rfl, hupd₁.symm⟩
    obtain ⟨v_r, hx, rfl, rfl⟩ := hx_dest
    have han_eq : (Ω.setLocal x (.live (C.plug (.bot (.ref .erased ty .Mut))))).anons = Ω.anons := rfl
    have hbm_f : cbHasBorrowMutSlice C = false := cm_hasBorrowMutSlice_false_of_noBorrowMut_noBareSlice hnb_b hno_bs_b
    by_cases hndg : x ≠ 1 ∨ sc.dropRoot? = none
    · cases hty : sc.localTy? x with
      | none =>
        iexfalso
        icases (OwnLocalSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
          sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).mp $$ Hloc with ⟨Hx, _⟩
        have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨h1, h2⟩ => by
          rcases hndg with h | h; exact h h1; rw [h] at h2; cases h2
        irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hneg, hty]; iintro %hf; cases hf
      | some τ_x =>
        cases hpty : sc.localPty? x with
        | none =>
          iexfalso
          icases (OwnLocalSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
            sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).mp $$ Hloc with ⟨Hx, _⟩
          have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨h1, h2⟩ => by
            rcases hndg with h | h; exact h h1; rw [h] at h2; cases h2
          irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hneg, hty, hpty]; iintro %hf; cases hf
        | some pty =>
          have hinfo := hwf_st.localInfo x τ_x hty
          have hpty_eq : hinfo.pty = pty := by have h1 := hinfo.hpty; rw [hpty] at h1; exact Option.some.inj h1
          have hcomp : SymTyAppCompat sc.env τ_x (TyApp.ofPoly sc.env.hκ.toInstCtx pty) := by
            rw [hwf_st.hκ, ← hpty_eq]; exact hinfo.hcompat
          ihave Hacc := lupd_locals_ownValPlace_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
            wit.F_loc wit.llbcLoc (E := ⊤) (F := ↑unsyncN) Ω hndg hx hty hpty $$ Hloc
          iapply (LUpd1Steps_mono 0 sc.env.hκ.toInstCtx γt γf) $$ [Han Hpoly HanonMut] Hacc
          iintro ⟨%id, %ba, %sz, %al, %rty, _, _, _, Hvp, Hclose⟩
          unfold OwnValPlace at Hvp; icases Hvp with ⟨Hfrac, Hpl⟩
          icases (borrows_placed_hole_focus_acc sc.env bswf.sliceCoh bswf.huns_only_slice
            wit.L wit.Γ wit.Γ_symB wit.S γt hns_b hcomp rfl
            (fun C_o ℓ_s τ_r ρ inT hC => hno_u_b C_o ℓ_s τ_r ρ inT hC τ_x) hno_bs_b) $$ [Hpl Hfrac] with
            ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨hcomp', htgt_cb, hsh⟩, Ht', Hfr_sub, Hw⟩
          have hτ_tgt : csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? (.localHole x C) = some τ_sub := by
            simp only [csHoleTargetTy?, hty, Option.bind_some, cm_ctxTargetTy?_eq_cb, htgt_cb]
          icases (cs_ownPlace_borrowMut_extract_and_bot sc hwf_st bswf wit.L wit.Γ wit.Γ_symB wit.S γt
              ((wit.F_loc x).atCtx C) ℓ v_in τ_sub t' (some p') v_sub hcomp') $$ [Ht' Hfr_sub] with
            ⟨%ρ, %innerTy, %hstrip, Ht'_bot, Hleaf⟩
          have Hfr_bot : ⊢@{IProp GF} OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt .empty (.bot (.ref .erased ty .Mut)) τ_sub .bot := by
            iapply (OwnValLoanFrac_bot_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt .empty (.ref .erased ty .Mut) τ_sub .bot).mpr
            ipureintro; rfl
          icases Hw $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %.empty %(.bot (.ref .erased ty .Mut)) %.bot
            %(hctx_pres_refl C) Ht'_bot Hfr_bot with ⟨Hpl_out, Hfr_out⟩
          have Hvp' : OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_loc x).plugCtx C .empty)
              (stackPlace id ba) (C.plug (.bot (.ref .erased ty .Mut))) τ_x pty (repl .bot) := by
            unfold OwnValPlace; iframe Hfr_out Hpl_out
          ihave Hloc_upd := Hclose $$ %(C.plug (.bot (.ref .erased ty .Mut))) %(repl .bot) %⊤ %(↑unsyncN) Hvp'
          iapply (LUpd1Steps_mono 0 sc.env.hκ.toInstCtx γt γf) $$ [Han Hpoly HanonMut Hleaf] Hloc_upd
          iintro Hloc'
          let llbcLoc₁ : LocalId → LLBCVal := fun y => if y = x then repl .bot else wit.llbcLoc y
          have HanonMut₁ : AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
              sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin
              (Ω.setLocal x (.live (C.plug (.bot (.ref .erased ty .Mut))))) env_exec wit.anonApp? wit.llbcAnon :=
            cb_anonMutPayloads_hole_write_bot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
              sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin env_exec wit.anonApp? wit.llbcAnon wit.llbcAnon
              (Or.inr (Or.inl ⟨ℓ, v_in, rfl⟩)) hbor hnb_b hns_b hv_nol hupd₁ (Or.inl ⟨rfl, rfl⟩) $$ HanonMut
          have Hbdp₁ : BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc₁ wit.llbcAnon
              (Ω.setLocal x (.live (C.plug (.bot (.ref .erased ty .Mut))))) :=
            cs_boxDerefPtrCoherence_of_hole_write_mutBor_bot sc.env fr sc.localPty? hbor hno_boxDeref
              (by simpa [boxDerefPtrPlacesInVal] using hv_bdp0) hupd₁ llbcLoc₁ wit.llbcAnon
              (Or.inl ⟨x, C, τ_x, τ_sub, v_sub, repl, .bot, rfl, CbReplShape.of_ownValCtxShape (hsh.1 hbm_f) hns_b, rfl, rfl⟩) $$ Hbdp
          iexists llbcLoc₁, wit.llbcAnon, ρ, innerTy
          isplitr; · ipureintro; exact ⟨τ_sub, hτ_tgt, hstrip⟩
          isplitr; · ipureintro; exact ⟨fun _ _ he => by injection he with rfl _; exact ⟨rfl, fun y hy => by simp [llbcLoc₁, hy]⟩, fun _ _ he => by cases he⟩
          isplitl [Hloc']; · exact Hloc'
          isplitl [Han]; · rw [OwnAnonSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon₁ wit.llbcAnon han_eq]; exact Han
          isplitl [Hpoly]; · rw [OwnAnonPolyVals_absPerm sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon han_eq]; exact Hpoly
          isplitl [HanonMut₁]; · exact HanonMut₁
          isplitr [Hleaf]; · exact Hbdp₁
          · icases Hleaf with ⟨%huns_f, %t_in, %p_in, %v_in_llbc, %hc_in, #Ha, Hpl_in, Hfr_in⟩ | Huns
            · ileft; isplitr; · ipureintro; exact huns_f
              iexists p_in, v_in_llbc; isplitr; · exact Ha
              isplitl [Hpl_in]; · iright; iexists t_in; isplitr; · ipureintro; exact hc_in; · exact Hpl_in
              · exact Hfr_in
            · iright; exact Huns
    · exfalso; rcases hwf_st.hdropGuard 1 with h1 | hnone
      · have hx1 : x = 1 := Classical.byContradiction fun hne => hndg (Or.inl hne)
        exact h1 hx1
      · exact hndg (Or.inr hnone)
  | anonHole u C =>
    have hu_dest : ∃ v_r, Ω.getAnon? u = some v_r ∧ v_r = C.plug (.borrowMut ℓ v_in) ∧
        Ω₁ = Ω.setAnon u (C.plug (.bot (.ref .erased ty .Mut))) := by
      simp only [SymHole.read?, SymHole.write?] at hbor hupd₁
      cases hu : Ω.getAnon? u <;> simp [hu] at hbor hupd₁
      rw [SymValCtx.extract?_eq_some_iff] at hbor; subst hbor; exact ⟨_, rfl, rfl, hupd₁.symm⟩
    obtain ⟨v_r, hu, rfl, rfl⟩ := hu_dest
    have hloc_eq : (Ω.setAnon u (C.plug (.bot (.ref .erased ty .Mut)))).locals = Ω.locals := rfl
    unfold LUpd1 LUpd; iintro Hframe Hpool; imodintro; iframe Hframe Hpool
    icases (OwnAnonSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hu).mp $$ Han with
      ⟨Hu_fr, Hclose_an⟩
    unfold OwnAnonSlot
    cases hτ : wit.anonTy? u with
    | none => iexfalso; iexact Hu_fr
    | some τ_u =>
      cases ha : wit.anonApp? u with
      | none =>
        -- Mode A: extract from `OwnAnonSlots` + `AnonMutPayloads`
        obtain ⟨hnb_C, _, hmA_res⟩ := hmodeA_b u C rfl ha
        icases (borrows_ownValLoanFrac_hole_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt hnb_C hns_b rfl) $$ Hu_fr with
          ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hw⟩
        have hτ_tgt : csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? (.anonHole u C) = some τ_sub := by
          simp only [csHoleTargetTy?, hτ, Option.bind_some, cm_ctxTargetTy?_of_ownValCtxShape hsh hns_b]
        have hcb_sh : CbReplShape (krate := sc.env.krate) C τ_u (wit.llbcAnon u) τ_sub v_sub repl :=
          CbReplShape.of_ownValCtxShape hsh hns_b
        let llbcAnon₁ : LLBC.Unnamed → LLBCVal := fun w => if w = u then repl .bot else wit.llbcAnon w
        have hbr_bot : ∀ ℓ₀, (C.plug (.bot (.ref .erased ty .Mut))).containsBorrowShrRes ℓ₀ = true →
            (Ω.setAnon u (C.plug (.bot (.ref .erased ty .Mut)))).containsBorrowShrRes ℓ₀ := fun ℓ₀ hc =>
          Or.inr (Or.inl ⟨u, C.plug (.bot (.ref .erased ty .Mut)), SymState.getAnon?_setAnon_self _ _ _, hc⟩)
        icases (OwnAnonPolyVals_update sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu).mp $$ Hpoly with ⟨_, Hclose_poly⟩
        have Hpoly₁ : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon₁
            (Ω.setAnon u (C.plug (.bot (.ref .erased ty .Mut)))) := by
          iapply (Hclose_poly $$ %(C.plug (.bot (.ref .erased ty .Mut))) %(repl .bot))
          rw [OwnAnonPolySlot_eq_emp_of_anonApp_none sc.env γt _ hτ ha]; itrivial
        unfold AnonMutPayloads
        icases (BigSepL.bigSepL_perm (PROP := IProp GF) (pa_extTreeMap_erase_cons_perm Ω.anons hu)).mp $$ HanonMut with ⟨Hu_mut, Hrest_mut⟩
        rw [AnonMutSlot_eq_of_anonApp_none sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig wit.placePin Ω env_exec hτ ha] at Hu_mut
        icases (cm_anonValMutPayloads_extract_and_bot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig wit.placePin hev_congr₁ hnb_C hbr_bot hcb_sh) $$ Hu_mut with ⟨Hmut_leaf, Hu_mut_bot⟩
        have Hrest_mut' : ([∗list] p ∈ (Ω.eraseAnon u).anons.toList,
            AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
              wit.anonTy? wit.placePin (Ω.setAnon u (C.plug (.bot (.ref .erased ty .Mut)))) env_exec wit.anonApp? llbcAnon₁ p.1 p.2 (llbcAnon₁ p.1)) $$ [Hrest_mut] := by
          iapply (BigSepL.bigSepL_mono (fun {_} {p} hmem => ?_)) $$ Hrest_mut
          have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
          have hne : p.1 ≠ u := fun heq => by subst heq; dsimp only [SymState.eraseAnon] at hm'; rw [Std.ExtTreeMap.getElem?_erase] at hm'; simp at hm'
          dsimp only [llbcAnon₁]; simp only [hne, ↓reduceIte]
          unfold AnonMutSlot
          cases wit.anonTy? p.1 with | none => exact .rfl | some _ =>
            cases wit.anonApp? p.1 with | some _ => exact .rfl | none =>
              exact AnonValMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt wit.U sc.opaqueAdts sc.sglobSig _ _
                (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
                (fun w τ' a' _ hsub hev => hev_congr₁ w τ' a' (fun ℓ₀ hc => by
                  dsimp only [SymState.eraseAnon] at hm'; rw [Std.ExtTreeMap.getElem?_erase] at hm'
                  have hm₀ : Ω.getAnon? p.1 = some p.2 := by simpa [Std.LawfulEqCmp.compare_eq_iff_eq, hne.symm] using hm'
                  exact Or.inr (Or.inl ⟨p.1, p.2, by rw [SymState.getAnon?_setAnon_ne Ω _ hne.symm]; exact hm₀, SubSymVal.containsBorrowShrRes hsub hc⟩)) hev)
                (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl)
        have HanonMut₁ : AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin
            (Ω.setAnon u (C.plug (.bot (.ref .erased ty .Mut)))) env_exec wit.anonApp? llbcAnon₁ := by
          unfold AnonMutPayloads; dsimp only [SymState.setAnon] at Hrest_mut' ⊢
          iapply (BigSepL.bigSepL_perm (PROP := IProp GF) (pa_extTreeMap_insert_some_perm Ω.anons (C.plug (.bot (.ref .erased ty .Mut))) hu)).mpr
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitl [Hu_mut_bot]
          · rw [AnonMutSlot_eq_of_anonApp_none sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
              sc.opaqueAdts sc.sglobSig wit.placePin _ env_exec hτ ha]; simp only [llbcAnon₁, ↓reduceIte]; exact Hu_mut_bot
          · exact Hrest_mut'
        have Hfr_bot : ⊢@{IProp GF} OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt .empty (.bot (.ref .erased ty .Mut)) τ_sub .bot := by
          iapply (OwnValLoanFrac_bot_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt .empty (.ref .erased ty .Mut) τ_sub .bot).mpr
          ipureintro; rfl
        have Hfr_out := Hw $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %.empty %(.bot (.ref .erased ty .Mut)) %.bot
          %(hctx_pres_refl C) Hfr_bot
        have Han₁ : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon₁ llbcAnon₁
            (Ω.setAnon u (C.plug (.bot (.ref .erased ty .Mut)))) := by
          iapply (cs_ownAnonSlots_setAnon_F sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon F_anon₁
            wit.llbcAnon llbcAnon₁ Ω hu (fun w hw => by dsimp only [F_anon₁]; simp [hw])
            (fun w hw => by dsimp only [llbcAnon₁]; simp [hw]))
          isplitl [Han]; · exact Han
          unfold OwnAnonSlot; rw [hτ]; dsimp only [F_anon₁, llbcAnon₁]; simp only [↓reduceIte]; exact Hfr_out
        have Hbdp₁ : BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc llbcAnon₁
            (Ω.setAnon u (C.plug (.bot (.ref .erased ty .Mut)))) :=
          cs_boxDerefPtrCoherence_of_hole_write_mutBor_bot sc.env fr sc.localPty? hbor hno_boxDeref
            (by simpa [boxDerefPtrPlacesInVal] using hv_bdp0) hupd₁ wit.llbcLoc llbcAnon₁
            (Or.inr (Or.inl ⟨u, C, τ_u, τ_sub, v_sub, repl, .bot, rfl, hcb_sh, rfl, rfl⟩)) $$ Hbdp
        icases (cb_ownValLoanFrac_borrowMut_strip τ_sub) $$ Hsub with ⟨%⟨ρ, innerTy, hstrip⟩, Hsub⟩
        ihave Hpeel := (cm_peel_ownValLoanFrac_refMut sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
          ((wit.F_anon u).atCtx C) ℓ v_in ρ innerTy v_sub τ_sub hstrip) $$ Hsub
        iexists wit.llbcLoc, llbcAnon₁, ρ, innerTy
        isplitr; · ipureintro; exact ⟨τ_sub, hτ_tgt, hstrip⟩
        isplitr; · ipureintro; exact ⟨fun _ _ he => by cases he, fun _ _ he => by injection he with rfl _; exact ⟨rfl, fun w hw => by simp [llbcAnon₁, hw]⟩⟩
        isplitl [Hloc]; · rw [OwnLocalSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc₁ sc.dropRoot? wit.llbcLoc hloc_eq]; exact Hloc
        isplitl [Han₁]; · exact Han₁
        isplitl [Hpoly₁]; · exact Hpoly₁
        isplitl [HanonMut₁]; · exact HanonMut₁
        isplitr [Hmut_leaf Hpeel]; · exact Hbdp₁
        · cases huns : isUnsizedTarget sc.env innerTy
          · have hres_some : (sc.env.resolve? innerTy).isSome = true := by
              rcases hmA_res τ_sub ρ innerTy hτ_tgt hstrip with hu' | hr'
              · rw [huns] at hu'; cases hu'
              · exact hr'
            obtain ⟨H_b, hres_b⟩ := Option.isSome_iff_exists.mp hres_some
            icases (OwnValLoanFrac_borrowMut_sized_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                ((wit.F_anon u).atCtx C) ℓ v_in ρ innerTy v_sub huns).mp $$ Hpeel with
              ⟨%v_in_llbc, %hv_eq, Hfr_in⟩
            subst hv_eq
            rw [cm_strip_anonValMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
              sc.opaqueAdts sc.sglobSig Ω env_exec wit.placePin (.borrowMut ℓ v_in) (.borrowMut (wit.L ℓ) v_in_llbc) τ_sub,
              hstrip, AnonValMutPayloads.eq_def] at Hmut_leaf
            dsimp only at Hmut_leaf
            rw [huns] at Hmut_leaf; dsimp only at Hmut_leaf
            rw [hres_b] at Hmut_leaf
            icases Hmut_leaf with ⟨%_, %p_loc, _, #Haddr_in, Hpl_b, _⟩
            ileft; isplitr; · ipureintro; exact rfl
            iexists p_loc, v_in_llbc; isplitr; · exact Haddr_in
            isplitl [Hpl_b]; · ileft; iexists H_b; isplitr; · ipureintro; exact hres_b; · exact Hpl_b
            · exact Hfr_in
          · obtain ⟨elemTy_s, hs_el⟩ := bswf.huns_only_slice innerTy huns
            have hsem : ∃ I_slice : SemTyInterp T GF pc, sc.env.resolveSem? innerTy = some I_slice := by
              dsimp only [isUnsizedTarget] at huns
              cases hs : sc.env.resolveSem? innerTy with
              | some I => exact ⟨I, rfl⟩
              | none => simp [hs, hs_el] at huns; cases huns
            obtain ⟨I_slice, hsem⟩ := hsem
            have huns_I : I_slice.resolvedTy.pointee.layout.isSized = false := by
              simp only [isUnsizedTarget, hsem, Bool.not_eq_true'] at huns
              cases hb : I_slice.resolvedTy.pointee.layout.isSized <;> simp_all
            icases (OwnValLoanFrac_borrowMut_unsized_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                ((wit.F_anon u).atCtx C) ℓ v_in ρ innerTy v_sub hsem huns_I).mp $$ Hpeel with
              ⟨%ℓ_w, %p_wide, %v_slice, _, #Ha_w, Hdisj, Hpl_sl, Hfr_in⟩
            iright; isplitr; · ipureintro; exact rfl
            iexists elemTy_s, I_slice, ℓ_w, p_wide, v_slice
            isplitr; · ipureintro; exact ⟨hs_el, hsem, huns_I⟩
            isplitr; · exact Ha_w
            iframe Hdisj Hpl_sl Hfr_in
      | some t_u =>
        -- Mode B: `wit.anonApp? u = some t_u`
        icases (OwnAnonPolyVals_update sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu).mp $$ Hpoly with ⟨Hu_pl, Hclose_poly⟩
        rw [OwnAnonPolySlot_eq sc.env γt wit.llbcAnon hτ ha] at Hu_pl
        icases Hu_pl with ⟨%hcomp_u, Hna⟩
        by_cases hC_hole : C = .hole
        · subst hC_hole
          simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole] at Hu_fr ⊢
          have hnbot_peek : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u)
              (.borrowMut ℓ v_in) τ_u (wit.llbcAnon u) ⊢@{IProp GF}
              ⌜wit.llbcAnon u ≠ .bot⌝ ∗
              OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u)
                (.borrowMut ℓ v_in) τ_u (wit.llbcAnon u) := by
            by_cases h1 : wit.llbcAnon u = .bot
            · iintro Hfr; iexfalso; rw [h1] at Hfr
              icases (cb_ownValLoanFrac_borrowMut_strip τ_u) $$ Hfr with ⟨%⟨ρ₀, in₀, hst₀⟩, Hfr'⟩
              ihave Hpe := (cm_peel_ownValLoanFrac_refMut sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                (wit.F_anon u) ℓ v_in ρ₀ in₀ .bot τ_u hst₀) $$ Hfr'
              cases hu0 : isUnsizedTarget sc.env in₀
              · icases (OwnValLoanFrac_borrowMut_sized_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                  (wit.F_anon u) ℓ v_in ρ₀ in₀ .bot hu0).mp $$ Hpe with ⟨%_, %hf, _⟩; cases hf
              · obtain ⟨el₀, hsel⟩ := bswf.huns_only_slice in₀ hu0
                have hsem0 : ∃ I₀ : SemTyInterp T GF pc, sc.env.resolveSem? in₀ = some I₀ := by
                  dsimp only [isUnsizedTarget] at hu0; cases hs : sc.env.resolveSem? in₀ <;> simp_all
                obtain ⟨I₀, hsem0⟩ := hsem0
                have huI0 : I₀.resolvedTy.pointee.layout.isSized = false := by
                  dsimp only [isUnsizedTarget] at hu0; rw [hsem0] at hu0
                  cases hb : I₀.resolvedTy.pointee.layout.isSized <;> simp_all
                icases (OwnValLoanFrac_borrowMut_unsized_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                  (wit.F_anon u) ℓ v_in ρ₀ in₀ .bot hsem0 huI0).mp $$ Hpe with ⟨%_, %_, %_, %hf, _⟩; cases hf
            · iintro Hfr; isplitr; · { ipureintro; exact h1 }; iexact Hfr
          icases hnbot_peek $$ Hu_fr with ⟨%hnbot, Hu_fr⟩
          irevert Hna; rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u hnbot]; iintro Hna
          have hτ_tgt : csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? (.anonHole u .hole) = some τ_u := by
            simp [csHoleTargetTy?, csCtxTargetTy?, hτ]
          icases (cs_ownPlace_borrowMut_extract_and_bot sc hwf_st bswf wit.L wit.Γ wit.Γ_symB wit.S γt
              (wit.F_anon u) ℓ v_in τ_u t_u none (wit.llbcAnon u) hcomp_u) $$ [Hna Hu_fr] with
            ⟨%ρ, %innerTy, %hstrip, Hna_bot, Hleaf⟩
          let llbcAnon₁ : LLBC.Unnamed → LLBCVal := fun w => if w = u then .bot else wit.llbcAnon w
          have Hfr_bot : ⊢@{IProp GF} OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt .empty (.bot (.ref .erased ty .Mut)) τ_u .bot := by
            iapply (OwnValLoanFrac_bot_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt .empty (.ref .erased ty .Mut) τ_u .bot).mpr
            ipureintro; rfl
          have Han₁ : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon₁ llbcAnon₁
              (Ω.setAnon u (.bot (.ref .erased ty .Mut))) := by
            iapply (cs_ownAnonSlots_setAnon_F sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon F_anon₁
              wit.llbcAnon llbcAnon₁ Ω hu (fun w hw => by dsimp only [F_anon₁]; simp [hw])
              (fun w hw => by dsimp only [llbcAnon₁]; simp [hw]))
            isplitl [Han]; · exact Han
            unfold OwnAnonSlot; rw [hτ]; dsimp only [F_anon₁, llbcAnon₁]; simp only [↓reduceIte, BorShrFracMap.plugCtx_hole]; exact Hfr_bot
          have Hpoly₁ : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon₁
              (Ω.setAnon u (.bot (.ref .erased ty .Mut))) := by
            iapply (Hclose_poly $$ %(.bot (.ref .erased ty .Mut)) %.bot)
            rw [OwnAnonPolySlot_eq sc.env γt llbcAnon₁ hτ ha]
            isplitr; · ipureintro; exact hcomp_u
            simp only [llbcAnon₁, ↓reduceIte, ownValNoAddrAppOpt_bot]; itrivial
          have HanonMut₁ : AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
              sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin
              (Ω.setAnon u (.bot (.ref .erased ty .Mut))) env_exec wit.anonApp? llbcAnon₁ :=
            cb_anonMutPayloads_hole_write_bot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
              sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin env_exec wit.anonApp? wit.llbcAnon llbcAnon₁
              (Or.inr (Or.inl ⟨ℓ, v_in, rfl⟩)) hbor hnb_b hns_b hv_nol hupd₁
              (Or.inr ⟨u, .hole, rfl, rfl, fun _ _ ha' => by rw [ha] at ha'; cases ha'⟩) $$ HanonMut
          have Hbdp₁ : BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc llbcAnon₁
              (Ω.setAnon u (.bot (.ref .erased ty .Mut))) :=
            cs_boxDerefPtrCoherence_of_hole_write_mutBor_bot sc.env fr sc.localPty? hbor hno_boxDeref
              (by simpa [boxDerefPtrPlacesInVal] using hv_bdp0) hupd₁ wit.llbcLoc llbcAnon₁
              (Or.inr (Or.inr ⟨u, rfl, rfl, rfl⟩)) $$ Hbdp
          iexists wit.llbcLoc, llbcAnon₁, ρ, innerTy
          isplitr; · ipureintro; exact ⟨τ_u, hτ_tgt, hstrip⟩
          isplitr; · ipureintro; exact ⟨fun _ _ he => by cases he, fun _ _ he => by injection he with rfl _; exact ⟨rfl, fun w hw => by simp [llbcAnon₁, hw]⟩⟩
          isplitl [Hloc]; · rw [OwnLocalSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc₁ sc.dropRoot? wit.llbcLoc hloc_eq]; exact Hloc
          isplitl [Han₁]; · exact Han₁
          isplitl [Hpoly₁]; · exact Hpoly₁
          isplitl [HanonMut₁]; · exact HanonMut₁
          isplitr [Hleaf]; · exact Hbdp₁
          · icases Hleaf with ⟨%huns_f, %t_in, %p_in, %v_in_llbc, %hc_in, #Ha, Hpl_in, Hfr_in⟩ | Huns
            · ileft; isplitr; · ipureintro; exact huns_f
              iexists p_in, v_in_llbc; isplitr; · exact Ha
              isplitl [Hpl_in]; · iright; iexists t_in; isplitr; · ipureintro; exact hc_in; · exact Hpl_in
              · exact Hfr_in
            · iright; exact Huns
        · have hbox := hmodeB_b u C τ_u t_u rfl hC_hole hτ ha
          have hbm_f : cbHasBorrowMutSlice C = false := cm_hasBorrowMutSlice_false_of_noBorrowMut_noBareSlice hnb_b hno_bs_b
          have hnbot_peek : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u)
              (C.plug (.borrowMut ℓ v_in)) τ_u (wit.llbcAnon u) ⊢@{IProp GF}
              ⌜wit.llbcAnon u ≠ .bot⌝ ∗
              OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u)
                (C.plug (.borrowMut ℓ v_in)) τ_u (wit.llbcAnon u) := by
            by_cases h1 : wit.llbcAnon u = .bot
            · iintro Hfr; iexfalso; rw [h1] at Hfr
              iapply (cm_ownValLoanFrac_ne_bot_of_ne_hole sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                (wit.F_anon u) hC_hole hns_b (.borrowMut ℓ v_in) τ_u); iexact Hfr
            · iintro Hfr; isplitr; · { ipureintro; exact h1 }; iexact Hfr
          icases hnbot_peek $$ Hu_fr with ⟨%hnbot, Hu_fr⟩
          irevert Hna; rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u hnbot]; iintro Hna
          icases (borrows_anon_modeB_focus_acc sc.env bswf.sliceCoh bswf.huns_only_slice
            wit.L wit.Γ wit.Γ_symB wit.S γt hns_b hcomp_u rfl
            (fun C_o ℓ_s τ_r ρ inT hC => hno_u_b C_o ℓ_s τ_r ρ inT hC τ_u) hno_bs_b) $$ [Hna Hu_fr] with
            ⟨%t', %p?, %τ_sub, %v_sub, %repl, %⟨hcomp', htgt_cb, hhop, hsh⟩, Hown_p?, Hfr_sub, Hw⟩
          · iframe Hna Hu_fr
          obtain ⟨p', rfl⟩ := hhop hbox
          have hτ_tgt : csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? (.anonHole u C) = some τ_sub := by
            simp only [csHoleTargetTy?, hτ, Option.bind_some, cm_ctxTargetTy?_eq_cb, htgt_cb]
          icases (cs_ownPlace_borrowMut_extract_and_bot sc hwf_st bswf wit.L wit.Γ wit.Γ_symB wit.S γt
              ((wit.F_anon u).atCtx C) ℓ v_in τ_sub t' (some p') v_sub hcomp') $$ [Hown_p? Hfr_sub] with
            ⟨%ρ, %innerTy, %hstrip, Ht'_bot, Hleaf⟩
          have Hfr_bot : ⊢@{IProp GF} OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt .empty (.bot (.ref .erased ty .Mut)) τ_sub .bot := by
            iapply (OwnValLoanFrac_bot_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt .empty (.ref .erased ty .Mut) τ_sub .bot).mpr
            ipureintro; rfl
          icases Hw $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %.empty %(.bot (.ref .erased ty .Mut)) %.bot
            %(hctx_pres_refl C) Ht'_bot Hfr_bot with ⟨Hna_out, Hfr_out⟩
          let llbcAnon₁ : LLBC.Unnamed → LLBCVal := fun w => if w = u then repl .bot else wit.llbcAnon w
          have hnbot_repl : repl .bot ≠ .bot := cm_ownValCtxShape_repl_ne_bot (hsh.1 hbm_f) hC_hole .bot
          have Han₁ : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon₁ llbcAnon₁
              (Ω.setAnon u (C.plug (.bot (.ref .erased ty .Mut)))) := by
            iapply (cs_ownAnonSlots_setAnon_F sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon F_anon₁
              wit.llbcAnon llbcAnon₁ Ω hu (fun w hw => by dsimp only [F_anon₁]; simp [hw])
              (fun w hw => by dsimp only [llbcAnon₁]; simp [hw]))
            isplitl [Han]; · exact Han
            unfold OwnAnonSlot; rw [hτ]; dsimp only [F_anon₁, llbcAnon₁]; simp only [↓reduceIte]; exact Hfr_out
          have Hpoly₁ : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon₁
              (Ω.setAnon u (C.plug (.bot (.ref .erased ty .Mut)))) := by
            iapply (Hclose_poly $$ %(C.plug (.bot (.ref .erased ty .Mut))) %(repl .bot))
            rw [OwnAnonPolySlot_eq sc.env γt llbcAnon₁ hτ ha]
            isplitr; · ipureintro; exact hcomp_u
            simp only [llbcAnon₁, ↓reduceIte]
            rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u hnbot_repl]; exact Hna_out
          have HanonMut₁ : AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
              sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin
              (Ω.setAnon u (C.plug (.bot (.ref .erased ty .Mut)))) env_exec wit.anonApp? llbcAnon₁ :=
            cb_anonMutPayloads_hole_write_bot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
              sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin env_exec wit.anonApp? wit.llbcAnon llbcAnon₁
              (Or.inr (Or.inl ⟨ℓ, v_in, rfl⟩)) hbor hnb_b hns_b hv_nol hupd₁
              (Or.inr ⟨u, C, rfl, rfl, fun _ _ ha' => by rw [ha] at ha'; cases ha'⟩) $$ HanonMut
          have Hbdp₁ : BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc llbcAnon₁
              (Ω.setAnon u (C.plug (.bot (.ref .erased ty .Mut)))) :=
            cs_boxDerefPtrCoherence_of_hole_write_mutBor_bot sc.env fr sc.localPty? hbor hno_boxDeref
              (by simpa [boxDerefPtrPlacesInVal] using hv_bdp0) hupd₁ wit.llbcLoc llbcAnon₁
              (Or.inr (Or.inl ⟨u, C, τ_u, τ_sub, v_sub, repl, .bot, rfl, CbReplShape.of_ownValCtxShape (hsh.1 hbm_f) hns_b, rfl, rfl⟩)) $$ Hbdp
          iexists wit.llbcLoc, llbcAnon₁, ρ, innerTy
          isplitr; · ipureintro; exact ⟨τ_sub, hτ_tgt, hstrip⟩
          isplitr; · ipureintro; exact ⟨fun _ _ he => by cases he, fun _ _ he => by injection he with rfl _; exact ⟨rfl, fun w hw => by simp [llbcAnon₁, hw]⟩⟩
          isplitl [Hloc]; · rw [OwnLocalSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc₁ sc.dropRoot? wit.llbcLoc hloc_eq]; exact Hloc
          isplitl [Han₁]; · exact Han₁
          isplitl [Hpoly₁]; · exact Hpoly₁
          isplitl [HanonMut₁]; · exact HanonMut₁
          isplitr [Hleaf]; · exact Hbdp₁
          · icases Hleaf with ⟨%huns_f, %t_in, %p_in, %v_in_llbc, %hc_in, #Ha, Hpl_in, Hfr_in⟩ | Huns
            · ileft; isplitr; · ipureintro; exact huns_f
              iexists p_in, v_in_llbc; isplitr; · exact Ha
              isplitl [Hpl_in]; · iright; iexists t_in; isplitr; · ipureintro; exact hc_in; · exact Hpl_in
              · exact Hfr_in
            · iright; exact Huns

/-- Step-2 `AnonMutPayloads` update (`Ω₁ → Ω'`, `env_exec → env'`) across `hl.write? Ω₁ v_out = some Ω'`,
    where `hl` is never Mode-A (`hl_not_mA`). -/
theorem cm_anonMutPayloads_step2_upd
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) {Ω₁ Ω' : SymState} {env_exec env' : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω₁ env_exec)
    {hl : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_out : SymVal}
    (hloan_mid : hl.read? Ω₁ = some (.loanMut ℓ ty))
    (hupd₂ : hl.write? Ω₁ v_out = some Ω')
    (hl_not_mA : ∀ u C, hl = .anonHole u C → (wit.anonApp? u).isSome = true)
    (hev_congr : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
      (∀ s, Ω₁.containsSym s → (∀ τ₀, env'.vals s τ₀ = env_exec.vals s τ₀)) →
      True)
    (hev_step : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
      (∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀) →
      (∀ s τ₀, w.containsSym s = true → Ω₁.containsSym s) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env_exec.vals w τ_in a_in →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w τ_in a_in)
    (hvals_sym_bwd : ∀ s τ₀, Ω₁.containsSym s → env'.vals s τ₀ = env_exec.vals s τ₀)
    (hvals_symB_bwd : ∀ σ₀ τ_b a_b, Ω₁.containsSymB σ₀ → env'.vals σ₀ τ_b = some a_b → env_exec.vals σ₀ τ_b = some a_b)
    (hio : env'.innerOrigin = env_exec.innerOrigin)
    (llbcAnon' : LLBC.Unnamed → LLBCVal)
    (hll_ne : ∀ w, (∀ C_l, hl ≠ .anonHole w C_l) → llbcAnon' w = wit.llbcAnon w) :
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₁ env_exec wit.anonApp? wit.llbcAnon ⊢@{IProp GF}
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env' wit.anonApp? llbcAnon' := by
  have han₂_eq : Ω'.anons = Ω₁.anons ∨ ∃ u_l C_l v_rl, hl = .anonHole u_l C_l ∧
      Ω₁.getAnon? u_l = some v_rl ∧ v_rl = C_l.plug (.loanMut ℓ ty) ∧ Ω' = Ω₁.setAnon u_l (C_l.plug v_out) := by
    cases hl with
    | localHole _ _ => exact Or.inl (SymHole.write?_anons_eq hupd₂)
    | anonHole u_l C_l =>
      simp only [SymHole.read?, SymHole.write?] at hloan_mid hupd₂
      cases hu : Ω₁.getAnon? u_l <;> simp [hu] at hloan_mid hupd₂
      rw [SymValCtx.extract?_eq_some_iff] at hloan_mid; subst hloan_mid; exact Or.inr ⟨u_l, C_l, _, rfl, hu, rfl, hupd₂.symm⟩
  rcases han₂_eq with han_eq | ⟨u_l, C_l, v_rl, rfl, hu₁, rfl, rfl⟩
  · unfold AnonMutPayloads; rw [han_eq]
    apply BigSepL.bigSepL_mono; intro _ ⟨u, vu⟩ hmem
    have hu₁ : Ω₁.getAnon? u = some vu := (Ω₁.getAnon?_eq_some_iff_mem_toList u vu).mpr (List.mem_of_getElem? hmem)
    rw [hll_ne u (fun _ h => by cases h)]
    unfold AnonMutSlot
    cases wit.anonTy? u with | none => exact .rfl | some _ =>
      cases wit.anonApp? u with | some _ => exact .rfl | none =>
        exact AnonValMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt wit.U sc.opaqueAdts sc.sglobSig _ _
          (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
          (fun w τ' a' hsym _ hsub hev => hev_step w τ' a'
            (fun ℓ₀ hc => Or.inr (Or.inl ⟨u, vu, by simpa [SymState.getAnon?, han_eq] using hu₁, SubSymVal.containsBorrowShrRes hsub hc⟩))
            (fun s hs => Or.inr (Or.inl ⟨u, vu, hu₁, hsym s hs⟩)) hev)
          (fun s τ₀ hs => hvals_sym_bwd s τ₀ (Or.inr (Or.inl ⟨u, vu, hu₁, hs⟩)))
          (fun σ₀ τ_b a_b hsb ha => hvals_symB_bwd σ₀ τ_b a_b (Or.inr (Or.inl ⟨u, vu, hu₁, cm_containsSym_of_symValContainsSymBTy hsb⟩)) ha)
          (fun _ _ _ _ _ => by simp only [NestedInnerAddrPins_congr_io _ _ _ _ _ _ _ hio]; exact .rfl)
  · unfold AnonMutPayloads
    iintro Han
    icases (BigSepL.bigSepL_perm (PROP := IProp GF) (pa_extTreeMap_erase_cons_perm Ω₁.anons hu₁)).mp $$ Han with ⟨_, Hrest⟩
    dsimp only [SymState.setAnon]
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) (pa_extTreeMap_insert_some_perm Ω₁.anons (C_l.plug v_out) hu₁)).mpr
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    obtain ⟨t_ul, ht_ul⟩ := Option.isSome_iff_exists.mp (hl_not_mA u_l C_l rfl)
    isplitr [Hrest]
    · rw [AnonMutSlot_eq_emp_of_anonApp_some (ht := ht_ul)]; itrivial
    · iapply (BigSepL.bigSepL_mono (fun {_} ⟨w, vw⟩ hmem => ?_)) $$ Hrest
      have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
      have hne : w ≠ u_l := fun heq => by subst heq; dsimp only [SymState.eraseAnon] at hm'; rw [Std.ExtTreeMap.getElem?_erase] at hm'; simp at hm'
      have hw₁ : Ω₁.getAnon? w = some vw := by dsimp only [SymState.eraseAnon, SymState.getAnon?] at hm' ⊢; rw [Std.ExtTreeMap.getElem?_erase] at hm'; simpa [Std.LawfulEqCmp.compare_eq_iff_eq, hne.symm] using hm'
      rw [hll_ne w (fun C₀ he => hne (SymHole.anonHole.inj he).1)]
      unfold AnonMutSlot
      cases wit.anonTy? w with | none => exact .rfl | some _ =>
        cases wit.anonApp? w with | some _ => exact .rfl | none =>
          exact AnonValMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt wit.U sc.opaqueAdts sc.sglobSig _ _
            (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
            (fun w' τ' a' hsym _ hsub hev => hev_step w' τ' a'
              (fun ℓ₀ hc => Or.inr (Or.inl ⟨w, vw, by rw [SymState.getAnon?_setAnon_ne Ω₁ _ hne.symm]; exact hw₁, SubSymVal.containsBorrowShrRes hsub hc⟩))
              (fun s hs => Or.inr (Or.inl ⟨w, vw, hw₁, hsym s hs⟩)) hev)
            (fun s τ₀ hs => hvals_sym_bwd s τ₀ (Or.inr (Or.inl ⟨w, vw, hw₁, hs⟩)))
            (fun σ₀ τ_b a_b hsb ha => hvals_symB_bwd σ₀ τ_b a_b (Or.inr (Or.inl ⟨w, vw, hw₁, cm_containsSym_of_symValContainsSymBTy hsb⟩)) ha)
            (fun _ _ _ _ _ => by simp only [NestedInnerAddrPins_congr_io _ _ _ _ _ _ _ hio]; exact .rfl)

/-- Step-2 `hl` focus & `v_out` write (`Ω₁ → Ω'`) across `localHole` or Mode-B `anonHole`
    (since `hl` is never Mode-A). -/
theorem cm_focus_loanMut_step2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf_st : CharonFunStaticWf sc ac)
    (bswf : BorrowsStaticWf sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω₁ Ω' : SymState} {L : LLBC.Loan → LLBC.Loan} {Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {anonTy? : LLBC.Unnamed → Option SymTy} {anonApp? : LLBC.Unnamed → Option TyApp}
    {F_loc₁ : LocalId → BorShrFracMap} {F_anon₁ : LLBC.Unnamed → BorShrFracMap}
    {llbcLoc₁ : LocalId → LLBCVal} {llbcAnon₁ : LLBC.Unnamed → LLBCVal}
    {hl : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_out : SymVal}
    (F_in : BorShrFracMap)
    (hloan_mid : hl.read? Ω₁ = some (.loanMut ℓ ty))
    (hns_l : hl.insideLoanShr = false)
    (hupd₂ : hl.write? Ω₁ v_out = some Ω')
    (hl_not_mA : ∀ u C, hl = .anonHole u C → (anonApp? u).isSome = true)
    (hno_u_l : ∀ C_o ℓ_s τ_r ρ inT, hl.ctx = C_o.comp (.borrowMut ℓ_s .hole) →
      ∀ τ, cbCtxTargetTy? sc.env.krate C_o τ = some τ_r →
      ovsStripPatternsCore τ_r = .ref ρ inT .Mut → isUnsizedTarget sc.env inT = false)
    (hno_bs_l : cbNoBareSlice hl.ctx = true)
    (htgt_eq : ∀ τ_loan, csHoleTargetTy? sc.env.krate sc.localTy? anonTy? hl = some τ_loan →
      ty.eqUpToErasedRegions τ_loan = true)
    (hvout_bdp0 : boxDerefPtrPlacesInVal v_out = []) :
    let F_loc' := match hl with
      | .localHole x C => fun y => if y = x then (F_loc₁ x).plugCtx C F_in else F_loc₁ y
      | .anonHole _ _ => F_loc₁
    let F_anon' := match hl with
      | .localHole _ _ => F_anon₁
      | .anonHole u C => fun w => if w = u then (F_anon₁ u).plugCtx C F_in else F_anon₁ w
    OwnLocalSlots sc.env L Γ' Γ_symB S γt γf fr
      sc.localTy? sc.localPty? sc.argCount F_loc₁ sc.dropRoot? llbcLoc₁ Ω₁ ∗
    OwnAnonSlots sc.env L Γ' Γ_symB S γt anonTy? F_anon₁ llbcAnon₁ Ω₁ ∗
    OwnAnonPolyVals sc.env γt anonTy? anonApp? llbcAnon₁ Ω₁ ∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc₁ llbcAnon₁ Ω₁ ∗
    (∀ (t'_l : TyApp) (p'_l : MrPlace) (τ_sub_l : SymTy),
      ⌜SymTyAppCompat sc.env τ_sub_l t'_l ∧ ty.eqUpToErasedRegions τ_sub_l = true⌝ -∗
      (L ℓ ↦addr p'_l) -∗
      ∃ v_out_llbc : LLBCVal,
        (evalTyAppPreds sc.env.hκ.toInstCtx t'_l).ownPlace γt p'_l v_out_llbc ∗
        OwnValLoanFrac sc.env L Γ' Γ_symB S γt F_in v_out τ_sub_l v_out_llbc) ⊢@{IProp GF}
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (∃ (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal),
          ⌜(∀ x_l C_l, hl = .localHole x_l C_l →
              llbcAnon' = llbcAnon₁ ∧ ∀ y, y ≠ x_l → llbcLoc' y = llbcLoc₁ y) ∧
            (∀ u_l C_l, hl = .anonHole u_l C_l →
              llbcLoc' = llbcLoc₁ ∧ ∀ w, w ≠ u_l → llbcAnon' w = llbcAnon₁ w)⌝ ∗
          OwnLocalSlots sc.env L Γ' Γ_symB S γt γf fr
            sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω' ∗
          OwnAnonSlots sc.env L Γ' Γ_symB S γt anonTy? F_anon' llbcAnon' Ω' ∗
          OwnAnonPolyVals sc.env γt anonTy? anonApp? llbcAnon' Ω' ∗
          BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω') := by
  intro F_loc' F_anon'
  have hctx_pres_refl : ∀ C : SymValCtx,
      OvsCtxPreserves C L L Γ' Γ' Γ_symB Γ_symB S S := fun _ =>
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
     fun _ _ => rfl⟩
  iintro ⟨Hloc, Han, Hpoly, #Hbdp, Hmake⟩
  cases hl with
  | localHole x C =>
    have hx_dest : ∃ v_r, Ω₁.getLocal? x = some (.live v_r) ∧ v_r = C.plug (.loanMut ℓ ty) ∧
        Ω' = Ω₁.setLocal x (.live (C.plug v_out)) := by
      simp only [SymHole.read?, SymHole.write?] at hloan_mid hupd₂
      cases hx : Ω₁.getLocal? x <;> simp [hx] at hloan_mid hupd₂
      rename_i sl; cases sl <;> simp at hloan_mid hupd₂
      rw [SymValCtx.extract?_eq_some_iff] at hloan_mid; subst hloan_mid; exact ⟨_, rfl, rfl, hupd₂.symm⟩
    obtain ⟨v_r, hx, rfl, rfl⟩ := hx_dest
    have han_eq : (Ω₁.setLocal x (.live (C.plug v_out))).anons = Ω₁.anons := rfl
    by_cases hndg : x ≠ 1 ∨ sc.dropRoot? = none
    · cases hty : sc.localTy? x with
      | none =>
        iexfalso
        icases (OwnLocalSlots_update sc.env L Γ' Γ_symB S γt γf fr sc.localTy? sc.localPty?
          sc.argCount F_loc₁ sc.dropRoot? llbcLoc₁ Ω₁ hx).mp $$ Hloc with ⟨Hx, _⟩
        have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨h1, h2⟩ => by
          rcases hndg with h | h; exact h h1; rw [h] at h2; cases h2
        irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hneg, hty]; iintro %hf; cases hf
      | some τ_x =>
        cases hpty : sc.localPty? x with
        | none =>
          iexfalso
          icases (OwnLocalSlots_update sc.env L Γ' Γ_symB S γt γf fr sc.localTy? sc.localPty?
            sc.argCount F_loc₁ sc.dropRoot? llbcLoc₁ Ω₁ hx).mp $$ Hloc with ⟨Hx, _⟩
          have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨h1, h2⟩ => by
            rcases hndg with h | h; exact h h1; rw [h] at h2; cases h2
          irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hneg, hty, hpty]; iintro %hf; cases hf
        | some pty =>
          have hinfo := hwf_st.localInfo x τ_x hty
          have hpty_eq : hinfo.pty = pty := by have h1 := hinfo.hpty; rw [hpty] at h1; exact Option.some.inj h1
          have hcomp : SymTyAppCompat sc.env τ_x (TyApp.ofPoly sc.env.hκ.toInstCtx pty) := by
            rw [hwf_st.hκ, ← hpty_eq]; exact hinfo.hcompat
          ihave Hacc := lupd_locals_ownValPlace_acc sc.env L Γ' Γ_symB S γt γf fr
            F_loc₁ llbcLoc₁ (E := ⊤) (F := ↑unsyncN) Ω₁ hndg hx hty hpty $$ Hloc
          iapply (LUpd1Steps_mono 0 sc.env.hκ.toInstCtx γt γf) $$ [Han Hpoly Hmake] Hacc
          iintro ⟨%id, %ba, %sz, %al, %rty, _, _, _, Hvp, Hclose⟩
          unfold OwnValPlace at Hvp; icases Hvp with ⟨Hfrac, Hpl⟩
          icases (borrows_placed_hole_focus_acc sc.env bswf.sliceCoh bswf.huns_only_slice
            L Γ' Γ_symB S γt hns_l hcomp rfl
            (fun C_o ℓ_s τ_r ρ inT hC => hno_u_l C_o ℓ_s τ_r ρ inT hC τ_x) hno_bs_l) $$ [Hpl Hfrac] with
            ⟨%t'_l, %p'_l, %τ_sub_l, %v_sub_l, %repl_l, %⟨hcomp'_l, htgt_cb, hsh_l⟩, Ht'_l, Hfr_sub_l, Hw_l⟩
          have hτ_tgt : csHoleTargetTy? sc.env.krate sc.localTy? anonTy? (.localHole x C) = some τ_sub_l := by
            simp only [csHoleTargetTy?, hty, Option.bind_some, cm_ctxTargetTy?_eq_cb, htgt_cb]
          have heq_sub : ty.eqUpToErasedRegions τ_sub_l = true := htgt_eq τ_sub_l hτ_tgt
          icases (OwnValLoanFrac_loanMut_iff sc.env L Γ' Γ_symB S γt ((F_loc₁ x).atCtx C) ℓ ty τ_sub_l v_sub_l).mp $$ Hfr_sub_l with %hv_eq
          subst hv_eq
          ihave #Haddr := (hcomp'_l.ownPlace_loanMut_iff_any γt p'_l (L ℓ)).1 $$ Ht'_l
          icases Hmake $$ %t'_l %p'_l %τ_sub_l %⟨hcomp'_l, heq_sub⟩ Haddr with ⟨%v_out_llbc, Hpl_out_l, Hfr_out_l⟩
          icases Hw_l $$ %L %Γ' %Γ_symB %S %F_in %v_out %v_out_llbc %(hctx_pres_refl C) Hpl_out_l Hfr_out_l with
            ⟨Hpl_root, Hfr_root⟩
          have Hvp' : OwnValPlace sc.env L Γ' Γ_symB S γt ((F_loc₁ x).plugCtx C F_in)
              (stackPlace id ba) (C.plug v_out) τ_x pty (repl_l v_out_llbc) := by
            unfold OwnValPlace; iframe Hfr_root Hpl_root
          ihave Hloc_upd := Hclose $$ %(C.plug v_out) %(repl_l v_out_llbc) %⊤ %(↑unsyncN) Hvp'
          iapply (LUpd1Steps_mono 0 sc.env.hκ.toInstCtx γt γf) $$ [Han Hpoly] Hloc_upd
          iintro Hloc'
          let llbcLoc' : LocalId → LLBCVal := fun y => if y = x then repl_l v_out_llbc else llbcLoc₁ y
          have Hbdp_arg : (∃ (x_l : LocalId) (C_l : SymValCtx) (τ τ_sub : SymTy) (v_sub : LLBCVal)
                  (repl_b : LLBCVal → LLBCVal) (u : LLBCVal),
                SymHole.localHole x C = .localHole x_l C_l ∧
                CbReplShape (krate := sc.env.krate) C_l τ (llbcLoc₁ x_l) τ_sub v_sub repl_b ∧
                llbcLoc' = (fun y => if y = x_l then repl_b u else llbcLoc₁ y) ∧
                llbcAnon₁ = llbcAnon₁) ∨
              (∃ (u : LLBC.Unnamed) (C_l : SymValCtx) (τ τ_sub : SymTy) (v_sub : LLBCVal)
                  (repl_b : LLBCVal → LLBCVal) (u_new : LLBCVal),
                SymHole.localHole x C = .anonHole u C_l ∧
                CbReplShape (krate := sc.env.krate) C_l τ (llbcAnon₁ u) τ_sub v_sub repl_b ∧
                llbcLoc' = llbcLoc₁ ∧ llbcAnon₁ = (fun w => if w = u then repl_b u_new else llbcAnon₁ w)) ∨
              (∃ (u : LLBC.Unnamed) (u_new : LLBCVal),
                SymHole.localHole x C = .anonHole u .hole ∧
                llbcLoc' = llbcLoc₁ ∧ llbcAnon₁ = (fun w => if w = u then u_new else llbcAnon₁ w)) ∨
              (llbcLoc' = llbcLoc₁ ∧ llbcAnon₁ = llbcAnon₁) := by
            by_cases hbm : cbHasBorrowMutSlice C = true
            · refine Or.inr (Or.inr (Or.inr ⟨funext fun y => ?_, rfl⟩))
              by_cases hy : y = x <;> simp [llbcLoc', hy, hsh_l.2 hbm]
            · have hbm_f : cbHasBorrowMutSlice C = false := Bool.eq_false_iff.mpr hbm
              exact Or.inl ⟨x, C, τ_x, τ_sub_l, .loanMut (L ℓ), repl_l, v_out_llbc, rfl,
                CbReplShape.of_ownValCtxShape (hsh_l.1 hbm_f) hns_l, rfl, rfl⟩
          have Hbdp' : BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon₁
              (Ω₁.setLocal x (.live (C.plug v_out))) :=
            cs_boxDerefPtrCoherence_of_hole_write sc.env fr sc.localPty? hloan_mid hupd₂
              (by simp [boxDerefPtrPlacesInVal]) hvout_bdp0 (Or.inl rfl) llbcLoc' llbcAnon₁ Hbdp_arg $$ Hbdp
          iexists llbcLoc', llbcAnon₁
          isplitr; · ipureintro; exact ⟨fun _ _ he => by injection he with rfl _; exact ⟨rfl, fun y hy => by simp [llbcLoc', hy]⟩, fun _ _ he => by cases he⟩
          isplitl [Hloc']; · exact Hloc'
          isplitl [Han]; · rw [OwnAnonSlots_absPerm sc.env L Γ' Γ_symB S γt anonTy? F_anon' llbcAnon₁ han_eq]; exact Han
          isplitl [Hpoly]; · rw [OwnAnonPolyVals_absPerm sc.env γt anonTy? anonApp? llbcAnon₁ han_eq]; exact Hpoly
          · exact Hbdp'
    · exfalso; rcases hwf_st.hdropGuard 1 with h1 | hnone
      · have hx1 : x = 1 := Classical.byContradiction fun hne => hndg (Or.inl hne)
        exact h1 hx1
      · exact hndg (Or.inr hnone)
  | anonHole u C =>
    have hu_dest : ∃ v_r, Ω₁.getAnon? u = some v_r ∧ v_r = C.plug (.loanMut ℓ ty) ∧
        Ω' = Ω₁.setAnon u (C.plug v_out) := by
      simp only [SymHole.read?, SymHole.write?] at hloan_mid hupd₂
      cases hu : Ω₁.getAnon? u <;> simp [hu] at hloan_mid hupd₂
      rw [SymValCtx.extract?_eq_some_iff] at hloan_mid; subst hloan_mid; exact ⟨_, rfl, rfl, hupd₂.symm⟩
    obtain ⟨v_r, hu, rfl, rfl⟩ := hu_dest
    have hloc_eq : (Ω₁.setAnon u (C.plug v_out)).locals = Ω₁.locals := rfl
    unfold LUpd1 LUpd; iintro Hframe Hpool; imodintro; iframe Hframe Hpool
    icases (OwnAnonSlots_update sc.env L Γ' Γ_symB S γt anonTy? F_anon₁ llbcAnon₁ Ω₁ hu).mp $$ Han with
      ⟨Hu_fr, Hclose_an⟩
    unfold OwnAnonSlot
    cases hτ : anonTy? u with
    | none => iexfalso; iexact Hu_fr
    | some τ_u =>
      obtain ⟨t_u, ha⟩ := Option.isSome_iff_exists.mp (hl_not_mA u C rfl)
      icases (OwnAnonPolyVals_update sc.env γt anonTy? anonApp? llbcAnon₁ Ω₁ hu).mp $$ Hpoly with ⟨Hu_pl, Hclose_poly⟩
      rw [OwnAnonPolySlot_eq sc.env γt llbcAnon₁ hτ ha] at Hu_pl
      icases Hu_pl with ⟨%hcomp_u, Hna⟩
      have hnbot_peek : OwnValLoanFrac sc.env L Γ' Γ_symB S γt (F_anon₁ u)
          (C.plug (.loanMut ℓ ty)) τ_u (llbcAnon₁ u) ⊢@{IProp GF}
          ⌜llbcAnon₁ u ≠ .bot⌝ ∗
          OwnValLoanFrac sc.env L Γ' Γ_symB S γt (F_anon₁ u)
            (C.plug (.loanMut ℓ ty)) τ_u (llbcAnon₁ u) := by
        by_cases h1 : llbcAnon₁ u = .bot
        · iintro Hfr; iexfalso; rw [h1] at Hfr
          by_cases hC_h : C = .hole
          · subst hC_h; simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole] at Hfr
            icases (OwnValLoanFrac_loanMut_iff sc.env L Γ' Γ_symB S γt (F_anon₁ u) ℓ ty τ_u .bot).mp $$ Hfr with %hf; cases hf
          · iapply (cm_ownValLoanFrac_ne_bot_of_ne_hole sc.env L Γ' Γ_symB S γt (F_anon₁ u) hC_h hns_l (.loanMut ℓ ty) τ_u); iexact Hfr
        · iintro Hfr; isplitr; · { ipureintro; exact h1 }; iexact Hfr
      icases hnbot_peek $$ Hu_fr with ⟨%hnbot, Hu_fr⟩
      irevert Hna; rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u hnbot]; iintro Hna
      icases (borrows_anon_modeB_focus_acc sc.env bswf.sliceCoh bswf.huns_only_slice
        L Γ' Γ_symB S γt hns_l hcomp_u rfl
        (fun C_o ℓ_s τ_r ρ inT hC => hno_u_l C_o ℓ_s τ_r ρ inT hC τ_u) hno_bs_l) $$ [Hna Hu_fr] with
        ⟨%t'_l, %p?, %τ_sub_l, %v_sub_l, %repl_l, %⟨hcomp'_l, htgt_cb, _, hsh_l⟩, Hown_p?, Hfr_sub_l, Hw_l⟩
      · iframe Hna Hu_fr
      icases (OwnValLoanFrac_loanMut_iff sc.env L Γ' Γ_symB S γt ((F_anon₁ u).atCtx C) ℓ ty τ_sub_l v_sub_l).mp $$ Hfr_sub_l with %hv_eq
      subst hv_eq
      cases p? with
      | none =>
        dsimp only [OwnValAtPlaceOrNoAddr] at Hown_p?
        iexfalso; iapply (cs_ownNoAddr_loanMut_false hcomp'_l (L ℓ)); iexact Hown_p?
      | some p'_l =>
        dsimp only [OwnValAtPlaceOrNoAddr] at Hown_p?
        have hτ_tgt : csHoleTargetTy? sc.env.krate sc.localTy? anonTy? (.anonHole u C) = some τ_sub_l := by
          simp only [csHoleTargetTy?, hτ, Option.bind_some, cm_ctxTargetTy?_eq_cb, htgt_cb]
        have heq_sub : ty.eqUpToErasedRegions τ_sub_l = true := htgt_eq τ_sub_l hτ_tgt
        ihave #Haddr := (hcomp'_l.ownPlace_loanMut_iff_any γt p'_l (L ℓ)).1 $$ Hown_p?
        icases Hmake $$ %t'_l %p'_l %τ_sub_l %⟨hcomp'_l, heq_sub⟩ Haddr with ⟨%v_out_llbc, Hpl_out_l, Hfr_out_l⟩
        icases Hw_l $$ %L %Γ' %Γ_symB %S %F_in %v_out %v_out_llbc %(hctx_pres_refl C) Hpl_out_l Hfr_out_l with
          ⟨Hna_out, Hfr_out⟩
        let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then repl_l v_out_llbc else llbcAnon₁ w
        have Han' : OwnAnonSlots sc.env L Γ' Γ_symB S γt anonTy? F_anon' llbcAnon'
            (Ω₁.setAnon u (C.plug v_out)) := by
          iapply (cs_ownAnonSlots_setAnon_F sc.env L Γ' Γ_symB S γt anonTy? F_anon₁ F_anon'
            llbcAnon₁ llbcAnon' Ω₁ hu (fun w hw => by dsimp only [F_anon']; simp [hw])
            (fun w hw => by dsimp only [llbcAnon']; simp [hw]))
          isplitl [Han]; · exact Han
          unfold OwnAnonSlot; rw [hτ]; dsimp only [F_anon', llbcAnon']; simp only [↓reduceIte]; exact Hfr_out
        have Hpoly' : OwnAnonPolyVals sc.env γt anonTy? anonApp? llbcAnon'
            (Ω₁.setAnon u (C.plug v_out)) := by
          iapply (Hclose_poly $$ %(C.plug v_out) %(repl_l v_out_llbc))
          rw [OwnAnonPolySlot_eq sc.env γt llbcAnon' hτ ha]
          isplitr; · ipureintro; exact hcomp_u
          simp only [llbcAnon', ↓reduceIte]
          cases hr : repl_l v_out_llbc
          · simp only [ownValNoAddrAppOpt_bot]; itrivial
          all_goals (dsimp only [ownValNoAddrAppOpt]; rw [← hr]; exact Hna_out)
        have Hbdp_arg : (∃ (x_l : LocalId) (C_l : SymValCtx) (τ τ_sub : SymTy) (v_sub : LLBCVal)
                (repl_b : LLBCVal → LLBCVal) (u_b : LLBCVal),
              SymHole.anonHole u C = .localHole x_l C_l ∧
              CbReplShape (krate := sc.env.krate) C_l τ (llbcLoc₁ x_l) τ_sub v_sub repl_b ∧
              llbcLoc₁ = (fun y => if y = x_l then repl_b u_b else llbcLoc₁ y) ∧
              llbcAnon' = llbcAnon₁) ∨
            (∃ (u_id : LLBC.Unnamed) (C_l : SymValCtx) (τ τ_sub : SymTy) (v_sub : LLBCVal)
                (repl_b : LLBCVal → LLBCVal) (u_new : LLBCVal),
              SymHole.anonHole u C = .anonHole u_id C_l ∧
              CbReplShape (krate := sc.env.krate) C_l τ (llbcAnon₁ u_id) τ_sub v_sub repl_b ∧
              llbcLoc₁ = llbcLoc₁ ∧ llbcAnon' = (fun w => if w = u_id then repl_b u_new else llbcAnon₁ w)) ∨
            (∃ (u_id : LLBC.Unnamed) (u_new : LLBCVal),
              SymHole.anonHole u C = .anonHole u_id .hole ∧
              llbcLoc₁ = llbcLoc₁ ∧ llbcAnon' = (fun w => if w = u_id then u_new else llbcAnon₁ w)) ∨
            (llbcLoc₁ = llbcLoc₁ ∧ llbcAnon' = llbcAnon₁) := by
          by_cases hbm : cbHasBorrowMutSlice C = true
          · refine Or.inr (Or.inr (Or.inr ⟨rfl, funext fun w => ?_⟩))
            by_cases hw : w = u <;> simp [llbcAnon', hw, hsh_l.2 hbm]
          · have hbm_f : cbHasBorrowMutSlice C = false := Bool.eq_false_iff.mpr hbm
            exact Or.inr (Or.inl ⟨u, C, τ_u, τ_sub_l, .loanMut (L ℓ), repl_l, v_out_llbc, rfl,
              CbReplShape.of_ownValCtxShape (hsh_l.1 hbm_f) hns_l, rfl, rfl⟩)
        have Hbdp' : BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc₁ llbcAnon'
            (Ω₁.setAnon u (C.plug v_out)) :=
          cs_boxDerefPtrCoherence_of_hole_write sc.env fr sc.localPty? hloan_mid hupd₂
            (by simp [boxDerefPtrPlacesInVal]) hvout_bdp0 (Or.inl rfl) llbcLoc₁ llbcAnon' Hbdp_arg $$ Hbdp
        iexists llbcLoc₁, llbcAnon'
        isplitr; · ipureintro; exact ⟨fun _ _ he => by cases he, fun _ _ he => by injection he with rfl _; exact ⟨rfl, fun w hw => by simp [llbcAnon', hw]⟩⟩
        isplitl [Hloc]; · rw [OwnLocalSlots_absPerm sc.env L Γ' Γ_symB S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc₁ hloc_eq]; exact Hloc
        isplitl [Han']; · exact Han'
        isplitl [Hpoly']; · exact Hpoly'
        · exact Hbdp'

end MutTwoStepFocus

/-! ## Section 2: Concrete `#8`, `#9`, `#10`, `#11` Transports (`BorrowsOps`) -/

section MutConcreteTransports

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem cm_endMutLoanLocal_target_read_eq
    {Ω : SymState} {h_loan : SymLoanTarget} {hl : SymHole} {ℓ : LLBC.Loan} {ty : SymTy}
    {v_out : SymVal} {Ω₁ Ω' : SymState}
    (hloc : h_loan.absId? = none)
    (hloan : h_loan.read? Ω = some (.loanMut ℓ ty))
    (hupd₂ : h_loan.replaceWithVal? Ω₁ v_out = some Ω') :
    hl = match h_loan with | .symHole h => h | .absHole _ _ _ => .localHole 0 .hole →
      hl.read? Ω = some (.loanMut ℓ ty) ∧ hl.write? Ω₁ v_out = some Ω' := by
  cases h_loan with
  | symHole h => intro rfl; exact ⟨hloan, hupd₂⟩
  | absHole _ _ _ => simp [SymLoanTarget.absId?] at hloc

private theorem cm_slice_to_array_ownValLoanFrac
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf_st : CharonFunStaticWf sc ac)
    (bswf : BorrowsStaticWf sc)
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {F : BorShrFracMap} {elemTy₀ elemTy elemTy' : SymTy} {es : List SymVal}
    {len : Nat} {vs : List LLBCVal}
    (heq_el : elemTy'.eqUpToErasedRegions elemTy = true)
    (hlen : es.length = len) :
    OwnValLoanFrac sc.env L Γ Γ_symB S γt F (.slice elemTy₀ es) (.slice elemTy') (.slice vs) ⊢@{IProp GF}
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F (.array elemTy₀ es) (.array elemTy len) (.array vs) := by
  have hl : ∀ (k : Nat) (gs : List SymVal) (ls : List LLBCVal),
      OwnValLoanFracList sc.env L Γ Γ_symB S γt F k gs (List.replicate gs.length elemTy') ls ⊢@{IProp GF}
      OwnValLoanFracList sc.env L Γ Γ_symB S γt F k gs (List.replicate gs.length elemTy) ls := by
    intro k gs; induction gs generalizing k with
    | nil => intro ls; cases ls <;> unfold OwnValLoanFracList <;> rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
    | cons g gs ih =>
      intro ls; cases ls with
      | nil => unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
      | cons l ls' =>
        unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
        dsimp only [List.length_cons, List.replicate]
        exact BI.sep_mono
          (by unfold OwnValLoanFrac at *; exact ownValLoanFracCore_eqUpToErasedRegions sc.env L Γ Γ_symB S γt
            hwf_st.hiBridge.eraseRes bswf.sliceCoh.eraseSem true (F.atIdx k) g elemTy' elemTy l heq_el)
          (ih (k + 1) ls')
  refine (OwnValLoanFrac_slice_iff sc.env L Γ Γ_symB S γt F elemTy₀ elemTy' es vs).1.trans ?_
  iintro ⟨%hvs_len, Hlist⟩
  iapply (OwnValLoanFrac_array_iff sc.env L Γ Γ_symB S γt F elemTy₀ elemTy es len vs).2
  isplitr; · ipureintro; exact ⟨hlen, hvs_len⟩
  exact hl 0 es vs $$ Hlist

private theorem cm_isUnsizedTarget_of_strip_slice
    (sc : CharonStateCtx T GF Eff pc krate fd) (bswf : BorrowsStaticWf sc)
    {τ el : SymTy} (hs : ovsStripPatternsCore τ = .slice el) :
    isUnsizedTarget sc.env τ = true := by
  dsimp only [isUnsizedTarget]
  rw [← bswf.sliceCoh.stripPatSem, hs]
  cases hsm : sc.env.resolveSem? (.slice el) with
  | none => rfl
  | some I => simp [(bswf.sliceCoh.sliceCoh hsm).1]

private theorem cm_eqUpToErasedRegions_strip_slice_contra
    {elemTy : SymTy} {len : Nat} {innerTy el : SymTy}
    (hs : ovsStripPatternsCore innerTy = .slice el)
    (heq : (SymTy.array elemTy len).eqUpToErasedRegions innerTy = true) : False := by
  have h1 : (SymTy.array elemTy len).eraseAllRegions = innerTy.eraseAllRegions :=
    (eqUpToErasedRegions_iff _ _).mp heq
  cases innerTy <;> simp [SymTy.eraseAllRegions, SymTy.substRegion, ovsStripPatternsCore] at hs h1

private theorem cm_peel_ownValLoanFrac_slice
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (v_sym : SymVal) (el v_llbc : LLBCVal)
    (hnot : ∀ t ℓ' σ sn, v_sym ≠ .bot t ∧ v_sym ≠ .loanMut ℓ' t ∧
      v_sym ≠ .ignored t ∧ v_sym ≠ .sym σ t ∧ v_sym ≠ .symB σ t ∧ v_sym ≠ .loanShr ℓ' sn) :
    ∀ τ : SymTy, ovsStripPatternsCore τ = .slice el →
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
        OwnValLoanFrac env L Γ Γ_symB S γt F v_sym (.slice el) v_llbc
  | .pattern base pat, hs =>
    (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F v_sym base pat v_llbc hnot).1.trans
      (cm_peel_ownValLoanFrac_slice env L Γ Γ_symB S γt F v_sym el v_llbc hnot base
        (by simpa [ovsStripPatternsCore] using hs))
  | .slice _, hs => by simp only [ovsStripPatternsCore] at hs; rw [hs]; exact .rfl
  | .scalar _, hs | .tuple _, hs | .array _ _, hs | .adt _ _ _ _ _, hs | .box _, hs
  | .ref _ _ _, hs | .rawPtr _ _, hs | .fnDef _ _, hs | .fnPtr _ _, hs
  | .typeVar _, hs | .traitType _ _, hs | .never, hs => by simp [ovsStripPatternsCore] at hs

private theorem cm_peel_ownValLoanFrac_slice_sym
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    {H_sl : HiTyRel T GF Eff pc} (σ : SymId) (τ_b el : SymTy) (v_llbc : LLBCVal)
    (hres : env.resolve? (.slice el) = some H_sl) :
    ∀ τ : SymTy, ovsStripPatternsCore τ = .slice el →
      OwnValLoanFrac env L Γ Γ_symB S γt F (.sym σ τ_b) τ v_llbc ⊢@{IProp GF}
        OwnValLoanFrac env L Γ Γ_symB S γt F (.sym σ τ_b) (.slice el) v_llbc
  | .pattern base pat, hs => by
    unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]
    exact cm_peel_ownValLoanFrac_slice_sym env L Γ Γ_symB S γt F σ τ_b el v_llbc hres base
      (by simpa [ovsStripPatternsCore] using hs)
  | .slice _, hs => by simp only [ovsStripPatternsCore] at hs; rw [hs]; exact .rfl
  | .scalar _, hs | .tuple _, hs | .array _ _, hs | .adt _ _ _ _ _, hs | .box _, hs
  | .ref _ _ _, hs | .rawPtr _ _, hs | .fnDef _ _, hs | .fnPtr _ _, hs
  | .typeVar _, hs | .traitType _ _, hs | .never, hs => by simp [ovsStripPatternsCore] at hs

private theorem cm_peel_ownValLoanFrac_slice_symB
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (σ : SymId) (τ_b el : SymTy) (v_llbc : LLBCVal)
    (hpat : ∀ base pat, ∀ t : SymTy, t = .pattern base pat →
      OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ τ_b) t v_llbc ⊢@{IProp GF}
        OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ τ_b) base v_llbc) :
    ∀ τ : SymTy, ovsStripPatternsCore τ = .slice el →
      OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ τ_b) τ v_llbc ⊢@{IProp GF}
        OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ τ_b) (.slice el) v_llbc
  | .pattern base pat, hs =>
    (hpat base pat (.pattern base pat) rfl).trans
      (cm_peel_ownValLoanFrac_slice_symB env L Γ Γ_symB S γt F σ τ_b el v_llbc hpat base
        (by simpa [ovsStripPatternsCore] using hs))
  | .slice _, hs => by simp only [ovsStripPatternsCore] at hs; rw [hs]; exact .rfl
  | .scalar _, hs | .tuple _, hs | .array _ _, hs | .adt _ _ _ _ _, hs | .box _, hs
  | .ref _ _ _, hs | .rawPtr _ _, hs | .fnDef _ _, hs | .fnPtr _ _, hs
  | .typeVar _, hs | .traitType _ _, hs | .never, hs => by simp [ovsStripPatternsCore] at hs

/-- **#8 (`endMutLoanLocalPlainTransport`)**: Concrete Phase-2 transport for `endMutLoanLocal`
    when `v_in` is neither `.sym σ (.slice _)` nor `.symB σ (.slice _)` at `.array`, covering
    sized values and literal `.slice` → `.array` coercion (`[P1-3]`). -/
theorem borrows_endMutLoanLocal_plain_transport
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf_st : CharonFunStaticWf sc ac)
    (bswf : BorrowsStaticWf sc)
    (delta : BorrowsUpstreamDelta sc) :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_loan : SymLoanTarget) (h_bor : SymHole) (ℓ : LLBC.Loan) (ty : SymTy) (v_in v_out : SymVal),
      h_loan.absId? = none →
      h_loan.read? Ω = some (.loanMut ℓ ty) →
      h_bor.read? Ω = some (.borrowMut ℓ v_in) →
      h_loan.insideLoanShr = false →
      h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
      v_in.canEndMutBor = true →
      coerceEndedMutVal ty v_in = some v_out →
      h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁ →
      ¬ Ω₁.containsBorrowMut ℓ →
      h_loan.replaceWithVal? Ω₁ v_out = some Ω' →
      (∀ elemTy len σ elemTy', ty = .array elemTy len →
        v_in ≠ .sym σ (.slice elemTy') ∧ v_in ≠ .symB σ (.slice elemTy')) →
      (∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') →
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂) := by
  intro extPin₁ extPin₂ γt γf fr Ω Ω₁ Ω' env_exec wit h_loan h_bor ℓ ty v_in v_out
    hloc hloan hbor hns_l ⟨hnb_b, hns_b⟩ hcan hcoerce hupd₁ hnoEnd hupd₂ hnot_sym_unsize hExtPin
  cases h_loan with
  | absHole _ _ _ => simp [SymLoanTarget.absId?] at hloc
  | symHole hl =>
    dsimp only [SymLoanTarget.read?, SymLoanTarget.insideLoanShr, SymLoanTarget.replaceWithVal?] at hloan hns_l hupd₂
    obtain ⟨hdisj_loc, hdisj_an, hloan_mid⟩ := cs_endMutLoanLocal_disjoint_roots hloan hbor hupd₁ hupd₂
    have hv_nol : v_in.hasLoans = false := SymVal.hasLoans_false_of_canEndMutBor hcan
    iintro Hbody
    icases delta.endMutLoanLocal_compat $$ Hbody with ⟨%hcompat, Hbody⟩
    icases delta.holeCtxAdmissible $$ Hbody with ⟨%hadm, Hbody⟩
    icases delta.anonModeB_writeBot_hasAddrHop $$ Hbody with ⟨%hmodeB, Hbody⟩
    have hc := hcompat hloan hbor hns_l hnb_b hns_b hcan hcoerce hupd₁ hupd₂
    obtain ⟨hvout_bdp0, hno_bdp, hbor_ty, hl_ty, hty_sized, hsl_len_match, hbor_mA, hl_not_mA, hmeta_arr, _, huns_compat⟩ := hc
    have hvin_bdp0 : boxDerefPtrPlacesInVal (.borrowMut ℓ v_in) = [] := by
      rcases coerceEndedMutVal_elim hcoerce with rfl | ⟨_, _, _, _, rfl, rfl, _, _⟩ <;>
        simpa [boxDerefPtrPlacesInVal] using hvout_bdp0
    unfold CharonStateInterpBody
    icases Hbody with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin, huns, hsbLeaf, hqret, hlocCov, habsCov, hsymBF, hfAbsF, hextPin⟩,
      #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    have huns' := huns_compat huns
    have hextPin' := hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hextPin
    have hno_u_b : ∀ C_o ℓ_s τ_r ρ inT, h_bor.ctx = C_o.comp (.borrowMut ℓ_s .hole) →
        ∀ τ, cbCtxTargetTy? sc.env.krate C_o τ = some τ_r →
        ovsStripPatternsCore τ_r = .ref ρ inT .Mut → isUnsizedTarget sc.env inT = false := fun C_o ℓ_s τ_r ρ inT hC τ ht hr =>
      hadm.1 h_bor C_o ℓ_s τ τ_r ρ inT (by simp [hbor]) hC ht hr
    have hno_bs_b : cbNoBareSlice h_bor.ctx = true := hadm.2 h_bor (by simp [hbor])
    have hmodeB_b : ∀ u C τ_u t_u, h_bor = .anonHole u C → C ≠ .hole →
        wit.anonTy? u = some τ_u → wit.anonApp? u = some t_u → cbHasAddrHop C = true := fun u C τ_u t_u h_eq hne hτ ha =>
      hmodeB (h_eq ▸ hbor) hns_b hne hτ ha (Or.inr (Or.inr (Or.inr ⟨ℓ, v_in, rfl⟩)))
    have hmodeA_b : ∀ u C, h_bor = .anonHole u C → wit.anonApp? u = none →
        C.insideBorrowMut = false ∧ v_in.hasMutBorrow = false ∧
        ∀ τ_bor ρ innerTy, csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? h_bor = some τ_bor →
          ovsStripPatternsCore τ_bor = .ref ρ innerTy .Mut →
          isUnsizedTarget sc.env innerTy = true ∨ (sc.env.resolve? innerTy).isSome = true := hbor_mA
    have hstep1 := cm_focus_borrowMut_step1 sc hwf_st bswf γt γf fr wit hbor hnb_b hns_b hv_nol hupd₁
      hno_bdp hno_u_b hno_bs_b hmodeB_b hmodeA_b hvin_bdp0 $$ [Hloc Han Hpoly HanonMut Hbdp]
    · iframe Hloc Han Hpoly HanonMut Hbdp
    iapply (LUpd1Steps_mono 0 sc.env.hκ.toInstCtx γt γf) $$
      [Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hret] hstep1
    iintro ⟨%llbcLoc₁, %llbcAnon₁, %ρ, %innerTy, %⟨τ_bor, hτ_bor, hstrip_bor⟩, _,
      Hloc₁, Han₁, Hpoly₁, HanonMut₁, #Hbdp₁, Hleaf⟩
    have hno_u_l : ∀ C_o ℓ_s τ_r ρ inT, hl.ctx = C_o.comp (.borrowMut ℓ_s .hole) →
        ∀ τ, cbCtxTargetTy? sc.env.krate C_o τ = some τ_r →
        ovsStripPatternsCore τ_r = .ref ρ inT .Mut → isUnsizedTarget sc.env inT = false := fun C_o ℓ_s τ_r ρ inT hC τ ht hr =>
      hadm.1 hl C_o ℓ_s τ τ_r ρ inT (by simp [hloan]) hC ht hr
    have hno_bs_l : cbNoBareSlice hl.ctx = true := hadm.2 hl (by simp [hloan])
    let F_in := (match h_bor with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner
    have hstep2 := cm_focus_loanMut_step2 sc hwf_st bswf γt γf fr F_in hloan_mid hns_l hupd₂ hl_not_mA
      hno_u_l hno_bs_l hl_ty hvout_bdp0 $$ [Hloc₁ Han₁ Hpoly₁ Hbdp₁ Hleaf]
    · iframe Hloc₁ Han₁ Hpoly₁ Hbdp₁
      iintro %t'_l %p'_l %τ_sub_l %⟨hcomp'_l, heq_sub⟩ #Haddr_l
      rcases coerceEndedMutVal_elim hcoerce with rfl | ⟨elemTy₀, elemTy, es, len, rfl, rfl, hlen_es, heq_el⟩
      · -- Plain equality `v_out = v_in`
        icases Hleaf with ⟨%huns_f, %p_in, %v_in_llbc, #Haddr_in, Hpl_b, Hfr_in⟩ |
            ⟨%huns_t, %elemTy_s, %I_slice, %ℓ_w, %p_wide, %v_slice, %⟨hs_el, hsem, _⟩, #Ha_w, Hdisj, Hpl_sl, Hfr_in⟩
        · ihave %hp_eq := loanAddrTok_agree_wand $$ Haddr_in Haddr_l; subst hp_eq
          have hty_eq_in : ty.eqUpToErasedRegions innerTy = true := by
            rcases hbor_ty τ_bor ρ innerTy hτ_bor hstrip_bor with h1 | ⟨_, _, _, _, hslice_in, _⟩
            · exact h1
            · exfalso; have h2 := cm_isUnsizedTarget_of_strip_slice sc bswf hslice_in; rw [huns_f] at h2; cases h2
          have heq_in_l : innerTy.eqUpToErasedRegions τ_sub_l = true := by
            simp only [SymTy.eqUpToErasedRegions, beq_iff_eq] at hty_eq_in heq_sub ⊢
            exact hty_eq_in.symm.trans heq_sub
          iexists v_in_llbc
          isplitl [Hpl_b]
          · icases Hpl_b with ⟨%H_b, %hres_b, Hpl_hi⟩ | ⟨%t_in, %hc_in, Hpl_t⟩
            · have hres_l : sc.env.resolve? τ_sub_l = some H_b := by
                rw [← hwf_st.hiBridge.eraseRes heq_in_l]; exact hres_b
              exact (hcomp'_l.ownPlace_to_hiSem hwf_st.hiPolyCoh hres_l γt p_in v_in_llbc).2 $$ Hpl_hi
            · exact bswf.ownPlace_eqUpToErasedRegions hc_in hcomp'_l heq_in_l γt p_in v_in_llbc $$ Hpl_t
          · exact OwnValLoanFrac_eqUpToErasedRegions sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
              hwf_st.hiBridge.eraseRes bswf.sliceCoh.eraseSem F_in v_in innerTy τ_sub_l v_in_llbc heq_in_l $$ Hfr_in
        · -- `isUnsizedTarget sc.env innerTy = true` while `v_out = v_in` (`isUnsizedTarget sc.env ty = false` forces `ty = .array`)
          rcases hbor_ty τ_bor ρ innerTy hτ_bor hstrip_bor with h1 | ⟨elemTy, elemTy', len, rfl, hs_in, heq_el⟩
          · exfalso
            have h2 : isUnsizedTarget sc.env ty = true := by
              dsimp only [isUnsizedTarget]; rw [bswf.sliceCoh.eraseSem h1]; exact huns_t
            rw [hty_sized] at h2; cases h2
          · rw [hs_el] at hs_in; injection hs_in with hel_eq; subst hel_eq
            have hpe_sl : ∀ (w : SymVal),
                (∀ t ℓ' σ sn, w ≠ .bot t ∧ w ≠ .loanMut ℓ' t ∧ w ≠ .ignored t ∧ w ≠ .sym σ t ∧ w ≠ .symB σ t ∧ w ≠ .loanShr ℓ' sn) →
                (∀ et es, w ≠ .slice et es) →
                OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in w innerTy v_slice ⊢@{IProp GF} ⌜False⌝ := by
              intro w hnot hnsl
              refine (cm_peel_ownValLoanFrac_slice sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in w elemTy_s v_slice hnot innerTy hs_el).trans ?_
              unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
              cases w with
              | bot t | loanMut _ t | ignored t | sym _ t | symB _ t | loanShr _ _ => exact False.elim ((hnot t ℓ default default).1 rfl)
              | slice et es => exact False.elim (hnsl et es rfl)
              | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _
              | tuple _ | variant _ _ _ _ | array _ _ | box _ | borrowMut _ _
              | borrowShr _ _ | borrowRes _ _ | borrowFake _ =>
                dsimp only; iintro %hf; exact False.elim hf
            have Hign : ∃ τ_ign, ⌜v_in = .ignored τ_ign⌝ ∗
                OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in (.ignored τ_ign) innerTy v_slice $$ [Hfr_in] := by
              cases hv_c : v_in with
              | ignored τ_ign => iexists τ_ign; isplitr; · ipureintro; rfl; · exact Hfr_in
              | sym σ₀ τ₀ =>
                exfalso
                obtain ⟨el₀, rfl⟩ := (hsl_len_match elemTy len τ_bor ρ innerTy I_slice p_wide [] rfl hτ_bor hstrip_bor hsem).2 σ₀ τ₀ (Or.inl hv_c)
                exact (hnot_sym_unsize elemTy len σ₀ el₀ rfl).1 hv_c
              | symB σ₀ τ₀ =>
                exfalso
                obtain ⟨el₀, rfl⟩ := (hsl_len_match elemTy len τ_bor ρ innerTy I_slice p_wide [] rfl hτ_bor hstrip_bor hsem).2 σ₀ τ₀ (Or.inr hv_c)
                exact (hnot_sym_unsize elemTy len σ₀ el₀ rfl).2 hv_c
              | bot _ | loanMut _ _ | loanShr _ _ => simp [SymVal.canEndMutBor] at hcan
              | slice et es => exfalso; dsimp only [coerceEndedMutVal] at hcoerce; simp at hcoerce
              | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _
              | tuple _ | variant _ _ _ _ | array _ _ | box _ | borrowMut _ _
              | borrowShr _ _ | borrowRes _ _ | borrowFake _ =>
                iexfalso; iapply (hpe_sl _ (fun _ _ _ _ => ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩) (fun _ _ h => by cases h))
                exact Hfr_in
            icases Hign with ⟨%τ_ign, %rfl, Hfr_ign⟩
            icases (bswf.slice_ownPlace_metadata_some hsem γt p_wide v_slice) $$ Hpl_sl with
              ⟨%⟨vs, rfl, hmeta_w⟩, Hpl_sl⟩
            ihave %hlen_vs := (hsl_len_match elemTy len τ_bor ρ innerTy I_slice p_wide vs rfl hτ_bor hstrip_bor hsem).1 $$ Hpl_sl
            icases Hdisj with %hlw | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ha_t, #Hpm, %⟨hmeta_t, hwiden, hal_t, _, harr_ty⟩⟩
            · subst hlw
              ihave %hnone := (hmeta_arr elemTy len p_wide rfl) $$ Ha_w
              rw [hmeta_w] at hnone; cases hnone
            · ihave %hp_eq := loanAddrTok_agree_wand $$ Ha_t Haddr_l; subst hp_eq
              have hN_eq : N = len := by
                have hm1 : p_wide.ptr.metadata = some (.ElementCount (Int.ofNat N)) := by rw [hwiden]; simp [ThinPointer.widen]
                rw [hmeta_w] at hm1
                exact (Int.ofNat.inj (_root_.MiniRust.PointerMeta.ElementCount.inj (Option.some.inj hm1))).symm.trans hlen_vs
              subst hN_eq
              have hc_arr : SymTyAppCompat sc.env (.array elemTy len) t'_l :=
                hcomp'_l.of_eqUpToErasedRegions (by simpa [SymTy.eqUpToErasedRegions] using heq_sub.symm)
              iexists .array vs
              isplitl [Hpl_sl]
              · exact bswf.slice_to_array_ownPlace γt vs hsem heq_el hc_arr hmeta_t hwiden hal_t harr_ty $$ Hpm Hpl_sl
              · iapply (OwnValLoanFrac_ignored_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in τ_ign τ_sub_l (.array vs)).mpr
                itrivial
      · -- Literal slice-to-array coercion (`v_in = .slice elemTy₀ es`, `v_out = .array elemTy₀ es`, `ty = .array elemTy es.length`)
        icases Hleaf with ⟨%huns_f, %p_in, %v_in_llbc, #Haddr_in, Hpl_b, Hfr_in⟩ |
            ⟨%huns_t, %elemTy_s, %I_slice, %ℓ_w, %p_wide, %v_slice, %⟨hs_el, hsem, _⟩, #Ha_w, Hdisj, Hpl_sl, Hfr_in⟩
        · ihave %hp_eq := loanAddrTok_agree_wand $$ Haddr_in Haddr_l; subst hp_eq
          have hty_eq_in : (SymTy.array elemTy es.length).eqUpToErasedRegions innerTy = true := by
            rcases hbor_ty τ_bor ρ innerTy hτ_bor hstrip_bor with h1 | ⟨_, _, _, _, hslice_in, _⟩
            · exact h1
            · exfalso; have h2 := cm_isUnsizedTarget_of_strip_slice sc bswf hslice_in; rw [huns_f] at h2; cases h2
          have heq_in_l : innerTy.eqUpToErasedRegions τ_sub_l = true := by
            simp only [SymTy.eqUpToErasedRegions, beq_iff_eq] at hty_eq_in heq_sub ⊢
            exact hty_eq_in.symm.trans heq_sub
          ihave Hfr_a := OwnValLoanFrac_eqUpToErasedRegions sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
            hwf_st.hiBridge.eraseRes bswf.sliceCoh.eraseSem F_in (.slice elemTy₀ es) innerTy (.array elemTy es.length) v_in_llbc hty_eq_in.symm $$ Hfr_in
          have Hvs_unpack : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in (.slice elemTy₀ es) (.array elemTy es.length) v_in_llbc ⊢@{IProp GF}
              ∃ vs : List LLBCVal, ⌜v_in_llbc = .array vs⌝ ∗
                OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in (.array elemTy₀ es) (.array elemTy es.length) (.array vs) := by
            cases v_in_llbc with
            | array vs =>
              iintro H
              icases (OwnValLoanFrac_slice_at_array_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in elemTy₀ elemTy es es.length vs).mp $$ H with ⟨%hp_l, Hlist⟩
              iexists vs; isplitr; · ipureintro; rfl
              exact (OwnValLoanFrac_array_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in elemTy₀ elemTy es es.length vs).mpr $$ ⟨%hp_l, Hlist⟩
            | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
          icases Hvs_unpack $$ Hfr_a with ⟨%vs, %rfl, Hfr_arr⟩
          iexists .array vs
          isplitl [Hpl_b]
          · icases Hpl_b with ⟨%H_b, %hres_b, Hpl_hi⟩ | ⟨%t_in, %hc_in, Hpl_t⟩
            · have hres_l : sc.env.resolve? τ_sub_l = some H_b := by
                rw [← hwf_st.hiBridge.eraseRes heq_in_l]; exact hres_b
              exact (hcomp'_l.ownPlace_to_hiSem hwf_st.hiPolyCoh hres_l γt p_in (.array vs)).2 $$ Hpl_hi
            · exact bswf.ownPlace_eqUpToErasedRegions hc_in hcomp'_l heq_in_l γt p_in (.array vs) $$ Hpl_t
          · exact OwnValLoanFrac_eqUpToErasedRegions sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
              hwf_st.hiBridge.eraseRes bswf.sliceCoh.eraseSem F_in (.array elemTy₀ es) (.array elemTy es.length) τ_sub_l (.array vs) heq_sub $$ Hfr_arr
        · have heq_s_el : elemTy_s.eqUpToErasedRegions elemTy = true := by
            rcases hbor_ty τ_bor ρ innerTy hτ_bor hstrip_bor with h1 | ⟨el₀, el'₀, _, h_arr_eq, hsi, heq_el₀⟩
            · exact False.elim (cm_eqUpToErasedRegions_strip_slice_contra hs_el h1)
            · injection h_arr_eq with hel₀ _; subst hel₀
              rw [hs_el] at hsi; injection hsi with rfl; exact heq_el₀
          have hnot_sl : ∀ t ℓ' σ sn, SymVal.slice elemTy₀ es ≠ .bot t ∧ SymVal.slice elemTy₀ es ≠ .loanMut ℓ' t ∧
              SymVal.slice elemTy₀ es ≠ .ignored t ∧ SymVal.slice elemTy₀ es ≠ .sym σ t ∧
              SymVal.slice elemTy₀ es ≠ .symB σ t ∧ SymVal.slice elemTy₀ es ≠ .loanShr ℓ' sn :=
            fun _ _ _ _ => ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h,
              by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
          ihave Hfr_sl := cm_peel_ownValLoanFrac_slice sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
            F_in (.slice elemTy₀ es) elemTy_s v_slice hnot_sl innerTy hs_el $$ Hfr_in
          have Hvs_unpack : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in (.slice elemTy₀ es) (.slice elemTy_s) v_slice ⊢@{IProp GF}
              ∃ vs : List LLBCVal, ⌜v_slice = .slice vs⌝ ∗
                OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in (.slice elemTy₀ es) (.slice elemTy_s) (.slice vs) := by
            cases v_slice with
            | slice vs => iintro H; iexists vs; isplitr; · ipureintro; rfl; · exact H
            | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
          icases Hvs_unpack $$ Hfr_sl with ⟨%vs, %rfl, Hfr_vs⟩
          icases (bswf.slice_ownPlace_metadata_some hsem γt p_wide (.slice vs)) $$ Hpl_sl with
            ⟨%⟨vs₀, hvs_eq, hmeta_w⟩, Hpl_sl⟩
          injection hvs_eq with rfl
          icases (OwnValLoanFrac_slice_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in elemTy₀ elemTy_s es vs).mp $$ Hfr_vs with
            ⟨%hlen_vs, Hlist_vs⟩
          have Hfr_vs' : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in (.slice elemTy₀ es) (.slice elemTy_s) (.slice vs) :=
            (OwnValLoanFrac_slice_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in elemTy₀ elemTy_s es vs).mpr $$ ⟨%hlen_vs, Hlist_vs⟩
          icases Hdisj with %hlw | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ha_t, #Hpm, %⟨hmeta_t, hwiden, hal_t, hlen_N, harr_ty⟩⟩
          · subst hlw
            ihave %hnone := (hmeta_arr elemTy es.length p_wide rfl) $$ Ha_w
            rw [hmeta_w] at hnone; cases hnone
          · ihave %hp_eq := loanAddrTok_agree_wand $$ Ha_t Haddr_l; subst hp_eq
            have hN_eq : N = es.length := by dsimp only at hlen_N; exact hlen_N.symm
            subst hN_eq
            have hc_arr : SymTyAppCompat sc.env (.array elemTy es.length) t'_l :=
              hcomp'_l.of_eqUpToErasedRegions (by simpa [SymTy.eqUpToErasedRegions] using heq_sub.symm)
            iexists .array vs
            isplitl [Hpl_sl]
            · exact bswf.slice_to_array_ownPlace γt vs hsem heq_s_el hc_arr hmeta_t hwiden hal_t harr_ty $$ Hpm Hpl_sl
            · have Hfr_arr := cm_slice_to_array_ownValLoanFrac sc hwf_st bswf (len := es.length) heq_s_el rfl $$ Hfr_vs'
              exact OwnValLoanFrac_eqUpToErasedRegions sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                hwf_st.hiBridge.eraseRes bswf.sliceCoh.eraseSem F_in (.array elemTy₀ es) (.array elemTy es.length) τ_sub_l (.array vs) heq_sub $$ Hfr_arr
    iapply (LUpd1Steps_mono 0 sc.env.hκ.toInstCtx γt γf) $$
      [HanonMut₁ Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hret] hstep2
    iintro ⟨%llbcLoc', %llbcAnon', %hll_step2, Hloc', Han', Hpoly', #Hbdp'⟩
    have hback := cs_endMutLoanLocal_back_sub hloan hbor hns_l hns_b hv_nol hcoerce hupd₁ hupd₂ hloan_mid hdisj_loc hdisj_an
    have hev_step2 : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
        (∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀) →
        (∀ s τ₀, w.containsSym s = true → Ω₁.containsSym s) →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env_exec.vals w τ_in a_in →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env_exec.vals w τ_in a_in := fun w τ_in a_in hbr _ hev =>
      cs_evalSymVal_hole_write_guarded (SymHole.write?_staticLoans_eq hupd₂)
        (fun ℓ' t₁ sn₁ hf ht hr => by
          have hfl_vo : findLoanShrInVal? ℓ' v_out = none := by
            cases h : findLoanShrInVal? ℓ' v_out with | none => rfl | some Cv =>
              exfalso; obtain ⟨sn₀, hex₀⟩ := findLoanShrInVal?_sound ℓ' v_out Cv h
              rw [SymValCtx.extract?_eq_some_iff] at hex₀
              have hv_out_nol : v_out.hasLoans = false := (coerceEndedMutVal_hasLoans hcoerce).trans hv_nol
              have hc := (mem_shrLoansInVal_iff ℓ' v_out).mp (hex₀ ▸ (mem_shrLoansInVal_plug Cv (.loanShr ℓ' sn₀) ℓ').mpr (Or.inr (by simp [shrLoansInVal])))
              rw [os_containsLoanShr_imp_hasLoans_false hv_out_nol ℓ'] at hc; cases hc
          exact Or.inl (cs_findLoanShr?_preserves_of_hole_write hns_l hloan_mid hupd₂ ℓ' t₁ sn₁
            (Or.inl ⟨by simp [findLoanShrInVal?], hfl_vo⟩) hf ht hr)) hbr hev
    have hll_anon_ne : ∀ w, (∀ C_l, hl ≠ .anonHole w C_l) → llbcAnon' w = llbcAnon₁ w := by
      cases hl with
      | localHole x_l C_l => exact fun w _ => congrFun (hll_step2.1 x_l C_l rfl).1 w
      | anonHole u_l C_l => exact fun w hw => (hll_step2.2 u_l C_l rfl).2 w (fun heq => hw C_l (heq ▸ rfl))
    have HanonMut' : AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env_exec wit.anonApp? llbcAnon' :=
      cm_anonMutPayloads_step2_upd sc γt { wit with anonApp? := wit.anonApp?, llbcAnon := llbcAnon₁ }
        hloan_mid hupd₂ hl_not_mA (fun _ _ _ _ => trivial) hev_step2 (fun _ _ _ => rfl) (fun _ _ _ _ h => h) rfl
        llbcAnon' hll_anon_ne $$ HanonMut₁
    imodintro
    exact cs_endMutLoanLocal_repack_state sc extPin₂ γt γf fr wit hloan hbor hns_l hnb_b hns_b hv_nol hcoerce
      hupd₁ hnoEnd hloan_mid hupd₂ hdisj_loc hdisj_an wit.Γ wit.vals_symB ⟨rfl, rfl, rfl⟩
      hwf hback.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hinj hwire hpin huns' hsbLeaf hqret hlocCov habsCov
      hsymBF hfAbsF hextPin' llbcLoc' llbcAnon' _ _ rfl rfl
      (fun o l p => cm_valShrFracSum_coerce_eq o l p _ hcoerce)
      (fun o l p => cm_valResFracSum_coerce_eq o l p _ hcoerce)
      (fun o l p => cm_valSymBShrFracSum_coerce_eq o wit.Γ_symB l p hcoerce)
      (fun _ _ _ => ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩)
      (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
private theorem cm_containsPlainSym_imp_exists_ty {σ : SymId} :
    ∀ {s : SymBInnerSnap}, s.containsPlainSym σ = true → ∃ τ₀, s.ContainsPlainSymTy σ τ₀ := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro h; simp [SymBInnerSnap.containsPlainSym] at h
  | shr v_in _ sub hns _ _ ih =>
    intro h; rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_true] at h
    rcases h with hv | hs
    · have hex : ∀ {v : SymVal}, v.hasNoSymB = true → v.containsSym σ = true → ∃ τ₀, symValContainsSymTy σ τ₀ v := by
        intro v; induction v using SymVal.ind with
        | sym s τ' => intro _ hc; rw [SymVal.containsSym.eq_def] at hc; simp only [beq_iff_eq] at hc; subst hc; exact ⟨τ', .sym⟩
        | symB _ _ => intro hb; simp [SymVal.hasNoSymB] at hb
        | box _ ihv | borrowMut _ _ ihv | loanShr _ _ ihv =>
          intro hb hc
          obtain ⟨τ₀, ht⟩ := ihv (by simpa [SymVal.hasNoSymB] using hb) (by simpa [SymVal.containsSym] using hc)
          exact ⟨τ₀, by first | exact .box ht | exact .borrowMut ht | exact .loanShr ht⟩
        | tuple fs ihv | variant _ _ _ fs ihv | array _ fs ihv | slice _ fs ihv =>
          intro hb hc
          rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hb
          rw [SymVal.containsSym, List.any_eq_true] at hc
          obtain ⟨⟨f, hf⟩, _, hcf⟩ := hc
          have hbf : f.hasNoSymB = true := by
            cases hb' : f.hasNoSymB with | true => rfl | false => have := hb ⟨f, hf⟩ (List.mem_attach _ _); simp [hb'] at this
          obtain ⟨τ₀, ht⟩ := ihv f hf hbf hcf
          exact ⟨τ₀, by first | exact .tuple hf ht | exact .variant hf ht | exact .array hf ht | exact .slice hf ht⟩
        | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
        | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
          intro _ hc; simp [SymVal.containsSym] at hc
      obtain ⟨τ₀, ht⟩ := hex hns hv
      exact ⟨τ₀, Or.inl ht⟩
    · obtain ⟨τ₀, ht⟩ := ih hs; exact ⟨τ₀, Or.inr ht⟩
  | fields ss ih =>
    intro h; rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_true] at h
    obtain ⟨⟨f, hf⟩, _, hcf⟩ := h
    obtain ⟨τ₀, ht⟩ := ih f hf hcf
    exact ⟨τ₀, ⟨f, hf, ht⟩⟩

private theorem cm_arrayHiTyRel_isSized_local
    {env : HiTypeEnv T GF Eff pc} {e : SymTy} {len : Nat} {H : HiTyRel T GF Eff pc}
    (hres : env.resolve? (.array e len) = some H) :
    H.semInterp.resolvedTy.pointee.layout.isSized = true := by
  dsimp only [HiTypeEnv.resolve?] at hres; rw [resolveSymHiTyRel?_array] at hres
  cases hr : resolveSymHiTyRel? env e with
  | none => rw [hr] at hres; cases hres
  | some H_el =>
    rw [hr] at hres; dsimp only at hres
    cases hl : H_el.semInterp.resolvedTy.ty.layout? T with
    | none => rw [hl] at hres; cases hres
    | some ls =>
      cases ls with
      | Sized sz al =>
        rw [hl] at hres; dsimp only at hres; split at hres <;> cases hres; rfl
      | Unsized => rw [hl] at hres; cases hres

private theorem cm_readTarget_loanShr_not_containsSym
    {Ω : SymState} {σ : SymId} (hvan : ¬ Ω.containsSym σ) :
    ∀ (t : SymReadTarget) ℓ' sn, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ' sn) →
      sn.containsSym σ = false := by
  intro t ℓ' sn ht hr; cases hc : sn.containsSym σ
  · rfl
  · exfalso; apply hvan
    cases t with
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
    | symHole sh =>
      cases sh with
      | localHole y C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr
        cases hy : Ω.getLocal? y <;> simp [hy] at hr
        rename_i sl; cases sl <;> simp at hr; rw [SymValCtx.extract?_eq_some_iff] at hr
        exact Or.inl ⟨y, _, hy, by rw [hr, containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hc))⟩
      | anonHole u C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr
        cases hu : Ω.getAnon? u <;> simp [hu] at hr
        rw [SymValCtx.extract?_eq_some_iff] at hr
        exact Or.inr (Or.inl ⟨u, _, hu, by rw [hr, containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hc))⟩)
    | absHole aid idx C =>
      simp only [SymReadTarget.read?] at hr
      cases hfa : Ω.findAbs? aid <;> simp [hfa] at hr
      rename_i A; cases he : A.entries[idx]? <;> simp [he] at hr
      rename_i e; rcases hr with ⟨vr, hvr, hex⟩; rw [SymValCtx.extract?_eq_some_iff] at hex
      have hc_vr : vr.containsSym σ = true := by
        rw [hex, containsSym_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSym] using hc))
      have hA := List.mem_of_find?_eq_some hfa; have he_m := List.mem_of_getElem? he
      cases e with
      | borrowMut ℓ₀ _ => simp only [AbsProjEntry.val?, Option.some.injEq] at hvr; subst hvr
                          exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ₀ vr, he_m, by simpa [AbsProjEntry.containsSym] using hc_vr⟩⟩)
      | loanShr ℓ₀ _ => simp only [AbsProjEntry.val?, Option.some.injEq] at hvr; subst hvr
                        exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ₀ vr, he_m, by simpa [AbsProjEntry.containsSym] using hc_vr⟩⟩)
      | _ => simp [AbsProjEntry.val?] at hvr

mutual
  private theorem cm_symBInner_congr_hole_write
      {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx} {σ_rm : SymId}
      (hev_tr : ∀ {v τ a}, v.containsSym σ_rm = false →
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ₁ v τ a →
        EvalSymVal krate opaqueAdts ctx sglob Ω' Γ₂ v τ a) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        SymBInnerCoherent opaqueAdts ctx sglob Ω Γ₁ snap v_sym τ →
        (∀ τ₀, ¬ snap.ContainsPlainSymTy σ_rm τ₀) →
        SymBInnerCoherent opaqueAdts ctx sglob Ω' Γ₂ snap v_sym τ
    | .none, _, _, _, _ => by rw [SymBInnerCoherent.eq_def]; trivial
    | .shr v_in r sub hns hnl hcm, _, τ, hc, hk => by
      rw [SymBInnerCoherent.eq_def] at hc ⊢; dsimp only at hc ⊢
      cases ovsStripPatternsCore τ with
      | ref _ innerTy kd =>
        cases kd with
        | Mut => trivial
        | Shared =>
          dsimp only at hc ⊢
          have hv_no : v_in.containsSym σ_rm = false := by
            cases hc' : v_in.containsSym σ_rm; rfl
            exfalso
            have hex : ∀ {w : SymVal}, w.hasNoSymB = true → w.containsSym σ_rm = true → ∃ τ₀, symValContainsSymTy σ_rm τ₀ w := by
              intro w; induction w using SymVal.ind with
              | sym s τ' => intro _ hc; rw [SymVal.containsSym.eq_def] at hc; simp only [beq_iff_eq] at hc; subst hc; exact ⟨τ', .sym⟩
              | symB _ _ => intro hb; simp [SymVal.hasNoSymB] at hb
              | box _ ihv | borrowMut _ _ ihv | loanShr _ _ ihv =>
                intro hb hc; obtain ⟨τ₀, ht⟩ := ihv (by simpa [SymVal.hasNoSymB] using hb) (by simpa [SymVal.containsSym] using hc)
                exact ⟨τ₀, by first | exact .box ht | exact .borrowMut ht | exact .loanShr ht⟩
              | tuple fs ihv | variant _ _ _ fs ihv | array _ fs ihv | slice _ fs ihv =>
                intro hb hc; rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hb
                rw [SymVal.containsSym, List.any_eq_true] at hc; obtain ⟨⟨f, hf⟩, _, hcf⟩ := hc
                have hbf : f.hasNoSymB = true := by cases hb' : f.hasNoSymB with | true => rfl | false => have := hb ⟨f, hf⟩ (List.mem_attach _ _); simp [hb'] at this
                obtain ⟨τ₀, ht⟩ := ihv f hf hbf hcf
                exact ⟨τ₀, by first | exact .tuple hf ht | exact .variant hf ht | exact .array hf ht | exact .slice hf ht⟩
              | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
              | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ => intro _ hc; simp [SymVal.containsSym] at hc
            obtain ⟨τ₀, ht⟩ := hex hns hc'; exact hk τ₀ (Or.inl ht)
          exact ⟨⟨hc.1.choose, hev_tr hv_no hc.1.choose_spec⟩,
            cm_symBInner_congr_hole_write hev_tr sub v_in innerTy hc.2 fun τ₀ h => hk τ₀ (Or.inr h)⟩
      | _ => trivial
    | .fields ss, v_sym, τ, hc, hk => by
      have hk_ss : ∀ s ∈ ss, ∀ τ₀, ¬ s.ContainsPlainSymTy σ_rm τ₀ := fun s hs τ₀ h => hk τ₀ ⟨s, hs, h⟩
      rw [SymBInnerCoherent.eq_def] at hc ⊢; dsimp only at hc ⊢
      cases v_sym <;> cases hs : ovsStripPatternsCore τ <;> dsimp only at hc ⊢ <;> try trivial
      all_goals repeat (split at hc ⊢ <;> try trivial)
      · exact cm_symBInner_congr_hole_write hev_tr _ _ _ hc (hk_ss _ (.head _))
      · exact cm_symBInner_congr_hole_write hev_tr _ _ _ hc (hk_ss _ (.head _))
      · exact cm_symBInnerList_congr_hole_write hev_tr ss _ _ hc hk_ss
      · exact cm_symBInnerList_congr_hole_write hev_tr ss _ _ hc hk_ss
      · exact cm_symBInnerList_congr_hole_write hev_tr ss _ _ hc hk_ss
      · exact cm_symBInnerList_congr_hole_write hev_tr ss _ _ hc hk_ss
      · exact cm_symBInnerList_congr_hole_write hev_tr ss _ _ hc hk_ss
      · exact cm_symBInnerList_congr_hole_write hev_tr ss _ _ hc hk_ss

  private theorem cm_symBInnerList_congr_hole_write
      {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx} {σ_rm : SymId}
      (hev_tr : ∀ {v τ a}, v.containsSym σ_rm = false →
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ₁ v τ a →
        EvalSymVal krate opaqueAdts ctx sglob Ω' Γ₂ v τ a) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        SymBInnerCoherentList opaqueAdts ctx sglob Ω Γ₁ ss fs τs →
        (∀ s ∈ ss, ∀ τ₀, ¬ s.ContainsPlainSymTy σ_rm τ₀) →
        SymBInnerCoherentList opaqueAdts ctx sglob Ω' Γ₂ ss fs τs
    | [], [], [], _, _ => by rw [SymBInnerCoherentList.eq_def]; trivial
    | s :: ss, f :: fs, t :: ts, hc, hk => by
      rw [SymBInnerCoherentList.eq_def] at hc ⊢
      exact ⟨cm_symBInner_congr_hole_write hev_tr s f t hc.1 (hk s (.head _)),
        cm_symBInnerList_congr_hole_write hev_tr ss fs ts hc.2 fun z hz => hk z (.tail _ hz)⟩
    | [], _ :: _, _, _, _ | [], [], _ :: _, _, _ | _ :: _, [], _, _, _ | _ :: _, _ :: _, [], _, _ => by
      rw [SymBInnerCoherentList.eq_def]; trivial
end

private theorem cm_strip_resolve?
    (env : HiTypeEnv T GF Eff pc) :
    ∀ τ : SymTy, env.resolve? (ovsStripPatternsCore τ) = env.resolve? τ
  | .pattern base _ => by
    simp only [ovsStripPatternsCore, HiTypeEnv.resolve?, resolveSymHiTyRel?_pattern]
    exact cm_strip_resolve? env base
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _ | .box _
  | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never => rfl

private theorem cm_peel_core_slice_nonSym
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolve? τ₁ = env.resolve? τ₂)
    (hEraseSem : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolveSem? τ₁ = env.resolveSem? τ₂)
    {v : SymVal} (hnsym : ∀ σ₀ τ₀, v ≠ .sym σ₀ τ₀) (el_s el' : SymTy) (vs : List LLBCVal)
    (heq_sl : (SymTy.slice el_s).eqUpToErasedRegions (.slice el') = true) :
    ∀ τ : SymTy, ovsStripPatternsCore τ = .slice el_s →
      ownValLoanFracCore env L Γ Γ_symB S γt false F v τ (.slice vs) ⊢@{IProp GF}
        ownValLoanFracCore env L Γ Γ_symB S γt false F v (.slice el') (.slice vs) := by
  intro τ hs
  cases v with
  | ignored _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | sym _ _ => exact False.elim (hnsym _ _ rfl)
  | slice et es =>
    have hpeel : ∀ τ₀ : SymTy, ovsStripPatternsCore τ₀ = .slice el_s →
        ownValLoanFracCore env L Γ Γ_symB S γt false F (.slice et es) τ₀ (.slice vs) ⊢@{IProp GF}
          ownValLoanFracCore env L Γ Γ_symB S γt false F (.slice et es) (.slice el_s) (.slice vs) := by
      intro τ₀ h₀; induction τ₀ with
      | pattern base pat ih =>
        rw [ownValLoanFracCore.eq_def]; exact ih (by simpa [ovsStripPatternsCore] using h₀)
      | slice _ => simp only [ovsStripPatternsCore] at h₀; rw [h₀]; exact .rfl
      | _ => simp [ovsStripPatternsCore] at h₀
    exact (hpeel τ hs).trans (ownValLoanFracCore_eqUpToErasedRegions env L Γ Γ_symB S γt
      hEraseRes hEraseSem false F (.slice et es) (.slice el_s) (.slice el') (.slice vs) heq_sl)
  | symB _ _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | bot _ | loanMut _ _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | loanShr ℓ snap =>
    rw [ownValLoanFracCore.eq_def]; dsimp only
    cases S.get? (L ℓ) with
    | none => iintro ⟨%_, %hf, _⟩; cases hf
    | some e_s =>
      cases e_s.ownsSnap <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · iintro ⟨%hf, _⟩; cases hf
      · iintro %hf; cases hf
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | tuple _ | variant _ _ _ _
  | array _ _ | box _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ =>
    have hpeel : ∀ τ₀ : SymTy, ovsStripPatternsCore τ₀ = .slice el_s →
        ownValLoanFracCore env L Γ Γ_symB S γt false F _ τ₀ (.slice vs) ⊢@{IProp GF} iprop(⌜False⌝) := by
      intro τ₀ h₀; induction τ₀ with
      | pattern base pat ih =>
        rw [ownValLoanFracCore.eq_def]; exact ih (by simpa [ovsStripPatternsCore] using h₀)
      | slice _ => rw [ownValLoanFracCore.eq_def]; exact .rfl
      | _ => simp [ovsStripPatternsCore] at h₀
    exact (hpeel τ hs).trans (by iintro %hf; exact False.elim hf)

private theorem cm_unsize_symCoherence_existing
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {Ω Ω₁ Ω' : SymState} {hl h_bor : SymHole} {ℓ : LLBC.Loan}
    {elemTy elemTy' : SymTy} {len : Nat} {σ : SymId}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {env_exec : SymExecEnv sc.ctx} {vals_symB : SymValEnv sc.ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    {H_arr : HiTyRel T GF Eff pc} {a_arr_hi : H_arr.HiTy}
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    (hsbLeaf : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω Γ Γ_symB vals_symB env_exec)
    (hevac : ∀ σ₀ e, Γ_symB.get? σ₀ = some e →
      e.valSym.containsSym σ = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy σ τ₀)
    (hloan : hl.read? Ω = some (.loanMut ℓ (.array elemTy len)))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ (.sym σ (.slice elemTy'))))
    (hns_l : hl.insideLoanShr = false) (hns_b : h_bor.insideLoanShr = false)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased (.array elemTy len) .Mut)) = some Ω₁)
    (hupd₂ : hl.write? Ω₁ (.sym σ (.slice elemTy')) = some Ω')
    (he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy)
    (hres_arr' : sc.env.resolve? (.array elemTy' len) = some H_arr)
    (a_sl : sc.ctx.carrier (.slice elemTy'))
    (hval_sl : env_exec.vals σ (.slice elemTy') = some a_sl)
    (hlen : (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len)
    (hbinds : Γ.Binds σ H_arr a_arr_hi)
    (hdisj2 : ∃ (a_arr₀ : sc.ctx.carrier (.array elemTy' len)),
      env_exec.vals σ (.array elemTy' len) = some a_arr₀ ∧
      cast (sc.ctx.carrier_array elemTy' len) a_arr₀ = cast (sc.ctx.carrier_slice elemTy') a_sl ∧
      sc.bridge.rel (.array elemTy' len) H_arr hres_arr' a_arr₀ a_arr_hi) :
    let xs : List (sc.ctx.carrier elemTy') := cast (sc.ctx.carrier_slice elemTy') a_sl
    let xs' : List (sc.ctx.carrier elemTy) := cast (congrArg List (sc.ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
    let a_arr' : sc.ctx.carrier (.array elemTy' len) := cast (sc.ctx.carrier_array elemTy' len).symm xs
    let a_arr : sc.ctx.carrier (.array elemTy len) := cast (sc.ctx.carrier_array elemTy len).symm xs'
    let env' := (env_exec.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr
    let vals_symB' := (vals_symB.syncAndInsert env_exec.vals σ (.array elemTy' len) a_arr').insert σ (.array elemTy len) a_arr
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω' Γ Γ_symB S L env' vals_symB' extShrLoans ∧
    SymBLeafCoherent sc.env sc.ctx sc.bridge Ω' Γ Γ_symB vals_symB' env' := by
  intro xs xs' a_arr' a_arr env' vals_symB'
  obtain ⟨a_arr₀, har₀, hca₀, hbr₀⟩ := hdisj2
  have ha_eq : a_arr₀ = a_arr' := cast_inj (sc.ctx.carrier_array elemTy' len) (hca₀.trans (by simp [a_arr', xs]))
  subst ha_eq
  obtain ⟨hdisj_loc, hdisj_an, hloan_mid⟩ := cs_endMutLoanLocal_disjoint_roots hloan hbor hupd₁ hupd₂
  obtain ⟨habs', hstat', hsub_sym, hsub_symB, hsub_envSym, hsub_envSymB, _, _, _,
      hsub_host, _, _, _, hsub_bsTy, hsub_brTy, _, hshr_pres, _⟩ :=
    cs_endMutLoanLocal_back_sub hloan hbor hns_l hns_b (by simp [SymVal.hasLoans])
      (by simp [coerceEndedMutVal]) hupd₁ hupd₂ hloan_mid hdisj_loc hdisj_an
  obtain ⟨hdisj_symTy, hdisj_symBTy, hdisj_all, hdisj_sn⟩ :=
    cm_endMutLoanLocal_sym_disj hwf hbor hupd₁ hloan_mid hupd₂ (by simp [SymVal.containsSym])
  have hsn_old : ∀ (t₁ : SymReadTarget) ℓ' sn₁, t₁.isHoleTarget = true → t₁.read? Ω = some (.loanShr ℓ' sn₁) →
      sn₁.containsSym σ = false :=
    cm_write_loanShr_read?_not_containsSym (cm_bot_write_vanish_sym hwf hbor hupd₁ (by simp [SymVal.containsSym]))
      hbor hupd₁ hns_b (fun _ => by simp [SymVal.containsLoanShr])
  have hvals_ne : ∀ s τ₀, s ≠ σ → env'.vals s τ₀ = env_exec.vals s τ₀ := fun s τ₀ hne => by
    dsimp only [env', SymExecEnv.insertVal]
    rw [SymValEnv.insert_ne _ _ _ _ (Or.inl hne), SymValEnv.insert_ne _ _ _ _ (Or.inl hne)]
  have hvalsB_ne : ∀ s τ₀, s ≠ σ → vals_symB' s τ₀ = vals_symB s τ₀ := fun s τ₀ hne => by
    dsimp only [vals_symB']
    rw [SymValEnv.insert_ne _ _ _ _ (Or.inl hne)]
    change (({ vals_symB with sym := fun s' τ' => if s' == σ then env_exec.vals s' τ' else vals_symB s' τ' }).insert σ _ _) s τ₀ = vals_symB s τ₀
    rw [SymValEnv.insert_ne _ _ _ _ (Or.inl hne)]; simp [beq_false_of_ne hne]
  have hvals_sl : env'.vals σ (.slice elemTy') = some a_sl := by
    dsimp only [env', SymExecEnv.insertVal]
    rw [SymValEnv.insert_ne _ _ _ _ (Or.inr (by intro h; cases h)),
        SymValEnv.insert_ne _ _ _ _ (Or.inr (by intro h; cases h))]
    exact hval_sl
  have hvals_arr' : env'.vals σ (.array elemTy' len) = some a_arr' := by
    dsimp only [env', SymExecEnv.insertVal]
    by_cases heq_sym : elemTy = elemTy'
    · subst heq_sym; have hxs : xs' = xs := by simp [xs', xs]
      have ha : a_arr = a_arr' := by simp [a_arr, a_arr', hxs]
      rw [ha, SymValEnv.insert_self]
    · have hne : SymTy.array elemTy' len ≠ SymTy.array elemTy len := fun h => by cases h; exact heq_sym rfl
      rw [SymValEnv.insert_ne _ _ _ _ (Or.inr hne), SymValEnv.insert_self]
  have hev_env : ∀ {v τ a}, v.containsSym σ = false →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals v τ a := fun hv hev =>
    cm_evalSymVal_hole_write_vals hstat' hvals_ne rfl hsn_old
      (fun t₂ ℓ' sn₂ ht₂ hr₂ => hdisj_sn t₂ ℓ' sn₂ ht₂ hr₂ hns_l hns_b (by simp [SymVal.containsLoanShr]))
      (fun ℓ' t₁ sn₁ hf₁ ht₁ hr₁ => hshr_pres ℓ' t₁ sn₁ hf₁ ht₁ hr₁) hv hev
  have hev_valB : ∀ {v τ a}, v.containsSym σ = false →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans extShrLoans) vals_symB' v τ a := fun hv hev =>
    cm_evalSymVal_hole_write_vals (by simpa [SymState.withGhostStaticLoans] using hstat') hvalsB_ne rfl
      (fun t₁ ℓ' sn₁ ht₁ hr₁ => hsn_old t₁ ℓ' sn₁ ht₁ ((SymState.withGhostStaticLoans_readTarget_read? Ω extShrLoans ht₁).symm.trans hr₁))
      (fun t₂ ℓ' sn₂ ht₂ hr₂ => hdisj_sn t₂ ℓ' sn₂ ht₂ ((SymState.withGhostStaticLoans_readTarget_read? Ω' extShrLoans ht₂).symm.trans hr₂) hns_l hns_b (by simp [SymVal.containsLoanShr]))
      (cm_shrPres_withGhost extShrLoans hshr_pres) hv hev
  refine ⟨?_, ?_⟩
  · refine
      { staticSigValid := fun g e hs => by simpa [SymState.getStaticLoan?, hstat'] using hcoh.staticSigValid g e hs
        staticLoansWf := by simpa [hstat'] using hcoh.staticLoansWf
        symCoherent := fun s τ' hc => by
          rcases hdisj_symTy s τ' hc with hs | ⟨hne, hc₀⟩
          · cases hs; right; exact ⟨elemTy', len, H_arr, hres_arr', a_arr_hi, a_sl, a_arr', rfl, hbinds, hvals_sl, hvals_arr', hlen, by simp [a_arr', xs], hbr₀⟩
          · rcases hcoh.symCoherent s τ' hc₀ with ⟨H, hr, ah, al, hb, hv, hbr⟩ | ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb, hsl, har, hl, hca, hbr⟩
            · left; exact ⟨H, hr, ah, al, hb, (hvals_ne s τ' hne).trans hv, hbr⟩
            · right; exact ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb,
                (hvals_ne s (.slice el₀) hne).trans hsl, (hvals_ne s (.array el₀ l₀) hne).trans har, hl, hca, hbr⟩
        symBCoherent := fun σ₀ τ' hc => by
          rcases hdisj_symBTy σ₀ τ' hc with hs | ⟨hne, _⟩
          · cases hs
          · rcases hcoh.symBCoherent σ₀ τ' (hsub_envSymB σ₀ τ' hc) with
              ⟨e, al, heq, hg, hor, hv, hev⟩ | ⟨el₀, l₀, e, asl, aar, heq, rfl, her, hg, hsl, har, hl, hca, hev⟩
            · exact Or.inl ⟨e, al, heq, hg, hor, (hvals_ne σ₀ τ' hne).trans hv, hev_valB (hevac σ₀ e hg).1 hev⟩
            · exact Or.inr ⟨el₀, l₀, e, asl, aar, heq, rfl, her, hg,
                (hvals_ne σ₀ (.slice el₀) hne).trans hsl, (hvals_ne σ₀ (.array el₀ l₀) hne).trans har, hl, hca,
                hev_valB (hevac σ₀ e hg).1 hev⟩
        symBPlainSymCoherent := fun σ_b e s τ₀ hΩ' hg hcs => by
          have hne : s ≠ σ := fun heq => by
            subst heq; rcases hcs with hv | hi
            · have := cm_containsSym_of_symValContainsSymTy hv; rw [(hevac σ_b e hg).1] at this; cases this
            · exact (hevac σ_b e hg).2 τ₀ hi
          rcases hcoh.symBPlainSymCoherent σ_b e s τ₀ (hsub_symB σ_b hΩ') hg hcs with
            ⟨H, hr, ah, al, hb, hv, hbr⟩ | ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb, hsl, har, hl, hca, hbr⟩
          · exact Or.inl ⟨H, hr, ah, al, hb, (hvalsB_ne s τ₀ hne).trans hv, hbr⟩
          · exact Or.inr ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb,
              (hvalsB_ne s (.slice el₀) hne).trans hsl, (hvalsB_ne s (.array el₀ l₀) hne).trans har, hl, hca, hbr⟩
        symBInnerCoherent := fun σ_b e hΩ' hg =>
          cm_symBInner_congr_hole_write hev_valB e.inner e.valSym e.origTy
            (hcoh.symBInnerCoherent σ_b e (hsub_symB σ_b hΩ') hg) (hevac σ_b e hg).2
        pinCoherent := fun ℓ_root snap H ah w u ⟨sh, hr⟩ hp => by
          obtain ⟨sh₀, sn₀, hr₀⟩ := hsub_host ℓ_root ⟨sh, snap, hr⟩
          obtain ⟨τ_s, hr_s, al, hbr, hev⟩ := hcoh.pinCoherent ℓ_root sn₀ H ah w u ⟨sh₀, hr₀⟩ hp
          exact ⟨τ_s, hr_s, al, hbr, hev_env (hsn_old (.symHole sh₀) ℓ_root sn₀ rfl hr₀) hev⟩
        sglobCoherent := hcoh.sglobCoherent
        shrLoanSnapEval := fun ℓ' ty_b τ hocc heq hcar => by
          rcases hcoh.shrLoanSnapEval ℓ' ty_b τ (hsub_bsTy ℓ' ty_b hocc) heq hcar with
            ⟨t_loan, snap, hf, ht, hr, a_sn, hev⟩ | hglob | ⟨ty_s, a_st, hs, hng, hgt, heqr, hcr⟩
          · obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres ℓ' t_loan snap hf ht hr
            exact Or.inl ⟨t₂, snap, hf₂, ht₂, hr₂, a_sn, hev_env (hsn_old t_loan ℓ' snap ht hr) hev⟩
          · exact Or.inr (Or.inl hglob)
          · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, hstat'] using hs, hng, hgt, heqr, hcr⟩)
        resLoanSnapEval := fun ℓ' ty_b τ hocc heq hcar => by
          obtain ⟨t_loan, snap, hf, ht, hr, a_sn, hev⟩ := hcoh.resLoanSnapEval ℓ' ty_b τ (hsub_brTy ℓ' ty_b hocc) heq hcar
          obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres ℓ' t_loan snap hf ht hr
          exact ⟨t₂, snap, hf₂, ht₂, hr₂, a_sn, hev_env (hsn_old t_loan ℓ' snap ht hr) hev⟩ }
  · refine ⟨fun s hs τ₀ => ?_, fun ℓ' ty' hs => hsbLeaf.2.1 ℓ' ty' (by simpa [SymState.getStaticLoan?, hstat'] using hs),
      fun σ₀ e hΩ' hg => ?_⟩
    · rcases hdisj_all s hs with hc_v | ⟨hne, hs₀⟩
      · have hs_eq : s = σ := by simp [SymVal.containsSym] at hc_v; exact hc_v
        subst hs_eq; dsimp only [vals_symB', env', SymExecEnv.insertVal]
        by_cases hτ : τ₀ = .array elemTy len
        · subst hτ; simp [SymValEnv.insert_self]
        · rw [SymValEnv.insert_ne _ _ _ _ (Or.inr hτ), SymValEnv.insert_ne _ _ _ _ (Or.inr hτ)]
          by_cases hτ' : τ₀ = .array elemTy' len
          · subst hτ'; simp [SymValEnv.insert_self]
          · change (({ vals_symB with sym := fun s' t => if s' == s then env_exec.vals s' t else vals_symB s' t }).insert s (.array elemTy' len) a_arr') s τ₀ = _
            rw [SymValEnv.insert_ne _ _ _ _ (Or.inr hτ'), SymValEnv.insert_ne _ _ _ _ (Or.inr hτ')]; simp
      · exact (hvalsB_ne s τ₀ hne).trans ((hsbLeaf.1 s hs₀ τ₀).trans (hvals_ne s τ₀ hne).symm)
    · have hb0 := hsbLeaf.2.2 σ₀ e (hsub_symB σ₀ hΩ') hg
      refine ⟨fun s τ₀ hs => ?_, fun s τ₀ hs => ?_⟩
      · have hne : s ≠ σ := fun heq => by subst heq; have hc := cm_containsSym_of_symValContainsSymTy hs; rw [(hevac σ₀ e hg).1] at hc; cases hc
        rcases hb0.1 s τ₀ hs with ⟨H, hr, ah, al, hb, hv, hbr⟩ | ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb, hsl, har, hl, hca, hbr⟩
        · exact Or.inl ⟨H, hr, ah, al, hb, (hvalsB_ne s τ₀ hne).trans hv, hbr⟩
        · exact Or.inr ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb, (hvalsB_ne s (.slice el₀) hne).trans hsl, (hvalsB_ne s (.array el₀ l₀) hne).trans har, hl, hca, hbr⟩
      · have hne : s ≠ σ := fun heq => by subst heq; exact (hevac σ₀ e hg).2 τ₀ hs
        rcases hb0.2 s τ₀ hs with ⟨H, hr, ah, al, hb, hv, hbr⟩ | ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb, hsl, har, hl, hca, hbr⟩
        · exact Or.inl ⟨H, hr, ah, al, hb, (hvalsB_ne s τ₀ hne).trans hv, hbr⟩
        · exact Or.inr ⟨el₀, l₀, H, hr, ah, asl, aar, rfl, hb, (hvalsB_ne s (.slice el₀) hne).trans hsl, (hvalsB_ne s (.array el₀ l₀) hne).trans har, hl, hca, hbr⟩

/-- **#9 (`endMutLoanLocalUnsizeSymTransport`)**: Concrete Phase-2 transport for `endMutLoanLocal`
    when `v_in = .sym σ (.slice elemTy')` and `ty = .array elemTy len`. -/
theorem borrows_endMutLoanLocal_unsize_sym_transport
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf_st : CharonFunStaticWf sc ac)
    (bswf : BorrowsStaticWf sc)
    (delta : BorrowsUpstreamDelta sc) :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_loan : SymLoanTarget) (h_bor : SymHole) (ℓ : LLBC.Loan)
      (elemTy elemTy' : SymTy) (len : Nat) (σ : SymId) (v_out : SymVal),
      h_loan.absId? = none →
      h_loan.read? Ω = some (.loanMut ℓ (.array elemTy len)) →
      h_bor.read? Ω = some (.borrowMut ℓ (.sym σ (.slice elemTy'))) →
      h_loan.insideLoanShr = false →
      h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
      coerceEndedMutVal (.array elemTy len) (.sym σ (.slice elemTy')) = some v_out →
      h_bor.write? Ω (.bot (.ref .erased (.array elemTy len) .Mut)) = some Ω₁ →
      ¬ Ω₁.containsBorrowMut ℓ →
      h_loan.replaceWithVal? Ω₁ v_out = some Ω' →
      (∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes →
        (∀ ℓ_p, wit.U ℓ_p = none → U' ℓ_p = none) →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') →
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (iprop(∃ (a_sl : sc.ctx.carrier (.slice elemTy'))
          (he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy)
          (hlen : (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len),
          ⌜env_exec.vals σ (.slice elemTy') = some a_sl⌝ ∗
          (let xs : List (sc.ctx.carrier elemTy') := cast (sc.ctx.carrier_slice elemTy') a_sl
           let xs' : List (sc.ctx.carrier elemTy) := cast (congrArg List (sc.ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
           let a_arr' : sc.ctx.carrier (.array elemTy' len) := cast (sc.ctx.carrier_array elemTy' len).symm xs
           let a_arr : sc.ctx.carrier (.array elemTy len) := cast (sc.ctx.carrier_array elemTy len).symm xs'
           let env' := (env_exec.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr
           CharonStateInterp sc γt γf fr Ω' env' extPin₂))) := by
  intro extPin₁ extPin₂ γt γf fr Ω Ω₁ Ω' env_exec wit h_loan h_bor ℓ elemTy elemTy' len σ v_out
    hloc hloan hbor hns_l ⟨hnb_b, hns_b⟩ hcoerce hupd₁ hnoEnd hupd₂ hExtPin
  cases h_loan with
  | absHole _ _ _ => simp [SymLoanTarget.absId?] at hloc
  | symHole hl =>
    dsimp only [SymLoanTarget.read?, SymLoanTarget.insideLoanShr, SymLoanTarget.replaceWithVal?] at hloan hns_l hupd₂
    have hv_out_eq : v_out = .sym σ (.slice elemTy') := by
      dsimp only [coerceEndedMutVal] at hcoerce; split at hcoerce <;> simp_all
    subst hv_out_eq
    obtain ⟨hdisj_loc, hdisj_an, hloan_mid⟩ := cs_endMutLoanLocal_disjoint_roots hloan hbor hupd₁ hupd₂
    iintro Hbody
    icases (CharonStateInterpBody_evacuateSyms sc γt γf fr Ω env_exec wit [σ] extPin₁) $$ Hbody with ⟨%wit₀, %hev_eq, Hbody₀⟩
    obtain ⟨hevac₀, _, hL₀, hS₀, _, _, _, _, hFabs₀, _, _, _, _,
        hectx₀, hedges₀, hU₀, hslRes₀, hshrReq₀, _, hret₀, _, _, _, _⟩ := hev_eq
    have hevac : ∀ σ₀ e, wit₀.Γ_symB.get? σ₀ = some e →
        e.valSym.containsSym σ = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy σ τ₀ := fun σ₀ e hg =>
      hevac₀ σ₀ e hg σ (.head _)
    icases delta.endMutLoanLocal_compat $$ Hbody₀ with ⟨%hcompat, Hbody₀⟩
    icases delta.holeCtxAdmissible $$ Hbody₀ with ⟨%hadm, Hbody₀⟩
    icases delta.anonModeB_writeBot_hasAddrHop $$ Hbody₀ with ⟨%hmodeB, Hbody₀⟩
    have hc := hcompat hloan hbor hns_l hnb_b hns_b rfl hcoerce hupd₁ hupd₂
    obtain ⟨_, hno_bdp, hbor_ty, hl_ty, _, hsl_len_match, hbor_mA, hl_not_mA, hmeta_arr, _, huns_sym, huns_compat⟩ := hc
    obtain ⟨heq_reg, heq_el, hlen_sl, ⟨H_arr', hres_arr'⟩, ⟨H_arr, hres_arr⟩, _⟩ :=
      huns_sym elemTy elemTy' len σ rfl (Or.inl rfl)
    have he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy := SymTy.eraseSlotTy_eq_of_eqUpToRegions heq_reg
    have heq_arr_ty : (SymTy.array elemTy' len).eqUpToErasedRegions (.array elemTy len) = true := by
      simpa [SymTy.eqUpToErasedRegions] using heq_el
    have hH_arr_eq : H_arr' = H_arr := by
      have h1 := hwf_st.hiBridge.eraseRes heq_arr_ty; rw [hres_arr', hres_arr] at h1; exact Option.some.inj h1
    subst hH_arr_eq
    unfold CharonStateInterpBody
    icases Hbody₀ with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin, huns, hsbLeaf, hqret, hlocCov, habsCov, hsymBF, hfAbsF, hextPin⟩,
      #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    have huns' := huns_compat huns
    have hextPin' : extPin₂ Ω' wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired := by
      have h' := hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
        rfl rfl rfl (fun _ h => h) rfl rfl rfl rfl rfl (by
          rw [← hL₀, ← hS₀, ← hslRes₀, ← hU₀, ← hedges₀, ← hectx₀, ← hFabs₀, ← hshrReq₀, ← hret₀]; exact hextPin)
      rwa [← hL₀, ← hS₀, ← hslRes₀, ← hU₀, ← hedges₀, ← hectx₀, ← hFabs₀, ← hshrReq₀, ← hret₀] at h'
    have hhas : SymStateContainsEnvSymTy Ω σ (.slice elemTy') := by
      cases h_bor with
      | localHole x C =>
        simp only [SymHole.read?] at hbor; cases hx : Ω.getLocal? x <;> simp [hx] at hbor
        rename_i sl; cases sl <;> simp at hbor; rw [SymValCtx.extract?_eq_some_iff] at hbor; subst hbor
        exact Or.inl ⟨x, _, hx, symValContainsSymTy_plug_hole _ _ (C.comp (.borrowMut ℓ .hole))⟩
      | anonHole u C =>
        simp only [SymHole.read?] at hbor; cases hu : Ω.getAnon? u <;> simp [hu] at hbor
        rw [SymValCtx.extract?_eq_some_iff] at hbor; subst hbor
        exact Or.inr (Or.inl ⟨u, _, hu, symValContainsSymTy_plug_hole _ _ (C.comp (.borrowMut ℓ .hole))⟩)
    obtain ⟨a_sl, hval_sl⟩ : ∃ a_sl : sc.ctx.carrier (.slice elemTy'), env_exec.vals σ (.slice elemTy') = some a_sl := by
      rcases hcoh.symCoherent σ (.slice elemTy') hhas with ⟨_, _, _, a, _, hv, _⟩ | ⟨_, _, _, _, _, a, _, _, _, hv, _⟩ <;>
        exact ⟨a, hv⟩
    have hlen_a : (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len := hlen_sl a_sl hval_sl
    let xs : List (sc.ctx.carrier elemTy') := cast (sc.ctx.carrier_slice elemTy') a_sl
    let xs' : List (sc.ctx.carrier elemTy) := cast (congrArg List (sc.ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
    let a_arr' : sc.ctx.carrier (.array elemTy' len) := cast (sc.ctx.carrier_array elemTy' len).symm xs
    let a_arr : sc.ctx.carrier (.array elemTy len) := cast (sc.ctx.carrier_array elemTy len).symm xs'
    let env' := (env_exec.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr
    let vals_symB' := (wit₀.vals_symB.syncAndInsert env_exec.vals σ (.array elemTy' len) a_arr').insert σ (.array elemTy len) a_arr
    have hno_u_b : ∀ C_o ℓ_s τ_r ρ inT, h_bor.ctx = C_o.comp (.borrowMut ℓ_s .hole) →
        ∀ τ, cbCtxTargetTy? sc.env.krate C_o τ = some τ_r →
        ovsStripPatternsCore τ_r = .ref ρ inT .Mut → isUnsizedTarget sc.env inT = false := fun C_o ℓ_s τ_r ρ inT hC τ ht hr =>
      hadm.1 h_bor C_o ℓ_s τ τ_r ρ inT (by simp [hbor]) hC ht hr
    have hno_bs_b : cbNoBareSlice h_bor.ctx = true := hadm.2 h_bor (by simp [hbor])
    have hmodeB_b : ∀ u C τ_u t_u, h_bor = .anonHole u C → C ≠ .hole →
        wit₀.anonTy? u = some τ_u → wit₀.anonApp? u = some t_u → cbHasAddrHop C = true := fun u C τ_u t_u h_eq hne hτ ha =>
      hmodeB (h_eq ▸ hbor) hns_b hne hτ ha (Or.inr (Or.inr (Or.inr ⟨ℓ, .sym σ (.slice elemTy'), rfl⟩)))
    have hstep1 := cm_focus_borrowMut_step1 sc hwf_st bswf γt γf fr wit₀ hbor hnb_b hns_b rfl hupd₁
      hno_bdp hno_u_b hno_bs_b hmodeB_b hbor_mA (by simp [boxDerefPtrPlacesInVal]) $$ [Hloc Han Hpoly HanonMut Hbdp]
    · iframe Hloc Han Hpoly HanonMut Hbdp
    iapply (LUpd1Steps_mono 0 sc.env.hκ.toInstCtx γt γf) $$
      [Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hret] hstep1
    iintro ⟨%llbcLoc₁, %llbcAnon₁, %ρ, %innerTy, %⟨τ_bor, hτ_bor, hstrip_bor⟩, _,
      Hloc₁, Han₁, Hpoly₁, HanonMut₁, #Hbdp₁, Hleaf⟩
    have hres_arr_parts : ∃ (H_el : HiTyRel T GF Eff pc) (hsz_el : H_el.semInterp.resolvedTy.pointee.layout.isSized = true),
        sc.env.resolve? (.slice elemTy') = some (sliceHiTyRel H_el hsz_el) := by
      have h1 := hres_arr'
      dsimp only [HiTypeEnv.resolve?] at h1
      rw [resolveSymHiTyRel?_array] at h1
      cases hr : resolveSymHiTyRel? sc.env elemTy' with
      | none => rw [hr] at h1; cases h1
      | some H_el =>
        rw [hr] at h1; dsimp only at h1
        cases hl' : H_el.semInterp.resolvedTy.ty.layout? T with
        | none => rw [hl'] at h1; cases h1
        | some ls =>
          cases ls with
          | Unsized => rw [hl'] at h1; cases h1
          | Sized sz al =>
            have hsz_el : H_el.semInterp.resolvedTy.pointee.layout.isSized = true := by
              have hle := H_el.semInterp.tyWf.layout_eq; rw [hl'] at hle
              cases hpt : H_el.semInterp.resolvedTy.pointee.layout <;> simp_all [LayoutStrategy.isSized]
            refine ⟨H_el, hsz_el, ?_⟩
            dsimp only [HiTypeEnv.resolve?]; rw [resolveSymHiTyRel?_slice, hr]; dsimp only
            simp only [hsz_el, ↓reduceDIte]
    obtain ⟨H_el, hsz_el, hres_sl⟩ := hres_arr_parts
    have hvan₁ : ¬ Ω₁.containsSym σ := cm_bot_write_vanish_sym hwf hbor hupd₁ (by simp [SymVal.containsSym])
    have hno_u_l : ∀ C_o ℓ_s τ_r ρ inT, hl.ctx = C_o.comp (.borrowMut ℓ_s .hole) →
        ∀ τ, cbCtxTargetTy? sc.env.krate C_o τ = some τ_r →
        ovsStripPatternsCore τ_r = .ref ρ inT .Mut → isUnsizedTarget sc.env inT = false := fun C_o ℓ_s τ_r ρ inT hC τ ht hr =>
      hadm.1 hl C_o ℓ_s τ τ_r ρ inT (by simp [hloan]) hC ht hr
    have hno_bs_l : cbNoBareSlice hl.ctx = true := hadm.2 hl (by simp [hloan])
    let F_in := (match h_bor with | .localHole x C => (wit₀.F_loc x).atCtx C | .anonHole u C => (wit₀.F_anon u).atCtx C).atInner
    have Hpack_ext :
        Hleaf_ctx_placeholder := True -- replaced immediately below
      := trivial
    -- Actually unwrap `Hleaf` cleanly:
    have hExtract :
        ((⌜isUnsizedTarget sc.env innerTy = false⌝ ∗
            ∃ (p_in : MrPlace) (v_in_llbc : LLBCVal),
              ((wit₀.L ℓ) ↦addr p_in) ∗
              ((∃ H_b : HiTyRel T GF Eff pc, ⌜sc.env.resolve? innerTy = some H_b⌝ ∗
                  H_b.semInterp.ownPlace γt p_in v_in_llbc) ∨
               (∃ t_in : TyApp, ⌜SymTyAppCompat sc.env innerTy t_in⌝ ∗
                  (evalTyAppPreds sc.env.hκ.toInstCtx t_in).ownPlace γt p_in v_in_llbc)) ∗
              OwnValLoanFrac sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt F_in (.sym σ (.slice elemTy')) innerTy v_in_llbc) ∨
         (⌜isUnsizedTarget sc.env innerTy = true⌝ ∗
            ∃ (elemTy_s : SymTy) (I_slice : SemTyInterp T GF pc)
              (ℓ_w : LLBC.Loan) (p_wide : MrPlace) (v_slice : LLBCVal),
              ⌜ovsStripPatternsCore innerTy = .slice elemTy_s ∧
                sc.env.resolveSem? innerTy = some I_slice ∧
                I_slice.resolvedTy.pointee.layout.isSized = false⌝ ∗
              (ℓ_w ↦addr p_wide) ∗
              (⌜ℓ_w = wit₀.L ℓ⌝ ∨
                ∃ (p_thin : MrPlace) (N : Nat) (arrMiniTy : _root_.MiniRust.Ty)
                    (id : AllocId) (off : Offset),
                  (wit₀.L ℓ ↦addr p_thin) ∗
                  place_meta T p_thin arrMiniTy id off ∗
                  ⌜p_thin.ptr.metadata = none ∧
                    p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                    p_wide.aligned = p_thin.aligned ∧
                    True ∧
                    (∀ elemMiniTy, I_slice.resolvedTy.ty = .Slice elemMiniTy →
                      arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝) ∗
              I_slice.ownPlace γt p_wide v_slice ∗
              OwnValLoanFrac sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt F_in (.sym σ (.slice elemTy')) innerTy v_slice)) ⊢@{IProp GF}
        ∃ (Γ' : SymValTypedEnv T GF Eff pc),
          ⌜SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
              Ω' Γ' wit₀.Γ_symB wit₀.S wit₀.L env' vals_symB' wit₀.extShrLoans ∧
            SymBLeafCoherent sc.env sc.ctx sc.bridge Ω' Γ' wit₀.Γ_symB vals_symB' env' ∧
            (∀ s, Ω₁.containsSym s → Γ'.get? s = wit₀.Γ.get? s) ∧
            (∀ s, s ≠ σ → Γ'.get? s = wit₀.Γ.get? s)⌝ ∗
          (∀ (t'_l : TyApp) (p'_l : MrPlace) (τ_sub_l : SymTy),
            ⌜SymTyAppCompat sc.env τ_sub_l t'_l ∧ (SymTy.array elemTy len).eqUpToErasedRegions τ_sub_l = true⌝ -∗
            (wit₀.L ℓ ↦addr p'_l) -∗
            ∃ v_out_llbc : LLBCVal,
              (evalTyAppPreds sc.env.hκ.toInstCtx t'_l).ownPlace γt p'_l v_out_llbc ∗
              OwnValLoanFrac sc.env wit₀.L Γ' wit₀.Γ_symB wit₀.S γt F_in (.sym σ (.slice elemTy')) τ_sub_l v_out_llbc) := by
      iintro Hlf
      icases Hlf with ⟨%huns_f, %p_in, %v_in_llbc, #Haddr_in, Hpl_b, Hfr_in⟩ |
          ⟨%huns_t, %elemTy_s, %I_slice, %ℓ_w, %p_wide, %v_slice, %⟨hs_el, hsem, _⟩, #Ha_w, Hdisj, Hpl_sl, Hfr_in⟩
      · have hty_eq_in : (SymTy.array elemTy len).eqUpToErasedRegions innerTy = true := by
          rcases hbor_ty τ_bor ρ innerTy hτ_bor hstrip_bor with h1 | ⟨_, _, _, _, hslice_in, _⟩
          · exact h1
          · exfalso; have h2 := cm_isUnsizedTarget_of_strip_slice sc bswf hslice_in; rw [huns_f] at h2; cases h2
        have hres_in : sc.env.resolve? innerTy = some H_arr := by
          rw [← hwf_st.hiBridge.eraseRes hty_eq_in]; exact hres_arr
        icases (OwnValLoanFrac_sym_of_resolve_iff sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt
            F_in σ (.slice elemTy') innerTy v_in_llbc hres_in).1 $$ Hfr_in with ⟨%a_arr_hi, %hb_arr, Hown_arr⟩
        have hdisj2 : ∃ (a_arr₀ : sc.ctx.carrier (.array elemTy' len)),
            env_exec.vals σ (.array elemTy' len) = some a_arr₀ ∧
            cast (sc.ctx.carrier_array elemTy' len) a_arr₀ = cast (sc.ctx.carrier_slice elemTy') a_sl ∧
            sc.bridge.rel (.array elemTy' len) H_arr hres_arr' a_arr₀ a_arr_hi := by
          rcases hcoh.symCoherent σ (.slice elemTy') hhas with
            ⟨H₀, hres₀, _, _, hb₀, _, _⟩ | ⟨el₀, l₀, H₀, hres₀, a₀, asl₀, aar₀, _, hb₀, hsl₀, har₀, hl₀, hca₀, hbr₀⟩
          · exfalso
            obtain ⟨b1, hg1, hH1, _⟩ := hb_arr; obtain ⟨b2, hg2, hH2, _⟩ := hb₀
            rw [hg1] at hg2; cases hg2
            have h1 : H_arr.semInterp.resolvedTy.pointee.layout.isSized = true :=
              cm_arrayHiTyRel_isSized_local hres_arr
            have h2 : H₀.semInterp.resolvedTy.pointee.layout.isSized = false := by
              rw [hres_sl] at hres₀; cases hres₀; exact (bswf.sliceCoh.sliceCoh (by simp [HiTypeEnv.resolveSem?, hres_sl])).1
            rw [← hH1, hH2, h2] at h1; cases h1
          · have hl_eq : l₀ = len := by rw [hval_sl] at hsl₀; cases hsl₀; exact hl₀.symm.trans hlen_a
            subst hl_eq; rw [hval_sl] at hsl₀; cases hsl₀
            have hH_eq : H₀ = H_arr := by rw [hres_arr'] at hres₀; cases hres₀; rfl
            subst hH_eq
            cases SymValTypedEnv.Binds.inj hb₀ hb_arr
            exact ⟨aar₀, har₀, hca₀, hbr₀⟩
        obtain ⟨hcoh', hsb'⟩ := cm_unsize_symCoherence_existing sc hwf hcoh hsbLeaf hevac hloan hbor
          hns_l hns_b hupd₁ hupd₂ he hres_arr' a_sl hval_sl hlen_a hb_arr hdisj2
        iexists wit₀.Γ
        isplitr; · ipureintro; exact ⟨hcoh', hsb', fun _ _ => rfl, fun _ _ => rfl⟩
        iintro %t'_l %p'_l %τ_sub_l %⟨hcomp'_l, heq_sub⟩ #Haddr_l
        ihave %hp_eq := loanAddrTok_agree_wand $$ Haddr_in Haddr_l; subst hp_eq
        have heq_in_l : innerTy.eqUpToErasedRegions τ_sub_l = true := by
          simp only [SymTy.eqUpToErasedRegions, beq_iff_eq] at hty_eq_in heq_sub ⊢; exact hty_eq_in.symm.trans heq_sub
        have hres_l : sc.env.resolve? τ_sub_l = some H_arr := by
          rw [← hwf_st.hiBridge.eraseRes heq_in_l]; exact hres_in
        iexists v_in_llbc
        isplitl [Hpl_b]
        · icases Hpl_b with ⟨%H_b, %hres_b, Hpl_hi⟩ | ⟨%t_in, %hc_in, Hpl_t⟩
          · rw [hres_in] at hres_b; cases hres_b
            exact (hcomp'_l.ownPlace_to_hiSem hwf_st.hiPolyCoh hres_l γt p_in v_in_llbc).2 $$ Hpl_hi
          · exact bswf.ownPlace_eqUpToErasedRegions hc_in hcomp'_l heq_in_l γt p_in v_in_llbc $$ Hpl_t
        · exact (OwnValLoanFrac_sym_iff sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt F_in σ (.slice elemTy')
            τ_sub_l v_in_llbc a_arr_hi hres_l hb_arr).2 $$ Hown_arr
      · have heq_in_sl : (SymTy.slice elemTy').eqUpToErasedRegions (.slice elemTy_s) = true := by
          rcases hbor_ty τ_bor ρ innerTy hτ_bor hstrip_bor with h1 | ⟨_, el'₀, _, h_arr_eq, hsi, heq_el₀⟩
          · exact False.elim (cm_eqUpToErasedRegions_strip_slice_contra hs_el h1)
          · injection h_arr_eq with rfl _; rw [hs_el] at hsi; injection hsi with rfl
            simp only [SymTy.eqUpToErasedRegions, SymTy.eraseAllRegions, SymTy.substRegion, beq_iff_eq] at heq_el heq_el₀ ⊢
            exact congrArg SymTy.slice (heq_el.trans heq_el₀.symm)
        have hres_sl_s : sc.env.resolve? (.slice elemTy_s) = some (sliceHiTyRel H_el hsz_el) := by
          rw [← hwf_st.hiBridge.eraseRes heq_in_sl]; exact hres_sl
        have hres_in : sc.env.resolve? innerTy = some (sliceHiTyRel H_el hsz_el) := by
          rw [← cm_strip_resolve? sc.env innerTy, hs_el]; exact hres_sl_s
        icases (OwnValLoanFrac_sym_of_resolve_iff sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt
            F_in σ (.slice elemTy') innerTy v_slice hres_in).1 $$ Hfr_in with ⟨%xs_hi, %hb_sl, Hown_sl⟩
        icases (bswf.slice_ownPlace_metadata_some hsem γt p_wide v_slice) $$ Hpl_sl with
          ⟨%⟨vs, rfl, hmeta_w⟩, Hpl_sl⟩
        ihave %hlen_vs := (hsl_len_match elemTy len τ_bor ρ innerTy I_slice p_wide vs rfl hτ_bor hstrip_bor hsem).1 $$ Hpl_sl
        ihave %hlen_xshi := ovs_sliceOwnRel_length_eq H_el γt xs_hi vs $$ Hown_sl
        have hlen_xs : xs_hi.length = len := hlen_xshi.trans hlen_vs
        have hb_sl' : wit₀.Γ.Binds σ (sliceHiTyRel H_el hsz_el) xs_hi := hb_sl
        obtain ⟨a_arr_hi, hown_eq, hcoh', hsb'⟩ := cs_unsize_symCoherence_upd sc hwf_st bswf
          hwf hcoh hsbLeaf hevac hloan hbor hns_l hns_b hupd₁ hupd₂ heq_el hres_sl hres_arr a_sl hval_sl hlen_a xs_hi hlen_xs hb_sl'
        let Γ' := wit₀.Γ.insert σ H_arr a_arr_hi
        icases Hdisj with %hlw | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ha_t, #Hpm, %⟨hmeta_t, hwiden, hal_t, _, harr_ty⟩⟩
        · subst hlw
          ihave %hnone := (hmeta_arr elemTy len p_wide rfl) $$ Ha_w
          rw [hmeta_w] at hnone; cases hnone
        · iexists Γ'
          isplitr
          · ipureintro; exact ⟨hcoh', hsb',
              fun s hs => SymValTypedEnv.get?_insert_ne wit₀.Γ (fun heq => hvan₁ (heq ▸ hs)) H_arr a_arr_hi,
              fun s hs => SymValTypedEnv.get?_insert_ne wit₀.Γ hs H_arr a_arr_hi⟩
          iintro %t'_l %p'_l %τ_sub_l %⟨hcomp'_l, heq_sub⟩ #Haddr_l
          ihave %hp_eq := loanAddrTok_agree_wand $$ Ha_t Haddr_l; subst hp_eq
          have hN_eq : N = len := by
            have hm1 : p_wide.ptr.metadata = some (.ElementCount (Int.ofNat N)) := by rw [hwiden]; simp [ThinPointer.widen]
            rw [hmeta_w] at hm1
            exact (Int.ofNat.inj (_root_.MiniRust.PointerMeta.ElementCount.inj (Option.some.inj hm1))).symm.trans hlen_vs
          subst hN_eq
          have heq_el_s : elemTy_s.eqUpToErasedRegions elemTy = true := by
            rcases hbor_ty τ_bor ρ innerTy hτ_bor hstrip_bor with h1 | ⟨_, el'₀, _, h_arr_eq, hsi, heq_el₀⟩
            · exact False.elim (cm_eqUpToErasedRegions_strip_slice_contra hs_el h1)
            · injection h_arr_eq with rfl _; rw [hs_el] at hsi; injection hsi with rfl; exact heq_el₀
          have hc_arr : SymTyAppCompat sc.env (.array elemTy len) t'_l :=
            hcomp'_l.of_eqUpToErasedRegions (by simpa [SymTy.eqUpToErasedRegions] using heq_sub.symm)
          have hres_l : sc.env.resolve? τ_sub_l = some H_arr := by
            rw [← hwf_st.hiBridge.eraseRes heq_sub]; exact hres_arr
          iexists .array vs
          isplitl [Hpl_sl]
          · exact bswf.slice_to_array_ownPlace γt vs hsem heq_el_s hc_arr hmeta_t hwiden hal_t harr_ty $$ Hpm Hpl_sl
          · iapply (OwnValLoanFrac_sym_iff sc.env wit₀.L Γ' wit₀.Γ_symB wit₀.S γt F_in σ (.slice elemTy')
              τ_sub_l (.array vs) a_arr_hi hres_l (SymValTypedEnv.binds_insert_self wit₀.Γ σ H_arr a_arr_hi)).2
            exact (hown_eq γt vs).mpr $$ Hown_sl
    icases hExtract $$ Hleaf with ⟨%Γ', %⟨hcoh', hsbLeaf', hΓ'_Ω₁, hΓ'_ne⟩, Hmake_l⟩
    have Hloc₁' : OwnLocalSlots sc.env wit₀.L Γ' wit₀.Γ_symB wit₀.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount _ sc.dropRoot? llbcLoc₁ Ω₁ :=
      (OwnLocalSlots_congr_ctx sc.env wit₀.L wit₀.L wit₀.Γ Γ' wit₀.Γ_symB wit₀.Γ_symB wit₀.S wit₀.S
        γt γf fr sc.localTy? sc.localPty? sc.argCount _ _ sc.dropRoot? llbcLoc₁ llbcLoc₁ Ω₁
        (fun _ _ => rfl) (fun s hs => hΓ'_Ω₁ s ((mem_allSyms_iff_containsSym Ω₁ s).mp hs))
        (fun _ _ => rfl) (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
        (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)).1 $$ Hloc₁
    have Han₁' : OwnAnonSlots sc.env wit₀.L Γ' wit₀.Γ_symB wit₀.S γt wit₀.anonTy? _ llbcAnon₁ Ω₁ :=
      (OwnAnonSlots_congr_ctx sc.env wit₀.L wit₀.L wit₀.Γ Γ' wit₀.Γ_symB wit₀.Γ_symB wit₀.S wit₀.S
        γt wit₀.anonTy? wit₀.anonTy? _ _ llbcAnon₁ llbcAnon₁ Ω₁
        (fun _ _ => rfl) (fun _ _ => rfl) (fun s hs => hΓ'_Ω₁ s ((mem_allSyms_iff_containsSym Ω₁ s).mp hs))
        (fun _ _ => rfl) (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
        (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)).1 $$ Han₁
    have hstep2 := cm_focus_loanMut_step2 sc hwf_st bswf γt γf fr F_in hloan_mid hns_l hupd₂ hl_not_mA
      hno_u_l hno_bs_l hl_ty (by simp [boxDerefPtrPlacesInVal]) $$ [Hloc₁' Han₁' Hpoly₁ Hbdp₁ Hmake_l]
    · iframe Hloc₁' Han₁' Hpoly₁ Hbdp₁ Hmake_l
    iapply (LUpd1Steps_mono 0 sc.env.hκ.toInstCtx γt γf) $$
      [HanonMut₁ Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hret] hstep2
    iintro ⟨%llbcLoc', %llbcAnon', %hll_step2, Hloc', Han', Hpoly', #Hbdp'⟩
    have hvals_ne : ∀ s τ₀, s ≠ σ → env'.vals s τ₀ = env_exec.vals s τ₀ := fun s τ₀ hne => by
      dsimp only [env', SymExecEnv.insertVal]
      rw [SymValEnv.insert_ne _ _ _ _ (Or.inl hne), SymValEnv.insert_ne _ _ _ _ (Or.inl hne)]
    have hsn_old : ∀ (t₁ : SymReadTarget) ℓ' sn₁, t₁.isHoleTarget = true → t₁.read? Ω = some (.loanShr ℓ' sn₁) →
        sn₁.containsSym σ = false :=
      cm_write_loanShr_read?_not_containsSym hvan₁ hbor hupd₁ hns_b (fun _ => by simp [SymVal.containsLoanShr])
    have hshr_pres₁ : ∀ ℓ' t₁ sn₁, findLoanShr? Ω₁ ℓ' = some t₁ → t₁.isHoleTarget = true → t₁.read? Ω₁ = some (.loanShr ℓ' sn₁) →
        ∃ t₂, findLoanShr? Ω' ℓ' = some t₂ ∧ t₂.isHoleTarget = true ∧ t₂.read? Ω' = some (.loanShr ℓ' sn₁) := fun ℓ' t₁ sn₁ hf ht hr =>
      cs_findLoanShr?_preserves_of_hole_write hns_l hloan_mid hupd₂ ℓ' t₁ sn₁
        (Or.inl ⟨by simp [findLoanShrInVal?], by simp [findLoanShrInVal?]⟩) hf ht hr
    have hsn_old₁ : ∀ t₁ ℓ' sn₁, t₁.isHoleTarget = true → t₁.read? Ω₁ = some (.loanShr ℓ' sn₁) → sn₁.containsSym σ = false :=
      cm_readTarget_loanShr_not_containsSym hvan₁
    have hev_step2 : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
        (∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀) →
        (∀ s τ₀, w.containsSym s = true → Ω₁.containsSym s) →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env_exec.vals w τ_in a_in →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w τ_in a_in := fun w τ_in a_in _ hsym hev =>
      cm_evalSymVal_hole_write_vals (SymHole.write?_staticLoans_eq hupd₂) hvals_ne rfl hsn_old₁
        (fun t₂ ℓ' sn₂ ht₂ hr₂ => (cm_endMutLoanLocal_sym_disj hwf hbor hupd₁ hloan_mid hupd₂ (by simp [SymVal.containsSym])).2.2.2 t₂ ℓ' sn₂ ht₂ hr₂ hns_l hns_b (by simp [SymVal.containsLoanShr]))
        hshr_pres₁ (by cases hc : w.containsSym σ; rfl; exfalso; exact hvan₁ (hsym σ (.scalar .Bool) hc)) hev
    have hll_anon_ne : ∀ w, (∀ C_l, hl ≠ .anonHole w C_l) → llbcAnon' w = llbcAnon₁ w := by
      cases hl with
      | localHole x_l C_l => exact fun w _ => congrFun (hll_step2.1 x_l C_l rfl).1 w
      | anonHole u_l C_l => exact fun w hw => (hll_step2.2 u_l C_l rfl).2 w (fun heq => hw C_l (heq ▸ rfl))
    have HanonMut' : AnonMutPayloads sc.env sc.ctx sc.bridge wit₀.L γt wit₀.slotRes wit₀.U
        sc.opaqueAdts sc.sglobSig wit₀.anonTy? wit₀.placePin Ω' env' wit₀.anonApp? llbcAnon' :=
      cm_anonMutPayloads_step2_upd sc γt { wit₀ with anonApp? := wit₀.anonApp?, llbcAnon := llbcAnon₁ }
        hloan_mid hupd₂ hl_not_mA (fun _ _ _ _ => trivial) hev_step2
        (fun s τ₀ hs => hvals_ne s τ₀ (fun heq => hvan₁ (heq ▸ hs)))
        (fun σ₀ τ_b a_b hsb ha => by
          have hne : σ₀ ≠ σ := fun heq => hvan₁ (heq ▸ hsb)
          rw [← hvals_ne σ₀ τ_b hne]; exact ha) rfl llbcAnon' hll_anon_ne $$ HanonMut₁
    have hΓ_snap : ∀ e ∈ wit₀.ledger.entries,
        (∀ s, e.snap.containsSym s = true → Γ'.get? s = wit₀.Γ.get? s) ∧
        (∀ σ₀ entry, e.snap.containsSymB σ₀ = true → wit₀.Γ_symB.get? σ₀ = some entry →
          (∀ s, (entry.valSym.containsSym s = true ∨ entry.inner.containsPlainSym s = true) → Γ'.get? s = wit₀.Γ.get? s)) := fun e he => by
      refine ⟨fun s hs => hΓ'_ne s (fun heq => by
        obtain ⟨h₀, hr₀⟩ := e.hosted; rw [heq] at hs
        have := hsn_old (.symHole h₀) e.ℓ_root e.snap rfl hr₀; rw [this] at hs; cases hs),
        fun σ₀ entry _ hg s hs => hΓ'_ne s (fun heq => by
          subst heq; rcases hs with hv | hi
          · rw [(hevac σ₀ entry hg).1] at hv; cases hv
          · obtain ⟨τ₀, hct⟩ := cm_containsPlainSym_imp_exists_ty hi
            exact (hevac σ₀ entry hg).2 τ₀ hct)⟩
    have hΓ_abs : ∀ A ∈ Ω'.abs, ∀ e ∈ A.entries, ∀ s, e.containsSym s = true → Γ'.get? s = wit₀.Γ.get? s := by
      have habs' : Ω'.abs = Ω.abs := (SymHole.write?_abs_eq hupd₂).trans (SymHole.write?_abs_eq hupd₁)
      intro A hA e he s hs; apply hΓ'_ne; intro heq; subst heq; apply hvan'
      exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hs⟩⟩)
    have hΓ_symB_abs : ∀ A ∈ Ω'.abs, ∀ e ∈ A.entries, ∀ σ₀ entry, ovsAbsEntryContainsSymB e σ₀ = true →
        wit₀.Γ_symB_free.get? σ₀ = some entry →
        (∀ s, (entry.valSym.containsSym s = true ∨ entry.inner.containsPlainSym s = true) → Γ'.get? s = wit₀.Γ.get? s) := by
      intro A hA e he σ₀ entry _ hg s hs; apply hΓ'_ne; intro heq; subst heq
      have hg' : wit₀.Γ_symB.get? σ₀ = some entry := by
        rcases hsymBF with ⟨hsub_nil, _, hall⟩
        rw [← (allsym := hall σ₀).1 (fun _ hm => by rw [hsub_nil] at hm; cases hm)]; exact hg
      rcases hs with hv | hi
      · rw [(hevac σ₀ entry hg').1] at hv; cases hv
      · obtain ⟨τ₀, hct⟩ := cm_containsPlainSym_imp_exists_ty hi
        exact (hevac σ₀ entry hg').2 τ₀ hct
    have hdyn_vals : ∀ p e, ⟨p, e⟩ ∈ wit₀.dynStatRes.entries → env'.vals.stat p.1 p.2 = some e.a_l1 := fun p e hm =>
      wit₀.dynStatRes.valsOk hm
    imodintro
    iexists a_sl, he, hlen_a
    isplitr; · ipureintro; exact hval_sl
    exact cs_endMutLoanLocal_repack_state sc extPin₂ γt γf fr wit₀ hloan hbor hns_l hnb_b hns_b rfl hcoerce
      hupd₁ hnoEnd hloan_mid hupd₂ hdisj_loc hdisj_an Γ' vals_symB' ⟨rfl, rfl, rfl⟩
      hwf hcoh' hinj hwire hpin huns' hsbLeaf' hqret hlocCov habsCov hsymBF hfAbsF hextPin'
      llbcLoc' llbcAnon' _ _ rfl rfl
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      hΓ_snap hΓ_abs hΓ_symB_abs hdyn_vals wit₀.dynStatRes.statUniq $$ [] Hloc' Han' Hpoly' HanonMut' Hbdp'
        Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret

/-- **#10 (`endMutLoanLocalUnsizeSymBTransport`)**: Concrete Phase-2 transport for `endMutLoanLocal`
    when `v_in = .symB σ (.slice elemTy')` and `ty = .array elemTy len`. -/
theorem borrows_endMutLoanLocal_unsize_symB_transport
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf_st : CharonFunStaticWf sc ac)
    (bswf : BorrowsStaticWf sc)
    (delta : BorrowsUpstreamDelta sc) :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_loan : SymLoanTarget) (h_bor : SymHole) (ℓ : LLBC.Loan)
      (elemTy elemTy' : SymTy) (len : Nat) (σ : SymId) (v_out : SymVal),
      h_loan.absId? = none →
      h_loan.read? Ω = some (.loanMut ℓ (.array elemTy len)) →
      h_bor.read? Ω = some (.borrowMut ℓ (.symB σ (.slice elemTy'))) →
      h_loan.insideLoanShr = false →
      h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
      coerceEndedMutVal (.array elemTy len) (.symB σ (.slice elemTy')) = some v_out →
      h_bor.write? Ω (.bot (.ref .erased (.array elemTy len) .Mut)) = some Ω₁ →
      ¬ Ω₁.containsBorrowMut ℓ →
      h_loan.replaceWithVal? Ω₁ v_out = some Ω' →
      (∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes →
        (∀ ℓ_p, wit.U ℓ_p = none → U' ℓ_p = none) →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') →
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (iprop(∃ (a_sl : sc.ctx.carrier (.slice elemTy'))
          (he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy)
          (hlen : (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len),
          ⌜env_exec.vals σ (.slice elemTy') = some a_sl⌝ ∗
          (let xs : List (sc.ctx.carrier elemTy') := cast (sc.ctx.carrier_slice elemTy') a_sl
           let xs' : List (sc.ctx.carrier elemTy) := cast (congrArg List (sc.ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
           let a_arr' : sc.ctx.carrier (.array elemTy' len) := cast (sc.ctx.carrier_array elemTy' len).symm xs
           let a_arr : sc.ctx.carrier (.array elemTy len) := cast (sc.ctx.carrier_array elemTy len).symm xs'
           let env' := (env_exec.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr
           CharonStateInterp sc γt γf fr Ω' env' extPin₂))) := by
  intro extPin₁ extPin₂ γt γf fr Ω Ω₁ Ω' env_exec wit h_loan h_bor ℓ elemTy elemTy' len σ v_out
    hloc hloan hbor hns_l ⟨hnb_b, hns_b⟩ hcoerce hupd₁ hnoEnd hupd₂ hExtPin
  cases h_loan with
  | absHole _ _ _ => simp [SymLoanTarget.absId?] at hloc
  | symHole hl =>
    dsimp only [SymLoanTarget.read?, SymLoanTarget.insideLoanShr, SymLoanTarget.replaceWithVal?] at hloan hns_l hupd₂
    have hv_out_eq : v_out = .symB σ (.slice elemTy') := by
      dsimp only [coerceEndedMutVal] at hcoerce; split at hcoerce <;> simp_all
    subst hv_out_eq
    obtain ⟨hdisj_loc, hdisj_an, hloan_mid⟩ := cs_endMutLoanLocal_disjoint_roots hloan hbor hupd₁ hupd₂
    iintro Hbody
    icases (CharonStateInterpBody_evacuateSyms sc γt γf fr Ω env_exec wit [σ] extPin₁) $$ Hbody with ⟨%wit₀, %hev_eq, Hbody₀⟩
    obtain ⟨hevac₀, _, hL₀, hS₀, _, _, _, _, hFabs₀, _, _, _, _,
        hectx₀, hedges₀, hU₀, hslRes₀, hshrReq₀, _, hret₀, _, _, _, _⟩ := hev_eq
    have hevac : ∀ σ₀ e, wit₀.Γ_symB.get? σ₀ = some e →
        e.valSym.containsSym σ = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy σ τ₀ := fun σ₀ e hg =>
      hevac₀ σ₀ e hg σ (.head _)
    icases delta.endMutLoanLocal_compat $$ Hbody₀ with ⟨%hcompat, Hbody₀⟩
    icases delta.holeCtxAdmissible $$ Hbody₀ with ⟨%hadm, Hbody₀⟩
    icases delta.anonModeB_writeBot_hasAddrHop $$ Hbody₀ with ⟨%hmodeB, Hbody₀⟩
    have hc := hcompat hloan hbor hns_l hnb_b hns_b rfl hcoerce hupd₁ hupd₂
    obtain ⟨_, hno_bdp, hbor_ty, hl_ty, _, hsl_len_match, hbor_mA, hl_not_mA, hmeta_arr, _, huns_sym, huns_compat⟩ := hc
    obtain ⟨heq_reg, heq_el, hlen_sl, ⟨H_arr', hres_arr'⟩, ⟨H_arr, hres_arr⟩, hsb_σe⟩ :=
      huns_sym elemTy elemTy' len σ rfl (Or.inr rfl)
    have he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy := SymTy.eraseSlotTy_eq_of_eqUpToRegions heq_reg
    have heq_arr_ty : (SymTy.array elemTy' len).eqUpToErasedRegions (.array elemTy len) = true := by
      simpa [SymTy.eqUpToErasedRegions] using heq_el
    have hH_arr_eq : H_arr' = H_arr := by
      have h1 := hwf_st.hiBridge.eraseRes heq_arr_ty; rw [hres_arr', hres_arr] at h1; exact Option.some.inj h1
    subst hH_arr_eq
    unfold CharonStateInterpBody
    icases Hbody₀ with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin, huns, hsbLeaf, hqret, hlocCov, habsCov, hsymBF, hfAbsF, hextPin⟩,
      #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    have huns' := huns_compat huns
    have hextPin' : extPin₂ Ω' wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired := by
      have h' := hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
        rfl rfl rfl (fun _ h => h) rfl rfl rfl rfl rfl (by
          rw [← hL₀, ← hS₀, ← hslRes₀, ← hU₀, ← hedges₀, ← hectx₀, ← hFabs₀, ← hshrReq₀, ← hret₀]; exact hextPin)
      rwa [← hL₀, ← hS₀, ← hslRes₀, ← hU₀, ← hedges₀, ← hectx₀, ← hFabs₀, ← hshrReq₀, ← hret₀] at h'
    have hhas : SymStateContainsEnvSymBTy Ω σ (.slice elemTy') := by
      cases h_bor with
      | localHole x C =>
        simp only [SymHole.read?] at hbor; cases hx : Ω.getLocal? x <;> simp [hx] at hbor
        rename_i sl; cases sl <;> simp at hbor; rw [SymValCtx.extract?_eq_some_iff] at hbor; subst hbor
        exact Or.inl ⟨x, _, hx, symValContainsSymBTy_plug_hole _ _ (C.comp (.borrowMut ℓ .hole))⟩
      | anonHole u C =>
        simp only [SymHole.read?] at hbor; cases hu : Ω.getAnon? u <;> simp [hu] at hbor
        rw [SymValCtx.extract?_eq_some_iff] at hbor; subst hbor
        exact Or.inr (Or.inl ⟨u, _, hu, symValContainsSymBTy_plug_hole _ _ (C.comp (.borrowMut ℓ .hole))⟩)
    obtain ⟨a_sl, hval_sl⟩ : ∃ a_sl : sc.ctx.carrier (.slice elemTy'), env_exec.vals σ (.slice elemTy') = some a_sl := by
      rcases hcoh.symBCoherent σ (.slice elemTy') hhas with ⟨_, a, _, _, _, hv, _⟩ | ⟨_, _, _, a, _, _, _, _, _, hv, _⟩ <;>
        exact ⟨a, hv⟩
    have hlen_a : (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len := hlen_sl a_sl hval_sl
    let xs : List (sc.ctx.carrier elemTy') := cast (sc.ctx.carrier_slice elemTy') a_sl
    let xs' : List (sc.ctx.carrier elemTy) := cast (congrArg List (sc.ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
    let a_arr' : sc.ctx.carrier (.array elemTy' len) := cast (sc.ctx.carrier_array elemTy' len).symm xs
    let a_arr : sc.ctx.carrier (.array elemTy len) := cast (sc.ctx.carrier_array elemTy len).symm xs'
    let env' := (env_exec.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr
    have hno_u_b : ∀ C_o ℓ_s τ_r ρ inT, h_bor.ctx = C_o.comp (.borrowMut ℓ_s .hole) →
        ∀ τ, cbCtxTargetTy? sc.env.krate C_o τ = some τ_r →
        ovsStripPatternsCore τ_r = .ref ρ inT .Mut → isUnsizedTarget sc.env inT = false := fun C_o ℓ_s τ_r ρ inT hC τ ht hr =>
      hadm.1 h_bor C_o ℓ_s τ τ_r ρ inT (by simp [hbor]) hC ht hr
    have hno_bs_b : cbNoBareSlice h_bor.ctx = true := hadm.2 h_bor (by simp [hbor])
    have hmodeB_b : ∀ u C τ_u t_u, h_bor = .anonHole u C → C ≠ .hole →
        wit₀.anonTy? u = some τ_u → wit₀.anonApp? u = some t_u → cbHasAddrHop C = true := fun u C τ_u t_u h_eq hne hτ ha =>
      hmodeB (h_eq ▸ hbor) hns_b hne hτ ha (Or.inr (Or.inr (Or.inr ⟨ℓ, .symB σ (.slice elemTy'), rfl⟩)))
    have hstep1 := cm_focus_borrowMut_step1 sc hwf_st bswf γt γf fr wit₀ hbor hnb_b hns_b rfl hupd₁
      hno_bdp hno_u_b hno_bs_b hmodeB_b hbor_mA (by simp [boxDerefPtrPlacesInVal]) $$ [Hloc Han Hpoly HanonMut Hbdp]
    · iframe Hloc Han Hpoly HanonMut Hbdp
    iapply (LUpd1Steps_mono 0 sc.env.hκ.toInstCtx γt γf) $$
      [Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hret] hstep1
    iintro ⟨%llbcLoc₁, %llbcAnon₁, %ρ, %innerTy, %⟨τ_bor, hτ_bor, hstrip_bor⟩, _,
      Hloc₁, Han₁, Hpoly₁, HanonMut₁, #Hbdp₁, Hleaf⟩
    have hres_arr_parts : ∃ (H_el : HiTyRel T GF Eff pc) (hsz_el : H_el.semInterp.resolvedTy.pointee.layout.isSized = true),
        sc.env.resolve? (.slice elemTy') = some (sliceHiTyRel H_el hsz_el) := by
      have h1 := hres_arr'; dsimp only [HiTypeEnv.resolve?] at h1; rw [resolveSymHiTyRel?_array] at h1
      cases hr : resolveSymHiTyRel? sc.env elemTy' with
      | none => rw [hr] at h1; cases h1
      | some H_el =>
        rw [hr] at h1; dsimp only at h1
        cases hl' : H_el.semInterp.resolvedTy.ty.layout? T with
        | none => rw [hl'] at h1; cases h1
        | some ls =>
          cases ls with
          | Unsized => rw [hl'] at h1; cases h1
          | Sized sz al =>
            have hsz_el : H_el.semInterp.resolvedTy.pointee.layout.isSized = true := by
              have hle := H_el.semInterp.tyWf.layout_eq; rw [hl'] at hle
              cases hpt : H_el.semInterp.resolvedTy.pointee.layout <;> simp_all [LayoutStrategy.isSized]
            refine ⟨H_el, hsz_el, ?_⟩
            dsimp only [HiTypeEnv.resolve?]; rw [resolveSymHiTyRel?_slice, hr]; dsimp only
            simp only [hsz_el, ↓reduceDIte]
    obtain ⟨H_el, hsz_el, hres_sl⟩ := hres_arr_parts
    have hvan₁ : ¬ Ω₁.containsSym σ := cm_bot_write_vanish_sym hwf hbor hupd₁ (by simp [SymVal.containsSym])
    have hno_u_l : ∀ C_o ℓ_s τ_r ρ inT, hl.ctx = C_o.comp (.borrowMut ℓ_s .hole) →
        ∀ τ, cbCtxTargetTy? sc.env.krate C_o τ = some τ_r →
        ovsStripPatternsCore τ_r = .ref ρ inT .Mut → isUnsizedTarget sc.env inT = false := fun C_o ℓ_s τ_r ρ inT hC τ ht hr =>
      hadm.1 hl C_o ℓ_s τ τ_r ρ inT (by simp [hloan]) hC ht hr
    have hno_bs_l : cbNoBareSlice hl.ctx = true := hadm.2 hl (by simp [hloan])
    let F_in := (match h_bor with | .localHole x C => (wit₀.F_loc x).atCtx C | .anonHole u C => (wit₀.F_anon u).atCtx C).atInner
    have hbot_sub := cb_endShrBorHole_write_bot_sub hbor hupd₁ (fun _ => by simp [SymVal.containsLoanShr])
    have hsub_all_sym : ∀ s, Ω₁.containsSym s → Ω.containsSym s := fun s hs => hbot_sub.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs
    have hExtract :
        ((⌜isUnsizedTarget sc.env innerTy = false⌝ ∗
            ∃ (p_in : MrPlace) (v_in_llbc : LLBCVal),
              ((wit₀.L ℓ) ↦addr p_in) ∗
              ((∃ H_b : HiTyRel T GF Eff pc, ⌜sc.env.resolve? innerTy = some H_b⌝ ∗
                  H_b.semInterp.ownPlace γt p_in v_in_llbc) ∨
               (∃ t_in : TyApp, ⌜SymTyAppCompat sc.env innerTy t_in⌝ ∗
                  (evalTyAppPreds sc.env.hκ.toInstCtx t_in).ownPlace γt p_in v_in_llbc)) ∗
              OwnValLoanFrac sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt F_in (.symB σ (.slice elemTy')) innerTy v_in_llbc) ∨
         (⌜isUnsizedTarget sc.env innerTy = true⌝ ∗
            ∃ (elemTy_s : SymTy) (I_slice : SemTyInterp T GF pc)
              (ℓ_w : LLBC.Loan) (p_wide : MrPlace) (v_slice : LLBCVal),
              ⌜ovsStripPatternsCore innerTy = .slice elemTy_s ∧
                sc.env.resolveSem? innerTy = some I_slice ∧
                I_slice.resolvedTy.pointee.layout.isSized = false⌝ ∗
              (ℓ_w ↦addr p_wide) ∗
              (⌜ℓ_w = wit₀.L ℓ⌝ ∨
                ∃ (p_thin : MrPlace) (N : Nat) (arrMiniTy : _root_.MiniRust.Ty)
                    (id : AllocId) (off : Offset),
                  (wit₀.L ℓ ↦addr p_thin) ∗
                  place_meta T p_thin arrMiniTy id off ∗
                  ⌜p_thin.ptr.metadata = none ∧
                    p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                    p_wide.aligned = p_thin.aligned ∧
                    True ∧
                    (∀ elemMiniTy, I_slice.resolvedTy.ty = .Slice elemMiniTy →
                      arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝) ∗
              I_slice.ownPlace γt p_wide v_slice ∗
              OwnValLoanFrac sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt F_in (.symB σ (.slice elemTy')) innerTy v_slice)) ⊢@{IProp GF}
        ∃ (Γ' : SymValTypedEnv T GF Eff pc) (vals_symB_base : SymValEnv sc.ctx),
          ⌜(∀ s, Ω.containsSym s → Γ'.get? s = wit₀.Γ.get? s ∧ ∀ τ₀, vals_symB_base s τ₀ = wit₀.vals_symB s τ₀) ∧
            vals_symB_base.stat = wit₀.vals_symB.stat ∧
            (∀ s, Ω'.containsSym s → Γ'.get? s = wit₀.Γ.get? s ∧ ∀ τ₀, vals_symB_base s τ₀ = wit₀.vals_symB s τ₀) ∧
            (∀ s, (s = σ → False) → (∀ e, wit₀.Γ_symB.get? σ = some e → ∀ τ_b, e.valSym ≠ .sym s τ_b) → Γ'.get? s = wit₀.Γ.get? s) ∧
            SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
              Ω' Γ' wit₀.Γ_symB wit₀.S wit₀.L env'
              ((vals_symB_base.syncAndInsert env_exec.vals σ (.array elemTy' len) a_arr').insert σ (.array elemTy len) a_arr)
              wit₀.extShrLoans ∧
            SymBLeafCoherent sc.env sc.ctx sc.bridge Ω' Γ' wit₀.Γ_symB
              ((vals_symB_base.syncAndInsert env_exec.vals σ (.array elemTy' len) a_arr').insert σ (.array elemTy len) a_arr)
              env' ∧
            (∀ e ∈ wit₀.ledger.entries,
              (∀ s, e.snap.containsSym s = true → Γ'.get? s = wit₀.Γ.get? s) ∧
              (∀ σ₀ entry, e.snap.containsSymB σ₀ = true → wit₀.Γ_symB.get? σ₀ = some entry →
                (∀ s, (entry.valSym.containsSym s = true ∨ entry.inner.containsPlainSym s = true) → Γ'.get? s = wit₀.Γ.get? s))) ∧
            (∀ A ∈ Ω'.abs, ∀ e ∈ A.entries, ∀ s, e.containsSym s = true → Γ'.get? s = wit₀.Γ.get? s) ∧
            (∀ A ∈ Ω'.abs, ∀ e ∈ A.entries, ∀ σ₀ entry, ovsAbsEntryContainsSymB e σ₀ = true →
              wit₀.Γ_symB_free.get? σ₀ = some entry →
              (∀ s, (entry.valSym.containsSym s = true ∨ entry.inner.containsPlainSym s = true) → Γ'.get? s = wit₀.Γ.get? s))⌝ ∗
          (∀ (t'_l : TyApp) (p'_l : MrPlace) (τ_sub_l : SymTy),
            ⌜SymTyAppCompat sc.env τ_sub_l t'_l ∧ (SymTy.array elemTy len).eqUpToErasedRegions τ_sub_l = true⌝ -∗
            (wit₀.L ℓ ↦addr p'_l) -∗
            ∃ v_out_llbc : LLBCVal,
              (evalTyAppPreds sc.env.hκ.toInstCtx t'_l).ownPlace γt p'_l v_out_llbc ∗
              OwnValLoanFrac sc.env wit₀.L Γ' wit₀.Γ_symB wit₀.S γt F_in (.symB σ (.slice elemTy')) τ_sub_l v_out_llbc) := by
      iintro Hlf
      have hsub_disj := cm_endMutLoanLocal_sym_disj hwf hbor hupd₁ hloan_mid hupd₂ (by simp [SymVal.containsSym])
      have hsym_back' : ∀ s, Ω'.containsSym s → Ω.containsSym s := fun s hs => by
        rcases hsub_disj.2.2.1 s ((mem_allSyms_iff_containsSym Ω' s).mpr hs) with hv | ⟨_, hs0⟩
        · simp [SymVal.containsSym] at hv; exact hv ▸ cm_symStateContainsEnvSymBTy_containsSym hhas
        · exact (mem_allSyms_iff_containsSym Ω s).mp hs0
      have hsn_σ_old : ∀ (t₁ : SymReadTarget) ℓ' sn₁, t₁.isHoleTarget = true → t₁.read? Ω = some (.loanShr ℓ' sn₁) →
          sn₁.containsSym σ = false :=
        cm_write_loanShr_read?_not_containsSym hvan₁ hbor hupd₁ hns_b (fun _ => by simp [SymVal.containsLoanShr])
      icases Hlf with ⟨%huns_f, %p_in, %v_in_llbc, #Haddr_in, Hpl_b, Hfr_in⟩ |
          ⟨%huns_t, %elemTy_s, %I_slice, %ℓ_w, %p_wide, %v_slice, %⟨hs_el, hsem, _⟩, #Ha_w, Hdisj, Hpl_sl, Hfr_in⟩
      · -- Sized `innerTy` (`ty.eqUpToErasedRegions innerTy = true`)
        have hty_eq_in : (SymTy.array elemTy len).eqUpToErasedRegions innerTy = true := by
          rcases hbor_ty τ_bor ρ innerTy hτ_bor hstrip_bor with h1 | ⟨_, _, _, _, hslice_in, _⟩
          · exact h1
          · exfalso; have h2 := cm_isUnsizedTarget_of_strip_slice sc bswf hslice_in; rw [huns_f] at h2; cases h2
        icases (OwnValLoanFrac_symB_iff sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt
            F_in σ (.slice elemTy') innerTy v_in_llbc).1 $$ Hfr_in with ⟨%e, %hg_e, Hcore, Hinner⟩
        have htriv : ∀ s, (s = σ → False) → (∀ e', wit₀.Γ_symB.get? σ = some e' → ∀ τ_b, e'.valSym ≠ .sym s τ_b) →
            wit₀.Γ.get? s = wit₀.Γ.get? s := fun _ _ _ => rfl
        have ⟨hcoh', hsb'⟩ := cs_unsize_symBCoherence_upd sc hwf hcoh hsbLeaf hevac hloan hbor hns_l hns_b hupd₁ hupd₂ heq_el
          a_sl hval_sl hlen_a (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
          (fun σ₀ e₀ _ _ hg₀ =>
            ⟨fun s τ₀ hs => ⟨rfl, rfl, fun heq => by subst heq; have := cm_containsSym_of_symValContainsSymTy hs; rw [(hevac σ₀ e₀ hg₀).1] at this; cases this⟩,
             fun s τ₀ hs => ⟨rfl, rfl, fun heq => by subst heq; exact (hevac σ₀ e₀ hg₀).2 τ₀ hs⟩,
             fun hev => hev, id⟩)
          (fun e' hg' => ⟨fun s τ₀ hs => hcoh.symBPlainSymCoherent σ e' s τ₀ (cm_symStateContainsEnvSymBTy_containsSym hhas) hg' (Or.inl hs),
            fun s τ₀ hs => hcoh.symBPlainSymCoherent σ e' s τ₀ (cm_symStateContainsEnvSymBTy_containsSym hhas) hg' (Or.inr hs),
            fun _ hev => hev, id⟩)
        iexists wit₀.Γ, wit₀.vals_symB
        isplitr
        · ipureintro; exact ⟨fun _ _ => ⟨rfl, fun _ => rfl⟩, rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩, htriv, hcoh', hsb',
            fun _ _ => ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
        iintro %t'_l %p'_l %τ_sub_l %⟨hcomp'_l, heq_sub⟩ #Haddr_l
        ihave %hp_eq := loanAddrTok_agree_wand $$ Haddr_in Haddr_l; subst hp_eq
        have heq_in_l : innerTy.eqUpToErasedRegions τ_sub_l = true := by
          simp only [SymTy.eqUpToErasedRegions, beq_iff_eq] at hty_eq_in heq_sub ⊢; exact hty_eq_in.symm.trans heq_sub
        iexists v_in_llbc
        isplitl [Hpl_b]
        · icases Hpl_b with ⟨%H_b, %hres_b, Hpl_hi⟩ | ⟨%t_in, %hc_in, Hpl_t⟩
          · have hres_l : sc.env.resolve? τ_sub_l = some H_b := by rw [← hwf_st.hiBridge.eraseRes heq_in_l]; exact hres_b
            exact (hcomp'_l.ownPlace_to_hiSem hwf_st.hiPolyCoh hres_l γt p_in v_in_llbc).2 $$ Hpl_hi
          · exact bswf.ownPlace_eqUpToErasedRegions hc_in hcomp'_l heq_in_l γt p_in v_in_llbc $$ Hpl_t
        · have Hfr_s : OwnValLoanFrac sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt F_in (.symB σ (.slice elemTy')) innerTy v_in_llbc :=
            (OwnValLoanFrac_symB_iff sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt F_in σ (.slice elemTy') innerTy v_in_llbc).2 $$
              ⟨%e, %hg_e, Hcore, Hinner⟩
          exact OwnValLoanFrac_eqUpToErasedRegions sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt
            hwf_st.hiBridge.eraseRes bswf.sliceCoh.eraseSem F_in (.symB σ (.slice elemTy')) innerTy τ_sub_l v_in_llbc heq_in_l $$ Hfr_s
      · -- Unsized `innerTy`: `ovsStripPatternsCore innerTy = .slice elemTy_s`
        have heq_in_sl : (SymTy.slice elemTy').eqUpToErasedRegions (.slice elemTy_s) = true := by
          rcases hbor_ty τ_bor ρ innerTy hτ_bor hstrip_bor with h1 | ⟨_, el'₀, _, h_arr_eq, hsi, heq_el₀⟩
          · exact False.elim (cm_eqUpToErasedRegions_strip_slice_contra hs_el h1)
          · injection h_arr_eq with rfl _; rw [hs_el] at hsi; injection hsi with rfl
            simp only [SymTy.eqUpToErasedRegions, SymTy.eraseAllRegions, SymTy.substRegion, beq_iff_eq] at heq_el heq_el₀ ⊢
            exact congrArg SymTy.slice (heq_el.trans heq_el₀.symm)
        have hres_sl_s : sc.env.resolve? (.slice elemTy_s) = some (sliceHiTyRel H_el hsz_el) := by
          rw [← hwf_st.hiBridge.eraseRes heq_in_sl]; exact hres_sl
        have hres_in : sc.env.resolve? innerTy = some (sliceHiTyRel H_el hsz_el) := by
          rw [← cm_strip_resolve? sc.env innerTy, hs_el]; exact hres_sl_s
        icases (bswf.slice_ownPlace_metadata_some hsem γt p_wide v_slice) $$ Hpl_sl with
          ⟨%⟨vs, rfl, hmeta_w⟩, Hpl_sl⟩
        ihave %hlen_vs := (hsl_len_match elemTy len τ_bor ρ innerTy I_slice p_wide vs rfl hτ_bor hstrip_bor hsem).1 $$ Hpl_sl
        icases Hdisj with %hlw | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ha_t, #Hpm, %⟨hmeta_t, hwiden, hal_t, _, harr_ty⟩⟩
        · subst hlw; ihave %hnone := (hmeta_arr elemTy len p_wide rfl) $$ Ha_w; rw [hmeta_w] at hnone; cases hnone
        · have hN_eq : N = len := by
            have hm1 : p_wide.ptr.metadata = some (.ElementCount (Int.ofNat N)) := by rw [hwiden]; simp [ThinPointer.widen]
            rw [hmeta_w] at hm1
            exact (Int.ofNat.inj (_root_.MiniRust.PointerMeta.ElementCount.inj (Option.some.inj hm1))).symm.trans hlen_vs
          subst hN_eq
          have heq_el_s : elemTy_s.eqUpToErasedRegions elemTy = true := by
            rcases hbor_ty τ_bor ρ innerTy hτ_bor hstrip_bor with h1 | ⟨_, el'₀, _, h_arr_eq, hsi, heq_el₀⟩
            · exact False.elim (cm_eqUpToErasedRegions_strip_slice_contra hs_el h1)
            · injection h_arr_eq with rfl _; rw [hs_el] at hsi; injection hsi with rfl; exact heq_el₀
          icases (OwnValLoanFrac_symB_iff sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt
              F_in σ (.slice elemTy') innerTy (.slice vs)).1 $$ Hfr_in with ⟨%e, %hg_e, Hcore, Hinner⟩
          cases hv_e : e.valSym with
          | sym σ_e τ_b =>
            rw [hv_e] at Hcore
            have hcore_eq : ownValLoanFracCore sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt false e.fracMap (.sym σ_e τ_b) innerTy (.slice vs) =
                iprop(∃ a : (sliceHiTyRel H_el hsz_el).HiTy, ⌜wit₀.Γ.Binds σ_e (sliceHiTyRel H_el hsz_el) a⌝ ∗ (sliceHiTyRel H_el hsz_el).ownRel γt a (.slice vs)) := by
              rw [ownValLoanFracCore.eq_def]; simp [hres_in]
            rw [hcore_eq] at Hcore
            icases Hcore with ⟨%xs_hi, %hb_e, Hown_e⟩
            ihave %hlen_xshi := ovs_sliceOwnRel_length_eq H_el γt xs_hi vs $$ Hown_e
            have hlen_xs : xs_hi.length = len := hlen_xshi.trans hlen_vs
            have ⟨hnot_Ω_e, he_orig_eq, hno_in_σe, hother_e⟩ := hsb_σe e σ_e τ_b rfl hg_e hv_e
            have ⟨el_b, hτb_eq, heq_elb⟩ : ∃ el_b : SymTy, τ_b = .slice el_b ∧ el_b.eqUpToErasedRegions elemTy' = true := by
              rcases hcoh.symBCoherent σ (.slice elemTy') hhas with
                ⟨e₀, _, _, hg₀, hor₀, _, hev₀⟩ | ⟨_, _, e₀, _, _, _, _, heq_o, hg₀, _⟩
              · rw [hg_e] at hg₀; cases hg₀; rw [hor₀, hv_e] at hev₀
                cases hev₀ with
                | sym _ heqTy _ =>
                  rw [eqUpToErasedRegions_iff, EqUpToRegions] at heqTy
                  cases τ_b with
                  | slice el_b =>
                    simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.slice.injEq] at heqTy
                    exact ⟨el_b, rfl, (eqUpToErasedRegions_iff _ _).mpr heqTy⟩
                  | _ => simp [SymTy.eraseAllRegions, SymTy.substRegion] at heqTy
              · rw [hg_e] at hg₀; cases hg₀; rw [he_orig_eq] at heq_o
                rw [eqUpToErasedRegions_iff, EqUpToRegions] at heq_o
                simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq_o
            subst hτb_eq
            have heq_elb_sym : (SymTy.slice elemTy').eqUpToErasedRegions (.slice el_b) = true :=
              (eqUpToErasedRegions_iff _ _).mpr ((eqUpToErasedRegions_iff _ _).mp heq_elb).symm
            have hres_sl_b : sc.env.resolve? (.slice el_b) = some (sliceHiTyRel H_el hsz_el) := by
              rw [← hwf_st.hiBridge.eraseRes heq_elb_sym]; exact hres_sl
            have heq_arr_b : (SymTy.array el_b len).eqUpToErasedRegions (.array elemTy len) = true := by
              simp only [SymTy.eqUpToErasedRegions, SymTy.eraseAllRegions, SymTy.substRegion, beq_iff_eq] at heq_elb heq_el ⊢
              exact ⟨heq_elb.trans heq_el, rfl⟩
            have hres_arr_b : sc.env.resolve? (.array el_b len) = some H_arr := by
              rw [hwf_st.hiBridge.eraseRes heq_arr_b]; exact hres_arr
            have hsb_plain : SymBindingCoherent sc.env sc.ctx sc.bridge wit₀.Γ wit₀.vals_symB σ_e (.slice el_b) :=
              hcoh.symBPlainSymCoherent σ e σ_e (.slice el_b) (cm_symStateContainsEnvSymBTy_containsSym hhas) hg_e (Or.inl (by rw [hv_e]; exact .sym))
            have ⟨a_sl_eb, hval_sl_eb, hbr_e⟩ : ∃ a_sl_eb : sc.ctx.carrier (.slice el_b),
                wit₀.vals_symB σ_e (.slice el_b) = some a_sl_eb ∧
                sc.bridge.rel (.slice el_b) (sliceHiTyRel H_el hsz_el) hres_sl_b a_sl_eb xs_hi := by
              rcases hsb_plain with ⟨H₀, hr₀, _, a_l0, hb₀, hv₀, hbr₀⟩ | ⟨_, _, H₀, hr₀, _, _, _, _, hb₀, _, _, _, _, _⟩
              · rw [hres_sl_b] at hr₀; cases hr₀; cases SymValTypedEnv.Binds.inj hb₀ hb_e; exact ⟨a_l0, hv₀, hbr₀⟩
              · exfalso; obtain ⟨b1, hg1, hH1, _⟩ := hb₀; obtain ⟨b2, hg2, hH2, _⟩ := hb_e
                rw [hg1] at hg2; cases hg2
                have h1 := cm_arrayHiTyRel_isSized_local hr₀; rw [← hH1, hH2] at h1; cases h1
            have hlen_a_eb : (cast (sc.ctx.carrier_slice el_b) a_sl_eb).length = len := by
              have hfa := (sc.bridge.rel_slice el_b H_el hsz_el _ hres_sl_b a_sl_eb xs_hi).mp hbr_e
              exact hfa.length_eq.trans hlen_xs
            let xs_e := cast (sc.ctx.carrier_slice el_b) a_sl_eb
            let a_arr_eb : sc.ctx.carrier (.array el_b len) := cast (sc.ctx.carrier_array el_b len).symm xs_e
            obtain ⟨a_arr_hi, hbr_arr', hown_eq⟩ := bswf.arraySliceBridgeRel el_b len H_el hsz_el H_arr
              hres_sl_b hres_arr_b a_sl_eb a_arr_eb xs_hi hlen_xs hlen_a_eb (by simp [a_arr_eb, xs_e]) hbr_e
            let Γ' := wit₀.Γ.insert σ_e H_arr a_arr_hi
            let vals_symB_base := wit₀.vals_symB.insert σ_e (.array el_b len) a_arr_eb
            have hnot_Ω'_e : ¬ Ω'.containsSym σ_e := fun hc => hnot_Ω_e (hsym_back' σ_e hc)
            have hΩ_ne_e : ∀ s, Ω.containsSym s → s ≠ σ_e := fun s hs heq => hnot_Ω_e (heq ▸ hs)
            have hΩ'_ne_e : ∀ s, Ω'.containsSym s → s ≠ σ_e := fun s hs heq => hnot_Ω'_e (heq ▸ hs)
            have hvalsB_ne_e : ∀ s τ₀, s ≠ σ_e → vals_symB_base s τ₀ = wit₀.vals_symB s τ₀ := fun s τ₀ hne => by
              dsimp only [vals_symB_base]; exact SymValEnv.insert_ne _ _ _ _ (Or.inl hne)
            have hΓ'_ne_e : ∀ s, s ≠ σ_e → Γ'.get? s = wit₀.Γ.get? s := fun s hne =>
              SymValTypedEnv.get?_insert_ne wit₀.Γ hne H_arr a_arr_hi
            have hsn_e : ∀ (t₁ : SymReadTarget) ℓ' sn₁, t₁.isHoleTarget = true →
                t₁.read? (Ω.withGhostStaticLoans wit₀.extShrLoans) = some (.loanShr ℓ' sn₁) →
                sn₁.containsSym σ_e = false := fun t₁ ℓ' sn₁ ht₁ hr₁ =>
              cm_readTarget_loanShr_not_containsSym hnot_Ω_e t₁ ℓ' sn₁ ht₁
                ((SymState.withGhostStaticLoans_readTarget_read? Ω wit₀.extShrLoans ht₁).symm.trans hr₁)
            have hbo_e : ∀ σ₀ e₀, σ₀ ≠ σ → Ω'.containsSymB σ₀ → wit₀.Γ_symB.get? σ₀ = some e₀ →
                (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym → Γ'.get? s = wit₀.Γ.get? s ∧ vals_symB_base s τ₀ = wit₀.vals_symB s τ₀ ∧ s ≠ σ) ∧
                (∀ s τ₀, e₀.inner.ContainsPlainSymTy s τ₀ → Γ'.get? s = wit₀.Γ.get? s ∧ vals_symB_base s τ₀ = wit₀.vals_symB s τ₀ ∧ s ≠ σ) ∧
                (∀ {τ a}, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit₀.extShrLoans) wit₀.vals_symB e₀.valSym τ a →
                  EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit₀.extShrLoans) vals_symB_base e₀.valSym τ a) ∧
                (SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit₀.extShrLoans) wit₀.vals_symB e₀.inner e₀.valSym e₀.origTy →
                  SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit₀.extShrLoans) vals_symB_base e₀.inner e₀.valSym e₀.origTy) := by
              intro σ₀ e₀ hne hΩ₀ hg₀
              have hΩsb₀ : Ω.containsSymB σ₀ := hsub_disj.2.1 σ₀ hΩ₀
              have ⟨hno_val, hno_in⟩ := hother_e σ₀ e₀ hne hΩsb₀ hg₀
              refine ⟨fun s τ₀ hs => ⟨hΓ'_ne_e s (fun heq => by subst heq; rw [cm_containsSym_of_symValContainsSymTy hs] at hno_val; cases hno_val),
                  hvalsB_ne_e s τ₀ (fun heq => by subst heq; rw [cm_containsSym_of_symValContainsSymTy hs] at hno_val; cases hno_val),
                  fun heq => by subst heq; rw [cm_containsSym_of_symValContainsSymTy hs] at (hevac σ₀ e₀ hg₀).1; cases (hevac σ₀ e₀ hg₀).1⟩,
                fun s τ₀ hs => ⟨hΓ'_ne_e s (fun heq => by subst heq; rw [hs.containsPlainSym] at hno_in; cases hno_in),
                  hvalsB_ne_e s τ₀ (fun heq => by subst heq; rw [hs.containsPlainSym] at hno_in; cases hno_in),
                  fun heq => by subst heq; exact (hevac σ₀ e₀ hg₀).2 τ₀ hs⟩,
                fun hev => cm_evalSymVal_hole_write_vals rfl hvalsB_ne_e rfl hsn_e hsn_e
                  (fun _ t₁ _ hf _ hr => ⟨t₁, hf, ‹_›, hr⟩) hno_val hev,
                fun hc_in => cm_symBInner_congr_hole_write (fun hv_c hev => cm_evalSymVal_hole_write_vals rfl hvalsB_ne_e rfl
                  hsn_e hsn_e (fun _ t₁ _ hf _ hr => ⟨t₁, hf, ‹_›, hr⟩) hv_c hev)
                  e₀.inner e₀.valSym e₀.origTy hc_in (fun τ₀ ht => by rw [ht.containsPlainSym] at hno_in; cases hno_in)⟩
            have hsig_e : ∀ e', wit₀.Γ_symB.get? σ = some e' →
                (∀ s τ₀, symValContainsSymTy s τ₀ e'.valSym → SymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB_base s τ₀) ∧
                (∀ s τ₀, e'.inner.ContainsPlainSymTy s τ₀ → SymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB_base s τ₀) ∧
                (∀ a_e, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit₀.extShrLoans) wit₀.vals_symB e'.valSym e'.origTy a_e →
                  EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit₀.extShrLoans) vals_symB_base e'.valSym e'.origTy a_e) ∧
                (SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit₀.extShrLoans) wit₀.vals_symB e'.inner e'.valSym e'.origTy →
                  SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit₀.extShrLoans) vals_symB_base e'.inner e'.valSym e'.origTy) := by
              intro e' hg'; rw [hg_e] at hg'; cases hg'; rw [hv_e]
              refine ⟨fun s τ₀ hs => ?_, fun s τ₀ hs => ?_, fun a_e hev => ?_, fun hc_in => ?_⟩
              · cases hs
                exact Or.inr ⟨el_b, len, H_arr, hres_arr_b, a_arr_hi, a_sl_eb, a_arr_eb, rfl,
                  SymValTypedEnv.binds_insert_self wit₀.Γ σ_e H_arr a_arr_hi,
                  (SymValEnv.insert_ne _ _ _ _ (Or.inr (by intro h; cases h))).trans hval_sl_eb,
                  SymValEnv.insert_self _ _ _ _, hlen_a_eb, by simp [a_arr_eb, xs_e], hbr_arr'⟩
              · have hne_s : s ≠ σ_e := fun heq => hno_in_σe τ₀ (heq ▸ hs)
                rcases hcoh.symBPlainSymCoherent σ e s τ₀ (cm_symStateContainsEnvSymBTy_containsSym hhas) hg_e (Or.inr hs) with
                  ⟨H₀, hr₀, ah₀, al₀, hb₀, hv₀, hbr₀⟩ | ⟨el₀, l₀, H₀, hr₀, ah₀, asl₀, aar₀, rfl, hb₀, hsl₀, har₀, hl₀, hca₀, hbr₀⟩
                · exact Or.inl ⟨H₀, hr₀, ah₀, al₀, by simpa [SymValTypedEnv.Binds, hΓ'_ne_e s hne_s] using hb₀,
                    (hvalsB_ne_e s τ₀ hne_s).trans hv₀, hbr₀⟩
                · exact Or.inr ⟨el₀, l₀, H₀, hr₀, ah₀, asl₀, aar₀, rfl, by simpa [SymValTypedEnv.Binds, hΓ'_ne_e s hne_s] using hb₀,
                    (hvalsB_ne_e s (.slice el₀) hne_s).trans hsl₀, (hvalsB_ne_e s (.array el₀ l₀) hne_s).trans har₀, hl₀, hca₀, hbr₀⟩
              · rw [he_orig_eq] at hev ⊢
                cases hev with
                | sym hget_0 heqTy_0 heq_0 =>
                  exact .sym ((SymValEnv.insert_ne _ _ _ _ (Or.inr (by intro h; cases h))).trans hget_0) heqTy_0 heq_0
              · rw [he_orig_eq]
                cases e.inner <;> rw [SymBInnerCoherent.eq_def] <;> simp [ovsStripPatternsCore]
            have ⟨hcoh', hsb'⟩ := cs_unsize_symBCoherence_upd sc hwf hcoh hsbLeaf hevac hloan hbor hns_l hns_b hupd₁ hupd₂ heq_el
              a_sl hval_sl hlen_a
              (fun s hs => hΓ'_ne_e s (hΩ_ne_e s (hsym_back' s hs)))
              (fun s τ₀ hs => hvalsB_ne_e s τ₀ (hΩ_ne_e s (hsym_back' s hs)))
              rfl hbo_e hsig_e
            iexists Γ', vals_symB_base
            isplitr
            · ipureintro; refine ⟨fun s hs => ⟨hΓ'_ne_e s (hΩ_ne_e s hs), fun τ₀ => hvalsB_ne_e s τ₀ (hΩ_ne_e s hs)⟩, rfl,
                fun s hs => ⟨hΓ'_ne_e s (hΩ'_ne_e s hs), fun τ₀ => hvalsB_ne_e s τ₀ (hΩ'_ne_e s hs)⟩,
                fun s _ hne => hΓ'_ne_e s (fun heq => hne e hg_e (.slice el_b) (by rw [hv_e, heq])), hcoh', hsb',
                fun e₀ he₀ => ⟨fun s hs => hΓ'_ne_e s (fun heq => by
                  obtain ⟨h₀, hr₀⟩ := e₀.hosted; subst heq
                  have := cm_readTarget_loanShr_not_containsSym hnot_Ω_e (.symHole h₀) e₀.ℓ_root e₀.snap rfl hr₀
                  rw [this] at hs; cases hs),
                  fun σ₀ entry hs_sb hg₀ s hs => by
                    by_cases hσ₀ : σ₀ = σ
                    · subst hσ₀
                      exfalso; obtain ⟨h₀, hr₀⟩ := e₀.hosted
                      have hcs := os_val_containsSym_of_containsSymB e₀.snap hs_sb
                      have hcf := hsn_σ_old (.symHole h₀) e₀.ℓ_root e₀.snap rfl hr₀
                      rw [hcs] at hcf; cases hcf
                    · obtain ⟨h₀, hr₀⟩ := e₀.hosted
                      have hΩsb₀ : Ω.containsSymB σ₀ := match h₀ with
                        | .localHole x_0 C_0 => by
                          simp only [SymHole.read?] at hr₀; cases hx : Ω.getLocal? x_0 <;> simp [hx] at hr₀
                          rename_i sl; cases sl <;> simp at hr₀; rw [SymValCtx.extract?_eq_some_iff] at hr₀
                          exact Or.inl ⟨x_0, _, hx, by rw [hr₀, containsSymB_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSymB] using hs_sb))⟩
                        | .anonHole u_0 C_0 => by
                          simp only [SymHole.read?] at hr₀; cases hu : Ω.getAnon? u_0 <;> simp [hu] at hr₀
                          rw [SymValCtx.extract?_eq_some_iff] at hr₀
                          exact Or.inr (Or.inl ⟨u_0, _, hu, by rw [hr₀, containsSymB_plug]; exact Bool.or_eq_true.mpr (Or.inr (by simpa [SymVal.containsSymB] using hs_sb))⟩)
                      have ⟨hno_val, hno_in⟩ := hother_e σ₀ entry hσ₀ hΩsb₀ hg₀
                      exact hΓ'_ne_e s (fun heq => by
                        subst heq; rcases hs with hv | hi
                        · rw [hv] at hno_val; cases hno_val
                        · rw [hi] at hno_in; cases hno_in)⟩,
                fun A hA e₀ he₀ s hs => hΓ'_ne_e s (fun heq => hnot_Ω'_e (heq ▸ Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e₀, he₀, hs⟩⟩))),
                fun A hA e₀ he₀ σ₀ entry hs_sb hg₀ s hs => by
                  have hΩsb₀ : Ω.containsSymB σ₀ := Or.inr (Or.inr ⟨A, hbot_sub.1 ▸ hA, List.any_eq_true.mpr ⟨e₀, he₀, by
                    cases e₀ <;> simp [ovsAbsEntryContainsSymB, AbsProjEntry.containsSymB] at hs_sb ⊢ <;> exact hs_sb⟩⟩)
                  by_cases hσ₀ : σ₀ = σ
                  · subst hσ₀; exfalso; apply hvan₁
                    have hmem : σ₀ ∈ Ω₁.allSyms := os_containsSymB_implies_mem_allSyms
                      (Or.inr (Or.inr ⟨A, hbot_sub.1 ▸ hA, e₀, he₀, hs_sb⟩))
                    exact (mem_allSyms_iff_containsSym Ω₁ σ₀).mp hmem
                  · have hg₀' : wit₀.Γ_symB.get? σ₀ = some entry := by
                      rcases hsymBF with ⟨hsub_nil, _, hall⟩
                      rw [← (hall σ₀).1 (fun _ hm => by rw [hsub_nil] at hm; cases hm)]; exact hg₀
                    have ⟨hno_val, hno_in⟩ := hother_e σ₀ entry hσ₀ hΩsb₀ hg₀'
                    exact hΓ'_ne_e s (fun heq => by
                      subst heq; rcases hs with hv | hi
                      · rw [hv] at hno_val; cases hno_val
                      · rw [hi] at hno_in; cases hno_in)⟩
            iintro %t'_l %p'_l %τ_sub_l %⟨hcomp'_l, heq_sub⟩ #Haddr_l
            ihave %hp_eq := loanAddrTok_agree_wand $$ Ha_t Haddr_l; subst hp_eq
            have hc_arr : SymTyAppCompat sc.env (.array elemTy len) t'_l :=
              hcomp'_l.of_eqUpToErasedRegions (by simpa [SymTy.eqUpToErasedRegions] using heq_sub.symm)
            have hres_l : sc.env.resolve? τ_sub_l = some H_arr := by
              rw [← hwf_st.hiBridge.eraseRes heq_sub]; exact hres_arr
            iexists .array vs
            isplitl [Hpl_sl]
            · exact bswf.slice_to_array_ownPlace γt vs hsem heq_el_s hc_arr hmeta_t hwiden hal_t harr_ty $$ Hpm Hpl_sl
            · have Hcore_arr : ownValLoanFracCore sc.env wit₀.L Γ' wit₀.Γ_symB wit₀.S γt false e.fracMap (.sym σ_e (.slice el_b)) (.array elemTy len) (.array vs) := by
                rw [ownValLoanFracCore.eq_def]; simp [hres_arr]
                iexists a_arr_hi; isplitr; · ipureintro; exact SymValTypedEnv.binds_insert_self wit₀.Γ σ_e H_arr a_arr_hi
                exact (hown_eq γt vs).mpr $$ Hown_e
              have Hcore_sub : ownValLoanFracCore sc.env wit₀.L Γ' wit₀.Γ_symB wit₀.S γt false e.fracMap (.sym σ_e (.slice el_b)) τ_sub_l (.array vs) :=
                ownValLoanFracCore_eqUpToErasedRegions sc.env wit₀.L Γ' wit₀.Γ_symB wit₀.S γt
                  hwf_st.hiBridge.eraseRes bswf.sliceCoh.eraseSem false e.fracMap (.sym σ_e (.slice el_b)) (.array elemTy len) τ_sub_l (.array vs) heq_sub $$ Hcore_arr
              rw [← hv_e] at Hcore_sub
              have Hinner' : OwnSymBInner sc.env wit₀.L Γ' wit₀.Γ_symB wit₀.S γt e.inner e.valSym e.origTy := by
                have h_emp : OwnSymBInner sc.env wit₀.L Γ' wit₀.Γ_symB wit₀.S γt e.inner e.valSym e.origTy = iprop(emp) ∧
                    OwnSymBInner sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt e.inner e.valSym e.origTy = iprop(emp) := by
                  cases e.inner <;> unfold OwnSymBInner <;> simp only [ownSymBInnerCore.eq_def, hv_e, he_orig_eq, ovsStripPatternsCore] <;> exact ⟨rfl, rfl⟩
                rw [h_emp.1]; rw [h_emp.2] at Hinner; exact Hinner
              iapply (OwnValLoanFrac_symB_iff sc.env wit₀.L Γ' wit₀.Γ_symB wit₀.S γt F_in σ (.slice elemTy') τ_sub_l (.array vs)).2
              iexists e; isplitr; · ipureintro; exact hg_e
              iframe Hcore_sub Hinner'
          | _ =>
            have hnsym : ∀ σ₀ τ₀, e.valSym ≠ .sym σ₀ τ₀ := fun σ₀ τ₀ heq => by rw [hv_e] at heq; cases heq
            have ⟨hcoh', hsb'⟩ := cs_unsize_symBCoherence_upd sc hwf hcoh hsbLeaf hevac hloan hbor hns_l hns_b hupd₁ hupd₂ heq_el
              a_sl hval_sl hlen_a (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
              (fun σ₀ e₀ _ _ hg₀ =>
                ⟨fun s τ₀ hs => ⟨rfl, rfl, fun heq => by subst heq; have := cm_containsSym_of_symValContainsSymTy hs; rw [(hevac σ₀ e₀ hg₀).1] at this; cases this⟩,
                 fun s τ₀ hs => ⟨rfl, rfl, fun heq => by subst heq; exact (hevac σ₀ e₀ hg₀).2 τ₀ hs⟩,
                 fun hev => hev, id⟩)
              (fun e' hg' => ⟨fun s τ₀ hs => hcoh.symBPlainSymCoherent σ e' s τ₀ (cm_symStateContainsEnvSymBTy_containsSym hhas) hg' (Or.inl hs),
                fun s τ₀ hs => hcoh.symBPlainSymCoherent σ e' s τ₀ (cm_symStateContainsEnvSymBTy_containsSym hhas) hg' (Or.inr hs),
                fun _ hev => hev, id⟩)
            iexists wit₀.Γ, wit₀.vals_symB
            isplitr
            · ipureintro; exact ⟨fun _ _ => ⟨rfl, fun _ => rfl⟩, rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩,
                fun _ _ _ => rfl, hcoh', hsb', fun _ _ => ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩,
                fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
            iintro %t'_l %p'_l %τ_sub_l %⟨hcomp'_l, heq_sub⟩ #Haddr_l
            ihave %hp_eq := loanAddrTok_agree_wand $$ Ha_t Haddr_l; subst hp_eq
            have hc_arr : SymTyAppCompat sc.env (.array elemTy len) t'_l :=
              hcomp'_l.of_eqUpToErasedRegions (by simpa [SymTy.eqUpToErasedRegions] using heq_sub.symm)
            have heq_s_sl : (SymTy.slice elemTy_s).eqUpToErasedRegions (.slice elemTy') = true :=
              (eqUpToErasedRegions_iff _ _).mpr ((eqUpToErasedRegions_iff _ _).mp heq_in_sl).symm
            ihave Hcore_sl := cm_peel_core_slice_nonSym sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt e.fracMap
              hwf_st.hiBridge.eraseRes bswf.sliceCoh.eraseSem hnsym elemTy_s elemTy' vs heq_s_sl innerTy hs_el $$ Hcore
            have Hcore_arr : ownValLoanFracCore sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt false e.fracMap e.valSym (.array elemTy len) (.array vs) :=
              cs_ownValLoanFrac_slice_to_array sc hwf_st bswf heq_el hlen_vs
                (fun _ => ⟨H_arr, hres_arr⟩) (fun h => absurd h (hnsym _ _)) (fun _ _ _ => rfl) $$ Hcore_sl
            have Hcore_sub : ownValLoanFracCore sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt false e.fracMap e.valSym τ_sub_l (.array vs) :=
              ownValLoanFracCore_eqUpToErasedRegions sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt
                hwf_st.hiBridge.eraseRes bswf.sliceCoh.eraseSem false e.fracMap e.valSym (.array elemTy len) τ_sub_l (.array vs) heq_sub $$ Hcore_arr
            iexists .array vs
            isplitl [Hpl_sl]
            · exact bswf.slice_to_array_ownPlace γt vs hsem heq_el_s hc_arr hmeta_t hwiden hal_t harr_ty $$ Hpm Hpl_sl
            · iapply (OwnValLoanFrac_symB_iff sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt F_in σ (.slice elemTy') τ_sub_l (.array vs)).2
              iexists e; isplitr; · ipureintro; exact hg_e
              iframe Hcore_sub Hinner
    icases hExtract $$ Hleaf with ⟨%Γ', %vals_symB_base, %⟨hΩ_eq, hst_eq, hΩ'_eq, _, hcoh', hsbLeaf', hΓ_snap, hΓ_abs, hΓ_symB_abs⟩, Hmake_l⟩
    let vals_symB' := (vals_symB_base.syncAndInsert env_exec.vals σ (.array elemTy' len) a_arr').insert σ (.array elemTy len) a_arr
    have hvals_ne : ∀ s τ₀, s ≠ σ → env'.vals s τ₀ = env_exec.vals s τ₀ := fun s τ₀ hne => by
      dsimp only [env', SymExecEnv.insertVal]
      rw [SymValEnv.insert_ne _ _ _ _ (Or.inl hne), SymValEnv.insert_ne _ _ _ _ (Or.inl hne)]
    have hvalsB_ne : ∀ s τ₀, s ≠ σ → vals_symB' s τ₀ = vals_symB_base s τ₀ := fun s τ₀ hne => by
      dsimp only [vals_symB']
      rw [SymValEnv.insert_ne _ _ _ _ (Or.inl hne)]
      change (({ vals_symB_base with sym := fun s' τ' => if s' == σ then env_exec.vals s' τ' else vals_symB_base s' τ' }).insert σ _ _) s τ₀ = vals_symB_base s τ₀
      rw [SymValEnv.insert_ne _ _ _ _ (Or.inl hne)]; simp [beq_false_of_ne hne]
    have hΓ'_Ω₁ : ∀ s, Ω₁.containsSym s → Γ'.get? s = wit₀.Γ.get? s := fun s hs =>
      (hΩ_eq s (hsub_all_sym s hs)).1
    have Hloc₁' : OwnLocalSlots sc.env wit₀.L Γ' wit₀.Γ_symB wit₀.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount _ sc.dropRoot? llbcLoc₁ Ω₁ :=
      (OwnLocalSlots_congr_ctx sc.env wit₀.L wit₀.L wit₀.Γ Γ' wit₀.Γ_symB wit₀.Γ_symB wit₀.S wit₀.S
        γt γf fr sc.localTy? sc.localPty? sc.argCount _ _ sc.dropRoot? llbcLoc₁ llbcLoc₁ Ω₁
        (fun _ _ => rfl) (fun s hs => hΓ'_Ω₁ s ((mem_allSyms_iff_containsSym Ω₁ s).mp hs))
        (fun _ _ => rfl) (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
        (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)).1 $$ Hloc₁
    have Han₁' : OwnAnonSlots sc.env wit₀.L Γ' wit₀.Γ_symB wit₀.S γt wit₀.anonTy? _ llbcAnon₁ Ω₁ :=
      (OwnAnonSlots_congr_ctx sc.env wit₀.L wit₀.L wit₀.Γ Γ' wit₀.Γ_symB wit₀.Γ_symB wit₀.S wit₀.S
        γt wit₀.anonTy? wit₀.anonTy? _ _ llbcAnon₁ llbcAnon₁ Ω₁
        (fun _ _ => rfl) (fun _ _ => rfl) (fun s hs => hΓ'_Ω₁ s ((mem_allSyms_iff_containsSym Ω₁ s).mp hs))
        (fun _ _ => rfl) (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
        (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)).1 $$ Han₁
    have hstep2 := cm_focus_loanMut_step2 sc hwf_st bswf γt γf fr F_in hloan_mid hns_l hupd₂ hl_not_mA
      hno_u_l hno_bs_l hl_ty (by simp [boxDerefPtrPlacesInVal]) $$ [Hloc₁' Han₁' Hpoly₁ Hbdp₁ Hmake_l]
    · iframe Hloc₁' Han₁' Hpoly₁ Hbdp₁ Hmake_l
    iapply (LUpd1Steps_mono 0 sc.env.hκ.toInstCtx γt γf) $$
      [HanonMut₁ Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hret] hstep2
    iintro ⟨%llbcLoc', %llbcAnon', %hll_step2, Hloc', Han', Hpoly', #Hbdp'⟩
    have hshr_pres₁ : ∀ ℓ' t₁ sn₁, findLoanShr? Ω₁ ℓ' = some t₁ → t₁.isHoleTarget = true → t₁.read? Ω₁ = some (.loanShr ℓ' sn₁) →
        ∃ t₂, findLoanShr? Ω' ℓ' = some t₂ ∧ t₂.isHoleTarget = true ∧ t₂.read? Ω' = some (.loanShr ℓ' sn₁) := fun ℓ' t₁ sn₁ hf ht hr =>
      cs_findLoanShr?_preserves_of_hole_write hns_l hloan_mid hupd₂ ℓ' t₁ sn₁
        (Or.inl ⟨by simp [findLoanShrInVal?], by simp [findLoanShrInVal?]⟩) hf ht hr
    have hsn_old₁ : ∀ t₁ ℓ' sn₁, t₁.isHoleTarget = true → t₁.read? Ω₁ = some (.loanShr ℓ' sn₁) → sn₁.containsSym σ = false :=
      cm_readTarget_loanShr_not_containsSym hvan₁
    have hev_step2 : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
        (∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀) →
        (∀ s τ₀, w.containsSym s = true → Ω₁.containsSym s) →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env_exec.vals w τ_in a_in →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w τ_in a_in := fun w τ_in a_in _ hsym hev =>
      cm_evalSymVal_hole_write_vals (SymHole.write?_staticLoans_eq hupd₂) hvals_ne rfl hsn_old₁
        (fun t₂ ℓ' sn₂ ht₂ hr₂ => hsub_disj.2.2.2 t₂ ℓ' sn₂ ht₂ hr₂ hns_l hns_b (by simp [SymVal.containsLoanShr]))
        hshr_pres₁ (by cases hc : w.containsSym σ; rfl; exfalso; exact hvan₁ (hsym σ (.scalar .Bool) hc)) hev
    have hll_anon_ne : ∀ w, (∀ C_l, hl ≠ .anonHole w C_l) → llbcAnon' w = llbcAnon₁ w := by
      cases hl with
      | localHole x_l C_l => exact fun w _ => congrFun (hll_step2.1 x_l C_l rfl).1 w
      | anonHole u_l C_l => exact fun w hw => (hll_step2.2 u_l C_l rfl).2 w (fun heq => hw C_l (heq ▸ rfl))
    have HanonMut' : AnonMutPayloads sc.env sc.ctx sc.bridge wit₀.L γt wit₀.slotRes wit₀.U
        sc.opaqueAdts sc.sglobSig wit₀.anonTy? wit₀.placePin Ω' env' wit₀.anonApp? llbcAnon' :=
      cm_anonMutPayloads_step2_upd sc γt { wit₀ with anonApp? := wit₀.anonApp?, llbcAnon := llbcAnon₁ }
        hloan_mid hupd₂ hl_not_mA (fun _ _ _ _ => trivial) hev_step2
        (fun s τ₀ hs => hvals_ne s τ₀ (fun heq => hvan₁ (heq ▸ hs)))
        (fun σ₀ τ_b a_b hsb ha => by
          have hne : σ₀ ≠ σ := fun heq => hvan₁ (heq ▸ hsb)
          rw [← hvals_ne σ₀ τ_b hne]; exact ha) rfl llbcAnon' hll_anon_ne $$ HanonMut₁
    have hdyn_vals : ∀ p e, ⟨p, e⟩ ∈ wit₀.dynStatRes.entries → env'.vals.stat p.1 p.2 = some e.a_l1 := fun p e hm =>
      wit₀.dynStatRes.valsOk hm
    imodintro
    iexists a_sl, he, hlen_a
    isplitr; · ipureintro; exact hval_sl
    exact cs_endMutLoanLocal_repack_state sc extPin₂ γt γf fr wit₀ hloan hbor hns_l hnb_b hns_b rfl hcoerce
      hupd₁ hnoEnd hloan_mid hupd₂ hdisj_loc hdisj_an Γ' vals_symB' ⟨rfl, rfl, rfl⟩
      hwf hcoh' hinj hwire hpin huns' hsbLeaf' hqret hlocCov habsCov hsymBF hfAbsF hextPin'
      llbcLoc' llbcAnon' _ _ rfl rfl
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      hΓ_snap hΓ_abs hΓ_symB_abs hdyn_vals wit₀.dynStatRes.statUniq $$ [] Hloc' Han' Hpoly' HanonMut' Hbdp'
        Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret

/-- **#11 (`endMutLoanAbsTransport`)**: Concrete Phase-2 transport for `endMutLoanAbs`
    when `h_loan = .absHole aid idx C` and `v_in.isPlain = true`. -/
theorem borrows_endMutLoanAbs_transport
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf_st : CharonFunStaticWf sc ac)
    (bswf : BorrowsStaticWf sc)
    (delta : BorrowsUpstreamDelta sc) :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (aid : AbsId) (idx : Nat) (C : SymValCtx) (h_bor : SymHole) (ℓ : LLBC.Loan)
      (ty : SymTy) (v_in v_out : SymVal)
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty)),
      (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanMut ℓ ty) →
      C.insideLoanShr = false →
      h_bor.read? Ω = some (.borrowMut ℓ v_in) →
      h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
      v_in.canEndMutBor = true →
      Ω.UniqueAbsAt aid →
      v_in.isPlain = true →
      coerceEndedMutVal ty v_in = some v_out →
      h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁ →
      ¬ Ω₁.containsBorrowMut ℓ →
      (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω₁ v_out = some Ω' →
      (∀ env a, valOf env = some a ↔
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v_in ty a) →
      (∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
        edges' = wit.edges → ectx' = wit.ectx →
        (∀ bid, bid ≠ aid → F_abs' bid = wit.F_abs bid) →
        (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
          ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (wit.F_abs B₀.id) →
            (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') →
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (∃ a_l1 : sc.ctx.carrier ty,
          ⌜valOf env_exec = some a_l1⌝ ∗
          CharonStateInterp sc γt γf fr Ω' (env_exec.partialApplyKey aid (.loan ℓ) ty a_l1) extPin₂) := by
  intro extPin₁ extPin₂ γt γf fr Ω Ω₁ Ω' env_exec wit aid idx C h_bor ℓ ty v_in v_out valOf
    hloan hns_C hbor ⟨hnb_b, hns_b⟩ hcan huniq hplain hcoerce hupd₁ hnoEnd hupd₂ hvalOf hExtPin
  iintro Hbody
  icases delta.absEntriesNoNestedLoans $$ Hbody with ⟨%habs_flat, Hbody⟩
  icases delta.endMutLoanAbs_compat $$ Hbody with ⟨%hcompat, Hbody⟩
  icases delta.holeCtxAdmissible $$ Hbody with ⟨%hadm, Hbody⟩
  icases delta.anonModeB_writeBot_hasAddrHop $$ Hbody with ⟨%hmodeB, Hbody⟩
  have hC_hole : C = .hole :=
    cs_endMutLoanAbs_pure_hole (fun A hA => (habs_flat A hA).2) hloan hns_C
  subst hC_hole
  have ⟨A, pre, suf, hA, hes, hidx⟩ : ∃ (A : RegionAbs) (pre suf : List AbsProjEntry),
      Ω.findAbs? aid = some A ∧ A.entries = pre ++ [.loanMut ℓ ty] ++ suf ∧ pre.length = idx := by
    simp only [SymLoanTarget.read?] at hloan
    cases hfa : Ω.findAbs? aid with
    | none => rw [hfa] at hloan; simp at hloan
    | some A =>
      rw [hfa] at hloan
      cases he : A.entries[idx]? with
      | none => rw [he] at hloan; simp at hloan
      | some e =>
        rw [he] at hloan; cases e <;> simp [AbsProjEntry.loanVal?, SymValCtx.extract?] at hloan
        rcases hloan with ⟨rfl, rfl⟩
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp he
        refine ⟨A, A.entries.take idx, A.entries.drop (idx + 1), rfl, ?_, by simp; omega⟩
        have h1 := (List.take_append_drop idx A.entries).symm
        have h2 := List.drop_eq_getElem_cons hlt; rw [hget] at h2
        rw [h1, h2]; simp [List.append_assoc]
  have hc := hcompat hloan hbor hnb_b hns_b hplain hcoerce hupd₁ hupd₂
  obtain ⟨hvout_bdp0, hno_bdp, ⟨H, hres⟩, ⟨a_l1, hev_al1⟩, hU_sl, hbor_ty, hbor_mA, hwire_compat, huns_compat⟩ := hc
  have hvin_bdp0 : boxDerefPtrPlacesInVal v_in = [] := by
    rcases coerceEndedMutVal_elim hcoerce with rfl | ⟨_, _, _, _, rfl, rfl, _, _⟩ <;> exact hvout_bdp0
  have hv_nol : v_in.hasLoans = false := (cm_isPlain_facts v_in hplain).1
  unfold CharonStateInterpBody
  icases Hbody with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin, huns, hsbLeaf, hqret, hlocCov, habsCov, hsymBF, hfAbsF, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have hwire' : CharonWireCoherent Ω' env_exec.innerOrigin wit.ectx := hwire_compat hwire
  have huns' := huns_compat huns
  let F_abs' : AbsId → List AbsEntryFrac := fun bid => if bid == aid then dagEndDropAt idx (wit.F_abs aid) else wit.F_abs bid
  have hextPin' : extPin₂ Ω' wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx F_abs' wit.shrReqs wit.extShrRetired := by
    refine hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx F_abs' wit.shrReqs wit.extShrRetired
      rfl rfl rfl rfl rfl rfl (fun bid hne => by simp [F_abs', beq_false_of_ne hne]) (fun B hB B₀ hB₀ hBid hcan₀ ℓ₀ τ₀ q₀ hmem => ?_)
      rfl rfl hextPin
    have hupd_eq : Ω' = Ω₁.updateAbsEntries aid (pre ++ suf) := by
      have habs₁ : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hupd₁
      have hvo_abs : valToAbsEntries? v_out = some [] :=
        cs_valToAbsEntries?_of_isPlain v_out (cm_coerce_isPlain hplain hcoerce)
      simp only [SymLoanTarget.replaceWithVal?] at hupd₂
      have hA₁ : Ω₁.findAbs? aid = some A := by simpa [SymState.findAbs?, habs₁] using hA
      rw [hA₁] at hupd₂
      have hget : A.entries[idx]? = some (.loanMut ℓ ty) := by
        rw [hes, ← hidx, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      rw [hget] at hupd₂; dsimp only [AbsProjEntry.replaceLoanWith?] at hupd₂; rw [hvo_abs] at hupd₂
      have htk : A.entries.take idx = pre := by
        rw [hes, ← hidx, List.append_assoc, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      have hdr : A.entries.drop (idx + 1) = suf := by
        rw [hes, ← hidx, List.append_assoc, List.drop_append_eq_append_drop,
          List.drop_of_length_le (Nat.le_of_lt (Nat.lt_succ_self _)), List.nil_append]
        rw [show pre.length + 1 - pre.length = 1 by omega]; rfl
      rw [htk, hdr] at hupd₂; simp only [List.append_nil, Option.some.injEq] at hupd₂; exact hupd₂.symm
    have habs₁ : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hupd₁
    have hB_map : Ω'.abs = Ω.abs.map fun C => if C.id == aid then { A with entries := pre ++ suf } else C := by
      rw [hupd_eq]; dsimp only [SymState.updateAbsEntries]; rw [habs₁]
    rw [hB_map, List.mem_map] at hB; rcases hB with ⟨C₀, hC₀, rfl⟩
    by_cases hid : C₀.id = aid
    · have hC₀A := huniq.eq_of_findAbs? hA hC₀ hid; subst hC₀A
      have hAid := os_findAbs?_id hA
      simp only [hAid, beq_self_eq_true, ↓reduceIte] at hBid hmem ⊢
      have hB₀A := huniq.eq_of_findAbs? hA hB₀ hBid; subst hB₀A
      simp only [F_abs', hAid, beq_self_eq_true, ↓reduceIte]
      have hlen_f : (wit.F_abs aid).length = A.entries.length := hAid ▸ (hfAbsF.2.2.1 A (List.mem_of_find?_eq_some hA)).2.1
      have hlen1 : idx ≤ (wit.F_abs aid).length := by rw [hlen_f, hes, ← hidx]; simp
      have hlen2 : idx + 1 ≤ (wit.F_abs aid).length := by rw [hlen_f, hes, ← hidx]; simp
      have htk_f : ((wit.F_abs aid).take idx).length = idx := List.length_take_of_le hlen1
      cases hd : (wit.F_abs aid).drop idx with
      | nil => have := congrArg List.length hd; rw [List.length_drop] at this; omega
      | cons f_m fs_suf =>
        have hf_eq : wit.F_abs aid = (wit.F_abs aid).take idx ++ (f_m :: fs_suf) := by rw [← hd, List.take_append_drop]
        have hf_drop : dagEndDropAt idx (wit.F_abs aid) = (wit.F_abs aid).take idx ++ fs_suf := by
          dsimp only [dagEndDropAt]; rw [show (wit.F_abs aid).drop (idx + 1) = ((wit.F_abs aid).drop idx).drop 1 by simp [List.drop_drop], hd]; rfl
        have hlen_pre : pre.length = ((wit.F_abs aid).take idx).length := hidx.trans htk_f.symm
        rw [hes, List.append_assoc, hf_eq, List.zip_append hlen_pre, List.zip_cons_cons, List.mem_append, List.mem_cons] at hmem
        rw [hf_drop, List.zip_append hlen_pre, List.mem_append]
        rcases hmem with h1 | (hc | h2)
        · exact Or.inl h1
        · cases hc
        · exact Or.inr h2
    · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hBid ⊢
      have hne_B₀ : B₀.id ≠ aid := hBid ▸ hid
      have hB₀C₀ : B₀ = C₀ := by
        rw [hB_map] at *; exact hBid ▸ rfl
      -- Note: `B₀` and `C₀` have `B₀.id = C₀.id`; `Ω.abs` might not be `UniqueAbsAt` away from `aid`!
      -- Wait: `hB_map` says `if C₀.id == aid then ... else C₀`, so when `C₀.id ≠ aid`, the mapped entry IS `C₀`, and `B₀` might differ from `C₀` if not `AllUniqueAbs`, EXCEPT `hwf.partialWF.allUniqueAbs` gives `AllUniqueAbs`!
      have hB₀_eq := hwf.partialWF.allUniqueAbs.eq_of_mem hB₀ hC₀ hBid
      subst hB₀_eq
      simpa only [F_abs', beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] using hmem
  have hno_u_b : ∀ C_o ℓ_s τ_r ρ inT, h_bor.ctx = C_o.comp (.borrowMut ℓ_s .hole) →
      ∀ τ, cbCtxTargetTy? sc.env.krate C_o τ = some τ_r →
      ovsStripPatternsCore τ_r = .ref ρ inT .Mut → isUnsizedTarget sc.env inT = false := fun C_o ℓ_s τ_r ρ inT hC τ ht hr =>
    hadm.1 h_bor C_o ℓ_s τ τ_r ρ inT (by simp [hbor]) hC ht hr
  have hno_bs_b : cbNoBareSlice h_bor.ctx = true := hadm.2 h_bor (by simp [hbor])
  have hmodeB_b : ∀ u C τ_u t_u, h_bor = .anonHole u C → C ≠ .hole →
      wit.anonTy? u = some τ_u → wit.anonApp? u = some t_u → cbHasAddrHop C = true := fun u C τ_u t_u h_eq hne hτ ha =>
    hmodeB (h_eq ▸ hbor) hns_b hne hτ ha (Or.inr (Or.inr (Or.inr ⟨ℓ, v_in, rfl⟩)))
  have hmodeA_b : ∀ u C, h_bor = .anonHole u C → wit.anonApp? u = none →
      C.insideBorrowMut = false ∧ v_in.hasMutBorrow = false ∧
      ∀ τ_bor ρ innerTy, csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? h_bor = some τ_bor →
        ovsStripPatternsCore τ_bor = .ref ρ innerTy .Mut →
        isUnsizedTarget sc.env innerTy = true ∨ (sc.env.resolve? innerTy).isSome = true := by
    intro u C h_eq ha
    have ⟨h1, h2⟩ := hbor_mA u C h_eq ha
    refine ⟨h1, h2, fun τ_bor ρ innerTy ht hs => ?_⟩
    have heq_ti := hbor_ty τ_bor ρ innerTy ht hs
    have hres_in : sc.env.resolve? innerTy = some H := (hwf_st.hiBridge.eraseRes heq_ti).symm.trans hres
    exact Or.inr (by simp [hres_in])
  have hstep1 := cm_focus_borrowMut_step1 sc hwf_st bswf γt γf fr wit hbor hnb_b hns_b hv_nol hupd₁
    hno_bdp hno_u_b hno_bs_b hmodeB_b hmodeA_b (by simp [boxDerefPtrPlacesInVal, hvin_bdp0]) $$ [Hloc Han Hpoly HanonMut Hbdp]
  · iframe Hloc Han Hpoly HanonMut Hbdp
  iapply (LUpd1Steps_mono 0 sc.env.hκ.toInstCtx γt γf) $$
    [Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hret] hstep1
  iintro ⟨%llbcLoc₁, %llbcAnon₁, %ρ, %innerTy, %⟨τ_bor, hτ_bor, hstrip_bor⟩, _,
    Hloc₁, Han₁, Hpoly₁, HanonMut₁, #Hbdp₁, Hleaf⟩
  have heq_ti : ty.eqUpToErasedRegions innerTy = true := hbor_ty τ_bor ρ innerTy hτ_bor hstrip_bor
  have hres_in : sc.env.resolve? innerTy = some H := (hwf_st.hiBridge.eraseRes heq_ti).symm.trans hres
  have hSyms_vin : ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v_in → SymStateContainsEnvSymTy Ω σ₀ τ₀ := fun σ₀ τ₀ hs => by
    cases h_bor with
    | localHole x_b C_b =>
      simp only [SymHole.read?] at hbor; cases hx : Ω.getLocal? x_b <;> simp [hx] at hbor
      rename_i sl; cases sl <;> simp at hbor; rw [SymValCtx.extract?_eq_some_iff] at hbor; subst hbor
      exact Or.inl ⟨x_b, _, hx, symValContainsSymTy_plug_hole _ _ (C_b.comp (.borrowMut ℓ .hole)) ▸
        by
          have h0 : ∀ K : SymValCtx, symValContainsSymTy σ₀ τ₀ v_in → symValContainsSymTy σ₀ τ₀ (K.plug (.borrowMut ℓ v_in)) := fun K hv => by
            induction K with
            | hole => exact .borrowMut hv
            | box _ ih => exact .box ih
            | borrowMut _ _ ih => exact .borrowMut ih
            | loanShr _ _ ih => exact .loanShr ih
            | tuple _ _ _ ih => exact .tuple (by simp) ih
            | variant _ _ _ _ _ _ ih => exact .variant (by simp) ih
            | array _ _ _ _ ih => exact .array (by simp) ih
            | slice _ _ _ _ ih => exact .slice (by simp) ih
          exact h0 C_b hs⟩
    | anonHole u_b C_b =>
      simp only [SymHole.read?] at hbor; cases hu : Ω.getAnon? u_b <;> simp [hu] at hbor
      rw [SymValCtx.extract?_eq_some_iff] at hbor; subst hbor
      exact Or.inr (Or.inl ⟨u_b, _, hu, by
        have h0 : ∀ K : SymValCtx, symValContainsSymTy σ₀ τ₀ v_in → symValContainsSymTy σ₀ τ₀ (K.plug (.borrowMut ℓ v_in)) := fun K hv => by
          induction K with
          | hole => exact .borrowMut hv
          | box _ ih => exact .box ih
          | borrowMut _ _ ih => exact .borrowMut ih
          | loanShr _ _ ih => exact .loanShr ih
          | tuple _ _ _ ih => exact .tuple (by simp) ih
          | variant _ _ _ _ _ _ ih => exact .variant (by simp) ih
          | array _ _ _ _ ih => exact .array (by simp) ih
          | slice _ _ _ _ ih => exact .slice (by simp) ih
        exact h0 C_b hs⟩)
  have hPay : LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ) ty a_l1 ∗
      ⌜SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty a_l1⌝ $$ [Hleaf] := by
    icases Hleaf with ⟨_, %p_in, %v_in_llbc, #Haddr, Hpl_b, Hfr_in⟩ |
        ⟨_, %elemTy_s, %I_slice, %ℓ_w, %p_wide, %v_slice, %⟨hs_el, hsem, _⟩, #Ha_w, Hdisj, Hpl_sl, Hfr_in⟩
    · have Hfr_ty : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in v_in ty v_in_llbc :=
        OwnValLoanFrac_eqUpToErasedRegions sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
          hwf_st.hiBridge.eraseRes bswf.sliceCoh.eraseSem F_in v_in innerTy ty v_in_llbc
          ((eqUpToErasedRegions_iff _ _).mpr ((eqUpToErasedRegions_iff _ _).mp heq_ti).symm) $$ Hfr_in
      icases (OwnValLoanFrac_evalSymVal_to_hiOwnRel sc.opaqueAdts sc.env sc.ctx sc.bridge hwf_st.adtCoh
          sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec γt hcoh
          hwf_st.hiBridge.eraseRes hwf_st.hiBridge.eraseCoh hwf_st.hiBridge.patternTy
          hwf_st.hiBridge.tupResolves hwf_st.hiBridge.structResolves hwf_st.hiBridge.enumResolves
          hev_al1 hplain hvin_bdp0 hSyms_vin F_in v_in_llbc hres) $$ Hfr_ty with ⟨%a_hi, %hrel, Hown⟩
      have Hpl_hi : H.semInterp.ownPlace γt p_in v_in_llbc $$ [Hpl_b] := by
        icases Hpl_b with ⟨%H_b, %hres_b, Hpl_h⟩ | ⟨%t_in, %hc_in, Hpl_t⟩
        · rw [hres_in] at hres_b; cases hres_b; exact Hpl_h
        · exact (hc_in.ownPlace_to_hiSem hwf_st.hiPolyCoh hres_in γt p_in v_in_llbc).1 $$ Hpl_t
      have hU : match ovsStripPatternsCore ty with | .slice _ => wit.U (wit.L ℓ) = none | _ => True := by
        cases hst : ovsStripPatternsCore ty <;> try trivial
        rw [hst] at hU_sl; exact hU_sl.1
      have hsc : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty a_l1 := fun H' hres' => by
        rw [hres] at hres'; cases hres'; exact ⟨a_hi, hrel⟩
      isplitr; · iapply (LoanMutSlotPayload_of_hiLoanMutTok sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U ℓ ty a_l1 hres a_hi hrel hU)
                 iapply (hiLoanMutTok_of_ownHiPlace H γt (wit.L ℓ) p_in a_hi v_in_llbc) $$ Haddr
                 unfold HiTyRel.ownHiPlace; iframe Hown Hpl_hi
      · ipureintro; exact hsc
    · have hs_ty : ∃ el_t, ovsStripPatternsCore ty = .slice el_t := by
        have hs' := ovsStripPatternsCore_eqUpToErasedRegions heq_ti
        rw [hs_el] at hs'
        cases hs_t : ovsStripPatternsCore ty with
        | slice el_t => exact ⟨el_t, rfl⟩
        | _ => rw [hs_t, eqUpToErasedRegions_iff, EqUpToRegions] at hs'; simp [SymTy.eraseAllRegions, SymTy.substRegion] at hs'
      obtain ⟨el_t, hs_ty⟩ := hs_ty
      rw [hs_ty] at hU_sl; obtain ⟨hU_eq, hmeta_some⟩ := hU_sl
      have hU : match ovsStripPatternsCore ty with | .slice _ => wit.U (wit.L ℓ) = none | _ => True := by
        rw [hs_ty]; exact hU_eq
      have Hfr_ty : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in v_in ty v_slice :=
        OwnValLoanFrac_eqUpToErasedRegions sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
          hwf_st.hiBridge.eraseRes bswf.sliceCoh.eraseSem F_in v_in innerTy ty v_slice
          ((eqUpToErasedRegions_iff _ _).mpr ((eqUpToErasedRegions_iff _ _).mp heq_ti).symm) $$ Hfr_in
      icases (OwnValLoanFrac_evalSymVal_to_hiOwnRel sc.opaqueAdts sc.env sc.ctx sc.bridge hwf_st.adtCoh
          sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec γt hcoh
          hwf_st.hiBridge.eraseRes hwf_st.hiBridge.eraseCoh hwf_st.hiBridge.patternTy
          hwf_st.hiBridge.tupResolves hwf_st.hiBridge.structResolves hwf_st.hiBridge.enumResolves
          hev_al1 hplain hvin_bdp0 hSyms_vin F_in v_slice hres) $$ Hfr_ty with ⟨%a_hi, %hrel, Hown⟩
      have hsc : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty a_l1 := fun H' hres' => by
        rw [hres] at hres'; cases hres'; exact ⟨a_hi, hrel⟩
      have hI_eq : I_slice = H.semInterp := by
        have h1 : sc.env.resolveSem? innerTy = some H.semInterp := by simp [HiTypeEnv.resolveSem?, hres_in]
        rw [hsem] at h1; exact Option.some.inj h1
      subst hI_eq
      icases Hdisj with %hlw | ⟨%p_thin, _, _, _, _, #Ha_t, _, %⟨hmeta_n, _⟩⟩
      · subst hlw
        isplitr; · iapply (LoanMutSlotPayload_of_hiLoanMutTok sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U ℓ ty a_l1 hres a_hi hrel hU)
                   iapply (hiLoanMutTok_of_ownHiPlace H γt (wit.L ℓ) p_wide a_hi v_slice) $$ Ha_w
                   unfold HiTyRel.ownHiPlace; iframe Hown Hpl_sl
        · ipureintro; exact hsc
      · iexfalso; ihave %hms := hmeta_some p_thin $$ Ha_t; rw [hmeta_n] at hms; cases hms
  icases hPay with ⟨Hpay, %hrel_a⟩
  imodintro
  iexists a_l1
  isplitr; · ipureintro; exact (hvalOf env_exec a_l1).mpr hev_al1
  exact cs_endMutLoanAbs_repack_state sc extPin₂ γt γf fr wit a_l1 hA huniq hes hidx
    hloan hbor hnb_b hns_b hcan hplain hcoerce hupd₁ hnoEnd hupd₂ hrel_a hwf hcoh hinj
    hwire' hpin huns' hsbLeaf hqret hlocCov habsCov hsymBF hfAbsF hextPin'
    llbcLoc₁ llbcAnon₁ _ _ rfl rfl $$ Hpay Hsglob Hloc₁ Han₁ Hpoly₁ HanonMut₁ Hbdp₁
      Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret

end MutConcreteTransports

/-! ## Section 3: Silent Kernel Sanity Canaries (`private example`) -/

section MutTransportCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf_st : CharonFunStaticWf sc ac) (bswf : BorrowsStaticWf sc) (delta : BorrowsUpstreamDelta sc) :
    (∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_loan : SymLoanTarget) (h_bor : SymHole) (ℓ : LLBC.Loan) (ty : SymTy) (v_in v_out : SymVal),
      h_loan.absId? = none →
      h_loan.read? Ω = some (.loanMut ℓ ty) →
      h_bor.read? Ω = some (.borrowMut ℓ v_in) →
      h_loan.insideLoanShr = false →
      h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
      v_in.canEndMutBor = true →
      coerceEndedMutVal ty v_in = some v_out →
      h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁ →
      ¬ Ω₁.containsBorrowMut ℓ →
      h_loan.replaceWithVal? Ω₁ v_out = some Ω' →
      (∀ elemTy len σ elemTy', ty = .array elemTy len →
        v_in ≠ .sym σ (.slice elemTy') ∧ v_in ≠ .symB σ (.slice elemTy')) →
      (∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') →
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂)) ∧
    (∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (aid : AbsId) (idx : Nat) (C : SymValCtx) (h_bor : SymHole) (ℓ : LLBC.Loan)
      (ty : SymTy) (v_in v_out : SymVal)
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty)),
      (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanMut ℓ ty) →
      C.insideLoanShr = false →
      h_bor.read? Ω = some (.borrowMut ℓ v_in) →
      h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
      v_in.canEndMutBor = true →
      Ω.UniqueAbsAt aid →
      v_in.isPlain = true →
      coerceEndedMutVal ty v_in = some v_out →
      h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁ →
      ¬ Ω₁.containsBorrowMut ℓ →
      (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω₁ v_out = some Ω' →
      (∀ env a, valOf env = some a ↔
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v_in ty a) →
      (∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
        edges' = wit.edges → ectx' = wit.ectx →
        (∀ bid, bid ≠ aid → F_abs' bid = wit.F_abs bid) →
        (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
          ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (wit.F_abs B₀.id) →
            (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') →
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (∃ a_l1 : sc.ctx.carrier ty,
          ⌜valOf env_exec = some a_l1⌝ ∗
          CharonStateInterp sc γt γf fr Ω' (env_exec.partialApplyKey aid (.loan ℓ) ty a_l1) extPin₂)) :=
  ⟨borrows_endMutLoanLocal_plain_transport sc hwf_st bswf delta,
   borrows_endMutLoanAbs_transport sc hwf_st bswf delta⟩

end MutTransportCanaries

end Aeneas.IrisWP

