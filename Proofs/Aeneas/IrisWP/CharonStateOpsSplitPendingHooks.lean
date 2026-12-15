/-
  Concrete Phase-2 `SplitPending` Detach Helpers & `sp_splitPending_detachMutBorrowHole`
  over Native 20-Conjunct `CharonStateInterpBody`
  (`Aeneas.IrisWP.CharonStateOpsSplitPendingHooks`, Milestone `M50`).

  Companion module importing `Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingSupply`
  (`≤ 3,200` LoC, `0` `sorry`, `0` banned tokens):
  - **Section 1 (`detachMutBorrowHole` Helpers)**:
      Pure/eval/alignment helpers (`sph_evalSymVal_congr_eqUpToRegions`,
      `sph_ownValShrOnly_congr_eqUpToRegions`, `sph_nestedInnerAddrPins_of_ex_and_coh`,
      `sph_combineTupleBackTys_isSome`, `spDetachRelay`, `sph_nestedSymBAt_props`,
      `sph_not_slice_of_borrows_redex`, and `sph_localOrModeB_extract` with `dropRoot?` elimination).
  - Downstream relay & concrete `splitPendingB3aHooks_of_wf` live in
    `Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingInst`.
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingUnwrap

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

/-! ## Section 1: Pure, Eval, & Extraction Infrastructure for `detachMutBorrowHole` -/

section SplitPendingHooksSection1

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sph_eqUpToRegions_refl (τ : SymTy) : τ.eqUpToRegions τ = true :=
  sp_eqUpToRegions_of_eqUpToErasedRegions (sp_eqUpToErasedRegions_refl τ)

private theorem sph_evalSymVal_exists_of_hole_borrowMut
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    {srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hsrCoh : CharonSlotResWitCoherent sc γt Ω env_exec wit srWit)
    {h_bor : SymHole} {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hsplitOK : ∃ R, splitPendingArgOK R v_inner ty_in = true ∨ splitPendingArgOKDag R v_inner ty_in = true)
    (hlit : SpPlainLitOk v_inner ty_in)
    (hnol : v_inner.hasLoans = false)
    (hshr_ty : ∀ ℓ_s ρ_s innerSh, SpNestedBorrowShrAt ℓ_s ρ_s innerSh v_inner ty_in →
      ∀ ty_v, symValContainsBorrowShrTy ℓ_s ty_v v_inner → ty_v.eqUpToErasedRegions innerSh = true) :
    ∃ a : sc.ctx.carrier ty_in,
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_inner ty_in a := by
  have hc := sp_symStateContains_of_hole_borrowMut hbor
  have hrec : ∀ (v : SymVal) (τ : SymTy),
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      v.hasLoans = false → SpPlainLitOk v τ →
      (∀ s τ₀, symValContainsSymTy s τ₀ v → SymStateContainsEnvSymTy Ω s τ₀) →
      (∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b v → SymStateContainsEnvSymBTy Ω σ₀ τ_b) →
      (∀ ℓ_s ρ_s innerSh, SpNestedBorrowShrAt ℓ_s ρ_s innerSh v τ →
        ∀ ty_v, symValContainsBorrowShrTy ℓ_s ty_v v →
          ty_v.eqUpToErasedRegions innerSh = true ∧
          ((∃ x w, Ω.getLocal? x = some (.live w) ∧ symValContainsBorrowShrTy ℓ_s ty_v w) ∨
           (∃ u w, Ω.getAnon? u = some w ∧ symValContainsBorrowShrTy ℓ_s ty_v w) ∨
           (∃ A ∈ Ω.abs, (.borrowShr ℓ_s ty_v ∈ A.entries) ∨
             (∃ ℓ' w, .loanShr ℓ' w ∈ A.entries ∧ symValContainsBorrowShrTy ℓ_s ty_v w) ∨
             (∃ ℓ' w, .borrowMut ℓ' w ∈ A.entries ∧ symValContainsBorrowShrTy ℓ_s ty_v w)))) →
      ∃ a : sc.ctx.carrier τ,
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v τ a := by
    intro v; induction v using SymVal.ind with
    | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ | boxDerefPtr _ _ | borrowFake _ | variant _ _ _ _ _ =>
      intro τ ⟨_, hok⟩; rcases hok with h | h <;> cases τ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    | loanMut _ _ => intro _ _ hnl; simp [SymVal.hasLoans] at hnl
    | bool b =>
      intro τ ⟨_, hok⟩ _ _ _ _ _
      cases τ with | scalar s => cases s with | Bool => exact ⟨_, .bool b⟩ | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    | int it n =>
      intro τ ⟨_, hok⟩ _ hlt _ _ _
      cases τ with | scalar s => cases s with | Integer it' =>
        cases it with
        | Unsigned uty => cases it' with | Unsigned uty' =>
          simp only [SpPlainLitOk] at hlt; subst hlt.1
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hlt.2; exact ⟨_, .uint uty n u hu⟩ | Signed _ => simp [SpPlainLitOk] at hlt
        | Signed ity => cases it' with | Signed ity' =>
          simp only [SpPlainLitOk] at hlt; subst hlt.1
          obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hlt.2; exact ⟨_, .sint ity n i hi⟩ | Unsigned _ => simp [SpPlainLitOk] at hlt
      | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    | char c =>
      intro τ ⟨_, hok⟩ _ _ _ _ _
      cases τ with | scalar s => cases s with | Char => exact ⟨_, .char c⟩ | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    | fnDef fp =>
      intro τ ⟨_, hok⟩ _ hlt _ _ _
      cases τ with | fnDef fp' rs =>
        have hfp : fp = fp' := by simpa [SpPlainLitOk] using hlt
        exact ⟨_, .fnDef hfp (sc.ctx.carrier_fnDef fp' rs)⟩
      | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    | sym σ ty_s =>
      intro τ ⟨_, hok⟩ _ _ hs _ _
      have hty : ty_s = τ := by
        rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
      subst hty
      rcases hcoh.symCoherent σ ty_s (hs σ ty_s .sym) with
        ⟨_, _, _, a_l1, _, hg, _⟩ | ⟨elemTy', _, _, _, _, a_sl, _, hτ, _, hg, _⟩
      · exact ⟨a_l1, .sym hg (sp_eqUpToErasedRegions_refl _) rfl⟩
      · subst hτ; exact ⟨a_sl, .sym hg (sp_eqUpToErasedRegions_refl _) rfl⟩
    | symB σ ty_s =>
      intro τ ⟨_, hok⟩ _ _ _ hb _
      have hty : ty_s = τ := by
        rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
      subst hty
      rcases hcoh.symBCoherent σ ty_s (hb σ ty_s .symB) with
        ⟨_, a_l1, _, _, _, hg, _⟩ | ⟨elemTy', _, _, a_sl, _, _, hτ, _, _, hg, _⟩
      · exact ⟨a_l1, .symB hg (sp_eqUpToErasedRegions_refl _) rfl⟩
      · subst hτ; exact ⟨a_sl, .symB hg (sp_eqUpToErasedRegions_refl _) rfl⟩
    | borrowShr ℓ_s ty_v =>
      intro τ ⟨_, hok⟩ _ _ _ _ hs
      cases τ with
      | ref ρ_s innerSh rk =>
        cases rk with | Mut => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Shared =>
          obtain ⟨heq_er, hmem⟩ := hs ℓ_s ρ_s innerSh .here ty_v .borrowShr
          have hcar := sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions (sp_eqUpToRegions_of_eqUpToErasedRegions heq_er))
          rcases hcoh.shrLoanSnapEval ℓ_s ty_v innerSh hmem heq_er hcar with
            ⟨_, _, hf, ht, hr, _, hsn⟩ | ⟨_, _, hsg, rfl, heqT, heqC⟩ | ⟨_, _, hst, hng, hg, heqT, heqC⟩
          · exact ⟨_, .borrowShrLocal hf ht hr hsn⟩
          · exact ⟨_, .borrowShrStatic hsg rfl heqT heqC⟩
          · exact ⟨_, .borrowShrDynStatic hst hng hg heqT heqC⟩
      | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    | box w ih =>
      intro τ ⟨R, hok⟩ hnl hlt hs hb hsh
      cases τ with
      | box inner =>
        have hok' : ∃ R', splitPendingArgOK R' w inner = true ∨ splitPendingArgOKDag R' w inner = true :=
          ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
        obtain ⟨a, ha⟩ := ih inner hok' (by simpa [SymVal.hasLoans] using hnl) (by simpa [SpPlainLitOk] using hlt)
          (fun s τ₀ h => hs s τ₀ (.box h)) (fun σ₀ τ_b h => hb σ₀ τ_b (.box h))
          (fun ℓ_s ρ_s innerSh h₁ ty_v h₂ => hsh ℓ_s ρ_s innerSh (.box h₁) ty_v (.box h₂))
        exact ⟨_, .box ha⟩
      | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    | borrowMut ℓ_i w ih =>
      intro τ ⟨R, hok⟩ hnl hlt hs hb hsh
      cases τ with
      | ref ρ_i inner rk =>
        cases rk with | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Mut =>
          have hok' : ∃ R', splitPendingArgOK R' w inner = true ∨ splitPendingArgOKDag R' w inner = true :=
            ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
          obtain ⟨a, ha⟩ := ih inner hok' (by simpa [SymVal.hasLoans] using hnl) (by simpa [SpPlainLitOk] using hlt)
            (fun s τ₀ h => hs s τ₀ (.borrowMut h)) (fun σ₀ τ_b h => hb σ₀ τ_b (.borrowMut h))
            (fun ℓ_s ρ_s innerSh h₁ ty_v h₂ => hsh ℓ_s ρ_s innerSh (.borrowMut h₁) ty_v (.borrowMut h₂))
          exact ⟨_, .borrowMut ha⟩
      | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    | tuple vs ih =>
      intro τ ⟨R, hok⟩ hnl hlt hs hb hsh
      obtain ⟨τs, rfl, hlen⟩ := (sp_splitPendingArgOK_container_shape hok).1 vs rfl
      have hso : ∀ p ∈ vs.zip τs, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true := fun p hp => by
        have hzm : ∃ hx : p.1 ∈ vs, (⟨p.1, hx⟩, p.2) ∈ vs.attach.zip τs := by
          clear hok ih hnl hlt hs hb hsh
          induction vs generalizing τs with | nil => cases hp | cons x xs ihx => cases τs with | nil => cases hp | cons y ys =>
            simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
            rcases hp with rfl | htl; exact ⟨.head _, .head _⟩
            obtain ⟨hx, hm⟩ := ihx htl (Nat.succ.inj hlen); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm)⟩
        rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)
      have hnl' : ∀ f ∈ vs, f.hasLoans = false := fun f hf => by
        rw [SymVal.hasLoans, List.any_eq_false] at hnl; exact Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf⟩ (List.mem_attach _ _) ht
      have hlt' : ∀ p ∈ vs.zip τs, SpPlainLitOk p.1 p.2 := (by simpa [SpPlainLitOk] using hlt).2
      have hf_ex : ∀ p ∈ vs.zip τs, ∃ a : sc.ctx.carrier p.2, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals p.1 p.2 a := by
        intro ⟨vᵢ, tᵢ⟩ hmem
        have hvᵢ := (List.of_mem_zip hmem).1
        exact ih vᵢ hvᵢ tᵢ ⟨R, hso _ hmem⟩ (hnl' vᵢ hvᵢ) (hlt' _ hmem)
          (fun s τ₀ h => hs s τ₀ (.tuple hvᵢ h)) (fun σ₀ τ_b h => hb σ₀ τ_b (.tuple hvᵢ h))
          (fun ℓ_s ρ_s innerSh h₁ ty_v h₂ => hsh ℓ_s ρ_s innerSh (.tuple hmem h₁) ty_v (.tuple hvᵢ h₂))
      have htup_ex : ∀ (us : List SymVal) (ts : List SymTy), us.length = ts.length →
          (∀ p ∈ us.zip ts, ∃ a : sc.ctx.carrier p.2, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals p.1 p.2 a) →
          ∃ tup : rightProdType (ts.map sc.ctx.carrier), EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals us ts tup := by
        intro us; induction us with
        | nil => intro ts hl _; cases ts with | nil => exact ⟨(), .nil⟩ | cons _ _ => simp at hl
        | cons u us ihu =>
          intro ts hl hu; cases ts with | nil => simp at hl | cons t ts =>
            cases us with
            | nil => cases ts with | cons _ _ => simp at hl | nil => obtain ⟨a, ha⟩ := hu (u, t) (.head _); exact ⟨a, .single ha⟩
            | cons u₂ us₂ => cases ts with | nil => simp at hl | cons t₂ ts₂ =>
              obtain ⟨a, ha⟩ := hu (u, t) (.head _)
              obtain ⟨tl, htl⟩ := ihu (t₂ :: ts₂) (Nat.succ.inj hl) fun q hq => hu q (.tail _ hq)
              exact ⟨(a, tl), .cons ha htl⟩
      obtain ⟨tup, htup⟩ := htup_ex vs τs hlen hf_ex
      exact ⟨_, .tuple htup rfl rfl⟩
    | array et es ih =>
      intro τ ⟨R, hok⟩ hnl hlt hs hb hsh
      obtain ⟨elemTy, len, rfl, hlen⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.1 et es rfl
      have hso : ∀ e ∈ es, splitPendingArgOK R e elemTy = true ∨ splitPendingArgOKDag R e elemTy = true := fun e he => by
        rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, he⟩ (List.mem_attach _ _))
      have hnl' : ∀ f ∈ es, f.hasLoans = false := fun f hf => by
        rw [SymVal.hasLoans, List.any_eq_false] at hnl; exact Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf⟩ (List.mem_attach _ _) ht
      have hlt_p : et.eqUpToRegions elemTy = true ∧ ∀ f ∈ es, SpPlainLitOk f elemTy := by rw [SpPlainLitOk.eq_def] at hlt; exact hlt
      have hlt' := hlt_p.2
      have hl_ex : ∀ (gs : List SymVal), (∀ g ∈ gs, g ∈ es) →
          ∃ as' : List (sc.ctx.carrier elemTy), EvalSymValList krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals gs elemTy as' := by
        intro gs hsub; induction gs with | nil => exact ⟨[], .nil elemTy⟩ | cons g gs ihg =>
          have hg := hsub g (.head _)
          obtain ⟨a, ha⟩ := ih g hg elemTy ⟨R, hso g hg⟩ (hnl' g hg) (hlt' g hg)
            (fun s τ₀ h => hs s τ₀ (.array hg h)) (fun σ₀ τ_b h => hb σ₀ τ_b (.array hg h))
            (fun ℓ_s ρ_s innerSh h₁ ty_v h₂ => hsh ℓ_s ρ_s innerSh (.array hg h₁) ty_v (.array hg h₂))
          obtain ⟨as', has'⟩ := ihg fun z hz => hsub z (.tail _ hz)
          exact ⟨a :: as', .cons ha has'⟩
      obtain ⟨as', has'⟩ := hl_ex es fun _ h => h
      exact ⟨_, .array hlt_p.1 hlen has'⟩
    | slice et es ih =>
      intro τ ⟨R, hok⟩ hnl hlt hs hb hsh
      obtain ⟨elemTy, rfl⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.2 et es rfl
      have hso : ∀ e ∈ es, splitPendingArgOK R e elemTy = true ∨ splitPendingArgOKDag R e elemTy = true := fun e he => by
        rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨e, he⟩ (List.mem_attach _ _))
      have hnl' : ∀ f ∈ es, f.hasLoans = false := fun f hf => by
        rw [SymVal.hasLoans, List.any_eq_false] at hnl; exact Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf⟩ (List.mem_attach _ _) ht
      have hlt_p : et.eqUpToRegions elemTy = true ∧ ∀ f ∈ es, SpPlainLitOk f elemTy := by rw [SpPlainLitOk.eq_def] at hlt; exact hlt
      have hlt' := hlt_p.2
      have hl_ex : ∀ (gs : List SymVal), (∀ g ∈ gs, g ∈ es) →
          ∃ as' : List (sc.ctx.carrier elemTy), EvalSymValList krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals gs elemTy as' := by
        intro gs hsub; induction gs with | nil => exact ⟨[], .nil elemTy⟩ | cons g gs ihg =>
          have hg := hsub g (.head _)
          obtain ⟨a, ha⟩ := ih g hg elemTy ⟨R, hso g hg⟩ (hnl' g hg) (hlt' g hg)
            (fun s τ₀ h => hs s τ₀ (.slice hg h)) (fun σ₀ τ_b h => hb σ₀ τ_b (.slice hg h))
            (fun ℓ_s ρ_s innerSh h₁ ty_v h₂ => hsh ℓ_s ρ_s innerSh (.slice hg h₁) ty_v (.slice hg h₂))
          obtain ⟨as', has'⟩ := ihg fun z hz => hsub z (.tail _ hz)
          exact ⟨a :: as', .cons ha has'⟩
      obtain ⟨as', has'⟩ := hl_ex es fun _ h => h
      exact ⟨_, .slice hlt_p.1 has'⟩
  exact hrec v_inner ty_in hsplitOK hnol hlit hc.1 (fun σ₀ τ_b h => (hc.2.1 σ₀ τ_b h).1)
    fun ℓ_s ρ_s innerSh h₁ ty_v h₂ => ⟨hshr_ty ℓ_s ρ_s innerSh h₁ ty_v h₂, hc.2.2 ℓ_s ty_v h₂⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sph_evalSymVal_congr_eqUpToRegions
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {opaqueAdts : List TypeDeclId} {sglobSig : StaticGlobalSig Eff krate fd sc.ctx}
    {Ω : SymState} {vals : SymValEnv sc.ctx} :
    ∀ {v : SymVal} {τ₁ τ₂ : SymTy} {a₁ : sc.ctx.carrier τ₁}
      (heq : τ₁.eqUpToRegions τ₂ = true),
      (∃ R, splitPendingArgOK R v τ₂ = true ∨ splitPendingArgOKDag R v τ₂ = true) →
      v.hasLoans = false → (∀ ℓ', v.containsBorrowRes ℓ' = false) →
      spShrPointeeHasBorrowsFalse v τ₁ →
      EvalSymVal krate opaqueAdts sc.ctx sglobSig Ω vals v τ₁ a₁ →
      EvalSymVal krate opaqueAdts sc.ctx sglobSig Ω vals v τ₂
        (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq)) a₁) := by
  intro v; induction v using SymVal.ind with
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ | boxDerefPtr _ _ | borrowFake _ | variant _ _ _ _ _ =>
    intro _ _ _ _ ⟨_, hok⟩; rcases hok with h | h <;> cases ‹SymTy› <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | loanMut _ _ => intro _ _ _ _ _ hnl; simp [SymVal.hasLoans] at hnl
  | bool b =>
    intro τ₁ τ₂ a₁ heq ⟨_, hok⟩ _ _ _ hev
    cases τ₂ with | scalar s => cases s with | Bool =>
      cases τ₁ with | scalar s₁ => cases s₁ with | Bool =>
        simpa using hev
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | int it n =>
    intro τ₁ τ₂ a₁ heq ⟨_, hok⟩ _ _ _ hev
    cases hev with
    | uint uty _ u hu =>
      cases τ₂ with | scalar s => cases s with | Integer it₂ => cases it₂ with
        | Unsigned uty₂ =>
          rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [beq_iff_eq] at heq; cases heq
          simpa using EvalSymVal.uint uty n u hu
        | Signed _ => rw [SymTy.eqUpToRegions.eq_def] at heq; simp at heq
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | sint ity _ i hi =>
      cases τ₂ with | scalar s => cases s with | Integer it₂ => cases it₂ with
        | Signed ity₂ =>
          rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [beq_iff_eq] at heq; cases heq
          simpa using EvalSymVal.sint ity n i hi
        | Unsigned _ => rw [SymTy.eqUpToRegions.eq_def] at heq; simp at heq
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | char c =>
    intro τ₁ τ₂ a₁ heq ⟨_, hok⟩ _ _ _ hev
    cases τ₂ with | scalar s => cases s with | Char =>
      cases τ₁ with | scalar s₁ => cases s₁ with | Char => simpa using hev | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | fnDef fp =>
    intro τ₁ τ₂ a₁ heq ⟨_, hok⟩ _ _ _ hev
    cases hev with
    | fnDef hfp heqc =>
      cases τ₂ with | fnDef fp₂ rs₂ =>
        rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [beq_iff_eq] at heq; subst heq
        have hcast : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq)) (cast heqc.symm ()) =
            cast (sc.ctx.carrier_fnDef fp₂ rs₂).symm () := by
          apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
        rw [hcast]; exact .fnDef hfp (sc.ctx.carrier_fnDef fp₂ rs₂)
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | sym σ ty_s =>
    intro τ₁ τ₂ a₁ heq ⟨_, hok⟩ _ _ _ hev
    have hnb : τ₂.hasBorrows = false := by
      rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.2
    obtain rfl := sp_eq_of_hasBorrows_false_eqUpToRegions hnb (sp_hooks_eqUpToRegions_symm heq)
    simpa using hev
  | symB σ ty_s =>
    intro τ₁ τ₂ a₁ heq ⟨_, hok⟩ _ _ _ hev
    have hty_eq : ty_s = τ₂ := by
      rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
    subst hty_eq
    cases hev with
    | symB hget _ heqc =>
      have heq₂ : ty_s.eqUpToErasedRegions ty_s = true := sp_eqUpToErasedRegions_refl ty_s
      have hcar₂ : sc.ctx.carrier ty_s = sc.ctx.carrier ty_s := rfl
      have hcast : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq)) (cast heqc _) =
          cast hcar₂ _ := by
        apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
      rw [hcast]; exact .symB hget heq₂ hcar₂
    | symBSliceAsArray hget heqTy heqc =>
      cases ty_s with
      | array elem₂ len₂ =>
        rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rcases heq with ⟨rfl, heq_el⟩
        have heq₂ : SymTy.eqUpToErasedRegions _ elem₂ = true := by
          rw [eqUpToErasedRegions_iff] at heqTy ⊢
          exact EqUpToRegions.trans heqTy ((eqUpToErasedRegions_iff _ _).mp (by simpa [SymTy.eqUpToErasedRegions] using heq_el))
        have hcar₂ := sc.ctx.carrier_eq_of_eraseSlotTy_eq (by
          simpa [SymTy.eraseSlotTy] using sp_hooks_eraseSlotTy_eq_of_eqUpToRegions (sp_eqUpToRegions_of_eqUpToErasedRegions heq₂))
        have hcast : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq)) (cast heqc _) =
            cast hcar₂ _ := by
          apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
        rw [hcast]; exact .symBSliceAsArray hget heq₂ hcar₂
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | borrowShr ℓ_s ty_v =>
    intro τ₁ τ₂ a₁ heq ⟨_, hok⟩ _ _ hsh hev
    cases τ₂ with
    | ref ρ₂ inner₂ rk₂ =>
      cases rk₂ with | Mut => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Shared =>
        cases τ₁ with
        | ref ρ₁ inner₁ rk₁ =>
          cases rk₁ with | Mut => rw [SymTy.eqUpToRegions.eq_def] at heq; simp at heq | Shared =>
            rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true] at heq
            have hnb₁ : inner₁.hasBorrows = false := hsh
            obtain rfl := sp_eq_of_hasBorrows_false_eqUpToRegions hnb₁ heq.2
            cases hev with
            | borrowShrLocal hf ht hr hs =>
              have hcast : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq))
                  (cast (sc.ctx.carrier_ref ρ₁ inner₁ .Shared).symm _) =
                  cast (sc.ctx.carrier_ref ρ₂ inner₁ .Shared).symm _ := by
                apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
              rw [hcast]; exact .borrowShrLocal hf ht hr hs
            | borrowShrStatic hsg hloan heqTy heqc =>
              have hcast : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq))
                  (cast ((sc.ctx.carrier_ref ρ₁ inner₁ .Shared).trans heqc.symm).symm _) =
                  cast ((sc.ctx.carrier_ref ρ₂ inner₁ .Shared).trans heqc.symm).symm _ := by
                apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
              rw [hcast]; exact .borrowShrStatic hsg hloan heqTy heqc
            | borrowShrDynStatic hst hng hg heqTy heqc =>
              have hcast : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq))
                  (cast ((sc.ctx.carrier_ref ρ₁ inner₁ .Shared).trans heqc.symm).symm _) =
                  cast ((sc.ctx.carrier_ref ρ₂ inner₁ .Shared).trans heqc.symm).symm _ := by
                apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
              rw [hcast]; exact .borrowShrDynStatic hst hng hg heqTy heqc
        | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | box w ih =>
    intro τ₁ τ₂ a₁ heq ⟨R, hok⟩ hnl hnr hsh hev
    cases τ₂ with
    | box i₂ =>
      cases τ₁ with
      | box i₁ =>
        rw [SymTy.eqUpToRegions.eq_def] at heq
        cases hev with
        | box hi =>
          have hok' : ∃ R', splitPendingArgOK R' w i₂ = true ∨ splitPendingArgOKDag R' w i₂ = true :=
            ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
          have ih' := ih heq hok' (by simpa [SymVal.hasLoans] using hnl) (fun ℓ' => by simpa [SymVal.containsBorrowRes] using hnr ℓ') hsh hi
          have hcast : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq))
              (cast (sc.ctx.carrier_box i₁).symm _) =
              cast (sc.ctx.carrier_box i₂).symm (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq)) _) := by
            apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
          rw [hcast]; exact .box ih'
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | borrowMut ℓ_i w ih =>
    intro τ₁ τ₂ a₁ heq ⟨R, hok⟩ hnl hnr hsh hev
    cases τ₂ with
    | ref ρ₂ i₂ kd₂ =>
      cases kd₂ with | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Mut =>
        cases τ₁ with
        | ref ρ₁ i₁ kd₁ =>
          cases kd₁ with | Shared => rw [SymTy.eqUpToRegions.eq_def] at heq; simp at heq | Mut =>
            rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true] at heq
            cases hev with
            | borrowMut hi =>
              have hok' : ∃ R', splitPendingArgOK R' w i₂ = true ∨ splitPendingArgOKDag R' w i₂ = true :=
                ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
              have ih' := ih heq.2 hok' (by simpa [SymVal.hasLoans] using hnl) (fun ℓ' => by simpa [SymVal.containsBorrowRes] using hnr ℓ') hsh hi
              have hcast : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq))
                  (cast (sc.ctx.carrier_ref ρ₁ i₁ .Mut).symm _) =
                  cast (sc.ctx.carrier_ref ρ₂ i₂ .Mut).symm (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq.2)) _) := by
                apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
              rw [hcast]; exact .borrowMut ih'
        | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple vs ih =>
    intro τ₁ τ₂ a₁ heq ⟨R, hok⟩ hnl hnr hsh hev
    obtain ⟨ts₂, rfl, hlen⟩ := (sp_splitPendingArgOK_container_shape hok).1 vs rfl
    cases τ₁ with
    | tuple ts₁ =>
      rw [SymTy.eqUpToRegions.eq_def] at heq
      obtain ⟨hlt, hzip⟩ := SymTy.eqUpToRegionsList_iff_zip.mp heq
      have hso : ∀ p ∈ vs.zip ts₂, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true := fun p hp => by
        have hzm : ∃ hx : p.1 ∈ vs, (⟨p.1, hx⟩, p.2) ∈ vs.attach.zip ts₂ := by
          clear heq hok hnl hnr hsh hev ih hlt hzip
          induction vs generalizing ts₂ with | nil => cases hp | cons x xs ihx => cases ts₂ with | nil => cases hp | cons y ys =>
            simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
            rcases hp with rfl | htl; exact ⟨.head _, .head _⟩
            obtain ⟨hx, hm⟩ := ihx htl (Nat.succ.inj hlen); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm)⟩
        rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)
      have hnl' : ∀ f ∈ vs, f.hasLoans = false := fun f hf => by
        rw [SymVal.hasLoans, List.any_eq_false] at hnl; exact Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf⟩ (List.mem_attach _ _) ht
      have hnr' : ∀ f ∈ vs, ∀ ℓ', f.containsBorrowRes ℓ' = false := fun f hf ℓ' => by
        have h := hnr ℓ'; rw [SymVal.containsBorrowRes, List.any_eq_false] at h; exact Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) ht
      cases hev with
      | tuple htup heq₁ ha₁ =>
        have hcar_l : rightProdType (ts₁.map sc.ctx.carrier) = rightProdType (ts₂.map sc.ctx.carrier) :=
          (sc.ctx.carrier_tuple ts₁).symm.trans ((sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq)).trans (sc.ctx.carrier_tuple ts₂))
        have htup_tr : ∀ (us : List SymVal) (t₁ t₂ : List SymTy)
            (tup : rightProdType (t₁.map sc.ctx.carrier)),
            (∀ u ∈ us, ∀ {u₁ u₂ : SymTy} {b : sc.ctx.carrier u₁} (h : u₁.eqUpToRegions u₂ = true),
              (∃ R', splitPendingArgOK R' u u₂ = true ∨ splitPendingArgOKDag R' u u₂ = true) →
              u.hasLoans = false → (∀ ℓ', u.containsBorrowRes ℓ' = false) → spShrPointeeHasBorrowsFalse u u₁ →
              EvalSymVal krate opaqueAdts sc.ctx sglobSig Ω vals u u₁ b →
              EvalSymVal krate opaqueAdts sc.ctx sglobSig Ω vals u u₂ (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions h)) b)) →
            t₁.length = t₂.length → us.length = t₂.length →
            (∀ p ∈ t₁.zip t₂, p.1.eqUpToRegions p.2 = true) →
            (∀ p ∈ us.zip t₂, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true) →
            (∀ u ∈ us, u.hasLoans = false) → (∀ u ∈ us, ∀ ℓ', u.containsBorrowRes ℓ' = false) →
            (us.length = t₁.length ∧ ∀ p ∈ us.zip t₁, spShrPointeeHasBorrowsFalse p.1 p.2) →
            (hc : rightProdType (t₁.map sc.ctx.carrier) = rightProdType (t₂.map sc.ctx.carrier)) →
            EvalSymValTuple krate opaqueAdts sc.ctx sglobSig Ω vals us t₁ tup →
            EvalSymValTuple krate opaqueAdts sc.ctx sglobSig Ω vals us t₂ (cast hc tup) := by
          intro us t₁ t₂ tup hih hlt12 hlu hz_t hso_u hnl_u hnr_u hsh_u hc e1
          induction t₁ generalizing us t₂ with
          | nil =>
            cases t₂ with | cons _ _ => simp at hlt12 | nil =>
              cases us with | cons _ _ => simp at hlu | nil => cases e1; exact .nil
          | cons a as iha =>
            cases t₂ with | nil => simp at hlt12 | cons b bs =>
              cases us with | nil => simp at hlu | cons u us =>
                have heq_ab := hz_t (a, b) (.head _)
                have hc_hd := sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq_ab)
                cases as with
                | nil =>
                  cases bs with | cons _ _ => simp at hlt12 | nil =>
                    cases us with | cons _ _ => simp at hlu | nil =>
                      cases e1 with | single ha =>
                        have hcast : cast hc a_u = cast hc_hd a_u := by apply eq_of_heq; exact (cast_heq _ _).trans (cast_heq _ _).symm
                        rw [hcast]
                        exact .single (hih u (.head _) heq_ab ⟨R, hso_u _ (.head _)⟩ (hnl_u u (.head _)) (hnr_u u (.head _)) (hsh_u.2 _ (.head _)) ha)
                | cons a₂ as₂ =>
                  cases bs with | nil => simp at hlt12 | cons b₂ bs₂ =>
                    cases us with | nil => simp at hlu | cons u₂ us₂ =>
                      cases e1 with | cons hhd htl =>
                        have hc_tl : rightProdType ((a₂ :: as₂).map sc.ctx.carrier) = rightProdType ((b₂ :: bs₂).map sc.ctx.carrier) :=
                          (sc.ctx.carrier_tuple _).symm.trans ((sc.ctx.carrier_eq_of_eraseSlotTy_eq (by
                            simp only [SymTy.eraseSlotTy, map_attach_eq_core, List.map_cons]; congr 1; congr 1
                            exact sp_hooks_eraseSlotTy_eq_of_eqUpToRegions (SymTy.eqUpToRegionsList_iff_zip.mpr ⟨Nat.succ.inj hlt12, fun q hq => hz_t q (.tail _ hq)⟩))).trans (sc.ctx.carrier_tuple _))
                        have hcast : cast hc (a₁_u, rest_u) = (cast hc_hd a₁_u, cast hc_tl rest_u) := by
                          apply eq_of_heq; exact (cast_heq _ _).trans (by
                            have h1 := cast_heq hc_hd a₁_u; have h2 := cast_heq hc_tl rest_u
                            cases hc_hd; cases hc_tl; rfl)
                        rw [hcast]
                        exact .cons
                          (hih u (.head _) heq_ab ⟨R, hso_u _ (.head _)⟩ (hnl_u u (.head _)) (hnr_u u (.head _)) (hsh_u.2 _ (.head _)) hhd)
                          (iha (fun q hq => hih q (.tail _ hq)) (Nat.succ.inj hlt12) (Nat.succ.inj hlu)
                            (fun q hq => hz_t q (.tail _ hq)) (fun q hq => hso_u q (.tail _ hq))
                            (fun q hq => hnl_u q (.tail _ hq)) (fun q hq => hnr_u q (.tail _ hq))
                            ⟨Nat.succ.inj hsh_u.1, fun q hq => hsh_u.2 q (.tail _ hq)⟩ hc_tl htl)
        have htup' := htup_tr vs ts₁ ts₂ tup (fun u hu => ih u hu) hlt hlen hzip hso hnl' hnr' hsh hcar_l htup
        have hcast : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq)) a₁ =
            cast (sc.ctx.carrier_tuple ts₂).symm (cast hcar_l tup) := by
          rw [ha₁]; apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
        rw [hcast]; exact .tuple htup' (sc.ctx.carrier_tuple ts₂) rfl
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | array et es ih =>
    intro τ₁ τ₂ a₁ heq ⟨R, hok⟩ hnl hnr hsh hev
    obtain ⟨el₂, len, rfl, hlen⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.1 et es rfl
    cases τ₁ with
    | array el₁ len₁ =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨rfl, heq_el⟩
      have hso : ∀ e ∈ es, splitPendingArgOK R e el₂ = true ∨ splitPendingArgOKDag R e el₂ = true := fun e he => by
        rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, he⟩ (List.mem_attach _ _))
      have hnl' : ∀ f ∈ es, f.hasLoans = false := fun f hf => by
        rw [SymVal.hasLoans, List.any_eq_false] at hnl; exact Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf⟩ (List.mem_attach _ _) ht
      have hnr' : ∀ f ∈ es, ∀ ℓ', f.containsBorrowRes ℓ' = false := fun f hf ℓ' => by
        have h := hnr ℓ'; rw [SymVal.containsBorrowRes, List.any_eq_false] at h; exact Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) ht
      cases hev with
      | array heq_et _ helems =>
        have hcar_el := sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq_el)
        have hlist : ∀ (gs : List SymVal) (xs : List (sc.ctx.carrier el₁)),
            (∀ g ∈ gs, g ∈ es) → EvalSymValList krate opaqueAdts sc.ctx sglobSig Ω vals gs el₁ xs →
            EvalSymValList krate opaqueAdts sc.ctx sglobSig Ω vals gs el₂ (xs.map (cast hcar_el)) := by
          intro gs xs hsub hel; induction hel with
          | nil => exact .nil _
          | cons hhd _ ih_l =>
            have hg := hsub _ (.head _)
            exact .cons (ih _ hg heq_el ⟨R, hso _ hg⟩ (hnl' _ hg) (hnr' _ hg) (hsh _ hg) hhd) (ih_l fun z hz => hsub z (.tail _ hz))
        have heq_list : List (sc.ctx.carrier el₁) = List (sc.ctx.carrier el₂) := congrArg List hcar_el
        have hcast : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions (by rw [SymTy.eqUpToRegions.eq_def]; simp [heq_el])))
            (cast (sc.ctx.carrier_array el₁ len₁).symm _) =
            cast (sc.ctx.carrier_array el₂ len₁).symm (List.map (cast hcar_el) _) := by
          apply eq_of_heq
          have hm : HEq _ (List.map (cast hcar_el) _) := by cases hcar_el; simp; exact .rfl
          exact (cast_heq _ _).trans ((cast_heq _ _).trans (hm.trans (cast_heq _ _).symm))
        rw [hcast]; exact .array (sp_hooks_eqUpToRegions_trans heq_et heq_el) hlen (hlist es _ (fun _ h => h) helems)
      | sliceAsArray _ _ _ => cases hok with | inl h => simp [splitPendingArgOK] at h | inr h => simp [splitPendingArgOKDag] at h
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | slice et es ih =>
    intro τ₁ τ₂ a₁ heq ⟨R, hok⟩ hnl hnr hsh hev
    obtain ⟨el₂, rfl⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.2 et es rfl
    cases τ₁ with
    | slice el₁ =>
      rw [SymTy.eqUpToRegions.eq_def] at heq
      have hso : ∀ e ∈ es, splitPendingArgOK R e el₂ = true ∨ splitPendingArgOKDag R e el₂ = true := fun e he => by
        rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨e, he⟩ (List.mem_attach _ _))
      have hnl' : ∀ f ∈ es, f.hasLoans = false := fun f hf => by
        rw [SymVal.hasLoans, List.any_eq_false] at hnl; exact Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf⟩ (List.mem_attach _ _) ht
      have hnr' : ∀ f ∈ es, ∀ ℓ', f.containsBorrowRes ℓ' = false := fun f hf ℓ' => by
        have h := hnr ℓ'; rw [SymVal.containsBorrowRes, List.any_eq_false] at h; exact Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) ht
      cases hev with
      | slice heq_et helems =>
        have hcar_el := sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq)
        have hlist : ∀ (gs : List SymVal) (xs : List (sc.ctx.carrier el₁)),
            (∀ g ∈ gs, g ∈ es) → EvalSymValList krate opaqueAdts sc.ctx sglobSig Ω vals gs el₁ xs →
            EvalSymValList krate opaqueAdts sc.ctx sglobSig Ω vals gs el₂ (xs.map (cast hcar_el)) := by
          intro gs xs hsub hel; induction hel with
          | nil => exact .nil _
          | cons hhd _ ih_l =>
            have hg := hsub _ (.head _)
            exact .cons (ih _ hg heq ⟨R, hso _ hg⟩ (hnl' _ hg) (hnr' _ hg) (hsh _ hg) hhd) (ih_l fun z hz => hsub z (.tail _ hz))
        have hcast : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq))
            (cast (sc.ctx.carrier_slice el₁).symm _) =
            cast (sc.ctx.carrier_slice el₂).symm (List.map (cast hcar_el) _) := by
          apply eq_of_heq
          have hm : HEq _ (List.map (cast hcar_el) _) := by cases hcar_el; simp; exact .rfl
          exact (cast_heq _ _).trans ((cast_heq _ _).trans (hm.trans (cast_heq _ _).symm))
        rw [hcast]; exact .slice (sp_hooks_eqUpToRegions_trans heq_et heq) (hlist es _ (fun _ h => h) helems)
      | arrayAsSlice _ _ => cases hok with | inl h => simp [splitPendingArgOK] at h | inr h => simp [splitPendingArgOKDag] at h
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq

private theorem sph_ownValShrOnlyCoreFalse_congr_eqUpToRegions
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (L : LLBC.Loan → LLBC.Loan) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ₁ τ₂ : SymTy),
      τ₁.eqUpToRegions τ₂ = true →
      ownValShrOnlyCore sc.env L Γ_symB S γt false F v τ₁ ⊢@{IProp GF}
        ownValShrOnlyCore sc.env L Γ_symB S γt false F v τ₂ := by
  have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (u₁ u₂ : List SymTy),
      (∀ g ∈ gs, ∀ F'' a b, a.eqUpToRegions b = true →
        ownValShrOnlyCore sc.env L Γ_symB S γt false F'' g a ⊢@{IProp GF} ownValShrOnlyCore sc.env L Γ_symB S γt false F'' g b) →
      u₁.length = u₂.length → (∀ p ∈ u₁.zip u₂, p.1.eqUpToRegions p.2 = true) →
      ownValShrOnlyListCore sc.env L Γ_symB S γt false F' k gs u₁ ⊢@{IProp GF}
        ownValShrOnlyListCore sc.env L Γ_symB S γt false F' k gs u₂ := by
    intro F' k gs; induction gs generalizing k with
    | nil => intro u₁ u₂ _ hl _; cases u₁ <;> cases u₂ <;> rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
    | cons g gs ihg =>
      intro u₁ u₂ hih hl hzu; cases u₁ <;> cases u₂ <;> try (rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; exact .rfl)
      rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
      exact BI.sep_mono (hih g (.head _) (F'.atIdx k) _ _ (hzu _ (.head _)))
        (ihg (k + 1) _ _ (fun z hzm => hih z (.tail _ hzm)) (Nat.succ.inj hl) (fun q hq => hzu q (.tail _ hq)))
  intro F v; induction v using SymVal.ind generalizing F with
  | symB _ _ => intro _ _ _; rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; exact .rfl
  | bool _ | int _ _ | char _ | fnDef _ | sym _ _ | loanMut _ _ | boxDerefPtr _ _ | borrowFake _ | ignored _ | bot _ =>
    intro _ _ _; rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]
  | borrowShr _ _ | borrowRes _ _ =>
    intro τ₁ τ₂ heq
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, cspi_ovsStripPatterns_eq]
    have hsp : (ovsStripPatternsCore τ₁).eqUpToRegions (ovsStripPatternsCore τ₂) = true := by
      clear F; induction τ₁ generalizing τ₂ with
      | pattern b₁ _ ih => cases τ₂ with | pattern b₂ _ => rw [SymTy.eqUpToRegions.eq_def] at heq; exact ih (by simpa using heq.1) | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
      | _ => cases τ₂ <;> first | exact heq | (rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq)
    cases h1 : ovsStripPatternsCore τ₁ <;> cases h2 : ovsStripPatternsCore τ₂ <;> rw [h1, h2] at hsp <;> try (rw [SymTy.eqUpToRegions.eq_def] at hsp; cases hsp)
    all_goals try exact .rfl
    · rw [SymTy.eqUpToRegions.eq_def] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp; cases hsp.1.2; exact .rfl
    · rw [SymTy.eqUpToRegions.eq_def] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp; cases hsp.1.2; exact .rfl
  | loanShr ℓ snap ih =>
    intro τ₁ τ₂ heq; rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]
    cases hS : S.get? (L ℓ) with
    | none => exact ih F.atInner τ₁ τ₂ heq
    | some e => dsimp only; split; exact .rfl; exact ih F.atInner τ₁ τ₂ heq
  | box inner ih =>
    intro τ₁ τ₂ heq
    have hsp : (ovsStripPatternsCore τ₁).eqUpToRegions (ovsStripPatternsCore τ₂) = true := by
      clear F; induction τ₁ generalizing τ₂ with
      | pattern b₁ _ ih' => cases τ₂ with | pattern b₂ _ => rw [SymTy.eqUpToRegions.eq_def] at heq; exact ih' (by simpa using heq.1) | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
      | _ => cases τ₂ <;> first | exact heq | (rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq)
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, cspi_ovsStripPatterns_eq]
    cases h1 : ovsStripPatternsCore τ₁ <;> cases h2 : ovsStripPatternsCore τ₂ <;> rw [h1, h2] at hsp <;> try (rw [SymTy.eqUpToRegions.eq_def] at hsp; cases hsp)
    all_goals try exact .rfl
    · rw [SymTy.eqUpToRegions.eq_def] at hsp; exact ih F.atInner _ _ hsp
  | borrowMut _ inner ih =>
    intro τ₁ τ₂ heq
    have hsp : (ovsStripPatternsCore τ₁).eqUpToRegions (ovsStripPatternsCore τ₂) = true := by
      clear F; induction τ₁ generalizing τ₂ with
      | pattern b₁ _ ih' => cases τ₂ with | pattern b₂ _ => rw [SymTy.eqUpToRegions.eq_def] at heq; exact ih' (by simpa using heq.1) | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
      | _ => cases τ₂ <;> first | exact heq | (rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq)
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, cspi_ovsStripPatterns_eq]
    cases h1 : ovsStripPatternsCore τ₁ <;> cases h2 : ovsStripPatternsCore τ₂ <;> rw [h1, h2] at hsp <;> try (rw [SymTy.eqUpToRegions.eq_def] at hsp; cases hsp)
    all_goals try exact .rfl
    · rw [SymTy.eqUpToRegions.eq_def] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp
      cases hsp.1.2; exact ih F.atInner _ _ hsp.2
  | tuple fs ih =>
    intro τ₁ τ₂ heq
    have hsp : (ovsStripPatternsCore τ₁).eqUpToRegions (ovsStripPatternsCore τ₂) = true := by
      clear F; induction τ₁ generalizing τ₂ with
      | pattern b₁ _ ih' => cases τ₂ with | pattern b₂ _ => rw [SymTy.eqUpToRegions.eq_def] at heq; exact ih' (by simpa using heq.1) | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
      | _ => cases τ₂ <;> first | exact heq | (rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq)
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, cspi_ovsStripPatterns_eq]
    cases h1 : ovsStripPatternsCore τ₁ <;> cases h2 : ovsStripPatternsCore τ₂ <;> rw [h1, h2] at hsp <;> try (rw [SymTy.eqUpToRegions.eq_def] at hsp; cases hsp)
    all_goals try exact .rfl
    · rw [SymTy.eqUpToRegions.eq_def] at hsp; obtain ⟨hlt, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp hsp
      exact hlist F 0 fs _ _ (fun g hg => ih g hg) hlt hz
    · rw [SymTy.eqUpToRegions.eq_def] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp
      rcases hsp with ⟨⟨⟨⟨rfl, _⟩, hts⟩, rfl⟩, htrs⟩
      cases hf₁ : structFieldSymTys? sc.env.krate _ _ _ _ _ with
      | none => exact .rfl
      | some fTys₁ =>
        obtain ⟨fTys₂, hf₂, hlen, hz⟩ := sp_structFieldSymTys?_eqUpToRegions sc.env.krate _
          (SymTy.eqUpToRegionsList_iff_zip.mpr (by obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp hts; exact ⟨hl.symm, fun p hp => sp_hooks_eqUpToRegions_symm (hz (p.2, p.1) (List.mem_zip_swap hp))⟩))
          (SymTraitRef.eqUpToRegionsList_iff_zip.mpr (by obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToRegionsList_iff_zip.mp htrs; exact ⟨hl.symm, fun p hp => sp_hooks_eqUpToRegions_symm_tr (hz (p.2, p.1) (List.mem_zip_swap hp))⟩))
          hf₁
        rw [hf₂]; exact hlist F 0 fs fTys₁ fTys₂ (fun g hg => ih g hg) hlen (fun p hp => sp_hooks_eqUpToRegions_symm (hz (p.2, p.1) (List.mem_zip_swap hp)))
  | variant tyId vid disc fs ih =>
    intro τ₁ τ₂ heq
    have hsp : (ovsStripPatternsCore τ₁).eqUpToRegions (ovsStripPatternsCore τ₂) = true := by
      clear F; induction τ₁ generalizing τ₂ with
      | pattern b₁ _ ih' => cases τ₂ with | pattern b₂ _ => rw [SymTy.eqUpToRegions.eq_def] at heq; exact ih' (by simpa using heq.1) | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
      | _ => cases τ₂ <;> first | exact heq | (rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq)
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, cspi_ovsStripPatterns_eq]
    cases h1 : ovsStripPatternsCore τ₁ <;> cases h2 : ovsStripPatternsCore τ₂ <;> rw [h1, h2] at hsp <;> try (rw [SymTy.eqUpToRegions.eq_def] at hsp; cases hsp)
    all_goals try exact .rfl
    · rw [SymTy.eqUpToRegions.eq_def] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp
      rcases hsp with ⟨⟨⟨⟨rfl, _⟩, hts⟩, rfl⟩, htrs⟩; split; ·
        cases hv₁ : enumVariantFieldSymTys? sc.env.krate tyId vid disc _ _ _ _ with
        | none => exact .rfl
        | some vTys₁ =>
          obtain ⟨vTys₂, hv₂, hlen, hz⟩ := sp_enumVariantFieldSymTys?_eqUpToRegions sc.env.krate tyId vid disc
            (SymTy.eqUpToRegionsList_iff_zip.mpr (by obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp hts; exact ⟨hl.symm, fun p hp => sp_hooks_eqUpToRegions_symm (hz (p.2, p.1) (List.mem_zip_swap hp))⟩))
            (SymTraitRef.eqUpToRegionsList_iff_zip.mpr (by obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToRegionsList_iff_zip.mp htrs; exact ⟨hl.symm, fun p hp => sp_hooks_eqUpToRegions_symm_tr (hz (p.2, p.1) (List.mem_zip_swap hp))⟩))
            hv₁
          rw [hv₂]; exact hlist F 0 fs vTys₁ vTys₂ (fun g hg => ih g hg) hlen (fun p hp => sp_hooks_eqUpToRegions_symm (hz (p.2, p.1) (List.mem_zip_swap hp)))
      · exact .rfl
  | array _ es ih =>
    intro τ₁ τ₂ heq
    have hsp : (ovsStripPatternsCore τ₁).eqUpToRegions (ovsStripPatternsCore τ₂) = true := by
      clear F; induction τ₁ generalizing τ₂ with
      | pattern b₁ _ ih' => cases τ₂ with | pattern b₂ _ => rw [SymTy.eqUpToRegions.eq_def] at heq; exact ih' (by simpa using heq.1) | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
      | _ => cases τ₂ <;> first | exact heq | (rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq)
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, cspi_ovsStripPatterns_eq]
    cases h1 : ovsStripPatternsCore τ₁ <;> cases h2 : ovsStripPatternsCore τ₂ <;> rw [h1, h2] at hsp <;> try (rw [SymTy.eqUpToRegions.eq_def] at hsp; cases hsp)
    all_goals try exact .rfl
    · rw [SymTy.eqUpToRegions.eq_def] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp
      exact hlist F 0 es (List.replicate es.length _) (List.replicate es.length _) (fun g hg => ih g hg) (by simp)
        (fun p hp => by obtain ⟨k, hk, heq_p⟩ := List.mem_iff_getElem.mp hp; simp at heq_p; rcases heq_p with ⟨rfl, rfl⟩; exact hsp.2)
  | slice _ es ih =>
    intro τ₁ τ₂ heq
    have hsp : (ovsStripPatternsCore τ₁).eqUpToRegions (ovsStripPatternsCore τ₂) = true := by
      clear F; induction τ₁ generalizing τ₂ with
      | pattern b₁ _ ih' => cases τ₂ with | pattern b₂ _ => rw [SymTy.eqUpToRegions.eq_def] at heq; exact ih' (by simpa using heq.1) | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
      | _ => cases τ₂ <;> first | exact heq | (rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq)
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, cspi_ovsStripPatterns_eq]
    cases h1 : ovsStripPatternsCore τ₁ <;> cases h2 : ovsStripPatternsCore τ₂ <;> rw [h1, h2] at hsp <;> try (rw [SymTy.eqUpToRegions.eq_def] at hsp; cases hsp)
    all_goals try exact .rfl
    · rw [SymTy.eqUpToRegions.eq_def] at hsp
      exact hlist F 0 es (List.replicate es.length _) (List.replicate es.length _) (fun g hg => ih g hg) (by simp)
        (fun p hp => by obtain ⟨k, hk, heq_p⟩ := List.mem_iff_getElem.mp hp; simp at heq_p; rcases heq_p with ⟨rfl, rfl⟩; exact hsp)
    · rw [SymTy.eqUpToRegions.eq_def] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp
      exact hlist F 0 es (List.replicate es.length _) (List.replicate es.length _) (fun g hg => ih g hg) (by simp)
        (fun p hp => by obtain ⟨k, hk, heq_p⟩ := List.mem_iff_getElem.mp hp; simp at heq_p; rcases heq_p with ⟨rfl, rfl⟩; exact hsp.2)

private theorem sph_ownValShrOnlyCore_congr_eqUpToRegions_aux
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (L : LLBC.Loan → LLBC.Loan) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (allowSymB : Bool) (F : BorShrFracMap) (v : SymVal) (τ₁ τ₂ : SymTy),
      τ₁.eqUpToRegions τ₂ = true → v.canSplitPendingMut = true →
      (∃ R, splitPendingArgOK R v τ₂ = true ∨ splitPendingArgOKDag R v τ₂ = true) →
      (allowSymB = false → v.hasNoSymB = true) →
      (allowSymB = true → SymBOrigTyOk sc.env.krate Γ_symB v τ₂) →
      ownValShrOnlyCore sc.env L Γ_symB S γt allowSymB F v τ₁ ⊢@{IProp GF}
        ownValShrOnlyCore sc.env L Γ_symB S γt allowSymB F v τ₂ := by
  intro allowSymB F v; induction v using SymVal.ind generalizing allowSymB F with
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro _ _ _ hc; simp [SymVal.canSplitPendingMut] at hc
  | variant _ _ _ _ _ | boxDerefPtr _ _ | borrowFake _ =>
    intro _ τ₂ _ _ ⟨_, hok⟩; rcases hok with h | h <;> cases τ₂ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | bool _ | int _ _ | char _ | fnDef _ | sym _ _ | loanMut _ _ =>
    intro _ _ _ _ _ _ _; rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]
  | borrowShr ℓ _ =>
    intro τ₁ τ₂ heq _ ⟨_, hok⟩ _ _
    cases τ₂ with | ref ρ₂ i₂ kd₂ => cases kd₂ with | Mut => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Shared =>
      cases τ₁ with | ref ρ₁ i₁ kd₁ => cases kd₁ with | Mut => rw [SymTy.eqUpToRegions.eq_def] at heq; simp at heq | Shared =>
        rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, cspi_ovsStripPatterns_eq]
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | symB σ ty_s =>
    intro τ₁ τ₂ heq _ ⟨_, hok⟩ hnsb hOrig
    cases allowSymB
    · exfalso; have := hnsb rfl; simp [SymVal.hasNoSymB] at this
    · have htb : ty_s = τ₂ := by rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
      subst htb
      by_cases hbt : τ₁.hasBorrows = false
      · obtain rfl := sp_eq_of_hasBorrows_false_eqUpToRegions hbt heq; exact .rfl
      · rw [ownValShrOnlyCore.eq_def (v_sym := .symB σ ty_s), ownValShrOnlyCore.eq_def (v_sym := .symB σ ty_s)]
        dsimp only; cases hg : Γ_symB.get? σ with | none => simp [hg] | some e =>
          simp only [hg]
          exact BI.sep_mono (sph_ownValShrOnlyCoreFalse_congr_eqUpToRegions L Γ_symB S γt e.fracMap e.valSym τ₁ ty_s heq) .rfl
  | box inner ih =>
    intro τ₁ τ₂ heq hc ⟨R, hok⟩ hnsb hOrig
    cases τ₂ with | box i₂ => cases τ₁ with | box i₁ =>
      rw [SymTy.eqUpToRegions.eq_def] at heq
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, cspi_ovsStripPatterns_eq]
      exact ih allowSymB F.atInner i₁ i₂ heq (by simpa [SymVal.canSplitPendingMut] using hc)
        ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
        (fun ha => by simpa [SymVal.hasNoSymB] using hnsb ha)
        (fun ha => by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig ha)
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | borrowMut _ inner ih =>
    intro τ₁ τ₂ heq hc ⟨R, hok⟩ hnsb hOrig
    cases τ₂ with | ref ρ₂ i₂ kd₂ => cases kd₂ with | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Mut =>
      cases τ₁ with | ref ρ₁ i₁ kd₁ => cases kd₁ with | Shared => rw [SymTy.eqUpToRegions.eq_def] at heq; simp at heq | Mut =>
        rw [SymTy.eqUpToRegions.eq_def] at heq
        rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, cspi_ovsStripPatterns_eq]
        exact ih allowSymB F.atInner i₁ i₂ heq.2 (by simpa [SymVal.canSplitPendingMut] using hc)
          ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
          (fun ha => by simpa [SymVal.hasNoSymB] using hnsb ha)
          (fun ha => by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig ha)
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple fs ih =>
    intro τ₁ τ₂ heq hc ⟨R, hok⟩ hnsb hOrig
    obtain ⟨ts₂, rfl, hlen⟩ := (sp_splitPendingArgOK_container_shape hok).1 fs rfl
    cases τ₁ with | tuple ts₁ =>
      rw [SymTy.eqUpToRegions.eq_def] at heq
      obtain ⟨hlt, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp heq
      have hso : ∀ p ∈ fs.zip ts₂, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true := fun p hp => by
        have hzm : ∃ hx : p.1 ∈ fs, (⟨p.1, hx⟩, p.2) ∈ fs.attach.zip ts₂ := by
          clear heq hc hok hnsb hOrig ih hlt hz
          induction fs generalizing ts₂ with | nil => cases hp | cons x xs ihx => cases ts₂ with | nil => cases hp | cons y ys =>
            simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
            rcases hp with rfl | htl; exact ⟨.head _, .head _⟩
            obtain ⟨hx, hm⟩ := ihx htl (Nat.succ.inj hlen); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm)⟩
        rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)
      have hnsb' : allowSymB = false → ∀ f ∈ fs, f.hasNoSymB = true := fun ha f hf => by
        have h := hnsb ha; simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at h
        exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩)
      have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (u₁ u₂ : List SymTy),
          (∀ g ∈ gs, ∀ F'' a b, a.eqUpToRegions b = true → g.canSplitPendingMut = true →
            (∃ R', splitPendingArgOK R' g b = true ∨ splitPendingArgOKDag R' g b = true) →
            (allowSymB = false → g.hasNoSymB = true) → (allowSymB = true → SymBOrigTyOk sc.env.krate Γ_symB g b) →
            ownValShrOnlyCore sc.env L Γ_symB S γt allowSymB F'' g a ⊢@{IProp GF} ownValShrOnlyCore sc.env L Γ_symB S γt allowSymB F'' g b) →
          u₁.length = u₂.length → gs.length = u₂.length → (∀ p ∈ u₁.zip u₂, p.1.eqUpToRegions p.2 = true) →
          (∀ g ∈ gs, g.canSplitPendingMut = true) → (∀ p ∈ gs.zip u₂, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true) →
          (allowSymB = false → ∀ g ∈ gs, g.hasNoSymB = true) → (allowSymB = true → SymBOrigTyOkList sc.env.krate Γ_symB gs u₂) →
          ownValShrOnlyListCore sc.env L Γ_symB S γt allowSymB F' k gs u₁ ⊢@{IProp GF}
            ownValShrOnlyListCore sc.env L Γ_symB S γt allowSymB F' k gs u₂ := by
        intro F' k gs; induction gs generalizing k with
        | nil => intro u₁ u₂ _ hl hgl _ _ _ _ _; cases u₁ <;> cases u₂ <;> try simp at hl hgl; rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
        | cons g gs ihg =>
          intro u₁ u₂ hih hl hgl hzu hcg hsog hbg hOg; cases u₁ with | nil => simp at hl hgl | cons a u₁ =>
            cases u₂ with | nil => simp at hgl | cons b u₂ =>
              rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
              have hO1 : allowSymB = true → SymBOrigTyOk sc.env.krate Γ_symB g b := fun ha => by have h := hOg ha; rw [SymBOrigTyOkList.eq_def] at h; exact h.1
              have hO2 : allowSymB = true → SymBOrigTyOkList sc.env.krate Γ_symB gs u₂ := fun ha => by have h := hOg ha; rw [SymBOrigTyOkList.eq_def] at h; exact h.2
              exact BI.sep_mono (hih g (.head _) (F'.atIdx k) a b (hzu _ (.head _)) (hcg g (.head _)) ⟨R, hsog _ (.head _)⟩ (fun ha => hbg ha g (.head _)) hO1)
                (ihg (k + 1) u₁ u₂ (fun z hzm => hih z (.tail _ hzm)) (Nat.succ.inj hl) (Nat.succ.inj hgl) (fun q hq => hzu q (.tail _ hq))
                  (fun z hzm => hcg z (.tail _ hzm)) (fun q hq => hsog q (.tail _ hq)) (fun ha z hzm => hbg ha z (.tail _ hzm)) hO2)
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, cspi_ovsStripPatterns_eq]
      exact hlist F 0 fs ts₁ ts₂ (fun g hg => ih g hg allowSymB) hlt hlen hz (fun f hf => List.all_eq_true.mp hc ⟨f, hf⟩ (List.mem_attach _ _)) hso
        hnsb' (fun ha => by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig ha)
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | array _ es ih =>
    intro τ₁ τ₂ heq hc ⟨R, hok⟩ hnsb hOrig
    obtain ⟨el₂, len, rfl, _⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.1 _ es rfl
    cases τ₁ with | array el₁ len₁ =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq
      have hso : ∀ e ∈ es, splitPendingArgOK R e el₂ = true ∨ splitPendingArgOKDag R e el₂ = true := fun e he => by
        rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, he⟩ (List.mem_attach _ _))
      have hnsb' : allowSymB = false → ∀ f ∈ es, f.hasNoSymB = true := fun ha f hf => by
        have h := hnsb ha; simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at h
        exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩)
      have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal),
          (∀ g ∈ gs, ∀ F'' a b, a.eqUpToRegions b = true → g.canSplitPendingMut = true →
            (∃ R', splitPendingArgOK R' g b = true ∨ splitPendingArgOKDag R' g b = true) →
            (allowSymB = false → g.hasNoSymB = true) → (allowSymB = true → SymBOrigTyOk sc.env.krate Γ_symB g b) →
            ownValShrOnlyCore sc.env L Γ_symB S γt allowSymB F'' g a ⊢@{IProp GF} ownValShrOnlyCore sc.env L Γ_symB S γt allowSymB F'' g b) →
          (∀ g ∈ gs, g.canSplitPendingMut = true) → (∀ g ∈ gs, splitPendingArgOK R g el₂ = true ∨ splitPendingArgOKDag R g el₂ = true) →
          (allowSymB = false → ∀ g ∈ gs, g.hasNoSymB = true) → (allowSymB = true → SymBOrigTyOkList sc.env.krate Γ_symB gs (List.replicate gs.length el₂)) →
          ownValShrOnlyListCore sc.env L Γ_symB S γt allowSymB F' k gs (List.replicate gs.length el₁) ⊢@{IProp GF}
            ownValShrOnlyListCore sc.env L Γ_symB S γt allowSymB F' k gs (List.replicate gs.length el₂) := by
        intro F' k gs; induction gs generalizing k with
        | nil => intro _ _ _ _ _; rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
        | cons g gs ihg =>
          intro hih hcg hsog hbg hOg; rw [List.length_cons, List.replicate_succ, ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
          have hO1 : allowSymB = true → SymBOrigTyOk sc.env.krate Γ_symB g el₂ := fun ha => by have h := hOg ha; rw [SymBOrigTyOkList.eq_def] at h; exact h.1
          have hO2 : allowSymB = true → SymBOrigTyOkList sc.env.krate Γ_symB gs (List.replicate gs.length el₂) := fun ha => by have h := hOg ha; rw [SymBOrigTyOkList.eq_def] at h; exact h.2
          exact BI.sep_mono (hih g (.head _) (F'.atIdx k) el₁ el₂ heq.2 (hcg g (.head _)) ⟨R, hsog g (.head _)⟩ (fun ha => hbg ha g (.head _)) hO1)
            (ihg (k + 1) (fun z hzm => hih z (.tail _ hzm)) (fun z hzm => hcg z (.tail _ hzm)) (fun z hzm => hsog z (.tail _ hzm)) (fun ha z hzm => hbg ha z (.tail _ hzm)) hO2)
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, cspi_ovsStripPatterns_eq]
      exact hlist F 0 es (fun g hg => ih g hg allowSymB) (fun f hf => List.all_eq_true.mp hc ⟨f, hf⟩ (List.mem_attach _ _)) hso
        hnsb' (fun ha => by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig ha)
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | slice _ es ih =>
    intro τ₁ τ₂ heq hc ⟨R, hok⟩ hnsb hOrig
    obtain ⟨el₂, rfl⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.2 _ es rfl
    cases τ₁ with | slice el₁ =>
      rw [SymTy.eqUpToRegions.eq_def] at heq
      have hso : ∀ e ∈ es, splitPendingArgOK R e el₂ = true ∨ splitPendingArgOKDag R e el₂ = true := fun e he => by
        rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨e, he⟩ (List.mem_attach _ _))
      have hnsb' : allowSymB = false → ∀ f ∈ es, f.hasNoSymB = true := fun ha f hf => by
        have h := hnsb ha; simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at h
        exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩)
      have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal),
          (∀ g ∈ gs, ∀ F'' a b, a.eqUpToRegions b = true → g.canSplitPendingMut = true →
            (∃ R', splitPendingArgOK R' g b = true ∨ splitPendingArgOKDag R' g b = true) →
            (allowSymB = false → g.hasNoSymB = true) → (allowSymB = true → SymBOrigTyOk sc.env.krate Γ_symB g b) →
            ownValShrOnlyCore sc.env L Γ_symB S γt allowSymB F'' g a ⊢@{IProp GF} ownValShrOnlyCore sc.env L Γ_symB S γt allowSymB F'' g b) →
          (∀ g ∈ gs, g.canSplitPendingMut = true) → (∀ g ∈ gs, splitPendingArgOK R g el₂ = true ∨ splitPendingArgOKDag R g el₂ = true) →
          (allowSymB = false → ∀ g ∈ gs, g.hasNoSymB = true) → (allowSymB = true → SymBOrigTyOkList sc.env.krate Γ_symB gs (List.replicate gs.length el₂)) →
          ownValShrOnlyListCore sc.env L Γ_symB S γt allowSymB F' k gs (List.replicate gs.length el₁) ⊢@{IProp GF}
            ownValShrOnlyListCore sc.env L Γ_symB S γt allowSymB F' k gs (List.replicate gs.length el₂) := by
        intro F' k gs; induction gs generalizing k with
        | nil => intro _ _ _ _ _; rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
        | cons g gs ihg =>
          intro hih hcg hsog hbg hOg; rw [List.length_cons, List.replicate_succ, ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
          have hO1 : allowSymB = true → SymBOrigTyOk sc.env.krate Γ_symB g el₂ := fun ha => by have h := hOg ha; rw [SymBOrigTyOkList.eq_def] at h; exact h.1
          have hO2 : allowSymB = true → SymBOrigTyOkList sc.env.krate Γ_symB gs (List.replicate gs.length el₂) := fun ha => by have h := hOg ha; rw [SymBOrigTyOkList.eq_def] at h; exact h.2
          exact BI.sep_mono (hih g (.head _) (F'.atIdx k) el₁ el₂ heq (hcg g (.head _)) ⟨R, hsog g (.head _)⟩ (fun ha => hbg ha g (.head _)) hO1)
            (ihg (k + 1) (fun z hzm => hih z (.tail _ hzm)) (fun z hzm => hcg z (.tail _ hzm)) (fun z hzm => hsog z (.tail _ hzm)) (fun ha z hzm => hbg ha z (.tail _ hzm)) hO2)
      rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, cspi_ovsStripPatterns_eq]
      exact hlist F 0 es (fun g hg => ih g hg allowSymB) (fun f hf => List.all_eq_true.mp hc ⟨f, hf⟩ (List.mem_attach _ _)) hso
        hnsb' (fun ha => by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig ha)
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq

theorem sph_ownValShrOnly_congr_eqUpToRegions
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (L : LLBC.Loan → LLBC.Loan) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ₁ τ₂ : SymTy),
      τ₁.eqUpToRegions τ₂ = true → v.canSplitPendingMut = true →
      (∃ R, splitPendingArgOK R v τ₂ = true ∨ splitPendingArgOKDag R v τ₂ = true) →
      SymBOrigTyOk sc.env.krate Γ_symB v τ₂ →
      OwnValShrOnly sc.env L Γ_symB S γt F v τ₁ ⊢@{IProp GF}
        OwnValShrOnly sc.env L Γ_symB S γt F v τ₂ := fun F v τ₁ τ₂ heq hc hok hOrig =>
  sph_ownValShrOnlyCore_congr_eqUpToRegions_aux L Γ_symB S γt true F v τ₁ τ₂ heq hc hok
    (fun h => by cases h) (fun _ => hOrig)

theorem sph_nestedInnerAddrPins_of_ex_and_coh
    (krateEnv : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan) :
    ∀ (v : SymVal) (τ₁ τ₂ : SymTy) (ni₁ ni₂ : RegionVar → Nat),
      τ₁.eqUpToRegions τ₂ = true →
      (∃ R, splitPendingArgOK R v τ₂ = true ∨ splitPendingArgOKDag R v τ₂ = true) →
      (∀ ℓ_in r j ty' p_in p₀, SpNestedBorrowMutLeafAt ℓ_in r j ty' v τ₂ →
        (placePin (.loanInner (io ℓ_outer) r))[ni₂ r + j]? = some p₀ →
        ((L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝) →
      (NestedInnerAddrPinsStep (GF := GF) krateEnv L io placePin ℓ_outer ni₁ v τ₁).1 ⊢@{IProp GF}
        (NestedInnerAddrPinsStep (GF := GF) krateEnv L io placePin ℓ_outer ni₂ v τ₂).1 := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | sym _ _ | symB _ _ | borrowShr _ _ =>
    intro τ₁ τ₂ ni₁ ni₂ _ _ _
    have h1 := (sp_nestedInnerAddrPins_of_noBorrowMut (GF := GF) krateEnv L io placePin ℓ_outer _ τ₁ ni₁ (by rw [spHasBorrowMut.eq_def])).1
    have h2 := (sp_nestedInnerAddrPins_of_noBorrowMut (GF := GF) krateEnv L io placePin ℓ_outer _ τ₂ ni₂ (by rw [spHasBorrowMut.eq_def])).1
    rw [h1, h2]; exact .rfl
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ | boxDerefPtr _ _ | borrowFake _ | variant _ _ _ _ _ | loanMut _ _ =>
    intro _ τ₂ _ _ _ _ ⟨_, hok⟩ _; rcases hok with h | h <;> cases τ₂ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | box w ih =>
    intro τ₁ τ₂ ni₁ ni₂ heq ⟨R, hok⟩ hpin
    cases τ₂ with | box i₂ => cases τ₁ with | box i₁ =>
      rw [SymTy.eqUpToRegions.eq_def] at heq
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      exact ih i₁ i₂ ni₁ ni₂ heq
        ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
        fun ℓ_in r j ty' p_in p₀ hm => hpin ℓ_in r j ty' p_in p₀ (.box hm)
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | borrowMut ℓ_in w ih =>
    intro τ₁ τ₂ ni₁ ni₂ heq ⟨R, hok⟩ hpin
    cases τ₂ with | ref ρ₂ i₂ kd₂ => cases kd₂ with | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Mut =>
      cases τ₁ with | ref ρ₁ i₁ kd₁ => cases kd₁ with | Shared => rw [SymTy.eqUpToRegions.eq_def] at heq; simp at heq | Mut =>
        rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true] at heq
        have hok' : ∃ R', splitPendingArgOK R' w i₂ = true ∨ splitPendingArgOKDag R' w i₂ = true :=
          ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
        have hb_eq : i₁.hasBorrows = i₂.hasBorrows := sp_eqUpToRegions_hasBorrows heq.2
        rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only
        rw [hb_eq]
        have hhere :
            (match (placePin (.loanInner (io ℓ_outer) ρ₁))[ni₁ ρ₁]? with
             | some p_in => iprop((L ℓ_in) ↦addr p_in) | none => iprop(∃ p_in, (L ℓ_in) ↦addr p_in)) ⊢@{IProp GF}
            (match (placePin (.loanInner (io ℓ_outer) ρ₂))[ni₂ ρ₂]? with
             | some p_in => iprop((L ℓ_in) ↦addr p_in) | none => iprop(∃ p_in, (L ℓ_in) ↦addr p_in)) := by
          have hex : (match (placePin (.loanInner (io ℓ_outer) ρ₁))[ni₁ ρ₁]? with
              | some p_in => iprop((L ℓ_in) ↦addr p_in) | none => iprop(∃ p_in, (L ℓ_in) ↦addr p_in)) ⊢@{IProp GF}
              (∃ p_in, (L ℓ_in) ↦addr p_in) := by
            cases (placePin (.loanInner (io ℓ_outer) ρ₁))[ni₁ ρ₁]? with
            | some p_in => iintro H; iexists p_in; iexact H | none => exact .rfl
          refine hex.trans ?_
          cases h2 : (placePin (.loanInner (io ℓ_outer) ρ₂))[ni₂ ρ₂]? with
          | none => exact .rfl
          | some p₀ =>
            iintro ⟨%p_in, #Ha⟩
            have hp_eq : ⌜p_in = p₀⌝ := hpin ℓ_in ρ₂ 0 i₂ p_in p₀ (by rw [SpNestedBorrowMutLeafAt]; exact Or.inl ⟨rfl, rfl, rfl, rfl⟩)
              (by simpa [Nat.add_zero] using h2) $$ Ha
            icases hp_eq with %rfl; iexact Ha
        cases hbt : i₂.hasBorrows
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hhere
        · simp only [↓reduceIte]; refine BI.sep_mono hhere ?_
          exact ih i₁ i₂ (fun ρ => if ρ == ρ₁ then ni₁ ρ + 1 else ni₁ ρ) (fun ρ => if ρ == ρ₂ then ni₂ ρ + 1 else ni₂ ρ) heq.2 hok'
            fun ℓ' r j ty' p_in p₀ hm hget => by
              have hd : (if ρ₂ == r then 1 else 0) ≤ (if ρ₂ == r then 1 else 0) + j := Nat.le_add_right _ _
              have hleaf : SpNestedBorrowMutLeafAt ℓ' r ((if ρ₂ == r then 1 else 0) + j) ty' (.borrowMut ℓ_in w) (.ref ρ₂ i₂ .Mut) := by
                rw [SpNestedBorrowMutLeafAt]; right; refine ⟨hbt, hd, ?_⟩; simpa using hm
              have hget' : (placePin (.loanInner (io ℓ_outer) r))[ni₂ r + ((if ρ₂ == r then 1 else 0) + j)]? = some p₀ := by
                by_cases hrr : ρ₂ = r
                · subst hrr; simp only [beq_self_eq_true, ↓reduceIte] at hget ⊢; rw [show ni₂ ρ₂ + (1 + j) = ni₂ ρ₂ + 1 + j by omega]; exact hget
                · have hbf : (ρ₂ == r) = false := beq_false_of_ne hrr
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hget ⊢; exact hget
              exact hpin ℓ' r _ ty' p_in p₀ hleaf hget'
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple fs ih =>
    intro τ₁ τ₂ ni₁ ni₂ heq ⟨R, hok⟩ hpin
    obtain ⟨ts₂, rfl, hlen⟩ := (sp_splitPendingArgOK_container_shape hok).1 fs rfl
    cases τ₁ with | tuple ts₁ =>
      rw [SymTy.eqUpToRegions.eq_def] at heq
      obtain ⟨hlt, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp heq
      have hso : ∀ p ∈ fs.zip ts₂, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true := fun p hp => by
        have hzm : ∃ hx : p.1 ∈ fs, (⟨p.1, hx⟩, p.2) ∈ fs.attach.zip ts₂ := by
          clear heq hok hpin ih hlt hz
          induction fs generalizing ts₂ with | nil => cases hp | cons x xs ihx => cases ts₂ with | nil => cases hp | cons y ys =>
            simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
            rcases hp with rfl | htl; exact ⟨.head _, .head _⟩
            obtain ⟨hx, hm⟩ := ihx htl (Nat.succ.inj hlen); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm)⟩
        rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)
      have hlist : ∀ (gs : List SymVal) (u₁ u₂ : List SymTy) (m₁ m₂ : RegionVar → Nat),
          (∀ g ∈ gs, ∀ a b na nb, a.eqUpToRegions b = true → (∃ R', splitPendingArgOK R' g b = true ∨ splitPendingArgOKDag R' g b = true) →
            (∀ ℓ_in r j ty' p_in p₀, SpNestedBorrowMutLeafAt ℓ_in r j ty' g b → (placePin (.loanInner (io ℓ_outer) r))[nb r + j]? = some p₀ →
              ((L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝) →
            (NestedInnerAddrPinsStep (GF := GF) krateEnv L io placePin ℓ_outer na g a).1 ⊢@{IProp GF}
              (NestedInnerAddrPinsStep (GF := GF) krateEnv L io placePin ℓ_outer nb g b).1) →
          u₁.length = u₂.length → gs.length = u₂.length → (∀ p ∈ u₁.zip u₂, p.1.eqUpToRegions p.2 = true) →
          (∀ p ∈ gs.zip u₂, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true) →
          (∀ ℓ_in r j ty' p_in p₀, (∃ k (hlt_g : k < gs.length) (hlt_u : k < u₂.length),
              let preSum := (((gs.take k).attach.zip (u₂.take k)).map fun p => spNestedMutCount r p.1.1 p.2).sum
              preSum ≤ j ∧ SpNestedBorrowMutLeafAt ℓ_in r (j - preSum) ty' (gs[k]) (u₂[k])) →
            (placePin (.loanInner (io ℓ_outer) r))[m₂ r + j]? = some p₀ → ((L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝) →
          (NestedInnerAddrPinsList (GF := GF) krateEnv L io placePin ℓ_outer m₁ gs u₁).1 ⊢@{IProp GF}
            (NestedInnerAddrPinsList (GF := GF) krateEnv L io placePin ℓ_outer m₂ gs u₂).1 := by
        intro gs; induction gs with
        | nil => intro u₁ u₂ _ _ _ hl hgl _ _ _; cases u₁ <;> cases u₂ <;> try simp at hl hgl; rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]
        | cons g gs ihg =>
          intro u₁ u₂ m₁ m₂ hih hl hgl hzu hsog hpin'; cases u₁ with | nil => simp at hl hgl | cons a u₁ =>
            cases u₂ with | nil => simp at hgl | cons b u₂ =>
              rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; dsimp only
              have hhd := hih g (.head _) a b m₁ m₂ (hzu _ (.head _)) ⟨R, hsog _ (.head _)⟩ fun ℓ_in r j ty' p_in p₀ hm hget =>
                hpin' ℓ_in r j ty' p_in p₀ ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, by simp, by simpa using hm⟩ hget
              have hni2 := sp_nestedMutCount_eq_pin_count (GF := GF) krateEnv L io placePin ℓ_outer g b m₂ ⟨R, hsog _ (.head _)⟩
              have htl := ihg u₁ u₂ _ _ (fun z hzm => hih z (.tail _ hzm)) (Nat.succ.inj hl) (Nat.succ.inj hgl)
                (fun q hq => hzu q (.tail _ hq)) (fun q hq => hsog q (.tail _ hq)) fun ℓ_in r j ty' p_in p₀ ⟨k, hk1, hk2, hpre, hm⟩ hget => by
                  rw [hni2] at hget; dsimp only at hget
                  have hpre_full : (((List.take (k + 1) (g :: gs)).attach.zip (List.take (k + 1) (b :: u₂))).map fun p => spNestedMutCount r p.1.1 p.2).sum =
                      spNestedMutCount r g b + (((gs.take k).attach.zip (u₂.take k)).map fun p => spNestedMutCount r p.1.1 p.2).sum := by
                    simp only [List.take_succ_cons, List.attach_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, List.zip_map_left, List.map_map]; rfl
                  have hget' : (placePin (.loanInner (io ℓ_outer) r))[m₂ r + (spNestedMutCount r g b + j)]? = some p₀ := by
                    rw [← Nat.add_assoc]; exact hget
                  refine hpin' ℓ_in r (spNestedMutCount r g b + j) ty' p_in p₀
                    ⟨k + 1, Nat.succ_lt_succ hk1, Nat.succ_lt_succ hk2, by rw [hpre_full]; omega, ?_⟩ hget'
                  rw [hpre_full, show spNestedMutCount r g b + j - (spNestedMutCount r g b +
                    (((gs.take k).attach.zip (u₂.take k)).map fun p => spNestedMutCount r p.1.1 p.2).sum) =
                    j - (((gs.take k).attach.zip (u₂.take k)).map fun p => spNestedMutCount r p.1.1 p.2).sum by omega]
                  exact hm
              exact BI.sep_mono hhd htl
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only
      exact hlist fs ts₁ ts₂ ni₁ ni₂ ih hlt hlen hz hso fun ℓ_in r j ty' p_in p₀ hex hget => by
        refine hpin ℓ_in r j ty' p_in p₀ ?_ hget; rw [SpNestedBorrowMutLeafAt]; exact hex
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | array _ es ih =>
    intro τ₁ τ₂ ni₁ ni₂ heq ⟨R, hok⟩ hpin
    obtain ⟨el₂, len, rfl, _⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.1 _ es rfl
    cases τ₁ with | array el₁ len₁ =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq
      have hso : ∀ e ∈ es, splitPendingArgOK R e el₂ = true ∨ splitPendingArgOKDag R e el₂ = true := fun e he => by
        rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, he⟩ (List.mem_attach _ _))
      have hlist : ∀ (gs : List SymVal) (m₁ m₂ : RegionVar → Nat),
          (∀ g ∈ gs, ∀ a b na nb, a.eqUpToRegions b = true → (∃ R', splitPendingArgOK R' g b = true ∨ splitPendingArgOKDag R' g b = true) →
            (∀ ℓ_in r j ty' p_in p₀, SpNestedBorrowMutLeafAt ℓ_in r j ty' g b → (placePin (.loanInner (io ℓ_outer) r))[nb r + j]? = some p₀ →
              ((L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝) →
            (NestedInnerAddrPinsStep (GF := GF) krateEnv L io placePin ℓ_outer na g a).1 ⊢@{IProp GF}
              (NestedInnerAddrPinsStep (GF := GF) krateEnv L io placePin ℓ_outer nb g b).1) →
          (∀ g ∈ gs, splitPendingArgOK R g el₂ = true ∨ splitPendingArgOKDag R g el₂ = true) →
          (∀ ℓ_in r j ty' p_in p₀, (∃ k (hlt_g : k < gs.length),
              let preSum := ((gs.take k).attach.map fun p => spNestedMutCount r p.1 el₂).sum
              preSum ≤ j ∧ SpNestedBorrowMutLeafAt ℓ_in r (j - preSum) ty' (gs[k]) el₂) →
            (placePin (.loanInner (io ℓ_outer) r))[m₂ r + j]? = some p₀ → ((L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝) →
          (NestedInnerAddrPinsList (GF := GF) krateEnv L io placePin ℓ_outer m₁ gs (gs.map fun _ => el₁)).1 ⊢@{IProp GF}
            (NestedInnerAddrPinsList (GF := GF) krateEnv L io placePin ℓ_outer m₂ gs (gs.map fun _ => el₂)).1 := by
        intro gs; induction gs with
        | nil => intro _ _ _ _ _; simp [NestedInnerAddrPinsList]
        | cons g gs ihg =>
          intro m₁ m₂ hih hsog hpin'; simp only [List.map_cons]; rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; dsimp only
          have hhd := hih g (.head _) el₁ el₂ m₁ m₂ heq.2 ⟨R, hsog g (.head _)⟩ fun ℓ_in r j ty' p_in p₀ hm hget =>
            hpin' ℓ_in r j ty' p_in p₀ ⟨0, Nat.zero_lt_succ _, by simp, by simpa using hm⟩ hget
          have hni2 := sp_nestedMutCount_eq_pin_count (GF := GF) krateEnv L io placePin ℓ_outer g el₂ m₂ ⟨R, hsog g (.head _)⟩
          have htl := ihg _ _ (fun z hzm => hih z (.tail _ hzm)) (fun z hzm => hsog z (.tail _ hzm)) fun ℓ_in r j ty' p_in p₀ ⟨k, hk1, hpre, hm⟩ hget => by
            rw [hni2] at hget; dsimp only at hget
            have hpre_full : (((List.take (k + 1) (g :: gs)).attach).map fun p => spNestedMutCount r p.1 el₂).sum =
                spNestedMutCount r g el₂ + ((gs.take k).attach.map fun p => spNestedMutCount r p.1 el₂).sum := by
              simp only [List.take_succ_cons, List.attach_cons, List.map_cons, List.sum_cons, List.map_map]; rfl
            have hget' : (placePin (.loanInner (io ℓ_outer) r))[m₂ r + (spNestedMutCount r g el₂ + j)]? = some p₀ := by
              rw [← Nat.add_assoc]; exact hget
            refine hpin' ℓ_in r (spNestedMutCount r g el₂ + j) ty' p_in p₀
              ⟨k + 1, Nat.succ_lt_succ hk1, by rw [hpre_full]; omega, ?_⟩ hget'
            rw [hpre_full, show spNestedMutCount r g el₂ + j - (spNestedMutCount r g el₂ +
              ((gs.take k).attach.map fun p => spNestedMutCount r p.1 el₂).sum) =
              j - ((gs.take k).attach.map fun p => spNestedMutCount r p.1 el₂).sum by omega]
            exact hm
          exact BI.sep_mono hhd htl
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only
      exact hlist es ni₁ ni₂ ih hso fun ℓ_in r j ty' p_in p₀ hex hget => by
        refine hpin ℓ_in r j ty' p_in p₀ ?_ hget; rw [SpNestedBorrowMutLeafAt]; exact hex
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | slice _ es ih =>
    intro τ₁ τ₂ ni₁ ni₂ heq ⟨R, hok⟩ hpin
    obtain ⟨el₂, rfl⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.2 _ es rfl
    cases τ₁ with | slice el₁ =>
      rw [SymTy.eqUpToRegions.eq_def] at heq
      have hso : ∀ e ∈ es, splitPendingArgOK R e el₂ = true ∨ splitPendingArgOKDag R e el₂ = true := fun e he => by
        rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨e, he⟩ (List.mem_attach _ _))
      have hlist : ∀ (gs : List SymVal) (m₁ m₂ : RegionVar → Nat),
          (∀ g ∈ gs, ∀ a b na nb, a.eqUpToRegions b = true → (∃ R', splitPendingArgOK R' g b = true ∨ splitPendingArgOKDag R' g b = true) →
            (∀ ℓ_in r j ty' p_in p₀, SpNestedBorrowMutLeafAt ℓ_in r j ty' g b → (placePin (.loanInner (io ℓ_outer) r))[nb r + j]? = some p₀ →
              ((L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝) →
            (NestedInnerAddrPinsStep (GF := GF) krateEnv L io placePin ℓ_outer na g a).1 ⊢@{IProp GF}
              (NestedInnerAddrPinsStep (GF := GF) krateEnv L io placePin ℓ_outer nb g b).1) →
          (∀ g ∈ gs, splitPendingArgOK R g el₂ = true ∨ splitPendingArgOKDag R g el₂ = true) →
          (∀ ℓ_in r j ty' p_in p₀, (∃ k (hlt_g : k < gs.length),
              let preSum := ((gs.take k).attach.map fun p => spNestedMutCount r p.1 el₂).sum
              preSum ≤ j ∧ SpNestedBorrowMutLeafAt ℓ_in r (j - preSum) ty' (gs[k]) el₂) →
            (placePin (.loanInner (io ℓ_outer) r))[m₂ r + j]? = some p₀ → ((L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝) →
          (NestedInnerAddrPinsList (GF := GF) krateEnv L io placePin ℓ_outer m₁ gs (gs.map fun _ => el₁)).1 ⊢@{IProp GF}
            (NestedInnerAddrPinsList (GF := GF) krateEnv L io placePin ℓ_outer m₂ gs (gs.map fun _ => el₂)).1 := by
        intro gs; induction gs with
        | nil => intro _ _ _ _ _; simp [NestedInnerAddrPinsList]
        | cons g gs ihg =>
          intro m₁ m₂ hih hsog hpin'; simp only [List.map_cons]; rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; dsimp only
          have hhd := hih g (.head _) el₁ el₂ m₁ m₂ heq ⟨R, hsog g (.head _)⟩ fun ℓ_in r j ty' p_in p₀ hm hget =>
            hpin' ℓ_in r j ty' p_in p₀ ⟨0, Nat.zero_lt_succ _, by simp, by simpa using hm⟩ hget
          have hni2 := sp_nestedMutCount_eq_pin_count (GF := GF) krateEnv L io placePin ℓ_outer g el₂ m₂ ⟨R, hsog g (.head _)⟩
          have htl := ihg _ _ (fun z hzm => hih z (.tail _ hzm)) (fun z hzm => hsog z (.tail _ hzm)) fun ℓ_in r j ty' p_in p₀ ⟨k, hk1, hpre, hm⟩ hget => by
            rw [hni2] at hget; dsimp only at hget
            have hpre_full : (((List.take (k + 1) (g :: gs)).attach).map fun p => spNestedMutCount r p.1 el₂).sum =
                spNestedMutCount r g el₂ + ((gs.take k).attach.map fun p => spNestedMutCount r p.1 el₂).sum := by
              simp only [List.take_succ_cons, List.attach_cons, List.map_cons, List.sum_cons, List.map_map]; rfl
            have hget' : (placePin (.loanInner (io ℓ_outer) r))[m₂ r + (spNestedMutCount r g el₂ + j)]? = some p₀ := by
              rw [← Nat.add_assoc]; exact hget
            refine hpin' ℓ_in r (spNestedMutCount r g el₂ + j) ty' p_in p₀
              ⟨k + 1, Nat.succ_lt_succ hk1, by rw [hpre_full]; omega, ?_⟩ hget'
            rw [hpre_full, show spNestedMutCount r g el₂ + j - (spNestedMutCount r g el₂ +
              ((gs.take k).attach.map fun p => spNestedMutCount r p.1 el₂).sum) =
              j - ((gs.take k).attach.map fun p => spNestedMutCount r p.1 el₂).sum by omega]
            exact hm
          exact BI.sep_mono hhd htl
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only
      exact hlist es ni₁ ni₂ ih hso fun ℓ_in r j ty' p_in p₀ hex hget => by
        refine hpin ℓ_in r j ty' p_in p₀ ?_ hget; rw [SpNestedBorrowMutLeafAt]; exact hex
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq

theorem sph_combineTupleBackTys_isSome :
    ∀ (ts : List SymTy), ts ≠ [] → (combineTupleBackTys ts).isSome = true
  | [], h => absurd rfl h
  | [t], _ => by simp [combineTupleBackTys]
  | t₁ :: t₂ :: ts, _ => by simp [combineTupleBackTys]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sph_giveBackSlotTy?_isSome_of_nestedBorrowMut :
    ∀ {ℓ_in : LLBC.Loan} {ty' : SymTy} {v : SymVal} {τ : SymTy},
      SpNestedBorrowMutAt ℓ_in ty' v τ →
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      SpNoErasedMutRegion v τ →
      ∃ r, r ≠ .erased ∧ (τ.giveBackSlotTy? [r]).isSome = true
  | _, _, .borrowMut _ _, .ref ρ _ .Mut, .here, _, hner =>
    ⟨ρ, (by simpa [SpNoErasedMutRegion] using hner).1, by simp [SymTy.giveBackSlotTy?]⟩
  | _, _, .box w, .box i_t, .box hm, ⟨R, hok⟩, hner => by
    obtain ⟨r, hne, hg⟩ := sph_giveBackSlotTy?_isSome_of_nestedBorrowMut hm
      ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
      (by simpa [SpNoErasedMutRegion] using hner)
    exact ⟨r, hne, by simpa [SymTy.giveBackSlotTy?] using hg⟩
  | _, _, .borrowMut _ w, .ref ρ i_t .Mut, .borrowMut hm, ⟨R, hok⟩, hner => by
    obtain ⟨r, hne, hg⟩ := sph_giveBackSlotTy?_isSome_of_nestedBorrowMut hm
      ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
      (by simpa [SpNoErasedMutRegion] using hner).2
    refine ⟨r, hne, ?_⟩
    rw [SymTy.giveBackSlotTy?]; dsimp only
    by_cases hρ : ([r] : List RegionVar).contains ρ = true
    · simp [hρ]
    · simp [Bool.eq_false_iff.mpr hρ, hg]
  | _, _, .tuple vs, .tuple τs, .tuple (vᵢ := vᵢ) (tᵢ := tᵢ) hmem hm, ⟨R, hok⟩, hner => by
    obtain ⟨_, rfl, hlen⟩ := (sp_splitPendingArgOK_container_shape ⟨R, hok⟩).1 vs rfl
    have hzm : ∃ hx : vᵢ ∈ vs, (⟨vᵢ, hx⟩, tᵢ) ∈ vs.attach.zip τs := by
      clear hm hok hner; induction vs generalizing τs with | nil => cases hmem | cons x xs ihx => cases τs with | nil => cases hmem | cons y ys =>
        simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hmem ⊢
        rcases hmem with rfl | htl; exact ⟨.head _, .head _⟩
        obtain ⟨hx, hm'⟩ := ihx htl (Nat.succ.inj hlen); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm')⟩
    have hok' : splitPendingArgOK R vᵢ tᵢ = true ∨ splitPendingArgOKDag R vᵢ tᵢ = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)
    have hner' : SpNoErasedMutRegion vᵢ tᵢ := (by simpa [SpNoErasedMutRegion] using hner).2 (vᵢ, tᵢ) hmem
    obtain ⟨r, hne, hg⟩ := sph_giveBackSlotTy?_isSome_of_nestedBorrowMut hm ⟨R, hok'⟩ hner'
    obtain ⟨g, hg_eq⟩ := Option.isSome_iff_exists.mp hg
    have htᵢ := (List.of_mem_zip hmem).2
    have hne_l : (τs.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) ≠ [] := fun hnil => by
      have hf := List.filterMap_eq_nil_iff.mp hnil ⟨tᵢ, htᵢ⟩ (List.mem_attach _ _)
      rw [hg_eq] at hf; cases hf
    exact ⟨r, hne, by rw [SymTy.giveBackSlotTy?]; exact sph_combineTupleBackTys_isSome _ hne_l⟩
  | _, _, .array et es, .array el len, .array (eᵢ := eᵢ) hm_e hm, ⟨R, hok⟩, hner => by
    obtain ⟨_, _, rfl, _⟩ := (sp_splitPendingArgOK_container_shape ⟨R, hok⟩).2.2.1 et es rfl
    have hok' : splitPendingArgOK R eᵢ el = true ∨ splitPendingArgOKDag R eᵢ el = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨eᵢ, hm_e⟩ (List.mem_attach _ _))
    obtain ⟨r, hne, hg⟩ := sph_giveBackSlotTy?_isSome_of_nestedBorrowMut hm ⟨R, hok'⟩ (by simpa [SpNoErasedMutRegion] using hner) eᵢ hm_e
    obtain ⟨g, hg_eq⟩ := Option.isSome_iff_exists.mp hg
    exact ⟨r, hne, by simp [SymTy.giveBackSlotTy?, hg_eq]⟩
  | _, _, .slice et es, .slice el, .slice (eᵢ := eᵢ) hm_e hm, ⟨R, hok⟩, hner => by
    obtain ⟨_, rfl⟩ := (sp_splitPendingArgOK_container_shape ⟨R, hok⟩).2.2.2 et es rfl
    have hok' : splitPendingArgOK R eᵢ el = true ∨ splitPendingArgOKDag R eᵢ el = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨eᵢ, hm_e⟩ (List.mem_attach _ _))
    obtain ⟨r, hne, hg⟩ := sph_giveBackSlotTy?_isSome_of_nestedBorrowMut hm ⟨R, hok'⟩ (by simpa [SpNoErasedMutRegion] using hner) eᵢ hm_e
    obtain ⟨g, hg_eq⟩ := Option.isSome_iff_exists.mp hg
    exact ⟨r, hne, by simp [SymTy.giveBackSlotTy?, hg_eq]⟩

private theorem sph_liveOwnedPointeePts_eq_of_sized (p : MrPlace) (mv : MrValue)
    (ty_mr : _root_.MiniRust.Ty) {sz : Size} {al : Align} (hlay : ty_mr.layout? T = some (.Sized sz al)) :
    liveOwnedPointeePts (GF := GF) pc p mv ty_mr = live_place_pts T pc.env p (.own 1) mv ty_mr := by
  cases ty_mr with
  | Slice el => rw [Ty.layout?.eq_def] at hlay; simp at hlay
  | _ => rfl

private theorem sph_unwrap_plain_symB_to_hiPlace
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    (hstaticWf : SplitPendingStaticWf sc)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    {v : SymVal} {τ : SymTy} {t_sub : TyApp} {H : HiTyRel T GF Eff pc}
    {a_l1 : sc.ctx.carrier τ} (hcomp : SymTyAppCompat sc.env τ t_sub)
    (hres : sc.env.resolve? τ = some H) (hsized : isUnsizedTarget sc.env τ = false)
    (hpl : v.isPlain = true) (hnbd : boxDerefPtrPlacesInVal v = [])
    (hev : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a_l1)
    (hSymCoh : ∀ s τ₀, symValContainsSymTy s τ₀ v → SpSymCoh sc wit.Γ wit.vals_symB s τ₀)
    (p_sub : MrPlace) (v_sub : LLBCVal) (F : BorShrFracMap) :
    (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_sub v_sub -∗
    OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F v τ v_sub -∗
      ∃ (a_hi : H.HiTy),
        ⌜sc.bridge.rel τ H hres a_l1 a_hi⌝ ∗ H.ownHiPlace γt p_sub a_hi v_sub := by
  let Ω_w : SymState :=
    { SymState.empty with
      anons := (Std.ExtTreeMap.empty : Std.ExtTreeMap LLBC.Unnamed SymVal compare).insert 0 v
      staticLoans := Ω.staticLoans }
  obtain ⟨hno_symB_cb, hno_symB, hno_shr, hno_res, hno_loan⟩ := oss_isPlain_no_symB_borrows hpl
  have han_only : ∀ u v', Ω_w.getAnon? u = some v' → v' = v := fun u v' hu => by
    dsimp only [Ω_w, SymState.getAnon?, SymState.empty] at hu
    rw [Std.ExtTreeMap.getElem?_insert] at hu; split at hu
    · simp only [Option.some.injEq] at hu; exact hu.symm | · simp at hu
  let env_w : SymExecEnv sc.ctx := { env_exec with vals := wit.vals_symB }
  have coh_w : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω_w wit.Γ SymBValEnv.empty wit.S wit.L env_w :=
    { staticSigValid := hcoh.staticSigValid, staticLoansWf := hcoh.staticLoansWf
      symCoherent := fun σ₀ τ' hs => by
        rcases hs with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩ | ⟨A, hA, _⟩
        · simp [Ω_w, SymState.getLocal?, SymState.empty] at hx
        · obtain rfl := han_only u v' hu; exact hSymCoh σ₀ τ' hv
        · simp [Ω_w, SymState.empty] at hA
      symBCoherent := fun σ₀ τ' hb => by
        exfalso; rcases hb with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩ | ⟨A, hA, _⟩
        · simp [Ω_w, SymState.getLocal?, SymState.empty] at hx
        · obtain rfl := han_only u v' hu; exact hno_symB σ₀ τ' hv
        · simp [Ω_w, SymState.empty] at hA
      symBPlainSymCoherent := fun _ _ _ _ _ hg' _ => by simp [SymBValEnv.get?, SymBValEnv.empty] at hg'
      symBInnerCoherent := fun _ _ _ hg' => by simp [SymBValEnv.get?, SymBValEnv.empty] at hg'
      pinCoherent := fun ℓ' snap _ _ _ _ ⟨h, hr⟩ _ => by
        exfalso; cases h with
        | localHole x _ => simp [SymHole.read?, Ω_w, SymState.getLocal?, SymState.empty] at hr
        | anonHole u C =>
          simp only [SymHole.read?] at hr
          cases hu : Ω_w.getAnon? u with | none => rw [hu] at hr; cases hr | some v' =>
            rw [hu] at hr; obtain rfl := han_only u v' hu
            have hc := containsLoan_plug C (.loanShr ℓ' snap) ℓ'
            rw [← SymValCtx.extract?_eq_some_iff.mp hr, hno_loan ℓ'] at hc; simp [SymVal.containsLoan] at hc
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ' ty_b _ hs => by
        exfalso; rcases hs with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩ | ⟨A, hA, _⟩
        · simp [Ω_w, SymState.getLocal?, SymState.empty] at hx
        · obtain rfl := han_only u v' hu; exact hno_shr ℓ' ty_b hv
        · simp [Ω_w, SymState.empty] at hA
      resLoanSnapEval := fun ℓ' ty_b _ hr => by
        exfalso; rcases hr with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩
        · simp [Ω_w, SymState.getLocal?, SymState.empty] at hx
        · obtain rfl := han_only u v' hu; exact hno_res ℓ' ty_b hv }
  have heval_w : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_w env_w.vals v τ a_l1 :=
    oss_EvalSymVal_plain_irrel hpl hev
  have hSyms_w : ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → SymStateContainsEnvSymTy Ω_w σ₀ τ₀ := fun σ₀ τ₀ hs =>
    Or.inr (Or.inl ⟨0, v, by simp [Ω_w, SymState.getAnon?], hs⟩)
  iintro Hpl Hfrac
  ihave Hfr_emp : OwnValLoanFrac sc.env wit.L wit.Γ SymBValEnv.empty wit.S γt F v τ v_sub := by
    iapply (OwnValLoanFrac_congr_ctx (Γ_symB₁ := wit.Γ_symB) (Γ_symB₂ := SymBValEnv.empty) sc.env γt
      (fun _ _ => rfl) (fun _ _ => rfl) (fun σ₀ hs => by rw [hno_symB_cb σ₀] at hs; cases hs)
      (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl)).mp
    iexact Hfrac
  icases (OwnValLoanFrac_evalSymVal_to_hiOwnRel sc.opaqueAdts sc.env sc.ctx sc.bridge hstaticWf.adtCoh
      sc.sglob sc.sglobSig Ω_w wit.Γ SymBValEnv.empty wit.S wit.L env_w γt coh_w
      hstaticWf.hEraseRes hstaticWf.hEraseCoh hstaticWf.hPatternTy hstaticWf.hTupResolves hstaticWf.hStructResolves
      hstaticWf.hEnumResolves heval_w hpl hnbd hSyms_w F v_sub hres) $$ Hfr_emp with ⟨%a_hi, %hrel, Hown⟩
  have hpoly := hstaticWf.hiEnvPoly τ t_sub H hcomp hres
  obtain ⟨rty, sz, al, hres_t, _⟩ := hcomp.sized_layout hsized
  obtain ⟨rty', hres_t', hty_eq, _⟩ := hpoly.1
  rw [hres_t] at hres_t'; cases hres_t'
  have hlay_H : H.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al) := by rwa [← hty_eq]
  have hsz_H : H.semInterp.resolvedTy.pointee.layout.isSized = true := by
    have hle := H.semInterp.tyWf.layout_eq; rw [hlay_H] at hle; cases hle; rfl
  ihave Hsem := ((hpoly.2 hsz_H).1 γt p_sub v_sub).1 $$ Hpl
  iexists a_hi; isplitr; · ipureintro; exact hrel; · unfold HiTyRel.ownHiPlace; iframe Hown Hsem

private theorem sph_extract_from_eval_core
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω Ω_e : SymState} {env_exec : SymExecEnv sc.ctx} {vals_e : SymValEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    (hstaticWf : SplitPendingStaticWf sc)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (ticket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (allowSymB : Bool) (needMut : Bool) (ℓ_outer : LLBC.Loan)
    (hBf_plain : ∀ (v : SymVal) (τ : SymTy) (t_b : TyApp) (p_b : MrPlace) (v_b : LLBCVal) (F_b : BorShrFracMap)
      (a_b : sc.ctx.carrier τ) {H_b : HiTyRel T GF Eff pc},
      τ.hasBorrows = false → (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      SymBOrigTyOk sc.env.krate wit.Γ_symB v τ →
      v.hasLoans = false → (∀ ℓ', v.containsBorrowRes ℓ' = false) → SpPlainLitOk v τ →
      (allowSymB = false → v.hasNoSymB = true) →
      (∀ σ τ_b, symValContainsSymBTy σ τ_b v → SymStateContainsEnvSymBTy Ω σ τ_b) →
      (∀ σ τ', symValContainsSymTy σ τ' v → SpSymCoh sc wit.Γ vals_e σ τ') →
      SymTyAppCompat sc.env τ t_b → sc.env.resolve? τ = some H_b →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_e vals_e v τ a_b →
      (evalTyAppPreds sc.env.hκ.toInstCtx t_b).ownPlace γt p_b v_b ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_b v τ v_b ⊢@{IProp GF}
      ⌜SlotCarrierBridgeRel sc.env sc.ctx sc.bridge τ a_b⌝ ∗
      SplitPendingValShrOnly sc.env.krate wit.L wit.Γ_symB wit.S γt F_b v τ ∗
      (if needMut then
        ∃ (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (rty_out : ResolvedTy),
          ⌜TyApp.resolve? T pc sc.env.hκ.toInstCtx t_b false 64 = .ok rty_out ∧ ty_mr = rty_out.ty⌝ ∗
          live_place_pts T pc.env p_b (.own 1) mv ty_mr ∗
          OwnBorrowFreeArg sc.env sc.ctx sc.bridge γt τ a_b mv ty_mr
       else iprop(emp)))
    (hBf_refLeaf : needMut = true → ∀ (w_l : SymVal) (ty_l : SymTy) (t_l : TyApp) (p_l : MrPlace) (v_l : LLBCVal)
      (F_l : BorShrFracMap) (a_l : sc.ctx.carrier ty_l) {H_l : HiTyRel T GF Eff pc} (hres_l : sc.env.resolve? ty_l = some H_l),
      ty_l.hasBorrows = false → (∃ R, splitPendingArgOK R w_l ty_l = true ∨ splitPendingArgOKDag R w_l ty_l = true) →
      SymBOrigTyOk sc.env.krate wit.Γ_symB w_l ty_l →
      w_l.hasLoans = false → (∀ ℓ', w_l.containsBorrowRes ℓ' = false) → SpPlainLitOk w_l ty_l →
      (allowSymB = false → w_l.hasNoSymB = true) →
      (∀ σ τ_b, symValContainsSymBTy σ τ_b w_l → SymStateContainsEnvSymBTy Ω σ τ_b) →
      (∀ σ τ', symValContainsSymTy σ τ' w_l → SpSymCoh sc wit.Γ vals_e σ τ') →
      SymTyAppCompat sc.env ty_l t_l →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_e vals_e w_l ty_l a_l →
      (evalTyAppPreds sc.env.hκ.toInstCtx t_l).ownPlace γt p_l v_l ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_l w_l ty_l v_l ⊢@{IProp GF}
      ∃ (a_hi : H_l.HiTy), ⌜sc.bridge.rel ty_l H_l hres_l a_l a_hi⌝ ∗ H_l.ownHiPlace γt p_l a_hi v_l ∗
        SplitPendingValShrOnly sc.env.krate wit.L wit.Γ_symB wit.S γt F_l w_l ty_l)
    (hSymB_leaf : allowSymB = true → ∀ (σ : SymId) (ty_s τ : SymTy) (t_sub : TyApp) (p_sub : MrPlace) (v_sub : LLBCVal)
      (F : BorShrFracMap) (a : sc.ctx.carrier τ) (nextIdx_core nextIdx_pin : RegionVar → Nat) (e : SymBValEntry),
      τ.hasBorrows = true → τ = ty_s → SymTyAppCompat sc.env τ t_sub → TyApp.TraitRefsWf T pc.env.prog t_sub →
      (∃ R, splitPendingArgOK R (.symB σ ty_s) τ = true ∨ splitPendingArgOKDag R (.symB σ ty_s) τ = true) →
      wit.Γ_symB.get? σ = some e → e.origTy = τ →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_e vals_e (.symB σ ty_s) τ a →
      SymStateContainsEnvSymBTy Ω σ ty_s →
      ((∃ R_e, splitPendingArgOKDag R_e e.valSym e.origTy = true) ∧ SpSubPlainResolveOk sc.env e.valSym e.origTy ∧
        SpPlainLitOk e.valSym e.origTy ∧ SpNoErasedMutRegion e.valSym e.origTy ∧ SpNoBorrowSlice e.valSym e.origTy) →
      (needMut = true →
        (∃ R_e, splitPendingArgOKDag R_e e.valSym e.origTy = true) ∧
        (∀ a_e : sc.ctx.carrier e.origTy,
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB e.valSym e.origTy a_e →
          SpNestedBorrowShrEvalRel sc.env sc.ctx sc.bridge wit.S wit.L shrPool e.valSym e.origTy a_e) ∧
        (∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' e.valSym e.origTy →
          !ty'.hasBorrows = true ∧ ∃ H_u, sc.env.resolve? ty' = some H_u ∧
            wit.loanTy? (wit.L ℓ_in) = some H_u.semInterp.resolvedTy.ty) ∧
        SpSubPlainResolveOk sc.env e.valSym e.origTy ∧
        (∀ s τ₀, symValContainsSymTy s τ₀ e.valSym → wit.vals_symB s τ₀ = env_exec.vals s τ₀)) →
      LoanPlaceBounds T wit.loanTy? -∗
      (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_sub v_sub -∗
      ownValLoanFracCore sc.env wit.L wit.Γ wit.Γ_symB wit.S γt false e.fracMap e.valSym τ v_sub -∗
      OwnSymBInner sc.env wit.L wit.Γ wit.Γ_symB wit.S γt e.inner e.valSym e.origTy -∗
        ⌜SlotCarrierBridgeRel sc.env sc.ctx sc.bridge τ a⌝ ∗
        SplitPendingValShrOnly sc.env.krate wit.L wit.Γ_symB wit.S γt F (.symB σ ty_s) τ ∗
        (NestedInnerAddrPinsStep sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer nextIdx_pin (.symB σ ty_s) τ).1 ∗
        (if needMut then
          ∃ (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (rty_out : ResolvedTy),
            ⌜TyApp.resolve? T pc sc.env.hκ.toInstCtx t_sub false 64 = .ok rty_out ∧ ty_mr = rty_out.ty⌝ ∗
            live_place_pts T pc.env p_sub (.own 1) mv ty_mr ∗
            ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool ticket γt (wit.L ℓ_outer) 32 τ a mv ty_mr nextIdx_core
         else iprop(emp)))
    (hticket : needMut = true → ∀ r j p, ⊢@{IProp GF} ticket r (wit.L ℓ_outer) j p) :
    ∀ (v : SymVal) (τ : SymTy) (t_sub : TyApp) (p_sub : MrPlace) (v_sub : LLBCVal)
      (F : BorShrFracMap) (a : sc.ctx.carrier τ) (nextIdx_core nextIdx_pin : RegionVar → Nat),
      SymTyAppCompat sc.env τ t_sub → TyApp.TraitRefsWf T pc.env.prog t_sub →
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      SymBOrigTyOk sc.env.krate wit.Γ_symB v τ →
      v.hasLoans = false → (∀ ℓ', v.containsBorrowRes ℓ' = false) →
      SpPlainLitOk v τ → SpNoErasedMutRegion v τ → SpNoBorrowSlice v τ →
      (allowSymB = false → v.hasNoSymB = true) →
      (∀ σ τ_b, symValContainsSymBTy σ τ_b v → SymStateContainsEnvSymBTy Ω σ τ_b) →
      (∀ σ τ', symValContainsSymTy σ τ' v → SpSymCoh sc wit.Γ vals_e σ τ') →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_e vals_e v τ a →
      (∀ ℓ_in r j ty' p_in p₀, SpNestedBorrowMutLeafAt ℓ_in r j ty' v τ →
        (wit.placePin (.loanInner (env_exec.innerOrigin ℓ_outer) r))[nextIdx_pin r + j]? = some p₀ →
        ((wit.L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝) →
      (∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' v τ → !ty'.hasBorrows = true → ∃ H_u, sc.env.resolve? ty' = some H_u) →
      (needMut = true → ∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' v τ →
        (!ty'.hasBorrows = true → ∃ H_u, sc.env.resolve? ty' = some H_u ∧
          wit.loanTy? (wit.L ℓ_in) = some H_u.semInterp.resolvedTy.ty) ∧
        (ty'.hasBorrows = true →
          (∀ t_n rty_n, SymTyAppCompat sc.env ty' t_n →
            TyApp.resolve? T pc sc.env.hκ.toInstCtx t_n false 64 = .ok rty_n → wit.loanTy? (wit.L ℓ_in) = some rty_n.ty) ∧
          ∃ H_pt : HiTyRel T GF Eff pc, ∀ ty_l, wit.loanTy? (wit.L ℓ_in) = some ty_l →
            H_pt.semInterp.resolvedTy.ty.layout? T = ty_l.layout? T)) →
      (needMut = true → SpNestedBorrowShrEvalRel sc.env sc.ctx sc.bridge wit.S wit.L shrPool v τ a) →
      (allowSymB = true → ∀ σ τ_s e, SpNestedSymBAt σ τ_s v τ → τ_s.hasBorrows = true → wit.Γ_symB.get? σ = some e →
        (∃ R_e, splitPendingArgOKDag R_e e.valSym e.origTy = true) ∧ SpSubPlainResolveOk sc.env e.valSym e.origTy ∧
        SpPlainLitOk e.valSym e.origTy ∧ SpNoErasedMutRegion e.valSym e.origTy ∧ SpNoBorrowSlice e.valSym e.origTy) →
      (allowSymB = true → needMut = true → ∀ σ τ_s e, SpNestedSymBAt σ τ_s v τ → τ_s.hasBorrows = true → wit.Γ_symB.get? σ = some e →
        (∃ R_e, splitPendingArgOKDag R_e e.valSym e.origTy = true) ∧
        (∀ a_e : sc.ctx.carrier e.origTy,
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB e.valSym e.origTy a_e →
          SpNestedBorrowShrEvalRel sc.env sc.ctx sc.bridge wit.S wit.L shrPool e.valSym e.origTy a_e) ∧
        (∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' e.valSym e.origTy →
          !ty'.hasBorrows = true ∧ ∃ H_u, sc.env.resolve? ty' = some H_u ∧
            wit.loanTy? (wit.L ℓ_in) = some H_u.semInterp.resolvedTy.ty) ∧
        SpSubPlainResolveOk sc.env e.valSym e.origTy ∧
        (∀ s τ₀, symValContainsSymTy s τ₀ e.valSym → wit.vals_symB s τ₀ = env_exec.vals s τ₀)) →
      LoanPlaceBounds T wit.loanTy? -∗
      (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_sub v_sub -∗
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F v τ v_sub -∗
        ⌜SlotCarrierBridgeRel sc.env sc.ctx sc.bridge τ a⌝ ∗
        SplitPendingValShrOnly sc.env.krate wit.L wit.Γ_symB wit.S γt F v τ ∗
        (NestedInnerAddrPinsStep sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer nextIdx_pin v τ).1 ∗
        (if needMut then
          ∃ (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (rty_out : ResolvedTy),
            ⌜TyApp.resolve? T pc sc.env.hκ.toInstCtx t_sub false 64 = .ok rty_out ∧ ty_mr = rty_out.ty⌝ ∗
            live_place_pts T pc.env p_sub (.own 1) mv ty_mr ∗
            ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool ticket γt (wit.L ℓ_outer) 32 τ a mv ty_mr nextIdx_core
         else iprop(emp)) := by
  intro v; induction v using SymVal.ind with
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ | boxDerefPtr _ _ | borrowFake _ | variant _ _ _ _ _ =>
    intro τ _ _ _ _ _ _ _ ⟨_, hok⟩; rcases hok with h | h <;> cases τ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | loanMut _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ hnl; simp [SymVal.hasLoans] at hnl
  | symB σ ty_s =>
    intro τ t_sub p_sub v_sub F a nextIdx_core nextIdx_pin hcomp htr hok hOrig hnl hnr hlit hner hnbs hnsb hsubB hsubS hev hpin hmr hmf hsh h5 h8
    have hty : τ = ty_s := by
      rcases hok with ⟨_, h | h⟩ <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1.symm
    subst hty
    by_cases hnb : τ.hasBorrows = false
    · obtain ⟨H_b, hres_b⟩ := hcomp.resolve?_hi_of_hasBorrows_false hnb
      iintro _ Hpl Hfrac
      icases (hBf_plain (.symB σ τ) τ t_sub p_sub v_sub F a hnb hok hOrig hnl hnr hlit hnsb hsubB hsubS hcomp hres_b hev) $$ [Hpl Hfrac] with
        ⟨%hbr, Hshr, Hnm⟩
      · iframe Hpl Hfrac
      isplitr; · ipureintro; exact hbr
      isplitl [Hshr]; · iexact Hshr
      isplitr; · rw [(sp_nestedInnerAddrPins_of_noBorrowMut _ _ _ _ _ _ τ nextIdx_pin (by rw [spHasBorrowMut.eq_def])).1]; itrivial
      · cases needMut
        · simp only [Bool.false_eq_true, ↓reduceIte] at Hnm ⊢; itrivial
        · simp only [↓reduceIte] at Hnm ⊢
          icases Hnm with ⟨%mv, %ty_mr, %rty_out, %⟨hro, hty⟩, Hpts, Hbf⟩
          iexists mv, ty_mr, rty_out; isplitr; · ipureintro; exact ⟨hro, hty⟩
          isplitl [Hpts]; · iexact Hpts
          · rw [ownNestedMutTargetValCore.eq_def]; simp only [hnb, Bool.not_false, ↓reduceIte]; iexact Hbf
    · have hbt : τ.hasBorrows = true := Bool.eq_true_of_not_eq_false hnb
      cases ha : allowSymB
      · exact False.elim (by simp [SymVal.hasNoSymB] at hnsb; exact absurd ha hnsb)
      · iintro #Hlb Hpl Hfrac
        unfold OwnValLoanFrac at Hfrac; rw [ownValLoanFracCore.eq_def] at Hfrac; dsimp only at Hfrac
        cases hg : wit.Γ_symB.get? σ with
        | none => simp [hg] at Hfrac
        | some e =>
          simp only [hg] at Hfrac
          have horig : e.origTy = τ := by rw [SymBOrigTyOk.eq_def] at hOrig; exact hOrig e hg
          icases Hfrac with ⟨Hvf, Hin⟩
          exact (hSymB_leaf ha σ τ τ t_sub p_sub v_sub F a nextIdx_core nextIdx_pin e hbt rfl hcomp htr hok hg horig hev
            (hsubB σ τ .symB) (h5 ha σ τ e .here hbt hg) (fun hnm => h8 ha hnm σ τ e .here hbt hg)) $$ Hlb Hpl Hvf Hin
  | bool _ | int _ _ | char _ | fnDef _ | sym _ _ =>
    intro τ t_sub p_sub v_sub F a nextIdx_core nextIdx_pin hcomp htr hok hOrig hnl hnr hlit hner hnbs hnsb hsubB hsubS hev hpin hmr hmf hsh _ _
    have hnb : τ.hasBorrows = false := by
      cases ‹SymVal› <;> rcases hok with ⟨_, h | h⟩ <;> cases τ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
      all_goals simp [SymTy.hasBorrows]; exact h.2
    obtain ⟨H_b, hres_b⟩ := hcomp.resolve?_hi_of_hasBorrows_false hnb
    iintro _ Hpl Hfrac
    icases (hBf_plain _ τ t_sub p_sub v_sub F a hnb hok hOrig hnl hnr hlit hnsb hsubB hsubS hcomp hres_b hev) $$ [Hpl Hfrac] with ⟨%hbr, Hshr, Hnm⟩
    · iframe Hpl Hfrac
    isplitr; · ipureintro; exact hbr
    isplitl [Hshr]; · iexact Hshr
    isplitr
    · have hp_e : (NestedInnerAddrPinsStep (GF := GF) sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer nextIdx_pin _ τ).1 = iprop(emp) :=
        (sp_nestedInnerAddrPins_of_noBorrowMut _ _ _ _ _ _ τ nextIdx_pin (by cases ‹SymVal› <;> rw [spHasBorrowMut.eq_def])).1
      rw [hp_e]; itrivial
    · cases needMut
      · simp only [Bool.false_eq_true, ↓reduceIte] at Hnm ⊢; itrivial
      · simp only [↓reduceIte] at Hnm ⊢
        icases Hnm with ⟨%mv, %ty_mr, %rty_out, %⟨hro, hty⟩, Hpts, Hbf⟩
        iexists mv, ty_mr, rty_out; isplitr; · ipureintro; exact ⟨hro, hty⟩
        isplitl [Hpts]; · iexact Hpts
        · rw [ownNestedMutTargetValCore.eq_def]; simp only [hnb, Bool.not_false, ↓reduceIte]; iexact Hbf
  | borrowShr ℓ_s ty_v =>
    intro τ t_sub p_sub v_sub F a nextIdx_core nextIdx_pin hcomp htr ⟨R, hok⟩ _ hnl hnr hlit hner hnbs hnsb _ _ hev hpin hmr hmf hsh _ _
    cases τ with
    | ref ρ_s innerSh rk => cases rk with
      | Mut => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
      | Shared =>
        have hbt : (SymTy.ref ρ_s innerSh .Shared).hasBorrows = true := rfl
        have hp_e : (NestedInnerAddrPinsStep (GF := GF) sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer nextIdx_pin (.borrowShr ℓ_s ty_v) (.ref ρ_s innerSh .Shared)).1 = iprop(emp) :=
          (sp_nestedInnerAddrPins_of_noBorrowMut _ _ _ _ _ _ _ nextIdx_pin (by rw [spHasBorrowMut.eq_def])).1
        iintro _ Hpl Hfrac
        unfold OwnValLoanFrac at Hfrac; rw [ownValLoanFracCore.eq_def] at Hfrac; dsimp only [ovsStripPatternsCore] at Hfrac
        cases hS : wit.S.get? (wit.L ℓ_s) with
        | none => simp [hS] at Hfrac
        | some e_pin =>
          simp only [hS] at Hfrac
          by_cases hnm : needMut = false
          · subst hnm; simp only [Bool.false_eq_true, ↓reduceIte]
            isplitr; · ipureintro; exact sp_slotCarrierBridgeRel_of_borrows hstaticWf.borrowsResolveNone hbt a
            isplitl [Hfrac]
            · rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]; rw [hS]
              split at Hfrac
              · icases Hfrac with ⟨%_, %q, %⟨_, hF⟩, _, Htok⟩; rw [hF]; iexact Htok
              · icases Hfrac with ⟨%q, %⟨_, hF⟩, Htok⟩; rw [hF]; iexact Htok
            · isplitr; · rw [hp_e]; itrivial; · itrivial
          · have hnm_t : needMut = true := Bool.eq_true_of_not_eq_false hnm
            subst hnm_t; simp only [↓reduceIte]
            have hshr_ev := hsh rfl; dsimp only [SpNestedBorrowShrEvalRel] at hshr_ev
            obtain ⟨hnb_in, H_s, b_shr, hres_in, hH, hb_mem, hbr_shr, _, hpin_rel⟩ := hshr_ev
            by_cases huns : isUnsizedTarget sc.env innerSh = true
            · exfalso
              have hbot_ne : v_sub ≠ .bot := by
                simp only [huns, ↓reduceIte] at Hfrac
                cases v_sub with
                | bot => irevert Hfrac; iintro ⟨%_, %_, %⟨hv, _⟩, _⟩; cases hv
                | _ => intro h; cases h
              have hno_out : v_sub.hasOuterLoan = false := by
                simp only [huns, ↓reduceIte] at Hfrac
                cases v_sub with
                | borrowShr _ => rfl
                | _ => irevert Hfrac; iintro ⟨%_, %_, %⟨hv, _⟩, _⟩; cases hv
              icases (sp_unwrap_refShr_compat hstaticWf γt ρ_s innerSh hcomp rfl hres_in p_sub v_sub hbot_ne hno_out) $$ Hpl with
                ⟨%_, %_, %_, %⟨_, _, _, huns_f⟩, _, _⟩
              rw [huns] at huns_f; cases huns_f
            · have huns_f : isUnsizedTarget sc.env innerSh = false := Bool.eq_false_iff.mpr huns
              simp only [huns_f, Bool.false_eq_true, ↓reduceIte] at Hfrac
              icases Hfrac with ⟨%q, %⟨hv_sub, hF⟩, Htok⟩
              subst hv_sub
              icases (sp_unwrap_refShr_compat hstaticWf γt ρ_s innerSh hcomp rfl hres_in p_sub (.borrowShr (wit.L ℓ_s)) (by simp) (by simp)) $$ Hpl with
                ⟨%ℓ_shr, %p_shr, %rty_out, %⟨hv_eq, hres_rty, hrty_out, _⟩, Hpts, #Ha_shr⟩
              injection hv_eq with hℓ_eq; subst hℓ_eq
              icases (hpin_rel p_shr) $$ Ha_shr with %hp_eq | ⟨%_, %_, %_, %⟨huns_t, _⟩⟩
              · subst hp_eq
                isplitr; · ipureintro; exact sp_slotCarrierBridgeRel_of_borrows hstaticWf.borrowsResolveNone hbt a
                isplitl [Htok]; · rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]; rw [hS, hF]; iexact Htok
                isplitr; · rw [hp_e]; itrivial
                · iexists .Ptr p_shr.ptr, rty_out.ty, rty_out; isplitr; · ipureintro; exact ⟨hres_rty, rfl⟩
                  isplitl [Hpts]; · rw [hrty_out]; iexact Hpts
                  · rw [ownNestedMutTargetValCore.eq_def]; simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnb_in, hres_in]
                    ileft; iexists b_shr, hH; ipureintro; exact ⟨hb_mem, rfl, hrty_out, hbr_shr⟩
              · rw [huns_f] at huns_t; cases huns_t
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | box w ih =>
    intro τ t_sub p_sub v_sub F a nextIdx_core nextIdx_pin hcomp htr ⟨R, hok⟩ hOrig hnl hnr hlit hner hnbs hnsb hsubB hsubS hev hpin hmr hmf hsh h5 h8
    cases τ with
    | box innerTy =>
      have hok' : ∃ R', splitPendingArgOK R' w innerTy = true ∨ splitPendingArgOKDag R' w innerTy = true :=
        ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
      have hOrig' : SymBOrigTyOk sc.env.krate wit.Γ_symB w innerTy := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
      have hnl' : w.hasLoans = false := by simpa [SymVal.hasLoans] using hnl
      have hnr' : ∀ ℓ', w.containsBorrowRes ℓ' = false := fun ℓ' => by simpa [SymVal.containsBorrowRes] using hnr ℓ'
      have hlit' : SpPlainLitOk w innerTy := by simpa [SpPlainLitOk] using hlit
      have hner' : SpNoErasedMutRegion w innerTy := by simpa [SpNoErasedMutRegion] using hner
      have hnbs' : SpNoBorrowSlice w innerTy := by simpa [SpNoBorrowSlice] using hnbs
      have hnsb' : allowSymB = false → w.hasNoSymB = true := fun h => by simpa [SymVal.hasNoSymB] using hnsb h
      cases hev with | box hi =>
        iintro #Hlb Hpl Hfrac
        cases v_sub with
        | _ => all_goals try (unfold OwnValLoanFrac at Hfrac; rw [ownValLoanFracCore.eq_def] at Hfrac; irevert Hfrac; iintro %hf; exact False.elim hf)
        | box p_heap iv =>
          icases (OwnValLoanFrac_box_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F w innerTy p_heap iv).1 $$ Hfrac with Hfr_in
          icases (sp_unwrap_box_compat γt innerTy hcomp htr rfl p_sub p_heap iv) $$ Hpl with
            ⟨%t_in, %rty_out, %irty, %bid, %sz, %al, %⟨hc_in, htr_in, hro, hri, hlay, hp1, hp2, hp3, hp4, hp5⟩, Hpts_sub, Hstk, Hpl_in⟩
          icases (ih F.atInner innerTy t_in p_heap iv (cast (sc.ctx.carrier_box innerTy) a) nextIdx_core nextIdx_pin
              hc_in htr_in hok' hOrig' hnl' hnr' hlit' hner' hnbs' hnsb'
              (fun σ τ_b hb => hsubB σ τ_b (.box hb)) (fun σ τ' hs => hsubS σ τ' (.box hs)) hi
              (fun ℓ_in r j ty' p_in p₀ hm => hpin ℓ_in r j ty' p_in p₀ (.box hm))
              (fun ℓ_in ty' hm => hmr ℓ_in ty' (.box hm))
              (fun hnm ℓ_in ty' hm => hmf hnm ℓ_in ty' (.box hm))
              (fun hnm => by
                have hs := hsh hnm
                by_cases hb : innerTy.hasBorrows = false
                · simp [SpNestedBorrowShrEvalRel] at hs ⊢; exact hs
                · exact hs)
              (fun h σ τ_s e hm => h5 h σ τ_s e (.box hm))
              (fun h1 h2 σ τ_s e hm => h8 h1 h2 σ τ_s e (.box hm))) $$ Hlb Hpl_in Hfr_in with
            ⟨%hbr_in, Hshr_in, Hpins_in, Hmut_in⟩
          isplitr
          · ipureintro
            by_cases hb : (SymTy.box innerTy).hasBorrows = true
            · exact sp_slotCarrierBridgeRel_of_borrows hstaticWf.borrowsResolveNone hb a
            · exact sp_slotCarrierBridgeRel_box a (by rw [cast_eq]; exact hbr_in)
          isplitl [Hshr_in]; · rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]; iexact Hshr_in
          isplitl [Hpins_in]; · rw [NestedInnerAddrPinsStep.eq_def]; iexact Hpins_in
          · cases hnm : needMut
            · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
            · subst hnm; simp only [↓reduceIte] at Hmut_in ⊢
              icases Hmut_in with ⟨%mv_in, %ty_in, %irty', %⟨hri', hty_in⟩, Hpts_in, Hcore_in⟩
              rw [hri] at hri'; cases hri'; subst hty_in
              iexists .Ptr p_heap.ptr, rty_out.ty, rty_out; isplitr; · ipureintro; exact ⟨hro, rfl⟩
              isplitl [Hpts_sub]; · iexact Hpts_sub
              · rw [ownNestedMutTargetValCore.eq_def]
                by_cases hb : (SymTy.box innerTy).hasBorrows = false
                · have hnb_in : innerTy.hasBorrows = false := by simpa [SymTy.hasBorrows] using hb
                  simp only [hb, Bool.not_false, ↓reduceIte]
                  obtain ⟨H_b, hres_b⟩ := hcomp.resolve?_hi_of_hasBorrows_false hb
                  obtain ⟨H_in, hres_in⟩ := hc_in.resolve?_hi_of_hasBorrows_false hnb_in
                  have hbr_box := sp_slotCarrierBridgeRel_box a hbr_in
                  obtain ⟨b_hi, hb_rel⟩ := hbr_box H_b hres_b
                  have hres0 := hres_b; dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_box] at hres0
                  rw [show resolveSymHiTyRel? sc.env innerTy = some H_in from hres_in] at hres0; dsimp only at hres0
                  split at hres0 <;> cases hres0
                  have hrel_in : sc.bridge.rel innerTy H_in hres_in (cast (sc.ctx.carrier_box innerTy) a) b_hi :=
                    (sc.bridge.rel_box innerTy H_in ‹_› hres_in hres_b a b_hi).mp hb_rel
                  have hr_out_eq := (hstaticWf.hiEnvPoly (.box innerTy) t_sub (boxHiTyRel pc H_in ‹_›) hcomp hres_b).1
                  obtain ⟨rty_o2, hro2, hty_o2, _⟩ := hr_out_eq; rw [hro] at hro2; cases hro2
                  iexists b_hi; isplitr; · ipureintro; exact ⟨hty_o2, hb_rel⟩
                  rw [ownNestedMutTargetValCore.eq_def] at Hcore_in; simp only [hnb_in, Bool.not_false, ↓reduceIte] at Hcore_in
                  unfold OwnBorrowFreeArg at Hcore_in; rw [hres_in] at Hcore_in
                  icases Hcore_in with ⟨%b_hi', %⟨_, hrel_in'⟩, Hown_in⟩
                  have hb_eq : b_hi = b_hi' := hstaticWf.adtCoh.rel_inj innerTy H_in hres_in _ b_hi b_hi' hrel_in hrel_in'
                  subst hb_eq
                  dsimp only [boxHiTyRel, boxHiTyRelWithSem, boxOwnRel]
                  iapply (sp_boxHeapPointeeRes_of_box pc p_heap bid sz al mv_in irty.ty hp1 hp2 hp3 hp4 hp5 hlay) $$ Hstk
                  rw [← sph_liveOwnedPointeePts_eq_of_sized p_heap mv_in irty.ty hlay]; iexact Hpts_in
                  iexact Hown_in
                · have hbt : (SymTy.box innerTy).hasBorrows = true := Bool.eq_true_of_not_eq_false hb
                  simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  iexists p_heap, bid, mv_in, irty.ty
                  isplitr; · ipureintro; rfl
                  isplitl [Hstk Hpts_in]
                  · iapply (sp_boxHeapPointeeRes_of_box pc p_heap bid sz al mv_in irty.ty hp1 hp2 hp3 hp4 hp5 hlay) $$ Hstk
                    rw [← sph_liveOwnedPointeePts_eq_of_sized p_heap mv_in irty.ty hlay]; iexact Hpts_in
                  · iexact Hcore_in
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | borrowMut ℓ_in w ih =>
    intro τ t_sub p_sub v_sub F a nextIdx_core nextIdx_pin hcomp htr ⟨R, hok⟩ hOrig hnl hnr hlit hner hnbs hnsb hsubB hsubS hev hpin hmr hmf hsh h5 h8
    cases τ with
    | ref ρ_in innerTy rk => cases rk with
      | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
      | Mut =>
        have hok' : ∃ R', splitPendingArgOK R' w innerTy = true ∨ splitPendingArgOKDag R' w innerTy = true :=
          ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
        have hOrig' : SymBOrigTyOk sc.env.krate wit.Γ_symB w innerTy := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
        have hnl' : w.hasLoans = false := by simpa [SymVal.hasLoans] using hnl
        have hnr' : ∀ ℓ', w.containsBorrowRes ℓ' = false := fun ℓ' => by simpa [SymVal.containsBorrowRes] using hnr ℓ'
        have hlit' : SpPlainLitOk w innerTy := by simpa [SpPlainLitOk] using hlit
        have hner_pair : ρ_in ≠ .erased ∧ SpNoErasedMutRegion w innerTy := by simpa [SpNoErasedMutRegion] using hner
        have hnbs' : SpNoBorrowSlice w innerTy := by simpa [SpNoBorrowSlice] using hnbs
        have hnsb' : allowSymB = false → w.hasNoSymB = true := fun h => by simpa [SymVal.hasNoSymB] using hnsb h
        have hbt : (SymTy.ref ρ_in innerTy .Mut).hasBorrows = true := rfl
        have hbor_m : SpNestedBorrowMutAt ℓ_in innerTy (.borrowMut ℓ_in w) (.ref ρ_in innerTy .Mut) := .here
        cases hev with | borrowMut hi =>
          iintro #Hlb Hpl Hfrac
          have huns_f : isUnsizedTarget sc.env innerTy = false := by
            by_cases hb : innerTy.hasBorrows = true
            · simp [isUnsizedTarget, HiTypeEnv.resolveSem?, hstaticWf.borrowsResolveNone innerTy _ hb, hstaticWf.hSemResNone innerTy hb]
            · obtain ⟨H_u, hres_u⟩ := hmr ℓ_in innerTy hbor_m (by simp [Bool.eq_false_iff.mpr hb])
              by_cases hu : isUnsizedTarget sc.env innerTy = false
              · exact hu
              · have hu_t : isUnsizedTarget sc.env innerTy = true := Bool.eq_true_of_not_eq_false hu
                exfalso; ihave %hf : False := by
                  cases hsem : sc.env.resolveSem? innerTy with
                  | none => unfold OwnValLoanFrac at Hfrac; rw [ownValLoanFracCore.eq_def] at Hfrac; simp [hu_t, hsem] at Hfrac; iexact Hfrac
                  | some I =>
                    have hsz_f : I.resolvedTy.pointee.layout.isSized = false := by simpa [isUnsizedTarget, hsem] using hu_t
                    icases (OwnValLoanFrac_borrowMut_unsized_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F ℓ_in w ρ_in innerTy v_sub hsem hsz_f).1 $$ Hfrac with
                      ⟨%ℓ_w, %_, %v_in, %hv_eq, _⟩
                    subst hv_eq
                    icases (sp_unwrap_refMut_compat hstaticWf γt ρ_in innerTy hcomp htr rfl p_sub ℓ_w v_in) $$ Hpl with
                      ⟨%t_in, _, _, _, _, %⟨hc_in, _⟩, _⟩
                    ipureintro; exact hu (sp_isUnsizedTarget_false_of_compat hstaticWf hc_in hres_u)
                exact hf
          icases (OwnValLoanFrac_borrowMut_sized_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F ℓ_in w ρ_in innerTy v_sub huns_f).1 $$ Hfrac with
            ⟨%v_in, %hv_eq, Hfr_in⟩
          subst hv_eq
          icases (sp_unwrap_refMut_compat hstaticWf γt ρ_in innerTy hcomp htr rfl p_sub (wit.L ℓ_in) v_in) $$ Hpl with
            ⟨%t_in, %rty_ref, %rty_in, %pt, %p_in, %⟨hc_in, htr_in, hro, hri, href, hlay, hpt_fn⟩, Hpts_sub, #Ha_in, Hpl_in⟩
          have hpin_here :
              ((wit.L ℓ_in) ↦addr p_in) ⊢@{IProp GF}
                (match (wit.placePin (.loanInner (env_exec.innerOrigin ℓ_outer) ρ_in))[nextIdx_pin ρ_in]? with
                 | some p₀ => iprop((wit.L ℓ_in) ↦addr p₀) | none => iprop(∃ p₀, (wit.L ℓ_in) ↦addr p₀)) := by
            cases hget : (wit.placePin (.loanInner (env_exec.innerOrigin ℓ_outer) ρ_in))[nextIdx_pin ρ_in]? with
            | none => iintro #Ha; iexists p_in; iexact Ha
            | some p₀ =>
              iintro #Ha
              icases (hpin ℓ_in ρ_in 0 innerTy p_in p₀ (by rw [SpNestedBorrowMutLeafAt]; exact Or.inl ⟨rfl, rfl, rfl, rfl⟩)
                (by simpa [Nat.add_zero] using hget)) $$ Ha with %rfl
              iexact Ha
          ihave Hhere := hpin_here $$ Ha_in
          let next₁_pin := fun r => if r == ρ_in then nextIdx_pin r + 1 else nextIdx_pin r
          by_cases hbi : innerTy.hasBorrows = false
          · obtain ⟨H_u, hres_u⟩ := hmr ℓ_in innerTy hbor_m (by simp [hbi])
            have hp_step : (NestedInnerAddrPinsStep (GF := GF) sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer nextIdx_pin
                  (.borrowMut ℓ_in w) (.ref ρ_in innerTy .Mut)).1 =
                (match (wit.placePin (.loanInner (env_exec.innerOrigin ℓ_outer) ρ_in))[nextIdx_pin ρ_in]? with
                 | some p₀ => iprop((wit.L ℓ_in) ↦addr p₀) | none => iprop(∃ p₀, (wit.L ℓ_in) ↦addr p₀)) := by
              rw [NestedInnerAddrPinsStep.eq_def]; simp [hbi]
            by_cases hnm : needMut = false
            · subst hnm; simp only [Bool.false_eq_true, ↓reduceIte]
              icases (ih F.atInner innerTy t_in p_in v_in (cast (sc.ctx.carrier_ref ρ_in innerTy .Mut) a) nextIdx_core next₁_pin
                  hc_in htr_in hok' hOrig' hnl' hnr' hlit' hner_pair.2 hnbs' hnsb'
                  (fun σ τ_b hb => hsubB σ τ_b (.borrowMut hb)) (fun σ τ' hs => hsubS σ τ' (.borrowMut hs)) hi
                  (fun _ _ _ _ _ _ hm => False.elim (by cases hm))
                  (fun ℓ' ty' hm => hmr ℓ' ty' (.borrowMut hm))
                  (fun h => absurd h (by simp)) (fun h => absurd h (by simp))
                  (fun h σ τ_s e hm => h5 h σ τ_s e (.borrowMut hm))
                  (fun h1 h2 σ τ_s e hm => h8 h1 h2 σ τ_s e (.borrowMut hm))) $$ Hlb Hpl_in Hfr_in with
                ⟨_, Hshr_in, _, _⟩
              isplitr; · ipureintro; exact sp_slotCarrierBridgeRel_of_borrows hstaticWf.borrowsResolveNone hbt a
              isplitl [Hshr_in]; · rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]; iexact Hshr_in
              isplitl [Hhere]; · rw [hp_step]; iexact Hhere
              · itrivial
            · have hnm_t : needMut = true := Bool.eq_true_of_not_eq_false hnm
              subst hnm_t; simp only [↓reduceIte]
              obtain ⟨H_u', hres_u', hloan_ty⟩ := (hmf rfl ℓ_in innerTy hbor_m).1 (by simp [hbi])
              rw [hres_u] at hres_u'; cases hres_u'
              icases (LoanPlaceBounds.lookup_hi (GF := GF) hloan_ty) $$ Hlb Ha_in with ⟨%hal_in, #Hinb_in⟩
              icases (hBf_refLeaf rfl w innerTy t_in p_in v_in F.atInner _ hres_u hbi hok' hOrig' hnl' hnr' hlit' hnsb'
                  (fun σ τ_b hb => hsubB σ τ_b (.borrowMut hb)) (fun σ τ' hs => hsubS σ τ' (.borrowMut hs)) hc_in hi) $$ [Hpl_in Hfr_in] with
                ⟨%a_hi, %hrel_in, Hown_in, Hshr_in⟩
              · iframe Hpl_in Hfr_in
              ihave #Htk := hticket rfl ρ_in (nextIdx_core ρ_in) p_in $$ []
              isplitr; · ipureintro; exact sp_slotCarrierBridgeRel_of_borrows hstaticWf.borrowsResolveNone hbt a
              isplitl [Hshr_in]; · rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]; iexact Hshr_in
              isplitl [Hhere]; · rw [hp_step]; iexact Hhere
              · iexists .Ptr p_in.ptr, rty_ref.ty, rty_ref; isplitr; · ipureintro; exact ⟨hro, rfl⟩
                isplitl [Hpts_sub]; · rw [href, hpt_fn H_u hres_u]; iexact Hpts_sub
                · rw [ownNestedMutTargetValCore.eq_def]
                  simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hner_pair.1, hbi, Bool.not_false, hres_u]
                  iexists p_in, v_in, a_hi
                  isplitr; · ipureintro; exact ⟨rfl, by rw [href, hpt_fn H_u hres_u], hal_in, hrel_in⟩
                  iframe Hown_in Hinb_in Htk
          · have hbi_t : innerTy.hasBorrows = true := Bool.eq_true_of_not_eq_false hbi
            have hp_step : (NestedInnerAddrPinsStep (GF := GF) sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer nextIdx_pin
                  (.borrowMut ℓ_in w) (.ref ρ_in innerTy .Mut)).1 =
                iprop((match (wit.placePin (.loanInner (env_exec.innerOrigin ℓ_outer) ρ_in))[nextIdx_pin ρ_in]? with
                  | some p₀ => iprop((wit.L ℓ_in) ↦addr p₀) | none => iprop(∃ p₀, (wit.L ℓ_in) ↦addr p₀)) ∗
                  (NestedInnerAddrPinsStep sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer next₁_pin w innerTy).1) := by
              rw [NestedInnerAddrPinsStep.eq_def]; simp [hbi_t]
            let next₁_core := fun r => if r == ρ_in then nextIdx_core r + 1 else nextIdx_core r
            icases (ih F.atInner innerTy t_in p_in v_in (cast (sc.ctx.carrier_ref ρ_in innerTy .Mut) a) next₁_core next₁_pin
                hc_in htr_in hok' hOrig' hnl' hnr' hlit' hner_pair.2 hnbs' hnsb'
                (fun σ τ_b hb => hsubB σ τ_b (.borrowMut hb)) (fun σ τ' hs => hsubS σ τ' (.borrowMut hs)) hi
                (fun ℓ' r j ty' p' p₀ hm hget => by
                  have hd : (if ρ_in == r then 1 else 0) ≤ (if ρ_in == r then 1 else 0) + j := Nat.le_add_right _ _
                  have hleaf : SpNestedBorrowMutLeafAt ℓ' r ((if ρ_in == r then 1 else 0) + j) ty' (.borrowMut ℓ_in w) (.ref ρ_in innerTy .Mut) := by
                    rw [SpNestedBorrowMutLeafAt]; exact Or.inr ⟨hbi_t, hd, by simpa using hm⟩
                  have hget' : (wit.placePin (.loanInner (env_exec.innerOrigin ℓ_outer) r))[nextIdx_pin r + ((if ρ_in == r then 1 else 0) + j)]? = some p₀ := by
                    by_cases hrr : ρ_in = r
                    · subst hrr; simp only [next₁_pin, beq_self_eq_true, ↓reduceIte] at hget ⊢; rw [show nextIdx_pin ρ_in + (1 + j) = nextIdx_pin ρ_in + 1 + j by omega]; exact hget
                    · have hbf : (ρ_in == r) = false := beq_false_of_ne hrr
                      simp only [next₁_pin, hbf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hget ⊢; exact hget
                  exact hpin ℓ' r _ ty' p' p₀ hleaf hget')
                (fun ℓ' ty' hm => hmr ℓ' ty' (.borrowMut hm))
                (fun hnm ℓ' ty' hm => hmf hnm ℓ' ty' (.borrowMut hm))
                (fun hnm => by simpa [SpNestedBorrowShrEvalRel] using hsh hnm)
                (fun h σ τ_s e hm => h5 h σ τ_s e (.borrowMut hm))
                (fun h1 h2 σ τ_s e hm => h8 h1 h2 σ τ_s e (.borrowMut hm))) $$ Hlb Hpl_in Hfr_in with
              ⟨_, Hshr_in, Hpins_in, Hmut_in⟩
            isplitr; · ipureintro; exact sp_slotCarrierBridgeRel_of_borrows hstaticWf.borrowsResolveNone hbt a
            isplitl [Hshr_in]; · rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]; iexact Hshr_in
            isplitl [Hhere Hpins_in]; · rw [hp_step]; iframe Hhere Hpins_in
            · cases hnm : needMut
              · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
              · subst hnm; simp only [↓reduceIte] at Hmut_in ⊢
                icases Hmut_in with ⟨%mv_pt, %ty_pt, %rty_in', %⟨hri', hty_pt⟩, Hpts_in, Hcore_in⟩
                rw [hri] at hri'; cases hri'; subst hty_pt
                obtain ⟨hloan_fn, H_pt, hlay_pt⟩ := (hmf rfl ℓ_in innerTy hbor_m).2 hbi_t
                have hloan_ty := hloan_fn t_in rty_in hc_in hri
                icases (LoanPlaceBounds.lookup (GF := GF) hloan_ty) $$ Hlb Ha_in with ⟨%hal_in, #Hinb_in⟩
                have hlay_eq_pt : H_pt.semInterp.resolvedTy.ty.layout? T = some pt.layout :=
                  (hlay_pt rty_in.ty hloan_ty).trans hlay
                ihave #Hinb_pt : PlaceInboundsFor H_pt p_in :=
                  PlaceInboundsForTy_of_layout_eq (hlay_pt rty_in.ty hloan_ty).symm p_in $$ Hinb_in
                ihave #Htk := hticket rfl ρ_in (nextIdx_core ρ_in) p_in $$ []
                iexists .Ptr p_in.ptr, rty_ref.ty, rty_ref; isplitr; · ipureintro; exact ⟨hro, rfl⟩
                isplitl [Hpts_sub]; · rw [href]; iexact Hpts_sub
                · rw [ownNestedMutTargetValCore.eq_def]
                  simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hner_pair.1, hbi_t]
                  iexists p_in, H_pt, rty_in.ty, pt, mv_pt
                  isplitr; · ipureintro; exact ⟨rfl, href, hlay, hal_in, hlay_eq_pt⟩
                  have hnsl : ∀ el, rty_in.ty ≠ .Slice el := fun el heq => by rw [heq, Ty.layout?.eq_def] at hlay; simp at hlay
                  isplitl [Hpts_in]; · unfold liveOwnedPointeePts; cases htm : rty_in.ty with | Slice el => exact absurd htm (hnsl el) | _ => iexact Hpts_in
                  iframe Hinb_pt Htk Hcore_in
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple vs ih =>
    intro τ t_sub p_sub v_sub F a nextIdx_core nextIdx_pin hcomp htr ⟨R, hok⟩ hOrig hnl hnr hlit hner hnbs hnsb hsubB hsubS hev hpin hmr hmf hsh h5 h8
    obtain ⟨τs, rfl, hlen_ft⟩ := (sp_splitPendingArgOK_container_shape ⟨R, hok⟩).1 vs rfl
    by_cases hnb : (SymTy.tuple τs).hasBorrows = false
    · obtain ⟨H_b, hres_b⟩ := hcomp.resolve?_hi_of_hasBorrows_false hnb
      iintro _ Hpl Hfrac
      icases (hBf_plain (.tuple vs) (.tuple τs) t_sub p_sub v_sub F a hnb ⟨R, hok⟩ hOrig hnl hnr hlit hnsb hsubB hsubS hcomp hres_b hev) $$
          [Hpl Hfrac] with ⟨%hbr, Hshr, Hnm⟩
      · iframe Hpl Hfrac
      isplitr; · ipureintro; exact hbr
      isplitl [Hshr]; · iexact Hshr
      isplitr
      · have hp_e := (sp_nestedInnerAddrPins_of_noBorrowMut (GF := GF) sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer
            (.tuple vs) (.tuple τs) nextIdx_pin (sp_noBorrowMut_of_splitPendingArgOK R (.tuple vs) (.tuple τs) hok hnb)).1
        rw [hp_e]; itrivial
      · cases needMut
        · simp only [Bool.false_eq_true, ↓reduceIte] at Hnm ⊢; itrivial
        · simp only [↓reduceIte] at Hnm ⊢
          icases Hnm with ⟨%mv, %ty_mr, %rty_out, %⟨hro, hty⟩, Hpts, Hbf⟩
          iexists mv, ty_mr, rty_out; isplitr; · ipureintro; exact ⟨hro, hty⟩
          isplitl [Hpts]; · iexact Hpts
          · rw [ownNestedMutTargetValCore.eq_def]; simp only [hnb, Bool.not_false, ↓reduceIte]; iexact Hbf
    · have hbt : (SymTy.tuple τs).hasBorrows = true := Bool.eq_true_of_not_eq_false hnb
      cases hev with | tuple htup heq_c ha_eq =>
        iintro #Hlb Hpl Hfrac
        cases v_sub with
        | _ => all_goals try (unfold OwnValLoanFrac at Hfrac; rw [ownValLoanFracCore.eq_def] at Hfrac; irevert Hfrac; iintro %hf; exact False.elim hf)
        | tuple vls =>
          icases (OwnValLoanFrac_tuple_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F vs τs vls).1 $$ Hfrac with ⟨%⟨_, hlen_vt⟩, Hfl⟩
          icases (sp_unwrap_structTuple_compat γt τs hcomp htr rfl p_sub vls hlen_vt) $$ Hpl with
            ⟨%rty_out, %sizedFields, %head, %fieldApps, %id, %off, %⟨hro, hty_out, hwf_t, hal_t, hlen_vs, hlen_fa, hfa_comp, hfa_rty⟩,
              #Hpm, Hfl_pl, Hgaps⟩
          have hso : ∀ p ∈ vs.zip τs, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true := fun p hp => by
            have hzm : ∃ hx : p.1 ∈ vs, (⟨p.1, hx⟩, p.2) ∈ vs.attach.zip τs := by
              clear hcomp htr hok hOrig hnl hnr hlit hner hnbs hnsb hsubB hsubS htup hpin hmr hmf hsh h5 h8 ih hlen_vt hro hty_out hwf_t hal_t hlen_vs hlen_fa hfa_comp hfa_rty
              induction vs generalizing τs with | nil => cases hp | cons x xs ihx => cases τs with | nil => cases hp | cons y ys =>
                simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
                rcases hp with rfl | htl; exact ⟨.head _, .head _⟩
                obtain ⟨hx, hm⟩ := ihx htl (Nat.succ.inj hlen_ft); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm)⟩
            rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)
          have hnl' : ∀ f ∈ vs, f.hasLoans = false := fun f hf => by
            rw [SymVal.hasLoans, List.any_eq_false] at hnl; exact Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf⟩ (List.mem_attach _ _) ht
          have hnr' : ∀ f ∈ vs, ∀ ℓ', f.containsBorrowRes ℓ' = false := fun f hf ℓ' => by
            have h := hnr ℓ'; rw [SymVal.containsBorrowRes, List.any_eq_false] at h; exact Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) ht
          have hlit' : ∀ p ∈ vs.zip τs, SpPlainLitOk p.1 p.2 := (by simpa [SpPlainLitOk] using hlit).2
          have hner' : ∀ p ∈ vs.zip τs, SpNoErasedMutRegion p.1 p.2 := (by simpa [SpNoErasedMutRegion] using hner).2
          have hnbs' : ∀ p ∈ vs.zip τs, SpNoBorrowSlice p.1 p.2 := (by simpa [SpNoBorrowSlice] using hnbs).2
          have hnsb' : allowSymB = false → ∀ f ∈ vs, f.hasNoSymB = true := fun ha f hf => by
            have h := hnsb ha; simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at h
            exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩)
          have hsh_l : needMut = true → SpNestedBorrowShrEvalRelList sc.env sc.ctx sc.bridge wit.S wit.L shrPool vs
              (unpackRightProd sc.ctx τs (cast (sc.ctx.carrier_tuple τs) a)) := fun hnm => by
            have h0 := hsh hnm; rw [SpNestedBorrowShrEvalRel] at h0; simp only [hlen_ft, ↓reduceIte] at h0; exact h0
          have hlist : ∀ (gs : List SymVal) (us : List SymTy) (fas : List TyApp) (sfs : List (Offset × _root_.MiniRust.Ty))
              (vls' : List LLBCVal) (tup : rightProdType (us.map sc.ctx.carrier))
              (k : Nat) (ni_core ni_pin : RegionVar → Nat),
              (∀ g ∈ gs, ∀ (t' : SymTy) (tb : TyApp) (pb : MrPlace) (vb : LLBCVal) (Fb : BorShrFracMap) (ab : sc.ctx.carrier t') nc np,
                SymTyAppCompat sc.env t' tb → TyApp.TraitRefsWf T pc.env.prog tb →
                (∃ R', splitPendingArgOK R' g t' = true ∨ splitPendingArgOKDag R' g t' = true) →
                SymBOrigTyOk sc.env.krate wit.Γ_symB g t' → g.hasLoans = false → (∀ ℓ', g.containsBorrowRes ℓ' = false) →
                SpPlainLitOk g t' → SpNoErasedMutRegion g t' → SpNoBorrowSlice g t' → (allowSymB = false → g.hasNoSymB = true) →
                (∀ σ τ_b, symValContainsSymBTy σ τ_b g → SymStateContainsEnvSymBTy Ω σ τ_b) →
                (∀ σ τ', symValContainsSymTy σ τ' g → SpSymCoh sc wit.Γ vals_e σ τ') →
                EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_e vals_e g t' ab →
                (∀ ℓ_in r j ty' p_in p₀, SpNestedBorrowMutLeafAt ℓ_in r j ty' g t' →
                  (wit.placePin (.loanInner (env_exec.innerOrigin ℓ_outer) r))[np r + j]? = some p₀ → ((wit.L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝) →
                (∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' g t' → !ty'.hasBorrows = true → ∃ H_u, sc.env.resolve? ty' = some H_u) →
                (needMut = true → ∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' g t' →
                  (!ty'.hasBorrows = true → ∃ H_u, sc.env.resolve? ty' = some H_u ∧ wit.loanTy? (wit.L ℓ_in) = some H_u.semInterp.resolvedTy.ty) ∧
                  (ty'.hasBorrows = true → (∀ t_n rty_n, SymTyAppCompat sc.env ty' t_n → TyApp.resolve? T pc sc.env.hκ.toInstCtx t_n false 64 = .ok rty_n → wit.loanTy? (wit.L ℓ_in) = some rty_n.ty) ∧
                    ∃ H_pt : HiTyRel T GF Eff pc, ∀ ty_l, wit.loanTy? (wit.L ℓ_in) = some ty_l → H_pt.semInterp.resolvedTy.ty.layout? T = ty_l.layout? T)) →
                (needMut = true → SpNestedBorrowShrEvalRel sc.env sc.ctx sc.bridge wit.S wit.L shrPool g t' ab) →
                (allowSymB = true → ∀ σ τ_s e, SpNestedSymBAt σ τ_s g t' → τ_s.hasBorrows = true → wit.Γ_symB.get? σ = some e →
                  (∃ R_e, splitPendingArgOKDag R_e e.valSym e.origTy = true) ∧ SpSubPlainResolveOk sc.env e.valSym e.origTy ∧
                  SpPlainLitOk e.valSym e.origTy ∧ SpNoErasedMutRegion e.valSym e.origTy ∧ SpNoBorrowSlice e.valSym e.origTy) →
                (allowSymB = true → needMut = true → ∀ σ τ_s e, SpNestedSymBAt σ τ_s g t' → τ_s.hasBorrows = true → wit.Γ_symB.get? σ = some e →
                  (∃ R_e, splitPendingArgOKDag R_e e.valSym e.origTy = true) ∧
                  (∀ a_e : sc.ctx.carrier e.origTy,
                    EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB e.valSym e.origTy a_e →
                    SpNestedBorrowShrEvalRel sc.env sc.ctx sc.bridge wit.S wit.L shrPool e.valSym e.origTy a_e) ∧
                  (∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' e.valSym e.origTy → !ty'.hasBorrows = true ∧ ∃ H_u, sc.env.resolve? ty' = some H_u ∧ wit.loanTy? (wit.L ℓ_in) = some H_u.semInterp.resolvedTy.ty) ∧
                  SpSubPlainResolveOk sc.env e.valSym e.origTy ∧
                  (∀ s τ₀, symValContainsSymTy s τ₀ e.valSym → wit.vals_symB s τ₀ = env_exec.vals s τ₀)) →
                LoanPlaceBounds T wit.loanTy? -∗ (evalTyAppPreds sc.env.hκ.toInstCtx tb).ownPlace γt pb vb -∗
                OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Fb g t' vb -∗
                  ⌜SlotCarrierBridgeRel sc.env sc.ctx sc.bridge t' ab⌝ ∗ SplitPendingValShrOnly sc.env.krate wit.L wit.Γ_symB wit.S γt Fb g t' ∗
                  (NestedInnerAddrPinsStep sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer np g t').1 ∗
                  (if needMut then ∃ mv ty_mr rty_o, ⌜TyApp.resolve? T pc sc.env.hκ.toInstCtx tb false 64 = .ok rty_o ∧ ty_mr = rty_o.ty⌝ ∗
                    live_place_pts T pc.env pb (.own 1) mv ty_mr ∗
                    ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool ticket γt (wit.L ℓ_outer) 32 t' ab mv ty_mr nc
                   else iprop(emp))) →
              gs.length = us.length → fas.length = us.length → vls'.length = sfs.length → sfs.length = us.length →
              (∀ i t_i f_i, us[i]? = some t_i → fas[i]? = some f_i → SymTyAppCompat sc.env t_i f_i ∧ TyApp.TraitRefsWf T pc.env.prog f_i) →
              (∀ i f_i off_i fty_i, fas[i]? = some f_i → sfs[i]? = some (off_i, fty_i) → ∃ rty_i, TyApp.resolve? T pc sc.env.hκ.toInstCtx f_i false 64 = .ok rty_i ∧ rty_i.ty = fty_i) →
              (∀ p ∈ gs.zip us, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true) →
              SymBOrigTyOkList sc.env.krate wit.Γ_symB gs us →
              (∀ g ∈ gs, g.hasLoans = false) → (∀ g ∈ gs, ∀ ℓ', g.containsBorrowRes ℓ' = false) →
              (∀ p ∈ gs.zip us, SpPlainLitOk p.1 p.2) → (∀ p ∈ gs.zip us, SpNoErasedMutRegion p.1 p.2) → (∀ p ∈ gs.zip us, SpNoBorrowSlice p.1 p.2) →
              (allowSymB = false → ∀ g ∈ gs, g.hasNoSymB = true) →
              (∀ g ∈ gs, ∀ σ τ_b, symValContainsSymBTy σ τ_b g → SymStateContainsEnvSymBTy Ω σ τ_b) →
              (∀ g ∈ gs, ∀ σ τ', symValContainsSymTy σ τ' g → SpSymCoh sc wit.Γ vals_e σ τ') →
              EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_e vals_e gs us tup →
              (∀ ℓ_in r j ty' p_in p₀, (∃ idx (hlt1 : idx < gs.length) (hlt2 : idx < us.length),
                  let preSum := (((gs.take idx).attach.zip (us.take idx)).map fun p => spNestedMutCount r p.1.1 p.2).sum
                  preSum ≤ j ∧ SpNestedBorrowMutLeafAt ℓ_in r (j - preSum) ty' (gs[idx]) (us[idx])) →
                (wit.placePin (.loanInner (env_exec.innerOrigin ℓ_outer) r))[ni_pin r + j]? = some p₀ → ((wit.L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝) →
              (∀ p ∈ gs.zip us, ∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' p.1 p.2 → !ty'.hasBorrows = true → ∃ H_u, sc.env.resolve? ty' = some H_u) →
              (needMut = true → ∀ p ∈ gs.zip us, ∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' p.1 p.2 →
                (!ty'.hasBorrows = true → ∃ H_u, sc.env.resolve? ty' = some H_u ∧ wit.loanTy? (wit.L ℓ_in) = some H_u.semInterp.resolvedTy.ty) ∧
                (ty'.hasBorrows = true → (∀ t_n rty_n, SymTyAppCompat sc.env ty' t_n → TyApp.resolve? T pc sc.env.hκ.toInstCtx t_n false 64 = .ok rty_n → wit.loanTy? (wit.L ℓ_in) = some rty_n.ty) ∧
                  ∃ H_pt : HiTyRel T GF Eff pc, ∀ ty_l, wit.loanTy? (wit.L ℓ_in) = some ty_l → H_pt.semInterp.resolvedTy.ty.layout? T = ty_l.layout? T)) →
              (needMut = true → SpNestedBorrowShrEvalRelList sc.env sc.ctx sc.bridge wit.S wit.L shrPool gs (unpackRightProd sc.ctx us tup)) →
              (allowSymB = true → ∀ p ∈ gs.zip us, ∀ σ τ_s e, SpNestedSymBAt σ τ_s p.1 p.2 → τ_s.hasBorrows = true → wit.Γ_symB.get? σ = some e →
                (∃ R_e, splitPendingArgOKDag R_e e.valSym e.origTy = true) ∧ SpSubPlainResolveOk sc.env e.valSym e.origTy ∧
                SpPlainLitOk e.valSym e.origTy ∧ SpNoErasedMutRegion e.valSym e.origTy ∧ SpNoBorrowSlice e.valSym e.origTy) →
              (allowSymB = true → needMut = true → ∀ p ∈ gs.zip us, ∀ σ τ_s e, SpNestedSymBAt σ τ_s p.1 p.2 → τ_s.hasBorrows = true → wit.Γ_symB.get? σ = some e →
                (∃ R_e, splitPendingArgOKDag R_e e.valSym e.origTy = true) ∧
                (∀ a_e : sc.ctx.carrier e.origTy,
                  EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB e.valSym e.origTy a_e →
                  SpNestedBorrowShrEvalRel sc.env sc.ctx sc.bridge wit.S wit.L shrPool e.valSym e.origTy a_e) ∧
                (∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' e.valSym e.origTy → !ty'.hasBorrows = true ∧ ∃ H_u, sc.env.resolve? ty' = some H_u ∧ wit.loanTy? (wit.L ℓ_in) = some H_u.semInterp.resolvedTy.ty) ∧
                SpSubPlainResolveOk sc.env e.valSym e.origTy ∧
                (∀ s τ₀, symValContainsSymTy s τ₀ e.valSym → wit.vals_symB s τ₀ = env_exec.vals s τ₀)) →
              evalOwnPlaceFieldList sc.env.hκ.toInstCtx (evalTyAppPreds sc.env.hκ.toInstCtx) fas p_sub sfs γt vls' 64 -∗
              ownValLoanFracListCore sc.env wit.L wit.Γ wit.Γ_symB wit.S γt true F k gs us vls' -∗
                SplitPendingValShrOnlyList sc.env.krate wit.L wit.Γ_symB wit.S γt F k gs us ∗
                (NestedInnerAddrPinsList sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer ni_pin gs us).1 ∗
                (if needMut then
                  ∃ mvs : List MrValue, ⌜mvs.length = sfs.length⌝ ∗
                    ([∗list] f; v ∈ sfs; mvs, live_place_pts T pc.env (placeOffset p_sub f.1) (.own 1) v f.2) ∗
                    ownNestedMutTargetValCoreList sc.env sc.ctx sc.bridge opaqueSpec shrPool ticket γt (wit.L ℓ_outer) 32
                      us (unpackRightProd sc.ctx us tup) (mvs.zip (sfs.map (·.2))) ni_core
                 else iprop(emp)) := by
            intro gs; induction gs with
            | nil =>
              intro us fas sfs vls' tup k ni_core ni_pin _ hl1 hl2 hl3 hl4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              cases us with | cons _ _ => simp at hl1 | nil => cases fas with | cons _ _ => simp at hl2 | nil =>
                cases sfs with | cons _ _ => simp at hl4 | nil => cases vls' with | cons _ _ => simp at hl3 | nil =>
                  iintro _ _
                  isplitr; · rw [SplitPendingValShrOnlyList.eq_def]; itrivial
                  isplitr; · rw [NestedInnerAddrPinsList.eq_def]; itrivial
                  · cases needMut
                    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
                    · simp only [↓reduceIte]; iexists []
                      isplitr; · ipureintro; rfl
                      isplitr; · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
                      · rw [ownNestedMutTargetValCoreList.eq_def]; itrivial
            | cons g gs ihg =>
              intro us fas sfs vls' tup k ni_core ni_pin hih hl1 hl2 hl3 hl4 hc_fa hr_fa hs_u hO_u hnl_u hnr_u hlt_u hne_u hnb_u hsb_u hB_u hS_u he_u hpn_u hmr_u hmf_u hsh_u h5_u h8_u
              cases us with | nil => simp at hl1 | cons u us =>
                cases fas with | nil => simp at hl2 | cons fa fas =>
                  cases sfs with | nil => simp at hl4 | cons ⟨off_i, fty_i⟩ sfs =>
                    cases vls' with | nil => simp at hl3 | cons vl' vls' =>
                      rw [SymBOrigTyOkList.eq_def] at hO_u
                      rw [evalOwnPlaceFieldList.eq_def, ownValLoanFracListCore.eq_def]
                      obtain ⟨hc_hd, htr_hd⟩ := hc_fa 0 u fa rfl rfl
                      obtain ⟨rty_hd, hro_hd, hty_hd⟩ := hr_fa 0 fa off_i fty_i rfl rfl
                      have ⟨ha_hd, he_hd, he_tl_fn⟩ : ∃ (a_hd : sc.ctx.carrier u),
                          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_e vals_e g u a_hd ∧
                          ∀ (tup_tl : rightProdType (us.map sc.ctx.carrier)),
                            HEq tup (match us with | [] => (a_hd : rightProdType (u :: [])) | _ :: _ => (a_hd, tup_tl)) := by
                        cases us with
                        | nil => cases gs with | cons _ _ => simp at hl1 | nil => cases he_u with | single h_a => exact ⟨_, h_a, fun _ => .rfl⟩
                        | cons u₂ us₂ => cases gs with | nil => simp at hl1 | cons g₂ gs₂ => cases he_u with | cons h_a _ => exact ⟨_, h_a, fun _ => .rfl⟩
                      iintro ⟨Hpl_hd, Hpl_tl⟩ ⟨Hfr_hd, Hfr_tl⟩
                      have hsh_hd : needMut = true → SpNestedBorrowShrEvalRel sc.env sc.ctx sc.bridge wit.S wit.L shrPool g u _ := fun hnm => by
                        have h0 := hsh_u hnm
                        cases us with
                        | nil => cases gs with | cons _ _ => simp at hl1 | nil => cases he_u with | single _ =>
                          simpa [unpackRightProd, SpNestedBorrowShrEvalRelList] using h0.1
                        | cons _ _ => cases gs with | nil => simp at hl1 | cons _ _ => cases he_u with | cons _ _ =>
                          simpa [unpackRightProd, SpNestedBorrowShrEvalRelList] using h0.1
                      have hpn_hd : ∀ ℓ_in r j ty' p_in p₀, SpNestedBorrowMutLeafAt ℓ_in r j ty' g u →
                          (wit.placePin (.loanInner (env_exec.innerOrigin ℓ_outer) r))[ni_pin r + j]? = some p₀ → ((wit.L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝ :=
                        fun ℓ_in r j ty' p_in p₀ hm => hpn_u ℓ_in r j ty' p_in p₀ ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, by simp, by simpa using hm⟩
                      icases (hih g (.head _) u fa (placeOffset p_sub off_i) vl' (F.atIdx k) _ ni_core ni_pin
                          hc_hd htr_hd ⟨R, hs_u _ (.head _)⟩ hO_u.1 (hnl_u g (.head _)) (hnr_u g (.head _))
                          (hlt_u _ (.head _)) (hne_u _ (.head _)) (hnb_u _ (.head _)) (fun h => hsb_u h g (.head _))
                          (hB_u g (.head _)) (hS_u g (.head _)) he_hd hpn_hd
                          (hmr_u _ (.head _)) (fun hnm => hmf_u hnm _ (.head _)) hsh_hd
                          (fun h => h5_u h _ (.head _)) (fun h1 h2 => h8_u h1 h2 _ (.head _))) $$ Hlb Hpl_hd Hfr_hd with
                        ⟨_, Hshr_hd, Hpins_hd, Hmut_hd⟩
                      have hni_pin2 := sp_nestedMutCount_eq_pin_count (GF := GF) sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer g u ni_pin ⟨R, hs_u _ (.head _)⟩
                      let ni_pin2 := (NestedInnerAddrPinsStep sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer ni_pin g u).2
                      let ni_core2 := countNestedMutLeaves sc.env.krate sc.ctx 32 u _ ni_core
                      -- Handle `gs = []` vs `gs = g₂ :: gs₂` cleanly for `unpackRightProd` & `EvalSymValTuple`:
                      cases us with
                      | nil =>
                        cases gs with | cons _ _ => simp at hl1 | nil => cases fas with | cons _ _ => simp at hl2 | nil =>
                          cases sfs with | cons _ _ => simp at hl4 | nil => cases vls' with | cons _ _ => simp at hl3 | nil =>
                            cases he_u with | single h_a =>
                              have hup_eq : unpackRightProd sc.ctx [u] tup = [⟨u, ha_hd⟩] := rfl
                              isplitl [Hshr_hd]; · rw [SplitPendingValShrOnlyList.eq_def, SplitPendingValShrOnlyList.eq_def]; isplitl [Hshr_hd]; · iexact Hshr_hd; · itrivial
                              isplitl [Hpins_hd]; · rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; isplitl [Hpins_hd]; · iexact Hpins_hd; · itrivial
                              · cases hnm : needMut
                                · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
                                · subst hnm; simp only [↓reduceIte] at Hmut_hd ⊢
                                  icases Hmut_hd with ⟨%mv_hd, %ty_hd, %rty_hd', %⟨hro', hty'⟩, Hpts_hd, Hcore_hd⟩
                                  rw [hro_hd] at hro'; cases hro'; subst hty'; rw [hty_hd] at Hpts_hd Hcore_hd
                                  iexists [mv_hd]; isplitr; · ipureintro; rfl
                                  isplitl [Hpts_hd]; · iapply (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mpr; isplitl [Hpts_hd]; · iexact Hpts_hd; · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
                                  · rw [hup_eq, List.zip_cons_cons, List.zip_nil_left, ownNestedMutTargetValCoreList.eq_def]; dsimp only
                                    simp only [↓reduceDIte, cast_eq]
                                    isplitl [Hcore_hd]; · iexact Hcore_hd
                                    · rw [ownNestedMutTargetValCoreList.eq_def]; itrivial
                      | cons u₂ us₂ =>
                        cases gs with | nil => simp at hl1 | cons g₂ gs₂ => cases fas with | nil => simp at hl2 | cons fa₂ fas₂ =>
                          cases sfs with | nil => simp at hl4 | cons sf₂ sfs₂ => cases vls' with | nil => simp at hl3 | cons vl₂ vls₂ =>
                            cases he_u with | cons h_a h_tl =>
                              icases (ihg (u₂ :: us₂) (fa₂ :: fas₂) (sf₂ :: sfs₂) (vl₂ :: vls₂) tup.2 (k + 1) ni_core2 ni_pin2
                                  (fun z hz => hih z (.tail _ hz)) (Nat.succ.inj hl1) (Nat.succ.inj hl2) (Nat.succ.inj hl3) (Nat.succ.inj hl4)
                                  (fun i t' f' ht' hf' => hc_fa (i + 1) t' f' ht' hf')
                                  (fun i f' o' ft' hf' hs' => hr_fa (i + 1) f' o' ft' hf' hs')
                                  (fun q hq => hs_u q (.tail _ hq)) hO_u.2 (fun z hz => hnl_u z (.tail _ hz)) (fun z hz => hnr_u z (.tail _ hz))
                                  (fun q hq => hlt_u q (.tail _ hq)) (fun q hq => hne_u q (.tail _ hq)) (fun q hq => hnb_u q (.tail _ hq))
                                  (fun h z hz => hsb_u h z (.tail _ hz)) (fun z hz => hB_u z (.tail _ hz)) (fun z hz => hS_u z (.tail _ hz))
                                  h_tl
                                  (fun ℓ_in r j ty' p_in p₀ ⟨idx, hk1, hk2, hpre, hm⟩ hget => by
                                    have hget' : (wit.placePin (.loanInner (env_exec.innerOrigin ℓ_outer) r))[ni_pin r + (spNestedMutCount r g u + j)]? = some p₀ := by
                                      rw [← Nat.add_assoc]; rw [hni_pin2] at hget; exact hget
                                    have hpre_full : ((((List.take (idx + 1) (g :: g₂ :: gs₂)).attach.zip (List.take (idx + 1) (u :: u₂ :: us₂))).map
                                        fun p => spNestedMutCount r p.1.1 p.2).sum) = spNestedMutCount r g u +
                                        ((((g₂ :: gs₂).take idx).attach.zip ((u₂ :: us₂).take idx)).map fun p => spNestedMutCount r p.1.1 p.2).sum := by
                                      simp only [List.take_succ_cons, List.attach_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, List.zip_map_left, List.map_map]; rfl
                                    refine hpn_u ℓ_in r (spNestedMutCount r g u + j) ty' p_in p₀
                                      ⟨idx + 1, Nat.succ_lt_succ hk1, Nat.succ_lt_succ hk2, by rw [hpre_full]; omega, ?_⟩ hget'
                                    rw [hpre_full, show spNestedMutCount r g u + j - (spNestedMutCount r g u +
                                      ((((g₂ :: gs₂).take idx).attach.zip ((u₂ :: us₂).take idx)).map fun p => spNestedMutCount r p.1.1 p.2).sum) =
                                      j - ((((g₂ :: gs₂).take idx).attach.zip ((u₂ :: us₂).take idx)).map fun p => spNestedMutCount r p.1.1 p.2).sum by omega]
                                    exact hm)
                                  (fun q hq => hmr_u q (.tail _ hq)) (fun hnm q hq => hmf_u hnm q (.tail _ hq))
                                  (fun hnm => by have h0 := hsh_u hnm; exact h0.2)
                                  (fun h q hq => h5_u h q (.tail _ hq)) (fun h1 h2 q hq => h8_u h1 h2 q (.tail _ hq))) $$ Hpl_tl Hfr_tl with
                                ⟨Hshr_tl, Hpins_tl, Hmut_tl⟩
                              isplitl [Hshr_hd Hshr_tl]; · rw [SplitPendingValShrOnlyList.eq_def]; iframe Hshr_hd Hshr_tl
                              isplitl [Hpins_hd Hpins_tl]; · rw [NestedInnerAddrPinsList.eq_def]; iframe Hpins_hd Hpins_tl
                              · cases hnm : needMut
                                · simp only [Bool.false_eq_true, ↓reduceIte] at Hmut_tl ⊢; itrivial
                                · subst hnm; simp only [↓reduceIte] at Hmut_hd Hmut_tl ⊢
                                  icases Hmut_hd with ⟨%mv_hd, %ty_hd, %rty_hd', %⟨hro', hty'⟩, Hpts_hd, Hcore_hd⟩
                                  rw [hro_hd] at hro'; cases hro'; subst hty'; rw [hty_hd] at Hpts_hd Hcore_hd
                                  icases Hmut_tl with ⟨%mvs_tl, %hlen_mvs, Hpts_tl, Hcore_tl⟩
                                  iexists (mv_hd :: mvs_tl); isplitr; · ipureintro; simpa using hlen_mvs
                                  isplitl [Hpts_hd Hpts_tl]; · iapply (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mpr; iframe Hpts_hd Hpts_tl
                                  · rw [unpackRightProd, ownNestedMutTargetValCoreList.eq_def]; dsimp only
                                    simp only [↓reduceDIte, cast_eq]; iframe Hcore_hd Hcore_tl
          have hca_tup : cast (sc.ctx.carrier_tuple τs) a = tup := by rw [ha_eq]; simp
          icases (hlist vs τs fieldApps sizedFields vls tup 0 nextIdx_core nextIdx_pin
              (fun g hg => ih g hg) hlen_ft hlen_fa.symm (hlen_vs.trans hlen_fa.symm |>.trans (Nat.eq_comm.mp hlen_vs) |>.symm |> fun _ => by omega)
              (hlen_vs.symm.trans (hlen_vt.trans hlen_ft)) hfa_comp hfa_rty hso
              (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig) hnl' hnr' hlit' hner' hnbs' hnsb'
              (fun g hg σ τ_b hb => hsubB σ τ_b (.tuple hg hb)) (fun g hg σ τ' hs => hsubS σ τ' (.tuple hg hs))
              htup (fun ℓ_in r j ty' p_in p₀ hex => hpin ℓ_in r j ty' p_in p₀ (by rw [SpNestedBorrowMutLeafAt]; exact hex))
              (fun p hp ℓ_in ty' hm => hmr ℓ_in ty' (.tuple hp hm))
              (fun hnm p hp ℓ_in ty' hm => hmf hnm ℓ_in ty' (.tuple hp hm))
              (fun hnm => by simpa [hca_tup] using hsh_l hnm)
              (fun h p hp σ τ_s e hm => h5 h σ τ_s e (.tuple hp hm))
              (fun h1 h2 p hp σ τ_s e hm => h8 h1 h2 σ τ_s e (.tuple hp hm))) $$ Hfl_pl Hfl with
            ⟨Hshr_l, Hpins_l, Hmut_l⟩
          isplitr; · ipureintro; exact sp_slotCarrierBridgeRel_of_borrows hstaticWf.borrowsResolveNone hbt a
          isplitl [Hshr_l]; · rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]; iexact Hshr_l
          isplitl [Hpins_l]; · rw [NestedInnerAddrPinsStep.eq_def]; iexact Hpins_l
          · cases hnm : needMut
            · simp only [Bool.false_eq_true, ↓reduceIte] at Hmut_l ⊢; itrivial
            · subst hnm; simp only [↓reduceIte] at Hmut_l ⊢
              icases Hmut_l with ⟨%mvs, %hlen_mvs, Hpts_mvs, Hcore_mvs⟩
              iexists .Tuple mvs, rty_out.ty, rty_out; isplitr; · ipureintro; exact ⟨hro, rfl⟩
              isplitl [Hpts_mvs Hgaps]
              · rw [hty_out]; iapply (live_place_pts_tuple_split pc.env p_sub (.own 1) mvs sizedFields head hwf_t
                    (sp_hooks_tupleFieldsAligned_forall p_sub sizedFields hal_t)).mpr
                iexists id, off; isplitr; · iexact Hpm
                isplitr; · ipureintro; exact hlen_mvs
                iframe Hpts_mvs Hgaps
              · rw [ownNestedMutTargetValCore.eq_def]; simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hty_out, hca_tup]
                have hparts : mrTupleParts? (.Tuple mvs) (.Tuple sizedFields head none) = some (mvs.zip (sizedFields.map (·.2))) := by
                  simp [mrTupleParts?, hlen_mvs]
                rw [hparts]; dsimp only
                have hlen_p : τs.length = (mvs.zip (sizedFields.map (·.2))).length := by
                  simp [hlen_mvs, hlen_vs.symm.trans (hlen_vt.trans hlen_ft)]
                rw [dif_pos hlen_p]; iexact Hcore_mvs
  | array et es ih =>
    intro τ t_sub p_sub v_sub F a nextIdx_core nextIdx_pin hcomp htr ⟨R, hok⟩ hOrig hnl hnr hlit hner hnbs hnsb hsubB hsubS hev hpin hmr hmf hsh h5 h8
    obtain ⟨elemTy, len, rfl, hlen_el⟩ := (sp_splitPendingArgOK_container_shape ⟨R, hok⟩).2.2.1 et es rfl
    by_cases hnb : (SymTy.array elemTy len).hasBorrows = false
    · obtain ⟨H_b, hres_b⟩ := hcomp.resolve?_hi_of_hasBorrows_false hnb
      iintro _ Hpl Hfrac
      icases (hBf_plain (.array et es) (.array elemTy len) t_sub p_sub v_sub F a hnb ⟨R, hok⟩ hOrig hnl hnr hlit hnsb hsubB hsubS hcomp hres_b hev) $$
          [Hpl Hfrac] with ⟨%hbr, Hshr, Hnm⟩
      · iframe Hpl Hfrac
      isplitr; · ipureintro; exact hbr
      isplitl [Hshr]; · iexact Hshr
      isplitr
      · have hp_e := (sp_nestedInnerAddrPins_of_noBorrowMut (GF := GF) sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer
            (.array et es) (.array elemTy len) nextIdx_pin (sp_noBorrowMut_of_splitPendingArgOK R (.array et es) (.array elemTy len) hok hnb)).1
        rw [hp_e]; itrivial
      · cases needMut
        · simp only [Bool.false_eq_true, ↓reduceIte] at Hnm ⊢; itrivial
        · simp only [↓reduceIte] at Hnm ⊢
          icases Hnm with ⟨%mv, %ty_mr, %rty_out, %⟨hro, hty⟩, Hpts, Hbf⟩
          iexists mv, ty_mr, rty_out; isplitr; · ipureintro; exact ⟨hro, hty⟩
          isplitl [Hpts]; · iexact Hpts
          · rw [ownNestedMutTargetValCore.eq_def]; simp only [hnb, Bool.not_false, ↓reduceIte]; iexact Hbf
    · have hbt : (SymTy.array elemTy len).hasBorrows = true := Bool.eq_true_of_not_eq_false hnb
      cases hev with
      | sliceAsArray _ _ _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
      | array _ _ helems =>
        iintro #Hlb Hpl Hfrac
        cases v_sub with
        | _ => all_goals try (unfold OwnValLoanFrac at Hfrac; rw [ownValLoanFracCore.eq_def] at Hfrac; irevert Hfrac; iintro %hf; exact False.elim hf)
        | array vls =>
          icases (OwnValLoanFrac_array_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F et es elemTy len vls).1 $$ Hfrac with ⟨%⟨_, hlen_vl⟩, Hfl⟩
          icases (sp_unwrap_array_compat γt elemTy len hcomp htr rfl p_sub vls (hlen_vl.trans hlen_el)) $$ Hpl with
            ⟨%rty_out, %elemApp, %mElem, %mCount, %elemSz, %elemAl, %id, %off,
              %⟨hro, hty_out, hc_el, htr_el, hwf_a, hlay_el, hlen_mc, rty_el, hro_el, hty_el⟩, #Hpm, Hel_pl⟩
          have hso : ∀ e ∈ es, splitPendingArgOK R e elemTy = true ∨ splitPendingArgOKDag R e elemTy = true := fun e he => by
            rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, he⟩ (List.mem_attach _ _))
          have hnl' : ∀ f ∈ es, f.hasLoans = false := fun f hf => by
            rw [SymVal.hasLoans, List.any_eq_false] at hnl; exact Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf⟩ (List.mem_attach _ _) ht
          have hnr' : ∀ f ∈ es, ∀ ℓ', f.containsBorrowRes ℓ' = false := fun f hf ℓ' => by
            have h := hnr ℓ'; rw [SymVal.containsBorrowRes, List.any_eq_false] at h; exact Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) ht
          have hlit' : ∀ f ∈ es, SpPlainLitOk f elemTy := by rw [SpPlainLitOk.eq_def] at hlit; exact hlit.2
          have hner' : ∀ f ∈ es, SpNoErasedMutRegion f elemTy := by simpa [SpNoErasedMutRegion] using hner
          have hnbs' : ∀ f ∈ es, SpNoBorrowSlice f elemTy := by simpa [SpNoBorrowSlice] using hnbs
          have hnsb' : allowSymB = false → ∀ f ∈ es, f.hasNoSymB = true := fun ha f hf => by
            have h := hnsb ha; simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at h
            exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩)
          have hsh_l : needMut = true → SpNestedBorrowShrEvalRelElem sc.env sc.ctx sc.bridge wit.S wit.L shrPool elemTy
              (es.zip (cast (sc.ctx.carrier_array elemTy len) a)) := fun hnm => by
            have h0 := hsh hnm; rw [SpNestedBorrowShrEvalRel] at h0; simp only [hlen_el, ↓reduceIte] at h0; exact h0
          have hlist : ∀ (gs : List SymVal) (vls' : List LLBCVal) (xs : List (sc.ctx.carrier elemTy))
              (k idx_pl : Nat) (ni_core ni_pin : RegionVar → Nat),
              (∀ g ∈ gs, ∀ (Fb : BorShrFracMap) (pb : MrPlace) (vb : LLBCVal) (ab : sc.ctx.carrier elemTy) nc np,
                (∃ R', splitPendingArgOK R' g elemTy = true ∨ splitPendingArgOKDag R' g elemTy = true) →
                SymBOrigTyOk sc.env.krate wit.Γ_symB g elemTy → g.hasLoans = false → (∀ ℓ', g.containsBorrowRes ℓ' = false) →
                SpPlainLitOk g elemTy → SpNoErasedMutRegion g elemTy → SpNoBorrowSlice g elemTy → (allowSymB = false → g.hasNoSymB = true) →
                (∀ σ τ_b, symValContainsSymBTy σ τ_b g → SymStateContainsEnvSymBTy Ω σ τ_b) →
                (∀ σ τ', symValContainsSymTy σ τ' g → SpSymCoh sc wit.Γ vals_e σ τ') →
                EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_e vals_e g elemTy ab →
                (∀ ℓ_in r j ty' p_in p₀, SpNestedBorrowMutLeafAt ℓ_in r j ty' g elemTy →
                  (wit.placePin (.loanInner (env_exec.innerOrigin ℓ_outer) r))[np r + j]? = some p₀ → ((wit.L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝) →
                (∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' g elemTy → !ty'.hasBorrows = true → ∃ H_u, sc.env.resolve? ty' = some H_u) →
                (needMut = true → ∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' g elemTy →
                  (!ty'.hasBorrows = true → ∃ H_u, sc.env.resolve? ty' = some H_u ∧ wit.loanTy? (wit.L ℓ_in) = some H_u.semInterp.resolvedTy.ty) ∧
                  (ty'.hasBorrows = true → (∀ t_n rty_n, SymTyAppCompat sc.env ty' t_n → TyApp.resolve? T pc sc.env.hκ.toInstCtx t_n false 64 = .ok rty_n → wit.loanTy? (wit.L ℓ_in) = some rty_n.ty) ∧
                    ∃ H_pt : HiTyRel T GF Eff pc, ∀ ty_l, wit.loanTy? (wit.L ℓ_in) = some ty_l → H_pt.semInterp.resolvedTy.ty.layout? T = ty_l.layout? T)) →
                (needMut = true → SpNestedBorrowShrEvalRel sc.env sc.ctx sc.bridge wit.S wit.L shrPool g elemTy ab) →
                (allowSymB = true → ∀ σ τ_s e, SpNestedSymBAt σ τ_s g elemTy → τ_s.hasBorrows = true → wit.Γ_symB.get? σ = some e →
                  (∃ R_e, splitPendingArgOKDag R_e e.valSym e.origTy = true) ∧ SpSubPlainResolveOk sc.env e.valSym e.origTy ∧
                  SpPlainLitOk e.valSym e.origTy ∧ SpNoErasedMutRegion e.valSym e.origTy ∧ SpNoBorrowSlice e.valSym e.origTy) →
                (allowSymB = true → needMut = true → ∀ σ τ_s e, SpNestedSymBAt σ τ_s g elemTy → τ_s.hasBorrows = true → wit.Γ_symB.get? σ = some e →
                  (∃ R_e, splitPendingArgOKDag R_e e.valSym e.origTy = true) ∧
                  (∀ a_e : sc.ctx.carrier e.origTy,
                    EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB e.valSym e.origTy a_e →
                    SpNestedBorrowShrEvalRel sc.env sc.ctx sc.bridge wit.S wit.L shrPool e.valSym e.origTy a_e) ∧
                  (∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' e.valSym e.origTy → !ty'.hasBorrows = true ∧ ∃ H_u, sc.env.resolve? ty' = some H_u ∧ wit.loanTy? (wit.L ℓ_in) = some H_u.semInterp.resolvedTy.ty) ∧
                  SpSubPlainResolveOk sc.env e.valSym e.origTy ∧
                  (∀ s τ₀, symValContainsSymTy s τ₀ e.valSym → wit.vals_symB s τ₀ = env_exec.vals s τ₀)) →
                LoanPlaceBounds T wit.loanTy? -∗ (evalTyAppPreds sc.env.hκ.toInstCtx elemApp).ownPlace γt pb vb -∗
                OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Fb g elemTy vb -∗
                  ⌜SlotCarrierBridgeRel sc.env sc.ctx sc.bridge elemTy ab⌝ ∗ SplitPendingValShrOnly sc.env.krate wit.L wit.Γ_symB wit.S γt Fb g elemTy ∗
                  (NestedInnerAddrPinsStep sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer np g elemTy).1 ∗
                  (if needMut then ∃ mv ty_mr rty_o, ⌜TyApp.resolve? T pc sc.env.hκ.toInstCtx elemApp false 64 = .ok rty_o ∧ ty_mr = rty_o.ty⌝ ∗
                    live_place_pts T pc.env pb (.own 1) mv ty_mr ∗
                    ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool ticket γt (wit.L ℓ_outer) 32 elemTy ab mv ty_mr nc
                   else iprop(emp))) →
              vls'.length = gs.length →
              (∀ g ∈ gs, splitPendingArgOK R g elemTy = true ∨ splitPendingArgOKDag R g elemTy = true) →
              SymBOrigTyOkList sc.env.krate wit.Γ_symB gs (List.replicate gs.length elemTy) →
              (∀ g ∈ gs, g.hasLoans = false) → (∀ g ∈ gs, ∀ ℓ', g.containsBorrowRes ℓ' = false) →
              (∀ g ∈ gs, SpPlainLitOk g elemTy) → (∀ g ∈ gs, SpNoErasedMutRegion g elemTy) → (∀ g ∈ gs, SpNoBorrowSlice g elemTy) →
              (allowSymB = false → ∀ g ∈ gs, g.hasNoSymB = true) →
              (∀ g ∈ gs, ∀ σ τ_b, symValContainsSymBTy σ τ_b g → SymStateContainsEnvSymBTy Ω σ τ_b) →
              (∀ g ∈ gs, ∀ σ τ', symValContainsSymTy σ τ' g → SpSymCoh sc wit.Γ vals_e σ τ') →
              EvalSymValList krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_e vals_e gs elemTy xs →
              (∀ ℓ_in r j ty' p_in p₀, (∃ idx (hlt : idx < gs.length),
                  let preSum := ((gs.take idx).attach.map fun p => spNestedMutCount r p.1 elemTy).sum
                  preSum ≤ j ∧ SpNestedBorrowMutLeafAt ℓ_in r (j - preSum) ty' (gs[idx]) elemTy) →
                (wit.placePin (.loanInner (env_exec.innerOrigin ℓ_outer) r))[ni_pin r + j]? = some p₀ → ((wit.L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝) →
              (∀ g ∈ gs, ∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' g elemTy → !ty'.hasBorrows = true → ∃ H_u, sc.env.resolve? ty' = some H_u) →
              (needMut = true → ∀ g ∈ gs, ∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' g elemTy →
                (!ty'.hasBorrows = true → ∃ H_u, sc.env.resolve? ty' = some H_u ∧ wit.loanTy? (wit.L ℓ_in) = some H_u.semInterp.resolvedTy.ty) ∧
                (ty'.hasBorrows = true → (∀ t_n rty_n, SymTyAppCompat sc.env ty' t_n → TyApp.resolve? T pc sc.env.hκ.toInstCtx t_n false 64 = .ok rty_n → wit.loanTy? (wit.L ℓ_in) = some rty_n.ty) ∧
                  ∃ H_pt : HiTyRel T GF Eff pc, ∀ ty_l, wit.loanTy? (wit.L ℓ_in) = some ty_l → H_pt.semInterp.resolvedTy.ty.layout? T = ty_l.layout? T)) →
              (needMut = true → SpNestedBorrowShrEvalRelElem sc.env sc.ctx sc.bridge wit.S wit.L shrPool elemTy (gs.zip xs)) →
              (allowSymB = true → ∀ g ∈ gs, ∀ σ τ_s e, SpNestedSymBAt σ τ_s g elemTy → τ_s.hasBorrows = true → wit.Γ_symB.get? σ = some e →
                (∃ R_e, splitPendingArgOKDag R_e e.valSym e.origTy = true) ∧ SpSubPlainResolveOk sc.env e.valSym e.origTy ∧
                SpPlainLitOk e.valSym e.origTy ∧ SpNoErasedMutRegion e.valSym e.origTy ∧ SpNoBorrowSlice e.valSym e.origTy) →
              (allowSymB = true → needMut = true → ∀ g ∈ gs, ∀ σ τ_s e, SpNestedSymBAt σ τ_s g elemTy → τ_s.hasBorrows = true → wit.Γ_symB.get? σ = some e →
                (∃ R_e, splitPendingArgOKDag R_e e.valSym e.origTy = true) ∧
                (∀ a_e : sc.ctx.carrier e.origTy,
                  EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB e.valSym e.origTy a_e →
                  SpNestedBorrowShrEvalRel sc.env sc.ctx sc.bridge wit.S wit.L shrPool e.valSym e.origTy a_e) ∧
                (∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' e.valSym e.origTy → !ty'.hasBorrows = true ∧ ∃ H_u, sc.env.resolve? ty' = some H_u ∧ wit.loanTy? (wit.L ℓ_in) = some H_u.semInterp.resolvedTy.ty) ∧
                SpSubPlainResolveOk sc.env e.valSym e.origTy ∧
                (∀ s τ₀, symValContainsSymTy s τ₀ e.valSym → wit.vals_symB s τ₀ = env_exec.vals s τ₀)) →
              evalOwnPlaceArrayElems sc.env.hκ.toInstCtx (evalTyAppPreds sc.env.hκ.toInstCtx) elemApp p_sub elemSz idx_pl γt vls' 64 -∗
              ownValLoanFracListCore sc.env wit.L wit.Γ wit.Γ_symB wit.S γt true F k gs (List.replicate gs.length elemTy) vls' -∗
                SplitPendingValShrOnlyList sc.env.krate wit.L wit.Γ_symB wit.S γt F k gs (List.replicate gs.length elemTy) ∗
                (NestedInnerAddrPinsList sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer ni_pin gs (gs.map fun _ => elemTy)).1 ∗
                (if needMut then
                  ∃ mvs : List MrValue, ⌜mvs.length = gs.length⌝ ∗
                    ([∗list] i ↦ v ∈ mvs, live_place_pts T pc.env (placeOffset p_sub ⟨(idx_pl + i) * elemSz.raw⟩) (.own 1) v mElem) ∗
                    ownNestedMutTargetValCoreElemList sc.env sc.ctx sc.bridge opaqueSpec shrPool ticket γt (wit.L ℓ_outer) 32
                      elemTy xs mvs mElem ni_core
                 else iprop(emp)) := by
            intro gs; induction gs with
            | nil =>
              intro vls' xs k idx_pl ni_core ni_pin _ hl _ _ _ _ _ _ _ _ _ _ hel _ _ _ _ _ _
              cases vls' with | cons _ _ => simp at hl | nil => cases hel with | nil _ =>
                iintro _ _
                isplitr; · rw [SplitPendingValShrOnlyList.eq_def]; itrivial
                isplitr; · simp [NestedInnerAddrPinsList]
                · cases needMut
                  · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
                  · simp only [↓reduceIte]; iexists []; isplitr; · ipureintro; rfl
                    isplitr; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
                    · rw [ownNestedMutTargetValCoreElemList.eq_def]; itrivial
            | cons g gs ihg =>
              intro vls' xs k idx_pl ni_core ni_pin hih hl hso hO hnl_g hnr_g hlt_g hne_g hnb_g hsb_g hB_g hS_g hel hpn_g hmr_g hmf_g hsh_g h5_g h8_g
              cases vls' with | nil => simp at hl | cons vl' vls' =>
                cases hel with | cons h_hd h_tl =>
                  rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hO
                  rw [evalOwnPlaceArrayElems.eq_def, ownValLoanFracListCore.eq_def]
                  iintro ⟨Hpl_hd, Hpl_tl⟩ ⟨Hfr_hd, Hfr_tl⟩
                  have hpn_hd : ∀ ℓ_in r j ty' p_in p₀, SpNestedBorrowMutLeafAt ℓ_in r j ty' g elemTy →
                      (wit.placePin (.loanInner (env_exec.innerOrigin ℓ_outer) r))[ni_pin r + j]? = some p₀ → ((wit.L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝ :=
                    fun ℓ_in r j ty' p_in p₀ hm => hpn_g ℓ_in r j ty' p_in p₀ ⟨0, Nat.zero_lt_succ _, by simp, by simpa using hm⟩
                  icases (hih g (.head _) (F.atIdx k) (placeOffset p_sub ⟨idx_pl * elemSz.raw⟩) vl' _ ni_core ni_pin
                      ⟨R, hso g (.head _)⟩ hO.1 (hnl_g g (.head _)) (hnr_g g (.head _))
                      (hlt_g g (.head _)) (hne_g g (.head _)) (hnb_g g (.head _)) (fun h => hsb_g h g (.head _))
                      (hB_g g (.head _)) (hS_g g (.head _)) h_hd hpn_hd
                      (hmr_g g (.head _)) (fun hnm => hmf_g hnm g (.head _)) (fun hnm => (hsh_g hnm).1)
                      (fun h => h5_g h g (.head _)) (fun h1 h2 => h8_g h1 h2 g (.head _))) $$ Hlb Hpl_hd Hfr_hd with
                    ⟨_, Hshr_hd, Hpins_hd, Hmut_hd⟩
                  have hni_pin2 := sp_nestedMutCount_eq_pin_count (GF := GF) sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer g elemTy ni_pin ⟨R, hso g (.head _)⟩
                  let ni_pin2 := (NestedInnerAddrPinsStep sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer ni_pin g elemTy).2
                  let ni_core2 := countNestedMutLeaves sc.env.krate sc.ctx 32 elemTy _ ni_core
                  icases (ihg vls' _ (k + 1) (idx_pl + 1) ni_core2 ni_pin2 (fun z hz => hih z (.tail _ hz)) (Nat.succ.inj hl)
                      (fun z hz => hso z (.tail _ hz)) hO.2 (fun z hz => hnl_g z (.tail _ hz)) (fun z hz => hnr_g z (.tail _ hz))
                      (fun z hz => hlt_g z (.tail _ hz)) (fun z hz => hne_g z (.tail _ hz)) (fun z hz => hnb_g z (.tail _ hz))
                      (fun h z hz => hsb_g h z (.tail _ hz)) (fun z hz => hB_g z (.tail _ hz)) (fun z hz => hS_g z (.tail _ hz)) h_tl
                      (fun ℓ_in r j ty' p_in p₀ ⟨idx, hk1, hpre, hm⟩ hget => by
                        have hget' : (wit.placePin (.loanInner (env_exec.innerOrigin ℓ_outer) r))[ni_pin r + (spNestedMutCount r g elemTy + j)]? = some p₀ := by
                          rw [← Nat.add_assoc]; rw [hni_pin2] at hget; exact hget
                        have hpre_full : ((List.take (idx + 1) (g :: gs)).attach.map fun p => spNestedMutCount r p.1 elemTy).sum =
                            spNestedMutCount r g elemTy + ((gs.take idx).attach.map fun p => spNestedMutCount r p.1 elemTy).sum := by
                          simp only [List.take_succ_cons, List.attach_cons, List.map_cons, List.sum_cons, List.map_map]; rfl
                        refine hpn_g ℓ_in r (spNestedMutCount r g elemTy + j) ty' p_in p₀
                          ⟨idx + 1, Nat.succ_lt_succ hk1, by rw [hpre_full]; omega, ?_⟩ hget'
                        rw [hpre_full, show spNestedMutCount r g elemTy + j - (spNestedMutCount r g elemTy +
                          ((gs.take idx).attach.map fun p => spNestedMutCount r p.1 elemTy).sum) =
                          j - ((gs.take idx).attach.map fun p => spNestedMutCount r p.1 elemTy).sum by omega]
                        exact hm)
                      (fun z hz => hmr_g z (.tail _ hz)) (fun hnm z hz => hmf_g hnm z (.tail _ hz)) (fun hnm => (hsh_g hnm).2)
                      (fun h z hz => h5_g h z (.tail _ hz)) (fun h1 h2 z hz => h8_g h1 h2 z (.tail _ hz))) $$ Hpl_tl Hfr_tl with
                    ⟨Hshr_tl, Hpins_tl, Hmut_tl⟩
                  isplitl [Hshr_hd Hshr_tl]; · rw [SplitPendingValShrOnlyList.eq_def]; iframe Hshr_hd Hshr_tl
                  isplitl [Hpins_hd Hpins_tl]; · simp only [List.map_cons]; rw [NestedInnerAddrPinsList.eq_def]; iframe Hpins_hd Hpins_tl
                  · cases hnm : needMut
                    · simp only [Bool.false_eq_true, ↓reduceIte] at Hmut_tl ⊢; itrivial
                    · subst hnm; simp only [↓reduceIte] at Hmut_hd Hmut_tl ⊢
                      icases Hmut_hd with ⟨%mv_hd, %ty_hd, %rty_hd', %⟨hro', hty'⟩, Hpts_hd, Hcore_hd⟩
                      rw [hro_el] at hro'; cases hro'; subst hty'; rw [hty_el] at Hpts_hd Hcore_hd
                      icases Hmut_tl with ⟨%mvs_tl, %hlen_mvs, Hpts_tl, Hcore_tl⟩
                      iexists (mv_hd :: mvs_tl); isplitr; · ipureintro; simpa using hlen_mvs
                      isplitl [Hpts_hd Hpts_tl]
                      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
                        isplitl [Hpts_hd]; · simpa [Nat.add_zero] using Hpts_hd
                        · iapply (BigSepL.bigSepL_mono ?_) $$ Hpts_tl
                          intro j v _; rw [show idx_pl + (j + 1) = idx_pl + 1 + j by omega]; exact .rfl
                      · rw [ownNestedMutTargetValCoreElemList.eq_def]; iframe Hcore_hd Hcore_tl
          icases (hlist es vls _ 0 0 nextIdx_core nextIdx_pin
              (fun g hg Fb pb vb ab nc np => ih g hg Fb elemTy elemApp pb vb ab nc np hc_el htr_el)
              hlen_vl hso (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig) hnl' hnr' hlit' hner' hnbs' hnsb'
              (fun g hg σ τ_b hb => hsubB σ τ_b (.array hg hb)) (fun g hg σ τ' hs => hsubS σ τ' (.array hg hs))
              helems (fun ℓ_in r j ty' p_in p₀ hex => hpin ℓ_in r j ty' p_in p₀ (by rw [SpNestedBorrowMutLeafAt]; exact hex))
              (fun g hg ℓ_in ty' hm => hmr ℓ_in ty' (.array hg hm))
              (fun hnm g hg ℓ_in ty' hm => hmf hnm ℓ_in ty' (.array hg hm))
              hsh_l (fun h g hg σ τ_s e hm => h5 h σ τ_s e (.array hg hm))
              (fun h1 h2 g hg σ τ_s e hm => h8 h1 h2 σ τ_s e (.array hg hm))) $$ Hel_pl Hfl with
            ⟨Hshr_l, Hpins_l, Hmut_l⟩
          isplitr; · ipureintro; exact sp_slotCarrierBridgeRel_of_borrows hstaticWf.borrowsResolveNone hbt a
          isplitl [Hshr_l]; · rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]; iexact Hshr_l
          isplitl [Hpins_l]; · rw [NestedInnerAddrPinsStep.eq_def]; iexact Hpins_l
          · cases hnm : needMut
            · simp only [Bool.false_eq_true, ↓reduceIte] at Hmut_l ⊢; itrivial
            · subst hnm; simp only [↓reduceIte] at Hmut_l ⊢
              icases Hmut_l with ⟨%mvs, %hlen_mvs, Hpts_mvs, Hcore_mvs⟩
              iexists .Tuple mvs, rty_out.ty, rty_out; isplitr; · ipureintro; exact ⟨hro, rfl⟩
              isplitl [Hpts_mvs]
              · rw [hty_out]; iapply (live_place_pts_array_split pc.env p_sub (.own 1) mvs mElem mCount elemSz elemAl hwf_a hlay_el).mpr
                iexists id, off; isplitr; · iexact Hpm
                isplitr; · ipureintro; exact hlen_mvs.trans (hlen_el.trans hlen_mc)
                · iapply (BigSepL.bigSepL_mono ?_) $$ Hpts_mvs; intro i v _; simp; exact .rfl
              · obtain ⟨hcnt_nn, _⟩ := Ty.wf_array_layout T pc.env.prog mElem mCount elemSz elemAl hwf_a hlay_el
                have hlen_int : Int.ofNat mvs.length = mCount := by
                  rw [hlen_mvs.trans (hlen_el.trans hlen_mc), Int.ofNat_eq_natCast, Int.toNat_of_nonneg hcnt_nn]
                have hparts : mrArrayParts? (.Tuple mvs) (.Array mElem mCount) = some (mvs, mElem) := by
                  simp [mrArrayParts?, hlen_int]
                rw [ownNestedMutTargetValCore.eq_def]; simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hty_out, hparts]
                have hca_arr : (cast (sc.ctx.carrier_array elemTy len) a).length = len := helems.length_eq.symm.trans hlen_el
                have hlen_mvs' : mvs.length = len := hlen_mvs.trans hlen_el
                simp only [hca_arr, hlen_mvs', beq_self_eq_true, Bool.and_self, ↓reduceIte]
                have hxs_eq : cast (sc.ctx.carrier_array elemTy len) a = _ := by rw [← cast_eq (sc.ctx.carrier_array elemTy len) a]; exact rfl
                exact Hcore_mvs
  | slice et es ih =>
    intro τ t_sub p_sub v_sub F a nextIdx_core nextIdx_pin hcomp htr ⟨R, hok⟩ hOrig hnl hnr hlit hner hnbs hnsb hsubB hsubS hev hpin hmr hmf hsh _ _
    obtain ⟨elemTy, rfl⟩ := (sp_splitPendingArgOK_container_shape ⟨R, hok⟩).2.2.2 et es rfl
    have hnb_el : elemTy.hasBorrows = false := by simpa [SpNoBorrowSlice] using hnbs
    have hnb : (SymTy.slice elemTy).hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb_el
    obtain ⟨H_b, hres_b⟩ := hcomp.resolve?_hi_of_hasBorrows_false hnb
    iintro _ Hpl Hfrac
    icases (hBf_plain (.slice et es) (.slice elemTy) t_sub p_sub v_sub F a hnb ⟨R, hok⟩ hOrig hnl hnr hlit hnsb hsubB hsubS hcomp hres_b hev) $$
        [Hpl Hfrac] with ⟨%hbr, Hshr, Hnm⟩
    · iframe Hpl Hfrac
    isplitr; · ipureintro; exact hbr
    isplitl [Hshr]; · iexact Hshr
    isplitr
    · have hp_e := (sp_nestedInnerAddrPins_of_noBorrowMut (GF := GF) sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer
          (.slice et es) (.slice elemTy) nextIdx_pin (sp_noBorrowMut_of_splitPendingArgOK R (.slice et es) (.slice elemTy) hok hnb)).1
      rw [hp_e]; itrivial
    · cases needMut
      · simp only [Bool.false_eq_true, ↓reduceIte] at Hnm ⊢; itrivial
      · simp only [↓reduceIte] at Hnm ⊢
        icases Hnm with ⟨%mv, %ty_mr, %rty_out, %⟨hro, hty⟩, Hpts, Hbf⟩
        iexists mv, ty_mr, rty_out; isplitr; · ipureintro; exact ⟨hro, hty⟩
        isplitl [Hpts]; · iexact Hpts
        · rw [ownNestedMutTargetValCore.eq_def]; simp only [hnb, Bool.not_false, ↓reduceIte]; iexact Hbf

private theorem sph_extract_from_eval_pureNoSymB_symB
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    (hstaticWf : SplitPendingStaticWf sc)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (ticket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ℓ_outer : LLBC.Loan)
    (hticket : ∀ r j p, ⊢@{IProp GF} ticket r (wit.L ℓ_outer) j p) :
    ∀ (v : SymVal) (τ : SymTy) (t_sub : TyApp) (p_sub : MrPlace) (v_sub : LLBCVal)
      (F : BorShrFracMap) (a : sc.ctx.carrier τ) (nextIdx_core nextIdx_pin : RegionVar → Nat),
      SymTyAppCompat sc.env τ t_sub → TyApp.TraitRefsWf T pc.env.prog t_sub →
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      v.hasLoans = false → (∀ ℓ', v.containsBorrowRes ℓ' = false) →
      SpPlainLitOk v τ → SpNoErasedMutRegion v τ → SpNoBorrowSlice v τ →
      v.hasNoSymB = true →
      (∀ σ τ', symValContainsSymTy σ τ' v → SpSymCoh sc wit.Γ wit.vals_symB σ τ') →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a →
      (∀ ℓ_in r j ty' p_in p₀, SpNestedBorrowMutLeafAt ℓ_in r j ty' v τ →
        (wit.placePin (.loanInner (env_exec.innerOrigin ℓ_outer) r))[nextIdx_pin r + j]? = some p₀ →
        ((wit.L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝) →
      (∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' v τ →
        (!ty'.hasBorrows = true → ∃ H_u, sc.env.resolve? ty' = some H_u ∧
          wit.loanTy? (wit.L ℓ_in) = some H_u.semInterp.resolvedTy.ty) ∧
        (ty'.hasBorrows = true →
          (∀ t_n rty_n, SymTyAppCompat sc.env ty' t_n →
            TyApp.resolve? T pc sc.env.hκ.toInstCtx t_n false 64 = .ok rty_n → wit.loanTy? (wit.L ℓ_in) = some rty_n.ty) ∧
          ∃ H_pt : HiTyRel T GF Eff pc, ∀ ty_l, wit.loanTy? (wit.L ℓ_in) = some ty_l →
            H_pt.semInterp.resolvedTy.ty.layout? T = ty_l.layout? T)) →
      SpNestedBorrowShrEvalRel sc.env sc.ctx sc.bridge wit.S wit.L shrPool v τ a →
      LoanPlaceBounds T wit.loanTy? -∗
      (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_sub v_sub -∗
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F v τ v_sub -∗
        ⌜SlotCarrierBridgeRel sc.env sc.ctx sc.bridge τ a⌝ ∗
        SplitPendingValShrOnly sc.env.krate wit.L wit.Γ_symB wit.S γt F v τ ∗
        (NestedInnerAddrPinsStep sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer nextIdx_pin v τ).1 ∗
        ∃ (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (rty_out : ResolvedTy),
          ⌜TyApp.resolve? T pc sc.env.hκ.toInstCtx t_sub false 64 = .ok rty_out ∧ ty_mr = rty_out.ty⌝ ∗
          live_place_pts T pc.env p_sub (.own 1) mv ty_mr ∗
          ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool ticket γt (wit.L ℓ_outer) 32 τ a mv ty_mr nextIdx_core := by
  intro v τ t_sub p_sub v_sub F a nextIdx_core nextIdx_pin hcomp htr hok hnl hnr hlit hner hnbs hnsb hsubS hev hpin hmf hsh
  have hOrig := sp_hooks_symBOrigTyOk_of_hasNoSymB sc.env.krate wit.Γ_symB v τ hnsb
  have hsubB : ∀ σ τ_b, symValContainsSymBTy σ τ_b v → SymStateContainsEnvSymBTy Ω σ τ_b := fun σ τ_b hb =>
    False.elim (by cases (by simpa [SymVal.hasNoSymB] using hnsb : True) ; have := symValContainsSymB_of_containsSymBTy hb; simp [SymVal.hasNoSymB] at hnsb)
  exact sph_extract_from_eval_core hstaticWf opaqueSpec shrPool ticket false true ℓ_outer
    (fun w ty_w t_w p_w v_w F_w a_w {H_w} hnb_w hok_w _ hnl_w hnr_w _ hnsb_w _ hsubS_w hcomp_w hres_w hev_w => by
      have hpl := sp_hooks_isPlain_of_noBorrows_argOK hnb_w hok_w (hnsb_w rfl) hnl_w hnr_w
      have hnbd := sp_noBoxDeref_of_argOK _ w ty_w (by rcases hok_w with ⟨R, h | h⟩ <;> exact h)
      have huns := sp_isUnsizedTarget_false_of_compat hstaticWf hcomp_w hres_w
      obtain ⟨rty_out, hro, hty_out, _⟩ := (hstaticWf.hiEnvPoly ty_w t_w H_w hcomp_w hres_w).1
      obtain ⟨_, sz, al, hro2, hlay_out⟩ := hcomp_w.sized_layout huns
      rw [hro] at hro2; cases hro2
      have hlay_H : H_w.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al) := hty_out ▸ hlay_out
      iintro ⟨Hpl_w, Hfr_w⟩
      icases (sp_unwrap_plain_symB_to_arg hstaticWf hcoh hcomp_w hres_w huns hpl hnbd hev_w hsubS_w p_w v_w F_w) $$ Hpl_w Hfr_w with
        ⟨%mv, %ty_mr, %hty_mr, Hpts, Harg⟩
      have hbr : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty_w a_w := by
        irevert Harg; unfold OwnBorrowFreeArg; simp only [hres_w]
        iintro ⟨%a_hi, %⟨_, hrel⟩, _⟩; ipureintro
        intro H' hres'; rw [hres_w] at hres'; cases hres'; exact ⟨a_hi, hrel⟩
      isplitr; · ipureintro; exact hbr
      isplitr; · iapply (sp_splitPendingValShrOnly_of_isPlain sc.env.krate wit.L wit.Γ_symB wit.S γt F_w w ty_w hpl); itrivial
      iexists mv, ty_mr, rty_out; isplitr; · ipureintro; exact ⟨hro, hty_mr.trans hty_out.symm⟩
      isplitl [Hpts]; · rw [hty_mr, sph_liveOwnedPointeePts_eq_of_sized p_w mv H_w.semInterp.resolvedTy.ty hlay_H]; iexact Hpts
      · iexact Harg)
    (fun _ w_l ty_l t_l p_l v_l F_l a_l {H_l} hres_l hnb_l hok_l _ hnl_l hnr_l _ hnsb_l _ hsubS_w hcomp_l hev_l => by
      have hpl := sp_hooks_isPlain_of_noBorrows_argOK hnb_l hok_l (hnsb_l rfl) hnl_l hnr_l
      have hnbd := sp_noBoxDeref_of_argOK _ w_l ty_l (by rcases hok_l with ⟨R, h | h⟩ <;> exact h)
      have huns := sp_isUnsizedTarget_false_of_compat hstaticWf hcomp_l hres_l
      iintro ⟨Hpl_l, Hfr_l⟩
      icases (sph_unwrap_plain_symB_to_hiPlace hstaticWf hcoh hcomp_l hres_l huns hpl hnbd hev_l hsubS_w p_l v_l F_l) $$ Hpl_l Hfr_l with
        ⟨%a_hi, %hrel, Hown⟩
      iexists a_hi; isplitr; · ipureintro; exact hrel
      isplitl [Hown]; · iexact Hown
      · iapply (sp_splitPendingValShrOnly_of_isPlain sc.env.krate wit.L wit.Γ_symB wit.S γt F_l w_l ty_l hpl); itrivial)
    (fun h => False.elim (by cases h))
    (fun _ => hticket)
    v τ t_sub p_sub v_sub F a nextIdx_core nextIdx_pin hcomp htr hok hOrig hnl hnr hlit hner hnbs
    (fun _ => hnsb)
    (fun σ τ_b hb => False.elim (by
      have hc := symValContainsSymB_of_containsSymBTy hb
      have heq : (SymVal.hasNoSymB v) = false := by
        clear hnsb; induction v using SymVal.ind with
        | symB _ _ => simp [SymVal.hasNoSymB]
        | box _ ih => cases hb with | box hb' => simpa [SymVal.hasNoSymB] using ih hb'
        | borrowMut _ _ ih => cases hb with | borrowMut hb' => simpa [SymVal.hasNoSymB] using ih hb'
        | tuple _ ih => cases hb with | tuple hm hb' =>
          simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨_, hm, by simpa [SymVal.hasNoSymB] using ih _ hm hb'⟩
        | variant _ _ _ _ ih => cases hb with | variant hm hb' =>
          simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨_, hm, by simpa [SymVal.hasNoSymB] using ih _ hm hb'⟩
        | array _ _ ih => cases hb with | array hm hb' =>
          simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨_, hm, by simpa [SymVal.hasNoSymB] using ih _ hm hb'⟩
        | slice _ _ ih => cases hb with | slice hm hb' =>
          simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨_, hm, by simpa [SymVal.hasNoSymB] using ih _ hm hb'⟩
        | loanShr _ _ _ => cases hb
        | _ => cases hb
      rw [hnsb] at heq; cases heq))
    hsubS hev hpin (fun ℓ_in ty' hm hnb => ⟨(hmf ℓ_in ty' hm).1 hnb |>.1, (hmf ℓ_in ty' hm).1 hnb |>.2.1⟩)
    (fun _ => hmf) (fun _ => hsh) (fun h => False.elim (by cases h)) (fun h => False.elim (by cases h))

private theorem sph_hasNoSymB_of_hasBorrows_false_argOK :
    ∀ {w : SymVal} {ty_w : SymTy},
      ty_w.hasBorrows = false →
      (∃ R, splitPendingArgOK R w ty_w = true ∨ splitPendingArgOKDag R w ty_w = true) →
      w.hasNoSymB = true := by
  intro w; induction w using SymVal.ind with
  | symB _ ty_s =>
    intro ty_w hnb ⟨_, hok⟩; exfalso
    rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;>
      (rw [← h.1, h.2] at hnb; cases hnb)
  | box w' ih =>
    intro ty_w hnb ⟨R, hok⟩; cases ty_w with
    | box i_w =>
      simpa [SymVal.hasNoSymB] using ih (by simpa [SymTy.hasBorrows] using hnb)
        ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | borrowMut _ _ =>
    intro ty_w hnb ⟨_, hok⟩
    cases ty_w <;> rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    all_goals simp [SymTy.hasBorrows] at hnb
  | tuple fs ih =>
    intro ty_w hnb ⟨R, hok⟩
    obtain ⟨ts, rfl, hlen⟩ := (sp_splitPendingArgOK_container_shape hok).1 fs rfl
    simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies]
    intro ⟨f, hf⟩
    obtain ⟨k, hkf, rfl⟩ := List.mem_iff_getElem.mp hf
    have hkt : k < ts.length := hlen ▸ hkf
    have hnb_k : ts[k].hasBorrows = false := by
      simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnb
      exact hnb ⟨ts[k], List.getElem_mem hkt⟩
    have hok_k : splitPendingArgOK R fs[k] ts[k] = true ∨ splitPendingArgOKDag R fs[k] ts[k] = true := by
      have hm : (⟨fs[k], hf⟩, ts[k]) ∈ fs.attach.zip ts := by rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hkf], by simp⟩
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hm)
    exact Bool.eq_false_iff.mp (ih fs[k] hf hnb_k ⟨R, hok_k⟩)
  | array _ es ih =>
    intro ty_w hnb ⟨R, hok⟩
    obtain ⟨el, _, rfl, _⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.1 _ es rfl
    simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies]
    intro ⟨e, he⟩
    have hok_e : splitPendingArgOK R e el = true ∨ splitPendingArgOKDag R e el = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, he⟩ (List.mem_attach _ _))
    exact Bool.eq_false_iff.mp (ih e he (by simpa [SymTy.hasBorrows] using hnb) ⟨R, hok_e⟩)
  | slice _ es ih =>
    intro ty_w hnb ⟨R, hok⟩
    obtain ⟨el, rfl⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.2 _ es rfl
    simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies]
    intro ⟨e, he⟩
    have hok_e : splitPendingArgOK R e el = true ∨ splitPendingArgOKDag R e el = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨e, he⟩ (List.mem_attach _ _))
    exact Bool.eq_false_iff.mp (ih e he (by simpa [SymTy.hasBorrows] using hnb) ⟨R, hok_e⟩)
  | bool _ | int _ _ | char _ | fnDef _ | sym _ _ => intro _ _ _; simp [SymVal.hasNoSymB]
  | _ => intro ty_w _ ⟨_, hok⟩; cases ty_w <;> rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h

private theorem sph_hasNoSymB_false_of_containsSymBTy :
    ∀ {w : SymVal} {σ : SymId} {τ_b : SymTy},
      symValContainsSymBTy σ τ_b w → w.hasNoSymB = false := by
  intro w σ τ_b hb; induction w using SymVal.ind with
  | symB _ _ => simp [SymVal.hasNoSymB]
  | box _ ih => cases hb with | box hb' => simpa [SymVal.hasNoSymB] using ih hb'
  | borrowMut _ _ ih => cases hb with | borrowMut hb' => simpa [SymVal.hasNoSymB] using ih hb'
  | tuple _ ih => cases hb with | tuple hm hb' =>
    simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨_, hm, by simpa [SymVal.hasNoSymB] using ih _ hm hb'⟩
  | variant _ _ _ _ ih => cases hb with | variant hm hb' =>
    simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨_, hm, by simpa [SymVal.hasNoSymB] using ih _ hm hb'⟩
  | array _ _ ih => cases hb with | array hm hb' =>
    simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨_, hm, by simpa [SymVal.hasNoSymB] using ih _ hm hb'⟩
  | slice _ _ ih => cases hb with | slice hm hb' =>
    simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨_, hm, by simpa [SymVal.hasNoSymB] using ih _ hm hb'⟩
  | loanShr _ _ _ => cases hb
  | _ => cases hb

private theorem sph_extract_from_eval_noSymB
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    {srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes}
    (hstaticWf : SplitPendingStaticWf sc)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hsrCoh : CharonSlotResWitCoherent sc γt Ω env_exec wit srWit)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (ticket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (needMut : Bool) (ℓ_outer : LLBC.Loan)
    (hticket : needMut = true → ∀ r j p, ⊢@{IProp GF} ticket r (wit.L ℓ_outer) j p) :
    ∀ (v : SymVal) (τ : SymTy) (t_sub : TyApp) (p_sub : MrPlace) (v_sub : LLBCVal)
      (F : BorShrFracMap) (a : sc.ctx.carrier τ) (nextIdx_core nextIdx_pin : RegionVar → Nat),
      SymTyAppCompat sc.env τ t_sub → TyApp.TraitRefsWf T pc.env.prog t_sub →
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      SymBOrigTyOk sc.env.krate wit.Γ_symB v τ →
      v.hasLoans = false → (∀ ℓ', v.containsBorrowRes ℓ' = false) →
      SpPlainLitOk v τ → SpNoErasedMutRegion v τ → SpNoBorrowSlice v τ →
      (∀ σ τ_b, symValContainsSymBTy σ τ_b v → SymStateContainsEnvSymBTy Ω σ τ_b) →
      (∀ σ τ', symValContainsSymTy σ τ' v → SpSymCoh sc wit.Γ env_exec.vals σ τ') →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v τ a →
      (∀ ℓ_in r j ty' p_in p₀, SpNestedBorrowMutLeafAt ℓ_in r j ty' v τ →
        (wit.placePin (.loanInner (env_exec.innerOrigin ℓ_outer) r))[nextIdx_pin r + j]? = some p₀ →
        ((wit.L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝) →
      (∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' v τ → !ty'.hasBorrows = true → ∃ H_u, sc.env.resolve? ty' = some H_u) →
      (needMut = true → ∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' v τ →
        (!ty'.hasBorrows = true → ∃ H_u, sc.env.resolve? ty' = some H_u ∧
          wit.loanTy? (wit.L ℓ_in) = some H_u.semInterp.resolvedTy.ty) ∧
        (ty'.hasBorrows = true →
          (∀ t_n rty_n, SymTyAppCompat sc.env ty' t_n →
            TyApp.resolve? T pc sc.env.hκ.toInstCtx t_n false 64 = .ok rty_n → wit.loanTy? (wit.L ℓ_in) = some rty_n.ty) ∧
          ∃ H_pt : HiTyRel T GF Eff pc, ∀ ty_l, wit.loanTy? (wit.L ℓ_in) = some ty_l →
            H_pt.semInterp.resolvedTy.ty.layout? T = ty_l.layout? T)) →
      (needMut = true → SpNestedBorrowShrEvalRel sc.env sc.ctx sc.bridge wit.S wit.L shrPool v τ a) →
      (∀ σ τ_s e, SpNestedSymBAt σ τ_s v τ → τ_s.hasBorrows = true → wit.Γ_symB.get? σ = some e →
        (∃ R_e, splitPendingArgOKDag R_e e.valSym e.origTy = true) ∧ SpSubPlainResolveOk sc.env e.valSym e.origTy ∧
        SpPlainLitOk e.valSym e.origTy ∧ SpNoErasedMutRegion e.valSym e.origTy ∧ SpNoBorrowSlice e.valSym e.origTy) →
      (needMut = true → ∀ σ τ_s e, SpNestedSymBAt σ τ_s v τ → τ_s.hasBorrows = true → wit.Γ_symB.get? σ = some e →
        (∃ R_e, splitPendingArgOKDag R_e e.valSym e.origTy = true) ∧
        (∀ a_e : sc.ctx.carrier e.origTy,
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB e.valSym e.origTy a_e →
          SpNestedBorrowShrEvalRel sc.env sc.ctx sc.bridge wit.S wit.L shrPool e.valSym e.origTy a_e) ∧
        (∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' e.valSym e.origTy →
          !ty'.hasBorrows = true ∧ ∃ H_u, sc.env.resolve? ty' = some H_u ∧
            wit.loanTy? (wit.L ℓ_in) = some H_u.semInterp.resolvedTy.ty) ∧
        SpSubPlainResolveOk sc.env e.valSym e.origTy ∧
        (∀ s τ₀, symValContainsSymTy s τ₀ e.valSym → wit.vals_symB s τ₀ = env_exec.vals s τ₀)) →
      LoanPlaceBounds T wit.loanTy? -∗
      (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_sub v_sub -∗
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F v τ v_sub -∗
        ⌜SlotCarrierBridgeRel sc.env sc.ctx sc.bridge τ a⌝ ∗
        SplitPendingValShrOnly sc.env.krate wit.L wit.Γ_symB wit.S γt F v τ ∗
        (NestedInnerAddrPinsStep sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer nextIdx_pin v τ).1 ∗
        (if needMut then
          ∃ (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (rty_out : ResolvedTy),
            ⌜TyApp.resolve? T pc sc.env.hκ.toInstCtx t_sub false 64 = .ok rty_out ∧ ty_mr = rty_out.ty⌝ ∗
            live_place_pts T pc.env p_sub (.own 1) mv ty_mr ∗
            ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool ticket γt (wit.L ℓ_outer) 32 τ a mv ty_mr nextIdx_core
         else iprop(emp)) := by
  intro v τ t_sub p_sub v_sub F a nextIdx_core nextIdx_pin hcomp htr hok hOrig hnl hnr hlit hner hnbs hsubB hsubS hev hpin hmr hmf hsh h5 h8
  exact sph_extract_from_eval_core hstaticWf opaqueSpec shrPool ticket true needMut ℓ_outer
    (fun w ty_w t_w p_w v_w F_w a_w {H_w} hnb_w hok_w hOrig_w hnl_w hnr_w hlit_w _ hsubB_w hsubS_w hcomp_w hres_w hev_w => by
      have huns := sp_isUnsizedTarget_false_of_compat hstaticWf hcomp_w hres_w
      obtain ⟨rty_out, hro, hty_out, _⟩ := (hstaticWf.hiEnvPoly ty_w t_w H_w hcomp_w hres_w).1
      obtain ⟨_, sz, al, hro2, hlay_out⟩ := hcomp_w.sized_layout huns
      rw [hro] at hro2; cases hro2
      have hlay_H : H_w.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al) := hty_out ▸ hlay_out
      have hnlm : ∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m w := fun ℓ_m ty_m hm => by
        have hc := symValContainsLoan_of_hasLoanMutAt hm; simp [hnl_w] at hc
      have hnsb_w := sph_hasNoSymB_of_hasBorrows_false_argOK hnb_w hok_w
      iintro ⟨Hpl_w, Hfr_w⟩
      icases (sp_borrowFree_extract hstaticWf hcoh hsrCoh needMut F_w w ty_w v_w hnb_w hres_w hok_w hOrig_w hnlm hlit_w hsubS_w hsubB_w) $$ Hfr_w with
        ⟨%a', %⟨hev', hbr'⟩, Hmay⟩
      have ha_eq : a' = a_w := sp_hooks_evalSymVal_plain_det hok_w hnl_w hnr_w hnb_w
        (fun σ τ_b hb => False.elim (by have h := sph_hasNoSymB_false_of_containsSymBTy hb; rw [hnsb_w] at h; cases h)) hev' hev_w
      subst ha_eq
      isplitr; · ipureintro; exact hbr'
      cases needMut
      · simp only [Bool.false_eq_true, ↓reduceIte] at Hmay ⊢
        icases Hmay with ⟨Hshr, _⟩; isplitl [Hshr]; · iexact Hshr; · itrivial
      · simp only [↓reduceIte] at Hmay ⊢
        icases (sp_borrowFree_to_arg hstaticWf γt wit.L wit.Γ_symB wit.S hcomp_w hres_w huns p_w v_w F_w w a') $$ Hpl_w Hmay with
          ⟨%mv, %ty_mr, %hty_mr, Hpts, Harg, Hshr⟩
        isplitl [Hshr]; · iexact Hshr
        iexists mv, ty_mr, rty_out; isplitr; · ipureintro; exact ⟨hro, hty_mr.trans hty_out.symm⟩
        isplitl [Hpts]; · rw [hty_mr, sph_liveOwnedPointeePts_eq_of_sized p_w mv H_w.semInterp.resolvedTy.ty hlay_H]; iexact Hpts
        · iexact Harg)
    (fun _ w_l ty_l t_l p_l v_l F_l a_l {H_l} hres_l hnb_l hok_l hOrig_l hnl_l hnr_l hlit_l _ hsubB_l hsubS_l hcomp_l hev_l => by
      have hnlm : ∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m w_l := fun ℓ_m ty_m hm => by
        have hc := symValContainsLoan_of_hasLoanMutAt hm; simp [hnl_l] at hc
      have hnsb_l := sph_hasNoSymB_of_hasBorrows_false_argOK hnb_l hok_l
      have hpoly := hstaticWf.hiEnvPoly ty_l t_l H_l hcomp_l hres_l
      iintro ⟨Hpl_l, Hfr_l⟩
      icases (sp_borrowFree_extract hstaticWf hcoh hsrCoh true F_l w_l ty_l v_l hnb_l hres_l hok_l hOrig_l hnlm hlit_l hsubS_l hsubB_l) $$ Hfr_l with
        ⟨%a', %⟨hev', _⟩, Hmay⟩
      have ha_eq : a' = a_l := sp_hooks_evalSymVal_plain_det hok_l hnl_l hnr_l hnb_l
        (fun σ τ_b hb => False.elim (by have h := sph_hasNoSymB_false_of_containsSymBTy hb; rw [hnsb_l] at h; cases h)) hev' hev_l
      subst ha_eq
      unfold spMaybeHiOwnRel at Hmay
      icases Hmay with ⟨Hshr, Hrel⟩
      simp only [↓reduceIte] at Hrel
      icases Hrel with ⟨%H', %hres', %a_hi, %hrel, Hown⟩
      rw [hres_l] at hres'; cases hres'
      ihave Hsem := (hpoly.2.1 γt p_l v_l).1 $$ Hpl_l
      iexists a_hi; isplitr; · ipureintro; exact hrel
      isplitl [Hsem Hown]; · exact (show H_l.ownHiPlace γt p_l a_hi v_l ⊣⊢@{IProp GF} H_l.semInterp.ownPlace γt p_l v_l ∗ H_l.ownRel γt a_hi v_l from .rfl).mpr ⟨Hsem, Hown⟩
      · iexact Hshr)
    (fun _ σ ty_s τ_s t_s p_s v_s F_s a_s nc_s np_s e hbt hty_s hc_s htr_s hok_s hg_s horig_s hev_s hsubB_s h5_s h8_s => by
      subst hty_s
      iintro #Hlb Hpl_s Hvf_s Hin_s
      have hbr_s : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge τ_s a_s :=
        sp_slotCarrierBridgeRel_of_borrows hstaticWf.borrowsResolveNone hbt a_s
      have hpin_s : (NestedInnerAddrPinsStep (GF := GF) sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer np_s (.symB σ τ_s) τ_s).1 = iprop(emp) :=
        (sp_nestedInnerAddrPins_of_noBorrowMut sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ_outer (.symB σ τ_s) τ_s np_s (by rw [spHasBorrowMut.eq_def])).1
      have hOrig_s : SymBOrigTyOk sc.env.krate wit.Γ_symB (.symB σ τ_s) τ_s := by
        rw [SymBOrigTyOk.eq_def, hg_s]; exact horig_s
      have hcan_s : (SymVal.symB σ τ_s).canSplitPendingMut = true := by simp [SymVal.canSplitPendingMut]
      ihave Hfr_re : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s (.symB σ τ_s) τ_s v_s := by
        unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; rw [hg_s, OwnSymBInner]; iframe Hvf_s Hin_s
      icases (sp_ownValLoanFrac_extract_cspiSplitPendingShrReady sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
          F_s (.symB σ τ_s) τ_s hcan_s hok_s hOrig_s) $$ Hfr_re with ⟨%hrdy, Hfr_re'⟩
      ihave Hshr_s : SplitPendingValShrOnly sc.env.krate wit.L wit.Γ_symB wit.S γt F_s (.symB σ τ_s) τ_s := by
        iapply (OwnValShrOnly_to_SplitPendingValShrOnly sc.env wit.L wit.Γ_symB wit.S γt F_s (.symB σ τ_s) τ_s hcan_s hrdy)
        iapply (OwnValLoanFrac_to_OwnValShrOnly sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s (.symB σ τ_s) τ_s v_s)
        iexact Hfr_re'
      isplitr; · ipureintro; exact hbr_s
      isplitl [Hshr_s]; · iexact Hshr_s
      isplitr; · rw [hpin_s]; itrivial
      · cases hnm : needMut
        · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
        · subst hnm; simp only [↓reduceIte]
          obtain ⟨⟨R_e, hok_e⟩, hsh_e, hmf_e, hplain_e, hvals_e⟩ := h8_s rfl
          have hval_get : env_exec.vals σ τ_s = some a_s := by
            cases hev_s with
            | symB hg' _ _ => exact hg'
            | symBSliceAsArray _ heq' _ =>
              exfalso
              have heq_t : SymTy.eqUpToErasedRegions (.slice _) τ_s = true := heq'
              have := hcoh.symBCoherent σ τ_s hsubB_s
              rcases this with ⟨e', _, _, hg', hor', _⟩ | ⟨el', len', e', _, _, _, heq_f, _, _⟩
              · rw [hg_s] at hg'; cases hg'; exact absurd heq_t (by simp [SymTy.eqUpToErasedRegions])
              · rw [hg_s] at hg'; cases hg'; rw [horig_s] at heq_f
                have hfl : (SymTy.slice el').eqUpToErasedRegions (.array el' len') = false := by simp [SymTy.eqUpToErasedRegions]
                rw [heq_f] at hfl; cases hfl
          have hev_e : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB
              e.valSym e.origTy (cast (congrArg sc.ctx.carrier horig_s.symm) a_s) := by
            rcases hcoh.symBCoherent σ τ_s hsubB_s with
              ⟨e', a_l1, heq_c, hg', hor', hget', hev_e'⟩ | ⟨el', len', e', _, _, _, rfl, _, heq_f, hg', _⟩
            · rw [hg_s] at hg'; cases hg'; rw [hval_get] at hget'; cases hget'
              have hcast : cast heq_c.symm a_l1 = cast (congrArg sc.ctx.carrier horig_s.symm) a_l1 := rfl
              rw [hcast] at hev_e'; exact hev_e'
            · rw [hg_s] at hg'; cases hg'; rw [horig_s] at heq_f
              have hfl : (SymTy.slice el').eqUpToErasedRegions (.array el' len') = false := by simp [SymTy.eqUpToErasedRegions]
              rw [heq_f] at hfl; cases hfl
          have hvf_e : ownValLoanFracCore sc.env wit.L wit.Γ wit.Γ_symB wit.S γt false e.fracMap e.valSym e.origTy v_s =
              ownValLoanFracCore sc.env wit.L wit.Γ wit.Γ_symB wit.S γt false e.fracMap e.valSym τ_s v_s := by rw [horig_s]
          ihave Hfr_e : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt e.fracMap e.valSym e.origTy v_s := by
            rw [← sp_hooks_ownValLoanFrac_noSymB_false_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt e.fracMap e.valSym e.origTy v_s e.noSymB, hvf_e]
            iexact Hvf_s
          have hsubS_e : ∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ e.valSym → SpSymCoh sc wit.Γ wit.vals_symB s₀ τ₀ := fun s₀ τ₀ hs =>
            hcoh.symBPlainSymCoherent σ e (symValContainsSymB_of_containsSymBTy hsubB_s) hg_s s₀ τ₀ (Or.inl hs)
          have hnr_e := sp_hooks_noBorrowRes_of_argOK (Or.inr hok_e)
          let pin_inf := fun r => (wit.placePin (.loanInner (env_exec.innerOrigin ℓ_outer) r)).length
          icases (sph_extract_from_eval_pureNoSymB_symB hstaticWf hcoh opaqueSpec shrPool ticket ℓ_outer (hticket rfl)
              e.valSym e.origTy t_s p_s v_s e.fracMap (cast (congrArg sc.ctx.carrier horig_s.symm) a_s) nc_s pin_inf
              (horig_s ▸ hc_s) htr_s ⟨R_e, Or.inr hok_e⟩ e.noLoans hnr_e h5_s.2.2.1 h5_s.2.2.2.1 h5_s.2.2.2.2 e.noSymB
              hsubS_e hev_e
              (fun _ r j _ _ p₀ _ hget => by
                exfalso; simp only [pin_inf] at hget
                have hlt := (List.getElem?_eq_some_iff.mp hget).1; omega)
              (fun ℓ_in ty' hm _ => ⟨(hmf_e ℓ_in ty' hm).1, (hmf_e ℓ_in ty' hm).2.1⟩)
              (fun ℓ_in ty' hm => ⟨fun hnb => hmf_e ℓ_in ty' hm, fun hbt => absurd hbt (Bool.eq_false_iff.mp (by simpa using (hmf_e ℓ_in ty' hm).1))⟩)
              (hsh_e _ hev_e)) $$ Hlb Hpl_s Hfr_e with
            ⟨_, _, _, %mv_e, %ty_mr_e, %rty_out_e, %⟨hro_e, hty_e⟩, Hpts_e, Hcore_e⟩
          iexists mv_e, ty_mr_e, rty_out_e; isplitr; · ipureintro; exact ⟨hro_e, hty_e⟩
          isplitl [Hpts_e]; · iexact Hpts_e
          · subst horig_s; simpa using Hcore_e)
    hticket v τ t_sub p_sub v_sub F a nextIdx_core nextIdx_pin hcomp htr hok hOrig hnl hnr hlit hner hnbs
    (fun h => False.elim (by cases h)) hsubB hsubS hev hpin hmr hmf hsh (fun _ => h5) (fun _ => h8)

noncomputable def spDetachRelay
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (ℓ : LLBC.Loan) (ty_in : SymTy) (v_inner : SymVal) : IProp GF :=
  ∃ (srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes),
    ⌜CharonSlotResWitCoherent sc γt Ω env_exec wit srWit ∧
      wit.placePin = srWit.placePin ∧
      StateWF krate sc.opaqueAdts sc.ext Ω ∧
      MutLoanSlotTyCoherent sc.env wit.L wit.U Ω ∧
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω ∧
      (∃ outerId idx h_bor,
        (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in) ∧
        h_bor.read? Ω = some (.borrowMut ℓ v_inner) ∧
        ty_in.hasBorrows = true ∧ v_inner.canSplitPendingMut = true)⌝ ∗
    NestedInnerAddrPins sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ (fun _ => 0) v_inner ty_in

theorem sph_nestedSymBAt_props (krateEnv : Crate) (Γ_symB : SymBValEnv) :
    ∀ {σ : SymId} {τ_s : SymTy} {v : SymVal} {τ : SymTy},
      SpNestedSymBAt σ τ_s v τ →
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      SymBOrigTyOk krateEnv Γ_symB v τ →
      symValContainsSymBTy σ τ_s v ∧ τ_s.hasBorrows = true ∧
        ∀ e, Γ_symB.get? σ = some e → e.origTy = τ_s := by
  intro σ τ_s v τ hm hok hOrig
  induction hm with
  | here =>
    rcases hok with ⟨R, h | h⟩ <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h
    · exact ⟨.symB, h.1 ▸ h.2, fun e hg => by rw [SymBOrigTyOk.eq_def] at hOrig; exact hOrig e hg⟩
    · exact ⟨.symB, h.1 ▸ h.2, fun e hg => by rw [SymBOrigTyOk.eq_def] at hOrig; exact hOrig e hg⟩
  | @box w_in ty₀ _ ih =>
    rcases hok with ⟨R, hok⟩
    obtain ⟨hc, hb, ho⟩ := ih ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
      (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig)
    exact ⟨.box hc, hb, ho⟩
  | @borrowMut ρ₀ ℓ₀ w_in ty₀ _ ih =>
    rcases hok with ⟨R, hok⟩
    obtain ⟨hc, hb, ho⟩ := ih ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
      (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig)
    exact ⟨.borrowMut hc, hb, ho⟩
  | @tuple vs ts vᵢ tᵢ hzm _ ih =>
    rcases hok with ⟨R, hok⟩
    have hlen : vs.length = ts.length := by rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
    have hvᵢ := (List.of_mem_zip hzm).1
    have hza : ∃ hx : vᵢ ∈ vs, (⟨vᵢ, hx⟩, tᵢ) ∈ vs.attach.zip ts := by
      clear hOrig hok ih; induction vs generalizing ts with | nil => cases hzm | cons x xs ihx => cases ts with | nil => cases hzm | cons y ys =>
        simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hzm ⊢
        rcases hzm with ⟨rfl, rfl⟩ | htl; exact ⟨.head _, .head _⟩
        obtain ⟨hx, hm'⟩ := ihx htl (Nat.succ.inj hlen); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm')⟩
    have hok' : splitPendingArgOK R vᵢ tᵢ = true ∨ splitPendingArgOKDag R vᵢ tᵢ = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hza.choose_spec)
    have hO_l : SymBOrigTyOkList krateEnv Γ_symB vs ts := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
    obtain ⟨k, hkv, hkt, hgk, htk⟩ := by
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hzm
      have hk1 : k < vs.length := by rw [List.length_zip] at hk; omega
      have hk2 : k < ts.length := hlen ▸ hk1
      have hp := List.getElem_zip (l₁ := vs) (l₂ := ts) hk
      rw [heq] at hp
      exact ⟨k, hk1, hk2, List.getElem?_eq_some_iff.mpr ⟨hk1, congrArg Prod.fst hp.symm⟩,
        List.getElem?_eq_some_iff.mpr ⟨hk2, congrArg Prod.snd hp.symm⟩⟩
    obtain ⟨hc, hb, ho⟩ := ih ⟨R, hok'⟩ (SymBOrigTyOkList.getElem? hO_l hgk htk)
    exact ⟨.tuple hvᵢ hc, hb, ho⟩
  | @array et es len eᵢ ty₀ hm_e _ ih =>
    rcases hok with ⟨R, hok⟩
    have hok' : splitPendingArgOK R eᵢ ty₀ = true ∨ splitPendingArgOKDag R eᵢ ty₀ = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨eᵢ, hm_e⟩ (List.mem_attach _ _))
    have hO_l : SymBOrigTyOkList krateEnv Γ_symB es (List.replicate es.length ty₀) := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
    obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hm_e
    have htk : (List.replicate es.length ty₀)[k]? = some ty₀ := List.getElem?_eq_some_iff.mpr ⟨by simp [hk], by simp⟩
    obtain ⟨hc, hb, ho⟩ := ih ⟨R, hok'⟩ (SymBOrigTyOkList.getElem? hO_l (List.getElem?_eq_some_iff.mpr ⟨hk, hgk⟩) htk)
    exact ⟨.array hm_e hc, hb, ho⟩
  | @slice et es eᵢ ty₀ hm_e _ ih =>
    rcases hok with ⟨R, hok⟩
    have hok' : splitPendingArgOK R eᵢ ty₀ = true ∨ splitPendingArgOKDag R eᵢ ty₀ = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨eᵢ, hm_e⟩ (List.mem_attach _ _))
    have hO_l : SymBOrigTyOkList krateEnv Γ_symB es (List.replicate es.length ty₀) := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
    obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hm_e
    have htk : (List.replicate es.length ty₀)[k]? = some ty₀ := List.getElem?_eq_some_iff.mpr ⟨by simp [hk], by simp⟩
    obtain ⟨hc, hb, ho⟩ := ih ⟨R, hok'⟩ (SymBOrigTyOkList.getElem? hO_l (List.getElem?_eq_some_iff.mpr ⟨hk, hgk⟩) htk)
    exact ⟨.slice hm_e hc, hb, ho⟩

theorem sph_not_slice_of_borrows_redex
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    {srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hsrCoh : CharonSlotResWitCoherent sc γt Ω env_exec wit srWit)
    {h_bor : SymHole} {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hborTy : ty_in.hasBorrows = true)
    (hsplitOK : ∃ R, splitPendingArgOK R v_inner ty_in = true ∨ splitPendingArgOKDag R v_inner ty_in = true)
    (hnbs : SpNoBorrowSlice v_inner ty_in)
    (h5 : ∀ σ τ_s e, SpNestedSymBAt σ τ_s v_inner ty_in → τ_s.hasBorrows = true →
      wit.Γ_symB.get? σ = some e →
      (∃ R_e, splitPendingArgOKDag R_e e.valSym e.origTy = true) ∧ SpSubPlainResolveOk sc.env e.valSym e.origTy ∧
      SpPlainLitOk e.valSym e.origTy ∧ SpNoErasedMutRegion e.valSym e.origTy ∧ SpNoBorrowSlice e.valSym e.origTy) :
    ∀ e_sl, ovsStripPatternsCore ty_in ≠ .slice e_sl := by
  intro e_sl he_sl
  cases hty : ty_in with
  | pattern _ _ => rcases hsplitOK with ⟨R, h | h⟩ <;> cases v_inner <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | slice el =>
    simp only [ovsStripPatternsCore] at he_sl; cases he_sl
    cases hv : v_inner <;> rcases hsplitOK with ⟨R, h | h⟩ <;> try (simp [splitPendingArgOK, splitPendingArgOKDag] at h; done)
    · subst hv; have hnb_el : el.hasBorrows = false := by simpa [SpNoBorrowSlice] using hnbs
      simp [SymTy.hasBorrows, hnb_el] at hborTy
    · subst hv; simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨_, a_s, _, hg, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hg, _⟩ :=
        hcoh.symBCoherent _ (.slice el) ((sp_symStateContains_of_hole_borrowMut hbor).2.1 _ (.slice el) (h.1 ▸ .symB)).1
      all_goals
        have hor := hsrCoh.symB_slice_orig _ el _ ((sp_symStateContains_of_hole_borrowMut hbor).2.1 _ (.slice el) (h.1 ▸ .symB)).1 hg
        obtain ⟨⟨R_e, hok_e⟩, _, _, _, hnbs_e⟩ := h5 _ (.slice el) _ (h.1 ▸ .here) hborTy hg
        rw [hor] at hok_e hnbs_e
        cases hev : (SymBValEntry.valSym _) <;> simp [splitPendingArgOKDag] at hok_e
        · have hnb_el : el.hasBorrows = false := by simpa [SpNoBorrowSlice, hev, hor] using hnbs_e
          simp [SymTy.hasBorrows, hnb_el] at hborTy
  | _ => simp [ovsStripPatternsCore, hty] at he_sl

private theorem sph_body_extract_from_focused
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    {srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes}
    (hstaticWf : SplitPendingStaticWf sc)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hsrCoh : CharonSlotResWitCoherent sc γt Ω env_exec wit srWit)
    (huns : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω)
    (hmut : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω)
    {outerId : AbsId} {idx : Nat} {h_bor : SymHole} {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hborTy : ty_in.hasBorrows = true) (hvalid : v_inner.canSplitPendingMut = true)
    (hsplitOK : ∃ R, splitPendingArgOK R v_inner ty_in = true ∨ splitPendingArgOKDag R v_inner ty_in = true)
    (hbr_ok : h_bor.isLocal = true ∨ ∃ u C, h_bor = .anonHole u C ∧ (wit.anonApp? u).isSome = true)
    {C : SymValCtx} {τ_root τ_sub : SymTy} {t' : TyApp} {p_out? : Option MrPlace}
    {F_sub : BorShrFracMap} {v_root v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hcomp : SymTyAppCompat sc.env τ_sub t') (htr : TyApp.TraitRefsWf T pc.env.prog t')
    (hsh : CbReplShape (krate := sc.env.krate) C τ_root v_root τ_sub v_sub repl)
    (hcompat : spHoleMutBorrowCompat sc.env.krate ty_in C τ_root) :
    LoanPlaceBounds T wit.loanTy? -∗
    OwnValAtPlaceOrNoAddr sc.env.hκ.toInstCtx γt t' p_out? v_sub -∗
    OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_sub (.borrowMut ℓ v_inner) τ_sub v_sub -∗
      ∃ a : sc.ctx.carrier ty_in,
        ⌜EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_inner ty_in a ∧
          SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty_in a ∧
          SymBOrigTyOk sc.env.krate wit.Γ_symB v_inner ty_in ∧
          SpInnerBorrowMutCoherent sc wit.L wit.U Ω v_inner ty_in⌝ ∗
        LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ) ty_in a ∗
        SplitPendingValShrOnly sc.env.krate wit.L wit.Γ_symB wit.S γt F_sub.atInner v_inner ty_in ∗
        spDetachRelay sc γt Ω env_exec wit ℓ ty_in v_inner ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_sub (.bot (.ref .erased ty_in .Mut)) τ_sub .bot ∗
        (∀ p_out, ⌜p_out? = some p_out⌝ -∗ (evalTyAppPreds sc.env.hκ.toInstCtx t').ownPlace γt p_out .bot) := by
  obtain ⟨ρ_m, τ_m, hstrip, hmut_c⟩ := sp_holeMutCompat_of_cbReplShape hsh hcompat
  have hredex := hsrCoh.splitPending_redex_coh outerId idx h_bor ℓ ty_in v_inner hloan hbor hborTy hvalid hsplitOK
  rcases hredex with ⟨hnom, hlit, hner, hnbs, h5_fn, hinnerCoh, ⟨_, _, hres_kind⟩, hlocal_coh, hnod_shr, hpin_fn, hwire_fn, _⟩
  have hOrig : SymBOrigTyOk sc.env.krate wit.Γ_symB v_inner ty_in :=
    sp_symBOrigTyOk_of_argOK hcoh hsrCoh.symB_slice_orig v_inner ty_in (by rcases hsplitOK with ⟨R, h⟩; exact h)
      (sp_symStateContains_of_hole_borrowMut hbor).2.1
  have hnl : v_inner.hasLoans = false := (sp_valHasNoLoans_of_canSplit v_inner hvalid hnom).1
  have hnr : ∀ ℓ', v_inner.containsBorrowRes ℓ' = false := (sp_valHasNoLoans_of_canSplit v_inner hvalid hnom).2
  have hnot_slice : ∀ e_sl, ovsStripPatternsCore ty_in ≠ .slice e_sl :=
    sph_not_slice_of_borrows_redex hcoh hsrCoh hbor hborTy hsplitOK hnbs h5_fn
  have heq_m : τ_m.eqUpToRegions ty_in = true := by
    unfold mutBorrowLoanTyCompat at hmut_c
    rcases Bool.or_eq_true _ _ |>.mp hmut_c with he | hsl
    · exact he
    · exfalso; cases τ_m <;> cases ty_in <;> try simp at hsl
      exact hnot_slice _ (by simp [ovsStripPatternsCore])
  iintro #Hlb Hown Hfr
  icases (sp_extract_borrowMut_inner_ownPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt hcomp htr hstrip hmut_c hborTy
      hstaticWf.hSemResNone hstaticWf.borrowsResolveNone) $$ [Hown Hfr] with
    ⟨%t_in, %p_bor, %v_in, %⟨hc_in, htr_in, _, huns_m⟩, #Ha_bor, Hpl_in, Hfr_in, Hbot_out⟩
  · iframe Hown Hfr
  have hc_in' : SymTyAppCompat sc.env ty_in t_in :=
    SymTyAppCompat.of_regionShapeEq hc_in (sp_hooks_eqUpToRegions_to_regionShapeEq heq_m)
  obtain ⟨a, hev_a⟩ := sph_evalSymVal_exists_of_hole_borrowMut hcoh hsrCoh hbor hsplitOK hlit hnl hnod_shr.2
  have hsb_congr : ∀ σ τ_s e, SpNestedSymBAt σ τ_s v_inner ty_in → wit.Γ_symB.get? σ = some e →
      (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
      (e.origTy.hasBorrows = true → (∃ R_e, splitPendingArgOKDag R_e e.valSym e.origTy = true) ∧
        e.valSym.hasLoans = false ∧ ∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m e.valSym) := by
    intro σ τ_s e hm hg
    obtain ⟨_, hbt, hor⟩ := sph_nestedSymBAt_props sc.env.krate wit.Γ_symB hm hsplitOK hOrig
    refine ⟨fun hnb => False.elim (by rw [hor e hg, hbt] at hnb; cases hnb), fun _ => by
      obtain ⟨hR, _⟩ := h5_fn σ τ_s e hm hbt hg
      exact ⟨hR, e.noLoans, fun ℓ_m ty_m hm' => by have hc := symValContainsLoan_of_hasLoanMutAt hm'; simp [e.noLoans] at hc⟩⟩
  ihave Hfr_in' : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_sub.atInner v_inner ty_in v_in := by
    iapply (sp_ownValLoanFrac_congr_eqUpToRegions hstaticWf wit.L wit.Γ wit.Γ_symB wit.S γt
      F_sub.atInner v_inner τ_m ty_in v_in heq_m hvalid hsplitOK hOrig hnom hsb_congr)
    iexact Hfr_in
  have hc7 := hlocal_coh hbr_ok
  have hsc_rel : ∀ s τ₀, symValContainsSymTy s τ₀ v_inner → SpSymCoh sc wit.Γ env_exec.vals s τ₀ := fun s τ₀ hs =>
    hcoh.symCoherent s τ₀ ((sp_symStateContains_of_hole_borrowMut hbor).1 s τ₀ hs)
  have hsubB_rel : ∀ σ τ_b, symValContainsSymBTy σ τ_b v_inner → SymStateContainsEnvSymBTy Ω σ τ_b := fun σ τ_b hb =>
    ((sp_symStateContains_of_hole_borrowMut hbor).2.1 σ τ_b hb).1
  have hpin_rel : ∀ ℓ_in r j ty' p_in p₀, SpNestedBorrowMutLeafAt ℓ_in r j ty' v_inner ty_in →
      (wit.placePin (.loanInner (env_exec.innerOrigin ℓ) r))[0 + j]? = some p₀ →
      ((wit.L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝ := fun ℓ_in r j ty' p_in p₀ hm hget =>
    hpin_fn ℓ_in r j ty' p_in p₀ hm (by simpa [Nat.zero_add] using hget)
  have hmr_rel : ∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' v_inner ty_in → !ty'.hasBorrows = true →
      ∃ H_u, sc.env.resolve? ty' = some H_u := fun ℓ_in ty' hm hnb => by
    obtain ⟨r, _, hgb⟩ := sph_giveBackSlotTy?_isSome_of_nestedBorrowMut hm hsplitOK hner
    exact (hwire_fn r hgb).2.2.2 ℓ_in ty' hm |>.2.1 hnb
  have hbot_fr : ⊢@{IProp GF} OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_sub (.bot (.ref .erased ty_in .Mut)) τ_sub .bot := by
    iapply (OwnValLoanFrac_bot_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_sub (.ref .erased ty_in .Mut) τ_sub .bot).mpr
    ipureintro; rfl
  have hres_none : sc.env.resolve? ty_in = none := hstaticWf.borrowsResolveNone ty_in _ hborTy
  have hlg : loanSliceLenGuard sc.ctx (wit.U (wit.L ℓ)) ty_in a :=
    (loanSliceLenGuard_eq_true_of_not_slice sc.ctx (wit.U (wit.L ℓ)) ty_in a fun ⟨e, he⟩ => hnot_slice e he).mpr trivial
  have hrelay_prop : CharonSlotResWitCoherent sc γt Ω env_exec wit srWit ∧ wit.placePin = srWit.placePin ∧
      StateWF krate sc.opaqueAdts sc.ext Ω ∧ MutLoanSlotTyCoherent sc.env wit.L wit.U Ω ∧
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω ∧
      ∃ outerId idx h_bor, (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in) ∧
        h_bor.read? Ω = some (.borrowMut ℓ v_inner) ∧ ty_in.hasBorrows = true ∧ v_inner.canSplitPendingMut = true :=
    ⟨hsrCoh, hsrCoh.placePin_eq.symm, hwf, hmut, huns, ⟨outerId, idx, h_bor, hloan, hbor, hborTy, hvalid⟩⟩
  by_cases hsl_arr : ossIsSliceOrArray ty_in = true
  · icases (sph_extract_from_eval_noSymB hstaticWf hcoh hsrCoh srWit.opaqueSpec (fun _ => [])
        (fun _ _ _ _ => iprop(emp)) false ℓ (fun h => absurd h (by simp))
        v_inner ty_in t_in p_bor v_in F_sub.atInner a (fun _ => 0) (fun _ => 0)
        hc_in' htr_in hsplitOK hOrig hnl hnr hlit hner hnbs hsubB_rel hsc_rel hev_a hpin_rel hmr_rel
        (fun h => absurd h (by simp)) (fun h => absurd h (by simp)) h5_fn (fun h => absurd h (by simp))) $$ Hlb Hpl_in Hfr_in' with
      ⟨%hbr, Hshr, Hpins, _⟩
    iexists a
    isplitr; · ipureintro; exact ⟨hev_a, hbr, hOrig, hinnerCoh⟩
    isplitr
    · unfold LoanMutSlotPayload; rw [hres_none]; isplitr; · ipureintro; exact hlg
      iapply (srWit.loan_slice_emp ℓ ty_in a hres_none hsl_arr).mpr; itrivial
    isplitl [Hshr]; · iexact Hshr
    isplitl [Hpins]; · iexists srWit; isplitr; · ipureintro; exact hrelay_prop; · rw [hsrCoh.placePin_eq]; iexact Hpins
    isplitr; · iapply hbot_fr
    · iexact Hbot_out
  · have hsl_f : ossIsSliceOrArray ty_in = false := Bool.eq_false_iff.mpr hsl_arr
    rcases hres_kind hsl_f with hnone | hfull | ⟨ℓ_sh, ty_mr_sh, pt_sh, hsh_k, ρ_sh, inner_sh, w_sh, hst_in, huns_sh, hv_sh, hlt_sh, hlay_sh, hty_sh⟩
    · icases (sph_extract_from_eval_noSymB hstaticWf hcoh hsrCoh srWit.opaqueSpec (fun _ => [])
          (fun _ _ _ _ => iprop(emp)) false ℓ (fun h => absurd h (by simp))
          v_inner ty_in t_in p_bor v_in F_sub.atInner a (fun _ => 0) (fun _ => 0)
          hc_in' htr_in hsplitOK hOrig hnl hnr hlit hner hnbs hsubB_rel hsc_rel hev_a hpin_rel hmr_rel
          (fun h => absurd h (by simp)) (fun h => absurd h (by simp)) h5_fn (fun h => absurd h (by simp))) $$ Hlb Hpl_in Hfr_in' with
        ⟨%hbr, Hshr, Hpins, _⟩
      iexists a
      isplitr; · ipureintro; exact ⟨hev_a, hbr, hOrig, hinnerCoh⟩
      isplitr
      · unfold LoanMutSlotPayload; rw [hres_none]; isplitr; · ipureintro; exact hlg
        iapply (srWit.loan_none_equiv ℓ ty_in a hres_none hsl_f).mpr; rw [hnone]; itrivial
      isplitl [Hshr]; · iexact Hshr
      isplitl [Hpins]; · iexists srWit; isplitr; · ipureintro; exact hrelay_prop; · rw [hsrCoh.placePin_eq]; iexact Hpins
      isplitr; · iapply hbot_fr
      · iexact Hbot_out
    · have hfc := hc7.2.2 hfull
      have hmf_rel : ∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' v_inner ty_in →
          (!ty'.hasBorrows = true → ∃ H_u, sc.env.resolve? ty' = some H_u ∧ wit.loanTy? (wit.L ℓ_in) = some H_u.semInterp.resolvedTy.ty) ∧
          (ty'.hasBorrows = true → (∀ t_n rty_n, SymTyAppCompat sc.env ty' t_n →
            TyApp.resolve? T pc sc.env.hκ.toInstCtx t_n false 64 = .ok rty_n → wit.loanTy? (wit.L ℓ_in) = some rty_n.ty) ∧
            ∃ H_pt : HiTyRel T GF Eff pc, ∀ ty_l, wit.loanTy? (wit.L ℓ_in) = some ty_l →
              H_pt.semInterp.resolvedTy.ty.layout? T = ty_l.layout? T) := fun ℓ_in ty' hm => hfc.2.2.2.2.1 ℓ_in ty' hm
      icases (sph_extract_from_eval_noSymB hstaticWf hcoh hsrCoh srWit.opaqueSpec (srWit.shrPoolOf (.loan ℓ))
          (fun ρ j _ p => srWit.loanTicketOf ℓ ρ (wit.L ℓ) j p) true ℓ (fun _ r j p => hfc.2.1 r j p)
          v_inner ty_in t_in p_bor v_in F_sub.atInner a (fun _ => 0) (fun _ => 0)
          hc_in' htr_in hsplitOK hOrig hnl hnr hlit hner hnbs hsubB_rel hsc_rel hev_a hpin_rel hmr_rel
          (fun _ => hmf_rel) (fun _ => hfc.2.2.2.1 a hev_a) h5_fn (fun _ => hfc.2.2.2.2.2)) $$ Hlb Hpl_in Hfr_in' with
        ⟨%hbr, Hshr, Hpins, Hmut⟩
      simp only [↓reduceIte] at Hmut
      icases Hmut with ⟨%mv, %ty_mr, %rty_out, %⟨hro_out, hty_out⟩, Hpts_in, Hcore⟩
      have hloan_ty : wit.loanTy? (wit.L ℓ) = some ty_mr := hty_out ▸ hfc.1 t_in rty_out hc_in' hro_out
      icases (LoanPlaceBounds.lookup (GF := GF) hloan_ty) $$ Hlb Ha_bor with ⟨%hal_bor, #Hinb_bor⟩
      have huns_in : isUnsizedTarget sc.env ty_in = false :=
        by simp [isUnsizedTarget, HiTypeEnv.resolveSem?, hstaticWf.borrowsResolveNone _ _ hborTy, hstaticWf.hSemResNone _ hborTy]
      obtain ⟨rty_sz, sz_in, al_in, hro_sz, hlay_in⟩ := hc_in'.sized_layout huns_in
      rw [hro_out] at hro_sz; cases hro_sz
      have hnsl_out : ∀ el, ty_mr ≠ .Slice el := fun el heq => by rw [hty_out, heq, Ty.layout?.eq_def] at hlay_in; simp at hlay_in
      iexists a
      isplitr; · ipureintro; exact ⟨hev_a, hbr, hOrig, hinnerCoh⟩
      isplitl [Hpts_in Hcore]
      · unfold LoanMutSlotPayload; rw [hres_none]; isplitr; · ipureintro; exact hlg
        iapply (srWit.loan_none_equiv ℓ ty_in a hres_none hsl_f).mpr; rw [hfull]
        unfold CharonLoanResKind.interp OwnBorrowMutPointeePlace
        have he_id : ty_in.eraseSlotTy = ty_in.eraseSlotTy := rfl
        simp only [he_id, ↓reduceDIte]
        iexists p_bor, mv, ty_mr, ⟨.Sized sz_in al_in⟩
        isplitr; · ipureintro; exact ⟨hal_bor, hty_out ▸ hlay_in⟩
        isplitr; · iexact Ha_bor
        isplitl [Hpts_in]; · unfold liveOwnedPointeePts; cases htm : ty_mr with | Slice el => exact absurd htm (hnsl_out el) | _ => iexact Hpts_in
        isplitr; · iexact Hinb_bor
        · simpa using Hcore
      isplitl [Hshr]; · iexact Hshr
      isplitl [Hpins]; · iexists srWit; isplitr; · ipureintro; exact hrelay_prop; · rw [hsrCoh.placePin_eq]; iexact Hpins
      isplitr; · iapply hbot_fr
      · iexact Hbot_out
    · subst hv_sh
      have huns_m' : isUnsizedTarget sc.env (.ref ρ_sh inner_sh .Mut) = false := by
        simp [isUnsizedTarget, HiTypeEnv.resolveSem?, hstaticWf.borrowsResolveNone _ _ (by simp [SymTy.hasBorrows]),
          hstaticWf.hSemResNone _ (by simp [SymTy.hasBorrows])]
      have hc_strip : SymTyAppCompat sc.env (.ref ρ_sh inner_sh .Mut) t_in := by
        have hgo : ∀ (τ₀ : SymTy) {t₀ : TyApp}, ovsStripPatternsCore τ₀ = .ref ρ_sh inner_sh .Mut →
            SymTyAppCompat sc.env τ₀ t₀ → SymTyAppCompat sc.env (.ref ρ_sh inner_sh .Mut) t₀ := by
          intro τ₀ t₀ hs hc; induction τ₀ generalizing t₀ with
          | pattern b _ ih =>
            cases hc with
            | typeVar h1 h2 h3 h4 h5 h6 h7 hsub => exact .typeVar h1 h2 h3 h4 h5 h6 h7 (ih hs hsub)
            | adtAlias h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hsub => exact .adtAlias h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (ih hs hsub)
            | patternPoly h1 h2 h3 h4 h5 h6 h7 h8 h9 hsub => exact .patternPoly h1 h2 h3 h4 h5 h6 h7 h8 h9 (ih hs hsub)
            | patternSym _ hsub => exact ih (by simpa [ovsStripPatternsCore] using hs) hsub
            | hiResolved hleaf₀ heq₀ => exfalso; cases ‹SymTy› with | pattern _ _ => exact hleaf₀ | _ => unfold RegionShapeEq at heq₀; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq₀; cases heq₀
          | ref _ _ _ => simp only [ovsStripPatternsCore] at hs; subst hs; exact hc
          | _ => simp [ovsStripPatternsCore] at hs
        exact hgo ty_in hst_in hc_in'
      have hfr_strip : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_sub.atInner (.borrowMut ℓ_sh w_sh)
          (.ref ρ_sh inner_sh .Mut) v_in ⊢@{IProp GF}
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_sub.atInner (.borrowMut ℓ_sh w_sh) ty_in v_in := by
        iintro H; iapply (sp_hooks_ownValLoanFrac_stripPatternsCore sc wit.L wit.Γ wit.Γ_symB wit.S γt F_sub.atInner ℓ_sh w_sh v_in ty_in).mpr
        rw [hst_in]; iexact H
      icases (sp_hooks_ownValLoanFrac_stripPatternsCore sc wit.L wit.Γ wit.Γ_symB wit.S γt F_sub.atInner ℓ_sh w_sh v_in ty_in).1 $$ Hfr_in' with Hfr_st
      rw [hst_in] at Hfr_st
      icases (OwnValLoanFrac_borrowMut_sized_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_sub.atInner ℓ_sh w_sh ρ_sh inner_sh v_in huns_sh).1 $$ Hfr_st with
        ⟨%v_sh, %hv_eq, Hfr_w⟩
      subst hv_eq
      icases (sp_unwrap_refMut_compat hstaticWf γt ρ_sh inner_sh hc_strip htr_in rfl p_bor (wit.L ℓ_sh) v_sh) $$ Hpl_in with
        ⟨_, %rty_ref, _, _, %p_in, %⟨_, _, hro_ref, _, href_ty, _, _⟩, Hpts_sub, #Ha_in, _⟩
      have hmr_eq : ty_mr_sh = rty_ref.ty := hty_sh t_in rty_ref hro_ref hc_in'
      icases (LoanPlaceBounds.lookup (GF := GF) hlt_sh) $$ Hlb Ha_bor with ⟨%hal_bor, #Hinb_bor⟩
      have hfr_sh : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_sub.atInner (.borrowMut ℓ_sh w_sh) ty_in (.borrowMut (wit.L ℓ_sh) v_sh) :=
        hfr_strip $$ ((OwnValLoanFrac_borrowMut_sized_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_sub.atInner ℓ_sh w_sh ρ_sh inner_sh (.borrowMut (wit.L ℓ_sh) v_sh) huns_sh).2 $$
          ⟨v_sh, rfl, Hfr_w⟩)
      icases (sph_extract_from_eval_noSymB hstaticWf hcoh hsrCoh srWit.opaqueSpec (fun _ => [])
          (fun _ _ _ _ => iprop(emp)) false ℓ (fun h => absurd h (by simp))
          (.borrowMut ℓ_sh w_sh) ty_in t_in p_bor (.borrowMut (wit.L ℓ_sh) v_sh) F_sub.atInner a (fun _ => 0) (fun _ => 0)
          hc_in' htr_in hsplitOK hOrig hnl hnr hlit hner hnbs hsubB_rel hsc_rel hev_a hpin_rel hmr_rel
          (fun h => absurd h (by simp)) (fun h => absurd h (by simp)) h5_fn (fun h => absurd h (by simp))) $$
          Hlb Hpl_in hfr_sh with ⟨%hbr, Hshr, Hpins, _⟩
      iexists a
      isplitr; · ipureintro; exact ⟨hev_a, hbr, hOrig, hinnerCoh⟩
      isplitl [Hpts_sub]
      · unfold LoanMutSlotPayload; rw [hres_none]; isplitr; · ipureintro; exact hlg
        iapply (srWit.loan_none_equiv ℓ ty_in a hres_none hsl_f).mpr; rw [hsh_k]
        unfold CharonLoanResKind.interp
        iexists p_bor; isplitr; · ipureintro; exact ⟨hal_bor, hlay_sh⟩
        isplitr; · iexact Ha_bor
        isplitr; · iexact Hinb_bor
        iexists p_in; isplitr; · iexact Ha_in
        rw [hmr_eq, href_ty]; iexact Hpts_sub
      isplitl [Hshr]; · iexact Hshr
      isplitl [Hpins]; · iexists srWit; isplitr; · ipureintro; exact hrelay_prop; · rw [hsrCoh.placePin_eq]; iexact Hpins
      isplitr; · iapply hbot_fr
      · iexact Hbot_out

theorem sph_localOrModeB_extract
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω Ω₁ : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId} {γf : GName}
    {fr : StackFrame (BasicMem T)}
    {wit : CharonStateWit sc γt Ω env_exec}
    {srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes}
    (hstaticWf : SplitPendingStaticWf sc)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hsrCoh : CharonSlotResWitCoherent sc γt Ω env_exec wit srWit)
    (huns : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω)
    (hmut : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω)
    {outerId : AbsId} {idx : Nat} {h_bor : SymHole} {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hborTy : ty_in.hasBorrows = true) (hvalid : v_inner.canSplitPendingMut = true)
    (hnoBdp : boxDerefPtrPlacesInVal v_inner = [])
    (hnoBoxDeref : NoBoxDerefIntoMutHole Ω h_bor)
    (hsplitOK : ∃ R, splitPendingArgOK R v_inner ty_in = true ∨ splitPendingArgOKDag R v_inner ty_in = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hcase : (∃ x C, h_bor = .localHole x C) ∨ (∃ u C t_u, h_bor = .anonHole u C ∧ wit.anonApp? u = some t_u)) :
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω -∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω -∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon -∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω -∗
    LoanPlaceBounds T wit.loanTy? -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ (a : sc.ctx.carrier ty_in) (F_bor : BorShrFracMap)
         (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal),
        ⌜F_bor = (match h_bor with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner ∧
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_inner ty_in a ∧
          SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty_in a ∧
          SymBOrigTyOk sc.env.krate wit.Γ_symB v_inner ty_in ∧
          SpInnerBorrowMutCoherent sc wit.L wit.U Ω v_inner ty_in⌝ ∗
        LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ) ty_in a ∗
        SplitPendingValShrOnly sc.env.krate wit.L wit.Γ_symB wit.S γt F_bor v_inner ty_in ∗
        spDetachRelay sc γt Ω env_exec wit ℓ ty_in v_inner ∗
        OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc' Ω₁ ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon' Ω₁ ∗
        OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' Ω₁ ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
          sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₁ env_exec wit.anonApp? llbcAnon' ∗
        BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω₁) := by
  have hv_nol : v_inner.hasLoans = false :=
    (sp_valHasNoLoans_of_canSplit v_inner hvalid (hsrCoh.splitPending_redex_coh outerId idx h_bor ℓ ty_in v_inner hloan hbor hborTy hvalid hsplitOK).1).1
  rcases hcase with ⟨x, C, rfl⟩ | ⟨u, C, t_u, rfl, hu_app⟩
  · have hbr_ok : (SymHole.localHole x C).isLocal = true ∨ ∃ u C', SymHole.localHole x C = .anonHole u C' ∧ (wit.anonApp? u).isSome = true :=
      Or.inl rfl
    have hroot : ∃ v_r, Ω.getLocal? x = some (.live v_r) ∧ v_r = C.plug (.borrowMut ℓ v_inner) ∧
        Ω₁ = Ω.setLocal x (.live (C.plug (.bot (.ref .erased ty_in .Mut)))) := by
      simp only [SymHole.read?, SymHole.write?] at hbor hupd₁
      cases hx : Ω.getLocal? x with | none => simp [hx] at hbor | some s => cases s with
        | dead _ => simp [hx] at hbor | live v_r =>
          rw [hx, SymValCtx.extract?_eq_some_iff] at hbor; subst hbor; exact ⟨_, rfl, rfl, hupd₁.symm⟩
    obtain ⟨v_r, hx_get, hv_eq, hΩ₁_eq⟩ := hroot
    iintro Hloc Han Hpoly HanPay Hbdp #Hlb
    -- Rule out `x = 1 ∧ sc.dropRoot? = some cfg` via `DropGlueRootSlot` + `extDisjMut`
    have hndg : x ≠ 1 ∨ sc.dropRoot? = none := by
      by_cases hx1 : x = 1
      · subst hx1; cases hdr : sc.dropRoot? with
        | none => exact Or.inr rfl
        | some cfg =>
          exfalso
          icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount
              wit.F_loc (some cfg) wit.llbcLoc Ω (hdr ▸ hx_get)).1 $$ (hdr ▸ Hloc) with ⟨H1, _⟩
          rw [OwnLocalSlot_dropRoot_eq] at H1
          icases H1 with ⟨_, Hdg⟩
          unfold DropGlueRootSlot at Hdg
          cases hv_r : v_r with
          | borrowMut ℓ_dg w_dg =>
            rw [hv_r] at hv_eq
            cases C with
            | hole =>
              simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hv_eq
              rcases hv_eq with ⟨rfl, _⟩
              icases Hdg with ⟨_, _, %hℓ_eq, _⟩
              have hex_c : Ω.containsLoanMut cfg.ptrLoan := by
                refine Or.inr (Or.inr ?_)
                dsimp only [SymLoanTarget.read?] at hloan
                cases hfa : Ω.findAbs? outerId with | none => simp [hfa] at hloan | some Ao =>
                  rw [hfa] at hloan; cases he : Ao.entries[idx]? with | none => simp [he] at hloan | some e =>
                    rw [he] at hloan; cases e with | loanMut ℓ' ty' =>
                      simp only [AbsProjEntry.loanVal?, SymValCtx.extract?, Option.bind_some, Option.some.injEq, SymVal.loanMut.injEq] at hloan
                      exact ⟨Ao, List.mem_of_find?_eq_some hfa, hloan.1 ▸ hℓ_eq ▸ (he ▸ List.getElem_mem (List.getElem?_eq_some_iff.mp he).1)⟩
                    | _ => simp [AbsProjEntry.loanVal?] at hloan
              exact hwf.counting.mutLoan.extDisjMut cfg.ptrLoan (hstaticWf.dropRootExt cfg hdr) hex_c
            | borrowMut _ _ => simp [SymValCtx.insideBorrowMut] at hnotInBor
            | _ => simp [SymValCtx.plug] at hv_eq
          | _ =>
            rw [hv_r] at Hdg; icases Hdg with ⟨_, _, %hf⟩; cases hf
      · exact Or.inl hx1
    have hty_x : (sc.localTy? x).isSome = true ∧ (sc.localPty? x).isSome = true := by
      -- `OwnLocalSlots` requires `localTy? x = some _` and `localPty? x = some _`
      cases h1 : sc.localTy? x with
      | none =>
        exfalso; icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount
            wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx_get).1 $$ Hloc with ⟨Hx, _⟩
        have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨hx1, hd⟩ => by
          rcases hndg with hne | hn; exact hne hx1; rw [hn] at hd; cases hd
        unfold OwnLocalSlot at Hx; simp only [ite_eq_right hneg, h1] at Hx; icases Hx with %hf; exact hf
      | some τ_x =>
        cases h2 : sc.localPty? x with
        | none =>
          exfalso; icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount
              wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx_get).1 $$ Hloc with ⟨Hx, _⟩
          have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨hx1, hd⟩ => by
            rcases hndg with hne | hn; exact hne hx1; rw [hn] at hd; cases hd
          unfold OwnLocalSlot at Hx; simp only [ite_eq_right hneg, h1, h2] at Hx; icases Hx with %hf; exact hf
        | some pty => exact ⟨rfl, rfl⟩
    obtain ⟨τ_x, hτ_x⟩ := Option.isSome_iff_exists.mp hty_x.1
    obtain ⟨pty, hpty⟩ := Option.isSome_iff_exists.mp hty_x.2
    have hc_x : SymTyAppCompat sc.env τ_x (TyApp.ofPoly sc.env.hκ.toInstCtx pty) := hstaticWf.localCompat x τ_x pty hτ_x hpty
    have htr_x : TyApp.TraitRefsWf T pc.env.prog (TyApp.ofPoly sc.env.hκ.toInstCtx pty) :=
      (TyApp.traitRefsWf_poly).mpr ⟨fun _ h => by cases h, fun _ h => by cases h⟩
    have hcompat_x : spHoleMutBorrowCompat sc.env.krate ty_in C τ_x :=
      (hsrCoh.splitPending_redex_coh outerId idx (.localHole x C) ℓ ty_in v_inner hloan hbor hborTy hvalid hsplitOK).2.2.2.2.2.2.1.1 x C τ_x rfl hτ_x
    ihave Hupd_loc := lupd_locals_ownValPlace_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr wit.F_loc wit.llbcLoc Ω
      hndg hx_get hτ_x hpty $$ Hloc
    iapply (LUpd_mono sc.env.hκ.toInstCtx γt γf) $$ [Han Hpoly HanPay Hbdp] Hupd_loc
    iintro ⟨%id, %ba, %sz, %al, %rty, %hm_loc, #Hplace, #Hinfo, Hvp, Hclose_loc⟩
    unfold OwnValPlace at Hvp
    icases Hvp with ⟨Hfr_x, Hown_x⟩
    have Hown_p : OwnValAtPlaceOrNoAddr sc.env.hκ.toInstCtx γt (TyApp.ofPoly sc.env.hκ.toInstCtx pty)
        (some (stackPlace id ba)) (wit.llbcLoc x) := Hown_x
    icases (sp_focus_hole_unrestricted sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (sizeOf C) C τ_x
        (TyApp.ofPoly sc.env.hκ.toInstCtx pty) (some (stackPlace id ba)) (wit.F_loc x) v_r (.borrowMut ℓ v_inner)
        (wit.llbcLoc x) (Nat.le_refl _) hnotInBor.1 hnotInBor.2 hc_x htr_x hv_eq) $$ [Hown_p Hfr_x] with
      ⟨%t', %p_out?, %τ_sub, %v_sub, %repl, %⟨hc', htr', hp_out, hsh⟩, Hown_sub, Hfr_sub, Hw⟩
    · iframe Hown_p Hfr_x
    icases (sph_body_extract_from_focused hstaticWf hwf hcoh hsrCoh huns hmut hloan hbor hborTy hvalid hsplitOK hbr_ok
        hc' htr' hsh hcompat_x) $$ Hlb Hown_sub Hfr_sub with
      ⟨%a, %hp_a, Hpay, Hshr, Hrelay, Hbot_fr, Hbot_pl⟩
    obtain ⟨p_out, rfl⟩ := Option.isSome_iff_exists.mp (hp_out (Or.inl rfl))
    ihave Hpl_bot := Hbot_pl $$ %p_out rfl
    have hpr : OvsCtxPreserves C wit.L wit.L wit.Γ wit.Γ wit.Γ_symB wit.Γ_symB wit.S wit.S :=
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    icases (Hw $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %((wit.F_loc x).atCtx C) %(.bot (.ref .erased ty_in .Mut)) %.bot %hpr Hpl_bot Hbot_fr) with
      ⟨Hown_fin, Hfr_fin⟩
    have Hvp' : OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_loc x) (stackPlace id ba)
        (C.plug (.bot (.ref .erased ty_in .Mut))) τ_x pty (repl .bot) := by
      unfold OwnValPlace
      have hF_self := BorShrFracMap.plugCtx_atCtx_self (wit.F_loc x) C
      have hfr_eq := ovs_ownValLoanFrac_congr_F sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
        ((wit.F_loc x).plugCtx C ((wit.F_loc x).atCtx C)) (wit.F_loc x) (C.plug (.bot (.ref .erased ty_in .Mut))) τ_x (repl .bot)
        (fun p ℓ' => (hF_self p ℓ').symm)
      isplitl [Hfr_fin]; · exact hfr_eq.1 $$ Hfr_fin
      · exact Hown_fin
    ihave Hloc_upd := Hclose_loc $$ %(C.plug (.bot (.ref .erased ty_in .Mut))) %(repl .bot) ⊤ (↑unsyncN) Hvp'
    iapply (LUpd_mono sc.env.hκ.toInstCtx γt γf) $$ [Hpay Hshr Hrelay Han Hpoly HanPay Hbdp] Hloc_upd
    iintro Hloc'
    let llbcLoc' := fun y => if y = x then repl .bot else wit.llbcLoc y
    have hbdp_spec := sp_boxDerefPtrCoherence_of_borrowMut_write_bot sc.env fr sc.localPty? hbor hnoBoxDeref hnoBdp hupd₁
      llbcLoc' wit.llbcAnon (Or.inl ⟨x, C, τ_x, τ_sub, v_sub, repl, .bot, rfl, hsh, rfl, rfl⟩)
    have han_pay_spec := sp_anonMutPayloads_hole_extract sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin env_exec wit.anonApp? wit.llbcAnon wit.llbcAnon
      hbor hnotInBor.1 hnotInBor.2 hv_nol hupd₁ (Or.inl ⟨rfl, rfl⟩)
    iexists a, ((wit.F_loc x).atCtx C).atInner, llbcLoc', wit.llbcAnon
    isplitr; · ipureintro; exact ⟨rfl, hp_a⟩
    isplitl [Hpay]; · iexact Hpay
    isplitl [Hshr]; · iexact Hshr
    isplitl [Hrelay]; · iexact Hrelay
    isplitl [Hloc']; · rw [hΩ₁_eq]; iexact Hloc'
    isplitl [Han]; · unfold OwnAnonSlots; rw [SymHole.write?_anons_eq hupd₁]; iexact Han
    isplitl [Hpoly]; · rw [OwnAnonPolyVals_absPerm _ _ _ _ _ (SymHole.write?_anons_eq hupd₁)]; iexact Hpoly
    isplitl [HanPay]; · icases han_pay_spec $$ HanPay with ⟨_, H⟩; iexact H
    · iapply hbdp_spec; iexact Hbdp
  · have hbr_ok : (SymHole.anonHole u C).isLocal = true ∨ ∃ u' C', SymHole.anonHole u C = .anonHole u' C' ∧ (wit.anonApp? u').isSome = true :=
      Or.inr ⟨u, C, rfl, by simp [hu_app]⟩
    have hroot : ∃ v_r, Ω.getAnon? u = some v_r ∧ v_r = C.plug (.borrowMut ℓ v_inner) ∧
        Ω₁ = Ω.setAnon u (C.plug (.bot (.ref .erased ty_in .Mut))) := by
      simp only [SymHole.read?, SymHole.write?] at hbor hupd₁
      cases hu : Ω.getAnon? u with | none => simp [hu] at hbor | some v_r =>
        rw [hu, SymValCtx.extract?_eq_some_iff] at hbor; subst hbor; exact ⟨_, rfl, rfl, hupd₁.symm⟩
    obtain ⟨v_r, hu_get, hv_eq, hΩ₁_eq⟩ := hroot
    iintro Hloc Han Hpoly HanPay Hbdp #Hlb
    icases (OwnAnonSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hu_get) $$ Han with
      ⟨Han_u, Han_close⟩
    icases (OwnAnonPolyVals_update sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu_get) $$ Hpoly with
      ⟨Hpoly_u, Hpoly_close⟩
    unfold OwnAnonSlot at Han_u
    icases Han_u with ⟨%τ_u, %hτ_u, Hfr_u⟩
    rw [OwnAnonPolySlot_eq sc.env γt wit.llbcAnon hτ_u hu_app v_r] at Hpoly_u
    icases Hpoly_u with ⟨%hc_u, Hna_u⟩
    have htr_u : TyApp.TraitRefsWf T pc.env.prog t_u := hsrCoh.anonApp_wf u t_u hu_app
    have hcompat_u : spHoleMutBorrowCompat sc.env.krate ty_in C τ_u :=
      (hsrCoh.splitPending_redex_coh outerId idx (.anonHole u C) ℓ ty_in v_inner hloan hbor hborTy hvalid hsplitOK).2.2.2.2.2.2.1.2.1 u C τ_u rfl hτ_u
    have hne_bot : wit.llbcAnon u ≠ .bot := by
      intro hbot; rw [hbot, ← hv_eq] at Hfr_u
      have hf : ∀ (τ₀ : SymTy) (C₀ : SymValCtx), C₀.insideLoanShr = false →
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u) (C₀.plug (.borrowMut ℓ v_inner)) τ₀ .bot ⊢@{IProp GF} ⌜False⌝ := by
        intro τ₀ C₀ hns₀; induction τ₀ with
        | pattern b p ihp =>
          have hn : ∀ t ℓ' σ snap, C₀.plug (.borrowMut ℓ v_inner) ≠ .bot t ∧ C₀.plug (.borrowMut ℓ v_inner) ≠ .loanMut ℓ' t ∧
              C₀.plug (.borrowMut ℓ v_inner) ≠ .ignored t ∧ C₀.plug (.borrowMut ℓ v_inner) ≠ .sym σ t ∧
              C₀.plug (.borrowMut ℓ v_inner) ≠ .symB σ t ∧ C₀.plug (.borrowMut ℓ v_inner) ≠ .loanShr ℓ' snap := fun t ℓ' σ snap => by
            cases C₀ with | hole => exact ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
              | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns₀
              | _ => exact ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
          exact (OwnValLoanFrac_pattern_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u) (C₀.plug (.borrowMut ℓ v_inner)) b p .bot hn).1.trans ihp
        | ref ρ₀ i₀ kd =>
          cases kd with
          | Shared => cases C₀ <;> (unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp)
          | Mut =>
            cases C₀ with
            | hole =>
              unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only [SymValCtx.plug]
              split
              · cases sc.env.resolveSem? i₀ with | none => exact .rfl | some I => iintro ⟨%_, %_, %_, %hf', _⟩; cases hf'
              · exact .rfl
            | _ =>
              unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
              all_goals first | (simp [SymValCtx.insideLoanShr] at hns₀; done) | exact .rfl
        | _ =>
          cases C₀ <;> (unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; try simp [SymValCtx.insideLoanShr] at hns₀; try (dsimp only; split <;> exact .rfl); exact .rfl)
      iexfalso; iapply (hf τ_u C hnotInBor.2); iexact Hfr_u
    have Hown_p : OwnValAtPlaceOrNoAddr sc.env.hκ.toInstCtx γt t_u none (wit.llbcAnon u) := by
      rw [OwnValAtPlaceOrNoAddr, ← ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u hne_bot]; iexact Hna_u
    icases (sp_focus_hole_unrestricted sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (sizeOf C) C τ_u
        t_u none (wit.F_anon u) v_r (.borrowMut ℓ v_inner) (wit.llbcAnon u)
        (Nat.le_refl _) hnotInBor.1 hnotInBor.2 hc_u htr_u hv_eq) $$ [Hown_p Hfr_u] with
      ⟨%t', %p_out?, %τ_sub, %v_sub, %repl, %⟨hc', htr', hp_out, hsh⟩, Hown_sub, Hfr_sub, Hw⟩
    · iframe Hown_p Hfr_u
    icases (sph_body_extract_from_focused hstaticWf hwf hcoh hsrCoh huns hmut hloan hbor hborTy hvalid hsplitOK hbr_ok
        hc' htr' hsh hcompat_u) $$ Hlb Hown_sub Hfr_sub with
      ⟨%a, %hp_a, Hpay, Hshr, Hrelay, Hbot_fr, Hbot_pl⟩
    let llbcAnon' := fun w => if w = u then repl .bot else wit.llbcAnon w
    have hrepl_ne_bot : C ≠ .hole → repl .bot ≠ .bot := fun hC => by
      have hrec : ∀ {C₀ : SymValCtx} {τ₀ τs : SymTy} {v₀ vs : LLBCVal} {r₀ : LLBCVal → LLBCVal},
          CbReplShape (krate := sc.env.krate) C₀ τ₀ v₀ τs vs r₀ → C₀ ≠ .hole → r₀ .bot ≠ .bot := by
        intro C₀ τ₀ τs v₀ vs r₀ hs; induction hs with
        | hole => exact fun h => absurd rfl h
        | pattern _ _ ih => exact ih
        | _ => exact fun _ h => by cases h
      exact hrec hsh hC
    have hpr : OvsCtxPreserves C wit.L wit.L wit.Γ wit.Γ wit.Γ_symB wit.Γ_symB wit.S wit.S :=
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    ihave ⟨Hfr_fin, Hna_fin⟩ :
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u)
          (C.plug (.bot (.ref .erased ty_in .Mut))) τ_u (repl .bot) ∗
        OwnAnonPolySlot sc.env γt wit.anonTy? wit.anonApp? llbcAnon' u (C.plug (.bot (.ref .erased ty_in .Mut))) := by
      by_cases hC : C = .hole
      · subst hC; cases hsh
        · simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole, id] at Hbot_fr ⊢
          isplitl [Hbot_fr]; · iexact Hbot_fr
          · rw [OwnAnonPolySlot_eq sc.env γt llbcAnon' hτ_u hu_app]; isplitr; · ipureintro; exact hc_u
            simp only [llbcAnon', ↓reduceIte, ownValNoAddrAppOpt_bot]; itrivial
        · rename_i hne _; exact absurd rfl hne
      · have hbox : C.hasBoxHop = true := (hsrCoh.splitPending_redex_coh outerId idx (.anonHole u C) ℓ ty_in v_inner hloan hbor hborTy hvalid hsplitOK).2.2.2.2.2.2.2.1 u C rfl (by simp [hu_app]) hC
        obtain ⟨p_out, hp_eq⟩ := Option.isSome_iff_exists.mp (hp_out (Or.inr hbox))
        ihave Hpl_bot := Hbot_pl $$ %p_out hp_eq
        rw [← hp_eq] at Hpl_bot
        icases (Hw $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %((wit.F_anon u).atCtx C) %(.bot (.ref .erased ty_in .Mut)) %.bot %hpr Hpl_bot Hbot_fr) with
          ⟨Hown_fin, Hfr_fin⟩
        have hF_self := BorShrFracMap.plugCtx_atCtx_self (wit.F_anon u) C
        have hfr_eq := ovs_ownValLoanFrac_congr_F sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
          ((wit.F_anon u).plugCtx C ((wit.F_anon u).atCtx C)) (wit.F_anon u) (C.plug (.bot (.ref .erased ty_in .Mut))) τ_u (repl .bot)
          (fun p ℓ' => (hF_self p ℓ').symm)
        isplitl [Hfr_fin]; · exact hfr_eq.1 $$ Hfr_fin
        · rw [OwnAnonPolySlot_eq sc.env γt llbcAnon' hτ_u hu_app]; isplitr; · ipureintro; exact hc_u
          simp only [llbcAnon', ↓reduceIte]
          rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u (hrepl_ne_bot hC)]; iexact Hown_fin
    ihave Han' := Han_close $$ %(C.plug (.bot (.ref .erased ty_in .Mut))) %(repl .bot) (by unfold OwnAnonSlot; rw [hτ_u]; iexact Hfr_fin)
    ihave Hpoly' := Hpoly_close $$ %(C.plug (.bot (.ref .erased ty_in .Mut))) %(repl .bot) Hna_fin
    have han_pay_spec := sp_anonMutPayloads_hole_extract sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin env_exec wit.anonApp? wit.llbcAnon llbcAnon'
      hbor hnotInBor.1 hnotInBor.2 hv_nol hupd₁ (Or.inr ⟨u, C, rfl, rfl, Or.inl (by simp [hu_app])⟩)
    have hbdp_spec := sp_boxDerefPtrCoherence_of_borrowMut_write_bot sc.env fr sc.localPty? hbor hnoBoxDeref hnoBdp hupd₁
      wit.llbcLoc llbcAnon' (Or.inr (Or.inl ⟨u, C, τ_u, τ_sub, v_sub, repl, .bot, rfl, hsh, rfl, rfl⟩))
    iexists a, ((wit.F_anon u).atCtx C).atInner, wit.llbcLoc, llbcAnon'
    isplitr; · ipureintro; exact ⟨rfl, hp_a⟩
    isplitl [Hpay]; · iexact Hpay
    isplitl [Hshr]; · iexact Hshr
    isplitl [Hrelay]; · iexact Hrelay
    isplitl [Hloc]; · rw [OwnLocalSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc (SymHole.write?_locals_eq hupd₁)]; iexact Hloc
    isplitl [Han']; · rw [hΩ₁_eq]; iexact Han'
    isplitl [Hpoly']; · rw [hΩ₁_eq]; iexact Hpoly'
    isplitl [HanPay]; · icases han_pay_spec $$ HanPay with ⟨_, H⟩; iexact H
    · iapply hbdp_spec; iexact Hbdp

end SplitPendingHooksSection1

end Aeneas.IrisWP

