/-
  Phase-2 Wave-3B Soundness of `ReorgOneWithEnv` ADT / Tuple / Box Symbolic Expansions
  (`Aeneas.IrisWP.ReorgSoundExpandAdt`, Milestone `M49a`).

  Imports `ReorgSoundExpandAdtInShrBody` (`≤ 3,450` LoC, `0` `sorry`s, `0` banned tokens):
  Eliminates ALL mathematically-false static/runtime assumptions (`[P1-B107-1..9]`):
  - Zero `t.insideLoanShr = false` restriction (`SymHole` AND `AbsHole` inside `.loanShr`).
  - Zero `symTyNoSlice`, zero `symValNoLitTuple`, zero `hnoBor_adt`, zero `AnonBranch3SymBExtShrCompat`,
    zero `SymBPlainSubfieldsNoLit`, and zero `resolve_*_shape` assumptions.
  - **Section 1**: Pure hole-eval, `MutLoanSlotTyCoherent` / `ProjSlotTyCoherent` nested-`.loanShr`
    preservation, & `.symB` subfield step helpers (`expandSymB_step1_inShr`, `insertMkSymListBridge_inShr`,
    `expandSymB_list_hval_step_inShr`).
  - **Section 2**: Borrow-free `.sym` rules (`CharonStateInterp_expandSym{Box,Tuple,Struct}{_ext}`).
  - **Section 3**: Borrow-bearing `.symB` rules (`CharonStateInterp_expandSymB{Box,Tuple,Struct}{_ext}`).
  - **Section 4**: Slim `ExpandAdtB3aHooks`, `IsExpandAdtStep`, `ReorgOneWithEnv_expandAdt_sound{_ext}`,
    & silent kernel canaries (`[P1-B107-6]`-synced with `ReorgSound.ReorgExtPinStable.expandAdt`).
-/
import Proofs.Aeneas.IrisWP.ReorgSoundExpandAdtInShrBody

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

section ReorgSoundExpandAdtMain

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-! ## Section 1: Pure, `MutLoanSlotTyCoherent`, `ProjSlotTyCoherent`, & `.symB` Subfield Step Helpers -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_sym_zip_mem_facts (σs : List SymId) (tys : List SymTy) (_hlen : σs.length = tys.length) (_hnodup : σs.Nodup) :
    (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ (.tuple ((σs.zip tys).map fun (σ', ty) => .sym σ' ty)) → s₀ ∈ σs) ∧
    (∀ f ∈ (σs.zip tys).map fun (σ', ty) => SymVal.sym σ' ty, f.hasLoans = false ∧ (∀ ℓ, f.containsBorrowShrRes ℓ = false) ∧
      (∀ ℓ, f.containsBorrowMut ℓ = false) ∧ boxDerefPtrPlacesInVal f = []) := by
  have h1 : ∀ s₀ τ₀, (∃ f ∈ (σs.zip tys).map fun (σ', ty) => SymVal.sym σ' ty, symValContainsSymTy s₀ τ₀ f) → s₀ ∈ σs := fun s₀ τ₀ ⟨f, hf, hc⟩ => by
    obtain ⟨⟨s, t⟩, hm, rfl⟩ := List.mem_map.mp hf; cases hc; exact (List.of_mem_zip hm).1
  have h2 : ∀ f ∈ (σs.zip tys).map fun (σ', ty) => SymVal.sym σ' ty, f.hasLoans = false ∧ (∀ ℓ, f.containsBorrowShrRes ℓ = false) ∧
      (∀ ℓ, f.containsBorrowMut ℓ = false) ∧ boxDerefPtrPlacesInVal f = [] := fun f hf => by
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hf; exact ⟨rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  exact ⟨fun s₀ τ₀ hc => by cases hc with | tuple hf hcf => exact h1 s₀ τ₀ ⟨_, hf, hcf⟩, h2⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_sym_containsBorrowShrRes_sub {v_in v_out : SymVal}
    (hsub : v_out = .box v_in ∨ ∃ fs, (v_out = .tuple fs ∨ ∃ tid vid d, v_out = .variant tid vid d fs) ∧ v_in ∈ fs) :
    ∀ ℓ, v_in.containsBorrowShrRes ℓ = true → v_out.containsBorrowShrRes ℓ = true := fun ℓ h => by
  rcases hsub with rfl | ⟨fs, rfl | ⟨tid, vid, d, rfl⟩, hm⟩
  · simpa [SymVal.containsBorrowShrRes] using h
  · simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨v_in, hm, h⟩
  · simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨v_in, hm, h⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_foldl_if_preMapBack_env_eq {ctx : PolyTyCtx Eff krate fd}
    (stepA : RegionAbs → Option (SlotValMap ctx → SlotValMap ctx)) :
    ∀ (xs : List RegionAbs) (e₁ e₂ : SymExecEnv ctx),
      e₁.backs = e₂.backs → e₁.innerOrigin = e₂.innerOrigin → e₁.usedOrigins = e₂.usedOrigins →
      (xs.foldl (fun acc A => match stepA A with | none => acc | some f => acc.preMapBack A.id f) e₁).vals = e₁.vals ∧
      (xs.foldl (fun acc A => match stepA A with | none => acc | some f => acc.preMapBack A.id f) e₁) =
        { xs.foldl (fun acc A => match stepA A with | none => acc | some f => acc.preMapBack A.id f) e₂ with vals := e₁.vals } ∧
      (∀ aid, (∀ A ∈ xs, A.id ≠ aid) →
        (xs.foldl (fun acc A => match stepA A with | none => acc | some f => acc.preMapBack A.id f) e₁).backs aid = e₁.backs aid)
  | [], e₁, e₂, hb, hio, hu => ⟨rfl, by cases e₁; cases e₂; simp at hb hio hu; subst hb hio hu; rfl, fun _ _ => rfl⟩
  | A :: xs, e₁, e₂, hb, hio, hu => by
    have h1 : ∀ a : SymExecEnv ctx, (match stepA A with | none => a | some f => a.preMapBack A.id f).vals = a.vals ∧
        (match stepA A with | none => a | some f => a.preMapBack A.id f).innerOrigin = a.innerOrigin ∧
        (match stepA A with | none => a | some f => a.preMapBack A.id f).usedOrigins = a.usedOrigins := fun a => by
      cases stepA A <;> exact ⟨rfl, rfl, rfl⟩
    have hb1 : (match stepA A with | none => e₁ | some f => e₁.preMapBack A.id f).backs =
        (match stepA A with | none => e₂ | some f => e₂.preMapBack A.id f).backs := by
      cases stepA A <;> simp [SymExecEnv.preMapBack, SymExecEnv.insertBack, hb]
    have ih := eadt_foldl_if_preMapBack_env_eq stepA xs _ _ hb1 (by rw [(h1 e₁).2.1, (h1 e₂).2.1, hio]) (by rw [(h1 e₁).2.2, (h1 e₂).2.2, hu])
    refine ⟨ih.1.trans (h1 e₁).1, ?_, fun aid hnd => ?_⟩
    · simp only [List.foldl_cons, ih.2.1, (h1 e₁).1]
    · simp only [List.foldl_cons]; rw [ih.2.2 aid fun B hB => hnd B (.tail _ hB)]
      cases stepA A <;> simp [SymExecEnv.preMapBack, SymExecEnv.insertBack, beq_false_of_ne (hnd A (.head _))]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_fr_backs_of_foldl_preMapBack_any {ctx : PolyTyCtx Eff krate fd}
    {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hlook : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hupd : t.replaceWithVal? Ω w = some Ω₁)
    (stepA : RegionAbs → Option (SlotValMap ctx → SlotValMap ctx))
    (e_init env_exec : SymExecEnv ctx) (hb : e_init.backs = env_exec.backs)
    (hfr_orig : ∀ aid, Ω.AbsIdFresh aid → env_exec.backs aid = fun _ => pure (SlotValMap.empty ctx)) :
    ∀ aid, Ω₁.AbsIdFresh aid →
      (Ω₁.abs.foldl (fun acc A => match stepA A with | none => acc | some f => acc.preMapBack A.id f) e_init).backs aid =
        fun _ => pure (SlotValMap.empty ctx) := fun aid ha => by
  rw [(eadt_foldl_if_preMapBack_env_eq stepA Ω₁.abs e_init env_exec hb rfl rfl).2.2 aid fun A hA hid => ha ⟨A, hA, hid⟩]
  apply hfr_orig aid; intro ⟨A₀, hA₀, hid⟩
  cases t with
  | symHole _ => rw [← SymHole.write?_abs_eq hupd] at hA₀; exact ha ⟨A₀, hA₀, hid⟩
  | absHole aid₀ idx C =>
    rcases inshr_absHole_replace_cases_any hlook (hnonHole aid₀ idx C rfl) hleaf hupd with
      ⟨A_t, ℓ_b, C_in, hfa, rfl, _, rfl⟩ | ⟨A_t, ℓ_b, C_in, hfa, rfl, _, rfl⟩
    all_goals
      have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid₀ rfl)
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid₀ rfl)
      rcases List.mem_cons.mp (hpΩ.subset hA₀) with rfl | hrem
      · exact ha ⟨_, hpΩ₁.symm.subset (.head _), hid⟩
      · exact ha ⟨A₀, hpΩ₁.symm.subset (.tail _ hrem), hid⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem inshr_plug_hasBorrows_of_child {w : SymVal} (hw : w.hasBorrows = true) :
    ∀ C : SymValCtx, (C.plug w).hasBorrows = true
  | .hole => hw
  | .box C | .loanShr _ C => by simpa [SymValCtx.plug, SymVal.hasBorrows] using inshr_plug_hasBorrows_of_child hw C
  | .borrowMut _ _ => by simp [SymValCtx.plug, SymVal.hasBorrows]
  | .tuple pre C post | .variant _ _ _ pre C post | .array _ pre C post | .slice _ pre C post => by
    simp only [SymValCtx.plug, SymVal.hasBorrows, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨C.plug w, by simp, inshr_plug_hasBorrows_of_child hw C⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem inshr_plug_hasNoLoansOrBorrows_eq {v₁ v₂ : SymVal}
    (hl : v₁.hasLoans = v₂.hasLoans) (hb : v₁.hasBorrows = v₂.hasBorrows) :
    ∀ C : SymValCtx, (C.plug v₁).hasNoLoansOrBorrows = (C.plug v₂).hasNoLoansOrBorrows := by
  have hhl : ∀ C : SymValCtx, (C.plug v₁).hasLoans = (C.plug v₂).hasLoans := fun C => by
    induction C with
    | hole => exact hl
    | box _ ih | borrowMut _ _ ih => simp only [SymValCtx.plug]; rw [SymVal.hasLoans.eq_def, SymVal.hasLoans.eq_def]; exact ih
    | loanShr _ _ _ => simp only [SymValCtx.plug]; rw [SymVal.hasLoans.eq_def, SymVal.hasLoans.eq_def]
    | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
      simp only [SymValCtx.plug]; rw [SymVal.hasLoans.eq_def, SymVal.hasLoans.eq_def]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_attach, true_and, Subtype.exists, List.mem_append, List.mem_cons]
      constructor <;> rintro ⟨f, h1 | rfl | h2, hf⟩
      · exact ⟨f, Or.inl h1, hf⟩
      · exact ⟨C.plug v₂, Or.inr (Or.inl rfl), ih ▸ hf⟩
      · exact ⟨f, Or.inr (Or.inr h2), hf⟩
      · exact ⟨f, Or.inl h1, hf⟩
      · exact ⟨C.plug v₁, Or.inr (Or.inl rfl), ih.symm ▸ hf⟩
      · exact ⟨f, Or.inr (Or.inr h2), hf⟩
  have hhb : ∀ C : SymValCtx, (C.plug v₁).hasBorrows = (C.plug v₂).hasBorrows := fun C => by
    induction C with
    | hole => exact hb
    | box _ ih | loanShr _ _ ih => simp only [SymValCtx.plug]; rw [SymVal.hasBorrows.eq_def, SymVal.hasBorrows.eq_def]; exact ih
    | borrowMut _ _ _ => simp only [SymValCtx.plug]; rw [SymVal.hasBorrows.eq_def, SymVal.hasBorrows.eq_def]
    | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
      simp only [SymValCtx.plug]; rw [SymVal.hasBorrows.eq_def, SymVal.hasBorrows.eq_def]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_attach, true_and, Subtype.exists, List.mem_append, List.mem_cons]
      constructor <;> rintro ⟨f, h1 | rfl | h2, hf⟩
      · exact ⟨f, Or.inl h1, hf⟩
      · exact ⟨C.plug v₂, Or.inr (Or.inl rfl), ih ▸ hf⟩
      · exact ⟨f, Or.inr (Or.inr h2), hf⟩
      · exact ⟨f, Or.inl h1, hf⟩
      · exact ⟨C.plug v₁, Or.inr (Or.inl rfl), ih.symm ▸ hf⟩
      · exact ⟨f, Or.inr (Or.inr h2), hf⟩
  intro C; simp only [SymVal.hasNoLoansOrBorrows, hhl C, hhb C]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem inshr_mutLoanSlotTyCoherent_replaceTarget_any
    (sc : CharonStateCtx T GF Eff pc krate fd) {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hnl_o : v_old.hasLoans = false) (hnbsr_o : ∀ ℓ, v_old.containsBorrowShrRes ℓ = false) (hnbm_o : ∀ ℓ, v_old.containsBorrowMut ℓ = false)
    (hnl_w : w.hasLoans = false) (hnbsr_w : ∀ ℓ, w.containsBorrowShrRes ℓ = false) (hnbm_w : ∀ ℓ, w.containsBorrowMut ℓ = false)
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hupd : t.replaceWithVal? Ω w = some Ω₁)
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs)
    (hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs)
    (hcase : (w.hasBorrows = v_old.hasBorrows ∧ AbsTargetPointeePreserved Ω t w) ∨ w.hasBorrows = true) :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
    MutLoanSlotTyCoherent sc.env L U Ω → MutLoanSlotTyCoherent sc.env L U Ω' := by
  intro Ω' hmut
  have hpure := symExpand_replaceWithVal?_pure_any (ext := sc.ext) (krate := krate) pred rep hpred hrep
    hleaf hnl_o hnbsr_o hnbm_o hread huniq hnonHole hnl_w hnbsr_w hnbm_w hupd
  have hhas_m := hpure.2.2.2.2.2.1
  have hcompat_m := hpure.2.2.2.2.2.2.1
  intro A₁ hA₁ e₁ he₁ ℓ v heq hnl
  obtain ⟨A₁_base, hA₁_base, rfl⟩ := List.mem_map.mp hA₁
  have he₁_base : e₁ ∈ A₁_base.entries := by
    obtain ⟨e₀, he₀_b, hm⟩ := List.mem_flatMap.mp he₁
    cases hp : pred e₀ with
    | false => simp [hp] at hm; exact hm ▸ he₀_b
    | true => simp [hp] at hm; obtain ⟨_, _, _, hno⟩ := hrep e₀ hp e₁ hm; subst heq; cases hno
  cases t with
  | symHole h_u =>
    rw [SymHole.write?_abs_eq (h_u := h_u) hupd] at hA₁_base
    obtain ⟨τ₂, hpt₂, hcomp, hwf_sl, hmatch⟩ := hmut A₁_base hA₁_base e₁ he₁_base ℓ v heq hnl
    exact ⟨τ₂, hpt₂, hcompat_m ℓ τ₂ hcomp, hwf_sl, fun ty hty => hmatch ty (hhas_m ℓ ty hty)⟩
  | absHole aid idx C =>
    rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf hupd with
      ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩
    · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
      rcases List.mem_cons.mp (hpΩ₁.subset hA₁_base) with rfl | hrem
      · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ_b (C_in.plug v_old)) (.borrowMut ℓ_b (C_in.plug w)) he₀
        rw [hset_eq] at he₁_base; simp only [List.mem_append, List.mem_singleton] at he₁_base
        rcases he₁_base with (hl | rfl) | hr
        · obtain ⟨τ₂, hpt₂, hcomp, hwf_sl, hmatch⟩ := hmut A₀ (List.mem_of_find?_eq_some hfa) e₁
            (hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl)) ℓ v heq hnl
          exact ⟨τ₂, hpt₂, hcompat_m ℓ τ₂ hcomp, hwf_sl, fun ty hty => hmatch ty (hhas_m ℓ ty hty)⟩
        · injection heq with rfl rfl
          rcases hcase with ⟨hbor_eq, hpt⟩ | hw_bor
          · have hnl_old : (C_in.plug v_old).hasNoLoansOrBorrows = true := by
              rwa [← inshr_plug_hasNoLoansOrBorrows_eq hnl_w hnl_o hbor_eq C_in]
            obtain ⟨τ₂, hpt_old, hcomp, hwf_sl, hmatch⟩ := hmut A₀ (List.mem_of_find?_eq_some hfa)
              (.borrowMut ℓ_b (C_in.plug v_old)) (List.mem_of_getElem? he₀) ℓ_b (C_in.plug v_old) rfl hnl_old
            obtain ⟨v', hpl_w, hpt_w⟩ := hpt aid idx (.borrowMut ℓ_b C_in) rfl A₀ hfa ℓ_b (C_in.plug v_old) he₀
            simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hpl_w
            rcases hpl_w with ⟨_, rfl⟩
            exact ⟨τ₂, hpt_w.trans hpt_old, hcompat_m ℓ_b τ₂ hcomp, hwf_sl, fun ty hty => hmatch ty (hhas_m ℓ_b ty hty)⟩
          · exfalso; have := inshr_plug_hasBorrows_of_child hw_bor C_in
            simp [SymVal.hasNoLoansOrBorrows, this] at hnl
        · obtain ⟨τ₂, hpt₂, hcomp, hwf_sl, hmatch⟩ := hmut A₀ (List.mem_of_find?_eq_some hfa) e₁
            (hA_eq ▸ List.mem_append_right _ hr) ℓ v heq hnl
          exact ⟨τ₂, hpt₂, hcompat_m ℓ τ₂ hcomp, hwf_sl, fun ty hty => hmatch ty (hhas_m ℓ ty hty)⟩
      · obtain ⟨τ₂, hpt₂, hcomp, hwf_sl, hmatch⟩ := hmut A₁_base (hpΩ.symm.subset (.tail _ hrem)) e₁ he₁_base ℓ v heq hnl
        exact ⟨τ₂, hpt₂, hcompat_m ℓ τ₂ hcomp, hwf_sl, fun ty hty => hmatch ty (hhas_m ℓ ty hty)⟩
    · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
      rcases List.mem_cons.mp (hpΩ₁.subset hA₁_base) with rfl | hrem
      · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.loanShr ℓ_b (C_in.plug v_old)) (.loanShr ℓ_b (C_in.plug w)) he₀
        rw [hset_eq] at he₁_base; simp only [List.mem_append, List.mem_singleton] at he₁_base
        rcases he₁_base with (hl | rfl) | hr
        · obtain ⟨τ₂, hpt₂, hcomp, hwf_sl, hmatch⟩ := hmut A₀ (List.mem_of_find?_eq_some hfa) e₁
            (hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl)) ℓ v heq hnl
          exact ⟨τ₂, hpt₂, hcompat_m ℓ τ₂ hcomp, hwf_sl, fun ty hty => hmatch ty (hhas_m ℓ ty hty)⟩
        · cases heq
        · obtain ⟨τ₂, hpt₂, hcomp, hwf_sl, hmatch⟩ := hmut A₀ (List.mem_of_find?_eq_some hfa) e₁
            (hA_eq ▸ List.mem_append_right _ hr) ℓ v heq hnl
          exact ⟨τ₂, hpt₂, hcompat_m ℓ τ₂ hcomp, hwf_sl, fun ty hty => hmatch ty (hhas_m ℓ ty hty)⟩
      · obtain ⟨τ₂, hpt₂, hcomp, hwf_sl, hmatch⟩ := hmut A₁_base (hpΩ.symm.subset (.tail _ hrem)) e₁ he₁_base ℓ v heq hnl
        exact ⟨τ₂, hpt₂, hcompat_m ℓ τ₂ hcomp, hwf_sl, fun ty hty => hmatch ty (hhas_m ℓ ty hty)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem projSlotTyCoherent_expandProj_any {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    {σs : List SymId}
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hfresh : ∀ s ∈ σs, Ω.SymFresh s)
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hupd : t.replaceWithVal? Ω w = some Ω₁)
    (hw_fun : ∀ s₀ τ₁ τ₂, symValContainsSymBTy s₀ τ₁ w → symValContainsSymBTy s₀ τ₂ w → τ₁ = τ₂)
    (hw_mem : ∀ s₀ τ₀, symValContainsSymBTy s₀ τ₀ w → s₀ ∈ σs)
    (hproj₁ : ProjSlotTyCoherent Ω₁)
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs)
    (hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs ∧ σ ∈ σs ∧ symValContainsSymBTy σ τ w) :
    ProjSlotTyCoherent { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } := by
  let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
  have hmem_plug : ∀ (C : SymValCtx) (v : SymVal) s₀ τ₀,
      symValContainsSymBTy s₀ τ₀ (C.plug v) → symValContainsSymBTy s₀ τ₀ v ∨ symValContainsSymBTy s₀ τ₀ (C.plug v_old) := fun C v s₀ τ₀ hm => by
    induction C with
    | hole => exact Or.inl hm | box _ ih => cases hm with | box hcf => exact (ih hcf).imp id fun h => .box h
    | borrowMut _ _ ih => cases hm with | borrowMut hcf => exact (ih hcf).imp id fun h => .borrowMut h
    | loanShr _ _ ih => cases hm with | loanShr hcf => exact (ih hcf).imp id fun h => .loanShr h
    | tuple pre C post ih => cases hm with | tuple hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.tuple (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .tuple (by simp) h
      · exact Or.inr (.tuple (by simp [h2]) hcf)
    | variant _ _ _ pre C post ih => cases hm with | variant hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.variant (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .variant (by simp) h
      · exact Or.inr (.variant (by simp [h2]) hcf)
    | array _ pre C post ih => cases hm with | array hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.array (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .array (by simp) h
      · exact Or.inr (.array (by simp [h2]) hcf)
    | slice _ pre C post ih => cases hm with | slice hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.slice (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .slice (by simp) h
      · exact Or.inr (.slice (by simp [h2]) hcf)
  have hnot_fresh_abs : ∀ s₀ r τ₀ A₁ e₁, A₁ ∈ Ω₁.abs → e₁ ∈ A₁.entries → absProjEntryMentionsProj s₀ r τ₀ e₁ → s₀ ∈ Ω.allSyms := by
    intro s₀ r τ₀ A₁ e₁ hA₁ he₁ hm
    have he₀ : ∃ A ∈ Ω.abs, e₁ ∈ A.entries := by
      cases t with
      | symHole h_u => rw [SymHole.write?_abs_eq (h_u := h_u) hupd] at hA₁; exact ⟨A₁, hA₁, he₁⟩
      | absHole aid idx C =>
        rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf hupd with
          ⟨A₀, ℓ, C_in, hfa, rfl, he_idx, rfl⟩ | ⟨A₀, ℓ, C_in, hfa, rfl, he_idx, rfl⟩
        all_goals
          have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid rfl)
          have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
          rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
          · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx _ _ he_idx
            rw [hset_eq] at he₁; simp only [List.mem_append, List.mem_singleton] at he₁
            rcases he₁ with (hl | rfl) | hr
            · exact ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl)⟩
            · cases hm
            · exact ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_right _ hr⟩
          · exact ⟨A₁, hpΩ.symm.subset (.tail _ hrem), he₁⟩
    obtain ⟨A, hA, he⟩ := he₀
    refine (mem_allSyms_iff_containsSym Ω s₀).mpr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e₁, he, ?_⟩⟩))
    cases e₁ <;> simp [absProjEntryMentionsProj] at hm <;> (rcases hm with ⟨rfl, _, _⟩; simp [AbsProjEntry.containsSym])
  have hhas_b : ∀ s₀ τ₀, SymStateHasSymBTy Ω' s₀ τ₀ → (s₀ ∈ σs ∧ symValContainsSymBTy s₀ τ₀ w) ∨ (s₀ ∉ σs ∧ SymStateHasSymBTy Ω₁ s₀ τ₀) := by
    intro s₀ τ₀ hs
    have hs1 : SymStateHasSymBTy Ω₁ s₀ τ₀ := by
      rcases hs with h1 | h2 | ⟨A', hA', e', he', hsub⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'; obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he'
        cases hp : pred e₀ with
        | false => simp [hp] at hm; exact Or.inr (Or.inr ⟨A₁, hA₁, e', hm ▸ he₀, hsub⟩)
        | true => simp [hp] at hm; obtain ⟨_, _, _, rfl, _⟩ := hrep e₀ hp e' hm; rcases hsub with ⟨_, _, hno, _⟩ | ⟨_, _, hno, _⟩ <;> cases hno
    have hb_in : ∀ s₀ τ₀, SymStateHasSymBTy Ω₁ s₀ τ₀ → symValContainsSymBTy s₀ τ₀ w ∨ SymStateHasSymBTy Ω s₀ τ₀ := fun s₀ τ₀ h => by
      cases t with
      | symHole _ =>
        rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
        · rcases h with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A, hA, e, he, hsub⟩
          · by_cases hxy : x = x₂
            · subst hxy; simp [SymState.getLocal?_setLocal_self] at hx'; subst hx'
              exact (hmem_plug C₂ w s₀ τ₀ hm).imp id fun h2 => Or.inl ⟨x, v₀, hx, hrt ▸ h2⟩
            · exact Or.inr (Or.inl ⟨x, v', by simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hm⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hm⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨A, hA, e, he, hsub⟩))
        · rcases h with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A, hA, e, he, hsub⟩
          · exact Or.inr (Or.inl ⟨x, v', hx', hm⟩)
          · by_cases huv : u = u₂
            · subst huv; simp [SymState.getAnon?_setAnon_self] at hu'; subst hu'
              exact (hmem_plug C₂ w s₀ τ₀ hm).imp id fun h2 => Or.inr (Or.inl ⟨u, v₀, hu, hrt ▸ h2⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨u, v', by simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hm⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨A, hA, e, he, hsub⟩))
      | absHole aid idx C =>
        rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf hupd with
          ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩
        · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
          have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
          rcases h with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A', hA', e', he', hsub⟩
          · exact Or.inr (Or.inl ⟨x, v', hx', hm⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hm⟩))
          · rcases List.mem_cons.mp (hpΩ₁.subset hA') with rfl | hrem
            · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
              rw [hset_eq] at he'; simp only [List.mem_append, List.mem_singleton] at he'
              rcases he' with (hl | rfl) | hr
              · exact Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl), hsub⟩))
              · rcases hsub with ⟨ℓ', v', heq, hm⟩ | ⟨ℓ', s', heq, _⟩; swap; · cases heq
                injection heq with rfl rfl; exact (hmem_plug C_in w s₀ τ₀ hm).imp id fun h2 => Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, _, List.mem_of_getElem? he₀, Or.inl ⟨ℓ, C_in.plug v_old, rfl, h2⟩⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_right _ hr, hsub⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨A', hpΩ.symm.subset (.tail _ hrem), e', he', hsub⟩))
        · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.loanShr ℓ (C_in.plug w))) hfa (huniq aid rfl)
          have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
          rcases h with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A', hA', e', he', hsub⟩
          · exact Or.inr (Or.inl ⟨x, v', hx', hm⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hm⟩))
          · rcases List.mem_cons.mp (hpΩ₁.subset hA') with rfl | hrem
            · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.loanShr ℓ (C_in.plug v_old)) (.loanShr ℓ (C_in.plug w)) he₀
              rw [hset_eq] at he'; simp only [List.mem_append, List.mem_singleton] at he'
              rcases he' with (hl | rfl) | hr
              · exact Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl), hsub⟩))
              · rcases hsub with ⟨ℓ', v', heq, _⟩ | ⟨ℓ', s', heq, hm⟩; · cases heq
                injection heq with rfl rfl; exact (hmem_plug C_in w s₀ τ₀ hm).imp id fun h2 => Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, _, List.mem_of_getElem? he₀, Or.inr ⟨ℓ, C_in.plug v_old, rfl, h2⟩⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_right _ hr, hsub⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨A', hpΩ.symm.subset (.tail _ hrem), e', he', hsub⟩))
    rcases hb_in s₀ τ₀ hs1 with hw | h0
    · exact Or.inl ⟨hw_mem s₀ τ₀ hw, hw⟩
    · refine Or.inr ⟨fun hm => hfresh s₀ hm (os_symStateContainsSymB_mem_allSyms ?_), hs1⟩
      rcases h0 with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩
      · exact Or.inl ⟨x, v, hx, os_containsSymB_of_symValContains hv⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, os_containsSymB_of_symValContains hv⟩)
      · refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
        rcases hsub with ⟨_, _, rfl, hv⟩ | ⟨_, _, rfl, hs⟩ <;> simp [AbsProjEntry.containsSymB, os_containsSymB_of_symValContains, *]
  have hstep : ∀ s₀ r τ₀, SymStateProjTyAt Ω' s₀ r τ₀ →
      (s₀ ∈ σs ∧ symValContainsSymBTy s₀ τ₀ w) ∨ (s₀ ∉ σs ∧ SymStateProjTyAt Ω₁ s₀ r τ₀) := fun s₀ r τ₀ hp => by
    rcases hp with ⟨A', hA', e', he', hm⟩ | ⟨hb, hreg⟩
    · obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'; obtain ⟨e₀, he₀, hmf⟩ := List.mem_flatMap.mp he'
      cases hp : pred e₀ with
      | true => simp [hp] at hmf; obtain ⟨σᵢ, tᵢ, Rᵢ, rfl, hmσ, hbw⟩ := hrep e₀ hp e' hmf
        rcases hm with ⟨rfl, _, rfl⟩; exact Or.inl ⟨hmσ, hbw⟩
      | false => simp [hp] at hmf; subst hmf
        exact Or.inr ⟨fun hms => hfresh s₀ hms ((mem_allSyms_iff_containsSym Ω s₀).mp (hnot_fresh_abs s₀ r τ₀ A₁ e' hA₁ he₀ hm)), Or.inl ⟨A₁, hA₁, e', he₀, hm⟩⟩
    · rcases hhas_b s₀ τ₀ hb with ⟨hm, hw⟩ | ⟨hns, hb1⟩; exact Or.inl ⟨hm, hw⟩; exact Or.inr ⟨hns, Or.inr ⟨hb1, hreg⟩⟩
  intro s₀ r τ₁ τ₂ h1 h2
  rcases hstep s₀ r τ₁ h1 with ⟨hm1, hw1⟩ | ⟨hns1, hp1⟩ <;> rcases hstep s₀ r τ₂ h2 with ⟨hm2, hw2⟩ | ⟨hns2, hp2⟩
  · rw [hw_fun s₀ τ₁ τ₂ hw1 hw2]
  · exact absurd hm1 hns2
  · exact absurd hm2 hns1
  · exact hproj₁ s₀ r τ₁ τ₂ hp1 hp2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_map_attach_eraseAllRegions_eq (xs : List SymTy) :
    (xs.attach.map fun ⟨e, _⟩ => e.eraseAllRegions) = xs.map SymTy.eraseAllRegions := by
  induction xs with | nil => rfl | cons x xs ih => simp [List.attach_cons, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_map_attach_eraseAllRegions_tr_eq (xs : List SymTraitRef) :
    (xs.attach.map fun ⟨e, _⟩ => e.eraseAllRegions) = xs.map SymTraitRef.eraseAllRegions := by
  induction xs with | nil => rfl | cons x xs ih => simp [List.attach_cons, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_eqUpToErasedRegions_symm {τ₁ τ₂ : SymTy} (h : τ₁.eqUpToErasedRegions τ₂ = true) :
    τ₂.eqUpToErasedRegions τ₁ = true :=
  (eqUpToErasedRegions_iff τ₂ τ₁).mpr ((eqUpToErasedRegions_iff τ₁ τ₂).mp h).symm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_eqUpToErasedRegions_box_right {t₁ i₂ : SymTy}
    (h : t₁.eqUpToErasedRegions (.box i₂) = true) :
    ∃ i₁, t₁ = .box i₁ ∧ i₁.eqUpToErasedRegions i₂ = true := by
  have heq := (eqUpToErasedRegions_iff t₁ (.box i₂)).mp h
  cases t₁ with
  | box i₁ => simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.box.injEq] at heq
              exact ⟨i₁, rfl, (eqUpToErasedRegions_iff i₁ i₂).mpr heq⟩
  | _ => simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_eqUpToErasedRegions_tuple_right {t₁ : SymTy} {ts₂ : List SymTy}
    (h : t₁.eqUpToErasedRegions (.tuple ts₂) = true) :
    ∃ ts₁, t₁ = .tuple ts₁ ∧ ts₁.length = ts₂.length ∧
      ∀ i (h1 : i < ts₁.length) (h2 : i < ts₂.length), ts₁[i].eqUpToErasedRegions ts₂[i] = true := by
  have heq := (eqUpToErasedRegions_iff t₁ (.tuple ts₂)).mp h
  cases t₁ with
  | tuple ts₁ =>
    simp only [SymTy.eraseAllRegions, SymTy.substRegion, eadt_map_attach_eraseAllRegions_eq, SymTy.tuple.injEq] at heq
    have hlen : ts₁.length = ts₂.length := by have := congrArg List.length heq; simpa using this
    refine ⟨ts₁, rfl, hlen, fun i h1 h2 => ?_⟩
    have gi := congrArg (·[i]?) heq
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] at gi
    exact (eqUpToErasedRegions_iff ts₁[i] ts₂[i]).mpr gi
  | _ => simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_eqUpToErasedRegions_adt_right {t₁ : SymTy} {id : TypeDeclId}
    {rs₂ : List RegionVar} {ts₂ : List SymTy} {cs : List Int} {trs₂ : List SymTraitRef}
    (h : t₁.eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true) :
    ∃ rs₁ ts₁ trs₁, t₁ = .adt id rs₁ ts₁ cs trs₁ ∧
      (SymTy.adt id rs₁ ts₁ cs trs₁).eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true := by
  have heq := (eqUpToErasedRegions_iff t₁ (.adt id rs₂ ts₂ cs trs₂)).mp h
  cases t₁ with
  | adt id₁ rs₁ ts₁ cs₁ trs₁ =>
    simp only [SymTy.eraseAllRegions, SymTy.substRegion, eadt_map_attach_eraseAllRegions_eq,
      eadt_map_attach_eraseAllRegions_tr_eq, SymTy.adt.injEq] at heq
    rcases heq with ⟨rfl, _, _, rfl, _⟩; exact ⟨rs₁, ts₁, trs₁, rfl, h⟩
  | _ => simp [SymTy.eraseAllRegions, SymTy.substRegion] at heq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_eqUpToErasedRegions_box_inv {innerTy τ₂ : SymTy}
    (h : (SymTy.box innerTy).eqUpToErasedRegions τ₂ = true) :
    ∃ innerTy₂, τ₂ = .box innerTy₂ ∧ innerTy.eqUpToErasedRegions innerTy₂ = true :=
  eadt_eqUpToErasedRegions_box_right (eadt_eqUpToErasedRegions_symm h)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_eqUpToErasedRegions_tuple_inv {elemTys : List SymTy} {τ₂ : SymTy}
    (h : (SymTy.tuple elemTys).eqUpToErasedRegions τ₂ = true) :
    ∃ elemTys₂, τ₂ = .tuple elemTys₂ ∧ elemTys.length = elemTys₂.length ∧
      ∀ i (h1 : i < elemTys.length) (h2 : i < elemTys₂.length), elemTys[i].eqUpToErasedRegions elemTys₂[i] = true := by
  obtain ⟨elemTys₂, rfl, hlen, hpt⟩ := eadt_eqUpToErasedRegions_tuple_right (eadt_eqUpToErasedRegions_symm h)
  exact ⟨elemTys₂, rfl, hlen.symm, fun i h1 h2 => eadt_eqUpToErasedRegions_symm (hpt i h2 h1)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_eqUpToErasedRegions_adt_inv {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
    {cs : List Int} {trs : List SymTraitRef} {τ₂ : SymTy}
    (h : (SymTy.adt id rs ts cs trs).eqUpToErasedRegions τ₂ = true) :
    ∃ rs₂ ts₂ trs₂, τ₂ = .adt id rs₂ ts₂ cs trs₂ ∧
      (SymTy.adt id rs ts cs trs).eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true := by
  obtain ⟨rs₂, ts₂, trs₂, rfl, _⟩ := eadt_eqUpToErasedRegions_adt_right (eadt_eqUpToErasedRegions_symm h)
  exact ⟨rs₂, ts₂, trs₂, rfl, h⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_heq_prod_mk {α₁ α₂ β₁ β₂ : Type} {x₁ : α₁} {x₂ : α₂} {y₁ : β₁} {y₂ : β₂}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (hx : HEq x₂ x₁) (hy : HEq y₂ y₁) :
    HEq (x₂, y₂) (x₁, y₁) := by
  subst hα hβ; cases hx; cases hy; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_map_carrier_eq_of_pointwise {ctx : PolyTyCtx Eff krate fd} :
    ∀ {τs₁ τs₂ : List SymTy}, τs₁.length = τs₂.length →
      (∀ i (h1 : i < τs₁.length) (h2 : i < τs₂.length), ctx.carrier τs₁[i] = ctx.carrier τs₂[i]) →
      τs₁.map ctx.carrier = τs₂.map ctx.carrier
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, hlen, hpt => by
    simp only [List.map_cons]
    exact congrArg₂ (· :: ·) (hpt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      (eadt_map_carrier_eq_of_pointwise (Nat.succ.inj hlen) fun i h1 h2 => hpt (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by cases h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_evalSymValTuple_heq_erased {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals : SymValEnv ctx} :
    ∀ {σs : List SymId} {τs₁ τs₂ : List SymTy} {tup₁ : rightProdType (τs₁.map ctx.carrier)},
      σs.length = τs₁.length → τs₁.length = τs₂.length →
      EnvBindsRightProd vals σs τs₁ tup₁ →
      (∀ i (h1 : i < τs₁.length) (h2 : i < τs₂.length),
        τs₁[i].eqUpToErasedRegions τs₂[i] = true ∧ ctx.carrier τs₁[i] = ctx.carrier τs₂[i]) →
      ∃ tup₂ : rightProdType (τs₂.map ctx.carrier),
        HEq tup₂ tup₁ ∧
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω vals
          ((σs.zip τs₁).map fun (σ', ty) => SymVal.mkSym σ' ty) τs₂ tup₂
  | [], [], [], (), _, _, _, _ => ⟨(), HEq.rfl, .nil⟩
  | [σ], [ty₁], [ty₂], a₁, _, _, hbind, hpt => by
    obtain ⟨heqTy, hcar⟩ := hpt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hget : vals σ ty₁ = some a₁ := hbind
    refine ⟨cast hcar a₁, cast_heq hcar a₁, ?_⟩
    simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
    cases hb : ty₁.hasBorrows with
    | false => simp only [SymVal.mkSym, hb, Bool.false_eq_true, ↓reduceIte]; exact .single (.sym hget heqTy hcar)
    | true => simp only [SymVal.mkSym, hb, ↓reduceIte]; exact .single (.symB hget heqTy hcar)
  | σ₁ :: σ₂ :: σs, ty₁ :: ty₁' :: τs₁, ty₂ :: ty₂' :: τs₂, (a₁, tl₁), hlen1, hlen2, hbind, hpt => by
    obtain ⟨heqTy₁, hcar₁⟩ := hpt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hget₁ : vals σ₁ ty₁ = some a₁ := hbind.1
    obtain ⟨tl₂, hheq_tl, htl_ev⟩ := eadt_evalSymValTuple_heq_erased
      (σs := σ₂ :: σs) (τs₁ := ty₁' :: τs₁) (τs₂ := ty₂' :: τs₂) (tup₁ := tl₁)
      (Nat.succ.inj hlen1) (Nat.succ.inj hlen2) hbind.2 fun i h1 h2 => hpt (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
    have hmap_tl : (ty₁' :: τs₁).map ctx.carrier = (ty₂' :: τs₂).map ctx.carrier :=
      eadt_map_carrier_eq_of_pointwise (Nat.succ.inj hlen2) fun i h1 h2 => (hpt (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)).2
    refine ⟨(cast hcar₁ a₁, tl₂), eadt_heq_prod_mk hcar₁ (congrArg rightProdType hmap_tl) (cast_heq hcar₁ a₁) hheq_tl, ?_⟩
    simp only [List.zip_cons_cons, List.map_cons]
    cases hb : ty₁.hasBorrows with
    | false => simp only [SymVal.mkSym, hb, Bool.false_eq_true, ↓reduceIte]; exact .cons (.sym hget₁ heqTy₁ hcar₁) htl_ev
    | true => simp only [SymVal.mkSym, hb, ↓reduceIte]; exact .cons (.symB hget₁ heqTy₁ hcar₁) htl_ev
  | _, _, _, _, hlen1, hlen2, _, _ => by
    exfalso; cases ‹List SymId› <;> cases ‹List SymTy› <;> cases ‹List SymTy› <;> simp at hlen1 hlen2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem evalSymVal_symOrSymB_box_hole {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {vals₁ vals₂ : SymValEnv ctx}
    {σ σ' : SymId} {innerTy : SymTy} {v_old : SymVal}
    (hv_old : v_old = .sym σ (.box innerTy) ∨ v_old = .symB σ (.box innerTy))
    {a_box : ctx.carrier (.box innerTy)}
    (hget_old : vals₁ σ (.box innerTy) = some a_box)
    (hget_new : vals₂ σ' innerTy = some (cast (ctx.carrier_box innerTy) a_box)) :
    ∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals₁ v_old τ_sub a_sub →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' vals₂ (.box (SymVal.mkSym σ' innerTy)) τ_sub a_sub := by
  intro τ_sub; induction τ_sub with
  | pattern base pat ih =>
    intro a_sub hev; cases hev with
    | sym _ h2 _ | symB _ h2 _ =>
      have := (eqUpToErasedRegions_iff (.box innerTy) (.pattern base pat)).mp h2
      simp [SymTy.eraseAllRegions, SymTy.substRegion] at this
    | pattern hb he => exact .pattern (ih _ hb) he
  | _ =>
    intro a_sub hev
    have hcases : ∃ (heqTy : (SymTy.box innerTy).eqUpToErasedRegions _ = true)
        (heq : ctx.carrier (.box innerTy) = ctx.carrier _), a_sub = cast heq a_box := by
      rcases hv_old with rfl | rfl <;> cases hev with
      | sym h1 h2 h3 | symB h1 h2 h3 => rw [hget_old] at h1; injection h1 with rfl; exact ⟨h2, h3, rfl⟩
    obtain ⟨heqTy, heq, rfl⟩ := hcases
    obtain ⟨innerTy₂, rfl, heq_in⟩ := eadt_eqUpToErasedRegions_box_inv heqTy
    have hcar_in : ctx.carrier innerTy = ctx.carrier innerTy₂ := by rw [← ctx.carrier_box innerTy, ← ctx.carrier_box innerTy₂]; exact heq
    have hev_in : EvalSymVal krate opaqueAdts ctx sglobSig Ω' vals₂ (SymVal.mkSym σ' innerTy) innerTy₂
        (cast hcar_in (cast (ctx.carrier_box innerTy) a_box)) := by
      cases hb : innerTy.hasBorrows with
      | false => simp only [SymVal.mkSym, hb, Bool.false_eq_true, ↓reduceIte]; exact .sym hget_new heq_in hcar_in
      | true => simp only [SymVal.mkSym, hb, ↓reduceIte]; exact .symB hget_new heq_in hcar_in
    have hcast_eq : cast (ctx.carrier_box innerTy₂).symm (cast hcar_in (cast (ctx.carrier_box innerTy) a_box)) = cast heq a_box := by
      apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
    rw [← hcast_eq]; exact .box hev_in

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem evalSymVal_symOrSymB_tuple_hole {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {vals₁ vals₂ : SymValEnv ctx}
    {σ : SymId} {elemTys : List SymTy} {σs : List SymId} {v_old : SymVal}
    (hv_old : v_old = .sym σ (.tuple elemTys) ∨ v_old = .symB σ (.tuple elemTys))
    (hlen : σs.length = elemTys.length)
    {a_tup : ctx.carrier (.tuple elemTys)}
    (hget_old : vals₁ σ (.tuple elemTys) = some a_tup)
    (hbind : EnvBindsRightProd vals₂ σs elemTys (cast (ctx.carrier_tuple elemTys) a_tup)) :
    ∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals₁ v_old τ_sub a_sub →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' vals₂
        (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) τ_sub a_sub := by
  intro τ_sub; induction τ_sub with
  | pattern base pat ih =>
    intro a_sub hev; cases hev with
    | sym _ h2 _ | symB _ h2 _ =>
      have := (eqUpToErasedRegions_iff (.tuple elemTys) (.pattern base pat)).mp h2
      simp [SymTy.eraseAllRegions, SymTy.substRegion] at this
    | pattern hb he => exact .pattern (ih _ hb) he
  | _ =>
    intro a_sub hev
    have hcases : ∃ (heqTy : (SymTy.tuple elemTys).eqUpToErasedRegions _ = true)
        (heq : ctx.carrier (.tuple elemTys) = ctx.carrier _), a_sub = cast heq a_tup := by
      rcases hv_old with rfl | rfl <;> cases hev with
      | sym h1 h2 h3 | symB h1 h2 h3 => rw [hget_old] at h1; injection h1 with rfl; exact ⟨h2, h3, rfl⟩
    obtain ⟨heqTy, heq, rfl⟩ := hcases
    obtain ⟨elemTys₂, rfl, hlen2, hpt⟩ := eadt_eqUpToErasedRegions_tuple_inv heqTy
    obtain ⟨tup₂, hheq_tup, hev_tup⟩ := eadt_evalSymValTuple_heq_erased hlen hlen2 hbind fun i h1 h2 =>
      ⟨hpt i h1 h2, ctx.carrier_eq_of_eqUpToErasedRegions (hpt i h1 h2)⟩
    have hcast_eq : cast heq a_tup = cast (ctx.carrier_tuple elemTys₂).symm tup₂ := by
      apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (hheq_tup.symm.trans (cast_heq _ _).symm))
    exact .tuple hev_tup (ctx.carrier_tuple elemTys₂) hcast_eq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem evalSymVal_symOrSymB_adt_hole {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {vals₁ vals₂ : SymValEnv ctx}
    (hadt_erase : AdtCodecEraseCoh krate opaqueAdts ctx)
    {σ : SymId} {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {var? : Option (VariantId × Int)} {fieldTys : List SymTy} {σs : List SymId} {v_old : SymVal}
    (hv_old : v_old = .sym σ (.adt id rs ts cs trs) ∨ v_old = .symB σ (.adt id rs ts cs trs))
    (hadt : structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel = some (var?, fieldTys))
    (hlen : σs.length = fieldTys.length)
    {a_adt : ctx.carrier (.adt id rs ts cs trs)}
    (hget_old : vals₁ σ (.adt id rs ts cs trs) = some a_adt)
    {tup : rightProdType (fieldTys.map ctx.carrier)}
    (hunp : match var? with
      | none => ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt = some tup
      | some (vid, disc) => ∃ disc', ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt = some (vid, disc', ⟨fieldTys, tup⟩))
    (hbind : EnvBindsRightProd vals₂ σs fieldTys tup) :
    let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty
    let w := match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs
    ∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals₁ v_old τ_sub a_sub →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' vals₂ w τ_sub a_sub := by
  intro fs w τ_sub; induction τ_sub with
  | pattern base pat ih =>
    intro a_sub hev; cases hev with
    | sym _ h2 _ | symB _ h2 _ =>
      have := (eqUpToErasedRegions_iff (.adt id rs ts cs trs) (.pattern base pat)).mp h2
      simp [SymTy.eraseAllRegions, SymTy.substRegion] at this
    | pattern hb he => exact .pattern (ih _ hb) he
  | _ =>
    intro a_sub hev
    have hcases : ∃ (heqTy : (SymTy.adt id rs ts cs trs).eqUpToErasedRegions _ = true)
        (heq : ctx.carrier (.adt id rs ts cs trs) = ctx.carrier _), a_sub = cast heq a_adt := by
      rcases hv_old with rfl | rfl <;> cases hev with
      | sym h1 h2 h3 | symB h1 h2 h3 => rw [hget_old] at h1; injection h1 with rfl; exact ⟨h2, h3, rfl⟩
    obtain ⟨heqTy, heq, rfl⟩ := hcases
    obtain ⟨rs₂, ts₂, trs₂, rfl, heq_adt⟩ := eadt_eqUpToErasedRegions_adt_inv heqTy
    cases hvr : var? with
    | none =>
      have hadt0 := hvr ▸ hadt
      have hunp0 : ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt = some tup := by simpa [hvr] using hunp
      obtain ⟨fieldTys₂, hadt₂, hlen2, hpt⟩ := expandAdt_struct_fields_erase ctx id rs ts cs trs rs₂ ts₂ trs₂ fieldTys heq_adt hadt0
      obtain ⟨tup₂, hheq_tup, hev_tup⟩ := eadt_evalSymValTuple_heq_erased hlen hlen2 hbind hpt
      have hpack := hadt_erase.packStruct_erase id rs ts cs trs rs₂ ts₂ trs₂ fieldTys fieldTys₂ tup a_adt heq_adt hadt0 hadt₂ hunp0 heq tup₂ hheq_tup
      simpa [w, hvr] using EvalSymVal.structAdt hadt₂ hev_tup hpack
    | some p =>
      rcases p with ⟨vid, disc⟩
      have hadt0 := hvr ▸ hadt
      obtain ⟨vd, hvd⟩ := sb_structAdtFields?_enum hadt0
      obtain ⟨disc', hunp0⟩ := by simpa [hvr] using hunp
      obtain ⟨fieldTys₂, hvd₂, hlen2, hpt⟩ := expandAdt_enum_fields_erase ctx id rs ts cs trs rs₂ ts₂ trs₂ vid disc vd fieldTys heq_adt hvd
      obtain ⟨tup₂, hheq_tup, hev_tup⟩ := eadt_evalSymValTuple_heq_erased hlen hlen2 hbind hpt
      have hpack := hadt_erase.packVariant_erase id rs ts cs trs rs₂ ts₂ trs₂ vid disc' fieldTys fieldTys₂ tup a_adt heq_adt hunp0 heq tup₂ hheq_tup
      simpa [w, hvr] using EvalSymVal.enumAdt hvd₂ hev_tup hpack

private theorem eadt_symBindingCoherent_congr {ctx : PolyTyCtx Eff krate fd}
    {env : HiTypeEnv T GF Eff pc} {bridge : HiCarrierBridge env ctx}
    {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc} {vals₁ vals₂ : SymValEnv ctx} {s : SymId} {τ₀ : SymTy}
    (hΓ : Γ₂.get? s = Γ₁.get? s) (hv : ∀ τ, vals₂ s τ = vals₁ s τ)
    (h : SymBindingCoherent env ctx bridge Γ₁ vals₁ s τ₀) :
    SymBindingCoherent env ctx bridge Γ₂ vals₂ s τ₀ := by
  have hbg : ∀ {H : HiTyRel T GF Eff pc} {a : H.HiTy}, Γ₁.Binds s H a → Γ₂.Binds s H a :=
    fun ⟨b, hg, hH, rfl⟩ => ⟨b, hΓ.trans hg, hH, rfl⟩
  rcases h with ⟨H, hr, ah, al, hb, h1, hrel⟩ | ⟨el, len, H, hr, ah, asl, aar, rfl, hb, hsl, harr, hl, hc, hrel⟩
  · exact Or.inl ⟨H, hr, ah, al, hbg hb, (hv τ₀).trans h1, hrel⟩
  · exact Or.inr ⟨el, len, H, hr, ah, asl, aar, rfl, hbg hb, (hv (.slice el)).trans hsl, (hv (.array el len)).trans harr, hl, hc, hrel⟩

private theorem eadt_ownSymBInnerList_replicate_none (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (fs : List SymVal) (τs : List SymTy), fs.length = τs.length →
      iprop(emp) ⊢@{IProp GF} OwnSymBInnerList env L Γ Γ_symB S γt (List.replicate τs.length .none) fs τs
  | [], [], _ => (OwnSymBInnerList_nil_iff env L Γ Γ_symB S γt).2
  | f :: fs, t :: ts, hl => by
    simp only [List.length_cons, List.replicate_succ]
    refine (OwnSymBInnerList_cons_iff env L Γ Γ_symB S γt .none (List.replicate ts.length .none) f fs t ts).2.comp ?_
    iintro Hemp; isplitl []
    · iapply (OwnSymBInner_none_iff env L Γ Γ_symB S γt f t).2; iexact Hemp
    · iapply eadt_ownSymBInnerList_replicate_none (fs := fs) (τs := ts) (Nat.succ.inj hl); iexact Hemp
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem eadt_ownSymBInnerList_congr_ctx (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc} (γt : LLBCThreadId) :
    ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
      (∀ s ∈ ss, ∀ ℓ, s.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
      (∀ s ∈ ss, ∀ σ, s.containsPlainSym σ = true → Γ₁.get? σ = Γ₂.get? σ) →
      (∀ s ∈ ss, ∀ ℓ, (s.containsLoanShr ℓ = true ∨ s.containsBorrowShrRes ℓ = true) → S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) →
      OwnSymBInnerList env L₁ Γ₁ Γ_symB₁ S₁ γt ss fs τs ⊣⊢@{IProp GF} OwnSymBInnerList env L₂ Γ₂ Γ_symB₂ S₂ γt ss fs τs
  | [], [], [], _, _, _ =>
    (OwnSymBInnerList_nil_iff env L₁ Γ₁ Γ_symB₁ S₁ γt).trans (OwnSymBInnerList_nil_iff env L₂ Γ₂ Γ_symB₂ S₂ γt).symm
  | s :: ss, f :: fs, t :: ts, hL, hΓ, hS =>
    (OwnSymBInnerList_cons_iff env L₁ Γ₁ Γ_symB₁ S₁ γt s ss f fs t ts).trans
      (.trans (BI.sep_congr (OwnSymBInner_congr_ctx env γt s f t (hL s (.head _)) (hΓ s (.head _)) (hS s (.head _)))
          (eadt_ownSymBInnerList_congr_ctx env γt ss fs ts (fun g hg => hL g (.tail _ hg)) (fun g hg => hΓ g (.tail _ hg)) (fun g hg => hS g (.tail _ hg))))
        (OwnSymBInnerList_cons_iff env L₂ Γ₂ Γ_symB₂ S₂ γt s ss f fs t ts).symm)
  | [], _ :: _, _, _, _, _ | [], [], _ :: _, _, _, _ | _ :: _, [], _, _, _, _ | _ :: _, _ :: _, [], _, _, _ => by
    unfold OwnSymBInnerList; rw [ownSymBInnerListCore.eq_def, ownSymBInnerListCore.eq_def]; exact .rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_symBInnerCoherentList_replicate_none {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals : SymValEnv ctx} :
    ∀ (fs : List SymVal) (τs : List SymTy), fs.length = τs.length →
      SymBInnerCoherentList opaqueAdts ctx sglobSig Ω vals (List.replicate τs.length .none) fs τs
  | [], [], _ => by simp [SymBInnerCoherentList]
  | _ :: fs, _ :: ts, h => by
    simp only [List.length_cons, List.replicate_succ, SymBInnerCoherentList.eq_def, SymBInnerCoherent.eq_def]
    exact ⟨trivial, eadt_symBInnerCoherentList_replicate_none fs ts (Nat.succ.inj h)⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_symBInnerCoherentList_getElem {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals : SymValEnv ctx} :
    ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy) (i : Nat)
      (h1 : i < ss.length) (h2 : i < fs.length) (h3 : i < τs.length),
      SymBInnerCoherentList opaqueAdts ctx sglobSig Ω vals ss fs τs →
      SymBInnerCoherent opaqueAdts ctx sglobSig Ω vals ss[i] fs[i] τs[i]
  | _ :: _, _ :: _, _ :: _, 0, _, _, _, ⟨h, _⟩ => h
  | _ :: ss, _ :: fs, _ :: ts, i + 1, h1, h2, h3, ⟨_, ht⟩ =>
    eadt_symBInnerCoherentList_getElem ss fs ts i (Nat.lt_of_succ_lt h1) (Nat.lt_of_succ_lt h2) (Nat.lt_of_succ_lt h3) ht

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_symBInnerSnap_containsPlainSym_fields_mem {s₀ : SymBInnerSnap} {ss : List SymBInnerSnap}
    {σ : SymId} (hm : s₀ ∈ ss) (h : (SymBInnerSnap.fields ss).containsPlainSym σ = false) :
    s₀.containsPlainSym σ = false := by
  rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_false] at h
  exact Bool.eq_false_iff.mpr fun ht => h ⟨s₀, hm⟩ (List.mem_attach _ _) ht

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_symBInnerSnap_containsBorrowShrRes_fields_mem {s₀ : SymBInnerSnap} {ss : List SymBInnerSnap}
    {ℓ : LLBC.Loan} (hm : s₀ ∈ ss) (h : s₀.containsBorrowShrRes ℓ = true) :
    (SymBInnerSnap.fields ss).containsBorrowShrRes ℓ = true := by
  rw [SymBInnerSnap.containsBorrowShrRes.eq_def, List.any_eq_true]
  exact ⟨⟨s₀, hm⟩, List.mem_attach _ _, h⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_symB_list_inner_rel {e0 : SymBValEntry} {subTys : List SymTy} {σs : List SymId}
    (hinn : e0.inner = .none ∨ ∃ ss_in : List SymBInnerSnap, e0.inner = .fields ss_in ∧ ss_in.length = subTys.length ∧
      ∀ p ∈ ss_in.zip subTys, p.2.hasBorrows = false → p.1.isAllNone = true)
    (hfr : ∀ s ∈ σs, e0.inner.containsPlainSym s = false) :
    let ss_in := match e0.inner with | .fields ss => ss | _ => List.replicate subTys.length .none
    ((e0.inner = .none ∧ ss_in = List.replicate subTys.length .none) ∨ (e0.inner = .fields ss_in ∧ ss_in.length = subTys.length)) ∧
    (∀ p ∈ ss_in.zip subTys, p.2.hasBorrows = false → p.1.isAllNone = true) ∧
    (∀ s₀ ∈ ss_in, ∀ s ∈ σs, s₀.containsPlainSym s = false) := by
  intro ss_in; rcases hinn with hnone | ⟨ss, hfs, hlen_ss, hnb⟩
  · simp only [ss_in, hnone]; exact ⟨Or.inl ⟨rfl, rfl⟩,
      fun p hp _ => by have hnone' : p.1 = .none := (List.mem_replicate.mp (List.of_mem_zip hp).1).2; simp [hnone', SymBInnerSnap.isAllNone],
      fun s₀ hs₀ s _ => by simp only [List.mem_replicate] at hs₀; rw [hs₀.2]; rfl⟩
  · simp only [ss_in, hfs]; exact ⟨Or.inr ⟨rfl, hlen_ss⟩, hnb, fun s₀ hs₀ s hm => eadt_symBInnerSnap_containsPlainSym_fields_mem hs₀ (hfs ▸ hfr s hm)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_mem_zip_of_getElem? {α β : Type _} {xs : List α} {ys : List β} {i : Nat} {a : α} {b : β}
    (hx : xs[i]? = some a) (hy : ys[i]? = some b) : (a, b) ∈ xs.zip ys := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons x xs ih => cases ys with | nil => simp at hy | cons y ys => cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy; subst hx hy; exact .head _
    | succ j => exact .tail _ (ih hx hy)

private theorem eadt_sym_ownValLoanFrac_normalize {sc : CharonStateCtx T GF Eff pc krate fd}
    {L : LLBC.Loan → LLBC.Loan} {Γ_in Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {F_h : BorShrFracMap}
    {σ : SymId} {τ_old τ_h : SymTy} {v_sub : LLBCVal} {H_old : HiTyRel T GF Eff pc} {a_hi : H_old.HiTy}
    (hres_old : sc.env.resolve? τ_old = some H_old) (hb : Γ.Binds σ H_old a_hi)
    (hΓ_in : ∀ s, (SymVal.sym σ τ_old).containsSym s = true → Γ_in.get? s = Γ.get? s) :
    OwnValLoanFrac sc.env L Γ_in Γ_symB S γt F_h (.sym σ τ_old) τ_h v_sub ⊢@{IProp GF}
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F_h (.sym σ τ_old) τ_old v_sub := by
  iintro H
  have hcongr : OwnValLoanFrac sc.env L Γ_in Γ_symB S γt F_h (.sym σ τ_old) τ_h v_sub ⊢@{IProp GF}
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F_h (.sym σ τ_old) τ_h v_sub := by
    iapply (OwnValLoanFrac_congr_ctx sc.env γt (fun _ _ => rfl) (fun s hs => hΓ_in s hs)
      (fun _ _ => rfl) (fun _ _ h => by cases h) (fun _ _ => rfl) (fun _ _ => rfl)).1
  ihave H1 := hcongr $$ H
  unfold OwnValLoanFrac at H1 ⊢; rw [ownValLoanFracCore.eq_def] at H1; rw [ownValLoanFracCore.eq_def, hres_old]
  dsimp only at H1 ⊢
  cases hrt : sc.env.resolve? τ_h with
  | none => rw [hrt] at H1; icases H1 with %hf; cases hf
  | some H_τh =>
    rw [hrt] at H1; icases H1 with ⟨%a', %hb', Hown⟩
    rcases hb with ⟨b₀, hg0, hH0, rfl⟩
    rcases hb' with ⟨b₁, hg1, hH1, rfl⟩
    rw [hg0] at hg1; cases hg1; cases hH0; cases hH1
    iexists a'; isplitr; · { ipureintro; exact ⟨b₀, hg0, rfl, rfl⟩ }; iexact Hown

private theorem expandSymB_step1_inShr {sc : CharonStateCtx T GF Eff pc krate fd} (hbcoh : ExpandSymBEnvCoherent sc)
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω_eval : SymState} {env_exec : SymExecEnv sc.ctx} {vals_symB₀ : SymValEnv sc.ctx}
    {extShr₀ : Std.ExtTreeMap LLBC.Loan SymTy compare}
    {Γ₀ : SymValTypedEnv T GF Eff pc} {Γ_symB₀ : SymBValEnv}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω Γ₀ Γ_symB₀ S L env_exec vals_symB₀ extShr₀)
    (allσs : List SymId) (F_orig F' : BorShrFracMap) (σ : SymId) (ty ty₂ : SymTy) (f : SymVal) (s_in : SymBInnerSnap)
    (v : LLBCVal) (a : sc.ctx.carrier ty)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (hpres_o : ∀ s ∉ allσs, Γ.get? s = Γ₀.get? s ∧ Γ_symB.get? s = Γ_symB₀.get? s)
    (hmσ : σ ∈ allσs) (hnb : Γ_symB.get? σ = none) (hnsb : f.hasNoSymB = true) (hnl : f.hasLoans = false) (hcm : f.canMove = true)
    (hfr : ∀ s ∈ allσs, f.containsSym s = false)
    (hBind_f : ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ f → SymBindingCoherent sc.env sc.ctx sc.bridge Γ₀ vals_symB₀ σ₀ τ₀)
    (hpl : ty.hasBorrows = false → f.isPlain = true ∧ boxDerefPtrPlacesInVal f = [] ∧ (sc.env.resolve? ty).isSome = true)
    (heq_ty : ty₂.eqUpToErasedRegions ty = true)
    (hev : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_eval vals_symB₀ f ty a) :
    OwnValLoanFrac sc.env L Γ Γ_symB S γt F_orig f ty₂ v ∗
    OwnSymBInner sc.env L Γ Γ_symB S γt s_in f ty ⊢@{IProp GF}
      ∃ (Γ₁ : SymValTypedEnv T GF Eff pc) (Γ_symB₁ : SymBValEnv),
        ⌜(∀ s, s ≠ σ → Γ₁.get? s = Γ.get? s ∧ Γ_symB₁.get? s = Γ_symB.get? s) ∧
         (ty.hasBorrows = true → Γ₁ = Γ ∧ ∃ e₀, Γ_symB₁.get? σ = some e₀ ∧ e₀.valSym = f ∧ e₀.origTy = ty ∧ e₀.fracMap = F_orig ∧ e₀.inner = s_in) ∧
         (ty.hasBorrows = false → Γ_symB₁ = Γ_symB ∧ ∃ H hres a_hi, Γ₁.Binds σ H a_hi ∧ sc.bridge.rel ty H hres a a_hi)⌝ ∗
        OwnValLoanFrac sc.env L Γ₁ Γ_symB₁ S γt F' (SymVal.mkSym σ ty) ty₂ v := by
  cases hb : ty.hasBorrows with
  | true =>
    let e₀ : SymBValEntry := ⟨f, ty, F_orig, hnsb, hnl, hcm, s_in⟩
    let Γ_symB₁ := Γ_symB.insert σ e₀
    iintro ⟨H, Hin⟩; iexists Γ, Γ_symB₁; isplitr; · ipureintro; exact ⟨fun s hne => ⟨rfl, SymBValEnv.get?_insert_ne Γ_symB hne e₀⟩,
      fun _ => ⟨rfl, e₀, SymBValEnv.get?_insert_self Γ_symB σ e₀, rfl, rfl, rfl, rfl⟩, fun h => by cases h⟩
    simp only [SymVal.mkSym, hb, ↓reduceIte]
    iapply (OwnValLoanFrac_symB_of_get?_iff sc.env L Γ Γ_symB₁ S γt F' σ ty ty₂ v (SymBValEnv.get?_insert_self Γ_symB σ e₀)).mpr
    dsimp only [e₀]; isplitl [H]
    · iapply (OwnValLoanFrac_symBEnv_insert_fresh sc.env L Γ Γ_symB S γt F_orig f ty₂ v e₀ (sb_hasNoSymB_imp_containsSymB_false hnsb σ)).2; iexact H
    · iapply (OwnSymBInner_congr_ctx sc.env γt s_in f ty (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).1; iexact Hin
  | false =>
    obtain ⟨hp1, hp2, hp_res⟩ := hpl hb
    obtain ⟨H, hres⟩ := Option.isSome_iff_exists.mp hp_res
    iintro ⟨H0, _⟩
    have H0' : OwnValLoanFrac sc.env L Γ₀ Γ_symB₀ S γt F_orig f ty₂ v := by
      iapply (OwnValLoanFrac_congr_ctx sc.env γt (fun _ _ => rfl)
        (fun s hs => (hpres_o s fun hm => by rw [hfr s hm] at hs; cases hs).1)
        (fun s hs => (hpres_o s fun hm => by rw [hfr s hm] at hs; cases (val_containsSym_of_containsSymB f hs)).2)
        (fun s _ hs => by rw [sb_hasNoSymB_imp_containsSymB_false hnsb s] at hs; cases hs)
        (fun _ _ => rfl) (fun _ _ => rfl)).1; iexact H0
    icases (ownValLoanFrac_plain_evalSymVal_to_hiOwnRel_of_coh hbcoh hcoh hBind_f hres hev hp1 hp2
      (eqUpToErasedRegions_stripPatterns_cong heq_ty.symm)) $$ H0' with ⟨%a_hi, %hrel, Hown⟩
    let Γ₁ := Γ.insert σ H a_hi; iexists Γ₁, Γ_symB; isplitr
    · ipureintro; exact ⟨fun s hne => ⟨SymValTypedEnv.get?_insert_ne Γ hne H a_hi, rfl⟩, fun h => by cases h,
        fun _ => ⟨rfl, H, hres, a_hi, SymValTypedEnv.binds_insert_self Γ σ H a_hi, hrel⟩⟩
    · simp only [SymVal.mkSym, hb, Bool.false_eq_true, ↓reduceIte]
      have hres_₂ : sc.env.resolve? ty₂ = some H := (hbcoh.hEraseRes heq_ty).trans hres
      iapply (OwnValLoanFrac_sym_iff sc.env L Γ₁ Γ_symB S γt F' σ ty ty₂ v a_hi hres_₂ (SymValTypedEnv.binds_insert_self Γ σ H a_hi)).mpr
      iexact Hown

private theorem insertMkSymListBridge_inShr {sc : CharonStateCtx T GF Eff pc krate fd} (hbcoh : ExpandSymBEnvCoherent sc)
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω_eval : SymState} {env_exec : SymExecEnv sc.ctx} {vals_symB₀ : SymValEnv sc.ctx}
    {extShr₀ : Std.ExtTreeMap LLBC.Loan SymTy compare}
    {F' : BorShrFracMap}
    {Γ₀ : SymValTypedEnv T GF Eff pc} {Γ_symB₀ : SymBValEnv}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω Γ₀ Γ_symB₀ S L env_exec vals_symB₀ extShr₀)
    (F_orig : BorShrFracMap) (allσs : List SymId) :
    ∀ (k : Nat) (σs : List SymId) (tys tys₂ : List SymTy) (fs : List SymVal) (ss_in : List SymBInnerSnap) (vs : List LLBCVal)
      (tup : rightProdType (tys.map sc.ctx.carrier))
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (Γ_l1 : SymValEnv sc.ctx),
      σs.Nodup → σs.length = tys.length → fs.length = tys.length → ss_in.length = tys.length → tys₂.length = tys.length → vs.length = fs.length →
      (∀ i (h1 : i < tys₂.length) (h2 : i < tys.length), tys₂[i].eqUpToErasedRegions tys[i] = true) →
      (∀ s ∈ σs, s ∈ allσs) → (∀ s ∉ allσs, Γ.get? s = Γ₀.get? s ∧ Γ_symB.get? s = Γ_symB₀.get? s) →
      (∀ s ∈ σs, Γ_symB.get? s = none) →
      (∀ f ∈ fs, f.hasNoSymB = true ∧ f.hasLoans = false ∧ f.canMove = true) →
      (∀ f ∈ fs, ∀ s ∈ allσs, f.containsSym s = false) →
      (∀ s₀ ∈ ss_in, ∀ s ∈ allσs, s₀.containsPlainSym s = false) →
      (∀ f ∈ fs, ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ f → SymBindingCoherent sc.env sc.ctx sc.bridge Γ₀ vals_symB₀ σ₀ τ₀) →
      (∀ p ∈ fs.zip tys, p.2.hasBorrows = false → p.1.isPlain = true ∧ boxDerefPtrPlacesInVal p.1 = [] ∧
        (sc.env.resolve? p.2).isSome = true) →
      EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_eval vals_symB₀ fs tys tup →
      OwnValLoanFracList sc.env L Γ Γ_symB S γt F_orig k fs tys₂ vs ∗
      OwnSymBInnerList sc.env L Γ Γ_symB S γt ss_in fs tys ⊢@{IProp GF}
        ∃ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (Γ_l1' : SymValEnv sc.ctx),
          ⌜bindSymsRightProd? sc.ctx σs tys tup Γ_l1 = some Γ_l1' ∧
           (∀ s τ, s ∉ σs → Γ'.get? s = Γ.get? s ∧ Γ_symB'.get? s = Γ_symB.get? s ∧ Γ_l1' s τ = Γ_l1 s τ) ∧
           (∀ i σᵢ tyᵢ fᵢ sᵢ, σs[i]? = some σᵢ → tys[i]? = some tyᵢ → fs[i]? = some fᵢ → ss_in[i]? = some sᵢ →
             (tyᵢ.hasBorrows = true → ∃ eᵢ, Γ_symB'.get? σᵢ = some eᵢ ∧ eᵢ.valSym = fᵢ ∧ eᵢ.origTy = tyᵢ ∧
               eᵢ.fracMap = F_orig.atIdx (k + i) ∧ eᵢ.inner = sᵢ ∧ ∃ aᵢ_l1, Γ_l1' σᵢ tyᵢ = some aᵢ_l1) ∧
             (tyᵢ.hasBorrows = false → Γ_symB'.get? σᵢ = none ∧
               ∃ Hᵢ hresᵢ aᵢ aᵢ_l1, Γ'.Binds σᵢ Hᵢ aᵢ ∧ Γ_l1' σᵢ tyᵢ = some aᵢ_l1 ∧ sc.bridge.rel tyᵢ Hᵢ hresᵢ aᵢ_l1 aᵢ))⌝ ∗
          OwnValLoanFracList sc.env L Γ' Γ_symB' S γt F' k ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty) tys₂ vs
  | k, [], [], [], [], [], [], _, Γ, Γ_symB, Γ_l1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    iintro _; iexists Γ, Γ_symB, Γ_l1; isplitr; · ipureintro; exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ _ _ hs => by simp at hs⟩
    · simp only [List.zip_nil_left, List.map_nil]; iapply (OwnValLoanFracList_nil_iff sc.env L Γ Γ_symB S γt F' k).mpr; itrivial
  | k, [σ], [ty], [ty₂], [f], [s_in], [v], tup, Γ, Γ_symB, Γ_l1, _, _, _, _, _, _, heq_t, hsub, hpres_o, hfb, hwf, hfr, _, hBind, hpl, hev => by
    cases hev with | single ha =>
      iintro ⟨Hlist, Hin_list⟩
      icases (OwnValLoanFracList_cons_iff sc.env L Γ Γ_symB S γt F_orig k f [] ty₂ [] v []).1 $$ Hlist with ⟨Hhd, _⟩
      icases (OwnSymBInnerList_cons_iff sc.env L Γ Γ_symB S γt s_in [] f [] ty []).1 $$ Hin_list with ⟨Hin_hd, _⟩
      icases (expandSymB_step1_inShr hbcoh hcoh allσs (F_orig.atIdx k) (F'.atIdx k) σ ty ty₂ f s_in v tup Γ Γ_symB hpres_o (hsub σ (.head _)) (hfb σ (.head _))
        (hwf f (.head _)).1 (hwf f (.head _)).2.1 (hwf f (.head _)).2.2 (hfr f (.head _)) (hBind f (.head _)) (fun hb => hpl (f, ty) (.head _) hb)
        (heq_t 0 (by simp) (by simp)) ha) $$ [Hhd Hin_hd] with
        ⟨%Γ₁, %Γ_symB₁, %⟨hpres1, hbt, hbf⟩, Hhd'⟩
      · iframe Hhd Hin_hd
      iexists Γ₁, Γ_symB₁, (Γ_l1.insert σ ty tup); isplitr
      · ipureintro; refine ⟨by simp [bindSymsRightProd?], fun s τ hs => by
          have hne : s ≠ σ := fun he => hs (he ▸ .head _); exact ⟨(hpres1 s hne).1, (hpres1 s hne).2, SymValEnv.insert_ne Γ_l1 ty τ tup (Or.inl hne)⟩,
          fun i σᵢ tyᵢ fᵢ sᵢ hs ht hf hsi => ?_⟩
        cases i with | succ _ => simp at hs | zero =>
          simp at hs ht hf hsi; subst hs ht hf hsi; refine ⟨fun h => ?_, fun h => ?_⟩
          · obtain ⟨_, e₀, hg0, hvs, hot, hfm, his⟩ := hbt h; exact ⟨e₀, hg0, hvs, hot, hfm, his, tup, SymValEnv.insert_self Γ_l1 σ ty tup⟩
          · obtain ⟨heB, H, hres, a_hi, hb, hrel⟩ := hbf h; exact ⟨heB ▸ hfb σ (.head _), H, hres, a_hi, tup, hb, SymValEnv.insert_self Γ_l1 σ ty tup, hrel⟩
      · simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
        iapply (OwnValLoanFracList_cons_iff sc.env L Γ₁ Γ_symB₁ S γt F' k (SymVal.mkSym σ ty) [] ty₂ [] v []).mpr
        isplitl [Hhd']
        · iexact Hhd'
        · iapply (OwnValLoanFracList_nil_iff sc.env L Γ₁ Γ_symB₁ S γt F' (k + 1)).mpr; itrivial
  | k, σ₁ :: σ₂ :: σs, ty₁ :: ty₂ :: tys, ty₁₂ :: ty₂₂ :: tys₂, f₁ :: f₂ :: fs, s₁ :: s₂ :: ss_in, v₁ :: v₂ :: vs, tup,
      Γ, Γ_symB, Γ_l1, hnd, h1, h2, hs_l, h2', h3, heq_t, hsub, hpres_o, hfb, hwf, hfr, hfr_in, hBind, hpl, hev => by
    rw [List.nodup_cons] at hnd; simp only [List.length_cons, Nat.succ.injEq] at h1 h2 hs_l h2' h3
    cases hev with | cons ha htl_ev =>
      iintro ⟨Hlist, Hin_list⟩
      icases (OwnValLoanFracList_cons_iff sc.env L Γ Γ_symB S γt F_orig k f₁ (f₂ :: fs) ty₁₂ (ty₂₂ :: tys₂) v₁ (v₂ :: vs)).1 $$ Hlist with ⟨Hhd, Htl⟩
      icases (OwnSymBInnerList_cons_iff sc.env L Γ Γ_symB S γt s₁ (s₂ :: ss_in) f₁ (f₂ :: fs) ty₁ (ty₂ :: tys)).1 $$ Hin_list with ⟨Hin_hd, Hin_tl⟩
      icases (expandSymB_step1_inShr hbcoh hcoh allσs (F_orig.atIdx k) (F'.atIdx k) σ₁ ty₁ ty₁₂ f₁ s₁ v₁ tup.1 Γ Γ_symB hpres_o (hsub σ₁ (.head _)) (hfb σ₁ (.head _))
        (hwf f₁ (.head _)).1 (hwf f₁ (.head _)).2.1 (hwf f₁ (.head _)).2.2 (hfr f₁ (.head _)) (hBind f₁ (.head _)) (fun hb => hpl (f₁, ty₁) (.head _) hb)
        (heq_t 0 (by simp) (by simp)) ha) $$ [Hhd Hin_hd] with
        ⟨%Γ₁, %Γ_symB₁, %⟨hpres1, hbt, hbf⟩, Hhd'⟩
      · iframe Hhd Hin_hd
      have Htl1 : OwnValLoanFracList sc.env L Γ₁ Γ_symB₁ S γt F_orig (k + 1) (f₂ :: fs) (ty₂₂ :: tys₂) (v₂ :: vs) := by
        iapply (OwnValLoanFracList_congr_ctx sc.env γt (fun _ _ => rfl)
          (fun g hg s hs => (hpres1 s fun he => by subst he; rw [hfr g (.tail _ hg) s (hsub _ (.head _))] at hs; cases hs).1.symm)
          (fun g hg s hs => (hpres1 s fun he => by subst he; rw [hfr g (.tail _ hg) s (hsub _ (.head _))] at hs; cases (val_containsSym_of_containsSymB g hs)).2.symm)
          (fun g hg s _ hs => by rw [sb_hasNoSymB_imp_containsSymB_false (hwf g (.tail _ hg)).1 s] at hs; cases hs)
          (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)).1; iexact Htl
      have Hin_tl1 : OwnSymBInnerList sc.env L Γ₁ Γ_symB₁ S γt (s₂ :: ss_in) (f₂ :: fs) (ty₂ :: tys) := by
        iapply (eadt_ownSymBInnerList_congr_ctx sc.env γt (s₂ :: ss_in) (f₂ :: fs) (ty₂ :: tys)
          (fun _ _ _ _ => rfl)
          (fun x hx s hs => (hpres1 s fun he => by subst he; rw [hfr_in x (.tail _ hx) s (hsub _ (.head _))] at hs; cases hs).1.symm)
          (fun _ _ _ _ => rfl)).1; iexact Hin_tl
      icases (insertMkSymListBridge_inShr hbcoh hcoh F_orig allσs (k + 1) (σ₂ :: σs) (ty₂ :: tys) (ty₂₂ :: tys₂) (f₂ :: fs) (s₂ :: ss_in) (v₂ :: vs) tup.2 Γ₁ Γ_symB₁ (Γ_l1.insert σ₁ ty₁ tup.1)
        hnd.2 h1 h2 hs_l h2' h3 (fun i ha hb => heq_t (i + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb))
        (fun s hs => hsub s (.tail _ hs))
        (fun s hns => ⟨(hpres1 s fun he => hns (he ▸ hsub σ₁ (.head _))).1.trans (hpres_o s hns).1,
          (hpres1 s fun he => hns (he ▸ hsub σ₁ (.head _))).2.trans (hpres_o s hns).2⟩)
        (fun s hs => (hpres1 s fun he => hnd.1 (he ▸ hs)).2.trans (hfb s (.tail _ hs)))
        (fun g hg => hwf g (.tail _ hg)) (fun g hg => hfr g (.tail _ hg)) (fun x hx => hfr_in x (.tail _ hx))
        (fun g hg => hBind g (.tail _ hg)) (fun p hp => hpl p (.tail _ hp)) htl_ev) $$ [Htl1 Hin_tl1] with
        ⟨%Γ', %Γ_symB', %Γ_l1', %⟨hbind, hpres', hget'⟩, Htl'⟩
      · iframe Htl1 Hin_tl1
      iexists Γ', Γ_symB', Γ_l1'; isplitr
      · ipureintro; refine ⟨by simpa [bindSymsRightProd?] using hbind, fun s τ hs => ?_, fun i σᵢ tyᵢ fᵢ sᵢ hs ht hf hsi => ?_⟩
        · have hne : s ≠ σ₁ := fun he => hs (he ▸ .head _); have hnt : s ∉ σ₂ :: σs := fun hm => hs (.tail _ hm)
          have h2p := hpres' s τ hnt; exact ⟨h2p.1.trans (hpres1 s hne).1, h2p.2.1.trans (hpres1 s hne).2, h2p.2.2.trans (SymValEnv.insert_ne Γ_l1 ty₁ τ tup.1 (Or.inl hne))⟩
        · cases i with
          | zero =>
            simp at hs ht hf hsi; subst hs ht hf hsi; have h1p := hpres' σ₁ ty₁ hnd.1; refine ⟨fun h => ?_, fun h => ?_⟩
            · obtain ⟨_, e₀, hg0, hvs, hot, hfm, his⟩ := hbt h
              exact ⟨e₀, h1p.2.1.trans hg0, hvs, hot, by simpa using hfm, his, tup.1, h1p.2.2.trans (SymValEnv.insert_self Γ_l1 σ₁ ty₁ tup.1)⟩
            · obtain ⟨heB, H, hres, a_hi, hb, hrel⟩ := hbf h; refine ⟨h1p.2.1.trans (heB ▸ hfb σ₁ (.head _)), H, hres, a_hi, tup.1, ?_, h1p.2.2.trans (SymValEnv.insert_self Γ_l1 σ₁ ty₁ tup.1), hrel⟩
              obtain ⟨b₀, hg0, hH, rfl⟩ := hb; exact ⟨b₀, h1p.1.trans hg0, hH, rfl⟩
          | succ j => have := hget' j σᵢ tyᵢ fᵢ sᵢ hs ht hf hsi; simpa [Nat.add_assoc] using this
      · simp only [List.zip_cons_cons, List.map_cons]
        iapply (OwnValLoanFracList_cons_iff sc.env L Γ' Γ_symB' S γt F' k (SymVal.mkSym σ₁ ty₁)
          (((σ₂ :: σs).zip (ty₂ :: tys)).map fun (σ', ty) => SymVal.mkSym σ' ty) ty₁₂ (ty₂₂ :: tys₂) v₁ (v₂ :: vs)).mpr
        isplitl [Hhd']
        · iapply (OwnValLoanFrac_congr_ctx sc.env γt (fun _ _ => rfl)
            (fun s hs => by have : s = σ₁ := by cases htb : ty₁.hasBorrows <;> simp [SymVal.mkSym, htb, SymVal.containsSym] at hs; exact hs; subst this; exact (hpres' σ₁ ty₁ hnd.1).1.symm)
            (fun s hs => by have : s = σ₁ := by cases htb : ty₁.hasBorrows <;> simp [SymVal.mkSym, htb, SymVal.containsSymB] at hs; exact hs; subst this; exact (hpres' σ₁ ty₁ hnd.1).2.1.symm)
            (fun s e hs hg => by have : s = σ₁ := by cases htb : ty₁.hasBorrows <;> simp [SymVal.mkSym, htb, SymVal.containsSymB] at hs; exact hs
              subst this; rw [(hpres' σ₁ ty₁ hnd.1).2.1] at hg; obtain ⟨_, e₀, hg0, _, _, _, _⟩ := hbt (by cases htb : ty₁.hasBorrows <;> simp [SymVal.mkSym, htb, SymVal.containsSymB] at hs; rfl)
              rw [hg0] at hg; cases hg
              exact ⟨fun _ _ => rfl, fun s' hs' => (hpres' s' ty₁ fun hm => by
                rcases hs' with h1' | h2'
                · rw [hfr f₁ (.head _) s' (hsub s' (.tail _ hm))] at h1'; cases h1'
                · rw [hfr_in s₁ (.head _) s' (hsub s' (.tail _ hm))] at h2'; cases h2').1.symm, fun _ _ => rfl⟩)
            (fun _ _ => rfl) (fun _ _ => rfl)).1; iexact Hhd'
        · iexact Htl'
  | _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, hs_l, h2', h3, _, _, _, _, _, _, _, _, _, _ => by
    cases σs <;> cases tys <;> cases tys₂ <;> cases fs <;> cases ss_in <;> cases vs <;> simp at h1 h2 hs_l h2' h3

private theorem expandSymB_list_hval_step_inShr
    (sc : CharonStateCtx T GF Eff pc krate fd) (hbcoh : ExpandSymBEnvCoherent sc)
    {γt : LLBCThreadId}
    {Ω Ω' : SymState} {env_exec env' : SymExecEnv sc.ctx} (wit : CharonStateWit sc γt Ω env_exec)
    {σ : SymId} {ty_old : SymTy} {subTys : List SymTy} {σs : List SymId}
    {e0 : SymBValEntry} {fs : List SymVal} {ss_in : List SymBInnerSnap}
    {origTup : rightProdType (subTys.map sc.ctx.carrier)} {Γ_l1' : SymValEnv sc.ctx}
    (w : SymVal)
    (hw_eq_sub : ∀ s₀ τ₀, (symValContainsSymTy s₀ τ₀ w → ∃ f ∈ (σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty, symValContainsSymTy s₀ τ₀ f) ∧
      (symValContainsSymBTy s₀ τ₀ w → ∃ f ∈ (σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty, symValContainsSymBTy s₀ τ₀ f))
    (heq_sum_w : ∀ o ΓB L' ℓ_p, valSymBShrFracSum o ΓB L' ℓ_p w =
      valSymBShrFracSumList o ΓB L' ℓ_p ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty))
    (hfresh : ∀ s ∈ σs, Ω.SymFresh s) (hnot_comp : ∀ s ∈ σs, s ∉ wit.complSyms ∧ wit.Γ_symB.get? s = none)
    (hnodup : σs.Nodup) (hlen : σs.length = subTys.length) (hflen : fs.length = subTys.length)
    (hσ_symB : Ω.containsSymB σ) (hg_wit : wit.Γ_symB.get? σ = some e0)
    (he_val : e0.valSym = .tuple fs ∨ ∃ tid vid disc, e0.valSym = .variant tid vid disc fs)
    (he_sub : ∀ ℓ f, f ∈ fs → f.containsBorrowShrRes ℓ = true → e0.valSym.containsBorrowShrRes ℓ = true)
    (hinn_e0 : (e0.inner = .none ∧ ss_in = List.replicate subTys.length .none) ∨ (e0.inner = .fields ss_in ∧ ss_in.length = subTys.length))
    (hinn_nb : ∀ p ∈ ss_in.zip subTys, p.2.hasBorrows = false → p.1.isAllNone = true)
    (hfr_in : ∀ s₀ ∈ ss_in, ∀ s ∈ σs, s₀.containsPlainSym s = false)
    (hfr_fs : ∀ f ∈ fs, ∀ s ∈ σs, f.containsSym s = false)
    (hpl_in : ∀ p ∈ fs.zip subTys, p.2.hasBorrows = false →
      p.1.isPlain = true ∧ boxDerefPtrPlacesInVal p.1 = [] ∧ (sc.env.resolve? p.2).isSome = true)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hpin_w : AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (hcoh_in : SymBInnerCoherentList sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB ss_in fs subTys)
    (hev_tup : EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB fs subTys origTup)
    (hbind' : bindSymsRightProd? sc.ctx σs subTys origTup env_exec.vals = some Γ_l1')
    (hfold_vals : env'.vals = Γ_l1')
    (hstat_eq_v : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
    (hfind_v : ∀ {ℓ : LLBC.Loan} {t_r : SymReadTarget} {snap : SymVal}, t_r.isHoleTarget = true → t_r.read? Ω = some (.loanShr ℓ snap) →
      ∃ (t' : SymReadTarget) (snap' : SymVal), findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap') ∧
        (snap' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug (.symB σ ty_old) ∧ snap' = C_sub.plug w ∧ ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms))
    (h_hole_ghost : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans)
        { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ } (.symB σ ty_old) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans)
        { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ } w τ_sub a_sub)
    (hcb_back : ∀ s, Ω'.containsSymB s → s ∈ σs ∨ (s ∉ σs ∧ Ω.containsSymB s))
    (F_h : BorShrFracMap) (tys₂ : List SymTy) (vs : List LLBCVal) (ht2 : tys₂.length = subTys.length) (hv2 : vs.length = fs.length)
    (heq_t : ∀ i (h1 : i < tys₂.length) (h2 : i < subTys.length), tys₂[i].eqUpToErasedRegions subTys[i] = true) :
    OwnValLoanFracList sc.env wit.L wit.Γ wit.Γ_symB wit.S γt e0.fracMap 0 fs tys₂ vs ∗
    OwnSymBInnerList sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ss_in fs subTys ⊢@{IProp GF}
      ∃ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
        let vals_symB' : SymValEnv sc.ctx := { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ }
        ⌜(∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) ∧
         (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → SymBindingCoherent sc.env sc.ctx sc.bridge Γ' env'.vals s₀ τ₀) ∧
         (∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b w →
           ∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier τ_b) (heq : sc.ctx.carrier e.origTy = sc.ctx.carrier τ_b),
             Γ_symB'.get? σ₀ = some e ∧ e.origTy = τ_b ∧ env'.vals σ₀ τ_b = some a_l1 ∧
             EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' e.valSym e.origTy (cast heq.symm a_l1)) ∧
         (∀ σ_b e σ₀ τ₀, σ_b ∈ σs → Ω'.containsSymB σ_b → Γ_symB'.get? σ_b = some e →
           (SymValContainsSymTy σ₀ τ₀ e.valSym ∨ SymBInnerContainsSymTy σ₀ τ₀ e.inner) →
           SymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' σ₀ τ₀) ∧
         (∀ σ_b e, σ_b ∈ σs → Ω'.containsSymB σ_b → Γ_symB'.get? σ_b = some e →
           SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' e.inner e.valSym e.origTy) ∧
         (∀ o L' ℓ_p, valSymBShrFracSum o Γ_symB' L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p (.symB σ ty_old)) ∧
         (∀ s e, (Ω'.containsSymB s ∨ s ∈ wit.complSyms) → Γ_symB'.get? s = some e →
           (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
           (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true))⌝ ∗
        OwnValLoanFracList sc.env wit.L Γ' Γ_symB' wit.S γt F_h 0 ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty) tys₂ vs := by
  have he_nsb := e0.noSymB; have he_nl := e0.noLoans; have he_cm := e0.canMove
  have hfs_wf : ∀ f ∈ fs, f.hasNoSymB = true ∧ f.hasLoans = false ∧ f.canMove = true := fun f hf => by
    rcases he_val with h1 | ⟨_, _, _, h1⟩ <;> rw [h1] at he_nsb he_nl he_cm
    all_goals
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at he_nsb
      simp only [SymVal.hasLoans, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at he_nl
      simp only [SymVal.canMove, List.all_eq_true, List.mem_attach, true_implies] at he_cm
      exact ⟨by cases hb : f.hasNoSymB; simp [hb] at he_nsb; exact (he_nsb ⟨f, hf⟩); rfl,
        by cases hl : f.hasLoans; rfl; simp [hl] at he_nl; exact (he_nl ⟨f, hf⟩), he_cm ⟨f, hf⟩⟩
  have hsl_eq : ss_in.length = subTys.length := by rcases hinn_e0 with ⟨_, rfl⟩ | ⟨_, h⟩; simp [hflen]; exact h
  have hBind_fs : ∀ f ∈ fs, ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ f →
      SymBindingCoherent sc.env sc.ctx sc.bridge wit.Γ wit.vals_symB σ₀ τ₀ := fun f hf σ₀ τ₀ hc => by
    refine hcoh.symBPlainSymCoherent σ e0 hσ_symB hg_wit (Or.inl (inshr_symValContainsSymTy_to_upper ?_))
    rcases he_val with h1 | ⟨_, _, _, h1⟩ <;> rw [h1]
    · exact .tuple hf hc
    · exact .variant hf hc
  refine (insertMkSymListBridge_inShr hbcoh hcoh e0.fracMap σs 0 σs subTys tys₂ fs ss_in vs origTup wit.Γ wit.Γ_symB env_exec.vals
    hnodup hlen hflen hsl_eq ht2 hv2 heq_t (fun _ h => h) (fun _ _ => ⟨rfl, rfl⟩) (fun s hs => (hnot_comp s hs).2)
    hfs_wf hfr_fs hfr_in hBind_fs hpl_in hev_tup).trans ?_
  iintro ⟨%Γ', %Γ_symB', %Γ_l1_w, %hmeta, Hlist'⟩
  have hΓeq : Γ_l1_w = Γ_l1' := Option.some.inj (hmeta.1.symm.trans hbind'); subst hΓeq
  let vals_symB' : SymValEnv sc.ctx := { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ }
  have hvals_ns : ∀ s ∉ σs, ∀ τ₀, vals_symB' s τ₀ = wit.vals_symB s τ₀ := fun s hs τ₀ => by simp [vals_symB', hs]
  have hstat_gh : ∀ ℓ, (Ω'.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ = (Ω.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ :=
    fun ℓ => by simp [SymState.withGhostStaticLoans, SymState.getStaticLoan?, hstat_eq_v]
  have hfind_gh : ∀ {ℓ : LLBC.Loan} {t_l : SymReadTarget} {snap : SymVal}, t_l.isHoleTarget = true →
      t_l.read? (Ω.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap) →
      ∃ (t' : SymReadTarget) (snap' : SymVal),
        findLoanShr? (Ω'.withGhostStaticLoans wit.extShrLoans) ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? (Ω'.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap') ∧
        (snap' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug (.symB σ ty_old) ∧ snap' = C_sub.plug w ∧
          ∀ s ∈ symsInCtx C_sub, s ∈ (Ω.withGhostStaticLoans wit.extShrLoans).allSyms) := fun ht_l hr_l => by
    rw [SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht_l] at hr_l
    obtain ⟨t', snap', hf', ht', hr', hor⟩ := hfind_v ht_l hr_l
    exact ⟨t', snap', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω' wit.extShrLoans ℓ ht').mpr hf', ht',
      (SymState.withGhostStaticLoans_readTarget_read? Ω' wit.extShrLoans ht').trans hr',
      hor.imp id fun ⟨C_s, h1, h2, h3⟩ => ⟨C_s, h1, h2, fun s hs => by simpa [SymState.allSyms, SymState.withGhostStaticLoans] using h3 s hs⟩⟩
  have hpres : ∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hs => ⟨(hmeta.2.1 s .never hs).1, (hmeta.2.1 s .never hs).2.1⟩
  iexists Γ', Γ_symB'; isplitr
  · ipureintro; refine ⟨hpres, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s₀ τ₀ hs
      obtain ⟨g, hg, hcg⟩ := (hw_eq_sub s₀ τ₀).1 hs
      obtain ⟨⟨sᵢ, tyᵢ⟩, hmz, rfl⟩ := List.mem_map.mp hg
      obtain ⟨i, hg_mem⟩ := List.mem_iff_getElem?.mp hmz
      have hgi := eadt_getElem?_zip_eq_some σs subTys i hg_mem
      have hfi_len : i < fs.length := by have h1 := (List.getElem?_eq_some_iff.mp hgi.2).1; omega
      have hsi_len : i < ss_in.length := by have h1 := (List.getElem?_eq_some_iff.mp hgi.2).1; omega
      cases htb : tyᵢ.hasBorrows <;> simp [SymVal.mkSym, htb, symValContainsSymTy] at hcg; rcases hcg with ⟨rfl, rfl⟩
      obtain ⟨_, Hᵢ, hresᵢ, aᵢ, aᵢ_l1, hbᵢ, hevᵢ, hrelᵢ⟩ :=
        (hmeta.2.2 i s₀ τ₀ fs[i] ss_in[i] hgi.1 hgi.2 (List.getElem?_eq_getElem hfi_len) (List.getElem?_eq_getElem hsi_len)).2 htb
      exact Or.inl ⟨Hᵢ, hresᵢ, aᵢ, aᵢ_l1, hbᵢ, by rw [hfold_vals]; exact hevᵢ, hrelᵢ⟩
    · intro σ₀ τ_b hs
      obtain ⟨g, hg, hcg⟩ := (hw_eq_sub σ₀ τ_b).2 hs
      obtain ⟨⟨sᵢ, tyᵢ⟩, hmz, rfl⟩ := List.mem_map.mp hg
      obtain ⟨i, hg_mem⟩ := List.mem_iff_getElem?.mp hmz
      have hgi := eadt_getElem?_zip_eq_some σs subTys i hg_mem
      have hfi_len : i < fs.length := by have h1 := (List.getElem?_eq_some_iff.mp hgi.2).1; omega
      have hsi_len : i < ss_in.length := by have h1 := (List.getElem?_eq_some_iff.mp hgi.2).1; omega
      cases htb : tyᵢ.hasBorrows <;> simp [SymVal.mkSym, htb, symValContainsSymBTy] at hcg; rcases hcg with ⟨rfl, rfl⟩
      obtain ⟨eᵢ, hgᵢ, hvᵢ, hoᵢ, _, _, aᵢ_l1, hevᵢ⟩ :=
        (hmeta.2.2 i σ₀ τ_b fs[i] ss_in[i] hgi.1 hgi.2 (List.getElem?_eq_getElem hfi_len) (List.getElem?_eq_getElem hsi_len)).1 htb
      have hev_f : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB fs[i] τ_b aᵢ_l1 := by
        clear hmeta
        have hf_eq : fs[i]? = some fs[i] := List.getElem?_eq_getElem hfi_len
        induction hev_tup generalizing i with
        | nil => cases hgi.2
        | single hf_s => cases i with | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hgi hf_eq; obtain ⟨rfl, hfq⟩ := ⟨hgi.2, hf_eq⟩; cases hfq; exact hf_s | succ _ => simp at hgi
        | cons hhd htl ih => cases i with | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hgi hf_eq; obtain ⟨rfl, hfq⟩ := ⟨hgi.2, hf_eq⟩; cases hfq; exact hhd | succ j => exact ih j (by simpa using hgi.2) (by simpa using hf_eq)
      have hev_new := evalSymVal_replaceWithVal_inShr_pres hstat_gh hfind_gh
        (fun snap ⟨ℓ, t_l, ht_l, hr⟩ s hs τ₀ => hvals_ns s (fun hm => hfresh s hm ((mem_allSyms_iff_containsSym (Ω.withGhostStaticLoans wit.extShrLoans) s).mpr (by
          rw [SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht_l] at hr
          exact inshr_symReadTarget_read?_containsSym hr (by simp [SymVal.containsSym, hs])))) τ₀)
        h_hole_ghost hev_f
        (fun s hs' _ => hvals_ns s fun hm => by have := hfr_fs fs[i] (List.getElem_mem hfi_len) s hm; rw [this] at hs'; cases hs')
        (fun _ _ => rfl)
      exact ⟨eᵢ, aᵢ_l1, congrArg sc.ctx.carrier hoᵢ, hgᵢ, hoᵢ, by rw [hfold_vals]; exact hevᵢ, by simpa [hvᵢ, hoᵢ] using hev_new⟩
    · intro σ_b e σ₀ τ₀ hm _ hg hor
      obtain ⟨i, hsi⟩ := List.mem_iff_getElem?.mp hm
      have hti : i < subTys.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
      have hfi : i < fs.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
      have hssi : i < ss_in.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
      cases hbi : subTys[i].hasBorrows with
      | false =>
        obtain ⟨heB, _⟩ := (hmeta.2.2 i σ_b subTys[i] fs[i] ss_in[i] hsi (List.getElem?_eq_getElem hti) (List.getElem?_eq_getElem hfi) (List.getElem?_eq_getElem hssi)).2 hbi
        rw [heB, (hnot_comp σ_b hm).2] at hg; cases hg
      | true =>
        obtain ⟨eᵢ, hgᵢ, hvᵢ, _, _, hisᵢ, _⟩ :=
          (hmeta.2.2 i σ_b subTys[i] fs[i] ss_in[i] hsi (List.getElem?_eq_getElem hti) (List.getElem?_eq_getElem hfi) (List.getElem?_eq_getElem hssi)).1 hbi
        rw [hgᵢ] at hg; cases hg
        have hco0 : SymBindingCoherent sc.env sc.ctx sc.bridge wit.Γ wit.vals_symB σ₀ τ₀ := by
          rcases hor with hv_or | hi_or
          · refine hcoh.symBPlainSymCoherent σ e0 hσ_symB hg_wit (Or.inl (inshr_symValContainsSymTy_to_upper ?_))
            rcases he_val with h1 | ⟨_, _, _, h1⟩ <;> rw [h1]
            · exact .tuple (List.getElem_mem hfi) (hvᵢ ▸ hv_or)
            · exact .variant (List.getElem_mem hfi) (hvᵢ ▸ hv_or)
          · refine hcoh.symBPlainSymCoherent σ e0 hσ_symB hg_wit (Or.inr ?_)
            rcases hinn_e0 with ⟨_, hsrep⟩ | ⟨hfields, _⟩
            · have hnone : ss_in[i] = .none := by simp [hsrep]
              rw [hisᵢ, hnone] at hi_or; cases hi_or
            · rw [hfields]; exact ⟨ss_in[i], List.getElem_mem hssi, hisᵢ ▸ hi_or⟩
        have hns_σ0 : σ₀ ∉ σs := fun hm' => by
          rcases hor with hv_or | hi_or
          · have h1 := sb_containsSymTy_containsSym (inshr_symValContainsSymTy_to_upper hv_or)
            rw [hvᵢ, hfr_fs fs[i] (List.getElem_mem hfi) σ₀ hm'] at h1; cases h1
          · have h1 := SymBInnerContainsSymTy.containsPlainSym hi_or
            rw [hisᵢ, hfr_in ss_in[i] (List.getElem_mem hssi) σ₀ hm'] at h1; cases h1
        exact eadt_symBindingCoherent_congr (hpres σ₀ hns_σ0).1 (fun τ_x => hvals_ns σ₀ hns_σ0 τ_x) hco0
    · intro σ_b e hm _ hg
      obtain ⟨i, hsi⟩ := List.mem_iff_getElem?.mp hm
      have hti : i < subTys.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
      have hfi : i < fs.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
      have hssi : i < ss_in.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
      cases hbi : subTys[i].hasBorrows with
      | false =>
        obtain ⟨heB, _⟩ := (hmeta.2.2 i σ_b subTys[i] fs[i] ss_in[i] hsi (List.getElem?_eq_getElem hti) (List.getElem?_eq_getElem hfi) (List.getElem?_eq_getElem hssi)).2 hbi
        rw [heB, (hnot_comp σ_b hm).2] at hg; cases hg
      | true =>
        obtain ⟨eᵢ, hgᵢ, hvᵢ, hoᵢ, _, hisᵢ, _⟩ :=
          (hmeta.2.2 i σ_b subTys[i] fs[i] ss_in[i] hsi (List.getElem?_eq_getElem hti) (List.getElem?_eq_getElem hfi) (List.getElem?_eq_getElem hssi)).1 hbi
        rw [hgᵢ] at hg; cases hg
        have hc_old := eadt_symBInnerCoherentList_getElem ss_in fs subTys i hssi hfi hti hcoh_in
        rw [hvᵢ, hoᵢ, hisᵢ]
        exact symBInnerCoherent_replaceWithVal_inShr_pres hstat_gh hfind_gh
          (fun snap ⟨ℓ, t_l, ht_l, hr⟩ s hs τ₀ => hvals_ns s (fun hm => hfresh s hm ((mem_allSyms_iff_containsSym (Ω.withGhostStaticLoans wit.extShrLoans) s).mpr (by
            rw [SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht_l] at hr
            exact inshr_symReadTarget_read?_containsSym hr (by simp [SymVal.containsSym, hs])))) τ₀)
          h_hole_ghost (fun _ _ => rfl) ss_in[i] fs[i] subTys[i]
          (fun u hu hm' => hvals_ns u (fun hm'' => by have := hfr_in ss_in[i] (List.getElem_mem hssi) u hm''; rw [this] at hu; cases hu))
          hc_old
    · intro o L' ℓ_p
      rw [heq_sum_w o Γ_symB' L' ℓ_p]
      refine valSymBShrFracSum_expandSymBList_eq o L' ℓ_p wit.Γ_symB Γ_symB' σ ty_old σs subTys hg_wit he_val hinn_e0 hlen hflen
        fun i σᵢ tyᵢ fᵢ sᵢ hs ht hf hsn => ⟨fun hbt => ?_, fun hbf => ?_⟩
      · obtain ⟨eᵢ, hg, hv, _, hfm, his, _⟩ := (hmeta.2.2 i σᵢ tyᵢ fᵢ sᵢ hs ht hf hsn).1 hbt
        exact ⟨eᵢ, hg, hv, by simpa using hfm, his⟩
      · have hpl' := hpl_in (fᵢ, tyᵢ) (eadt_mem_zip_of_getElem? hf ht) hbf
        have hsn_all := hinn_nb (sᵢ, tyᵢ) (eadt_mem_zip_of_getElem? hsn ht) hbf
        exact ⟨hpl'.1.hasNoLoansOrBorrows, (symBInnerSnap_isAllNone_props sᵢ hsn_all).1 o L' ℓ_p⟩
    · intro s e hc hg; rcases hc with hΩ' | hcm
      · rcases hcb_back s hΩ' with hm | ⟨hns, hΩ⟩
        · obtain ⟨i, hsi⟩ := List.mem_iff_getElem?.mp hm
          have hti : i < subTys.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
          have hfi : i < fs.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
          have hssi : i < ss_in.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
          cases hbi : subTys[i].hasBorrows with
          | false =>
            obtain ⟨heB, _⟩ := (hmeta.2.2 i s subTys[i] fs[i] ss_in[i] hsi (List.getElem?_eq_getElem hti) (List.getElem?_eq_getElem hfi) (List.getElem?_eq_getElem hssi)).2 hbi
            rw [heB, (hnot_comp s hm).2] at hg; cases hg
          | true =>
            obtain ⟨eᵢ, hgᵢ, hvᵢ, _, _, hisᵢ, _⟩ :=
              (hmeta.2.2 i s subTys[i] fs[i] ss_in[i] hsi (List.getElem?_eq_getElem hti) (List.getElem?_eq_getElem hfi) (List.getElem?_eq_getElem hssi)).1 hbi
            rw [hgᵢ] at hg; cases hg
            refine ⟨fun ℓ hl => (hpin_w.2.2.2.1 σ e0 (Or.inl hσ_symB) hg_wit).1 ℓ
              (eadt_sym_containsBorrowShrRes_sub (Or.inl he_val) ℓ (hvᵢ ▸ hl)), fun ℓ hl => ?_⟩
            apply (hpin_w.2.2.2.1 σ e0 (Or.inl hσ_symB) hg_wit).2 ℓ
            rcases hinn_e0 with ⟨_, hsrep⟩ | ⟨hfields, _⟩
            · have hnone : ss_in[i] = .none := by simp [hsrep]
              rw [hisᵢ, hnone] at hl; rcases hl with h1 | h1 <;> simp at h1
            · rw [hfields]
              rcases hl with h1 | h1
              · rw [hisᵢ, symBInnerSnap_containsLoanShr_false] at h1; cases h1
              · exact Or.inr (eadt_symBInnerSnap_containsBorrowShrRes_fields_mem (List.getElem_mem hssi) (hisᵢ ▸ h1))
        · rw [(hpres s hns).2] at hg; exact hpin_w.2.2.2.1 s e (Or.inl hΩ) hg
      · exact hpin_w.2.2.2.1 s e (Or.inr hcm) ((hpres s (fun hm => (hnot_comp s hm).1 hcm)).2.symm.trans hg)
  · iexact Hlist'

private noncomputable def eadt_buildFieldEnvs
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} :
    ∀ (σs : List SymId) (tys : List SymTy) (fs : FieldHiList T GF Eff pc)
      (tup : rightProdType (tys.map ctx.carrier)) (b : fs.HiTy)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_l1 : SymValEnv ctx),
      SymValTypedEnv T GF Eff pc × SymValEnv ctx
  | [], [], .nil, _, _, Γ, Γ_l1 => (Γ, Γ_l1)
  | [σ], [ty], .cons H .nil, a, b, Γ, Γ_l1 => (Γ.insert σ H b, Γ_l1.insert σ ty a)
  | σ₁ :: σ₂ :: σs, ty₁ :: ty₂ :: tys, .cons H₁ (.cons H₂ rest), (a₁, a_tl), (b₁, b_tl), Γ, Γ_l1 =>
    eadt_buildFieldEnvs (σ₂ :: σs) (ty₂ :: tys) (.cons H₂ rest) a_tl b_tl (Γ.insert σ₁ H₁ b₁) (Γ_l1.insert σ₁ ty₁ a₁)
  | _, _, _, _, _, Γ, Γ_l1 => (Γ, Γ_l1)

private theorem eadt_buildFieldEnvs_spec
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx} :
    ∀ (k : Nat) (σs : List SymId) (tys : List SymTy) (fs : FieldHiList T GF Eff pc)
      (tup : rightProdType (tys.map ctx.carrier)) (b : fs.HiTy)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_l1 : SymValEnv ctx)
      (hres_fs : FieldHiListResolved env tys fs),
      σs.Nodup → σs.length = tys.length →
      FieldHiListCarrierRel env ctx bridge.rel tys fs hres_fs tup b →
      let res := eadt_buildFieldEnvs σs tys fs tup b Γ Γ_l1
      bindSymsRightProd? ctx σs tys tup Γ_l1 = some res.2 ∧
      (∀ σ' τ', σ' ∉ σs → res.1.get? σ' = Γ.get? σ' ∧ res.2 σ' τ' = Γ_l1 σ' τ') ∧
      (∀ (i : Nat) σᵢ tyᵢ, σs[i]? = some σᵢ → tys[i]? = some tyᵢ →
        ∃ (Hᵢ : HiTyRel T GF Eff pc) (hresᵢ : env.resolve? tyᵢ = some Hᵢ) (aᵢ : Hᵢ.HiTy) (aᵢ_l1 : ctx.carrier tyᵢ),
          res.1.Binds σᵢ Hᵢ aᵢ ∧ res.2 σᵢ tyᵢ = some aᵢ_l1 ∧ bridge.rel tyᵢ Hᵢ hresᵢ aᵢ_l1 aᵢ) ∧
      (∀ (Γ_out : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
         (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (vs : List LLBCVal),
         vs.length = tys.length →
         (∀ s ∈ σs, Γ_out.get? s = res.1.get? s) →
         fs.ownRelList γt b vs ⊢@{IProp GF}
           OwnValLoanFracList env L Γ_out Γ_symB S γt F k ((σs.zip tys).map fun (σ', ty) => .sym σ' ty) tys vs)
  | k, [], [], .nil, _, _, Γ, Γ_l1, _, _, _, _ => by
    refine ⟨rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ hs => by simp at hs, fun Γ_out Γ_symB L S γt F vs hv _ => ?_⟩
    cases vs with | cons _ _ => simp at hv | nil =>
      simp only [List.zip_nil_left, List.map_nil]; iintro _; iapply (OwnValLoanFracList_nil_iff env L Γ_out Γ_symB S γt F k).2; itrivial
  | k, [σ], [ty], .cons H .nil, a, b, Γ, Γ_l1, hres_fs, _, _, hrel => by
    refine ⟨rfl, fun σ' τ' hn => ?_, fun i σᵢ tyᵢ hs ht => ?_, fun Γ_out Γ_symB L S γt F vs hv hmatch => ?_⟩
    · have hne : σ' ≠ σ := fun he => hn (he ▸ .head _)
      exact ⟨SymValTypedEnv.get?_insert_ne Γ hne H b, SymValEnv.insert_ne Γ_l1 ty τ' a (Or.inl hne)⟩
    · cases i with | succ _ => simp at hs | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs ht; subst hs ht
        exact ⟨H, hres_fs.1, b, a, SymValTypedEnv.binds_insert_self Γ σ H b, SymValEnv.insert_self Γ_l1 σ ty a, hrel⟩
    · cases vs with | nil => simp at hv | cons v vs' => cases vs' with | cons _ _ => simp at hv | nil =>
        simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, FieldHiList.ownRelList]
        iintro Hown; iapply (OwnValLoanFracList_cons_iff env L Γ_out Γ_symB S γt F k (.sym σ ty) [] ty [] v []).2
        isplitl [Hown]
        · obtain ⟨b₀, hg₀, hH, hbeq⟩ := SymValTypedEnv.binds_insert_self Γ σ H b
          iapply (OwnValLoanFrac_sym_iff env L Γ_out Γ_symB S γt (F.atIdx k) σ ty ty v b hres_fs.1
            ⟨b₀, (hmatch σ (.head _)).trans hg₀, hH, hbeq⟩).2; iexact Hown
        · iapply (OwnValLoanFracList_nil_iff env L Γ_out Γ_symB S γt F (k + 1)).2; itrivial
  | k, σ₁ :: σ₂ :: σs, ty₁ :: ty₂ :: tys, .cons H₁ (.cons H₂ rest), (a₁, a_tl), (b₁, b_tl), Γ, Γ_l1, hres_fs, hnd, hlen, hrel => by
    rw [List.nodup_cons] at hnd; simp only [List.length_cons, Nat.succ.injEq] at hlen
    have ih := eadt_buildFieldEnvs_spec (k + 1) (σ₂ :: σs) (ty₂ :: tys) (.cons H₂ rest) a_tl b_tl
      (Γ.insert σ₁ H₁ b₁) (Γ_l1.insert σ₁ ty₁ a₁) hres_fs.2 hnd.2 hlen hrel.2
    refine ⟨by unfold bindSymsRightProd?; exact ih.1, fun σ' τ' hnot => ?_, fun i σᵢ tyᵢ hs ht => ?_,
      fun Γ_out Γ_symB L S γt F vs hv hmatch => ?_⟩
    · have hne1 : σ' ≠ σ₁ := fun he => hnot (he ▸ .head _)
      exact ⟨(ih.2.1 σ' τ' (fun hm => hnot (.tail _ hm))).1.trans (SymValTypedEnv.get?_insert_ne Γ hne1 H₁ b₁),
        (ih.2.1 σ' τ' (fun hm => hnot (.tail _ hm))).2.trans (SymValEnv.insert_ne Γ_l1 ty₁ τ' a₁ (Or.inl hne1))⟩
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs ht; subst hs ht
        obtain ⟨b₀, hg₀, hH, hbeq⟩ := SymValTypedEnv.binds_insert_self Γ σ₁ H₁ b₁
        exact ⟨H₁, hres_fs.1, b₁, a₁, ⟨b₀, (ih.2.1 σ₁ ty₁ hnd.1).1.trans hg₀, hH, hbeq⟩,
          (ih.2.1 σ₁ ty₁ hnd.1).2.trans (SymValEnv.insert_self Γ_l1 σ₁ ty₁ a₁), hrel.1⟩
      | succ j => exact ih.2.2.1 j σᵢ tyᵢ hs ht
    · cases vs with | nil => simp at hv | cons v₁ vs' =>
        simp only [List.length_cons, Nat.succ.injEq] at hv
        cases vs' with | nil => simp at hv | cons v₂ vs'' =>
          simp only [List.zip_cons_cons, List.map_cons, FieldHiList.ownRelList]
          iintro ⟨Hhd, Htl⟩
          have hcons := OwnValLoanFracList_cons_iff env L Γ_out Γ_symB S γt F k (.sym σ₁ ty₁)
            (((σ₂ :: σs).zip (ty₂ :: tys)).map fun (σ', ty) => SymVal.sym σ' ty) ty₁ (ty₂ :: tys) v₁ (v₂ :: vs'')
          simp only [List.zip_cons_cons, List.map_cons] at hcons
          iapply hcons.2; isplitl [Hhd]
          · obtain ⟨b₀, hg₀, hH, hbeq⟩ := SymValTypedEnv.binds_insert_self Γ σ₁ H₁ b₁
            have hget₁ : Γ_out.get? σ₁ = (Γ.insert σ₁ H₁ b₁).get? σ₁ :=
              (hmatch σ₁ (.head _)).trans (ih.2.1 σ₁ ty₁ hnd.1).1
            iapply (OwnValLoanFrac_sym_iff env L Γ_out Γ_symB S γt (F.atIdx k) σ₁ ty₁ ty₁ v₁ b₁ hres_fs.1
              ⟨b₀, hget₁.trans hg₀, hH, hbeq⟩).2; iexact Hhd
          · iapply (ih.2.2.2 Γ_out Γ_symB L S γt F (v₂ :: vs'') (by simpa using hv) fun s hs => hmatch s (.tail _ hs)); iexact Htl
  | _, _, tys, .nil, _, _, _, _, hres_fs, _, _, _ => by cases tys <;> exact False.elim hres_fs
  | _, [], _ :: _, _, _, _, _, _, _, _, hlen, _ | _, _ :: _, [], _, _, _, _, _, _, _, hlen, _
  | _, [_], _ :: _ :: _, _, _, _, _, _, _, _, hlen, _ | _, _ :: _ :: _, [_], _, _, _, _, _, _, _, hlen, _ => by simp at hlen
  | _, [_], [_], .cons _ (.cons _ _), _, _, _, _, hres_fs, _, _, _ => by simp [FieldHiListResolved] at hres_fs
  | _, _ :: _ :: _, _ :: _ :: _, .cons _ .nil, _, _, _, _, hres_fs, _, _, _ => by simp [FieldHiListResolved] at hres_fs

/-! ## Section 2: Borrow-Free `.sym` Rules (`LUpd1`, `{extPin}`, Nested `.loanShr`) -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_sym_mem_of_read? {Ω : SymState} {t : SymLoanTarget} {σ : SymId} {τ : SymTy}
    (hlook : t.read? Ω = some (.sym σ τ)) (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) :
    σ ∈ Ω.allSyms := by
  refine (mem_allSyms_iff_containsSym Ω σ).mpr ?_
  cases t with
  | symHole h_u => cases h_u with
    | localHole x C =>
      simp only [SymLoanTarget.read?, SymHole.read?] at hlook
      cases hx : Ω.getLocal? x <;> simp [hx] at hlook; rename_i sl; cases sl <;> simp at hlook; rename_i v₀
      rw [SymValCtx.extract?_eq_some_iff] at hlook
      exact Or.inl ⟨x, v₀, hx, by rw [← hlook, mem_symsInVal_iff]; exact mem_symsInVal_plug C (.sym σ τ) σ (.inr (by simp))⟩
    | anonHole u C =>
      simp only [SymLoanTarget.read?, SymHole.read?] at hlook
      cases hu : Ω.getAnon? u <;> simp [hu] at hlook; rename_i v₀
      rw [SymValCtx.extract?_eq_some_iff] at hlook
      exact Or.inr (Or.inl ⟨u, v₀, hu, by rw [← hlook, mem_symsInVal_iff]; exact mem_symsInVal_plug C (.sym σ τ) σ (.inr (by simp))⟩)
  | absHole aid idx C =>
    simp only [SymLoanTarget.read?] at hlook
    cases hfa : Ω.findAbs? aid <;> simp [hfa] at hlook; rename_i A
    cases he : A.entries[idx]? <;> simp [he] at hlook; rename_i e
    obtain ⟨vr, hvr, hex⟩ := Option.bind_eq_some_iff.mp hlook
    rw [SymValCtx.extract?_eq_some_iff] at hex
    refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)
    cases e with
    | borrowMut _ _ | loanShr _ _ =>
      simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hvr; subst hvr
      simp only [AbsProjEntry.containsSym, mem_symsInVal_iff]
      rw [← hex]; exact mem_symsInVal_plug C (.sym σ τ) σ (.inr (by simp))
    | loanMut _ _ | borrowShr _ _ =>
      simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hvr; subst hvr
      cases C <;> simp [SymValCtx.plug] at hex; exact absurd rfl (hnonHole aid idx .hole rfl)
    | _ => simp [AbsProjEntry.loanVal?] at hvr

/-- Phase-2 `LUpd1` soundness for `ReorgOneWithEnv.expandSymBox` with `{extPin}` (arbitrary `.loanShr` nesting). -/
theorem CharonStateInterp_expandSymBox_ext
    (sc : CharonStateCtx T GF Eff pc krate fd) (hbcoh : ExpandSymBEnvCoherent sc)
    (delta : ExpandAdtUpstreamDelta sc) (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω' : SymState} {env_exec : SymExecEnv sc.ctx}
    {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy}
    (hlook : t.read? Ω = some (.sym σ (.box innerTy)))
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hnoBor : innerTy.hasBorrows = false ∧ innerTy.isSlice = false)
    (hfresh : Ω.SymFresh σ')
    (hupd : t.replaceWithVal? Ω (.box (.sym σ' innerTy)) = some Ω')
    (hextPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ Ω' L S slotRes U edges ectx F_abs shrReqs extRet)
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF} :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match env_exec.vals σ (.box innerTy) with
       | some a_box => pure (env_exec.insertVal σ' innerTy (cast (sc.ctx.carrier_box innerTy) a_box))
       | none => Aeneas.ITree.ub "missing sym box") Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂) := by
  let w : SymVal := .box (.sym σ' innerTy)
  unfold LUpd1 LUpd; iintro Hst Hwp Hframe Hpool
  icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hst with ⟨%wit0, Hbody0⟩
  icases (CharonStateInterpBody_peek_pure sc γt γf fr Ω env_exec wit0 extPin₁) $$ Hbody0 with ⟨%⟨hwf, hcoh0, _, _, _⟩, Hbody0⟩
  obtain ⟨_, _, _, a_box_l1, _, hev_box, _⟩ := ExpandSymAdtProp.of_target hlook hnonHole wit0 hcoh0
  dsimp only; rw [hev_box, wpWith_pure]; imod Hwp with Hψ
  let env' := env_exec.insertVal σ' innerTy (cast (sc.ctx.carrier_box innerTy) a_box_l1)
  icases (CharonStateInterpBody_evacuateForExpand sc γt γf fr Ω env_exec wit0 (σs := [σ'])
    (sym_fresh_singleton_elim hfresh) extPin₁) $$ Hbody0 with ⟨%wit, %⟨hnot_comp, hnot_valSym⟩, Hbody⟩
  icases (CharonStateInterpBody_peek_pure sc γt γf fr Ω env_exec wit extPin₁) $$ Hbody with ⟨%⟨_, hcoh, _, hpin_w, hfr_backs_orig⟩, Hbody⟩
  icases (CharonStateInterpBody_peek_F_abs_len sc γt γf fr Ω env_exec wit extPin₁) $$ Hbody with ⟨%hF_len, Hbody⟩
  obtain ⟨H_box, hres_box, a_box_hi, a_box_l1', hb, hev_box', hrel_box⟩ := ExpandSymAdtProp.of_target hlook hnonHole wit hcoh
  have ha_box_eq : a_box_l1' = a_box_l1 := Option.some.inj (hev_box'.symm.trans hev_box); subst ha_box_eq
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' := hwf.reorgOne (.expandSymBox hlook huniq hnonHole hnoBor hfresh hupd)
  have hΩ'_map : { Ω' with abs := Ω'.abs.map fun A : RegionAbs =>
      { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } } = Ω' := by
    cases Ω'; congr 1; apply List.map_id'; intro A; cases A; simp [eadt_flatMap_singleton_eq]
  have hty_eq : (SymVal.sym σ (.box innerTy)).ty? = w.ty? := by
    dsimp only [w]; rw [SymVal.ty?.eq_def, SymVal.ty?.eq_def]; dsimp only; rw [SymVal.ty?.eq_def]; rfl
  have habs_pt : AbsTargetPointeePreserved Ω t w :=
    expandAdt_absTargetPointeePreserved_of_ty?_eq hty_eq (fun _ h => by cases h) (fun _ h => by cases h) hlook hnonHole
  have hnot_σ' : ∀ s ∉ [σ'], ∀ τ, env'.vals s τ = env_exec.vals s τ := fun s hs τ =>
    SymValEnv.insert_ne env_exec.vals innerTy τ _ (Or.inl fun h => hs (by simp [h]))
  have hmut_c : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω → MutLoanSlotTyCoherent sc.env wit.L wit.U Ω' := fun h =>
    hΩ'_map ▸ inshr_mutLoanSlotTyCoherent_replaceTarget_any sc (Or.inl ⟨σ, .box innerTy, rfl⟩)
      rfl (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) (fun _ => rfl) hlook huniq hnonHole hupd
      (fun _ => false) (fun e => [e]) (fun _ h => by cases h) (fun _ h => by cases h) (Or.inl ⟨rfl, habs_pt⟩) h
  have hσ_mem : σ ∈ Ω.allSyms := eadt_sym_mem_of_read? hlook hnonHole
  have h_hole_old : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals (.sym σ (.box innerTy)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω' with abs := Ω'.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } }
        env'.vals w τ_sub a_sub := fun τ_sub a_sub hev => by
    have heq_w : w = .box (SymVal.mkSym σ' innerTy) := by simp [w, SymVal.mkSym, hnoBor.1]
    rw [heq_w]; exact evalSymVal_symOrSymB_box_hole (Or.inl rfl) hev_box (SymValEnv.insert_self env_exec.vals σ' innerTy _) τ_sub a_sub hev
  have h_hole_new : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω' with abs := Ω'.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } }
        env'.vals (.sym σ (.box innerTy)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω' with abs := Ω'.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } }
        env'.vals w τ_sub a_sub := fun τ_sub a_sub hev =>
    h_hole_old τ_sub a_sub (evalSymVal_plain_congr_state (evalSymVal_congr_env (fun s hs τ₀ => by
      simp only [SymVal.containsSym, beq_iff_eq] at hs; subst hs
      exact (hnot_σ' σ (fun hm => hfresh (by simp at hm; subst hm; exact hσ_mem)) τ₀).symm) (fun _ _ => rfl) hev) rfl)
  have hbr3 := anonBranch3_wand_replace_of_sym_any sc hbcoh wit.L γt wit.slotRes wit.slotRes wit.U hcoh
    (sym_fresh_singleton_elim hfresh) hres_box a_box_hi a_box_l1 hev_box hrel_box rfl rfl (fun _ _ h => by cases h) (fun _ h => by cases h) hnot_σ'
    (fun τ_sub a_sub h => hΩ'_map ▸ h_hole_old τ_sub a_sub h)
  have hval_pure : ∀ (hv : (SymVal.sym σ (.box innerTy)).hasNoSymB = true),
      ∃ Γ_sym : SymValTypedEnv T GF Eff pc,
        (∀ s ∉ [σ'], Γ_sym.get? s = wit.Γ.get? s) ∧
        (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → SymBindingCoherent sc.env sc.ctx sc.bridge Γ_sym env'.vals s₀ τ₀) ∧
        (∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b w → False) ∧
        (∀ o L' ℓ_p, valSymBShrFracSum o wit.Γ_symB L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p (.sym σ (.box innerTy))) ∧
        (∀ (Γ_in Γ_out : SymValTypedEnv T GF Eff pc) (F_h : BorShrFracMap) (τ_h : SymTy) (v_sub : LLBCVal),
          (ovsStripPatternsCore τ_h).eqUpToErasedRegions (ovsStripPatternsCore (.box innerTy)) = true →
          (∀ s, (SymVal.sym σ (.box innerTy)).containsSym s = true → Γ_in.get? s = wit.Γ.get? s) →
          (∀ s, w.containsSym s = true → Γ_out.get? s = Γ_sym.get? s) →
          OwnValLoanFrac sc.env wit.L Γ_in wit.Γ_symB wit.S γt F_h (.sym σ (.box innerTy)) τ_h v_sub ⊢@{IProp GF}
            OwnValLoanFrac sc.env wit.L Γ_out wit.Γ_symB wit.S γt F_h w τ_h v_sub) := fun _ => by
    have hrb := resolveSymHiTyRel?_box sc.env innerTy; dsimp only [HiTypeEnv.resolve?] at hres_box; rw [hres_box] at hrb
    cases hri : resolveSymHiTyRel? sc.env innerTy with
    | none => rw [hri] at hrb; cases hrb
    | some H_in =>
      rw [hri] at hrb; dsimp only at hrb; split at hrb; swap; · cases hrb
      rename_i hsz; cases hrb
      have hrel_in := (sc.bridge.rel_box innerTy H_in hsz hri hres_box a_box_l1 a_box_hi).mp hrel_box
      let Γ_sym := wit.Γ.insert σ' H_in (a_box_hi : H_in.HiTy)
      refine ⟨Γ_sym, fun s hs => SymValTypedEnv.get?_insert_ne wit.Γ (fun h => hs (by simp [h])) H_in _,
        fun s₀ τ₀ hs => ?_, fun _ _ hc => by simp [w, symValContainsSymBTy] at hc,
        fun _ _ _ => by rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def],
        fun Γ_in Γ_out F_h τ_h v_sub heq_ty hΓ_in hΓ_out => ?_⟩
      · simp only [w, symValContainsSymTy] at hs; rcases hs with ⟨rfl, rfl⟩
        exact Or.inl ⟨H_in, hri, a_box_hi, cast (sc.ctx.carrier_box innerTy) a_box_l1,
          SymValTypedEnv.binds_insert_self wit.Γ σ' H_in _, SymValEnv.insert_self _ _ _ _, hrel_in⟩
      · have H_in_congr : OwnValLoanFrac sc.env wit.L Γ_in wit.Γ_symB wit.S γt F_h (.sym σ (.box innerTy)) τ_h v_sub ⊢@{IProp GF}
            OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h (.sym σ (.box innerTy)) (.box innerTy) v_sub :=
          eadt_sym_ownValLoanFrac_normalize hres_box hb hΓ_in
        refine H_in_congr.trans ?_
        refine (OwnValLoanFrac_sym_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h σ (.box innerTy) (.box innerTy) v_sub a_box_hi hres_box hb).1.trans ?_
        cases v_sub with
        | _ => dsimp only [HiTypeEnv.resolve?] at hres_box; rw [← hres_box] at hrb; have hbx : H_box = boxHiTyRel innerTy H_in hsz := Option.some.inj hrb; subst hbx; dsimp only [boxHiTyRel, boxHiTyRelWithSem, boxOwnRel]; iintro %hf; cases hf
        | box p_heap inner_v =>
          dsimp only [HiTypeEnv.resolve?] at hres_box; rw [← hres_box] at hrb; have hbx : H_box = boxHiTyRel innerTy H_in hsz := Option.some.inj hrb; subst hbx
          dsimp only [boxHiTyRel, boxHiTyRelWithSem, boxOwnRel]
          refine (ownValLoanFrac_plain_align_of_coh hbcoh (v := w) rfl rfl heq_ty (Or.inl fun _ _ h => by cases h)).comp ?_
          iintro Hown; iapply (OwnValLoanFrac_box_iff sc.env wit.L Γ_out wit.Γ_symB wit.S γt F_h (.sym σ' innerTy) innerTy p_heap inner_v).2
          obtain ⟨b₀, hg₀, hH, hbeq⟩ := SymValTypedEnv.binds_insert_self wit.Γ σ' H_in (a_box_hi : H_in.HiTy)
          iapply (OwnValLoanFrac_sym_iff sc.env wit.L Γ_out wit.Γ_symB wit.S γt F_h.atInner σ' innerTy innerTy inner_v (a_box_hi : H_in.HiTy) hri
            ⟨b₀, (hΓ_out σ' (by simp [w, SymVal.containsSym])).trans hg₀, hH, hbeq⟩).2; iexact Hown
  have hf_eq : (fun aid => match Ω'.findAbs? aid with
      | some A => expandProjEntriesF (fun _ => false) (fun e => [e]) A.entries (wit.F_abs aid)
      | none => wit.F_abs aid) = wit.F_abs :=
    funext fun aid => inshr_replaceTarget_F_abs_false (Or.inl ⟨σ, .box innerTy, rfl⟩) hlook huniq hnonHole hupd hF_len aid
  icases (CharonStateInterpBody_replaceTarget_any sc hbcoh delta γt γf fr Ω Ω' env_exec env' wit
    (fun _ => false) (fun e => [e]) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
    (sym_fresh_singleton_elim hfresh) hnot_comp (Or.inl ⟨σ, rfl⟩) (Or.inl ⟨innerTy, rfl⟩)
    rfl (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) (fun _ => rfl) (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ hc => by simp [w, symValContainsSymBTy] at hc) (fun _ _ _ hc => by simp [w, symValContainsSymBTy] at hc)
    (fun s hc => by simp only [w, SymVal.containsSym] at hc; simp [hc]) rfl
    (fun o L' ℓ_p => ⟨by rw [valShrFracSum.eq_def], fun F₀ => ⟨by rw [valShrFracSum.eq_def], by rw [valResFracSum.eq_def]⟩⟩)
    (fun o L' ℓ_p F₀ => ⟨by rw [valShrFracSum.eq_def, valShrFracSum.eq_def], by rw [valResFracSum.eq_def, valResFracSum.eq_def]⟩)
    hlook huniq hnonHole.1 habs_pt (fun s₀ e₀ hc hg s hs => hnot_valSym s₀ e₀ (Or.inl hc) hg s hs) hupd
    wit.slotRes (fun _ _ _ => rfl) ⟨rfl, rfl, fun aid _ => by dsimp only [env', SymExecEnv.insertVal]; rfl, hnot_σ', fun _ _ => rfl⟩
    (hΩ'_map ▸ hwf') hmut_c (fun h => hmut_c h) h_hole_new (fun τ_sub a_sub h => h_hole_old τ_sub a_sub h) hbr3
    (fun σ₀ h => by cases h; exact ⟨H_box, a_box_hi, hb⟩) hval_pure (fun h => by simp [SymVal.hasNoSymB] at h)
    (fun _ _ => by dsimp only [env', SymExecEnv.insertVal]; rw [hΩ'_map, hf_eq]; exact .rfl)
    extPin₁ extPin₂ (fun h => by
      rw [hΩ'_map, hf_eq]
      exact hextPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired h)) $$ Hbody with
    ⟨%wit', Hbody'⟩
  imodintro; iframe Hframe Hpool; iexists env'; isplitl [Hψ]; · iexact Hψ
  iapply (CharonStateInterp_unfold sc γt γf fr Ω' env' extPin₂).2; iexists wit'; exact hΩ'_map ▸ Hbody'

/-- Default-hook specialization of `CharonStateInterp_expandSymBox_ext`. -/
theorem CharonStateInterp_expandSymBox
    (sc : CharonStateCtx T GF Eff pc krate fd) (hbcoh : ExpandSymBEnvCoherent sc) (delta : ExpandAdtUpstreamDelta sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω' : SymState} {env_exec : SymExecEnv sc.ctx} {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy}
    (hlook : t.read? Ω = some (.sym σ (.box innerTy))) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) (hnoBor : innerTy.hasBorrows = false ∧ innerTy.isSlice = false)
    (hfresh : Ω.SymFresh σ') (hupd : t.replaceWithVal? Ω (.box (.sym σ' innerTy)) = some Ω')
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF} :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match env_exec.vals σ (.box innerTy) with
       | some a_box => pure (env_exec.insertVal σ' innerTy (cast (sc.ctx.carrier_box innerTy) a_box))
       | none => Aeneas.ITree.ub "missing sym box") Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  CharonStateInterp_expandSymBox_ext sc hbcoh delta _ _ γt γf fr hlook huniq hnonHole hnoBor hfresh hupd (fun _ _ _ _ _ _ _ _ _ _ => trivial)

/-- Phase-2 `LUpd1` soundness for `ReorgOneWithEnv.expandSymTuple` with `{extPin}` (arbitrary `.loanShr` nesting). -/
theorem CharonStateInterp_expandSymTuple_ext
    (sc : CharonStateCtx T GF Eff pc krate fd) (ecoh : ExpandAdtEnvCoherent sc) (hbcoh : ExpandSymBEnvCoherent sc)
    (delta : ExpandAdtUpstreamDelta sc) (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω' : SymState} {env_exec : SymExecEnv sc.ctx}
    {t : SymLoanTarget} {σ : SymId} {elemTys : List SymTy} {σs : List SymId}
    (hlook : t.read? Ω = some (.sym σ (.tuple elemTys)))
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hnoBor : ∀ ty ∈ elemTys, ty.hasBorrows = false ∧ ty.isSlice = false)
    (hlen : σs.length = elemTys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (hupd : t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty)) = some Ω')
    (hextPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ Ω' L S slotRes U edges ectx F_abs shrReqs extRet)
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF} :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match env_exec.vals σ (.tuple elemTys) with
       | none => Aeneas.ITree.ub "missing sym tuple"
       | some a_tup =>
         let tup := cast (sc.ctx.carrier_tuple elemTys) a_tup
         match bindSymsRightProd? sc.ctx σs elemTys tup env_exec.vals with
         | some Γ' => pure (env_exec.withVals (fun _ => Γ'))
         | none => Aeneas.ITree.ub "tuple arity mismatch") Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂) := by
  let w := SymVal.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty)
  unfold LUpd1 LUpd; iintro Hst Hwp Hframe Hpool
  icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hst with ⟨%wit0, Hbody0⟩
  icases (CharonStateInterpBody_peek_pure sc γt γf fr Ω env_exec wit0 extPin₁) $$ Hbody0 with ⟨%⟨hwf, hcoh0, _, _, _⟩, Hbody0⟩
  obtain ⟨_, _, _, a_tup_l1, _, hev_tup, _⟩ := ExpandSymAdtProp.of_target hlook hnonHole wit0 hcoh0
  let origTup := cast (sc.ctx.carrier_tuple elemTys) a_tup_l1
  obtain ⟨Γ_l1', hbind'⟩ := eadt_bindSymsRightProd?_some_of_length (ctx := sc.ctx) σs elemTys origTup env_exec.vals hlen
  dsimp only; rw [hev_tup]; dsimp only; rw [hbind', wpWith_pure]; imod Hwp with Hψ
  let env' := env_exec.withVals (fun _ => Γ_l1')
  icases (CharonStateInterpBody_evacuateForExpand sc γt γf fr Ω env_exec wit0 (σs := σs) hfresh extPin₁) $$ Hbody0 with ⟨%wit, %⟨hnot_comp, hnot_valSym⟩, Hbody⟩
  icases (CharonStateInterpBody_peek_pure sc γt γf fr Ω env_exec wit extPin₁) $$ Hbody with ⟨%⟨_, hcoh, _, hpin_w, hfr_backs_orig⟩, Hbody⟩
  icases (CharonStateInterpBody_peek_F_abs_len sc γt γf fr Ω env_exec wit extPin₁) $$ Hbody with ⟨%hF_len, Hbody⟩
  obtain ⟨H_tup, hres_tup, a_tup_hi, a_tup_l1', hb, hev_tup', hrel_tup⟩ := ExpandSymAdtProp.of_target hlook hnonHole wit hcoh
  have ha_tup_eq : a_tup_l1' = a_tup_l1 := Option.some.inj (hev_tup'.symm.trans hev_tup); subst ha_tup_eq
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' := hwf.reorgOne (.expandSymTuple hlook huniq hnonHole hnoBor hlen hnodup hfresh hupd)
  have hΩ'_map : { Ω' with abs := Ω'.abs.map fun A : RegionAbs =>
      { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } } = Ω' := by
    cases Ω'; congr 1; apply List.map_id'; intro A; cases A; simp [eadt_flatMap_singleton_eq]
  have hzip_f := eadt_sym_zip_mem_facts σs elemTys hlen hnodup
  have hw_f := eadt_sym_list_facts σs elemTys
  have hw_pl : w.isPlain = true := by
    simp only [w, SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies]
    intro ⟨f, hf⟩; obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hf; rfl
  have hw_wb : w.hasBorrows = false := by
    dsimp only [w]; rw [SymVal.hasBorrows.eq_def]; simp only [List.any_eq_false, List.mem_attach, true_implies]
    intro ⟨f, hm⟩; obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hm; simp [SymVal.hasBorrows]
  have hty_eq : (SymVal.sym σ (.tuple elemTys)).ty? = w.ty? := by
    rw [SymVal.ty?.eq_def]; exact (eadt_symList_ty? σs elemTys hlen).symm
  have habs_pt : AbsTargetPointeePreserved Ω t w :=
    expandAdt_absTargetPointeePreserved_of_ty?_eq hty_eq hw_f.2.2.2.2.1 (fun _ h => by cases h) hlook hnonHole
  have hnot_σs : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ := fun s hs τ =>
    (eadt_bindSymsRightProd?_pres_ne σs elemTys origTup env_exec.vals Γ_l1' s hs hbind').1 τ
  have hstat_eq_v0 : ∀ ℓ τ₀, env'.vals.stat ℓ τ₀ = env_exec.vals.stat ℓ τ₀ := fun ℓ τ₀ =>
    eadt_bindSymsRightProd?_stat_eq σs elemTys origTup env_exec.vals Γ_l1' hbind' ℓ τ₀
  have hmut_c : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω → MutLoanSlotTyCoherent sc.env wit.L wit.U Ω' := fun h =>
    hΩ'_map ▸ inshr_mutLoanSlotTyCoherent_replaceTarget_any sc (Or.inl ⟨σ, .tuple elemTys, rfl⟩)
      rfl (fun _ => rfl) (fun _ => rfl) hw_f.1 hw_f.2.1 hw_f.2.2.1 hlook huniq hnonHole hupd
      (fun _ => false) (fun e => [e]) (fun _ h => by cases h) (fun _ h => by cases h) (Or.inl ⟨hw_wb, habs_pt⟩) h
  have hσ_mem : σ ∈ Ω.allSyms := eadt_sym_mem_of_read? hlook hnonHole
  have h_hole_old : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals (.sym σ (.tuple elemTys)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω' with abs := Ω'.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } }
        env'.vals w τ_sub a_sub := fun τ_sub a_sub hev => by
    have heq_w : w = .tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty) :=
      (eadt_map_zip_mkSym_eq_sym σs elemTys fun t ht => (hnoBor t ht).1).symm
    rw [heq_w]
    exact evalSymVal_symOrSymB_tuple_hole (Or.inl rfl) hlen hev_tup (EnvBindsRightProd_of_bindSymsRightProd hnodup hbind') τ_sub a_sub hev
  have h_hole_new : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω' with abs := Ω'.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } }
        env'.vals (.sym σ (.tuple elemTys)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω' with abs := Ω'.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } }
        env'.vals w τ_sub a_sub := fun τ_sub a_sub hev =>
    h_hole_old τ_sub a_sub (evalSymVal_plain_congr_state (evalSymVal_congr_env (fun s hs τ₀ => by
      simp only [SymVal.containsSym, beq_iff_eq] at hs; subst hs
      exact (hnot_σs σ (fun hm => hfresh σ hm hσ_mem) τ₀).symm) (fun _ _ => rfl) hev) rfl)
  have hbr3 := anonBranch3_wand_replace_of_sym_any sc hbcoh wit.L γt wit.slotRes wit.slotRes wit.U hcoh hfresh
    hres_tup a_tup_hi a_tup_l1 hev_tup hrel_tup hw_pl hw_f.2.2.2.1 (fun _ _ h => by cases h) (fun _ h => by cases h) hnot_σs
    (fun τ_sub a_sub h => hΩ'_map ▸ h_hole_old τ_sub a_sub h)
  have hw_all_syms : ∀ s, w.containsSym s = true → s ∈ σs := fun s hs => by
    simp only [w, SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hs
    obtain ⟨f, hf, hmf⟩ := hs; obtain ⟨⟨sᵢ, _⟩, hmz, rfl⟩ := List.mem_map.mp hf
    simp only [SymVal.containsSym, beq_iff_eq] at hmf; subst hmf; exact (List.of_mem_zip hmz).1
  have hval_pure : ∀ (hv : (SymVal.sym σ (.tuple elemTys)).hasNoSymB = true),
      ∃ Γ_sym : SymValTypedEnv T GF Eff pc,
        (∀ s ∉ σs, Γ_sym.get? s = wit.Γ.get? s) ∧
        (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → SymBindingCoherent sc.env sc.ctx sc.bridge Γ_sym env'.vals s₀ τ₀) ∧
        (∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b w → False) ∧
        (∀ o L' ℓ_p, valSymBShrFracSum o wit.Γ_symB L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p (.sym σ (.tuple elemTys))) ∧
        (∀ (Γ_in Γ_out : SymValTypedEnv T GF Eff pc) (F_h : BorShrFracMap) (τ_h : SymTy) (v_sub : LLBCVal),
          (ovsStripPatternsCore τ_h).eqUpToErasedRegions (ovsStripPatternsCore (.tuple elemTys)) = true →
          (∀ s, (SymVal.sym σ (.tuple elemTys)).containsSym s = true → Γ_in.get? s = wit.Γ.get? s) →
          (∀ s, w.containsSym s = true → Γ_out.get? s = Γ_sym.get? s) →
          OwnValLoanFrac sc.env wit.L Γ_in wit.Γ_symB wit.S γt F_h (.sym σ (.tuple elemTys)) τ_h v_sub ⊢@{IProp GF}
            OwnValLoanFrac sc.env wit.L Γ_out wit.Γ_symB wit.S γt F_h w τ_h v_sub) := fun _ => by
    cases h_el : elemTys with
    | nil =>
      have hnil : σs = [] := List.length_eq_zero_iff.mp (h_el ▸ hlen); subst hnil
      have hunit : H_tup = unitHiTyRel pc := by
        dsimp only [HiTypeEnv.resolve?] at hres_tup; rw [resolveSymHiTyRel?.eq_def] at hres_tup; simp [h_el] at hres_tup; exact hres_tup.symm
      refine ⟨wit.Γ, fun _ _ => rfl, fun _ _ hc => by simp [w, h_el, symValContainsSymTy] at hc,
        fun _ _ hc => by simp [w, h_el, symValContainsSymBTy] at hc,
        fun _ _ _ => by rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; simp [w, h_el, valSymBShrFracSumList.eq_def],
        fun Γ_in Γ_out F_h τ_h v_sub heq_ty hΓ_in _ => ?_⟩
      have h1 : OwnValLoanFrac sc.env wit.L Γ_in wit.Γ_symB wit.S γt F_h (.sym σ (.tuple elemTys)) τ_h v_sub ⊢@{IProp GF}
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h (.sym σ (.tuple elemTys)) (.tuple elemTys) v_sub :=
        eadt_sym_ownValLoanFrac_normalize (h_el ▸ hres_tup) hb hΓ_in
      refine h1.trans ?_
      subst hunit; cases a_tup_hi; subst h_el
      refine (OwnValLoanFrac_sym_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h σ (.tuple []) (.tuple []) v_sub () hres_tup hb).1.trans ?_
      rw [unitHiTyRel_ownRel]; iintro %hv; subst hv
      refine (ownValLoanFrac_plain_align_of_coh hbcoh (v := w) hw_pl hw_f.2.2.2.1 heq_ty (Or.inl fun _ _ h => by cases h)).comp ?_
      rw [show (LLBCVal.unit : LLBCVal) = .tuple [] from rfl]
      dsimp only [w]; simp only [List.zip_nil_left, List.map_nil]
      iapply (OwnValLoanFrac_tuple_iff sc.env wit.L Γ_out wit.Γ_symB wit.S γt F_h [] [] []).2; isplitr; · { ipureintro; exact ⟨rfl, rfl⟩ }
      iapply (OwnValLoanFracList_nil_iff sc.env wit.L Γ_out wit.Γ_symB wit.S γt F_h 0).2; itrivial
    | cons e es =>
      have hne : elemTys ≠ [] := by simp [h_el]
      obtain ⟨fs, hres_fs, b_fs, hrel_fs, hown_fs⟩ := ecoh.tuple_ok elemTys H_tup hres_tup hne γt a_tup_l1 a_tup_hi hrel_tup
      have hsp := eadt_buildFieldEnvs_spec 0 σs elemTys fs origTup b_fs wit.Γ env_exec.vals hres_fs hnodup hlen hrel_fs
      let res := eadt_buildFieldEnvs σs elemTys fs origTup b_fs wit.Γ env_exec.vals
      have hres_eq : res.2 = Γ_l1' := Option.some.inj (hsp.1.symm.trans hbind')
      refine ⟨res.1, fun s hs => (hsp.2.1 s .never hs).1, fun s₀ τ₀ hs => ?_, fun _ _ hc => absurd hc (hw_f.2.2.2.2.2 s₀ τ₀),
        fun _ _ _ => by rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; simp only [w, valSymBShrFracSum.eq_def]
          induction σs.zip elemTys with | nil => rw [valSymBShrFracSumList.eq_def] | cons p ps ih => rw [List.map_cons, valSymBShrFracSumList.eq_def, valSymBShrFracSum.eq_def, ih]; simp [Rat.zero_add],
        fun Γ_in Γ_out F_h τ_h v_sub heq_ty hΓ_in hΓ_out => ?_⟩
      · simp only [w, symValContainsSymTy] at hs; obtain ⟨f, hf, hcf⟩ := hs; obtain ⟨⟨sᵢ, tyᵢ⟩, hmz, rfl⟩ := List.mem_map.mp hf; cases hcf
        obtain ⟨i, hg_mem⟩ := List.mem_iff_getElem?.mp hmz
        have hgi := eadt_getElem?_zip_eq_some σs elemTys i hg_mem
        obtain ⟨Hᵢ, hresᵢ, aᵢ, aᵢ_l1, hbᵢ, hevᵢ, hrelᵢ⟩ := hsp.2.2.1 i s₀ τ₀ hgi.1 hgi.2
        exact Or.inl ⟨Hᵢ, hresᵢ, aᵢ, aᵢ_l1, hbᵢ, hres_eq ▸ hevᵢ, hrelᵢ⟩
      · have H_in_congr : OwnValLoanFrac sc.env wit.L Γ_in wit.Γ_symB wit.S γt F_h (.sym σ (.tuple elemTys)) τ_h v_sub ⊢@{IProp GF}
            OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h (.sym σ (.tuple elemTys)) (.tuple elemTys) v_sub :=
          eadt_sym_ownValLoanFrac_normalize hres_tup hb hΓ_in
        refine H_in_congr.trans ?_
        refine (OwnValLoanFrac_sym_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h σ (.tuple elemTys) (.tuple elemTys) v_sub a_tup_hi hres_tup hb).1.trans ?_
        refine (hown_fs v_sub).trans ?_; iintro ⟨%vs, %hv_pair, Hlist⟩; rcases hv_pair with ⟨hv, hvlen⟩; subst hv
        refine (ownValLoanFrac_plain_align_of_coh hbcoh (v := w) hw_pl hw_f.2.2.2.1 heq_ty (Or.inl fun _ _ h => by cases h)).comp ?_
        iapply (OwnValLoanFrac_tuple_iff sc.env wit.L Γ_out wit.Γ_symB wit.S γt F_h _ elemTys vs).2
        isplitr; · { ipureintro; exact ⟨by simp [hlen, hvlen], hvlen⟩ }
        have hm_out : ∀ s ∈ σs, Γ_out.get? s = res.1.get? s := fun s hs => by
          obtain ⟨i, hsi⟩ := List.mem_iff_getElem?.mp hs
          have hti : i < elemTys.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
          have hm_zip : (s, elemTys[i]) ∈ σs.zip elemTys := eadt_mem_zip_of_getElem? hsi (List.getElem?_eq_getElem hti)
          exact hΓ_out s (by simp only [w, SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
            exact ⟨.sym s elemTys[i], List.mem_map.mpr ⟨(s, elemTys[i]), hm_zip, rfl⟩, by simp [SymVal.containsSym]⟩)
        iapply (hsp.2.2.2 Γ_out wit.Γ_symB wit.L wit.S γt F_h vs hvlen hm_out); iexact Hlist
  have hf_eq : (fun aid => match Ω'.findAbs? aid with
      | some A => expandProjEntriesF (fun _ => false) (fun e => [e]) A.entries (wit.F_abs aid)
      | none => wit.F_abs aid) = wit.F_abs :=
    funext fun aid => inshr_replaceTarget_F_abs_false (Or.inl ⟨σ, .tuple elemTys, rfl⟩) hlook huniq hnonHole hupd hF_len aid
  icases (CharonStateInterpBody_replaceTarget_any sc hbcoh delta γt γf fr Ω Ω' env_exec env' wit
    (fun _ => false) (fun e => [e]) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
    hfresh hnot_comp (Or.inl ⟨σ, rfl⟩) (Or.inr (Or.inl ⟨elemTys, rfl⟩))
    rfl (fun _ => rfl) (fun _ => rfl) hw_f.1 hw_f.2.1 hw_f.2.2.1 hw_f.2.2.2.2.1 (fun _ _ h => by cases h)
    (fun s₀ τ₀ hc => absurd hc (hw_f.2.2.2.2.2 s₀ τ₀)) (fun s₀ τ₁ τ₂ hc1 _ => absurd hc1 (hw_f.2.2.2.2.2 s₀ τ₁))
    hw_all_syms hw_f.2.2.2.1
    (fun o L' ℓ_p => ⟨by rw [valShrFracSum.eq_def], fun F₀ => ⟨by rw [valShrFracSum.eq_def], by rw [valResFracSum.eq_def]⟩⟩)
    (fun o L' ℓ_p F₀ => ⟨by rw [valShrFracSum.eq_def, valShrFracSumList_zero_of_all _ _ _ _ fun _ hf => by obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hf; rw [valShrFracSum.eq_def]],
      by rw [valResFracSum.eq_def, valResFracSumList_zero_of_all _ _ _ _ fun _ hf => by obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hf; rw [valResFracSum.eq_def]]⟩)
    hlook huniq hnonHole.1 habs_pt (fun s₀ e₀ hc hg s hs => hnot_valSym s₀ e₀ (Or.inl hc) hg s hs) hupd
    wit.slotRes (fun _ _ _ => rfl) ⟨rfl, rfl, fun _ _ => rfl, hnot_σs, hstat_eq_v0⟩
    (hΩ'_map ▸ hwf') hmut_c (fun h => hmut_c h) h_hole_new (fun τ_sub a_sub h => h_hole_old τ_sub a_sub h) hbr3
    (fun σ₀ h => by cases h; exact ⟨H_tup, a_tup_hi, hb⟩) hval_pure (fun h => by simp [SymVal.hasNoSymB] at h)
    (fun _ _ => by rw [hΩ'_map, hf_eq]; exact .rfl)
    extPin₁ extPin₂ (fun h => by
      rw [hΩ'_map, hf_eq]
      exact hextPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired h)) $$ Hbody with
    ⟨%wit', Hbody'⟩
  imodintro; iframe Hframe Hpool; iexists env'; isplitl [Hψ]; · iexact Hψ
  iapply (CharonStateInterp_unfold sc γt γf fr Ω' env' extPin₂).2; iexists wit'; exact hΩ'_map ▸ Hbody'

/-- Default-hook specialization of `CharonStateInterp_expandSymTuple_ext`. -/
theorem CharonStateInterp_expandSymTuple
    (sc : CharonStateCtx T GF Eff pc krate fd) (ecoh : ExpandAdtEnvCoherent sc) (hbcoh : ExpandSymBEnvCoherent sc)
    (delta : ExpandAdtUpstreamDelta sc) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω' : SymState} {env_exec : SymExecEnv sc.ctx} {t : SymLoanTarget} {σ : SymId} {elemTys : List SymTy} {σs : List SymId}
    (hlook : t.read? Ω = some (.sym σ (.tuple elemTys))) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) (hnoBor : ∀ ty ∈ elemTys, ty.hasBorrows = false ∧ ty.isSlice = false)
    (hlen : σs.length = elemTys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (hupd : t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty)) = some Ω')
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF} :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match env_exec.vals σ (.tuple elemTys) with | none => Aeneas.ITree.ub "missing sym tuple"
       | some a_tup => let tup := cast (sc.ctx.carrier_tuple elemTys) a_tup; match bindSymsRightProd? sc.ctx σs elemTys tup env_exec.vals with | some Γ' => pure (env_exec.withVals (fun _ => Γ')) | none => Aeneas.ITree.ub "tuple arity mismatch") Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  CharonStateInterp_expandSymTuple_ext sc ecoh hbcoh delta _ _ γt γf fr hlook huniq hnonHole hnoBor hlen hnodup hfresh hupd (fun _ _ _ _ _ _ _ _ _ _ => trivial)

abbrev ExpandSymStructXf {krate : Crate} {fd : FunDecl} (sc : CharonStateCtx T GF Eff pc krate fd)
    (σ : SymId) (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (var? : Option (VariantId × Int)) (fieldTys : List SymTy) (σs : List SymId) (env_exec : SymExecEnv sc.ctx) :
    ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx) :=
  match env_exec.vals σ (.adt id rs ts cs trs) with
  | none => Aeneas.ITree.ub "missing sym struct"
  | some a_adt =>
    match var? with
    | none =>
      match sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt with
      | some tup =>
        match bindSymsRightProd? sc.ctx σs fieldTys tup env_exec.vals with
        | some Γ' => pure (env_exec.withVals (fun _ => Γ'))
        | none => Aeneas.ITree.ub "struct arity mismatch"
      | none => Aeneas.ITree.ub "unpackStruct failed"
    | some _ =>
      match sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt with
      | some (_, _, ⟨fts, tup⟩) =>
        match bindSymPairsTyped? sc.ctx (σs.zip fieldTys) (unpackRightProd sc.ctx fts tup) env_exec.vals with
        | some Γ' => pure (env_exec.withVals (fun _ => Γ'))
        | none => Aeneas.ITree.ub "variant struct arity mismatch"
      | none => Aeneas.ITree.ub "unpackVariant failed"

/-- Phase-2 `LUpd1` soundness for `ReorgOneWithEnv.expandSymStruct` with `{extPin}`
    (arbitrary `.loanShr` nesting, ZERO `hnoBor_adt`, ZERO `symTyNoSlice`). -/
theorem CharonStateInterp_expandSymStruct_ext
    (sc : CharonStateCtx T GF Eff pc krate fd) (ecoh : ExpandAdtEnvCoherent sc) (hbcoh : ExpandSymBEnvCoherent sc)
    (hadt_erase : AdtCodecEraseCoh krate sc.opaqueAdts sc.ctx) (delta : ExpandAdtUpstreamDelta sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω' : SymState} {env_exec : SymExecEnv sc.ctx} {t : SymLoanTarget} {σ : SymId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {var? : Option (VariantId × Int)} {fieldTys : List SymTy} {σs : List SymId}
    (hlook : t.read? Ω = some (.sym σ (.adt id rs ts cs trs)))
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
      (∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in)))
    (hadt : structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (var?, fieldTys))
    (hnoBor : (SymTy.adt id rs ts cs trs).hasBorrows = false ∧
      ∀ ty ∈ fieldTys, ty.hasBorrows = false ∧ ty.isSlice = false)
    (hlen : σs.length = fieldTys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (hupd : t.replaceWithVal? Ω (let fs := (σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty
       match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs) = some Ω')
    (hextPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet → extPin₂ Ω' L S slotRes U edges ectx F_abs shrReqs extRet)
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF} :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (ExpandSymStructXf sc σ id rs ts cs trs var? fieldTys σs env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂) := by
  let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.sym σ' ty
  let w : SymVal := match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs
  unfold LUpd1 LUpd; iintro Hst Hwp Hframe Hpool
  icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hst with ⟨%wit0, Hbody0⟩
  icases (CharonStateInterpBody_peek_pure sc γt γf fr Ω env_exec wit0 extPin₁) $$ Hbody0 with ⟨%⟨hwf, hcoh0, _, _, _⟩, Hbody0⟩
  obtain ⟨H_adt0, hres_adt0, a_adt_hi0, a_adt_l1, hb0, hev_adt, hrel_adt0⟩ := ExpandSymAdtProp.of_target hlook hnonHole.1 wit0 hcoh0
  have hadt0 := ecoh.adt_ok id rs ts cs trs var? fieldTys H_adt0 hadt hres_adt0 γt a_adt_l1 a_adt_hi0 hrel_adt0
  obtain ⟨tup, Γ_l1', hunp, hbind', hxf_eq, hnot_σs, hstat_eq_v0⟩ :
      ∃ (tup : rightProdType (fieldTys.map sc.ctx.carrier)) (Γ_l1' : SymValEnv sc.ctx),
        (match var? with
         | none => sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt_l1 = some tup
         | some (vid, _) => ∃ disc', sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt_l1 = some (vid, disc', ⟨fieldTys, tup⟩)) ∧
        bindSymsRightProd? sc.ctx σs fieldTys tup env_exec.vals = some Γ_l1' ∧
        ExpandSymStructXf sc σ id rs ts cs trs var? fieldTys σs env_exec = pure (env_exec.withVals (fun _ => Γ_l1')) ∧
        (∀ s ∉ σs, ∀ τ, Γ_l1' s τ = env_exec.vals s τ) ∧ (∀ ℓ τ₀, Γ_l1'.stat ℓ τ₀ = env_exec.vals.stat ℓ τ₀) := by
    cases hvr : var? with
    | none =>
      obtain ⟨tup, _, _, _, hunp, _, _⟩ := by simpa [hvr] using hadt0
      obtain ⟨Γ_l1', hbd⟩ := eadt_bindSymsRightProd?_some_of_length (ctx := sc.ctx) σs fieldTys tup env_exec.vals hlen
      exact ⟨tup, Γ_l1', by simpa [hvr] using hunp, hbd, by simp [ExpandSymStructXf, hev_adt, hvr, hunp, hbd],
        fun s hs τ => (eadt_bindSymsRightProd?_pres_ne σs fieldTys tup env_exec.vals Γ_l1' s hs hbd).1 τ,
        fun ℓ τ₀ => eadt_bindSymsRightProd?_stat_eq σs fieldTys tup env_exec.vals Γ_l1' hbd ℓ τ₀⟩
    | some p =>
      rcases p with ⟨vid, disc⟩
      obtain ⟨tup, _, _, _, hunp, _, _⟩ := by simpa [hvr] using hadt0
      obtain ⟨Γ_l1', hbd⟩ := eadt_bindSymsRightProd?_some_of_length (ctx := sc.ctx) σs fieldTys tup env_exec.vals hlen
      have hbd2 : bindSymPairsTyped? sc.ctx (σs.zip fieldTys) (unpackRightProd sc.ctx fieldTys tup) env_exec.vals = some Γ_l1' :=
        (eadt_bindSymPairsTyped?_unpackRightProd_eq σs fieldTys tup env_exec.vals hlen).trans hbd
      exact ⟨tup, Γ_l1', by simpa [hvr] using ⟨disc, hunp⟩, hbd, by simp [ExpandSymStructXf, hev_adt, hvr, hunp, hbd2],
        fun s hs τ => (eadt_bindSymsRightProd?_pres_ne σs fieldTys tup env_exec.vals Γ_l1' s hs hbd).1 τ,
        fun ℓ τ₀ => eadt_bindSymsRightProd?_stat_eq σs fieldTys tup env_exec.vals Γ_l1' hbd ℓ τ₀⟩
  rw [hxf_eq, wpWith_pure]; imod Hwp with Hψ
  let env' := env_exec.withVals (fun _ => Γ_l1')
  icases (CharonStateInterpBody_evacuateForExpand sc γt γf fr Ω env_exec wit0 (σs := σs) hfresh extPin₁) $$ Hbody0 with ⟨%wit, %⟨hnot_comp, hnot_valSym⟩, Hbody⟩
  icases (CharonStateInterpBody_peek_pure sc γt γf fr Ω env_exec wit extPin₁) $$ Hbody with ⟨%⟨_, hcoh, _, hpin_w, hfr_backs_orig⟩, Hbody⟩
  icases (CharonStateInterpBody_peek_F_abs_len sc γt γf fr Ω env_exec wit extPin₁) $$ Hbody with ⟨%hF_len, Hbody⟩
  obtain ⟨H_adt, hres_adt, a_adt_hi, a_adt_l1', hb, hev_adt', hrel_adt⟩ := ExpandSymAdtProp.of_target hlook hnonHole.1 wit hcoh
  have ha_adt_eq : a_adt_l1' = a_adt_l1 := Option.some.inj (hev_adt'.symm.trans hev_adt); subst ha_adt_eq
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' := hwf.reorgOne (.expandSymStruct hlook huniq hnonHole hadt hnoBor hlen hnodup hfresh hupd)
  have hΩ'_map : { Ω' with abs := Ω'.abs.map fun A : RegionAbs =>
      { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } } = Ω' := by
    cases Ω'; congr 1; apply List.map_id'; intro A; cases A; simp [eadt_flatMap_singleton_eq]
  have hzip_f := eadt_sym_zip_mem_facts σs fieldTys hlen hnodup
  have hw_f := eadt_sym_list_facts σs fieldTys
  have hw_facts : w.hasLoans = false ∧ (∀ ℓ, w.containsBorrowShrRes ℓ = false) ∧ (∀ ℓ, w.containsBorrowMut ℓ = false) ∧
      boxDerefPtrPlacesInVal w = [] ∧ (∀ τ, w ≠ .ignored τ) ∧ (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → s₀ ∈ σs) ∧
      (∀ s₀ τ₀, ¬ symValContainsSymBTy s₀ τ₀ w) := by
    cases var? with
    | none => exact ⟨hw_f.1, hw_f.2.1, hw_f.2.2.1, hw_f.2.2.2.1, hw_f.2.2.2.2.1, hzip_f.1, hw_f.2.2.2.2.2⟩
    | some p => rcases p with ⟨vid, disc⟩; exact ⟨by simpa [w, SymVal.hasLoans] using hw_f.1,
      fun ℓ => by simpa [w, SymVal.containsBorrowShrRes] using hw_f.2.1 ℓ,
      fun ℓ => by simpa [w, SymVal.containsBorrowMut] using hw_f.2.2.1 ℓ,
      by simpa [w, boxDerefPtrPlacesInVal] using hw_f.2.2.2.1,
      fun _ h => by cases h,
      fun s₀ τ₀ hc => hzip_f.1 s₀ τ₀ (by simpa [w, symValContainsSymTy] using hc),
      fun s₀ τ₀ hc => hw_f.2.2.2.2.2 s₀ τ₀ (by simpa [w, symValContainsSymBTy] using hc)⟩
  have hw_pl : w.isPlain = true := by
    have hp : (SymVal.tuple fs).isPlain = true := by
      simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies]
      intro ⟨f, hf⟩; obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hf; rfl
    cases var? <;> simpa [w, SymVal.isPlain] using hp
  have hw_wb : w.hasBorrows = false := by
    have hb_t : (SymVal.tuple fs).hasBorrows = false := by
      rw [SymVal.hasBorrows.eq_def]; simp only [List.any_eq_false, List.mem_attach, true_implies]
      intro ⟨f, hm⟩; obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hm; simp [SymVal.hasBorrows]
    cases var? <;> simpa [w, fs, SymVal.hasBorrows] using hb_t
  have habs_pt : AbsTargetPointeePreserved Ω t w :=
    eadt_absTargetPointeePreserved_of_noBorrowMutHole hnonHole hlook
  have hmut_c : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω → MutLoanSlotTyCoherent sc.env wit.L wit.U Ω' := fun h =>
    hΩ'_map ▸ inshr_mutLoanSlotTyCoherent_replaceTarget_any sc (Or.inl ⟨σ, .adt id rs ts cs trs, rfl⟩)
      rfl (fun _ => rfl) (fun _ => rfl) hw_facts.1 hw_facts.2.1 hw_facts.2.2.1 hlook huniq hnonHole.1 hupd
      (fun _ => false) (fun e => [e]) (fun _ h => by cases h) (fun _ h => by cases h) (Or.inl ⟨hw_wb, habs_pt⟩) h
  have hσ_mem : σ ∈ Ω.allSyms := eadt_sym_mem_of_read? hlook hnonHole.1
  have hadt_fuel : structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (var?, fieldTys) :=
    structAdtFields?_fuel_mono hbcoh.aliasFuel_le hadt
  have h_hole_old : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals (.sym σ (.adt id rs ts cs trs)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω' with abs := Ω'.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } }
        env'.vals w τ_sub a_sub := fun τ_sub a_sub hev => by
    have heq_w : w = (let fs' := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty
        match var? with | none => .tuple fs' | some (vid, disc) => .variant id vid disc fs') := by
      simp only [w, fs, eadt_map_zip_mkSym_eq_sym σs fieldTys fun t ht => (hnoBor.2 t ht).1]
    rw [heq_w]
    exact evalSymVal_symOrSymB_adt_hole hadt_erase (Or.inl rfl) hadt_fuel hlen hev_adt hunp
      (EnvBindsRightProd_of_bindSymsRightProd hnodup hbind') τ_sub a_sub hev
  have h_hole_new : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω' with abs := Ω'.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } }
        env'.vals (.sym σ (.adt id rs ts cs trs)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω' with abs := Ω'.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } }
        env'.vals w τ_sub a_sub := fun τ_sub a_sub hev =>
    h_hole_old τ_sub a_sub (evalSymVal_plain_congr_state (evalSymVal_congr_env (fun s hs τ₀ => by
      simp only [SymVal.containsSym, beq_iff_eq] at hs; subst hs
      exact (hnot_σs σ (fun hm => hfresh σ hm hσ_mem) τ₀).symm) (fun _ _ => rfl) hev) rfl)
  have hbr3 := anonBranch3_wand_replace_of_sym_any sc hbcoh wit.L γt wit.slotRes wit.slotRes wit.U hcoh hfresh
    hres_adt a_adt_hi a_adt_l1 hev_adt hrel_adt hw_pl hw_facts.2.2.2.1 (fun _ _ h => by cases var? <;> cases h) (fun _ h => by cases h) hnot_σs
    (fun τ_sub a_sub h => hΩ'_map ▸ h_hole_old τ_sub a_sub h)
  have hw_all_syms : ∀ s, w.containsSym s = true → s ∈ σs := fun s hs => by
    have hc : (SymVal.tuple fs).containsSym s = true := by cases var? <;> simpa [w, SymVal.containsSym] using hs
    simp only [fs, SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    obtain ⟨f, hf, hmf⟩ := hc; obtain ⟨⟨sᵢ, _⟩, hmz, rfl⟩ := List.mem_map.mp hf
    simp only [SymVal.containsSym, beq_iff_eq] at hmf; subst hmf; exact (List.of_mem_zip hmz).1
  have hval_pure : ∀ (hv : (SymVal.sym σ (.adt id rs ts cs trs)).hasNoSymB = true),
      ∃ Γ_sym : SymValTypedEnv T GF Eff pc,
        (∀ s ∉ σs, Γ_sym.get? s = wit.Γ.get? s) ∧
        (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → SymBindingCoherent sc.env sc.ctx sc.bridge Γ_sym env'.vals s₀ τ₀) ∧
        (∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b w → False) ∧
        (∀ o L' ℓ_p, valSymBShrFracSum o wit.Γ_symB L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p (.sym σ (.adt id rs ts cs trs))) ∧
        (∀ (Γ_in Γ_out : SymValTypedEnv T GF Eff pc) (F_h : BorShrFracMap) (τ_h : SymTy) (v_sub : LLBCVal),
          (ovsStripPatternsCore τ_h).eqUpToErasedRegions (ovsStripPatternsCore (.adt id rs ts cs trs)) = true →
          (∀ s, (SymVal.sym σ (.adt id rs ts cs trs)).containsSym s = true → Γ_in.get? s = wit.Γ.get? s) →
          (∀ s, w.containsSym s = true → Γ_out.get? s = Γ_sym.get? s) →
          OwnValLoanFrac sc.env wit.L Γ_in wit.Γ_symB wit.S γt F_h (.sym σ (.adt id rs ts cs trs)) τ_h v_sub ⊢@{IProp GF}
            OwnValLoanFrac sc.env wit.L Γ_out wit.Γ_symB wit.S γt F_h w τ_h v_sub) := fun _ => by
    have hadt_wit := ecoh.adt_ok id rs ts cs trs var? fieldTys H_adt hadt hres_adt γt a_adt_l1 a_adt_hi hrel_adt
    cases hvr : var? with
    | none =>
      have hadt_n : structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (none, fieldTys) := hvr ▸ hadt
      have hst0 := structAdtFields?_to_fieldSymTys hadt_n; rw [← sc.henv_krate] at hst0
      obtain ⟨tup_w, fs_hi, hres_fs, b_fs, hunp_w, hrel_fs, hown_fs⟩ := by simpa [hvr] using hadt_wit
      have htup_eq : tup_w = tup := Option.some.inj (hunp_w.symm.trans (by simpa [hvr] using hunp)); subst htup_eq
      have hsp := eadt_buildFieldEnvs_spec 0 σs fieldTys fs_hi tup_w b_fs wit.Γ env_exec.vals hres_fs hnodup hlen hrel_fs
      let res := eadt_buildFieldEnvs σs fieldTys fs_hi tup_w b_fs wit.Γ env_exec.vals
      have hres_eq : res.2 = Γ_l1' := Option.some.inj (hsp.1.symm.trans hbind')
      refine ⟨res.1, fun s hs => (hsp.2.1 s .never hs).1, fun s₀ τ₀ hs => ?_, fun s₀ τ₀ hc => absurd hc (hw_facts.2.2.2.2.2.2 s₀ τ₀),
        fun _ _ _ => by rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; simp only [w, hvr, fs, valSymBShrFracSum.eq_def]
          induction σs.zip fieldTys with | nil => rw [valSymBShrFracSumList.eq_def] | cons p ps ih => rw [List.map_cons, valSymBShrFracSumList.eq_def, valSymBShrFracSum.eq_def, ih]; simp [Rat.zero_add],
        fun Γ_in Γ_out F_h τ_h v_sub heq_ty hΓ_in hΓ_out => ?_⟩
      · have hc' : symValContainsSymTy s₀ τ₀ (.tuple fs) := by simpa [w, hvr] using hs
        simp only [fs, symValContainsSymTy] at hc'; obtain ⟨f, hf, hcf⟩ := hc'
        obtain ⟨⟨sᵢ, tyᵢ⟩, hmz, rfl⟩ := List.mem_map.mp hf; cases hcf
        obtain ⟨i, hg_mem⟩ := List.mem_iff_getElem?.mp hmz
        have hgi := eadt_getElem?_zip_eq_some σs fieldTys i hg_mem
        obtain ⟨Hᵢ, hresᵢ, aᵢ, aᵢ_l1, hbᵢ, hevᵢ, hrelᵢ⟩ := hsp.2.2.1 i s₀ τ₀ hgi.1 hgi.2
        exact Or.inl ⟨Hᵢ, hresᵢ, aᵢ, aᵢ_l1, hbᵢ, hres_eq ▸ hevᵢ, hrelᵢ⟩
      · have H_in_congr : OwnValLoanFrac sc.env wit.L Γ_in wit.Γ_symB wit.S γt F_h (.sym σ (.adt id rs ts cs trs)) τ_h v_sub ⊢@{IProp GF}
            OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h (.sym σ (.adt id rs ts cs trs)) (.adt id rs ts cs trs) v_sub :=
          eadt_sym_ownValLoanFrac_normalize hres_adt hb hΓ_in
        refine H_in_congr.trans ?_
        refine (OwnValLoanFrac_sym_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h σ (.adt id rs ts cs trs) (.adt id rs ts cs trs) v_sub a_adt_hi hres_adt hb).1.trans ?_
        refine (hown_fs v_sub).trans ?_; iintro ⟨%vs, %hv_pair, Hlist⟩; rcases hv_pair with ⟨hv, hvlen⟩; subst hv
        refine (ownValLoanFrac_plain_align_of_coh hbcoh (v := w) hw_pl hw_facts.2.2.2.1 heq_ty (Or.inl fun _ _ h => by cases var? <;> cases h)).comp ?_
        simp only [w, hvr]
        iapply (OwnValLoanFrac_struct_iff sc.env wit.L Γ_out wit.Γ_symB wit.S γt F_h _ id rs ts cs trs vs hst0).2
        isplitr; · { ipureintro; exact ⟨by simp [fs, hlen, hvlen], hvlen⟩ }
        have hm_out : ∀ s ∈ σs, Γ_out.get? s = res.1.get? s := fun s hs => by
          obtain ⟨i, hsi⟩ := List.mem_iff_getElem?.mp hs
          have hti : i < fieldTys.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
          have hm_zip : (s, fieldTys[i]) ∈ σs.zip fieldTys := eadt_mem_zip_of_getElem? hsi (List.getElem?_eq_getElem hti)
          exact hΓ_out s (by simp only [w, hvr, fs, SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
            exact ⟨.sym s fieldTys[i], List.mem_map.mpr ⟨(s, fieldTys[i]), hm_zip, rfl⟩, by simp [SymVal.containsSym]⟩)
        iapply (hsp.2.2.2 Γ_out wit.Γ_symB wit.L wit.S γt F_h vs hvlen hm_out); iexact Hlist
    | some p =>
      rcases p with ⟨vid, disc⟩
      have hadt_v : structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (some (vid, disc), fieldTys) := hvr ▸ hadt
      have hst0 := structAdtFields?_to_fieldSymTys hadt_v; rw [← sc.henv_krate] at hst0
      obtain ⟨tup_w, fs_hi, hres_fs, b_fs, hunp_w, hrel_fs, hown_fs⟩ := by simpa [hvr] using hadt_wit
      have htup_eq : tup_w = tup := by
        obtain ⟨disc', hunp0⟩ := by simpa [hvr] using hunp
        have hu := Option.some.inj (hunp_w.symm.trans hunp0)
        injection hu with _ h2; injection h2 with _ hsig; cases hsig; rfl
      subst htup_eq
      have hsp := eadt_buildFieldEnvs_spec 0 σs fieldTys fs_hi tup_w b_fs wit.Γ env_exec.vals hres_fs hnodup hlen hrel_fs
      let res := eadt_buildFieldEnvs σs fieldTys fs_hi tup_w b_fs wit.Γ env_exec.vals
      have hres_eq : res.2 = Γ_l1' := Option.some.inj (hsp.1.symm.trans hbind')
      refine ⟨res.1, fun s hs => (hsp.2.1 s .never hs).1, fun s₀ τ₀ hs => ?_, fun s₀ τ₀ hc => absurd hc (hw_facts.2.2.2.2.2.2 s₀ τ₀),
        fun _ _ _ => by rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; simp only [w, hvr, fs, valSymBShrFracSum.eq_def]
          induction σs.zip fieldTys with | nil => rw [valSymBShrFracSumList.eq_def] | cons p ps ih => rw [List.map_cons, valSymBShrFracSumList.eq_def, valSymBShrFracSum.eq_def, ih]; simp [Rat.zero_add],
        fun Γ_in Γ_out F_h τ_h v_sub heq_ty hΓ_in hΓ_out => ?_⟩
      · have hc' : symValContainsSymTy s₀ τ₀ (.tuple fs) := by simpa [w, hvr] using hs
        simp only [fs, symValContainsSymTy] at hc'; obtain ⟨f, hf, hcf⟩ := hc'
        obtain ⟨⟨sᵢ, tyᵢ⟩, hmz, rfl⟩ := List.mem_map.mp hf; cases hcf
        obtain ⟨i, hg_mem⟩ := List.mem_iff_getElem?.mp hmz
        have hgi := eadt_getElem?_zip_eq_some σs fieldTys i hg_mem
        obtain ⟨Hᵢ, hresᵢ, aᵢ, aᵢ_l1, hbᵢ, hevᵢ, hrelᵢ⟩ := hsp.2.2.1 i s₀ τ₀ hgi.1 hgi.2
        exact Or.inl ⟨Hᵢ, hresᵢ, aᵢ, aᵢ_l1, hbᵢ, hres_eq ▸ hevᵢ, hrelᵢ⟩
      · have H_in_congr : OwnValLoanFrac sc.env wit.L Γ_in wit.Γ_symB wit.S γt F_h (.sym σ (.adt id rs ts cs trs)) τ_h v_sub ⊢@{IProp GF}
            OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h (.sym σ (.adt id rs ts cs trs)) (.adt id rs ts cs trs) v_sub :=
          eadt_sym_ownValLoanFrac_normalize hres_adt hb hΓ_in
        refine H_in_congr.trans ?_
        refine (OwnValLoanFrac_sym_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h σ (.adt id rs ts cs trs) (.adt id rs ts cs trs) v_sub a_adt_hi hres_adt hb).1.trans ?_
        refine (hown_fs v_sub).trans ?_; iintro ⟨%vs, %hv_pair, Hlist⟩; rcases hv_pair with ⟨hv, hvlen⟩; subst hv
        refine (ownValLoanFrac_plain_align_of_coh hbcoh (v := w) hw_pl hw_facts.2.2.2.1 heq_ty (Or.inl fun _ _ h => by cases var? <;> cases h)).comp ?_
        simp only [w, hvr]
        iapply (OwnValLoanFrac_variant_iff sc.env wit.L Γ_out wit.Γ_symB wit.S γt F_h id vid disc _ rs ts cs trs vs hst0).2
        isplitr; · { ipureintro; exact ⟨by simp [fs, hlen, hvlen], hvlen⟩ }
        have hm_out : ∀ s ∈ σs, Γ_out.get? s = res.1.get? s := fun s hs => by
          obtain ⟨i, hsi⟩ := List.mem_iff_getElem?.mp hs
          have hti : i < fieldTys.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
          have hm_zip : (s, fieldTys[i]) ∈ σs.zip fieldTys := eadt_mem_zip_of_getElem? hsi (List.getElem?_eq_getElem hti)
          exact hΓ_out s (by simp only [w, hvr, fs, SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
            exact ⟨.sym s fieldTys[i], List.mem_map.mpr ⟨(s, fieldTys[i]), hm_zip, rfl⟩, by simp [SymVal.containsSym]⟩)
        iapply (hsp.2.2.2 Γ_out wit.Γ_symB wit.L wit.S γt F_h vs hvlen hm_out); iexact Hlist
  have hf_eq : (fun aid => match Ω'.findAbs? aid with
      | some A => expandProjEntriesF (fun _ => false) (fun e => [e]) A.entries (wit.F_abs aid)
      | none => wit.F_abs aid) = wit.F_abs :=
    funext fun aid => inshr_replaceTarget_F_abs_false (Or.inl ⟨σ, .adt id rs ts cs trs, rfl⟩) hlook huniq hnonHole hupd hF_len aid
  icases (CharonStateInterpBody_replaceTarget_any sc hbcoh delta γt γf fr Ω Ω' env_exec env' wit
    (fun _ => false) (fun e => [e]) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
    hfresh hnot_comp (Or.inl ⟨σ, rfl⟩) (Or.inr (Or.inr ⟨id, rs, ts, cs, trs, rfl⟩))
    rfl (fun _ => rfl) (fun _ => rfl) hw_facts.1 hw_facts.2.1 hw_facts.2.2.1 hw_facts.2.2.2.2.1 (fun _ _ h => by cases var? <;> cases h)
    (fun s₀ τ₀ hc => absurd hc (hw_facts.2.2.2.2.2.2 s₀ τ₀)) (fun s₀ τ₁ τ₂ hc1 _ => absurd hc1 (hw_facts.2.2.2.2.2.2 s₀ τ₁))
    hw_all_syms hw_facts.2.2.2.1
    (fun o L' ℓ_p => ⟨by rw [valShrFracSum.eq_def], fun F₀ => ⟨by rw [valShrFracSum.eq_def], by rw [valResFracSum.eq_def]⟩⟩)
    (fun o L' ℓ_p F₀ => by
      have hs1 : valShrFracSumList o L' F₀ ℓ_p 0 fs = 0 := valShrFracSumList_zero_of_all _ _ _ _ fun _ hf => by obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hf; rw [valShrFracSum.eq_def]
      have hr1 : valResFracSumList o L' F₀ ℓ_p 0 fs = 0 := valResFracSumList_zero_of_all _ _ _ _ fun _ hf => by obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hf; rw [valResFracSum.eq_def]
      cases var? with | none => exact ⟨by rw [valShrFracSum.eq_def]; exact hs1, by rw [valResFracSum.eq_def]; exact hr1⟩ | some _ => exact ⟨by rw [valShrFracSum.eq_def]; exact hs1, by rw [valResFracSum.eq_def]; exact hr1⟩)
    hlook huniq hnonHole.1 habs_pt (fun s₀ e₀ hc hg s hs => hnot_valSym s₀ e₀ (Or.inl hc) hg s hs) hupd
    wit.slotRes (fun _ _ _ => rfl) ⟨rfl, rfl, fun _ _ => rfl, hnot_σs, hstat_eq_v0⟩
    (hΩ'_map ▸ hwf') hmut_c (fun h => hmut_c h) h_hole_new (fun τ_sub a_sub h => h_hole_old τ_sub a_sub h) hbr3
    (fun σ₀ h => by cases h; exact ⟨H_adt, a_adt_hi, hb⟩) hval_pure (fun h => by simp [SymVal.hasNoSymB] at h)
    (fun _ _ => by rw [hΩ'_map, hf_eq]; exact .rfl)
    extPin₁ extPin₂ (fun h => by
      rw [hΩ'_map, hf_eq]
      exact hextPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired h)) $$ Hbody with
    ⟨%wit', Hbody'⟩
  imodintro; iframe Hframe Hpool; iexists env'; isplitl [Hψ]; · iexact Hψ
  iapply (CharonStateInterp_unfold sc γt γf fr Ω' env' extPin₂).2; iexists wit'; exact hΩ'_map ▸ Hbody'

/-- Default-hook specialization of `CharonStateInterp_expandSymStruct_ext`. -/
theorem CharonStateInterp_expandSymStruct
    (sc : CharonStateCtx T GF Eff pc krate fd) (ecoh : ExpandAdtEnvCoherent sc) (hbcoh : ExpandSymBEnvCoherent sc)
    (hadt_erase : AdtCodecEraseCoh krate sc.opaqueAdts sc.ctx) (delta : ExpandAdtUpstreamDelta sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω' : SymState} {env_exec : SymExecEnv sc.ctx} {t : SymLoanTarget} {σ : SymId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy} {σs : List SymId}
    (hlook : t.read? Ω = some (.sym σ (.adt id rs ts cs trs))) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
      (∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in))) (hadt : structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (var?, fieldTys))
    (hnoBor : (SymTy.adt id rs ts cs trs).hasBorrows = false ∧
      ∀ ty ∈ fieldTys, ty.hasBorrows = false ∧ ty.isSlice = false) (hlen : σs.length = fieldTys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (hupd : t.replaceWithVal? Ω (let fs := (σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty; match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs) = some Ω')
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF} :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (ExpandSymStructXf sc σ id rs ts cs trs var? fieldTys σs env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  CharonStateInterp_expandSymStruct_ext sc ecoh hbcoh hadt_erase delta _ _ γt γf fr hlook huniq hnonHole hadt hnoBor hlen hnodup hfresh hupd (fun _ _ _ _ _ _ _ _ _ _ => trivial)


/-! ## Section 3: Borrow-Bearing `.symB` Rules (`LUpd1`, `{extPin}`, Nested `.loanShr`) -/

private theorem eadt_peek_sbLeaf
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  isplitr; · ipureintro; exact hsbLeaf
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; exact ⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hextPin⟩
  iframe Hsglob Hloc Han Hpoly HanonMut Hbdp Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret

private theorem eadt_evalSymVal_symB_of_coh
    (sc : CharonStateCtx T GF Eff pc krate fd) {γt : LLBCThreadId}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} (wit : CharonStateWit sc γt Ω env_exec)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    {t : SymLoanTarget} {σ : SymId} {ty_old : SymTy}
    (hlook : t.read? Ω = some (.symB σ ty_old)) (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hns : ∀ el, ty_old ≠ .slice el) :
    ∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier ty_old) (heq : sc.ctx.carrier e.origTy = sc.ctx.carrier ty_old),
      wit.Γ_symB.get? σ = some e ∧ env_exec.vals σ ty_old = some a_l1 ∧
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans)
        wit.vals_symB e.valSym e.origTy (cast heq.symm a_l1) := by
  have hmem := inshr_symStateHasSymBTy_of_read? hnonHole hlook
  have hmem' : SymStateContainsEnvSymBTy Ω σ ty_old := by
    rcases hmem with h1 | h2 | ⟨A, hA, e, he, hsub⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · rcases hsub with ⟨ℓ, v, rfl, hv⟩ | ⟨ℓ, sn, rfl, hsn⟩
      · exact Or.inr (Or.inr ⟨A, hA, Or.inl ⟨ℓ, v, he, hv⟩⟩)
      · exact Or.inr (Or.inr ⟨A, hA, Or.inr ⟨ℓ, sn, he, hsn⟩⟩)
  rcases hcoh.symBCoherent σ ty_old hmem' with ⟨e, a_l1, heq, hg, _, hv, hev⟩ | ⟨el, _, _, _, _, _, _, rfl, _⟩
  · exact ⟨e, a_l1, heq, hg, hv, hev⟩
  · exact absurd rfl (hns el)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_symB_hasBorrows_of_wf {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv}
    {Ω : SymState} (hwf : StateWF krate opaqueAdts ext Ω)
    {t : SymLoanTarget} {σ : SymId} {ty_old : SymTy}
    (hlook : t.read? Ω = some (.symB σ ty_old)) (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) :
    ty_old.hasBorrows = true := by
  have hvwf : ValWF krate true (.symB σ ty_old) false := by
    cases t with
    | symHole h_u => cases h_u with
      | localHole x C =>
        simp only [SymLoanTarget.read?, SymHole.read?] at hlook
        cases hx : Ω.getLocal? x <;> simp [hx] at hlook; rename_i sl; cases sl <;> simp at hlook; rename_i v₀
        exact ValWF_of_extract? (hwf.partialWF.localsWF x v₀ hx) hlook
      | anonHole u C =>
        simp only [SymLoanTarget.read?, SymHole.read?] at hlook
        cases hu : Ω.getAnon? u <;> simp [hu] at hlook; rename_i v₀
        exact ValWF_of_extract? (hwf.partialWF.anonsWF u v₀ hu) hlook
    | absHole aid idx C =>
      simp only [SymLoanTarget.read?] at hlook
      cases hfa : Ω.findAbs? aid <;> simp [hfa] at hlook; rename_i A
      cases he : A.entries[idx]? <;> simp [he] at hlook; rename_i e
      obtain ⟨vr, hvr, hex⟩ := Option.bind_eq_some_iff.mp hlook
      have hewf := AbsEntryWF.valWF_of_loanVal? ((hwf.partialWF.absWF A (List.mem_of_find?_eq_some hfa)).entriesWF e (List.mem_of_getElem? he)) hvr
      exact ValWF_of_extract? hewf hex
  exact (ValWF.symB_iff σ ty_old).mp hvwf

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_fresh_abs_keys_ne_proj {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    {σs : List SymId} (hfresh : ∀ s ∈ σs, Ω.SymFresh s)
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hlook : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hupd : t.replaceWithVal? Ω w = some Ω₁) :
    ∀ A ∈ Ω₁.abs, ∀ p ∈ absInKeys A ++ absOutKeys A, ∀ s ∈ σs, ∀ r, p.1 ≠ .proj s r := fun A hA p hp s hs r heq => by
  have hm_keys : ∃ B ∈ Ω.abs, p ∈ absInKeys B ++ absOutKeys B := by
    cases t with | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA; exact ⟨A, hA, hp⟩
    | absHole aid idx C =>
      rcases inshr_absHole_replace_cases_any hlook (hnonHole aid idx C rfl) hleaf hupd with
        ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩
      · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
        have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
        rcases List.mem_cons.mp (hpΩ₁.subset hA) with rfl | hrem
        · refine ⟨A₀, List.mem_of_find?_eq_some hfa, ?_⟩
          obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ_b (C_in.plug v_old)) (.borrowMut ℓ_b (C_in.plug w)) he₀
          rcases List.mem_append.mp hp with h1 | h2
          · obtain ⟨e, he, hke⟩ := List.mem_flatMap.mp h1; rw [hset_eq] at he; simp only [List.mem_append, List.mem_cons] at he
            rcases he with ha | rfl | hb
            · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ ha), hke⟩)
            · simp [absInKeysOfEntry] at hke
            · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, hA_eq ▸ List.mem_append_right _ hb, hke⟩)
          · obtain ⟨e, he, hke⟩ := List.mem_flatMap.mp h2; rw [hset_eq] at he; simp only [List.mem_append, List.mem_cons] at he
            rcases he with ha | rfl | hb
            · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ ha), hke⟩)
            · simp [absOutKeysOfEntry] at hke; rw [← hke] at heq; cases heq
            · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hA_eq ▸ List.mem_append_right _ hb, hke⟩)
        · exact ⟨A, hpΩ.symm.subset (.tail _ hrem), hp⟩
      · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
        have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
        rcases List.mem_cons.mp (hpΩ₁.subset hA) with rfl | hrem
        · refine ⟨A₀, List.mem_of_find?_eq_some hfa, ?_⟩
          obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.loanShr ℓ_b (C_in.plug v_old)) (.loanShr ℓ_b (C_in.plug w)) he₀
          rcases List.mem_append.mp hp with h1 | h2
          · obtain ⟨e, he, hke⟩ := List.mem_flatMap.mp h1; rw [hset_eq] at he; simp only [List.mem_append, List.mem_cons] at he
            rcases he with ha | rfl | hb
            · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ ha), hke⟩)
            · simp [absInKeysOfEntry] at hke
            · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, hA_eq ▸ List.mem_append_right _ hb, hke⟩)
          · obtain ⟨e, he, hke⟩ := List.mem_flatMap.mp h2; rw [hset_eq] at he; simp only [List.mem_append, List.mem_cons] at he
            rcases he with ha | rfl | hb
            · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ ha), hke⟩)
            · simp [absOutKeysOfEntry] at hke
            · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hA_eq ▸ List.mem_append_right _ hb, hke⟩)
        · exact ⟨A, hpΩ.symm.subset (.tail _ hrem), hp⟩
  obtain ⟨B, hB, hpB⟩ := hm_keys
  have ⟨e, he, hke⟩ : ∃ e ∈ B.entries, p ∈ absInKeysOfEntry e ∨ p ∈ absOutKeysOfEntry e := by
    rcases List.mem_append.mp hpB with h1 | h2
    · obtain ⟨e, he, hk⟩ := List.mem_flatMap.mp h1; exact ⟨e, he, Or.inl hk⟩
    · obtain ⟨e, he, hk⟩ := List.mem_flatMap.mp h2; exact ⟨e, he, Or.inr hk⟩
  have hsym_m : s ∈ Ω.allSyms := (mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, by
    rcases hke with hke | hke <;> cases e <;> simp [absInKeysOfEntry, absOutKeysOfEntry, AbsProjEntry.containsSym] at hke ⊢
    all_goals (try (obtain ⟨_, _, _, _, hk⟩ := hke; rw [← hk] at heq; cases heq; simp)); all_goals (try (rw [← hke] at heq; cases heq))⟩⟩))
  exact hfresh s hs hsym_m

/-- Phase-2 `LUpd1` soundness for `ReorgOneWithEnv.expandSymBBox` with `{extPin}` (arbitrary `.loanShr` nesting). -/
theorem CharonStateInterp_expandSymBBox_ext (sc : CharonStateCtx T GF Eff pc krate fd) (hbcoh : ExpandSymBEnvCoherent sc)
    (delta : ExpandAdtUpstreamDelta sc) (extPin₁ extPin₂ : CharonExtPinHook T GF sc) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω₁ : SymState} {env_exec : SymExecEnv sc.ctx} {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy}
    (hlook : t.read? Ω = some (.symB σ (.box innerTy))) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) (hfresh : Ω.SymFresh σ')
    (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans ∧ (SymTy.box bt).eqUpToRegions (.box innerTy) = true) ∧
      (∀ ρ ∈ e.regions, innerTy.containsRegion ρ = true))
    (hupd : t.replaceWithVal? Ω (.box (SymVal.mkSym σ' innerTy)) = some Ω₁)
    (hextPin : let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymBoxInEntries σ σ' innerTy A.entries } }
      let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.box _) _ => σ₀ == σ | _ => false
      let rep : AbsProjEntry → List AbsProjEntry := fun | .projLoans _ _ R => let Rᵢ := R.filter (innerTy.containsRegion ·); if innerTy.hasBorrows && !Rᵢ.isEmpty then [.projLoans σ' innerTy Rᵢ] else [] | _ => []
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
        extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extPin₂ Ω' L S (slotRes.precomp (boxSlotResKey σ σ')) U edges ectx (fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (F_abs aid) | none => F_abs aid) shrReqs extRet)
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF} :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymBoxInEntries σ σ' innerTy A.entries } }
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match env_exec.vals σ (.box innerTy) with | some a_box => pure (prePackBoxBacks sc.ctx Ω₁.abs σ σ' innerTy (env_exec.insertVal σ' innerTy (cast (sc.ctx.carrier_box innerTy) a_box))) | none => Aeneas.ITree.ub "missing symB box") Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂) := by
  intro Ω'
  let w : SymVal := .box (SymVal.mkSym σ' innerTy)
  unfold LUpd1 LUpd; iintro Hst Hwp Hframe Hpool
  icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hst with ⟨%wit0, Hbody0⟩
  icases (CharonStateInterpBody_peek_pure sc γt γf fr Ω env_exec wit0 extPin₁) $$ Hbody0 with ⟨%⟨hwf, hcoh0, _, _, _⟩, Hbody0⟩
  obtain ⟨_, a_box_l1, _, _, hev_box, _⟩ := eadt_evalSymVal_symB_of_coh sc wit0 hcoh0 hlook hnonHole (fun _ h => by cases h)
  dsimp only; rw [hev_box, wpWith_pure]; imod Hwp with Hψ
  let env' := prePackBoxBacks sc.ctx Ω₁.abs σ σ' innerTy (env_exec.insertVal σ' innerTy (cast (sc.ctx.carrier_box innerTy) a_box_l1))
  icases (CharonStateInterpBody_evacuateForExpand sc γt γf fr Ω env_exec wit0 (σs := [σ'])
    (sym_fresh_singleton_elim hfresh) extPin₁) $$ Hbody0 with ⟨%wit, %⟨hnot_comp, hnot_valSym⟩, Hbody⟩
  icases (CharonStateInterpBody_peek_pure sc γt γf fr Ω env_exec wit extPin₁) $$ Hbody with ⟨%⟨_, hcoh, hproj, hpin_w, hfr_backs_orig⟩, Hbody⟩
  icases (eadt_peek_sbLeaf sc γt γf fr Ω env_exec wit extPin₁) $$ Hbody with ⟨%hsbLeaf, Hbody⟩
  obtain ⟨hσ_mem, hσ_symB⟩ := inshr_symB_contains_of_read? hnonHole hlook
  obtain ⟨e0, a_box_l1', heq_orig0, hg_wit, hev_box', heval0⟩ := eadt_evalSymVal_symB_of_coh sc wit hcoh hlook hnonHole (fun _ h => by cases h)
  have ha_box_eq : a_box_l1' = a_box_l1 := Option.some.inj (hev_box'.symm.trans hev_box); subst ha_box_eq
  have hready_b := delta.symB_entry_ready γt Ω env_exec t σ (.box innerTy) none [innerTy] [σ'] hwf hlook ⟨rfl, rfl, rfl⟩
    (sym_fresh_singleton_elim hfresh) wit hcoh hsbLeaf
  obtain ⟨horig_e0, _, ⟨inner, he_val, hpl_in⟩, hinn_e0⟩ := hready_b.2 e0 hg_wit
  have hev_box_ok : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB (.box inner) (.box innerTy) a_box_l1 := by
    rw [← horig_e0, ← he_val]; exact heval0
  have hev_in : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB inner innerTy (cast (sc.ctx.carrier_box innerTy) a_box_l1) := by
    cases hev_box_ok with | box hi => simpa using hi
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' := hwf.reorgOne (.expandSymBBox hlook huniq hnonHole hfresh halign hupd)
  have hbox_bor : innerTy.hasBorrows = true := by
    simpa [SymTy.hasBorrows] using eadt_symB_hasBorrows_of_wf hwf hlook hnonHole
  let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.box _) _ => σ₀ == σ | _ => false
  let rep : AbsProjEntry → List AbsProjEntry := fun | .projLoans _ _ R =>
    let Rᵢ := R.filter (innerTy.containsRegion ·); if innerTy.hasBorrows && !Rᵢ.isEmpty then [.projLoans σ' innerTy Rᵢ] else [] | _ => []
  have hstep_eq : ∀ es, expandSymBoxInEntries σ σ' innerTy es = es.flatMap fun e => if pred e then rep e else [e] := fun es => by
    induction es with | nil => rfl | cons e es ih => cases e with | projLoans σ₀ bt R => cases bt <;> simp [expandSymBoxInEntries, pred, rep, ih] <;> split <;> simp [ih] | _ => simp [expandSymBoxInEntries, pred, ih]
  have hΩ'_eq : Ω' = { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } := by
    dsimp only [Ω']; congr 1; apply List.map_congr_left; intro A _; congr 1; exact hstep_eq A.entries
  have hpred_p : ∀ e, pred e = true → ∃ σ₀ τ rs, e = .projLoans σ₀ τ rs := fun e hp => by cases e with | projLoans _ _ _ => exact ⟨_, _, _, rfl⟩ | _ => cases hp
  have hrep_p : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ₀ τ rs, e' = .projLoans σ₀ τ rs := fun e hp e' hm => by
    cases e with | projLoans _ _ R => dsimp only [rep] at hm; split at hm <;> simp at hm; subst hm; exact ⟨_, _, _, rfl⟩ | _ => cases hp
  have hrep_b : ∀ e s, pred e = true → ∀ e' ∈ rep e, e'.containsSymB s = true → s ∈ [σ'] := fun e s hp e' hm hc => by
    cases e with | projLoans _ _ R => dsimp only [rep] at hm; split at hm <;> simp at hm; subst hm; simpa [AbsProjEntry.containsSymB] using hc | _ => cases hp
  have hw_f : w.hasLoans = false ∧ (∀ ℓ, w.containsBorrowShrRes ℓ = false) ∧ (∀ ℓ, w.containsBorrowMut ℓ = false) ∧
      boxDerefPtrPlacesInVal w = [] ∧ (∀ τ, w ≠ .ignored τ) ∧
      (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → s₀ ∈ [σ']) ∧
      (∀ s₀ τ₀, symValContainsSymBTy s₀ τ₀ w → s₀ ∈ [σ']) ∧
      (∀ s₀ τ₁ τ₂, symValContainsSymBTy s₀ τ₁ w → symValContainsSymBTy s₀ τ₂ w → τ₁ = τ₂) ∧
      w.hasBorrows = true := by
    simp only [w, SymVal.mkSym, hbox_bor, ↓reduceIte, SymVal.hasLoans, SymVal.containsBorrowShrRes, SymVal.containsBorrowMut, boxDerefPtrPlacesInVal, symValContainsSymTy, symValContainsSymBTy, SymVal.hasBorrows]
    exact ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, (fun _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ h => by rcases h with ⟨rfl, rfl⟩; simp), (fun _ _ _ h₁ h₂ => by rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩; rfl), rfl⟩
  have hty_eq : (SymVal.symB σ (.box innerTy)).ty? = w.ty? := by
    dsimp only [w]; rw [SymVal.ty?.eq_def, SymVal.ty?.eq_def]; dsimp only; simp [SymVal.mkSym, hbox_bor, SymVal.ty?.eq_def]
  have habs_pt : AbsTargetPointeePreserved Ω t w :=
    expandAdt_absTargetPointeePreserved_of_ty?_eq hty_eq (fun _ h => by cases h) (fun _ h => by cases h) hlook hnonHole
  have hcb_back := replaceWithVal?_containsSymB_back_any (Or.inr ⟨σ, .box innerTy, rfl⟩) (sym_fresh_singleton_elim hfresh)
    hw_f.2.2.2.2.2.2.1 hlook huniq hnonHole hupd pred rep hpred_p hrep_p hrep_b
  have hpure := symExpand_replaceWithVal?_pure_any (ext := sc.ext) (krate := krate) pred rep hpred_p hrep_p
    (Or.inr ⟨σ, .box innerTy, rfl⟩) rfl (fun _ => rfl) (fun _ => rfl) hlook huniq hnonHole hw_f.1 hw_f.2.1 hw_f.2.2.1 hupd
  rw [← hΩ'_eq] at hcb_back hpure
  let boxFn : RegionAbs → Option (SlotValMap sc.ctx → SlotValMap sc.ctx) := fun A =>
    let regs := A.entries.flatMap fun | .projLoans σ₀ (.box _) R => if σ₀ == σ then R else [] | _ => []
    if regs.isEmpty then none else some fun m => regs.foldl (fun acc r => match innerTy.giveBackSlotTy? [r] with
      | some ty_r => match acc.getTyped? (.proj σ' r) ty_r with | some a => acc.insert (.proj σ r) ty_r a | none => acc
      | none => acc) m
  have hfold_box : ∀ xs e₀, prePackBoxBacks sc.ctx xs σ σ' innerTy e₀ =
      xs.foldl (fun acc A => match boxFn A with | none => acc | some f => acc.preMapBack A.id f) e₀ := fun xs e₀ => by
    dsimp only [prePackBoxBacks, boxFn]; induction xs generalizing e₀ with | nil => rfl | cons A xs ih =>
      dsimp only [List.foldl_cons]; split
      · rw [if_pos ‹_›]; exact ih _
      · rw [if_neg ‹_›]; exact ih _
  have hfold_eq := eadt_foldl_if_preMapBack_env_eq boxFn Ω₁.abs
    (env_exec.insertVal σ' innerTy (cast (sc.ctx.carrier_box innerTy) a_box_l1))
    (env_exec.insertVal σ' innerTy (cast (sc.ctx.carrier_box innerTy) a_box_l1)) rfl rfl rfl
  have hvals_e : env'.vals = (env_exec.insertVal σ' innerTy (cast (sc.ctx.carrier_box innerTy) a_box_l1)).vals := by
    dsimp only [env']; rw [hfold_box]; exact hfold_eq.1
  have hnot_σ' : ∀ s ∉ [σ'], ∀ τ, env'.vals s τ = env_exec.vals s τ := fun s hs τ => by
    rw [hvals_e]; exact SymValEnv.insert_ne env_exec.vals innerTy τ _ (Or.inl fun h => hs (by simp [h]))
  have hstat_eq_v : ∀ ℓ τ₀, env'.vals.stat ℓ τ₀ = env_exec.vals.stat ℓ τ₀ := fun _ _ => by rw [hvals_e]; rfl
  have hne_σ : σ' ≠ σ := fun h => hfresh (h ▸ hσ_mem)
  have hmut_c : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω → MutLoanSlotTyCoherent sc.env wit.L wit.U Ω' := fun h =>
    hΩ'_eq ▸ inshr_mutLoanSlotTyCoherent_replaceTarget_any sc (Or.inr ⟨σ, .box innerTy, rfl⟩)
      rfl (fun _ => rfl) (fun _ => rfl) hw_f.1 hw_f.2.1 hw_f.2.2.1 hlook huniq hnonHole hupd
      pred rep hpred_p hrep_p (Or.inr hw_f.2.2.2.2.2.2.2.2) h
  have hmut₁_c : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω → MutLoanSlotTyCoherent sc.env wit.L wit.U Ω₁ := fun h =>
    inshr_mutLoanSlotTyCoherent_replaceTarget_any sc (Or.inr ⟨σ, .box innerTy, rfl⟩)
      rfl (fun _ => rfl) (fun _ => rfl) hw_f.1 hw_f.2.1 hw_f.2.2.1 hlook huniq hnonHole hupd
      (fun _ => false) (fun e => [e]) (fun _ hf => by cases hf) (fun _ hf => by cases hf) (Or.inr hw_f.2.2.2.2.2.2.2.2) h
  have h_hole_new : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
        env'.vals (.symB σ (.box innerTy)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
        env'.vals w τ_sub a_sub := fun τ_sub a_sub hev =>
    evalSymVal_symOrSymB_box_hole (Or.inr rfl)
      ((hnot_σ' σ (fun hm => by simp at hm; exact hne_σ hm.symm) (.box innerTy)).trans hev_box)
      (by rw [hvals_e]; exact SymValEnv.insert_self _ _ _ _) τ_sub a_sub hev
  have h_hole_old : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals (.symB σ (.box innerTy)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
        env'.vals w τ_sub a_sub :=
    evalSymVal_symOrSymB_box_hole (Or.inr rfl) hev_box (by rw [hvals_e]; exact SymValEnv.insert_self _ _ _ _)
  have hbr3 := anonBranch3_wand_replace_of_symB_any sc hbcoh delta wit.L γt wit.slotRes (wit.slotRes.precomp (boxSlotResKey σ σ')) wit.U
    (sym_fresh_singleton_elim hfresh) (by simp) rfl hnot_σ' rfl fun a_old hget =>
    ⟨cast (sc.ctx.carrier_box innerTy) a_old, fun _ => rfl, by
      dsimp only [EnvBindsRightProd]
      have ha_eq : a_old = a_box_l1 := Option.some.inj (hget.symm.trans hev_box)
      subst ha_eq; rw [hvals_e]; exact SymValEnv.insert_self _ _ _ _⟩
  have he_nsb := e0.noSymB; have he_nl := e0.noLoans; have he_cm := e0.canMove
  rw [he_val] at he_nsb he_nl he_cm; simp only [SymVal.hasNoSymB, SymVal.hasLoans, SymVal.canMove] at he_nsb he_nl he_cm
  have hfr_in : inner.containsSym σ' = false := by
    have h := (hnot_valSym σ e0 (Or.inl hσ_symB) hg_wit σ' (.head _)).1; simp only [he_val, SymVal.containsSym] at h; exact h
  have hfr_inn_full : e0.inner.containsPlainSym σ' = false := (hnot_valSym σ e0 (Or.inl hσ_symB) hg_wit σ' (.head _)).2
  let s_in : SymBInnerSnap := match e0.inner with | .fields [s] => s | _ => .none
  have hs_in_rel : ((e0.inner = .none ∧ s_in = .none) ∨ e0.inner = .fields [s_in]) ∧
      (innerTy.hasBorrows = false → s_in.isAllNone = true) ∧ s_in.containsPlainSym σ' = false := by
    rcases hinn_e0 with hnone | ⟨s₀, hfs, hnb⟩
    · simp only [s_in, hnone]; exact ⟨Or.inl ⟨rfl, rfl⟩, fun _ => rfl, rfl⟩
    · simp only [s_in, hfs]; exact ⟨Or.inr rfl, hnb, eadt_symBInnerSnap_containsPlainSym_fields_mem (.head _) (hfs ▸ hfr_inn_full)⟩
  have hBind_in : ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ inner →
      SymBindingCoherent sc.env sc.ctx sc.bridge wit.Γ wit.vals_symB σ₀ τ₀ := fun σ₀ τ₀ hs =>
    hcoh.symBPlainSymCoherent σ e0 hσ_symB hg_wit (Or.inl (inshr_symValContainsSymTy_to_upper (by rw [he_val]; exact .box hs)))
  have hval : (SymVal.symB σ (.box innerTy)).hasNoSymB = false →
      ∀ F_h τ_h v_sub, (ovsStripPatternsCore τ_h).eqUpToErasedRegions (ovsStripPatternsCore (.box innerTy)) = true →
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h (.symB σ (.box innerTy)) τ_h v_sub ⊢@{IProp GF}
        ∃ Γ' Γ_symB',
          let vals_symB' : SymValEnv sc.ctx := { wit.vals_symB with sym := fun s τ => if s ∈ [σ'] then env'.vals s τ else wit.vals_symB s τ }
          ⌜(∀ s ∉ [σ'], Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) ∧
           (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → SymBindingCoherent sc.env sc.ctx sc.bridge Γ' env'.vals s₀ τ₀) ∧
           (∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b w →
             ∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier τ_b) (heq : sc.ctx.carrier e.origTy = sc.ctx.carrier τ_b),
               Γ_symB'.get? σ₀ = some e ∧ e.origTy = τ_b ∧ env'.vals σ₀ τ_b = some a_l1 ∧
               EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' e.valSym e.origTy (cast heq.symm a_l1)) ∧
           (∀ σ_b e σ₀ τ₀, σ_b ∈ [σ'] → Ω'.containsSymB σ_b → Γ_symB'.get? σ_b = some e →
             (SymValContainsSymTy σ₀ τ₀ e.valSym ∨ SymBInnerContainsSymTy σ₀ τ₀ e.inner) →
             SymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' σ₀ τ₀) ∧
           (∀ σ_b e, σ_b ∈ [σ'] → Ω'.containsSymB σ_b → Γ_symB'.get? σ_b = some e →
             SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' e.inner e.valSym e.origTy) ∧
           (∀ o L' ℓ_p, valSymBShrFracSum o Γ_symB' L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p (.symB σ (.box innerTy))) ∧
           (∀ s e, (Ω'.containsSymB s ∨ s ∈ wit.complSyms) → Γ_symB'.get? s = some e →
             (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
             (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true))⌝ ∗
          OwnValLoanFrac sc.env wit.L Γ' Γ_symB' wit.S γt F_h w τ_h v_sub := fun _ F_h τ_h v_sub heq_ty => by
    obtain ⟨innerTy₂, hstrip, heq_in⟩ := eadt_eqUpToErasedRegions_box_right heq_ty
    refine (OwnValLoanFrac_symB_of_get?_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h σ (.box innerTy) τ_h v_sub hg_wit).1.trans ?_
    rw [he_val, horig_e0]; iintro ⟨Hfrac_box, Hin_box⟩
    ihave Hbox_sub := (ownValLoanFrac_stripPatterns_mp (.box inner) (by simp) τ_h v_sub) $$ Hfrac_box
    ihave Hin_sub : OwnSymBInner sc.env wit.L wit.Γ wit.Γ_symB wit.S γt s_in inner innerTy $$ [Hin_box]
    · rcases hs_in_rel.1 with ⟨h1, h2⟩ | h1
      · rw [h1] at Hin_box; rw [h2]; iapply (OwnSymBInner_none_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt inner innerTy).2; itrivial
      · rw [h1] at Hin_box; iapply (OwnSymBInner_fields_box_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt s_in inner innerTy).1; iexact Hin_box
    rw [hstrip] at Hbox_sub; cases v_sub with
    | _ => irevert Hbox_sub; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | box p_heap inner_v =>
      ihave Hbox_in := (OwnValLoanFrac_box_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt e0.fracMap inner innerTy₂ p_heap inner_v).1 $$ Hbox_sub
      icases (expandSymB_step1_inShr hbcoh hcoh [σ'] e0.fracMap.atInner F_h.atInner σ' innerTy innerTy₂ inner s_in inner_v
        (cast (sc.ctx.carrier_box innerTy) a_box_l1) wit.Γ wit.Γ_symB (fun _ _ => ⟨rfl, rfl⟩) (.head _) (hnot_comp σ' (.head _)).2
        he_nsb he_nl he_cm (fun s hs => by simp at hs; subst hs; exact hfr_in) hBind_in
        (fun hbf => by rw [hbox_bor] at hbf; cases hbf) heq_in hev_in) $$ [Hbox_in Hin_sub] with
        ⟨%Γ', %Γ_symB', %⟨hpres1, hbt, hbf⟩, Hnew_in⟩
      · iframe Hbox_in Hin_sub
      let vals_symB' : SymValEnv sc.ctx := { wit.vals_symB with sym := fun s τ => if s ∈ [σ'] then env'.vals s τ else wit.vals_symB s τ }
      have hvals_ns : ∀ s ∉ [σ'], ∀ τ₀, vals_symB' s τ₀ = wit.vals_symB s τ₀ := fun s hs τ₀ => by simp [vals_symB', hs]
      have hpres : ∀ s ∉ [σ'], Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hs => hpres1 s fun h => hs (by simp [h])
      have hstat_gh : ∀ ℓ, (Ω'.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ = (Ω.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ :=
        fun ℓ => by simp [SymState.withGhostStaticLoans, SymState.getStaticLoan?, hpure.1]
      have hfind_gh : ∀ {ℓ : LLBC.Loan} {t_l : SymReadTarget} {snap : SymVal}, t_l.isHoleTarget = true →
          t_l.read? (Ω.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap) →
          ∃ (t' : SymReadTarget) (snap' : SymVal), findLoanShr? (Ω'.withGhostStaticLoans wit.extShrLoans) ℓ = some t' ∧ t'.isHoleTarget = true ∧
            t'.read? (Ω'.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap') ∧
            (snap' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug (.symB σ (.box innerTy)) ∧ snap' = C_sub.plug w ∧
              ∀ s ∈ symsInCtx C_sub, s ∈ (Ω.withGhostStaticLoans wit.extShrLoans).allSyms) := fun ht_l hr_l => by
        rw [SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht_l] at hr_l
        obtain ⟨t', snap', hf', ht', hr', hor⟩ := hpure.2.2.2.2.2.2.2.2 hwf'.partialWF ht_l hr_l
        exact ⟨t', snap', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω' wit.extShrLoans ℓ ht').mpr hf', ht',
          (SymState.withGhostStaticLoans_readTarget_read? Ω' wit.extShrLoans ht').trans hr',
          hor.imp id fun ⟨C_s, h1, h2, h3⟩ => ⟨C_s, h1, h2, fun s hs => by simpa [SymState.allSyms, SymState.withGhostStaticLoans] using h3 s hs⟩⟩
      have h_hole_gh : ∀ (τ_s : SymTy) (a_s : sc.ctx.carrier τ_s),
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' (.symB σ (.box innerTy)) τ_s a_s →
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' w τ_s a_s :=
        evalSymVal_symOrSymB_box_hole (Or.inr rfl)
          ((hvals_ns σ (fun hm => by simp at hm; exact hne_σ hm.symm) (.box innerTy)).trans
            ((hsbLeaf.1 σ hσ_mem (.box innerTy)).trans hev_box))
          (by simp [vals_symB', hvals_e]; exact SymValEnv.insert_self _ _ _ _)
      iexists Γ', Γ_symB'; isplitr
      · ipureintro; rw [← hΩ'_eq]; refine ⟨hpres, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s₀ τ₀ hs; simp only [w, SymVal.mkSym, hbox_bor, ↓reduceIte, symValContainsSymTy] at hs
        · intro σ₀ τ_b hs; simp only [w, SymVal.mkSym, hbox_bor, ↓reduceIte, symValContainsSymBTy] at hs
          rcases hs with ⟨rfl, rfl⟩
          obtain ⟨_, e_new, hg_new, hv_new, ho_new, _, _⟩ := hbt hbox_bor
          have hev_eq : env'.vals σ' innerTy = some (cast (sc.ctx.carrier_box innerTy) a_box_l1) := by
            rw [hvals_e]; exact SymValEnv.insert_self _ _ _ _
          have hev_new := evalSymVal_replaceWithVal_inShr_pres hstat_gh hfind_gh
            (fun snap ⟨ℓ, t_l, ht_l, hr⟩ s hs τ₀ => hvals_ns s (fun hm => hfresh ((mem_allSyms_iff_containsSym Ω s).mpr (by
              simp only [List.mem_singleton] at hm; subst hm
              rw [SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht_l] at hr
              exact inshr_symReadTarget_read?_containsSym hr (by simp [SymVal.containsSym, hs])))) τ₀)
            h_hole_gh hev_in (fun s hs _ => hvals_ns s fun hm => by simp at hm; subst hm; rw [hfr_in] at hs; cases hs) (fun _ _ => rfl)
          exact ⟨e_new, cast (sc.ctx.carrier_box innerTy) a_box_l1, congrArg sc.ctx.carrier ho_new, hg_new, ho_new, hev_eq,
            by simpa [hv_new, ho_new] using hev_new⟩
        · intro σ_b e σ₀ τ₀ hm _ hg hor
          have heqb : σ_b = σ' := by simpa using hm
          subst heqb; obtain ⟨_, e', hg', hv', _, _, his'⟩ := hbt hbox_bor; rw [hg'] at hg; cases hg
          have hco0 : SymBindingCoherent sc.env sc.ctx sc.bridge wit.Γ wit.vals_symB σ₀ τ₀ := by
            rcases hor with hv_or | hi_or
            · refine hcoh.symBPlainSymCoherent σ e0 hσ_symB hg_wit (Or.inl ?_)
              rw [he_val]; exact .box (hv' ▸ hv_or)
            · refine hcoh.symBPlainSymCoherent σ e0 hσ_symB hg_wit (Or.inr ?_)
              rcases hs_in_rel.1 with ⟨_, hsnone⟩ | hfields
              · rw [his', hsnone] at hi_or; cases hi_or
              · rw [hfields]; exact ⟨s_in, .head _, his' ▸ hi_or⟩
          have hne_σ' : σ₀ ≠ σ' := fun heq => by
            subst heq; rcases hor with hv_or | hi_or
            · have h1 := sb_containsSymTy_containsSym (inshr_symValContainsSymTy_to_upper hv_or)
              rw [hv', hfr_in] at h1; cases h1
            · have h1 := SymBInnerContainsSymTy.containsPlainSym hi_or
              rw [his', hs_in_rel.2.2] at h1; cases h1
          exact eadt_symBindingCoherent_congr (hpres σ₀ fun hm' => hne_σ' (by simpa using hm')).1
            (fun τ_x => hvals_ns σ₀ (fun hm' => hne_σ' (by simpa using hm')) τ_x) hco0
        · intro σ_b e hm _ hg
          have heqb : σ_b = σ' := by simpa using hm
          subst heqb; obtain ⟨_, e', hg', hv', ho', _, his'⟩ := hbt hbox_bor; rw [hg'] at hg; cases hg
          have hc_old : SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB s_in inner innerTy := by
            have hc0 := hcoh.symBInnerCoherent σ e0 hσ_symB hg_wit
            rcases hs_in_rel.1 with ⟨_, hsnone⟩ | hfields
            · rw [hsnone, SymBInnerCoherent.eq_def]; trivial
            · rw [hfields, he_val, horig_e0] at hc0; rw [SymBInnerCoherent.eq_def] at hc0; exact hc0
          rw [hv', ho', his']
          exact symBInnerCoherent_replaceWithVal_inShr_pres hstat_gh hfind_gh
            (fun snap ⟨ℓ, t_l, ht_l, hr⟩ s hs τ₀ => hvals_ns s (fun hm' => hfresh ((mem_allSyms_iff_containsSym Ω s).mpr (by
              simp only [List.mem_singleton] at hm'; subst hm'
              rw [SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht_l] at hr
              exact inshr_symReadTarget_read?_containsSym hr (by simp [SymVal.containsSym, hs])))) τ₀)
            h_hole_gh (fun _ _ => rfl) s_in inner innerTy
            (fun u hu hm' => hvals_ns u (fun hm'' => by simp at hm''; subst hm''; rw [hs_in_rel.2.2] at hu; cases hu)) hc_old
        · intro o L' ℓ_p
          refine valSymBShrFracSum_expandSymBBox_eq o L' ℓ_p wit.Γ_symB Γ_symB' σ σ' innerTy hg_wit he_val hs_in_rel.1 ?_
          obtain ⟨_, e', hg', hv', hf', _⟩ := hbt hbox_bor; exact Or.inl ⟨hbox_bor, e', hg', hv', hf'⟩
        · intro s e hc hg; rcases hc with hΩ' | hcm
          · rcases hcb_back s hΩ' with hm | ⟨hns, hΩ⟩
            · simp only [List.mem_singleton] at hm; subst hm
              obtain ⟨_, e', hg', hv', _, _, his'⟩ := hbt hbox_bor; rw [hg'] at hg; cases hg
              refine ⟨fun ℓ hl => (hpin_w.2.2.2.1 σ e0 (Or.inl hσ_symB) hg_wit).1 ℓ
                (eadt_sym_containsBorrowShrRes_sub (Or.inl he_val) ℓ (hv' ▸ hl)), fun ℓ hl => ?_⟩
              apply (hpin_w.2.2.2.1 σ e0 (Or.inl hσ_symB) hg_wit).2 ℓ
              rcases hs_in_rel.1 with ⟨_, hsnone⟩ | hfields
              · rw [his', hsnone] at hl; rcases hl with h1 | h1 <;> simp at h1
              · rw [hfields]
                rcases hl with h1 | h1
                · rw [his', symBInnerSnap_containsLoanShr_false] at h1; cases h1
                · exact Or.inr (eadt_symBInnerSnap_containsBorrowShrRes_fields_mem (.head _) (his' ▸ h1))
            · rw [(hpres s fun h => hns (by simp [h])).2] at hg; exact hpin_w.2.2.2.1 s e (Or.inl hΩ) hg
          · exact hpin_w.2.2.2.1 s e (Or.inr hcm) ((hpres s fun h => (hnot_comp s (by simp [h])).1 hcm).2.symm.trans hg)
      · iapply (ownValLoanFrac_stripPatterns_mpr w ⟨fun _ _ => ⟨fun h => by cases h, fun h => by cases h⟩,
          fun _ _ h => by cases h, fun _ h => by cases h, fun _ h => by cases h, fun _ _ h => by cases h⟩ τ_h (.box p_heap inner_v)).comp ?_
        rw [hstrip]; iapply (OwnValLoanFrac_box_iff sc.env wit.L Γ' Γ_symB' wit.S γt F_h (SymVal.mkSym σ' innerTy) innerTy₂ p_heap inner_v).2
        iexact Hnew_in
  have hdag_lift : ReplaceTargetDagLift sc wit pred rep (wit.slotRes.precomp (boxSlotResKey σ σ')) env' := fun Γ' Γ_symB' => by
    have hfresh_abs : ∀ A ∈ Ω₁.abs, ∀ p ∈ absInKeys A ++ absOutKeys A, ∀ r, p.1 ≠ .proj σ' r := fun A hA p hp r heq => by
      have hm_keys : ∃ B ∈ Ω.abs, p ∈ absInKeys B ++ absOutKeys B := by
        cases t with | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA; exact ⟨A, hA, hp⟩
        | absHole aid idx C =>
          rcases inshr_absHole_replace_cases_any hlook (hnonHole aid idx C rfl) (Or.inr ⟨σ, .box innerTy, rfl⟩) hupd with
            ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩
          · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
            have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
            rcases List.mem_cons.mp (hpΩ₁.subset hA) with rfl | hrem
            · refine ⟨A₀, List.mem_of_find?_eq_some hfa, ?_⟩
              obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ_b (C_in.plug (.symB σ (.box innerTy)))) (.borrowMut ℓ_b (C_in.plug w)) he₀
              rcases List.mem_append.mp hp with h1 | h2
              · obtain ⟨e, he, hke⟩ := List.mem_flatMap.mp h1; rw [hset_eq] at he; simp only [List.mem_append, List.mem_cons] at he
                rcases he with ha | rfl | hb; exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ ha), hke⟩)
                · simp [absInKeysOfEntry] at hke
                · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, hA_eq ▸ List.mem_append_right _ hb, hke⟩)
              · obtain ⟨e, he, hke⟩ := List.mem_flatMap.mp h2; rw [hset_eq] at he; simp only [List.mem_append, List.mem_cons] at he
                rcases he with ha | rfl | hb; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ ha), hke⟩)
                · simp [absOutKeysOfEntry] at hke; rw [← hke] at heq; cases heq
                · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hA_eq ▸ List.mem_append_right _ hb, hke⟩)
            · exact ⟨A, hpΩ.symm.subset (.tail _ hrem), hp⟩
          · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
            have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
            rcases List.mem_cons.mp (hpΩ₁.subset hA) with rfl | hrem
            · refine ⟨A₀, List.mem_of_find?_eq_some hfa, ?_⟩
              obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.loanShr ℓ_b (C_in.plug (.symB σ (.box innerTy)))) (.loanShr ℓ_b (C_in.plug w)) he₀
              rcases List.mem_append.mp hp with h1 | h2
              · obtain ⟨e, he, hke⟩ := List.mem_flatMap.mp h1; rw [hset_eq] at he; simp only [List.mem_append, List.mem_cons] at he
                rcases he with ha | rfl | hb; exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ ha), hke⟩)
                · simp [absInKeysOfEntry] at hke
                · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, hA_eq ▸ List.mem_append_right _ hb, hke⟩)
              · obtain ⟨e, he, hke⟩ := List.mem_flatMap.mp h2; rw [hset_eq] at he; simp only [List.mem_append, List.mem_cons] at he
                rcases he with ha | rfl | hb; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ ha), hke⟩)
                · simp [absOutKeysOfEntry] at hke
                · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hA_eq ▸ List.mem_append_right _ hb, hke⟩)
            · exact ⟨A, hpΩ.symm.subset (.tail _ hrem), hp⟩
      obtain ⟨B, hB, hpB⟩ := hm_keys
      have ⟨e, he, hke⟩ : ∃ e ∈ B.entries, p ∈ absInKeysOfEntry e ∨ p ∈ absOutKeysOfEntry e := by
        rcases List.mem_append.mp hpB with h1 | h2
        · obtain ⟨e, he, hk⟩ := List.mem_flatMap.mp h1; exact ⟨e, he, Or.inl hk⟩
        · obtain ⟨e, he, hk⟩ := List.mem_flatMap.mp h2; exact ⟨e, he, Or.inr hk⟩
      have hsym_m : σ' ∈ Ω.allSyms := (mem_allSyms_iff_containsSym Ω σ').mpr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, by
        rcases hke with hke | hke <;> cases e <;> simp [absInKeysOfEntry, absOutKeysOfEntry, AbsProjEntry.containsSym] at hke ⊢
        all_goals (try (obtain ⟨_, _, _, _, hk⟩ := hke; rw [← hk] at heq; cases heq; simp)); all_goals (try (rw [← hke] at heq; cases heq))⟩⟩))
      exact hfresh hsym_m
    have halign₁ : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans) ∧ (∀ r ∈ e.regions, innerTy.containsRegion r = true) := fun A hA e he hs ha => by
      have hm₀ : ∃ A₀ ∈ Ω.abs, e ∈ A₀.entries := by
        cases t with | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA; exact ⟨A, hA, he⟩
        | absHole aid idx C =>
          rcases inshr_absHole_replace_cases_any hlook (hnonHole aid idx C rfl) (Or.inr ⟨σ, .box innerTy, rfl⟩) hupd with
            ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩
          all_goals
            have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid rfl)
            have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
            rcases List.mem_cons.mp (hpΩ₁.subset hA) with rfl | hrem
            · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx _ _ he₀
              rw [hset_eq] at he; simp only [List.mem_append, List.mem_singleton] at he
              rcases he with (hl | rfl) | hr
              · exact ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl)⟩
              · simp [AbsProjEntry.symId?] at hs
              · exact ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_right _ hr⟩
            · exact ⟨A, hpΩ.symm.subset (.tail _ hrem), he⟩
      obtain ⟨A₀, hA₀, hm₀⟩ := hm₀; exact halign A₀ hA₀ e hm₀ hs ha
    have hproj_after : ProjSlotTyCoherent { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymBoxInEntries σ σ' innerTy A.entries } } := by
      rw [← hΩ'_eq, hΩ'_eq]
      refine projSlotTyCoherent_expandProj_any (Or.inr ⟨σ, .box innerTy, rfl⟩) (sym_fresh_singleton_elim hfresh) hlook huniq hnonHole hupd
        hw_f.2.2.2.2.2.2.2.1 hw_f.2.2.2.2.2.2.1 (projSlotTyCoherent_replaceTarget_any (sym_fresh_singleton_elim hfresh) (Or.inr ⟨σ, .box innerTy, rfl⟩)
          hw_f.2.2.2.2.2.2.1 hw_f.2.2.2.2.2.2.2.1 hlook huniq hnonHole hupd hproj)
        pred rep hpred_p fun e hp e' hm => by
          cases e with | projLoans _ _ R => dsimp only [rep] at hm; split at hm <;> simp at hm; rename_i hc; subst hm
            exact ⟨σ', innerTy, R.filter (innerTy.containsRegion ·), rfl, .head _, by
              have hbt : innerTy.hasBorrows = true := (Bool.and_eq_true _ _).mp hc |>.1
              simp [w, SymVal.mkSym, hbt, symValContainsSymBTy]⟩
          | _ => cases hp
    have hproj_b : ∀ A ∈ Ω₁.abs, ∀ bt R r, .projLoans σ (.box bt) R ∈ A.entries → r ∈ R →
        (SymTy.box bt).giveBackSlotTy? [r] = innerTy.giveBackSlotTy? [r] := fun A hA bt R r hm hr => by
      have hm₀ : ∃ A₀ ∈ Ω.abs, .projLoans σ (.box bt) R ∈ A₀.entries := by
        cases t with | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA; exact ⟨A, hA, hm⟩
        | absHole aid idx C =>
          rcases inshr_absHole_replace_cases_any hlook (hnonHole aid idx C rfl) (Or.inr ⟨σ, .box innerTy, rfl⟩) hupd with
            ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩
          all_goals
            have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid rfl)
            have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
            rcases List.mem_cons.mp (hpΩ₁.subset hA) with rfl | hrem
            · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx _ _ he₀
              rw [hset_eq] at hm; simp only [List.mem_append, List.mem_singleton] at hm
              rcases hm with (hl | hno) | hr; exact ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl)⟩
              · cases hno
              · exact ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_right _ hr⟩
            · exact ⟨A, hpΩ.symm.subset (.tail _ hrem), hm⟩
      obtain ⟨A₀, hA₀, hmem₀⟩ := hm₀
      obtain ⟨⟨bt', hbt', _, heq⟩, hal_r⟩ := halign A₀ hA₀ _ hmem₀ rfl rfl
      injection hbt' with hbt_eq; cases hbt_eq
      have hgb := inshr_giveBackSlotTy?_eq_of_eqUpToRegions hnonHole hlook hproj hA₀ hmem₀ (fun ρ hρ => by simpa [SymTy.containsRegion] using hal_r ρ hρ) heq hr
      simpa [SymTy.giveBackSlotTy?] using hgb
    have hmain := expandAdt_prePackBoxBacks (env := sc.env) (ctx := sc.ctx) (bridge := sc.bridge) (MSpecs := sc.MSpecs)
      (L := wit.L) (Γ := Γ') (Γ_symB := Γ_symB') (S := wit.S) (γt := γt) (slotRes := wit.slotRes) (U := wit.U)
      (ectx := wit.ectx) (edges := wit.edges) (F_abs := wit.F_abs) (Ω₁ := Ω₁)
      (env_exec := env_exec.withVals (fun _ => env'.vals)) σ σ' innerTy hne_σ hfresh_abs halign₁ hproj_b hproj_after
    have henv_eq : prePackBoxBacks sc.ctx Ω₁.abs σ σ' innerTy (env_exec.withVals (fun _ => env'.vals)) = env' := by
      dsimp only [env']; rw [hfold_box, hfold_box, ← hfold_eq.2.1]
      congr 1; clear hfold_box hfold_eq; cases env_exec; simp only [SymExecEnv.withVals, SymExecEnv.insertVal]; congr 1; exact hvals_e.symm
    have hfabs_eq : (fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (wit.F_abs aid) | none => wit.F_abs aid) =
        (fun aid => match Ω₁.findAbs? aid with
          | some A => expandProjEntriesF (fun | .projLoans σ₀ (.box _) _ => σ₀ == σ | _ => false)
              (fun | .projLoans _ _ R => let Rᵢ := R.filter (innerTy.containsRegion ·); if innerTy.hasBorrows && !Rᵢ.isEmpty then [.projLoans σ' innerTy Rᵢ] else [] | _ => []) A.entries (wit.F_abs aid)
          | none => wit.F_abs aid) := rfl
    rw [henv_eq, hfabs_eq] at hmain; simpa [← hΩ'_eq] using hmain
  have hfr_backs : ∀ aid, Ω₁.AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty sc.ctx) := by
    dsimp only [env']; rw [hfold_box]
    exact eadt_fr_backs_of_foldl_preMapBack_any (Or.inr ⟨σ, .box innerTy, rfl⟩) hlook huniq hnonHole hupd boxFn _ env_exec rfl hfr_backs_orig
  have hw_all_syms : ∀ s, w.containsSym s = true → s ∈ [σ'] := fun s hs => by
    cases hb_in : innerTy.hasBorrows <;> simp [w, SymVal.mkSym, hb_in, SymVal.containsSym] at hs; simp [hs]
  icases (CharonStateInterpBody_replaceTarget_any sc hbcoh delta γt γf fr Ω Ω₁ env_exec env' wit pred rep hpred_p hrep_p hrep_b
    (sym_fresh_singleton_elim hfresh) hnot_comp (Or.inr ⟨σ, rfl⟩) (Or.inl ⟨innerTy, rfl⟩)
    rfl (fun _ => rfl) (fun _ => rfl) hw_f.1 hw_f.2.1 hw_f.2.2.1 hw_f.2.2.2.2.1 (fun _ _ h => by cases h)
    hw_f.2.2.2.2.2.2.1 hw_f.2.2.2.2.2.2.2.1 hw_all_syms hw_f.2.2.2.1
    (fun o L' ℓ_p => ⟨by rw [valShrFracSum.eq_def], fun F₀ => ⟨by rw [valShrFracSum.eq_def], by rw [valResFracSum.eq_def]⟩⟩)
    (fun o L' ℓ_p F₀ => ⟨by rw [valShrFracSum.eq_def]; cases hb : innerTy.hasBorrows <;> simp [w, SymVal.mkSym, hb, valShrFracSum.eq_def],
      by rw [valResFracSum.eq_def]; cases hb : innerTy.hasBorrows <;> simp [w, SymVal.mkSym, hb, valResFracSum.eq_def]⟩)
    hlook huniq hnonHole habs_pt (fun s₀ e₀ hc hg s hs => hnot_valSym s₀ e₀ (Or.inl hc) hg s hs)
    hupd (wit.slotRes.precomp (boxSlotResKey σ σ')) (fun _ _ _ => rfl)
    ⟨rfl, rfl, hfr_backs, hnot_σ', hstat_eq_v⟩
    (hΩ'_eq ▸ hwf') hmut_c hmut₁_c h_hole_new h_hole_old hbr3 (fun _ h => by cases h)
    (fun h => by simp [SymVal.hasNoSymB] at h) hval hdag_lift
    extPin₁ extPin₂ (fun h => by
      simpa [← hΩ'_eq] using hextPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired h)) $$ Hbody with
    ⟨%wit', Hbody'⟩
  imodintro; iframe Hframe Hpool; iexists env'; isplitl [Hψ]; · iexact Hψ
  iapply (CharonStateInterp_unfold sc γt γf fr Ω' env' extPin₂).2; iexists wit'; exact hΩ'_eq ▸ Hbody'

/-- Default-hook specialization of `CharonStateInterp_expandSymBBox_ext`. -/
theorem CharonStateInterp_expandSymBBox (sc : CharonStateCtx T GF Eff pc krate fd) (hbcoh : ExpandSymBEnvCoherent sc)
    (delta : ExpandAdtUpstreamDelta sc) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω₁ : SymState} {env_exec : SymExecEnv sc.ctx} {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy}
    (hlook : t.read? Ω = some (.symB σ (.box innerTy))) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) (hfresh : Ω.SymFresh σ')
    (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans ∧ (SymTy.box bt).eqUpToRegions (.box innerTy) = true) ∧
      (∀ ρ ∈ e.regions, innerTy.containsRegion ρ = true))
    (hupd : t.replaceWithVal? Ω (.box (SymVal.mkSym σ' innerTy)) = some Ω₁)
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF} :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymBoxInEntries σ σ' innerTy A.entries } }
    CharonStateInterp sc γt γf fr Ω env_exec -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match env_exec.vals σ (.box innerTy) with | some a_box => pure (prePackBoxBacks sc.ctx Ω₁.abs σ σ' innerTy (env_exec.insertVal σ' innerTy (cast (sc.ctx.carrier_box innerTy) a_box))) | none => Aeneas.ITree.ub "missing symB box") Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  CharonStateInterp_expandSymBBox_ext sc hbcoh delta _ _ γt γf fr hlook huniq hnonHole hfresh halign hupd (fun _ _ _ _ _ _ _ _ _ _ => trivial)

/-- Phase-2 `LUpd1` soundness for `ReorgOneWithEnv.expandSymBTuple` with `{extPin}` (arbitrary `.loanShr` nesting). -/
theorem CharonStateInterp_expandSymBTuple_ext (sc : CharonStateCtx T GF Eff pc krate fd) (hbcoh : ExpandSymBEnvCoherent sc)
    (delta : ExpandAdtUpstreamDelta sc) (extPin₁ extPin₂ : CharonExtPinHook T GF sc) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω₁ : SymState} {env_exec : SymExecEnv sc.ctx} {t : SymLoanTarget} {σ : SymId} {elemTys : List SymTy} {σs : List SymId}
    (hlook : t.read? Ω = some (.symB σ (.tuple elemTys))) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlen : σs.length = elemTys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans ∧ (SymTy.tuple ts').eqUpToRegions (.tuple elemTys) = true) ∧
      (∀ ρ ∈ e.regions, (SymTy.tuple elemTys).containsRegion ρ = true))
    (hupd : t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) = some Ω₁)
    (hextPin : let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } }
      let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.tuple _) _ => σ₀ == σ | _ => false
      let rep : AbsProjEntry → List AbsProjEntry := fun e => (σs.zip elemTys).filterMap fun (σᵢ, tᵢ) => let Rᵢ := e.regions.filter (tᵢ.containsRegion ·); if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet slotRes',
        (∀ k τ a, (∀ s ∈ σs, ∀ r, k ≠ .proj s r) → slotRes' k τ a = slotRes k τ a) →
        extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extPin₂ Ω' L S slotRes' U edges ectx (fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (F_abs aid) | none => F_abs aid) shrReqs extRet)
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF} :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } }
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match env_exec.vals σ (.tuple elemTys) with | none => Aeneas.ITree.ub "missing symB tuple"
       | some a_tup => let tup := cast (sc.ctx.carrier_tuple elemTys) a_tup; match bindSymsRightProd? sc.ctx σs elemTys tup env_exec.vals with | some Γ' => pure (prePackTupleBacks sc.ctx Ω₁.abs σ σs elemTys tup (env_exec.withVals (fun _ => Γ'))) | none => Aeneas.ITree.ub "tuple arity mismatch") Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂) := by
  intro Ω'
  let w := SymVal.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
  unfold LUpd1 LUpd; iintro Hst Hwp Hframe Hpool
  icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hst with ⟨%wit0, Hbody0⟩
  icases (CharonStateInterpBody_peek_pure sc γt γf fr Ω env_exec wit0 extPin₁) $$ Hbody0 with ⟨%⟨hwf, hcoh0, _, _, _⟩, Hbody0⟩
  obtain ⟨_, a_tup_l1, _, _, hev_tup, _⟩ := eadt_evalSymVal_symB_of_coh sc wit0 hcoh0 hlook hnonHole (fun _ h => by cases h)
  let origTup := cast (sc.ctx.carrier_tuple elemTys) a_tup_l1
  obtain ⟨Γ_l1', hbind'⟩ := eadt_bindSymsRightProd?_some_of_length (ctx := sc.ctx) σs elemTys origTup env_exec.vals hlen
  dsimp only; rw [hev_tup]; dsimp only; rw [hbind', wpWith_pure]; imod Hwp with Hψ
  let env' := prePackTupleBacks sc.ctx Ω₁.abs σ σs elemTys origTup (env_exec.withVals (fun _ => Γ_l1'))
  icases (CharonStateInterpBody_evacuateForExpand sc γt γf fr Ω env_exec wit0 (σs := σs) hfresh extPin₁) $$ Hbody0 with ⟨%wit, %⟨hnot_comp, hnot_valSym⟩, Hbody⟩
  icases (CharonStateInterpBody_peek_pure sc γt γf fr Ω env_exec wit extPin₁) $$ Hbody with ⟨%⟨_, hcoh, hproj, hpin_w, hfr_backs_orig⟩, Hbody⟩
  icases (eadt_peek_sbLeaf sc γt γf fr Ω env_exec wit extPin₁) $$ Hbody with ⟨%hsbLeaf, Hbody⟩
  obtain ⟨hσ_mem, hσ_symB⟩ := inshr_symB_contains_of_read? hnonHole hlook
  obtain ⟨e0, a_tup_l1', _, hg_wit, hev_tup', heval0⟩ := eadt_evalSymVal_symB_of_coh sc wit hcoh hlook hnonHole (fun _ h => by cases h)
  have ha_eq : a_tup_l1' = a_tup_l1 := Option.some.inj (hev_tup'.symm.trans hev_tup); subst ha_eq
  icases (delta.slotRes_tuple_ready γt γf fr Ω Ω₁ env_exec extPin₁ t σ elemTys σs
    hlook hlen hnodup hfresh hupd wit a_tup_l1 hev_tup') $$ Hbody with
    ⟨%slotRes', %⟨hslot_pres, hsr_erase', hpack_b⟩, Hbody⟩
  have hready_b := delta.symB_entry_ready γt Ω env_exec t σ (.tuple elemTys) none elemTys σs hwf hlook ⟨rfl, rfl, hlen⟩ hfresh wit hcoh hsbLeaf
  obtain ⟨horig_e0, _, ⟨fs, he_val, hflen, hpl_in⟩, hinn_e0⟩ := hready_b.2 e0 hg_wit
  have hev_tup_ok : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB (.tuple fs) (.tuple elemTys) a_tup_l1 := by
    rw [← horig_e0, ← he_val]; exact heval0
  have hev_tup_fields := evalSymValTuple_adts_of_symB.1 hev_tup_ok
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' := hwf.reorgOne (.expandSymBTuple hlook huniq hnonHole hlen hnodup hfresh halign hupd)
  have htup_bor : (SymTy.tuple elemTys).hasBorrows = true := eadt_symB_hasBorrows_of_wf hwf hlook hnonHole
  have hw_bor : w.hasBorrows = true := by
    rw [SymTy.hasBorrows.eq_def, List.any_eq_true] at htup_bor
    obtain ⟨⟨ty_b, hmem_b⟩, _, hbt⟩ := htup_bor
    obtain ⟨i, hg_b⟩ := List.mem_iff_getElem?.mp hmem_b
    have hi : i < elemTys.length := (List.getElem?_eq_some_iff.mp hg_b).1
    have hsi : i < σs.length := by omega
    have hty_eq : elemTys[i] = ty_b := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hg_b)
    have hm_zip : (σs[i], elemTys[i]) ∈ σs.zip elemTys := eadt_mem_zip_of_getElem? (List.getElem?_eq_getElem hsi) (List.getElem?_eq_getElem hi)
    rw [SymVal.hasBorrows.eq_def, List.any_eq_true]
    exact ⟨⟨SymVal.mkSym σs[i] elemTys[i], List.mem_map.mpr ⟨(σs[i], elemTys[i]), hm_zip, rfl⟩⟩,
      List.mem_attach _ _, by simp [SymVal.mkSym, hty_eq, hbt, SymVal.hasBorrows]⟩
  let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.tuple _) _ => σ₀ == σ | _ => false
  let rep : AbsProjEntry → List AbsProjEntry := fun e => (σs.zip elemTys).filterMap fun (σᵢ, tᵢ) =>
    let Rᵢ := e.regions.filter (tᵢ.containsRegion ·); if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
  have hstep_eq : ∀ es, expandSymTupleInEntries σ σs elemTys es = es.flatMap fun e => if pred e then rep e else [e] := fun es => by
    induction es with | nil => rfl | cons e es ih => cases e with | projLoans σ₀ bt R => cases bt <;> simp [expandSymTupleInEntries, pred, rep, AbsProjEntry.regions, ih] | _ => simp [expandSymTupleInEntries, pred, ih]
  have hΩ'_eq : Ω' = { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } := by
    dsimp only [Ω']; congr 1; apply List.map_congr_left; intro A _; congr 1; exact hstep_eq A.entries
  have hpred_p : ∀ e, pred e = true → ∃ σ₀ τ rs, e = .projLoans σ₀ τ rs := fun e hp => by cases e with | projLoans _ _ _ => exact ⟨_, _, _, rfl⟩ | _ => cases hp
  have hrep_p : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ₀ τ rs, e' = .projLoans σ₀ τ rs := fun e _ e' hm => by
    obtain ⟨⟨_, _⟩, _, hs⟩ := List.mem_filterMap.mp hm; split at hs <;> cases hs; exact ⟨_, _, _, rfl⟩
  have hrep_b : ∀ e s, pred e = true → ∀ e' ∈ rep e, e'.containsSymB s = true → s ∈ σs := fun e s _ e' hm hc => by
    obtain ⟨⟨σᵢ, tᵢ⟩, hmz, hs⟩ := List.mem_filterMap.mp hm; split at hs <;> cases hs
    simp only [AbsProjEntry.containsSymB, beq_iff_eq] at hc; subst hc; exact (List.of_mem_zip hmz).1
  have hnotin : σ ∉ σs := fun hm => hfresh σ hm hσ_mem
  have hw_f := eadt_mkSym_val_facts σs elemTys hlen hnodup
  have hty_eq : (SymVal.symB σ (.tuple elemTys)).ty? = w.ty? := by
    rw [SymVal.ty?.eq_def]; exact (eadt_mkSymList_ty? σs elemTys hlen).symm
  have habs_pt : AbsTargetPointeePreserved Ω t w :=
    expandAdt_absTargetPointeePreserved_of_ty?_eq hty_eq (fun _ h => by cases h) (fun _ h => by cases h) hlook hnonHole
  have hcb_back := replaceWithVal?_containsSymB_back_any (Or.inr ⟨σ, .tuple elemTys, rfl⟩) hfresh
    hw_f.2.2.2.2.2.2.1 hlook huniq hnonHole hupd pred rep hpred_p hrep_p hrep_b
  have hpure := symExpand_replaceWithVal?_pure_any (ext := sc.ext) (krate := krate) pred rep hpred_p hrep_p
    (Or.inr ⟨σ, .tuple elemTys, rfl⟩) rfl (fun _ => rfl) (fun _ => rfl) hlook huniq hnonHole hw_f.1 hw_f.2.1 hw_f.2.2.1 hupd
  rw [← hΩ'_eq] at hcb_back hpure
  let tupFn : RegionAbs → Option (SlotValMap sc.ctx → SlotValMap sc.ctx) := fun A =>
    let regs := A.entries.flatMap fun | .projLoans σ₀ (.tuple _) R => if σ₀ == σ then R else [] | _ => []
    if regs.isEmpty then none else some fun m => regs.foldl (fun acc r => packActiveProjTuple sc.ctx σ r (σs.zip elemTys) (unpackRightProd sc.ctx elemTys origTup) acc) m
  have hfold_tup : ∀ xs e₀, prePackTupleBacks sc.ctx xs σ σs elemTys origTup e₀ =
      xs.foldl (fun acc A => match tupFn A with | none => acc | some f => acc.preMapBack A.id f) e₀ := fun xs e₀ => by
    dsimp only [prePackTupleBacks, tupFn]; induction xs generalizing e₀ with | nil => rfl | cons A xs ih =>
      dsimp only [List.foldl_cons]; split
      · rw [if_pos ‹_›]; exact ih _
      · rw [if_neg ‹_›]; exact ih _
  have hfold_vals : env'.vals = Γ_l1' := by
    dsimp only [env']; rw [hfold_tup]
    exact (eadt_foldl_if_preMapBack_env_eq tupFn Ω₁.abs (env_exec.withVals (fun _ => Γ_l1')) (env_exec.withVals (fun _ => Γ_l1')) rfl rfl rfl).1
  have hnot_σs : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ := fun s hs τ => by
    rw [hfold_vals]; exact (eadt_bindSymsRightProd?_pres_ne σs elemTys origTup env_exec.vals Γ_l1' s hs hbind').1 τ
  have hstat_eq_v : ∀ ℓ τ₀, env'.vals.stat ℓ τ₀ = env_exec.vals.stat ℓ τ₀ := fun ℓ τ₀ => by
    rw [hfold_vals]; exact eadt_bindSymsRightProd?_stat_eq σs elemTys origTup env_exec.vals Γ_l1' hbind' ℓ τ₀
  have hmut_c : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω → MutLoanSlotTyCoherent sc.env wit.L wit.U Ω' := fun h =>
    hΩ'_eq ▸ inshr_mutLoanSlotTyCoherent_replaceTarget_any sc (Or.inr ⟨σ, .tuple elemTys, rfl⟩)
      rfl (fun _ => rfl) (fun _ => rfl) hw_f.1 hw_f.2.1 hw_f.2.2.1 hlook huniq hnonHole hupd
      pred rep hpred_p hrep_p (Or.inr hw_bor) h
  have hmut₁_c : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω → MutLoanSlotTyCoherent sc.env wit.L wit.U Ω₁ := fun h =>
    inshr_mutLoanSlotTyCoherent_replaceTarget_any sc (Or.inr ⟨σ, .tuple elemTys, rfl⟩)
      rfl (fun _ => rfl) (fun _ => rfl) hw_f.1 hw_f.2.1 hw_f.2.2.1 hlook huniq hnonHole hupd
      (fun _ => false) (fun e => [e]) (fun _ hf => by cases hf) (fun _ hf => by cases hf) (Or.inr hw_bor) h
  have h_hole_new : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
        env'.vals (.symB σ (.tuple elemTys)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
        env'.vals w τ_sub a_sub := fun τ_sub a_sub hev =>
    evalSymVal_symOrSymB_tuple_hole (Or.inr rfl) hlen ((hnot_σs σ hnotin (.tuple elemTys)).trans hev_tup)
      (by rw [hfold_vals]; exact EnvBindsRightProd_of_bindSymsRightProd hnodup hbind') τ_sub a_sub hev
  have h_hole_old : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals (.symB σ (.tuple elemTys)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
        env'.vals w τ_sub a_sub :=
    evalSymVal_symOrSymB_tuple_hole (Or.inr rfl) hlen hev_tup (by rw [hfold_vals]; exact EnvBindsRightProd_of_bindSymsRightProd hnodup hbind')
  have h_hole_ghost : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans)
        { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ } (.symB σ (.tuple elemTys)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans)
        { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ } w τ_sub a_sub := fun τ_sub a_sub hev => by
    refine evalSymVal_symOrSymB_tuple_hole (Or.inr rfl) hlen ?_ ?_ τ_sub a_sub hev
    · simp [hnotin]; exact (hsbLeaf.1 σ hσ_mem (.tuple elemTys)).trans hev_tup
    · exact eadt_envBindsRightProd_congr_mem (fun s hs τ => by simp [hs])
        (by rw [hfold_vals]; exact EnvBindsRightProd_of_bindSymsRightProd hnodup hbind')
  have hbr3 := anonBranch3_wand_replace_of_symB_any sc hbcoh delta wit.L γt wit.slotRes slotRes' wit.U hfresh hnodup hlen
    hnot_σs rfl fun a_old hget =>
    ⟨cast (sc.ctx.carrier_tuple elemTys) a_old, fun _ => rfl, by
      have ha_eq : a_old = a_tup_l1 := Option.some.inj (hget.symm.trans hev_tup)
      subst ha_eq; rw [hfold_vals]; exact EnvBindsRightProd_of_bindSymsRightProd hnodup hbind'⟩
  have hfr_fs : ∀ f ∈ fs, ∀ s ∈ σs, f.containsSym s = false := fun f hf s hs => by
    have h := (hnot_valSym σ e0 (Or.inl hσ_symB) hg_wit s hs).1
    rw [he_val, SymVal.containsSym, List.any_eq_false] at h
    exact Bool.eq_false_iff.mpr fun hc => h ⟨f, hf⟩ (List.mem_attach _ _) hc
  have hfr_inn_full : ∀ s ∈ σs, e0.inner.containsPlainSym s = false := fun s hs => (hnot_valSym σ e0 (Or.inl hσ_symB) hg_wit s hs).2
  let ss_in : List SymBInnerSnap := match e0.inner with | .fields ss => ss | _ => List.replicate elemTys.length .none
  have hs_rel := eadt_symB_list_inner_rel hinn_e0 hfr_inn_full
  have hcoh_in : SymBInnerCoherentList sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB ss_in fs elemTys := by
    rcases hs_rel.1 with ⟨_, rfl⟩ | ⟨hfs, hlen_ss⟩
    · exact eadt_symBInnerCoherentList_replicate_none fs elemTys hflen
    · have hc0 := hcoh.symBInnerCoherent σ e0 hσ_symB hg_wit
      rw [hfs, he_val, horig_e0, SymBInnerCoherent.eq_def] at hc0; simpa [ovsStripPatternsCore, hlen_ss, hflen] using hc0
  have hval : (SymVal.symB σ (.tuple elemTys)).hasNoSymB = false →
      ∀ F_h τ_h v_sub, (ovsStripPatternsCore τ_h).eqUpToErasedRegions (ovsStripPatternsCore (.tuple elemTys)) = true →
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h (.symB σ (.tuple elemTys)) τ_h v_sub ⊢@{IProp GF}
        ∃ Γ' Γ_symB',
          let vals_symB' : SymValEnv sc.ctx := { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ }
          ⌜(∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) ∧
           (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → SymBindingCoherent sc.env sc.ctx sc.bridge Γ' env'.vals s₀ τ₀) ∧
           (∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b w →
             ∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier τ_b) (heq : sc.ctx.carrier e.origTy = sc.ctx.carrier τ_b),
               Γ_symB'.get? σ₀ = some e ∧ e.origTy = τ_b ∧ env'.vals σ₀ τ_b = some a_l1 ∧
               EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' e.valSym e.origTy (cast heq.symm a_l1)) ∧
           (∀ σ_b e σ₀ τ₀, σ_b ∈ σs → Ω'.containsSymB σ_b → Γ_symB'.get? σ_b = some e →
             (SymValContainsSymTy σ₀ τ₀ e.valSym ∨ SymBInnerContainsSymTy σ₀ τ₀ e.inner) →
             SymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' σ₀ τ₀) ∧
           (∀ σ_b e, σ_b ∈ σs → Ω'.containsSymB σ_b → Γ_symB'.get? σ_b = some e →
             SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' e.inner e.valSym e.origTy) ∧
           (∀ o L' ℓ_p, valSymBShrFracSum o Γ_symB' L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p (.symB σ (.tuple elemTys))) ∧
           (∀ s e, (Ω'.containsSymB s ∨ s ∈ wit.complSyms) → Γ_symB'.get? s = some e →
             (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
             (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true))⌝ ∗
          OwnValLoanFrac sc.env wit.L Γ' Γ_symB' wit.S γt F_h w τ_h v_sub := fun _ F_h τ_h v_sub heq_ty => by
    obtain ⟨elems₂, hstrip, hlen₂, heq_elems⟩ := eadt_eqUpToErasedRegions_tuple_right heq_ty
    refine (OwnValLoanFrac_symB_of_get?_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h σ (.tuple elemTys) τ_h v_sub hg_wit).1.trans ?_
    rw [he_val, horig_e0]; iintro ⟨Hfrac, Hin⟩
    ihave Hfrac_s := (ownValLoanFrac_stripPatterns_mp (.tuple fs) (by simp) τ_h v_sub) $$ Hfrac
    ihave Hin_s : OwnSymBInnerList sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ss_in fs elemTys $$ [Hin]
    · rcases hs_rel.1 with ⟨hnone, rfl⟩ | ⟨hfields, _⟩
      · rw [hnone] at Hin; iapply (eadt_ownSymBInnerList_replicate_none sc.env wit.L wit.Γ wit.Γ_symB wit.S γt fs elemTys hflen); itrivial
      · rw [hfields] at Hin; icases (OwnSymBInner_fields_tuple_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ss_in fs elemTys).1 $$ Hin with ⟨_, Hin'⟩; iexact Hin'
    rw [hstrip] at Hfrac_s; cases v_sub with
    | _ => irevert Hfrac_s; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | tuple vs =>
      icases (OwnValLoanFrac_tuple_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt e0.fracMap fs elems₂ vs).1 $$ Hfrac_s with ⟨%⟨hl1, hl2⟩, Hlist⟩
      icases (expandSymB_list_hval_step_inShr sc hbcoh (Ω' := Ω') wit (e0 := e0) (fs := fs) (ss_in := ss_in) (origTup := origTup) (Γ_l1' := Γ_l1') w
        (fun s₀ τ₀ => ⟨fun h => by cases h with | tuple hf hcf => exact ⟨_, hf, hcf⟩, fun h => by cases h with | tuple hf hcf => exact ⟨_, hf, hcf⟩⟩)
        (fun o ΓB L' ℓ_p => by rw [valSymBShrFracSum.eq_def]) hfresh hnot_comp hnodup hlen hflen hσ_symB hg_wit (Or.inl he_val)
        (fun ℓ f hf hc => by rw [he_val, SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)
        hs_rel.1 hs_rel.2.1 hs_rel.2.2 hfr_fs hpl_in hcoh hpin_w hcoh_in hev_tup_fields hbind' hfold_vals
        (fun ℓ => by simp [SymState.getStaticLoan?, hpure.1]) (fun ht hr => hpure.2.2.2.2.2.2.2.2 hwf'.partialWF ht hr)
        (fun τ_s a_s h => h_hole_ghost τ_s a_s h) hcb_back F_h elems₂ vs (hl1.symm.trans hflen) hl2
        (fun i ha hb => heq_elems i ha hb)) $$ [Hlist Hin_s] with ⟨%Γ', %Γ_symB', %hmeta', Hlist'⟩
      · iframe Hlist Hin_s
      iexists Γ', Γ_symB'; isplitr; · ipureintro; simpa [← hΩ'_eq] using hmeta'
      iapply (ownValLoanFrac_stripPatterns_mpr w ⟨fun _ _ => ⟨fun h => by cases h, fun h => by cases h⟩,
        fun _ _ h => by cases h, fun _ h => by cases h, fun _ h => by cases h, fun _ _ h => by cases h⟩ τ_h (.tuple vs)).comp ?_
      rw [hstrip]; iapply (OwnValLoanFrac_tuple_iff sc.env wit.L Γ' Γ_symB' wit.S γt F_h _ elems₂ vs).2
      isplitr; · { ipureintro; exact ⟨by simp [hlen, hl1], by simpa [hlen, hflen] using hl2⟩ }; iexact Hlist'
  have hdag_lift : ReplaceTargetDagLift sc wit pred rep slotRes' env' := fun Γ' Γ_symB' => by
    have hfresh_abs := eadt_fresh_abs_keys_ne_proj hfresh (Or.inr ⟨σ, .tuple elemTys, rfl⟩) hlook huniq hnonHole hupd
    have hslot_A : ∀ A ∈ Ω₁.abs, ∀ p ∈ absInKeys A ++ wit.ectx.inWiresOf A.id ++ absOutKeys A ++ wit.ectx.outWiresOf A.id,
        ∀ a : sc.ctx.carrier p.2, (wit.slotRes p.1 p.2 a ⊢@{IProp GF} slotRes' p.1 p.2 a) ∧
          (slotRes' p.1 p.2 a ⊢@{IProp GF} wit.slotRes p.1 p.2 a) := fun A hA p hp a => by
      have hne_σs : ∀ s ∈ σs, ∀ r, p.1 ≠ .proj s r := fun s hs r => by
        rcases List.mem_append.mp hp with h1 | h2
        · rcases List.mem_append.mp h1 with h11 | h12
          · rcases List.mem_append.mp h11 with h111 | h112
            · exact hfresh_abs A hA p (List.mem_append_left _ h111) s hs r
            · exact eadt_wire_ne_proj (Or.inl h112) s r
          · exact hfresh_abs A hA p (List.mem_append_right _ h12) s hs r
        · exact eadt_wire_ne_proj (Or.inr h2) s r
      rw [hslot_pres p.1 p.2 a hne_σs]; exact ⟨.rfl, .rfl⟩
    have hproj_after : ProjSlotTyCoherent { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } } := by
      rw [← hΩ'_eq, hΩ'_eq]
      refine projSlotTyCoherent_expandProj_any (Or.inr ⟨σ, .tuple elemTys, rfl⟩) hfresh hlook huniq hnonHole hupd
        hw_f.2.2.2.2.2.2.2.1 hw_f.2.2.2.2.2.2.1 (projSlotTyCoherent_replaceTarget_any hfresh (Or.inr ⟨σ, .tuple elemTys, rfl⟩)
          hw_f.2.2.2.2.2.2.1 hw_f.2.2.2.2.2.2.2.1 hlook huniq hnonHole hupd hproj)
        pred rep hpred_p fun e _ e' hm => by
          obtain ⟨⟨σᵢ, tᵢ⟩, hmz, hs⟩ := List.mem_filterMap.mp hm; split at hs <;> cases hs; rename_i hc
          have hbt : tᵢ.hasBorrows = true := (Bool.and_eq_true _ _).mp hc |>.1
          exact ⟨σᵢ, tᵢ, _, rfl, (List.of_mem_zip hmz).1, by simp only [w, symValContainsSymBTy]; exact ⟨_, List.mem_map.mpr ⟨(σᵢ, tᵢ), hmz, rfl⟩, by simp [SymVal.mkSym, hbt, symValContainsSymBTy]⟩⟩
    have halign_b : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true → ∃ ts' R, e = .projLoans σ (.tuple ts') R := fun A hA e he hs ha => by
      have hm₀ : ∃ A₀ ∈ Ω.abs, e ∈ A₀.entries := by
        cases t with | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA; exact ⟨A, hA, he⟩
        | absHole aid idx C =>
          rcases inshr_absHole_replace_cases_any hlook (hnonHole aid idx C rfl) (Or.inr ⟨σ, .tuple elemTys, rfl⟩) hupd with
            ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩
          all_goals
            have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid rfl)
            have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
            rcases List.mem_cons.mp (hpΩ₁.subset hA) with rfl | hrem
            · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx _ _ he₀
              rw [hset_eq] at he; simp only [List.mem_append, List.mem_singleton] at he
              rcases he with (hl | rfl) | hr; exact ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl)⟩
              · simp [AbsProjEntry.symId?] at hs
              · exact ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_right _ hr⟩
            · exact ⟨A, hpΩ.symm.subset (.tail _ hrem), he⟩
      obtain ⟨A₀, hA₀, hmem₀⟩ := hm₀
      obtain ⟨⟨ts', hty_e, hkind_e⟩, _⟩ := halign A₀ hA₀ e hmem₀ hs ha
      cases e with | projLoans σ₀ bt R => simp at hs; subst hs; cases bt <;> simp [AbsProjEntry.ty?] at hty_e; subst hty_e; exact ⟨ts', R, rfl⟩ | _ => simp [AbsProjEntry.kind] at hkind_e
    have hproj_b : ∀ A ∈ Ω₁.abs, ∀ ts' R r, .projLoans σ (.tuple ts') R ∈ A.entries → r ∈ R →
        (SymTy.tuple ts').giveBackSlotTy? [r] = (SymTy.tuple elemTys).giveBackSlotTy? [r] := fun A hA ts' R r hm hr => by
      have hm₀ : ∃ A₀ ∈ Ω.abs, .projLoans σ (.tuple ts') R ∈ A₀.entries := by
        cases t with | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA; exact ⟨A, hA, hm⟩
        | absHole aid idx C =>
          rcases inshr_absHole_replace_cases_any hlook (hnonHole aid idx C rfl) (Or.inr ⟨σ, .tuple elemTys, rfl⟩) hupd with
            ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩
          all_goals
            have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid rfl)
            have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
            rcases List.mem_cons.mp (hpΩ₁.subset hA) with rfl | hrem
            · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx _ _ he₀
              rw [hset_eq] at hm; simp only [List.mem_append, List.mem_singleton] at hm
              rcases hm with (hl | hno) | hr; exact ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl)⟩
              · cases hno
              · exact ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_right _ hr⟩
            · exact ⟨A, hpΩ.symm.subset (.tail _ hrem), hm⟩
      obtain ⟨A₀, hA₀, hmem₀⟩ := hm₀
      obtain ⟨⟨ts'', hts'', _, heq⟩, hal_r⟩ := halign A₀ hA₀ _ hmem₀ rfl rfl
      injection hts'' with hts_eq; cases hts_eq
      exact inshr_giveBackSlotTy?_eq_of_eqUpToRegions hnonHole hlook hproj hA₀ hmem₀ hal_r heq hr
    have hmain := expandAdt_prePackTupleBacks (env := sc.env) (ctx := sc.ctx) (bridge := sc.bridge) (MSpecs := sc.MSpecs)
      (L := wit.L) (Γ := Γ') (Γ_symB := Γ_symB') (S := wit.S) (γt := γt) (slotRes₁ := wit.slotRes) (slotRes₂ := slotRes') (U := wit.U)
      (ectx := wit.ectx) (edges := wit.edges) (F_abs := wit.F_abs) (Ω₁ := Ω₁)
      (env_exec := env_exec.withVals (fun _ => env'.vals)) σ σs elemTys origTup hnotin (fun _ => hsr_erase') hslot_A halign_b hproj_b hpack_b hproj_after
    have henv_eq : prePackTupleBacks sc.ctx Ω₁.abs σ σs elemTys origTup (env_exec.withVals (fun _ => env'.vals)) = env' := by
      dsimp only [env']; rw [hfold_tup, hfold_tup]
      have hf1 := eadt_foldl_if_preMapBack_env_eq tupFn Ω₁.abs (env_exec.withVals (fun _ => Γ_l1')) (env_exec.withVals (fun _ => env'.vals)) rfl rfl rfl
      rw [hf1.2.1]; congr 1; clear hf1 hfold_tup; cases env_exec; simp [SymExecEnv.withVals, hfold_vals]
    simpa [← hΩ'_eq, henv_eq] using hmain
  have hfr_backs : ∀ aid, Ω₁.AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty sc.ctx) := by
    dsimp only [env']; rw [hfold_tup]
    exact eadt_fr_backs_of_foldl_preMapBack_any (Or.inr ⟨σ, .tuple elemTys, rfl⟩) hlook huniq hnonHole hupd tupFn _ env_exec rfl hfr_backs_orig
  have hsum0_w : ∀ o L' ℓ_p F₀, valShrFracSum o L' F₀ ℓ_p w = 0 ∧ valResFracSum o L' F₀ ℓ_p w = 0 := fun o L' ℓ_p F₀ => by
    have hs1 : valShrFracSumList o L' F₀ ℓ_p 0 ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty) = 0 :=
      valShrFracSumList_zero_of_all _ _ _ _ fun _ hf => by obtain ⟨⟨_, t⟩, _, rfl⟩ := List.mem_map.mp hf; cases ht : t.hasBorrows <;> simp [SymVal.mkSym, ht] <;> rw [valShrFracSum.eq_def]
    have hr1 : valResFracSumList o L' F₀ ℓ_p 0 ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty) = 0 :=
      valResFracSumList_zero_of_all _ _ _ _ fun _ hf => by obtain ⟨⟨_, t⟩, _, rfl⟩ := List.mem_map.mp hf; cases ht : t.hasBorrows <;> simp [SymVal.mkSym, ht] <;> rw [valResFracSum.eq_def]
    exact ⟨by rw [valShrFracSum.eq_def]; exact hs1, by rw [valResFracSum.eq_def]; exact hr1⟩
  have hw_all_syms : ∀ s, w.containsSym s = true → s ∈ σs := fun s hs => by
    simp only [w, SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hs
    obtain ⟨f, hf, hmf⟩ := hs; obtain ⟨⟨sᵢ, tyᵢ⟩, hmz, rfl⟩ := List.mem_map.mp hf
    cases htb : tyᵢ.hasBorrows <;> simp [SymVal.mkSym, htb, SymVal.containsSym] at hmf
    subst hmf; exact (List.of_mem_zip hmz).1
  icases (CharonStateInterpBody_replaceTarget_any sc hbcoh delta γt γf fr Ω Ω₁ env_exec env' wit pred rep hpred_p hrep_p hrep_b
    hfresh hnot_comp (Or.inr ⟨σ, rfl⟩) (Or.inr (Or.inl ⟨elemTys, rfl⟩)) rfl (fun _ => rfl) (fun _ => rfl)
    hw_f.1 hw_f.2.1 hw_f.2.2.1 hw_f.2.2.2.2.1 (fun _ _ h => by cases h) hw_f.2.2.2.2.2.2.1 hw_f.2.2.2.2.2.2.2.1 hw_all_syms hw_f.2.2.2.1
    (fun o L' ℓ_p => ⟨by rw [valShrFracSum.eq_def], fun F₀ => ⟨by rw [valShrFracSum.eq_def], by rw [valResFracSum.eq_def]⟩⟩)
    hsum0_w hlook huniq hnonHole habs_pt (fun s₀ e₀ hc hg s hs => hnot_valSym s₀ e₀ (Or.inl hc) hg s hs)
    hupd slotRes' (fun ℓ τ a => hslot_pres (.loan ℓ) τ a fun _ _ h => by cases h) ⟨rfl, rfl, hfr_backs, hnot_σs, hstat_eq_v⟩
    (hΩ'_eq ▸ hwf') hmut_c hmut₁_c h_hole_new h_hole_old hbr3 (fun _ h => by cases h)
    (fun h => by simp [SymVal.hasNoSymB] at h) hval hdag_lift
    extPin₁ extPin₂ (fun h => by
      simpa [← hΩ'_eq] using hextPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired slotRes' hslot_pres h)) $$ Hbody with
    ⟨%wit', Hbody'⟩
  imodintro; iframe Hframe Hpool; iexists env'; isplitl [Hψ]; · iexact Hψ
  iapply (CharonStateInterp_unfold sc γt γf fr Ω' env' extPin₂).2; iexists wit'; exact hΩ'_eq ▸ Hbody'

/-- Default-hook specialization of `CharonStateInterp_expandSymBTuple_ext`. -/
theorem CharonStateInterp_expandSymBTuple (sc : CharonStateCtx T GF Eff pc krate fd) (hbcoh : ExpandSymBEnvCoherent sc)
    (delta : ExpandAdtUpstreamDelta sc) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω₁ : SymState} {env_exec : SymExecEnv sc.ctx} {t : SymLoanTarget} {σ : SymId} {elemTys : List SymTy} {σs : List SymId}
    (hlook : t.read? Ω = some (.symB σ (.tuple elemTys))) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlen : σs.length = elemTys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans ∧ (SymTy.tuple ts').eqUpToRegions (.tuple elemTys) = true) ∧
      (∀ ρ ∈ e.regions, (SymTy.tuple elemTys).containsRegion ρ = true))
    (hupd : t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) = some Ω₁)
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF} :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } }
    CharonStateInterp sc γt γf fr Ω env_exec -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match env_exec.vals σ (.tuple elemTys) with | none => Aeneas.ITree.ub "missing symB tuple"
       | some a_tup => let tup := cast (sc.ctx.carrier_tuple elemTys) a_tup; match bindSymsRightProd? sc.ctx σs elemTys tup env_exec.vals with | some Γ' => pure (prePackTupleBacks sc.ctx Ω₁.abs σ σs elemTys tup (env_exec.withVals (fun _ => Γ'))) | none => Aeneas.ITree.ub "tuple arity mismatch") Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  CharonStateInterp_expandSymBTuple_ext sc hbcoh delta _ _ γt γf fr hlook huniq hnonHole hlen hnodup hfresh halign hupd (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

abbrev ExpandSymBStructXf {krate : Crate} {fd : FunDecl} (sc : CharonStateCtx T GF Eff pc krate fd)
    (Ω₁abs : List RegionAbs) (σ : SymId) (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy)
    (cs : List Int) (trs : List SymTraitRef) (var? : Option (VariantId × Int))
    (fieldTys : List SymTy) (σs : List SymId) (env_exec : SymExecEnv sc.ctx) :
    ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx) :=
  match env_exec.vals σ (.adt id rs ts cs trs) with
  | none => Aeneas.ITree.ub "missing symB struct"
  | some a_adt =>
    match var? with
    | none =>
      match sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt with
      | some tup =>
        match bindSymsRightProd? sc.ctx σs fieldTys tup env_exec.vals with
        | some Γ' => pure (prePackAdtBacks sc.ctx Ω₁abs σ id rs ts cs trs none fieldTys tup (σs.zip fieldTys) (env_exec.withVals (fun _ => Γ')))
        | none => Aeneas.ITree.ub "struct arity mismatch"
      | none => Aeneas.ITree.ub "unpackStruct failed"
    | some (vid, _) =>
      match sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt with
      | some (_, _, ⟨fts, tup⟩) =>
        match bindSymPairsTyped? sc.ctx (σs.zip fieldTys) (unpackRightProd sc.ctx fts tup) env_exec.vals with
        | some Γ' => pure (prePackAdtBacks sc.ctx Ω₁abs σ id rs ts cs trs (some vid) fts tup (σs.zip fieldTys) (env_exec.withVals (fun _ => Γ')))
        | none => Aeneas.ITree.ub "variant struct arity mismatch"
      | none => Aeneas.ITree.ub "unpackVariant failed"

/-- Phase-2 `LUpd1` soundness for `ReorgOneWithEnv.expandSymBStruct` with `{extPin}` (arbitrary `.loanShr` nesting). -/
theorem CharonStateInterp_expandSymBStruct_ext (sc : CharonStateCtx T GF Eff pc krate fd) (hbcoh : ExpandSymBEnvCoherent sc)
    (hadt_erase : AdtCodecEraseCoh krate sc.opaqueAdts sc.ctx) (delta : ExpandAdtUpstreamDelta sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω₁ : SymState} {env_exec : SymExecEnv sc.ctx} {t : SymLoanTarget} {σ : SymId} {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy} {σs : List SymId}
    (hlook : t.read? Ω = some (.symB σ (.adt id rs ts cs trs))) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
      (∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in))) (hadt : structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (var?, fieldTys))
    (hlen : σs.length = fieldTys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ') (hsub : ∀ tᵢ ∈ fieldTys, ∀ ρ ∈ tᵢ.allRegions, ρ = .erased ∨ (SymTy.adt id rs ts cs trs).containsRegion ρ = true)
    (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∃ id' rs' ts' cs' trs', e.ty? = some (.adt id' rs' ts' cs' trs') ∧ e.kind = .projLoans ∧
        (SymTy.adt id' rs' ts' cs' trs').eqUpToRegions (.adt id rs ts cs trs) = true) ∧
      (∀ ρ ∈ e.regions, (SymTy.tuple fieldTys).containsRegion ρ = true))
    (hupd : t.replaceWithVal? Ω (let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty; match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs) = some Ω₁)
    (hextPin : let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } }
      let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.adt _ _ _ _ _) _ => σ₀ == σ | _ => false
      let rep : AbsProjEntry → List AbsProjEntry := fun e => (σs.zip fieldTys).filterMap fun (σᵢ, tᵢ) => let Rᵢ := e.regions.filter (tᵢ.containsRegion ·); if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet slotRes',
        (∀ k τ a, (∀ s ∈ σs, ∀ r, k ≠ .proj s r) → slotRes' k τ a = slotRes k τ a) →
        extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extPin₂ Ω' L S slotRes' U edges ectx (fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (F_abs aid) | none => F_abs aid) shrReqs extRet)
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF} :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } }
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (ExpandSymBStructXf sc Ω₁.abs σ id rs ts cs trs var? fieldTys σs env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂) := by
  intro Ω'
  let mkFs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty
  let w : SymVal := match var? with | none => .tuple mkFs | some (vid, disc) => .variant id vid disc mkFs
  unfold LUpd1 LUpd; iintro Hst Hwp Hframe Hpool
  icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hst with ⟨%wit0, Hbody0⟩
  icases (CharonStateInterpBody_peek_pure sc γt γf fr Ω env_exec wit0 extPin₁) $$ Hbody0 with ⟨%⟨hwf, hcoh0, _, _, _⟩, Hbody0⟩
  obtain ⟨_, a_adt_l1, _, _, hev_adt, _⟩ := eadt_evalSymVal_symB_of_coh sc wit0 hcoh0 hlook hnonHole.1 (fun _ h => by cases h)
  icases (CharonStateInterpBody_evacuateForExpand sc γt γf fr Ω env_exec wit0 (σs := σs) hfresh extPin₁) $$ Hbody0 with ⟨%wit, %⟨hnot_comp, hnot_valSym⟩, Hbody⟩
  icases (CharonStateInterpBody_peek_pure sc γt γf fr Ω env_exec wit extPin₁) $$ Hbody with ⟨%⟨_, hcoh, hproj, hpin_w, hfr_backs_orig⟩, Hbody⟩
  icases (eadt_peek_sbLeaf sc γt γf fr Ω env_exec wit extPin₁) $$ Hbody with ⟨%hsbLeaf, Hbody⟩
  obtain ⟨hσ_mem, hσ_symB⟩ := inshr_symB_contains_of_read? hnonHole.1 hlook
  obtain ⟨e0, a_adt_l1', _, hg_wit, hev_adt', heval0⟩ := eadt_evalSymVal_symB_of_coh sc wit hcoh hlook hnonHole.1 (fun _ h => by cases h)
  have ha_eq : a_adt_l1' = a_adt_l1 := Option.some.inj (hev_adt'.symm.trans hev_adt); subst ha_eq
  have hready_b := delta.symB_entry_ready γt Ω env_exec t σ (.adt id rs ts cs trs) var? fieldTys σs hwf hlook ⟨hadt, hlen⟩ hfresh wit hcoh hsbLeaf
  obtain ⟨horig_e0, hvar_e0⟩ := hready_b.2 e0 hg_wit
  have hadt_fuel : structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (var?, fieldTys) :=
    structAdtFields?_fuel_mono hbcoh.aliasFuel_le hadt
  icases (delta.slotRes_adt_ready γt γf fr Ω Ω₁ env_exec extPin₁ t σ id rs ts cs trs var? fieldTys σs
    hlook hadt hlen hnodup hfresh hupd wit a_adt_l1 hev_adt') $$ Hbody with
    ⟨%slotRes', %origTup_sr, %⟨hslot_pres, hsr_erase', hpack_b⟩, Hbody⟩
  obtain ⟨fs, he_val, hflen, hpl_in, hinn_e0, origTup, hunp_shape, hev_tup_fields, hready_pack⟩ :
      ∃ (fs : List SymVal),
        (e0.valSym = .tuple fs ∨ ∃ tid vid disc, e0.valSym = .variant tid vid disc fs) ∧
        fs.length = fieldTys.length ∧
        (∀ p ∈ fs.zip fieldTys, let f := p.1; let ty := p.2;
          ty.hasBorrows = false → f.isPlain = true ∧ boxDerefPtrPlacesInVal f = [] ∧ (sc.env.resolve? ty).isSome = true) ∧
        (e0.inner = .none ∨ ∃ ss_in : List SymBInnerSnap, e0.inner = .fields ss_in ∧ ss_in.length = fieldTys.length ∧
          ∀ p ∈ ss_in.zip fieldTys, p.2.hasBorrows = false → p.1.isAllNone = true) ∧
        ∃ origTup : rightProdType (fieldTys.map sc.ctx.carrier),
          (match var? with
           | none => sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt_l1 = some origTup
           | some (vid, _) => ∃ disc', sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt_l1 = some (vid, disc', ⟨fieldTys, origTup⟩)) ∧
          EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB fs fieldTys origTup ∧
          (match var? with
           | none => ExpandAdtPrePackAdtReady sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U Ω₁.abs σ id rs ts cs trs none fieldTys origTup σs
           | some (vid, _) => ExpandAdtPrePackAdtReady sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U Ω₁.abs σ id rs ts cs trs (some vid) fieldTys origTup σs) := by
    have hev_ok : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB e0.valSym (.adt id rs ts cs trs) a_adt_l1 := by
      rw [← horig_e0]; exact heval0
    cases hvr : var? with
    | none =>
      simp only [hvr] at hvar_e0 hadt_fuel
      obtain ⟨⟨fs, he_v, hfl, hpl⟩, hinn⟩ := hvar_e0
      rw [he_v] at hev_ok
      obtain ⟨origTup, hunp, hevt⟩ := evalSymValTuple_adts_of_symB.2.1 hadt_fuel hev_ok
      obtain ⟨hunp', hpk⟩ := by simpa [hvr] using hpack_b
      have hteq : origTup_sr = origTup := Option.some.inj (hunp'.symm.trans hunp); subst hteq
      exact ⟨fs, Or.inl he_v, hfl, hpl, hinn, origTup, hunp, hevt, hpk⟩
    | some p =>
      rcases p with ⟨vid, disc⟩
      simp only [hvr] at hvar_e0 hadt_fuel
      obtain ⟨⟨fs, he_v, hfl, hpl⟩, hinn⟩ := hvar_e0
      rw [he_v] at hev_ok
      obtain ⟨disc', origTup, hunp, hevt⟩ := evalSymValTuple_adts_of_symB.2.2 hadt_fuel hev_ok
      obtain ⟨disc'', hunp', hpk⟩ := by simpa [hvr] using hpack_b
      have hu_eq := Option.some.inj (hunp'.symm.trans hunp)
      injection hu_eq with _ h2; injection h2 with _ hsig; cases hsig
      exact ⟨fs, Or.inr ⟨id, vid, disc, he_v⟩, hfl, hpl, hinn, origTup, ⟨disc', hunp⟩, hevt, hpk⟩
  obtain ⟨Γ_l1', hbind'⟩ := eadt_bindSymsRightProd?_some_of_length (ctx := sc.ctx) σs fieldTys origTup env_exec.vals hlen
  let env' := prePackAdtBacks sc.ctx Ω₁.abs σ id rs ts cs trs (var?.map Prod.fst) fieldTys origTup (σs.zip fieldTys) (env_exec.withVals (fun _ => Γ_l1'))
  have hxf_eq : ExpandSymBStructXf sc Ω₁.abs σ id rs ts cs trs var? fieldTys σs env_exec = pure env' := by
    dsimp only [ExpandSymBStructXf]; rw [hev_adt]; dsimp only
    cases hvr : var? with
    | none => simp only [hvr] at hunp_shape; simp only [env', hvr, hunp_shape, hbind', Option.map_none]
    | some p =>
      rcases p with ⟨vid, disc⟩; obtain ⟨disc', hunp⟩ := by simpa [hvr] using hunp_shape
      have hbd2 : bindSymPairsTyped? sc.ctx (σs.zip fieldTys) (unpackRightProd sc.ctx fieldTys origTup) env_exec.vals = some Γ_l1' :=
        (eadt_bindSymPairsTyped?_unpackRightProd_eq σs fieldTys origTup env_exec.vals hlen).trans hbind'
      simp only [env', hvr, hunp, hbd2, Option.map_some]
  dsimp only; rw [hxf_eq, wpWith_pure]; imod Hwp with Hψ
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' := hwf.reorgOne (.expandSymBStruct hlook huniq hnonHole hadt hlen hnodup hfresh hsub halign hupd)
  let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.adt _ _ _ _ _) _ => σ₀ == σ | _ => false
  let rep : AbsProjEntry → List AbsProjEntry := fun e => (σs.zip fieldTys).filterMap fun (σᵢ, tᵢ) =>
    let Rᵢ := e.regions.filter (tᵢ.containsRegion ·); if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
  have hstep_eq : ∀ es, expandSymStructInEntries σ σs fieldTys es = es.flatMap fun e => if pred e then rep e else [e] := fun es => by
    induction es with | nil => rfl | cons e es ih => cases e with | projLoans σ₀ bt R => cases bt <;> simp [expandSymStructInEntries, pred, rep, AbsProjEntry.regions, ih] | _ => simp [expandSymStructInEntries, pred, ih]
  have hΩ'_eq : Ω' = { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } := by
    dsimp only [Ω']; congr 1; apply List.map_congr_left; intro A _; congr 1; exact hstep_eq A.entries
  have hpred_p : ∀ e, pred e = true → ∃ σ₀ τ rs, e = .projLoans σ₀ τ rs := fun e hp => by cases e with | projLoans _ _ _ => exact ⟨_, _, _, rfl⟩ | _ => cases hp
  have hrep_p : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ₀ τ rs, e' = .projLoans σ₀ τ rs := fun e _ e' hm => by
    obtain ⟨⟨_, _⟩, _, hs⟩ := List.mem_filterMap.mp hm; split at hs <;> cases hs; exact ⟨_, _, _, rfl⟩
  have hrep_b : ∀ e s, pred e = true → ∀ e' ∈ rep e, e'.containsSymB s = true → s ∈ σs := fun e s _ e' hm hc => by
    obtain ⟨⟨σᵢ, tᵢ⟩, hmz, hs⟩ := List.mem_filterMap.mp hm; split at hs <;> cases hs
    simp only [AbsProjEntry.containsSymB, beq_iff_eq] at hc; subst hc; exact (List.of_mem_zip hmz).1
  have hnotin : σ ∉ σs := fun hm => hfresh σ hm hσ_mem
  have hw_tup := eadt_mkSym_val_facts σs fieldTys hlen hnodup
  have hw_f : w.hasLoans = false ∧ (∀ ℓ, w.containsBorrowShrRes ℓ = false) ∧ (∀ ℓ, w.containsBorrowMut ℓ = false) ∧
      boxDerefPtrPlacesInVal w = [] ∧ (∀ τ, w ≠ .ignored τ) ∧
      (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → s₀ ∈ σs) ∧
      (∀ s₀ τ₀, symValContainsSymBTy s₀ τ₀ w → s₀ ∈ σs) ∧
      (∀ s₀ τ₁ τ₂, symValContainsSymBTy s₀ τ₁ w → symValContainsSymBTy s₀ τ₂ w → τ₁ = τ₂) ∧
      (∀ s, w.containsSym s = true → s ∈ σs) := by
    cases var? with
    | none => exact hw_tup
    | some p => rcases p with ⟨vid, disc⟩; exact ⟨by simpa [w, SymVal.hasLoans] using hw_tup.1,
      fun ℓ => by simpa [w, SymVal.containsBorrowShrRes] using hw_tup.2.1 ℓ,
      fun ℓ => by simpa [w, SymVal.containsBorrowMut] using hw_tup.2.2.1 ℓ,
      by simpa [w, boxDerefPtrPlacesInVal] using hw_tup.2.2.2.1,
      fun _ h => by cases h,
      fun s₀ τ₀ hc => hw_tup.2.2.2.2.2.1 s₀ τ₀ (by simpa [w, symValContainsSymTy] using hc),
      fun s₀ τ₀ hc => hw_tup.2.2.2.2.2.2.1 s₀ τ₀ (by simpa [w, symValContainsSymBTy] using hc),
      fun s₀ τ₁ τ₂ h1 h2 => hw_tup.2.2.2.2.2.2.2.1 s₀ τ₁ τ₂ (by simpa [w, symValContainsSymBTy] using h1) (by simpa [w, symValContainsSymBTy] using h2),
      fun s hc => hw_tup.2.2.2.2.2.2.2.2 s (by simpa [w, SymVal.containsSym] using hc)⟩
  have hcb_back := replaceWithVal?_containsSymB_back_any (Or.inr ⟨σ, .adt id rs ts cs trs, rfl⟩) hfresh
    hw_f.2.2.2.2.2.2.1 hlook huniq hnonHole.1 hupd pred rep hpred_p hrep_p hrep_b
  have hpure := symExpand_replaceWithVal?_pure_any (ext := sc.ext) (krate := krate) pred rep hpred_p hrep_p
    (Or.inr ⟨σ, .adt id rs ts cs trs, rfl⟩) rfl (fun _ => rfl) (fun _ => rfl) hlook huniq hnonHole.1 hw_f.1 hw_f.2.1 hw_f.2.2.1 hupd
  rw [← hΩ'_eq] at hcb_back hpure
  let origVals := unpackRightProd sc.ctx fieldTys origTup
  let adtTy : SymTy := .adt id rs ts cs trs
  let adtFn : RegionAbs → Option (SlotValMap sc.ctx → SlotValMap sc.ctx) := fun A =>
    let regs := A.entries.flatMap fun | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions adtTy then R else [] | _ => []
    if regs.isEmpty then none else some fun m => regs.foldl (fun acc r =>
      match adtTy.giveBackSlotTy? [r] with
      | none => acc
      | some slotAdtTy => match collectAdtUpdFields? sc.ctx r acc ((σs.zip fieldTys).zip origVals) with
        | none => acc
        | some updVals => match rightProdOfTypedList? sc.ctx fieldTys updVals with
          | none => acc
          | some tup' =>
            match (match (var?.map Prod.fst) with | none => sc.ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup' | some vid => sc.ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup') with
            | some a_new => if he : adtTy.eraseSlotTy = slotAdtTy.eraseSlotTy then acc.insert (.proj σ r) slotAdtTy (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq he) a_new) else acc
            | none => acc) m
  have hfold_adt : ∀ xs e₀, prePackAdtBacks sc.ctx xs σ id rs ts cs trs (var?.map Prod.fst) fieldTys origTup (σs.zip fieldTys) e₀ =
      xs.foldl (fun acc A => match adtFn A with | none => acc | some f => acc.preMapBack A.id f) e₀ := fun xs e₀ => by
    dsimp only [prePackAdtBacks, adtFn]; induction xs generalizing e₀ with | nil => rfl | cons A xs ih =>
      dsimp only [List.foldl_cons]; split
      · rw [if_pos ‹_›]; exact ih _
      · rw [if_neg ‹_›]; exact ih _
  have hfold_vals : env'.vals = Γ_l1' := by
    dsimp only [env']; rw [hfold_adt]
    exact (eadt_foldl_if_preMapBack_env_eq adtFn Ω₁.abs (env_exec.withVals (fun _ => Γ_l1')) (env_exec.withVals (fun _ => Γ_l1')) rfl rfl rfl).1
  have hnot_σs : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ := fun s hs τ => by
    rw [hfold_vals]; exact (eadt_bindSymsRightProd?_pres_ne σs fieldTys origTup env_exec.vals Γ_l1' s hs hbind').1 τ
  have hstat_eq_v : ∀ ℓ τ₀, env'.vals.stat ℓ τ₀ = env_exec.vals.stat ℓ τ₀ := fun ℓ τ₀ => by
    rw [hfold_vals]; exact eadt_bindSymsRightProd?_stat_eq σs fieldTys origTup env_exec.vals Γ_l1' hbind' ℓ τ₀
  have habs_pt : AbsTargetPointeePreserved Ω t w :=
    eadt_absTargetPointeePreserved_of_noBorrowMutHole hnonHole hlook
  have hw_bor_iff : (∃ ty ∈ fieldTys, ty.hasBorrows = true) → w.hasBorrows = true := fun ⟨ty_b, hmem_b, hbt⟩ => by
    obtain ⟨i, hg_b⟩ := List.mem_iff_getElem?.mp hmem_b
    have hi : i < fieldTys.length := (List.getElem?_eq_some_iff.mp hg_b).1
    have hsi : i < σs.length := by omega
    have hty_eq : fieldTys[i] = ty_b := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hg_b)
    have hm_zip : (σs[i], fieldTys[i]) ∈ σs.zip fieldTys := eadt_mem_zip_of_getElem? (List.getElem?_eq_getElem hsi) (List.getElem?_eq_getElem hi)
    have ht_b : (SymVal.tuple mkFs).hasBorrows = true := by
      rw [SymVal.hasBorrows.eq_def, List.any_eq_true]
      exact ⟨⟨SymVal.mkSym σs[i] fieldTys[i], List.mem_map.mpr ⟨(σs[i], fieldTys[i]), hm_zip, rfl⟩⟩,
        List.mem_attach _ _, by simp [SymVal.mkSym, hty_eq, hbt, SymVal.hasBorrows]⟩
    cases var? <;> simpa [w, mkFs, SymVal.hasBorrows] using ht_b
  have hmut_c : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω → MutLoanSlotTyCoherent sc.env wit.L wit.U Ω' := fun h => by
    by_cases hbf : ∀ ty ∈ fieldTys, ty.hasBorrows = false
    · have hw_wb : w.hasBorrows = false := by
        have hmk_b : (SymVal.tuple mkFs).hasBorrows = false := by
          rw [SymVal.hasBorrows.eq_def]; simp only [List.any_eq_false, List.mem_attach, true_implies]
          intro ⟨f, hf⟩; obtain ⟨⟨_, ty⟩, hmz, rfl⟩ := List.mem_map.mp hf
          simp [SymVal.mkSym, hbf ty (List.of_mem_zip hmz).2, SymVal.hasBorrows]
        cases var? <;> simpa [w, mkFs, SymVal.hasBorrows] using hmk_b
      exact hΩ'_eq ▸ inshr_mutLoanSlotTyCoherent_replaceTarget_any sc (Or.inr ⟨σ, .adt id rs ts cs trs, rfl⟩)
        rfl (fun _ => rfl) (fun _ => rfl) hw_f.1 hw_f.2.1 hw_f.2.2.1 hlook huniq hnonHole.1 hupd
        pred rep hpred_p hrep_p (Or.inl ⟨hw_wb, habs_pt⟩) h
    · have hex : ∃ ty ∈ fieldTys, ty.hasBorrows = true := by
        by_contra hnone; apply hbf; intro ty hty; cases hb : ty.hasBorrows; rfl; exact False.elim (hnone ⟨ty, hty, hb⟩)
      exact hΩ'_eq ▸ inshr_mutLoanSlotTyCoherent_replaceTarget_any sc (Or.inr ⟨σ, .adt id rs ts cs trs, rfl⟩)
        rfl (fun _ => rfl) (fun _ => rfl) hw_f.1 hw_f.2.1 hw_f.2.2.1 hlook huniq hnonHole.1 hupd
        pred rep hpred_p hrep_p (Or.inr (hw_bor_iff hex)) h
  have hmut₁_c : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω → MutLoanSlotTyCoherent sc.env wit.L wit.U Ω₁ := fun h => by
    have hΩ₁_id : { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } } = Ω₁ := by
      have hflat1 : ∀ xs : List AbsProjEntry, (xs.flatMap fun e => [e]) = xs := fun xs => by induction xs with | nil => rfl | cons _ _ ih => simp [List.flatMap_cons, ih]
      cases Ω₁; congr 1; apply List.map_id'; intro A; cases A; simp [hflat1]
    by_cases hbf : ∀ ty ∈ fieldTys, ty.hasBorrows = false
    · have hw_wb : w.hasBorrows = false := by
        have hmk_b : (SymVal.tuple mkFs).hasBorrows = false := by
          rw [SymVal.hasBorrows.eq_def]; simp only [List.any_eq_false, List.mem_attach, true_implies]
          intro ⟨f, hf⟩; obtain ⟨⟨_, ty⟩, hmz, rfl⟩ := List.mem_map.mp hf
          simp [SymVal.mkSym, hbf ty (List.of_mem_zip hmz).2, SymVal.hasBorrows]
        cases var? <;> simpa [w, mkFs, SymVal.hasBorrows] using hmk_b
      exact hΩ₁_id ▸ inshr_mutLoanSlotTyCoherent_replaceTarget_any sc (Or.inr ⟨σ, .adt id rs ts cs trs, rfl⟩)
        rfl (fun _ => rfl) (fun _ => rfl) hw_f.1 hw_f.2.1 hw_f.2.2.1 hlook huniq hnonHole.1 hupd
        (fun _ => false) (fun e => [e]) (fun _ hf => by cases hf) (fun _ hf => by cases hf) (Or.inl ⟨hw_wb, habs_pt⟩) h
    · have hex : ∃ ty ∈ fieldTys, ty.hasBorrows = true := by
        by_contra hnone; apply hbf; intro ty hty; cases hb : ty.hasBorrows; rfl; exact False.elim (hnone ⟨ty, hty, hb⟩)
      exact hΩ₁_id ▸ inshr_mutLoanSlotTyCoherent_replaceTarget_any sc (Or.inr ⟨σ, .adt id rs ts cs trs, rfl⟩)
        rfl (fun _ => rfl) (fun _ => rfl) hw_f.1 hw_f.2.1 hw_f.2.2.1 hlook huniq hnonHole.1 hupd
        (fun _ => false) (fun e => [e]) (fun _ hf => by cases hf) (fun _ hf => by cases hf) (Or.inr (hw_bor_iff hex)) h
  have h_hole_new : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
        env'.vals (.symB σ (.adt id rs ts cs trs)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
        env'.vals w τ_sub a_sub := fun τ_sub a_sub hev =>
    evalSymVal_symOrSymB_adt_hole hadt_erase (Or.inr rfl) hadt_fuel hlen
      ((hnot_σs σ hnotin (.adt id rs ts cs trs)).trans hev_adt) hunp_shape
      (by rw [hfold_vals]; exact EnvBindsRightProd_of_bindSymsRightProd hnodup hbind') τ_sub a_sub hev
  have h_hole_old : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals (.symB σ (.adt id rs ts cs trs)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
        env'.vals w τ_sub a_sub :=
    evalSymVal_symOrSymB_adt_hole hadt_erase (Or.inr rfl) hadt_fuel hlen hev_adt hunp_shape
      (by rw [hfold_vals]; exact EnvBindsRightProd_of_bindSymsRightProd hnodup hbind')
  have h_hole_ghost : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans)
        { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ } (.symB σ (.adt id rs ts cs trs)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans)
        { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ } w τ_sub a_sub := fun τ_sub a_sub hev => by
    refine evalSymVal_symOrSymB_adt_hole hadt_erase (Or.inr rfl) hadt_fuel hlen ?_ hunp_shape ?_ τ_sub a_sub hev
    · simp [hnotin]; exact (hsbLeaf.1 σ hσ_mem (.adt id rs ts cs trs)).trans hev_adt
    · exact eadt_envBindsRightProd_congr_mem (fun s hs τ => by simp [hs])
        (by rw [hfold_vals]; exact EnvBindsRightProd_of_bindSymsRightProd hnodup hbind')
  have hbr3 : AnonBranch3WandTransportAny sc wit.L γt wit.slotRes slotRes' wit.U Ω env_exec env' (.symB σ (.adt id rs ts cs trs)) w := by
    cases hvr : var? with
    | none =>
      simpa [w, mkFs, hvr] using anonBranch3_wand_replace_of_symB_any sc hbcoh delta wit.L γt wit.slotRes slotRes' wit.U
        hfresh hnodup hlen hnot_σs (by simpa [hvr] using hadt) fun a_old hget => by
          have ha_eq : a_old = a_adt_l1 := Option.some.inj (hget.symm.trans hev_adt); subst ha_eq
          exact ⟨origTup, by simpa [hvr] using hunp_shape, by rw [hfold_vals]; exact EnvBindsRightProd_of_bindSymsRightProd hnodup hbind'⟩
    | some p =>
      rcases p with ⟨vid, disc⟩
      simpa [w, mkFs, hvr] using anonBranch3_wand_replace_of_symB_any sc hbcoh delta wit.L γt wit.slotRes slotRes' wit.U
        hfresh hnodup hlen hnot_σs (by simpa [hvr] using hadt) fun a_old hget => by
          have ha_eq : a_old = a_adt_l1 := Option.some.inj (hget.symm.trans hev_adt); subst ha_eq
          exact ⟨origTup, by simpa [hvr] using hunp_shape, by rw [hfold_vals]; exact EnvBindsRightProd_of_bindSymsRightProd hnodup hbind'⟩
  have hfr_fs : ∀ f ∈ fs, ∀ s ∈ σs, f.containsSym s = false := fun f hf s hs => by
    have h := (hnot_valSym σ e0 (Or.inl hσ_symB) hg_wit s hs).1
    rcases he_val with h1 | ⟨_, _, _, h1⟩ <;> rw [h1, SymVal.containsSym, List.any_eq_false] at h <;>
      exact Bool.eq_false_iff.mpr fun hc => h ⟨f, hf⟩ (List.mem_attach _ _) hc
  have hfr_inn_full : ∀ s ∈ σs, e0.inner.containsPlainSym s = false := fun s hs => (hnot_valSym σ e0 (Or.inl hσ_symB) hg_wit s hs).2
  let ss_in : List SymBInnerSnap := match e0.inner with | .fields ss => ss | _ => List.replicate fieldTys.length .none
  have hs_rel := eadt_symB_list_inner_rel hinn_e0 hfr_inn_full
  have hcoh_in : SymBInnerCoherentList sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB ss_in fs fieldTys := by
    rcases hs_rel.1 with ⟨_, rfl⟩ | ⟨hfs, hlen_ss⟩
    · exact eadt_symBInnerCoherentList_replicate_none fs fieldTys hflen
    · have hc0 := hcoh.symBInnerCoherent σ e0 hσ_symB hg_wit
      rcases he_val with h1 | ⟨tid, vid, disc, h1⟩
      · have hvr : var? = none := by
          cases hvr' : var? with | none => rfl | some p => rcases p with ⟨_, _⟩; simp only [hvr'] at hvar_e0; obtain ⟨⟨_, hv', _⟩, _⟩ := hvar_e0; rw [hv'] at h1; cases h1
        have hst0 := structAdtFields?_to_fieldSymTys (hvr ▸ hadt)
        rw [hfs, h1, horig_e0, SymBInnerCoherent.eq_def] at hc0; simpa [ovsStripPatternsCore, hst0, hlen_ss, hflen] using hc0
      · have hvr : var? = some (vid, disc) := by
          cases hvr' : var? with | none => simp only [hvr'] at hvar_e0; obtain ⟨⟨_, hv', _⟩, _⟩ := hvar_e0; rw [hv'] at h1; cases h1 | some p =>
            rcases p with ⟨_, _⟩; simp only [hvr'] at hvar_e0; obtain ⟨⟨_, hv', _⟩, _⟩ := hvar_e0; rw [hv'] at h1; injection h1 with rfl rfl rfl; rfl
        have hst0 := structAdtFields?_to_fieldSymTys (hvr ▸ hadt)
        rw [hfs, h1, horig_e0, SymBInnerCoherent.eq_def] at hc0; simpa [ovsStripPatternsCore, hst0, hlen_ss, hflen] using hc0
  have he_sub : ∀ ℓ f, f ∈ fs → f.containsBorrowShrRes ℓ = true → e0.valSym.containsBorrowShrRes ℓ = true := fun ℓ f hf hc => by
    rcases he_val with h1 | ⟨_, _, _, h1⟩ <;> rw [h1, SymVal.containsBorrowShrRes, List.any_eq_true] <;> exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩
  have hval : (SymVal.symB σ (.adt id rs ts cs trs)).hasNoSymB = false →
      ∀ F_h τ_h v_sub, (ovsStripPatternsCore τ_h).eqUpToErasedRegions (ovsStripPatternsCore (.adt id rs ts cs trs)) = true →
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h (.symB σ (.adt id rs ts cs trs)) τ_h v_sub ⊢@{IProp GF}
        ∃ Γ' Γ_symB',
          let vals_symB' : SymValEnv sc.ctx := { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ }
          ⌜(∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) ∧
           (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → SymBindingCoherent sc.env sc.ctx sc.bridge Γ' env'.vals s₀ τ₀) ∧
           (∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b w →
             ∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier τ_b) (heq : sc.ctx.carrier e.origTy = sc.ctx.carrier τ_b),
               Γ_symB'.get? σ₀ = some e ∧ e.origTy = τ_b ∧ env'.vals σ₀ τ_b = some a_l1 ∧
               EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' e.valSym e.origTy (cast heq.symm a_l1)) ∧
           (∀ σ_b e σ₀ τ₀, σ_b ∈ σs → Ω'.containsSymB σ_b → Γ_symB'.get? σ_b = some e →
             (SymValContainsSymTy σ₀ τ₀ e.valSym ∨ SymBInnerContainsSymTy σ₀ τ₀ e.inner) →
             SymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' σ₀ τ₀) ∧
           (∀ σ_b e, σ_b ∈ σs → Ω'.containsSymB σ_b → Γ_symB'.get? σ_b = some e →
             SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' e.inner e.valSym e.origTy) ∧
           (∀ o L' ℓ_p, valSymBShrFracSum o Γ_symB' L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p (.symB σ (.adt id rs ts cs trs))) ∧
           (∀ s e, (Ω'.containsSymB s ∨ s ∈ wit.complSyms) → Γ_symB'.get? s = some e →
             (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
             (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true))⌝ ∗
          OwnValLoanFrac sc.env wit.L Γ' Γ_symB' wit.S γt F_h w τ_h v_sub := fun _ F_h τ_h v_sub heq_ty => by
    obtain ⟨rs', ts', trs', hstrip, heq_adt⟩ := eadt_eqUpToErasedRegions_adt_right heq_ty
    refine (OwnValLoanFrac_symB_of_get?_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h σ (.adt id rs ts cs trs) τ_h v_sub hg_wit).1.trans ?_
    rw [horig_e0]; iintro ⟨Hfrac, Hin⟩
    have hstep_run := fun tys₂ vs ht2 hv2 heq_t =>
      expandSymB_list_hval_step_inShr sc hbcoh (Ω' := Ω') wit (e0 := e0) (fs := fs) (ss_in := ss_in) (origTup := origTup) (Γ_l1' := Γ_l1') w
        (fun s₀ τ₀ => ⟨fun h => by cases hvr : var? <;> simp only [w, hvr] at h <;> (cases h with | tuple hf hcf => exact ⟨_, hf, hcf⟩ | variant hf hcf => exact ⟨_, hf, hcf⟩),
          fun h => by cases hvr : var? <;> simp only [w, hvr] at h <;> (cases h with | tuple hf hcf => exact ⟨_, hf, hcf⟩ | variant hf hcf => exact ⟨_, hf, hcf⟩)⟩)
        (fun o ΓB L' ℓ_p => by cases hvr : var? <;> simp only [w, hvr] <;> rw [valSymBShrFracSum.eq_def])
        hfresh hnot_comp hnodup hlen hflen hσ_symB hg_wit he_val he_sub
        hs_rel.1 hs_rel.2.1 hs_rel.2.2 hfr_fs hpl_in hcoh hpin_w hcoh_in hev_tup_fields hbind' hfold_vals
        (fun ℓ => by simp [SymState.getStaticLoan?, hpure.1]) (fun ht hr => hpure.2.2.2.2.2.2.2.2 hwf'.partialWF ht hr)
        (fun τ_s a_s h => h_hole_ghost τ_s a_s h) hcb_back F_h tys₂ vs ht2 hv2 heq_t
    cases hvr : var? with
    | none =>
      simp only [hvr] at hvar_e0
      obtain ⟨⟨fs', he_v', _⟩, _⟩ := hvar_e0
      have hfeq : fs' = fs := by rcases he_val with h1 | ⟨_, _, _, h1⟩ <;> rw [he_v'] at h1; exact SymVal.tuple.inj h1; cases h1
      subst hfeq
      have hst0 := structAdtFields?_to_fieldSymTys (hvr ▸ hadt); rw [← sc.henv_krate] at hst0
      have hst_eq := structFieldSymTys?_eqUpToErasedRegions (krateEnv := sc.env.krate) heq_adt
      rw [hst0] at hst_eq
      cases hst' : structFieldSymTys? sc.env.krate id rs' ts' cs trs' with
      | none => simp [hst'] at hst_eq
      | some fTys₂ =>
        rw [hst'] at hst_eq; obtain ⟨hlen₂, heq_f⟩ := hst_eq
        rw [he_v'] at Hfrac Hin
        ihave Hfrac_s := (ownValLoanFrac_stripPatterns_mp (.tuple fs) (by simp) τ_h v_sub) $$ Hfrac
        ihave Hin_s : OwnSymBInnerList sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ss_in fs fieldTys $$ [Hin]
        · rcases hs_rel.1 with ⟨hnone, rfl⟩ | ⟨hfields, _⟩
          · rw [hnone] at Hin; iapply (eadt_ownSymBInnerList_replicate_none sc.env wit.L wit.Γ wit.Γ_symB wit.S γt fs fieldTys hflen); itrivial
          · rw [hfields] at Hin; icases (OwnSymBInner_fields_struct_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ss_in fs id rs ts cs trs hst0).1 $$ Hin with ⟨_, Hin'⟩; iexact Hin'
        rw [hstrip] at Hfrac_s; cases v_sub with
        | _ => irevert Hfrac_s; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hst']; iintro %hf; cases hf
        | tuple vs =>
          icases (OwnValLoanFrac_struct_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt e0.fracMap fs id rs' ts' cs trs' vs hst').1 $$ Hfrac_s with ⟨%⟨hl1, hl2⟩, Hlist⟩
          icases (hstep_run fTys₂ vs (hl1.symm.trans hflen) hl2 heq_f) $$ [Hlist Hin_s] with ⟨%Γ', %Γ_symB', %hmeta', Hlist'⟩
          · iframe Hlist Hin_s
          iexists Γ', Γ_symB'; isplitr; · ipureintro; simpa [← hΩ'_eq] using hmeta'
          iapply (ownValLoanFrac_stripPatterns_mpr w ⟨fun _ _ => ⟨fun h => by cases hvr; cases h, fun h => by cases hvr; cases h⟩,
            fun _ _ h => by cases hvr; cases h, fun _ h => by cases hvr; cases h, fun _ h => by cases hvr; cases h, fun _ _ h => by cases hvr; cases h⟩ τ_h (.tuple vs)).comp ?_
          rw [hstrip]; simp only [w, hvr]; iapply (OwnValLoanFrac_struct_iff sc.env wit.L Γ' Γ_symB' wit.S γt F_h _ id rs' ts' cs trs' vs hst').2
          isplitr; · { ipureintro; exact ⟨by simp [mkFs, hlen, hl1], by simpa [mkFs, hlen, hflen] using hl2⟩ }; iexact Hlist'
    | some p =>
      rcases p with ⟨vid, disc⟩
      simp only [hvr] at hvar_e0
      obtain ⟨⟨fs', he_v', _⟩, _⟩ := hvar_e0
      have hfeq : fs' = fs := by rcases he_val with h1 | ⟨_, _, _, h1⟩ <;> rw [he_v'] at h1; cases h1; exact (SymVal.variant.inj h1).2.2.2
      subst hfeq
      have hst0 := structAdtFields?_to_fieldSymTys (hvr ▸ hadt); rw [← sc.henv_krate] at hst0
      have hen_eq := enumVariantFieldSymTys?_eqUpToErasedRegions (krateEnv := sc.env.krate) (vid := vid) (disc := disc) heq_adt
      rw [hst0] at hen_eq
      cases hen : enumVariantFieldSymTys? sc.env.krate id vid disc rs' ts' cs trs' with
      | none => simp [hen] at hen_eq
      | some vTys₂ =>
        rw [hen] at hen_eq; obtain ⟨hlen₂, heq_v⟩ := hen_eq
        rw [he_v'] at Hfrac Hin
        ihave Hfrac_s := (ownValLoanFrac_stripPatterns_mp (.variant id vid disc fs) (by simp) τ_h v_sub) $$ Hfrac
        ihave Hin_s : OwnSymBInnerList sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ss_in fs fieldTys $$ [Hin]
        · rcases hs_rel.1 with ⟨hnone, rfl⟩ | ⟨hfields, _⟩
          · rw [hnone] at Hin; iapply (eadt_ownSymBInnerList_replicate_none sc.env wit.L wit.Γ wit.Γ_symB wit.S γt fs fieldTys hflen); itrivial
          · rw [hfields] at Hin; icases (OwnSymBInner_fields_variant_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ss_in id vid disc fs rs ts cs trs hst0).1 $$ Hin with ⟨_, Hin'⟩; iexact Hin'
        rw [hstrip] at Hfrac_s; cases v_sub with
        | _ => irevert Hfrac_s; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | variant d' vs =>
          by_cases hd' : disc = d'
          · subst hd'
            icases (OwnValLoanFrac_variant_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt e0.fracMap id vid disc fs rs' ts' cs trs' vs hen).1 $$ Hfrac_s with ⟨%⟨hl1, hl2⟩, Hlist⟩
            icases (hstep_run vTys₂ vs (hl1.symm.trans hflen) hl2 heq_v) $$ [Hlist Hin_s] with ⟨%Γ', %Γ_symB', %hmeta', Hlist'⟩
            · iframe Hlist Hin_s
            iexists Γ', Γ_symB'; isplitr; · ipureintro; simpa [← hΩ'_eq] using hmeta'
            iapply (ownValLoanFrac_stripPatterns_mpr w ⟨fun _ _ => ⟨fun h => by cases hvr; cases h, fun h => by cases hvr; cases h⟩,
              fun _ _ h => by cases hvr; cases h, fun _ h => by cases hvr; cases h, fun _ h => by cases hvr; cases h, fun _ _ h => by cases hvr; cases h⟩ τ_h (.variant disc vs)).comp ?_
            rw [hstrip]; simp only [w, hvr]; iapply (OwnValLoanFrac_variant_iff sc.env wit.L Γ' Γ_symB' wit.S γt F_h id vid disc _ rs' ts' cs trs' vs hen).2
            isplitr; · { ipureintro; exact ⟨by simp [mkFs, hlen, hl1], by simpa [mkFs, hlen, hflen] using hl2⟩ }; iexact Hlist'
          · have hf0 : (id == id && disc == d') = false := by simp [beq_false_of_ne hd']
            irevert Hfrac_s; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hf0]; iintro %hf; cases hf
  have hdag_lift : ReplaceTargetDagLift sc wit pred rep slotRes' env' := fun Γ' Γ_symB' => by
    have hfresh_abs := eadt_fresh_abs_keys_ne_proj hfresh (Or.inr ⟨σ, .adt id rs ts cs trs, rfl⟩) hlook huniq hnonHole.1 hupd
    have hslot_A : ∀ A ∈ Ω₁.abs, ∀ p ∈ absInKeys A ++ wit.ectx.inWiresOf A.id ++ absOutKeys A ++ wit.ectx.outWiresOf A.id,
        ∀ a : sc.ctx.carrier p.2, (wit.slotRes p.1 p.2 a ⊢@{IProp GF} slotRes' p.1 p.2 a) ∧
          (slotRes' p.1 p.2 a ⊢@{IProp GF} wit.slotRes p.1 p.2 a) := fun A hA p hp a => by
      have hne_σs : ∀ s ∈ σs, ∀ r, p.1 ≠ .proj s r := fun s hs r => by
        rcases List.mem_append.mp hp with h1 | h2
        · rcases List.mem_append.mp h1 with h11 | h12
          · rcases List.mem_append.mp h11 with h111 | h112
            · exact hfresh_abs A hA p (List.mem_append_left _ h111) s hs r
            · exact eadt_wire_ne_proj (Or.inl h112) s r
          · exact hfresh_abs A hA p (List.mem_append_right _ h12) s hs r
        · exact eadt_wire_ne_proj (Or.inr h2) s r
      rw [hslot_pres p.1 p.2 a hne_σs]; exact ⟨.rfl, .rfl⟩
    have hproj_after : ProjSlotTyCoherent { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } } := by
      rw [← hΩ'_eq, hΩ'_eq]
      refine projSlotTyCoherent_expandProj_any (Or.inr ⟨σ, .adt id rs ts cs trs, rfl⟩) hfresh hlook huniq hnonHole.1 hupd
        hw_f.2.2.2.2.2.2.2.1 hw_f.2.2.2.2.2.2.1 (projSlotTyCoherent_replaceTarget_any hfresh (Or.inr ⟨σ, .adt id rs ts cs trs, rfl⟩)
          hw_f.2.2.2.2.2.2.1 hw_f.2.2.2.2.2.2.2.1 hlook huniq hnonHole.1 hupd hproj)
        pred rep hpred_p fun e _ e' hm => by
          obtain ⟨⟨σᵢ, tᵢ⟩, hmz, hs⟩ := List.mem_filterMap.mp hm; split at hs <;> cases hs; rename_i hc
          have hbt : tᵢ.hasBorrows = true := (Bool.and_eq_true _ _).mp hc |>.1
          exact ⟨σᵢ, tᵢ, _, rfl, (List.of_mem_zip hmz).1, by cases hvr : var? <;> simp [w, mkFs, hvr, symValContainsSymBTy] <;>
            exact ⟨_, List.mem_map.mpr ⟨(σᵢ, tᵢ), hmz, rfl⟩, by simp [SymVal.mkSym, hbt, symValContainsSymBTy]⟩⟩
    have halign_b : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true → ∃ id' rs' ts' cs' trs' R, e = .projLoans σ (.adt id' rs' ts' cs' trs') R := fun A hA e he hs ha => by
      have hm₀ : ∃ A₀ ∈ Ω.abs, e ∈ A₀.entries := by
        cases t with | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA; exact ⟨A, hA, he⟩
        | absHole aid idx C =>
          rcases inshr_absHole_replace_cases_any hlook (hnonHole.1 aid idx C rfl) (Or.inr ⟨σ, .adt id rs ts cs trs, rfl⟩) hupd with
            ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩
          all_goals
            have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid rfl)
            have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
            rcases List.mem_cons.mp (hpΩ₁.subset hA) with rfl | hrem
            · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx _ _ he₀
              rw [hset_eq] at he; simp only [List.mem_append, List.mem_singleton] at he
              rcases he with (hl | rfl) | hr; exact ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl)⟩
              · simp [AbsProjEntry.symId?] at hs
              · exact ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_right _ hr⟩
            · exact ⟨A, hpΩ.symm.subset (.tail _ hrem), he⟩
      obtain ⟨A₀, hA₀, hmem₀⟩ := hm₀
      obtain ⟨⟨id', rs', ts', cs', trs', hty_e, hkind_e, _⟩, _⟩ := halign A₀ hA₀ e hmem₀ hs ha
      cases e with | projLoans σ₀ bt R => simp at hs; subst hs; cases bt <;> simp [AbsProjEntry.ty?] at hty_e; rcases hty_e with ⟨rfl, rfl, rfl, rfl, rfl⟩; exact ⟨id', rs', ts', cs', trs', R, rfl⟩ | _ => simp [AbsProjEntry.kind] at hkind_e
    have hmain := expandAdt_prePackAdtBacks (env := sc.env) (ctx := sc.ctx) (bridge := sc.bridge) (MSpecs := sc.MSpecs)
      (L := wit.L) (Γ := Γ') (Γ_symB := Γ_symB') (S := wit.S) (γt := γt) (slotRes₁ := wit.slotRes) (slotRes₂ := slotRes') (U := wit.U)
      (ectx := wit.ectx) (edges := wit.edges) (F_abs := wit.F_abs) (Ω₁ := Ω₁)
      (env_exec := env_exec.withVals (fun _ => env'.vals)) σ id rs ts cs trs (var?.map Prod.fst) fieldTys origTup σs
      hnotin (fun _ => hsr_erase') hslot_A halign_b (by cases hvr : var? <;> simpa [hvr] using hready_pack) hproj_after
    have henv_eq : prePackAdtBacks sc.ctx Ω₁.abs σ id rs ts cs trs (var?.map Prod.fst) fieldTys origTup (σs.zip fieldTys) (env_exec.withVals (fun _ => env'.vals)) = env' := by
      dsimp only [env']; rw [hfold_adt, hfold_adt]
      have hf1 := eadt_foldl_if_preMapBack_env_eq adtFn Ω₁.abs (env_exec.withVals (fun _ => Γ_l1')) (env_exec.withVals (fun _ => env'.vals)) rfl rfl rfl
      rw [hf1.2.1]; congr 1; clear hf1 hfold_adt; cases env_exec; simp [SymExecEnv.withVals, hfold_vals]
    simpa [← hΩ'_eq, henv_eq] using hmain
  have hfr_backs : ∀ aid, Ω₁.AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty sc.ctx) := by
    dsimp only [env']; rw [hfold_adt]
    exact eadt_fr_backs_of_foldl_preMapBack_any (Or.inr ⟨σ, .adt id rs ts cs trs, rfl⟩) hlook huniq hnonHole.1 hupd adtFn _ env_exec rfl hfr_backs_orig
  have hsum0_w : ∀ o L' ℓ_p F₀, valShrFracSum o L' F₀ ℓ_p w = 0 ∧ valResFracSum o L' F₀ ℓ_p w = 0 := fun o L' ℓ_p F₀ => by
    have hs1 : valShrFracSumList o L' F₀ ℓ_p 0 mkFs = 0 :=
      valShrFracSumList_zero_of_all _ _ _ _ fun _ hf => by obtain ⟨⟨_, t⟩, _, rfl⟩ := List.mem_map.mp hf; cases ht : t.hasBorrows <;> simp [SymVal.mkSym, ht] <;> rw [valShrFracSum.eq_def]
    have hr1 : valResFracSumList o L' F₀ ℓ_p 0 mkFs = 0 :=
      valResFracSumList_zero_of_all _ _ _ _ fun _ hf => by obtain ⟨⟨_, t⟩, _, rfl⟩ := List.mem_map.mp hf; cases ht : t.hasBorrows <;> simp [SymVal.mkSym, ht] <;> rw [valResFracSum.eq_def]
    cases var? with | none => exact ⟨by rw [valShrFracSum.eq_def]; exact hs1, by rw [valResFracSum.eq_def]; exact hr1⟩ | some _ => exact ⟨by rw [valShrFracSum.eq_def]; exact hs1, by rw [valResFracSum.eq_def]; exact hr1⟩
  icases (CharonStateInterpBody_replaceTarget_any sc hbcoh delta γt γf fr Ω Ω₁ env_exec env' wit pred rep hpred_p hrep_p hrep_b
    hfresh hnot_comp (Or.inr ⟨σ, rfl⟩) (Or.inr (Or.inr ⟨id, rs, ts, cs, trs, rfl⟩)) rfl (fun _ => rfl) (fun _ => rfl)
    hw_f.1 hw_f.2.1 hw_f.2.2.1 hw_f.2.2.2.2.1 (fun _ _ h => by cases var? <;> cases h)
    hw_f.2.2.2.2.2.2.1 hw_f.2.2.2.2.2.2.2.1 hw_f.2.2.2.2.2.2.2.2 hw_f.2.2.2.1
    (fun o L' ℓ_p => ⟨by rw [valShrFracSum.eq_def], fun F₀ => ⟨by rw [valShrFracSum.eq_def], by rw [valResFracSum.eq_def]⟩⟩)
    hsum0_w hlook huniq hnonHole.1 habs_pt (fun s₀ e₀ hc hg s hs => hnot_valSym s₀ e₀ (Or.inl hc) hg s hs)
    hupd slotRes' (fun ℓ τ a => hslot_pres (.loan ℓ) τ a fun _ _ h => by cases h) ⟨rfl, rfl, hfr_backs, hnot_σs, hstat_eq_v⟩
    (hΩ'_eq ▸ hwf') hmut_c hmut₁_c h_hole_new h_hole_old hbr3 (fun _ h => by cases h)
    (fun h => by simp [SymVal.hasNoSymB] at h) hval hdag_lift
    extPin₁ extPin₂ (fun h => by
      simpa [← hΩ'_eq] using hextPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired slotRes' hslot_pres h)) $$ Hbody with
    ⟨%wit', Hbody'⟩
  imodintro; iframe Hframe Hpool; iexists env'; isplitl [Hψ]; · iexact Hψ
  iapply (CharonStateInterp_unfold sc γt γf fr Ω' env' extPin₂).2; iexists wit'; exact hΩ'_eq ▸ Hbody'

/-- Default-hook specialization of `CharonStateInterp_expandSymBStruct_ext`. -/
theorem CharonStateInterp_expandSymBStruct (sc : CharonStateCtx T GF Eff pc krate fd) (hbcoh : ExpandSymBEnvCoherent sc)
    (hadt_erase : AdtCodecEraseCoh krate sc.opaqueAdts sc.ctx) (delta : ExpandAdtUpstreamDelta sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω₁ : SymState} {env_exec : SymExecEnv sc.ctx} {t : SymLoanTarget} {σ : SymId} {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy} {σs : List SymId}
    (hlook : t.read? Ω = some (.symB σ (.adt id rs ts cs trs))) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
      (∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in)))
    (hadt : structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (var?, fieldTys)) (hlen : σs.length = fieldTys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (hsub : ∀ tᵢ ∈ fieldTys, ∀ ρ ∈ tᵢ.allRegions, ρ = .erased ∨ (SymTy.adt id rs ts cs trs).containsRegion ρ = true)
    (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∃ id' rs' ts' cs' trs', e.ty? = some (.adt id' rs' ts' cs' trs') ∧ e.kind = .projLoans ∧
        (SymTy.adt id' rs' ts' cs' trs').eqUpToRegions (.adt id rs ts cs trs) = true) ∧
      (∀ ρ ∈ e.regions, (SymTy.tuple fieldTys).containsRegion ρ = true))
    (hupd : t.replaceWithVal? Ω (let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty; match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs) = some Ω₁)
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF} :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } }
    CharonStateInterp sc γt γf fr Ω env_exec -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (ExpandSymBStructXf sc Ω₁.abs σ id rs ts cs trs var? fieldTys σs env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  CharonStateInterp_expandSymBStruct_ext sc hbcoh hadt_erase delta _ _ γt γf fr hlook huniq hnonHole hadt hlen hnodup hfresh hsub halign hupd (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

/-! ## Section 4: Slim `ExpandAdtB3aHooks`, `ReorgOneWithEnv_expandAdt_sound{_ext}`, & Canaries -/

/-- Slim static + upstream-delta bundle for all 6 `ReorgOneWithEnv` ADT / Tuple / Box expansion rules
    (`M49a`), free of all false runtime restrictions (`[P1-B107-1..9]`). -/
structure ExpandAdtB3aHooks {T : Type} [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) : Type 2 where
  ecoh : ExpandAdtEnvCoherent sc
  hbcoh : ExpandSymBEnvCoherent sc
  hadt_erase : AdtCodecEraseCoh krate sc.opaqueAdts sc.ctx
  delta : ExpandAdtUpstreamDelta sc

/-- Exhaustive 6-constructor predicate for `ReorgOneWithEnv.expandSym*` steps (`M49a`). -/
abbrev IsExpandAdtStep {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (opaqueAdts : List TypeDeclId) {Ω Ω' : SymState} {xf} (hstep : ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω' xf) : Prop :=
  (∃ t σ elemTys σs h1 h2 h3 h4 h5 h6 h7 h8,
    (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω'' xf'') =
      ⟨Ω', _, ReorgOneWithEnv.expandSymTuple (t := t) (σ := σ) (elemTys := elemTys) (σs := σs) h1 h2 h3 h4 h5 h6 h7 h8⟩) ∨
  (∃ Ω₁ t σ elemTys σs h1 h2 h3 h4 h5 h6 h7 h8,
    (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω'' xf'') =
      ⟨_, _, ReorgOneWithEnv.expandSymBTuple (Ω₁ := Ω₁) (t := t) (σ := σ) (elemTys := elemTys) (σs := σs) h1 h2 h3 h4 h5 h6 h7 h8⟩) ∨
  (∃ t σ id rs ts cs trs var? fieldTys σs h1 h2 h3 h4 h5 h6 h7 h8 h9,
    (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω'' xf'') =
      ⟨Ω', _, ReorgOneWithEnv.expandSymStruct (t := t) (σ := σ) (id := id) (rs := rs) (ts := ts) (cs := cs) (trs := trs) (var? := var?) (fieldTys := fieldTys) (σs := σs) h1 h2 h3 h4 h5 h6 h7 h8 h9⟩) ∨
  (∃ Ω₁ t σ id rs ts cs trs var? fieldTys σs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
    (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω'' xf'') =
      ⟨_, _, ReorgOneWithEnv.expandSymBStruct (Ω₁ := Ω₁) (t := t) (σ := σ) (id := id) (rs := rs) (ts := ts) (cs := cs) (trs := trs) (var? := var?) (fieldTys := fieldTys) (σs := σs) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩) ∨
  (∃ t σ σ' innerTy h1 h2 h3 h4 h5 h6,
    (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω'' xf'') =
      ⟨Ω', _, ReorgOneWithEnv.expandSymBox (t := t) (σ := σ) (σ' := σ') (innerTy := innerTy) h1 h2 h3 h4 h5 h6⟩) ∨
  (∃ Ω₁ t σ σ' innerTy h1 h2 h3 h4 h5 h6,
    (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω'' xf'') =
      ⟨_, _, ReorgOneWithEnv.expandSymBBox (Ω₁ := Ω₁) (t := t) (σ := σ) (σ' := σ') (innerTy := innerTy) h1 h2 h3 h4 h5 h6⟩)

/-- Unified `ReorgOneWithEnv` soundness dispatcher for all 6 ADT/Tuple/Box expansion rules with `{extPin}`
    (`[P1-B107-6]`-synced with `ReorgSound.ReorgExtPinStable.expandAdt`). -/
theorem ReorgOneWithEnv_expandAdt_sound_ext (sc : CharonStateCtx T GF Eff pc krate fd) (hooks : ExpandAdtB3aHooks GF sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {xf} (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (hisExpand : IsExpandAdtStep sc.ctx sc.sglobSig sc.opaqueAdts hstep)
    (hextPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet slotRes' F_abs',
      (slotRes' = slotRes ∨
        (∃ Ω₁ t σ σ' innerTy h1 h2 h3 h4 h5 h6,
          (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
            ⟨_, _, ReorgOneWithEnv.expandSymBBox (Ω₁ := Ω₁) (t := t) (σ := σ) (σ' := σ') (innerTy := innerTy) h1 h2 h3 h4 h5 h6⟩ ∧
          slotRes' = slotRes.precomp (boxSlotResKey σ σ')) ∨
        (∃ σs : List SymId, (∀ s ∈ σs, Ω.SymFresh s) ∧
          ∀ k τ a, (∀ s ∈ σs, ∀ r, k ≠ .proj s r) → slotRes' k τ a = slotRes k τ a)) →
      (F_abs' = F_abs ∨ ∃ (Ω₁ : SymState) (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry),
        (∃ (t : SymLoanTarget) (w : SymVal), (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) ∧
          (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
          t.replaceWithVal? Ω w = some Ω₁) ∧
        (∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs) ∧
        (∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ' τ rs, e' = .projLoans σ' τ rs ∧ Ω.SymFresh σ') ∧
        Ω'.abs = Ω₁.abs.map (fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] }) ∧
        F_abs' = fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (F_abs aid) | none => F_abs aid) →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet → extPin₂ Ω' L S slotRes' U edges ectx F_abs' shrReqs extRet) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂) := by
  rcases hisExpand with ⟨t, σ, elemTys, σs, h1, h2, h3, h4, h5, h6, h7, h8, heq⟩ | ⟨Ω₁, t, σ, elemTys, σs, h1, h2, h3, h4, h5, h6, h7, h8, heq⟩ |
    ⟨t, σ, id, rs, ts, cs, trs, var?, fieldTys, σs, h1, h2, h3, h4, h5, h6, h7, h8, h9, heq⟩ |
    ⟨Ω₁, t, σ, id, rs, ts, cs, trs, var?, fieldTys, σs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, heq⟩ |
    ⟨t, σ, σ', innerTy, h1, h2, h3, h4, h5, h6, heq⟩ | ⟨Ω₁, t, σ, σ', innerTy, h1, h2, h3, h4, h5, h6, heq⟩
  · cases heq
    exact CharonStateInterp_expandSymTuple_ext sc hooks.ecoh hooks.hbcoh hooks.delta extPin₁ extPin₂ γt γf fr h1 h2 h3 h4 h5 h6 h7 h8
      fun L S sr U ed ec Fa sq er hp => hextPin L S sr U ed ec Fa sq er sr Fa (Or.inl rfl) (Or.inl rfl) hp
  · cases heq
    let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.tuple _) _ => σ₀ == σ | _ => false
    let rep : AbsProjEntry → List AbsProjEntry := fun e => (σs.zip elemTys).filterMap fun (σᵢ, tᵢ) =>
      let Rᵢ := e.regions.filter (tᵢ.containsRegion ·); if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
    exact CharonStateInterp_expandSymBTuple_ext sc hooks.hbcoh hooks.delta extPin₁ extPin₂ γt γf fr h1 h2 h3 h4 h5 h6 h7 h8
      fun L S sr U ed ec Fa sq er sr' hpres hp => hextPin L S sr U ed ec Fa sq er sr' _
        (Or.inr (Or.inr ⟨σs, h6, hpres⟩)) (Or.inr ⟨Ω₁, pred, rep,
        ⟨t, _, h2, h3, h8⟩, (fun e he => by cases e <;> simp [pred] at he; exact ⟨_, _, _, rfl⟩),
        (fun e _ e' hm => by obtain ⟨⟨σᵢ, tᵢ⟩, hmz, hs⟩ := List.mem_filterMap.mp hm; split at hs <;> cases hs; exact ⟨σᵢ, tᵢ, _, rfl, h6 σᵢ (eadt_mem_zip_left hmz)⟩),
        (by congr 1; apply List.map_congr_left; intro A _; congr 1; induction A.entries with | nil => rfl | cons e es ih =>
          cases e with | projLoans _ bt _ => cases bt <;> simp [expandSymTupleInEntries, pred, rep, AbsProjEntry.regions, ih] | _ => simp [expandSymTupleInEntries, pred, ih]), rfl⟩) hp
  · cases heq
    exact CharonStateInterp_expandSymStruct_ext sc hooks.ecoh hooks.hbcoh hooks.hadt_erase hooks.delta extPin₁ extPin₂ γt γf fr h1 h2 h3 h4 h5 h6 h7 h8 h9
      fun L S sr U ed ec Fa sq er hp => hextPin L S sr U ed ec Fa sq er sr Fa (Or.inl rfl) (Or.inl rfl) hp
  · cases heq
    let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.adt _ _ _ _ _) _ => σ₀ == σ | _ => false
    let rep : AbsProjEntry → List AbsProjEntry := fun e => (σs.zip fieldTys).filterMap fun (σᵢ, tᵢ) =>
      let Rᵢ := e.regions.filter (tᵢ.containsRegion ·); if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
    exact CharonStateInterp_expandSymBStruct_ext sc hooks.hbcoh hooks.hadt_erase hooks.delta extPin₁ extPin₂ γt γf fr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      fun L S sr U ed ec Fa sq er sr' hpres hp => hextPin L S sr U ed ec Fa sq er sr' _
        (Or.inr (Or.inr ⟨σs, h7, hpres⟩)) (Or.inr ⟨Ω₁, pred, rep,
        ⟨t, _, h2, h3.1, h10⟩, (fun e he => by cases e <;> simp [pred] at he; exact ⟨_, _, _, rfl⟩),
        (fun e _ e' hm => by obtain ⟨⟨σᵢ, tᵢ⟩, hmz, hs⟩ := List.mem_filterMap.mp hm; split at hs <;> cases hs; exact ⟨σᵢ, tᵢ, _, rfl, h7 σᵢ (eadt_mem_zip_left hmz)⟩),
        (by congr 1; apply List.map_congr_left; intro A _; congr 1; induction A.entries with | nil => rfl | cons e es ih =>
          cases e with | projLoans _ bt _ => cases bt <;> simp [expandSymStructInEntries, pred, rep, AbsProjEntry.regions, ih] | _ => simp [expandSymStructInEntries, pred, ih]), rfl⟩) hp
  · cases heq
    exact CharonStateInterp_expandSymBox_ext sc hooks.hbcoh hooks.delta extPin₁ extPin₂ γt γf fr h1 h2 h3 h4 h5 h6
      fun L S sr U ed ec Fa sq er hp => hextPin L S sr U ed ec Fa sq er sr Fa (Or.inl rfl) (Or.inl rfl) hp
  · cases heq
    let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.box _) _ => σ₀ == σ | _ => false
    let rep : AbsProjEntry → List AbsProjEntry := fun | .projLoans _ _ R =>
      let Rᵢ := R.filter (innerTy.containsRegion ·); if innerTy.hasBorrows && !Rᵢ.isEmpty then [.projLoans σ' innerTy Rᵢ] else [] | _ => []
    exact CharonStateInterp_expandSymBBox_ext sc hooks.hbcoh hooks.delta extPin₁ extPin₂ γt γf fr h1 h2 h3 h4 h5 h6
      fun L S sr U ed ec Fa sq er hp => hextPin L S sr U ed ec Fa sq er _ _
        (Or.inr (Or.inl ⟨Ω₁, t, σ, σ', innerTy, h1, h2, h3, h4, h5, h6, rfl, rfl⟩))
        (Or.inr ⟨Ω₁, pred, rep, ⟨t, _, h2, h3, h6⟩, (fun e he => by cases e <;> simp [pred] at he; exact ⟨_, _, _, rfl⟩),
          (fun e _ e' hm => by cases e <;> simp [rep] at hm; split at hm <;> simp at hm; subst hm; exact ⟨_, _, _, rfl, h4⟩),
          (by congr 1; apply List.map_congr_left; intro A _; congr 1; induction A.entries with | nil => rfl | cons e es ih =>
            cases e with | projLoans _ bt _ => cases bt <;> simp [expandSymBoxInEntries, pred, rep, ih] <;> split <;> simp [ih] | _ => simp [expandSymBoxInEntries, pred, ih]), rfl⟩) hp
where
  eadt_mem_zip_left {α β : Type} {a : α} {b : β} : ∀ {xs : List α} {ys : List β}, (a, b) ∈ xs.zip ys → a ∈ xs
    | _ :: xs, _ :: ys, h => by rcases List.mem_cons.mp h with hhd | htl; exact (Prod.mk.inj hhd).1 ▸ .head _; exact .tail _ (eadt_mem_zip_left htl)
    | [], _, h | _ :: _, [], h => by simp at h

/-- Default-hook specialization of `ReorgOneWithEnv_expandAdt_sound_ext`. -/
theorem ReorgOneWithEnv_expandAdt_sound (sc : CharonStateCtx T GF Eff pc krate fd) (hooks : ExpandAdtB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) {Ω Ω' : SymState} {xf}
    (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf) (hisExpand : IsExpandAdtStep sc.ctx sc.sglobSig sc.opaqueAdts hstep) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  ReorgOneWithEnv_expandAdt_sound_ext sc hooks _ _ γt γf fr env_exec TermPost Ψ hstep hisExpand (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

end ReorgSoundExpandAdtMain

section SurfaceCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example : ∀ (sc : CharonStateCtx T GF Eff pc krate fd) (hooks : ExpandAdtB3aHooks GF sc), ExpandSymBEnvCoherent sc := fun _ h => h.hbcoh
private example : ∀ (sc : CharonStateCtx T GF Eff pc krate fd) (hooks : ExpandAdtB3aHooks GF sc), ExpandAdtUpstreamDelta sc := fun _ h => h.delta

end SurfaceCanaries

end Aeneas.IrisWP
