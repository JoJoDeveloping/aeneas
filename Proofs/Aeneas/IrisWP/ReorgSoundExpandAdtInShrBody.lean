/-
  Phase-2 Wave-3B Body Transport (`CharonStateInterpBody_replaceTarget_any`)
  (`Aeneas.IrisWP.ReorgSoundExpandAdtInShrBody`, companion to `ReorgSoundExpandAdtInShr` for `M49a`).

  Eliminates ALL mathematically-false static/runtime assumptions (`[P1-B107-1..9]`):
  1. **Section 1**: Pure field-insertion & `fAbsFreeCoherent` helpers + `anonBranch3_wand_replace_of_symB_any`
     (supporting arbitrary `.loanShr` nesting via `inshr_ctx_decomposeAtPred` + `ΓB''.erase σ`).
  2. **Section 2**: `CharonStateInterpBody_replaceTarget_any` (all 20 conjuncts, supporting arbitrary
     `t.insideLoanShr`, both `.symHole` and `.absHole` `.borrowMut`/`.loanShr`, and `LocalShrLoanLedger` /
     `LocalShrSidecar` for both `ownsSnap = false` (`⌜False⌝`) and `ownsSnap = true`).
-/
import Proofs.Aeneas.IrisWP.ReorgSoundExpandAdtInShr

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

section ReorgSoundExpandAdtInShrBodySec

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-! ## Section 1: Pure Helpers, `fAbsFreeCoherent` Transport, & `anonBranch3_wand_replace_of_symB_any` -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem inshr_symValContainsSymTy_to_upper {σ : SymId} {τ₀ : SymTy} {v : SymVal}
    (h : symValContainsSymTy σ τ₀ v) : SymValContainsSymTy σ τ₀ v := by
  induction h with
  | sym => exact .sym | box _ ih => exact .box ih | borrowMut _ ih => exact .borrowMut ih | loanShr _ ih => exact .loanShr ih
  | tuple hf _ ih => exact .tuple hf ih | variant hf _ ih => exact .variant hf ih | array hf _ ih => exact .array hf ih | slice hf _ ih => exact .slice hf ih

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem inshr_symValContainsSymTy_of_upper {σ : SymId} {τ₀ : SymTy} {v : SymVal}
    (h : SymValContainsSymTy σ τ₀ v) : symValContainsSymTy σ τ₀ v := by
  induction h with
  | sym => exact .sym | box _ ih => exact .box ih | borrowMut _ ih => exact .borrowMut ih | loanShr _ ih => exact .loanShr ih
  | tuple hf _ ih => exact .tuple hf ih | variant hf _ ih => exact .variant hf ih | array hf _ ih => exact .array hf ih | slice hf _ ih => exact .slice hf ih

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem inshr_symB_contains_of_read? {Ω : SymState} {t : SymLoanTarget} {σ : SymId} {τ : SymTy}
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlook : t.read? Ω = some (.symB σ τ)) : σ ∈ Ω.allSyms ∧ Ω.containsSymB σ := by
  have hc : Ω.containsSymB σ := by
    cases t with
    | symHole h_u => cases h_u with
      | localHole x C =>
        simp only [SymLoanTarget.read?, SymHole.read?] at hlook
        cases hx : Ω.getLocal? x <;> simp [hx] at hlook; rename_i sl; cases sl <;> simp at hlook
        rw [SymValCtx.extract?_eq_some_iff] at hlook
        exact Or.inl ⟨x, _, hx, by rw [← hlook, SymVal.containsSymB_iff_mem_symBsInVal]; exact mem_symBsInVal_plug C (.symB σ τ) σ (.inl (by simp [SymVal.symBsInVal]))⟩
      | anonHole u C =>
        simp only [SymLoanTarget.read?, SymHole.read?] at hlook
        cases hu : Ω.getAnon? u <;> simp [hu] at hlook
        rw [SymValCtx.extract?_eq_some_iff] at hlook
        exact Or.inr (Or.inl ⟨u, _, hu, by rw [← hlook, SymVal.containsSymB_iff_mem_symBsInVal]; exact mem_symBsInVal_plug C (.symB σ τ) σ (.inl (by simp [SymVal.symBsInVal]))⟩)
    | absHole aid idx C =>
      simp only [SymLoanTarget.read?] at hlook; cases hfa : Ω.findAbs? aid <;> simp [hfa] at hlook; rename_i A
      cases he : A.entries[idx]? <;> simp [he] at hlook; rename_i e
      obtain ⟨vr, hvr, hex⟩ := Option.bind_eq_some_iff.mp hlook
      rw [SymValCtx.extract?_eq_some_iff] at hex
      cases e with
      | borrowMut ℓ v =>
        simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hvr; subst hvr
        exact Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨_, List.mem_of_getElem? he, by
          simp [AbsProjEntry.containsSymB]; rw [SymVal.containsSymB_iff_mem_symBsInVal]; exact mem_symBsInVal_plug C (.symB σ τ) σ (.inl (by simp [SymVal.symBsInVal]))⟩⟩)
      | loanShr ℓ s =>
        simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hvr; subst hvr
        exact Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨_, List.mem_of_getElem? he, by
          simp [AbsProjEntry.containsSymB]; rw [SymVal.containsSymB_iff_mem_symBsInVal]; exact mem_symBsInVal_plug C (.symB σ τ) σ (.inl (by simp [SymVal.symBsInVal]))⟩⟩)
      | loanMut _ _ | borrowShr _ _ =>
        simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hvr; subst hvr
        cases C <;> simp [SymValCtx.plug] at hex; exact absurd rfl (hnonHole aid idx .hole rfl)
      | _ => simp [AbsProjEntry.loanVal?] at hvr
  exact ⟨os_symStateContainsSymB_mem_allSyms hc, hc⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem inshr_insertFieldHiListSym_pure
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx} :
    ∀ (σs : List SymId) (tys : List SymTy) (fs : FieldHiList T GF Eff pc)
      (tup : rightProdType (tys.map ctx.carrier)) (b : fs.HiTy)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_l1 : SymValEnv ctx),
      FieldHiListResolved env tys fs → σs.Nodup → σs.length = tys.length →
      FieldHiListCarrierRel env ctx bridge.rel tys fs hres_fs tup b →
      ∃ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_l1' : SymValEnv ctx),
        bindSymsRightProd? ctx σs tys tup Γ_l1 = some Γ_l1' ∧
        (∀ σ' τ', σ' ∉ σs → Γ'.get? σ' = Γ.get? σ' ∧ Γ_l1' σ' τ' = Γ_l1 σ' τ') ∧
        (∀ (i : Nat) σᵢ tyᵢ, σs[i]? = some σᵢ → tys[i]? = some tyᵢ →
          ∃ (Hᵢ : HiTyRel T GF Eff pc) (hresᵢ : env.resolve? tyᵢ = some Hᵢ) (aᵢ : Hᵢ.HiTy) (aᵢ_l1 : ctx.carrier tyᵢ),
            Γ'.Binds σᵢ Hᵢ aᵢ ∧ Γ_l1' σᵢ tyᵢ = some aᵢ_l1 ∧ bridge.rel tyᵢ Hᵢ hresᵢ aᵢ_l1 aᵢ)
  | [], [], .nil, _, _, Γ, Γ_l1, _, _, _, _ =>
    ⟨Γ, Γ_l1, rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ hs => by simp at hs⟩
  | [σ], [ty], .cons H .nil, a, b, Γ, Γ_l1, hres_fs, _, _, hrel => by
    refine ⟨Γ.insert σ H b, Γ_l1.insert σ ty a, by simp [bindSymsRightProd?], fun σ' τ' hn => ?_, fun i σᵢ tyᵢ hs ht => ?_⟩
    · have hne : σ' ≠ σ := fun he => hn (he ▸ .head _)
      exact ⟨SymValTypedEnv.get?_insert_ne Γ hne H b, SymValEnv.insert_ne Γ_l1 ty τ' a (Or.inl hne)⟩
    · cases i with
      | succ _ => simp at hs
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs ht; subst hs ht
        exact ⟨H, hres_fs.1, b, a, SymValTypedEnv.binds_insert_self Γ σ H b, SymValEnv.insert_self Γ_l1 σ ty a, hrel⟩
  | σ₁ :: σ₂ :: σs, ty₁ :: ty₂ :: tys, .cons H₁ (.cons H₂ rest), (a₁, a_tl), (b₁, b_tl),
      Γ, Γ_l1, hres_fs, hnd, hlen, hrel => by
    rw [List.nodup_cons] at hnd; simp only [List.length_cons, Nat.succ.injEq] at hlen
    obtain ⟨Γ', Γ_l1', hbind, hpres, hget⟩ := inshr_insertFieldHiListSym_pure (σ₂ :: σs) (ty₂ :: tys) (.cons H₂ rest)
      a_tl b_tl (Γ.insert σ₁ H₁ b₁) (Γ_l1.insert σ₁ ty₁ a₁) hres_fs.2 hnd.2 hlen hrel.2
    refine ⟨Γ', Γ_l1', by unfold bindSymsRightProd?; exact hbind, fun σ' τ' hnot => ?_, fun i σᵢ tyᵢ hs ht => ?_⟩
    · have hne1 : σ' ≠ σ₁ := fun he => hnot (he ▸ .head _)
      exact ⟨(hpres σ' τ' (fun hm => hnot (.tail _ hm))).1.trans (SymValTypedEnv.get?_insert_ne Γ hne1 H₁ b₁),
        (hpres σ' τ' (fun hm => hnot (.tail _ hm))).2.trans (SymValEnv.insert_ne Γ_l1 ty₁ τ' a₁ (Or.inl hne1))⟩
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs ht; subst hs ht
        obtain ⟨b₀, hg0, hH, hbeq⟩ := SymValTypedEnv.binds_insert_self Γ σ₁ H₁ b₁
        exact ⟨H₁, hres_fs.1, b₁, a₁, ⟨b₀, (hpres σ₁ ty₁ hnd.1).1.trans hg0, hH, hbeq⟩,
          (hpres σ₁ ty₁ hnd.1).2.trans (SymValEnv.insert_self Γ_l1 σ₁ ty₁ a₁), hrel.1⟩
      | succ j => exact hget j σᵢ tyᵢ hs ht
  | _, _, _, _, _, _, _, hres_fs, _, hlen, _ => by
    exfalso; cases ‹List SymId› <;> cases ‹List SymTy› <;> cases ‹FieldHiList T GF Eff pc› <;>
      simp [FieldHiListResolved] at hres_fs hlen

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem inshr_fAbsFreeCoherent_to_mid_any {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    {F_abs F_abs_free : AbsId → List AbsEntryFrac} {bag : CallShrWandsBag T GF Eff pc S L γt}
    {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv}
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hupd : t.replaceWithVal? Ω w = some Ω₁)
    (hloans₁_sub : ∀ ℓ, ℓ ∈ Ω₁.allLoans → ℓ ∈ Ω.allLoans)
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hf : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag) :
    CallShrWandsBag.fAbsFreeCoherent Ω₁ F_abs F_abs_free bag := by
  rcases hf with ⟨hp_ok, ⟨hrel_nd, hrel_ok⟩, hA_ok, hwf_w⟩
  have hrel_ok₁ : ∀ r ∈ bag.relays, ¬ Ω₁.containsLoan r.ℓ_root ∧ optQpVal r.q_ret + bag.cancelledFracSym r.ℓ_root = r.q_tot.val :=
    fun r hr => ⟨fun hl => (hrel_ok r hr).1 ((mem_allLoans_iff_containsLoan Ω r.ℓ_root).mp (hloans₁_sub r.ℓ_root ((mem_allLoans_iff_containsLoan Ω₁ r.ℓ_root).mpr hl))),
      (hrel_ok r hr).2⟩
  cases t with
  | symHole _ =>
    have hΩ₁_abs : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hupd
    exact ⟨fun w hw p hp hnc => hΩ₁_abs ▸ hp_ok w hw p hp hnc, ⟨hrel_nd, hrel_ok₁⟩,
      fun A hA => hA_ok A (hΩ₁_abs ▸ hA), by simpa [CallShrWandsBag.WandListWf, hΩ₁_abs] using hwf_w⟩
  | absHole aid idx C =>
    rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf hupd with
      ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩
    · have hA₀_mem := List.mem_of_find?_eq_some hfa
      have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
      have hmap_back : ∀ A₁ ∈ (Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))).abs,
          ∃ A ∈ Ω.abs, A₁.id = A.id ∧
            (A₁.entries = A.entries ∨ (A = A₀ ∧ A₁.entries = A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))) := fun A₁ hA₁ => by
        rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
        · exact ⟨A₀, hA₀_mem, rfl, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨A₁, hpΩ.symm.subset (.tail _ hrem), rfl, Or.inl rfl⟩
      have hmap_fwd : ∀ A ∈ Ω.abs, ∃ A₁ ∈ (Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))).abs,
          A₁.id = A.id ∧ (A₁.entries = A.entries ∨ (A = A₀ ∧ A₁.entries = A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))) := fun A hA => by
        by_cases hid : A.id = aid
        · have hAe : A = A₀ := hwf.partialWF.abs_eq_of_findAbs? hfa hA hid; subst hAe
          exact ⟨_, hpΩ₁.symm.subset (.head _), rfl, Or.inr ⟨rfl, rfl⟩⟩
        · have hrem := (List.mem_cons.mp (hpΩ.subset hA)).resolve_left fun h => hid (h ▸ (findAbs?_id hfa).symm)
          exact ⟨A, hpΩ₁.symm.subset (.tail _ hrem), rfl, Or.inl rfl⟩
      refine ⟨fun w hw p hp hnc => ?_, ⟨hrel_nd, hrel_ok₁⟩, fun A₁ hA₁ => ?_, ?_⟩
      · obtain ⟨A, hA, hid, ty, hget⟩ := hp_ok w hw p hp hnc; obtain ⟨A₁, hA₁, hid₁, hor⟩ := hmap_fwd A hA
        rcases hor with heq | ⟨rfl, heq⟩
        · exact ⟨A₁, hA₁, hid₁ ▸ hid, ty, heq ▸ hget⟩
        · have hne : p.idx ≠ idx := fun heq_i => by subst heq_i; rw [he₀] at hget; cases hget
          exact ⟨A₁, hA₁, hid₁ ▸ hid, ty, by rw [heq, List.getElem?_set_ne _ _ hne]; exact hget⟩
      · obtain ⟨A, hA, hid, hor⟩ := hmap_back A₁ hA₁; obtain ⟨h1, h2, h3, h4⟩ := hA_ok A hA
        rcases hor with heq | ⟨rfl, heq⟩
        · refine ⟨hid ▸ h1, hid ▸ heq ▸ h2, hid ▸ heq ▸ h3, fun i e he => ?_⟩; rw [hid, heq]; exact h4 i e (heq ▸ he)
        · refine ⟨hid ▸ h1, by simp [hid, heq, h2], by simp [hid, heq, h3], fun i e he => ?_⟩
          rw [hid]; by_cases hi : i = idx
          · subst hi; simp only [heq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp he₀).1, Option.mem_def, Option.some.injEq] at he
            subst he; exact h4 idx (.borrowMut ℓ_b (C_in.plug v_old)) he₀
          · rw [heq, List.getElem?_set_ne _ _ hi] at he; exact h4 i e he
      · clear hp_ok hrel_nd hrel_ok hrel_ok₁ hA_ok
        induction bag.wands with
        | nil => trivial
        | cons w₀ ws ih =>
          rcases hwf_w with ⟨h1, h2, h3, h4, h5, h6, h7, h8, htl⟩
          have hls_map : ∀ A ∈ Ω.abs, ∀ ℓ_r sn, .loanShr ℓ_r sn ∈ A.entries →
              ∃ A₁ ∈ (Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))).abs, A₁.id = A.id ∧ ∃ sn', .loanShr ℓ_r sn' ∈ A₁.entries := fun A hA ℓ_r sn hm => by
            obtain ⟨A₁, hA₁, hid, hor⟩ := hmap_fwd A hA
            rcases hor with heq | ⟨rfl, heq⟩; exact ⟨A₁, hA₁, hid, sn, heq ▸ hm⟩
            · obtain ⟨k, hgk⟩ := List.mem_iff_getElem?.mp hm
              have hne : k ≠ idx := fun h => by subst h; rw [he₀] at hgk; cases hgk
              exact ⟨A₁, hA₁, hid, sn, heq ▸ List.mem_of_getElem? (by rw [List.getElem?_set_ne _ _ (Ne.symm hne)]; exact hgk)⟩
          refine ⟨h1, h2, h3, h4, fun q hq hqc => ?_, h6, h7, fun p hp hnc => ?_, ih htl⟩
          · obtain ⟨hloc, hown⟩ := h5 q hq hqc
            exact ⟨hloc.imp (fun ⟨A, hA, hid, sn, hsn⟩ => let ⟨A₁, hA₁, hid₁, sn', hsn₁⟩ := hls_map A hA q.ℓ_in sn hsn; ⟨A₁, hA₁, hid₁ ▸ hid, sn', hsn₁⟩) id, hown⟩
          · exact (h8 p hp hnc).imp (fun ⟨A, hA, hid, sn, hsn⟩ => let ⟨A₁, hA₁, hid₁, sn', hsn₁⟩ := hls_map A hA p.1 sn hsn; ⟨A₁, hA₁, hid₁ ▸ hid, sn', hsn₁⟩) id
    · have hA₀_mem := List.mem_of_find?_eq_some hfa
      have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
      have hmap_back : ∀ A₁ ∈ (Ω.updateAbsEntries aid (A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w)))).abs,
          ∃ A ∈ Ω.abs, A₁.id = A.id ∧
            (A₁.entries = A.entries ∨ (A = A₀ ∧ A₁.entries = A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w)))) := fun A₁ hA₁ => by
        rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
        · exact ⟨A₀, hA₀_mem, rfl, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨A₁, hpΩ.symm.subset (.tail _ hrem), rfl, Or.inl rfl⟩
      have hmap_fwd : ∀ A ∈ Ω.abs, ∃ A₁ ∈ (Ω.updateAbsEntries aid (A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w)))).abs,
          A₁.id = A.id ∧ (A₁.entries = A.entries ∨ (A = A₀ ∧ A₁.entries = A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w)))) := fun A hA => by
        by_cases hid : A.id = aid
        · have hAe : A = A₀ := hwf.partialWF.abs_eq_of_findAbs? hfa hA hid; subst hAe
          exact ⟨_, hpΩ₁.symm.subset (.head _), rfl, Or.inr ⟨rfl, rfl⟩⟩
        · have hrem := (List.mem_cons.mp (hpΩ.subset hA)).resolve_left fun h => hid (h ▸ (findAbs?_id hfa).symm)
          exact ⟨A, hpΩ₁.symm.subset (.tail _ hrem), rfl, Or.inl rfl⟩
      refine ⟨fun w hw p hp hnc => ?_, ⟨hrel_nd, hrel_ok₁⟩, fun A₁ hA₁ => ?_, ?_⟩
      · obtain ⟨A, hA, hid, ty, hget⟩ := hp_ok w hw p hp hnc; obtain ⟨A₁, hA₁, hid₁, hor⟩ := hmap_fwd A hA
        rcases hor with heq | ⟨rfl, heq⟩
        · exact ⟨A₁, hA₁, hid₁ ▸ hid, ty, heq ▸ hget⟩
        · have hne : p.idx ≠ idx := fun heq_i => by subst heq_i; rw [he₀] at hget; cases hget
          exact ⟨A₁, hA₁, hid₁ ▸ hid, ty, by rw [heq, List.getElem?_set_ne _ _ hne]; exact hget⟩
      · obtain ⟨A, hA, hid, hor⟩ := hmap_back A₁ hA₁; obtain ⟨h1, h2, h3, h4⟩ := hA_ok A hA
        rcases hor with heq | ⟨rfl, heq⟩
        · refine ⟨hid ▸ h1, hid ▸ heq ▸ h2, hid ▸ heq ▸ h3, fun i e he => ?_⟩; rw [hid, heq]; exact h4 i e (heq ▸ he)
        · refine ⟨hid ▸ h1, by simp [hid, heq, h2], by simp [hid, heq, h3], fun i e he => ?_⟩
          rw [hid]; by_cases hi : i = idx
          · subst hi; simp only [heq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp he₀).1, Option.mem_def, Option.some.injEq] at he
            subst he; exact h4 idx (.loanShr ℓ_b (C_in.plug v_old)) he₀
          · rw [heq, List.getElem?_set_ne _ _ hi] at he; exact h4 i e he
      · clear hp_ok hrel_nd hrel_ok hrel_ok₁ hA_ok
        induction bag.wands with
        | nil => trivial
        | cons w₀ ws ih =>
          rcases hwf_w with ⟨h1, h2, h3, h4, h5, h6, h7, h8, htl⟩
          have hls_map : ∀ A ∈ Ω.abs, ∀ ℓ_r sn, .loanShr ℓ_r sn ∈ A.entries →
              ∃ A₁ ∈ (Ω.updateAbsEntries aid (A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w)))).abs, A₁.id = A.id ∧ ∃ sn', .loanShr ℓ_r sn' ∈ A₁.entries := fun A hA ℓ_r sn hm => by
            obtain ⟨A₁, hA₁, hid, hor⟩ := hmap_fwd A hA
            rcases hor with heq | ⟨rfl, heq⟩; exact ⟨A₁, hA₁, hid, sn, heq ▸ hm⟩
            · obtain ⟨k, hgk⟩ := List.mem_iff_getElem?.mp hm
              have hlt : k < A₀.entries.length := (List.getElem?_eq_some_iff.mp hgk).1
              by_cases hkx : k = idx
              · subst hkx; rw [he₀] at hgk; injection hgk with hls; injection hls with rfl rfl
                exact ⟨A₁, hA₁, hid, C_in.plug w, heq ▸ List.mem_of_getElem? (List.getElem?_set_self hlt)⟩
              · exact ⟨A₁, hA₁, hid, sn, heq ▸ List.mem_of_getElem? (by rw [List.getElem?_set_ne _ _ (Ne.symm hkx)]; exact hgk)⟩
          refine ⟨h1, h2, h3, h4, fun q hq hqc => ?_, h6, h7, fun p hp hnc => ?_, ih htl⟩
          · obtain ⟨hloc, hown⟩ := h5 q hq hqc
            exact ⟨hloc.imp (fun ⟨A, hA, hid, sn, hsn⟩ => let ⟨A₁, hA₁, hid₁, sn', hsn₁⟩ := hls_map A hA q.ℓ_in sn hsn; ⟨A₁, hA₁, hid₁ ▸ hid, sn', hsn₁⟩) id, hown⟩
          · exact (h8 p hp hnc).imp (fun ⟨A, hA, hid, sn, hsn⟩ => let ⟨A₁, hA₁, hid₁, sn', hsn₁⟩ := hls_map A hA p.1 sn hsn; ⟨A₁, hA₁, hid₁ ▸ hid, sn', hsn₁⟩) id

/-- Unified Branch-3 `AnonBranch3WandTransportAny` for `.symB σ ty_old ↦ w` expansions
    (arbitrary `.loanShr` nesting via `inshr_ctx_decomposeAtPred` + `delta.anonBranch3_statUniq_bridge`,
    ZERO `C_in.insideLoanShr = false`, ZERO `symTyNoSlice`, ZERO `SymBPlainSubfieldsNoLit`). -/
theorem anonBranch3_wand_replace_of_symB_any {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (hbcoh : ExpandSymBEnvCoherent sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes slotRes' : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    {Ω : SymState} {env_exec env' : SymExecEnv sc.ctx}
    {σ : SymId} {ty_old : SymTy} {var? : Option (VariantId × Int)} {subTys : List SymTy} {σs : List SymId}
    (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s)
    (hnd : σs.Nodup) (hlen_σ : σs.length = subTys.length)
    (henv_pres : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ)
    (h_shape :
      match ty_old, var? with
      | .box innerTy, none => subTys = [innerTy]
      | .tuple elemTys, none => subTys = elemTys
      | .adt id rs ts cs trs, none =>
          structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (none, subTys)
      | .adt id rs ts cs trs, some (vid, disc) =>
          structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (some (vid, disc), subTys)
      | _, _ => False)
    (h_env_vals : ∀ (a_old : sc.ctx.carrier ty_old),
      env_exec.vals σ ty_old = some a_old →
      ∃ tup : rightProdType (subTys.map sc.ctx.carrier),
        (match ty_old, var? with
         | .box innerTy, none => ∀ (h : subTys = [innerTy]),
             cast (congrArg (fun ts => rightProdType (ts.map sc.ctx.carrier)) h) tup =
               cast (sc.ctx.carrier_box innerTy) a_old
         | .tuple elemTys, none => ∀ (h : subTys = elemTys),
             cast (congrArg (fun ts => rightProdType (ts.map sc.ctx.carrier)) h) tup =
               cast (sc.ctx.carrier_tuple elemTys) a_old
         | .adt id rs ts cs trs, none =>
             sc.ctx.adtCodec.unpackStruct? id rs ts cs trs subTys a_old = some tup
         | .adt id rs ts cs trs, some (vid, _) =>
             ∃ disc', sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_old = some (vid, disc', ⟨subTys, tup⟩)
         | _, _ => False) ∧
        EnvBindsRightProd env'.vals σs subTys tup) :
    let w := match ty_old, var? with
      | .box innerTy, _ => .box (SymVal.mkSym (σs[0]?.getD 0) innerTy)
      | .tuple _, _ => .tuple ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | .adt _ _ _ _ _, none => .tuple ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | .adt id _ _ _ _, some (vid, disc) => .variant id vid disc ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
      | _, _ => .unit
    AnonBranch3WandTransportAny sc L γt slotRes slotRes' U Ω env_exec env' (.symB σ ty_old) w := by
  intro w
  refine delta.anonBranch3_statUniq_bridge L γt slotRes slotRes' U Ω env_exec env' (.symB σ ty_old) w ?_
  intro ℓ C_in τ_in v_l a_in hCin_syms hnot_ctx hev_c hsr_ℓ huns_in hres_in; iintro Hw
  iintro %L'' %Γ'' %ΓB'' %S'' %valsB'' %F_w %⟨hL'', hsym'', hsymB'', huniq_stat⟩ Hfrac
  rcases inshr_ctx_decomposeAtPred (fun ℓ₀ => S''.ownsSnapFn (L'' ℓ₀)) C_in with hno | ⟨C_out, C_sub, ℓ_own, rfl, _, hp_own⟩
  · iapply (anonBranch3_wand_replace_of_symB_at sc hbcoh L γt slotRes slotRes' U
      hfresh_σs hnd hlen_σ henv_pres h_shape h_env_vals
      hCin_syms hnot_ctx hev_c hsr_ℓ hL'' hsym'' hsymB'' huniq_stat hno) $$ Hw Hfrac
  · -- Nested `ownsSnap = true` pin at `ℓ_own` on `C_in = C_out.comp (.loanShr ℓ_own C_sub)`:
    -- `OwnValLoanFrac` and `OwnValShrOnly` stop at `ℓ_own`, so `ΓB_ev := ΓB''.erase σ` makes `Hw` vacuous at `σ`!
    let C_in := C_out.comp (.loanShr ℓ_own C_sub)
    let ΓB_ev := ΓB''.erase σ
    have hw_pl : w.hasLoans = false ∧ (∀ ℓ', w.containsBorrowShrRes ℓ' = false) ∧ (∀ ℓ', w.containsBorrowMut ℓ' = false) := by
      have hmk_f : ∀ s t, (SymVal.mkSym s t).hasLoans = false ∧ (∀ ℓ', (SymVal.mkSym s t).containsBorrowShrRes ℓ' = false) ∧
          (∀ ℓ', (SymVal.mkSym s t).containsBorrowMut ℓ' = false) := fun s t => by
        cases ht : t.hasBorrows <;> simp [SymVal.mkSym, ht, SymVal.hasLoans, SymVal.containsBorrowShrRes, SymVal.containsBorrowMut]
      cases ty_old <;> cases var? <;> simp at h_shape <;> simp only [w]
      · exact hmk_f _ _
      · exact ⟨by simp [SymVal.hasLoans]; intro s t _; exact (hmk_f s t).1,
          fun ℓ' => by simp [SymVal.containsBorrowShrRes]; intro s t _; exact (hmk_f s t).2.1 ℓ',
          fun ℓ' => by simp [SymVal.containsBorrowMut]; intro s t _; exact (hmk_f s t).2.2 ℓ'⟩
      · exact ⟨by simp [SymVal.hasLoans]; intro s t _; exact (hmk_f s t).1,
          fun ℓ' => by simp [SymVal.containsBorrowShrRes]; intro s t _; exact (hmk_f s t).2.1 ℓ',
          fun ℓ' => by simp [SymVal.containsBorrowMut]; intro s t _; exact (hmk_f s t).2.2 ℓ'⟩
      · exact ⟨by simp [SymVal.hasLoans]; intro s t _; exact (hmk_f s t).1,
          fun ℓ' => by simp [SymVal.containsBorrowShrRes]; intro s t _; exact (hmk_f s t).2.1 ℓ',
          fun ℓ' => by simp [SymVal.containsBorrowMut]; intro s t _; exact (hmk_f s t).2.2 ℓ'⟩
    have hno_ctx_plug : ∀ ℓ₀, (C_in.plug (.symB σ ty_old)).containsLoan ℓ₀ = true → L'' ℓ₀ = L ℓ₀ := fun ℓ₀ hc => by
      have hpl := val_plug_inv_props rfl hw_pl.1 (fun _ => rfl) hw_pl.2.1 (fun _ => rfl) hw_pl.2.2 C_in
      rw [hpl.1 ℓ₀] at hc; exact hL'' ℓ₀ hc
    have hns_out : ∀ s ∈ symBsInCtx C_out, s ≠ σ := fun s hs he => by
      subst he; exact (hnot_ctx s ty_old (Or.inr rfl)).2 (by
        rw [← (symBsInCtx_comp_perm C_out (.loanShr ℓ_own C_sub)).mem_iff, List.mem_append]; exact Or.inl hs)
    have hB_eq_out : ∀ s ∈ symBsInCtx C_out, ΓB_ev.get? s = ΓB''.get? s := fun s hs =>
      SymBValEnv.get?_erase_ne ΓB'' (hns_out s hs)
    have hfrac_old : OwnValLoanFrac sc.env L'' Γ'' ΓB'' S'' γt F_w (C_in.plug w) τ_in v_l ⊢@{IProp GF}
        OwnValLoanFrac sc.env L'' Γ'' ΓB_ev S'' γt F_w (C_in.plug (.symB σ ty_old)) τ_in v_l := by
      dsimp only [C_in]; rw [SymValCtx.plug_comp, SymValCtx.plug_comp]
      refine OwnValLoanFrac_replaceInCtx_any sc.env L'' S'' γt Γ'' Γ'' ΓB'' ΓB_ev
        (.loanShr ℓ_own (C_sub.plug w)) (.loanShr ℓ_own (C_sub.plug (.symB σ ty_old))) (fun _ _ h => by cases h)
        (fun F_h τ_h v_sub => by
          unfold ShrLoanPin.ownsSnapFn at hp_own; cases hp : S''.get? (L'' ℓ_own) with
          | none => simp [hp] at hp_own
          | some pin =>
            have hos : pin.ownsSnap = true := by simpa [hp] using hp_own
            exact (OwnValLoanFrac_loanShr_pinned_iff sc.env L'' Γ'' ΓB'' S'' γt F_h ℓ_own _ τ_h v_sub hp hos).1.trans
              (OwnValLoanFrac_loanShr_pinned_iff sc.env L'' Γ'' ΓB_ev S'' γt F_h ℓ_own _ τ_h v_sub hp hos).2)
        C_out F_w τ_in v_l (fun _ _ => rfl) hB_eq_out (fun _ _ _ _ _ _ => rfl)
    have hsym_plug : ∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ (C_in.plug (.symB σ ty_old)) →
        OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' env_exec.vals s₀ τ₀ := fun s₀ τ₀ hs => by
      rcases inshr_containsSymTy_plug_cases C_in hs with h0 | ⟨hm_ctx, h_all⟩
      · cases h0
      · have hns_σs : s₀ ∉ σs := fun hm => hfresh_σs s₀ hm ((mem_allSyms_iff_containsSym Ω s₀).mp (hCin_syms s₀ hm_ctx))
        exact sbOssBindCongr rfl (henv_pres s₀ hns_σs) (hsym'' s₀ τ₀ (h_all w))
    have hsymB_plug : ∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (C_in.plug (.symB σ ty_old)) → ΓB_ev.get? σ₀ = some e₀ →
        e₀.origTy = τ_b ∧ (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' valsB'' s τ₀) ∧
        ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
          env_exec.vals σ₀ τ_b = some a_b ∧ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB'' e₀.valSym τ_b a_b := by
      intro σ₀ τ_b e₀ hb hg
      rcases inshr_containsSymBTy_plug_cases C_in hb with h0 | ⟨hmB_ctx, h_all⟩
      · cases h0; simp [ΓB_ev, SymBValEnv.get?, SymBValEnv.erase] at hg
      · have hne : σ₀ ≠ σ := fun h => by subst h; exact (hnot_ctx σ ty_old (Or.inr rfl)).2 hmB_ctx
        rw [SymBValEnv.get?_erase_ne ΓB'' hne] at hg
        obtain ⟨horig, hplain, a_b, extShr, hev_b, heval_b⟩ := hsymB'' σ₀ τ_b e₀ (h_all w) hg
        have hns_σs : σ₀ ∉ σs := fun hm => hfresh_σs σ₀ hm ((mem_allSyms_iff_containsSym Ω σ₀).mp (hCin_syms σ₀ (inshr_mem_symBsInCtx_implies_symsInCtx C_in hmB_ctx)))
        exact ⟨horig, hplain, a_b, extShr, (henv_pres σ₀ hns_σs τ_b).symm.trans hev_b, heval_b⟩
    ihave Hfrac' := hfrac_old $$ Hfrac
    icases Hw $$ %L'' %Γ'' %ΓB_ev %S'' %valsB'' %F_w %⟨hno_ctx_plug, hsym_plug, hsymB_plug, huniq_stat⟩ Hfrac' with ⟨Hpay, Hshr⟩
    isplitl [Hpay]
    · unfold LoanMutSlotPayload; dsimp only; split; · exact .rfl
    · exact BI.sep_mono .rfl (hsr_ℓ τ_in a_in)
    · dsimp only [C_in]; rw [SymValCtx.plug_comp, SymValCtx.plug_comp]
      iapply (ownValShrOnly_replaceInCtx_symB_gen sc.env L'' ΓB_ev ΓB'' S'' γt C_out F_w τ_in (fun s hs => (hB_eq_out s hs).symm))
      · intro F₀ τ_h _; unfold OwnValShrOnly; rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
        unfold ShrLoanPin.ownsSnapFn at hp_own; cases hp : S''.get? (L'' ℓ_own) with
        | none => simp [hp] at hp_own
        | some pin => have hos : pin.ownsSnap = true := by simpa [hp] using hp_own
          simp [hos]; exact .rfl
      · iexact Hshr

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem evalSymVal_leaf_congr_env_state {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx} {v : SymVal}
    (hleaf : (∃ σ τ₀, v = .sym σ τ₀) ∨ (∃ σ τ₀, v = .symB σ τ₀))
    (hΓ : ∀ σ, v.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) :
    ∀ {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ Γ₁ v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ v τ a := by
  intro τ; induction τ with
  | pattern _ _ ih =>
    intro a hev; cases hev with
    | sym _ _ _ | symB _ _ _ => rcases hleaf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp_all [EvalSymVal]
    | pattern hb he => exact .pattern (ih hb) he
  | _ =>
    intro a hev; rcases hleaf with ⟨σ, τ₀, rfl⟩ | ⟨σ, τ₀, rfl⟩ <;> cases hev with
    | sym hg ht hc => exact .sym ((hΓ σ (by simp [SymVal.containsSym]) τ₀).trans hg) ht hc
    | symSliceAsArray hg ht hc => exact .symSliceAsArray ((hΓ σ (by simp [SymVal.containsSym]) _).trans hg) ht hc
    | symB hg ht hc => exact .symB ((hΓ σ (by simp [SymVal.containsSym]) τ₀).trans hg) ht hc
    | symBSliceAsArray hg ht hc => exact .symBSliceAsArray ((hΓ σ (by simp [SymVal.containsSym]) _).trans hg) ht hc

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem evalSymVal_noShr_congr_env_state {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
    (hstat_eq : ∀ ℓ, Ω₂.getStaticLoan? ℓ = Ω₁.getStaticLoan? ℓ) :
    ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      v.hasLoans = false → (∀ ℓ, v.containsBorrowShrRes ℓ = false) →
      (∀ σ, v.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) →
      (∀ ℓ τ₀, Γ₂.stat ℓ τ₀ = Γ₁.stat ℓ τ₀) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ Γ₁ v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ v τ a := by
  refine @EvalSymVal.rec Eff krate opaqueAdts fd ctx sglobSig Ω₁ Γ₁
    (fun v τ a _ => v.hasLoans = false → (∀ ℓ, v.containsBorrowShrRes ℓ = false) →
      (∀ σ, v.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) → (∀ ℓ τ₀, Γ₂.stat ℓ τ₀ = Γ₁.stat ℓ τ₀) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ v τ a)
    (fun es el as' _ => (∀ e ∈ es, e.hasLoans = false) → (∀ e ∈ es, ∀ ℓ, e.containsBorrowShrRes ℓ = false) →
      (∀ e ∈ es, ∀ σ, e.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) → (∀ ℓ τ₀, Γ₂.stat ℓ τ₀ = Γ₁.stat ℓ τ₀) →
      EvalSymValList krate opaqueAdts ctx sglobSig Ω₂ Γ₂ es el as')
    (fun fs τs tup _ => (∀ f ∈ fs, f.hasLoans = false) → (∀ f ∈ fs, ∀ ℓ, f.containsBorrowShrRes ℓ = false) →
      (∀ f ∈ fs, ∀ σ, f.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) → (∀ ℓ τ₀, Γ₂.stat ℓ τ₀ = Γ₁.stat ℓ τ₀) →
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₂ Γ₂ fs τs tup)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intros; exact .bool _
  · intro _ _ _ h _ _ _ _; exact .uint _ _ _ h
  · intro _ _ _ h _ _ _ _; exact .sint _ _ _ h
  · intros; exact .char _
  · intro h1 h2 _ _ _ _; exact .fnDef h1 h2
  · intro h1 h2 _ _ _ _; exact .boxDerefPtr h1 h2
  · intro _ _ _ hg he hc _ _ hΓ _; exact .sym (by rw [hΓ _ (by simp [SymVal.containsSym]) _]; exact hg) he hc
  · intro _ _ _ hg he hc _ _ hΓ _; exact .symB (by rw [hΓ _ (by simp [SymVal.containsSym]) _]; exact hg) he hc
  · intro _ _ _ hg he hc _ _ hΓ _; exact .symSliceAsArray (by rw [hΓ _ (by simp [SymVal.containsSym]) _]; exact hg) he hc
  · intro _ _ _ hg he hc _ _ hΓ _; exact .symBSliceAsArray (by rw [hΓ _ (by simp [SymVal.containsSym]) _]; exact hg) he hc
  · intro _ ih h1 h2 h3 h4; exact .box (ih (by simpa [SymVal.hasLoans] using h1) (fun ℓ => by simpa [SymVal.containsBorrowShrRes] using h2 ℓ) (fun s hs => h3 s (by simpa [SymVal.containsSym] using hs)) h4)
  · intro _ ih h1 h2 h3 h4; exact .borrowMut (ih (by simpa [SymVal.hasLoans] using h1) (fun ℓ => by simpa [SymVal.containsBorrowShrRes] using h2 ℓ) (fun s hs => h3 s (by simpa [SymVal.containsSym] using hs)) h4)
  · intro ℓ _ _ _ _ _ _ _ h2 _ _; have := h2 ℓ; simp [SymVal.containsBorrowShrRes] at this
  · intro ℓ _ _ _ _ _ _ _ h2 _ _; have := h2 ℓ; simp [SymVal.containsBorrowShrRes] at this
  · intro ℓ _ _ _ _ _ _ h2 _ _; have := h2 ℓ; simp [SymVal.containsBorrowShrRes] at this
  · intro ℓ _ _ _ _ _ _ _ _ _ h2 _ _; have := h2 ℓ; simp [SymVal.containsBorrowShrRes] at this
  · intro ℓ _ _ _ _ h1 _ _ _; simp [SymVal.hasLoans] at h1
  · intro _ _ _ ih h1 h2 h3 h4
    exact .array ‹_› ‹_› (ih (fun e he => by have := h1; rw [SymVal.hasLoans, Bool.not_eq_true', List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨e, he⟩ (List.mem_attach _ _) (by simpa using ht))
      (fun e he ℓ => by have := h2 ℓ; rw [SymVal.containsBorrowShrRes, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨e, he⟩ (List.mem_attach _ _) ht)
      (fun e he s hs => h3 s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩)) h4)
  · intro _ _ ih h1 h2 h3 h4
    exact .slice ‹_› (ih (fun e he => by have := h1; rw [SymVal.hasLoans, Bool.not_eq_true', List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨e, he⟩ (List.mem_attach _ _) (by simpa using ht))
      (fun e he ℓ => by have := h2 ℓ; rw [SymVal.containsBorrowShrRes, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨e, he⟩ (List.mem_attach _ _) ht)
      (fun e he s hs => h3 s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩)) h4)
  · intro _ _ ih h1 h2 h3 h4
    exact .arrayAsSlice ‹_› (ih (fun e he => by have := h1; rw [SymVal.hasLoans, Bool.not_eq_true', List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨e, he⟩ (List.mem_attach _ _) (by simpa using ht))
      (fun e he ℓ => by have := h2 ℓ; rw [SymVal.containsBorrowShrRes, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨e, he⟩ (List.mem_attach _ _) ht)
      (fun e he s hs => h3 s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩)) h4)
  · intro _ _ _ ih h1 h2 h3 h4
    exact .sliceAsArray ‹_› ‹_› (ih (fun e he => by have := h1; rw [SymVal.hasLoans, Bool.not_eq_true', List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨e, he⟩ (List.mem_attach _ _) (by simpa using ht))
      (fun e he ℓ => by have := h2 ℓ; rw [SymVal.containsBorrowShrRes, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨e, he⟩ (List.mem_attach _ _) ht)
      (fun e he s hs => h3 s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩)) h4)
  · intro _ _ _ ih h1 h2 h3 h4
    exact .tuple (ih (fun e he => by have := h1; rw [SymVal.hasLoans, Bool.not_eq_true', List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨e, he⟩ (List.mem_attach _ _) (by simpa using ht))
      (fun e he ℓ => by have := h2 ℓ; rw [SymVal.containsBorrowShrRes, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨e, he⟩ (List.mem_attach _ _) ht)
      (fun e he s hs => h3 s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩)) h4) ‹_› ‹_›
  · intro _ _ ih h1 h2 h3 h4; exact .pattern (ih h1 h2 h3 h4) ‹_›
  · intro _ _ _ ih h1 h2 h3 h4
    exact .structAdt ‹_› (ih (fun e he => by have := h1; rw [SymVal.hasLoans, Bool.not_eq_true', List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨e, he⟩ (List.mem_attach _ _) (by simpa using ht))
      (fun e he ℓ => by have := h2 ℓ; rw [SymVal.containsBorrowShrRes, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨e, he⟩ (List.mem_attach _ _) ht)
      (fun e he s hs => h3 s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩)) h4) ‹_›
  · intro _ _ _ ih h1 h2 h3 h4
    exact .enumAdt ‹_› (ih (fun e he => by have := h1; rw [SymVal.hasLoans, Bool.not_eq_true', List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨e, he⟩ (List.mem_attach _ _) (by simpa using ht))
      (fun e he ℓ => by have := h2 ℓ; rw [SymVal.containsBorrowShrRes, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨e, he⟩ (List.mem_attach _ _) ht)
      (fun e he s hs => h3 s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩)) h4) ‹_›
  · intros; exact .nil _
  · intro _ _ ih1 ih2 h1 h2 h3 h4; exact .cons (ih1 (h1 _ (.head _)) (h2 _ (.head _)) (h3 _ (.head _)) h4) (ih2 (fun g hg => h1 g (.tail _ hg)) (fun g hg => h2 g (.tail _ hg)) (fun g hg => h3 g (.tail _ hg)) h4)
  · intros; exact .nil
  · intro _ ih h1 h2 h3 h4; exact .single (ih (h1 _ (.head _)) (h2 _ (.head _)) (h3 _ (.head _)) h4)
  · intro _ _ ih1 ih2 h1 h2 h3 h4; exact .cons (ih1 (h1 _ (.head _)) (h2 _ (.head _)) (h3 _ (.head _)) h4) (ih2 (fun g hg => h1 g (.tail _ hg)) (fun g hg => h2 g (.tail _ hg)) (fun g hg => h3 g (.tail _ hg)) h4)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem symBInnerCoherent_replaceWithVal_inShr_pres {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {vals₁ vals₂ : SymValEnv ctx} {v_old w : SymVal}
    (hstat_eq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
    (hfind : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      ∃ (t' : SymReadTarget) (snap' : SymVal),
        findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap') ∧
        (snap' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug v_old ∧ snap' = C_sub.plug w ∧
          ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms))
    (hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t : SymReadTarget), t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ, snap.containsSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀)
    (h_hole_new : ∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' vals₂ v_old τ_sub a_sub →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' vals₂ w τ_sub a_sub)
    (hstat_vals : ∀ ℓ τ₀, vals₂.stat ℓ τ₀ = vals₁.stat ℓ τ₀) :
    ∀ (s : SymBInnerSnap) (v : SymVal) (τ : SymTy),
      (∀ σ₀, s.containsPlainSym σ₀ = true → ∀ τ₀, vals₂ σ₀ τ₀ = vals₁ σ₀ τ₀) →
      SymBInnerCoherent opaqueAdts ctx sglobSig Ω vals₁ s v τ →
      SymBInnerCoherent opaqueAdts ctx sglobSig Ω' vals₂ s v τ := by
  have hlist : ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
      (∀ x ∈ ss, ∀ v₀ τ₀, (∀ σ₀, x.containsPlainSym σ₀ = true → ∀ t₀, vals₂ σ₀ t₀ = vals₁ σ₀ t₀) →
        SymBInnerCoherent opaqueAdts ctx sglobSig Ω vals₁ x v₀ τ₀ →
        SymBInnerCoherent opaqueAdts ctx sglobSig Ω' vals₂ x v₀ τ₀) →
      (∀ x ∈ ss, ∀ σ₀, x.containsPlainSym σ₀ = true → ∀ t₀, vals₂ σ₀ t₀ = vals₁ σ₀ t₀) →
      SymBInnerCoherentList opaqueAdts ctx sglobSig Ω vals₁ ss fs τs →
      SymBInnerCoherentList opaqueAdts ctx sglobSig Ω' vals₂ ss fs τs := by
    intro ss; induction ss with
    | nil => intros fs τs _ _ h; cases fs <;> cases τs <;> rw [SymBInnerCoherentList.eq_def] at h ⊢ <;> exact h
    | cons x xs ih =>
      intro fs τs hih hfr h; cases fs with | nil => rw [SymBInnerCoherentList.eq_def]; trivial | cons f fs =>
        cases τs with | nil => rw [SymBInnerCoherentList.eq_def]; trivial | cons t ts =>
          rw [SymBInnerCoherentList.eq_def] at h ⊢
          exact ⟨hih x (.head _) f t (hfr x (.head _)) h.1,
            ih fs ts (fun y hy => hih y (.tail _ hy)) (fun y hy => hfr y (.tail _ hy)) h.2⟩
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro _ _ _ h; exact h
  | shr v_in F_in sub hns hnl hcm ih =>
    intro v τ hfr h; rw [SymBInnerCoherent.eq_def] at h ⊢; dsimp only at h ⊢
    rw [SymBInnerSnap.containsPlainSym.eq_def] at hfr
    cases ovsStripPatternsCore τ with
    | ref _ innerTy kd => cases kd with
      | Mut => exact h
      | Shared =>
        refine ⟨?_, ih v_in innerTy (fun σ₀ hs => hfr σ₀ (by simp [hs])) h.2⟩
        obtain ⟨a_in, ha⟩ := h.1
        exact ⟨a_in, evalSymVal_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new ha
          (fun σ₀ hs => hfr σ₀ (by simp [hs])) hstat_vals⟩
    | _ => exact h
  | fields ss ih =>
    intro v τ hfr h; rw [SymBInnerCoherent.eq_def] at h ⊢; dsimp only at h ⊢
    have hfr_mem : ∀ x ∈ ss, ∀ σ₀, x.containsPlainSym σ₀ = true → ∀ t₀, vals₂ σ₀ t₀ = vals₁ σ₀ t₀ :=
      fun x hx σ₀ hs => hfr σ₀ (by rw [SymBInnerSnap.containsPlainSym.eq_def]; exact List.any_eq_true.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, hs⟩)
    cases v with
    | box inner => cases ovsStripPatternsCore τ with
      | box innerTy => cases ss with | nil => trivial | cons x xs => cases xs with | nil => exact ih x (.head _) inner innerTy (hfr_mem x (.head _)) h | cons _ _ => trivial
      | _ => trivial
    | borrowMut _ inner => cases ovsStripPatternsCore τ with
      | ref _ innerTy kd => cases kd with | Shared => trivial | Mut =>
        cases ss with | nil => trivial | cons x xs => cases xs with | nil => exact ih x (.head _) inner innerTy (hfr_mem x (.head _)) h | cons _ _ => trivial
      | _ => trivial
    | tuple fs => cases ovsStripPatternsCore τ with
      | tuple τs => dsimp only at h ⊢; split at h
        · split; exact hlist ss fs τs ih hfr_mem h
        · trivial
      | adt id rs ts cs trs => dsimp only at h ⊢; cases structFieldSymTys? krate id rs ts cs trs with
        | none => trivial | some fTys => dsimp only at h ⊢; split at h
          · split; exact hlist ss fs fTys ih hfr_mem h
          · trivial
      | _ => trivial
    | variant tyId vid disc fs => cases ovsStripPatternsCore τ with
      | adt tyId' rs ts cs trs => dsimp only at h ⊢; split at h
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => trivial | some vTys => dsimp only at h ⊢; split at h
            · split; exact hlist ss fs vTys ih hfr_mem h
            · trivial
        · trivial
      | _ => trivial
    | array _ es | slice _ es => cases ovsStripPatternsCore τ with
      | array el _ | slice el => dsimp only at h ⊢; split at h
        · split; exact hlist ss es _ ih hfr_mem h
        · trivial
      | _ => trivial
    | _ => trivial

/-! ## Section 2: `CharonStateInterpBody_replaceTarget_any` (Arbitrary `.loanShr` Nesting) -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem inshr_rat_perm_sum_eq : ∀ {xs ys : List Rat}, xs.Perm ys → xs.sum = ys.sum
  | _, _, .nil => rfl
  | _, _, .cons x h => by simp [inshr_rat_perm_sum_eq h]
  | _, _, .swap x y xs => by simp only [List.sum_cons, Rat.add_assoc]; rw [Rat.add_comm y x]
  | _, _, .trans h1 h2 => (inshr_rat_perm_sum_eq h1).trans (inshr_rat_perm_sum_eq h2)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem inshr_ownsSnap_replace_fwd_any
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc) (ΓB : SymBValEnv)
    (v_old w : SymVal) (hw_nsl : ∀ et es, w ≠ .slice et es)
    (C_out C_sub : SymValCtx) (ℓ_own : LLBC.Loan) (hp_own : S.ownsSnapFn (L ℓ_own) = true)
    (hΓ : ∀ s ∈ symsInCtx C_out, Γ₂.get? s = Γ₁.get? s)
    (hB_ext : ∀ s e, s ∈ symBsInCtx C_out → ΓB.get? s = some e →
      ∀ s', (e.valSym.containsSym s' = true ∨ e.inner.containsPlainSym s' = true) → Γ₂.get? s' = Γ₁.get? s')
    (F : BorShrFracMap) (τ_in : SymTy) (v_l : LLBCVal) :
    OwnValLoanFrac env L Γ₁ ΓB S γt F ((C_out.comp (.loanShr ℓ_own C_sub)).plug v_old) τ_in v_l ⊢@{IProp GF}
      OwnValLoanFrac env L Γ₂ ΓB S γt F ((C_out.comp (.loanShr ℓ_own C_sub)).plug w) τ_in v_l := by
  rw [SymValCtx.plug_comp, SymValCtx.plug_comp]
  refine OwnValLoanFrac_replaceInCtx_any env L S γt Γ₁ Γ₂ ΓB ΓB
    (.loanShr ℓ_own (C_sub.plug v_old)) (.loanShr ℓ_own (C_sub.plug w)) hw_nsl
    (fun F_h τ_h v_sub => by
      unfold ShrLoanPin.ownsSnapFn at hp_own; cases hp : S.get? (L ℓ_own) with
      | none => simp [hp] at hp_own
      | some pin =>
        have hos : pin.ownsSnap = true := by simpa [hp] using hp_own
        exact (OwnValLoanFrac_loanShr_pinned_iff env L Γ₁ ΓB S γt F_h ℓ_own _ τ_h v_sub hp hos).1.trans
          (OwnValLoanFrac_loanShr_pinned_iff env L Γ₂ ΓB S γt F_h ℓ_own _ τ_h v_sub hp hos).2)
    C_out F τ_in v_l hΓ (fun _ _ => rfl) hB_ext

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem inshr_symVal_hasNoSymB_plug {C : SymValCtx} {v : SymVal}
    (h : (C.plug v).hasNoSymB = true) : v.hasNoSymB = true ∧ symBsInCtx C = [] := by
  have h1 : ∀ s, (C.plug v).containsSymB s = false := fun s => by
    rw [SymVal.containsSymB_iff_mem_symBsInVal]; intro hm
    have hb : (C.plug v).containsSymB s = true := (SymVal.containsSymB_iff_mem_symBsInVal s _).mpr hm
    rw [sb_hasNoSymB_imp_containsSymB_false h s] at hb; cases hb
  have hv : v.hasNoSymB = true := by
    cases hvb : v.hasNoSymB with
    | true => rfl
    | false =>
      have : ∃ s, v.containsSymB s = true := by
        clear h h1 C
        induction v using SymVal.ind with
        | symB s _ => exact ⟨s, by simp [SymVal.containsSymB]⟩
        | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
          exact ih (by simpa [SymVal.hasNoSymB] using hvb) |>.imp fun _ h => by simpa [SymVal.containsSymB] using h
        | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
          rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_true] at hvb
          obtain ⟨⟨f, hf⟩, _, hfb⟩ := hvb
          obtain ⟨s, hs⟩ := ih f hf (by simpa using hfb)
          exact ⟨s, by simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, hf, hs⟩⟩
        | _ => simp [SymVal.hasNoSymB] at hvb
      obtain ⟨s, hs⟩ := this
      have hc := (mem_symBsInVal_iff s (C.plug v)).mp ((mem_symBsInVal_plug C v s).mpr (Or.inr ((mem_symBsInVal_iff s v).mp hs)))
      rw [h1 s] at hc; cases hc
  refine ⟨hv, List.eq_nil_iff_forall_not_mem.mpr fun s hs => ?_⟩
  have hc := (mem_symBsInVal_iff s (C.plug v)).mp ((mem_symBsInVal_plug C v s).mpr (Or.inl hs))
  rw [h1 s] at hc; cases hc

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem projSlotTyCoherent_replaceTarget_any {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    {σs : List SymId} (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s)
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hw_uniq_symB : ∀ σ₀ τ₀, symValContainsSymBTy σ₀ τ₀ w → σ₀ ∈ σs)
    (hw_fun_symB : ∀ σ₀ τ₁ τ₂, symValContainsSymBTy σ₀ τ₁ w → symValContainsSymBTy σ₀ τ₂ w → τ₁ = τ₂)
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hupd : t.replaceWithVal? Ω w = some Ω₁) (hproj : ProjSlotTyCoherent Ω) :
    ProjSlotTyCoherent Ω₁ := by
  have hmem_plug : ∀ (C : SymValCtx) (v : SymVal) σ₀ τ₀,
      symValContainsSymBTy σ₀ τ₀ (C.plug v) → symValContainsSymBTy σ₀ τ₀ v ∨ symValContainsSymBTy σ₀ τ₀ (C.plug v_old) := by
    intro C v σ₀ τ₀ hm; induction C with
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
  have hsymB_back : ∀ σ₀ τ₀, SymStateHasSymBTy Ω₁ σ₀ τ₀ → symValContainsSymBTy σ₀ τ₀ w ∨ SymStateHasSymBTy Ω σ₀ τ₀ := fun σ₀ τ₀ hs => by
    cases t with
    | symHole _ =>
      rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · rcases hs with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A, hA, e, he, hsub⟩
        · by_cases hxy : x = x₂
          · subst hxy; simp [SymState.getLocal?_setLocal_self] at hx'; subst hx'
            rcases hmem_plug C₂ w σ₀ τ₀ hm with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl ⟨x, v₀, hx, hrt ▸ h2⟩)
          · exact Or.inr (Or.inl ⟨x, v', by simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hm⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hm⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨A, hA, e, he, hsub⟩))
      · rcases hs with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A, hA, e, he, hsub⟩
        · exact Or.inr (Or.inl ⟨x, v', hx', hm⟩)
        · by_cases huv : u = u₂
          · subst huv; simp [SymState.getAnon?_setAnon_self] at hu'; subst hu'
            rcases hmem_plug C₂ w σ₀ τ₀ hm with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr (Or.inl ⟨u, v₀, hu, hrt ▸ h2⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨u, v', by simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hm⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨A, hA, e, he, hsub⟩))
    | absHole aid idx C =>
      rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf hupd with
        ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩
      · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
        have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
        rcases hs with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A', hA', e', he', hsub⟩
        · exact Or.inr (Or.inl ⟨x, v', hx', hm⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hm⟩))
        · rcases List.mem_cons.mp (hpΩ₁.subset hA') with rfl | hrem
          · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
            rw [hset_eq] at he'; simp only [List.mem_append, List.mem_singleton] at he'
            rcases he' with (hl | rfl) | hr
            · exact Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl), hsub⟩))
            · rcases hsub with ⟨ℓ', v', heq, hm⟩ | ⟨ℓ', s', heq, _⟩
              · cases heq; rcases hmem_plug C_in w σ₀ τ₀ hm with h1 | h2; exact Or.inl h1
                exact Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, _, List.mem_of_getElem? he₀, Or.inl ⟨ℓ, C_in.plug v_old, rfl, h2⟩⟩))
              · cases heq
            · exact Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_right _ hr, hsub⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨A', hpΩ.symm.subset (.tail _ hrem), e', he', hsub⟩))
      · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.loanShr ℓ (C_in.plug w))) hfa (huniq aid rfl)
        have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
        rcases hs with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A', hA', e', he', hsub⟩
        · exact Or.inr (Or.inl ⟨x, v', hx', hm⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hm⟩))
        · rcases List.mem_cons.mp (hpΩ₁.subset hA') with rfl | hrem
          · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.loanShr ℓ (C_in.plug v_old)) (.loanShr ℓ (C_in.plug w)) he₀
            rw [hset_eq] at he'; simp only [List.mem_append, List.mem_singleton] at he'
            rcases he' with (hl | rfl) | hr
            · exact Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl), hsub⟩))
            · rcases hsub with ⟨ℓ', v', heq, hm⟩ | ⟨ℓ', s', heq, hm⟩
              · cases heq
              · cases heq; rcases hmem_plug C_in w σ₀ τ₀ hm with h1 | h2; exact Or.inl h1
                exact Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, _, List.mem_of_getElem? he₀, Or.inr ⟨ℓ, C_in.plug v_old, rfl, h2⟩⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_right _ hr, hsub⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨A', hpΩ.symm.subset (.tail _ hrem), e', he', hsub⟩))
  have hnot_fresh : ∀ σ₀ r τ₀, SymStateProjTyAt Ω σ₀ r τ₀ → σ₀ ∈ Ω.allSyms := fun σ₀ r τ₀ hp => by
    rcases hp with ⟨A, hA, e, he, hm⟩ | ⟨hb, _⟩
    · refine (mem_allSyms_iff_containsSym Ω σ₀).mpr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩))
      cases e with | projLoans σ' τ' rs | projBorrows σ' τ' rs | symProj σ' τ' rs _ => rcases hm with ⟨rfl, _, _⟩; simp [AbsProjEntry.containsSym] | _ => cases hm
    · refine (mem_allSyms_iff_containsSym Ω σ₀).mpr ?_
      rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩
      · exact Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB v (os_containsSymB_of_symValContains hv)⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB v (os_containsSymB_of_symValContains hv)⟩)
      · refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
        rcases hsub with ⟨ℓ, v, rfl, hv⟩ | ⟨ℓ, s, rfl, hs⟩
        · exact val_containsSym_of_containsSymB v (os_containsSymB_of_symValContains hv)
        · exact val_containsSym_of_containsSymB s (os_containsSymB_of_symValContains hs)
  have hstep : ∀ σ₀ r τ₀, SymStateProjTyAt Ω₁ σ₀ r τ₀ →
      (∃ hm : symValContainsSymBTy σ₀ τ₀ w, σ₀ ∈ σs) ∨ SymStateProjTyAt Ω σ₀ r τ₀ := fun σ₀ r τ₀ hp => by
    rcases hp with ⟨A', hA', e', he', hm⟩ | ⟨hb, hreg⟩
    · refine Or.inr (Or.inl ?_); cases t with
      | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA'; exact ⟨A', hA', e', he', hm⟩
      | absHole aid idx C =>
        rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf hupd with
          ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩
        all_goals
          have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid rfl)
          have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
          rcases List.mem_cons.mp (hpΩ₁.subset hA') with rfl | hrem
          · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx _ _ he₀
            rw [hset_eq] at he'; simp only [List.mem_append, List.mem_singleton] at he'
            rcases he' with (hl | rfl) | hr
            · exact ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl), hm⟩
            · cases hm
            · exact ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_right _ hr, hm⟩
          · exact ⟨A', hpΩ.symm.subset (.tail _ hrem), e', he', hm⟩
    · rcases hsymB_back σ₀ τ₀ hb with hw | hb0
      · exact Or.inl ⟨hw, hw_uniq_symB σ₀ τ₀ hw⟩
      · exact Or.inr (Or.inr ⟨hb0, hreg⟩)
  intro σ₀ r τ₁ τ₂ h1 h2
  rcases hstep σ₀ r τ₁ h1 with ⟨hw1, hm1⟩ | hp1 <;> rcases hstep σ₀ r τ₂ h2 with ⟨hw2, hm2⟩ | hp2
  · rw [hw_fun_symB σ₀ τ₁ τ₂ hw1 hw2]
  · exact absurd ((mem_allSyms_iff_containsSym Ω σ₀).mp (hnot_fresh σ₀ r τ₂ hp2)) (hfresh_σs σ₀ hm1)
  · exact absurd ((mem_allSyms_iff_containsSym Ω σ₀).mp (hnot_fresh σ₀ r τ₁ hp1)) (hfresh_σs σ₀ hm2)
  · exact hproj σ₀ r τ₁ τ₂ hp1 hp2

/-- Unified Phase-2 20-conjunct `CharonStateInterpBody` target-replacement updater (`extPin₁ → extPin₂`)
    supporting arbitrary `.loanShr` nesting (`t.insideLoanShr = true` & `false`), both `.symHole` and
    `.absHole` (`.borrowMut` AND `.loanShr`), and `LocalShrLoanLedger` / `LocalShrSidecar` updates for
    both `ownsSnap = false` (`ownSnapRel := ⌜False⌝`) and `ownsSnap = true`. -/
theorem CharonStateInterpBody_replaceTarget_any
    (sc : CharonStateCtx T GF Eff pc krate fd) (hbcoh : ExpandSymBEnvCoherent sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω₁ : SymState) (env_exec env' : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {t : SymLoanTarget} {τ_old : SymTy} {v_old w : SymVal} {σs : List SymId}
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs)
    (hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs)
    (hrep_b : ∀ e s, pred e = true → ∀ e' ∈ rep e, e'.containsSymB s = true → s ∈ σs)
    (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s) (hnot_comp : ∀ s ∈ σs, s ∉ wit.complSyms ∧ wit.Γ_symB.get? s = none)
    (hleaf : (∃ σ, v_old = .sym σ τ_old) ∨ (∃ σ, v_old = .symB σ τ_old))
    (_hτ_shape : (∃ i, ovsStripPatternsCore τ_old = .box i) ∨
       (∃ ts, ovsStripPatternsCore τ_old = .tuple ts) ∨
       (∃ id rs ts cs trs, ovsStripPatternsCore τ_old = .adt id rs ts cs trs))
    (hnl_o : v_old.hasLoans = false) (hnbsr_o : ∀ ℓ, v_old.containsBorrowShrRes ℓ = false) (hnbm_o : ∀ ℓ, v_old.containsBorrowMut ℓ = false)
    (hw_nl : w.hasLoans = false) (hw_nbsr : ∀ ℓ, w.containsBorrowShrRes ℓ = false) (hw_nbm : ∀ ℓ, w.containsBorrowMut ℓ = false)
    (hw_nig : ∀ τ, w ≠ .ignored τ) (hw_nsl : ∀ et es, w ≠ .slice et es)
    (hw_uniq_symB : ∀ σ₀ τ₀, symValContainsSymBTy σ₀ τ₀ w → σ₀ ∈ σs)
    (hw_fun_symB : ∀ σ₀ τ₁ τ₂, symValContainsSymBTy σ₀ τ₁ w → symValContainsSymBTy σ₀ τ₂ w → τ₁ = τ₂)
    (hw_all_syms : ∀ s, w.containsSym s = true → s ∈ σs)
    (hnobox : boxDerefPtrPlacesInVal w = [])
    (h0o : ∀ o L' ℓ_p, valShrFracSum o L' BorShrFracMap.empty ℓ_p v_old = 0 ∧ ∀ F₀, valShrFracSum o L' F₀ ℓ_p v_old = 0 ∧ valResFracSum o L' F₀ ℓ_p v_old = 0)
    (h0w : ∀ o L' ℓ_p F₀, valShrFracSum o L' F₀ ℓ_p w = 0 ∧ valResFracSum o L' F₀ ℓ_p w = 0)
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (habs_pt : AbsTargetPointeePreserved Ω t w)
    (hnot_valSym : ∀ s₀ e₀, Ω.containsSymB s₀ → wit.Γ_symB.get? s₀ = some e₀ → ∀ s ∈ σs, e₀.valSym.containsSym s = false ∧ e₀.inner.containsPlainSym s = false)
    (hupd : t.replaceWithVal? Ω w = some Ω₁)
    (slotRes' : SlotResMap sc.ctx GF) (hslot_loan : ∀ ℓ τ a, slotRes' (.loan ℓ) τ a = wit.slotRes (.loan ℓ) τ a)
    (henv_pres : env'.innerOrigin = env_exec.innerOrigin ∧ env'.usedOrigins = env_exec.usedOrigins ∧
      (∀ aid, Ω₁.AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty sc.ctx)) ∧
      (∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ) ∧
      (∀ ℓ τ₀, env'.vals.stat ℓ τ₀ = env_exec.vals.stat ℓ τ₀))
    (hwf' : StateWF krate sc.opaqueAdts sc.ext { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } })
    (habs_mut_compat : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω →
      MutLoanSlotTyCoherent sc.env wit.L wit.U { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } })
    (habs_mut_compat₁ : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω → MutLoanSlotTyCoherent sc.env wit.L wit.U Ω₁)
    (h_hole_new : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals v_old τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w τ_sub a_sub)
    (h_hole_old : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_old τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } env'.vals w τ_sub a_sub)
    (hbr3 : AnonBranch3WandTransportAny sc wit.L γt wit.slotRes slotRes' wit.U Ω env_exec env' v_old w)
    (hsym_binds_old : ∀ σ, v_old = .sym σ τ_old → ∃ (H_old : HiTyRel T GF Eff pc) (a_hi : H_old.HiTy), wit.Γ.Binds σ H_old a_hi)
    (hval_pure : v_old.hasNoSymB = true →
      ∃ Γ_sym : SymValTypedEnv T GF Eff pc,
        let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
        let vals_symB' : SymValEnv sc.ctx := { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ }
        (∀ s ∉ σs, Γ_sym.get? s = wit.Γ.get? s) ∧
        (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → SymBindingCoherent sc.env sc.ctx sc.bridge Γ_sym env'.vals s₀ τ₀) ∧
        (∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b w → False) ∧
        (∀ o L' ℓ_p, valSymBShrFracSum o wit.Γ_symB L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p v_old) ∧
        (∀ (Γ_in Γ_out : SymValTypedEnv T GF Eff pc) (F_h : BorShrFracMap) (τ_h : SymTy) (v_sub : LLBCVal),
          (ovsStripPatternsCore τ_h).eqUpToErasedRegions (ovsStripPatternsCore τ_old) = true →
          (∀ s, v_old.containsSym s = true → Γ_in.get? s = wit.Γ.get? s) →
          (∀ s, w.containsSym s = true → Γ_out.get? s = Γ_sym.get? s) →
          OwnValLoanFrac sc.env wit.L Γ_in wit.Γ_symB wit.S γt F_h v_old τ_h v_sub ⊢@{IProp GF}
            OwnValLoanFrac sc.env wit.L Γ_out wit.Γ_symB wit.S γt F_h w τ_h v_sub))
    (hval : v_old.hasNoSymB = false → ∀ (F_h : BorShrFracMap) (τ_h : SymTy) (v_sub : LLBCVal),
      (ovsStripPatternsCore τ_h).eqUpToErasedRegions (ovsStripPatternsCore τ_old) = true →
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h v_old τ_h v_sub ⊢@{IProp GF}
        ∃ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
          let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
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
           (∀ o L' ℓ_p, valSymBShrFracSum o Γ_symB' L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p v_old) ∧
           (∀ s e, (Ω'.containsSymB s ∨ s ∈ wit.complSyms) → Γ_symB'.get? s = some e →
             (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
             (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true))⌝ ∗
          OwnValLoanFrac sc.env wit.L Γ' Γ_symB' wit.S γt F_h w τ_h v_sub)
    (hdag_lift : ∀ Γ' Γ_symB',
      let F_abs' : AbsId → List AbsEntryFrac := fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (wit.F_abs aid) | none => wit.F_abs aid
      let env_vals := env_exec.withVals (fun _ => env'.vals)
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω₁ env_vals ⊢@{IProp GF}
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt slotRes' wit.U wit.ectx wit.edges F_abs'
          { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } env')
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (hextPin_pres :
      let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
      let F_abs' : AbsId → List AbsEntryFrac := fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (wit.F_abs aid) | none => wit.F_abs aid
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' wit.L wit.S slotRes' wit.U wit.edges wit.ectx F_abs' wit.shrReqs wit.extShrRetired) :
    let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω' env', CharonStateInterpBody sc γt γf fr Ω' env' wit' extPin₂ := by
  classical
  intro Ω'
  have hleaf' : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ) := by
    rcases hleaf with ⟨σ, rfl⟩ | ⟨σ, rfl⟩; exact Or.inl ⟨σ, τ_old, rfl⟩; exact Or.inr ⟨σ, τ_old, rfl⟩
  let stepE : List AbsProjEntry → List AbsProjEntry := List.flatMap fun e => if pred e then rep e else [e]
  let F_abs' : AbsId → List AbsEntryFrac := fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (wit.F_abs aid) | none => wit.F_abs aid
  let F_abs_free' : AbsId → List AbsEntryFrac := fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (wit.F_abs_free aid) | none => wit.F_abs_free aid
  let vals_symB' : SymValEnv sc.ctx := { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ }
  have hvalsB_ns : ∀ s ∉ σs, ∀ τ, vals_symB' s τ = wit.vals_symB s τ := fun s hns τ => by simp [vals_symB', hns]
  have hvalsB_stat : ∀ ℓ τ₀, vals_symB'.stat ℓ τ₀ = wit.vals_symB.stat ℓ τ₀ := fun _ _ => rfl
  iintro Hbody
  icases (delta.ownsSnap_noSymB γt γf fr Ω env_exec wit extPin₁) $$ Hbody with ⟨%hownsSnap_facts, Hbody⟩
  icases (delta.sym_holeTy_erased_match γt γf fr Ω env_exec wit extPin₁) $$ Hbody with ⟨%h_holeTy_all, Hbody⟩
  unfold CharonStateInterpBody
  icases Hbody with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF_len, Hdag⟩
  have hsnap_fresh : ∀ e ∈ wit.ledger.entries, ∀ s ∈ σs, e.snap.containsSym s = false ∧ e.snap.containsSymB s = false :=
    fun e _ s hs => hosted_loanShr_snap_not_containsSym_of_fresh e (hfresh_σs s hs)
  have hsymBFree_all : ∀ s, wit.Γ_symB_free.get? s = wit.Γ_symB.get? s := fun s =>
    (hsymBFree.2.2 s).1 (fun _ hm => by rw [hsymBFree.1] at hm; cases hm)
  have hpure := symExpand_replaceWithVal?_pure_any (ext := sc.ext) (krate := krate) pred rep hpred hrep hleaf' hnl_o hnbsr_o hnbm_o hread huniq hnonHole hw_nl hw_nbsr hw_nbm hupd
  obtain ⟨hstat_eq, hshr_rw, hmut_rw, hext_m, habs_shr_m, hhas_m, hcompat_m, hloans_sub, hborShr_sub, hfind_v⟩ := hpure
  have hpure₁ := symExpand_replaceWithVal?_pure_any (ext := sc.ext) (krate := krate) (fun _ => false) (fun e => [e]) (fun _ h => by cases h) (fun _ h => by cases h)
    hleaf' hnl_o hnbsr_o hnbm_o hread huniq hnonHole hw_nl hw_nbsr hw_nbm hupd
  have hΩ₁_id_eq : { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } } = Ω₁ := by
    have hflat1 : ∀ xs : List AbsProjEntry, (xs.flatMap fun e => [e]) = xs := fun xs => by
      induction xs with | nil => rfl | cons x xs ihx => simp [List.flatMap_cons, ihx]
    have hmap : (Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] }) = Ω₁.abs := by
      clear hpure hpure₁; induction Ω₁.abs with | nil => rfl | cons A xs ih =>
        simp only [List.map_cons, ih]; congr 1; cases A; simp [hflat1]
    cases Ω₁; simp [hmap]
  have hloans₁_sub : ∀ ℓ, ℓ ∈ Ω₁.allLoans → ℓ ∈ Ω.allLoans := fun ℓ hℓ => hpure₁.2.2.2.2.2.2.2.1 ℓ (by simpa [hΩ₁_id_eq] using hℓ)
  have hmem_back : ∀ A ∈ Ω'.abs, ∃ A₀ ∈ Ω.abs, A.id = A₀.id ∧ A.canEnd = A₀.canEnd ∧ A.parents = A₀.parents ∧ A.regions = A₀.regions ∧
      ∀ e' ∈ A.entries, (e' ∈ A₀.entries) ∨ (∃ σ τ rs, e' = .projLoans σ τ rs) ∨
        (∃ aid idx ℓ C_in, t = .absHole aid idx (.borrowMut ℓ C_in) ∧ A₀.id = aid ∧ A₀.entries[idx]? = some (.borrowMut ℓ (C_in.plug v_old)) ∧ e' = .borrowMut ℓ (C_in.plug w)) ∨
        (∃ aid idx ℓ C_in, t = .absHole aid idx (.loanShr ℓ C_in) ∧ A₀.id = aid ∧ A₀.entries[idx]? = some (.loanShr ℓ (C_in.plug v_old)) ∧ e' = .loanShr ℓ (C_in.plug w)) := by
    intro A hA; obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA
    have hsb : ∀ e' ∈ stepE A₁.entries, e' ∈ A₁.entries ∨ ∃ σ τ rs, e' = .projLoans σ τ rs := fun e' he' => by
      obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he'; cases hp : pred e₀ <;> simp [hp] at hm; exact Or.inl (hm ▸ he₀); exact Or.inr (hrep e₀ hp e' hm)
    cases t with
    | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA₁; exact ⟨A₁, hA₁, rfl, rfl, rfl, rfl, fun e' he' => (hsb e' he').elim Or.inl fun h => Or.inr (Or.inl h)⟩
    | absHole aid idx C =>
      rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
        ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩
      · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
        have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
        rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
        · refine ⟨A₀, List.mem_of_find?_eq_some hfa, rfl, rfl, rfl, rfl, fun e' he' => ?_⟩
          rcases hsb e' he' with h1 | h2
          · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
            rw [hset_eq] at h1; simp only [List.mem_append, List.mem_singleton] at h1; rcases h1 with (hl | rfl) | hr
            · exact Or.inl (hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl))
            · exact Or.inr (Or.inr (Or.inl ⟨aid, idx, ℓ, C_in, rfl, (findAbs?_id hfa).symm, he₀, rfl⟩))
            · exact Or.inl (hA_eq ▸ List.mem_append_right _ hr)
          · exact Or.inr (Or.inl h2)
        · exact ⟨A₁, hpΩ.symm.subset (.tail _ hrem), rfl, rfl, rfl, rfl, fun e' he' => (hsb e' he').elim Or.inl fun h => Or.inr (Or.inl h)⟩
      · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.loanShr ℓ (C_in.plug w))) hfa (huniq aid rfl)
        have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
        rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
        · refine ⟨A₀, List.mem_of_find?_eq_some hfa, rfl, rfl, rfl, rfl, fun e' he' => ?_⟩
          rcases hsb e' he' with h1 | h2
          · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.loanShr ℓ (C_in.plug v_old)) (.loanShr ℓ (C_in.plug w)) he₀
            rw [hset_eq] at h1; simp only [List.mem_append, List.mem_singleton] at h1; rcases h1 with (hl | rfl) | hr
            · exact Or.inl (hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl))
            · exact Or.inr (Or.inr (Or.inr ⟨aid, idx, ℓ, C_in, rfl, (findAbs?_id hfa).symm, he₀, rfl⟩))
            · exact Or.inl (hA_eq ▸ List.mem_append_right _ hr)
          · exact Or.inr (Or.inl h2)
        · exact ⟨A₁, hpΩ.symm.subset (.tail _ hrem), rfl, rfl, rfl, rfl, fun e' he' => (hsb e' he').elim Or.inl fun h => Or.inr (Or.inl h)⟩
  have hhost_keep : ∀ A₀ ∈ Ω.abs, ∀ ℓ sn, .loanShr ℓ sn ∈ A₀.entries → ∃ A' ∈ Ω'.abs, A'.id = A₀.id ∧ A'.canEnd = A₀.canEnd ∧ ∃ sn', .loanShr ℓ sn' ∈ A'.entries := fun A₀ hA₀ ℓ sn hm => by
    have hstep_keep : ∀ A ∈ Ω₁.abs, ∀ sn', .loanShr ℓ sn' ∈ A.entries → ∃ A' ∈ Ω'.abs, A'.id = A.id ∧ A'.canEnd = A.canEnd ∧ ∃ sn'', .loanShr ℓ sn'' ∈ A'.entries := fun A hA sn' hmA =>
      ⟨{ A with entries := stepE A.entries }, List.mem_map.mpr ⟨A, hA, rfl⟩, rfl, rfl, sn', List.mem_flatMap.mpr ⟨.loanShr ℓ sn', hmA, by
        cases hp : pred (.loanShr ℓ sn') with | false => simp [hp] | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno⟩⟩
    cases t with
    | symHole _ => exact hstep_keep A₀ (by rw [SymHole.write?_abs_eq hupd]; exact hA₀) sn hm
    | absHole aid idx C =>
      rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
        ⟨A_t, ℓ_b, C_in, hfa, rfl, he_t, rfl⟩ | ⟨A_t, ℓ_b, C_in, hfa, rfl, he_t, rfl⟩
      · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
        by_cases hid : A₀.id = aid
        · have hAeq : A₀ = A_t := hwf.partialWF.abs_eq_of_findAbs? hfa hA₀ hid; subst hAeq
          refine hstep_keep _ (hpΩ₁.symm.subset (.head _)) sn ?_
          obtain ⟨k, _, hmem_k⟩ := List.mem_iff_getElem?.mp hm
          by_cases hkx : k = idx
          · subst hkx; rw [he_t] at hmem_k; cases hmem_k
          · exact List.mem_of_getElem? (by rw [List.getElem?_set_ne _ _ (Ne.symm hkx)]; exact hmem_k)
        · have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
          have hrem := (List.mem_cons.mp (hpΩ.subset hA₀)).resolve_left fun h => hid (h ▸ (findAbs?_id hfa).symm)
          exact hstep_keep A₀ (hpΩ₁.symm.subset (.tail _ hrem)) sn hm
      · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.loanShr ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
        by_cases hid : A₀.id = aid
        · have hAeq : A₀ = A_t := hwf.partialWF.abs_eq_of_findAbs? hfa hA₀ hid; subst hAeq
          obtain ⟨k, hlt, hmem_k⟩ := List.mem_iff_getElem?.mp hm
          by_cases hkx : k = idx
          · subst hkx; rw [he_t] at hmem_k; injection hmem_k with hls; injection hls with rfl rfl
            exact hstep_keep _ (hpΩ₁.symm.subset (.head _)) (C_in.plug w) (List.mem_of_getElem? (List.getElem?_set_self hlt))
          · exact hstep_keep _ (hpΩ₁.symm.subset (.head _)) sn (List.mem_of_getElem? (by rw [List.getElem?_set_ne _ _ (Ne.symm hkx)]; exact hmem_k))
        · have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
          have hrem := (List.mem_cons.mp (hpΩ.subset hA₀)).resolve_left fun h => hid (h ▸ (findAbs?_id hfa).symm)
          exact hstep_keep A₀ (hpΩ₁.symm.subset (.tail _ hrem)) sn hm
  have hctx_pres : ∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
      (∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) →
      (∀ s ∈ Ω.allSyms, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) := fun Γ' Γ_symB' hpr s hs =>
    hpr s fun hm => hfresh_σs s hm hs
  have hslot_map_all : (∀ x v', Ω'.getLocal? x = some (.live v') → ∃ v, Ω.getLocal? x = some (.live v) ∧ (v' = v ∨ ∃ C, v' = C.plug w ∧ v = C.plug v_old)) ∧
      (∀ u v', Ω'.getAnon? u = some v' → ∃ v, Ω.getAnon? u = some v ∧ (v' = v ∨ ∃ C, v' = C.plug w ∧ v = C.plug v_old)) := by
    cases t with
    | absHole aid idx C =>
      have ⟨hl, ha⟩ : Ω'.locals = Ω.locals ∧ Ω'.anons = Ω.anons := by
        rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
          ⟨_, _, _, _, rfl, _, rfl⟩ | ⟨_, _, _, _, rfl, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
      exact ⟨fun _ v' h => ⟨v', by simpa [SymState.getLocal?, hl] using h, Or.inl rfl⟩,
        fun _ v' h => ⟨v', by simpa [SymState.getAnon?, ha] using h, Or.inl rfl⟩⟩
    | symHole _ => rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · refine ⟨fun x v' h => ?_, fun _ v' h => ⟨v', h, Or.inl rfl⟩⟩
        by_cases hxy : x = x₂; · subst hxy; simp [Ω', SymState.getLocal?_setLocal_self] at h; subst h; exact ⟨v₀, hx, Or.inr ⟨C₂, rfl, hrt.symm⟩⟩
        · exact ⟨v', by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using h, Or.inl rfl⟩
      · refine ⟨fun _ v' h => ⟨v', h, Or.inl rfl⟩, fun u v' h => ?_⟩
        by_cases huv : u = u₂; · subst huv; simp [Ω', SymState.getAnon?_setAnon_self] at h; subst h; exact ⟨v₀, hu, Or.inr ⟨C₂, rfl, hrt.symm⟩⟩
        · exact ⟨v', by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using h, Or.inl rfl⟩
  have hsn_n : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t_l : SymReadTarget), t_l.isHoleTarget = true ∧ t_l.read? Ω = some (.loanShr ℓ snap)) →
      ∀ s, snap.containsSym s = true → ∀ τ₀, env'.vals s τ₀ = env_exec.vals s τ₀ := by
    intro snap ⟨ℓ, t_l, _, hr⟩ s hs τ₀
    refine henv_pres.2.2.2.1 s (fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mpr ?_)) τ₀
    cases t_l with
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at *
    | symHole h_l => cases h_l with
      | localHole x C => simp only [SymReadTarget.read?, SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp [hx] at hr; rename_i sl; cases sl <;> simp at hr; rename_i v₀
        exact Or.inl ⟨x, v₀, hx, by rw [← SymValCtx.extract?_eq_some_iff.mp hr, mem_symsInVal_iff]; exact mem_symsInVal_plug C (.loanShr ℓ snap) s (.inr (by simp [symsInVal, collectInVal_loanShr, (mem_symsInVal_iff s snap).mpr hs]))⟩
      | anonHole u C => simp only [SymReadTarget.read?, SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp [hu] at hr; rename_i v₀
        exact Or.inr (Or.inl ⟨u, v₀, hu, by rw [← SymValCtx.extract?_eq_some_iff.mp hr, mem_symsInVal_iff]; exact mem_symsInVal_plug C (.loanShr ℓ snap) s (.inr (by simp [symsInVal, collectInVal_loanShr, (mem_symsInVal_iff s snap).mpr hs]))⟩)
    | absHole aid idx C => simp only [SymReadTarget.read?] at hr; cases hf : Ω.findAbs? aid <;> simp [hf] at hr; rename_i A; cases he : A.entries[idx]? <;> simp [he] at hr; rename_i e
      rw [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v₀, hv₀, hex⟩
      refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hf, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)
      have hvs : v₀.containsSym s = true := by rw [← SymValCtx.extract?_eq_some_iff.mp hex, mem_symsInVal_iff]; exact mem_symsInVal_plug C (.loanShr ℓ snap) s (.inr (by simp [symsInVal, collectInVal_loanShr, (mem_symsInVal_iff s snap).mpr hs]))
      cases e <;> simp [AbsProjEntry.val?] at hv₀ <;> subst hv₀ <;> simpa [AbsProjEntry.containsSym] using hvs
  have hsn_valsB : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t_l : SymReadTarget), t_l.isHoleTarget = true ∧ t_l.read? Ω = some (.loanShr ℓ snap)) →
      ∀ s, snap.containsSym s = true → ∀ τ₀, vals_symB' s τ₀ = wit.vals_symB s τ₀ := by
    intro snap ⟨ℓ, t_l, _, hr⟩ s hs τ₀
    refine hvalsB_ns s (fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mpr ?_)) τ₀
    cases t_l with
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at *
    | symHole h_l => cases h_l with
      | localHole x C => simp only [SymReadTarget.read?, SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp [hx] at hr; rename_i sl; cases sl <;> simp at hr; rename_i v₀
        exact Or.inl ⟨x, v₀, hx, by rw [← SymValCtx.extract?_eq_some_iff.mp hr, mem_symsInVal_iff]; exact mem_symsInVal_plug C (.loanShr ℓ snap) s (.inr (by simp [symsInVal, collectInVal_loanShr, (mem_symsInVal_iff s snap).mpr hs]))⟩
      | anonHole u C => simp only [SymReadTarget.read?, SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp [hu] at hr; rename_i v₀
        exact Or.inr (Or.inl ⟨u, v₀, hu, by rw [← SymValCtx.extract?_eq_some_iff.mp hr, mem_symsInVal_iff]; exact mem_symsInVal_plug C (.loanShr ℓ snap) s (.inr (by simp [symsInVal, collectInVal_loanShr, (mem_symsInVal_iff s snap).mpr hs]))⟩)
    | absHole aid idx C => simp only [SymReadTarget.read?] at hr; cases hf : Ω.findAbs? aid <;> simp [hf] at hr; rename_i A; cases he : A.entries[idx]? <;> simp [he] at hr; rename_i e
      rw [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v₀, hv₀, hex⟩
      refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hf, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)
      have hvs : v₀.containsSym s = true := by rw [← SymValCtx.extract?_eq_some_iff.mp hex, mem_symsInVal_iff]; exact mem_symsInVal_plug C (.loanShr ℓ snap) s (.inr (by simp [symsInVal, collectInVal_loanShr, (mem_symsInVal_iff s snap).mpr hs]))
      cases e <;> simp [AbsProjEntry.val?] at hv₀ <;> subst hv₀ <;> simpa [AbsProjEntry.containsSym] using hvs
  have hfind_v' : ∀ {ℓ : LLBC.Loan} {t_l : SymReadTarget} {snap : SymVal}, t_l.isHoleTarget = true → t_l.read? Ω = some (.loanShr ℓ snap) →
      ∃ (t' : SymReadTarget) (snap' : SymVal),
        findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap') ∧
        (snap' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug v_old ∧ snap' = C_sub.plug w ∧ ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms) :=
    fun ht_l hr_l => hfind_v hwf'.partialWF ht_l hr_l
  have hstat_eq_fn : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := fun ℓ => by simp [SymState.getStaticLoan?, hstat_eq]
  have hnd₁_abs : (Ω₁.abs.map RegionAbs.id).Nodup := by
    cases t with
    | symHole _ => rw [SymHole.write?_abs_eq hupd]; exact hwf.allUniqueAbs
    | absHole aid idx C =>
      rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
        ⟨A_t, ℓ_b, C_in, hfa, rfl, _, rfl⟩ | ⟨A_t, ℓ_b, C_in, hfa, rfl, _, rfl⟩
      all_goals
        have hp_id := ((cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid rfl)).trans
          (cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)).symm).map RegionAbs.id
        exact (List.Perm.nodup_iff hp_id).mpr (by simpa [findAbs?_id hfa] using hwf.allUniqueAbs)
  have hcontains_symB_back := replaceWithVal?_containsSymB_back_any hleaf' hfresh_σs hw_uniq_symB hread huniq hnonHole hupd pred rep hpred hrep hrep_b
  have henv_back := replaceWithVal?_env_back_any hleaf' hnl_o hnbsr_o hnbm_o hw_nl hw_nbsr hw_nbm hfresh_σs hw_all_syms hw_uniq_symB hread huniq hnonHole hupd pred rep hpred hrep
  have hall_syms_back : ∀ s ∈ Ω'.allSyms, s ∈ σs ∨ s ∈ Ω.allSyms := fun s hs => by
    rw [mem_allSyms_iff_containsSym] at hs
    rcases hs with ⟨x, v', hx', hv'⟩ | ⟨u, v', hu', hv'⟩ | ⟨A', hA', ha'⟩
    · obtain ⟨v, hx, hrel⟩ := hslot_map_all.1 x v' hx'
      rcases hrel with rfl | ⟨C, rfl, rfl⟩
      · exact Or.inr ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, hx, hv'⟩))
      · rw [mem_symsInVal_iff] at hv'; rcases (mem_symsInVal_plug C w s).mp hv' with hc_s | hw_s
        · exact Or.inr ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, C.plug v_old, hx, (mem_symsInVal_iff s _).mpr (mem_symsInVal_plug C v_old s (.inl hc_s))⟩))
        · exact Or.inl (hw_all_syms s ((mem_symsInVal_iff s w).mp hw_s))
    · obtain ⟨v, hu, hrel⟩ := hslot_map_all.2 u v' hu'
      rcases hrel with rfl | ⟨C, rfl, rfl⟩
      · exact Or.inr ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, hu, hv'⟩)))
      · rw [mem_symsInVal_iff] at hv'; rcases (mem_symsInVal_plug C w s).mp hv' with hc_s | hw_s
        · exact Or.inr ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, C.plug v_old, hu, (mem_symsInVal_iff s _).mpr (mem_symsInVal_plug C v_old s (.inl hc_s))⟩)))
        · exact Or.inl (hw_all_syms s ((mem_symsInVal_iff s w).mp hw_s))
    · obtain ⟨A₀, hA₀, _, _, _, _, heb⟩ := hmem_back A' hA'
      obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp ha'
      rcases heb e' he' with h0 | ⟨σ', τ', rs', rfl⟩ | ⟨aid, idx, ℓ_b, C_in, _, _, hm₀, rfl⟩ | ⟨aid, idx, ℓ_b, C_in, _, _, hm₀, rfl⟩
      · exact Or.inr ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨e', h0, hc'⟩⟩)))
      · exact (hcontains_symB_back s (Or.inr (Or.inr ⟨A', hA', List.any_eq_true.mpr ⟨.projLoans σ' τ' rs', he', by simpa [AbsProjEntry.containsSymB, AbsProjEntry.containsSym] using hc'⟩⟩))).imp id fun h => os_symStateContainsSymB_mem_allSyms h.2
      · simp only [AbsProjEntry.containsSym, mem_symsInVal_iff] at hc'
        rcases (mem_symsInVal_plug C_in w s).mp hc' with hc_s | hw_s
        · exact Or.inr ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hm₀, by simpa [AbsProjEntry.containsSym, mem_symsInVal_iff] using mem_symsInVal_plug C_in v_old s (.inl hc_s)⟩⟩)))
        · exact Or.inl (hw_all_syms s ((mem_symsInVal_iff s w).mp hw_s))
      · simp only [AbsProjEntry.containsSym, mem_symsInVal_iff] at hc'
        rcases (mem_symsInVal_plug C_in w s).mp hc' with hc_s | hw_s
        · exact Or.inr ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hm₀, by simpa [AbsProjEntry.containsSym, mem_symsInVal_iff] using mem_symsInVal_plug C_in v_old s (.inl hc_s)⟩⟩)))
        · exact Or.inl (hw_all_syms s ((mem_symsInVal_iff s w).mp hw_s))
  have hpost_all : ∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
      ((∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) ∧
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
       (∀ o L' ℓ_p, valSymBShrFracSum o Γ_symB' L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p v_old) ∧
       (∀ s e, (Ω'.containsSymB s ∨ s ∈ wit.complSyms) → Γ_symB'.get? s = some e →
         (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
         (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true))) →
      (∀ (e_led : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω wit.F_loc wit.F_anon wit.F_abs wit.complSyms) (he : e_led ∈ wit.ledger.entries),
        e_led.pin.ownsSnap = true →
        ∀ (L'' : LLBC.Loan → LLBC.Loan) (Γ'' : SymValTypedEnv T GF Eff pc) (ΓB'' : SymBValEnv) (S'' : ShrLoanPin T GF Eff pc),
          (∀ ℓ, (updSnap e_led.snap).containsLoan ℓ = true → L'' ℓ = wit.L ℓ) →
          (∀ σ, (updSnap e_led.snap).containsSym σ = true → Γ''.get? σ = Γ'.get? σ) →
          (∀ σ, (updSnap e_led.snap).containsSymB σ = true → ΓB''.get? σ = Γ_symB'.get? σ) →
          (∀ ℓ, ((updSnap e_led.snap).containsLoanShr ℓ = true ∨ (updSnap e_led.snap).containsBorrowShrRes ℓ = true) → S''.get? (L'' ℓ) = wit.S.get? (wit.L ℓ)) →
          ∀ v', e_led.ownSnapRel v' ⊢@{IProp GF} OwnValLoanFrac sc.env L'' Γ'' ΓB'' S'' γt e_led.F_snap (updSnap e_led.snap) e_led.τ_snap v') →
      (OwnLocalSlots sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω₁ ∗
       OwnAnonSlots sc.env wit.L Γ' Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω₁ ∗
       OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω₁ ∗
       AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env' wit.anonApp? wit.llbcAnon ∗
       BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω₁ ∗
       InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω₁ (env_exec.withVals (fun _ => env'.vals)) ∗
       InterpAbsShrDagEager sc.env wit.L Γ' Γ_symB' wit.S γt wit.shrReqs wit.F_abs Ω₁ ∗
       wit.callShrBag.inv ∗ wit.ledger.inv ∗ wit.absLedger.inv ∗ wit.statRes.inv ∗ wit.dynStatRes.inv ∗
       ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms) ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω' env', CharonStateInterpBody sc γt γf fr Ω' env' wit' extPin₂ := by
    intro Γ' Γ_symB' ⟨hpres_ns, hsym_w, hsymB_w, hsbPlain_w, hsbInner_w, hsb_w, hpinB'⟩ hledger_ownsSnap
    have hpr_all := hctx_pres Γ' Γ_symB' hpres_ns
    have hsum_eq : ∀ o L' ℓ_p, stateShrFracSumPhys o sc.env.krate Ω' Γ_symB' L' wit.F_loc wit.F_anon F_abs' ℓ_p wit.complSyms =
        stateShrFracSumPhys o sc.env.krate Ω wit.Γ_symB L' wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := fun o L' ℓ_p => by
      have hloc_s : (Ω'.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o L' (wit.F_loc p.1) ℓ_p v + valSymBShrFracSum o Γ_symB' L' ℓ_p v).sum =
          (Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o L' (wit.F_loc p.1) ℓ_p v + valSymBShrFracSum o wit.Γ_symB L' ℓ_p v).sum := by
        cases t with
        | absHole aid idx C =>
          have hl_eq : Ω'.locals = Ω.locals := by
            rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
              ⟨_, _, _, _, rfl, _, rfl⟩ | ⟨_, _, _, _, rfl, _, rfl⟩ <;> rfl
          rw [hl_eq]
          refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, sl⟩ hm => by cases sl with | dead _ => rfl | live v =>
            dsimp only; rw [valSymBShrFracSum_congr_symB o L' ℓ_p v fun s hs => (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hm, val_containsSym_of_containsSymB v hs⟩))).2]
        | symHole _ => rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨_, _, _, rfl, _, _, rfl⟩
          · have hperm := osf_extTreeMap_insert_some_perm Ω.locals (.live (C₂.plug w)) hx
            have hp_old := osf_extTreeMap_erase_cons_perm Ω.locals hx
            rw [inshr_rat_perm_sum_eq (hperm.map _), inshr_rat_perm_sum_eq (hp_old.map _)]; simp only [List.map_cons, List.sum_cons]
            have hplug := valFracSums_plug_congr_any o wit.Γ_symB Γ_symB' L' ℓ_p (fun F₀ => (h0o o L' ℓ_p).2 F₀) (h0w o L' ℓ_p) (hsb_w o L' ℓ_p) C₂ (wit.F_loc x₂) fun s hs =>
              (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x₂, v₀, hx, by rw [← hrt, mem_symBsInVal_iff]; exact mem_symBsInVal_plug C₂ v_old s (.inl hs)⟩))).2
            have hrest : ((Ω.locals.erase x₂).toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o L' (wit.F_loc p.1) ℓ_p v + valSymBShrFracSum o Γ_symB' L' ℓ_p v).sum =
                ((Ω.locals.erase x₂).toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o L' (wit.F_loc p.1) ℓ_p v + valSymBShrFracSum o wit.Γ_symB L' ℓ_p v).sum :=
              os_rat_sum_eq _ _ _ fun ⟨x, sl⟩ hm => by
                have hg := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm; rw [Std.ExtTreeMap.getElem?_erase] at hg
                cases sl with | dead _ => rfl | live v => dsimp only; split at hg <;> cases hg; rename_i _ hget
                  rw [valSymBShrFracSum_congr_symB o L' ℓ_p v fun s hs => (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, hget, val_containsSym_of_containsSymB v hs⟩))).2]
            rw [hrt, hplug.1, hplug.2.2, hrest]
          · refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, sl⟩ hm => by cases sl with | dead _ => rfl | live v =>
              dsimp only; rw [valSymBShrFracSum_congr_symB o L' ℓ_p v fun s hs => (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hm, val_containsSym_of_containsSymB v hs⟩))).2]
      have han_s : (Ω'.anons.toList.map fun p => valShrFracSum o L' (wit.F_anon p.1) ℓ_p p.2 + valSymBShrFracSum o Γ_symB' L' ℓ_p p.2).sum =
          (Ω.anons.toList.map fun p => valShrFracSum o L' (wit.F_anon p.1) ℓ_p p.2 + valSymBShrFracSum o wit.Γ_symB L' ℓ_p p.2).sum := by
        cases t with
        | absHole aid idx C =>
          have ha_eq : Ω'.anons = Ω.anons := by
            rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
              ⟨_, _, _, _, rfl, _, rfl⟩ | ⟨_, _, _, _, rfl, _, rfl⟩ <;> rfl
          rw [ha_eq]
          refine os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => by
            dsimp only; rw [valSymBShrFracSum_congr_symB o L' ℓ_p v fun s hs => (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mp hm, val_containsSym_of_containsSymB v hs⟩)))).2]
        | symHole _ => rcases symHole_write?_cases hread hupd with ⟨_, _, _, rfl, _, _, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
          · refine os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => by
              dsimp only; rw [valSymBShrFracSum_congr_symB o L' ℓ_p v fun s hs => (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mp hm, val_containsSym_of_containsSymB v hs⟩)))).2]
          · have hperm := osf_extTreeMap_insert_some_perm Ω.anons (C₂.plug w) hu; have hp_old := osf_extTreeMap_erase_cons_perm Ω.anons hu
            rw [inshr_rat_perm_sum_eq (hperm.map _), inshr_rat_perm_sum_eq (hp_old.map _)]; simp only [List.map_cons, List.sum_cons]
            have hplug := valFracSums_plug_congr_any o wit.Γ_symB Γ_symB' L' ℓ_p (fun F₀ => (h0o o L' ℓ_p).2 F₀) (h0w o L' ℓ_p) (hsb_w o L' ℓ_p) C₂ (wit.F_anon u₂) fun s hs =>
              (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u₂, v₀, hu, by rw [← hrt, mem_symBsInVal_iff]; exact mem_symBsInVal_plug C₂ v_old s (.inl hs)⟩)))).2
            have hrest : ((Ω.anons.erase u₂).toList.map fun p => valShrFracSum o L' (wit.F_anon p.1) ℓ_p p.2 + valSymBShrFracSum o Γ_symB' L' ℓ_p p.2).sum =
                ((Ω.anons.erase u₂).toList.map fun p => valShrFracSum o L' (wit.F_anon p.1) ℓ_p p.2 + valSymBShrFracSum o wit.Γ_symB L' ℓ_p p.2).sum :=
              os_rat_sum_eq _ _ _ fun ⟨u, v⟩ hm => by
                have hg := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm; rw [Std.ExtTreeMap.getElem?_erase] at hg
                dsimp only; split at hg <;> cases hg; rename_i _ hget
                rw [valSymBShrFracSum_congr_symB o L' ℓ_p v fun s hs => (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, hget, val_containsSym_of_containsSymB v hs⟩)))).2]
            rw [hrt, hplug.1, hplug.2.2, hrest]
      have habs_entry_eq : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac), es.length = fs.length →
          (∀ e ∈ es, ∀ s, ovsAbsEntryContainsSymB e s = true → Γ_symB'.get? s = wit.Γ_symB.get? s) →
          absEntriesShrFracSum o L' (stepE es) (expandProjEntriesF pred rep es fs) ℓ_p = absEntriesShrFracSum o L' es fs ℓ_p ∧
          absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p (stepE es) = absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p es ∧
          absEntriesSymBShrFracSum o Γ_symB' L' (stepE es) (expandProjEntriesF pred rep es fs) ℓ_p = absEntriesSymBShrFracSum o wit.Γ_symB L' es fs ℓ_p := by
        intro es fs hlen hgb; induction es generalizing fs with
        | nil => cases fs with | nil => exact ⟨rfl, rfl, rfl⟩ | cons _ _ => cases hlen
        | cons e es ih => cases fs with | nil => cases hlen | cons f fs =>
          have htl := ih fs (Nat.succ.inj hlen) (fun g hg => hgb g (.tail _ hg))
          simp only [stepE, List.flatMap_cons, expandProjEntriesF]
          cases hp : pred e with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append]
            refine ⟨by simp only [absEntriesShrFracSum_cons, htl.1], ?_, ?_⟩
            · simp only [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons] at htl ⊢
              rw [htl.2.1]; congr 1
              cases e with | projBorrows s _ _ => dsimp only; rw [hgb (.projBorrows s _ _) (.head _) s (by simp [ovsAbsEntryContainsSymB])] | _ => rfl
            · simp only [absEntriesSymBShrFracSum_cons, htl.2.2]; congr 1
              cases e with
              | borrowMut _ v => cases f with | none | parked | shr _ => cases v <;> rfl | sub _ => cases v <;> try rfl; all_goals exact valSymBShrFracSum_congr_symB o L' ℓ_p _ fun s hs => hgb _ (.head _) s (by simpa [ovsAbsEntryContainsSymB] using hs)
              | loanShr _ sn => cases f with | none | parked | shr _ => rfl | sub _ =>
                  dsimp only [absEntrySymBShrFracVal]; split
                  · rfl
                  · exact valSymBShrFracSum_congr_symB o L' ℓ_p sn fun s hs => hgb _ (.head _) s (by simpa [ovsAbsEntryContainsSymB] using hs)
              | _ => cases f <;> rfl
          | true =>
            simp only [↓reduceIte]; obtain ⟨σ, τ, rs, rfl⟩ := hpred e hp
            have hlen_r : (rep (.projLoans σ τ rs)).length = ((rep (.projLoans σ τ rs)).map fun _ => AbsEntryFrac.none).length := by simp
            have hzero : ∀ xs : List AbsProjEntry, (∀ x ∈ xs, ∃ σ τ rs, x = .projLoans σ τ rs) →
                absEntriesShrFracSum o L' xs (xs.map fun _ => AbsEntryFrac.none) ℓ_p = 0 ∧
                absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p xs = 0 ∧
                absEntriesSymBShrFracSum o Γ_symB' L' xs (xs.map fun _ => AbsEntryFrac.none) ℓ_p = 0 := fun xs hxs => by
              induction xs with | nil => exact ⟨rfl, rfl, rfl⟩ | cons x xs ihx =>
                obtain ⟨_, _, _, rfl⟩ := hxs x (.head _); have htx := ihx fun y hy => hxs y (.tail _ hy)
                exact ⟨by simp [absEntriesShrFracSum_cons, absEntryShrFracVal, htx.1],
                  by simp [absProjBorrowsShrFracSum, htx.2.1], by simp [absEntriesSymBShrFracSum_cons, absEntrySymBShrFracVal, htx.2.2]⟩
            have hz := hzero (rep (.projLoans σ τ rs)) (hrep _ hp)
            refine ⟨?_, ?_, ?_⟩
            · rw [absEntriesShrFracSum, List.zip_append hlen_r, List.map_append, List.sum_append]
              change absEntriesShrFracSum o L' _ _ ℓ_p + absEntriesShrFracSum o L' (stepE es) (expandProjEntriesF pred rep es fs) ℓ_p = _
              rw [hz.1, Rat.zero_add, htl.1, absEntriesShrFracSum_cons]; cases f <;> simp [absEntryShrFracVal, Rat.zero_add]
            · simp only [absProjBorrowsShrFracSum, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hz htl ⊢
              rw [hz.2.1, Rat.zero_add, htl.2.1, Rat.zero_add]
            · rw [absEntriesSymBShrFracSum, List.zip_append hlen_r, List.map_append, List.sum_append]
              change absEntriesSymBShrFracSum o Γ_symB' L' _ _ ℓ_p + absEntriesSymBShrFracSum o Γ_symB' L' (stepE es) (expandProjEntriesF pred rep es fs) ℓ_p = _
              rw [hz.2.2, Rat.zero_add, htl.2.2, absEntriesSymBShrFracSum_cons]; cases f <;> simp [absEntrySymBShrFracVal, Rat.zero_add]
      have habs_entry_set_s : ∀ (A₀ : RegionAbs) (hfa : Ω.findAbs? A₀.id = some A₀) (idx : Nat) (C_in : SymValCtx)
          (e_old_idx e_new_idx : AbsProjEntry) (he₀ : A₀.entries[idx]? = some e_old_idx)
          (hA₀_len : A₀.entries.length = (wit.F_abs A₀.id).length)
          (hp_w : pred e_new_idx = false)
          (hupd_abs : Ω₁ = Ω.updateAbsEntries A₀.id (A₀.entries.set idx e_new_idx))
          (hhd_shr : ∀ f_idx,
            absEntryShrFracVal o L' ℓ_p e_new_idx f_idx = absEntryShrFracVal o L' ℓ_p e_old_idx f_idx ∧
            absEntrySymBShrFracVal o Γ_symB' L' ℓ_p e_new_idx f_idx = absEntrySymBShrFracVal o wit.Γ_symB L' ℓ_p e_old_idx f_idx)
          (hpb_zero : absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p [e_new_idx] = 0 ∧
            absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p [e_old_idx] = 0),
          (Ω'.abs.map fun A => absEntriesShrFracSum o L' A.entries (F_abs' A.id) ℓ_p +
              absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p A.entries +
              absEntriesSymBShrFracSum o Γ_symB' L' A.entries (F_abs' A.id) ℓ_p).sum =
            (Ω.abs.map fun A => absEntriesShrFracSum o L' A.entries (wit.F_abs A.id) ℓ_p +
              absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p A.entries +
              absEntriesSymBShrFracSum o wit.Γ_symB L' A.entries (wit.F_abs A.id) ℓ_p).sum := by
        intro A₀ hfa idx C_in e_old_idx e_new_idx he₀ hA₀_len hp_w hupd_abs hhd_shr hpb_zero
        have hA₀_mem := List.mem_of_find?_eq_some hfa
        have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx e_new_idx) hfa (hwf.partialWF.uniqueAbsAt A₀ hA₀_mem)
        have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (hwf.partialWF.uniqueAbsAt A₀ hA₀_mem)
        have hfa_upd : Ω₁.findAbs? A₀.id = some { A₀ with entries := A₀.entries.set idx e_new_idx } :=
          hupd_abs ▸ abs_find_of_mem_nodup (by rw [hupd_abs]; exact (List.Perm.nodup_iff ((hpΩ₁.trans hpΩ.symm).map RegionAbs.id)).mpr hwf.allUniqueAbs) (hpΩ₁.symm.subset (.head _))
        have hfa_rem : ∀ B ∈ Ω.abs.removeAbs A₀.id, Ω₁.findAbs? B.id = some B := fun B hB =>
          abs_find_of_mem_nodup (by rw [hupd_abs]; exact (List.Perm.nodup_iff ((hpΩ₁.trans hpΩ.symm).map RegionAbs.id)).mpr hwf.allUniqueAbs) (hupd_abs ▸ hpΩ₁.symm.subset (.tail _ hB))
        have hf_aid : F_abs' A₀.id = expandProjEntriesF pred rep (A₀.entries.set idx e_new_idx) (wit.F_abs A₀.id) := by
          dsimp only [F_abs']; rw [hfa_upd]
        have hhead_s : absEntriesShrFracSum o L' (stepE (A₀.entries.set idx e_new_idx)) (F_abs' A₀.id) ℓ_p +
              absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p (stepE (A₀.entries.set idx e_new_idx)) +
              absEntriesSymBShrFracSum o Γ_symB' L' (stepE (A₀.entries.set idx e_new_idx)) (F_abs' A₀.id) ℓ_p =
            absEntriesShrFracSum o L' A₀.entries (wit.F_abs A₀.id) ℓ_p +
              absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p A₀.entries +
              absEntriesSymBShrFracSum o wit.Γ_symB L' A₀.entries (wit.F_abs A₀.id) ℓ_p := by
          obtain ⟨k_lt, _⟩ := List.getElem?_eq_some_iff.mp he₀
          have hF_idx : idx < (wit.F_abs A₀.id).length := by omega
          generalize wit.F_abs A₀.id = fs at hA₀_len hF_idx hhd_shr
          obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx e_old_idx e_new_idx he₀
          have hF_split := (List.take_append_getElem fs hF_idx).symm
          have hlt1 : (A₀.entries.take idx).length = (fs.take idx).length := by simp; omega
          have hlt2 : (A₀.entries.drop (idx + 1)).length = (fs.drop (idx + 1)).length := by simp; omega
          have hgb_pre := habs_entry_eq (A₀.entries.take idx) (fs.take idx) hlt1 fun e he s hs =>
            (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, hA₀_mem, e, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ he), hs⟩)))).2
          have hgb_post := habs_entry_eq (A₀.entries.drop (idx + 1)) (fs.drop (idx + 1)) hlt2 fun e he s hs =>
            (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, hA₀_mem, e, hA_eq ▸ List.mem_append_right _ he, hs⟩)))).2
          have hexp_app : ∀ xs ys fx fy, xs.length = fx.length →
              expandProjEntriesF pred rep (xs ++ ys) (fx ++ fy) = expandProjEntriesF pred rep xs fx ++ expandProjEntriesF pred rep ys fy := by
            intro xs; induction xs with | nil => intro _ fx _ hl; cases fx with | nil => rfl | cons _ _ => cases hl
            | cons x xs ihx => intro ys fx fy hl; cases fx with | nil => cases hl | cons f fx =>
                simp only [List.cons_append, expandProjEntriesF, List.append_assoc, ihx ys fx fy (Nat.succ.inj hl)]
          have hlen_st := expandProjEntriesF_len pred rep (A₀.entries.take idx) (fs.take idx) hlt1
          have hstep_w_eq : stepE (A₀.entries.set idx e_new_idx) = stepE (A₀.entries.take idx) ++ e_new_idx :: stepE (A₀.entries.drop (idx + 1)) := by
            rw [hset_eq]; simp [stepE, List.flatMap_append, List.flatMap_cons, hp_w]
          have hf_w_eq : F_abs' A₀.id = expandProjEntriesF pred rep (A₀.entries.take idx) (fs.take idx) ++ fs[idx] :: expandProjEntriesF pred rep (A₀.entries.drop (idx + 1)) (fs.drop (idx + 1)) := by
            rw [hf_aid, hset_eq, hF_split, hexp_app _ _ _ _ hlt1]; simp [expandProjEntriesF, hp_w]
          have hzip_split : ∀ (Γ₀ : SymBValEnv) (es1 es2 : List AbsProjEntry) (fs1 fs2 : List AbsEntryFrac), es1.length = fs1.length →
              absEntriesShrFracSum o L' (es1 ++ es2) (fs1 ++ fs2) ℓ_p = absEntriesShrFracSum o L' es1 fs1 ℓ_p + absEntriesShrFracSum o L' es2 fs2 ℓ_p ∧
              absEntriesSymBShrFracSum o Γ₀ L' (es1 ++ es2) (fs1 ++ fs2) ℓ_p = absEntriesSymBShrFracSum o Γ₀ L' es1 fs1 ℓ_p + absEntriesSymBShrFracSum o Γ₀ L' es2 fs2 ℓ_p :=
            fun _ _ _ _ _ hl => ⟨by simp only [absEntriesShrFracSum, List.zip_append hl, List.map_append, List.sum_append],
              by simp only [absEntriesSymBShrFracSum, List.zip_append hl, List.map_append, List.sum_append]⟩
          rw [hstep_w_eq, hf_w_eq]; conv_rhs => rw [hA_eq, hF_split]
          have hz1 := hzip_split Γ_symB' (stepE (A₀.entries.take idx)) (e_new_idx :: stepE (A₀.entries.drop (idx + 1)))
            (expandProjEntriesF pred rep (A₀.entries.take idx) (fs.take idx)) (fs[idx] :: expandProjEntriesF pred rep (A₀.entries.drop (idx + 1)) (fs.drop (idx + 1))) hlen_st
          have hz2 := hzip_split wit.Γ_symB (A₀.entries.take idx) (e_old_idx :: A₀.entries.drop (idx + 1))
            (fs.take idx) (fs[idx] :: fs.drop (idx + 1)) hlt1
          rw [hz1.1, hz1.2, hz2.1, hz2.2]
          simp only [absEntriesShrFracSum_cons, absEntriesSymBShrFracSum_cons]
          have hpb_1 := hgb_pre.2.1; have hpb_2 := hgb_post.2.1
          have hpb_spl : ∀ (Γ₀ : SymBValEnv) (xs : List AbsProjEntry) (m : AbsProjEntry) (ys : List AbsProjEntry),
              absProjBorrowsShrFracSum sc.env.krate Γ₀ L' ℓ_p (xs ++ m :: ys) =
                absProjBorrowsShrFracSum sc.env.krate Γ₀ L' ℓ_p xs +
                absProjBorrowsShrFracSum sc.env.krate Γ₀ L' ℓ_p [m] +
                absProjBorrowsShrFracSum sc.env.krate Γ₀ L' ℓ_p ys := fun Γ₀ xs m ys => by
            simp only [absProjBorrowsShrFracSum, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Rat.add_zero]
          rw [hpb_spl Γ_symB', hpb_spl wit.Γ_symB, hpb_zero.1, hpb_zero.2, hpb_1, hpb_2,
            (hhd_shr fs[idx]).1, (hhd_shr fs[idx]).2, hgb_pre.1, hgb_pre.2.2, hgb_post.1, hgb_post.2.2]
          simp only [Rat.add_assoc]; ac_rfl
        have hrem_s : ((Ω.abs.removeAbs A₀.id).map fun B => absEntriesShrFracSum o L' (stepE B.entries) (F_abs' B.id) ℓ_p +
              absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p (stepE B.entries) +
              absEntriesSymBShrFracSum o Γ_symB' L' (stepE B.entries) (F_abs' B.id) ℓ_p).sum =
            ((Ω.abs.removeAbs A₀.id).map fun B => absEntriesShrFracSum o L' B.entries (wit.F_abs B.id) ℓ_p +
              absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p B.entries +
              absEntriesSymBShrFracSum o wit.Γ_symB L' B.entries (wit.F_abs B.id) ℓ_p).sum :=
          os_rat_sum_eq _ _ _ fun B hB => by
            have hmB : B ∈ Ω.abs := hpΩ.symm.subset (.tail _ hB)
            have hfb : F_abs' B.id = expandProjEntriesF pred rep B.entries (wit.F_abs B.id) := by dsimp only [F_abs']; rw [hfa_rem B hB]
            have hgb : ∀ e ∈ B.entries, ∀ s, ovsAbsEntryContainsSymB e s = true → Γ_symB'.get? s = wit.Γ_symB.get? s := fun e he s hs =>
              (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨B, hmB, e, he, hs⟩)))).2
            have heq := habs_entry_eq B.entries (wit.F_abs B.id) (hF_len B hmB) hgb
            rw [hfb, heq.1, heq.2.1, heq.2.2]
        rw [inshr_rat_perm_sum_eq ((hpΩ₁.map fun A => { A with entries := stepE A.entries }).map _), inshr_rat_perm_sum_eq (hpΩ.map _)]
        simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, hupd_abs] at hhead_s hrem_s ⊢
        rw [hhead_s, hrem_s]
      have habs_s : (Ω'.abs.map fun A => absEntriesShrFracSum o L' A.entries (F_abs' A.id) ℓ_p +
            absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p A.entries +
            absEntriesSymBShrFracSum o Γ_symB' L' A.entries (F_abs' A.id) ℓ_p).sum =
          (Ω.abs.map fun A => absEntriesShrFracSum o L' A.entries (wit.F_abs A.id) ℓ_p +
            absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p A.entries +
            absEntriesSymBShrFracSum o wit.Γ_symB L' A.entries (wit.F_abs A.id) ℓ_p).sum := by
        cases t with
        | symHole _ =>
          have hΩ₁_abs : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hupd
          have hnd₁ : (Ω₁.abs.map RegionAbs.id).Nodup := hΩ₁_abs ▸ hwf.allUniqueAbs
          rw [List.map_map]; refine os_rat_sum_eq _ _ _ fun B hB => ?_
          have hB' : B ∈ Ω.abs := hΩ₁_abs ▸ hB
          have hfb : F_abs' B.id = expandProjEntriesF pred rep B.entries (wit.F_abs B.id) := by dsimp only [F_abs']; rw [abs_find_of_mem_nodup hnd₁ hB]
          have hgb : ∀ e ∈ B.entries, ∀ s, ovsAbsEntryContainsSymB e s = true → Γ_symB'.get? s = wit.Γ_symB.get? s := fun e he s hs =>
            (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨B, hB', e, he, hs⟩)))).2
          have heq := habs_entry_eq B.entries (wit.F_abs B.id) (hF_len B hB') hgb
          dsimp only [Function.comp_def]; rw [hfb, heq.1, heq.2.1, heq.2.2]
        | absHole aid idx C =>
          rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
            ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩
          · have hid := findAbs?_id hfa; subst hid
            refine habs_entry_set_s A₀ hfa idx C_in (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀ (hF_len A₀ (List.mem_of_find?_eq_some hfa))
              (by cases hp : pred (.borrowMut ℓ (C_in.plug w)) with | false => rfl | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno)
              rfl (fun f_idx => ?_) ⟨by simp [absProjBorrowsShrFracSum], by simp [absProjBorrowsShrFracSum]⟩
            cases f_idx with | none | parked | shr _ => cases C_in.plug w <;> cases C_in.plug v_old <;> exact ⟨rfl, rfl⟩
            | sub F₀ =>
              have hno1 : ∀ τ, C_in.plug w ≠ .ignored τ := fun τ h => by cases C_in with | hole => exact hw_nig τ h | _ => simp [SymValCtx.plug] at h
              have hno2 : ∀ τ, C_in.plug v_old ≠ .ignored τ := fun τ h => by cases C_in with | hole => rcases hleaf' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h | _ => simp [SymValCtx.plug] at h
              have hpr_in : ∀ s ∈ symBsInCtx C_in, Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hs =>
                (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, _, List.mem_of_getElem? he₀,
                  by simp only [ovsAbsEntryContainsSymB]; rw [← SymVal.containsSymB_iff_mem_symBsInVal]; exact mem_symBsInVal_plug C_in v_old s (.inl hs)⟩)))).2
              have hpl := valFracSums_plug_congr_any o wit.Γ_symB Γ_symB' L' ℓ_p (fun F₁ => (h0o o L' ℓ_p).2 F₁) (h0w o L' ℓ_p) (hsb_w o L' ℓ_p) C_in F₀ hpr_in
              cases hw_c : C_in.plug w with | ignored τ => exact absurd hw_c (hno1 τ) | _ =>
                cases ho_c : C_in.plug v_old with | ignored τ => exact absurd ho_c (hno2 τ) | _ =>
                  refine ⟨?_, ?_⟩
                  · dsimp only [absEntryShrFracVal]; rw [← hw_c, ← ho_c, hpl.1]
                  · dsimp only [absEntrySymBShrFracVal]; rw [← hw_c, ← ho_c, hpl.2.2]
          · have hid := findAbs?_id hfa; subst hid
            refine habs_entry_set_s A₀ hfa idx C_in (.loanShr ℓ (C_in.plug v_old)) (.loanShr ℓ (C_in.plug w)) he₀ (hF_len A₀ (List.mem_of_find?_eq_some hfa))
              (by cases hp : pred (.loanShr ℓ (C_in.plug w)) with | false => rfl | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno)
              rfl (fun f_idx => ?_) ⟨by simp [absProjBorrowsShrFracSum], by simp [absProjBorrowsShrFracSum]⟩
            cases f_idx with | none | parked | shr _ => exact ⟨rfl, rfl⟩
            | sub F₀ =>
              have hpr_in : ∀ s ∈ symBsInCtx C_in, Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hs =>
                (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, _, List.mem_of_getElem? he₀,
                  by simp only [ovsAbsEntryContainsSymB]; rw [← SymVal.containsSymB_iff_mem_symBsInVal]; exact mem_symBsInVal_plug C_in v_old s (.inl hs)⟩)))).2
              have hpl := valFracSums_plug_congr_any o wit.Γ_symB Γ_symB' L' ℓ_p (fun F₁ => (h0o o L' ℓ_p).2 F₁) (h0w o L' ℓ_p) (hsb_w o L' ℓ_p) C_in F₀ hpr_in
              dsimp only [absEntryShrFracVal, absEntrySymBShrFracVal]; split
              · exact ⟨rfl, rfl⟩
              · exact ⟨hpl.1, hpl.2.2⟩
      have hcomp_s : complSymsShrFracSum sc.env.krate Γ_symB' L' ℓ_p wit.complSyms = complSymsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p wit.complSyms := by
        unfold complSymsShrFracSum; refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
        rw [(hpres_ns s fun hm => (hnot_comp s hm).1 hs).2]
      unfold stateShrFracSumPhys; rw [hloc_s, han_s, habs_s, hcomp_s]
    have hres_eq : ∀ o L' ℓ_p, stateResOnlyFracSum o Ω' L' wit.F_loc wit.F_anon F_abs' ℓ_p =
        stateResOnlyFracSum o Ω L' wit.F_loc wit.F_anon wit.F_abs ℓ_p := fun o L' ℓ_p => by
      have hloc_r : (Ω'.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valResFracSum o L' (wit.F_loc p.1) ℓ_p v).sum =
          (Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valResFracSum o L' (wit.F_loc p.1) ℓ_p v).sum := by
        cases t with
        | absHole aid idx C =>
          have hl_eq : Ω'.locals = Ω.locals := by
            rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
              ⟨_, _, _, _, rfl, _, rfl⟩ | ⟨_, _, _, _, rfl, _, rfl⟩ <;> rfl
          rw [hl_eq]
        | symHole _ => rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨_, _, _, rfl, _, _, rfl⟩
          · have hperm := osf_extTreeMap_insert_some_perm Ω.locals (.live (C₂.plug w)) hx; have hp_old := osf_extTreeMap_erase_cons_perm Ω.locals hx
            rw [inshr_rat_perm_sum_eq (hperm.map _), inshr_rat_perm_sum_eq (hp_old.map _)]; simp only [List.map_cons, List.sum_cons]
            have hplug := valFracSums_plug_congr_any o wit.Γ_symB Γ_symB' L' ℓ_p (fun F₀ => (h0o o L' ℓ_p).2 F₀) (h0w o L' ℓ_p) (hsb_w o L' ℓ_p) C₂ (wit.F_loc x₂) fun s hs =>
              (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x₂, v₀, hx, by rw [← hrt, mem_symBsInVal_iff]; exact mem_symBsInVal_plug C₂ v_old s (.inl hs)⟩))).2
            rw [hrt, hplug.2.1]
          · rfl
      have han_r : (Ω'.anons.toList.map fun p => valResFracSum o L' (wit.F_anon p.1) ℓ_p p.2).sum =
          (Ω.anons.toList.map fun p => valResFracSum o L' (wit.F_anon p.1) ℓ_p p.2).sum := by
        cases t with
        | absHole aid idx C =>
          have ha_eq : Ω'.anons = Ω.anons := by
            rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
              ⟨_, _, _, _, rfl, _, rfl⟩ | ⟨_, _, _, _, rfl, _, rfl⟩ <;> rfl
          rw [ha_eq]
        | symHole _ => rcases symHole_write?_cases hread hupd with ⟨_, _, _, rfl, _, _, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
          · rfl
          · have hperm := osf_extTreeMap_insert_some_perm Ω.anons (C₂.plug w) hu; have hp_old := osf_extTreeMap_erase_cons_perm Ω.anons hu
            rw [inshr_rat_perm_sum_eq (hperm.map _), inshr_rat_perm_sum_eq (hp_old.map _)]; simp only [List.map_cons, List.sum_cons]
            have hplug := valFracSums_plug_congr_any o wit.Γ_symB Γ_symB' L' ℓ_p (fun F₀ => (h0o o L' ℓ_p).2 F₀) (h0w o L' ℓ_p) (hsb_w o L' ℓ_p) C₂ (wit.F_anon u₂) fun s hs =>
              (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u₂, v₀, hu, by rw [← hrt, mem_symBsInVal_iff]; exact mem_symBsInVal_plug C₂ v_old s (.inl hs)⟩)))).2
            rw [hrt, hplug.2.1]
      have habs_step : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac), es.length = fs.length →
          absEntriesResFracSum o L' (stepE es) (expandProjEntriesF pred rep es fs) ℓ_p = absEntriesResFracSum o L' es fs ℓ_p := by
        intro es fs hlen; induction es generalizing fs with
        | nil => cases fs with | nil => rfl | cons _ _ => cases hlen
        | cons e es ih => cases fs with | nil => cases hlen | cons f fs =>
          have htl := ih fs (Nat.succ.inj hlen); simp only [stepE, List.flatMap_cons, expandProjEntriesF]
          cases hp : pred e with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, absEntriesResFracSum_cons, htl]
          | true =>
            simp only [↓reduceIte]; obtain ⟨σ, τ, rs, rfl⟩ := hpred e hp
            have hzero1 : absEntriesResFracSum o L' (rep (.projLoans σ τ rs)) ((rep (.projLoans σ τ rs)).map fun _ => AbsEntryFrac.none) ℓ_p = 0 := by
              suffices hs : ∀ xs, absEntriesResFracSum o L' xs (xs.map fun _ => AbsEntryFrac.none) ℓ_p = 0 from hs _
              intro xs; induction xs with | nil => rfl | cons x xs ihx => simp only [List.map_cons, absEntriesResFracSum_cons, ihx]; cases x <;> rfl
            have hlen_r : (rep (.projLoans σ τ rs)).length = ((rep (.projLoans σ τ rs)).map fun _ => AbsEntryFrac.none).length := by simp
            rw [absEntriesResFracSum, List.zip_append hlen_r, List.map_append, List.sum_append]
            change absEntriesResFracSum o L' (rep (.projLoans σ τ rs)) _ ℓ_p + absEntriesResFracSum o L' (stepE es) (expandProjEntriesF pred rep es fs) ℓ_p = _
            rw [hzero1, Rat.zero_add, htl, absEntriesResFracSum_cons]; cases f <;> simp [absEntryResFracVal, Rat.zero_add]
      have habs_r : (Ω'.abs.map fun A => absEntriesResFracSum o L' A.entries (F_abs' A.id) ℓ_p).sum =
          (Ω.abs.map fun A => absEntriesResFracSum o L' A.entries (wit.F_abs A.id) ℓ_p).sum := by
        cases t with
        | symHole _ =>
          have hΩ₁_abs : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hupd
          have hnd₁ : (Ω₁.abs.map RegionAbs.id).Nodup := hΩ₁_abs ▸ hwf.allUniqueAbs
          rw [List.map_map]; refine os_rat_sum_eq _ _ _ fun B hB => ?_
          have hB' : B ∈ Ω.abs := hΩ₁_abs ▸ hB
          have hfb : F_abs' B.id = expandProjEntriesF pred rep B.entries (wit.F_abs B.id) := by dsimp only [F_abs']; rw [abs_find_of_mem_nodup hnd₁ hB]
          dsimp only [Function.comp_def]; rw [hfb, habs_step B.entries (wit.F_abs B.id) (hF_len B hB')]
        | absHole aid idx C =>
          have habs_set_r : ∀ (A₀ : RegionAbs) (hfa : Ω.findAbs? aid = some A₀) (C_in : SymValCtx)
              (e_old_idx e_new_idx : AbsProjEntry) (he₀ : A₀.entries[idx]? = some e_old_idx)
              (hupd_abs : Ω₁ = Ω.updateAbsEntries aid (A₀.entries.set idx e_new_idx))
              (hhd_e : ∀ f_idx, absEntryResFracVal o L' ℓ_p e_new_idx f_idx = absEntryResFracVal o L' ℓ_p e_old_idx f_idx),
              (Ω'.abs.map fun A => absEntriesResFracSum o L' A.entries (F_abs' A.id) ℓ_p).sum =
                (Ω.abs.map fun A => absEntriesResFracSum o L' A.entries (wit.F_abs A.id) ℓ_p).sum := by
            intro A₀ hfa C_in e_old_idx e_new_idx he₀ hupd_abs hhd_e
            have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx e_new_idx) hfa (huniq aid rfl)
            have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
            have hfa_upd : Ω₁.findAbs? aid = some { A₀ with entries := A₀.entries.set idx e_new_idx } := by
              rw [findAbs?_id hfa]; exact hupd_abs ▸ abs_find_of_mem_nodup (by rw [← hupd_abs]; exact hnd₁_abs) (hpΩ₁.symm.subset (.head _))
            have hfa_rem : ∀ B ∈ Ω.abs.removeAbs aid, Ω₁.findAbs? B.id = some B := fun B hB =>
              hupd_abs ▸ abs_find_of_mem_nodup (by rw [← hupd_abs]; exact hnd₁_abs) (hpΩ₁.symm.subset (.tail _ hB))
            have hA₀_len := hF_len A₀ (List.mem_of_find?_eq_some hfa)
            have hf_aid : F_abs' aid = expandProjEntriesF pred rep (A₀.entries.set idx e_new_idx) (wit.F_abs A₀.id) := by
              dsimp only [F_abs']; rw [hfa_upd, findAbs?_id hfa]
            have hhead_r : absEntriesResFracSum o L' (stepE (A₀.entries.set idx e_new_idx)) (F_abs' A₀.id) ℓ_p =
                absEntriesResFracSum o L' A₀.entries (wit.F_abs A₀.id) ℓ_p := by
              rw [findAbs?_id hfa, hf_aid, habs_step _ _ (by simp [hA₀_len])]
              obtain ⟨k_lt, _⟩ := List.getElem?_eq_some_iff.mp he₀
              have hF_idx : idx < (wit.F_abs A₀.id).length := by omega
              generalize wit.F_abs A₀.id = fs at hA₀_len hF_idx hhd_e
              obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx e_old_idx e_new_idx he₀
              have hF_split := (List.take_append_getElem fs hF_idx).symm
              have hlt1 : (A₀.entries.take idx).length = (fs.take idx).length := by simp; omega
              rw [hset_eq]; conv_rhs => rw [hA_eq]
              rw [hF_split]; simp only [absEntriesResFracSum, List.zip_append hlt1, List.zip_cons_cons, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
              rw [hhd_e fs[idx]]
            have hrem_r : ((Ω.abs.removeAbs aid).map fun B => absEntriesResFracSum o L' (stepE B.entries) (F_abs' B.id) ℓ_p).sum =
                ((Ω.abs.removeAbs aid).map fun B => absEntriesResFracSum o L' B.entries (wit.F_abs B.id) ℓ_p).sum :=
              os_rat_sum_eq _ _ _ fun B hB => by
                have hmB : B ∈ Ω.abs := hpΩ.symm.subset (.tail _ hB)
                have hfb : F_abs' B.id = expandProjEntriesF pred rep B.entries (wit.F_abs B.id) := by dsimp only [F_abs']; rw [hfa_rem B hB]
                rw [hfb, habs_step B.entries (wit.F_abs B.id) (hF_len B hmB)]
            rw [inshr_rat_perm_sum_eq ((hpΩ₁.map fun A => { A with entries := stepE A.entries }).map _), inshr_rat_perm_sum_eq (hpΩ.map _)]
            simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, findAbs?_id hfa, hupd_abs] at hhead_r hrem_r ⊢
            rw [hhead_r, hrem_r]
          rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
            ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩
          · refine habs_set_r A₀ hfa C_in (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀ rfl fun f_idx => ?_
            cases f_idx with | none | parked | shr _ => cases C_in.plug w <;> cases C_in.plug v_old <;> rfl
            | sub F₀ =>
              have hno1 : ∀ τ, C_in.plug w ≠ .ignored τ := fun τ h => by cases C_in with | hole => exact hw_nig τ h | _ => simp [SymValCtx.plug] at h
              have hno2 : ∀ τ, C_in.plug v_old ≠ .ignored τ := fun τ h => by cases C_in with | hole => rcases hleaf' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h | _ => simp [SymValCtx.plug] at h
              have hpr_in : ∀ s ∈ symBsInCtx C_in, Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hs =>
                (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, _, List.mem_of_getElem? he₀,
                  by simp only [ovsAbsEntryContainsSymB]; rw [← SymVal.containsSymB_iff_mem_symBsInVal]; exact mem_symBsInVal_plug C_in v_old s (.inl hs)⟩)))).2
              have hpl := valFracSums_plug_congr_any o wit.Γ_symB Γ_symB' L' ℓ_p (fun F₁ => (h0o o L' ℓ_p).2 F₁) (h0w o L' ℓ_p) (hsb_w o L' ℓ_p) C_in F₀ hpr_in
              cases hw_c : C_in.plug w with | ignored τ => exact absurd hw_c (hno1 τ) | _ =>
                cases ho_c : C_in.plug v_old with | ignored τ => exact absurd ho_c (hno2 τ) | _ =>
                  dsimp only [absEntryResFracVal]; rw [← hw_c, ← ho_c, hpl.2.1]
          · refine habs_set_r A₀ hfa C_in (.loanShr ℓ (C_in.plug v_old)) (.loanShr ℓ (C_in.plug w)) he₀ rfl fun f_idx => ?_
            cases f_idx with | none | parked | shr _ => rfl
            | sub F₀ =>
              have hpr_in : ∀ s ∈ symBsInCtx C_in, Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hs =>
                (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, _, List.mem_of_getElem? he₀,
                  by simp only [ovsAbsEntryContainsSymB]; rw [← SymVal.containsSymB_iff_mem_symBsInVal]; exact mem_symBsInVal_plug C_in v_old s (.inl hs)⟩)))).2
              have hpl := valFracSums_plug_congr_any o wit.Γ_symB Γ_symB' L' ℓ_p (fun F₁ => (h0o o L' ℓ_p).2 F₁) (h0w o L' ℓ_p) (hsb_w o L' ℓ_p) C_in F₀ hpr_in
              dsimp only [absEntryResFracVal]; split
              · rfl
              · exact hpl.2.1
      unfold stateResOnlyFracSum; rw [hloc_r, han_r, habs_r]
    have hbor_bwd : ∀ ℓ, SymStateContainsBorrowShr Ω ℓ → SymStateContainsBorrowShr Ω' ℓ := fun ℓ ⟨h_b⟩ => ⟨by
      have hpl := val_plug_inv_props hnl_o hw_nl hnbsr_o hw_nbsr hnbm_o hw_nbm
      rcases h_b with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩ | ⟨A, hA, e, he, hs⟩
      · cases t with
        | absHole aid idx C =>
          have hl_eq : Ω'.locals = Ω.locals := by
            rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
              ⟨_, _, _, _, rfl, _, rfl⟩ | ⟨_, _, _, _, rfl, _, rfl⟩ <;> rfl
          exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hl_eq] using hx, hs⟩
        | symHole _ => rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx₂, hrt₂, rfl⟩ | ⟨_, _, _, rfl, _, _, rfl⟩
          · by_cases hxy : x = x₂
            · subst hxy; rw [hx₂] at hx; cases hx
              exact Or.inl ⟨x, C₂.plug w, by simp [Ω', SymState.getLocal?_setLocal_self], ((hpl C₂).2.2.2.2.2.2.1 ℓ).mpr (by simpa [hrt₂] using hs)⟩
            · exact Or.inl ⟨x, v, by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx, hs⟩
          · exact Or.inl ⟨x, v, hx, hs⟩
      · cases t with
        | absHole aid idx C =>
          have ha_eq : Ω'.anons = Ω.anons := by
            rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
              ⟨_, _, _, _, rfl, _, rfl⟩ | ⟨_, _, _, _, rfl, _, rfl⟩ <;> rfl
          exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, ha_eq] using hu, hs⟩)
        | symHole _ => rcases symHole_write?_cases hread hupd with ⟨_, _, _, rfl, _, _, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu₂, hrt₂, rfl⟩
          · exact Or.inr (Or.inl ⟨u, v, hu, hs⟩)
          · by_cases huv : u = u₂
            · subst huv; rw [hu₂] at hu; cases hu
              exact Or.inr (Or.inl ⟨u, C₂.plug w, by simp [Ω', SymState.getAnon?_setAnon_self], ((hpl C₂).2.2.2.2.2.2.1 ℓ).mpr (by simpa [hrt₂] using hs)⟩)
            · exact Or.inr (Or.inl ⟨u, v, by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu, hs⟩)
      · obtain ⟨A', hA', hid, hce, _⟩ : ∃ A' ∈ Ω'.abs, A'.id = A.id ∧ A'.canEnd = A.canEnd ∧ ∀ e₀ ∈ A.entries, (e₀ ∈ A'.entries) ∨ ∃ aid idx ℓ_b C_in, True := by
          cases t with
          | symHole _ => exact ⟨_, List.mem_map.mpr ⟨A, by rw [SymHole.write?_abs_eq hupd]; exact hA, rfl⟩, rfl, rfl, fun e₀ he₀ => Or.inl (List.mem_flatMap.mpr ⟨e₀, he₀, by cases hp : pred e₀ with | false => simp [hp] | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno⟩)⟩
          | absHole aid idx C =>
            rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
              ⟨A_t, ℓ_b, C_in, hfa, rfl, _, rfl⟩ | ⟨A_t, ℓ_b, C_in, hfa, rfl, _, rfl⟩
            all_goals
              have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid rfl)
              have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
              by_cases hid : A.id = aid
              · have hAeq : A = A_t := hwf.partialWF.abs_eq_of_findAbs? hfa hA hid; subst hAeq
                exact ⟨_, List.mem_map.mpr ⟨_, hpΩ₁.symm.subset (.head _), rfl⟩, rfl, rfl, fun _ _ => Or.inr ⟨aid, idx, ℓ_b, C_in, trivial⟩⟩
              · have hrem := (List.mem_cons.mp (hpΩ.subset hA)).resolve_left fun h => hid (h ▸ (findAbs?_id hfa).symm)
                exact ⟨_, List.mem_map.mpr ⟨_, hpΩ₁.symm.subset (.tail _ hrem), rfl⟩, rfl, rfl, fun _ _ => Or.inr ⟨aid, idx, ℓ_b, C_in, trivial⟩⟩
        have hstep_b : ∀ e₀ ∈ A.entries, (∃ e' ∈ A'.entries, match e₀, e' with | .borrowShr ℓ₀ _, .borrowShr ℓ' _ => ℓ₀ = ℓ' | .borrowMut _ v₀, .borrowMut _ v' => symValContainsBorrowShrLeaf ℓ v₀ → symValContainsBorrowShrLeaf ℓ v' | .loanShr _ sn₀, .loanShr _ sn' => symValContainsBorrowShrLeaf ℓ sn₀ → symValContainsBorrowShrLeaf ℓ sn' | _, _ => False) := by
          intro e₀ he₀
          cases t with
          | symHole _ =>
            obtain ⟨A₁, hA₁, hid₁, _, _⟩ := by exact ⟨A, hA, rfl, rfl, trivial⟩
            have hAm : { A with entries := stepE A.entries } ∈ Ω'.abs := List.mem_map.mpr ⟨A, by rw [SymHole.write?_abs_eq hupd]; exact hA, rfl⟩
            have hA'eq : A' = { A with entries := stepE A.entries } := hwf'.partialWF.abs_eq_of_findAbs? (abs_find_of_mem_nodup hwf'.allUniqueAbs hA') hAm hid.symm
            subst hA'eq
            have hm' : e₀ ∈ stepE A.entries := List.mem_flatMap.mpr ⟨e₀, he₀, by cases hp : pred e₀ with | false => simp [hp] | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; subst hno; cases hs⟩
            exact ⟨e₀, hm', by cases e₀ <;> simp [AbsProjEntry.containsBorrowShr] at hs ⊢; exact rfl; exact id; exact id⟩
          | absHole aid idx C =>
            rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
              ⟨A_t, ℓ_b, C_in, hfa, rfl, he_t, rfl⟩ | ⟨A_t, ℓ_b, C_in, hfa, rfl, he_t, rfl⟩
            · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
              have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
              by_cases hid₀ : A.id = aid
              · have hAeq : A = A_t := hwf.partialWF.abs_eq_of_findAbs? hfa hA hid₀; subst hAeq
                let A₁ := { A_t with entries := A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w)) }
                have hAm : { A₁ with entries := stepE A₁.entries } ∈ Ω'.abs := List.mem_map.mpr ⟨A₁, hpΩ₁.symm.subset (.head _), rfl⟩
                have hA'eq : A' = { A₁ with entries := stepE A₁.entries } := hwf'.partialWF.abs_eq_of_findAbs? (abs_find_of_mem_nodup hwf'.allUniqueAbs hA') hAm hid.symm
                subst hA'eq; obtain ⟨k, hkt, hgk⟩ := List.mem_iff_getElem?.mp he₀
                by_cases hkx : k = idx
                · subst hkx; rw [he_t] at hgk; injection hgk with rfl
                  have hm₁ : .borrowMut ℓ_b (C_in.plug w) ∈ A₁.entries := List.mem_of_getElem? (List.getElem?_set_self hkt)
                  have hm' : .borrowMut ℓ_b (C_in.plug w) ∈ stepE A₁.entries := List.mem_flatMap.mpr ⟨.borrowMut ℓ_b (C_in.plug w), hm₁, by cases hp : pred (.borrowMut ℓ_b (C_in.plug w)) with | false => simp [hp] | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno⟩
                  exact ⟨.borrowMut ℓ_b (C_in.plug w), hm', ((hpl C_in).2.2.2.2.2.2.1 ℓ).mpr⟩
                · have hm₁ : e₀ ∈ A₁.entries := List.mem_of_getElem? (by simp only [A₁]; rw [List.getElem?_set_ne _ _ (Ne.symm hkx)]; exact hgk)
                  have hm' : e₀ ∈ stepE A₁.entries := List.mem_flatMap.mpr ⟨e₀, hm₁, by cases hp : pred e₀ with | false => simp [hp] | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; subst hno; cases hs⟩
                  exact ⟨e₀, hm', by cases e₀ <;> simp [AbsProjEntry.containsBorrowShr] at hs ⊢; exact rfl; exact id; exact id⟩
              · have hrem := (List.mem_cons.mp (hpΩ.subset hA)).resolve_left fun h => hid₀ (h ▸ (findAbs?_id hfa).symm)
                have hAm : { A with entries := stepE A.entries } ∈ Ω'.abs := List.mem_map.mpr ⟨A, hpΩ₁.symm.subset (.tail _ hrem), rfl⟩
                have hA'eq : A' = { A with entries := stepE A.entries } := hwf'.partialWF.abs_eq_of_findAbs? (abs_find_of_mem_nodup hwf'.allUniqueAbs hA') hAm hid.symm
                subst hA'eq
                have hm' : e₀ ∈ stepE A.entries := List.mem_flatMap.mpr ⟨e₀, he₀, by cases hp : pred e₀ with | false => simp [hp] | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; subst hno; cases hs⟩
                exact ⟨e₀, hm', by cases e₀ <;> simp [AbsProjEntry.containsBorrowShr] at hs ⊢; exact rfl; exact id; exact id⟩
            · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.loanShr ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
              have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
              by_cases hid₀ : A.id = aid
              · have hAeq : A = A_t := hwf.partialWF.abs_eq_of_findAbs? hfa hA hid₀; subst hAeq
                let A₁ := { A_t with entries := A_t.entries.set idx (.loanShr ℓ_b (C_in.plug w)) }
                have hAm : { A₁ with entries := stepE A₁.entries } ∈ Ω'.abs := List.mem_map.mpr ⟨A₁, hpΩ₁.symm.subset (.head _), rfl⟩
                have hA'eq : A' = { A₁ with entries := stepE A₁.entries } := hwf'.partialWF.abs_eq_of_findAbs? (abs_find_of_mem_nodup hwf'.allUniqueAbs hA') hAm hid.symm
                subst hA'eq; obtain ⟨k, hkt, hgk⟩ := List.mem_iff_getElem?.mp he₀
                by_cases hkx : k = idx
                · subst hkx; rw [he_t] at hgk; injection hgk with rfl
                  have hm₁ : .loanShr ℓ_b (C_in.plug w) ∈ A₁.entries := List.mem_of_getElem? (List.getElem?_set_self hkt)
                  have hm' : .loanShr ℓ_b (C_in.plug w) ∈ stepE A₁.entries := List.mem_flatMap.mpr ⟨.loanShr ℓ_b (C_in.plug w), hm₁, by cases hp : pred (.loanShr ℓ_b (C_in.plug w)) with | false => simp [hp] | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno⟩
                  exact ⟨.loanShr ℓ_b (C_in.plug w), hm', ((hpl C_in).2.2.2.2.2.2.1 ℓ).mpr⟩
                · have hm₁ : e₀ ∈ A₁.entries := List.mem_of_getElem? (by simp only [A₁]; rw [List.getElem?_set_ne _ _ (Ne.symm hkx)]; exact hgk)
                  have hm' : e₀ ∈ stepE A₁.entries := List.mem_flatMap.mpr ⟨e₀, hm₁, by cases hp : pred e₀ with | false => simp [hp] | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; subst hno; cases hs⟩
                  exact ⟨e₀, hm', by cases e₀ <;> simp [AbsProjEntry.containsBorrowShr] at hs ⊢; exact rfl; exact id; exact id⟩
              · have hrem := (List.mem_cons.mp (hpΩ.subset hA)).resolve_left fun h => hid₀ (h ▸ (findAbs?_id hfa).symm)
                have hAm : { A with entries := stepE A.entries } ∈ Ω'.abs := List.mem_map.mpr ⟨A, hpΩ₁.symm.subset (.tail _ hrem), rfl⟩
                have hA'eq : A' = { A with entries := stepE A.entries } := hwf'.partialWF.abs_eq_of_findAbs? (abs_find_of_mem_nodup hwf'.allUniqueAbs hA') hAm hid.symm
                subst hA'eq
                have hm' : e₀ ∈ stepE A.entries := List.mem_flatMap.mpr ⟨e₀, he₀, by cases hp : pred e₀ with | false => simp [hp] | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; subst hno; cases hs⟩
                exact ⟨e₀, hm', by cases e₀ <;> simp [AbsProjEntry.containsBorrowShr] at hs ⊢; exact rfl; exact id; exact id⟩
        obtain ⟨e', he', hm_e⟩ := hstep_b e he
        cases e <;> cases e' <;> simp [AbsProjEntry.containsBorrowShr] at hs hm_e ⊢ <;> first | exact Or.inr (Or.inr ⟨A', hA', _, he', hm_e ▸ hs⟩) | exact Or.inr (Or.inr ⟨A', hA', _, he', hm_e hs⟩)⟩
    have hsh_rw : ∀ ℓ_r ℓ_p, RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms →
        RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω' Γ_symB' wit.L wit.F_loc wit.F_anon F_abs' ℓ_r ℓ_p wit.complSyms := fun ℓ_r ℓ_p ⟨hsb, hal⟩ => by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨fun ℓ_v hne hL => ?_, fun ℓ_v hne hL => ?_⟩⟩
      · intro x v' hx'
        rcases hslot_map_all.1 x v' hx' with ⟨v, hx, rfl | ⟨C, rfl, rfl⟩⟩
        · rcases hsb.1 x v hx with h0 | hbor
          · left; rw [valSymBShrFracSum_congr_symB wit.S.ownsSnapFn wit.L ℓ_p v fun s hs => (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB v hs⟩))).2]; exact h0
          · exact Or.inr (hbor_bwd ℓ_r hbor)
        · rcases hsb.1 x (C.plug v_old) hx with h0 | hbor
          · left; have hpl := valFracSums_plug_congr_any wit.S.ownsSnapFn wit.Γ_symB Γ_symB' wit.L ℓ_p
              (fun F₀ => (h0o wit.S.ownsSnapFn wit.L ℓ_p).2 F₀) (h0w wit.S.ownsSnapFn wit.L ℓ_p) (hsb_w wit.S.ownsSnapFn wit.L ℓ_p) C (wit.F_loc x) fun s hs =>
                (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, C.plug v_old, hx, by rw [mem_symBsInVal_iff]; exact mem_symBsInVal_plug C v_old s (.inl hs)⟩))).2
            rw [hpl.2.2, h0]
          · exact Or.inr (hbor_bwd ℓ_r hbor)
      · intro u v' hu'
        rcases hslot_map_all.2 u v' hu' with ⟨v, hu, rfl | ⟨C, rfl, rfl⟩⟩
        · rcases hsb.2.1 u v hu with h0 | hbor
          · left; rw [valSymBShrFracSum_congr_symB wit.S.ownsSnapFn wit.L ℓ_p v fun s hs => (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB v hs⟩)))).2]; exact h0
          · exact Or.inr (hbor_bwd ℓ_r hbor)
        · rcases hsb.2.1 u (C.plug v_old) hu with h0 | hbor
          · left; have hpl := valFracSums_plug_congr_any wit.S.ownsSnapFn wit.Γ_symB Γ_symB' wit.L ℓ_p
              (fun F₀ => (h0o wit.S.ownsSnapFn wit.L ℓ_p).2 F₀) (h0w wit.S.ownsSnapFn wit.L ℓ_p) (hsb_w wit.S.ownsSnapFn wit.L ℓ_p) C (wit.F_anon u) fun s hs =>
                (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, C.plug v_old, hu, by rw [mem_symBsInVal_iff]; exact mem_symBsInVal_plug C v_old s (.inl hs)⟩)))).2
            rw [hpl.2.2, h0]
          · exact Or.inr (hbor_bwd ℓ_r hbor)
      · intro A₁ hA₁
        obtain ⟨A₀, hA₀, hid, _, _, _, _⟩ := hmem_back A₁ hA₁
        rcases hsb.2.2.1 A₀ hA₀ with hpb0 | hbor
        · left
          have hpb0 := Rat.add_eq_zero_iff_of_nonneg (absProjBorrowsShrFracSum_nonneg sc.env.krate wit.Γ_symB wit.L ℓ_p A₀.entries)
            (absEntriesSymBShrFracSum_nonneg wit.S.ownsSnapFn wit.Γ_symB wit.L A₀.entries (wit.F_abs A₀.id) ℓ_p) |>.mp hpb0
          have hpb' : absProjBorrowsShrFracSum sc.env.krate Γ_symB' wit.L ℓ_p A₁.entries = 0 := by
            unfold absProjBorrowsShrFracSum; refine os_rat_sum_eq_zero _ _ fun x hx => ?_
            obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
            rcases hmem_back A₁ hA₁ with ⟨A₀', _, hid', _, _, _, heb'⟩
            have hAeq : A₀' = A₀ := hwf.partialWF.abs_eq_of_findAbs? (abs_find_of_mem_nodup hwf.allUniqueAbs hA₀) (by assumption) (hid'.symm.trans hid)
            subst hAeq
            rcases heb' e' he' with hm | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
            · cases e' with
              | projBorrows s _ _ =>
                have hle := os_mem_le_rat_sum A₀.entries _ (.projBorrows s _ _) (fun _ _ => absProjBorrowShrFracVal_nonneg ..) hm
                have hnn := absProjBorrowShrFracVal_nonneg sc.env.krate wit.Γ_symB wit.L ℓ_p (.projBorrows s _ _)
                rw [hid, (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, hA₀, _, hm, by simp [ovsAbsEntryContainsSymB]⟩)))).2]
                dsimp only [absProjBorrowsShrFracSum] at hpb0; have _ := hle; have _ := hnn; have _ := hpb0.1; grind
              | _ => rfl
            · rfl
            · rfl
            · rfl
          have hes' : absEntriesSymBShrFracSum wit.S.ownsSnapFn Γ_symB' wit.L A₁.entries (F_abs' A₁.id) ℓ_p = 0 := by
            obtain ⟨A₁_raw, hA₁_raw, rfl⟩ := List.mem_map.mp hA₁
            have hA₁_len : A₁_raw.entries.length = (wit.F_abs A₁_raw.id).length := by
              cases t with
              | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA₁_raw; exact hF_len A₁_raw hA₁_raw
              | absHole aid idx C =>
                rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
                  ⟨A_t, ℓ_b, C_in, hfa, rfl, _, rfl⟩ | ⟨A_t, ℓ_b, C_in, hfa, rfl, _, rfl⟩
                all_goals
                  have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid rfl)
                  have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
                  rcases List.mem_cons.mp (hpΩ₁.subset hA₁_raw) with rfl | hrem
                  · simpa using hF_len A_t (List.mem_of_find?_eq_some hfa)
                  · exact hF_len A₁_raw (hpΩ.symm.subset (.tail _ hrem))
            have hfa₁ : Ω₁.findAbs? A₁_raw.id = some A₁_raw := abs_find_of_mem_nodup hnd₁_abs hA₁_raw
            have hf_eq' : F_abs' A₁_raw.id = expandProjEntriesF pred rep A₁_raw.entries (wit.F_abs A₁_raw.id) := by dsimp only [F_abs']; rw [hfa₁]
            have hzip_mem : ∀ p ∈ (stepE A₁_raw.entries).zip (F_abs' A₁_raw.id), absEntrySymBShrFracVal wit.S.ownsSnapFn Γ_symB' wit.L ℓ_p p.1 p.2 = 0 := fun p hp => by
              rw [hf_eq'] at hp
              have hzip_step : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac), es.length = fs.length →
                  ∀ p ∈ (stepE es).zip (expandProjEntriesF pred rep es fs),
                    (∃ q ∈ es.zip fs, pred q.1 = false ∧ p = q) ∨ (∃ σ τ rs, p.1 = .projLoans σ τ rs ∧ p.2 = .none) := by
                intro es; induction es with | nil => intro fs hl p hp; cases fs <;> cases hl; cases hp
                | cons e es ih => intro fs hl p hp; cases fs with | nil => cases hl | cons f fs =>
                  simp only [stepE, List.flatMap_cons, expandProjEntriesF] at hp
                  cases hpe : pred e with
                  | false =>
                    simp only [hpe, Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.zip_cons_cons, List.mem_cons] at hp
                    rcases hp with rfl | hp'; exact Or.inl ⟨(e, f), .head _, hpe, rfl⟩
                    obtain ⟨q, hq, hq2⟩ | h2' := ih fs (Nat.succ.inj hl) p hp'; exact Or.inl ⟨q, .tail _ hq, hq2⟩; exact Or.inr h2'
                  | true =>
                    simp only [hpe, ↓reduceIte] at hp; have hlen_r : (rep e).length = ((rep e).map fun _ => AbsEntryFrac.none).length := by simp
                    rw [List.zip_append hlen_r, List.mem_append] at hp; rcases hp with h1 | h2
                    · obtain ⟨σ, τ, rs, rfl⟩ := hpred e hpe
                      have hmem_m : ∀ xs : List AbsProjEntry, (∀ x ∈ xs, ∃ σ τ rs, x = .projLoans σ τ rs) →
                          ∀ p ∈ xs.zip (xs.map fun _ => AbsEntryFrac.none), ∃ σ τ rs, p.1 = .projLoans σ τ rs ∧ p.2 = .none := by
                        intro xs hxs q hq; induction xs with | nil => cases hq | cons x xs ihx =>
                          simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
                          rcases hq with rfl | hq'; obtain ⟨σ', τ', rs', rfl⟩ := hxs x (.head _); exact ⟨σ', τ', rs', rfl, rfl⟩
                          exact ihx (fun y hy => hxs y (.tail _ hy)) q hq'
                      exact Or.inr (hmem_m _ (hrep _ hpe) p h1)
                    · obtain ⟨q, hq, hq2⟩ | h2' := ih fs (Nat.succ.inj hl) p h2; exact Or.inl ⟨q, .tail _ hq, hq2⟩; exact Or.inr h2'
              rcases hzip_step A₁_raw.entries (wit.F_abs A₁_raw.id) hA₁_len p hp with ⟨⟨e₁, f₁⟩, hq, hnp, rfl⟩ | ⟨σ, τ, rs, h1, h2⟩
              swap; · rw [h1, h2]; rfl
              have hzero_old : ∀ (e₀ : AbsProjEntry) (f₀ : AbsEntryFrac), (e₀, f₀) ∈ A₀.entries.zip (wit.F_abs A₀.id) →
                  absEntrySymBShrFracVal wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p e₀ f₀ = 0 := fun e₀ f₀ hmem => by
                have h_le := os_mem_le_rat_sum (A₀.entries.zip (wit.F_abs A₀.id)) _ (e₀, f₀) (fun ⟨a, b⟩ _ => absEntrySymBShrFracVal_nonneg wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p a b) hmem
                have h_nn := absEntrySymBShrFracVal_nonneg wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p e₀ f₀
                dsimp only [absEntriesSymBShrFracSum] at hpb0
                have _ := h_le; have _ := h_nn; have _ := hpb0.2; grind
              have hcongr_e : ∀ e₀ f₀, e₀ ∈ A₀.entries → absEntrySymBShrFracVal wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p e₀ f₀ = 0 →
                  absEntrySymBShrFracVal wit.S.ownsSnapFn Γ_symB' wit.L ℓ_p e₀ f₀ = 0 := fun e₀ f₀ hm0 hcz => by
                cases e₀ with
                | borrowMut _ v => cases f₀ with | none | parked | shr _ => cases v <;> rfl | sub _ =>
                  cases v <;> try rfl; all_goals (dsimp only [absEntrySymBShrFracVal] at hcz ⊢; rw [valSymBShrFracSum_congr_symB wit.S.ownsSnapFn wit.L ℓ_p _ fun s hs => (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, hA₀, _, hm0, by simpa [ovsAbsEntryContainsSymB] using hs⟩)))).2]; exact hcz)
                | loanShr _ sn => cases f₀ with | none | parked | shr _ => rfl | sub _ =>
                  dsimp only [absEntrySymBShrFracVal] at hcz ⊢
                  split
                  · rfl
                  · rw [valSymBShrFracSum_congr_symB wit.S.ownsSnapFn wit.L ℓ_p sn fun s hs => (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, hA₀, _, hm0, by simpa [ovsAbsEntryContainsSymB] using hs⟩)))).2]; exact hcz
                | _ => cases f₀ <;> rfl
              cases t with
              | symHole _ =>
                have hAeq : A₁_raw = A₀ := hwf.partialWF.abs_eq_of_findAbs? (abs_find_of_mem_nodup hwf.allUniqueAbs hA₀) (by rw [SymHole.write?_abs_eq hupd] at hA₁_raw; exact hA₁_raw) hid
                subst hAeq; exact hcongr_e e₁ f₁ (List.of_mem_zip hq).1 (hzero_old e₁ f₁ hq)
              | absHole aid idx C =>
                have hset_case : ∀ A_t (hfa : Ω.findAbs? aid = some A_t) e_old_idx e_new_idx (he₀ : A_t.entries[idx]? = some e_old_idx)
                    (hpΩ₁ : Ω₁.abs.Perm ({ A_t with entries := A_t.entries.set idx e_new_idx } :: Ω.abs.removeAbs aid))
                    (hpΩ : Ω.abs.Perm (A_t :: Ω.abs.removeAbs aid))
                    (hhd : ∀ f₀, absEntrySymBShrFracVal wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p e_old_idx f₀ = 0 →
                      absEntrySymBShrFracVal wit.S.ownsSnapFn Γ_symB' wit.L ℓ_p e_new_idx f₀ = 0),
                    absEntrySymBShrFracVal wit.S.ownsSnapFn Γ_symB' wit.L ℓ_p e₁ f₁ = 0 := by
                  intro A_t hfa e_old_idx e_new_idx he₀ hpΩ₁ hpΩ hhd
                  rcases List.mem_cons.mp (hpΩ₁.subset hA₁_raw) with rfl | hrem
                  · have hAt_eq : A_t = A₀ := hwf.partialWF.abs_eq_of_findAbs? hfa hA₀ hid.symm; subst hAt_eq
                    rw [findAbs?_id hfa] at hA₁_len hq ⊢
                    obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx e_old_idx e_new_idx he₀
                    obtain ⟨k_lt, _⟩ := List.getElem?_eq_some_iff.mp he₀
                    have hF_idx : idx < (wit.F_abs A₀.id).length := by have := hF_len A₀ hA₀; omega
                    have hF_split := (List.take_append_getElem (wit.F_abs A₀.id) hF_idx).symm
                    have hlt1 : (A₀.entries.take idx).length = ((wit.F_abs A₀.id).take idx).length := by have := hF_len A₀ hA₀; simp; omega
                    rw [hset_eq] at hq; conv at hq => arg 2; arg 2; rw [hF_split]
                    rw [List.zip_append hlt1, List.mem_append, List.zip_cons_cons, List.mem_cons] at hq
                    rcases hq with hpre | rfl | hpost
                    · have hq0 : (e₁, f₁) ∈ A₀.entries.zip (wit.F_abs A₀.id) := by conv => rhs; rw [hA_eq, hF_split]; rw [List.zip_append hlt1]; exact List.mem_append_left _ hpre
                      exact hcongr_e e₁ f₁ (hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ (List.of_mem_zip hpre).1)) (hzero_old e₁ f₁ hq0)
                    · have hq0 : (e_old_idx, (wit.F_abs A₀.id)[idx]) ∈ A₀.entries.zip (wit.F_abs A₀.id) := by conv => rhs; rw [hA_eq, hF_split]; rw [List.zip_append hlt1]; exact List.mem_append_right _ (.head _)
                      exact hhd _ (hzero_old _ _ hq0)
                    · have hq0 : (e₁, f₁) ∈ A₀.entries.zip (wit.F_abs A₀.id) := by conv => rhs; rw [hA_eq, hF_split]; rw [List.zip_append hlt1]; exact List.mem_append_right _ (.tail _ hpost)
                      exact hcongr_e e₁ f₁ (hA_eq ▸ List.mem_append_right _ (List.of_mem_zip hpost).1) (hzero_old e₁ f₁ hq0)
                  · have hAeq : A₁_raw = A₀ := hwf.partialWF.abs_eq_of_findAbs? (abs_find_of_mem_nodup hwf.allUniqueAbs (hpΩ.symm.subset (.tail _ hrem))) hA₀ hid
                    subst hAeq; exact hcongr_e e₁ f₁ (List.of_mem_zip hq).1 (hzero_old e₁ f₁ hq)
                rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
                  ⟨A_t, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A_t, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩
                · refine hset_case A_t hfa (.borrowMut ℓ_b (C_in.plug v_old)) (.borrowMut ℓ_b (C_in.plug w)) he₀
                    (cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid rfl)) (cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)) fun f₀ hcz => ?_
                  cases f₀ with | none | parked | shr _ => cases C_in.plug w <;> rfl
                  | sub F₀ =>
                    have hno1 : ∀ τ, C_in.plug w ≠ .ignored τ := fun τ h => by cases C_in with | hole => exact hw_nig τ h | _ => simp [SymValCtx.plug] at h
                    have hno2 : ∀ τ, C_in.plug v_old ≠ .ignored τ := fun τ h => by cases C_in with | hole => rcases hleaf' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h | _ => simp [SymValCtx.plug] at h
                    have hpr_in : ∀ s ∈ symBsInCtx C_in, Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hs =>
                      (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A_t, List.mem_of_find?_eq_some hfa, _, List.mem_of_getElem? he₀,
                        by simp only [ovsAbsEntryContainsSymB]; rw [← SymVal.containsSymB_iff_mem_symBsInVal]; exact mem_symBsInVal_plug C_in v_old s (.inl hs)⟩)))).2
                    have hpl := valFracSums_plug_congr_any wit.S.ownsSnapFn wit.Γ_symB Γ_symB' wit.L ℓ_p (fun F₁ => (h0o wit.S.ownsSnapFn wit.L ℓ_p).2 F₁) (h0w wit.S.ownsSnapFn wit.L ℓ_p) (hsb_w wit.S.ownsSnapFn wit.L ℓ_p) C_in F₀ hpr_in
                    cases hw_c : C_in.plug w with | ignored τ => exact absurd hw_c (hno1 τ) | _ =>
                      cases ho_c : C_in.plug v_old with | ignored τ => exact absurd ho_c (hno2 τ) | _ =>
                        dsimp only [absEntrySymBShrFracVal] at hcz ⊢; rw [← hw_c, hpl.2.2, ho_c]; exact hcz
                · refine hset_case A_t hfa (.loanShr ℓ_b (C_in.plug v_old)) (.loanShr ℓ_b (C_in.plug w)) he₀
                    (cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid rfl)) (cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)) fun f₀ hcz => ?_
                  cases f₀ with | none | parked | shr _ => rfl
                  | sub F₀ =>
                    have hpr_in : ∀ s ∈ symBsInCtx C_in, Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hs =>
                      (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A_t, List.mem_of_find?_eq_some hfa, _, List.mem_of_getElem? he₀,
                        by simp only [ovsAbsEntryContainsSymB]; rw [← SymVal.containsSymB_iff_mem_symBsInVal]; exact mem_symBsInVal_plug C_in v_old s (.inl hs)⟩)))).2
                    have hpl := valFracSums_plug_congr_any wit.S.ownsSnapFn wit.Γ_symB Γ_symB' wit.L ℓ_p (fun F₁ => (h0o wit.S.ownsSnapFn wit.L ℓ_p).2 F₁) (h0w wit.S.ownsSnapFn wit.L ℓ_p) (hsb_w wit.S.ownsSnapFn wit.L ℓ_p) C_in F₀ hpr_in
                    dsimp only [absEntrySymBShrFracVal] at hcz ⊢; split at hcz <;> simp_all [hpl.2.2]
            unfold absEntriesSymBShrFracSum; refine os_rat_sum_eq_zero _ _ fun p hp => exact hzip_mem p hp
          rw [hpb', hes', Rat.add_zero]
        · exact Or.inr (hbor_bwd ℓ_r hbor)
      · rcases hsb.2.2.2 with h0 | hbor
        · left; rw [hcomp_s]; exact h0
        · exact Or.inr (hbor_bwd ℓ_r hbor)
      · rcases hal.1 ℓ_v hne hL with h0 | hbor
        · left; exact (hsum_eq (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id ℓ_v).trans h0
        · exact Or.inr (hbor_bwd ℓ_r hbor)
      · exact (hres_eq (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id ℓ_v).trans (hal.2 ℓ_v hne hL)
    let mkLedgerEntry : ∀ (e : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω wit.F_loc wit.F_anon wit.F_abs wit.complSyms),
        e ∈ wit.ledger.entries → LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L Γ' Γ_symB' wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms := fun e he =>
      { ℓ_root := e.ℓ_root, snap := updSnap e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy, place := e.place,
        ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap,
        ownSnapRel := if e.pin.ownsSnap then e.ownSnapRel else fun _ => iprop(⌜False⌝),
        hosted := (hshr_rw e.ℓ_root).mpr e.hosted, hL := e.hL, hS := e.hS,
        hsum := (hsum_eq wit.S.ownsSnapFn wit.L e.ℓ_phys).symm ▸ e.hsum,
        hshadow := hsh_rw e.ℓ_root e.ℓ_phys e.hshadow,
        unshareWand := fun E F_na => by
          iintro Hsub Htok Haddr Hpool
          ihave Hres := (e.unshareWand E F_na) $$ Hsub Htok Haddr Hpool
          imod Hres with ⟨%v', %hshr, Hpl, Hsn, Hpool'⟩; imodintro; iexists v'; isplitr; · { ipureintro; exact hshr }
          isplitl [Hpl]; · { iexact Hpl }
          isplitl [Hsn]
          · cases hos : e.pin.ownsSnap with
            | false => simp only [hos, Bool.false_eq_true, ↓reduceIte]; itrivial
            | true => simp only [hos, ↓reduceIte] at Hsn ⊢; iexact Hsn
          · iexact Hpool'
        ownSnapToFrac := fun L'' Γ'' ΓB'' S'' hL hΓ hΓB hS v' => by
          cases hos : e.pin.ownsSnap with
          | false => iintro %hf; cases hf
          | true =>
            simp only [hos, ↓reduceIte]
            exact hledger_ownsSnap e he hos L'' Γ'' ΓB'' S'' hL hΓ hΓB hS v' }
    let ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L Γ' Γ_symB' wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms :=
      { entries := wit.ledger.entries.attach.map fun ⟨e, he⟩ => mkLedgerEntry e he
        nodupRoot := by
          have hm : ((wit.ledger.entries.attach.map fun ⟨e, he⟩ => mkLedgerEntry e he).map (·.ℓ_root)) = wit.ledger.entries.map (·.ℓ_root) := by
            clear mkLedgerEntry hsum_eq hres_eq; induction wit.ledger.entries with | nil => rfl | cons e es ih =>
              simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]; exact congrArg (e.ℓ_root :: ·) (by simpa [Function.comp_def] using ih)
          rw [hm]; exact wit.ledger.nodupRoot
        covers := fun ℓ_root hr => by
          obtain ⟨e, he, hid⟩ := wit.ledger.covers ℓ_root ((hshr_rw ℓ_root).mp hr)
          exact ⟨mkLedgerEntry e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, hid⟩ }
    have hLed : wit.ledger.inv ⊢@{IProp GF} ledger'.inv := by
      unfold LocalShrLoanLedger.inv; dsimp only [ledger']
      rw [BigSepL.bigSepL_map]
      have hl_eq : wit.ledger.entries.attach.map (fun x => (mkLedgerEntry x.1 x.2).retTok) = wit.ledger.entries.map LocalShrLoanLedgerEntry.retTok := by
        clear mkLedgerEntry; induction wit.ledger.entries with | nil => rfl | cons e es ih =>
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
          congr 1; exact (by simpa [Function.comp_def] using ih)
      have hl_eq2 : (fun (_ : Nat) (x : { x // x ∈ wit.ledger.entries }) => (mkLedgerEntry x.1 x.2).retTok) = (fun _ x => x.1.retTok) := by
        funext _ ⟨e, he⟩; unfold LocalShrLoanLedgerEntry.retTok; rfl
      rw [hl_eq2]; exact (BigSepL.bigSepL_map (PROP := IProp GF) (f := LocalShrLoanLedgerEntry.retTok) wit.ledger.entries).2.comp
        (by clear hl_eq hl_eq2; induction wit.ledger.entries with | nil => exact .rfl | cons e es ih =>
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
          exact BI.sep_mono .rfl (by simpa [Function.comp_def] using ih))
    let callShrBag' := wit.callShrBag.remapProjExpand pred rep Ω₁
    have hbag_canc : ∀ ℓ_r, callShrBag'.cancelledFracSym ℓ_r = wit.callShrBag.cancelledFracSym ℓ_r :=
      fun ℓ_r => CallShrWandsBag.remapProjExpand_cancelledFracSym wit.callShrBag pred rep Ω₁ ℓ_r
    obtain ⟨absLedger', hAbsLed, habs_ent⟩ := wit.absLedger.transport_congr_full wit.L Γ_symB' wit.S Ω' wit.F_loc wit.F_anon F_abs' wit.shrReqs wit.complSyms callShrBag'.cancelledFracSym
      (fun ℓ_r ⟨A', hA', sn, he'⟩ => by
        obtain ⟨A₀, hA₀, _, _, _, _, heb⟩ := hmem_back A' hA'
        rcases heb (.loanShr ℓ_r sn) he' with hm | ⟨_, _, _, hno⟩ | ⟨_, _, _, _, _, _, _, hno⟩ | ⟨_, _, ℓ_b, C_in, _, _, hm₀, heq⟩
        · exact ⟨A₀, hA₀, sn, hm⟩
        · cases hno
        · cases hno
        · injection heq with rfl rfl; exact ⟨A₀, hA₀, C_in.plug v_old, List.mem_of_getElem? hm₀⟩)
      (fun e _ => e.hL) (fun e _ => e.hS)
      (fun e _ ⟨A₀, hA₀, hid, sn, hm⟩ => by obtain ⟨A', hA', hid', _, sn', he'⟩ := hhost_keep A₀ hA₀ e.ℓ_root sn hm; exact ⟨A', hA', hid'.trans hid, sn', he'⟩)
      (fun e _ => fun A' hA' hid hce q hq => by obtain ⟨A₀, hA₀, hid', hce', _, _, _⟩ := hmem_back A' hA'; exact e.hq_tot A₀ hA₀ (hid'.symm.trans hid) (hce'.symm.trans hce) q hq)
      (fun e _ => by rw [hbag_canc, hsum_eq (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id e.ℓ_root])
    have hqret' : ∀ e' ∈ ledger'.entries, e'.q_ret.isSome = true := fun e' he' => by
      obtain ⟨⟨e, he⟩, _, rfl⟩ := List.mem_map.mp he'; exact hqret e he
    let localShrSide' : LocalShrSidecar T GF Eff pc sc.env γt :=
      { entries := wit.localShrSide.entries.map fun s =>
          { s with
            snap := updSnap s.snap
            ownSnapRel := if s.pin.ownsSnap then s.ownSnapRel else fun _ => iprop(⌜False⌝)
            unshareApp := fun E F_na => by
              iintro Hsub Htok Haddr Hpool
              ihave Hres := (s.unshareApp E F_na) $$ Hsub Htok Haddr Hpool
              iapply (step_fupdN_mono (PROP := IProp GF)
                (P := iprop(|={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' s.pin.valLlbc⌝ ∗ (evalTyAppPreds sc.env.hκ.toInstCtx s.t_app).ownPlace γt s.place v' ∗ (if s.pin.ownsSnap then s.ownSnapRel v' else iprop(emp)) ∗ NaPool γt F_na))
                (Q := iprop(|={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' s.pin.valLlbc⌝ ∗ (evalTyAppPreds sc.env.hκ.toInstCtx s.t_app).ownPlace γt s.place v' ∗ (if s.pin.ownsSnap then if s.pin.ownsSnap then s.ownSnapRel v' else fun _ => iprop(⌜False⌝) v' else iprop(emp)) ∗ NaPool γt F_na)))
              · iintro Hinner; imod Hinner with ⟨%v', %hshr, Hpl, Hsn, Hpool'⟩; imodintro; iexists v'; isplitr; · { ipureintro; exact hshr }
                isplitl [Hpl]; · { iexact Hpl }
                isplitl [Hsn]
                · cases hos : s.pin.ownsSnap with
                  | false => simp only [hos, Bool.false_eq_true, ↓reduceIte]; itrivial
                  | true => simp only [hos, ↓reduceIte] at Hsn ⊢; iexact Hsn
                · iexact Hpool'
              · iexact Hres }
        nodupRoot := by rw [List.map_map]; exact wit.localShrSide.nodupRoot }
    have hlocSide' : localShrSide'.Covers ledger' (some callShrBag'.addrPins) := by
      have hbase : localShrSide'.Covers ledger' := fun e' he' => by
        obtain ⟨⟨e, he⟩, _, rfl⟩ := List.mem_map.mp he'
        obtain ⟨s, hs, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hlocSide.to_none e he
        refine ⟨_, List.mem_map_of_mem hs, a1, a2, a3, a4, congrArg updSnap a5, a6, a7, fun v => ?_⟩
        dsimp only [mkLedgerEntry]; rw [a7]; split; exact a8 v; rfl
      refine ⟨hbase, fun s' hs' => ?_⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
      exact hlocSide.2 s hs
    have habsSide' : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) (some callShrBag'.addrPins) :=
      AbsShrSidecar.Covers.of_addrPins (fun p hp => by
        simp only [List.mem_map] at hp; rcases hp with ⟨e', he', rfl⟩
        obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_ent e' he'
        obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide.lookup (List.mem_map_of_mem he)
        exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩) habsSide.2
    have hsbFree' : CallShrWandsBag.symBFreeCoherent Γ_symB' Γ_symB' callShrBag' :=
      ⟨hsymBFree.1, hsymBFree.2.1, fun _ => ⟨fun _ => rfl, fun s hs => False.elim (by rw [hsymBFree.1] at hs; cases hs)⟩⟩
    have hfAbsFree₁ := inshr_fAbsFreeCoherent_to_mid_any hleaf' hread huniq hnonHole hupd hloans₁_sub hwf hfAbsFree
    have hfAbsFree' : CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' callShrBag' :=
      fAbsFreeCoherent_remapProjExpand pred rep hpred hrep hnd₁_abs hfAbsFree₁
    have hextPin' := hextPin_pres hextPin
    have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω' Γ' Γ_symB' wit.S wit.L env' vals_symB' wit.extShrLoans :=
      { staticSigValid := fun gid entry hsg => ⟨by simpa [SymState.getStaticLoan?, hstat_eq] using (hcoh.staticSigValid gid entry hsg).1, (hcoh.staticSigValid gid entry hsg).2⟩
        staticLoansWf := by simpa only [hstat_eq] using hcoh.staticLoansWf
        symCoherent := fun s₀ τ₀ hs => by
          rcases henv_back.1 s₀ τ₀ hs with hm | ⟨hns, h0⟩
          · exact hsym_w s₀ τ₀ (henv_back.2.2.1 s₀ τ₀ hs hm)
          · rcases hcoh.symCoherent s₀ τ₀ h0 with ⟨H, hres, a_hi, a_l1, hb, hev, hrel⟩ |
                ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, hsl, harr, hl, hc, hrel⟩
            · exact Or.inl ⟨H, hres, a_hi, a_l1, (hpres_ns s₀ hns).1 ▸ hb, (henv_pres.2.2.2.1 s₀ hns τ₀).trans hev, hrel⟩
            · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, (hpres_ns s₀ hns).1 ▸ hb,
                (henv_pres.2.2.2.1 s₀ hns (.slice el)).trans hsl, (henv_pres.2.2.2.1 s₀ hns (.array el len)).trans harr, hl, hc, hrel⟩
        symBCoherent := fun σ₀ τ' hs => by
          rcases henv_back.2.1 σ₀ τ' hs with hm | ⟨hns, h0⟩
          · exact Or.inl (hsymB_w σ₀ τ' (henv_back.2.2.2.1 σ₀ τ' hs hm))
          · have hcsB : Ω.containsSymB σ₀ := by
              rcases h0 with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ⟨ℓ, v, hbm, hv⟩ | ⟨ℓ, sn, hsn, hv⟩⟩
              · exact Or.inl ⟨x, v, hx, os_containsSymB_of_symValContains hv⟩
              · exact Or.inr (Or.inl ⟨u, v, hu, os_containsSymB_of_symValContains hv⟩)
              · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hbm, by simpa [AbsProjEntry.containsSymB] using os_containsSymB_of_symValContains hv⟩⟩)
              · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hsn, by simpa [AbsProjEntry.containsSymB] using os_containsSymB_of_symValContains hv⟩⟩)
            have hstat_gh : ∀ ℓ, (Ω'.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ = (Ω.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ :=
              fun ℓ => by simp [SymState.withGhostStaticLoans, SymState.getStaticLoan?, hstat_eq]
            have hfind_gh : ∀ {ℓ : LLBC.Loan} {t_l : SymReadTarget} {snap : SymVal}, t_l.isHoleTarget = true →
                t_l.read? (Ω.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap) →
                ∃ (t' : SymReadTarget) (snap' : SymVal),
                  findLoanShr? (Ω'.withGhostStaticLoans wit.extShrLoans) ℓ = some t' ∧ t'.isHoleTarget = true ∧
                  t'.read? (Ω'.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap') ∧
                  (snap' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug v_old ∧ snap' = C_sub.plug w ∧ ∀ s ∈ symsInCtx C_sub, s ∈ (Ω.withGhostStaticLoans wit.extShrLoans).allSyms) := fun ht_l hr_l => by
              rw [SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht_l] at hr_l
              obtain ⟨t', snap', hf', ht', hr', hor⟩ := hfind_v' ht_l hr_l
              exact ⟨t', snap', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω' wit.extShrLoans ℓ ht').mpr hf', ht',
                (SymState.withGhostStaticLoans_readTarget_read? Ω' wit.extShrLoans ht').trans hr',
                hor.imp id fun ⟨C_s, h1, h2, h3⟩ => ⟨C_s, h1, h2, fun s hs => by simpa [SymState.allSyms, SymState.withGhostStaticLoans] using h3 s hs⟩⟩
            have hsn_gh : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t_l : SymReadTarget), t_l.isHoleTarget = true ∧ t_l.read? (Ω.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap)) →
                ∀ s, snap.containsSym s = true → ∀ τ₀, vals_symB' s τ₀ = wit.vals_symB s τ₀ := fun snap ⟨ℓ, t_l, ht_l, hr⟩ =>
              hsn_valsB snap ⟨ℓ, t_l, ht_l, by simpa [SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht_l] using hr⟩
            have hhole_gh : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
                EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' v_old τ_sub a_sub →
                EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' w τ_sub a_sub := fun τ_sub a_sub hev_gh => by
              have hvb_eq : ∀ s, v_old.containsSym s = true → ∀ τ₀, env'.vals s τ₀ = vals_symB' s τ₀ := fun s hs τ₀ => by
                have hm_ω : s ∈ Ω.allSyms := by
                  rcases hleaf' with ⟨σ, _, rfl⟩ | ⟨σ, _, rfl⟩ <;> simp [SymVal.containsSym] at hs <;> subst hs
                  · exact (mem_allSyms_iff_containsSym Ω s).mpr (by
                      cases t with
                      | symHole h_u => cases h_u with
                        | localHole x C => simp [SymLoanTarget.read?, SymHole.read?] at hread; cases hx : Ω.getLocal? x <;> simp [hx] at hread; rename_i sl; cases sl <;> simp at hread
                          exact Or.inl ⟨x, _, hx, by rw [← SymValCtx.extract?_eq_some_iff.mp hread, mem_symsInVal_iff]; exact mem_symsInVal_plug C (.sym s τ_old) s (.inr (by simp))⟩
                        | anonHole u C => simp [SymLoanTarget.read?, SymHole.read?] at hread; cases hu : Ω.getAnon? u <;> simp [hu] at hread
                          exact Or.inr (Or.inl ⟨u, _, hu, by rw [← SymValCtx.extract?_eq_some_iff.mp hread, mem_symsInVal_iff]; exact mem_symsInVal_plug C (.sym s τ_old) s (.inr (by simp))⟩)
                      | absHole aid idx C =>
                        rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
                          ⟨A_t, ℓ_b, C_in, hfa, rfl, he₀, _⟩ | ⟨A_t, ℓ_b, C_in, hfa, rfl, he₀, _⟩
                        · exact Or.inr (Or.inr ⟨A_t, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨_, List.mem_of_getElem? he₀, by simp [AbsProjEntry.containsSym, mem_symsInVal_iff]; exact mem_symsInVal_plug C_in (.sym s τ_old) s (.inr (by simp))⟩⟩)
                        · exact Or.inr (Or.inr ⟨A_t, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨_, List.mem_of_getElem? he₀, by simp [AbsProjEntry.containsSym, mem_symsInVal_iff]; exact mem_symsInVal_plug C_in (.sym s τ_old) s (.inr (by simp))⟩⟩))
                  · exact (inshr_symB_contains_of_read? hnonHole hread).1
                have hns : s ∉ σs := fun hm => hfresh_σs s hm hm_ω
                exact (henv_pres.2.2.2.1 s hns τ₀).trans ((hsbLeaf.1 s hm_ω τ₀).symm.trans (hvalsB_ns s hns τ₀).symm)
              have hev_ex : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals v_old τ_sub a_sub :=
                evalSymVal_leaf_congr_env_state hleaf' hvb_eq hev_gh
              have hev_w : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w τ_sub a_sub :=
                h_hole_new τ_sub a_sub hev_ex
              exact evalSymVal_noShr_congr_env_state (fun ℓ => by simp [SymState.withGhostStaticLoans, SymState.getStaticLoan?])
                hw_nl hw_nbsr (fun s hs τ₀ => by simp [vals_symB', hw_all_syms s hs]) (fun _ _ => rfl) hev_w
            rcases hcoh.symBCoherent σ₀ τ' h0 with ⟨e, a_l1, heq, hg, horig, hev, heval⟩ |
                ⟨el, len, e, a_sl, a_arr, heq, rfl, horig, hg, hsl, harr, hl, hc, heval⟩
            · exact Or.inl ⟨e, a_l1, heq, (hpres_ns σ₀ hns).2.trans hg, horig, (henv_pres.2.2.2.1 σ₀ hns τ').trans hev,
                evalSymVal_replaceWithVal_inShr_pres hstat_gh hfind_gh hsn_gh hhole_gh heval (fun s hs' => hvalsB_ns s fun hm => by rw [(hnot_valSym σ₀ e hcsB hg s hm).1] at hs'; cases hs') hvalsB_stat⟩
            · exact Or.inr ⟨el, len, e, a_sl, a_arr, heq, rfl, horig, (hpres_ns σ₀ hns).2.trans hg,
                (henv_pres.2.2.2.1 σ₀ hns _).trans hsl, (henv_pres.2.2.2.1 σ₀ hns _).trans harr, hl, hc,
                evalSymVal_replaceWithVal_inShr_pres hstat_gh hfind_gh hsn_gh hhole_gh heval (fun s hs' => hvalsB_ns s fun hm => by rw [(hnot_valSym σ₀ e hcsB hg s hm).1] at hs'; cases hs') hvalsB_stat⟩
        symBPlainSymCoherent := fun σ_b e σ₀ τ₀ hΩ' hg' hor => by
          rcases hcontains_symB_back σ_b hΩ' with hm | ⟨hns, hΩ⟩
          · exact hsbPlain_w σ_b e σ₀ τ₀ hm hΩ' hg' hor
          · have hg0 : wit.Γ_symB.get? σ_b = some e := (hpres_ns σ_b hns).2.symm.trans hg'
            have hcs_e := hnot_valSym σ_b e hΩ hg0
            have hne_σ : σ₀ ∉ σs := fun hm' => by
              rcases hor with hv | hi
              · have := inshr_symValContainsSymTy_to_upper hv; have := sb_containsSymTy_containsSym (inshr_symValContainsSymTy_of_upper this); rw [(hcs_e σ₀ hm').1] at this; cases this
              · have := hi.containsPlainSym; rw [(hcs_e σ₀ hm').2] at this; cases this
            rcases hcoh.symBPlainSymCoherent σ_b e σ₀ τ₀ hΩ hg0 hor with ⟨H, hres, a_hi, a_l1, hb, hv, hrel⟩ |
                ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, hsl, harr, hl, hc, hrel⟩
            · exact Or.inl ⟨H, hres, a_hi, a_l1, (hpres_ns σ₀ hne_σ).1 ▸ hb, (hvalsB_ns σ₀ hne_σ τ₀).trans hv, hrel⟩
            · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, (hpres_ns σ₀ hne_σ).1 ▸ hb,
                (hvalsB_ns σ₀ hne_σ _).trans hsl, (hvalsB_ns σ₀ hne_σ _).trans harr, hl, hc, hrel⟩
        symBInnerCoherent := fun σ_b e hΩ' hg' => by
          have hstat_gh : ∀ ℓ, (Ω'.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ = (Ω.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ :=
            fun ℓ => by simp [SymState.withGhostStaticLoans, SymState.getStaticLoan?, hstat_eq]
          have hfind_gh : ∀ {ℓ : LLBC.Loan} {t_l : SymReadTarget} {snap : SymVal}, t_l.isHoleTarget = true →
              t_l.read? (Ω.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap) →
              ∃ (t' : SymReadTarget) (snap' : SymVal), findLoanShr? (Ω'.withGhostStaticLoans wit.extShrLoans) ℓ = some t' ∧ t'.isHoleTarget = true ∧
                t'.read? (Ω'.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap') ∧
                (snap' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug v_old ∧ snap' = C_sub.plug w ∧ ∀ s ∈ symsInCtx C_sub, s ∈ (Ω.withGhostStaticLoans wit.extShrLoans).allSyms) := fun ht_l hr_l => by
            rw [SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht_l] at hr_l
            obtain ⟨t', snap', hf', ht', hr', hor⟩ := hfind_v' ht_l hr_l
            exact ⟨t', snap', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω' wit.extShrLoans ℓ ht').mpr hf', ht',
              (SymState.withGhostStaticLoans_readTarget_read? Ω' wit.extShrLoans ht').trans hr',
              hor.imp id fun ⟨C_s, h1, h2, h3⟩ => ⟨C_s, h1, h2, fun s hs => by simpa [SymState.allSyms, SymState.withGhostStaticLoans] using h3 s hs⟩⟩
          have hsn_gh : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t_l : SymReadTarget), t_l.isHoleTarget = true ∧ t_l.read? (Ω.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap)) →
              ∀ s, snap.containsSym s = true → ∀ τ₀, vals_symB' s τ₀ = wit.vals_symB s τ₀ := fun snap ⟨ℓ, t_l, ht_l, hr⟩ =>
            hsn_valsB snap ⟨ℓ, t_l, ht_l, by simpa [SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht_l] using hr⟩
          rcases hcontains_symB_back σ_b hΩ' with hm | ⟨hns, hΩ⟩
          · exact hsbInner_w σ_b e hm hΩ' hg'
          · have hg0 : wit.Γ_symB.get? σ_b = some e := (hpres_ns σ_b hns).2.symm.trans hg'
            have hhole_gh : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
                EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' v_old τ_sub a_sub →
                EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' w τ_sub a_sub := fun τ_sub a_sub hev_gh => by
              have hvb_eq : ∀ s, v_old.containsSym s = true → ∀ τ₀, env'.vals s τ₀ = vals_symB' s τ₀ := fun s hs τ₀ => by
                have hm_ω : s ∈ Ω.allSyms := by
                  rcases hleaf' with ⟨σ, _, rfl⟩ | ⟨σ, _, rfl⟩ <;> simp [SymVal.containsSym] at hs <;> subst hs
                  · exact (mem_allSyms_iff_containsSym Ω s).mpr (by
                      cases t with
                      | symHole h_u => cases h_u with
                        | localHole x C => simp [SymLoanTarget.read?, SymHole.read?] at hread; cases hx : Ω.getLocal? x <;> simp [hx] at hread; rename_i sl; cases sl <;> simp at hread
                          exact Or.inl ⟨x, _, hx, by rw [← SymValCtx.extract?_eq_some_iff.mp hread, mem_symsInVal_iff]; exact mem_symsInVal_plug C (.sym s τ_old) s (.inr (by simp))⟩
                        | anonHole u C => simp [SymLoanTarget.read?, SymHole.read?] at hread; cases hu : Ω.getAnon? u <;> simp [hu] at hread
                          exact Or.inr (Or.inl ⟨u, _, hu, by rw [← SymValCtx.extract?_eq_some_iff.mp hread, mem_symsInVal_iff]; exact mem_symsInVal_plug C (.sym s τ_old) s (.inr (by simp))⟩)
                      | absHole aid idx C =>
                        rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
                          ⟨A_t, ℓ_b, C_in, hfa, rfl, he₀, _⟩ | ⟨A_t, ℓ_b, C_in, hfa, rfl, he₀, _⟩
                        · exact Or.inr (Or.inr ⟨A_t, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨_, List.mem_of_getElem? he₀, by simp [AbsProjEntry.containsSym, mem_symsInVal_iff]; exact mem_symsInVal_plug C_in (.sym s τ_old) s (.inr (by simp))⟩⟩)
                        · exact Or.inr (Or.inr ⟨A_t, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨_, List.mem_of_getElem? he₀, by simp [AbsProjEntry.containsSym, mem_symsInVal_iff]; exact mem_symsInVal_plug C_in (.sym s τ_old) s (.inr (by simp))⟩⟩))
                  · exact (inshr_symB_contains_of_read? hnonHole hread).1
                have hns : s ∉ σs := fun hm => hfresh_σs s hm hm_ω
                exact (henv_pres.2.2.2.1 s hns τ₀).trans ((hsbLeaf.1 s hm_ω τ₀).symm.trans (hvalsB_ns s hns τ₀).symm)
              exact evalSymVal_noShr_congr_env_state (fun ℓ => by simp [SymState.withGhostStaticLoans, SymState.getStaticLoan?])
                hw_nl hw_nbsr (fun s hs τ₀ => by simp [vals_symB', hw_all_syms s hs]) (fun _ _ => rfl)
                (h_hole_new τ_sub a_sub (evalSymVal_leaf_congr_env_state hleaf' hvb_eq hev_gh))
            exact symBInnerCoherent_replaceWithVal_inShr_pres hstat_gh hfind_gh hsn_gh hhole_gh hvalsB_stat e.inner e.valSym e.origTy
              (fun σ₀ hs => hvalsB_ns σ₀ fun hm => by rw [(hnot_valSym σ_b e hΩ hg0 σ₀ hm).2] at hs; cases hs)
              (hcoh.symBInnerCoherent σ_b e hΩ hg0)
        pinCoherent := fun ℓ_root snap' H a_hi w_p u ⟨h', hr'⟩ hpins => by
          have hr'_1 : h'.read? Ω' = some (.loanShr ℓ_root snap') := by cases h' <;> exact hr'
          obtain ⟨h₀, snap_old, hr₀, hsn_rel⟩ := symHole_read?_inShr_back pred rep hleaf' hnl_o hw_nl hread hnonHole hupd hr'_1
          obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ_root snap_old H a_hi w_p u ⟨h₀, hr₀⟩ hpins
          refine ⟨τ_s, hres, a_l1, hrel, ?_⟩
          have hev' := evalSymVal_replaceWithVal_inShr_pres hstat_eq_fn hfind_v' hsn_n h_hole_new hev (hsn_n snap_old ⟨ℓ_root, .symHole h₀, rfl, hr₀⟩) henv_pres.2.2.2.2
          rcases hsn_rel with rfl | ⟨_, rfl, rfl, _⟩
          · exact hev'
          · exact evalSymVal_replaceInCtx_sameEnv h_hole_new _ _ _ hev'
        sglobCoherent := hcoh.sglobCoherent
        shrLoanSnapEval := fun ℓ ty_b τ hl heq hc => by
          rcases hcoh.shrLoanSnapEval ℓ ty_b τ (henv_back.2.2.2.2.1 ℓ ty_b hl) heq hc with
            ⟨t_l, snap, _, ht, hr, a_sn, hev⟩ | ⟨gid, entry, hsg, rfl, he1, he2⟩ | ⟨ty_s, a_st, hst, hng, hg_s, he1, he2⟩
          · obtain ⟨t', snap', hf', ht', hr', hsn_rel⟩ := hfind_v' ht hr
            have hev' := evalSymVal_replaceWithVal_inShr_pres hstat_eq_fn hfind_v' hsn_n h_hole_new hev (hsn_n snap ⟨ℓ, t_l, ht, hr⟩) henv_pres.2.2.2.2
            exact Or.inl ⟨t', snap', hf', ht', hr', a_sn, hsn_rel.elim (fun h => h ▸ hev') fun ⟨_, rfl, rfl, _⟩ => evalSymVal_replaceInCtx_sameEnv h_hole_new _ _ _ hev'⟩
          · exact Or.inr (Or.inl ⟨gid, entry, hsg, rfl, he1, he2⟩)
          · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, hstat_eq] using hst, hng, by rw [henv_pres.2.2.2.2]; exact hg_s, he1, he2⟩)
        resLoanSnapEval := fun ℓ ty_b τ hl heq hc => by
          obtain ⟨t_l, snap, _, ht, hr, a_sn, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ (henv_back.2.2.2.2.2 ℓ ty_b hl) heq hc
          obtain ⟨t', snap', hf', ht', hr', hsn_rel⟩ := hfind_v' ht hr
          have hev' := evalSymVal_replaceWithVal_inShr_pres hstat_eq_fn hfind_v' hsn_n h_hole_new hev (hsn_n snap ⟨ℓ, t_l, ht, hr⟩) henv_pres.2.2.2.2
          exact ⟨t', snap', hf', ht', hr', a_sn, hsn_rel.elim (fun h => h ▸ hev') fun ⟨_, rfl, rfl, _⟩ => evalSymVal_replaceInCtx_sameEnv h_hole_new _ _ _ hev'⟩ }
    let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglobSig) :=
      { wit.statRes with covers := fun ℓ ty h => wit.statRes.covers ℓ ty (by rw [crateStaticView_getStaticLoan?] at h ⊢; simpa [SymState.getStaticLoan?, hstat_eq] using h) }
    have hinj' : ExtRootLoanMapInj sc.ext Ω' sc.sglob wit.L :=
      os_extRootLoanMapInj_of_sub hinj
        (fun e _ ty h => by simpa [SymState.getStaticLoan?, hstat_eq] using h)
        (fun ℓ h => by rcases h with h | ⟨e, he, hid, hst⟩ | h | h
                       · exact Or.inl ((hshr_rw ℓ).mp h)
                       · exact Or.inr (Or.inl ⟨e, he, hid, by simpa [SymState.getStaticLoan?, hstat_eq] using hst⟩)
                       · exact Or.inr (Or.inr (Or.inl ((hmut_rw ℓ).mp h)))
                       · exact Or.inr (Or.inr (Or.inr (hext_m ℓ h))))
        (fun ℓ h => by rcases h with h | h | h
                       · exact Or.inl ((hshr_rw ℓ).mp h)
                       · exact Or.inr (Or.inl ((hmut_rw ℓ).mp h))
                       · exact Or.inr (Or.inr (hext_m ℓ h)))
        (fun ℓ h => (hshr_rw ℓ).mp h) (fun ℓ h => habs_shr_m ℓ h)
    have hwire' : CharonWireCoherent Ω' env'.innerOrigin wit.ectx :=
      { outerPipeIn_backed := fun C' hC' x hx => by
          obtain ⟨C₀, hC₀, hid, _, hpar, _, _⟩ := hmem_back C' hC'
          obtain ⟨P₀, hP₀, hp1, hp2⟩ := hwire.outerPipeIn_backed C₀ hC₀ x (hid ▸ hx)
          obtain ⟨P', hP', hidP, _⟩ := by
            cases t with
            | symHole _ => exact ⟨P₀, List.mem_map.mpr ⟨P₀, by rw [SymHole.write?_abs_eq hupd]; exact hP₀, rfl⟩, rfl, rfl⟩
            | absHole aid idx C_t =>
              rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C_t rfl) hleaf' hupd with
                ⟨A_t, ℓ_b, C_in, hfa, rfl, _, rfl⟩ | ⟨A_t, ℓ_b, C_in, hfa, rfl, _, rfl⟩
              all_goals
                have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid rfl)
                have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
                by_cases hid₀ : P₀.id = aid
                · have hPe : P₀ = A_t := hwf.partialWF.abs_eq_of_findAbs? hfa hP₀ hid₀; subst hPe
                  exact ⟨_, List.mem_map.mpr ⟨_, hpΩ₁.symm.subset (.head _), rfl⟩, rfl, rfl⟩
                · have hrem := (List.mem_cons.mp (hpΩ.subset hP₀)).resolve_left fun h => hid₀ (h ▸ (findAbs?_id hfa).symm)
                  exact ⟨_, List.mem_map.mpr ⟨_, hpΩ₁.symm.subset (.tail _ hrem), rfl⟩, rfl, rfl⟩
          exact ⟨P', hP', hidP ▸ hpar ▸ hp1, hp2⟩
        innerIn_backed := fun C' hC' o r τ hm => by
          obtain ⟨C₀, hC₀, hid, _, hpar, hregs, _⟩ := hmem_back C' hC'
          obtain ⟨hr, hne, hbk⟩ := hwire.innerIn_backed C₀ hC₀ o r τ (hid ▸ hm)
          refine ⟨hregs ▸ hr, hne, ?_⟩
          have hfind_P : ∀ P₀ ∈ Ω.abs, ∃ P' ∈ Ω'.abs, P'.id = P₀.id ∧ P'.canEnd = P₀.canEnd ∧ P'.parents = P₀.parents := fun P₀ hP₀ => by
            cases t with
            | symHole _ => exact ⟨P₀, List.mem_map.mpr ⟨P₀, by rw [SymHole.write?_abs_eq hupd]; exact hP₀, rfl⟩, rfl, rfl, rfl⟩
            | absHole aid idx C_t =>
              rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C_t rfl) hleaf' hupd with
                ⟨A_t, ℓ_b, C_in, hfa, rfl, _, rfl⟩ | ⟨A_t, ℓ_b, C_in, hfa, rfl, _, rfl⟩
              all_goals
                have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid rfl)
                have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
                by_cases hid₀ : P₀.id = aid
                · have hPe : P₀ = A_t := hwf.partialWF.abs_eq_of_findAbs? hfa hP₀ hid₀; subst hPe
                  exact ⟨_, List.mem_map.mpr ⟨_, hpΩ₁.symm.subset (.head _), rfl⟩, rfl, rfl, rfl⟩
                · have hrem := (List.mem_cons.mp (hpΩ.subset hP₀)).resolve_left fun h => hid₀ (h ▸ (findAbs?_id hfa).symm)
                  exact ⟨_, List.mem_map.mpr ⟨_, hpΩ₁.symm.subset (.tail _ hrem), rfl⟩, rfl, rfl, rfl⟩
          rcases hbk with ⟨P₀, hP₀, hp1, ℓ₀, v₀, ty₀, hm₀, hpt₀, hhb₀, hio₀, hrest₀⟩ | ⟨M₀, hM₀, hp1, hcM⟩
          · left; cases t with
            | symHole _ =>
              have hP' : { P₀ with entries := stepE P₀.entries } ∈ Ω'.abs := List.mem_map.mpr ⟨P₀, by rw [SymHole.write?_abs_eq hupd]; exact hP₀, rfl⟩
              have hm' : .borrowMut ℓ₀ v₀ ∈ stepE P₀.entries := List.mem_flatMap.mpr ⟨.borrowMut ℓ₀ v₀, hm₀, by
                cases hp : pred (.borrowMut ℓ₀ v₀) with | false => simp [hp] | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno⟩
              exact ⟨_, hP', hpar ▸ hp1, ℓ₀, v₀, ty₀, hm', hpt₀, hhb₀, henv_pres.1 ▸ hio₀, hrest₀⟩
            | absHole aid idx C_t =>
              rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C_t rfl) hleaf' hupd with
                ⟨A_t, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A_t, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩
              · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
                have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
                by_cases hid₀ : P₀.id = aid
                · have hPe : P₀ = A_t := hwf.partialWF.abs_eq_of_findAbs? hfa hP₀ hid₀; subst hPe
                  let P₁ := { A_t with entries := A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w)) }
                  have hP' : { P₁ with entries := stepE P₁.entries } ∈ Ω'.abs := List.mem_map.mpr ⟨P₁, hpΩ₁.symm.subset (.head _), rfl⟩
                  obtain ⟨k, _, hgk⟩ := List.mem_iff_getElem?.mp hm₀
                  by_cases hkx : k = idx
                  · subst hkx; rw [he₀] at hgk; injection hgk with hbm; injection hbm with rfl rfl
                    obtain ⟨v', hpl_w, hpt_w⟩ := habs_pt aid idx (.borrowMut ℓ_b C_in) rfl A_t hfa ℓ_b (C_in.plug v_old) he₀
                    simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hpl_w; rcases hpl_w with ⟨rfl, rfl⟩
                    have hm₁ : .borrowMut ℓ₀ v' ∈ P₁.entries := List.mem_of_getElem? (by simp [P₁, List.getElem?_set_self (List.getElem?_eq_some_iff.mp he₀).1])
                    have hm' : .borrowMut ℓ₀ v' ∈ stepE P₁.entries := List.mem_flatMap.mpr ⟨.borrowMut ℓ₀ v', hm₁, by
                      cases hp : pred (.borrowMut ℓ₀ v') with | false => simp [hp] | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno⟩
                    exact ⟨_, hP', hpar ▸ hp1, ℓ₀, v', ty₀, hm', hpt_w.trans hpt₀, hhb₀, henv_pres.1 ▸ hio₀, hrest₀⟩
                  · have hm₁ : .borrowMut ℓ₀ v₀ ∈ P₁.entries := List.mem_of_getElem? (by simp only [P₁]; rw [List.getElem?_set_ne _ _ (Ne.symm hkx)]; exact hgk)
                    have hm' : .borrowMut ℓ₀ v₀ ∈ stepE P₁.entries := List.mem_flatMap.mpr ⟨.borrowMut ℓ₀ v₀, hm₁, by
                      cases hp : pred (.borrowMut ℓ₀ v₀) with | false => simp [hp] | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno⟩
                    exact ⟨_, hP', hpar ▸ hp1, ℓ₀, v₀, ty₀, hm', hpt₀, hhb₀, henv_pres.1 ▸ hio₀, hrest₀⟩
                · have hrem := (List.mem_cons.mp (hpΩ.subset hP₀)).resolve_left fun h => hid₀ (h ▸ (findAbs?_id hfa).symm)
                  have hP' : { P₀ with entries := stepE P₀.entries } ∈ Ω'.abs := List.mem_map.mpr ⟨P₀, hpΩ₁.symm.subset (.tail _ hrem), rfl⟩
                  have hm' : .borrowMut ℓ₀ v₀ ∈ stepE P₀.entries := List.mem_flatMap.mpr ⟨.borrowMut ℓ₀ v₀, hm₀, by
                    cases hp : pred (.borrowMut ℓ₀ v₀) with | false => simp [hp] | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno⟩
                  exact ⟨_, hP', hpar ▸ hp1, ℓ₀, v₀, ty₀, hm', hpt₀, hhb₀, henv_pres.1 ▸ hio₀, hrest₀⟩
              · have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.loanShr ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
                have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
                by_cases hid₀ : P₀.id = aid
                · have hPe : P₀ = A_t := hwf.partialWF.abs_eq_of_findAbs? hfa hP₀ hid₀; subst hPe
                  let P₁ := { A_t with entries := A_t.entries.set idx (.loanShr ℓ_b (C_in.plug w)) }
                  have hP' : { P₁ with entries := stepE P₁.entries } ∈ Ω'.abs := List.mem_map.mpr ⟨P₁, hpΩ₁.symm.subset (.head _), rfl⟩
                  obtain ⟨k, _, hgk⟩ := List.mem_iff_getElem?.mp hm₀
                  have hkx : k ≠ idx := fun h => by subst h; rw [he₀] at hgk; cases hgk
                  have hm₁ : .borrowMut ℓ₀ v₀ ∈ P₁.entries := List.mem_of_getElem? (by simp only [P₁]; rw [List.getElem?_set_ne _ _ hkx]; exact hgk)
                  have hm' : .borrowMut ℓ₀ v₀ ∈ stepE P₁.entries := List.mem_flatMap.mpr ⟨.borrowMut ℓ₀ v₀, hm₁, by
                    cases hp : pred (.borrowMut ℓ₀ v₀) with | false => simp [hp] | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno⟩
                  exact ⟨_, hP', hpar ▸ hp1, ℓ₀, v₀, ty₀, hm', hpt₀, hhb₀, henv_pres.1 ▸ hio₀, hrest₀⟩
                · have hrem := (List.mem_cons.mp (hpΩ.subset hP₀)).resolve_left fun h => hid₀ (h ▸ (findAbs?_id hfa).symm)
                  have hP' : { P₀ with entries := stepE P₀.entries } ∈ Ω'.abs := List.mem_map.mpr ⟨P₀, hpΩ₁.symm.subset (.tail _ hrem), rfl⟩
                  have hm' : .borrowMut ℓ₀ v₀ ∈ stepE P₀.entries := List.mem_flatMap.mpr ⟨.borrowMut ℓ₀ v₀, hm₀, by
                    cases hp : pred (.borrowMut ℓ₀ v₀) with | false => simp [hp] | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno⟩
                  exact ⟨_, hP', hpar ▸ hp1, ℓ₀, v₀, ty₀, hm', hpt₀, hhb₀, henv_pres.1 ▸ hio₀, hrest₀⟩
          · right; obtain ⟨M', hM', hidM, hceM, _⟩ := hfind_P M₀ hM₀
            exact ⟨M', hM', hidM ▸ hpar ▸ hp1, hceM ▸ hcM⟩
        innerOut_backed := fun P' hP' o r τ hm => by
          obtain ⟨P₀, hP₀, hid, _, hpar, hregs, _⟩ := hmem_back P' hP'
          obtain ⟨hr, hne, hbk⟩ := hwire.innerOut_backed P₀ hP₀ o r τ (hid ▸ hm)
          refine ⟨hregs ▸ hr, hne, ?_⟩
          have hfind_P : ∀ A₀ ∈ Ω.abs, ∃ A' ∈ Ω'.abs, A'.id = A₀.id ∧ A'.canEnd = A₀.canEnd ∧
              ∀ ℓ ty_in, .loanMut ℓ ty_in ∈ A₀.entries → .loanMut ℓ ty_in ∈ A'.entries := fun A₀ hA₀ => by
            have hstep_lm : ∀ A₁ ∈ Ω₁.abs, (∀ ℓ ty_in, .loanMut ℓ ty_in ∈ A₀.entries → .loanMut ℓ ty_in ∈ A₁.entries) →
                ∃ A' ∈ Ω'.abs, A'.id = A₁.id ∧ A'.canEnd = A₁.canEnd ∧ ∀ ℓ ty_in, .loanMut ℓ ty_in ∈ A₀.entries → .loanMut ℓ ty_in ∈ A'.entries := fun A₁ hA₁ hmA =>
              ⟨_, List.mem_map.mpr ⟨A₁, hA₁, rfl⟩, rfl, rfl, fun ℓ ty_in hm0 => List.mem_flatMap.mpr ⟨.loanMut ℓ ty_in, hmA ℓ ty_in hm0, by
                cases hp : pred (.loanMut ℓ ty_in) with | false => simp [hp] | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno⟩⟩
            cases t with
            | symHole _ => exact hstep_lm A₀ (by rw [SymHole.write?_abs_eq hupd]; exact hA₀) (fun _ _ h => h)
            | absHole aid idx C_t =>
              rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C_t rfl) hleaf' hupd with
                ⟨A_t, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A_t, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩
              all_goals
                have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid rfl)
                have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
                by_cases hid₀ : A₀.id = aid
                · have hAe : A₀ = A_t := hwf.partialWF.abs_eq_of_findAbs? hfa hA₀ hid₀; subst hAe
                  refine hstep_lm _ (hpΩ₁.symm.subset (.head _)) fun ℓ ty_in hm0 => ?_
                  obtain ⟨k, _, hgk⟩ := List.mem_iff_getElem?.mp hm0
                  by_cases hkx : k = idx
                  · subst hkx; rw [he₀] at hgk; cases hgk
                  · exact List.mem_of_getElem? (by rw [List.getElem?_set_ne _ _ (Ne.symm hkx)]; exact hgk)
                · have hrem := (List.mem_cons.mp (hpΩ.subset hA₀)).resolve_left fun h => hid₀ (h ▸ (findAbs?_id hfa).symm)
                  exact hstep_lm A₀ (hpΩ₁.symm.subset (.tail _ hrem)) (fun _ _ h => h)
          rcases hbk with ⟨A₀, hA₀, hp1, ℓ, ty_in, hm₀, hhb, hio, hrest⟩ | ⟨M₀, hM₀, hp1, hcM⟩
          · obtain ⟨A', hA', hidA, _, hmA⟩ := hfind_P A₀ hA₀
            exact Or.inl ⟨A', hA', hidA ▸ hpar ▸ hp1, ℓ, ty_in, hmA ℓ ty_in hm₀, hhb, henv_pres.1 ▸ hio, hrest⟩
          · obtain ⟨M', hM', hidM, hceM, _⟩ := hfind_P M₀ hM₀
            exact Or.inr ⟨M', hM', hidM ▸ hpar ▸ hp1, hceM ▸ hcM⟩
        loanMut_origin_ty_compat := fun A₁ hA₁ ℓ₁ ty₁ hm₁ A₂ hA₂ ℓ₂ ty₂ hm₂ hio r τ₁ τ₂ hg1 hg2 => by
          obtain ⟨A₁₀, hA₁₀, _, _, _, _, heb1⟩ := hmem_back A₁ hA₁; obtain ⟨A₂₀, hA₂₀, _, _, _, _, heb2⟩ := hmem_back A₂ hA₂
          have hm₁₀ : .loanMut ℓ₁ ty₁ ∈ A₁₀.entries := by rcases heb1 _ hm₁ with h | ⟨_, _, _, hno⟩ | ⟨_, _, _, _, _, _, _, hno⟩ | ⟨_, _, _, _, _, _, _, hno⟩ <;> first | exact h | cases hno
          have hm₂₀ : .loanMut ℓ₂ ty₂ ∈ A₂₀.entries := by rcases heb2 _ hm₂ with h | ⟨_, _, _, hno⟩ | ⟨_, _, _, _, _, _, _, hno⟩ | ⟨_, _, _, _, _, _, _, hno⟩ <;> first | exact h | cases hno
          exact hwire.loanMut_origin_ty_compat A₁₀ hA₁₀ ℓ₁ ty₁ hm₁₀ A₂₀ hA₂₀ ℓ₂ ty₂ hm₂₀ (by simpa [henv_pres.1] using hio) r τ₁ τ₂ hg1 hg2
        borrowMut_origin_inj := fun A' hA' hc' ℓ₁ v₁ ty₁ hm₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ hm₂ hpt₂ htb₂ hne => by
          obtain ⟨A₀, hA₀, _, hce₀, _, _, heb⟩ := hmem_back A' hA'; rw [henv_pres.1]
          have hmap_bm : ∀ ℓ v ty, .borrowMut ℓ v ∈ A'.entries → v.absBorrowMutPointeeTy? = some ty →
              ∃ v₀, .borrowMut ℓ v₀ ∈ A₀.entries ∧ v₀.absBorrowMutPointeeTy? = some ty := fun ℓ v ty hm hpt => by
            rcases heb _ hm with h0 | ⟨_, _, _, hno⟩ | ⟨aid, idx, ℓ_b, C_in, rfl, _, hm₀, heq⟩ | ⟨_, _, _, _, _, _, _, hno⟩
            · exact ⟨v, h0, hpt⟩
            · cases hno
            · injection heq with rfl rfl
              obtain ⟨v', hpl_w, hpt_w⟩ := habs_pt aid idx (.borrowMut ℓ_b C_in) rfl A₀ (abs_find_of_mem_nodup hwf.allUniqueAbs hA₀) ℓ_b (C_in.plug v_old) hm₀
              simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hpl_w; rcases hpl_w with ⟨rfl, rfl⟩
              exact ⟨C_in.plug v_old, List.mem_of_getElem? hm₀, hpt_w.symm.trans hpt⟩
            · cases hno
          obtain ⟨v₁₀, hm₁₀, hpt₁₀⟩ := hmap_bm ℓ₁ v₁ ty₁ hm₁ hpt₁
          obtain ⟨v₂₀, hm₂₀, hpt₂₀⟩ := hmap_bm ℓ₂ v₂ ty₂ hm₂ hpt₂
          exact hwire.borrowMut_origin_inj A₀ hA₀ (hce₀ ▸ hc') ℓ₁ v₁₀ ty₁ hm₁₀ hpt₁₀ htb₁ ℓ₂ v₂₀ ty₂ hm₂₀ hpt₂₀ htb₂ hne
        innerOut_unsplit_complete_exact := fun A_o' hAo' ℓ ty_in hm htb r τ hne hcr hgb ⟨P₀', hP₀', hp₀, hr₀⟩ => by
          obtain ⟨A_o, hAo, hidA, _, _, _, heb⟩ := hmem_back A_o' hAo'
          obtain ⟨P₀, hP₀, _, _, hpP, hregP, _⟩ := hmem_back P₀' hP₀'
          have hm₀ : .loanMut ℓ ty_in ∈ A_o.entries := by rcases heb _ hm with h | ⟨_, _, _, hno⟩ | ⟨_, _, _, _, _, _, _, hno⟩ | ⟨_, _, _, _, _, _, _, hno⟩ <;> first | exact h | cases hno
          obtain ⟨P_t, hPt, hp_t, hr_t, hin_t, hex_t⟩ := hwire.innerOut_unsplit_complete_exact A_o hAo ℓ ty_in hm₀ htb r τ hne hcr hgb ⟨P₀, hP₀, hidA ▸ hpP ▸ hp₀, hregP ▸ hr₀⟩
          obtain ⟨P_t', hPt', hidPt, _, hparPt, hregPt, _⟩ : ∃ P_t' ∈ Ω'.abs, P_t'.id = P_t.id ∧ P_t'.canEnd = P_t.canEnd ∧ P_t'.parents = P_t.parents ∧ P_t'.regions = P_t.regions ∧ True := by
            cases t with
            | symHole _ => exact ⟨_, List.mem_map.mpr ⟨P_t, by rw [SymHole.write?_abs_eq hupd]; exact hPt, rfl⟩, rfl, rfl, rfl, rfl, trivial⟩
            | absHole aid idx C_t =>
              rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C_t rfl) hleaf' hupd with
                ⟨A_t, ℓ_b, C_in, hfa, rfl, _, rfl⟩ | ⟨A_t, ℓ_b, C_in, hfa, rfl, _, rfl⟩
              all_goals
                have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid rfl)
                have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
                by_cases hid₀ : P_t.id = aid
                · have hPe : P_t = A_t := hwf.partialWF.abs_eq_of_findAbs? hfa hPt hid₀; subst hPe
                  exact ⟨_, List.mem_map.mpr ⟨_, hpΩ₁.symm.subset (.head _), rfl⟩, rfl, rfl, rfl, rfl, trivial⟩
                · have hrem := (List.mem_cons.mp (hpΩ.subset hPt)).resolve_left fun h => hid₀ (h ▸ (findAbs?_id hfa).symm)
                  exact ⟨_, List.mem_map.mpr ⟨_, hpΩ₁.symm.subset (.tail _ hrem), rfl⟩, rfl, rfl, rfl, rfl, trivial⟩
          exact ⟨P_t', hPt', hidA ▸ hparPt ▸ hp_t, hregPt ▸ hr_t, by simpa [henv_pres.1, hidPt] using hin_t, fun τ₀ h₀ => hex_t τ₀ (by simpa [henv_pres.1, hidPt] using h₀)⟩
        innerIn_unreleased_complete_exact := fun P' hP' hcP' ℓ v₀ ty₀ hm hpt htb r τ hne hcr hgb ⟨C₀', hC₀', hp₀, hr₀⟩ => by
          obtain ⟨P, hP, hidP, hceP, _, _, heb⟩ := hmem_back P' hP'
          obtain ⟨C₀, hC₀, _, _, hpC, hregC, _⟩ := hmem_back C₀' hC₀'
          obtain ⟨v_old_p, hm₀, hpt₀⟩ : ∃ v_old_p, .borrowMut ℓ v_old_p ∈ P.entries ∧ v_old_p.absBorrowMutPointeeTy? = some ty₀ := by
            rcases heb _ hm with h0 | ⟨_, _, _, hno⟩ | ⟨aid, idx, ℓ_b, C_in, rfl, _, hm_idx, heq⟩ | ⟨_, _, _, _, _, _, _, hno⟩
            · exact ⟨v₀, h0, hpt⟩
            · cases hno
            · injection heq with rfl rfl
              obtain ⟨v', hpl_w, hpt_w⟩ := habs_pt aid idx (.borrowMut ℓ_b C_in) rfl P (abs_find_of_mem_nodup hwf.allUniqueAbs hP) ℓ_b (C_in.plug v_old) hm_idx
              simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hpl_w; rcases hpl_w with ⟨rfl, rfl⟩
              exact ⟨C_in.plug v_old, List.mem_of_getElem? hm_idx, hpt_w.symm.trans hpt⟩
            · cases hno
          obtain ⟨C_t, hCt, hp_t, hr_t, hin_t, hex_t⟩ := hwire.innerIn_unreleased_complete_exact P hP (hceP ▸ hcP') ℓ v_old_p ty₀ hm₀ hpt₀ htb r τ hne hcr hgb ⟨C₀, hC₀, hidP ▸ hpC ▸ hp₀, hregC ▸ hr₀⟩
          obtain ⟨C_t', hCt', hidCt, _, hparCt, hregCt, _⟩ : ∃ C_t' ∈ Ω'.abs, C_t'.id = C_t.id ∧ C_t'.canEnd = C_t.canEnd ∧ C_t'.parents = C_t.parents ∧ C_t'.regions = C_t.regions ∧ True := by
            cases t with
            | symHole _ => exact ⟨_, List.mem_map.mpr ⟨C_t, by rw [SymHole.write?_abs_eq hupd]; exact hCt, rfl⟩, rfl, rfl, rfl, rfl, trivial⟩
            | absHole aid idx C_t₀ =>
              rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C_t₀ rfl) hleaf' hupd with
                ⟨A_t, ℓ_b, C_in, hfa, rfl, _, rfl⟩ | ⟨A_t, ℓ_b, C_in, hfa, rfl, _, rfl⟩
              all_goals
                have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? _ hfa (huniq aid rfl)
                have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
                by_cases hid₀ : C_t.id = aid
                · have hCe : C_t = A_t := hwf.partialWF.abs_eq_of_findAbs? hfa hCt hid₀; subst hCe
                  exact ⟨_, List.mem_map.mpr ⟨_, hpΩ₁.symm.subset (.head _), rfl⟩, rfl, rfl, rfl, rfl, trivial⟩
                · have hrem := (List.mem_cons.mp (hpΩ.subset hCt)).resolve_left fun h => hid₀ (h ▸ (findAbs?_id hfa).symm)
                  exact ⟨_, List.mem_map.mpr ⟨_, hpΩ₁.symm.subset (.tail _ hrem), rfl⟩, rfl, rfl, rfl, rfl, trivial⟩
          exact ⟨C_t', hCt', hidP ▸ hparCt ▸ hp_t, hregCt ▸ hr_t, by simpa [henv_pres.1, hidCt] using hin_t, fun τ₀ h₀ => hex_t τ₀ (by simpa [henv_pres.1, hidCt] using h₀)⟩ }
    have hpin_all' : AllShrRefLoansPinned Ω' Γ_symB' wit.S wit.L (ledger'.entries.map (·.snap)) wit.complSyms := by
      have hpl := val_plug_inv_props hnl_o hw_nl hnbsr_o hw_nbsr hnbm_o hw_nbm
      refine ⟨fun x v' hx' ℓ hlr => ?_, fun u v' hu' ℓ hlr => ?_, fun A' hA' e' he' ℓ hlr => ?_, hpinB', ?_⟩
      · obtain ⟨v, hx, hrel⟩ := hslot_map_all.1 x v' hx'
        rcases hrel with rfl | ⟨C, rfl, rfl⟩
        · exact hpin_all.1 x v hx ℓ hlr
        · exact hpin_all.1 x (C.plug v_old) hx ℓ (by simpa [(hpl C).2.1 ℓ, (hpl C).2.2.1 ℓ] using hlr)
      · obtain ⟨v, hu, hrel⟩ := hslot_map_all.2 u v' hu'
        rcases hrel with rfl | ⟨C, rfl, rfl⟩
        · exact hpin_all.2.1 u v hu ℓ hlr
        · exact hpin_all.2.1 u (C.plug v_old) hu ℓ (by simpa [(hpl C).2.1 ℓ, (hpl C).2.2.1 ℓ] using hlr)
      · obtain ⟨A₀, hA₀, _, _, _, _, heb⟩ := hmem_back A' hA'
        rcases heb e' he' with hm | ⟨_, _, _, rfl⟩ | ⟨_, _, ℓ_b, C_in, _, _, hm₀, rfl⟩ | ⟨_, _, ℓ_b, C_in, _, _, hm₀, rfl⟩
        · exact hpin_all.2.2.1 A₀ hA₀ e' hm ℓ hlr
        · simp [AbsProjEntry.containsLoanShr, AbsProjEntry.containsBorrowShrRes] at hlr
        · exact hpin_all.2.2.1 A₀ hA₀ _ (List.mem_of_getElem? hm₀) ℓ (by simpa [AbsProjEntry.containsLoanShr, AbsProjEntry.containsBorrowShrRes, (hpl C_in).2.1 ℓ, (hpl C_in).2.2.1 ℓ] using hlr)
        · exact hpin_all.2.2.1 A₀ hA₀ _ (List.mem_of_getElem? hm₀) ℓ (by simpa [AbsProjEntry.containsLoanShr, AbsProjEntry.containsBorrowShrRes, (hpl C_in).2.1 ℓ, (hpl C_in).2.2.1 ℓ] using hlr)
      · intro sn hsn ℓ hlr
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hsn
        obtain ⟨⟨e, he⟩, _, rfl⟩ := List.mem_map.mp he'
        have hi := hupdSnap_inv e.snap
        exact hpin_all.2.2.2.2 e.snap (List.mem_map_of_mem he) ℓ (by simpa [hi.1 ℓ, hi.2 ℓ] using hlr)
    have huns' : UnsizeReadyInv sc.ctx slotRes' wit.L wit.U Ω' := by
      refine ⟨fun ℓ e₁ e₂ len hact hU heq her a₁ a₂ hlen hcast => ?_,
        fun ℓ_arr e_arr len_arr hm_arr hU A' hA' => ?_,
        fun ℓ e_arr len_arr n hm hU => huns.2.2.1 ℓ e_arr len_arr n (hhas_m ℓ (.array e_arr len_arr) hm) hU,
        fun ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ h1 h2 => huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ (hhas_m _ _ h1) (hhas_m _ _ h2)⟩
      · rw [hslot_loan, hslot_loan]; exact huns.1 ℓ e₁ e₂ len (hloans_sub ℓ hact) hU heq her a₁ a₂ hlen hcast
      · obtain ⟨A₀, hA₀, _, _, _, _, heb⟩ := hmem_back A' hA'
        have h0 := huns.2.1 ℓ_arr e_arr len_arr (hhas_m _ _ hm_arr) hU A₀ hA₀
        refine ⟨fun ℓ' ty e_sl hm hsl => ?_, fun ℓ' v' τ e_sl hm hpt hsl => ?_⟩
        · rcases heb _ hm with hm0 | ⟨_, _, _, hno⟩ | ⟨_, _, _, _, _, _, _, hno⟩ | ⟨_, _, _, _, _, _, _, hno⟩ <;> try cases hno
          exact h0.1 ℓ' ty e_sl hm0 hsl
        · rcases heb _ hm with hm0 | ⟨_, _, _, hno⟩ | ⟨aid, idx, ℓ_b, C_in, rfl, rfl, hm₀, heq_e⟩ | ⟨_, _, _, _, _, _, _, hno⟩ <;> try cases hno
          · exact h0.2 ℓ' v' τ e_sl hm0 hpt hsl
          · injection heq_e with rfl rfl
            obtain ⟨v'', hpl_w, hpt_w⟩ := habs_pt aid idx (.borrowMut ℓ_b C_in) rfl A₀ (abs_find_of_mem_nodup hwf.allUniqueAbs hA₀) ℓ_b (C_in.plug v_old) hm₀
            simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hpl_w; rcases hpl_w with ⟨rfl, rfl⟩
            exact h0.2 ℓ' (C_in.plug v_old) τ e_sl (List.mem_of_getElem? hm₀) (hpt_w.symm.trans hpt) hsl
    have hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω' Γ' Γ_symB' vals_symB' env' := by
      refine ⟨fun s hs τ => ?_, fun ℓ ty hst => ?_, fun σ_b e hΩ' hg' => ?_⟩
      · rcases hall_syms_back s hs with hm | hΩ
        · simp [vals_symB', hm]
        · have hns : s ∉ σs := fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mp hΩ)
          exact (hvalsB_ns s hns τ).trans ((hsbLeaf.1 s hΩ τ).trans (henv_pres.2.2.2.1 s hns τ).symm)
      · exact (hvalsB_stat ℓ ty).trans ((hsbLeaf.2.1 ℓ ty (by simpa [SymState.getStaticLoan?, hstat_eq] using hst)).trans (henv_pres.2.2.2.2 ℓ ty).symm)
      · rcases hcontains_symB_back σ_b hΩ' with hm | ⟨hns, hΩ⟩
        · exact ⟨fun s τ₀ hs => hsbPlain_w σ_b e s τ₀ hm hΩ' hg' (Or.inl hs),
            fun s τ₀ hs => hsbPlain_w σ_b e s τ₀ hm hΩ' hg' (Or.inr hs)⟩
        · have hg0 : wit.Γ_symB.get? σ_b = some e := (hpres_ns σ_b hns).2.symm.trans hg'
          have hcs_e := hnot_valSym σ_b e hΩ hg0; have hb0 := hsbLeaf.2.2 σ_b e hΩ hg0
          refine ⟨fun s τ₀ hs => ?_, fun s τ₀ hs => ?_⟩
          · have hne : s ∉ σs := fun hm => by have := inshr_symValContainsSymTy_to_upper hs; have := sb_containsSymTy_containsSym (inshr_symValContainsSymTy_of_upper this); rw [(hcs_e s hm).1] at this; cases this
            rcases hb0.1 s τ₀ hs with ⟨H, hres, a_hi, a_l1, hb, hv, hrel⟩ | ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, hsl, harr, hl, hc, hrel⟩
            · exact Or.inl ⟨H, hres, a_hi, a_l1, (hpres_ns s hne).1 ▸ hb, (hvalsB_ns s hne τ₀).trans hv, hrel⟩
            · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, (hpres_ns s hne).1 ▸ hb, (hvalsB_ns s hne _).trans hsl, (hvalsB_ns s hne _).trans harr, hl, hc, hrel⟩
          · have hne : s ∉ σs := fun hm => by have := hs.containsPlainSym; rw [(hcs_e s hm).2] at this; cases this
            rcases hb0.2 s τ₀ hs with ⟨H, hres, a_hi, a_l1, hb, hv, hrel⟩ | ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, hsl, harr, hl, hc, hrel⟩
            · exact Or.inl ⟨H, hres, a_hi, a_l1, (hpres_ns s hne).1 ▸ hb, (hvalsB_ns s hne τ₀).trans hv, hrel⟩
            · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, (hpres_ns s hne).1 ▸ hb, (hvalsB_ns s hne _).trans hsl, (hvalsB_ns s hne _).trans harr, hl, hc, hrel⟩
    iintro ⟨Hloc', Han', Hpoly', HanonMut', Hbdp', Hdag1, HshrDag1, Hbag', Hled, HabsLed, Hstat, Hdyn, Hcomp⟩
    ihave Hdag' := hdag_lift Γ' Γ_symB' $$ Hdag1
    ihave HshrDag' := InterpAbsShrDagEager_expandProjEntries pred rep hpred hrep hnd₁_abs $$ HshrDag1
    obtain ⟨dynStatRes', hdyn_tr⟩ := wit.dynStatRes.transport_congr (vals₂ := env'.vals) (Ω₂ := Ω')
      (fun ℓ ty hst _ => by simpa [SymState.getStaticLoan?, hstat_eq] using hst)
      (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun p e _ => (henv_pres.2.2.2.2 p.1 p.2).trans e.hstat)
    have hloc_eq : Ω'.locals = Ω₁.locals := rfl; have han_eq : Ω'.anons = Ω₁.anons := rfl
    let wit' : CharonStateWit sc γt Ω' env' :=
      { wit with
        Γ := Γ', Γ_symB := Γ_symB', Γ_symB_free := Γ_symB', vals_symB := vals_symB'
        F_abs := F_abs', F_abs_free := F_abs_free', slotRes := slotRes', slotResWit := none, callShrBag := callShrBag'
        ledger := ledger', localShrSide := localShrSide', absLedger := absLedger', statRes := statRes', dynStatRes := dynStatRes'
        callShrBagRetPinned := fun w hw p hp => wit.callShrBagRetPinned w (by simp only [callShrBag', CallShrWandsBag.remapProjExpand, List.mem_map] at hw; rcases hw with ⟨w₀, hw₀, rfl⟩; exact hw₀) p hp
        callShrBagParkedPinned := fun w hw p hp => by
          simp only [callShrBag', CallShrWandsBag.remapProjExpand, List.mem_map] at hw
          rcases hw with ⟨w₀, hw₀, rfl⟩; simp only [List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
          have hkeep := wit.callShrBagParkedPinned w₀ hw₀ p₀ hp₀
          by_cases hc : p₀.isCancelled = true
          · simp [hc, hkeep]
          · simp only [hc, Bool.not_false, ↓reduceIte]; cases Ω₁.findAbs? p₀.aid <;> exact hkeep }
    iexists wit'; unfold CharonStateInterpBody
    isplitr; · { ipureintro; exact hwf' }
    isplitr; · { ipureintro; exact hcoh' }
    isplitr; · { ipureintro; exact hinj' }
    isplitr; · { ipureintro; exact ⟨hwire', hpin_all', huns', hsbLeaf', hqret', hlocSide', habsSide', hsbFree', hfAbsFree', hextPin'⟩ }
    isplitr; · { iexact Hsglob }
    isplitl [Hloc']; · { rw [OwnLocalSlots_congr_abs _ _ _ _ _ _ _ _ _ _ _ _ _ _ hloc_eq]; iexact Hloc' }
    isplitl [Han']; · { rw [OwnAnonSlots_congr_abs _ _ _ _ _ _ _ _ _ _ han_eq]; iexact Han' }
    isplitl [Hpoly']; · { iexact Hpoly' }
    isplitl [HanonMut']; · { iexact HanonMut' }
    isplitr; · { iapply (boxDerefPtrCoherence_congr_abs sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon hloc_eq han_eq); iexact Hbdp' }
    isplitl [Hdag']; · { iexact Hdag' }
    isplitl [HshrDag']; · { iexact HshrDag' }
    isplitl [Hbag']; · { iexact Hbag' }
    isplitl [Hled]; · { iapply hLed; iexact Hled }
    isplitl [HabsLed]; · { iapply hAbsLed; iexact HabsLed }
    isplitl [Hstat]; · { iexact Hstat }
    isplitl [Hdyn]; · { iapply hdyn_tr; iexact Hdyn }
    isplitl [Hcomp]; · { unfold ComplSymsTokBag; refine (expandCore_bigSepL_mono_mem fun s hs => ?_) $$ Hcomp; unfold ComplSymTokEntry; rw [(hpres_ns s fun hm => (hnot_comp s hm).1 hs).2] }
    iframe Hlb Hret
  have hctx_Γ_ΓB : ∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
      (∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) →
      (∀ x v, Ω.getLocal? x = some (.live v) → ∀ s, v.containsSym s = true → Γ'.get? s = wit.Γ.get? s) ∧
      (∀ x v, Ω.getLocal? x = some (.live v) → ∀ s, v.containsSymB s = true → Γ_symB'.get? s = wit.Γ_symB.get? s) ∧
      (∀ u v, Ω.getAnon? u = some v → ∀ s, v.containsSym s = true → Γ'.get? s = wit.Γ.get? s) ∧
      (∀ u v, Ω.getAnon? u = some v → ∀ s, v.containsSymB s = true → Γ_symB'.get? s = wit.Γ_symB.get? s) ∧
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ s, e.containsSym s = true → Γ'.get? s = wit.Γ.get? s) ∧
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ s, ovsAbsEntryContainsSymB e s = true → Γ_symB'.get? s = wit.Γ_symB.get? s) := fun Γ' Γ_symB' hpr =>
    ⟨fun x v hx s hs => (hctx_pres Γ' Γ_symB' hpr s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, hx, hs⟩))).1,
     fun x v hx s hs => (hctx_pres Γ' Γ_symB' hpr s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB v hs⟩))).2,
     fun u v hu s hs => (hctx_pres Γ' Γ_symB' hpr s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, hu, hs⟩)))).1,
     fun u v hu s hs => (hctx_pres Γ' Γ_symB' hpr s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB v hs⟩)))).2,
     fun A hA e he s hs => (hctx_pres Γ' Γ_symB' hpr s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hs⟩⟩)))).1,
     fun A hA e he s hs => (hctx_pres Γ' Γ_symB' hpr s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs⟩)))).2⟩
  have hsymB_ext_fn : ∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
      (∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) →
      ∀ s e, Ω.containsSymB s → wit.Γ_symB.get? s = some e →
        (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → wit.L ℓ = wit.L ℓ) ∧
        (∀ s', (e.valSym.containsSym s' = true ∨ e.inner.containsPlainSym s' = true) → Γ'.get? s' = wit.Γ.get? s') ∧
        (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨ e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → wit.S.get? (wit.L ℓ) = wit.S.get? (wit.L ℓ)) :=
    fun _ _ hpr s e hcs hg => ⟨fun _ _ => rfl, fun s' hs' => (hpr s' fun hm => by
      rcases hs' with h1 | h2
      · rw [(hnot_valSym s e hcs hg s' hm).1] at h1; cases h1
      · rw [(hnot_valSym s e hcs hg s' hm).2] at h2; cases h2).1, fun _ _ => rfl⟩
  have hsymB_ext_fn_free : ∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
      (∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) →
      ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ s entry, ovsAbsEntryContainsSymB e s = true → wit.Γ_symB_free.get? s = some entry →
        (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) → wit.L ℓ = wit.L ℓ) ∧
        (∀ s', (entry.valSym.containsSym s' = true ∨ entry.inner.containsPlainSym s' = true) → Γ'.get? s' = wit.Γ.get? s') ∧
        (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true ∨ entry.inner.containsLoanShr ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) → wit.S.get? (wit.L ℓ) = wit.S.get? (wit.L ℓ)) :=
    fun Γ' Γ_symB' hpr A hA e he s entry hs hg => hsymB_ext_fn Γ' Γ_symB' hpr s entry
      (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, by cases e with | borrowMut _ _ | loanShr _ _ | projBorrows _ _ _ => exact hs | _ => cases hs⟩⟩))
      ((hsymBFree_all s).symm.trans hg)
  let updSnap (sn : SymVal) : SymVal :=
    if h : ∃ C_sub : SymValCtx, sn = C_sub.plug v_old ∧ ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms
    then (Classical.choose h).plug w else sn
  have hupdSnap_inv : ∀ sn,
      (∀ ℓ, (updSnap sn).containsLoanShr ℓ = sn.containsLoanShr ℓ) ∧
      (∀ ℓ, (updSnap sn).containsBorrowShrRes ℓ = sn.containsBorrowShrRes ℓ) := fun sn => by
    dsimp only [updSnap]; split
    · rename_i h; obtain ⟨h1, _⟩ := Classical.choose_spec h
      have hpl := val_plug_inv_props hnl_o hw_nl hnbsr_o hw_nbsr hnbm_o hw_nbm (Classical.choose h)
      exact ⟨fun ℓ => by conv_rhs => rw [h1]; exact (hpl.2.1 ℓ), fun ℓ => by conv_rhs => rw [h1]; exact (hpl.2.2.1 ℓ)⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  have hledger_ownsSnap_of_eq : ∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
      (∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) →
      (∀ (hv : v_old.hasNoSymB = true), ∀ s, w.containsSym s = true → Γ'.get? s = (hval_pure hv).choose.get? s) →
      ∀ (e_led : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω wit.F_loc wit.F_anon wit.F_abs wit.complSyms) (he : e_led ∈ wit.ledger.entries),
        e_led.pin.ownsSnap = true →
        ∀ (L'' : LLBC.Loan → LLBC.Loan) (Γ'' : SymValTypedEnv T GF Eff pc) (ΓB'' : SymBValEnv) (S'' : ShrLoanPin T GF Eff pc),
          (∀ ℓ, (updSnap e_led.snap).containsLoan ℓ = true → L'' ℓ = wit.L ℓ) →
          (∀ σ, (updSnap e_led.snap).containsSym σ = true → Γ''.get? σ = Γ'.get? σ) →
          (∀ σ, (updSnap e_led.snap).containsSymB σ = true → ΓB''.get? σ = Γ_symB'.get? σ) →
          (∀ ℓ, ((updSnap e_led.snap).containsLoanShr ℓ = true ∨ (updSnap e_led.snap).containsBorrowShrRes ℓ = true) → S''.get? (L'' ℓ) = wit.S.get? (wit.L ℓ)) →
          ∀ v', e_led.ownSnapRel v' ⊢@{IProp GF} OwnValLoanFrac sc.env L'' Γ'' ΓB'' S'' γt e_led.F_snap (updSnap e_led.snap) e_led.τ_snap v' := by
    intro Γ' Γ_symB' hpres hΓ_match e_led he hos L'' Γ'' ΓB'' S'' hL'' hΓ'' hΓB'' hS'' v'
    have hnob_snap : e_led.snap.hasNoSymB = true := hownsSnap_facts.1 e_led he hos
    dsimp only [updSnap]; split
    · rename_i h_sub
      obtain ⟨h_eq, h_syms⟩ := Classical.choose_spec h_sub
      generalize Classical.choose h_sub = C_sub at h_eq h_syms
      have hnbs := inshr_symVal_hasNoSymB_plug (h_eq ▸ hnob_snap)
      have hv_noB := hnbs.1
      have hC_noB : symBsInCtx C_sub = [] := hnbs.2
      obtain ⟨σ_v, rfl⟩ : ∃ σ_v, v_old = .sym σ_v τ_old := by
        rcases hleaf with ⟨σ_v, rfl⟩ | ⟨_, rfl⟩; exact ⟨σ_v, rfl⟩; simp [SymVal.hasNoSymB] at hv_noB
      obtain ⟨H_old, a_old_hi, hb_old⟩ := hsym_binds_old σ_v rfl
      have hL_old : ∀ ℓ, e_led.snap.containsLoan ℓ = true → L'' ℓ = wit.L ℓ := fun ℓ hl => by
        rw [h_eq] at hl; exact hL'' ℓ ((val_plug_inv_props hnl_o hw_nl hnbsr_o hw_nbsr hnbm_o hw_nbm C_sub).1 ℓ ▸ hl)
      have hB_old : ∀ s, e_led.snap.containsSymB s = true → ΓB''.get? s = wit.Γ_symB.get? s := fun s hs => by
        rw [sb_hasNoSymB_imp_containsSymB_false hnob_snap s] at hs; cases hs
      have hS_old : ∀ ℓ, (e_led.snap.containsLoanShr ℓ = true ∨ e_led.snap.containsBorrowShrRes ℓ = true) → S''.get? (L'' ℓ) = wit.S.get? (wit.L ℓ) := fun ℓ hor => by
        rw [h_eq] at hor; exact hS'' ℓ (by rcases hor with h1 | h2
          · left; exact (val_plug_inv_props hnl_o hw_nl hnbsr_o hw_nbsr hnbm_o hw_nbm C_sub).2.1 ℓ ▸ h1
          · right; exact (val_plug_inv_props hnl_o hw_nl hnbsr_o hw_nbsr hnbm_o hw_nbm C_sub).2.2.1 ℓ ▸ h2)
      let Γ_mid := Γ''.insert σ_v H_old a_old_hi
      have hctx_mid : ∀ s ∈ symsInCtx C_sub, Γ''.get? s = Γ_mid.get? s := fun s hs => by
        have hm_w : (C_sub.plug w).containsSym s = true := (mem_symsInVal_iff s _).mpr ((mem_symsInVal_plug C_sub w s).mpr (.inl hs))
        have hns_s : s ∉ σs := fun hm => hfresh_σs s hm (h_syms s hs)
        have heq_g : Γ''.get? s = wit.Γ.get? s := (hΓ'' s hm_w).trans (hpres s hns_s).1
        by_cases hsv : s = σ_v
        · subst hsv; obtain ⟨b₀, hg0, rfl, rfl⟩ := hb_old
          exact heq_g.trans (SymValTypedEnv.get?_insert_self Γ'' s H_old a_old_hi).symm
        · exact (SymValTypedEnv.get?_insert_ne Γ'' hsv H_old a_old_hi).symm
      have hΓ_old : ∀ s, e_led.snap.containsSym s = true → Γ_mid.get? s = wit.Γ.get? s := fun s hs => by
        rw [h_eq, mem_symsInVal_iff] at hs
        rcases (mem_symsInVal_plug C_sub (.sym σ_v τ_old) s).mp hs with hs_c | hs_v
        · have hm_w : (C_sub.plug w).containsSym s = true := (mem_symsInVal_iff s _).mpr ((mem_symsInVal_plug C_sub w s).mpr (.inl hs_c))
          have hns_s : s ∉ σs := fun hm => hfresh_σs s hm (h_syms s hs_c)
          exact (hctx_mid s hs_c).symm.trans ((hΓ'' s hm_w).trans (hpres s hns_s).1)
        · rw [← mem_symsInVal_iff] at hs_v; simp only [SymVal.containsSym, beq_iff_eq] at hs_v; subst hs_v
          obtain ⟨b₀, hg0, rfl, rfl⟩ := hb_old
          exact (SymValTypedEnv.get?_insert_self Γ'' s H_old a_old_hi).trans hg0.symm
      have hfold_frac : e_led.ownSnapRel v' ⊢@{IProp GF}
          OwnValLoanFrac sc.env L'' Γ_mid ΓB'' S'' γt e_led.F_snap (C_sub.plug (.sym σ_v τ_old)) e_led.τ_snap v' := by
        rw [← h_eq]; exact e_led.ownSnapToFrac L'' Γ_mid ΓB'' S'' hL_old hΓ_old hB_old hS_old v'
      refine hfold_frac.trans ?_
      rcases inshr_ctx_decomposeAtPred (fun ℓ₀ => S''.ownsSnapFn (L'' ℓ₀)) C_sub with hno_sub | ⟨C_out, C_in2, ℓ_own, hC_eq, _, hp_own⟩
      · refine (expand_focus_ctx_holeTy C_sub Γ_mid ΓB'' γt e_led.F_snap (.sym σ_v τ_old) e_led.τ_snap v' hno_sub).trans ?_
        iintro ⟨%τ_sub, %v_sub, %hs_sub, Hsub, Hwand⟩
        have heq_ty : (ovsStripPatternsCore τ_sub).eqUpToErasedRegions (ovsStripPatternsCore τ_old) = true :=
          (h_holeTy_all t τ_old (.sym σ_v τ_old) τ_sub hleaf' hread
            (Or.inr (Or.inr (Or.inl ⟨e_led, C_sub, he, h_eq, hs_sub⟩)))).1
        have htrans := (hval_pure hv_noB).choose_spec.2.2.2.2 Γ_mid Γ'' (e_led.F_snap.atCtx C_sub) τ_sub v_sub heq_ty
          (fun s hs => by simp only [SymVal.containsSym, beq_iff_eq] at hs; subst hs; obtain ⟨_, hg0, rfl, rfl⟩ := hb_old; exact (SymValTypedEnv.get?_insert_self Γ'' s H_old a_old_hi).trans hg0.symm)
          (fun s hs => (hΓ'' s ((mem_symsInVal_iff s _).mpr ((mem_symsInVal_plug C_sub w s).mpr (.inr ((mem_symsInVal_iff s w).mp hs))))).trans (hΓ_match hv_noB s hs))
        ihave Hsub' := htrans $$ Hsub
        iapply Hwand $$ %Γ'' %ΓB'' %w [] Hsub'
        ipureintro; exact ⟨hctx_mid, (fun _ h => by simp [hC_noB] at h), (fun _ _ h => by simp [hC_noB] at h), hno_sub, Or.inr hw_nsl⟩
      · rw [hC_eq]
        refine inshr_ownsSnap_replace_fwd_any sc.env L'' S'' γt Γ_mid Γ'' ΓB'' (.sym σ_v τ_old) w hw_nsl
          C_out C_in2 ℓ_own hp_own (fun s hs => (hctx_mid s (by rw [hC_eq, ← (symsInCtx_comp_perm C_out (.loanShr ℓ_own C_in2)).mem_iff, List.mem_append]; exact .inl hs)).symm)
          (fun _ _ h => by rw [hC_eq, ← (symBsInCtx_comp_perm C_out (.loanShr ℓ_own C_in2)).mem_iff, List.mem_append, hC_noB] at h; cases h)
          e_led.F_snap e_led.τ_snap v'
    · exact e_led.ownSnapToFrac L'' Γ'' ΓB'' S'' hL''
        (fun s hs => (hΓ'' s hs).trans (hpres s fun hm => False.elim (by rw [(hsnap_fresh e_led he s hm).1] at hs; cases hs)))
        (fun s hs => by rw [sb_hasNoSymB_imp_containsSymB_false hnob_snap s] at hs; cases hs) hS'' v'
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
  have hdag0_repack : ([∗list] A ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec := by
    iintro Hl; unfold InterpAbsDag; isplitr; · { ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩ }; iexact Hl
  ihave Hdag0 := hdag0_repack $$ HdagL
  have hproj₁ : ProjSlotTyCoherent Ω₁ := projSlotTyCoherent_replaceTarget_any hfresh_σs hleaf' hw_uniq_symB hw_fun_symB hread huniq hnonHole hupd hcoh_d
  have hdag1_sym : ∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
      t.insideAbs = false →
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ⊢@{IProp GF}
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs
          Ω₁ (env_exec.withVals (fun _ => env'.vals)) := by
    intro Γ' Γ_symB' hna
    have hΩ₁_abs : Ω₁.abs = Ω.abs := by cases t with | symHole _ => exact SymHole.write?_abs_eq hupd | absHole _ _ _ => simp [SymLoanTarget.insideAbs] at hna
    have hmut_aux := habs_mut_compat₁ hmut_d
    refine (InterpAbsDag_congr_ctx Γ' Γ' Γ_symB' Γ_symB' wit.S wit.S (fun _ _ => rfl) (hsr_d.mono_active hloans₁_sub)).mp.comp ?_
    unfold InterpAbsDag; iintro ⟨%⟨hwc, hwe, hEv, _, _, _, hfr_0, hio_0, hwu_0, hru_0⟩, Hl⟩
    have hwc1 : EdgeResCtxWF Ω₁ wit.ectx := ⟨hΩ₁_abs ▸ hwc.1, hwc.2.1, fun P hP => by
        rw [hΩ₁_abs] at hP; obtain ⟨hnd, hiff⟩ := hwc.2.2.1 P hP
        exact ⟨hnd, fun cid => (hiff cid).trans ⟨fun ⟨C, hC, hc⟩ => ⟨C, hΩ₁_abs ▸ hC, hc⟩, fun ⟨C, hC, hc⟩ => ⟨C, hΩ₁_abs ▸ hC, hc⟩⟩⟩,
      fun P hP k hk => by rw [hΩ₁_abs] at hP; obtain ⟨h1, h2, h3⟩ := hwc.2.2.2.1 P hP k hk; exact ⟨h1, fun B hB => h2 B (hΩ₁_abs ▸ hB), fun B hB => h3 B (hΩ₁_abs ▸ hB)⟩,
      hΩ₁_abs ▸ hwc.2.2.2.2.1, hΩ₁_abs ▸ hwc.2.2.2.2.2.1,
      fun A hA B hB => hwc.2.2.2.2.2.2.1 A (hΩ₁_abs ▸ hA) B (hΩ₁_abs ▸ hB), fun aid ha => hwc.2.2.2.2.2.2.2 aid (hΩ₁_abs ▸ ha)⟩
    have hwe1 : HandoffEdgesWF Ω₁ wit.edges := fun e he => by simpa [HandoffEdgesWF, hΩ₁_abs] using hwe e he
    isplitr
    · ipureintro; refine ⟨hwc1, hwe1, hEv, hproj₁, hmut_aux, hsr_d.mono_active hloans₁_sub,
        fun aid ha => hfr_0 aid (by simpa [SymState.AbsIdFresh, hΩ₁_abs] using ha),
        fun ℓ hℓ => henv_pres.1 ▸ hio_0 ℓ (hloans₁_sub ℓ hℓ),
        fun A hA => hwu_0 A (hΩ₁_abs ▸ hA), fun A hA => hru_0 A (hΩ₁_abs ▸ hA)⟩
    · rw [hΩ₁_abs]; iapply (dag_bigSepL_congr fun A _ => (OwnAbsDagEntry_congr_ctx (Γ₂ := Γ') (Γ_symB₂ := Γ_symB') (S₂ := wit.S)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)).1.trans
        (OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env_exec.withVals (fun _ => env'.vals)) rfl))
      iexact Hl
  have hbag_tr : wit.callShrBag.inv ⊢@{IProp GF} (wit.callShrBag.remapProjExpand pred rep Ω₁).inv :=
    (wit.callShrBag.remapProjExpand_inv pred rep Ω₁).2
  have hsr_loan_all : ∀ ℓ ∈ Ω.allLoans, ∀ τ a, wit.slotRes (.loan ℓ) τ a ⊢@{IProp GF} slotRes' (.loan ℓ) τ a := fun _ _ _ _ => by
    rw [hslot_loan]; exact .rfl
  have hstat_eq₁ : ∀ ℓ, Ω₁.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := fun ℓ => by
    simpa [SymState.getStaticLoan?] using congrArg (fun m => Std.ExtTreeMap.getElem? m ℓ) hstat_eq
  ihave HanonMut' := anonMutPayloads_replaceTarget_any sc wit.L γt wit.slotRes slotRes' wit.U wit.anonTy? wit.anonApp?
    wit.llbcAnon wit.placePin pred rep hleaf' hwf.partialWF.uniqueSym hfresh_σs hnbm_o hw_nbm hnonHole hread hupd
    hstat_eq₁ hfind_v' henv_pres.2.2.2.1 henv_pres.2.2.2.2 henv_pres.1 hsr_loan_all h_hole_new h_hole_old
    (fun u₂ C₂ τ_u τ_sub ht_eq hu_ty hs_sub σ h_v =>
      (h_holeTy_all (.symHole (.anonHole u₂ C₂)) τ_old (.sym σ τ_old) τ_sub (Or.inl ⟨σ, rfl⟩)
        (by rw [← h_v, ← ht_eq]; exact hread) (Or.inr (Or.inl ⟨u₂, C₂, τ_u, rfl, hu_ty, hs_sub⟩))).2 σ rfl)
    hbr3 $$ HanonMut
  -- Helper to obtain the canonical `(Γ', Γ_symB')` and transport a single `OwnValLoanFrac` inside any context `C_hole`.
  have hctx_replace : ∀ (C_hole : SymValCtx) (F_top : BorShrFracMap) (τ_top : SymTy) (v_top : LLBCVal)
      (hC_syms : ∀ s ∈ symsInCtx C_hole, s ∈ Ω.allSyms)
      (hC_symBs : ∀ s ∈ symBsInCtx C_hole, Ω.containsSymB s)
      (hno_symB_owns : ∀ σ, v_old = .symB σ τ_old → ∀ ℓ, ctxEnclosesLoanShr ℓ C_hole = true → wit.S.ownsSnapFn (wit.L ℓ) = false)
      (halign_c : ∀ τ_sub, symValCtxHoleTy? sc.env.krate C_hole τ_top = some τ_sub →
        (ovsStripPatternsCore τ_sub).eqUpToErasedRegions (ovsStripPatternsCore τ_old) = true),
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_top (C_hole.plug v_old) τ_top v_top ⊢@{IProp GF}
        ∃ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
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
           (∀ o L' ℓ_p, valSymBShrFracSum o Γ_symB' L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p v_old) ∧
           (∀ s e, (Ω'.containsSymB s ∨ s ∈ wit.complSyms) → Γ_symB'.get? s = some e →
             (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
             (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true)) ∧
           (∀ (hv : v_old.hasNoSymB = true), ∀ s, w.containsSym s = true → Γ'.get? s = (hval_pure hv).choose.get? s)⌝ ∗
          OwnValLoanFrac sc.env wit.L Γ' Γ_symB' wit.S γt F_top (C_hole.plug w) τ_top v_top := by
    intro C_hole F_top τ_top v_top hC_syms hC_symBs hno_symB_owns halign_c
    rcases inshr_ctx_decomposeAtPred (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) C_hole with hno | ⟨C_out, C_sub, ℓ_own, hC_eq, _, hp_own⟩
    · refine (expand_focus_ctx_holeTy C_hole wit.Γ wit.Γ_symB γt F_top v_old τ_top v_top hno).trans ?_
      iintro ⟨%τ_sub, %v_sub, %hs_hole, Hsub, Hwand⟩
      have heq_ty := halign_c τ_sub hs_hole
      rcases hleaf with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
      · have hvp := hval_pure rfl
        let Γ_sym := hvp.choose
        obtain ⟨hpr_s, hsy_w, hsyB_f, hsb_s, htr_sym⟩ := hvp.choose_spec
        ihave Hsub' := htr_sym wit.Γ Γ_sym (F_top.atCtx C_hole) τ_sub v_sub heq_ty (fun _ _ => rfl) (fun _ _ => rfl) $$ Hsub
        iexists Γ_sym, wit.Γ_symB; isplitr
        · ipureintro; refine ⟨fun s hs => ⟨hpr_s s hs, rfl⟩, hsy_w, fun σ₀ τ_b hc => False.elim (hsyB_f σ₀ τ_b hc),
            fun σ_b e _ _ hm _ hg => absurd ((hnot_comp σ_b hm).2.symm.trans hg) (by simp),
            fun σ_b e hm _ hg => absurd ((hnot_comp σ_b hm).2.symm.trans hg) (by simp), hsb_s, ?_, fun _ _ _ => rfl⟩
          intro s e hc hg; rcases hc with hΩ' | hcm
          · rcases hcontains_symB_back s hΩ' with hm | ⟨_, hΩ⟩
            · exact absurd ((hnot_comp s hm).2.symm.trans hg) (by simp)
            · exact hpin_all.2.2.2.1 s e (Or.inl hΩ) hg
          · exact hpin_all.2.2.2.1 s e (Or.inr hcm) hg
        · iapply Hwand $$ %Γ_sym %wit.Γ_symB %w [] Hsub'; ipureintro
          refine ⟨fun s hs => hpr_s s fun hm => hfresh_σs s hm (hC_syms s hs), fun _ _ => rfl, fun s e hs hg s' hs' =>
            hpr_s s' fun hm => by rcases hs' with h1 | h2
              · rw [(hnot_valSym s e (hC_symBs s hs) hg s' hm).1] at h1; cases h1
              · rw [(hnot_valSym s e (hC_symBs s hs) hg s' hm).2] at h2; cases h2,
            hno, Or.inr hw_nsl⟩
      · icases (hval (by simp [SymVal.hasNoSymB]) (F_top.atCtx C_hole) τ_sub v_sub heq_ty) $$ Hsub with ⟨%Γ', %Γ_symB', %hmeta, Hsub'⟩
        iexists Γ', Γ_symB'; isplitr
        · ipureintro; exact ⟨hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2.1, hmeta.2.2.2.2.1, hmeta.2.2.2.2.2.1, hmeta.2.2.2.2.2.2, fun h => by simp [SymVal.hasNoSymB] at h⟩
        · iapply Hwand $$ %Γ' %Γ_symB' %w [] Hsub'; ipureintro
          refine ⟨fun s hs => (hmeta.1 s fun hm => hfresh_σs s hm (hC_syms s hs)).1,
            fun s hs => (hmeta.1 s fun hm => hfresh_σs s hm (os_symStateContainsSymB_mem_allSyms (hC_symBs s hs))).2,
            fun s e hs hg s' hs' => (hmeta.1 s' fun hm => by
              rcases hs' with h1 | h2
              · rw [(hnot_valSym s e (hC_symBs s hs) hg s' hm).1] at h1; cases h1
              · rw [(hnot_valSym s e (hC_symBs s hs) hg s' hm).2] at h2; cases h2).1,
            hno, Or.inr hw_nsl⟩
    · rcases hleaf with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
      · have hvp := hval_pure rfl; let Γ_sym := hvp.choose
        obtain ⟨hpr_s, hsy_w, hsyB_f, hsb_s, _⟩ := hvp.choose_spec
        iintro Hfrac; iexists Γ_sym, wit.Γ_symB; isplitr
        · ipureintro; refine ⟨fun s hs => ⟨hpr_s s hs, rfl⟩, hsy_w, fun σ₀ τ_b hc => False.elim (hsyB_f σ₀ τ_b hc),
            fun σ_b e _ _ hm _ hg => absurd ((hnot_comp σ_b hm).2.symm.trans hg) (by simp),
            fun σ_b e hm _ hg => absurd ((hnot_comp σ_b hm).2.symm.trans hg) (by simp), hsb_s, ?_, fun _ _ _ => rfl⟩
          intro s e hc hg; rcases hc with hΩ' | hcm
          · rcases hcontains_symB_back s hΩ' with hm | ⟨_, hΩ⟩
            · exact absurd ((hnot_comp s hm).2.symm.trans hg) (by simp)
            · exact hpin_all.2.2.2.1 s e (Or.inl hΩ) hg
          · exact hpin_all.2.2.2.1 s e (Or.inr hcm) hg
        · rw [hC_eq] at Hfrac ⊢
          refine inshr_ownsSnap_replace_fwd_any sc.env wit.L wit.S γt wit.Γ Γ_sym wit.Γ_symB (.sym σ τ_old) w hw_nsl
            C_out C_sub ℓ_own hp_own
            (fun s hs => hpr_s s fun hm => hfresh_σs s hm (hC_syms s (by rw [hC_eq, ← (symsInCtx_comp_perm C_out (.loanShr ℓ_own C_sub)).mem_iff, List.mem_append]; exact .inl hs)))
            (fun s e hs hg s' hs' => hpr_s s' fun hm => by
              have hsc := hC_symBs s (by rw [hC_eq, ← (symBsInCtx_comp_perm C_out (.loanShr ℓ_own C_sub)).mem_iff, List.mem_append]; exact .inl hs)
              rcases hs' with h1 | h2
              · rw [(hnot_valSym s e hsc hg s' hm).1] at h1; cases h1
              · rw [(hnot_valSym s e hsc hg s' hm).2] at h2; cases h2)
            F_top τ_top v_top $$ Hfrac
      · exfalso
        have hfalse := hno_symB_owns σ rfl ℓ_own (by rw [hC_eq, inshr_ctx_comp_encloses_iff]; simp [ctxEnclosesLoanShr])
        rw [hp_own] at hfalse; cases hfalse
  cases t with
  | symHole h_u =>
    ihave Hbdp1 : BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω₁ $$ [Hbdp]
    · iapply (BoxDerefPtrCoherence_write_symExpand sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon hleaf' hread hupd hnobox); iexact Hbdp
    rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
    · icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).1 $$ Hloc with ⟨Hx, Hloc_rem⟩
      by_cases hdg : x₂ = 1 ∧ sc.dropRoot?.isSome = true
      · obtain ⟨rfl, hsome_dg⟩ := hdg; obtain ⟨cfg, hcfg⟩ := Option.isSome_iff_exists.mp hsome_dg
        rw [hcfg, OwnLocalSlot_dropRoot_eq] at Hx; icases Hx with ⟨%hll1, Hdg⟩
        cases v₀ with | _ => unfold DropGlueRootSlot at Hdg; icases Hdg with %hf; cases hf | borrowMut ℓ_r v_in =>
          icases (DropGlueRootSlot_live_borrowMut_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr (wit.F_loc 1) cfg ℓ_r v_in).1 $$ Hdg with ⟨Hphys, #Haddr, %hℓ_eq, %v_in_llbc, Hpl, Hfrac⟩
          obtain ⟨C_in, rfl, hrt_in⟩ : ∃ C_in, C₂ = .borrowMut ℓ_r C_in ∧ C_in.plug v_old = v_in := by
            cases C₂ with | hole => rcases hleaf' with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [SymValCtx.plug] at hrt <;> rw [← hrt] at h <;> cases h
            | borrowMut _ C_in => simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hrt; exact ⟨C_in, by simp [hrt.1], hrt.2⟩ | _ => simp [SymValCtx.plug] at hrt
          have hC_syms : ∀ s ∈ symsInCtx C_in, s ∈ Ω.allSyms := fun s hs => (mem_allSyms_iff_containsSym Ω s).mpr
            (Or.inl ⟨1, .borrowMut ℓ_r v_in, hx, by rw [← hrt_in, mem_symsInVal_iff]; exact mem_symsInVal_plug C_in v_old s (.inl hs)⟩)
          have hC_symBs : ∀ s ∈ symBsInCtx C_in, Ω.containsSymB s := fun s hs =>
            Or.inl ⟨1, .borrowMut ℓ_r v_in, hx, by rw [← hrt_in, mem_symBsInVal_iff]; exact mem_symBsInVal_plug C_in v_old s (.inl hs)⟩
          have hno_owns : ∀ σ, v_old = .symB σ τ_old → ∀ ℓ, ctxEnclosesLoanShr ℓ C_in = true → wit.S.ownsSnapFn (wit.L ℓ) = false := fun σ hσ ℓ hl =>
            (hownsSnap_facts.2 (.symHole (.localHole 1 (.borrowMut ℓ_r C_in))) σ τ_old (hσ ▸ hread)).1 (.localHole 1 (.borrowMut ℓ_r C_in)) rfl ℓ (by simpa [ctxEnclosesLoanShr] using hl)
          have halign_c : ∀ τ_sub, symValCtxHoleTy? sc.env.krate C_in cfg.innerSymTy = some τ_sub →
              (ovsStripPatternsCore τ_sub).eqUpToErasedRegions (ovsStripPatternsCore τ_old) = true := fun τ_sub hs_sub =>
            (h_holeTy_all (.symHole (.localHole 1 (.borrowMut ℓ_r C_in))) τ_old v_old τ_sub hleaf' hread
              (Or.inr (Or.inr (Or.inr ⟨cfg, ℓ_r, C_in, hcfg, rfl, hs_sub⟩)))).1
          icases (hctx_replace C_in (wit.F_loc 1) cfg.innerSymTy v_in_llbc hC_syms hC_symBs hno_owns halign_c) $$ (hrt_in ▸ Hfrac) with
            ⟨%Γ', %Γ_symB', %⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, Hfrac'⟩
          have hmeta := (⟨h1, h2, h3, h4, h5, h6, h7⟩ : _)
          have hcg := hctx_Γ_ΓB Γ' Γ_symB' h1
          ihave Hloc_rem' : ([∗list] p ∈ (Ω.locals.erase 1).toList, OwnLocalSlot sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc p.1 p.2) $$ [Hloc_rem]
          · iapply (BigSepL.bigSepL_mono fun {_ p} hm => ?_)
            · let ⟨y, sy⟩ := p
              have hg := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm); rw [Std.ExtTreeMap.getElem?_erase] at hg
              split at hg <;> cases hg; rename_i _ hget; have hy := (Ω.getLocal?_eq_some_iff_mem_toList y sy).mpr (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hget)
              exact (OwnLocalSlot_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? wit.llbcLoc y sy
                (fun _ _ _ => rfl) (fun _ _ => rfl) (fun s hs => hcg.1 y _ (by cases sy with | dead _ => simp [LocalSlot.containsSym] at hs | live _ => exact hy) s hs)
                (fun s v hvy hs => hcg.2.1 y v (hvy ▸ hy) s hs)
                (fun s e v hvy hs hgB => hsymB_ext_fn Γ' Γ_symB' h1 s e (Or.inl ⟨y, v, hvy ▸ hy, hs⟩) hgB) (fun _ _ _ => rfl) (fun _ _ => rfl)).1
            · iexact Hloc_rem
          ihave Hx' : OwnLocalSlot sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc 1 (.live (.borrowMut ℓ_r (C_in.plug w))) $$ [Hphys Haddr Hpl Hfrac']
          · rw [hcfg, OwnLocalSlot_dropRoot_eq]; isplitr; · { ipureintro; exact hll1 }
            iapply (DropGlueRootSlot_live_borrowMut_iff sc.env wit.L Γ' Γ_symB' wit.S γt γf fr (wit.F_loc 1) cfg ℓ_r (C_in.plug w)).2
            isplitl [Hphys]; · { iexact Hphys }; isplitr; · { iexact Haddr }; isplitr; · { ipureintro; exact hℓ_eq }; iexists v_in_llbc; iframe Hpl Hfrac'
          ihave Hloc' : OwnLocalSlots sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc (Ω.setLocal 1 (.live (.borrowMut ℓ_r (C_in.plug w)))) $$ [Hx' Hloc_rem']
          · iapply (OwnLocalSlots_update_of_erased sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω (.live (.borrowMut ℓ_r (C_in.plug w))) hx).1
            iframe Hx' Hloc_rem'
          ihave Han' : OwnAnonSlots sc.env wit.L Γ' Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.setLocal 1 (.live (.borrowMut ℓ_r (C_in.plug w)))) $$ [Han]
          · iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon _ (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun u v hu => hcg.2.2.1 u v hu)
              (fun u v hu => hcg.2.2.2.1 u v hu) (fun u v hu s e hs => hsymB_ext_fn Γ' Γ_symB' h1 s e (Or.inr (Or.inl ⟨u, v, hu, hs⟩))) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1; iexact Han
          ihave HshrDag1 : InterpAbsShrDagEager sc.env wit.L Γ' Γ_symB' wit.S γt wit.shrReqs wit.F_abs (Ω.setLocal 1 (.live (.borrowMut ℓ_r (C_in.plug w)))) $$ [HshrDag]
          · have hΩ₁_abs : (Ω.setLocal 1 (.live (.borrowMut ℓ_r (C_in.plug w)))).abs = Ω.abs := rfl
            iapply (InterpAbsShrDagEager_absPerm (Ω₁ := Ω) (Ω₂ := Ω.setLocal 1 (.live (.borrowMut ℓ_r (C_in.plug w)))) (by rw [hΩ₁_abs]))
            iapply (InterpAbsShrDagEager_congr_ctx wit.Γ Γ' wit.Γ_symB_free Γ_symB' wit.S wit.S (fun _ _ => rfl) hcg.2.2.2.2.1
              (fun A hA e he s hs => (hsymBFree_all s).trans (hcg.2.2.2.2.2 A hA e he s hs))
              (hsymB_ext_fn_free Γ' Γ_symB' h1) (fun _ _ _ _ _ => rfl)).1
            iexact HshrDag
          ihave Hdag1 := hdag1_sym Γ' Γ_symB' rfl $$ Hdag0
          ihave Hbag1 := hbag_tr $$ Hbag
          iapply (hpost_all Γ' Γ_symB' hmeta (hledger_ownsSnap_of_eq Γ' Γ_symB' h1 h8))
          iframe Hloc' Han' Hpoly HanonMut' Hbdp1 Hdag1 HshrDag1 Hbag1 Hled HabsLed Hstat Hdyn Hcomp
      · have hndg : x₂ ≠ 1 ∨ sc.dropRoot? = none := by
          cases hdn : sc.dropRoot? with | none => exact Or.inr rfl | some _ => left; intro h1; exact hdg ⟨h1, by simp [hdn]⟩
        cases hty : sc.localTy? x₂ with
        | none => unfold OwnLocalSlot at Hx; simp [show ¬ (x₂ = 1 ∧ sc.dropRoot?.isSome) from hdg, hty] at Hx; icases Hx with %hf; cases hf
        | some τ_x => cases hpty : sc.localPty? x₂ with
          | none => unfold OwnLocalSlot at Hx; simp [show ¬ (x₂ = 1 ∧ sc.dropRoot?.isSome) from hdg, hty, hpty] at Hx; icases Hx with %hf; cases hf
          | some pty =>
            rw [OwnLocalSlot_live_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.argCount wit.F_loc wit.llbcLoc hndg hty hpty v₀] at Hx
            icases Hx with ⟨%id_x, %ba, %sz, %al, %rty, %hlay, Hlp, Hlo, Hfrac⟩
            have hC_syms : ∀ s ∈ symsInCtx C₂, s ∈ Ω.allSyms := fun s hs => (mem_allSyms_iff_containsSym Ω s).mpr
              (Or.inl ⟨x₂, v₀, hx, by rw [← hrt, mem_symsInVal_iff]; exact mem_symsInVal_plug C₂ v_old s (.inl hs)⟩)
            have hC_symBs : ∀ s ∈ symBsInCtx C₂, Ω.containsSymB s := fun s hs =>
              Or.inl ⟨x₂, v₀, hx, by rw [← hrt, mem_symBsInVal_iff]; exact mem_symBsInVal_plug C₂ v_old s (.inl hs)⟩
            have hno_owns : ∀ σ, v_old = .symB σ τ_old → ∀ ℓ, ctxEnclosesLoanShr ℓ C₂ = true → wit.S.ownsSnapFn (wit.L ℓ) = false := fun σ hσ ℓ hl =>
              (hownsSnap_facts.2 (.symHole (.localHole x₂ C₂)) σ τ_old (hσ ▸ hread)).1 (.localHole x₂ C₂) rfl ℓ hl
            have halign_c : ∀ τ_sub, symValCtxHoleTy? sc.env.krate C₂ τ_x = some τ_sub →
                (ovsStripPatternsCore τ_sub).eqUpToErasedRegions (ovsStripPatternsCore τ_old) = true := fun τ_sub hs_sub =>
              (h_holeTy_all (.symHole (.localHole x₂ C₂)) τ_old v_old τ_sub hleaf' hread (Or.inl ⟨x₂, C₂, τ_x, rfl, hty, hs_sub⟩)).1
            icases (hctx_replace C₂ (wit.F_loc x₂) τ_x (wit.llbcLoc x₂) hC_syms hC_symBs hno_owns halign_c) $$ (hrt ▸ Hfrac) with
              ⟨%Γ', %Γ_symB', %⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, Hfrac'⟩
            have hmeta := (⟨h1, h2, h3, h4, h5, h6, h7⟩ : _)
            have hcg := hctx_Γ_ΓB Γ' Γ_symB' h1
            ihave Hloc_rem' : ([∗list] p ∈ (Ω.locals.erase x₂).toList, OwnLocalSlot sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc p.1 p.2) $$ [Hloc_rem]
            · iapply (BigSepL.bigSepL_mono fun {_ p} hm => ?_)
              · let ⟨y, sy⟩ := p
                have hg := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm); rw [Std.ExtTreeMap.getElem?_erase] at hg
                split at hg <;> cases hg; rename_i _ hget; have hy := (Ω.getLocal?_eq_some_iff_mem_toList y sy).mpr (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hget)
                exact (OwnLocalSlot_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? wit.llbcLoc y sy
                  (fun _ _ _ => rfl) (fun _ _ => rfl) (fun s hs => hcg.1 y _ (by cases sy with | dead _ => simp [LocalSlot.containsSym] at hs | live _ => exact hy) s hs)
                  (fun s v hvy hs => hcg.2.1 y v (hvy ▸ hy) s hs)
                  (fun s e v hvy hs hgB => hsymB_ext_fn Γ' Γ_symB' h1 s e (Or.inl ⟨y, v, hvy ▸ hy, hs⟩) hgB) (fun _ _ _ => rfl) (fun _ _ => rfl)).1
              · iexact Hloc_rem
            ihave Hx' : OwnLocalSlot sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc x₂ (.live (C₂.plug w)) $$ [Hlp Hlo Hfrac']
            · rw [OwnLocalSlot_live_eq sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.argCount wit.F_loc wit.llbcLoc hndg hty hpty (C₂.plug w)]
              iexists id_x, ba, sz, al, rty; isplitr; · { ipureintro; exact hlay }; iframe Hlp Hlo Hfrac'
            ihave Hloc' : OwnLocalSlots sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc (Ω.setLocal x₂ (.live (C₂.plug w))) $$ [Hx' Hloc_rem']
            · iapply (OwnLocalSlots_update_of_erased sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω (.live (C₂.plug w)) hx).1
              iframe Hx' Hloc_rem'
            ihave Han' : OwnAnonSlots sc.env wit.L Γ' Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.setLocal x₂ (.live (C₂.plug w))) $$ [Han]
            · iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon _ (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun u v hu => hcg.2.2.1 u v hu)
                (fun u v hu => hcg.2.2.2.1 u v hu) (fun u v hu s e hs => hsymB_ext_fn Γ' Γ_symB' h1 s e (Or.inr (Or.inl ⟨u, v, hu, hs⟩))) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1; iexact Han
            ihave HshrDag1 : InterpAbsShrDagEager sc.env wit.L Γ' Γ_symB' wit.S γt wit.shrReqs wit.F_abs (Ω.setLocal x₂ (.live (C₂.plug w))) $$ [HshrDag]
            · have hΩ₁_abs : (Ω.setLocal x₂ (.live (C₂.plug w))).abs = Ω.abs := rfl
              iapply (InterpAbsShrDagEager_absPerm (Ω₁ := Ω) (Ω₂ := Ω.setLocal x₂ (.live (C₂.plug w))) (by rw [hΩ₁_abs]))
              iapply (InterpAbsShrDagEager_congr_ctx wit.Γ Γ' wit.Γ_symB_free Γ_symB' wit.S wit.S (fun _ _ => rfl) hcg.2.2.2.2.1
                (fun A hA e he s hs => (hsymBFree_all s).trans (hcg.2.2.2.2.2 A hA e he s hs))
                (hsymB_ext_fn_free Γ' Γ_symB' h1) (fun _ _ _ _ _ => rfl)).1
              iexact HshrDag
            ihave Hdag1 := hdag1_sym Γ' Γ_symB' rfl $$ Hdag0
            ihave Hbag1 := hbag_tr $$ Hbag
            iapply (hpost_all Γ' Γ_symB' hmeta (hledger_ownsSnap_of_eq Γ' Γ_symB' h1 h8))
            iframe Hloc' Han' Hpoly HanonMut' Hbdp1 Hdag1 HshrDag1 Hbag1 Hled HabsLed Hstat Hdyn Hcomp
    · icases (OwnAnonSlots_extract sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hu).1 $$ Han with ⟨Hu, Han_rem⟩
      cases hty : wit.anonTy? u₂ with
      | none => unfold OwnAnonSlot at Hu; simp [hty] at Hu; icases Hu with %hf; cases hf
      | some τ_a =>
        rw [OwnAnonSlot_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.F_anon wit.llbcAnon hty v₀] at Hu
        have hC_syms : ∀ s ∈ symsInCtx C₂, s ∈ Ω.allSyms := fun s hs => (mem_allSyms_iff_containsSym Ω s).mpr
          (Or.inr (Or.inl ⟨u₂, v₀, hu, by rw [← hrt, mem_symsInVal_iff]; exact mem_symsInVal_plug C₂ v_old s (.inl hs)⟩))
        have hC_symBs : ∀ s ∈ symBsInCtx C₂, Ω.containsSymB s := fun s hs =>
          Or.inr (Or.inl ⟨u₂, v₀, hu, by rw [← hrt, mem_symBsInVal_iff]; exact mem_symBsInVal_plug C₂ v_old s (.inl hs)⟩)
        have hno_owns : ∀ σ, v_old = .symB σ τ_old → ∀ ℓ, ctxEnclosesLoanShr ℓ C₂ = true → wit.S.ownsSnapFn (wit.L ℓ) = false := fun σ hσ ℓ hl =>
          (hownsSnap_facts.2 (.symHole (.anonHole u₂ C₂)) σ τ_old (hσ ▸ hread)).1 (.anonHole u₂ C₂) rfl ℓ hl
        have halign_c : ∀ τ_sub, symValCtxHoleTy? sc.env.krate C₂ τ_a = some τ_sub →
            (ovsStripPatternsCore τ_sub).eqUpToErasedRegions (ovsStripPatternsCore τ_old) = true := fun τ_sub hs_sub =>
          (h_holeTy_all (.symHole (.anonHole u₂ C₂)) τ_old v_old τ_sub hleaf' hread (Or.inr (Or.inl ⟨u₂, C₂, τ_a, rfl, hty, hs_sub⟩))).1
        icases (hctx_replace C₂ (wit.F_anon u₂) τ_a (wit.llbcAnon u₂) hC_syms hC_symBs hno_owns halign_c) $$ (hrt ▸ Hu) with
          ⟨%Γ', %Γ_symB', %⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, Hu'⟩
        have hmeta := (⟨h1, h2, h3, h4, h5, h6, h7⟩ : _)
        have hcg := hctx_Γ_ΓB Γ' Γ_symB' h1
        ihave Hloc' : OwnLocalSlots sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc (Ω.setAnon u₂ (C₂.plug w)) $$ [Hloc]
        · iapply (OwnLocalSlots_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? wit.llbcLoc _ (fun _ _ => rfl) (fun _ _ _ _ => rfl)
            (fun x s hx => hcg.1 x _ (by cases s with | dead _ => simp [LocalSlot.containsSym] at hx | live _ => exact hx)) (fun x v hx => hcg.2.1 x v hx)
            (fun x v hx s e hs => hsymB_ext_fn Γ' Γ_symB' h1 s e (Or.inl ⟨x, v, hx, hs⟩)) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)).1; iexact Hloc
        ihave Han_rem' : OwnAnonSlots sc.env wit.L Γ' Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.eraseAnon u₂) $$ [Han_rem]
        · iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon (Ω.eraseAnon u₂) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
            (fun u v hu' => hcg.2.2.1 u v (by simp only [SymState.getAnon?, SymState.eraseAnon, Std.ExtTreeMap.getElem?_erase] at hu'; split at hu' <;> cases hu'; exact hu'))
            (fun u v hu' => hcg.2.2.2.1 u v (by simp only [SymState.getAnon?, SymState.eraseAnon, Std.ExtTreeMap.getElem?_erase] at hu'; split at hu' <;> cases hu'; exact hu'))
            (fun u v hu' s e hs => hsymB_ext_fn Γ' Γ_symB' h1 s e (Or.inr (Or.inl ⟨u, v, by simp only [SymState.getAnon?, SymState.eraseAnon, Std.ExtTreeMap.getElem?_erase] at hu'; split at hu' <;> cases hu'; exact hu', hs⟩)))
            (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1; iexact Han_rem
        ihave Han' : OwnAnonSlots sc.env wit.L Γ' Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.setAnon u₂ (C₂.plug w)) $$ [Hu' Han_rem']
        · unfold OwnAnonSlots; dsimp only [SymState.setAnon, SymState.eraseAnon] at *
          iapply (osf_bigSepL_perm (osf_extTreeMap_insert_some_perm Ω.anons (C₂.plug w) hu) _).mpr
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitl [Hu']; · { rw [OwnAnonSlot_eq sc.env wit.L Γ' Γ_symB' wit.S γt wit.F_anon wit.llbcAnon hty (C₂.plug w)]; iexact Hu' }
          · iexact Han_rem'
        ihave Hpoly1 := (ownAnonPolyVals_setAnon_iff sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu (C₂.plug w)).2 $$ Hpoly
        ihave HshrDag1 : InterpAbsShrDagEager sc.env wit.L Γ' Γ_symB' wit.S γt wit.shrReqs wit.F_abs (Ω.setAnon u₂ (C₂.plug w)) $$ [HshrDag]
        · have hΩ₁_abs : (Ω.setAnon u₂ (C₂.plug w)).abs = Ω.abs := rfl
          iapply (InterpAbsShrDagEager_absPerm (Ω₁ := Ω) (Ω₂ := Ω.setAnon u₂ (C₂.plug w)) (by rw [hΩ₁_abs]))
          iapply (InterpAbsShrDagEager_congr_ctx wit.Γ Γ' wit.Γ_symB_free Γ_symB' wit.S wit.S (fun _ _ => rfl) hcg.2.2.2.2.1
            (fun A hA e he s hs => (hsymBFree_all s).trans (hcg.2.2.2.2.2 A hA e he s hs))
            (hsymB_ext_fn_free Γ' Γ_symB' h1) (fun _ _ _ _ _ => rfl)).1
          iexact HshrDag
        ihave Hdag1 := hdag1_sym Γ' Γ_symB' rfl $$ Hdag0
        ihave Hbag1 := hbag_tr $$ Hbag
        iapply (hpost_all Γ' Γ_symB' hmeta (hledger_ownsSnap_of_eq Γ' Γ_symB' h1 h8))
        iframe Hloc' Han' Hpoly1 HanonMut' Hbdp1 Hdag1 HshrDag1 Hbag1 Hled HabsLed Hstat Hdyn Hcomp
  | absHole aid idx C =>
    rcases inshr_absHole_replace_cases_any hread (hnonHole aid idx C rfl) hleaf' hupd with
      ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ | ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩
    · have hA₀_mem := List.mem_of_find?_eq_some hfa; have hshr_nil : wit.shrReqs aid = [] := wit.shrReqsNil aid
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
      have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
      irevert HshrDag; unfold InterpAbsShrDagEager; iintro ⟨%⟨hnd_req, hm_req, hfr_req⟩, Hshr_list⟩
      ihave Hshr_perm := (BigSepL.bigSepL_perm (PROP := IProp GF) hpΩ).1 $$ Hshr_list
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hshr_perm with ⟨HA_shr, Hrem_shr⟩
      ihave HA_shr0 := (OwnAbsShrEntryEager.to_OwnAbsShrEntry sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt (wit.shrReqs aid) A₀ (wit.F_abs aid)) $$ HA_shr
      rw [hshr_nil, OwnAbsShrEntry_nil] at HA_shr0; obtain ⟨_, _⟩ := List.getElem?_eq_some_iff.mp he₀
      have hA₀_len := hF_len A₀ hA₀_mem; have hF_idx : idx < (wit.F_abs aid).length := by rw [← findAbs?_id hfa] at hA₀_len; omega
      obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ_b (C_in.plug v_old)) (.borrowMut ℓ_b (C_in.plug w)) he₀
      have hF_split := (List.take_append_getElem (wit.F_abs aid) hF_idx).symm; have hlt1 : (A₀.entries.take idx).length = ((wit.F_abs aid).take idx).length := by simp; omega
      unfold InterpAbsEntriesF at HA_shr0; icases HA_shr0 with ⟨_, HA_list⟩
      have hzip_o : A₀.entries.zip (wit.F_abs aid) = (A₀.entries.take idx).zip ((wit.F_abs aid).take idx) ++ (.borrowMut ℓ_b (C_in.plug v_old), (wit.F_abs aid)[idx]) :: (A₀.entries.drop (idx + 1)).zip ((wit.F_abs aid).drop (idx + 1)) := by
        conv_lhs => rw [hA_eq, hF_split]; rw [List.zip_append hlt1, List.zip_cons_cons]
      rw [hzip_o] at HA_list
      icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ HA_list with ⟨Hpre_f, Htl_f⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Htl_f with ⟨He_f, Hpost_f⟩
      have hno_nv : ∀ τ, C_in.plug v_old ≠ .ignored τ := fun τ h => by cases C_in with | hole => rcases hleaf' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h | _ => simp [SymValCtx.plug] at h
      cases hf_i : (wit.F_abs aid)[idx] with
      | none | parked | shr _ => unfold InterpAbsEntryF at He_f; cases hcv : C_in.plug v_old with | ignored τ => exact absurd hcv (hno_nv τ) | _ => simp only [hf_i] at He_f; icases He_f with %hf; cases hf
      | sub F_in =>
        ihave Hfrac0 : ∃ (τ_v : SymTy) (v_llbc : LLBCVal), OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt F_in (C_in.plug v_old) τ_v v_llbc $$ [He_f]
        · unfold InterpAbsEntryF; cases hcv : C_in.plug v_old with | ignored τ => exact absurd hcv (hno_nv τ) | _ => simp only [hf_i]; rw [← hcv]; iexact He_f
        icases Hfrac0 with ⟨%τ_v0, %v_llbc, Hfrac_free⟩
        have hC_syms : ∀ s ∈ symsInCtx C_in, s ∈ Ω.allSyms := fun s hs => (mem_allSyms_iff_containsSym Ω s).mpr
          (Or.inr (Or.inr ⟨A₀, hA₀_mem, List.any_eq_true.mpr ⟨_, List.mem_of_getElem? he₀, by simp only [AbsProjEntry.containsSym]; rw [← SymVal.containsSym_iff_mem_symsInVal]; exact mem_symsInVal_plug C_in v_old s (.inl hs)⟩⟩))
        have hC_symBs : ∀ s ∈ symBsInCtx C_in, Ω.containsSymB s := fun s hs =>
          Or.inr (Or.inr ⟨A₀, hA₀_mem, _, List.mem_of_getElem? he₀, by simp only [AbsProjEntry.containsSymB]; rw [← SymVal.containsSymB_iff_mem_symBsInVal]; exact mem_symBsInVal_plug C_in v_old s (.inl hs)⟩)
        have hno_owns : ∀ σ, v_old = .symB σ τ_old → ∀ ℓ, ctxEnclosesLoanShr ℓ C_in = true → wit.S.ownsSnapFn (wit.L ℓ) = false := fun σ hσ ℓ hl =>
          (hownsSnap_facts.2 (.absHole aid idx (.borrowMut ℓ_b C_in)) σ τ_old (hσ ▸ hread)).2 aid idx (.borrowMut ℓ_b C_in) rfl ℓ (by simpa [ctxEnclosesLoanShr] using hl)
        icases (delta.abs_interp_holeTy_aligned γt Ω env_exec wit aid idx ℓ_b C_in τ_old v_old F_in A₀ v_llbc hwf hcoh hsbLeaf hsymBFree hleaf' hA₀_mem (findAbs?_id hfa).symm (Or.inl he₀)) $$ [Hfrac_free] with ⟨%τ_v, %hτ_aligned, Hfrac_al⟩
        · iexists τ_v0; iexact Hfrac_free
        ihave Hfrac := (OwnValLoanFrac_congr_ctx sc.env γt (fun _ _ => rfl) (fun _ _ => rfl) (fun s _ => hsymBFree_all s)
          (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl)).1 $$ Hfrac_al
        icases (hctx_replace C_in F_in τ_v v_llbc hC_syms hC_symBs hno_owns hτ_aligned) $$ Hfrac with
          ⟨%Γ', %Γ_symB', %⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, Hfrac'⟩
        have hmeta := (⟨h1, h2, h3, h4, h5, h6, h7⟩ : _)
        have hcg := hctx_Γ_ΓB Γ' Γ_symB' h1
        have hno_nw : ∀ τ, C_in.plug w ≠ .ignored τ := fun τ h => by cases C_in with | hole => exact hw_nig τ h | _ => simp [SymValCtx.plug] at h
        ihave He_f' : InterpAbsEntryF sc.env wit.L Γ' Γ_symB' wit.S γt (.borrowMut ℓ_b (C_in.plug w)) (.sub F_in) $$ [Hfrac']
        · unfold InterpAbsEntryF; cases hcw : C_in.plug w with | ignored τ => exact absurd hcw (hno_nw τ) | _ => iexists τ_v, v_llbc; rw [← hcw]; iexact Hfrac'
        ihave Hpre_f' : ([∗list] p ∈ (A₀.entries.take idx).zip ((wit.F_abs aid).take idx), InterpAbsEntryF sc.env wit.L Γ' Γ_symB' wit.S γt p.1 p.2) $$ [Hpre_f]
        · iapply (BigSepL.bigSepL_mono fun {_ p} hm' => ?_)
          · let ⟨e, f⟩ := p; have hmem_e : e ∈ A₀.entries := hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ (List.of_mem_zip (List.mem_of_getElem? hm')).1)
            exact (InterpAbsEntryF_congr_ctx sc.env γt f (fun _ _ => rfl) (hcg.2.2.2.2.1 A₀ hA₀_mem e hmem_e)
              (fun s hs => (hsymBFree_all s).trans (hcg.2.2.2.2.2 A₀ hA₀_mem e hmem_e s hs)) (hsymB_ext_fn_free Γ' Γ_symB' h1 A₀ hA₀_mem e hmem_e) (fun _ _ _ => rfl)).1
          · iexact Hpre_f
        ihave Hpost_f' : ([∗list] p ∈ (A₀.entries.drop (idx + 1)).zip ((wit.F_abs aid).drop (idx + 1)), InterpAbsEntryF sc.env wit.L Γ' Γ_symB' wit.S γt p.1 p.2) $$ [Hpost_f]
        · iapply (BigSepL.bigSepL_mono fun {_ p} hm' => ?_)
          · let ⟨e, f⟩ := p; have hmem_e : e ∈ A₀.entries := hA_eq ▸ List.mem_append_right _ (List.of_mem_zip (List.mem_of_getElem? hm')).1
            exact (InterpAbsEntryF_congr_ctx sc.env γt f (fun _ _ => rfl) (hcg.2.2.2.2.1 A₀ hA₀_mem e hmem_e)
              (fun s hs => (hsymBFree_all s).trans (hcg.2.2.2.2.2 A₀ hA₀_mem e hmem_e s hs)) (hsymB_ext_fn_free Γ' Γ_symB' h1 A₀ hA₀_mem e hmem_e) (fun _ _ _ => rfl)).1
          · iexact Hpost_f
        let A_new : RegionAbs := { A₀ with entries := A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)) }
        have hupd_eq : Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) = Ω.updateAbs aid (fun _ => A_new) := by
          rw [SymState.updateAbsEntries_eq_updateAbs]; dsimp only [SymState.updateAbs]; congr 1; apply List.map_congr_left
          intro B hB; by_cases hid : B.id = aid
          · simp only [beq_iff_eq.mpr hid, ↓reduceIte, hwf.partialWF.abs_eq_of_findAbs? hfa hB hid, A_new]
          · simp [beq_false_of_ne hid]
        ihave HA_shr' : OwnAbsShrEntryEager sc.env wit.L Γ' Γ_symB' wit.S γt (wit.shrReqs aid) A_new (wit.F_abs aid) $$ [Hpre_f' He_f' Hpost_f']
        · have hlen_new : A_new.entries.length = (wit.F_abs aid).length := by simp [A_new, ← findAbs?_id hfa, hA₀_len]
          have hzip_n : A_new.entries.zip (wit.F_abs aid) = (A₀.entries.take idx).zip ((wit.F_abs aid).take idx) ++ (.borrowMut ℓ_b (C_in.plug w), (wit.F_abs aid)[idx]) :: (A₀.entries.drop (idx + 1)).zip ((wit.F_abs aid).drop (idx + 1)) := by
            dsimp only [A_new]; conv_lhs => rw [hset_eq, hF_split]; rw [List.zip_append hlt1, List.zip_cons_cons]
          have hp_fn := os_list_perm_filter_not (fun p : AbsProjEntry × AbsEntryFrac => p.1.isLoanShr) (A_new.entries.zip (wit.F_abs aid))
          ihave Hall : ([∗list] p ∈ A_new.entries.zip (wit.F_abs aid), InterpAbsEntryF sc.env wit.L Γ' Γ_symB' wit.S γt p.1 p.2) $$ [Hpre_f' He_f' Hpost_f']
          · rw [hzip_n, hf_i]; iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [Hpre_f']; · iexact Hpre_f'; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe He_f' Hpost_f'
          ihave Hall_p := (BigSepL.bigSepL_perm (PROP := IProp GF) hp_fn).1 $$ Hall
          icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hall_p with ⟨Hl_n, Hnl_n⟩
          unfold OwnAbsShrEntryEager; rw [hshr_nil]; isplitr; · { ipureintro; exact hlen_new }; iframe Hl_n Hnl_n
        ihave Hrem_shr' : ([∗list] B ∈ Ω.abs.removeAbs aid, OwnAbsShrEntryEager sc.env wit.L Γ' Γ_symB' wit.S γt (wit.shrReqs B.id) B (wit.F_abs B.id)) $$ [Hrem_shr]
        · iapply (BigSepL.bigSepL_mono fun {_ B} hm => ?_)
          · have hB : B ∈ Ω.abs := hpΩ.symm.subset (.tail _ (List.mem_of_getElem? hm))
            exact (OwnAbsShrEntryEager_congr_ctx sc.env γt (wit.shrReqs B.id) B (wit.F_abs B.id) (fun _ _ _ => rfl)
              (hcg.2.2.2.2.1 B hB) (fun e he s hs => (hsymBFree_all s).trans (hcg.2.2.2.2.2 B hB e he s hs))
              (hsymB_ext_fn_free Γ' Γ_symB' h1 B hB) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).1
          · iexact Hrem_shr
        ihave HshrDag1 : InterpAbsShrDagEager sc.env wit.L Γ' Γ_symB' wit.S γt wit.shrReqs wit.F_abs (Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))) $$ [HA_shr' Hrem_shr']
        · unfold InterpAbsShrDagEager; isplitr
          · ipureintro; refine ⟨?_, fun B hB p hp => ?_, fun bid hfr => ?_⟩
            · have hfm : ((Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))).abs.flatMap fun B => wit.shrReqs B.id).Perm (Ω.abs.flatMap fun B => wit.shrReqs B.id) := by
                refine ((hpΩ₁.trans hpΩ.symm).flatMap fun B => wit.shrReqs B.id) |> fun h => by simpa [findAbs?_id hfa] using h
              exact (List.Perm.nodup_iff (hfm.map Prod.fst)).mpr hnd_req
            · rcases List.mem_cons.mp (hpΩ₁.subset hB) with rfl | hrem; · rw [findAbs?_id hfa, hshr_nil] at hp; cases hp
              · exact hm_req B (hpΩ.symm.subset (.tail _ hrem)) p hp
            · exact hfr_req bid fun ⟨B, hB, hid⟩ => by rcases List.mem_cons.mp (hpΩ.subset hB) with rfl | hrem
                · exact hfr ⟨A_new, hpΩ₁.symm.subset (.head _), hid⟩
                · exact hfr ⟨B, hpΩ₁.symm.subset (.tail _ hrem), hid⟩
          · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hpΩ₁).2; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
            rw [findAbs?_id hfa]; isplitl [HA_shr']
            · iexact HA_shr'
            · iexact Hrem_shr'
        ihave Hdag0' := (InterpAbsDag_congr_ctx wit.Γ Γ' wit.Γ_symB Γ_symB' wit.S wit.S (fun _ _ => rfl) hsr_d) $$ Hdag0
        icases (InterpAbsDag_focus_abs hfa (huniq aid rfl)).1 $$ Hdag0' with ⟨HA_dag, Hdag_wand⟩
        have hmut_upd : MutLoanSlotTyCoherent sc.env wit.L wit.U (Ω.updateAbs aid fun _ => A_new) := by rw [← hupd_eq]; exact habs_mut_compat₁ hmut_d
        have hproj_upd : ProjSlotTyCoherent (Ω.updateAbs aid fun _ => A_new) := by rw [← hupd_eq]; exact hproj₁
        ihave HA_dag' : OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx (env_exec.withVals (fun _ => env'.vals)) wit.edges A_new (wit.F_abs aid) $$ [HA_dag]
        · iapply (OwnAbsDagEntry_congr_back (ectx := wit.ectx) (env₁ := env_exec.preMapBack aid id) (env₂ := env_exec.withVals (fun _ => env'.vals)) rfl)
          iapply (OwnAbsDagEntry_preMap id (findAbs?_id hfa) rfl (by simp [A_new, ← findAbs?_id hfa, hA₀_len]) hwf_c.2.1 (Or.inl hwf_e) (fun _ _ _ _ => rfl) ?_ ?_ ?_)
          · iexact HA_dag
          · intro m_in; iintro Hin Hwin; isplitr [Hwin]; swap; · { iexact Hwin }
            unfold InterpAbsInEntries; rw [hset_eq, hA_eq]
            refine (BigSepL.bigSepL_append (PROP := IProp GF)).1.trans (.trans (BI.sep_mono .rfl ?_) (BigSepL.bigSepL_append (PROP := IProp GF)).2)
            exact (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans (.trans (BI.sep_mono .rfl .rfl) (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
          · intro m_out hdom; refine OutputKeyDom_mono (by simp [A_new]) (fun k hk => ?_) hdom
            rcases List.mem_append.mp hk with h1 | h2; swap; · exact List.mem_append_right _ h2
            obtain ⟨⟨k₀, τ₀⟩, hm₀, rfl⟩ := List.mem_map.mp h1; refine List.mem_map.mpr ⟨(k₀, τ₀), ?_, rfl⟩
            rcases List.mem_append.mp hm₀ with ha1 | hw1; swap; · exact List.mem_append_right _ hw1
            obtain ⟨e, he, hke⟩ := List.mem_flatMap.mp ha1; refine List.mem_flatMap.mpr ?_; rw [hA_eq] at he; simp only [List.mem_append, List.mem_cons] at he
            rcases he with hp | rfl | hq
            · exact ⟨e, by simp [A_new, hset_eq, hp], hke⟩
            · obtain ⟨v', hpl_w, hpt_w⟩ := habs_pt aid idx (.borrowMut ℓ_b C_in) rfl A₀ hfa ℓ_b (C_in.plug v_old) he₀
              simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hpl_w; rcases hpl_w with ⟨rfl, rfl⟩
              exact ⟨.borrowMut ℓ_b (C_in.plug w), by simp [A_new, hset_eq], by simpa [absOutKeysOfEntry, hpt_w] using hke⟩
            · exact ⟨e, by simp [A_new, hset_eq, hq], hke⟩
          · intro m_out; unfold InterpAbsOutEntries; iintro ⟨%hl, Hl⟩; isplitr; · { ipureintro; simp [A_new, hl] }
            have hzip_n : A_new.entries.zip (wit.F_abs aid) = (A₀.entries.take idx).zip ((wit.F_abs aid).take idx) ++ (.borrowMut ℓ_b (C_in.plug w), (wit.F_abs aid)[idx]) :: (A₀.entries.drop (idx + 1)).zip ((wit.F_abs aid).drop (idx + 1)) := by
              dsimp only [A_new]; conv_lhs => rw [hset_eq, hF_split]; rw [List.zip_append hlt1, List.zip_cons_cons]
            irevert Hl; rw [hzip_o, hzip_n]; iintro Hl
            icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hl with ⟨H1, H23⟩
            icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H23 with ⟨H2, H3⟩
            iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [H1]; · iexact H1
            iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitr [H3]; · iexact H3
            obtain ⟨v', hpl_w, hpt_w⟩ := habs_pt aid idx (.borrowMut ℓ_b C_in) rfl A₀ hfa ℓ_b (C_in.plug v_old) he₀
            simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hpl_w; rcases hpl_w with ⟨rfl, rfl⟩; irevert H2; simp [InterpAbsOutEntry, hpt_w]
        ihave Hdag1 : InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs
            (Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))) (env_exec.withVals (fun _ => env'.vals)) $$ [HA_dag' Hdag_wand]
        · rw [hupd_eq]; iapply Hdag_wand $$ %A_new %(env_exec.withVals (fun _ => env'.vals)) [] HA_dag'
          ipureintro; refine ⟨findAbs?_id hfa, rfl, hproj_upd, hmut_upd, fun ℓ hℓ => hloans₁_sub ℓ ?_, fun ℓ hℓ => ?_, fun _ h => h, fun _ _ => rfl⟩
          · rw [mem_allLoans_iff_containsLoan]; exact Or.inr (Or.inr (Or.inr ⟨A_new, hpΩ₁.symm.subset (.head _), List.any_eq_true.mpr (by
              have : ℓ ∈ loansInAbs A_new := hℓ; simp only [loansInAbs, List.mem_flatMap] at this; obtain ⟨e, he, hle⟩ := this
              exact ⟨e, he, by cases e <;> simp [loansInAbsEntry, AbsProjEntry.containsLoan] at hle ⊢ <;> first | exact hle | exact (mem_loansInVal_iff ℓ _).mp hle⟩)⟩))
          · rw [← hupd_eq] at hℓ; exact hio_d ℓ (hloans₁_sub ℓ hℓ)
        ihave Hloc' : OwnLocalSlots sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc (Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))) $$ [Hloc]
        · rw [OwnLocalSlots_congr_abs _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rfl : (Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))).locals = Ω.locals)]
          iapply (OwnLocalSlots_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? wit.llbcLoc Ω (fun _ _ => rfl) (fun _ _ _ _ => rfl)
            (fun x s hx => hcg.1 x _ (by cases s with | dead _ => simp [LocalSlot.containsSym] at hx | live _ => exact hx)) (fun x v hx => hcg.2.1 x v hx)
            (fun x v hx s e hs => hsymB_ext_fn Γ' Γ_symB' h1 s e (Or.inl ⟨x, v, hx, hs⟩)) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)).1; iexact Hloc
        ihave Han' : OwnAnonSlots sc.env wit.L Γ' Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))) $$ [Han]
        · rw [OwnAnonSlots_congr_abs _ _ _ _ _ _ _ _ _ _ (rfl : (Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))).anons = Ω.anons)]
          iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon Ω (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun u v hu => hcg.2.2.1 u v hu)
            (fun u v hu => hcg.2.2.2.1 u v hu) (fun u v hu s e hs => hsymB_ext_fn Γ' Γ_symB' h1 s e (Or.inr (Or.inl ⟨u, v, hu, hs⟩))) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1; iexact Han
        ihave Hbdp1 : BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon (Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))) $$ [Hbdp]
        · iapply (boxDerefPtrCoherence_congr_abs sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon rfl rfl); iexact Hbdp
        ihave Hbag1 := hbag_tr $$ Hbag
        iapply (hpost_all Γ' Γ_symB' hmeta (hledger_ownsSnap_of_eq Γ' Γ_symB' h1 h8))
        iframe Hloc' Han' Hpoly HanonMut' Hbdp1 Hdag1 HshrDag1 Hbag1 Hled HabsLed Hstat Hdyn Hcomp
    · have hA₀_mem := List.mem_of_find?_eq_some hfa; have hshr_nil : wit.shrReqs aid = [] := wit.shrReqsNil aid
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
      have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
      irevert HshrDag; unfold InterpAbsShrDagEager; iintro ⟨%⟨hnd_req, hm_req, hfr_req⟩, Hshr_list⟩
      ihave Hshr_perm := (BigSepL.bigSepL_perm (PROP := IProp GF) hpΩ).1 $$ Hshr_list
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hshr_perm with ⟨HA_shr, Hrem_shr⟩
      ihave HA_shr0 := (OwnAbsShrEntryEager.to_OwnAbsShrEntry sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt (wit.shrReqs aid) A₀ (wit.F_abs aid)) $$ HA_shr
      rw [hshr_nil, OwnAbsShrEntry_nil] at HA_shr0; obtain ⟨_, _⟩ := List.getElem?_eq_some_iff.mp he₀
      have hA₀_len := hF_len A₀ hA₀_mem; have hF_idx : idx < (wit.F_abs aid).length := by rw [← findAbs?_id hfa] at hA₀_len; omega
      obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.loanShr ℓ_b (C_in.plug v_old)) (.loanShr ℓ_b (C_in.plug w)) he₀
      have hF_split := (List.take_append_getElem (wit.F_abs aid) hF_idx).symm; have hlt1 : (A₀.entries.take idx).length = ((wit.F_abs aid).take idx).length := by simp; omega
      unfold InterpAbsEntriesF at HA_shr0; icases HA_shr0 with ⟨_, HA_list⟩
      have hzip_o : A₀.entries.zip (wit.F_abs aid) = (A₀.entries.take idx).zip ((wit.F_abs aid).take idx) ++ (.loanShr ℓ_b (C_in.plug v_old), (wit.F_abs aid)[idx]) :: (A₀.entries.drop (idx + 1)).zip ((wit.F_abs aid).drop (idx + 1)) := by
        conv_lhs => rw [hA_eq, hF_split]; rw [List.zip_append hlt1, List.zip_cons_cons]
      rw [hzip_o] at HA_list
      icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ HA_list with ⟨Hpre_f, Htl_f⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Htl_f with ⟨He_f, Hpost_f⟩
      have hC_syms : ∀ s ∈ symsInCtx C_in, s ∈ Ω.allSyms := fun s hs => (mem_allSyms_iff_containsSym Ω s).mpr
        (Or.inr (Or.inr ⟨A₀, hA₀_mem, List.any_eq_true.mpr ⟨_, List.mem_of_getElem? he₀, by simp only [AbsProjEntry.containsSym]; rw [← SymVal.containsSym_iff_mem_symsInVal]; exact mem_symsInVal_plug C_in v_old s (.inl hs)⟩⟩))
      have hC_symBs : ∀ s ∈ symBsInCtx C_in, Ω.containsSymB s := fun s hs =>
        Or.inr (Or.inr ⟨A₀, hA₀_mem, _, List.mem_of_getElem? he₀, by simp only [AbsProjEntry.containsSymB]; rw [← SymVal.containsSymB_iff_mem_symBsInVal]; exact mem_symBsInVal_plug C_in v_old s (.inl hs)⟩)
      have hno_owns : ∀ σ, v_old = .symB σ τ_old → ∀ ℓ, ctxEnclosesLoanShr ℓ C_in = true → wit.S.ownsSnapFn (wit.L ℓ) = false := fun σ hσ ℓ hl =>
        (hownsSnap_facts.2 (.absHole aid idx (.loanShr ℓ_b C_in)) σ τ_old (hσ ▸ hread)).2 aid idx (.loanShr ℓ_b C_in) rfl ℓ (by simp [ctxEnclosesLoanShr, hl])
      -- Obtain canonical `(Γ', Γ_symB')` and `He_f'` across ALL `InterpAbsEntryF` cases (`none` / `some pin` `ownsSnap = true` / `ownsSnap = false`).
      have hfinish_loanShr : ∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
          (∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) →
          (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → SymBindingCoherent sc.env sc.ctx sc.bridge Γ' env'.vals s₀ τ₀) →
          (∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b w → ∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier τ_b) (heq : sc.ctx.carrier e.origTy = sc.ctx.carrier τ_b),
            Γ_symB'.get? σ₀ = some e ∧ e.origTy = τ_b ∧ env'.vals σ₀ τ_b = some a_l1 ∧ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' e.valSym e.origTy (cast heq.symm a_l1)) →
          (∀ σ_b e σ₀ τ₀, σ_b ∈ σs → Ω'.containsSymB σ_b → Γ_symB'.get? σ_b = some e → (SymValContainsSymTy σ₀ τ₀ e.valSym ∨ SymBInnerContainsSymTy σ₀ τ₀ e.inner) → SymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' σ₀ τ₀) →
          (∀ σ_b e, σ_b ∈ σs → Ω'.containsSymB σ_b → Γ_symB'.get? σ_b = some e → SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' e.inner e.valSym e.origTy) →
          (∀ o L' ℓ_p, valSymBShrFracSum o Γ_symB' L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p v_old) →
          (∀ s e, (Ω'.containsSymB s ∨ s ∈ wit.complSyms) → Γ_symB'.get? s = some e →
            (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
            (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true)) →
          (∀ (hv : v_old.hasNoSymB = true), ∀ s, w.containsSym s = true → Γ'.get? s = (hval_pure hv).choose.get? s) →
          InterpAbsEntryF sc.env wit.L Γ' Γ_symB' wit.S γt (.loanShr ℓ_b (C_in.plug w)) (wit.F_abs aid)[idx] ⊢@{IProp GF}
          ([∗list] p ∈ (A₀.entries.take idx).zip ((wit.F_abs aid).take idx), InterpAbsEntryF sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt p.1 p.2) -∗
          ([∗list] p ∈ (A₀.entries.drop (idx + 1)).zip ((wit.F_abs aid).drop (idx + 1)), InterpAbsEntryF sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt p.1 p.2) -∗
          ∃ wit' : CharonStateWit sc γt Ω' env', CharonStateInterpBody sc γt γf fr Ω' env' wit' extPin₂ := by
        intro Γ' Γ_symB' h1 h2 h3 h4 h5 h6 h7 h8
        have hmeta := (⟨h1, h2, h3, h4, h5, h6, h7⟩ : _)
        have hcg := hctx_Γ_ΓB Γ' Γ_symB' h1
        iintro He_f' Hpre_f Hpost_f
        ihave Hpre_f' : ([∗list] p ∈ (A₀.entries.take idx).zip ((wit.F_abs aid).take idx), InterpAbsEntryF sc.env wit.L Γ' Γ_symB' wit.S γt p.1 p.2) $$ [Hpre_f]
        · iapply (BigSepL.bigSepL_mono fun {_ p} hm' => ?_)
          · let ⟨e, f⟩ := p; have hmem_e : e ∈ A₀.entries := hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ (List.of_mem_zip (List.mem_of_getElem? hm')).1)
            exact (InterpAbsEntryF_congr_ctx sc.env γt f (fun _ _ => rfl) (hcg.2.2.2.2.1 A₀ hA₀_mem e hmem_e)
              (fun s hs => (hsymBFree_all s).trans (hcg.2.2.2.2.2 A₀ hA₀_mem e hmem_e s hs)) (hsymB_ext_fn_free Γ' Γ_symB' h1 A₀ hA₀_mem e hmem_e) (fun _ _ _ => rfl)).1
          · iexact Hpre_f
        ihave Hpost_f' : ([∗list] p ∈ (A₀.entries.drop (idx + 1)).zip ((wit.F_abs aid).drop (idx + 1)), InterpAbsEntryF sc.env wit.L Γ' Γ_symB' wit.S γt p.1 p.2) $$ [Hpost_f]
        · iapply (BigSepL.bigSepL_mono fun {_ p} hm' => ?_)
          · let ⟨e, f⟩ := p; have hmem_e : e ∈ A₀.entries := hA_eq ▸ List.mem_append_right _ (List.of_mem_zip (List.mem_of_getElem? hm')).1
            exact (InterpAbsEntryF_congr_ctx sc.env γt f (fun _ _ => rfl) (hcg.2.2.2.2.1 A₀ hA₀_mem e hmem_e)
              (fun s hs => (hsymBFree_all s).trans (hcg.2.2.2.2.2 A₀ hA₀_mem e hmem_e s hs)) (hsymB_ext_fn_free Γ' Γ_symB' h1 A₀ hA₀_mem e hmem_e) (fun _ _ _ => rfl)).1
          · iexact Hpost_f
        let A_new : RegionAbs := { A₀ with entries := A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w)) }
        have hupd_eq : Ω.updateAbsEntries aid (A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w))) = Ω.updateAbs aid (fun _ => A_new) := by
          rw [SymState.updateAbsEntries_eq_updateAbs]; dsimp only [SymState.updateAbs]; congr 1; apply List.map_congr_left
          intro B hB; by_cases hid : B.id = aid
          · simp only [beq_iff_eq.mpr hid, ↓reduceIte, hwf.partialWF.abs_eq_of_findAbs? hfa hB hid, A_new]
          · simp [beq_false_of_ne hid]
        ihave HA_shr' : OwnAbsShrEntryEager sc.env wit.L Γ' Γ_symB' wit.S γt (wit.shrReqs aid) A_new (wit.F_abs aid) $$ [Hpre_f' He_f' Hpost_f']
        · have hlen_new : A_new.entries.length = (wit.F_abs aid).length := by simp [A_new, ← findAbs?_id hfa, hA₀_len]
          have hzip_n : A_new.entries.zip (wit.F_abs aid) = (A₀.entries.take idx).zip ((wit.F_abs aid).take idx) ++ (.loanShr ℓ_b (C_in.plug w), (wit.F_abs aid)[idx]) :: (A₀.entries.drop (idx + 1)).zip ((wit.F_abs aid).drop (idx + 1)) := by
            dsimp only [A_new]; conv_lhs => rw [hset_eq, hF_split]; rw [List.zip_append hlt1, List.zip_cons_cons]
          have hp_fn := os_list_perm_filter_not (fun p : AbsProjEntry × AbsEntryFrac => p.1.isLoanShr) (A_new.entries.zip (wit.F_abs aid))
          ihave Hall : ([∗list] p ∈ A_new.entries.zip (wit.F_abs aid), InterpAbsEntryF sc.env wit.L Γ' Γ_symB' wit.S γt p.1 p.2) $$ [Hpre_f' He_f' Hpost_f']
          · rw [hzip_n]; iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [Hpre_f']; · iexact Hpre_f'; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe He_f' Hpost_f'
          ihave Hall_p := (BigSepL.bigSepL_perm (PROP := IProp GF) hp_fn).1 $$ Hall
          icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hall_p with ⟨Hl_n, Hnl_n⟩
          unfold OwnAbsShrEntryEager; rw [hshr_nil]; isplitr; · { ipureintro; exact hlen_new }; iframe Hl_n Hnl_n
        ihave Hrem_shr' : ([∗list] B ∈ Ω.abs.removeAbs aid, OwnAbsShrEntryEager sc.env wit.L Γ' Γ_symB' wit.S γt (wit.shrReqs B.id) B (wit.F_abs B.id)) $$ [Hrem_shr]
        · iapply (BigSepL.bigSepL_mono fun {_ B} hm => ?_)
          · have hB : B ∈ Ω.abs := hpΩ.symm.subset (.tail _ (List.mem_of_getElem? hm))
            exact (OwnAbsShrEntryEager_congr_ctx sc.env γt (wit.shrReqs B.id) B (wit.F_abs B.id) (fun _ _ _ => rfl)
              (hcg.2.2.2.2.1 B hB) (fun e he s hs => (hsymBFree_all s).trans (hcg.2.2.2.2.2 B hB e he s hs))
              (hsymB_ext_fn_free Γ' Γ_symB' h1 B hB) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).1
          · iexact Hrem_shr
        ihave HshrDag1 : InterpAbsShrDagEager sc.env wit.L Γ' Γ_symB' wit.S γt wit.shrReqs wit.F_abs (Ω.updateAbsEntries aid (A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w)))) $$ [HA_shr' Hrem_shr']
        · unfold InterpAbsShrDagEager; isplitr
          · ipureintro; refine ⟨?_, fun B hB p hp => ?_, fun bid hfr => ?_⟩
            · have hfm : ((Ω.updateAbsEntries aid (A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w)))).abs.flatMap fun B => wit.shrReqs B.id).Perm (Ω.abs.flatMap fun B => wit.shrReqs B.id) := by
                refine ((hpΩ₁.trans hpΩ.symm).flatMap fun B => wit.shrReqs B.id) |> fun h => by simpa [findAbs?_id hfa] using h
              exact (List.Perm.nodup_iff (hfm.map Prod.fst)).mpr hnd_req
            · rcases List.mem_cons.mp (hpΩ₁.subset hB) with rfl | hrem; · rw [findAbs?_id hfa, hshr_nil] at hp; cases hp
              · exact hm_req B (hpΩ.symm.subset (.tail _ hrem)) p hp
            · exact hfr_req bid fun ⟨B, hB, hid⟩ => by rcases List.mem_cons.mp (hpΩ.subset hB) with rfl | hrem
                · exact hfr ⟨A_new, hpΩ₁.symm.subset (.head _), hid⟩
                · exact hfr ⟨B, hpΩ₁.symm.subset (.tail _ hrem), hid⟩
          · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hpΩ₁).2; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
            rw [findAbs?_id hfa]; isplitl [HA_shr']
            · iexact HA_shr'
            · iexact Hrem_shr'
        ihave Hdag0' := (InterpAbsDag_congr_ctx wit.Γ Γ' wit.Γ_symB Γ_symB' wit.S wit.S (fun _ _ => rfl) hsr_d) $$ Hdag0
        icases (InterpAbsDag_focus_abs hfa (huniq aid rfl)).1 $$ Hdag0' with ⟨HA_dag, Hdag_wand⟩
        have hmut_upd : MutLoanSlotTyCoherent sc.env wit.L wit.U (Ω.updateAbs aid fun _ => A_new) := by rw [← hupd_eq]; exact habs_mut_compat₁ hmut_d
        have hproj_upd : ProjSlotTyCoherent (Ω.updateAbs aid fun _ => A_new) := by rw [← hupd_eq]; exact hproj₁
        ihave HA_dag' : OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx (env_exec.withVals (fun _ => env'.vals)) wit.edges A_new (wit.F_abs aid) $$ [HA_dag]
        · iapply (OwnAbsDagEntry_congr_back (ectx := wit.ectx) (env₁ := env_exec.preMapBack aid id) (env₂ := env_exec.withVals (fun _ => env'.vals)) rfl)
          iapply (OwnAbsDagEntry_preMap id (findAbs?_id hfa) rfl (by simp [A_new, ← findAbs?_id hfa, hA₀_len]) hwf_c.2.1 (Or.inl hwf_e) (fun _ _ _ _ => rfl) ?_ ?_ ?_)
          · iexact HA_dag
          · intro m_in; iintro Hin Hwin; isplitr [Hwin]; swap; · { iexact Hwin }
            unfold InterpAbsInEntries; rw [hset_eq, hA_eq]
            refine (BigSepL.bigSepL_append (PROP := IProp GF)).1.trans (.trans (BI.sep_mono .rfl ?_) (BigSepL.bigSepL_append (PROP := IProp GF)).2)
            exact (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans (.trans (BI.sep_mono .rfl .rfl) (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
          · intro m_out hdom; refine OutputKeyDom_mono (by simp [A_new]) (fun k hk => ?_) hdom
            rcases List.mem_append.mp hk with h1 | h2; swap; · exact List.mem_append_right _ h2
            obtain ⟨⟨k₀, τ₀⟩, hm₀, rfl⟩ := List.mem_map.mp h1; refine List.mem_map.mpr ⟨(k₀, τ₀), ?_, rfl⟩
            rcases List.mem_append.mp hm₀ with ha1 | hw1; swap; · exact List.mem_append_right _ hw1
            obtain ⟨e, he, hke⟩ := List.mem_flatMap.mp ha1; refine List.mem_flatMap.mpr ?_; rw [hA_eq] at he; simp only [List.mem_append, List.mem_cons] at he
            rcases he with hp | rfl | hq
            · exact ⟨e, by simp [A_new, hset_eq, hp], hke⟩
            · exact ⟨.loanShr ℓ_b (C_in.plug w), by simp [A_new, hset_eq], by simpa [absOutKeysOfEntry] using hke⟩
            · exact ⟨e, by simp [A_new, hset_eq, hq], hke⟩
          · intro m_out; unfold InterpAbsOutEntries; iintro ⟨%hl, Hl⟩; isplitr; · { ipureintro; simp [A_new, hl] }
            have hzip_n : A_new.entries.zip (wit.F_abs aid) = (A₀.entries.take idx).zip ((wit.F_abs aid).take idx) ++ (.loanShr ℓ_b (C_in.plug w), (wit.F_abs aid)[idx]) :: (A₀.entries.drop (idx + 1)).zip ((wit.F_abs aid).drop (idx + 1)) := by
              dsimp only [A_new]; conv_lhs => rw [hset_eq, hF_split]; rw [List.zip_append hlt1, List.zip_cons_cons]
            irevert Hl; rw [hzip_o, hzip_n]; iintro Hl
            icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hl with ⟨H1, H23⟩
            icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H23 with ⟨H2, H3⟩
            iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [H1]; · iexact H1
            iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitr [H3]; · iexact H3
            irevert H2; simp [InterpAbsOutEntry]
        ihave Hdag1 : InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs
            (Ω.updateAbsEntries aid (A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w)))) (env_exec.withVals (fun _ => env'.vals)) $$ [HA_dag' Hdag_wand]
        · rw [hupd_eq]; iapply Hdag_wand $$ %A_new %(env_exec.withVals (fun _ => env'.vals)) [] HA_dag'
          ipureintro; refine ⟨findAbs?_id hfa, rfl, hproj_upd, hmut_upd, fun ℓ hℓ => hloans₁_sub ℓ ?_, fun ℓ hℓ => ?_, fun _ h => h, fun _ _ => rfl⟩
          · rw [mem_allLoans_iff_containsLoan]; exact Or.inr (Or.inr (Or.inr ⟨A_new, hpΩ₁.symm.subset (.head _), List.any_eq_true.mpr (by
              have : ℓ ∈ loansInAbs A_new := hℓ; simp only [loansInAbs, List.mem_flatMap] at this; obtain ⟨e, he, hle⟩ := this
              exact ⟨e, he, by cases e <;> simp [loansInAbsEntry, AbsProjEntry.containsLoan] at hle ⊢ <;> first | exact hle | exact (mem_loansInVal_iff ℓ _).mp hle⟩)⟩))
          · rw [← hupd_eq] at hℓ; exact hio_d ℓ (hloans₁_sub ℓ hℓ)
        ihave Hloc' : OwnLocalSlots sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc (Ω.updateAbsEntries aid (A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w)))) $$ [Hloc]
        · rw [OwnLocalSlots_congr_abs _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rfl : (Ω.updateAbsEntries aid (A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w)))).locals = Ω.locals)]
          iapply (OwnLocalSlots_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? wit.llbcLoc Ω (fun _ _ => rfl) (fun _ _ _ _ => rfl)
            (fun x s hx => hcg.1 x _ (by cases s with | dead _ => simp [LocalSlot.containsSym] at hx | live _ => exact hx)) (fun x v hx => hcg.2.1 x v hx)
            (fun x v hx s e hs => hsymB_ext_fn Γ' Γ_symB' h1 s e (Or.inl ⟨x, v, hx, hs⟩)) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)).1; iexact Hloc
        ihave Han' : OwnAnonSlots sc.env wit.L Γ' Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.updateAbsEntries aid (A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w)))) $$ [Han]
        · rw [OwnAnonSlots_congr_abs _ _ _ _ _ _ _ _ _ _ (rfl : (Ω.updateAbsEntries aid (A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w)))).anons = Ω.anons)]
          iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon Ω (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun u v hu => hcg.2.2.1 u v hu)
            (fun u v hu => hcg.2.2.2.1 u v hu) (fun u v hu s e hs => hsymB_ext_fn Γ' Γ_symB' h1 s e (Or.inr (Or.inl ⟨u, v, hu, hs⟩))) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1; iexact Han
        ihave Hbdp1 : BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon (Ω.updateAbsEntries aid (A₀.entries.set idx (.loanShr ℓ_b (C_in.plug w)))) $$ [Hbdp]
        · iapply (boxDerefPtrCoherence_congr_abs sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon rfl rfl); iexact Hbdp
        ihave Hbag1 := hbag_tr $$ Hbag
        iapply (hpost_all Γ' Γ_symB' hmeta (hledger_ownsSnap_of_eq Γ' Γ_symB' h1 h8))
        iframe Hloc' Han' Hpoly HanonMut' Hbdp1 Hdag1 HshrDag1 Hbag1 Hled HabsLed Hstat Hdyn Hcomp
      cases hp : wit.S.get? (wit.L ℓ_b) with
      | none =>
        cases hf_i : (wit.F_abs aid)[idx] with
        | none | parked | shr _ => unfold InterpAbsEntryF at He_f; simp only [hp, hf_i] at He_f; icases He_f with %hf; cases hf
        | sub F_in =>
          ihave Hfrac0 : ∃ (τ_v : SymTy) (u_snap : LLBCVal), OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt F_in (C_in.plug v_old) τ_v u_snap $$ [He_f]
          · unfold InterpAbsEntryF; simp only [hp, hf_i]; iexact He_f
          icases Hfrac0 with ⟨%τ_v0, %u_snap, Hfrac_free⟩
          icases (delta.abs_interp_holeTy_aligned γt Ω env_exec wit aid idx ℓ_b C_in τ_old v_old F_in A₀ u_snap hwf hcoh hsbLeaf hsymBFree hleaf' hA₀_mem (findAbs?_id hfa).symm (Or.inr he₀)) $$ [Hfrac_free] with ⟨%τ_v, %hτ_aligned, Hfrac_al⟩
          · iexists τ_v0; iexact Hfrac_free
          ihave Hfrac := (OwnValLoanFrac_congr_ctx sc.env γt (fun _ _ => rfl) (fun _ _ => rfl) (fun s _ => hsymBFree_all s)
            (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl)).1 $$ Hfrac_al
          icases (hctx_replace C_in F_in τ_v u_snap hC_syms hC_symBs hno_owns hτ_aligned) $$ Hfrac with ⟨%Γ', %Γ_symB', %⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, Hfrac'⟩
          iapply (hfinish_loanShr Γ' Γ_symB' h1 h2 h3 h4 h5 h6 h7 h8 _ Hpre_f Hpost_f)
          unfold InterpAbsEntryF; simp only [hp, hf_i]; iexists τ_v, u_snap; iexact Hfrac'
      | some pin => cases hos : pin.ownsSnap with
        | true =>
          have hf_eq : (wit.F_abs aid)[idx] = .none := by unfold InterpAbsEntryF at He_f; simp only [hp, hos, ↓reduceIte] at He_f; icases He_f with %hf; exact hf
          -- For `ownsSnap = true` outer `.loanShr` inside `absHole`, pick canonical `Γ'` via `hval_pure` (since `v_old` cannot be `.symB`!).
          rcases hleaf with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
          · have hvp := hval_pure rfl; let Γ_sym := hvp.choose; obtain ⟨hpr_s, hsy_w, hsyB_f, hsb_s, _⟩ := hvp.choose_spec
            have hpin_sym : ∀ s e, (Ω'.containsSymB s ∨ s ∈ wit.complSyms) → wit.Γ_symB.get? s = some e →
                (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
                (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true) := fun s e hc hg => by
              rcases hc with hΩ' | hcm
              · rcases hcontains_symB_back s hΩ' with hm | ⟨_, hΩ⟩
                · exact absurd ((hnot_comp s hm).2.symm.trans hg) (by simp)
                · exact hpin_all.2.2.2.1 s e (Or.inl hΩ) hg
              · exact hpin_all.2.2.2.1 s e (Or.inr hcm) hg
            iapply (hfinish_loanShr Γ_sym wit.Γ_symB (fun s hs => ⟨hpr_s s hs, rfl⟩) hsy_w (fun σ₀ τ_b hc => False.elim (hsyB_f σ₀ τ_b hc))
              (fun σ_b e _ _ hm _ hg => absurd ((hnot_comp σ_b hm).2.symm.trans hg) (by simp))
              (fun σ_b e hm _ hg => absurd ((hnot_comp σ_b hm).2.symm.trans hg) (by simp)) hsb_s hpin_sym (fun _ _ _ => rfl) _ Hpre_f Hpost_f)
            unfold InterpAbsEntryF; simp only [hp, hos, ↓reduceIte, hf_eq]; ipureintro; rfl
          · exfalso
            have hfalse := (hownsSnap_facts.2 (.absHole aid idx (.loanShr ℓ_b C_in)) σ τ_old hread).2 aid idx (.loanShr ℓ_b C_in) rfl ℓ_b (by simp [ctxEnclosesLoanShr])
            simp [ShrLoanPin.ownsSnapFn, hp, hos] at hfalse
        | false =>
          cases hf_i : (wit.F_abs aid)[idx] with
          | none | parked | shr _ => unfold InterpAbsEntryF at He_f; simp only [hp, hos, Bool.false_eq_true, ↓reduceIte, hf_i] at He_f; icases He_f with %hf; cases hf
          | sub F_in =>
            ihave Hfrac0 : ∃ τ_v : SymTy, OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt F_in (C_in.plug v_old) τ_v pin.valLlbc $$ [He_f]
            · unfold InterpAbsEntryF; simp only [hp, hos, Bool.false_eq_true, ↓reduceIte, hf_i]; iexact He_f
            icases Hfrac0 with ⟨%τ_v0, Hfrac_free⟩
            icases (delta.abs_interp_holeTy_aligned γt Ω env_exec wit aid idx ℓ_b C_in τ_old v_old F_in A₀ pin.valLlbc hwf hcoh hsbLeaf hsymBFree hleaf' hA₀_mem (findAbs?_id hfa).symm (Or.inr he₀)) $$ [Hfrac_free] with ⟨%τ_v, %hτ_aligned, Hfrac_al⟩
            · iexists τ_v0; iexact Hfrac_free
            ihave Hfrac := (OwnValLoanFrac_congr_ctx sc.env γt (fun _ _ => rfl) (fun _ _ => rfl) (fun s _ => hsymBFree_all s)
              (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl)).1 $$ Hfrac_al
            icases (hctx_replace C_in F_in τ_v pin.valLlbc hC_syms hC_symBs hno_owns hτ_aligned) $$ Hfrac with ⟨%Γ', %Γ_symB', %⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, Hfrac'⟩
            iapply (hfinish_loanShr Γ' Γ_symB' h1 h2 h3 h4 h5 h6 h7 h8 _ Hpre_f Hpost_f)
            unfold InterpAbsEntryF; simp only [hp, hos, Bool.false_eq_true, ↓reduceIte, hf_i]; iexists τ_v; iexact Hfrac'

