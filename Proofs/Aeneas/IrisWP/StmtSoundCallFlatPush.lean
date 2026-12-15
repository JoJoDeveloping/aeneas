/-
  Wave-3C Flat Function Call Stage-7 Push (`Aeneas.IrisWP.StmtSoundCallFlatPush`,
  Milestone `M62` Part 2c / Phase 2).

  Bridges `StmtSoundCallFlatPushCore` and Stage 7–8 (`StmtSoundCallFlatSetup` /
  `StmtSoundCallFlat`):
  - `CharonStateInterpBody_pushCallDag` (Phase-2 multi-abstraction push into
    `CharonStateCoreBody`, `LocalShrLoanLedger`, `AbsShrLoanLedger`, `InterpAbsShrDagEager`,
    `CallShrWandsBag`, & `AbsShrSidecar`).
-/
import Proofs.Aeneas.IrisWP.StmtSoundCallFlatPushCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open _root_.MiniRust.LLBC.Reg
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 4a: Stage 7 Multi-Abstraction Push (`CharonStateInterpBody_pushCallDag`) & Helpers -/

section Stage7PushCallDag

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem call_abs_eq_of_id_eq :
    ∀ {xs : List RegionAbs}, (xs.map RegionAbs.id).Nodup →
      ∀ {A₁ A₂ : RegionAbs}, A₁ ∈ xs → A₂ ∈ xs → A₁.id = A₂.id → A₁ = A₂
  | [], _, _, _, h1, _, _ => by cases h1
  | B :: Bs, hnd, A₁, A₂, h1, h2, hid => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd (hid ▸ List.mem_map_of_mem h2') hnd.1
    · exact absurd (hid.symm ▸ List.mem_map_of_mem h1') hnd.1
    · exact call_abs_eq_of_id_eq hnd.2 h1' h2' hid

private theorem callPush_giveBackSlotTy?_eq_none_of_hasBorrows_false (r : RegionVar) :
    ∀ (ty : SymTy), ty.hasBorrows = false → ty.giveBackSlotTy? [r] = none
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _
  | .typeVar _, _ | .traitType _ _, _ | .never, _ | .ref _ _ .Shared, _ => by
    simp [SymTy.giveBackSlotTy?]
  | .ref _ _ .Mut, h => by simp [SymTy.hasBorrows] at h
  | .box inner, h | .pattern inner _, h => by
    rw [SymTy.giveBackSlotTy?]; exact callPush_giveBackSlotTy?_eq_none_of_hasBorrows_false r inner
      (by simpa [SymTy.hasBorrows] using h)
  | .array elem _, h | .slice elem, h => by
    rw [SymTy.giveBackSlotTy?.eq_def]; dsimp only
    rw [callPush_giveBackSlotTy?_eq_none_of_hasBorrows_false r elem (by simpa [SymTy.hasBorrows] using h)]; rfl
  | .tuple elems, h => by
    rw [SymTy.hasBorrows, List.any_eq_false] at h
    rw [SymTy.giveBackSlotTy?]
    have hm : (elems.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) = [] := by
      rw [List.filterMap_eq_nil_iff]; rintro ⟨e, he⟩ _
      have h_lt : sizeOf e < 1 + sizeOf elems := SymTy.tuple.sizeOf_spec elems ▸ SymTy.mem_tuple_sizeOf_lt he
      have hne := Bool.eq_false_iff.mpr fun ht => h ⟨e, he⟩ (List.mem_attach _ _) ht
      simp [callPush_giveBackSlotTy?_eq_none_of_hasBorrows_false r e hne]
    rw [hm]; rfl
  | .adt id rs ts cs trs, h => by
    rw [SymTy.hasBorrows, Bool.or_eq_false_iff, Bool.or_eq_false_iff, List.any_eq_false, List.any_eq_false] at h
    have hrs : (rs.any ([r].contains ·)) = false := by
      cases rs with | nil => rfl | cons _ _ => simp at h
    rw [SymTy.giveBackSlotTy?]; dsimp only
    split
    · rename_i hcond
      simp only [Bool.not_eq_true', hrs, Bool.false_or, List.isEmpty_eq_false_iff,
        ne_eq, List.filterMap_eq_nil_iff] at hcond
      exfalso; apply hcond; rintro ⟨e, he⟩ _
      have h_lt : sizeOf e < 1 + sizeOf id + sizeOf rs + sizeOf ts + sizeOf cs + sizeOf trs :=
        SymTy.adt.sizeOf_spec id rs ts cs trs ▸ SymTy.mem_adt_types_sizeOf_lt he
      have hne := Bool.eq_false_iff.mpr fun ht => h.1.2 ⟨e, he⟩ (List.mem_attach _ _) ht
      exact callPush_giveBackSlotTy?_eq_none_of_hasBorrows_false r e hne
    · rfl
termination_by ty => sizeOf ty
decreasing_by all_goals simp_wf; all_goals (try change sizeOf id = id at *); all_goals omega

private noncomputable def callPush_absShrSide_insertPending
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (aidOf : PendingRetAbsShr T GF Eff pc L S γt → AbsId)
    (pending : List (PendingRetAbsShr T GF Eff pc L S γt))
    (hpend_nd : (pending.map (·.ℓ_root)).Nodup)
    (side : AbsShrSidecar T GF Eff pc sc.env γt)
    (hpend_fr : ∀ x ∈ pending, ∀ s ∈ side.entries, s.ℓ_root ≠ x.ℓ_root) :
    { side' : AbsShrSidecar T GF Eff pc sc.env γt //
      (∀ s' ∈ side'.entries, s' ∈ side.entries ∨ (∃ x ∈ pending, s'.ℓ_root = x.ℓ_root) ∧ s'.addrPin? = none) ∧
      (∀ s ∈ side.entries, s ∈ side'.entries) ∧
      (∀ x ∈ pending, ∃ s ∈ side'.entries,
        s.aid = aidOf x ∧ s.ℓ_root = x.ℓ_root ∧ s.ℓ_phys = x.ℓ_phys ∧ s.pin = x.pin ∧
        s.snap = x.snap ∧ s.topLevelOnly = true) } :=
  match pending with
  | [] => ⟨side, fun _ h => Or.inl h, fun _ h => h, fun _ h => by cases h⟩
  | x :: xs =>
    let hnd_cons := List.nodup_cons.mp hpend_nd
    let ih := callPush_absShrSide_insertPending Γ Γ_symB aidOf xs hnd_cons.2
      side (fun y hy => hpend_fr y (.tail _ hy))
    let ent : AbsShrSidecarEntry T GF Eff pc sc.env γt :=
      AbsShrSidecarEntry.mkPassthroughEmpty (aidOf x) x.ℓ_root x.ℓ_phys x.snap x.τ_snap x.pin L Γ Γ_symB S x.hval
    have hfr_ent : ∀ s' ∈ ih.1.entries, s'.ℓ_root ≠ ent.ℓ_root := by
      intro s' hs' heq
      rcases ih.2.1 s' hs' with h_old | ⟨⟨y, hy, heqy⟩, _⟩
      · exact hpend_fr x (.head _) s' h_old heq
      · exact hnd_cons.1 (List.mem_map.mpr ⟨y, hy, heqy.symm.trans heq⟩)
    ⟨ih.1.insert ent hfr_ent,
      fun s' hs' => by
        rcases List.mem_cons.mp hs' with rfl | htl
        · exact Or.inr ⟨⟨x, .head _, rfl⟩, rfl⟩
        · exact (ih.2.1 s' htl).imp id fun ⟨⟨y, hy, hr⟩, hap⟩ => ⟨⟨y, .tail _ hy, hr⟩, hap⟩,
      fun s hs => List.mem_cons_of_mem _ (ih.2.2.1 s hs),
      fun y hy => by
        rcases List.mem_cons.mp hy with rfl | htl
        · exact ⟨ent, .head _, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · obtain ⟨s, hs, h4⟩ := ih.2.2.2 y htl
          exact ⟨s, .tail _ hs, h4⟩⟩

private theorem callPush_symEnvCoherence
    (sc : CharonStateCtx T GF Eff pc krate fd) {γt : LLBCThreadId}
    (Ω : SymState) (env env' : SymExecEnv sc.ctx)
    (wc : CharonStateWitCore sc γt Ω env)
    (As : List RegionAbs)
    (hflat_entries : ∀ A ∈ As, ∀ e ∈ A.entries,
      (∃ ℓ τ, e = .borrowShr ℓ τ) ∨
      (∃ ℓ τ, e = .borrowMut ℓ (.ignored τ) ∧ τ.hasBorrows = false) ∨
      (∃ ℓ τ, e = .loanMut ℓ τ ∧ τ.hasBorrows = false) ∨
      (∃ ℓ σ τ, e = .loanShr ℓ (.sym σ τ)))
    (hA_sym_coh : ∀ A ∈ As, ∀ ℓ σ τ', .loanShr ℓ (.sym σ τ') ∈ A.entries →
      ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? τ' = some H)
        (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier τ'),
        wc.Γ.Binds σ H a_hi ∧ env'.vals σ τ' = some a_l1 ∧ wc.vals_symB σ τ' = some a_l1 ∧
        sc.bridge.rel τ' H hres a_l1 a_hi ∧
        ∀ τ₀, wc.vals_symB σ τ₀ = env'.vals σ τ₀)
    (hA_shrLoanSnap : ∀ A ∈ As, ∀ ℓ ty_b τ, .borrowShr ℓ ty_b ∈ A.entries →
      ty_b.eqUpToErasedRegions τ = true → sc.ctx.carrier ty_b = sc.ctx.carrier τ →
      (∃ t_loan snap, findLoanShr? Ω ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
        t_loan.read? Ω = some (.loanShr ℓ snap) ∧
        ∃ a_snap, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals snap τ a_snap) ∨
      (∃ gid entry, sc.sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
        entry.symTy.eqUpToRegions τ = true ∧ sc.ctx.carrier entry.symTy = sc.ctx.carrier τ) ∨
      (∃ ty_s a_st, Ω.getStaticLoan? ℓ = some ty_s ∧
        (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ) ∧
        env.vals.stat ℓ ty_s = some a_st ∧
        ty_s.eqUpToRegions τ = true ∧ sc.ctx.carrier ty_s = sc.ctx.carrier τ))
    (hvals_eq : env'.vals = env.vals)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wc.Γ wc.Γ_symB wc.S wc.L env wc.vals_symB wc.extShrLoans) :
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      (Ω.pushAbsList As) wc.Γ wc.Γ_symB wc.S wc.L env' wc.vals_symB wc.extShrLoans := by
  have hAs_noSymB : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ σ τ', ¬ symValContainsSymBTy σ τ' (match e with | .borrowMut _ v => v | .loanShr _ sn => sn | _ => .bot .unit) := by
    intro A hA e he σ τ' hsb
    rcases hflat_entries A hA e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;> cases hsb
  refine
    { staticSigValid := hcoh.staticSigValid
      staticLoansWf := hcoh.staticLoansWf
      symCoherent := fun σ τ' hc => by
        have hor : SymStateContainsEnvSymTy Ω σ τ' ∨
            ∃ A ∈ As, ∃ ℓ, .loanShr ℓ (.sym σ τ') ∈ A.entries := by
          rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hsub⟩
          · exact Or.inl (Or.inl ⟨x, v, hx, hv⟩)
          · exact Or.inl (Or.inr (Or.inl ⟨u, v, hu, hv⟩))
          · simp only [SymState.pushAbsList, List.mem_append] at hA
            rcases hA with hA | hA
            · exact Or.inl (Or.inr (Or.inr ⟨A, hA, hsub⟩))
            · rcases hsub with ⟨ℓ, v, hbm, hv⟩ | ⟨ℓ, sn, hsn, hv⟩
              · exfalso; rcases hflat_entries A hA _ hbm with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;>
                  (cases h; try cases hv)
              · rcases hflat_entries A hA _ hsn with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨ℓ', σ', τ₀, h⟩ <;> cases h
                cases hv; exact Or.inr ⟨A, hA, ℓ, hsn⟩
        rcases hor with hc₀ | ⟨A, hA, ℓ, hsn⟩
        · have hm : σ ∈ Ω.allSyms := (mem_allSyms_iff_containsSym Ω σ).mpr (by
            rcases hc₀ with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ⟨ℓ, v, hbm, hv⟩ | ⟨ℓ, sn, hsn, hv⟩⟩
            · exact Or.inl ⟨x, v, hx, call_symValContainsSymTy_containsSym hv⟩
            · exact Or.inr (Or.inl ⟨u, v, hu, call_symValContainsSymTy_containsSym hv⟩)
            · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ v, hbm, by simp [AbsProjEntry.containsSym, call_symValContainsSymTy_containsSym hv]⟩⟩)
            · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ sn, hsn, by simp [AbsProjEntry.containsSym, call_symValContainsSymTy_containsSym hv]⟩⟩))
          rcases hcoh.symCoherent σ τ' hc₀ with ⟨H, hres, a_hi, a_l1, hb, hv, hrel⟩ | ⟨el, len, H, hres, a_hi, asl, aarr, rfl, hb, hv1, hv2, hl, hc', hrel⟩
          · exact Or.inl ⟨H, hres, a_hi, a_l1, hb, by rw [hvals_eq]; exact hv, hrel⟩
          · exact Or.inr ⟨el, len, H, hres, a_hi, asl, aarr, rfl, hb, by rw [hvals_eq]; exact hv1,
              by rw [hvals_eq]; exact hv2, hl, hc', hrel⟩
        · obtain ⟨H, hres, a_hi, a_l1, hb, hv, _, hrel, _⟩ := hA_sym_coh A hA ℓ σ τ' hsn
          exact Or.inl ⟨H, hres, a_hi, a_l1, hb, hv, hrel⟩
      symBCoherent := fun σ τ' hc => by
        have hc₀ : SymStateContainsEnvSymBTy Ω σ τ' := by
          rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hsub⟩
          · exact Or.inl ⟨x, v, hx, hv⟩
          · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
          · simp only [SymState.pushAbsList, List.mem_append] at hA
            rcases hA with hA | hA
            · exact Or.inr (Or.inr ⟨A, hA, hsub⟩)
            · exfalso; rcases hsub with ⟨ℓ, v, hbm, hv⟩ | ⟨ℓ, sn, hsn, hv⟩
              · exact hAs_noSymB A hA _ hbm σ τ' hv
              · exact hAs_noSymB A hA _ hsn σ τ' hv
        have hpush_ghost : ((Ω.pushAbsList As).withGhostStaticLoans wc.extShrLoans) =
            (Ω.withGhostStaticLoans wc.extShrLoans).pushAbsList As := rfl
        rw [hpush_ghost]
        rcases hcoh.symBCoherent σ τ' hc₀ with ⟨e, a_l1, heq, hg, ho, hv, hev⟩ | ⟨el, len, e, a_sl, a_arr, heq, rfl, ho, hg, hsl, harr, hlen, hcast, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, hg, ho, by rw [hvals_eq]; exact hv, call_evalSymVal_pushAbsList wc.vals_symB hev⟩
        · exact Or.inr ⟨el, len, e, a_sl, a_arr, heq, rfl, ho, hg, by rw [hvals_eq]; exact hsl,
            by rw [hvals_eq]; exact harr, hlen, hcast, call_evalSymVal_pushAbsList wc.vals_symB hev⟩
      symBPlainSymCoherent := fun σ_b e s τ₀ hΩ hg hc => by
        have hΩ₀ : Ω.containsSymB σ_b := by
          rcases hΩ with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hsub⟩
          · exact Or.inl ⟨x, v, hx, hv⟩
          · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
          · simp only [SymState.pushAbsList, List.mem_append] at hA
            rcases hA with hA | hA
            · exact Or.inr (Or.inr ⟨A, hA, hsub⟩)
            · exfalso; obtain ⟨ent, hent, hce⟩ := List.any_eq_true.mp hsub
              rcases hflat_entries A hA ent hent with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;>
                simp [AbsProjEntry.containsSymB, SymVal.containsSymB] at hce
        exact hcoh.symBPlainSymCoherent σ_b e s τ₀ hΩ₀ hg hc
      symBInnerCoherent := fun σ_b e hΩ hg => by
        have hΩ₀ : Ω.containsSymB σ_b := by
          rcases hΩ with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hsub⟩
          · exact Or.inl ⟨x, v, hx, hv⟩
          · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
          · simp only [SymState.pushAbsList, List.mem_append] at hA
            rcases hA with hA | hA
            · exact Or.inr (Or.inr ⟨A, hA, hsub⟩)
            · exfalso; obtain ⟨ent, hent, hce⟩ := List.any_eq_true.mp hsub
              rcases hflat_entries A hA ent hent with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;>
                simp [AbsProjEntry.containsSymB, SymVal.containsSymB] at hce
        change SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig ((Ω.withGhostStaticLoans wc.extShrLoans).pushAbsList As)
          wc.vals_symB e.inner e.valSym e.origTy
        exact call_symBInnerCoherent_pushAbsList wc.vals_symB e.inner e.valSym e.origTy (hcoh.symBInnerCoherent σ_b e hΩ₀ hg)
      pinCoherent := fun ℓ_r snap H a_hi w u ⟨h, hr⟩ hp => by
        have hread0 : h.read? Ω = some (.loanShr ℓ_r snap) := by cases h <;> exact hr
        obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ_r snap H a_hi w u ⟨h, hread0⟩ hp
        exact ⟨τ_s, hres, a_l1, hrel, by rw [hvals_eq]; exact call_evalSymVal_pushAbsList env.vals hev⟩
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
        have liftRes :
            (∃ t_loan snap, findLoanShr? Ω ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
              t_loan.read? Ω = some (.loanShr ℓ snap) ∧
              ∃ a_snap, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals snap τ a_snap) ∨
            (∃ gid entry, sc.sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
              entry.symTy.eqUpToRegions τ = true ∧ sc.ctx.carrier entry.symTy = sc.ctx.carrier τ) ∨
            (∃ ty_s a_st, Ω.getStaticLoan? ℓ = some ty_s ∧
              (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ) ∧
              env.vals.stat ℓ ty_s = some a_st ∧
              ty_s.eqUpToRegions τ = true ∧ sc.ctx.carrier ty_s = sc.ctx.carrier τ) →
            (∃ t_loan snap, findLoanShr? (Ω.pushAbsList As) ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
              t_loan.read? (Ω.pushAbsList As) = some (.loanShr ℓ snap) ∧
              ∃ a_snap, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.pushAbsList As) env'.vals snap τ a_snap) ∨
            (∃ gid entry, sc.sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
              entry.symTy.eqUpToRegions τ = true ∧ sc.ctx.carrier entry.symTy = sc.ctx.carrier τ) ∨
            (∃ ty_s a_st, (Ω.pushAbsList As).getStaticLoan? ℓ = some ty_s ∧
              (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ) ∧
              env'.vals.stat ℓ ty_s = some a_st ∧
              ty_s.eqUpToRegions τ = true ∧ sc.ctx.carrier ty_s = sc.ctx.carrier τ) := by
          rintro (⟨t_l, sn, hf, ht, hr, a, hev⟩ | hsg | ⟨ty_s, a_st, hst, hng, hval_s, heq_s, hcar_s⟩)
          · have h1 := call_findLoanShr?_pushAbsList (As := As) ht hf
            exact Or.inl ⟨t_l, sn, h1.1, ht, h1.2.trans hr, a, by rw [hvals_eq]; exact call_evalSymVal_pushAbsList env.vals hev⟩
          · exact Or.inr (Or.inl hsg)
          · exact Or.inr (Or.inr ⟨ty_s, a_st, hst, hng, by rw [hvals_eq]; exact hval_s, heq_s, hcar_s⟩)
        rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hsub⟩
        · exact liftRes (hcoh.shrLoanSnapEval ℓ ty_b τ (Or.inl ⟨x, v, hx, hv⟩) heq hcar)
        · exact liftRes (hcoh.shrLoanSnapEval ℓ ty_b τ (Or.inr (Or.inl ⟨u, v, hu, hv⟩)) heq hcar)
        · simp only [SymState.pushAbsList, List.mem_append] at hA
          rcases hA with hA | hA
          · exact liftRes (hcoh.shrLoanSnapEval ℓ ty_b τ (Or.inr (Or.inr ⟨A, hA, hsub⟩)) heq hcar)
          · rcases hsub with hbs | ⟨ℓ', v, hls, hv⟩ | ⟨ℓ', v, hbm, hv⟩
            · exact liftRes (hA_shrLoanSnap A hA ℓ ty_b τ hbs heq hcar)
            · exfalso; rcases hflat_entries A hA (.loanShr ℓ' v) hls with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h
              cases hv
            · exfalso; rcases hflat_entries A hA (.borrowMut ℓ' v) hbm with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h
              cases hv
      resLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
        obtain ⟨t_l, sn, hf, ht, hr, a, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ hc heq hcar
        have h1 := call_findLoanShr?_pushAbsList (As := As) ht hf
        exact ⟨t_l, sn, h1.1, ht, h1.2.trans hr, a, by rw [hvals_eq]; exact call_evalSymVal_pushAbsList env.vals hev⟩ }

private theorem callPush_extRootLoanMapInj
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω_preArgs Ω : SymState} {env : SymExecEnv sc.ctx} {env' : SymExecEnv sc.ctx}
    {wc : CharonStateWitCore sc γt Ω env} {wit₀ : CharonStateWit sc γt Ω_preArgs env'}
    {As : List RegionAbs} {pending : List (PendingRetAbsShr T GF Eff pc wc.L wc.S γt)}
    (hflat_entries : ∀ A ∈ As, ∀ e ∈ A.entries,
      (∃ ℓ τ, e = .borrowShr ℓ τ) ∨
      (∃ ℓ τ, e = .borrowMut ℓ (.ignored τ) ∧ τ.hasBorrows = false) ∨
      (∃ ℓ τ, e = .loanMut ℓ τ ∧ τ.hasBorrows = false) ∨
      (∃ ℓ σ τ, e = .loanShr ℓ (.sym σ τ)))
    (hA_ext_mut_old : ∀ A ∈ As, ∀ ℓ v, .borrowMut ℓ v ∈ A.entries → ℓ ∈ sc.ext.mutLoans → ExtMutInState sc.ext Ω_preArgs ℓ)
    (hinj₀ : ExtRootLoanMapInj sc.ext Ω_preArgs sc.sglob wit₀.L)
    (hsub_pre_root : ∀ ℓ₀, IsExtPhysicalRootLoan sc.ext Ω sc.sglob ℓ₀ → IsExtPhysicalRootLoan sc.ext Ω_preArgs sc.sglob ℓ₀)
    (hsub_pre_nonStat : ∀ ℓ₀,
      (SymHoleHostedLoanShr Ω ℓ₀ ∨ SymHoleHostedLoanMut Ω ℓ₀ ∨ ExtMutInState sc.ext Ω ℓ₀) →
      (SymHoleHostedLoanShr Ω_preArgs ℓ₀ ∨ SymHoleHostedLoanMut Ω_preArgs ℓ₀ ∨ ExtMutInState sc.ext Ω_preArgs ℓ₀))
    (hL_pre_root : ∀ ℓ₀, IsExtPhysicalRootLoan sc.ext Ω_preArgs sc.sglob ℓ₀ → wc.L ℓ₀ = wit₀.L ℓ₀)
    (hL_wit0 : ∀ e ∈ wit₀.ledger.entries, wc.L e.ℓ_root = e.ℓ_phys)
    (hloc_hosted : ∀ ℓ_r sn,
      (∃ h : SymHole, h.read? Ω = some (.loanShr ℓ_r sn)) ↔
      (∃ h : SymHole, h.read? Ω_preArgs = some (.loanShr ℓ_r sn)))
    (hpend_cov : ∀ A ∈ As, ∀ ℓ sn, .loanShr ℓ sn ∈ A.entries → ∃ x ∈ pending, x.ℓ_root = ℓ)
    (hpend_disj_loc : ∀ x ∈ pending, ∀ e ∈ wit₀.ledger.entries, x.ℓ_phys ≠ e.ℓ_phys)
    (hinj : ExtRootLoanMapInj sc.ext Ω sc.sglob wc.L) :
    ExtRootLoanMapInj sc.ext (Ω.pushAbsList As) sc.sglob wc.L := by
  have hsubRoot : ∀ ℓ₀, IsExtPhysicalRootLoan sc.ext (Ω.pushAbsList As) sc.sglob ℓ₀ →
      IsExtPhysicalRootLoan sc.ext Ω_preArgs sc.sglob ℓ₀ := fun ℓ₀ hr => by
    rcases hr with ⟨h, sn, hr⟩ | hst | ⟨h, ty, hr⟩ | ⟨hext, hbm⟩
    · exact hsub_pre_root ℓ₀ (Or.inl ⟨h, sn, by cases h <;> exact hr⟩)
    · exact hsub_pre_root ℓ₀ (Or.inr (Or.inl hst))
    · exact hsub_pre_root ℓ₀ (Or.inr (Or.inr (Or.inl ⟨h, ty, by cases h <;> exact hr⟩)))
    · rcases hbm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hbmA⟩
      · exact hsub_pre_root ℓ₀ (Or.inr (Or.inr (Or.inr ⟨hext, Or.inl ⟨x, v, hx, hv⟩⟩)))
      · exact hsub_pre_root ℓ₀ (Or.inr (Or.inr (Or.inr ⟨hext, Or.inr (Or.inl ⟨u, v, hu, hv⟩)⟩)))
      · simp only [SymState.pushAbsList, List.mem_append] at hA
        rcases hA with hA | hA
        · exact hsub_pre_root ℓ₀ (Or.inr (Or.inr (Or.inr ⟨hext, Or.inr (Or.inr ⟨A, hA, hbmA⟩)⟩)))
        · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hbmA
          rcases hflat_entries A hA e he with ⟨_, _, rfl⟩ | ⟨ℓ', τ', rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩
          · simp [AbsProjEntry.containsBorrowMut] at hce
          · simp only [AbsProjEntry.containsBorrowMut, Bool.or_eq_true, beq_iff_eq,
              SymVal.containsBorrowMut, Bool.false_eq_true, or_false] at hce
            subst hce; exact Or.inr (Or.inr (Or.inr (hA_ext_mut_old A hA ℓ₀ (.ignored τ') he hext)))
          · simp [AbsProjEntry.containsBorrowMut] at hce
          · simp [AbsProjEntry.containsBorrowMut, SymVal.containsBorrowMut] at hce
  refine ⟨hinj.staticId,
    fun ℓ₁ ℓ₂ h1 h2 heq => by
      have hr1 := hsubRoot ℓ₁ h1; have hr2 := hsubRoot ℓ₂ h2
      rw [hL_pre_root ℓ₁ hr1, hL_pre_root ℓ₂ hr2] at heq
      exact hinj₀.rootInj ℓ₁ ℓ₂ hr1 hr2 heq,
    fun ℓ₀ hns e he => by
      have hns₀ : SymHoleHostedLoanShr Ω_preArgs ℓ₀ ∨ SymHoleHostedLoanMut Ω_preArgs ℓ₀ ∨
          ExtMutInState sc.ext Ω_preArgs ℓ₀ := by
        rcases hns with h | h | h
        · exact hsub_pre_nonStat ℓ₀ (Or.inl h)
        · exact hsub_pre_nonStat ℓ₀ (Or.inr (Or.inl h))
        · rcases h with ⟨hext, ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hbmA⟩⟩
          · exact hsub_pre_nonStat ℓ₀ (Or.inr (Or.inr ⟨hext, Or.inl ⟨x, v, hx, hv⟩⟩))
          · exact hsub_pre_nonStat ℓ₀ (Or.inr (Or.inr ⟨hext, Or.inr (Or.inl ⟨u, v, hu, hv⟩)⟩))
          · simp only [SymState.pushAbsList, List.mem_append] at hA
            rcases hA with hA | hA
            · exact hsub_pre_nonStat ℓ₀ (Or.inr (Or.inr ⟨hext, Or.inr (Or.inr ⟨A, hA, hbmA⟩)⟩))
            · obtain ⟨e', he', hce⟩ := List.any_eq_true.mp hbmA
              rcases hflat_entries A hA e' he' with ⟨_, _, rfl⟩ | ⟨ℓ', τ', rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩
              · simp [AbsProjEntry.containsBorrowMut] at hce
              · simp only [AbsProjEntry.containsBorrowMut, Bool.or_eq_true, beq_iff_eq,
                  SymVal.containsBorrowMut, Bool.false_eq_true, or_false] at hce
                subst hce; exact Or.inr (Or.inr (hA_ext_mut_old A hA ℓ₀ (.ignored τ') he' hext))
              · simp [AbsProjEntry.containsBorrowMut] at hce
              · simp [AbsProjEntry.containsBorrowMut, SymVal.containsBorrowMut] at hce
      have hr₀ : IsExtPhysicalRootLoan sc.ext Ω_preArgs sc.sglob ℓ₀ :=
        hns₀.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)
      rw [hL_pre_root ℓ₀ hr₀]
      exact hinj₀.nonStaticDisj ℓ₀ hns₀ e he,
    fun ℓ₁ ℓ₂ h1 h2 => ?_⟩
  · obtain ⟨A, hA, sn, hsn⟩ := h2
    simp only [SymState.pushAbsList, List.mem_append] at hA
    rcases hA with hA | hA
    · exact hinj.symAbsPhysDisj ℓ₁ ℓ₂ h1 ⟨A, hA, sn, hsn⟩
    · obtain ⟨x, hx, rfl⟩ := hpend_cov A hA ℓ₂ sn hsn
      obtain ⟨h, sn₀, hr₀⟩ := h1
      obtain ⟨h', hr'⟩ := (hloc_hosted ℓ₁ sn₀).mp ⟨h, hr₀⟩
      obtain ⟨e, he, rfl⟩ := wit₀.ledger.covers ℓ₁ ⟨h', sn₀, hr'⟩
      rw [hL_wit0 e he, x.hL]
      exact Ne.symm (hpend_disj_loc x hx e he)

private theorem callPush_charonWireCoherent
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω : SymState} {env env' : SymExecEnv sc.ctx}
    {wc : CharonStateWitCore sc γt Ω env} (As : List RegionAbs)
    (hfr : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hno_ext_par : ∀ A ∈ As, ∀ p ∈ A.parents, ∃ B ∈ As, B.id = p)
    (hflat_entries : ∀ A ∈ As, ∀ e ∈ A.entries,
      (∃ ℓ τ, e = .borrowShr ℓ τ) ∨
      (∃ ℓ τ, e = .borrowMut ℓ (.ignored τ) ∧ τ.hasBorrows = false) ∨
      (∃ ℓ τ, e = .loanMut ℓ τ ∧ τ.hasBorrows = false) ∨
      (∃ ℓ σ τ, e = .loanShr ℓ (.sym σ τ)))
    (hA_loan_fresh : ∀ A ∈ As, ∀ ℓ ty, .loanMut ℓ ty ∈ A.entries →
      Ω.LoanFresh ℓ ∧
      (∀ ℓ' ty', .loanMut ℓ' ty' ∈ (As.flatMap RegionAbs.entries) → env.innerOrigin ℓ' = env.innerOrigin ℓ → ty'.eraseSlotTy = ty.eraseSlotTy) ∧
      (∀ x ∈ Ω.allLoans, env.innerOrigin x ≠ env.innerOrigin ℓ) ∧
      (∀ e_sl, ovsStripPatternsCore ty = .slice e_sl → False) ∧
      (∀ e_arr len_arr, ty = .array e_arr len_arr →
        (wc.U (wc.L ℓ) = none → ∀ B ∈ Ω.abs ++ As,
          (∀ ℓ' ty' e_sl, .loanMut ℓ' ty' ∈ B.entries → ovsStripPatternsCore ty' = .slice e_sl → wc.L ℓ' ≠ wc.L ℓ) ∧
          (∀ ℓ' v τ' e_sl, .borrowMut ℓ' v ∈ B.entries → v.absBorrowMutPointeeTy? = some τ' →
            ovsStripPatternsCore τ' = .slice e_sl → wc.L ℓ' ≠ wc.L ℓ)) ∧
        (∀ n, wc.U (wc.L ℓ) = some n → n = len_arr) ∧
        (∀ ℓ₂ e₂ len₂, hasLoanMutAt Ω ℓ₂ (.array e₂ len₂) → wc.L ℓ₂ = wc.L ℓ → len_arr = len₂) ∧
        (∀ B ∈ As, ∀ ℓ₂ e₂ len₂, .loanMut ℓ₂ (.array e₂ len₂) ∈ B.entries → wc.L ℓ₂ = wc.L ℓ → len_arr = len₂) ∧
        (wc.U (wc.L ℓ) = none → SlotResSliceArrayReady sc.ctx wc.slotRes wc.L wc.U (fun ℓ_s => ℓ_s ∈ Ω.allLoans ∧ wc.L ℓ_s = wc.L ℓ))))
    (hio_eq : env'.innerOrigin = env.innerOrigin)
    (hnot_As : ∀ B ∈ Ω.abs, (As.any (·.id == B.id)) = false)
    (hwire : CharonWireCoherent Ω env.innerOrigin wc.ectx) :
    CharonWireCoherent (Ω.pushAbsList As) env'.innerOrigin (call_ectxPushFlat wc.ectx As) :=
  { outerPipeIn_backed := fun C hC x hx => by
      simp only [SymState.pushAbsList, List.mem_append] at hC
      rcases hC with hC | hC
      · simp only [call_ectxPushFlat, hnot_As C hC, Bool.false_eq_true, ↓reduceIte] at hx
        obtain ⟨P, hP, hpar, hpo⟩ := hwire.outerPipeIn_backed C hC x hx
        exact ⟨P, by simp [SymState.pushAbsList, hP], hpar,
          by simp only [call_ectxPushFlat, hnot_As P hP, Bool.false_eq_true, ↓reduceIte]; exact hpo⟩
      · have hy : (As.any (·.id == C.id)) = true := List.any_eq_true.mpr ⟨C, hC, by simp⟩
        simp only [call_ectxPushFlat, hy, ↓reduceIte] at hx; cases hx
    innerIn_backed := fun C hC o r τ hm => by
      simp only [SymState.pushAbsList, List.mem_append] at hC
      rcases hC with hC | hC
      · simp only [call_ectxPushFlat, hnot_As C hC, Bool.false_eq_true, ↓reduceIte] at hm
        obtain ⟨hr, hne, hdisj⟩ := hwire.innerIn_backed C hC o r τ hm
        refine ⟨hr, hne, ?_⟩
        rcases hdisj with ⟨P, hP, hpar, ℓ₀, v₀, ty₀, he, hpt, htb, hio, hgb⟩ | ⟨M, hM, hm_par, hcan⟩
        · exact Or.inl ⟨P, by simp [SymState.pushAbsList, hP], hpar, ℓ₀, v₀, ty₀, he, hpt, htb, by rw [hio_eq]; exact hio, hgb⟩
        · exact Or.inr ⟨M, by simp [SymState.pushAbsList, hM], hm_par, hcan⟩
      · have hy : (As.any (·.id == C.id)) = true := List.any_eq_true.mpr ⟨C, hC, by simp⟩
        simp only [call_ectxPushFlat, hy, ↓reduceIte] at hm; cases hm
    innerOut_backed := fun P hP o r τ hm => by
      simp only [SymState.pushAbsList, List.mem_append] at hP
      rcases hP with hP | hP
      · simp only [call_ectxPushFlat, hnot_As P hP, Bool.false_eq_true, ↓reduceIte] at hm
        obtain ⟨hr, hne, hdisj⟩ := hwire.innerOut_backed P hP o r τ hm
        refine ⟨hr, hne, ?_⟩
        rcases hdisj with ⟨A, hA, hpar, ℓ, ty_in, he, htb, hio, hgb⟩ | ⟨M, hM, hm_par, hcan⟩
        · exact Or.inl ⟨A, by simp [SymState.pushAbsList, hA], hpar, ℓ, ty_in, he, htb, by rw [hio_eq]; exact hio, hgb⟩
        · exact Or.inr ⟨M, by simp [SymState.pushAbsList, hM], hm_par, hcan⟩
      · have hy : (As.any (·.id == P.id)) = true := List.any_eq_true.mpr ⟨P, hP, by simp⟩
        simp only [call_ectxPushFlat, hy, ↓reduceIte] at hm; cases hm
    loanMut_origin_ty_compat := fun A₁ hA₁ ℓ₁ ty₁ he₁ A₂ hA₂ ℓ₂ ty₂ he₂ heq r τ₁ τ₂ hgb₁ hgb₂ => by
      rw [hio_eq] at heq
      simp only [SymState.pushAbsList, List.mem_append] at hA₁ hA₂
      rcases hA₁ with hA₁ | hA₁ <;> rcases hA₂ with hA₂ | hA₂
      · exact hwire.loanMut_origin_ty_compat A₁ hA₁ ℓ₁ ty₁ he₁ A₂ hA₂ ℓ₂ ty₂ he₂ heq r τ₁ τ₂ hgb₁ hgb₂
      · have hm₁ : ℓ₁ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ₁).mpr
          (Or.inr (Or.inr (Or.inr ⟨A₁, hA₁, List.any_eq_true.mpr ⟨.loanMut ℓ₁ ty₁, he₁, by simp [AbsProjEntry.containsLoan]⟩⟩)))
        exact absurd heq ((hA_loan_fresh A₂ hA₂ ℓ₂ ty₂ he₂).2.2.1 ℓ₁ hm₁)
      · have hm₂ : ℓ₂ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ₂).mpr
          (Or.inr (Or.inr (Or.inr ⟨A₂, hA₂, List.any_eq_true.mpr ⟨.loanMut ℓ₂ ty₂, he₂, by simp [AbsProjEntry.containsLoan]⟩⟩)))
        exact absurd heq.symm ((hA_loan_fresh A₁ hA₁ ℓ₁ ty₁ he₁).2.2.1 ℓ₂ hm₂)
      · exfalso
        rcases hflat_entries A₁ hA₁ (.loanMut ℓ₁ ty₁) he₁ with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, hnb⟩ | ⟨_, _, _, h⟩ <;> cases h
        rw [callPush_giveBackSlotTy?_eq_none_of_hasBorrows_false r ty₁ hnb] at hgb₁; cases hgb₁
    borrowMut_origin_inj := fun A hA hc ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hne => by
      simp only [SymState.pushAbsList, List.mem_append] at hA
      rcases hA with hA | hA
      · rw [hio_eq]; exact hwire.borrowMut_origin_inj A hA hc ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hne
      · exfalso; rcases hflat_entries A hA (.borrowMut ℓ₁ v₁) he₁ with ⟨_, _, h⟩ | ⟨_, τ₁, h, hnb⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h
        simp [SymVal.absBorrowMutPointeeTy?] at hpt₁; subst hpt₁; simp [hnb] at htb₁
    innerOut_unsplit_complete_exact := fun A_outer hAo ℓ ty_in he htb r τ hne hcr hgb hex => by
      simp only [SymState.pushAbsList, List.mem_append] at hAo
      rcases hAo with hAo | hAo
      · obtain ⟨P₀, hP₀, hpar₀, hr₀⟩ := hex
        have hP₀_old : P₀ ∈ Ω.abs := by
          simp only [SymState.pushAbsList, List.mem_append] at hP₀
          rcases hP₀ with h | h; · exact h
          · obtain ⟨B, hB, hBid⟩ := hno_ext_par P₀ h A_outer.id hpar₀
            exact absurd ⟨A_outer, hAo, hBid.symm⟩ (hfr B hB)
        obtain ⟨P_t, hPt, hp_t, hr_t, hin_t, hex_t⟩ :=
          hwire.innerOut_unsplit_complete_exact A_outer hAo ℓ ty_in he htb r τ hne hcr hgb ⟨P₀, hP₀_old, hpar₀, hr₀⟩
        refine ⟨P_t, by simp [SymState.pushAbsList, hPt], hp_t, hr_t, ?_, ?_⟩
        · simp only [call_ectxPushFlat, hnot_As P_t hPt, Bool.false_eq_true, ↓reduceIte]
          rw [hio_eq]; exact hin_t
        · intro τ₀ hτ₀
          simp only [call_ectxPushFlat, hnot_As P_t hPt, Bool.false_eq_true, ↓reduceIte] at hτ₀
          rw [hio_eq] at hτ₀; exact hex_t τ₀ hτ₀
      · exfalso; rcases hflat_entries A_outer hAo (.loanMut ℓ ty_in) he with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, hnb⟩ | ⟨_, _, _, h⟩ <;> cases h
        simp [hnb] at htb
    innerIn_unreleased_complete_exact := fun P hP hcP ℓ v₀ ty₀ he hpt htb r τ hne hcr hgb hex => by
      simp only [SymState.pushAbsList, List.mem_append] at hP
      rcases hP with hP | hP
      · obtain ⟨C₀, hC₀, hpar₀, hr₀⟩ := hex
        have hC₀_old : C₀ ∈ Ω.abs := by
          simp only [SymState.pushAbsList, List.mem_append] at hC₀
          rcases hC₀ with h | h; · exact h
          · obtain ⟨B, hB, hBid⟩ := hno_ext_par C₀ h P.id hpar₀
            exact absurd ⟨P, hP, hBid.symm⟩ (hfr B hB)
        obtain ⟨C_t, hCt, hp_t, hr_t, hin_t, hex_t⟩ :=
          hwire.innerIn_unreleased_complete_exact P hP hcP ℓ v₀ ty₀ he hpt htb r τ hne hcr hgb ⟨C₀, hC₀_old, hpar₀, hr₀⟩
        refine ⟨C_t, by simp [SymState.pushAbsList, hCt], hp_t, hr_t, ?_, ?_⟩
        · simp only [call_ectxPushFlat, hnot_As C_t hCt, Bool.false_eq_true, ↓reduceIte]
          rw [hio_eq]; exact hin_t
        · intro τ₀ hτ₀
          simp only [call_ectxPushFlat, hnot_As C_t hCt, Bool.false_eq_true, ↓reduceIte] at hτ₀
          rw [hio_eq] at hτ₀; exact hex_t τ₀ hτ₀
      · exfalso; rcases hflat_entries P hP (.borrowMut ℓ v₀) he with ⟨_, _, h⟩ | ⟨_, τ₁, h, hnb⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h
        simp [SymVal.absBorrowMutPointeeTy?] at hpt; subst hpt; simp [hnb] at htb }

private theorem callPush_interpAbsDag
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω : SymState} {env env' : SymExecEnv sc.ctx}
    {wc : CharonStateWitCore sc γt Ω env} (As : List RegionAbs)
    (F_abs' : AbsId → List AbsEntryFrac)
    (hnd_id : (As.map RegionAbs.id).Nodup)
    (hfr : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hno_ext_par : ∀ A ∈ As, ∀ p ∈ A.parents, ∃ B ∈ As, B.id = p)
    (hno_old_par : ∀ C ∈ Ω.abs, ∀ A ∈ As, A.id ∉ C.parents)
    (hpar_old_exist : ∀ B ∈ Ω.abs, ∀ p ∈ B.parents, ∃ P ∈ Ω.abs, P.id = p)
    (hflat_entries : ∀ A ∈ As, ∀ e ∈ A.entries,
      (∃ ℓ τ, e = .borrowShr ℓ τ) ∨
      (∃ ℓ τ, e = .borrowMut ℓ (.ignored τ) ∧ τ.hasBorrows = false) ∨
      (∃ ℓ τ, e = .loanMut ℓ τ ∧ τ.hasBorrows = false) ∨
      (∃ ℓ σ τ, e = .loanShr ℓ (.sym σ τ)))
    (hA_in_origin : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ ℓ, e.containsLoan ℓ = true →
      env'.innerOrigin ℓ ∈ env'.usedOrigins)
    (hA_mut_compat : ∀ A ∈ As, ∀ ℓ τ, .borrowMut ℓ (.ignored τ) ∈ A.entries →
      loanMutEraseTyCompat Ω ℓ τ = true ∧
      (∀ e_sl, ovsStripPatternsCore τ = .slice e_sl → wc.U (wc.L ℓ) = none) ∧
      (∀ ty, hasLoanMutAt Ω ℓ ty →
        (τ.eqUpToRegions ty = true ∧ τ.eraseSlotTy = ty.eraseSlotTy) ∨
        (∃ e₁ e₂ len, τ = .slice e₁ ∧ ty = .array e₂ len ∧
          e₁.eqUpToRegions e₂ = true ∧ e₁.eraseSlotTy = e₂.eraseSlotTy ∧ wc.U (wc.L ℓ) = some len)) ∧
      (∀ e_sl, ovsStripPatternsCore τ = .slice e_sl → ∀ ℓ_arr e_arr len_arr,
        hasLoanMutAt Ω ℓ_arr (.array e_arr len_arr) → wc.U (wc.L ℓ_arr) = none → wc.L ℓ ≠ wc.L ℓ_arr))
    (hA_mut_disj : ∀ A ∈ As, ∀ ℓ τ, .borrowMut ℓ (.ignored τ) ∈ A.entries →
      ∀ B ∈ As, ∀ ty, .loanMut ℓ ty ∉ B.entries)
    (hA_loan_fresh : ∀ A ∈ As, ∀ ℓ ty, .loanMut ℓ ty ∈ A.entries →
      Ω.LoanFresh ℓ ∧
      (∀ ℓ' ty', .loanMut ℓ' ty' ∈ (As.flatMap RegionAbs.entries) → env.innerOrigin ℓ' = env.innerOrigin ℓ → ty'.eraseSlotTy = ty.eraseSlotTy) ∧
      (∀ x ∈ Ω.allLoans, env.innerOrigin x ≠ env.innerOrigin ℓ) ∧
      (∀ e_sl, ovsStripPatternsCore ty = .slice e_sl → False) ∧
      (∀ e_arr len_arr, ty = .array e_arr len_arr →
        (wc.U (wc.L ℓ) = none → ∀ B ∈ Ω.abs ++ As,
          (∀ ℓ' ty' e_sl, .loanMut ℓ' ty' ∈ B.entries → ovsStripPatternsCore ty' = .slice e_sl → wc.L ℓ' ≠ wc.L ℓ) ∧
          (∀ ℓ' v τ' e_sl, .borrowMut ℓ' v ∈ B.entries → v.absBorrowMutPointeeTy? = some τ' →
            ovsStripPatternsCore τ' = .slice e_sl → wc.L ℓ' ≠ wc.L ℓ)) ∧
        (∀ n, wc.U (wc.L ℓ) = some n → n = len_arr) ∧
        (∀ ℓ₂ e₂ len₂, hasLoanMutAt Ω ℓ₂ (.array e₂ len₂) → wc.L ℓ₂ = wc.L ℓ → len_arr = len₂) ∧
        (∀ B ∈ As, ∀ ℓ₂ e₂ len₂, .loanMut ℓ₂ (.array e₂ len₂) ∈ B.entries → wc.L ℓ₂ = wc.L ℓ → len_arr = len₂) ∧
        (wc.U (wc.L ℓ) = none → SlotResSliceArrayReady sc.ctx wc.slotRes wc.L wc.U (fun ℓ_s => ℓ_s ∈ Ω.allLoans ∧ wc.L ℓ_s = wc.L ℓ))))
    (hF_old : ∀ B ∈ Ω.abs, F_abs' B.id = wc.F_abs B.id)
    (hio_eq : env'.innerOrigin = env.innerOrigin) (huo_eq : env'.usedOrigins = env.usedOrigins)
    (hbacks_old : ∀ B ∈ Ω.abs, env'.backs B.id = env.backs B.id)
    (hbacks_fr : ∀ aid, (Ω.pushAbsList As).AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty sc.ctx))
    (hnot_As : ∀ B ∈ Ω.abs, (As.any (·.id == B.id)) = false) :
    let ectx' := call_ectxPushFlat wc.ectx As
    let slotRes' : SlotResMap sc.ctx GF := fun k =>
      match k with | .loan ℓ => if ℓ ∈ Ω.allLoans then wc.slotRes k else fun _ _ => iprop(emp) | _ => wc.slotRes k
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wc.L wc.Γ wc.Γ_symB wc.S γt wc.slotRes wc.U
      wc.ectx wc.edges wc.F_abs Ω env -∗
    ([∗list] A ∈ As, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wc.L wc.Γ wc.Γ_symB wc.S γt
      slotRes' wc.U ectx' env' wc.edges A (F_abs' A.id)) -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wc.L wc.Γ wc.Γ_symB wc.S γt slotRes' wc.U
      ectx' wc.edges F_abs' (Ω.pushAbsList As) env' := by
  intro ectx' slotRes'
  iintro Hdag_in HAs_in
  irevert Hdag_in; unfold InterpAbsDag; iintro ⟨%hdag, Hdag⟩
  have hslot_old : ∀ B ∈ Ω.abs, ∀ p ∈ absInKeys B ++ wc.ectx.inWiresOf B.id ++ absOutKeys B ++ wc.ectx.outWiresOf B.id,
      ∀ a, slotRes' p.1 p.2 a = wc.slotRes p.1 p.2 a := by
    intro B hB p hp a
    cases hpk : p.1 with
    | loan ℓ =>
      have hmem_abs : p ∈ absInKeys B ∨ p ∈ absOutKeys B := by
        simp only [List.mem_append] at hp
        rcases hp with ((h1 | h2) | h3) | h4
        · exact Or.inl h1
        · rw [EdgeResCtx.inWiresOf, List.mem_append] at h2
          rcases h2 with h2 | h2 <;> (rw [List.mem_map] at h2; rcases h2 with ⟨⟨_, _, _⟩, _, he⟩; simp [← he] at hpk)
        · exact Or.inr h3
        · rw [EdgeResCtx.outWiresOf, List.mem_append] at h4
          rcases h4 with h4 | h4 <;> (rw [List.mem_map] at h4; rcases h4 with ⟨⟨_, _, _⟩, _, he⟩; simp [← he] at hpk)
      have hℓ : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr (by
        rcases hmem_abs with h1 | h2
        · simp only [absInKeys, List.mem_flatMap] at h1
          rcases h1 with ⟨e, he, hp_e⟩; refine ⟨e, he, ?_⟩
          cases e with
          | loanMut ℓ' ty' =>
            simp only [absInKeysOfEntry, List.mem_singleton] at hp_e
            have hk_eq : p.1 = .loan ℓ' := congrArg Prod.fst hp_e
            rw [hk_eq] at hpk; cases hpk; simp [AbsProjEntry.containsLoan]
          | projLoans σ τ rs =>
            simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hp_e
            rcases hp_e with ⟨_, _, _, _, hpe⟩
            have hk_eq : p.1 = .proj σ _ := congrArg Prod.fst hpe.symm
            rw [hk_eq] at hpk; cases hpk
          | symProj σ τ rs isLoan =>
            cases isLoan
            · simp [absInKeysOfEntry] at hp_e
            · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hp_e
              rcases hp_e with ⟨_, _, _, _, hpe⟩
              have hk_eq : p.1 = .proj σ _ := congrArg Prod.fst hpe.symm
              rw [hk_eq] at hpk; cases hpk
          | _ => simp [absInKeysOfEntry] at hp_e
        · simp only [absOutKeys, List.mem_flatMap] at h2
          rcases h2 with ⟨e, he, hp_e⟩; refine ⟨e, he, ?_⟩
          cases e with
          | borrowMut ℓ' v =>
            simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList] at hp_e
            rcases hp_e with ⟨_, _, hpe⟩
            have hk_eq : p.1 = .loan ℓ' := congrArg Prod.fst hpe.symm
            rw [hk_eq] at hpk; cases hpk; simp [AbsProjEntry.containsLoan]
          | projBorrows σ τ rs =>
            simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hp_e
            rcases hp_e with ⟨_, _, _, _, hpe⟩
            have hk_eq : p.1 = .proj σ _ := congrArg Prod.fst hpe.symm
            rw [hk_eq] at hpk; cases hpk
          | symProj σ τ rs isLoan =>
            cases isLoan
            · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hp_e
              rcases hp_e with ⟨_, _, _, _, hpe⟩
              have hk_eq : p.1 = .proj σ _ := congrArg Prod.fst hpe.symm
              rw [hk_eq] at hpk; cases hpk
            · simp [absOutKeysOfEntry] at hp_e
          | _ => simp [absOutKeysOfEntry] at hp_e)⟩)))
      simp [slotRes', hℓ]
    | _ => rfl
  have hwf_c' : EdgeResCtxWF (Ω.pushAbsList As) ectx' :=
    call_ectxPushFlat_wf hdag.1 hnd_id hfr hno_ext_par hno_old_par
  have hwf_e' : HandoffEdgesWF (Ω.pushAbsList As) wc.edges := fun e he =>
    let ⟨h1, ⟨P, hP, hPid⟩, ⟨C, hC, hCid, hpar⟩⟩ := hdag.2.1 e he
    ⟨h1, ⟨P, by simp [SymState.pushAbsList, hP], hPid⟩, ⟨C, by simp [SymState.pushAbsList, hC], hCid, hpar⟩⟩
  have hcoh_proj' : ProjSlotTyCoherent (Ω.pushAbsList As) := by
    have hsub : ∀ σ r τ, SymStateProjTyAt (Ω.pushAbsList As) σ r τ → SymStateProjTyAt Ω σ r τ := fun σ r τ hp => by
      rcases hp with ⟨A, hA, e, he, hm⟩ | ⟨hb, hreg⟩
      · rcases List.mem_append.mp hA with hA | hA
        · exact Or.inl ⟨A, hA, e, he, hm⟩
        · exfalso; rcases hflat_entries A hA e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;> cases hm
      · refine Or.inr ⟨?_, hreg⟩
        rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩
        · exact Or.inl ⟨x, v, hx, hv⟩
        · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
        · rcases List.mem_append.mp hA with hA | hA
          · exact Or.inr (Or.inr ⟨A, hA, e, he, hsub⟩)
          · exfalso; rcases hflat_entries A hA e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;>
              rcases hsub with ⟨_, _, h, hs⟩ | ⟨_, _, h, hs⟩ <;> (try cases h) <;> cases hs
    intro σ r τ₁ τ₂ h1 h2; exact hdag.2.2.2.1 σ r τ₁ τ₂ (hsub σ r τ₁ h1) (hsub σ r τ₂ h2)
  have hhas_old_of_new : ∀ ℓ ty, hasLoanMutAt (Ω.pushAbsList As) ℓ ty →
      hasLoanMutAt Ω ℓ ty ∨ ∃ A ∈ As, .loanMut ℓ ty ∈ A.entries := fun ℓ ty hm => by
    rcases hm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩
    · exact Or.inl (Or.inl ⟨x, v, hx, hv⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨u, v, hu, hv⟩))
    · rcases List.mem_append.mp hA with hA | hA
      · exact Or.inl (Or.inr (Or.inr ⟨A, hA, e, he, hsub⟩))
      · rcases hflat_entries A hA e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;>
          rcases hsub with h | ⟨_, _, h, hv⟩ | ⟨_, _, h, hv⟩ <;> (try cases h) <;> (try cases hv) <;>
          exact Or.inr ⟨A, hA, he⟩
  have hloanMutCompat_push : ∀ ℓ τ, (∀ B ∈ As, ∀ ty, .loanMut ℓ ty ∉ B.entries) →
      loanMutEraseTyCompat Ω ℓ τ = true → loanMutEraseTyCompat (Ω.pushAbsList As) ℓ τ = true := by
    intro ℓ τ hno hc
    unfold loanMutEraseTyCompat at hc ⊢
    simp only [Bool.and_eq_true, SymState.pushAbsList, List.all_append] at hc ⊢
    refine ⟨hc.1, hc.2, List.all_eq_true.mpr fun B hB => List.all_eq_true.mpr fun e he => ?_⟩
    rcases hflat_entries B hB e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨ℓ', ty', rfl, _⟩ | ⟨_, _, _, rfl⟩
    · rfl
    · simp [valLoanMutCompat]
    · by_cases hl : ℓ' = ℓ
      · subst hl; exact absurd he (hno B hB ty')
      · simp [beq_false_of_ne hl]
    · simp [valLoanMutCompat]
  have hmut' : MutLoanSlotTyCoherent sc.env wc.L wc.U (Ω.pushAbsList As) := by
    intro A₁ hA₁ e₁ he₁ ℓ v he hv
    simp only [SymState.pushAbsList, List.mem_append] at hA₁
    rcases hA₁ with hA₁ | hA₁
    · obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hdag.2.2.2.2.1 A₁ hA₁ e₁ he₁ ℓ v he hv
      have hℓ_old : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr
        (Or.inr (Or.inr (Or.inr ⟨A₁, hA₁, List.any_eq_true.mpr ⟨e₁, he₁, by subst he; simp [AbsProjEntry.containsLoan]⟩⟩)))
      have hno_B : ∀ B ∈ As, ∀ ty, .loanMut ℓ ty ∉ B.entries := fun B hB ty hlm =>
        (hA_loan_fresh B hB ℓ ty hlm).1 ((mem_allLoans_iff_containsLoan Ω ℓ).mp hℓ_old)
      refine ⟨τ₂, hpt, hloanMutCompat_push ℓ τ₂ hno_B hcomp, hwf_sl, fun ty hty => ?_⟩
      rcases hhas_old_of_new ℓ ty hty with h_old | ⟨B, hB, hlm⟩
      · exact hmatch ty h_old
      · exact absurd hlm (hno_B B hB ty)
    · rcases hflat_entries A₁ hA₁ e₁ he₁ with ⟨_, _, rfl⟩ | ⟨ℓ₀, τ₀, rfl, hnb⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩
      · cases he
      · cases he
        obtain ⟨hcomp, hU_n, hmatch, _⟩ := hA_mut_compat A₁ hA₁ ℓ τ₀ he₁
        refine ⟨τ₀, rfl, hloanMutCompat_push ℓ τ₀ (hA_mut_disj A₁ hA₁ ℓ τ₀ he₁) hcomp,
          fun e_sl hsl => Or.inl (hU_n e_sl hsl), fun ty hty => ?_⟩
        rcases hhas_old_of_new ℓ ty hty with h_old | ⟨B, hB, hlm⟩
        · exact hmatch ty h_old
        · exact absurd hlm (hA_mut_disj A₁ hA₁ ℓ τ₀ he₁ B hB ty)
      · cases he
      · cases he
  have hsr'_all : SlotResEraseCoherent sc.ctx slotRes' wc.L wc.U (· ∈ (Ω.pushAbsList As).allLoans) :=
    ⟨fun k τ₁ τ₂ hact heq her a₁ => by
      cases k with
      | loan ℓ =>
        by_cases hl : ℓ ∈ Ω.allLoans
        · simp only [slotRes', hl, ↓reduceIte]
          exact hdag.2.2.2.2.2.1.1 (.loan ℓ) τ₁ τ₂ (fun _ hk => by cases hk; exact hl) heq her a₁
        · simp only [slotRes', hl, ↓reduceIte]; exact .rfl
      | _ => exact hdag.2.2.2.2.2.1.1 _ τ₁ τ₂ (fun _ hk => by cases hk) heq her a₁,
     fun ℓ e₁ e₂ len hact hU heq her a₁ a₂ hlen hcast => by
      by_cases hl : ℓ ∈ Ω.allLoans
      · simp only [slotRes', hl, ↓reduceIte]; exact hdag.2.2.2.2.2.1.2 ℓ e₁ e₂ len hl hU heq her a₁ a₂ hlen hcast
      · simp only [slotRes', hl, ↓reduceIte]; exact .rfl⟩
  have hio' : ∀ ℓ ∈ (Ω.pushAbsList As).allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins := by
    intro ℓ hℓ
    rw [mem_allLoans_iff_containsLoan] at hℓ
    by_cases hm_old : ℓ ∈ Ω.allLoans
    · rw [huo_eq, hio_eq]; exact hdag.2.2.2.2.2.2.2.1 ℓ hm_old
    · have hm_As : ∃ A ∈ As, ∃ e ∈ A.entries, e.containsLoan ℓ = true := by
        rcases hℓ with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | hst | ⟨A, hA, hc⟩
        · exact absurd ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, v, hx, hv⟩)) hm_old
        · exact absurd ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu, hv⟩))) hm_old
        · exact absurd ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inl hst)))) hm_old
        · simp only [SymState.pushAbsList, List.mem_append] at hA
          rcases hA with hA | hA
          · exact absurd ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hA, hc⟩)))) hm_old
          · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc; exact ⟨A, hA, e, he, hce⟩
      obtain ⟨A, hA, e, he, hce⟩ := hm_As
      exact hA_in_origin A hA e he ℓ hce
  have hwire_u' : ∀ B ∈ (Ω.pushAbsList As).abs, ∀ o r τ,
      (o, r, τ) ∈ ectx'.innerIn B.id ++ ectx'.innerOut B.id ++ ectx'.outerPipeIn B.id ++ ectx'.outerPipeOut B.id →
      o ∈ env'.usedOrigins := by
    intro B hB o r τ hm
    simp only [SymState.pushAbsList, List.mem_append] at hB
    rcases hB with hB | hB
    · have hn := hnot_As B hB
      simp only [ectx', call_ectxPushFlat, hn, Bool.false_eq_true, ↓reduceIte] at hm
      rw [huo_eq]; exact hdag.2.2.2.2.2.2.2.2.1 B hB o r τ hm
    · have hy : (As.any (·.id == B.id)) = true := List.any_eq_true.mpr ⟨B, hB, by simp⟩
      simp only [ectx', call_ectxPushFlat, hy, ↓reduceIte, List.append_nil, List.not_mem_nil] at hm
  have hret_u' : ∀ B ∈ (Ω.pushAbsList As).abs, ∀ k ∈ ectx'.retiredWires B.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins := by
    intro B hB k hk o r hor
    simp only [SymState.pushAbsList, List.mem_append] at hB
    rcases hB with hB | hB
    · have hn := hnot_As B hB
      simp only [ectx', call_ectxPushFlat, hn, Bool.false_eq_true, ↓reduceIte] at hk
      rw [huo_eq]; exact hdag.2.2.2.2.2.2.2.2.2 B hB k hk o r hor
    · have hy : (As.any (·.id == B.id)) = true := List.any_eq_true.mpr ⟨B, hB, by simp⟩
      simp only [ectx', call_ectxPushFlat, hy, ↓reduceIte, List.not_mem_nil] at hk
  have hpres_dag : ∀ B ∈ Ω.abs,
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wc.L wc.Γ wc.Γ_symB wc.S γt
        wc.slotRes wc.U wc.ectx env wc.edges B (wc.F_abs B.id) ⊢@{IProp GF}
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wc.L wc.Γ wc.Γ_symB wc.S γt
        slotRes' wc.U ectx' env' wc.edges B (F_abs' B.id) := fun B hB => by
    have hn := hnot_As B hB
    have hwin : wc.ectx.inWiresOf B.id = ectx'.inWiresOf B.id := by
      simp only [EdgeResCtx.inWiresOf, ectx', call_ectxPushFlat, hn, Bool.false_eq_true, ↓reduceIte]
    have hwout : wc.ectx.outWiresOf B.id = ectx'.outWiresOf B.id := by
      simp only [EdgeResCtx.outWiresOf, ectx', call_ectxPushFlat, hn, Bool.false_eq_true, ↓reduceIte]
    have hret_b : wc.ectx.retiredWires B.id = ectx'.retiredWires B.id := by
      simp only [ectx', call_ectxPushFlat, hn, Bool.false_eq_true, ↓reduceIte]
    have hcons : wc.ectx.consumers B.id = ectx'.consumers B.id := by
      simp only [ectx', call_ectxPushFlat, hn, Bool.false_eq_true, ↓reduceIte]
    have hpar_e : ∀ pid ∈ B.parents, ∀ m, ectx'.edgeRes pid B.id m ⊢@{IProp GF} wc.ectx.edgeRes pid B.id m := fun pid hp _ => by
      obtain ⟨P, hP, rfl⟩ := hpar_old_exist B hB pid hp
      simp only [ectx', call_ectxPushFlat, hnot_As P hP, hn, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact BI.entails_refl (PROP := IProp GF)
    have hcons_e : ∀ cid ∈ wc.ectx.consumers B.id, ∀ m, wc.ectx.edgeRes B.id cid m ⊢@{IProp GF} ectx'.edgeRes B.id cid m := fun cid hc _ => by
      obtain ⟨C, hC, rfl, _⟩ := (hdag.1.2.2.1 B hB).2 cid |>.mp hc
      simp only [ectx', call_ectxPushFlat, hn, hnot_As C hC, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact BI.entails_refl (PROP := IProp GF)
    rw [hF_old B hB]
    refine (OwnAbsDagEntry_congr_slotRes (slotRes₁ := wc.slotRes) (slotRes₂ := slotRes')
      fun p hp a => by rw [hslot_old B hB p hp a]; rfl).1.trans ?_
    refine (OwnAbsDagEntry_congr_ectx (ectx₁ := wc.ectx) (ectx₂ := ectx')
      hwin hwout hret_b hcons hpar_e hcons_e).trans ?_
    exact OwnAbsDagEntry_congr_back (hbacks_old B hB).symm
  iapply (InterpAbsDag_pushAbsList hwf_c' hwf_e' hcoh_proj' hmut' hsr'_all hbacks_fr hio' hwire_u' hret_u' hpres_dag)
  · unfold InterpAbsDag; isplitr; · ipureintro; exact hdag
    · iexact Hdag
  · iexact HAs_in

private theorem callPush_allShrRefLoansPinned
    {Ω : SymState} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {ledSnaps : List SymVal} {complSyms : List SymId}
    (As : List RegionAbs)
    (hflat_entries : ∀ A ∈ As, ∀ e ∈ A.entries,
      (∃ ℓ τ, e = .borrowShr ℓ τ) ∨
      (∃ ℓ τ, e = .borrowMut ℓ (.ignored τ) ∧ τ.hasBorrows = false) ∨
      (∃ ℓ τ, e = .loanMut ℓ τ ∧ τ.hasBorrows = false) ∨
      (∃ ℓ σ τ, e = .loanShr ℓ (.sym σ τ)))
    (hA_borrowShr_pin : ∀ A ∈ As, ∀ ℓ ty, .borrowShr ℓ ty ∈ A.entries → (S.get? (L ℓ)).isSome = true)
    (hA_shr_pin : ∀ A ∈ As, ∀ ℓ sn, .loanShr ℓ sn ∈ A.entries → (S.get? (L ℓ)).isSome = true)
    (hpin_all : AllShrRefLoansPinned Ω Γ_symB S L ledSnaps complSyms) :
    AllShrRefLoansPinned (Ω.pushAbsList As) Γ_symB S L ledSnaps complSyms := by
  have hsb_sub : ∀ σ, ((Ω.pushAbsList As).containsSymB σ ∨ σ ∈ complSyms) → (Ω.containsSymB σ ∨ σ ∈ complSyms) := by
    rintro σ (hc | hcs)
    · rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hce⟩
      · exact Or.inl (Or.inl ⟨x, v, hx, hv⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨u, v, hu, hv⟩))
      · simp only [SymState.pushAbsList, List.mem_append] at hA
        rcases hA with hA | hA
        · exact Or.inl (Or.inr (Or.inr ⟨A, hA, hce⟩))
        · exfalso; obtain ⟨e, he, hce'⟩ := List.any_eq_true.mp hce
          rcases hflat_entries A hA e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;>
            simp [AbsProjEntry.containsSymB, SymVal.containsSymB] at hce'
    · exact Or.inr hcs
  refine ⟨hpin_all.1, hpin_all.2.1, fun A hA e he ℓ hlr => ?_,
    fun σ e hc hg => hpin_all.2.2.2.1 σ e (hsb_sub σ hc) hg, hpin_all.2.2.2.2⟩
  simp only [SymState.pushAbsList, List.mem_append] at hA
  rcases hA with hA | hA
  · exact hpin_all.2.2.1 A hA e he ℓ hlr
  · rcases hflat_entries A hA e he with ⟨ℓ', τ', rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨ℓ', σ', τ', rfl⟩
    · rcases hlr with h1 | h2
      · simp [AbsProjEntry.containsLoanShr] at h1
      · simp only [AbsProjEntry.containsBorrowShrRes, beq_iff_eq] at h2
        subst h2; exact hA_borrowShr_pin A hA _ _ he
    · rcases hlr with h1 | h2
      · simp [AbsProjEntry.containsLoanShr, SymVal.containsLoanShr] at h1
      · simp [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes] at h2
    · rcases hlr with h1 | h2
      · simp [AbsProjEntry.containsLoanShr] at h1
      · simp [AbsProjEntry.containsBorrowShrRes] at h2
    · rcases hlr with h1 | h2
      · simp only [AbsProjEntry.containsLoanShr, beq_iff_eq, SymVal.containsLoanShr, Bool.or_false] at h1
        subst h1; exact hA_shr_pin A hA _ (.sym _ _) he
      · simp [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes] at h2

private theorem callPush_unsizeReadyInv
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω : SymState} {env : SymExecEnv sc.ctx} {wc : CharonStateWitCore sc γt Ω env}
    (As : List RegionAbs)
    (hflat_entries : ∀ A ∈ As, ∀ e ∈ A.entries,
      (∃ ℓ τ, e = .borrowShr ℓ τ) ∨
      (∃ ℓ τ, e = .borrowMut ℓ (.ignored τ) ∧ τ.hasBorrows = false) ∨
      (∃ ℓ τ, e = .loanMut ℓ τ ∧ τ.hasBorrows = false) ∨
      (∃ ℓ σ τ, e = .loanShr ℓ (.sym σ τ)))
    (hA_mut_compat : ∀ A ∈ As, ∀ ℓ τ, .borrowMut ℓ (.ignored τ) ∈ A.entries →
      loanMutEraseTyCompat Ω ℓ τ = true ∧
      (∀ e_sl, ovsStripPatternsCore τ = .slice e_sl → wc.U (wc.L ℓ) = none) ∧
      (∀ ty, hasLoanMutAt Ω ℓ ty →
        (τ.eqUpToRegions ty = true ∧ τ.eraseSlotTy = ty.eraseSlotTy) ∨
        (∃ e₁ e₂ len, τ = .slice e₁ ∧ ty = .array e₂ len ∧
          e₁.eqUpToRegions e₂ = true ∧ e₁.eraseSlotTy = e₂.eraseSlotTy ∧ wc.U (wc.L ℓ) = some len)) ∧
      (∀ e_sl, ovsStripPatternsCore τ = .slice e_sl → ∀ ℓ_arr e_arr len_arr,
        hasLoanMutAt Ω ℓ_arr (.array e_arr len_arr) → wc.U (wc.L ℓ_arr) = none → wc.L ℓ ≠ wc.L ℓ_arr))
    (hA_loan_fresh : ∀ A ∈ As, ∀ ℓ ty, .loanMut ℓ ty ∈ A.entries →
      Ω.LoanFresh ℓ ∧
      (∀ ℓ' ty', .loanMut ℓ' ty' ∈ (As.flatMap RegionAbs.entries) → env.innerOrigin ℓ' = env.innerOrigin ℓ → ty'.eraseSlotTy = ty.eraseSlotTy) ∧
      (∀ x ∈ Ω.allLoans, env.innerOrigin x ≠ env.innerOrigin ℓ) ∧
      (∀ e_sl, ovsStripPatternsCore ty = .slice e_sl → False) ∧
      (∀ e_arr len_arr, ty = .array e_arr len_arr →
        (wc.U (wc.L ℓ) = none → ∀ B ∈ Ω.abs ++ As,
          (∀ ℓ' ty' e_sl, .loanMut ℓ' ty' ∈ B.entries → ovsStripPatternsCore ty' = .slice e_sl → wc.L ℓ' ≠ wc.L ℓ) ∧
          (∀ ℓ' v τ' e_sl, .borrowMut ℓ' v ∈ B.entries → v.absBorrowMutPointeeTy? = some τ' →
            ovsStripPatternsCore τ' = .slice e_sl → wc.L ℓ' ≠ wc.L ℓ)) ∧
        (∀ n, wc.U (wc.L ℓ) = some n → n = len_arr) ∧
        (∀ ℓ₂ e₂ len₂, hasLoanMutAt Ω ℓ₂ (.array e₂ len₂) → wc.L ℓ₂ = wc.L ℓ → len_arr = len₂) ∧
        (∀ B ∈ As, ∀ ℓ₂ e₂ len₂, .loanMut ℓ₂ (.array e₂ len₂) ∈ B.entries → wc.L ℓ₂ = wc.L ℓ → len_arr = len₂) ∧
        (wc.U (wc.L ℓ) = none → SlotResSliceArrayReady sc.ctx wc.slotRes wc.L wc.U (fun ℓ_s => ℓ_s ∈ Ω.allLoans ∧ wc.L ℓ_s = wc.L ℓ))))
    (huns : UnsizeReadyInv sc.ctx wc.slotRes wc.L wc.U Ω) :
    let slotRes' : SlotResMap sc.ctx GF := fun k =>
      match k with | .loan ℓ => if ℓ ∈ Ω.allLoans then wc.slotRes k else fun _ _ => iprop(emp) | _ => wc.slotRes k
    UnsizeReadyInv sc.ctx slotRes' wc.L wc.U (Ω.pushAbsList As) := by
  intro slotRes'
  have hhas_old_of_new : ∀ ℓ ty, hasLoanMutAt (Ω.pushAbsList As) ℓ ty →
      hasLoanMutAt Ω ℓ ty ∨ ∃ A ∈ As, .loanMut ℓ ty ∈ A.entries := fun ℓ ty hm => by
    rcases hm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩
    · exact Or.inl (Or.inl ⟨x, v, hx, hv⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨u, v, hu, hv⟩))
    · rcases List.mem_append.mp hA with hA | hA
      · exact Or.inl (Or.inr (Or.inr ⟨A, hA, e, he, hsub⟩))
      · rcases hflat_entries A hA e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;>
          rcases hsub with h | ⟨_, _, h, hv⟩ | ⟨_, _, h, hv⟩ <;> (try cases h) <;> (try cases hv) <;>
          exact Or.inr ⟨A, hA, he⟩
  refine ⟨?_, fun ℓ_arr e_arr len_arr hm hU A hA => ?_, fun ℓ e_arr len_arr n hm hU => ?_,
      fun ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ hm1 hm2 hLeq => ?_⟩
  · intro ℓ e₁ e₂ len ⟨_, ℓ_arr, e_arr, len_arr, hm_arr, hL_eq⟩ hU heq her a₁ a₂ hlen hcast
    by_cases hl : ℓ ∈ Ω.allLoans
    · simp only [slotRes', hl, ↓reduceIte]
      rcases hhas_old_of_new ℓ_arr (.array e_arr len_arr) hm_arr with h_old | ⟨A₀, hA₀, hlm⟩
      · exact huns.1 ℓ e₁ e₂ len ⟨hl, ℓ_arr, e_arr, len_arr, h_old, hL_eq⟩ hU heq her a₁ a₂ hlen hcast
      · have hU_arr : wc.U (wc.L ℓ_arr) = none := hL_eq ▸ hU
        exact (hA_loan_fresh A₀ hA₀ ℓ_arr (.array e_arr len_arr) hlm).2.2.2.2 e_arr len_arr rfl
          |>.2.2.2.2 hU_arr ℓ e₁ e₂ len ⟨hl, hL_eq⟩ hU heq her a₁ a₂ hlen hcast
    · simp only [slotRes', hl, ↓reduceIte]; exact .rfl
  · rcases hhas_old_of_new ℓ_arr (.array e_arr len_arr) hm with h_old | ⟨A₀, hA₀, hlm⟩
    · simp only [SymState.pushAbsList, List.mem_append] at hA
      rcases hA with hA | hA
      · exact huns.2.1 ℓ_arr e_arr len_arr h_old hU A hA
      · refine ⟨fun ℓ' ty' e_sl he' hsl => ?_, fun ℓ' v τ' e_sl he' hpt hsl => ?_⟩
        · rcases hflat_entries A hA (.loanMut ℓ' ty') he' with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h
          exact absurd hsl ((hA_loan_fresh A hA ℓ' ty' he').2.2.2.1 e_sl)
        · rcases hflat_entries A hA (.borrowMut ℓ' v) he' with ⟨_, _, h⟩ | ⟨_, τ', h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h
          simp only [SymVal.absBorrowMutPointeeTy?, Option.some.injEq] at hpt; subst hpt
          exact (hA_mut_compat A hA ℓ' τ' he').2.2.2 e_sl hsl ℓ_arr e_arr len_arr h_old hU
    · exact (hA_loan_fresh A₀ hA₀ ℓ_arr (.array e_arr len_arr) hlm).2.2.2.2 e_arr len_arr rfl |>.1 hU A hA
  · rcases hhas_old_of_new ℓ (.array e_arr len_arr) hm with h_old | ⟨A₀, hA₀, hlm⟩
    · exact huns.2.2.1 ℓ e_arr len_arr n h_old hU
    · exact (hA_loan_fresh A₀ hA₀ ℓ (.array e_arr len_arr) hlm).2.2.2.2 e_arr len_arr rfl |>.2.1 n hU
  · rcases hhas_old_of_new ℓ₁ (.array e₁ len₁) hm1 with h1 | ⟨A₁, hA₁, hlm1⟩ <;>
      rcases hhas_old_of_new ℓ₂ (.array e₂ len₂) hm2 with h2 | ⟨A₂, hA₂, hlm2⟩
    · exact huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ h1 h2 hLeq
    · exact ((hA_loan_fresh A₂ hA₂ ℓ₂ (.array e₂ len₂) hlm2).2.2.2.2 e₂ len₂ rfl |>.2.2.1 ℓ₁ e₁ len₁ h1 hLeq).symm
    · exact (hA_loan_fresh A₁ hA₁ ℓ₁ (.array e₁ len₁) hlm1).2.2.2.2 e₁ len₁ rfl |>.2.2.1 ℓ₂ e₂ len₂ h2 hLeq.symm
    · exact (hA_loan_fresh A₁ hA₁ ℓ₁ (.array e₁ len₁) hlm1).2.2.2.2 e₁ len₁ rfl |>.2.2.2.1 A₂ hA₂ ℓ₂ e₂ len₂ hlm2 hLeq.symm

private theorem callPush_localLedger
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω_preArgs Ω : SymState} {env env' : SymExecEnv sc.ctx}
    {wc : CharonStateWitCore sc γt Ω env} {wit₀ : CharonStateWit sc γt Ω_preArgs env'}
    (As : List RegionAbs) (pending : List (PendingRetAbsShr T GF Eff pc wc.L wc.S γt))
    (F_abs' : AbsId → List AbsEntryFrac)
    (hL_wit0 : ∀ e ∈ wit₀.ledger.entries, wc.L e.ℓ_root = e.ℓ_phys)
    (hS_wit0 : ∀ e ∈ wit₀.ledger.entries, wc.S.get? e.ℓ_phys = some e.pin)
    (hL_snap_wit0 : ∀ sn ∈ wit₀.ledger.entries.map (·.snap), ∀ ℓ, sn.containsLoan ℓ = true → wc.L ℓ = wit₀.L ℓ)
    (hΓ_snap_wit0 : ∀ sn ∈ wit₀.ledger.entries.map (·.snap), ∀ σ, sn.containsSym σ = true → wc.Γ.get? σ = wit₀.Γ.get? σ)
    (hS_snap_wit0 : ∀ sn ∈ wit₀.ledger.entries.map (·.snap), ∀ ℓ,
      (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) →
      wc.S.get? (wc.L ℓ) = wit₀.S.get? (wit₀.L ℓ))
    (hSymB_snap_wit0 : ∀ sn ∈ wit₀.ledger.entries.map (·.snap), ∀ σ e, sn.containsSymB σ = true →
      wit₀.Γ_symB.get? σ = some e →
      (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → wc.L ℓ = wit₀.L ℓ) ∧
      (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
        wc.Γ.get? σ' = wit₀.Γ.get? σ') ∧
      (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
          e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
        wc.S.get? (wc.L ℓ) = wit₀.S.get? (wit₀.L ℓ)))
    (hinj0_ns : ∀ e ∈ wit₀.ledger.entries, ∀ eg ∈ sc.sglob.entries, e.ℓ_phys ≠ eg.staticLoan)
    (hL_alias_zero : ∀ ℓ_v ℓ_phys,
      ((∃ e ∈ wit₀.ledger.entries, e.ℓ_phys = ℓ_phys) ∨ (∃ e ∈ wit₀.absLedger.entries, e.ℓ_phys = ℓ_phys)) →
      wc.L ℓ_v = ℓ_phys →
      (ℓ_v ∈ Ω.allLoans ∧ wit₀.L ℓ_v = ℓ_phys) ∨
        (stateShrFracSumSym (fun ℓ => wc.S.ownsSnapFn (wc.L ℓ)) sc.env.krate (Ω.pushAbsList As) wc.Γ_symB
           wc.F_loc wc.F_anon F_abs' ℓ_v wc.complSyms = 0 ∧
         stateResOnlyFracSum (fun ℓ => wc.S.ownsSnapFn (wc.L ℓ)) (Ω.pushAbsList As) id wc.F_loc wc.F_anon F_abs' ℓ_v = 0))
    (hΓB_eq_wit0 : wc.Γ_symB = wit₀.Γ_symB)
    (hloc_hosted : ∀ ℓ_r sn,
      (∃ h : SymHole, h.read? Ω = some (.loanShr ℓ_r sn)) ↔
      (∃ h : SymHole, h.read? Ω_preArgs = some (.loanShr ℓ_r sn)))
    (hpend_disj_loc : ∀ x ∈ pending, ∀ e ∈ wit₀.ledger.entries, x.ℓ_phys ≠ e.ℓ_phys)
    (hsum_phys_eq : ∀ ℓ_p, (∀ eg ∈ sc.sglob.entries, ℓ_p ≠ eg.staticLoan) →
      (∀ x ∈ pending, x.ℓ_phys ≠ ℓ_p) →
      stateShrFracSumPhys wc.S.ownsSnapFn sc.env.krate (Ω.pushAbsList As) wc.Γ_symB wc.L
        wc.F_loc wc.F_anon F_abs' ℓ_p wc.complSyms =
      stateShrFracSumPhys wit₀.S.ownsSnapFn sc.env.krate Ω_preArgs wit₀.Γ_symB wit₀.L
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_p wit₀.complSyms)
    (hsum_sym_eq : ∀ ℓ_v ∈ Ω.allLoans, (∀ eg ∈ sc.sglob.entries, wc.L ℓ_v ≠ eg.staticLoan) →
      stateShrFracSumSym (fun ℓ => wc.S.ownsSnapFn (wc.L ℓ)) sc.env.krate (Ω.pushAbsList As) wc.Γ_symB
        wc.F_loc wc.F_anon F_abs' ℓ_v wc.complSyms =
      stateShrFracSumSym (fun ℓ => wit₀.S.ownsSnapFn (wit₀.L ℓ)) sc.env.krate Ω_preArgs wit₀.Γ_symB
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_v wit₀.complSyms)
    (hres_sym_eq : ∀ ℓ_v ∈ Ω.allLoans,
      stateResOnlyFracSum (fun ℓ => wc.S.ownsSnapFn (wc.L ℓ)) (Ω.pushAbsList As) id wc.F_loc wc.F_anon F_abs' ℓ_v =
      stateResOnlyFracSum (fun ℓ => wit₀.S.ownsSnapFn (wit₀.L ℓ)) Ω_preArgs id wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_v)
    (hSymB_mid : ∀ ℓ_p,
      (∀ y v₀, Ω_preArgs.getLocal? y = some (.live v₀) → valSymBShrFracSum wit₀.S.ownsSnapFn wit₀.Γ_symB wit₀.L ℓ_p v₀ = 0) →
      (∀ u₀ v₀, Ω_preArgs.getAnon? u₀ = some v₀ → valSymBShrFracSum wit₀.S.ownsSnapFn wit₀.Γ_symB wit₀.L ℓ_p v₀ = 0) →
      (∀ B ∈ Ω_preArgs.abs, absProjBorrowsShrFracSum sc.env.krate wit₀.Γ_symB wit₀.L ℓ_p B.entries +
        absEntriesSymBShrFracSum wit₀.S.ownsSnapFn wit₀.Γ_symB wit₀.L B.entries (wit₀.F_abs B.id) ℓ_p = 0) →
      (complSymsShrFracSum sc.env.krate wit₀.Γ_symB wit₀.L ℓ_p wit₀.complSyms = 0) →
      (∀ x v, (Ω.pushAbsList As).getLocal? x = some (.live v) → valSymBShrFracSum wc.S.ownsSnapFn wc.Γ_symB wc.L ℓ_p v = 0) ∧
      (∀ u v, (Ω.pushAbsList As).getAnon? u = some v → valSymBShrFracSum wc.S.ownsSnapFn wc.Γ_symB wc.L ℓ_p v = 0) ∧
      (∀ B ∈ (Ω.pushAbsList As).abs, absProjBorrowsShrFracSum sc.env.krate wc.Γ_symB wc.L ℓ_p B.entries +
        absEntriesSymBShrFracSum wc.S.ownsSnapFn wc.Γ_symB wc.L B.entries (F_abs' B.id) ℓ_p = 0) ∧
      (complSymsShrFracSum sc.env.krate wc.Γ_symB wc.L ℓ_p wc.complSyms = 0))
    (hSym_br_eq : ∀ ℓ_r, ℓ_r ∈ Ω.allLoans → (∀ eg ∈ sc.sglob.entries, wc.L ℓ_r ≠ eg.staticLoan) →
      SymStateContainsBorrowShr Ω_preArgs ℓ_r → SymStateContainsBorrowShr (Ω.pushAbsList As) ℓ_r)
    (hqret₀ : ∀ e ∈ wit₀.ledger.entries, e.q_ret.isSome = true)
    (hlocSide₀ : wit₀.localShrSide.Covers wit₀.ledger (some wit₀.callShrBag.addrPins))
    (hlocSide_eq : wc.localShrSide = wit₀.localShrSide)
    (addrPins' : List (LLBC.Loan × MrPlace)) (hbag_addr_eq : addrPins' = wit₀.callShrBag.addrPins) :
    ∃ ledger_mid : LocalShrLoanLedger T GF Eff pc sc.env wc.L wc.Γ wc.Γ_symB wc.S
        γt (Ω.pushAbsList As) wc.F_loc wc.F_anon F_abs' wc.complSyms,
      (wit₀.ledger.inv ⊢@{IProp GF} ledger_mid.inv) ∧
      ledger_mid.entries.map (·.snap) = wit₀.ledger.entries.map (·.snap) ∧
      (∀ e ∈ ledger_mid.entries, e.q_ret.isSome = true) ∧
      wc.localShrSide.Covers ledger_mid (some addrPins') := by
  have hsh_transport : ∀ (ℓ_root ℓ_phys : LLBC.Loan),
      ℓ_root ∈ Ω.allLoans → wc.L ℓ_root = ℓ_phys → (∀ eg ∈ sc.sglob.entries, ℓ_phys ≠ eg.staticLoan) →
      ((∃ e ∈ wit₀.ledger.entries, e.ℓ_phys = ℓ_phys) ∨ (∃ e ∈ wit₀.absLedger.entries, e.ℓ_phys = ℓ_phys)) →
      RootShrShadowed sc.env.krate wit₀.S.ownsSnapFn Ω_preArgs wit₀.Γ_symB wit₀.L
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_root ℓ_phys wit₀.complSyms →
      RootShrShadowed sc.env.krate wc.S.ownsSnapFn (Ω.pushAbsList As) wc.Γ_symB wc.L
        wc.F_loc wc.F_anon F_abs' ℓ_root ℓ_phys wc.complSyms := by
    intro ℓ_root ℓ_phys hℓ_all hLr hns h_in ⟨⟨hL0, hA0, hAbs0, hC0⟩, ⟨hS0, hR0⟩⟩
    have hns_r : ∀ eg ∈ sc.sglob.entries, wc.L ℓ_root ≠ eg.staticLoan := fun eg heg => hLr.symm ▸ hns eg heg
    have hbr_lift : SymStateContainsBorrowShr Ω_preArgs ℓ_root → SymStateContainsBorrowShr (Ω.pushAbsList As) ℓ_root :=
      hSym_br_eq ℓ_root hℓ_all hns_r
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x v hx
      by_cases hbr : SymStateContainsBorrowShr Ω_preArgs ℓ_root
      · exact Or.inr (hbr_lift hbr)
      · left; exact (hSymB_mid ℓ_phys (fun y v₀ hy => (hL0 y v₀ hy).resolve_right hbr)
          (fun u₀ v₀ hu => (hA0 u₀ v₀ hu).resolve_right hbr) (fun B hB => (hAbs0 B hB).resolve_right hbr)
          (hC0.resolve_right hbr)).1 x v hx
    · intro u v hu
      by_cases hbr : SymStateContainsBorrowShr Ω_preArgs ℓ_root
      · exact Or.inr (hbr_lift hbr)
      · left; exact (hSymB_mid ℓ_phys (fun y v₀ hy => (hL0 y v₀ hy).resolve_right hbr)
          (fun u₀ v₀ hu' => (hA0 u₀ v₀ hu').resolve_right hbr) (fun B hB => (hAbs0 B hB).resolve_right hbr)
          (hC0.resolve_right hbr)).2.1 u v hu
    · intro B hB
      by_cases hbr : SymStateContainsBorrowShr Ω_preArgs ℓ_root
      · exact Or.inr (hbr_lift hbr)
      · left; exact (hSymB_mid ℓ_phys (fun y v₀ hy => (hL0 y v₀ hy).resolve_right hbr)
          (fun u₀ v₀ hu => (hA0 u₀ v₀ hu).resolve_right hbr) (fun B' hB' => (hAbs0 B' hB').resolve_right hbr)
          (hC0.resolve_right hbr)).2.2.1 B hB
    · by_cases hbr : SymStateContainsBorrowShr Ω_preArgs ℓ_root
      · exact Or.inr (hbr_lift hbr)
      · left; exact (hSymB_mid ℓ_phys (fun y v₀ hy => (hL0 y v₀ hy).resolve_right hbr)
          (fun u₀ v₀ hu => (hA0 u₀ v₀ hu).resolve_right hbr) (fun B' hB' => (hAbs0 B' hB').resolve_right hbr)
          (hC0.resolve_right hbr)).2.2.2
    · intro ℓ_v hne hLv
      rcases hL_alias_zero ℓ_v ℓ_phys h_in hLv with ⟨hm, hLv0⟩ | hz
      · rw [hsum_sym_eq ℓ_v hm (hLv ▸ hns)]
        exact (hS0 ℓ_v hne hLv0).imp id hbr_lift
      · exact Or.inl hz.1
    · intro ℓ_v hne hLv
      rcases hL_alias_zero ℓ_v ℓ_phys h_in hLv with ⟨hm, hLv0⟩ | hz
      · rw [hres_sym_eq ℓ_v hm]
        exact hR0 ℓ_v hne hLv0
      · exact hz.2
  have hplug_loan : ∀ (C : SymValCtx) (w : SymVal) (ℓ : LLBC.Loan),
      w.containsLoan ℓ = true → (C.plug w).containsLoan ℓ = true := by
    intro C w ℓ hw; induction C with
    | hole => exact hw
    | box C ih | borrowMut _ C ih | loanShr _ C ih => simp [SymValCtx.plug, SymVal.containsLoan, ih]
    | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
      simp only [SymValCtx.plug, SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨C.plug w, by simp, ih⟩
  let tr_loc : ∀ e ∈ wit₀.ledger.entries,
      LocalShrLoanLedgerEntry T GF Eff pc sc.env wc.L wc.Γ wc.Γ_symB wc.S γt
        (Ω.pushAbsList As) wc.F_loc wc.F_anon F_abs' wc.complSyms := fun e he =>
    let hhost_ω : ∃ h : SymHole, h.read? Ω = some (.loanShr e.ℓ_root e.snap) :=
      (hloc_hosted e.ℓ_root e.snap).mpr e.hosted
    let hhost_mid : ∃ h : SymHole, h.read? (Ω.pushAbsList As) = some (.loanShr e.ℓ_root e.snap) :=
      ⟨hhost_ω.choose, by
        have hr := hhost_ω.choose_spec
        cases h : hhost_ω.choose with
        | localHole x C => rw [h] at hr; simp only [SymHole.read?, SymState.pushAbsList] at hr ⊢; exact hr
        | anonHole u C => rw [h] at hr; simp only [SymHole.read?, SymState.pushAbsList] at hr ⊢; exact hr⟩
    { ℓ_root := e.ℓ_root
      snap := e.snap
      τ_snap := e.τ_snap
      polyTy := e.polyTy
      place := e.place
      ℓ_phys := e.ℓ_phys
      pin := e.pin
      q_ret := e.q_ret
      F_snap := e.F_snap
      ownSnapRel := e.ownSnapRel
      hosted := hhost_mid
      hL := hL_wit0 e he
      hS := hS_wit0 e he
      hsum := by
        rw [hsum_phys_eq e.ℓ_phys (hinj0_ns e he) (fun x hx heq => hpend_disj_loc x hx e he heq)]
        exact e.hsum
      hshadow := hsh_transport e.ℓ_root e.ℓ_phys
        ((mem_allLoans_iff_containsLoan Ω e.ℓ_root).mpr (by
          have hr := hhost_ω.choose_spec
          cases h : hhost_ω.choose with
          | localHole x C =>
            rw [h] at hr; simp only [SymHole.read?] at hr
            cases hx : Ω.getLocal? x with
            | none => simp [hx] at hr
            | some sl => cases sl with | dead _ => simp [hx] at hr | live v =>
              simp only [hx] at hr
              rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
              exact Or.inl ⟨x, _, (Ω.getLocal?_eq_some_iff_mem_toList x (.live _)).mp hx,
                hplug_loan C (.loanShr e.ℓ_root e.snap) e.ℓ_root (by simp [SymVal.containsLoan])⟩
          | anonHole u C =>
            rw [h] at hr; simp only [SymHole.read?] at hr
            cases hu : Ω.getAnon? u with
            | none => simp [hu] at hr
            | some v =>
              simp only [hu] at hr
              rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
              exact Or.inr (Or.inl ⟨u, _, (Ω.getAnon?_eq_some_iff_mem_toList u _).mp hu,
                hplug_loan C (.loanShr e.ℓ_root e.snap) e.ℓ_root (by simp [SymVal.containsLoan])⟩)))
        (hL_wit0 e he) (hinj0_ns e he) (Or.inl ⟨e, he, rfl⟩) e.hshadow
      unshareWand := e.unshareWand
      ownSnapToFrac := fun v' =>
        (e.ownSnapToFrac v').trans (OwnValLoanFrac_congr_ctx sc.env γt
          (fun ℓ hℓ => (hL_snap_wit0 e.snap (List.mem_map_of_mem he) ℓ hℓ).symm)
          (fun σ hσ => (hΓ_snap_wit0 e.snap (List.mem_map_of_mem he) σ hσ).symm)
          (fun σ _ => hΓB_eq_wit0 ▸ rfl)
          (fun σ ent hs hg => by
            have hh := hSymB_snap_wit0 e.snap (List.mem_map_of_mem he) σ ent hs hg
            exact ⟨fun ℓ h => (hh.1 ℓ h).symm, fun σ' h => (hh.2.1 σ' h).symm,
              fun ℓ h => (hh.2.2 ℓ h).symm⟩)
          (fun ℓ hlr => (hS_snap_wit0 e.snap (List.mem_map_of_mem he) ℓ hlr).symm)
          (fun _ _ => rfl)).1 }
  obtain ⟨ledger_mid, Hled_tr, hsn_mid, hled_entries_mid⟩ := os_localLedger_transport_full wit₀.ledger tr_loc
    (fun _ _ => rfl) (fun _ _ => rfl) fun ℓ_r ⟨h, sn, hr⟩ =>
      let ⟨h', hr'⟩ := (hloc_hosted ℓ_r sn).mp ⟨h, by cases h <;> exact hr⟩
      ⟨h', sn, hr'⟩
  have hqret_mid : ∀ e ∈ ledger_mid.entries, e.q_ret.isSome = true := fun e' he' => by
    obtain ⟨e, he, rfl⟩ := hled_entries_mid e' he'
    exact hqret₀ e he
  have hlocSide_mid : wc.localShrSide.Covers ledger_mid (some addrPins') := by
    rw [hlocSide_eq]
    have hloc0' : wit₀.localShrSide.Covers wit₀.ledger (some addrPins') := hbag_addr_eq ▸ hlocSide₀
    refine hloc0'.transport_ledger fun e' he' => ?_
    obtain ⟨e, he, rfl⟩ := hled_entries_mid e' he'
    exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  exact ⟨ledger_mid, Hled_tr, hsn_mid, hqret_mid, hlocSide_mid⟩

private theorem callPush_absShrLedger
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω_preArgs Ω : SymState} {env env' : SymExecEnv sc.ctx}
    {wc : CharonStateWitCore sc γt Ω env} {wit₀ : CharonStateWit sc γt Ω_preArgs env'}
    (As : List RegionAbs) (pending : List (PendingRetAbsShr T GF Eff pc wc.L wc.S γt))
    (F_abs' : AbsId → List AbsEntryFrac) (cancelled' : LLBC.Loan → Rat)
    (habs_old : Ω.abs = Ω_preArgs.abs)
    (hnd_id : (As.map RegionAbs.id).Nodup)
    (hfr : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hnd_abs_id : (Ω.abs.map RegionAbs.id).Nodup)
    (hshr_fr : ∀ aid, Ω.AbsIdFresh aid → wc.shrReqs aid = [])
    (hL_abs0 : ∀ e ∈ wit₀.absLedger.entries, wc.L e.ℓ_root = e.ℓ_phys)
    (hS_abs0 : ∀ e ∈ wit₀.absLedger.entries, wc.S.get? e.ℓ_phys = some e.pin)
    (habs0_ns : ∀ e ∈ wit₀.absLedger.entries, ∀ eg ∈ sc.sglob.entries, e.ℓ_phys ≠ eg.staticLoan)
    (hsr_eq : wc.shrReqs = wit₀.shrReqs)
    (hbc_eq : ∀ ℓ, cancelled' ℓ = wit₀.callShrBag.cancelledFracSym ℓ)
    (hpend_mem : ∀ x ∈ pending, ∃ A ∈ As, ∃ sn, .loanShr x.ℓ_root sn ∈ A.entries ∧ Ω.LoanFresh x.ℓ_root)
    (hpend_cov : ∀ A ∈ As, ∀ ℓ sn, .loanShr ℓ sn ∈ A.entries → ∃ x ∈ pending, x.ℓ_root = ℓ)
    (hpend_nd : (pending.map (·.ℓ_root)).Nodup)
    (hpend_absSide_fr : ∀ x ∈ pending, ∀ s ∈ wc.absShrSide.entries, s.ℓ_root ≠ x.ℓ_root)
    (hpend_canc0 : ∀ x ∈ pending, cancelled' x.ℓ_root = 0)
    (_hpend_disj_old : ∀ x ∈ pending, ∀ e ∈ wit₀.absLedger.entries, x.ℓ_phys ≠ e.ℓ_phys)
    (hsum_sym_eq : ∀ ℓ_v ∈ Ω.allLoans, (∀ eg ∈ sc.sglob.entries, wc.L ℓ_v ≠ eg.staticLoan) →
      stateShrFracSumSym (fun ℓ => wc.S.ownsSnapFn (wc.L ℓ)) sc.env.krate (Ω.pushAbsList As) wc.Γ_symB
        wc.F_loc wc.F_anon F_abs' ℓ_v wc.complSyms =
      stateShrFracSumSym (fun ℓ => wit₀.S.ownsSnapFn (wit₀.L ℓ)) sc.env.krate Ω_preArgs wit₀.Γ_symB
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_v wit₀.complSyms)
    (hpend_sym_zero : ∀ x ∈ pending,
      stateShrFracSumSym (fun ℓ => wc.S.ownsSnapFn (wc.L ℓ)) sc.env.krate (Ω.pushAbsList As) wc.Γ_symB
        wc.F_loc wc.F_anon F_abs' x.ℓ_root wc.complSyms = 0)
    (habsSide₀ : wit₀.absShrSide.Covers (wit₀.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit₀.callShrBag.addrPins))
    (habsSide_eq : wc.absShrSide = wit₀.absShrSide)
    (addrPins' : List (LLBC.Loan × MrPlace)) (hbag_addr_eq : addrPins' = wit₀.callShrBag.addrPins) :
    ∃ (absLedger_mid : AbsShrLoanLedger T GF Eff pc sc.env wc.L wc.Γ_symB wc.S
        γt (Ω.pushAbsList As) wc.F_loc wc.F_anon F_abs' wc.shrReqs wc.complSyms cancelled')
      (absShrSide' : AbsShrSidecar T GF Eff pc sc.env γt),
      (wit₀.absLedger.inv ∗ PendingRetAbsShrToks pending ⊢@{IProp GF} absLedger_mid.inv) ∧
      absShrSide'.Covers (absLedger_mid.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) (some addrPins') ∧
      (∀ x ∈ pending, ∃ e ∈ absLedger_mid.entries, e.ℓ_root = x.ℓ_root ∧ e.q_ret = some 1) := by
  let aidOf : PendingRetAbsShr T GF Eff pc wc.L wc.S γt → AbsId := fun x =>
    open Classical in if hx : x ∈ pending then (Classical.choose (hpend_mem x hx)).id else 0
  let tr_abs_old : ∀ e ∈ wit₀.absLedger.entries,
      AbsShrLoanLedgerEntry T GF Eff pc sc.env wc.L wc.Γ_symB wc.S γt
        (Ω.pushAbsList As) wc.F_loc wc.F_anon F_abs' wc.shrReqs wc.complSyms cancelled' := fun e he =>
    { aid := e.aid
      ℓ_root := e.ℓ_root
      ℓ_phys := e.ℓ_phys
      pin := e.pin
      q_ret := e.q_ret
      q_tot := e.q_tot
      hosted := by
        obtain ⟨A, hA, hid0, sn, hsn⟩ := e.hosted
        simp only [SymState.pushAbsList]
        rw [habs_old]
        exact ⟨A, List.mem_append_left _ hA, hid0, sn, hsn⟩
      hL := hL_abs0 e he
      hS := hS_abs0 e he
      hq_tot := fun A hA hid hc q hq => by
        obtain ⟨A0, hA0, hid0, _, _⟩ := e.hosted
        have hA0_om : A0 ∈ Ω.abs := habs_old ▸ hA0
        have hA_eq : A = A0 := by
          simp only [SymState.pushAbsList, List.mem_append] at hA
          rcases hA with hA | hA
          · exact call_abs_eq_of_id_eq hnd_abs_id hA hA0_om (hid.trans hid0.symm)
          · exact absurd ⟨A0, hA0_om, hid0.trans hid.symm⟩ (hfr A hA)
        subst A; rw [hid0, hsr_eq] at hq; exact e.hq_tot A0 hA0 hid0 hc q hq
      hscaledQtot := e.hscaledQtot
      hsum := by
        obtain ⟨A, hA, _, sn, hsn⟩ := e.hosted
        have hmem_all : e.ℓ_root ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω e.ℓ_root).mpr
          (Or.inr (Or.inr (Or.inr ⟨A, habs_old ▸ hA, List.any_eq_true.mpr ⟨.loanShr e.ℓ_root sn, hsn, by simp [AbsProjEntry.containsLoan]⟩⟩)))
        have hns : ∀ eg ∈ sc.sglob.entries, wc.L e.ℓ_root ≠ eg.staticLoan := fun eg heg =>
          (hL_abs0 e he) ▸ habs0_ns e he eg heg
        rw [hbc_eq, hsum_sym_eq e.ℓ_root hmem_all hns]
        exact e.hsum }
  let tr_abs_new : ∀ x ∈ pending,
      AbsShrLoanLedgerEntry T GF Eff pc sc.env wc.L wc.Γ_symB wc.S γt
        (Ω.pushAbsList As) wc.F_loc wc.F_anon F_abs' wc.shrReqs wc.complSyms cancelled' := fun x hx =>
    let A0 := Classical.choose (hpend_mem x hx)
    have hA0_spec := Classical.choose_spec (hpend_mem x hx)
    have hA0_mem : A0 ∈ As := hA0_spec.1
    have hsn0 := Classical.choose_spec hA0_spec.2
    { aid := A0.id
      ℓ_root := x.ℓ_root
      ℓ_phys := x.ℓ_phys
      pin := x.pin
      q_ret := some 1
      q_tot := 1
      hosted := ⟨A0, by simp [SymState.pushAbsList, hA0_mem], rfl, Classical.choose hA0_spec.2, hsn0.1⟩
      hL := x.hL
      hS := x.hS
      hq_tot := fun A hA hid _ q hq => by
        have hA_eq : A = A0 := by
          simp only [SymState.pushAbsList, List.mem_append] at hA
          rcases hA with hA | hA
          · exact absurd ⟨A, hA, hid⟩ (hfr A0 hA0_mem)
          · exact call_abs_eq_of_id_eq hnd_id hA hA0_mem hid
        subst hA_eq
        rw [hshr_fr A0.id (hfr A0 hA0_mem)] at hq
        cases hq
      hscaledQtot := fun _ => rfl
      hsum := by
        rw [hpend_sym_zero x hx, hpend_canc0 x hx, Rat.add_zero, Rat.add_zero]
        rfl }
  let entries_abs' :=
    wit₀.absLedger.entries.attach.map (fun p => tr_abs_old p.1 p.2) ++
    pending.attach.map (fun p => tr_abs_new p.1 p.2)
  have hnd_abs_old : ((wit₀.absLedger.entries.attach.map fun p => tr_abs_old p.1 p.2).map (·.ℓ_root)) =
      wit₀.absLedger.entries.map (·.ℓ_root) := by
    suffices haux : ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit₀.L wit₀.Γ_symB wit₀.S γt Ω_preArgs
            wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.shrReqs wit₀.complSyms wit₀.callShrBag.cancelledFracSym))
        (tr : ∀ e ∈ xs, AbsShrLoanLedgerEntry T GF Eff pc sc.env wc.L wc.Γ_symB wc.S γt
            (Ω.pushAbsList As) wc.F_loc wc.F_anon F_abs' wc.shrReqs wc.complSyms cancelled'),
        (∀ e (he : e ∈ xs), (tr e he).ℓ_root = e.ℓ_root) →
        ((xs.attach.map fun p => tr p.1 p.2).map (·.ℓ_root)) = xs.map (·.ℓ_root) from
      haux wit₀.absLedger.entries tr_abs_old fun _ _ => rfl
    intro xs; induction xs with | nil => intro _ _; rfl | cons e es ih =>
      intro tr htr
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def] at ih ⊢
      exact congr (congrArg List.cons (htr e (.head _)))
        (by simpa [List.map_map, Function.comp_def] using ih (fun z hz => tr z (.tail _ hz)) (fun z hz => htr z (.tail _ hz)))
  have hnd_abs_new : ((pending.attach.map fun p => tr_abs_new p.1 p.2).map (·.ℓ_root)) =
      pending.map (·.ℓ_root) := by
    suffices haux : ∀ (xs : List (PendingRetAbsShr T GF Eff pc wc.L wc.S γt))
        (tr : ∀ x ∈ xs, AbsShrLoanLedgerEntry T GF Eff pc sc.env wc.L wc.Γ_symB wc.S γt
            (Ω.pushAbsList As) wc.F_loc wc.F_anon F_abs' wc.shrReqs wc.complSyms cancelled'),
        (∀ x (hx : x ∈ xs), (tr x hx).ℓ_root = x.ℓ_root) →
        ((xs.attach.map fun p => tr p.1 p.2).map (·.ℓ_root)) = xs.map (·.ℓ_root) from
      haux pending tr_abs_new fun _ _ => rfl
    intro xs; induction xs with | nil => intro _ _; rfl | cons x xs ih =>
      intro tr htr
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def] at ih ⊢
      exact congr (congrArg List.cons (htr x (.head _)))
        (by simpa [List.map_map, Function.comp_def] using ih (fun z hz => tr z (.tail _ hz)) (fun z hz => htr z (.tail _ hz)))
  have hnd_abs' : (entries_abs'.map (·.ℓ_root)).Nodup := by
    dsimp only [entries_abs']
    rw [List.map_append, hnd_abs_old, hnd_abs_new]
    refine List.nodup_append.mpr ⟨wit₀.absLedger.nodupRoot, hpend_nd, fun ℓ₁ h1 ℓ₂ h2 heq => ?_⟩
    subst heq
    rw [List.mem_map] at h1 h2; rcases h1 with ⟨e, he, rfl⟩; rcases h2 with ⟨x, hx, hxe⟩
    obtain ⟨A, hA, _, sn, hsn⟩ := e.hosted
    have hmem_all : e.ℓ_root ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω e.ℓ_root).mpr
      (Or.inr (Or.inr (Or.inr ⟨A, habs_old ▸ hA, List.any_eq_true.mpr ⟨.loanShr e.ℓ_root sn, hsn, by simp [AbsProjEntry.containsLoan]⟩⟩)))
    obtain ⟨_, _, _, _, hfr_x⟩ := hpend_mem x hx
    exact hfr_x (hxe ▸ ((mem_allLoans_iff_containsLoan Ω e.ℓ_root).mp hmem_all))
  have hcov_abs' : ∀ ℓ_r, AbsHostedLoanShr (Ω.pushAbsList As) ℓ_r → ∃ e ∈ entries_abs', e.ℓ_root = ℓ_r := by
    intro ℓ_r ⟨A, hA, sn, hsn⟩
    simp only [SymState.pushAbsList, List.mem_append] at hA
    rcases hA with hA | hA
    · obtain ⟨e, he, rfl⟩ := wit₀.absLedger.covers ℓ_r ⟨A, habs_old ▸ hA, sn, hsn⟩
      exact ⟨tr_abs_old e he, List.mem_append_left _ (List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩), rfl⟩
    · obtain ⟨x, hx, hxr⟩ := hpend_cov A hA ℓ_r sn hsn
      exact ⟨tr_abs_new x hx, List.mem_append_right _ (List.mem_map.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, rfl⟩), hxr⟩
  let absLedger_mid : AbsShrLoanLedger T GF Eff pc sc.env wc.L wc.Γ_symB wc.S γt (Ω.pushAbsList As)
      wc.F_loc wc.F_anon F_abs' wc.shrReqs wc.complSyms cancelled' :=
    { entries := entries_abs', nodupRoot := hnd_abs', covers := hcov_abs' }
  have Habs_tr_inv : wit₀.absLedger.inv ∗ PendingRetAbsShrToks pending ⊢@{IProp GF} absLedger_mid.inv := by
    unfold AbsShrLoanLedger.inv PendingRetAbsShrToks; dsimp only [absLedger_mid, entries_abs']
    refine .trans (BI.sep_mono ?_ ?_) (BigSepL.bigSepL_append (PROP := IProp GF)).2
    · suffices haux : ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit₀.L wit₀.Γ_symB wit₀.S γt Ω_preArgs
              wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.shrReqs wit₀.complSyms wit₀.callShrBag.cancelledFracSym))
          (tr : ∀ e ∈ xs, AbsShrLoanLedgerEntry T GF Eff pc sc.env wc.L wc.Γ_symB wc.S γt
              (Ω.pushAbsList As) wc.F_loc wc.F_anon F_abs' wc.shrReqs wc.complSyms cancelled'),
          (∀ e (he : e ∈ xs), e.retTok ⊢@{IProp GF} (tr e he).retTok) →
          ([∗list] e ∈ xs, e.retTok) ⊢@{IProp GF} ([∗list] e ∈ xs.attach.map fun p => tr p.1 p.2, e.retTok) from
        haux wit₀.absLedger.entries tr_abs_old fun _ _ => .rfl
      intro xs; induction xs with | nil => intro _ _; exact .rfl | cons e es ih =>
        intro tr htr
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
        refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
        exact BI.sep_mono (htr e (.head _))
          (by simpa [List.map_map, Function.comp_def] using ih (fun z hz => tr z (.tail _ hz)) (fun z hz => htr z (.tail _ hz)))
    · suffices haux : ∀ (xs : List (PendingRetAbsShr T GF Eff pc wc.L wc.S γt))
          (tr : ∀ x ∈ xs, AbsShrLoanLedgerEntry T GF Eff pc sc.env wc.L wc.Γ_symB wc.S γt
              (Ω.pushAbsList As) wc.F_loc wc.F_anon F_abs' wc.shrReqs wc.complSyms cancelled'),
          (∀ x (hx : x ∈ xs), x.pin.tokOf γt 1 x.ℓ_phys ⊢@{IProp GF} (tr x hx).retTok) →
          ([∗list] x ∈ xs, x.pin.tokOf γt 1 x.ℓ_phys) ⊢@{IProp GF}
            ([∗list] e ∈ xs.attach.map fun p => tr p.1 p.2, e.retTok) from
        haux pending tr_abs_new fun _ _ => .rfl
      intro xs; induction xs with | nil => intro _ _; exact .rfl | cons x xs ih =>
        intro tr htr
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
        refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
        exact BI.sep_mono (htr x (.head _))
          (by simpa [List.map_map, Function.comp_def] using ih (fun z hz => tr z (.tail _ hz)) (fun z hz => htr z (.tail _ hz)))
  let sidePack := callPush_absShrSide_insertPending (sc := sc) (γt := γt) wc.Γ wc.Γ_symB aidOf pending
    hpend_nd wc.absShrSide hpend_absSide_fr
  let absShrSide' := sidePack.1
  have habsSide_mid : absShrSide'.Covers (absLedger_mid.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some addrPins') := by
    refine AbsShrSidecar.Covers.of_addrPins (fun p hp => ?_) (fun s hs q hq => ?_)
    · simp only [absLedger_mid, entries_abs', List.map_append, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨e', he', rfl⟩ | ⟨x', hx', rfl⟩
      · simp only [List.mem_attach] at he'
        rcases he' with ⟨⟨e₀, he₀⟩, _, rfl⟩
        obtain ⟨s, hs, h1, h2, h3, h4⟩ := habsSide₀.lookup (List.mem_map_of_mem he₀)
        exact ⟨s, sidePack.2.2.1 s (habsSide_eq ▸ hs), h1, h2, h3, h4⟩
      · simp only [List.mem_attach] at hx'
        rcases hx' with ⟨⟨x, hx⟩, _, rfl⟩
        obtain ⟨s, hs, h1, h2, h3, h4, _, _⟩ := sidePack.2.2.2 x hx
        refine ⟨s, hs, ?_, h2, h3, h4⟩
        dsimp only [tr_abs_new]; rw [h1]; dsimp only [aidOf]; simp only [hx, ↓reduceDIte]
    · rcases sidePack.2.1 s hs with h_old | ⟨_, h_none⟩
      · exact hbag_addr_eq ▸ habsSide₀.mem_addrPins (habsSide_eq ▸ h_old) hq
      · rw [h_none] at hq; cases hq
  refine ⟨absLedger_mid, absShrSide', Habs_tr_inv, habsSide_mid, fun x hx => ?_⟩
  exact ⟨tr_abs_new x hx, List.mem_append_right _ (List.mem_map.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, rfl⟩), rfl, rfl⟩

/-- Phase-2 multi-abstraction Stage-7 push into `CharonStateCoreBody` + both ledgers +
    `CallShrWandsBag` + `AbsShrSidecar` for flat `As_call` (`canEnd = true`, `parents ⊆ As_call`,
    `shrReqs A.id = []`, zero pipe/edge wires), yielding `(wc_mid, ledger_mid, absLedger_mid)`
    at `Ω_mid = Ω.pushAbsList As`. -/
theorem CharonStateInterpBody_pushCallDag
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω_preArgs Ω : SymState) (env env' : SymExecEnv sc.ctx)
    (wc : CharonStateWitCore sc γt Ω env)
    (wit₀ : CharonStateWit sc γt Ω_preArgs env')
    (As : List RegionAbs)
    (pending : List (PendingRetAbsShr T GF Eff pc wc.L wc.S γt))
    (newWands : List (CallShrRegionWand T GF Eff pc wc.S wc.L γt))
    (F_abs' F_abs_free' : AbsId → List AbsEntryFrac)
    (habs_old : Ω.abs = Ω_preArgs.abs)
    (hnd_id : (As.map RegionAbs.id).Nodup)
    (hfr : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hcanEnd : ∀ A ∈ As, A.canEnd = true)
    (hno_ext_par : ∀ A ∈ As, ∀ p ∈ A.parents, ∃ B ∈ As, B.id = p)
    (hno_old_par : ∀ C ∈ Ω.abs, ∀ A ∈ As, A.id ∉ C.parents)
    (hpar_old_exist : ∀ B ∈ Ω.abs, ∀ p ∈ B.parents, ∃ P ∈ Ω.abs, P.id = p)
    (hflat_entries : ∀ A ∈ As, ∀ e ∈ A.entries,
      (∃ ℓ τ, e = .borrowShr ℓ τ) ∨
      (∃ ℓ τ, e = .borrowMut ℓ (.ignored τ) ∧ τ.hasBorrows = false) ∨
      (∃ ℓ τ, e = .loanMut ℓ τ ∧ τ.hasBorrows = false) ∨
      (∃ ℓ σ τ, e = .loanShr ℓ (.sym σ τ)))
    (hA_in_origin : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ ℓ, e.containsLoan ℓ = true →
      env'.innerOrigin ℓ ∈ env'.usedOrigins)
    (hA_sym_coh : ∀ A ∈ As, ∀ ℓ σ τ', .loanShr ℓ (.sym σ τ') ∈ A.entries →
      ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? τ' = some H)
        (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier τ'),
        wc.Γ.Binds σ H a_hi ∧ env'.vals σ τ' = some a_l1 ∧ wc.vals_symB σ τ' = some a_l1 ∧
        sc.bridge.rel τ' H hres a_l1 a_hi ∧
        ∀ τ₀, wc.vals_symB σ τ₀ = env'.vals σ τ₀)
    (hA_ext_mut_old : ∀ A ∈ As, ∀ ℓ v, .borrowMut ℓ v ∈ A.entries → ℓ ∈ sc.ext.mutLoans → ExtMutInState sc.ext Ω_preArgs ℓ)
    (hinj₀ : ExtRootLoanMapInj sc.ext Ω_preArgs sc.sglob wit₀.L)
    (hsub_pre_root : ∀ ℓ₀, IsExtPhysicalRootLoan sc.ext Ω sc.sglob ℓ₀ → IsExtPhysicalRootLoan sc.ext Ω_preArgs sc.sglob ℓ₀)
    (hsub_pre_nonStat : ∀ ℓ₀,
      (SymHoleHostedLoanShr Ω ℓ₀ ∨ SymHoleHostedLoanMut Ω ℓ₀ ∨ ExtMutInState sc.ext Ω ℓ₀) →
      (SymHoleHostedLoanShr Ω_preArgs ℓ₀ ∨ SymHoleHostedLoanMut Ω_preArgs ℓ₀ ∨ ExtMutInState sc.ext Ω_preArgs ℓ₀))
    (hL_pre_root : ∀ ℓ₀, IsExtPhysicalRootLoan sc.ext Ω_preArgs sc.sglob ℓ₀ → wc.L ℓ₀ = wit₀.L ℓ₀)
    (hA_shrLoanSnap : ∀ A ∈ As, ∀ ℓ ty_b τ, .borrowShr ℓ ty_b ∈ A.entries →
      ty_b.eqUpToErasedRegions τ = true → sc.ctx.carrier ty_b = sc.ctx.carrier τ →
      (∃ t_loan snap, findLoanShr? Ω ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
        t_loan.read? Ω = some (.loanShr ℓ snap) ∧
        ∃ a_snap, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals snap τ a_snap) ∨
      (∃ gid entry, sc.sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
        entry.symTy.eqUpToRegions τ = true ∧ sc.ctx.carrier entry.symTy = sc.ctx.carrier τ) ∨
      (∃ ty_s a_st, Ω.getStaticLoan? ℓ = some ty_s ∧
        (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ) ∧
        env.vals.stat ℓ ty_s = some a_st ∧
        ty_s.eqUpToRegions τ = true ∧ sc.ctx.carrier ty_s = sc.ctx.carrier τ))
    (hA_mut_compat : ∀ A ∈ As, ∀ ℓ τ, .borrowMut ℓ (.ignored τ) ∈ A.entries →
      loanMutEraseTyCompat Ω ℓ τ = true ∧
      (∀ e_sl, ovsStripPatternsCore τ = .slice e_sl → wc.U (wc.L ℓ) = none) ∧
      (∀ ty, hasLoanMutAt Ω ℓ ty →
        (τ.eqUpToRegions ty = true ∧ τ.eraseSlotTy = ty.eraseSlotTy) ∨
        (∃ e₁ e₂ len, τ = .slice e₁ ∧ ty = .array e₂ len ∧
          e₁.eqUpToRegions e₂ = true ∧ e₁.eraseSlotTy = e₂.eraseSlotTy ∧ wc.U (wc.L ℓ) = some len)) ∧
      (∀ e_sl, ovsStripPatternsCore τ = .slice e_sl → ∀ ℓ_arr e_arr len_arr,
        hasLoanMutAt Ω ℓ_arr (.array e_arr len_arr) → wc.U (wc.L ℓ_arr) = none → wc.L ℓ ≠ wc.L ℓ_arr))
    (hA_mut_disj : ∀ A ∈ As, ∀ ℓ τ, .borrowMut ℓ (.ignored τ) ∈ A.entries →
      ∀ B ∈ As, ∀ ty, .loanMut ℓ ty ∉ B.entries)
    (hA_loan_fresh : ∀ A ∈ As, ∀ ℓ ty, .loanMut ℓ ty ∈ A.entries →
      Ω.LoanFresh ℓ ∧
      (∀ ℓ' ty', .loanMut ℓ' ty' ∈ (As.flatMap RegionAbs.entries) → env.innerOrigin ℓ' = env.innerOrigin ℓ → ty'.eraseSlotTy = ty.eraseSlotTy) ∧
      (∀ x ∈ Ω.allLoans, env.innerOrigin x ≠ env.innerOrigin ℓ) ∧
      (∀ e_sl, ovsStripPatternsCore ty = .slice e_sl → False) ∧
      (∀ e_arr len_arr, ty = .array e_arr len_arr →
        (wc.U (wc.L ℓ) = none → ∀ B ∈ Ω.abs ++ As,
          (∀ ℓ' ty' e_sl, .loanMut ℓ' ty' ∈ B.entries → ovsStripPatternsCore ty' = .slice e_sl → wc.L ℓ' ≠ wc.L ℓ) ∧
          (∀ ℓ' v τ' e_sl, .borrowMut ℓ' v ∈ B.entries → v.absBorrowMutPointeeTy? = some τ' →
            ovsStripPatternsCore τ' = .slice e_sl → wc.L ℓ' ≠ wc.L ℓ)) ∧
        (∀ n, wc.U (wc.L ℓ) = some n → n = len_arr) ∧
        (∀ ℓ₂ e₂ len₂, hasLoanMutAt Ω ℓ₂ (.array e₂ len₂) → wc.L ℓ₂ = wc.L ℓ → len_arr = len₂) ∧
        (∀ B ∈ As, ∀ ℓ₂ e₂ len₂, .loanMut ℓ₂ (.array e₂ len₂) ∈ B.entries → wc.L ℓ₂ = wc.L ℓ → len_arr = len₂) ∧
        (wc.U (wc.L ℓ) = none → SlotResSliceArrayReady sc.ctx wc.slotRes wc.L wc.U (fun ℓ_s => ℓ_s ∈ Ω.allLoans ∧ wc.L ℓ_s = wc.L ℓ))))
    (hA_borrowShr_pin : ∀ A ∈ As, ∀ ℓ ty, .borrowShr ℓ ty ∈ A.entries → (wc.S.get? (wc.L ℓ)).isSome = true)
    (hA_shr_pin : ∀ A ∈ As, ∀ ℓ sn, .loanShr ℓ sn ∈ A.entries → (wc.S.get? (wc.L ℓ)).isSome = true)
    (hF_old : ∀ B ∈ Ω.abs, F_abs' B.id = wc.F_abs B.id)
    (hF_free_old : ∀ B ∈ Ω.abs, F_abs_free' B.id = wc.F_abs_free B.id)
    (hbag_new_nc : ∀ w ∈ newWands, ∀ p ∈ w.parkedIn, p.isCancelled = false)
    (hbag_new_ret : ∀ w ∈ newWands, ∀ p ∈ w.retCollected, (wc.S.get? (wc.L p.1)).isSome = true)
    (hbag_new_park : ∀ w ∈ newWands, ∀ p ∈ w.parkedIn, (wc.S.get? (wc.L p.ℓ_in)).isSome = true)
    (hfAbs_free_new : CallShrWandsBag.fAbsFreeCoherent (Ω.pushAbsList As) F_abs' F_abs_free'
      { wc.callShrBag with wands := newWands ++ wc.callShrBag.wands })
    (hio_eq : env'.innerOrigin = env.innerOrigin) (huo_eq : env'.usedOrigins = env.usedOrigins)
    (hvals_eq : env'.vals = env.vals)
    (hbacks_old : ∀ B ∈ Ω.abs, env'.backs B.id = env.backs B.id)
    (hbacks_fr : ∀ aid, (Ω.pushAbsList As).AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty sc.ctx))
    (hL_wit0 : ∀ e ∈ wit₀.ledger.entries, wc.L e.ℓ_root = e.ℓ_phys)
    (hS_wit0 : ∀ e ∈ wit₀.ledger.entries, wc.S.get? e.ℓ_phys = some e.pin)
    (hL_snap_wit0 : ∀ sn ∈ wit₀.ledger.entries.map (·.snap), ∀ ℓ, sn.containsLoan ℓ = true → wc.L ℓ = wit₀.L ℓ)
    (hΓ_snap_wit0 : ∀ sn ∈ wit₀.ledger.entries.map (·.snap), ∀ σ, sn.containsSym σ = true → wc.Γ.get? σ = wit₀.Γ.get? σ)
    (hS_snap_wit0 : ∀ sn ∈ wit₀.ledger.entries.map (·.snap), ∀ ℓ,
      (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) →
      wc.S.get? (wc.L ℓ) = wit₀.S.get? (wit₀.L ℓ))
    (hSymB_snap_wit0 : ∀ sn ∈ wit₀.ledger.entries.map (·.snap), ∀ σ e, sn.containsSymB σ = true →
      wit₀.Γ_symB.get? σ = some e →
      (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → wc.L ℓ = wit₀.L ℓ) ∧
      (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
        wc.Γ.get? σ' = wit₀.Γ.get? σ') ∧
      (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
          e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
        wc.S.get? (wc.L ℓ) = wit₀.S.get? (wit₀.L ℓ)))
    (hL_abs0 : ∀ e ∈ wit₀.absLedger.entries, wc.L e.ℓ_root = e.ℓ_phys)
    (hS_abs0 : ∀ e ∈ wit₀.absLedger.entries, wc.S.get? e.ℓ_phys = some e.pin)
    (habs0_ns : ∀ e ∈ wit₀.absLedger.entries, ∀ eg ∈ sc.sglob.entries, e.ℓ_phys ≠ eg.staticLoan)
    (hinj0_ns : ∀ e ∈ wit₀.ledger.entries, ∀ eg ∈ sc.sglob.entries, e.ℓ_phys ≠ eg.staticLoan)
    (hL_alias_zero : ∀ ℓ_v ℓ_phys,
      ((∃ e ∈ wit₀.ledger.entries, e.ℓ_phys = ℓ_phys) ∨ (∃ e ∈ wit₀.absLedger.entries, e.ℓ_phys = ℓ_phys)) →
      wc.L ℓ_v = ℓ_phys →
      (ℓ_v ∈ Ω.allLoans ∧ wit₀.L ℓ_v = ℓ_phys) ∨
        (stateShrFracSumSym (fun ℓ => wc.S.ownsSnapFn (wc.L ℓ)) sc.env.krate (Ω.pushAbsList As) wc.Γ_symB
           wc.F_loc wc.F_anon F_abs' ℓ_v wc.complSyms = 0 ∧
         stateResOnlyFracSum (fun ℓ => wc.S.ownsSnapFn (wc.L ℓ)) (Ω.pushAbsList As) id wc.F_loc wc.F_anon F_abs' ℓ_v = 0))
    (hΓB_eq_wit0 : wc.Γ_symB = wit₀.Γ_symB)
    (hcs_eq : wc.complSyms = wit₀.complSyms) (hsr_eq : wc.shrReqs = wit₀.shrReqs)
    (hsn_eq : wc.ledSnaps = wit₀.ledger.entries.map (·.snap))
    (hbc_eq : ∀ ℓ, wc.callShrBag.cancelledFracSym ℓ = wit₀.callShrBag.cancelledFracSym ℓ)
    (hloc_hosted : ∀ ℓ_r sn,
      (∃ h : SymHole, h.read? Ω = some (.loanShr ℓ_r sn)) ↔
      (∃ h : SymHole, h.read? Ω_preArgs = some (.loanShr ℓ_r sn)))
    (hpend_mem : ∀ x ∈ pending, ∃ A ∈ As, ∃ sn, .loanShr x.ℓ_root sn ∈ A.entries ∧ Ω.LoanFresh x.ℓ_root)
    (hpend_cov : ∀ A ∈ As, ∀ ℓ sn, .loanShr ℓ sn ∈ A.entries → ∃ x ∈ pending, x.ℓ_root = ℓ)
    (hpend_nd : (pending.map (·.ℓ_root)).Nodup)
    (hpend_absSide_fr : ∀ x ∈ pending, ∀ s ∈ wc.absShrSide.entries, s.ℓ_root ≠ x.ℓ_root)
    (hpend_canc0 : ∀ x ∈ pending, wc.callShrBag.cancelledFracSym x.ℓ_root = 0)
    (hpend_disj_old : ∀ x ∈ pending, ∀ e ∈ wit₀.absLedger.entries, x.ℓ_phys ≠ e.ℓ_phys)
    (hpend_disj_loc : ∀ x ∈ pending, ∀ e ∈ wit₀.ledger.entries, x.ℓ_phys ≠ e.ℓ_phys)
    (hsum_phys_eq : ∀ ℓ_p, (∀ eg ∈ sc.sglob.entries, ℓ_p ≠ eg.staticLoan) →
      (∀ x ∈ pending, x.ℓ_phys ≠ ℓ_p) →
      stateShrFracSumPhys wc.S.ownsSnapFn sc.env.krate (Ω.pushAbsList As) wc.Γ_symB wc.L
        wc.F_loc wc.F_anon F_abs' ℓ_p wc.complSyms =
      stateShrFracSumPhys wit₀.S.ownsSnapFn sc.env.krate Ω_preArgs wit₀.Γ_symB wit₀.L
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_p wit₀.complSyms)
    (hsum_sym_eq : ∀ ℓ_v ∈ Ω.allLoans, (∀ eg ∈ sc.sglob.entries, wc.L ℓ_v ≠ eg.staticLoan) →
      stateShrFracSumSym (fun ℓ => wc.S.ownsSnapFn (wc.L ℓ)) sc.env.krate (Ω.pushAbsList As) wc.Γ_symB
        wc.F_loc wc.F_anon F_abs' ℓ_v wc.complSyms =
      stateShrFracSumSym (fun ℓ => wit₀.S.ownsSnapFn (wit₀.L ℓ)) sc.env.krate Ω_preArgs wit₀.Γ_symB
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_v wit₀.complSyms)
    (hres_sym_eq : ∀ ℓ_v ∈ Ω.allLoans,
      stateResOnlyFracSum (fun ℓ => wc.S.ownsSnapFn (wc.L ℓ)) (Ω.pushAbsList As) id wc.F_loc wc.F_anon F_abs' ℓ_v =
      stateResOnlyFracSum (fun ℓ => wit₀.S.ownsSnapFn (wit₀.L ℓ)) Ω_preArgs id wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_v)
    (hpend_sym_zero : ∀ x ∈ pending,
      stateShrFracSumSym (fun ℓ => wc.S.ownsSnapFn (wc.L ℓ)) sc.env.krate (Ω.pushAbsList As) wc.Γ_symB
        wc.F_loc wc.F_anon F_abs' x.ℓ_root wc.complSyms = 0)
    (hSymB_mid : ∀ ℓ_p,
      (∀ y v₀, Ω_preArgs.getLocal? y = some (.live v₀) → valSymBShrFracSum wit₀.S.ownsSnapFn wit₀.Γ_symB wit₀.L ℓ_p v₀ = 0) →
      (∀ u₀ v₀, Ω_preArgs.getAnon? u₀ = some v₀ → valSymBShrFracSum wit₀.S.ownsSnapFn wit₀.Γ_symB wit₀.L ℓ_p v₀ = 0) →
      (∀ B ∈ Ω_preArgs.abs, absProjBorrowsShrFracSum sc.env.krate wit₀.Γ_symB wit₀.L ℓ_p B.entries +
        absEntriesSymBShrFracSum wit₀.S.ownsSnapFn wit₀.Γ_symB wit₀.L B.entries (wit₀.F_abs B.id) ℓ_p = 0) →
      (complSymsShrFracSum sc.env.krate wit₀.Γ_symB wit₀.L ℓ_p wit₀.complSyms = 0) →
      (∀ x v, (Ω.pushAbsList As).getLocal? x = some (.live v) → valSymBShrFracSum wc.S.ownsSnapFn wc.Γ_symB wc.L ℓ_p v = 0) ∧
      (∀ u v, (Ω.pushAbsList As).getAnon? u = some v → valSymBShrFracSum wc.S.ownsSnapFn wc.Γ_symB wc.L ℓ_p v = 0) ∧
      (∀ B ∈ (Ω.pushAbsList As).abs, absProjBorrowsShrFracSum sc.env.krate wc.Γ_symB wc.L ℓ_p B.entries +
        absEntriesSymBShrFracSum wc.S.ownsSnapFn wc.Γ_symB wc.L B.entries (F_abs' B.id) ℓ_p = 0) ∧
      (complSymsShrFracSum sc.env.krate wc.Γ_symB wc.L ℓ_p wc.complSyms = 0))
    (hSym_br_eq : ∀ ℓ_r, ℓ_r ∈ Ω.allLoans → (∀ eg ∈ sc.sglob.entries, wc.L ℓ_r ≠ eg.staticLoan) →
      SymStateContainsBorrowShr Ω_preArgs ℓ_r → SymStateContainsBorrowShr (Ω.pushAbsList As) ℓ_r)
    (hqret₀ : ∀ e ∈ wit₀.ledger.entries, e.q_ret.isSome = true)
    (hlocSide₀ : wit₀.localShrSide.Covers wit₀.ledger (some wit₀.callShrBag.addrPins))
    (hlocSide_eq : wc.localShrSide = wit₀.localShrSide)
    (habsSide₀ : wit₀.absShrSide.Covers (wit₀.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit₀.callShrBag.addrPins))
    (habsSide_eq : wc.absShrSide = wit₀.absShrSide)
    (hbag_addr_eq : wc.callShrBag.addrPins = wit₀.callShrBag.addrPins) :
    let ectx' := call_ectxPushFlat wc.ectx As
    let slotRes' : SlotResMap sc.ctx GF := fun k =>
      match k with | .loan ℓ => if ℓ ∈ Ω.allLoans then wc.slotRes k else fun _ _ => iprop(emp) | _ => wc.slotRes k
    CharonStateCoreBody (sc := sc) γt γf fr Ω env wc -∗
    ([∗list] A ∈ As, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wc.L wc.Γ wc.Γ_symB wc.S γt
      slotRes' wc.U ectx' env' wc.edges A (F_abs' A.id)) -∗
    ([∗list] A ∈ As, OwnAbsShrEntryEager sc.env wc.L wc.Γ wc.Γ_symB_free wc.S γt [] A (F_abs_free' A.id)) -∗
    ([∗list] w ∈ newWands, w.inv) -∗
    PendingRetAbsShrToks pending -∗
    wit₀.ledger.inv -∗ wit₀.absLedger.inv -∗
    ∃ (wc_mid : CharonStateWitCore sc γt (Ω.pushAbsList As) env')
      (ledger_mid : LocalShrLoanLedger T GF Eff pc sc.env wc_mid.L wc_mid.Γ wc_mid.Γ_symB wc_mid.S
        γt (Ω.pushAbsList As) wc_mid.F_loc wc_mid.F_anon wc_mid.F_abs wc_mid.complSyms)
      (absLedger_mid : AbsShrLoanLedger T GF Eff pc sc.env wc_mid.L wc_mid.Γ_symB wc_mid.S
        γt (Ω.pushAbsList As) wc_mid.F_loc wc_mid.F_anon wc_mid.F_abs wc_mid.shrReqs wc_mid.complSyms
        wc_mid.callShrBag.cancelledFracSym),
      ⌜wc_mid.L = wc.L ∧ wc_mid.Γ = wc.Γ ∧ wc_mid.Γ_symB = wc.Γ_symB ∧ wc_mid.S = wc.S ∧
       wc_mid.F_loc = wc.F_loc ∧ wc_mid.F_anon = wc.F_anon ∧ wc_mid.F_abs = F_abs' ∧
       wc_mid.shrReqs = wc.shrReqs ∧ wc_mid.complSyms = wc.complSyms ∧
       wc_mid.ledSnaps = wc.ledSnaps ∧ ledger_mid.entries.map (·.snap) = wc_mid.ledSnaps ∧
       (∀ e ∈ ledger_mid.entries, e.q_ret.isSome = true) ∧
       wc_mid.localShrSide.Covers ledger_mid (some wc_mid.callShrBag.addrPins) ∧
       wc_mid.absShrSide.Covers (absLedger_mid.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
         (some wc_mid.callShrBag.addrPins) ∧
       (∀ x ∈ pending, ∃ e ∈ absLedger_mid.entries, e.ℓ_root = x.ℓ_root ∧ e.q_ret = some 1)⌝ ∗
      CharonStateCoreBody (sc := sc) γt γf fr (Ω.pushAbsList As) env' wc_mid ∗
      ledger_mid.inv ∗ absLedger_mid.inv := by
  intro ectx' slotRes'
  unfold CharonStateCoreBody InterpAbsDag
  iintro ⟨%hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hsymBf, hfAbsf⟩, #Hsglob, Hloc, Han, Hpoly, HanM, #Hbdp, ⟨%hdag, Hdag⟩, HshrDag, Hbag, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    HAs_dag HAs_shr HnewW Htoks_p Hled0 Habs0
  have hnot_As : ∀ B ∈ Ω.abs, (As.any (·.id == B.id)) = false := fun B hB =>
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨A, hA, heq⟩ := List.any_eq_true.mp h
      exact hfr A hA ⟨B, hB, (beq_iff_eq.mp heq).symm⟩
  ihave Hdag' := callPush_interpAbsDag As F_abs' hnd_id hfr hno_ext_par hno_old_par hpar_old_exist
    hflat_entries hA_in_origin hA_mut_compat hA_mut_disj hA_loan_fresh hF_old hio_eq huo_eq
    hbacks_old hbacks_fr hnot_As $$ [Hdag] HAs_dag
  · unfold InterpAbsDag; isplitr; · { ipureintro; exact hdag }; iexact Hdag
  have hcoh' := callPush_symEnvCoherence sc Ω env env' wc As hflat_entries hA_sym_coh hA_shrLoanSnap hvals_eq hcoh
  have hinj' := callPush_extRootLoanMapInj hflat_entries hA_ext_mut_old hinj₀ hsub_pre_root
    hsub_pre_nonStat hL_pre_root hL_wit0 hloc_hosted hpend_cov hpend_disj_loc hinj
  have hwire' := callPush_charonWireCoherent As hfr hno_ext_par hflat_entries hA_loan_fresh hio_eq hnot_As hwire
  have hpin_all' := callPush_allShrRefLoansPinned As hflat_entries hA_borrowShr_pin hA_shr_pin hpin_all
  have huns' := callPush_unsizeReadyInv As hflat_entries hA_mut_compat hA_loan_fresh huns
  have hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge (Ω.pushAbsList As) wc.Γ wc.Γ_symB wc.vals_symB env' := by
    refine ⟨fun s hs τ₀ => ?_, by rw [hvals_eq]; exact hsbLeaf.2.1, fun σ e hΩ hg => ?_⟩
    · by_cases hm : s ∈ Ω.allSyms
      · rw [hvals_eq]; exact hsbLeaf.1 s hm τ₀
      · rw [mem_allSyms_iff_containsSym] at hs
        have hAs_s : ∃ A ∈ As, ∃ ℓ τ', .loanShr ℓ (.sym s τ') ∈ A.entries := by
          rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hc⟩
          · exact absurd ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, hx, hv⟩)) hm
          · exact absurd ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, hu, hv⟩))) hm
          · simp only [SymState.pushAbsList, List.mem_append] at hA
            rcases hA with hA | hA
            · exact absurd ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inr ⟨A, hA, hc⟩))) hm
            · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc
              rcases hflat_entries A hA e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨ℓ', σ', τ', rfl⟩
              · simp [AbsProjEntry.containsSym] at hce
              · simp [AbsProjEntry.containsSym, SymVal.containsSym] at hce
              · simp [AbsProjEntry.containsSym] at hce
              · simp only [AbsProjEntry.containsSym, SymVal.containsSym, beq_iff_eq] at hce
                subst hce; exact ⟨A, hA, ℓ', τ', he⟩
        obtain ⟨A, hA, ℓ, τ', hsn⟩ := hAs_s
        exact (hA_sym_coh A hA ℓ s τ' hsn).2.2.2.2 τ₀
    · have hΩ₀ : Ω.containsSymB σ := by
        rcases hΩ with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hsub⟩
        · exact Or.inl ⟨x, v, hx, hv⟩
        · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
        · simp only [SymState.pushAbsList, List.mem_append] at hA
          rcases hA with hA | hA
          · exact Or.inr (Or.inr ⟨A, hA, hsub⟩)
          · exfalso; obtain ⟨ent, hent, hce⟩ := List.any_eq_true.mp hsub
            rcases hflat_entries A hA ent hent with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;>
              simp [AbsProjEntry.containsSymB, SymVal.containsSymB] at hce
      exact hsbLeaf.2.2 σ e hΩ₀ hg
  ihave HanM' := call_anonMutPayloads_congr sc.env sc.ctx sc.bridge γt wc.slotRes wc.U sc.opaqueAdts sc.sglobSig
    wc.anonTy? wc.placePin wc.anonApp? wc.llbcAnon rfl (fun _ _ => rfl)
    (fun _ _ _ => by rw [hio_eq]) (fun _ _ _ => .rfl) (fun _ _ _ => by rw [hvals_eq])
    (fun hev => by rw [hvals_eq]; exact call_evalSymVal_pushAbsList env.vals hev) $$ HanM
  let bag' : CallShrWandsBag T GF Eff pc wc.S wc.L γt :=
    { wc.callShrBag with wands := newWands ++ wc.callShrBag.wands }
  have hbag_all := call_callShrWandsBag_pushList wc.callShrBag newWands
  ihave Hbag' := hbag_all.1.1 $$ [HnewW Hbag]; · iframe HnewW Hbag
  have hbag_canc : ∀ ℓ_root, bag'.cancelledFracSym ℓ_root = wc.callShrBag.cancelledFracSym ℓ_root :=
    hbag_all.2.1 hbag_new_nc
  have hsymBf' : CallShrWandsBag.symBFreeCoherent wc.Γ_symB wc.Γ_symB_free bag' :=
    hbag_all.2.2 wc.Γ_symB wc.Γ_symB_free hsymBf
  have hbag'_ret : ∀ w ∈ bag'.wands, ∀ p ∈ w.retCollected, (wc.S.get? (wc.L p.1)).isSome = true := fun w hw =>
    (List.mem_append.mp hw).elim (hbag_new_ret w) (wc.callShrBagRetPinned w)
  have hbag'_park : ∀ w ∈ bag'.wands, ∀ p ∈ w.parkedIn, (wc.S.get? (wc.L p.ℓ_in)).isSome = true := fun w hw =>
    (List.mem_append.mp hw).elim (hbag_new_park w) (wc.callShrBagParkedPinned w)
  unfold InterpAbsShrDagEager at HshrDag
  icases HshrDag with ⟨%⟨hshr_nd, hshr_mem, hshr_fr⟩, HshrDagL⟩
  have hfr_shr_mid : ∀ aid, (Ω.pushAbsList As).AbsIdFresh aid → wc.shrReqs aid = [] := fun aid haid =>
    hshr_fr aid fun ⟨B, hB, hid⟩ => haid ⟨B, by simp [SymState.pushAbsList, hB], hid⟩
  ihave HshrDag' := callDag_interpAbsShrDagEager_pushAbsList As hfr hF_free_old
    $$ [HshrDagL] HAs_shr
  · unfold InterpAbsShrDagEager; isplitr; · ipureintro; exact ⟨hshr_nd, hshr_mem, hshr_fr⟩; · iexact HshrDagL
  obtain ⟨ledger_mid, Hled_tr, hsn_mid, hqret_mid, hlocSide_mid⟩ := callPush_localLedger As pending F_abs'
    hL_wit0 hS_wit0 hL_snap_wit0 hΓ_snap_wit0 hS_snap_wit0 hSymB_snap_wit0 hinj0_ns hL_alias_zero
    hΓB_eq_wit0 hloc_hosted hpend_disj_loc hsum_phys_eq hsum_sym_eq hres_sym_eq hSymB_mid hSym_br_eq
    hqret₀ hlocSide₀ hlocSide_eq bag'.addrPins rfl
  ihave Hled_mid := Hled_tr $$ Hled0
  obtain ⟨absLedger_mid, absShrSide', Habs_tr_inv, habsSide_mid, hpend_mid⟩ := callPush_absShrLedger
    As pending F_abs' bag'.cancelledFracSym habs_old hnd_id hfr hdag.1.1 hshr_fr hL_abs0 hS_abs0 habs0_ns
    hsr_eq (fun ℓ => (hbag_canc ℓ).trans (hbc_eq ℓ)) hpend_mem hpend_cov hpend_nd hpend_absSide_fr
    (fun x hx => (hbag_canc x.ℓ_root).trans (hpend_canc0 x hx)) hpend_disj_old hsum_sym_eq hpend_sym_zero
    habsSide₀ habsSide_eq bag'.addrPins rfl
  ihave Habs_mid := Habs_tr_inv $$ [Habs0 Htoks_p]; · iframe Habs0 Htoks_p
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wc.S wc.L γt ((Ω.pushAbsList As).crateStaticView sc.sglobSig) :=
    { entries := wc.statRes.entries, nodupLoans := wc.statRes.nodupLoans
      staticL := wc.statRes.staticL, inView := wc.statRes.inView, covers := wc.statRes.covers }
  obtain ⟨dynStatRes', hDynTrans⟩ := wc.dynStatRes.transport_congr
    (fun _ _ h _ => h) (fun _ _ _ => rfl) (fun _ _ _ => id) (fun _ e _ => by rw [hvals_eq]; exact e.hstat)
  ihave Hdyn' := hDynTrans $$ Hdyn
  let wc_mid : CharonStateWitCore sc γt (Ω.pushAbsList As) env' :=
    { L := wc.L, Γ := wc.Γ, Γ_symB := wc.Γ_symB, vals_symB := wc.vals_symB,
      S := wc.S, anonTy? := wc.anonTy?, anonApp? := wc.anonApp?,
      F_loc := wc.F_loc, F_anon := wc.F_anon, F_abs := F_abs', complSyms := wc.complSyms,
      llbcLoc := wc.llbcLoc, llbcAnon := wc.llbcAnon, slotRes := slotRes', U := wc.U,
      ectx := ectx', edges := wc.edges, shrReqs := wc.shrReqs, loanTy? := wc.loanTy?,
      ledSnaps := wc.ledSnaps, callShrBag := bag',
      callShrBagRetPinned := hbag'_ret, callShrBagParkedPinned := hbag'_park,
      callShrSubpinsPinned := wc.callShrSubpinsPinned,
      statRes := statRes', dynStatRes := dynStatRes', extShrRetired := wc.extShrRetired,
      localShrSide := wc.localShrSide, absShrSide := absShrSide', placePin := wc.placePin,
      Γ_symB_free := wc.Γ_symB_free, F_abs_free := F_abs_free',
      extShrLoans := wc.extShrLoans, extShrLoansSub := wc.extShrLoansSub }
  have hsp_wire : wc.ectx.spWireInv ⊢@{IProp GF} ectx'.spWireInv := BI.entails_refl (PROP := IProp GF)
  ihave Hret' := CharonExtRetInv_congr (relays₁ := wc.callShrBag.relays) (relays₂ := bag'.relays)
    (fun rel₁ hm₁ _ => ⟨rel₁, hm₁, rfl, rfl, rfl⟩) hsp_wire $$ Hret
  iexists wc_mid, ledger_mid, absLedger_mid
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsn_mid.trans hsn_eq.symm,
      hqret_mid, hlocSide_mid, habsSide_mid, hpend_mid⟩
  isplitr
  · unfold CharonStateCoreBody
    isplitr; · ipureintro; exact hcoh'
    isplitr; · ipureintro; exact hinj'
    isplitr; · ipureintro; exact ⟨hwire', hpin_all', huns', hsbLeaf', hsymBf', hfAbs_free_new⟩
    iframe Hsglob Hloc Han Hpoly HanM' Hbdp Hdag' HshrDag' Hbag' Hstat Hdyn' Hcomp Hlb Hret'
  · iframe Hled_mid Habs_mid

end Stage7PushCallDag


end Aeneas.IrisWP
