/-
  Phase-2 Wave-3C Flat Function Call Soundness (`Aeneas.IrisWP.StmtSoundCallFlat`, Milestone `M62` Part 3).

  Implements Stage 7 (`pushCallAbsFlat`) building on `StmtSoundCallFlatSetup`,
  `StmtSoundCallFlatPush`, `StmtSoundCallFlatRet`, `StmtSoundCallFlatEvacPre`,
  `StmtSoundCallFlatEvac`, and `StmtSoundCallFlatCore`:
  - `pushCallAbsFlat` (Stage 7: `CharonStateInterpBody_pushCallDag` with `CallShrWandsBag` &
    `InterpAbsShrDagEager`),
  - `call_projOutputDag_hasNoSymB`, & silent `private example` canaries (`0` unproved `*Hyp` bundles).
-/
import Proofs.Aeneas.IrisWP.StmtSoundCallFlatSetup
import Proofs.Aeneas.Sym.StateWF.SymEvalStmtsWF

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

/-! ## Section 4: Stage 7 (`pushCallAbsFlat`) & End-to-End `stmtSound_callFlat` -/

section Stage7And8FlatCall

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}


/-- Stage 7 orchestration combining `BackTupleSpec`, `ShrReturnWands`, `binds` / `retCur`
    resources, `CallShrWandsBag`, `InterpAbsShrDagEager`, and `CharonStateInterpBody_pushCallDag`
    on `As_call = buildDagAbsList ... true` for flat signatures (`info.sig.nestedInnerRegions = []`). -/
theorem pushCallAbsFlat
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hEnv : HiEnvEraseCoherent sc.env sc.ctx sc.bridge)
    (γt : LLBCThreadId) (γf : GName) (fr₀ : StackFrame (BasicMem T))
    (Ω_preArgs Ω_args Ω_mid : SymState)
    (env₀ env₁ env₁_mint : SymExecEnv sc.ctx)
    (wit₀ : CharonStateWit sc γt Ω_preArgs env₀)
    (wc₁ : CharonStateWitCore sc γt Ω_args env₁)
    (wc₁_m : CharonStateWitCore sc γt Ω_args env₁_mint)
    (info : InferredSigSlots)
    {argVals : List SymVal} {v_ret : SymVal}
    (matchAbs : CallSiteAbsMatch krate sc.opaqueAdts fd Ω_args Ω_mid info argVals v_ret)
    (F_args : Nat → BorShrFracMap)
    (hni : info.sig.nestedInnerRegions = [])
    (hrem_edge : ∀ r_short r_long, info.remEdgeSlotTysFor r_short r_long = [])
    (hflatIn : ∀ τ ∈ info.sig.inputs, τ.isFlatArgTy = true)
    (hflatOut : info.sig.output.isFlatRetTy sc.env = true)
    (hS_nil : matchAbs.S_ret = [])
    (hregs_nd : info.outlivesDagOrder.Nodup)
    (hdag_sig : isDagSig info.sig = true)
    (hord_sig : info.outlivesDagOrder = outlivesDagOrder info.sig)
    (hregs_sub_in : ∀ ρ, matchAbs.A_in ρ ≠ [] → ρ ∈ info.outlivesDagOrder)
    (hregs_sub_out : ∀ ρ, matchAbs.A_out ρ ≠ [] → ρ ∈ info.outlivesDagOrder)
    (hP_in_nil : ∀ ρ, matchAbs.P_in ρ = [])
    (hwf_args : StateWFWithPending krate sc.opaqueAdts sc.ext Ω_args argVals)
    (hwf_mid : StateWFWithPending krate sc.opaqueAdts sc.ext Ω_mid [v_ret])
    (hargs_noLoans : ∀ v ∈ argVals, v.hasLoans = false)
    (h_mint_io : ∀ ℓ ∈ callFreshLoans info matchAbs.A_out matchAbs.S_ret v_ret,
      env₁_mint.innerOrigin ℓ = ℓ ∧ ℓ ∈ env₁_mint.usedOrigins)
    (h_mint_vals : env₁_mint.vals = env₁.vals)
    (h_mint_disj_io : ∀ x ∈ Ω_args.allLoans, env₁_mint.innerOrigin x ∉ callFreshLoans info matchAbs.A_out matchAbs.S_ret v_ret)
    (h_wc1_eq : wc₁.L = wit₀.L ∧
      (∀ σ ∈ Ω_args.allSyms, wc₁.Γ.get? σ = wit₀.Γ.get? σ) ∧
      (∀ σ₀ e, wc₁.Γ_symB.get? σ₀ = some e → ∀ σ',
        (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
        wc₁.Γ.get? σ' = wit₀.Γ.get? σ') ∧
      wc₁.Γ_symB = wit₀.Γ_symB ∧ wc₁.Γ_symB_free = wit₀.Γ_symB_free ∧
      (∀ ℓ pin, wit₀.S.get? ℓ = some pin → wc₁.S.get? ℓ = some pin) ∧
      wc₁.U = wit₀.U ∧ wc₁.F_abs = wit₀.F_abs ∧ wc₁.F_abs_free = wit₀.F_abs_free ∧
      wc₁.shrReqs = wit₀.shrReqs ∧ wc₁.complSyms = wit₀.complSyms ∧
      wc₁.ledSnaps = wit₀.ledger.entries.map (·.snap) ∧
      wc₁.localShrSide = wit₀.localShrSide ∧ wc₁.absShrSide = wit₀.absShrSide ∧
      (∀ ℓ, wc₁.callShrBag.cancelledFracSym ℓ = wit₀.callShrBag.cancelledFracSym ℓ) ∧
      wc₁.callShrBag.addrPins = wit₀.callShrBag.addrPins)
    (h_wc1m_eq : wc₁_m.L = wc₁.L ∧ wc₁_m.Γ = wc₁.Γ ∧ wc₁_m.Γ_symB = wc₁.Γ_symB ∧
      wc₁_m.Γ_symB_free = wc₁.Γ_symB_free ∧ wc₁_m.S = wc₁.S ∧
      wc₁_m.anonTy? = wc₁.anonTy? ∧ wc₁_m.F_loc = wc₁.F_loc ∧ wc₁_m.F_anon = wc₁.F_anon ∧
      wc₁_m.F_abs = wc₁.F_abs ∧ wc₁_m.F_abs_free = wc₁.F_abs_free ∧
      wc₁_m.complSyms = wc₁.complSyms ∧
      wc₁_m.llbcLoc = wc₁.llbcLoc ∧ wc₁_m.llbcAnon = wc₁.llbcAnon ∧
      wc₁_m.U = wc₁.U ∧ wc₁_m.edges = wc₁.edges ∧ wc₁_m.shrReqs = wc₁.shrReqs ∧
      wc₁_m.loanTy? = wc₁.loanTy? ∧ wc₁_m.ledSnaps = wc₁.ledSnaps ∧
      wc₁_m.extShrRetired = wc₁.extShrRetired ∧
      wc₁_m.localShrSide = wc₁.localShrSide ∧ wc₁_m.absShrSide = wc₁.absShrSide ∧
      (wc₁_m.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
        wc₁.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn))) ∧
      (wc₁_m.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
        wc₁.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot))) ∧
      (∀ ℓ, wc₁_m.callShrBag.cancelledFracSym ℓ = wc₁.callShrBag.cancelledFracSym ℓ) ∧
      wc₁_m.callShrBag.addrPins = wc₁.callShrBag.addrPins ∧
      (∀ ℓ, wc₁_m.slotRes (.loan ℓ) = wc₁.slotRes (.loan ℓ)))
    (h_args_abs : Ω_args.abs = Ω_preArgs.abs)
    (h_args_stat : Ω_args.staticLoans = Ω_preArgs.staticLoans)
    (h_loc_hosted : ∀ ℓ_r, SymHoleHostedLoanShr Ω_args ℓ_r ↔ SymHoleHostedLoanShr Ω_preArgs ℓ_r)
    (h_loc_hosted_sn : ∀ ℓ_r sn,
      (∃ h : SymHole, h.read? Ω_args = some (.loanShr ℓ_r sn)) ↔
      (∃ h : SymHole, h.read? Ω_preArgs = some (.loanShr ℓ_r sn)))
    (h_mut_hosted : ∀ ℓ_r, SymHoleHostedLoanMut Ω_args ℓ_r ↔ SymHoleHostedLoanMut Ω_preArgs ℓ_r)
    (h_ext_mut_sub : ∀ ℓ_r, ExtMutInState sc.ext Ω_args ℓ_r → ExtMutInState sc.ext Ω_preArgs ℓ_r)
    (hinj₀ : ExtRootLoanMapInj sc.ext Ω_preArgs sc.sglob wit₀.L)
    (h_sum_phys_args : ∀ ℓ_p, (∀ eg ∈ sc.sglob.entries, ℓ_p ≠ eg.staticLoan) →
      stateShrFracSumPhys wc₁.S.ownsSnapFn sc.env.krate Ω_args wc₁.Γ_symB wc₁.L
        wc₁.F_loc wc₁.F_anon wc₁.F_abs ℓ_p wc₁.complSyms +
      callArgListShrFracSum wc₁.S.ownsSnapFn wc₁.L F_args 0 argVals ℓ_p =
      stateShrFracSumPhys wit₀.S.ownsSnapFn sc.env.krate Ω_preArgs wit₀.Γ_symB wit₀.L
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_p wit₀.complSyms)
    (h_sum_sym_args : ∀ ℓ_v ∈ Ω_args.allLoans,
      (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ_v) →
      (∀ eg ∈ sc.sglob.entries, wc₁.L ℓ_v ≠ eg.staticLoan) →
      stateShrFracSumSym (fun ℓ => wc₁.S.ownsSnapFn (wc₁.L ℓ)) sc.env.krate Ω_args wc₁.Γ_symB
        wc₁.F_loc wc₁.F_anon wc₁.F_abs ℓ_v wc₁.complSyms +
      callArgListShrFracSum (fun ℓ => wc₁.S.ownsSnapFn (wc₁.L ℓ)) id F_args 0 argVals ℓ_v =
      stateShrFracSumSym (fun ℓ => wit₀.S.ownsSnapFn (wit₀.L ℓ)) sc.env.krate Ω_preArgs wit₀.Γ_symB
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_v wit₀.complSyms)
    (h_res_sym_args : ∀ ℓ_v ∈ Ω_args.allLoans,
      stateResOnlyFracSum wc₁.S.ownsSnapFn Ω_args id wc₁.F_loc wc₁.F_anon wc₁.F_abs ℓ_v =
      stateResOnlyFracSum wit₀.S.ownsSnapFn Ω_preArgs id wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_v)
    (h_symB_loc_args : ∀ ℓ_p,
      (∀ y v₀, Ω_preArgs.getLocal? y = some (.live v₀) → valSymBShrFracSum wit₀.S.ownsSnapFn wit₀.Γ_symB wit₀.L ℓ_p v₀ = 0) →
      ∀ x v, Ω_args.getLocal? x = some (.live v) → valSymBShrFracSum wc₁.S.ownsSnapFn wc₁.Γ_symB wc₁.L ℓ_p v = 0)
    (h_symB_an_args : ∀ ℓ_p,
      (∀ u₀ v₀, Ω_preArgs.getAnon? u₀ = some v₀ → valSymBShrFracSum wit₀.S.ownsSnapFn wit₀.Γ_symB wit₀.L ℓ_p v₀ = 0) →
      ∀ u v, Ω_args.getAnon? u = some v → valSymBShrFracSum wc₁.S.ownsSnapFn wc₁.Γ_symB wc₁.L ℓ_p v = 0)
    (h_sym_br_args : ∀ ℓ_r ∈ Ω_args.allLoans, (∀ eg ∈ sc.sglob.entries, wc₁.L ℓ_r ≠ eg.staticLoan) →
      SymStateContainsBorrowShr Ω_preArgs ℓ_r →
      SymStateContainsBorrowShr Ω_args ℓ_r ∨ (∃ v ∈ argVals, symValContainsBorrowShrLeaf ℓ_r v))
    (habs0_ns : ∀ e ∈ wit₀.absLedger.entries, ∀ eg ∈ sc.sglob.entries, e.ℓ_phys ≠ eg.staticLoan)
    (hloc0_ns : ∀ e ∈ wit₀.ledger.entries, ∀ eg ∈ sc.sglob.entries, e.ℓ_phys ≠ eg.staticLoan)
    (herased_sg : ∀ ℓ ∈ erasedShrBorrowLoansList info.sig.inputs argVals, ∃ eg ∈ sc.sglob.entries, wc₁.L ℓ = eg.staticLoan)
    (hmut_cm_compat : ∀ p ∈ callArgMutLoansList info.sig.inputs argVals,
      loanMutEraseTyCompat Ω_args p.1 p.2 = true ∧
      (∀ e_sl, ovsStripPatternsCore p.2 = .slice e_sl → ∀ ℓ_arr e_arr len_arr,
        hasLoanMutAt Ω_args ℓ_arr (.array e_arr len_arr) → wc₁.U (wc₁.L ℓ_arr) = none → wc₁.L p.1 ≠ wc₁.L ℓ_arr) ∧
      (∀ ty, hasLoanMutAt Ω_args p.1 ty →
        (p.2.eqUpToRegions ty = true ∧ p.2.eraseSlotTy = ty.eraseSlotTy) ∨
        (∃ e₁ e₂ len, p.2 = .slice e₁ ∧ ty = .array e₂ len ∧
          e₁.eqUpToRegions e₂ = true ∧ e₁.eraseSlotTy = e₂.eraseSlotTy ∧ wc₁.U (wc₁.L p.1) = some len)))
    (hmut_cm_arr : ∀ p ∈ callArgMutLoansList info.sig.inputs argVals, ∀ e_arr len_arr,
      ovsStripPatternsCore p.2 = .array e_arr len_arr →
      (wc₁.U (wc₁.L p.1) = none →
        (∀ B ∈ Ω_args.abs,
          (∀ ℓ' ty' e_sl, .loanMut ℓ' ty' ∈ B.entries → ovsStripPatternsCore ty' = .slice e_sl → wc₁.L ℓ' ≠ wc₁.L p.1) ∧
          (∀ ℓ' v τ' e_sl, .borrowMut ℓ' v ∈ B.entries → v.absBorrowMutPointeeTy? = some τ' →
            ovsStripPatternsCore τ' = .slice e_sl → wc₁.L ℓ' ≠ wc₁.L p.1)) ∧
        (∀ ℓ' τ_b e_sl, (ℓ', τ_b) ∈ callArgMutLoansList info.sig.inputs argVals →
          ovsStripPatternsCore τ_b = .slice e_sl → wc₁.L ℓ' ≠ wc₁.L p.1) ∧
        SlotResSliceArrayReady sc.ctx wc₁.slotRes wc₁.L wc₁.U (fun ℓ => ℓ ∈ Ω_args.allLoans ∧ wc₁.L ℓ = wc₁.L p.1)) ∧
      (∀ n, wc₁.U (wc₁.L p.1) = some n → n = len_arr) ∧
      (∀ ℓ₂ e₂ len₂, hasLoanMutAt Ω_args ℓ₂ (.array e₂ len₂) → wc₁.L ℓ₂ = wc₁.L p.1 → len_arr = len₂))
    (hsb_old : ∀ σ entry, (σ ∈ Ω_args.allSyms ∨ σ ∈ wc₁.complSyms) → wc₁.Γ_symB.get? σ = some entry →
      ∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) →
        ℓ ∈ Ω_args.allLoans ∧ ℓ ∈ Ω_preArgs.allLoans)
    (hled_old : ∀ sn ∈ wc₁.ledSnaps, ∀ ℓ, sn.containsLoan ℓ = true → ℓ ∈ Ω_args.allLoans ∧ ℓ ∈ Ω_preArgs.allLoans)
    (hled_old_s : ∀ sn ∈ wc₁.ledSnaps, ∀ σ, sn.containsSym σ = true → σ ∈ Ω_args.allSyms)
    (h_sb_sym_evac : ∀ σ₀ e, wc₁.Γ_symB.get? σ₀ = some e →
      ∀ s, (v_ret.containsSym s = true ∨ ∃ ρ a_e, a_e ∈ matchAbs.A_out ρ ∧ a_e.containsSym s = true) →
      e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀)
    (h_bag_loan_evac : ∀ ℓ,
      (v_ret.containsLoan ℓ = true ∨ ∃ ρ a_e, a_e ∈ matchAbs.A_out ρ ∧ a_e.containsLoan ℓ = true) →
      (∀ w ∈ wc₁.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ) ∧
        (∀ p ∈ w.retCollected, p.1 ≠ ℓ) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ)) ∧
      (∀ r ∈ wc₁.callShrBag.relays, r.ℓ_root ≠ ℓ) ∧
      (∀ s ∈ wc₁.absShrSide.entries, s.ℓ_root ≠ ℓ))
    (h_wit0_inv : (∀ e ∈ wit₀.ledger.entries, e.q_ret.isSome = true) ∧
      wit₀.localShrSide.Covers wit₀.ledger (some wit₀.callShrBag.addrPins) ∧
      wit₀.absShrSide.Covers (wit₀.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit₀.callShrBag.addrPins) ∧
      wit₀.callShrBag.subpins = [] ∧
      (∀ σ e, Ω_preArgs.containsSymB σ → wit₀.Γ_symB.get? σ = some e →
        (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit₀.S.get? (wit₀.L ℓ)).isSome = true) ∧
        (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
          (wit₀.S.get? (wit₀.L ℓ)).isSome = true)) ∧
      (∀ sn ∈ wit₀.ledger.entries.map (·.snap), ∀ ℓ,
        (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) →
        (wit₀.S.get? (wit₀.L ℓ)).isSome = true))
    (h_arg_shr_snap : ∀ ℓ ty_b τ, (∃ v ∈ argVals, symValContainsBorrowShrTy ℓ ty_b v) →
      ty_b.eqUpToErasedRegions τ = true → sc.ctx.carrier ty_b = sc.ctx.carrier τ →
      (∃ t_loan snap, findLoanShr? Ω_args ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
        t_loan.read? Ω_args = some (.loanShr ℓ snap) ∧
        ∃ a_snap, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_args env₁.vals snap τ a_snap) ∨
      (∃ gid entry, sc.sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
        entry.symTy.eqUpToRegions τ = true ∧ sc.ctx.carrier entry.symTy = sc.ctx.carrier τ) ∨
      (∃ ty_s a_st, Ω_args.getStaticLoan? ℓ = some ty_s ∧
        (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ) ∧
        env₁.vals.stat ℓ ty_s = some a_st ∧
        ty_s.eqUpToRegions τ = true ∧ sc.ctx.carrier ty_s = sc.ctx.carrier τ))
    (fs_in : RegionVar → List AbsEntryFrac)
    (hfs_in_len : ∀ ρ, (matchAbs.A_in ρ).length = (fs_in ρ).length)
    (h_in_props : ∀ ρ e, e ∈ matchAbs.A_in ρ → (∀ σ, ovsAbsEntryContainsSymB e σ = false) ∧
      (∀ σ t R, e ≠ .projBorrows σ t R) ∧ (∀ ℓ sn, e ≠ .loanShr ℓ sn) ∧
      (∀ ℓ ty, e ≠ .loanMut ℓ ty) ∧
      (∀ ℓ τ_b, e = .borrowShr ℓ τ_b → (wc₁.S.get? (wc₁.L ℓ)).isSome = true) ∧
      (∀ ℓ v_b, e = .borrowMut ℓ v_b → ∃ τ_b, v_b = .ignored τ_b ∧ τ_b.hasBorrows = false ∧
        (ℓ, τ_b) ∈ callArgMutLoansList info.sig.inputs argVals ∧ (∀ e_sl, ovsStripPatternsCore τ_b = .slice e_sl → wc₁.U (wc₁.L ℓ) = none)))
    (h_in_zip : ∀ ρ e f, (e, f) ∈ (matchAbs.A_in ρ).zip (fs_in ρ) →
      (∀ ℓ τ_b, e = .borrowShr ℓ τ_b → ∃ q, f = .shr q) ∧
      (∀ ℓ v_b, e = .borrowMut ℓ v_b → f = .none))
    (binds : AeneasCallBinds T GF Eff pc sc.ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc sc.ctx)
    (h_binds_mut : ∀ ρ, ∀ b ∈ binds.mutBinds ρ, ∃ p ∈ callArgMutLoansList info.sig.inputs argVals, b.loan = wc₁.L p.1 ∧ b.innerTy.eraseSlotTy = p.2.eraseSlotTy)
    (h_binds_rest : ∀ ρ, binds.nestedMutBinds ρ = [] ∧ binds.compoundShrBinds ρ = [] ∧ binds.projMutBinds ρ = [] ∧ binds.nestedProjMutBinds ρ = [])
    (h_in_keys : ∀ ρ, (((matchAbs.A_in ρ).flatMap absOutKeysOfEntry).map Prod.fst) = (info.sig.inputs.zip argVals).flatMap fun (t, v) => callDirectMutKeysAt ρ t v)
    (h_in_sum : ∀ (ownsSnap : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      (∀ ℓ ∈ erasedShrBorrowLoansList info.sig.inputs argVals, L₀ ℓ ≠ ℓ_p) →
      (info.outlivesDagOrder.map fun ρ => absEntriesShrFracSum ownsSnap L₀ (matchAbs.A_in ρ) (fs_in ρ) ℓ_p).sum =
        callArgListShrFracSum ownsSnap L₀ F_args 0 argVals ℓ_p)
    (res : if info.sig.hasNonStaticMutSignature then
        sc.ctx.carrier info.sig.output × BackClosureTuple Eff krate fd sc.ctx.tyCarriers sc.ctx.constVals sc.ctx.dicts info sc.ctx.adtMap
      else sc.ctx.carrier info.sig.output)
    (a_ret : sc.ctx.carrier info.sig.output)
    (ha_ret_eq : a_ret = if hmut : info.sig.hasNonStaticMutSignature then (cast (by simp [hmut]) res).1 else cast (by simp [hmut]) res)
    (usedPhys₀ usedPhys' : List LLBC.Loan)
    (hused₀_sub : (∀ ℓ ∈ Ω_args.allLoans, ℓ ∈ usedPhys₀ ∧ wc₁.L ℓ ∈ usedPhys₀) ∧
      (∀ e ∈ wit₀.ledger.entries, e.ℓ_phys ∈ usedPhys₀) ∧
      (∀ e ∈ wit₀.absLedger.entries, e.ℓ_phys ∈ usedPhys₀))
    (wc₂ : CharonStateWitCore sc γt Ω_args (env₁_mint.withVals (bindProjOutput sc.ctx matchAbs.mainPairs matchAbs.A_out info.sig.output v_ret a_ret)))
    (pending : List (PendingRetAbsShr T GF Eff pc wc₂.L wc₂.S γt))
    (hret_mut_eq : ∀ ρ, ∀ b ∈ retCur.mutBinds ρ, ∀ τ_in : SymTy, τ_in.hasBorrows = false →
      b.innerTy.eraseSlotTy = τ_in.eraseSlotTy → b.innerTy.eqUpToRegions τ_in = true)
    (hret_avoid : ∀ ρ, ∀ b ∈ retCur.mutBinds ρ,
      b.loan ∉ (Ω_preArgs.allLoans.map wit₀.L ++ Ω_args.allLoans.map wc₁.L ++ usedPhys₀) ∨
      ∃ ρ' b_in, b_in ∈ binds.mutBinds ρ' ∧ b.loan = b_in.loan ∧ b.innerTy.eraseSlotTy = b_in.innerTy.eraseSlotTy)
    (hret_mut_inj : ∀ ρ₁ ρ₂ b₁ b₂, b₁ ∈ retCur.mutBinds ρ₁ → b₂ ∈ retCur.mutBinds ρ₂ → b₁.loan = b₂.loan →
      b₁.innerTy.eraseSlotTy = b₂.innerTy.eraseSlotTy)
    (h6_mut : ∀ ρ, List.Forall₂ (CallRetMutMatch sc.env wc₂.L) ((matchAbs.A_out ρ).flatMap absInKeysOfEntry) (retCur.mutBinds ρ))
    (h6_rest : ∀ ρ, retCur.nestedMutBinds ρ = [] ∧ retCur.compoundShrBinds ρ = [] ∧
      retCur.projMutBinds ρ = [] ∧ retCur.nestedProjMutBinds ρ = [])
    (h6_keys : ∀ ρ, ((matchAbs.A_out ρ).flatMap absInKeysOfEntry).map Prod.fst = callDirectMutKeysAt ρ info.sig.output v_ret)
    (h6_out_shape : ∀ ρ e, e ∈ matchAbs.A_out ρ →
      (∃ ℓ ty, e = .loanMut ℓ ty ∧ ty.hasBorrows = false) ∨ (∃ ℓ σ τ_s, e = .loanShr ℓ (.sym σ τ_s)))
    (h6_used : ∀ x ∈ usedPhys₀, x ∈ usedPhys')
    (h6_wc : wc₂.Γ_symB = wc₁_m.Γ_symB ∧ wc₂.Γ_symB_free = wc₁_m.Γ_symB_free ∧
      wc₂.F_loc = wc₁_m.F_loc ∧ wc₂.F_anon = wc₁_m.F_anon ∧
      wc₂.F_abs = wc₁_m.F_abs ∧ wc₂.F_abs_free = wc₁_m.F_abs_free ∧
      wc₂.complSyms = wc₁_m.complSyms ∧ wc₂.U = wc₁_m.U ∧
      wc₂.slotRes = wc₁_m.slotRes ∧ wc₂.ectx = wc₁_m.ectx ∧ wc₂.edges = wc₁_m.edges ∧
      wc₂.shrReqs = wc₁_m.shrReqs ∧ wc₂.ledSnaps = wc₁_m.ledSnaps ∧ wc₂.extShrRetired = wc₁_m.extShrRetired ∧
      wc₂.localShrSide = wc₁_m.localShrSide ∧ wc₂.absShrSide = wc₁_m.absShrSide ∧
      (wc₂.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
        wc₁_m.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn))) ∧
      (wc₂.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
        wc₁_m.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot))) ∧
      (∀ ℓ, wc₂.callShrBag.cancelledFracSym ℓ = wc₁_m.callShrBag.cancelledFracSym ℓ) ∧
      wc₂.callShrBag.addrPins = wc₁_m.callShrBag.addrPins)
    (h6_L_fr : ∀ ℓ, v_ret.containsLoan ℓ = false → (∀ ρ e, e ∈ matchAbs.A_out ρ → e.containsLoan ℓ = false) → wc₂.L ℓ = wc₁_m.L ℓ)
    (h6_Γ_fr : ∀ σ, v_ret.containsSym σ = false → (∀ ρ e, e ∈ matchAbs.A_out ρ → e.containsSym σ = false) → wc₂.Γ.get? σ = wc₁_m.Γ.get? σ)
    (h6_S_fr : ∀ ℓp ∈ usedPhys₀, wc₂.S.get? ℓp = wc₁_m.S.get? ℓp)
    (h6_p_mem : ∀ x ∈ pending, ∃ sn, .loanShr x.ℓ_root sn ∈ matchAbs.A_out x.ρ)
    (h6_p_cov : ∀ ρ ℓ sn, .loanShr ℓ sn ∈ matchAbs.A_out ρ → ∃ x ∈ pending, x.ρ = ρ ∧ x.ℓ_root = ℓ)
    (h6_p_ndr : (pending.map (·.ℓ_root)).Nodup)
    (h6_p_fr : ∀ x ∈ pending, x.ℓ_phys ∉ usedPhys₀ ∧ ∀ eg ∈ sc.sglob.entries, x.ℓ_phys ≠ eg.staticLoan)
    (h6_S_pin : ∀ ρ ℓ sn, .loanShr ℓ sn ∈ matchAbs.A_out ρ → wc₂.L ℓ ∈ usedPhys' ∧
      ∃ pin, wc₂.S.get? (wc₂.L ℓ) = some pin ∧ pin.ownsSnap = true ∧ pin.isScaledHi = true)
    (h6_A_sym : ∀ ρ ℓ σ τ', .loanShr ℓ (.sym σ τ') ∈ matchAbs.A_out ρ →
      ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? τ' = some H)
        (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier τ'),
        wc₂.Γ.Binds σ H a_hi ∧ (bindProjOutput sc.ctx matchAbs.mainPairs matchAbs.A_out info.sig.output v_ret a_ret env₁_mint.vals) σ τ' = some a_l1 ∧
        wc₂.vals_symB σ τ' = some a_l1 ∧ sc.bridge.rel τ' H hres a_l1 a_hi ∧
        ∀ τ₀, wc₂.vals_symB σ τ₀ = (bindProjOutput sc.ctx matchAbs.mainPairs matchAbs.A_out info.sig.output v_ret a_ret env₁_mint.vals) σ τ₀)
    (hns_A_out : ∀ ρ e, e ∈ matchAbs.A_out ρ → ∀ ℓ, e.containsLoan ℓ = true → Ω_args.LoanFresh ℓ ∧ ∀ eg ∈ sc.sglob.entries, ℓ ≠ eg.staticLoan)
    (h_out_sym_fresh : ∀ ρ e, e ∈ matchAbs.A_out ρ → ∀ σ, e.containsSym σ = true → Ω_args.SymFresh σ)
    (hU_pre : ∀ ℓp, (wit₀.U ℓp).isSome = true → ∃ ℓ₀ ∈ Ω_preArgs.allLoans, wit₀.L ℓ₀ = ℓp)
    (hA_match : ∀ ρ ℓ sn, .loanShr ℓ sn ∈ matchAbs.A_out ρ →
      (matchAbs.mainEntries ρ).findSome? (fun | .loanShr ℓ' s => if ℓ' == ℓ then some s else none | _ => none) = some sn)
    (TermPost : TerminationInfo → IProp GF) :
    let env_call : SymExecEnv sc.ctx :=
      if hmut : info.sig.hasNonStaticMutSignature then
        let resPair := cast (by simp [hmut]) res
        let env₁' := env₁_mint.withVals (bindProjOutput sc.ctx matchAbs.mainPairs matchAbs.A_out info.sig.output v_ret resPair.1)
        registerCallBacks sc.ctx info matchAbs.mainPairs matchAbs.pipePairs
          matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out resPair.2 env₁' (some argVals) (some v_ret)
      else
        let a_ret' := cast (by simp [hmut]) res
        env₁_mint.withVals (bindProjOutput sc.ctx matchAbs.mainPairs matchAbs.A_out info.sig.output v_ret a_ret')
    CharonStateCoreBody (sc := sc) γt γf fr₀ Ω_args (env₁_mint.withVals (bindProjOutput sc.ctx matchAbs.mainPairs matchAbs.A_out info.sig.output v_ret a_ret)) wc₂ -∗
    (if hmut : info.sig.hasNonStaticMutSignature then
      BackTupleSpec sc.env sc.ctx sc.bridge OpaqueBorrowAdtSpec.empty sc.MSpecs TermPost
        binds retCur wirePreds γt (cast (by simp [hmut]) res).2
     else emp) -∗
    ShrReturnWands OpaqueBorrowAdtSpec.empty binds retCur γt -∗
    PendingRetAbsShrToks pending -∗
    wit₀.ledger.inv -∗ wit₀.absLedger.inv -∗
    ([∗list] ρ ∈ info.outlivesDagOrder, ⌜ρ ≠ .erased⌝ -∗
      ([∗list] x ∈ pending.filter (·.ρ == ρ), x.pin.tokOf γt 1 x.ℓ_phys) -∗
      ([∗list] b ∈ retCur.shrBinds ρ, (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u)) -∗
    □ (∀ ρ : RegionVar, [∗list] b ∈ retCur.mutBinds ρ, (b.loan ↦addr b.place) ∗ PlaceInboundsFor b.H_in b.place) -∗
    ([∗list] ρ ∈ info.outlivesDagOrder, ⌜ρ ≠ .erased⌝ -∗
      (([∗list] b ∈ binds.shrBinds ρ,
          (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u) -∗
        InterpAbsEntriesF sc.env wc₁.L wc₁.Γ wc₁.Γ_symB wc₁.S γt (matchAbs.A_in ρ) (fs_in ρ))) -∗
    ([∗list] ρ ∈ info.outlivesDagOrder,
      ∀ (m_out : SlotValMap sc.ctx) (a_slots : List (Σ t : SymTy, sc.ctx.carrier t))
        (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)),
      ⌜ρ ≠ .erased ∧ CallArgsSlotMatchesMap sc.ctx m_out ((matchAbs.A_in ρ).flatMap absOutKeysOfEntry) a_slots⌝ -∗
      OwnMutBindSlotsExact sc.env sc.ctx sc.bridge γt (binds.mutBinds ρ) a_slots
        shrPool (fun _ _ _ _ => iprop(emp)) OpaqueBorrowAdtSpec.empty -∗
      WireSlotBag sc.env sc.ctx sc.bridge wc₁.L γt wc₁.slotRes wc₁.U ((matchAbs.A_in ρ).flatMap absOutKeysOfEntry) m_out) -∗
    ∃ (wc_mid : CharonStateWitCore sc γt Ω_mid env_call)
      (ledger_mid : LocalShrLoanLedger T GF Eff pc sc.env wc_mid.L wc_mid.Γ wc_mid.Γ_symB wc_mid.S
        γt Ω_mid wc_mid.F_loc wc_mid.F_anon wc_mid.F_abs wc_mid.complSyms)
      (absLedger_mid : AbsShrLoanLedger T GF Eff pc sc.env wc_mid.L wc_mid.Γ_symB wc_mid.S
        γt Ω_mid wc_mid.F_loc wc_mid.F_anon wc_mid.F_abs wc_mid.shrReqs wc_mid.complSyms
        wc_mid.callShrBag.cancelledFracSym),
      ⌜wc_mid.L = wc₂.L ∧ wc_mid.Γ = wc₂.Γ ∧ wc_mid.Γ_symB = wc₂.Γ_symB ∧ wc_mid.S = wc₂.S ∧
       wc_mid.ledSnaps = wc₂.ledSnaps ∧ ledger_mid.entries.map (·.snap) = wc_mid.ledSnaps ∧
       (∀ e ∈ ledger_mid.entries, e.q_ret.isSome = true) ∧
       wc_mid.localShrSide.Covers ledger_mid (some wc_mid.callShrBag.addrPins) ∧
       wc_mid.absShrSide.Covers (absLedger_mid.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
         (some wc_mid.callShrBag.addrPins) ∧
       (∀ x ∈ pending, ∃ e ∈ absLedger_mid.entries, e.ℓ_root = x.ℓ_root ∧ e.q_ret = some 1)⌝ ∗
      CharonStateCoreBody (sc := sc) γt γf fr₀ Ω_mid env_call wc_mid ∗
      ledger_mid.inv ∗ absLedger_mid.inv := by
  intro env_call
  let env₁_mid := env₁_mint.withVals (bindProjOutput sc.ctx matchAbs.mainPairs matchAbs.A_out info.sig.output v_ret a_ret)
  let A_of_ρ : RegionVar → RegionAbs := fun ρ =>
    { id := (lookupDagAbsId? matchAbs.mainPairs ρ).getD 0
      regions := [ρ]
      parents := (outlivesChildrenFor info.sig ρ).filterMap (lookupDagAbsId? matchAbs.mainPairs)
      entries := matchAbs.mainEntries ρ
      canEnd := true }
  let As_call := buildDagAbsList info matchAbs.mainPairs matchAbs.pipePairs matchAbs.pipeEntries matchAbs.mainEntries true
  have hAs_eq : As_call = info.outlivesDagOrder.map A_of_ρ :=
    buildDagAbsList_flat_eq info matchAbs.mainPairs matchAbs.pipePairs matchAbs.pipeEntries matchAbs.mainEntries true hni
  have hmain_eq : ∀ ρ, matchAbs.mainEntries ρ = matchAbs.A_in ρ ++ matchAbs.A_out ρ := fun ρ =>
    (matchAbs.hmain_ent ρ).trans (call_dagAppendDedupLoanShr_eq_append (matchAbs.A_in ρ) (matchAbs.A_out ρ)
      fun ℓ sn hm => (h_in_props ρ (.loanShr ℓ sn) hm).2.2.1 ℓ sn rfl)
  let fs_in_parked : RegionVar → List AbsEntryFrac := fun ρ => ((matchAbs.A_in ρ).zip (fs_in ρ)).map callFlatParkFrac
  let fs_out : RegionVar → List AbsEntryFrac := fun ρ => List.replicate (matchAbs.A_out ρ).length .none
  let fs_in_out : RegionVar → List AbsEntryFrac := fun ρ => fs_in ρ ++ fs_out ρ
  let fs_in_out_free : RegionVar → List AbsEntryFrac := fun ρ => fs_in_parked ρ ++ fs_out ρ
  let F_abs' : AbsId → List AbsEntryFrac := fun aid =>
    match info.outlivesDagOrder.find? (fun ρ => (lookupDagAbsId? matchAbs.mainPairs ρ).getD 0 == aid) with
    | some ρ => fs_in_out ρ | none => wc₂.F_abs aid
  let F_abs_free' : AbsId → List AbsEntryFrac := fun aid =>
    match info.outlivesDagOrder.find? (fun ρ => (lookupDagAbsId? matchAbs.mainPairs ρ).getD 0 == aid) with
    | some ρ => fs_in_out_free ρ | none => wc₂.F_abs_free aid
  have hmain_some : ∀ ρ ∈ info.outlivesDagOrder, (lookupDagAbsId? matchAbs.mainPairs ρ).isSome = true :=
    fun ρ hρ => call_lookupDagAbsId?_some_of_mem_map_fst (matchAbs.hmain_keys ▸ hρ)
  have hm_id_nd : (matchAbs.mainPairs.map Prod.snd).Nodup := (List.nodup_append.mp matchAbs.hall_nd).1
  have hmain_inj : ∀ ρ₁ ∈ info.outlivesDagOrder, ∀ ρ₂ ∈ info.outlivesDagOrder,
      (lookupDagAbsId? matchAbs.mainPairs ρ₁).getD 0 = (lookupDagAbsId? matchAbs.mainPairs ρ₂).getD 0 → ρ₁ = ρ₂ :=
    fun ρ₁ h1 ρ₂ h2 he => call_lookupDagAbsId?_inj_of_nodup hm_id_nd (hmain_some ρ₁ h1) (hmain_some ρ₂ h2) he
  have hfind_ρ : ∀ ρ ∈ info.outlivesDagOrder,
      info.outlivesDagOrder.find? (fun r => (lookupDagAbsId? matchAbs.mainPairs r).getD 0 == (A_of_ρ ρ).id) = some ρ := by
    intro ρ hρ
    cases hf : info.outlivesDagOrder.find? (fun r => (lookupDagAbsId? matchAbs.mainPairs r).getD 0 == (A_of_ρ ρ).id) with
    | none => exfalso; have := List.find?_eq_none.mp hf ρ hρ; simp [A_of_ρ] at this
    | some r₀ =>
      have hrm := List.mem_of_find?_eq_some hf
      have hpred := beq_iff_eq.mp (List.find?_some hf)
      rw [hmain_inj r₀ hrm ρ hρ hpred]
  have hnd_id : (As_call.map RegionAbs.id).Nodup :=
    buildDagAbsList_ids_nodup hregs_nd hmain_some (fun _ h => by rw [hni] at h; cases h) matchAbs.hall_nd
  have hfr : ∀ A ∈ As_call, Ω_args.AbsIdFresh A.id := matchAbs.habs_fresh
  have hfind_none_old : ∀ aid, (∀ ρ ∈ info.outlivesDagOrder, (A_of_ρ ρ).id ≠ aid) →
      info.outlivesDagOrder.find? (fun r => (lookupDagAbsId? matchAbs.mainPairs r).getD 0 == aid) = none :=
    fun aid hne => List.find?_eq_none.mpr fun r hr => by simpa [A_of_ρ, beq_iff_eq] using hne r hr
  have hF_old : ∀ B ∈ Ω_args.abs, F_abs' B.id = wc₂.F_abs B.id := fun B hB => by
    dsimp only [F_abs']
    rw [hfind_none_old B.id fun ρ hρ heq => hfr (A_of_ρ ρ) (hAs_eq ▸ List.mem_map_of_mem hρ) ⟨B, hB, heq.symm⟩]
  have hF_free_old : ∀ B ∈ Ω_args.abs, F_abs_free' B.id = wc₂.F_abs_free B.id := fun B hB => by
    dsimp only [F_abs_free']
    rw [hfind_none_old B.id fun ρ hρ heq => hfr (A_of_ρ ρ) (hAs_eq ▸ List.mem_map_of_mem hρ) ⟨B, hB, heq.symm⟩]
  have hL_all : ∀ ℓ ∈ Ω_args.allLoans, wc₂.L ℓ = wc₁.L ℓ := fun ℓ hℓ => by
    refine (h6_L_fr ℓ ?_ ?_).trans (congrFun h_wc1m_eq.1 ℓ)
    · exact Bool.eq_false_iff.mpr fun h => matchAbs.hret_loans ℓ h ((mem_allLoans_iff_containsLoan Ω_args ℓ).mp hℓ)
    · exact fun ρ e he => Bool.eq_false_iff.mpr fun h => (hns_A_out ρ e he ℓ h).1 ((mem_allLoans_iff_containsLoan Ω_args ℓ).mp hℓ)
  have hS_all : ∀ ℓ ∈ Ω_args.allLoans, wc₂.S.get? (wc₂.L ℓ) = wc₁.S.get? (wc₁.L ℓ) ∧ wc₂.S.get? ℓ = wc₁.S.get? ℓ := fun ℓ hℓ => by
    have ⟨h1, h2⟩ := hused₀_sub.1 ℓ hℓ
    rw [hL_all ℓ hℓ]; exact ⟨(h6_S_fr _ h2).trans (by rw [h_wc1m_eq.2.2.2.2.1]), (h6_S_fr ℓ h1).trans (by rw [h_wc1m_eq.2.2.2.2.1])⟩
  have hL_in_entry : ∀ ρ e, e ∈ matchAbs.A_in ρ → ∀ ℓ, e.containsLoan ℓ = true → ℓ ∈ Ω_args.allLoans := fun ρ e he ℓ hl =>
    call_mem_allLoans_of_callArg hflatIn hwf_args hargs_noLoans matchAbs.hargs_abs
      (fun r e' he' ℓ' vb h => let ⟨τb, h1, _, h3, _⟩ := (h_in_props r e' he').2.2.2.2.2 ℓ' vb h; ⟨τb, h1, h3⟩) he
      (by rcases call_callArgsToAbsList_flat_entries hflatIn matchAbs.hargs_abs ρ e he with h1 | h2
          · exact Or.inl h1
          · exact Or.inr h2) hl
  have hS_in_entry : ∀ ρ e, e ∈ matchAbs.A_in ρ → ∀ ℓ, e.containsLoan ℓ = true →
      wc₁.L ℓ = wc₂.L ℓ ∧ wc₁.S.get? (wc₁.L ℓ) = wc₂.S.get? (wc₂.L ℓ) := fun ρ e he ℓ hl =>
    have hm := hL_in_entry ρ e he ℓ hl
    ⟨(hL_all ℓ hm).symm, (hS_all ℓ hm).1.symm⟩
  have hA_ent_props : ∀ A ∈ As_call, ∀ e ∈ A.entries,
      (∃ ℓ τ, e = .borrowShr ℓ τ) ∨ (∃ ℓ τ, e = .borrowMut ℓ (.ignored τ) ∧ τ.hasBorrows = false) ∨
      (∃ ℓ τ, e = .loanMut ℓ τ ∧ τ.hasBorrows = false) ∨ (∃ ℓ σ τ, e = .loanShr ℓ (.sym σ τ)) := by
    intro A hA e he
    rw [hAs_eq, List.mem_map] at hA; rcases hA with ⟨ρ, _, rfl⟩
    dsimp only [A_of_ρ] at he; rw [hmain_eq ρ, List.mem_append] at he
    rcases he with he | he
    · rcases call_callArgsToAbsList_flat_entries hflatIn matchAbs.hargs_abs ρ e he with ⟨ℓ, τ, rfl⟩ | ⟨ℓ, τ, rfl⟩
      · exact Or.inl ⟨ℓ, τ, rfl⟩
      · obtain ⟨τ', heq, hnb, _⟩ := (h_in_props ρ (.borrowMut ℓ (.ignored τ)) he).2.2.2.2.2 ℓ (.ignored τ) rfl
        injection heq with hte; subst hte; exact Or.inr (Or.inl ⟨ℓ, τ, rfl, hnb⟩)
    · rcases h6_out_shape ρ e he with ⟨ℓ, τ, rfl, hnb⟩ | ⟨ℓ, σ, τ, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨ℓ, τ, rfl, hnb⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨ℓ, σ, τ, rfl⟩))
  have hno_ext_par : ∀ A ∈ As_call, ∀ p ∈ A.parents, ∃ B ∈ As_call, B.id = p :=
    (buildDagAbsList_parents_ranked hdag_sig hord_sig
      (fun ρ hρ => hmain_some ρ (hord_sig ▸ outlivesDagOrder_complete_of_isDag hdag_sig ρ hρ))
      (fun _ h => by rw [hni] at h; cases h) matchAbs.hall_nd).1
  have hpar_old_exist : ∀ B ∈ Ω_args.abs, ∀ p ∈ B.parents, ∃ P ∈ Ω_args.abs, P.id = p := fun B hB p hp => by
    have ht := hwf_args.parentsWF.targets_exist B (by simpa [pushPendingAnons_abs] using hB) p hp
    rcases ht with ⟨P, hP, rfl⟩; exact ⟨P, by simpa [pushPendingAnons_abs] using hP, rfl⟩
  have hno_old_par : ∀ C ∈ Ω_args.abs, ∀ A ∈ As_call, A.id ∉ C.parents := fun C hC A hA hm => by
    obtain ⟨P, hP, hPid⟩ := hpar_old_exist C hC A.id hm
    exact hfr A hA ⟨P, hP, hPid.symm⟩
  have h_env_call_io : env_call.innerOrigin = env₁_mint.innerOrigin ∧ env_call.usedOrigins = env₁_mint.usedOrigins := by
    dsimp only [env_call]; split
    · rw [SymExecEnv.registerCallBacks, SymExecEnv.registerCallBacksAux_innerOrigin,
        SymExecEnv.registerCallBacksAux_usedOrigins]; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have h_env_call_vals : env_call.vals = env₁_mid.vals := by
    dsimp only [env_call, env₁_mid]; split
    · rw [SymExecEnv.registerCallBacks, SymExecEnv.registerCallBacksAux_vals]; rw [← ha_ret_eq]
    · rw [← ha_ret_eq]
  have h_env_call_backs_old : ∀ B ∈ Ω_args.abs, env_call.backs B.id = env₁_mid.backs B.id := fun B hB => by
    dsimp only [env_call]; split
    · refine call_registerCallBacksAux_backs_other info matchAbs.mainPairs matchAbs.pipePairs
        matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out argVals v_ret hni info.outlivesDagOrder _ _ B.id ?_
      intro ρ hρ heq
      exact hfr (A_of_ρ ρ) (hAs_eq ▸ List.mem_map_of_mem hρ) ⟨B, hB, heq.symm⟩
    · rfl
  let slotRes' : SlotResMap sc.ctx GF := fun k =>
    match k with | .loan ℓ => if ℓ ∈ Ω_args.allLoans then wc₂.slotRes k else fun _ _ => iprop(emp) | _ => wc₂.slotRes k
  let ectx' := call_ectxPushFlat wc₂.ectx As_call
  iintro Hbody Hback HshrW Htoks_p Hled0 Habs0 HshrRet #HmutRet HshrIn HmutIn
  unfold CharonStateCoreBody InterpAbsDag InterpAbsShrDagEager
  icases Hbody with ⟨%hcoh₂, %hinj₂, %⟨hwire₂, hpin₂, huns₂, hsbLeaf₂, hsymBf₂, hfAbsFree₂⟩,
    #Hsglob, Hloc, Han, Hpoly, HanM, #Hbdp, ⟨%hdag₂, Hdag₂⟩, ⟨%⟨hshr₂_nd, hshr₂_mem, hshr₂_fr⟩, HshrDag₂⟩,
    Hbag₂, Hstat₂, Hdyn₂, Hcomp₂, #Hlb₂, Hret₂⟩
  have hhex_nil : ∀ aid, Ω_args.AbsIdFresh aid → edgesExtraIn wc₂.edges aid = [] ∧ edgesExtraOut wc₂.edges aid = [] := fun aid haid => by
    refine ⟨?_, ?_⟩
    · rw [edgesExtraIn, List.map_eq_nil_iff, List.filter_eq_nil_iff]; intro e he hc
      have hc' : e.consId = aid := by simpa using hc
      obtain ⟨_, _, ⟨C, hC, hCid, _⟩⟩ := hdag₂.2.1 e he
      exact haid ⟨C, hC, hCid.trans hc'⟩
    · rw [edgesExtraOut, List.map_eq_nil_iff, List.filter_eq_nil_iff]; intro e he hc
      have hp' : e.prodId = aid := by simpa using hc
      obtain ⟨_, ⟨P, hP, hPid⟩, _⟩ := hdag₂.2.1 e he
      exact haid ⟨P, hP, hPid.trans hp'⟩
  have hne_ord : ∀ ρ ∈ info.outlivesDagOrder, ρ ≠ .erased := fun ρ hρ he =>
    SymFunSig.activeRegions_no_erased info.sig (he ▸ hord_sig ▸ outlivesDagOrder_subset_activeRegions info.sig ρ hρ)
  ihave ⟨HshrW_ord, _⟩ := (call_bigSepL_split_nodup (Φ := fun ρ =>
    iprop(NaPool γt (↑unsyncN) -∗
      (([∗list] b_ret ∈ retCur.shrBinds ρ,
          (b_ret.loan ↦addr b_ret.place) ∗ b_ret.H_in.shrHiPlace γt b_ret.q b_ret.place b_ret.a_hi b_ret.w b_ret.u) ∗
        ([∗list] b_ret ∈ retCur.compoundShrBinds ρ, compoundShrPlaceBindRes pc b_ret)) -∗
      |={⊤}=> NaPool γt (↑unsyncN) ∗
        (([∗list] b_in ∈ binds.shrBinds ρ,
            (b_in.loan ↦addr b_in.place) ∗ b_in.H_in.shrHiPlace γt b_in.q b_in.place b_in.a_hi b_in.w b_in.u) ∗
          ([∗list] b_in ∈ binds.compoundShrBinds ρ, compoundShrPlaceBindRes pc b_in) ∗
          OwnOpaqueShrAdtInputs sc.ctx OpaqueBorrowAdtSpec.empty binds γt ρ))) hregs_nd
    (fun ρ hρ => by rw [hord_sig] at hρ; exact outlivesDagOrder_subset_activeRegions info.sig ρ hρ)) $$ HshrW
  ihave Hshr_c1 := call_bigSepL_zip_combine _ _ (fun ρ =>
    iprop(⌜ρ ≠ .erased⌝ -∗
      (NaPool γt (↑unsyncN) -∗
        (([∗list] b_ret ∈ retCur.shrBinds ρ,
            (b_ret.loan ↦addr b_ret.place) ∗ b_ret.H_in.shrHiPlace γt b_ret.q b_ret.place b_ret.a_hi b_ret.w b_ret.u) ∗
          ([∗list] b_ret ∈ retCur.compoundShrBinds ρ, compoundShrPlaceBindRes pc b_ret)) -∗
        |={⊤}=> NaPool γt (↑unsyncN) ∗
          (([∗list] b_in ∈ binds.shrBinds ρ,
              (b_in.loan ↦addr b_in.place) ∗ b_in.H_in.shrHiPlace γt b_in.q b_in.place b_in.a_hi b_in.w b_in.u) ∗
            ([∗list] b_in ∈ binds.compoundShrBinds ρ, compoundShrPlaceBindRes pc b_in) ∗
            OwnOpaqueShrAdtInputs sc.ctx OpaqueBorrowAdtSpec.empty binds γt ρ)) ∗
      (([∗list] x ∈ pending.filter (·.ρ == ρ), x.pin.tokOf γt 1 x.ℓ_phys) -∗
        ([∗list] b ∈ retCur.shrBinds ρ, (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u))))
    (fun ρ => by iintro Hw Hr %hne; iframe Hw; iapply Hr; ipureintro; exact hne)
    info.outlivesDagOrder $$ HshrW_ord HshrRet
  let wandHeld : RegionVar → IProp GF := fun ρ =>
    iprop(⌜ρ ≠ .erased⌝ -∗
      (NaPool γt (↑unsyncN) -∗
        (([∗list] b_ret ∈ retCur.shrBinds ρ,
            (b_ret.loan ↦addr b_ret.place) ∗ b_ret.H_in.shrHiPlace γt b_ret.q b_ret.place b_ret.a_hi b_ret.w b_ret.u) ∗
          ([∗list] b_ret ∈ retCur.compoundShrBinds ρ, compoundShrPlaceBindRes pc b_ret)) -∗
        |={⊤}=> NaPool γt (↑unsyncN) ∗
          (([∗list] b_in ∈ binds.shrBinds ρ,
              (b_in.loan ↦addr b_in.place) ∗ b_in.H_in.shrHiPlace γt b_in.q b_in.place b_in.a_hi b_in.w b_in.u) ∗
            ([∗list] b_in ∈ binds.compoundShrBinds ρ, compoundShrPlaceBindRes pc b_in) ∗
            OwnOpaqueShrAdtInputs sc.ctx OpaqueBorrowAdtSpec.empty binds γt ρ)) ∗
      (([∗list] x ∈ pending.filter (·.ρ == ρ), x.pin.tokOf γt 1 x.ℓ_phys) -∗
        ([∗list] b ∈ retCur.shrBinds ρ, (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u)) ∗
      (([∗list] b ∈ binds.shrBinds ρ,
          (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u) -∗
        InterpAbsEntriesF sc.env wc₁.L wc₁.Γ wc₁.Γ_symB wc₁.S γt (matchAbs.A_in ρ) (fs_in ρ)))
  ihave Hshr_c2 := call_bigSepL_zip_combine _ _ wandHeld
    (fun ρ => by
      iintro H1 H2 %hne
      icases (H1 $$ %hne) with ⟨Hw, Hr⟩
      ihave Hi := H2 $$ %hne
      iframe Hw Hr Hi)
    info.outlivesDagOrder $$ Hshr_c1 HshrIn
  let mkWand : (ρ : RegionVar) → ρ ∈ info.outlivesDagOrder → CallShrRegionWand T GF Eff pc wc₂.S wc₂.L γt := fun ρ hρ =>
    let parked := callFlatParkedIn (A_of_ρ ρ).id 0 ((matchAbs.A_in ρ).zip (fs_in ρ))
    mkCallShrRegionWand (A_of_ρ ρ).id ((pending.filter (·.ρ == ρ)).map fun x => (x.ℓ_root, (1 : Qp)))
      parked (wandHeld ρ) (by
        have hne := hne_ord ρ hρ
        iintro Hheld Hpool HretToks
        icases (Hheld $$ %hne) with ⟨Hw, Hr, Hi⟩
        have hx_mem : ∀ x ∈ pending.filter (·.ρ == ρ), wc₂.L x.ℓ_root = x.ℓ_phys ∧ wc₂.S.get? x.ℓ_phys = some x.pin :=
          fun x _ => ⟨x.hL, x.hS⟩
        ihave Htoks_ret := call_interpAbsLoanShrIn_pending hx_mem $$ HretToks
        ihave Hbs_ret := Hr $$ Htoks_ret
        have Hcomp_emp : ⊢@{IProp GF} [∗list] b_ret ∈ retCur.compoundShrBinds ρ, compoundShrPlaceBindRes pc b_ret := by
          rw [(h6_rest ρ).2.1]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
        imod Hw $$ Hpool [Hbs_ret Hcomp_emp] with ⟨Hpool', ⟨Hbs_in, _⟩⟩
        · iframe Hbs_ret; iexact Hcomp_emp
        imodintro; isplitl [Hpool']; · iexact Hpool'
        ihave Hfin1 := Hi $$ Hbs_in
        ihave Hfin2 := call_interpAbsEntriesF_congr_LS sc.env wc₁.Γ_symB γt (matchAbs.A_in ρ) (fs_in ρ)
          (call_callArgsToAbsList_flat_entries hflatIn matchAbs.hargs_abs ρ)
          (fun e he ℓ hl => by rw [h6_wc.1, h_wc1m_eq.2.2.1]; exact hS_in_entry ρ e he ℓ hl) $$ Hfin1
        iapply (callFlat_interpAbsEntriesF_to_loanShrIn sc.env wc₂.L wc₂.Γ wc₂.Γ_symB wc₂.S γt (A_of_ρ ρ).id 0
          (matchAbs.A_in ρ) (fs_in ρ) (call_callArgsToAbsList_flat_entries hflatIn matchAbs.hargs_abs ρ)
          (fun p hp ℓ ty hpe => ((h_in_zip ρ p.1 p.2 (by rcases p with ⟨e, f⟩; exact hp)).1 ℓ ty hpe)))
        iexact Hfin2)
  let newWands : List (CallShrRegionWand T GF Eff pc wc₂.S wc₂.L γt) :=
    info.outlivesDagOrder.attach.map fun p => mkWand p.1 p.2
  ihave HnewW : [∗list] w ∈ newWands, w.inv $$ [Hshr_c2]
  · dsimp only [newWands]
    have h : ∀ (regs : List RegionVar) (hr : ∀ ρ ∈ regs, ρ ∈ info.outlivesDagOrder),
        ([∗list] ρ ∈ regs, wandHeld ρ) ⊢@{IProp GF}
        ([∗list] w ∈ regs.attach.map (fun p => mkWand p.1 (hr p.1 p.2)), w.inv) := by
      intro regs; induction regs with
      | nil => intro _; iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      | cons ρ rs ih =>
        intro hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
        refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
        refine BI.sep_mono (mkCallShrRegionWand_inv ..) ?_
        simpa [List.map_map, Function.comp_def] using ih (fun z hz => hr z (.tail _ hz))
    iapply (h info.outlivesDagOrder (fun _ hx => hx)); iexact Hshr_c2
  have h_out_emp_entries : ∀ ρ,
      ⊢@{IProp GF} InterpAbsEntriesF sc.env wc₂.L wc₂.Γ wc₂.Γ_symB_free wc₂.S γt (matchAbs.A_out ρ) (fs_out ρ) := fun ρ =>
    InterpAbsEntriesF_emp_of_forall sc.env wc₂.L wc₂.Γ wc₂.Γ_symB_free wc₂.S γt (matchAbs.A_out ρ) fun e he => by
      rcases h6_out_shape ρ e he with ⟨ℓ, ty, rfl, _⟩ | ⟨ℓ, σ, τ_s, rfl⟩
      · exact ⟨rfl, fun _ _ h => by cases h, fun _ _ h => by cases h, fun _ _ h => by cases h, fun _ _ h => by cases h⟩
      · obtain ⟨_, pin, hpin, hos, _⟩ := h6_S_pin ρ ℓ (.sym σ τ_s) he
        exact ⟨by unfold InterpAbsEntry; rw [hpin]; simp [hos], fun _ _ h => by cases h,
          fun _ _ h => by cases h, fun _ _ h => by cases h, fun ℓ' sn' h => by cases h; exact ⟨pin, hpin, hos⟩⟩
  have hA_borrowShr_pin : ∀ A ∈ As_call, ∀ ℓ ty, .borrowShr ℓ ty ∈ A.entries → (wc₂.S.get? (wc₂.L ℓ)).isSome = true := by
    intro A hA ℓ ty he
    rw [hAs_eq, List.mem_map] at hA; rcases hA with ⟨ρ, _, rfl⟩
    dsimp only [A_of_ρ] at he; rw [hmain_eq ρ, List.mem_append] at he
    rcases he with he | he
    · have hp1 := (h_in_props ρ (.borrowShr ℓ ty) he).2.2.2.2.1 ℓ ty rfl
      rw [(hS_in_entry ρ (.borrowShr ℓ ty) he ℓ (by simp [AbsProjEntry.containsLoan])).2] at hp1
      exact hp1
    · exfalso; rcases h6_out_shape ρ _ he with ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h
  have hA_shr_pin : ∀ A ∈ As_call, ∀ ℓ sn, .loanShr ℓ sn ∈ A.entries → (wc₂.S.get? (wc₂.L ℓ)).isSome = true := by
    intro A hA ℓ sn hsn
    rw [hAs_eq, List.mem_map] at hA; rcases hA with ⟨ρ, _, rfl⟩
    dsimp only [A_of_ρ] at hsn; rw [hmain_eq ρ, List.mem_append] at hsn
    rcases hsn with h1 | h2
    · exact absurd h1 (fun hm => (h_in_props ρ (.loanShr ℓ sn) hm).2.2.1 ℓ sn rfl)
    · obtain ⟨_, pin, hpin, _⟩ := h6_S_pin ρ ℓ sn h2; simp [hpin]
  ihave HAs_shr : [∗list] A ∈ As_call, OwnAbsShrEntryEager sc.env wc₂.L wc₂.Γ wc₂.Γ_symB_free wc₂.S γt [] A (F_abs_free' A.id) $$ []
  · rw [hAs_eq, BigSepL.bigSepL_map (PROP := IProp GF)]
    iapply call_bigSepL_of_mem; intro ρ hρ
    dsimp only [F_abs_free']; rw [hfind_ρ ρ hρ]
    iapply ownAbsShrEntryEager_of_interpAbsEntriesF_nil
    dsimp only [A_of_ρ, fs_in_out_free]; rw [hmain_eq ρ]
    have hlen_pk : (matchAbs.A_in ρ).length = (fs_in_parked ρ).length := by
      dsimp only [fs_in_parked]; rw [List.length_map, List.length_zip, hfs_in_len ρ, Nat.min_self]
    iapply (InterpAbsEntriesF_append sc.env wc₂.L wc₂.Γ wc₂.Γ_symB_free wc₂.S γt
      (matchAbs.A_in ρ) (matchAbs.A_out ρ) (fs_in_parked ρ) (fs_out ρ) hlen_pk).mpr
    isplitr; · iapply (h_out_emp_entries ρ)
    iapply callFlat_interpAbsEntriesF_parked_emp sc.env wc₂.L wc₂.Γ wc₂.Γ_symB_free wc₂.S γt
      (matchAbs.A_in ρ) (fs_in_parked ρ) hlen_pk
    · intro e he
      rcases call_callArgsToAbsList_flat_entries hflatIn matchAbs.hargs_abs ρ e he with ⟨ℓ, ty, rfl⟩ | ⟨ℓ, ty, rfl⟩
      · exact Or.inl ⟨⟨ℓ, ty, rfl⟩, fun ℓ' ty' heq => by
          cases heq
          exact hA_borrowShr_pin (A_of_ρ ρ) (hAs_eq ▸ List.mem_map_of_mem hρ) ℓ' ty'
            (by dsimp only [A_of_ρ]; rw [hmain_eq ρ]; exact List.mem_append_left _ he)⟩
      · exact Or.inr (Or.inl ⟨ℓ, ty, rfl⟩)
    · intro p hp
      dsimp only [fs_in_parked] at hp
      have hmap : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
          es.length = fs.length →
          (∀ q ∈ es.zip fs, (∀ ℓ ty, q.1 = .borrowShr ℓ ty → ∃ r, q.2 = .shr r) ∧ (∀ ℓ v_b, q.1 = .borrowMut ℓ v_b → q.2 = .none)) →
          (∀ e ∈ es, (∃ ℓ ty, e = .borrowShr ℓ ty) ∨ (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty))) →
          ∀ q ∈ es.zip ((es.zip fs).map callFlatParkFrac),
            (∀ ℓ ty, q.1 = .borrowShr ℓ ty → q.2 = .parked) ∧ ((∀ ℓ ty, q.1 = .borrowShr ℓ ty → False) → q.2 = .none) := by
        intro es; induction es with
        | nil => intro _ _ _ _ q hq; cases hq
        | cons e es ih =>
          intro fs hl hz hf q hq
          cases fs with | nil => cases hl | cons f fs =>
          simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hq
          rcases hq with rfl | htl
          · rcases hf e (.head _) with ⟨ℓ, ty, rfl⟩ | ⟨ℓ, ty, rfl⟩
            · obtain ⟨r, rfl⟩ := (hz (.borrowShr ℓ ty, f) (.head _)).1 ℓ ty rfl
              exact ⟨fun _ _ _ => rfl, fun h => False.elim (h ℓ ty rfl)⟩
            · have hf_n := (hz (.borrowMut ℓ (.ignored ty), f) (.head _)).2 ℓ (.ignored ty) rfl
              subst hf_n; exact ⟨fun _ _ h => by cases h, fun _ => rfl⟩
          · exact ih fs (Nat.succ.inj hl) (fun z hzm => hz z (.tail _ hzm)) (fun g hg => hf g (.tail _ hg)) q htl
      exact hmap (matchAbs.A_in ρ) (fs_in ρ) (hfs_in_len ρ) (fun q hq => by rcases q with ⟨e, f⟩; exact h_in_zip ρ e f hq)
        (call_callArgsToAbsList_flat_entries hflatIn matchAbs.hargs_abs ρ) p hp

  obtain ⟨w1_L, w1_Ga, w1_Gsb, w1_GB, w1_GBf, w1_S, w1_U, w1_Fab, w1_Fabf, w1_srq, w1_cs, w1_ls,
    w1_lsd, w1_asd, w1_bc, w1_ba⟩ := h_wc1_eq
  obtain ⟨m1_L, m1_G, m1_GB, m1_GBf, m1_S, _, m1_Fl, m1_Fa, m1_Fab, m1_Fabf, m1_cs, _, _, m1_U, _,
    m1_srq, _, m1_ls, _, m1_lsd, m1_asd, m1_bw, m1_br, m1_bc, m1_ba, m1_sr⟩ := h_wc1m_eq
  obtain ⟨w2_GB, w2_GBf, w2_Fl, w2_Fa, w2_Fab, w2_Fabf, w2_cs, w2_U, w2_sr, _, _,
    w2_srq, w2_ls, _, w2_lsd, w2_asd, w2_bw, w2_br, w2_bc, w2_ba⟩ := h6_wc
  obtain ⟨hqret0, hlocSide0, habsSide0, hsubpins0, hpin_sb0, hpin_sn0⟩ := h_wit0_inv
  have h_out_emp : ∀ ρ m_out,
      ⊢@{IProp GF} InterpAbsOutEntries sc.env sc.ctx sc.bridge wc₂.L wc₂.Γ wc₂.Γ_symB wc₂.S γt
        slotRes' wc₂.U m_out (matchAbs.A_out ρ) (fs_out ρ) := fun ρ m_out => by
    refine (InterpAbsOutEntries_equiv_wireSlotBag sc.env sc.ctx sc.bridge wc₂.L wc₂.Γ wc₂.Γ_symB wc₂.S γt
      slotRes' m_out (matchAbs.A_out ρ) (fs_out ρ) (by simp [fs_out])).2.trans ?_
    have hnil : (matchAbs.A_out ρ).flatMap absOutKeysOfEntry = [] := by
      rw [List.flatMap_eq_nil_iff]; intro e he
      rcases h6_out_shape ρ e he with ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    rw [hnil, WireSlotBag_nil]; exact .rfl
  ihave HAs_dag :
      [∗list] A ∈ As_call, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wc₂.L wc₂.Γ wc₂.Γ_symB wc₂.S γt
        slotRes' wc₂.U ectx' env_call wc₂.edges A (F_abs' A.id) $$ [Hback HmutIn]
  · by_cases hmut : info.sig.hasNonStaticMutSignature
    · have hproj_in_nil : ∀ ρ, info.sig.output.projMutSlotTysAt ρ = [] := fun ρ =>
        call_projOutputDag_projMutSlotTys_nil (ProjRetCompoundHook.flat GF sc.env Ω_args) hflatOut matchAbs.hret_proj ρ
      have hproj_out_nil : ∀ ρ, info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ) = [] := fun ρ =>
        call_callArgsToAbs_inputs_projMutSlotTys_nil hflatIn matchAbs.hargs_abs ρ
      have hproj_keys_in : ∀ ρ, callProjMutKeysAt ρ info.sig.output v_ret = [] := fun ρ =>
        (call_projOutputDag_inKeys_props (ProjRetCompoundHook.flat GF sc.env Ω_args) hflatOut matchAbs.hret_proj hS_nil).2.1 ρ
      have hproj_keys_out : ∀ ρ, (info.sig.inputs.zip argVals).flatMap (fun (t, v) => callProjMutKeysAt ρ t v) = [] := fun ρ =>
        (call_callArgsToAbs_projMutSlotTys_nil hflatIn matchAbs.hargs_abs).2 ρ
      rw [dif_pos hmut] at Hback
      have henv_call_eq : env_call =
          registerCallBacks sc.ctx info matchAbs.mainPairs matchAbs.pipePairs
            matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out (cast (by simp [hmut]) res).2 env₁_mid
            (some argVals) (some v_ret) := by
        dsimp only [env_call, env₁_mid]; rw [dif_pos hmut, ← ha_ret_eq]
      rw [henv_call_eq]; dsimp only [registerCallBacks]
      ihave Hbacks_ord := call_registerCallBacks_flat matchAbs.mainPairs matchAbs.pipePairs
        matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out argVals v_ret
        hni hrem_edge hproj_keys_in hproj_keys_out (fun ρ => (h6_keys ρ).symm) (fun ρ => (h_in_keys ρ).symm)
        info.outlivesDagOrder (cast (by simp [hmut]) res).2 env₁_mid hregs_nd hmain_some hmain_inj $$ Hback
      ihave Hcomb := call_bigSepL_zip_combine _ _ (fun ρ =>
        iprop((∃ cl : BackSlotClosure Eff krate fd sc.ctx.tyCarriers sc.ctx.constVals sc.ctx.dicts
            (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) sc.ctx.adtMap,
            ⌜(registerCallBacksAux sc.ctx info matchAbs.mainPairs matchAbs.pipePairs
                matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out (some argVals) (some v_ret)
                info.outlivesDagOrder (cast (by simp [hmut]) res).2 env₁_mid).backs ((lookupDagAbsId? matchAbs.mainPairs ρ).getD 0) =
              makeCallBack sc.ctx (((matchAbs.A_out ρ).flatMap absInKeysOfEntry).map Prod.fst)
                (((matchAbs.A_in ρ).flatMap absOutKeysOfEntry).map Prod.fst)
                (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) cl⌝ ∗
            MainBackClosureSpec sc.env sc.ctx sc.bridge OpaqueBorrowAdtSpec.empty sc.MSpecs TermPost
              binds retCur wirePreds γt ρ cl) ∗
          (∀ (m_out : SlotValMap sc.ctx) (a_slots : List (Σ t : SymTy, sc.ctx.carrier t))
            (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)),
          ⌜ρ ≠ .erased ∧ CallArgsSlotMatchesMap sc.ctx m_out ((matchAbs.A_in ρ).flatMap absOutKeysOfEntry) a_slots⌝ -∗
          OwnMutBindSlotsExact sc.env sc.ctx sc.bridge γt (binds.mutBinds ρ) a_slots
            shrPool (fun _ _ _ _ => iprop(emp)) OpaqueBorrowAdtSpec.empty -∗
          WireSlotBag sc.env sc.ctx sc.bridge wc₁.L γt wc₁.slotRes wc₁.U ((matchAbs.A_in ρ).flatMap absOutKeysOfEntry) m_out)))
        (fun ρ => by iintro H1 H2; iframe H1 H2) info.outlivesDagOrder $$ Hbacks_ord HmutIn
      rw [hAs_eq, BigSepL.bigSepL_map (PROP := IProp GF)]
      refine call_bigSepL_mono_mem (fun ρ hρ => ?_) $$ Hcomb
      have hne := hne_ord ρ hρ
      have hni_ρ : info.sig.nestedInnerRegions.contains ρ = false := by rw [hni]; rfl
      have houtl_in : outlInSlotTysAt info ρ = [] := by
        dsimp only [outlInSlotTysAt]; rw [List.flatMap_eq_nil_iff]; intro r _; exact hrem_edge r ρ
      have houtl_out : outerChildSlotTysAt info ρ = [] := by
        dsimp only [outerChildSlotTysAt]
        have h1 : (info.sig.nestedInnerRegions.filter fun ρ_in => (info.sig.outerRegionsOfInner ρ_in).contains ρ).flatMap
            (fun ρ_in => info.sig.output.dagOuterEdgeSlotTysFor ρ ρ_in) = [] := by rw [hni]; rfl
        have h2 : (info.sig.activeRegions.filter fun r_long => (outlivesChildrenFor info.sig r_long).contains ρ).flatMap
            (fun r_long => info.remEdgeSlotTysFor ρ r_long) = [] := by
          rw [List.flatMap_eq_nil_iff]; intro r _; exact hrem_edge ρ r
        rw [h1, h2, List.append_nil]
      have hAin_nd : (((matchAbs.A_in ρ).flatMap absOutKeysOfEntry).map Prod.fst).Nodup := by
        have hA_mem : A_of_ρ ρ ∈ Ω_mid.abs := by
          rw [matchAbs.hpost_abs]; exact List.mem_append_right _ (hAs_eq ▸ List.mem_map_of_mem hρ)
        refine call_absOutKeys_nodup_of_stateWF hwf_mid hA_mem ?_ (fun x hx => ?_) ?_
        · intro e he; rcases hA_ent_props (A_of_ρ ρ) (hAs_eq ▸ List.mem_map_of_mem hρ) e he with
            ⟨ℓ, τ, rfl⟩ | ⟨ℓ, τ, rfl, _⟩ | ⟨ℓ, τ, rfl, _⟩ | ⟨ℓ, σ, τ, rfl⟩
          · exact Or.inl ⟨ℓ, τ, rfl⟩
          · exact Or.inr (Or.inl ⟨ℓ, τ, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨ℓ, τ, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨ℓ, .sym σ τ, rfl⟩))
        · dsimp only [A_of_ρ]; rw [hmain_eq ρ]; exact List.mem_append_left _ hx
        · dsimp only [A_of_ρ]; rw [hmain_eq ρ]; exact List.sublist_append_left _ _
      have hτ_in := call_projOutputDag_directSlotTys_match (ProjRetCompoundHook.flat GF sc.env Ω_args)
        hflatOut matchAbs.hret_proj hS_nil ρ
      have hτ_out := call_callArgsToAbs_directSlotTys_match hflatIn matchAbs.hargs_abs ρ
      have hectx_w : ectx'.inWiresOf (A_of_ρ ρ).id = [] ∧ ectx'.outWiresOf (A_of_ρ ρ).id = [] := by
        have hyes : (As_call.any (·.id == (A_of_ρ ρ).id)) = true :=
          List.any_eq_true.mpr ⟨A_of_ρ ρ, hAs_eq ▸ List.mem_map_of_mem hρ, by simp⟩
        exact ⟨by simp [EdgeResCtx.inWiresOf, ectx', call_ectxPushFlat, hyes],
          by simp [EdgeResCtx.outWiresOf, ectx', call_ectxPushFlat, hyes]⟩
      have hectx_emp : (∀ pid ∈ (A_of_ρ ρ).parents, ∀ m, ⊢@{IProp GF} ectx'.edgeRes pid (A_of_ρ ρ).id m) ∧
          (∀ cid ∈ ectx'.consumers (A_of_ρ ρ).id, ∀ m, ⊢@{IProp GF} ectx'.edgeRes (A_of_ρ ρ).id cid m) := by
        have hyes : (As_call.any (·.id == (A_of_ρ ρ).id)) = true :=
          List.any_eq_true.mpr ⟨A_of_ρ ρ, hAs_eq ▸ List.mem_map_of_mem hρ, by simp⟩
        exact ⟨fun _ _ _ => by simp only [ectx', call_ectxPushFlat, hyes, Bool.or_true, ↓reduceIte]; exact .rfl,
          fun _ _ _ => by simp only [ectx', call_ectxPushFlat, hyes, Bool.true_or, ↓reduceIte]; exact .rfl⟩
      have hfr_ρ : Ω_args.AbsIdFresh (A_of_ρ ρ).id := hfr (A_of_ρ ρ) (hAs_eq ▸ List.mem_map_of_mem hρ)
      iintro ⟨⟨%cl, %hback_ρ, Hmain_ρ⟩, Hout_ρ⟩
      dsimp only [F_abs']; rw [hfind_ρ ρ hρ]
      refine (call_ownAbsDagEntry_flat_of_mainBack hEnv (A_of_ρ ρ) (fs_in_out ρ) (matchAbs.A_in ρ) (matchAbs.A_out ρ)
        ρ cl (((matchAbs.A_out ρ).flatMap absInKeysOfEntry).map Prod.fst) (((matchAbs.A_in ρ).flatMap absOutKeysOfEntry).map Prod.fst)
        (by dsimp only [A_of_ρ, fs_in_out]; rw [hmain_eq ρ, List.length_append, List.length_append, hfs_in_len ρ, List.length_replicate])
        hni_ρ (hproj_in_nil ρ) (hproj_out_nil ρ) houtl_in houtl_out
        ⟨(h6_rest ρ).1, (h6_rest ρ).2.2.1, (h6_rest ρ).2.2.2⟩
        ⟨(h_binds_rest ρ).1, (h_binds_rest ρ).2.2.1, (h_binds_rest ρ).2.2.2⟩
        (hmain_eq ρ) rfl (hfs_in_len ρ) (by simp [fs_out])
        (fun m_in => by
          refine (InterpAbsInEntries_equiv_wireSlotBag sc.env sc.ctx sc.bridge wc₂.L γt slotRes' m_in (matchAbs.A_in ρ)).2.trans ?_
          have hnil : (matchAbs.A_in ρ).flatMap absInKeysOfEntry = [] := by
            rw [List.flatMap_eq_nil_iff]; intro e he
            rcases call_callArgsToAbsList_flat_entries hflatIn matchAbs.hargs_abs ρ e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
          rw [hnil, WireSlotBag_nil]; exact .rfl)
        (h_out_emp ρ) rfl rfl hAin_nd (h6_mut ρ) hτ_in hτ_out (hret_mut_eq ρ)
        hectx_w (hhex_nil _ hfr_ρ) hectx_emp hback_ρ) $$ Hmain_ρ (#HmutRet ρ) ?_
      · iintro %m_out %a_slots %shrPool %hmat Hslots
        ihave Hbag := Hout_ρ $$ %m_out %a_slots %shrPool %⟨hne, hmat⟩ Hslots
        rw [w2_U, m1_U]
        refine call_wireSlotBag_congr_loan_slotRes sc.env sc.ctx sc.bridge γt ((matchAbs.A_in ρ).flatMap absOutKeysOfEntry) m_out
          (fun p hp ℓ hpk => ?_) (fun p hp ℓ hpk => ?_) $$ Hbag
        · rw [List.mem_flatMap] at hp; rcases hp with ⟨e, he, hpe⟩
          have hcl : e.containsLoan ℓ = true := by
            rcases call_callArgsToAbsList_flat_entries hflatIn matchAbs.hargs_abs ρ e he with ⟨_, _, rfl⟩ | ⟨ℓ', τ', rfl⟩
            · simp [absOutKeysOfEntry] at hpe
            · simp only [absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?, Option.toList_some, List.mem_map,
                List.mem_singleton] at hpe
              rcases hpe with ⟨_, rfl, heq⟩; cases heq; simp [AbsProjEntry.containsLoan]
          exact (hS_in_entry ρ e he ℓ hcl).1
        · rw [List.mem_flatMap] at hp; rcases hp with ⟨e, he, hpe⟩
          have hcl : e.containsLoan ℓ = true := by
            rcases call_callArgsToAbsList_flat_entries hflatIn matchAbs.hargs_abs ρ e he with ⟨_, _, rfl⟩ | ⟨ℓ', τ', rfl⟩
            · simp [absOutKeysOfEntry] at hpe
            · simp only [absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?, Option.toList_some, List.mem_map,
                List.mem_singleton] at hpe
              rcases hpe with ⟨_, rfl, heq⟩; cases heq; simp [AbsProjEntry.containsLoan]
          have hℓ := hL_in_entry ρ e he ℓ hcl
          dsimp only [slotRes']; rw [if_pos hℓ, w2_sr, m1_sr ℓ]
    · have henv_call_eq : env_call = env₁_mid := by
        dsimp only [env_call, env₁_mid]; rw [dif_neg hmut, ← ha_ret_eq]
      rw [henv_call_eq]
      iclear Hback HmutIn
      rw [hAs_eq, BigSepL.bigSepL_map (PROP := IProp GF)]
      iapply call_bigSepL_of_mem; intro ρ hρ
      have hρ_act : ρ ∈ info.sig.activeRegions := hord_sig ▸ outlivesDagOrder_subset_activeRegions info.sig ρ hρ
      have hact_ne : info.sig.activeRegions.isEmpty = false := by cases h : info.sig.activeRegions <;> simp_all
      have hno_mut_in : ∀ t ∈ info.sig.inputs, t.hasMutBorrowIn info.sig.activeRegions = false := fun t ht => by
        dsimp only [SymFunSig.hasNonStaticMutSignature] at hmut
        simp only [hact_ne, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff,
          List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hmut
        exact Bool.eq_false_iff.mpr fun htr => hmut.1 t ht htr
      have hdir_nil : info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro t ht
        exact call_hasMutBorrowIn_false_directMutSlotTys_nil info.sig.activeRegions hρ_act t (hno_mut_in t ht)
      have hτ_out := call_callArgsToAbs_directSlotTys_match hflatIn matchAbs.hargs_abs ρ
      rw [hdir_nil] at hτ_out
      have hAin_out_nil : (matchAbs.A_in ρ).flatMap absOutKeysOfEntry = [] := by cases hτ_out; rfl
      have hAout_out_nil : (matchAbs.A_out ρ).flatMap absOutKeysOfEntry = [] := by
        rw [List.flatMap_eq_nil_iff]; intro e he
        rcases h6_out_shape ρ e he with ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;> rfl
      have hnoOut : absOutKeys (A_of_ρ ρ) = [] := by
        dsimp only [absOutKeys, A_of_ρ]; rw [hmain_eq ρ, List.flatMap_append, hAin_out_nil, hAout_out_nil]; rfl
      have hyes : (As_call.any (·.id == (A_of_ρ ρ).id)) = true :=
        List.any_eq_true.mpr ⟨A_of_ρ ρ, hAs_eq ▸ List.mem_map_of_mem hρ, by simp⟩
      have hfr_ρ : Ω_args.AbsIdFresh (A_of_ρ ρ).id := hfr (A_of_ρ ρ) (hAs_eq ▸ List.mem_map_of_mem hρ)
      dsimp only [F_abs']; rw [hfind_ρ ρ hρ]
      iapply (OwnAbsDagEntry_empty sc.env sc.ctx sc.bridge sc.MSpecs wc₂.L wc₂.Γ wc₂.Γ_symB wc₂.S γt slotRes'
        ectx' env₁_mid wc₂.edges (A_of_ρ ρ) (fs_in_out ρ)
        (by dsimp only [A_of_ρ, fs_in_out]; rw [hmain_eq ρ, List.length_append, List.length_append, hfs_in_len ρ, List.length_replicate])
        hnoOut (by simp [EdgeResCtx.outWiresOf, ectx', call_ectxPushFlat, hyes])
        (fun _ _ _ => by simp only [ectx', call_ectxPushFlat, hyes, Bool.true_or, ↓reduceIte]; exact .rfl)
        (hhex_nil _ hfr_ρ).2 (hdag₂.2.2.2.2.2.2.1 _ hfr_ρ))
  -- Now apply CharonStateInterpBody_pushCallDag
  have hL_snap_wit0 : ∀ sn ∈ wit₀.ledger.entries.map (·.snap), ∀ ℓ, sn.containsLoan ℓ = true → wc₂.L ℓ = wit₀.L ℓ := fun sn hsn ℓ hl =>
    (hL_all ℓ (hled_old sn (w1_ls ▸ hsn) ℓ hl).1).trans (congrFun w1_L ℓ)
  have hΓ_snap_wit0 : ∀ sn ∈ wit₀.ledger.entries.map (·.snap), ∀ σ, sn.containsSym σ = true → wc₂.Γ.get? σ = wit₀.Γ.get? σ := fun sn hsn σ hs => by
    have hσ := hled_old_s sn (w1_ls ▸ hsn) σ hs
    refine (h6_Γ_fr σ ?_ ?_).trans (by rw [m1_G, w1_Ga σ hσ])
    · exact Bool.eq_false_iff.mpr fun h => matchAbs.hret_fresh σ h ((mem_allSyms_iff_containsSym Ω_args σ).mp hσ)
    · exact fun ρ e he => Bool.eq_false_iff.mpr fun h => h_out_sym_fresh ρ e he σ h ((mem_allSyms_iff_containsSym Ω_args σ).mp hσ)
  have hS_snap_wit0 : ∀ sn ∈ wit₀.ledger.entries.map (·.snap), ∀ ℓ,
      (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) →
      wc₂.S.get? (wc₂.L ℓ) = wit₀.S.get? (wit₀.L ℓ) := fun sn hsn ℓ hlr => by
    have hcl : sn.containsLoan ℓ = true := hlr.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
    have hℓ := (hled_old sn (w1_ls ▸ hsn) ℓ hcl).1
    obtain ⟨pin0, hpin0⟩ := Option.isSome_iff_exists.mp (hpin_sn0 sn hsn ℓ hlr)
    rw [(hS_all ℓ hℓ).1, w1_L, w1_S (wit₀.L ℓ) pin0 hpin0, hpin0]

  have hSymB_snap_wit0 : ∀ sn ∈ wit₀.ledger.entries.map (·.snap), ∀ σ e, sn.containsSymB σ = true →
      wit₀.Γ_symB.get? σ = some e →
      (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → wc₂.L ℓ = wit₀.L ℓ) ∧
      (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
        wc₂.Γ.get? σ' = wit₀.Γ.get? σ') ∧
      (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
          e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
        wc₂.S.get? (wc₂.L ℓ) = wit₀.S.get? (wit₀.L ℓ)) := by
    intro sn hsn σ e hsb_sn hg0
    obtain ⟨e_led, he_led, rfl⟩ := List.mem_map.mp hsn
    have hΩ_sb0 : Ω_preArgs.containsSymB σ :=
      let ⟨h, hr⟩ := e_led.hosted
      call_symHole_containsSymB_of_read? hr (by simpa [SymVal.containsSymB] using hsb_sn)
    have hσ_args : σ ∈ Ω_args.allSyms :=
      hled_old_s e_led.snap (w1_ls ▸ List.mem_map_of_mem he_led) σ (callPush_containsSym_of_containsSymB hsb_sn)
    have hg1 : wc₁.Γ_symB.get? σ = some e := w1_GB.symm ▸ hg0
    have hl_all : ∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → ℓ ∈ Ω_args.allLoans :=
      fun ℓ hl => (hsb_old σ e (Or.inl hσ_args) hg1 ℓ hl).1
    have hp_sb0 := hpin_sb0 σ e hΩ_sb0 hg0
    refine ⟨fun ℓ hl => (hL_all ℓ (hl_all ℓ hl)).trans (congrFun w1_L ℓ),
      fun σ' hσ' => ?_, fun ℓ hlr => ?_⟩
    · have hev := h_sb_sym_evac σ e hg1 σ'
      have hnv : v_ret.containsSym σ' = false := Bool.eq_false_iff.mpr fun hc => by
        have h0 := hev (Or.inl hc)
        rcases hσ' with h1 | h2
        · rw [h0.1] at h1; cases h1
        · obtain ⟨τ₀, hty⟩ := call_inner_containsPlainSym_iff_exists.mp h2
          exact h0.2 τ₀ hty
      have hnA : ∀ ρ a_e, a_e ∈ matchAbs.A_out ρ → a_e.containsSym σ' = false := fun ρ a_e ha =>
        Bool.eq_false_iff.mpr fun hc => by
          have h0 := hev (Or.inr ⟨ρ, a_e, ha, hc⟩)
          rcases hσ' with h1 | h2
          · rw [h0.1] at h1; cases h1
          · obtain ⟨τ₀, hty⟩ := call_inner_containsPlainSym_iff_exists.mp h2
            exact h0.2 τ₀ hty
      exact (h6_Γ_fr σ' hnv hnA).trans (by rw [m1_G]; exact w1_Gsb σ e hg1 σ' hσ')
    · have hcl : e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true := by
        rcases hlr with h1 | h2 | h3 | h4
        · exact Or.inl (SymVal.containsLoan_of_containsLoanShr h1)
        · exact Or.inl (SymVal.containsLoan_of_containsBorrowShrRes h2)
        · exact Or.inr (SymBInnerSnap.containsLoan_of_containsLoanShr h3)
        · exact Or.inr (SymBInnerSnap.containsLoan_of_containsBorrowShrRes h4)
      have hℓ := hl_all ℓ hcl
      have hpin_ex : (wit₀.S.get? (wit₀.L ℓ)).isSome = true := by
        rcases hlr with h1 | h2 | h3 | h4
        · rw [call_symVal_containsLoanShr_false_of_hasLoans_false e.noLoans] at h1; cases h1
        · exact hp_sb0.1 ℓ h2
        · exact hp_sb0.2 ℓ (Or.inl h3)
        · exact hp_sb0.2 ℓ (Or.inr h4)
      obtain ⟨pin0, hpin0⟩ := Option.isSome_iff_exists.mp hpin_ex
      rw [(hS_all ℓ hℓ).1, w1_L, w1_S (wit₀.L ℓ) pin0 hpin0, hpin0]
  have hL_wit0 : ∀ e ∈ wit₀.ledger.entries, wc₂.L e.ℓ_root = e.ℓ_phys := fun e he => by
    have hℓ : e.ℓ_root ∈ Ω_args.allLoans :=
      mem_allLoans_of_symHoleHostedLoanShr ((h_loc_hosted e.ℓ_root).mpr e.hostedShr)
    exact (hL_all e.ℓ_root hℓ).trans ((congrFun w1_L e.ℓ_root).trans e.hL)
  have hS_wit0 : ∀ e ∈ wit₀.ledger.entries, wc₂.S.get? e.ℓ_phys = some e.pin := fun e he =>
    (h6_S_fr e.ℓ_phys (hused₀_sub.2.1 e he)).trans (by rw [m1_S]; exact w1_S e.ℓ_phys e.pin e.hS)
  have hL_abs0 : ∀ e ∈ wit₀.absLedger.entries, wc₂.L e.ℓ_root = e.ℓ_phys := fun e he => by
    obtain ⟨A, hA, _, sn, hsn⟩ := e.hosted
    have hℓ : e.ℓ_root ∈ Ω_args.allLoans := (mem_allLoans_iff_containsLoan Ω_args e.ℓ_root).mpr
      (Or.inr (Or.inr (Or.inr ⟨A, h_args_abs ▸ hA, List.any_eq_true.mpr ⟨.loanShr e.ℓ_root sn, hsn, by simp [AbsProjEntry.containsLoan]⟩⟩)))
    exact (hL_all e.ℓ_root hℓ).trans ((congrFun w1_L e.ℓ_root).trans e.hL)
  have hS_abs0 : ∀ e ∈ wit₀.absLedger.entries, wc₂.S.get? e.ℓ_phys = some e.pin := fun e he =>
    (h6_S_fr e.ℓ_phys (hused₀_sub.2.2 e he)).trans (by rw [m1_S]; exact w1_S e.ℓ_phys e.pin e.hS)
  have hsb_congr : ∀ σ entry, (σ ∈ Ω_args.allSyms ∨ σ ∈ wc₂.complSyms) → wc₂.Γ_symB.get? σ = some entry →
      (∀ ℓ, entry.valSym.containsLoan ℓ = true → ℓ ∈ Ω_args.allLoans) ∧
      (∀ ℓ, entry.inner.containsLoan ℓ = true → ℓ ∈ Ω_args.allLoans) := by
    intro σ entry hσ hg
    rw [w2_GB, m1_GB, w2_cs, m1_cs] at hσ hg
    have hh := hsb_old σ entry hσ hg
    exact ⟨fun ℓ hl => (hh ℓ (Or.inl hl)).1, fun ℓ hl => (hh ℓ (Or.inr hl)).1⟩
  have hAs_zero_shape : ∀ A ∈ As_call, ∃ es_in es_out fs_in_A fs_out_A,
      A.entries = es_in ++ es_out ∧ F_abs' A.id = fs_in_A ++ fs_out_A ∧ es_in.length = fs_in_A.length ∧
      (∀ e ∈ es_in, ∀ ℓ, e.containsLoan ℓ = true → ℓ ∈ Ω_args.allLoans) ∧
      (∀ e ∈ es_in, ∀ σ, ovsAbsEntryContainsSymB e σ = false ∧ e.containsSymB σ = false) ∧
      (∀ e ∈ es_out, (∃ ℓ ty, e = .loanMut ℓ ty) ∨ (∃ ℓ σ τ, e = .loanShr ℓ (.sym σ τ))) := by
    intro A hA; rw [hAs_eq, List.mem_map] at hA; rcases hA with ⟨ρ, hρ, rfl⟩
    refine ⟨matchAbs.A_in ρ, matchAbs.A_out ρ, fs_in ρ, fs_out ρ, hmain_eq ρ, ?_, hfs_in_len ρ,
      hL_in_entry ρ, fun e he σ => ⟨(h_in_props ρ e he).1 σ, by
        rcases call_callArgsToAbsList_flat_entries hflatIn matchAbs.hargs_abs ρ e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl⟩,
      fun e he => (h6_out_shape ρ e he).imp (fun ⟨ℓ, ty, h1, _⟩ => ⟨ℓ, ty, h1⟩) id⟩
    dsimp only [F_abs']; rw [hfind_ρ ρ hρ]; rfl
  have hL_alias_zero : ∀ ℓ_v ℓ_phys,
      ((∃ e ∈ wit₀.ledger.entries, e.ℓ_phys = ℓ_phys) ∨ (∃ e ∈ wit₀.absLedger.entries, e.ℓ_phys = ℓ_phys)) →
      wc₂.L ℓ_v = ℓ_phys →
      (ℓ_v ∈ Ω_args.allLoans ∧ wit₀.L ℓ_v = ℓ_phys) ∨
        (stateShrFracSumSym (fun ℓ => wc₂.S.ownsSnapFn (wc₂.L ℓ)) sc.env.krate (Ω_args.pushAbsList As_call) wc₂.Γ_symB
           wc₂.F_loc wc₂.F_anon F_abs' ℓ_v wc₂.complSyms = 0 ∧
         stateResOnlyFracSum wc₂.S.ownsSnapFn (Ω_args.pushAbsList As_call) id wc₂.F_loc wc₂.F_anon F_abs' ℓ_v = 0) := by
    intro ℓ_v ℓ_phys _ hLv
    by_cases hm : ℓ_v ∈ Ω_args.allLoans
    · left; refine ⟨hm, ?_⟩; rw [← hLv, hL_all ℓ_v hm, w1_L]
    · right; exact call_stateShrAndRes_zero_of_not_allLoans (krate := sc.env.krate) wc₂.S.ownsSnapFn wc₂.Γ_symB
        wc₂.L Ω_args As_call wc₂.F_loc wc₂.F_anon F_abs' wc₂.complSyms ℓ_v hm hsb_congr hAs_zero_shape
  have hpend_mem : ∀ x ∈ pending, ∃ A ∈ As_call, ∃ sn, .loanShr x.ℓ_root sn ∈ A.entries ∧ Ω_args.LoanFresh x.ℓ_root := by
    intro x hx
    obtain ⟨sn, hsn⟩ := h6_p_mem x hx
    have hne_A : matchAbs.A_out x.ρ ≠ [] := fun h => by rw [h] at hsn; cases hsn
    have hxρ := hregs_sub_out x.ρ hne_A
    refine ⟨A_of_ρ x.ρ, hAs_eq ▸ List.mem_map_of_mem hxρ, sn, ?_,
      (hns_A_out x.ρ (.loanShr x.ℓ_root sn) hsn x.ℓ_root (by simp [AbsProjEntry.containsLoan])).1⟩
    dsimp only [A_of_ρ]; rw [hmain_eq x.ρ]; exact List.mem_append_right _ hsn
  have hpend_cov : ∀ A ∈ As_call, ∀ ℓ sn, .loanShr ℓ sn ∈ A.entries → ∃ x ∈ pending, x.ℓ_root = ℓ := by
    intro A hA ℓ sn hsn
    rw [hAs_eq, List.mem_map] at hA; rcases hA with ⟨ρ, _, rfl⟩
    dsimp only [A_of_ρ] at hsn; rw [hmain_eq ρ, List.mem_append] at hsn
    rcases hsn with h1 | h2
    · exact absurd h1 (fun hm => (h_in_props ρ (.loanShr ℓ sn) hm).2.2.1 ℓ sn rfl)
    · obtain ⟨x, hx, _, rfl⟩ := h6_p_cov ρ ℓ sn h2; exact ⟨x, hx, rfl⟩
  have hpend_absSide_fr : ∀ x ∈ pending, ∀ s ∈ wc₂.absShrSide.entries, s.ℓ_root ≠ x.ℓ_root := by
    intro x hx s hs
    obtain ⟨sn, hsn⟩ := h6_p_mem x hx
    rw [w2_asd, m1_asd] at hs
    exact (h_bag_loan_evac x.ℓ_root (Or.inr ⟨x.ρ, .loanShr x.ℓ_root sn, hsn, by simp [AbsProjEntry.containsLoan]⟩)).2.2 s hs
  have hpend_canc0 : ∀ x ∈ pending, wc₂.callShrBag.cancelledFracSym x.ℓ_root = 0 := by
    intro x hx
    obtain ⟨sn, hsn⟩ := h6_p_mem x hx
    have hpk := (h_bag_loan_evac x.ℓ_root (Or.inr ⟨x.ρ, .loanShr x.ℓ_root sn, hsn, by simp [AbsProjEntry.containsLoan]⟩)).1
    unfold CallShrWandsBag.cancelledFracSym CallShrWandsBag.cancelledFracWs
    have haux : ∀ (ws2 : List (CallShrRegionWand T GF Eff pc wc₂.S wc₂.L γt))
        (ws1 : List (CallShrRegionWand T GF Eff pc wc₁.S wc₁.L γt)),
        ws2.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
          ws1.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) →
        (∀ w ∈ ws1, ∀ p ∈ w.parkedIn, p.ℓ_in ≠ x.ℓ_root) →
        (ws2.flatMap fun w => w.parkedIn.map fun p =>
          if p.isCancelled && (p.ℓ_in == x.ℓ_root) then p.q_in.val else (0 : Rat)).sum = 0 := by
      intro ws2; induction ws2 with
      | nil => intro _ _ _; rfl
      | cons w2 ws2 ih =>
        intro ws1 heq hne
        cases ws1 with | nil => simp at heq | cons w1 ws1 =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at heq
        simp only [List.flatMap_cons, List.sum_append, ih ws1 heq.2 (fun z hz => hne z (.tail _ hz)), Rat.add_zero]
        have hpk2 : ∀ p ∈ w2.parkedIn, p.ℓ_in ≠ x.ℓ_root := heq.1.2.2.2 ▸ (hne w1 (.head _))
        exact call_rat_sum_map_zero w2.parkedIn _ fun p hp => by simp [beq_false_of_ne (hpk2 p hp)]
    exact haux wc₂.callShrBag.wands wc₁.callShrBag.wands (w2_bw.trans m1_bw) (fun w hw => (hpk w hw).2.2)
  have hpend_disj_old : ∀ x ∈ pending, ∀ e ∈ wit₀.absLedger.entries, x.ℓ_phys ≠ e.ℓ_phys := fun x hx e he heq =>
    (h6_p_fr x hx).1 (heq ▸ hused₀_sub.2.2 e he)
  have hpend_disj_loc : ∀ x ∈ pending, ∀ e ∈ wit₀.ledger.entries, x.ℓ_phys ≠ e.ℓ_phys := fun x hx e he heq =>
    (h6_p_fr x hx).1 (heq ▸ hused₀_sub.2.1 e he)
  have hsum_phys_eq : ∀ ℓ_p, (∀ eg ∈ sc.sglob.entries, ℓ_p ≠ eg.staticLoan) →
      (∀ x ∈ pending, x.ℓ_phys ≠ ℓ_p) →
      stateShrFracSumPhys wc₂.S.ownsSnapFn sc.env.krate (Ω_args.pushAbsList As_call) wc₂.Γ_symB wc₂.L
        wc₂.F_loc wc₂.F_anon F_abs' ℓ_p wc₂.complSyms =
      stateShrFracSumPhys wit₀.S.ownsSnapFn sc.env.krate Ω_preArgs wit₀.Γ_symB wit₀.L
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_p wit₀.complSyms := by
    intro ℓ_p hns _
    have hcongr_Ω := (call_stateFracSums_congr_LS (krate := sc.env.krate) wc₂.S.ownsSnapFn wc₁.S.ownsSnapFn
      wc₂.Γ_symB wc₂.L wc₁.L Ω_args wc₂.F_loc wc₂.F_anon wc₂.F_abs wc₂.complSyms
      (fun ℓ hℓ => ⟨call_ownsSnapFn_congr (hS_all ℓ hℓ).2, call_ownsSnapFn_congr (hS_all ℓ hℓ).1⟩)
      hL_all (by
        intro σ entry hσ hg; rw [w2_GB, m1_GB, w2_cs, m1_cs] at hσ hg
        have hh := hsb_old σ entry hσ hg; exact ⟨fun ℓ h => (hh ℓ (Or.inl h)).1, fun ℓ h => (hh ℓ (Or.inr h)).1⟩)).1 ℓ_p
    have hAs_sum : (As_call.map fun A => absEntriesShrFracSum wc₂.S.ownsSnapFn wc₂.L A.entries (F_abs' A.id) ℓ_p +
          absProjBorrowsShrFracSum sc.env.krate wc₂.Γ_symB wc₂.L ℓ_p A.entries +
          absEntriesSymBShrFracSum wc₂.S.ownsSnapFn wc₂.Γ_symB wc₂.L A.entries (F_abs' A.id) ℓ_p).sum =
        callArgListShrFracSum wc₁.S.ownsSnapFn wc₁.L F_args 0 argVals ℓ_p := by
      have hm_eq : As_call.map (fun A => absEntriesShrFracSum wc₂.S.ownsSnapFn wc₂.L A.entries (F_abs' A.id) ℓ_p +
          absProjBorrowsShrFracSum sc.env.krate wc₂.Γ_symB wc₂.L ℓ_p A.entries +
          absEntriesSymBShrFracSum wc₂.S.ownsSnapFn wc₂.Γ_symB wc₂.L A.entries (F_abs' A.id) ℓ_p) =
          info.outlivesDagOrder.map (fun ρ => absEntriesShrFracSum wc₁.S.ownsSnapFn wc₁.L (matchAbs.A_in ρ) (fs_in ρ) ℓ_p) := by
        rw [hAs_eq, List.map_map]; apply List.map_congr_left; intro ρ hρ
        dsimp only [Function.comp_def, A_of_ρ, F_abs', fs_in_out]; rw [hfind_ρ ρ hρ, hmain_eq ρ]
        have hap := call_absEntries_append (krate := sc.env.krate) wc₂.S.ownsSnapFn wc₂.Γ_symB wc₂.L ℓ_p
          (matchAbs.A_in ρ) (matchAbs.A_out ρ) (fs_in ρ) (fs_out ρ) (hfs_in_len ρ)
        have hz_out := call_absEntries_zero_of_out (krate := sc.env.krate) wc₂.S.ownsSnapFn wc₂.Γ_symB wc₂.L ℓ_p
          (matchAbs.A_out ρ) (fs_out ρ) (fun e he => (h6_out_shape ρ e he).imp (fun ⟨ℓ, ty, h1, _⟩ => ⟨ℓ, ty, h1⟩) id)
        have hz_in := call_absEntries_zero_of_all_ne (krate := sc.env.krate) wc₂.S.ownsSnapFn wc₂.Γ_symB wc₂.L ℓ_p
          (matchAbs.A_in ρ) (fs_in ρ) (fun _ _ _ _ => absurd rfl)
          (fun e he σ _ hs _ => by rw [(h_in_props ρ e he).1 σ] at hs; cases hs)
          (fun e he σ _ hs _ => by
            rcases call_callArgsToAbsList_flat_entries hflatIn matchAbs.hargs_abs ρ e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
              cases hs)
        have hc_in : absEntriesShrFracSum wc₂.S.ownsSnapFn wc₂.L (matchAbs.A_in ρ) (fs_in ρ) ℓ_p =
            absEntriesShrFracSum wc₁.S.ownsSnapFn wc₁.L (matchAbs.A_in ρ) (fs_in ρ) ℓ_p :=
          (call_absEntries_congr_LS (krate := sc.env.krate) wc₂.S.ownsSnapFn wc₁.S.ownsSnapFn wc₂.Γ_symB wc₂.L wc₁.L ℓ_p
            (matchAbs.A_in ρ) (fs_in ρ)
            (fun e he ℓ h => call_ownsSnapFn_congr (hS_all ℓ (hL_in_entry ρ e he ℓ (AbsProjEntry.containsLoan_of_containsLoanShr h))).1)
            (fun e he ℓ h => hL_all ℓ (hL_in_entry ρ e he ℓ (AbsProjEntry.containsLoan_of_containsBorrowShrRes h)))
            (fun e he σ _ hs _ => by rw [(h_in_props ρ e he).1 σ] at hs; cases hs)
            (fun e he σ _ hs _ => by
              rcases call_callArgsToAbsList_flat_entries hflatIn matchAbs.hargs_abs ρ e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                cases hs)).1
        rw [hap.1, hap.2.1, hap.2.2.1, hz_in.2.1, hz_in.2.2.1, hz_out.1, hz_out.2.1, hz_out.2.2.1,
          hc_in, Rat.add_zero, Rat.add_zero, Rat.add_zero, Rat.add_zero]
      rw [hm_eq]
      exact h_in_sum wc₁.S.ownsSnapFn wc₁.L ℓ_p fun ℓ hℓ heq => by
        obtain ⟨eg, heg, hLeg⟩ := herased_sg ℓ hℓ; exact hns eg heg (heq ▸ hLeg)
    unfold stateShrFracSumPhys at hcongr_Ω ⊢
    simp only [SymState.pushAbsList, List.map_append, List.sum_append]
    rw [w2_GB, w2_Fl, w2_Fa, w2_Fab, w2_cs, m1_GB, m1_Fl, m1_Fa, m1_Fab, m1_cs] at hcongr_Ω ⊢
    have hmap_old : (Ω_args.abs.map fun A => absEntriesShrFracSum wc₂.S.ownsSnapFn wc₂.L A.entries (F_abs' A.id) ℓ_p +
        absProjBorrowsShrFracSum sc.env.krate wc₁.Γ_symB wc₂.L ℓ_p A.entries +
        absEntriesSymBShrFracSum wc₂.S.ownsSnapFn wc₁.Γ_symB wc₂.L A.entries (F_abs' A.id) ℓ_p) =
        Ω_args.abs.map fun A => absEntriesShrFracSum wc₂.S.ownsSnapFn wc₂.L A.entries (wc₁.F_abs A.id) ℓ_p +
          absProjBorrowsShrFracSum sc.env.krate wc₁.Γ_symB wc₂.L ℓ_p A.entries +
          absEntriesSymBShrFracSum wc₂.S.ownsSnapFn wc₁.Γ_symB wc₂.L A.entries (wc₁.F_abs A.id) ℓ_p := by
      apply List.map_congr_left; intro B hB; rw [hF_old B hB, w2_Fab, m1_Fab]
    rw [hmap_old, rat_add5_reassoc, hcongr_Ω]; rw [w2_GB, m1_GB] at hAs_sum; rw [hAs_sum]
    exact h_sum_phys_args ℓ_p hns
  have hsum_sym_eq : ∀ ℓ_v ∈ Ω_args.allLoans, (∀ eg ∈ sc.sglob.entries, wc₂.L ℓ_v ≠ eg.staticLoan) →
      stateShrFracSumSym (fun ℓ => wc₂.S.ownsSnapFn (wc₂.L ℓ)) sc.env.krate (Ω_args.pushAbsList As_call) wc₂.Γ_symB
        wc₂.F_loc wc₂.F_anon F_abs' ℓ_v wc₂.complSyms =
      stateShrFracSumSym (fun ℓ => wit₀.S.ownsSnapFn (wit₀.L ℓ)) sc.env.krate Ω_preArgs wit₀.Γ_symB
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_v wit₀.complSyms := by
    intro ℓ_v hℓ_v hns
    have hcongr_Ω := (call_stateFracSums_congr_LS (krate := sc.env.krate) wc₂.S.ownsSnapFn wc₁.S.ownsSnapFn
      wc₂.Γ_symB wc₂.L wc₁.L Ω_args wc₂.F_loc wc₂.F_anon wc₂.F_abs wc₂.complSyms
      (fun ℓ hℓ => ⟨call_ownsSnapFn_congr (hS_all ℓ hℓ).2, call_ownsSnapFn_congr (hS_all ℓ hℓ).1⟩)
      hL_all (by
        intro σ entry hσ hg; rw [w2_GB, m1_GB, w2_cs, m1_cs] at hσ hg
        have hh := hsb_old σ entry hσ hg; exact ⟨fun ℓ h => (hh ℓ (Or.inl h)).1, fun ℓ h => (hh ℓ (Or.inr h)).1⟩)).2.1 ℓ_v
    have hAs_sum : (As_call.map fun A => absEntriesShrFracSum (fun ℓ => wc₂.S.ownsSnapFn (wc₂.L ℓ)) id A.entries (F_abs' A.id) ℓ_v +
          absProjBorrowsShrFracSum sc.env.krate wc₂.Γ_symB id ℓ_v A.entries +
          absEntriesSymBShrFracSum (fun ℓ => wc₂.S.ownsSnapFn (wc₂.L ℓ)) wc₂.Γ_symB id A.entries (F_abs' A.id) ℓ_v).sum =
        callArgListShrFracSum (fun ℓ => wc₁.S.ownsSnapFn (wc₁.L ℓ)) id F_args 0 argVals ℓ_v := by
      have hm_eq : As_call.map (fun A => absEntriesShrFracSum (fun ℓ => wc₂.S.ownsSnapFn (wc₂.L ℓ)) id A.entries (F_abs' A.id) ℓ_v +
          absProjBorrowsShrFracSum sc.env.krate wc₂.Γ_symB id ℓ_v A.entries +
          absEntriesSymBShrFracSum (fun ℓ => wc₂.S.ownsSnapFn (wc₂.L ℓ)) wc₂.Γ_symB id A.entries (F_abs' A.id) ℓ_v) =
          info.outlivesDagOrder.map (fun ρ => absEntriesShrFracSum (fun ℓ => wc₁.S.ownsSnapFn (wc₁.L ℓ)) id (matchAbs.A_in ρ) (fs_in ρ) ℓ_v) := by
        rw [hAs_eq, List.map_map]; apply List.map_congr_left; intro ρ hρ
        dsimp only [Function.comp_def, A_of_ρ, F_abs', fs_in_out]; rw [hfind_ρ ρ hρ, hmain_eq ρ]
        have hap := call_absEntries_append (krate := sc.env.krate) (fun ℓ => wc₂.S.ownsSnapFn (wc₂.L ℓ)) wc₂.Γ_symB id ℓ_v
          (matchAbs.A_in ρ) (matchAbs.A_out ρ) (fs_in ρ) (fs_out ρ) (hfs_in_len ρ)
        have hz_out := call_absEntries_zero_of_out (krate := sc.env.krate) (fun ℓ => wc₂.S.ownsSnapFn (wc₂.L ℓ)) wc₂.Γ_symB id ℓ_v
          (matchAbs.A_out ρ) (fs_out ρ) (fun e he => (h6_out_shape ρ e he).imp (fun ⟨ℓ, ty, h1, _⟩ => ⟨ℓ, ty, h1⟩) id)
        have hz_in := call_absEntries_zero_of_all_ne (krate := sc.env.krate) (fun ℓ => wc₂.S.ownsSnapFn (wc₂.L ℓ)) wc₂.Γ_symB id ℓ_v
          (matchAbs.A_in ρ) (fs_in ρ) (fun _ _ _ _ => absurd rfl)
          (fun e he σ _ hs _ => by rw [(h_in_props ρ e he).1 σ] at hs; cases hs)
          (fun e he σ _ hs _ => by
            rcases call_callArgsToAbsList_flat_entries hflatIn matchAbs.hargs_abs ρ e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
              cases hs)
        have hc_in : absEntriesShrFracSum (fun ℓ => wc₂.S.ownsSnapFn (wc₂.L ℓ)) id (matchAbs.A_in ρ) (fs_in ρ) ℓ_v =
            absEntriesShrFracSum (fun ℓ => wc₁.S.ownsSnapFn (wc₁.L ℓ)) id (matchAbs.A_in ρ) (fs_in ρ) ℓ_v :=
          (call_absEntries_congr_LS (krate := sc.env.krate) (fun ℓ => wc₂.S.ownsSnapFn (wc₂.L ℓ)) (fun ℓ => wc₁.S.ownsSnapFn (wc₁.L ℓ))
            wc₂.Γ_symB id id ℓ_v (matchAbs.A_in ρ) (fs_in ρ)
            (fun e he ℓ h => call_ownsSnapFn_congr (hS_all ℓ (hL_in_entry ρ e he ℓ (AbsProjEntry.containsLoan_of_containsLoanShr h))).1)
            (fun _ _ _ _ => rfl)
            (fun e he σ _ hs _ => by rw [(h_in_props ρ e he).1 σ] at hs; cases hs)
            (fun e he σ _ hs _ => by
              rcases call_callArgsToAbsList_flat_entries hflatIn matchAbs.hargs_abs ρ e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                cases hs)).1
        rw [hap.1, hap.2.1, hap.2.2.1, hz_in.2.1, hz_in.2.2.1, hz_out.1, hz_out.2.1, hz_out.2.2.1,
          hc_in, Rat.add_zero, Rat.add_zero, Rat.add_zero, Rat.add_zero]
      rw [hm_eq]
      exact h_in_sum (fun ℓ => wc₁.S.ownsSnapFn (wc₁.L ℓ)) id ℓ_v fun ℓ hℓ heq => by
        obtain ⟨eg, heg, hLeg⟩ := herased_sg ℓ hℓ
        have hℓ_all := call_erasedShrBorrowLoans_in_allLoans hwf_args hargs_noLoans hℓ
        have heq_id : ℓ = ℓ_v := heq
        exact hns eg heg (heq_id ▸ (hL_all ℓ hℓ_all).trans hLeg)
    unfold stateShrFracSumSym stateShrFracSumPhys at hcongr_Ω ⊢
    simp only [SymState.pushAbsList, List.map_append, List.sum_append]
    rw [w2_GB, w2_Fl, w2_Fa, w2_Fab, w2_cs, m1_GB, m1_Fl, m1_Fa, m1_Fab, m1_cs] at hcongr_Ω ⊢
    have hmap_old : (Ω_args.abs.map fun A => absEntriesShrFracSum (fun ℓ => wc₂.S.ownsSnapFn (wc₂.L ℓ)) id A.entries (F_abs' A.id) ℓ_v +
        absProjBorrowsShrFracSum sc.env.krate wc₁.Γ_symB id ℓ_v A.entries +
        absEntriesSymBShrFracSum (fun ℓ => wc₂.S.ownsSnapFn (wc₂.L ℓ)) wc₁.Γ_symB id A.entries (F_abs' A.id) ℓ_v) =
        Ω_args.abs.map fun A => absEntriesShrFracSum (fun ℓ => wc₂.S.ownsSnapFn (wc₂.L ℓ)) id A.entries (wc₁.F_abs A.id) ℓ_v +
          absProjBorrowsShrFracSum sc.env.krate wc₁.Γ_symB id ℓ_v A.entries +
          absEntriesSymBShrFracSum (fun ℓ => wc₂.S.ownsSnapFn (wc₂.L ℓ)) wc₁.Γ_symB id A.entries (wc₁.F_abs A.id) ℓ_v := by
      apply List.map_congr_left; intro B hB; rw [hF_old B hB, w2_Fab, m1_Fab]
    rw [hmap_old, rat_add5_reassoc, hcongr_Ω]; rw [w2_GB, m1_GB] at hAs_sum; rw [hAs_sum]
    have hns1 : ∀ eg ∈ sc.sglob.entries, wc₁.L ℓ_v ≠ eg.staticLoan := fun eg heg =>
      (hL_all ℓ_v hℓ_v) ▸ hns eg heg
    exact h_sum_sym_args ℓ_v hℓ_v (call_sglob_loanId_ne_of_sglob_ne hcoh₂ hns) hns1
  have hpend_sym_zero : ∀ x ∈ pending,
      stateShrFracSumSym (fun ℓ => wc₂.S.ownsSnapFn (wc₂.L ℓ)) sc.env.krate (Ω_args.pushAbsList As_call) wc₂.Γ_symB
        wc₂.F_loc wc₂.F_anon F_abs' x.ℓ_root wc₂.complSyms = 0 := fun x hx => by
    obtain ⟨_, _, _, _, hfr_x⟩ := hpend_mem x hx
    have hnot : x.ℓ_root ∉ Ω_args.allLoans := fun hm => hfr_x ((mem_allLoans_iff_containsLoan Ω_args x.ℓ_root).mp hm)
    exact (call_stateShrAndRes_zero_of_not_allLoans (krate := sc.env.krate) wc₂.S.ownsSnapFn wc₂.Γ_symB
      wc₂.L Ω_args As_call wc₂.F_loc wc₂.F_anon F_abs' wc₂.complSyms x.ℓ_root hnot hsb_congr hAs_zero_shape).1
  have hres_sym_eq : ∀ ℓ_v ∈ Ω_args.allLoans,
      stateResOnlyFracSum wc₂.S.ownsSnapFn (Ω_args.pushAbsList As_call) id wc₂.F_loc wc₂.F_anon F_abs' ℓ_v =
      stateResOnlyFracSum wit₀.S.ownsSnapFn Ω_preArgs id wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_v := fun ℓ_v hℓ_v => by
    have hcongr_Ω := (call_stateFracSums_congr_LS (krate := sc.env.krate) wc₂.S.ownsSnapFn wc₁.S.ownsSnapFn
      wc₂.Γ_symB wc₂.L wc₁.L Ω_args wc₂.F_loc wc₂.F_anon wc₂.F_abs wc₂.complSyms
      (fun ℓ hℓ => ⟨call_ownsSnapFn_congr (hS_all ℓ hℓ).2, call_ownsSnapFn_congr (hS_all ℓ hℓ).1⟩)
      hL_all (by
        intro σ entry hσ hg; rw [w2_GB, m1_GB, w2_cs, m1_cs] at hσ hg
        have hh := hsb_old σ entry hσ hg; exact ⟨fun ℓ h => (hh ℓ (Or.inl h)).1, fun ℓ h => (hh ℓ (Or.inr h)).1⟩)).2.2 ℓ_v
    have hAs_0 : (As_call.map fun A => absEntriesResFracSum wc₂.S.ownsSnapFn id A.entries (F_abs' A.id) ℓ_v).sum = 0 :=
      call_rat_sum_map_zero _ _ fun A hA => by
        obtain ⟨es_in, es_out, fs_in_A, fs_out_A, hAe, hFe, hle, _, hns_in, hout⟩ := hAs_zero_shape A hA
        have hap := call_absEntries_append (krate := sc.env.krate) wc₂.S.ownsSnapFn wc₂.Γ_symB id ℓ_v es_in es_out fs_in_A fs_out_A hle
        have hz_out := call_absEntries_zero_of_out (krate := sc.env.krate) wc₂.S.ownsSnapFn wc₂.Γ_symB id ℓ_v es_out fs_out_A hout
        have hz_in : absEntriesResFracSum wc₂.S.ownsSnapFn id es_in fs_in_A ℓ_v = 0 := by
          suffices haux_res : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
              (∀ e ∈ es, ∀ σ, ovsAbsEntryContainsSymB e σ = false ∧ e.containsSymB σ = false) →
              absEntriesResFracSum wc₂.S.ownsSnapFn id es fs ℓ_v = 0 from
            haux_res es_in fs_in_A hns_in
          intro es; induction es with
          | nil => intro fs _; cases fs <;> simp [absEntriesResFracSum]
          | cons e es ih =>
            intro fs hns_e
            cases fs with | nil => simp [absEntriesResFracSum] | cons f fs =>
              rw [absEntriesResFracSum_cons, ih fs (fun g hg => hns_e g (.tail _ hg)), Rat.add_zero]
              cases e with
              | borrowShr _ _ | loanMut _ _ | loanShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => cases f <;> rfl
              | borrowMut _ v => cases v with
                | ignored _ => cases f <;> rfl
                | _ => have h0 := (hns_e _ (.head _) 0).2; simp at h0
        rw [hAe, hFe, hap.2.2.2, hz_in, hz_out.2.2.2, Rat.add_zero]
    unfold stateResOnlyFracSum at hcongr_Ω ⊢
    simp only [SymState.pushAbsList, List.map_append, List.sum_append]
    have hmap_old : (Ω_args.abs.map fun A => absEntriesResFracSum wc₂.S.ownsSnapFn id A.entries (F_abs' A.id) ℓ_v) =
        Ω_args.abs.map fun A => absEntriesResFracSum wc₂.S.ownsSnapFn id A.entries (wc₂.F_abs A.id) ℓ_v := by
      apply List.map_congr_left; intro B hB; rw [hF_old B hB]
    rw [hmap_old, rat_add4_reassoc, hcongr_Ω, hAs_0, Rat.add_zero]
    rw [w2_Fl, w2_Fa, w2_Fab, m1_Fl, m1_Fa, m1_Fab]
    exact h_res_sym_args ℓ_v hℓ_v
  have hSymB_mid : ∀ ℓ_p,
      (∀ y v₀, Ω_preArgs.getLocal? y = some (.live v₀) → valSymBShrFracSum wit₀.S.ownsSnapFn wit₀.Γ_symB wit₀.L ℓ_p v₀ = 0) →
      (∀ u₀ v₀, Ω_preArgs.getAnon? u₀ = some v₀ → valSymBShrFracSum wit₀.S.ownsSnapFn wit₀.Γ_symB wit₀.L ℓ_p v₀ = 0) →
      (∀ B ∈ Ω_preArgs.abs, absProjBorrowsShrFracSum sc.env.krate wit₀.Γ_symB wit₀.L ℓ_p B.entries +
        absEntriesSymBShrFracSum wit₀.S.ownsSnapFn wit₀.Γ_symB wit₀.L B.entries (wit₀.F_abs B.id) ℓ_p = 0) →
      (complSymsShrFracSum sc.env.krate wit₀.Γ_symB wit₀.L ℓ_p wit₀.complSyms = 0) →
      (∀ x v, (Ω_args.pushAbsList As_call).getLocal? x = some (.live v) → valSymBShrFracSum wc₂.S.ownsSnapFn wc₂.Γ_symB wc₂.L ℓ_p v = 0) ∧
      (∀ u v, (Ω_args.pushAbsList As_call).getAnon? u = some v → valSymBShrFracSum wc₂.S.ownsSnapFn wc₂.Γ_symB wc₂.L ℓ_p v = 0) ∧
      (∀ B ∈ (Ω_args.pushAbsList As_call).abs, absProjBorrowsShrFracSum sc.env.krate wc₂.Γ_symB wc₂.L ℓ_p B.entries +
        absEntriesSymBShrFracSum wc₂.S.ownsSnapFn wc₂.Γ_symB wc₂.L B.entries (F_abs' B.id) ℓ_p = 0) ∧
      (complSymsShrFracSum sc.env.krate wc₂.Γ_symB wc₂.L ℓ_p wc₂.complSyms = 0) := by
    intro ℓ_p hL0 hA0 hAbs0 hC0
    have hsb_congr_sym : ∀ σ entry, (σ ∈ Ω_args.allSyms ∨ σ ∈ wc₁.complSyms) → wc₁.Γ_symB.get? σ = some entry →
        (∀ ℓ, entry.valSym.containsLoanShr ℓ = true → wc₂.S.ownsSnapFn (wc₂.L ℓ) = wc₁.S.ownsSnapFn (wc₁.L ℓ)) ∧
        (∀ ℓ, entry.valSym.containsBorrowShrRes ℓ = true → wc₂.L ℓ = wc₁.L ℓ) ∧
        (∀ ℓ, entry.valSym.containsLoan ℓ = true → wc₂.L ℓ = wc₁.L ℓ) ∧
        (∀ ℓ, entry.inner.containsLoanShr ℓ = true → wc₂.S.ownsSnapFn (wc₂.L ℓ) = wc₁.S.ownsSnapFn (wc₁.L ℓ)) ∧
        (∀ ℓ, entry.inner.containsBorrowShrRes ℓ = true → wc₂.L ℓ = wc₁.L ℓ) ∧
        (∀ ℓ, entry.inner.containsLoan ℓ = true → wc₂.L ℓ = wc₁.L ℓ) := by
      intro σ entry hσ hg
      have hh := hsb_old σ entry hσ hg
      exact ⟨fun ℓ h => call_ownsSnapFn_congr (hS_all ℓ (hh ℓ (Or.inl (SymVal.containsLoan_of_containsLoanShr h))).1).1,
        fun ℓ h => hL_all ℓ (hh ℓ (Or.inl (SymVal.containsLoan_of_containsBorrowShrRes h))).1,
        fun ℓ h => hL_all ℓ (hh ℓ (Or.inl h)).1,
        fun ℓ h => call_ownsSnapFn_congr (hS_all ℓ (hh ℓ (Or.inr (SymBInnerSnap.containsLoan_of_containsLoanShr h))).1).1,
        fun ℓ h => hL_all ℓ (hh ℓ (Or.inr (SymBInnerSnap.containsLoan_of_containsBorrowShrRes h))).1,
        fun ℓ h => hL_all ℓ (hh ℓ (Or.inr h)).1⟩
    rw [w2_GB, m1_GB]
    refine ⟨fun x v hx => ?_, fun u v hu => ?_, fun B hB => ?_, ?_⟩
    · have hx' : Ω_args.getLocal? x = some (.live v) := hx
      have hm_s : ∀ σ, v.containsSymB σ = true → σ ∈ Ω_args.allSyms := fun σ hs =>
        (mem_allSyms_iff_containsSym Ω_args σ).mpr (Or.inl ⟨x, v, hx', callPush_containsSym_of_containsSymB hs⟩)
      rw [call_valSymBShrFracSum_congr wc₂.S.ownsSnapFn wc₁.S.ownsSnapFn wc₁.Γ_symB wc₂.L wc₁.L ℓ_p v
        (fun ℓ h => call_ownsSnapFn_congr (hS_all ℓ ((mem_allLoans_iff_containsLoan Ω_args ℓ).mpr (Or.inl ⟨x, v, hx', SymVal.containsLoan_of_containsLoanShr h⟩))).1)
        (fun σ entry hs hg => let ⟨h1, h2, _, h4, h5, _⟩ := hsb_congr_sym σ entry (Or.inl (hm_s σ hs)) hg; ⟨h1, h2, h4, h5⟩)]
      exact h_symB_loc_args ℓ_p hL0 x v hx'
    · have hu' : Ω_args.getAnon? u = some v := hu
      have hm_s : ∀ σ, v.containsSymB σ = true → σ ∈ Ω_args.allSyms := fun σ hs =>
        (mem_allSyms_iff_containsSym Ω_args σ).mpr (Or.inr (Or.inl ⟨u, v, hu', callPush_containsSym_of_containsSymB hs⟩))
      rw [call_valSymBShrFracSum_congr wc₂.S.ownsSnapFn wc₁.S.ownsSnapFn wc₁.Γ_symB wc₂.L wc₁.L ℓ_p v
        (fun ℓ h => call_ownsSnapFn_congr (hS_all ℓ ((mem_allLoans_iff_containsLoan Ω_args ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu', SymVal.containsLoan_of_containsLoanShr h⟩)))).1)
        (fun σ entry hs hg => let ⟨h1, h2, _, h4, h5, _⟩ := hsb_congr_sym σ entry (Or.inl (hm_s σ hs)) hg; ⟨h1, h2, h4, h5⟩)]
      exact h_symB_an_args ℓ_p hA0 u v hu'
    · simp only [SymState.pushAbsList, List.mem_append] at hB
      rcases hB with hB | hB
      · have hB_pre : B ∈ Ω_preArgs.abs := h_args_abs ▸ hB
        have hm_l : ∀ e ∈ B.entries, ∀ ℓ, e.containsLoan ℓ = true → ℓ ∈ Ω_args.allLoans := fun e he ℓ hl =>
          (mem_allLoans_iff_containsLoan Ω_args ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, hl⟩⟩)))
        have hm_s : ∀ e ∈ B.entries, ∀ σ, e.containsSym σ = true → σ ∈ Ω_args.allSyms := fun e he σ hs =>
          (mem_allSyms_iff_containsSym Ω_args σ).mpr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, hs⟩⟩))
        have hc := call_absEntries_congr_LS (krate := sc.env.krate) wc₂.S.ownsSnapFn wc₁.S.ownsSnapFn wc₁.Γ_symB wc₂.L wc₁.L ℓ_p
          B.entries (wc₁.F_abs B.id)
          (fun e he ℓ h => call_ownsSnapFn_congr (hS_all ℓ (hm_l e he ℓ (AbsProjEntry.containsLoan_of_containsLoanShr h))).1)
          (fun e he ℓ h => hL_all ℓ (hm_l e he ℓ (AbsProjEntry.containsLoan_of_containsBorrowShrRes h)))
          (fun e he σ entry hs hg => let ⟨_, _, h3, _, _, h6⟩ := hsb_congr_sym σ entry (Or.inl (hm_s e he σ (call_containsSym_of_ovsAbsEntryContainsSymB hs))) hg; ⟨h3, h6⟩)
          (fun e he σ entry hs hg => let ⟨h1, h2, _, h4, h5, _⟩ := hsb_congr_sym σ entry (Or.inl (hm_s e he σ (callPush_containsSym_of_containsSymB hs))) hg; ⟨h1, h2, h4, h5⟩)
        rw [hF_old B hB, w2_Fab, m1_Fab, hc.2.1, hc.2.2.1, w1_Fab, w1_GB, w1_L]
        exact hAbs0 B hB_pre
      · obtain ⟨es_in, es_out, fs_in_A, fs_out_A, hAe, hFe, hle, _, hns_in, hout⟩ := hAs_zero_shape B hB
        have hap := call_absEntries_append (krate := sc.env.krate) wc₂.S.ownsSnapFn wc₁.Γ_symB wc₂.L ℓ_p es_in es_out fs_in_A fs_out_A hle
        have hz_in := call_absEntries_zero_of_all_ne (krate := sc.env.krate) wc₂.S.ownsSnapFn wc₁.Γ_symB wc₂.L ℓ_p es_in fs_in_A
          (fun _ _ _ _ => absurd rfl)
          (fun e he σ _ hs _ => by rw [(hns_in e he σ).1] at hs; cases hs)
          (fun e he σ _ hs _ => by rw [(hns_in e he σ).2] at hs; cases hs)
        have hz_out := call_absEntries_zero_of_out (krate := sc.env.krate) wc₂.S.ownsSnapFn wc₁.Γ_symB wc₂.L ℓ_p es_out fs_out_A hout
        rw [hAe, hFe, hap.2.1, hap.2.2.1, hz_in.2.1, hz_in.2.2.1, hz_out.2.1, hz_out.2.2.1]; rfl
    · rw [w2_cs, m1_cs]
      unfold complSymsShrFracSum; rw [← w1_cs, ← w1_GB, ← w1_L] at hC0
      rw [← hC0]; congr 1; apply List.map_congr_left; intro σ hσ
      cases hg : wc₁.Γ_symB.get? σ with
      | none => rfl
      | some entry =>
        have ⟨_, _, h3, _, _, h6⟩ := hsb_congr_sym σ entry (Or.inr hσ) hg
        rw [(call_typedValShrFracSum_congr_or_zero sc.env.krate wc₂.L wc₁.L ℓ_p [.erased] entry.fracMap entry.valSym entry.origTy).1 h3,
          (call_symBInnerFracSum_congr_or_zero sc.env.krate wc₂.L wc₁.L [.erased] ℓ_p entry).1 h6]
  have hSym_br_eq : ∀ ℓ_r, ℓ_r ∈ Ω_args.allLoans → (∀ eg ∈ sc.sglob.entries, wc₂.L ℓ_r ≠ eg.staticLoan) →
      SymStateContainsBorrowShr Ω_preArgs ℓ_r → SymStateContainsBorrowShr (Ω_args.pushAbsList As_call) ℓ_r := by
    intro ℓ_r hℓ_all hns hbr
    have hbr_args : SymStateContainsBorrowShr Ω_args ℓ_r ∨ (∃ v ∈ argVals, symValContainsBorrowShrLeaf ℓ_r v) :=
      h_sym_br_args ℓ_r hℓ_all (fun eg heg heq => hns eg heg ((hL_all ℓ_r hℓ_all).trans heq)) hbr
    rcases hbr_args with (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hce⟩) | ⟨v, hv, hleaf⟩
    · exact Or.inl ⟨x, v, hx, hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
    · exact Or.inr (Or.inr ⟨A, by simp [SymState.pushAbsList, hA], e, he, hce⟩)
    · rcases call_callArgsToAbs_symValContainsBorrowShrLeaf hflatIn matchAbs.hargs_abs hv hleaf with h_er | ⟨ρ, ty, h_mem⟩
      · obtain ⟨eg, heg, hLeg⟩ := herased_sg ℓ_r h_er
        exact absurd ((hL_all ℓ_r hℓ_all).trans hLeg) (hns eg heg)
      · have hne_ρ : matchAbs.A_in ρ ≠ [] := fun h => by rw [h] at h_mem; cases h_mem
        have hρ := hregs_sub_in ρ hne_ρ
        exact Or.inr (Or.inr ⟨A_of_ρ ρ, by simp [SymState.pushAbsList, hAs_eq]; exact Or.inr ⟨ρ, hρ, rfl⟩,
          .borrowShr ℓ_r ty, by dsimp only [A_of_ρ]; rw [hmain_eq ρ]; exact List.mem_append_left _ h_mem, rfl⟩)
  have hA_in_origin : ∀ A ∈ As_call, ∀ e ∈ A.entries, ∀ ℓ, e.containsLoan ℓ = true →
      env_call.innerOrigin ℓ ∈ env_call.usedOrigins := by
    intro A hA e he ℓ hl
    rw [h_env_call_io.1, h_env_call_io.2]
    rw [hAs_eq, List.mem_map] at hA; rcases hA with ⟨ρ, hρ, rfl⟩
    dsimp only [A_of_ρ] at he; rw [hmain_eq ρ, List.mem_append] at he
    rcases he with he | he
    · exact hdag₂.2.2.2.2.2.2.2.1 ℓ (hL_in_entry ρ e he ℓ hl)
    · have hfl_ℓ : ℓ ∈ callFreshLoans info matchAbs.A_out matchAbs.S_ret v_ret :=
        (mem_callFreshLoans_iff info matchAbs.A_out matchAbs.S_ret v_ret ℓ).mpr
          (Or.inr (Or.inl ⟨ρ, hρ, e, he, by
            rcases h6_out_shape ρ e he with ⟨ℓ', ty', rfl, _⟩ | ⟨ℓ', σ', τ', rfl⟩
            · simp [AbsProjEntry.containsLoan] at hl; simp [loansInAbsEntry, hl]
            · simp [AbsProjEntry.containsLoan, SymVal.containsLoan] at hl; simp [loansInAbsEntry, hl]⟩))
      exact (h_mint_io ℓ hfl_ℓ).2
  have hA_sym_coh : ∀ A ∈ As_call, ∀ ℓ σ τ', .loanShr ℓ (.sym σ τ') ∈ A.entries →
      ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? τ' = some H)
        (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier τ'),
        wc₂.Γ.Binds σ H a_hi ∧ env_call.vals σ τ' = some a_l1 ∧ wc₂.vals_symB σ τ' = some a_l1 ∧
        sc.bridge.rel τ' H hres a_l1 a_hi ∧
        ∀ τ₀, wc₂.vals_symB σ τ₀ = env_call.vals σ τ₀ := by
    intro A hA ℓ σ τ' hsn
    rw [hAs_eq, List.mem_map] at hA; rcases hA with ⟨ρ, _, rfl⟩
    dsimp only [A_of_ρ] at hsn; rw [hmain_eq ρ, List.mem_append] at hsn
    rcases hsn with h1 | h2
    · exact absurd h1 (fun hm => (h_in_props ρ (.loanShr ℓ (.sym σ τ')) hm).2.2.1 ℓ (.sym σ τ') rfl)
    · obtain ⟨H, hres, a_hi, a_l1, hb, hv, hvsb, hrl, htau⟩ := h6_A_sym ρ ℓ σ τ' h2
      refine ⟨H, hres, a_hi, a_l1, hb, ?_, hvsb, hrl, fun τ₀ => (htau τ₀).trans ?_⟩
      · rw [h_env_call_vals]; exact hv
      · rw [h_env_call_vals]; rfl
  have hA_ext_mut_old : ∀ A ∈ As_call, ∀ ℓ v, .borrowMut ℓ v ∈ A.entries → ℓ ∈ sc.ext.mutLoans →
      ExtMutInState sc.ext Ω_preArgs ℓ := by
    intro _ _ ℓ _ _ hext
    obtain ⟨B, hB, _, hbm⟩ := hwf_args.countingWF.mutCons.extMutInNonEndAbs ℓ hext
    rw [pushPendingAnons_abs, h_args_abs] at hB
    exact ⟨hext, Or.inr (Or.inr ⟨B, hB, hbm⟩)⟩
  have hsub_pre_nonStat : ∀ ℓ₀,
      (SymHoleHostedLoanShr Ω_args ℓ₀ ∨ SymHoleHostedLoanMut Ω_args ℓ₀ ∨ ExtMutInState sc.ext Ω_args ℓ₀) →
      (SymHoleHostedLoanShr Ω_preArgs ℓ₀ ∨ SymHoleHostedLoanMut Ω_preArgs ℓ₀ ∨ ExtMutInState sc.ext Ω_preArgs ℓ₀) := by
    rintro ℓ₀ (h1 | h2 | h3)
    · exact Or.inl ((h_loc_hosted ℓ₀).mp h1)
    · exact Or.inr (Or.inl ((h_mut_hosted ℓ₀).mp h2))
    · exact Or.inr (Or.inr (h_ext_mut_sub ℓ₀ h3))
  have hsub_pre_root : ∀ ℓ₀, IsExtPhysicalRootLoan sc.ext Ω_args sc.sglob ℓ₀ →
      IsExtPhysicalRootLoan sc.ext Ω_preArgs sc.sglob ℓ₀ := by
    rintro ℓ₀ (h1 | ⟨e, he, rfl, hst⟩ | h3 | h4)
    · exact Or.inl ((h_loc_hosted ℓ₀).mp h1)
    · exact Or.inr (Or.inl ⟨e, he, rfl, by simpa [SymState.getStaticLoan?, h_args_stat] using hst⟩)
    · exact Or.inr (Or.inr (Or.inl ((h_mut_hosted ℓ₀).mp h3)))
    · exact Or.inr (Or.inr (Or.inr (h_ext_mut_sub ℓ₀ h4)))
  have hL_pre_root : ∀ ℓ₀, IsExtPhysicalRootLoan sc.ext Ω_preArgs sc.sglob ℓ₀ → wc₂.L ℓ₀ = wit₀.L ℓ₀ := by
    intro ℓ₀ hr₀
    have hr_args : IsExtPhysicalRootLoan sc.ext Ω_args sc.sglob ℓ₀ := by
      rcases hr₀ with h1 | ⟨e, he, rfl, hst⟩ | h3 | h4
      · exact Or.inl ((h_loc_hosted ℓ₀).mpr h1)
      · exact Or.inr (Or.inl ⟨e, he, rfl, by simpa [SymState.getStaticLoan?, h_args_stat] using hst⟩)
      · exact Or.inr (Or.inr (Or.inl ((h_mut_hosted ℓ₀).mpr h3)))
      · obtain ⟨B, hB, _, hbm⟩ := hwf_args.countingWF.mutCons.extMutInNonEndAbs ℓ₀ h4.1
        rw [pushPendingAnons_abs] at hB
        exact Or.inr (Or.inr (Or.inr ⟨h4.1, Or.inr (Or.inr ⟨B, hB, hbm⟩)⟩))
    exact (hL_all ℓ₀ (call_isExtPhysicalRootLoan_mem_allLoans hr_args)).trans (congrFun w1_L ℓ₀)
  have hA_shrLoanSnap : ∀ A ∈ As_call, ∀ ℓ ty_b τ, .borrowShr ℓ ty_b ∈ A.entries →
      ty_b.eqUpToErasedRegions τ = true → sc.ctx.carrier ty_b = sc.ctx.carrier τ →
      (∃ t_loan snap, findLoanShr? Ω_args ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
        t_loan.read? Ω_args = some (.loanShr ℓ snap) ∧
        ∃ a_snap, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_args env₁_mid.vals snap τ a_snap) ∨
      (∃ gid entry, sc.sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
        entry.symTy.eqUpToRegions τ = true ∧ sc.ctx.carrier entry.symTy = sc.ctx.carrier τ) ∨
      (∃ ty_s a_st, Ω_args.getStaticLoan? ℓ = some ty_s ∧
        (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ) ∧
        env₁_mid.vals.stat ℓ ty_s = some a_st ∧
        ty_s.eqUpToRegions τ = true ∧ sc.ctx.carrier ty_s = sc.ctx.carrier τ) := by
    intro A hA ℓ ty_b τ he heq hcar
    rw [hAs_eq, List.mem_map] at hA; rcases hA with ⟨ρ, _, rfl⟩
    dsimp only [A_of_ρ] at he; rw [hmain_eq ρ, List.mem_append] at he
    rcases he with he | he
    · have hmem_ty : ∃ v ∈ argVals, symValContainsBorrowShrTy ℓ ty_b v :=
        call_callArgsToAbs_symValContainsBorrowShrTy hflatIn matchAbs.hargs_abs ρ ℓ ty_b he
      have hmid_eq : ∀ σ ∈ Ω_args.allSyms, ∀ τ', env₁_mid.vals σ τ' = env₁.vals σ τ' := by
        intro σ hσ τ'
        dsimp only [env₁_mid, SymExecEnv.withVals]
        rw [(call_flat_bindProjOutput_ne_and_stat (ProjRetCompoundHook.flat GF sc.env Ω_args)
          hflatOut matchAbs.hret_proj hS_nil hA_match a_ret env₁_mint.vals).1 σ
          (Bool.eq_false_iff.mpr fun h => matchAbs.hret_fresh σ h ((mem_allSyms_iff_containsSym Ω_args σ).mp hσ))
          (fun ρ' e' he' => Bool.eq_false_iff.mpr fun h => h_out_sym_fresh ρ' e' he' σ h ((mem_allSyms_iff_containsSym Ω_args σ).mp hσ))
          τ', h_mint_vals]
      have hmid_stat : ∀ ℓ₀ ty₀, env₁_mid.vals.stat ℓ₀ ty₀ = env₁.vals.stat ℓ₀ ty₀ := by
        intro ℓ₀ ty₀; dsimp only [env₁_mid, SymExecEnv.withVals]
        rw [(call_flat_bindProjOutput_ne_and_stat (ProjRetCompoundHook.flat GF sc.env Ω_args)
          hflatOut matchAbs.hret_proj hS_nil hA_match a_ret env₁_mint.vals).2 ℓ₀ ty₀, h_mint_vals]
      rcases h_arg_shr_snap ℓ ty_b τ hmem_ty heq hcar with ⟨t_l, snap, hf, ht, hr, a_s, hev⟩ | hsg | ⟨ty_s, a_st, hst, hng, hval, heqs, hcs⟩
      · refine Or.inl ⟨t_l, snap, hf, ht, hr, a_s, call_evalSymVal_congr_vals_all hmid_stat ?_ ?_ hev⟩
        · intro σ hs τ'; exact (hmid_eq σ (call_findLoanShr?_containsSym_mem_allSyms ht hr hs) τ').symm
        · intro t2 sn2 σ ht2 hr2 hs2 τ'; exact (hmid_eq σ (call_findLoanShr?_containsSym_mem_allSyms ht2 hr2 hs2) τ').symm
      · exact Or.inr (Or.inl hsg)
      · exact Or.inr (Or.inr ⟨ty_s, a_st, hst, hng, by rw [hmid_stat]; exact hval, heqs, hcs⟩)
    · exfalso; rcases h6_out_shape ρ _ he with ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h
  have hA_mut_compat : ∀ A ∈ As_call, ∀ ℓ τ, .borrowMut ℓ (.ignored τ) ∈ A.entries →
      loanMutEraseTyCompat Ω_args ℓ τ = true ∧
      (∀ e_sl, ovsStripPatternsCore τ = .slice e_sl → wc₂.U (wc₂.L ℓ) = none) ∧
      (∀ ty, hasLoanMutAt Ω_args ℓ ty →
        (τ.eqUpToRegions ty = true ∧ τ.eraseSlotTy = ty.eraseSlotTy) ∨
        (∃ e₁ e₂ len, τ = .slice e₁ ∧ ty = .array e₂ len ∧
          e₁.eqUpToRegions e₂ = true ∧ e₁.eraseSlotTy = e₂.eraseSlotTy ∧ wc₂.U (wc₂.L ℓ) = some len)) ∧
      (∀ e_sl, ovsStripPatternsCore τ = .slice e_sl → ∀ ℓ_arr e_arr len_arr,
        hasLoanMutAt Ω_args ℓ_arr (.array e_arr len_arr) → wc₂.U (wc₂.L ℓ_arr) = none → wc₂.L ℓ ≠ wc₂.L ℓ_arr) := by
    intro A hA ℓ τ he
    rw [hAs_eq, List.mem_map] at hA; rcases hA with ⟨ρ, _, rfl⟩
    dsimp only [A_of_ρ] at he; rw [hmain_eq ρ, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨τ', h1, _, hcm, hU0⟩ := (h_in_props ρ (.borrowMut ℓ (.ignored τ)) he).2.2.2.2.2 ℓ (.ignored τ) rfl
      injection h1 with hte; subst hte
      have hℓ_all := call_mem_allLoans_of_argMut hwf_args hargs_noLoans hcm
      have hmc := hmut_cm_compat (ℓ, τ) hcm
      rw [w2_U, m1_U, hL_all ℓ hℓ_all]
      refine ⟨hmc.1, hU0, hmc.2.2, fun e_sl hsl ℓ_arr e_arr len_arr hma hU_arr => ?_⟩
      have hℓa_all := call_hasLoanMutAt_mem_allLoans hma
      rw [hL_all ℓ_arr hℓa_all] at hU_arr ⊢
      exact hmc.2.1 e_sl hsl ℓ_arr e_arr len_arr hma hU_arr
    · exfalso; rcases h6_out_shape ρ _ he with ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h
  have hA_mut_disj : ∀ A ∈ As_call, ∀ ℓ τ, .borrowMut ℓ (.ignored τ) ∈ A.entries →
      ∀ B ∈ As_call, ∀ ty, .loanMut ℓ ty ∉ B.entries := by
    intro A hA ℓ τ he B hB ty hlm
    rw [hAs_eq, List.mem_map] at hA hB
    rcases hA with ⟨ρ₁, _, rfl⟩; rcases hB with ⟨ρ₂, _, rfl⟩
    dsimp only [A_of_ρ] at he hlm; rw [hmain_eq ρ₁, List.mem_append] at he; rw [hmain_eq ρ₂, List.mem_append] at hlm
    rcases he with he1 | he2 <;> rcases hlm with hlm1 | hlm2
    · exact (h_in_props ρ₂ (.loanMut ℓ ty) hlm1).2.2.2.1 ℓ ty rfl
    · exact (matchAbs.hdisjLoan ℓ (Or.inl ⟨ρ₁, .borrowMut ℓ (.ignored τ), he1, by simp [AbsProjEntry.containsLoan]⟩)).1
        ⟨ρ₂, .loanMut ℓ ty, hlm2, by simp [AbsProjEntry.containsLoan]⟩
    · exact (h_in_props ρ₂ (.loanMut ℓ ty) hlm1).2.2.2.1 ℓ ty rfl
    · rcases h6_out_shape ρ₁ _ he2 with ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h
  have hA_loan_fresh : ∀ A ∈ As_call, ∀ ℓ ty, .loanMut ℓ ty ∈ A.entries →
      Ω_args.LoanFresh ℓ ∧
      (∀ ℓ' ty', .loanMut ℓ' ty' ∈ (As_call.flatMap RegionAbs.entries) → env₁_mid.innerOrigin ℓ' = env₁_mid.innerOrigin ℓ → ty'.eraseSlotTy = ty.eraseSlotTy) ∧
      (∀ x ∈ Ω_args.allLoans, env₁_mid.innerOrigin x ≠ env₁_mid.innerOrigin ℓ) ∧
      (∀ e_sl, ovsStripPatternsCore ty = .slice e_sl → False) ∧
      (∀ e_arr len_arr, ty = .array e_arr len_arr →
        (wc₂.U (wc₂.L ℓ) = none → ∀ B ∈ Ω_args.abs ++ As_call,
          (∀ ℓ' ty' e_sl, .loanMut ℓ' ty' ∈ B.entries → ovsStripPatternsCore ty' = .slice e_sl → wc₂.L ℓ' ≠ wc₂.L ℓ) ∧
          (∀ ℓ' v τ' e_sl, .borrowMut ℓ' v ∈ B.entries → v.absBorrowMutPointeeTy? = some τ' →
            ovsStripPatternsCore τ' = .slice e_sl → wc₂.L ℓ' ≠ wc₂.L ℓ)) ∧
        (∀ n, wc₂.U (wc₂.L ℓ) = some n → n = len_arr) ∧
        (∀ ℓ₂ e₂ len₂, hasLoanMutAt Ω_args ℓ₂ (.array e₂ len₂) → wc₂.L ℓ₂ = wc₂.L ℓ → len_arr = len₂) ∧
        (∀ B ∈ As_call, ∀ ℓ₂ e₂ len₂, .loanMut ℓ₂ (.array e₂ len₂) ∈ B.entries → wc₂.L ℓ₂ = wc₂.L ℓ → len_arr = len₂) ∧
        (wc₂.U (wc₂.L ℓ) = none → SlotResSliceArrayReady sc.ctx slotRes' wc₂.L wc₂.U (fun ℓ_s => ℓ_s ∈ Ω_args.allLoans ∧ wc₂.L ℓ_s = wc₂.L ℓ))) := by
    intro A hA ℓ ty he
    rw [hAs_eq, List.mem_map] at hA; rcases hA with ⟨ρ, hρ, rfl⟩
    dsimp only [A_of_ρ] at he; rw [hmain_eq ρ, List.mem_append] at he
    have he_out : .loanMut ℓ ty ∈ matchAbs.A_out ρ := he.elim
      (fun h => absurd h (fun hm => (h_in_props ρ (.loanMut ℓ ty) hm).2.2.2.1 ℓ ty rfl)) id
    have hfl_ℓ : ℓ ∈ callFreshLoans info matchAbs.A_out matchAbs.S_ret v_ret :=
      (mem_callFreshLoans_iff info matchAbs.A_out matchAbs.S_ret v_ret ℓ).mpr
        (Or.inr (Or.inl ⟨ρ, hρ, .loanMut ℓ ty, he_out, by simp [loansInAbsEntry]⟩))
    have hmem_k : (.loan ℓ, ty) ∈ (matchAbs.A_out ρ).flatMap absInKeysOfEntry :=
      List.mem_flatMap.mpr ⟨.loanMut ℓ ty, he_out, by simp [absInKeysOfEntry]⟩
    obtain ⟨b_ret, hb_ret, hmat_ret⟩ := call_forall₂_mem_left (h6_mut ρ) hmem_k
    rcases hmat_ret with ⟨ℓ₀, hpk0, hL0, her0, _, _, _, _, hnsl0, _⟩
    cases hpk0
    refine ⟨(hns_A_out ρ (.loanMut ℓ ty) he_out ℓ (by simp [AbsProjEntry.containsLoan])).1,
      fun ℓ' ty' hm' hio => ?_, fun x hx heq => ?_, fun e_sl hsl => hnsl0 e_sl (by simpa using hsl),
      fun e_arr len_arr rfl => ?_⟩
    · rw [List.mem_flatMap] at hm'; rcases hm' with ⟨B, hB, hlm'⟩
      rw [hAs_eq, List.mem_map] at hB; rcases hB with ⟨ρ', hρ', rfl⟩
      dsimp only [A_of_ρ] at hlm'; rw [hmain_eq ρ', List.mem_append] at hlm'
      have he_out' : .loanMut ℓ' ty' ∈ matchAbs.A_out ρ' := hlm'.elim
        (fun h => absurd h (fun hm => (h_in_props ρ' (.loanMut ℓ' ty') hm).2.2.2.1 ℓ' ty' rfl)) id
      have hfl_ℓ' : ℓ' ∈ callFreshLoans info matchAbs.A_out matchAbs.S_ret v_ret :=
        (mem_callFreshLoans_iff info matchAbs.A_out matchAbs.S_ret v_ret ℓ').mpr
          (Or.inr (Or.inl ⟨ρ', hρ', .loanMut ℓ' ty', he_out', by simp [loansInAbsEntry]⟩))
      have hℓ_eq : ℓ' = ℓ := by
        dsimp only [env₁_mid, SymExecEnv.withVals] at hio
        rw [(h_mint_io ℓ' hfl_ℓ').1, (h_mint_io ℓ hfl_ℓ).1] at hio; exact hio
      subst hℓ_eq
      have hmem_k' : (.loan ℓ', ty') ∈ (matchAbs.A_out ρ').flatMap absInKeysOfEntry :=
        List.mem_flatMap.mpr ⟨.loanMut ℓ' ty', he_out', by simp [absInKeysOfEntry]⟩
      obtain ⟨b', hb', hmat'⟩ := call_forall₂_mem_left (h6_mut ρ') hmem_k'
      rcases hmat' with ⟨ℓ₀', hpk0', hL0', her0', _⟩
      cases hpk0'
      rw [← her0', ← her0]; exact hret_mut_inj ρ' ρ b' b_ret hb' hb_ret (hL0'.symm.trans hL0)
    · dsimp only [env₁_mid, SymExecEnv.withVals] at heq
      rw [(h_mint_io ℓ hfl_ℓ).1] at heq
      exact h_mint_disj_io x hx (heq ▸ hfl_ℓ)
    · have hsub4 : ∀ B ∈ As_call, ∀ ℓ₂ e₂ len₂, .loanMut ℓ₂ (.array e₂ len₂) ∈ B.entries →
          wc₂.L ℓ₂ = wc₂.L ℓ → len_arr = len₂ := by
        intro B hB ℓ₂ e₂ len₂ hlm₂ hLeq₂
        rw [hAs_eq, List.mem_map] at hB; rcases hB with ⟨ρ₂, _, rfl⟩
        dsimp only [A_of_ρ] at hlm₂; rw [hmain_eq ρ₂, List.mem_append] at hlm₂
        have he_out2 : .loanMut ℓ₂ (.array e₂ len₂) ∈ matchAbs.A_out ρ₂ := hlm₂.elim
          (fun h => absurd h (fun hm => (h_in_props ρ₂ (.loanMut ℓ₂ (.array e₂ len₂)) hm).2.2.2.1 ℓ₂ (.array e₂ len₂) rfl)) id
        have hmem_k2 : (.loan ℓ₂, SymTy.array e₂ len₂) ∈ (matchAbs.A_out ρ₂).flatMap absInKeysOfEntry :=
          List.mem_flatMap.mpr ⟨.loanMut ℓ₂ (.array e₂ len₂), he_out2, by simp [absInKeysOfEntry]⟩
        obtain ⟨b₂, hb₂, hmat₂⟩ := call_forall₂_mem_left (h6_mut ρ₂) hmem_k2
        rcases hmat₂ with ⟨ℓ₀₂, hpk₂, hL₂, her₂, _⟩
        cases hpk₂
        have her_arr := her0.symm.trans ((hret_mut_inj ρ ρ₂ b_ret b₂ hb_ret hb₂ (hL0.symm.trans (hLeq₂.symm.trans hL₂))).trans her₂)
        simp only [SymTy.eraseSlotTy, SymTy.array.injEq] at her_arr; exact her_arr.2
      rcases hret_avoid ρ b_ret hb_ret with hnot_old | ⟨ρ', b_in, hb_in, hb_loan_eq, hb_er_eq⟩
      · have hU_none : wc₂.U (wc₂.L ℓ) = none := by
          cases hU : wc₂.U (wc₂.L ℓ) with
          | none => rfl
          | some n =>
            exfalso
            have hU0 : (wit₀.U b_ret.loan).isSome = true := by
              rw [← w1_U, ← m1_U, ← w2_U, ← hL0, hU]; rfl
            obtain ⟨ℓ_pre, hℓ_pre, hL_pre⟩ := hU_pre b_ret.loan hU0
            exact hnot_old (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨ℓ_pre, hℓ_pre, hL_pre⟩)))
        have hne_old_all : ∀ ℓ' ∈ Ω_args.allLoans, wc₂.L ℓ' ≠ wc₂.L ℓ := fun ℓ' hℓ' heq =>
          hnot_old (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨ℓ', hℓ', (hL_all ℓ' hℓ').symm.trans (heq.trans hL0)⟩)))
        refine ⟨fun _ B hB => ?_, fun n h => by rw [hU_none] at h; cases h,
          fun ℓ₂ e₂ len₂ hm hL => absurd hL (hne_old_all ℓ₂ (call_hasLoanMutAt_mem_allLoans hm)), hsub4,
          fun _ ℓ_s _ _ _ ⟨hl_s, hL_s⟩ => absurd hL_s (hne_old_all ℓ_s hl_s)⟩
        rcases List.mem_append.mp hB with hB | hB
        · refine ⟨fun ℓ' ty' e_sl he' _ => hne_old_all ℓ' ((mem_allLoans_iff_containsLoan Ω_args ℓ').mpr
              (Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.loanMut ℓ' ty', he', by simp [AbsProjEntry.containsLoan]⟩⟩)))),
            fun ℓ' v τ' e_sl he' _ _ => hne_old_all ℓ' ((mem_allLoans_iff_containsLoan Ω_args ℓ').mpr
              (Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.borrowMut ℓ' v, he', by simp [AbsProjEntry.containsLoan]⟩⟩))))⟩
        · rw [hAs_eq, List.mem_map] at hB; rcases hB with ⟨ρ₂, _, rfl⟩
          refine ⟨fun ℓ' ty' e_sl he' hsl => ?_, fun ℓ' v τ' e_sl he' hpt hsl => ?_⟩
          · dsimp only [A_of_ρ] at he'; rw [hmain_eq ρ₂, List.mem_append] at he'
            rcases he' with h1 | h2
            · exact absurd h1 (fun hm => (h_in_props ρ₂ (.loanMut ℓ' ty') hm).2.2.2.1 ℓ' ty' rfl)
            · have hk2 : (.loan ℓ', ty') ∈ (matchAbs.A_out ρ₂).flatMap absInKeysOfEntry :=
                List.mem_flatMap.mpr ⟨.loanMut ℓ' ty', h2, by simp [absInKeysOfEntry]⟩
              obtain ⟨_, _, ℓ'₀, hpk', _, _, _, _, _, _, hnsl'⟩ := call_forall₂_mem_left (h6_mut ρ₂) hk2
              cases hpk'; exact absurd hsl (hnsl' e_sl)
          · dsimp only [A_of_ρ] at he'; rw [hmain_eq ρ₂, List.mem_append] at he'
            rcases he' with h1 | h2
            · exact hne_old_all ℓ' (hL_in_entry ρ₂ (.borrowMut ℓ' v) h1 ℓ' (by simp [AbsProjEntry.containsLoan]))
            · rcases h6_out_shape ρ₂ _ h2 with ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h
      · obtain ⟨p, hp, hbp_L, hbp_er⟩ := h_binds_mut ρ' b_in hb_in
        obtain ⟨e_in, he_in_arr⟩ := call_ovsStripPatternsCore_array_of_eraseSlotTy ((her0.trans hb_er_eq).trans hbp_er)
        have hcm := hmut_cm_arr p hp e_in len_arr he_in_arr
        have hL_p_eq : wc₂.L ℓ = wc₁.L p.1 := hL0.trans (hb_loan_eq.trans hbp_L)
        have hU_eq : wc₂.U (wc₂.L ℓ) = wc₁.U (wc₁.L p.1) := by rw [w2_U, m1_U, hL_p_eq]
        refine ⟨fun hUn => ?_, fun n hn => hcm.2.1 n (by rw [← hU_eq]; exact hn),
          fun ℓ₂ e₂ len₂ hm hL => hcm.2.2 ℓ₂ e₂ len₂ hm (by
            rw [← hL_all ℓ₂ (call_hasLoanMutAt_mem_allLoans hm)]; exact hL.trans hL_p_eq),
          hsub4, fun hUn ℓ_s e₁ e₂ len ⟨hℓ_s, hL_s⟩ hU_s heq_s her_s a₁ a₂ hlen_s hcast_s => ?_⟩
        · have hc1 := hcm.1 (by rw [← hU_eq]; exact hUn)
          intro B hB; rcases List.mem_append.mp hB with hB | hB
          · refine ⟨fun ℓ' ty' e_sl he' hsl => ?_, fun ℓ' v τ' e_sl he' hpt hsl => ?_⟩
            · have hℓ' := (mem_allLoans_iff_containsLoan Ω_args ℓ').mpr
                (Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.loanMut ℓ' ty', he', by simp [AbsProjEntry.containsLoan]⟩⟩)))
              rw [hL_all ℓ' hℓ', hL_p_eq]; exact (hc1.1 B hB).1 ℓ' ty' e_sl he' hsl
            · have hℓ' := (mem_allLoans_iff_containsLoan Ω_args ℓ').mpr
                (Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.borrowMut ℓ' v, he', by simp [AbsProjEntry.containsLoan]⟩⟩)))
              rw [hL_all ℓ' hℓ', hL_p_eq]; exact (hc1.1 B hB).2 ℓ' v τ' e_sl he' hpt hsl
          · rw [hAs_eq, List.mem_map] at hB; rcases hB with ⟨ρ₂, _, rfl⟩
            refine ⟨fun ℓ' ty' e_sl he' hsl => ?_, fun ℓ' v τ' e_sl he' hpt hsl => ?_⟩
            · dsimp only [A_of_ρ] at he'; rw [hmain_eq ρ₂, List.mem_append] at he'
              rcases he' with h1 | h2
              · exact absurd h1 (fun hm => (h_in_props ρ₂ (.loanMut ℓ' ty') hm).2.2.2.1 ℓ' ty' rfl)
              · have hk2 : (.loan ℓ', ty') ∈ (matchAbs.A_out ρ₂).flatMap absInKeysOfEntry :=
                  List.mem_flatMap.mpr ⟨.loanMut ℓ' ty', h2, by simp [absInKeysOfEntry]⟩
                obtain ⟨_, _, ℓ'₀, hpk', _, _, _, _, _, _, hnsl'⟩ := call_forall₂_mem_left (h6_mut ρ₂) hk2
                cases hpk'; exact absurd hsl (hnsl' e_sl)
            · dsimp only [A_of_ρ] at he'; rw [hmain_eq ρ₂, List.mem_append] at he'
              rcases he' with h1 | h2
              · obtain ⟨τ_b, h1_eq, _, hm_b, _⟩ := (h_in_props ρ₂ (.borrowMut ℓ' v) h1).2.2.2.2.2 ℓ' v rfl
                subst h1_eq; simp only [SymVal.absBorrowMutPointeeTy?, Option.some.injEq] at hpt; subst hpt
                have hℓ' := hL_in_entry ρ₂ (.borrowMut ℓ' (.ignored τ_b)) h1 ℓ' (by simp [AbsProjEntry.containsLoan])
                rw [hL_all ℓ' hℓ', hL_p_eq]; exact hc1.2.1 ℓ' τ_b e_sl hm_b hsl
              · rcases h6_out_shape ρ₂ _ h2 with ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> cases h
        · have hc1 := hcm.1 (by rw [← hU_eq]; exact hUn)
          dsimp only [slotRes']; rw [if_pos hℓ_s, if_pos hℓ_s, w2_sr, m1_sr ℓ_s]
          rw [w2_U, m1_U, hL_all ℓ_s hℓ_s] at hU_s
          exact hc1.2.2 ℓ_s e₁ e₂ len ⟨hℓ_s, (hL_all ℓ_s hℓ_s).symm.trans (hL_s.trans hL_p_eq)⟩ hU_s heq_s her_s a₁ a₂ hlen_s hcast_s
  have hbag_new_nc : ∀ w ∈ newWands, ∀ p ∈ w.parkedIn, p.isCancelled = false := by
    intro w hw p hp
    simp only [newWands, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hw
    rcases hw with ⟨ρ, hρ, rfl⟩
    exact (callFlatParkedIn_props (A_of_ρ ρ).id 0 _ hp).1
  have hbag_new_ret : ∀ w ∈ newWands, ∀ p ∈ w.retCollected, (wc₂.S.get? (wc₂.L p.1)).isSome = true := by
    intro w hw p hp
    simp only [newWands, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hw
    rcases hw with ⟨ρ, hρ, rfl⟩
    cases hp
  have hbag_new_park : ∀ w ∈ newWands, ∀ p ∈ w.parkedIn, (wc₂.S.get? (wc₂.L p.ℓ_in)).isSome = true := by
    intro w hw p hp
    simp only [newWands, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hw
    rcases hw with ⟨ρ, hρ, rfl⟩
    obtain ⟨_, _, _, ty, hget⟩ := callFlatParkedIn_props (A_of_ρ ρ).id 0 _ hp
    have hmem_z : (.borrowShr p.ℓ_in ty, .shr p.q_in) ∈ (matchAbs.A_in ρ).zip (fs_in ρ) :=
      List.mem_of_getElem? (by simpa using hget)
    have hmem_e : .borrowShr p.ℓ_in ty ∈ matchAbs.A_in ρ := (List.of_mem_zip hmem_z).1
    exact hA_borrowShr_pin (A_of_ρ ρ) (hAs_eq ▸ List.mem_map_of_mem hρ) p.ℓ_in ty
      (by dsimp only [A_of_ρ]; rw [hmain_eq ρ]; exact List.mem_append_left _ hmem_e)
  have hfAbs_free_new : CallShrWandsBag.fAbsFreeCoherent (Ω_args.pushAbsList As_call) F_abs' F_abs_free'
      { wc₂.callShrBag with wands := newWands ++ wc₂.callShrBag.wands } := by
    obtain ⟨hpk2, ⟨hndr2, hrrel2⟩, hf2, hwl2⟩ := hfAbsFree₂
    have hnd_r' : (wc₂.callShrBag.relays.map (·.ℓ_root)).Nodup := hndr2
    have hwl_new : CallShrWandsBag.WandListWf (Ω_args.pushAbsList As_call) (newWands ++ wc₂.callShrBag.wands) wc₂.callShrBag.relays := by
      have haux : ∀ (regs : List RegionVar) (hr : ∀ ρ ∈ regs, ρ ∈ info.outlivesDagOrder),
          regs.Nodup →
          CallShrWandsBag.WandListWf (Ω_args.pushAbsList As_call)
            ((regs.attach.map fun p => mkWand p.1 (hr p.1 p.2)) ++ wc₂.callShrBag.wands) wc₂.callShrBag.relays := by
        intro regs; induction regs with
        | nil => intro _ _; exact call_wandListWf_pushAbsList hwl2
        | cons ρ rs ih =>
          intro hr hnd_r
          rw [List.nodup_cons] at hnd_r
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.cons_append]
          have hih := ih (fun z hz => hr z (.tail _ hz)) hnd_r.2
          have hmρ := hr ρ (.head _)
          have hm_pend : ∀ x, x ∈ pending.filter (·.ρ == ρ) → ∃ sn, .loanShr x.ℓ_root sn ∈ matchAbs.A_out ρ ∧ Ω_args.LoanFresh x.ℓ_root := fun x hx => by
            have hf := List.mem_filter.mp hx
            obtain ⟨sn, hsn⟩ := h6_p_mem x hf.1
            have hxρ : x.ρ = ρ := beq_iff_eq.mp hf.2
            rw [hxρ] at hsn
            exact ⟨sn, hsn, (hns_A_out ρ (.loanShr x.ℓ_root sn) hsn x.ℓ_root (by simp [AbsProjEntry.containsLoan])).1⟩
          have hnd_ret : (((pending.filter (·.ρ == ρ)).map fun x => (x.ℓ_root, (1 : Qp))).map Prod.fst).Nodup := by
            rw [List.map_map]
            exact (call_nodup_flatMap_filter_ℓ_root pending h6_p_ndr [ρ] (List.nodup_singleton _)).sublist (by simp)
          refine ⟨⟨hnd_ret, fun p hp => ?_⟩, fun p hp w' hw' p' hp' => ?_, fun p hp => ?_,
            fun q hq _ => (callFlatParkedIn_props (A_of_ρ ρ).id 0 _ hq).2.1,
            fun q hq hc => absurd ((callFlatParkedIn_props (A_of_ρ ρ).id 0 _ hq).1) (by simp [hc]),
            .nil, fun _ h => by cases h, fun p hp _ => ?_, ?_⟩
          · simp only [mkCallShrRegionWand, List.mem_map] at hp
            rcases hp with ⟨x, hx, rfl⟩
            obtain ⟨sn, hsn, _⟩ := hm_pend x hx
            obtain ⟨_, pin, hpin, _, hsc⟩ := h6_S_pin ρ x.ℓ_root sn hsn
            exact ⟨rfl, pin, hpin, hsc⟩
          · simp only [mkCallShrRegionWand, List.mem_map] at hp
            rcases hp with ⟨x, hx, rfl⟩
            obtain ⟨sn, hsn, hfr_x⟩ := hm_pend x hx
            rcases List.mem_append.mp hw' with hw_n | hw_o
            · simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hw_n
              rcases hw_n with ⟨ρ', hρ', rfl⟩
              simp only [mkCallShrRegionWand, List.mem_map] at hp'
              rcases hp' with ⟨x', hx', rfl⟩
              intro heq
              have hxeq := call_eq_of_mem_nodup_map_ℓ_root h6_p_ndr (List.mem_filter.mp hx').1 (List.mem_filter.mp hx).1 heq
              have h1 : x.ρ = ρ := beq_iff_eq.mp (List.mem_filter.mp hx).2
              have h2 : x'.ρ = ρ' := beq_iff_eq.mp (List.mem_filter.mp hx').2
              rw [hxeq, h1] at h2; exact hnd_r.1 (h2 ▸ hρ')
            · rw [List.mem_map] at *
              have hmem_w : (w'.ownerAid, w'.retLoans, w'.retCollected, w'.parkedIn) ∈
                  wc₁.callShrBag.wands.map fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn) :=
                w2_bw.trans m1_bw ▸ List.mem_map_of_mem hw_o
              rcases List.mem_map.mp hmem_w with ⟨w₁, hw₁, heq_w⟩
              injection heq_w with _ hw1 _ _
              exact (h_bag_loan_evac x.ℓ_root (Or.inr ⟨ρ, .loanShr x.ℓ_root sn, hsn, by simp [AbsProjEntry.containsLoan]⟩)).1 w₁ hw₁ |>.1 p' (hw1 ▸ hp')
          · simp only [mkCallShrRegionWand, List.mem_map] at hp
            rcases hp with ⟨x, hx, rfl⟩
            obtain ⟨sn, hsn, hfr_x⟩ := hm_pend x hx
            refine ⟨fun q hq heq => ?_, fun w' hw' q hq heq => ?_⟩
            · obtain ⟨_, _, _, ty, hget⟩ := callFlatParkedIn_props (A_of_ρ ρ).id 0 _ hq
              have hm_z : (.borrowShr q.ℓ_in ty, .shr q.q_in) ∈ (matchAbs.A_in ρ).zip (fs_in ρ) :=
                List.mem_of_getElem? (by simpa using hget)
              exact hfr_x (heq ▸ hL_in_entry ρ (.borrowShr q.ℓ_in ty) (List.of_mem_zip hm_z).1 q.ℓ_in (by simp [AbsProjEntry.containsLoan]))
            · rcases List.mem_append.mp hw' with hw_n | hw_o
              · simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hw_n
                rcases hw_n with ⟨ρ', _, rfl⟩
                obtain ⟨_, _, _, ty, hget⟩ := callFlatParkedIn_props (A_of_ρ ρ').id 0 _ hq
                have hm_z : (.borrowShr q.ℓ_in ty, .shr q.q_in) ∈ (matchAbs.A_in ρ').zip (fs_in ρ') :=
                  List.mem_of_getElem? (by simpa using hget)
                exact hfr_x (heq ▸ hL_in_entry ρ' (.borrowShr q.ℓ_in ty) (List.of_mem_zip hm_z).1 q.ℓ_in (by simp [AbsProjEntry.containsLoan]))
              · have hmem_w : (w'.ownerAid, w'.retLoans, w'.retCollected, w'.parkedIn) ∈
                    wc₁.callShrBag.wands.map fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn) :=
                  w2_bw.trans m1_bw ▸ List.mem_map_of_mem hw_o
                rcases List.mem_map.mp hmem_w with ⟨w₁, hw₁, heq_w⟩
                injection heq_w with _ _ _ hw3
                exact (h_bag_loan_evac x.ℓ_root (Or.inr ⟨ρ, .loanShr x.ℓ_root sn, hsn, by simp [AbsProjEntry.containsLoan]⟩)).1 w₁ hw₁ |>.2.2 q (hw3 ▸ hq) heq
          · simp only [mkCallShrRegionWand, List.mem_map] at hp
            rcases hp with ⟨x, hx, rfl⟩
            obtain ⟨sn, hsn, _⟩ := hm_pend x hx
            exact Or.inl ⟨A_of_ρ ρ, by simp [SymState.pushAbsList, hAs_eq]; exact Or.inr ⟨ρ, hmρ, rfl⟩, rfl, sn,
              by dsimp only [A_of_ρ]; rw [hmain_eq ρ]; exact List.mem_append_right _ hsn⟩
          · simpa [List.map_map, Function.comp_def] using hih
      exact haux info.outlivesDagOrder (fun _ h => h) hregs_nd
    refine ⟨fun w hw p hp hnc => ?_, ⟨hnd_r', fun r hr => ?_⟩, fun A hA => ?_, hwl_new⟩
    · rcases List.mem_append.mp hw with hw_n | hw_o
      · simp only [newWands, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hw_n
        rcases hw_n with ⟨ρ, hρ, rfl⟩
        obtain ⟨_, haid, _, ty, hget⟩ := callFlatParkedIn_props (A_of_ρ ρ).id 0 _ hp
        have hidx_lt : p.idx < (matchAbs.A_in ρ).length := by
          have hl : p.idx < ((matchAbs.A_in ρ).zip (fs_in ρ)).length :=
            (List.getElem?_eq_some_iff.mp (by simpa using hget)).1
          rw [List.length_zip, hfs_in_len ρ, Nat.min_self] at hl; exact hl
        have hget_in : (matchAbs.A_in ρ)[p.idx]? = some (.borrowShr p.ℓ_in ty) := by
          have hg := List.getElem?_eq_some_iff.mpr ⟨by rw [← hfs_in_len ρ]; exact hidx_lt, by
            have := List.getElem?_eq_some_iff.mp (by simpa using hget)
            simpa [List.getElem_zip] using congrArg Prod.fst this.2⟩
          exact hg
        refine ⟨A_of_ρ ρ, by simp [SymState.pushAbsList, hAs_eq]; exact Or.inr ⟨ρ, hρ, rfl⟩, haid, ty, ?_⟩
        dsimp only [A_of_ρ]; rw [hmain_eq ρ, List.getElem?_append_left hidx_lt]; exact hget_in
      · obtain ⟨A, hA, hid, ty, he⟩ := hpk2 w hw_o p hp hnc
        exact ⟨A, by simp [SymState.pushAbsList, hA], hid, ty, he⟩
    · obtain ⟨hno_r, hsum_r⟩ := hrrel2 r hr
      have hcanc_new : ({ wc₂.callShrBag with wands := newWands ++ wc₂.callShrBag.wands } : CallShrWandsBag T GF Eff pc wc₂.S wc₂.L γt).cancelledFracSym r.ℓ_root =
          wc₂.callShrBag.cancelledFracSym r.ℓ_root :=
        (call_callShrWandsBag_pushList wc₂.callShrBag newWands).2.1 hbag_new_nc r.ℓ_root
      refine ⟨fun hcon => ?_, by rw [hcanc_new]; exact hsum_r⟩
      rw [SymState.containsLoan_pushAbsList] at hcon
      rcases hcon with h1 | ⟨A, hA, hce⟩
      · exact hno_r h1
      · rw [hAs_eq, List.mem_map] at hA; rcases hA with ⟨ρ, _, rfl⟩
        obtain ⟨e, he, hcl⟩ := List.any_eq_true.mp hce
        dsimp only [A_of_ρ] at he; rw [hmain_eq ρ, List.mem_append] at he
        rcases he with h1 | h2
        · exact hno_r ((mem_allLoans_iff_containsLoan Ω_args r.ℓ_root).mp (hL_in_entry ρ e h1 r.ℓ_root hcl))
        · have hmem_r : (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot) ∈
              wc₁.callShrBag.relays.map fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot) :=
            w2_br.trans m1_br ▸ List.mem_map_of_mem hr
          rcases List.mem_map.mp hmem_r with ⟨r₁, hr₁, heq_r⟩; injection heq_r with hr1
          exact (h_bag_loan_evac r.ℓ_root (Or.inr ⟨ρ, e, h2, hcl⟩)).2.1 r₁ hr₁ hr1.symm
    · simp only [SymState.pushAbsList, List.mem_append] at hA
      rcases hA with hA | hA
      · obtain ⟨hnop, hl1, hl2, hloop⟩ := hf2 A hA
        rw [hF_old A hA, hF_free_old A hA]
        refine ⟨hnop, hl1, hl2, fun idx e he => ?_⟩
        have h0 := hloop idx e he
        cases e with
        | borrowShr ℓ_in _ =>
          have hpk_zero : (newWands.flatMap fun w => w.parkedIn.map fun p =>
              if !p.isCancelled && (p.aid == A.id) && (p.idx == idx) then p.q_in.val else (0 : Rat)).sum = 0 := by
            apply call_rat_sum_map_zero; intro x hx
            simp only [newWands, List.mem_flatMap, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
            rcases hx with ⟨w, ⟨ρ, hρ, rfl⟩, p, hp, rfl⟩
            have haid_ne : p.aid ≠ A.id := by
              rw [(callFlatParkedIn_props (A_of_ρ ρ).id 0 _ hp).2.1]
              intro heq; exact hfr (A_of_ρ ρ) (hAs_eq ▸ List.mem_map_of_mem hρ) ⟨A, hA, heq.symm⟩
            simp [beq_false_of_ne haid_ne]
          have hpk_eq : ({ wc₂.callShrBag with wands := newWands ++ wc₂.callShrBag.wands } : CallShrWandsBag T GF Eff pc wc₂.S wc₂.L γt).parkedActiveFracAt A.id idx =
              wc₂.callShrBag.parkedActiveFracAt A.id idx := by
            unfold CallShrWandsBag.parkedActiveFracAt; dsimp only; rw [List.flatMap_append, List.sum_append, hpk_zero, Rat.zero_add]
          refine ⟨fun w hw p hp hnc ha hi => ?_, by rw [hpk_eq]; exact h0.2⟩
          rcases List.mem_append.mp hw with hw_n | hw_o
          · simp only [newWands, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hw_n
            rcases hw_n with ⟨ρ, hρ, rfl⟩
            exfalso; have haid := (callFlatParkedIn_props (A_of_ρ ρ).id 0 _ hp).2.1
            exact hfr (A_of_ρ ρ) (hAs_eq ▸ List.mem_map_of_mem hρ) ⟨A, hA, haid ▸ ha⟩
          · exact h0.1 w hw_o p hp hnc ha hi
        | _ => exact h0
      · rw [hAs_eq, List.mem_map] at hA; rcases hA with ⟨ρ, hρ, rfl⟩
        have hl1 : (F_abs' (A_of_ρ ρ).id).length = (A_of_ρ ρ).entries.length := by
          dsimp only [F_abs', A_of_ρ, fs_in_out]; rw [hfind_ρ ρ hρ, hmain_eq ρ, List.length_append, List.length_append, hfs_in_len ρ, List.length_replicate]
        have hl2 : (F_abs_free' (A_of_ρ ρ).id).length = (A_of_ρ ρ).entries.length := by
          dsimp only [F_abs_free', A_of_ρ, fs_in_out_free, fs_in_parked]
          rw [hfind_ρ ρ hρ, hmain_eq ρ, List.length_append, List.length_append, List.length_map, List.length_zip, hfs_in_len ρ, Nat.min_self, List.length_replicate]
        have hnop : ∀ f ∈ F_abs' (A_of_ρ ρ).id, f ≠ .parked := by
          dsimp only [F_abs', fs_in_out]; rw [hfind_ρ ρ hρ]
          intro f hf; rcases List.mem_append.mp hf with h1 | h2
          · obtain ⟨n, hn, hget_f⟩ := List.mem_iff_getElem.mp h1
            have hn' : n < (matchAbs.A_in ρ).length := hfs_in_len ρ ▸ hn
            have hm_z : ((matchAbs.A_in ρ)[n], (fs_in ρ)[n]) ∈ (matchAbs.A_in ρ).zip (fs_in ρ) :=
              List.mem_iff_getElem.mpr ⟨n, by simp [hfs_in_len ρ, hn'], by simp [List.getElem_zip]⟩
            rcases call_callArgsToAbsList_flat_entries hflatIn matchAbs.hargs_abs ρ _ (List.getElem_mem hn') with ⟨ℓ, τ, he_eq⟩ | ⟨ℓ, τ, he_eq⟩
            · obtain ⟨q, hq⟩ := (h_in_zip ρ _ _ hm_z).1 ℓ τ he_eq
              rw [← hget_f, hq]; intro h; cases h
            · have hf_n := (h_in_zip ρ _ _ hm_z).2 ℓ (.ignored τ) he_eq
              rw [← hget_f, hf_n]; intro h; cases h
          · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h2; intro h; cases h
        refine ⟨hnop, hl1, hl2, fun idx e he => ?_⟩
        dsimp only [F_abs', F_abs_free', fs_in_out, fs_in_out_free]; rw [hfind_ρ ρ hρ]
        by_cases hlt : idx < (matchAbs.A_in ρ).length
        · have he_in : (matchAbs.A_in ρ)[idx]? = some e := by
            have := he; dsimp only [A_of_ρ] at this; rw [hmain_eq ρ, List.getElem?_append_left hlt] at this; exact this
          have hm_e : e ∈ matchAbs.A_in ρ := List.mem_of_getElem? he_in
          have hlt_f : idx < (fs_in ρ).length := hfs_in_len ρ ▸ hlt
          have hz_get : ((matchAbs.A_in ρ).zip (fs_in ρ))[idx]? = some (e, (fs_in ρ)[idx]) :=
            List.getElem?_eq_some_iff.mpr ⟨by simp [hfs_in_len ρ, hlt], by obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp he_in; simp [List.getElem_zip, hget]⟩
          have hm_z : (e, (fs_in ρ)[idx]) ∈ (matchAbs.A_in ρ).zip (fs_in ρ) := List.mem_of_getElem? hz_get
          rcases call_callArgsToAbsList_flat_entries hflatIn matchAbs.hargs_abs ρ e hm_e with ⟨ℓ_in, ty_in, rfl⟩ | ⟨ℓ_m, ty_m, rfl⟩
          · obtain ⟨q_tot, hq_tot⟩ := (h_in_zip ρ (.borrowShr ℓ_in ty_in) (fs_in ρ)[idx] hm_z).1 ℓ_in ty_in rfl
            have hF_idx : (fs_in ρ ++ fs_out ρ)[idx]? = some (.shr q_tot) := by
              rw [List.getElem?_append_left hlt_f, List.getElem?_eq_some_iff]; exact ⟨hlt_f, hq_tot⟩
            have hFf_idx : (fs_in_parked ρ ++ fs_out ρ)[idx]? = some .parked := by
              have hlt_p : idx < (fs_in_parked ρ).length := by
                dsimp only [fs_in_parked]; rw [List.length_map, List.length_zip, hfs_in_len ρ, Nat.min_self]; exact hlt
              rw [List.getElem?_append_left hlt_p]; simp only [fs_in_parked, List.getElem?_map, hz_get, Option.map_some, callFlatParkFrac]
            have hpk_at : ({ wc₂.callShrBag with wands := newWands ++ wc₂.callShrBag.wands } : CallShrWandsBag T GF Eff pc wc₂.S wc₂.L γt).parkedActiveFracAt (A_of_ρ ρ).id idx =
                q_tot.val := by
              have ho : (wc₂.callShrBag.wands.flatMap fun w => w.parkedIn.map fun p =>
                  if !p.isCancelled && (p.aid == (A_of_ρ ρ).id) && (p.idx == idx) then p.q_in.val else (0 : Rat)).sum = 0 := by
                apply call_rat_sum_map_zero; intro x hx
                simp only [List.mem_flatMap, List.mem_map] at hx
                rcases hx with ⟨w, hw, p, hp, rfl⟩
                by_cases hnc : p.isCancelled = false
                · obtain ⟨B, hB, hid, _⟩ := hpk2 w hw p hp hnc
                  have hne : p.aid ≠ (A_of_ρ ρ).id := fun heq =>
                    hfr (A_of_ρ ρ) (hAs_eq ▸ List.mem_map_of_mem hρ) ⟨B, hB, hid.symm.trans heq⟩
                  simp [beq_false_of_ne hne]
                · simp [hnc]
              have hnw : ∀ (regs : List RegionVar) (hr : ∀ r ∈ regs, r ∈ info.outlivesDagOrder),
                  regs.Nodup →
                  ((regs.attach.map fun p => mkWand p.1 (hr p.1 p.2)).flatMap fun w => w.parkedIn.map fun p =>
                    if !p.isCancelled && (p.aid == (A_of_ρ ρ).id) && (p.idx == idx) then p.q_in.val else (0 : Rat)).sum =
                  if ρ ∈ regs then q_tot.val else (0 : Rat) := by
                intro regs; induction regs with
                | nil => intro _ _; rfl
                | cons r rs ih =>
                  intro hr hnd_r
                  rw [List.nodup_cons] at hnd_r
                  simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.flatMap_cons, List.sum_append]
                  have hih := ih (fun z hz => hr z (.tail _ hz)) hnd_r.2
                  simp only [List.map_map, Function.comp_def] at hih; rw [hih]
                  have hcur := callFlatParkedIn_sum_at (A_of_ρ r).id (A_of_ρ ρ).id idx 0 ((matchAbs.A_in r).zip (fs_in r))
                  dsimp only [mkWand, mkCallShrRegionWand] at hcur ⊢
                  rw [hcur]
                  by_cases heq : r = ρ
                  · subst heq
                    simp only [List.mem_cons, true_or, ↓reduceIte, beq_self_eq_true, Nat.zero_le, decide_true, Bool.and_self,
                      Nat.sub_zero, hz_get, hq_tot, if_neg hnd_r.1, Rat.add_zero]
                  · have hne_id : (A_of_ρ ρ).id ≠ (A_of_ρ r).id := fun h => heq (hmain_inj r (hr r (.head _)) ρ hρ h.symm)
                    simp only [List.mem_cons, heq, false_or, beq_false_of_ne hne_id, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Rat.zero_add]
              unfold CallShrWandsBag.parkedActiveFracAt; dsimp only [newWands]
              rw [List.flatMap_append, List.sum_append, ho, Rat.add_zero, hnw info.outlivesDagOrder (fun _ h => h) hregs_nd, if_pos hρ]
            refine ⟨fun w hw p hp hnc ha hi => ?_, Or.inr ⟨call_rat_pos_of_qp q_tot (by rw [hpk_at]; exact q_tot.2), q_tot, hF_idx, Or.inl ⟨hFf_idx, hpk_at.symm⟩⟩⟩
            rcases List.mem_append.mp hw with hw_n | hw_o
            · simp only [newWands, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hw_n
              rcases hw_n with ⟨r, hr, rfl⟩
              have haid := (callFlatParkedIn_props (A_of_ρ r).id 0 _ hp).2.1
              have hr_eq : r = ρ := hmain_inj r hr ρ hρ (haid.symm.trans ha)
              subst hr_eq
              obtain ⟨_, _, _, ty₀, hget₀⟩ := callFlatParkedIn_props (A_of_ρ r).id 0 _ hp
              rw [hi] at hget₀; simp only [Nat.sub_zero, hz_get, Option.some.injEq, Prod.mk.injEq] at hget₀
              cases hget₀.1; rfl
            · obtain ⟨B, hB, hid, _⟩ := hpk2 w hw_o p hp hnc
              exact absurd (hid.symm.trans ha) fun h => hfr (A_of_ρ ρ) (hAs_eq ▸ List.mem_map_of_mem hρ) ⟨B, hB, h⟩
          · rw [List.getElem?_append_left hlt_f, List.getElem?_append_left (by
              dsimp only [fs_in_parked]; rw [List.length_map, List.length_zip, hfs_in_len ρ, Nat.min_self]; exact hlt)]
            dsimp only [fs_in_parked]; rw [List.getElem?_map, hz_get]; dsimp only [Option.map_some, callFlatParkFrac]
            have hf_n := (h_in_zip ρ _ _ hm_z).2 ℓ_m (.ignored ty_m) rfl
            rw [List.getElem?_eq_some_iff.mpr ⟨hlt_f, hf_n⟩, hf_n]
        · have hge : (matchAbs.A_in ρ).length ≤ idx := Nat.le_of_not_lt hlt
          have he_out : (matchAbs.A_out ρ)[idx - (matchAbs.A_in ρ).length]? = some e := by
            have := he; dsimp only [A_of_ρ] at this; rw [hmain_eq ρ, List.getElem?_append_right hge] at this; exact this
          have hm_e : e ∈ matchAbs.A_out ρ := List.mem_of_getElem? he_out
          have hge_f : (fs_in ρ).length ≤ idx := hfs_in_len ρ ▸ hge
          have hge_p : (fs_in_parked ρ).length ≤ idx := by
            dsimp only [fs_in_parked]; rw [List.length_map, List.length_zip, hfs_in_len ρ, Nat.min_self]; exact hge
          have heq_f : (fs_in_parked ρ ++ fs_out ρ)[idx]? = (fs_in ρ ++ fs_out ρ)[idx]? := by
            rw [List.getElem?_append_right hge_p, List.getElem?_append_right hge_f,
              show (fs_in_parked ρ).length = (matchAbs.A_in ρ).length by
                dsimp only [fs_in_parked]; rw [List.length_map, List.length_zip, hfs_in_len ρ, Nat.min_self],
              hfs_in_len ρ]
          rcases h6_out_shape ρ e hm_e with ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;> exact heq_f
  have hcanEnd : ∀ A ∈ As_call, A.canEnd = true := fun A hA => by
    rw [hAs_eq, List.mem_map] at hA; rcases hA with ⟨_, _, rfl⟩; rfl
  ihave Hcore_in : CharonStateCoreBody (sc := sc) γt γf fr₀ Ω_args env₁_mid wc₂ $$
      [Hloc Han Hpoly HanM Hdag₂ HshrDag₂ Hbag₂ Hstat₂ Hdyn₂ Hcomp₂ Hret₂]
  · unfold CharonStateCoreBody
    isplitr; · ipureintro; exact hcoh₂
    isplitr; · ipureintro; exact hinj₂
    isplitr; · ipureintro; exact ⟨hwire₂, hpin₂, huns₂, hsbLeaf₂, hsymBf₂, hfAbsFree₂⟩
    isplitr; · iexact Hsglob
    isplitl [Hloc]; · iexact Hloc
    isplitl [Han]; · iexact Han
    isplitl [Hpoly]; · iexact Hpoly
    isplitl [HanM]; · iexact HanM
    isplitr; · iexact Hbdp
    isplitl [Hdag₂]
    · unfold InterpAbsDag; isplitr
      · ipureintro; exact hdag₂
      · iexact Hdag₂
    isplitl [HshrDag₂]
    · unfold InterpAbsShrDagEager; isplitr
      · ipureintro; exact ⟨hshr₂_nd, hshr₂_mem, hshr₂_fr⟩
      · iexact HshrDag₂
    iframe Hbag₂ Hstat₂ Hdyn₂ Hcomp₂ Hlb₂ Hret₂
  have Hstep := CharonStateInterpBody_pushCallDag sc γt γf fr₀ Ω_preArgs Ω_args env₁_mid env_call wc₂ wit₀ As_call
    pending newWands F_abs' F_abs_free' h_args_abs hnd_id hfr hcanEnd hno_ext_par hno_old_par hpar_old_exist
    hA_ent_props hA_in_origin hA_sym_coh hA_ext_mut_old hinj₀ hsub_pre_root hsub_pre_nonStat hL_pre_root
    hA_shrLoanSnap hA_mut_compat hA_mut_disj hA_loan_fresh hA_borrowShr_pin hA_shr_pin
    hF_old hF_free_old hbag_new_nc hbag_new_ret hbag_new_park hfAbs_free_new
    h_env_call_io.1 h_env_call_io.2 h_env_call_vals h_env_call_backs_old
    (fun aid haid => by
      have haid_o : Ω_args.AbsIdFresh aid := fun ⟨B, hB, hid⟩ => haid ⟨B, by simp [SymState.pushAbsList, hB], hid⟩
      have hne_call : ∀ ρ ∈ info.outlivesDagOrder, (lookupDagAbsId? matchAbs.mainPairs ρ).getD 0 ≠ aid := fun ρ hρ heq =>
        haid ⟨A_of_ρ ρ, by simp [SymState.pushAbsList, hAs_eq]; exact Or.inr ⟨ρ, hρ, rfl⟩, heq⟩
      have hback_old := hdag₂.2.2.2.2.2.2.1 aid haid_o
      dsimp only [env_call]; split
      · exact (call_registerCallBacksAux_backs_other info matchAbs.mainPairs matchAbs.pipePairs
          matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out argVals v_ret hni
          info.outlivesDagOrder _ _ aid hne_call).trans hback_old
      · exact hback_old)
    hL_wit0 hS_wit0 hL_snap_wit0 hΓ_snap_wit0 hS_snap_wit0 hSymB_snap_wit0 hL_abs0 hS_abs0 habs0_ns hloc0_ns
    hL_alias_zero (w2_GB.trans (m1_GB.trans w1_GB))
    (w2_cs.trans (m1_cs.trans w1_cs))
    (w2_srq.trans (m1_srq.trans w1_srq))
    (w2_ls.trans (m1_ls.trans w1_ls))
    (fun ℓ => (w2_bc ℓ).trans ((m1_bc ℓ).trans (w1_bc ℓ)))
    h_loc_hosted_sn hpend_mem hpend_cov h6_p_ndr hpend_absSide_fr hpend_canc0 hpend_disj_old hpend_disj_loc
    hsum_phys_eq hsum_sym_eq hres_sym_eq hpend_sym_zero hSymB_mid hSym_br_eq
    hqret0 hlocSide0 (w2_lsd.trans (m1_lsd.trans w1_lsd)) habsSide0 (w2_asd.trans (m1_asd.trans w1_asd))
    (w2_ba.trans (m1_ba.trans w1_ba))
  icases Hstep $$ Hcore_in HAs_dag HAs_shr HnewW Htoks_p Hled0 Habs0 with
    ⟨%wc_mid, %ledger_mid, %absLedger_mid, %⟨hL_m, hΓ_m, hΓB_m, hS_m, _, _, _, _, _, hsn_m, hlm_sn, hqr_m, hls_m, has_m, hp_ex⟩,
     Hcore_m, Hled_m, Habs_m⟩
  iexists wc_mid, ledger_mid, absLedger_mid
  isplitr
  · ipureintro; exact ⟨hL_m, hΓ_m, hΓB_m, hS_m, hsn_m, hlm_sn, hqr_m, hls_m, has_m, hp_ex⟩
  iframe Hcore_m Hled_m Habs_m
where
  call_rat_pos_of_qp (q : Qp) {r : Rat} (hr : r = q.val) : 0 < r := hr ▸ q.2
  call_hasLoanMutAt_mem_allLoans {Ω : SymState} {ℓ : LLBC.Loan} {ty : SymTy}
      (hm : hasLoanMutAt Ω ℓ ty) : ℓ ∈ Ω.allLoans := by
    rw [mem_allLoans_iff_containsLoan]
    rcases hm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩
    · exact Or.inl ⟨x, v, hx, by clear hx; induction hv with
        | loanMut => simp [SymVal.containsLoan]
        | borrowMut _ ih | loanShr _ ih | box _ ih => simp [SymVal.containsLoan, ih]
        | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
          simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, hf, ih⟩⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, by clear hu; induction hv with
        | loanMut => simp [SymVal.containsLoan]
        | borrowMut _ ih | loanShr _ ih | box _ ih => simp [SymVal.containsLoan, ih]
        | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
          simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, hf, ih⟩⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, by
        rcases hsub with rfl | ⟨ℓ', v, rfl, hv⟩ | ⟨ℓ', v, rfl, hv⟩
        · simp [AbsProjEntry.containsLoan]
        · simp [AbsProjEntry.containsLoan]; induction hv with
          | loanMut => simp [SymVal.containsLoan]
          | borrowMut _ ih | loanShr _ ih | box _ ih => simp [SymVal.containsLoan, ih]
          | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
            simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, hf, ih⟩
        · simp [AbsProjEntry.containsLoan]; induction hv with
          | loanMut => simp [SymVal.containsLoan]
          | borrowMut _ ih | loanShr _ ih | box _ ih => simp [SymVal.containsLoan, ih]
          | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
            simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, hf, ih⟩⟩⟩))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem call_symVal_containsLoanShr_plug_loanShr {ℓ : LLBC.Loan} {sn : SymVal} :
    ∀ (C : SymValCtx), (C.plug (.loanShr ℓ sn)).containsLoanShr ℓ = true
  | .hole => by simp [SymValCtx.plug, SymVal.containsLoanShr]
  | .box C | .borrowMut _ C => by
    simpa [SymValCtx.plug, SymVal.containsLoanShr] using call_symVal_containsLoanShr_plug_loanShr C
  | .loanShr _ C => by
    simp [SymValCtx.plug, SymVal.containsLoanShr, call_symVal_containsLoanShr_plug_loanShr C]
  | .tuple pre C post | .variant _ _ _ pre C post | .array _ pre C post | .slice _ pre C post => by
    simp only [SymValCtx.plug, SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨C.plug (.loanShr ℓ sn), by simp, call_symVal_containsLoanShr_plug_loanShr C⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem call_flat_list_plug_subst {w : SymVal} {pre pre' post post' : List SymVal}
    {C₁ C₁' : SymValCtx} {v₁ v₂ : SymVal}
    (ih : C₁'.plug w = C₁.plug v₁ → ∃ C₁'' : SymValCtx, C₁''.plug w = C₁.plug v₂)
    (hlist : pre' ++ C₁'.plug w :: post' = pre ++ C₁.plug v₁ :: post) :
    ∃ (pre'' : List SymVal) (C₁'' : SymValCtx) (post'' : List SymVal),
      pre'' ++ C₁''.plug w :: post'' = pre ++ C₁.plug v₂ :: post := by
  rcases Nat.lt_trichotomy pre'.length pre.length with hlt | heql | _
  · obtain ⟨⟨pre'', x, mid⟩, hs⟩ := Option.isSome_iff_exists.mp (ovs_splitListAt?_isSome_of_lt pre pre'.length hlt)
    obtain ⟨rfl, hlen⟩ := splitListAt?_eq_some_iff.mp hs
    have hlist' : pre' ++ C₁'.plug w :: post' = pre'' ++ x :: (mid ++ C₁.plug v₁ :: post) := by
      simpa [List.append_assoc] using hlist
    obtain ⟨rfl, hmid, _⟩ := append_cons_inj_of_length_eq hlen.symm hlist'
    exact ⟨pre', C₁', mid ++ C₁.plug v₂ :: post, by simp [List.append_assoc, hmid]⟩
  · obtain ⟨_, hm, _⟩ := append_cons_inj_of_length_eq heql hlist
    obtain ⟨C₁'', h''⟩ := ih hm
    exact ⟨pre, C₁'', post, by simp [h'']⟩
  · have hs' := congrArg List.length hlist
    have hk : pre'.length - pre.length - 1 < post.length := by simp at hs'; omega
    obtain ⟨⟨mid, x, post''⟩, hs⟩ := Option.isSome_iff_exists.mp (ovs_splitListAt?_isSome_of_lt post _ hk)
    obtain ⟨rfl, hlen⟩ := splitListAt?_eq_some_iff.mp hs
    have hlist' : pre' ++ C₁'.plug w :: post' = (pre ++ C₁.plug v₁ :: mid) ++ x :: post'' := by
      simpa [List.append_assoc] using hlist
    obtain ⟨_, hmid, rfl⟩ := append_cons_inj_of_length_eq (by simp [hlen]; omega) hlist'
    exact ⟨pre ++ C₁.plug v₂ :: mid, C₁', post', by simp [List.append_assoc, hmid]⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem call_symValCtx_plug_loanShr_subst
    {ℓ : LLBC.Loan} {sn : SymVal} (v₁ v₂ : SymVal)
    (h1 : v₁.containsLoanShr ℓ = false) :
    ∀ (C C' : SymValCtx), C.insideLoanShr = false → C'.plug (.loanShr ℓ sn) = C.plug v₁ →
      ∃ C'' : SymValCtx, C''.plug (.loanShr ℓ sn) = C.plug v₂ := by
  intro C; induction C with
  | hole =>
    intro C' _ heq; exfalso
    have hcm := call_symVal_containsLoanShr_plug_loanShr (ℓ := ℓ) (sn := sn) C'
    rw [heq] at hcm; simp only [SymValCtx.plug] at hcm; rw [h1] at hcm; cases hcm
  | box C₁ ih =>
    intro C' hns heq; cases C' with
    | box C₁' =>
      obtain ⟨C₁'', h''⟩ := ih C₁' hns (SymVal.box.inj heq)
      exact ⟨.box C₁'', by simp [SymValCtx.plug, h'']⟩
    | _ => cases heq
  | borrowMut ℓ' C₁ ih =>
    intro C' hns heq; cases C' with
    | borrowMut ℓ'' C₁' =>
      injection heq with rfl h_in
      obtain ⟨C₁'', h''⟩ := ih C₁' hns h_in
      exact ⟨.borrowMut ℓ' C₁'', by simp [SymValCtx.plug, h'']⟩
    | _ => cases heq
  | loanShr _ _ _ =>
    intro _ hns _; simp [SymValCtx.insideLoanShr] at hns
  | tuple pre C₁ post ih =>
    intro C' hns heq; cases C' with
    | tuple pre' C₁' post' =>
      obtain ⟨p, c, q, hq⟩ := call_flat_list_plug_subst (ih C₁' hns) (SymVal.tuple.inj heq)
      exact ⟨.tuple p c q, by simp [SymValCtx.plug, hq]⟩
    | _ => cases heq
  | variant tyId vid disc pre C₁ post ih =>
    intro C' hns heq; cases C' with
    | variant tyId' vid' disc' pre' C₁' post' =>
      injection heq with rfl rfl rfl hlist
      obtain ⟨p, c, q, hq⟩ := call_flat_list_plug_subst (ih C₁' hns) hlist
      exact ⟨.variant tyId vid disc p c q, by simp [SymValCtx.plug, hq]⟩
    | _ => cases heq
  | array elemTy pre C₁ post ih =>
    intro C' hns heq; cases C' with
    | array elemTy' pre' C₁' post' =>
      injection heq with rfl hlist
      obtain ⟨p, c, q, hq⟩ := call_flat_list_plug_subst (ih C₁' hns) hlist
      exact ⟨.array elemTy p c q, by simp [SymValCtx.plug, hq]⟩
    | _ => cases heq
  | slice elemTy pre C₁ post ih =>
    intro C' hns heq; cases C' with
    | slice elemTy' pre' C₁' post' =>
      injection heq with rfl hlist
      obtain ⟨p, c, q, hq⟩ := call_flat_list_plug_subst (ih C₁' hns) hlist
      exact ⟨.slice elemTy p c q, by simp [SymValCtx.plug, hq]⟩
    | _ => cases heq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem call_symHole_write?_bot_loanShr {Ω Ω' : SymState}
    {h_w : SymHole} {v : SymVal} {τ : SymTy}
    (hns : h_w.insideLoanShr = false) (hr : h_w.read? Ω = some v)
    (hnl : v.hasLoans = false) (hw : h_w.write? Ω (.bot τ) = some Ω') :
    ∀ ℓ sn, (∃ h : SymHole, h.read? Ω' = some (.loanShr ℓ sn)) ↔
      (∃ h : SymHole, h.read? Ω = some (.loanShr ℓ sn)) := fun ℓ sn => by
  constructor
  · rintro ⟨h', hr'⟩
    cases h_w with
    | localHole x C =>
      have hloc' : Ω'.getLocal? x = some (.live (C.plug (.bot τ))) := by
        have := SymHole.read?_write?_same hw; simp only [SymHole.read?] at this
        cases hg : Ω'.getLocal? x <;> simp [hg] at this; rename_i sl; cases sl <;> simp at this
        rw [SymValCtx.extract?_eq_some_iff] at this; simp [this]
      have hloc : Ω.getLocal? x = some (.live (C.plug v)) := by
        simp only [SymHole.read?] at hr
        cases hg : Ω.getLocal? x <;> simp [hg] at hr; rename_i sl; cases sl <;> simp at hr
        rw [SymValCtx.extract?_eq_some_iff] at hr; simp [hr]
      cases h' with
      | anonHole u C' => rw [SymHole.read?_write?_anon_of_local hw] at hr'; exact ⟨.anonHole u C', hr'⟩
      | localHole y C' =>
        by_cases hy : x = y
        · subst hy
          simp only [SymHole.read?, hloc'] at hr'
          rw [SymValCtx.extract?_eq_some_iff] at hr'
          obtain ⟨C'', h''⟩ := call_symValCtx_plug_loanShr_subst (.bot τ) v
            (by simp [SymVal.containsLoanShr]) C C' hns hr'.symm
          refine ⟨.localHole x C'', ?_⟩
          simp [SymHole.read?, hloc, ← h'', SymValCtx.extract?_plug]
        · rw [SymHole.read?_write?_ne_local hy hw] at hr'; exact ⟨.localHole y C', hr'⟩
    | anonHole u C =>
      have han' : Ω'.getAnon? u = some (C.plug (.bot τ)) := by
        have := SymHole.read?_write?_same hw; simp only [SymHole.read?] at this
        cases hg : Ω'.getAnon? u <;> simp [hg] at this
        rw [SymValCtx.extract?_eq_some_iff] at this; simp [this]
      have han : Ω.getAnon? u = some (C.plug v) := by
        simp only [SymHole.read?] at hr
        cases hg : Ω.getAnon? u <;> simp [hg] at hr
        rw [SymValCtx.extract?_eq_some_iff] at hr; simp [hr]
      cases h' with
      | localHole y C' => rw [SymHole.read?_write?_local_of_anon hw] at hr'; exact ⟨.localHole y C', hr'⟩
      | anonHole u' C' =>
        by_cases hu : u = u'
        · subst hu
          simp only [SymHole.read?, han'] at hr'
          rw [SymValCtx.extract?_eq_some_iff] at hr'
          obtain ⟨C'', h''⟩ := call_symValCtx_plug_loanShr_subst (.bot τ) v
            (by simp [SymVal.containsLoanShr]) C C' hns hr'.symm
          refine ⟨.anonHole u C'', ?_⟩
          simp [SymHole.read?, han, ← h'', SymValCtx.extract?_plug]
        · rw [SymHole.read?_write?_ne_anon hu hw] at hr'; exact ⟨.anonHole u' C', hr'⟩
  · rintro ⟨h', hr'⟩
    cases h_w with
    | localHole x C =>
      have hloc' : Ω'.getLocal? x = some (.live (C.plug (.bot τ))) := by
        have := SymHole.read?_write?_same hw; simp only [SymHole.read?] at this
        cases hg : Ω'.getLocal? x <;> simp [hg] at this; rename_i sl; cases sl <;> simp at this
        rw [SymValCtx.extract?_eq_some_iff] at this; simp [this]
      have hloc : Ω.getLocal? x = some (.live (C.plug v)) := by
        simp only [SymHole.read?] at hr
        cases hg : Ω.getLocal? x <;> simp [hg] at hr; rename_i sl; cases sl <;> simp at hr
        rw [SymValCtx.extract?_eq_some_iff] at hr; simp [hr]
      cases h' with
      | anonHole u C' => rw [← SymHole.read?_write?_anon_of_local hw] at hr'; exact ⟨.anonHole u C', hr'⟩
      | localHole y C' =>
        by_cases hy : x = y
        · subst hy
          simp only [SymHole.read?, hloc] at hr'
          rw [SymValCtx.extract?_eq_some_iff] at hr'
          obtain ⟨C'', h''⟩ := call_symValCtx_plug_loanShr_subst v (.bot τ)
            (call_symVal_containsLoanShr_false_of_hasLoans_false hnl) C C' hns hr'.symm
          refine ⟨.localHole x C'', ?_⟩
          simp [SymHole.read?, hloc', ← h'', SymValCtx.extract?_plug]
        · rw [← SymHole.read?_write?_ne_local hy hw] at hr'; exact ⟨.localHole y C', hr'⟩
    | anonHole u C =>
      have han' : Ω'.getAnon? u = some (C.plug (.bot τ)) := by
        have := SymHole.read?_write?_same hw; simp only [SymHole.read?] at this
        cases hg : Ω'.getAnon? u <;> simp [hg] at this
        rw [SymValCtx.extract?_eq_some_iff] at this; simp [this]
      have han : Ω.getAnon? u = some (C.plug v) := by
        simp only [SymHole.read?] at hr
        cases hg : Ω.getAnon? u <;> simp [hg] at hr
        rw [SymValCtx.extract?_eq_some_iff] at hr; simp [hr]
      cases h' with
      | localHole y C' => rw [← SymHole.read?_write?_local_of_anon hw] at hr'; exact ⟨.localHole y C', hr'⟩
      | anonHole u' C' =>
        by_cases hu : u = u'
        · subst hu
          simp only [SymHole.read?, han] at hr'
          rw [SymValCtx.extract?_eq_some_iff] at hr'
          obtain ⟨C'', h''⟩ := call_symValCtx_plug_loanShr_subst v (.bot τ)
            (call_symVal_containsLoanShr_false_of_hasLoans_false hnl) C C' hns hr'.symm
          refine ⟨.anonHole u C'', ?_⟩
          simp [SymHole.read?, han', ← h'', SymValCtx.extract?_plug]
        · rw [← SymHole.read?_write?_ne_anon hu hw] at hr'; exact ⟨.anonHole u' C', hr'⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem call_evalPlaceExprAtRange_hosted_sn
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} :
    ∀ (n : Nat) {s₀ s₁ : SymId} {Ω : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {Ω' : SymState} {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)},
      EvalPlaceExprAtRange krate ctx sglob opaqueAdts n s₀ s₁ Ω pl sp Ω' it →
      ∀ ℓ sn, (∃ h : SymHole, h.read? Ω' = some (.loanShr ℓ sn)) ↔
        (∃ h : SymHole, h.read? Ω = some (.loanShr ℓ sn))
  | 0, _, _, _, _, _, _, _, h => False.elim h
  | n + 1, s₀, s₁, Ω, pl, sp, Ω', it, h => by
    have hOp : ∀ {a b : SymId} {Ω₁ : SymState} {op : Operand} {v : SymVal} {τ : SymTy} {Ω₂ : SymState}
        {it' : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)},
        EvalOperandWithRange krate opaqueAdts ctx sglob
          (EvalPlaceExprAtRange krate ctx sglob opaqueAdts n) a b Ω₁ op v τ Ω₂ it' →
        ∀ ℓ sn, (∃ h : SymHole, h.read? Ω₂ = some (.loanShr ℓ sn)) ↔
          (∃ h : SymHole, h.read? Ω₁ = some (.loanShr ℓ sn)) := by
      intro a b Ω₁ op v τ Ω₂ it' ho ℓ sn
      cases ho with
      | copy _ hex | copyStatic hex | copyDynStatic hex =>
        exact call_evalPlaceExprAtRange_hosted_sn n hex ℓ sn
      | move _ hex _ _ _ hns hr hnl _ _ _ _ _ hw _ =>
        exact (call_symHole_write?_bot_loanShr hns hr hnl hw ℓ sn).trans (call_evalPlaceExprAtRange_hosted_sn n hex ℓ sn)
      | constBool | constUInt | constSInt | constChar | constFn | constUnit | constRefGlobal | constStr =>
        exact Iff.rfl
    induction h with
    | «local» | global => intro _ _; exact Iff.rfl
    | deref _ _ _ _ _ ih | field _ _ _ _ _ _ _ ih | ptrMetadata _ _ _ _ _ ih => exact ih
    | index _ hidx _ ih => intro ℓ sn; exact (hOp hidx ℓ sn).trans (ih ℓ sn)
    | subslice _ hf ht _ _ ih => intro ℓ sn; exact (hOp ht ℓ sn).trans ((hOp hf ℓ sn).trans (ih ℓ sn))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem call_evalOperandRange_hosted_sn
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω_in Ω_out : SymState} {op : Operand} {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω_in op v τ Ω_out it) :
    ∀ ℓ sn, (∃ h : SymHole, h.read? Ω_out = some (.loanShr ℓ sn)) ↔
      (∃ h : SymHole, h.read? Ω_in = some (.loanShr ℓ sn)) := by
  rcases hop with ⟨n, ho⟩
  cases ho with
  | copy _ hex | copyStatic hex | copyDynStatic hex => exact call_evalPlaceExprAtRange_hosted_sn n hex
  | move _ hex _ _ _ hns hr hnl _ _ _ _ _ hw _ =>
    intro ℓ sn; exact (call_symHole_write?_bot_loanShr hns hr hnl hw ℓ sn).trans (call_evalPlaceExprAtRange_hosted_sn n hex ℓ sn)
  | constBool | constUInt | constSInt | constChar | constFn | constUnit | constRefGlobal | constStr =>
    intro _ _; exact Iff.rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem call_evalOperands_hosted_sn
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω_in Ω_out : SymState} {ops : List Operand} {vs : List SymVal} {τs : List SymTy}
    {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))}
    (hargs : EvalOperands krate opaqueAdts ctx sglob Ω_in ops vs τs Ω_out it) :
    ∀ ℓ sn, (∃ h : SymHole, h.read? Ω_out = some (.loanShr ℓ sn)) ↔
      (∃ h : SymHole, h.read? Ω_in = some (.loanShr ℓ sn)) := by
  rcases hargs with ⟨_, _, hle, hr⟩; clear hle
  induction hr with
  | nil => intro _ _; exact Iff.rfl
  | single hop => exact call_evalOperandRange_hosted_sn hop
  | cons hop _ ih =>
    have h1 := call_evalOperandRange_hosted_sn hop
    intro ℓ sn; exact (ih ℓ sn).trans (h1 ℓ sn)

private theorem call_coreBody_prune_dynStatRes (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wc : CharonStateWitCore sc γt Ω env_exec) :
    CharonStateCoreBody (sc := sc) γt γf fr Ω env_exec wc ⊢@{IProp GF}
      ∃ dyn_p : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig wc.S wc.L γt env_exec.vals Ω,
        ⌜∀ x ∈ dyn_p.entries, Ω.getStaticLoan? x.1.1 = some x.1.2⌝ ∗
        CharonStateCoreBody (sc := sc) γt γf fr Ω env_exec { wc with dynStatRes := dyn_p } := by
  obtain ⟨dyn_p, htr, hkeep⟩ := call_dynStatRes_prune sc wc.dynStatRes
  unfold CharonStateCoreBody
  iintro ⟨%H1, %H2, %H3, #H4, H5, H6, H7, H8, #H9, H10, H11, H12, H13, Hdyn, H15, #H16, H17⟩
  iexists dyn_p
  isplitr; · ipureintro; exact hkeep
  isplitr; · ipureintro; exact H1
  isplitr; · ipureintro; exact H2
  isplitr; · ipureintro; exact H3
  isplitr; · iexact H4
  isplitl [H5]; · iexact H5
  isplitl [H6]; · iexact H6
  isplitl [H7]; · iexact H7
  isplitl [H8]; · iexact H8
  isplitr; · iexact H9
  isplitl [H10]; · iexact H10
  isplitl [H11]; · iexact H11
  isplitl [H12]; · iexact H12
  isplitl [H13]; · iexact H13
  isplitl [Hdyn]; · iapply htr; iexact Hdyn
  iframe H15 H16 H17

private theorem call_body_wit0_inv (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ⌜ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L ∧
        (∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true) ∧
        wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins) ∧
        wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
          (some wit.callShrBag.addrPins) ∧
        wit.callShrBag.subpins = [] ∧
        (∀ σ e, Ω.containsSymB σ → wit.Γ_symB.get? σ = some e →
          (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
          (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
            (wit.S.get? (wit.L ℓ)).isSome = true)) ∧
        (∀ sn ∈ wit.ledger.entries.map (·.snap), ∀ ℓ,
          (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) →
          (wit.S.get? (wit.L ℓ)).isSome = true)⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit := by
  unfold CharonStateInterpBody
  iintro ⟨%H1, %H2, %H3, %H4, #H5, H6, H7, H8, H9, #H10, H11, H12, H13, H14, H15, H16, H17, H18, #H19, H20⟩
  isplitr
  · ipureintro
    exact ⟨H3, H4.2.2.2.2.1, H4.2.2.2.2.2.1, H4.2.2.2.2.2.2.1, H4.2.2.2.2.2.2.2.1.1,
      fun σ e hσ hg => H4.2.1.2.2.2.1 σ e (Or.inl hσ) hg, H4.2.1.2.2.2.2⟩
  isplitr; · ipureintro; exact H1
  isplitr; · ipureintro; exact H2
  isplitr; · ipureintro; exact H3
  isplitr; · ipureintro; exact H4
  iframe H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20

private theorem call_coreBody_hiEnvEraseCoherent (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wc : CharonStateWitCore sc γt Ω env_exec) :
    CharonStateCoreBody (sc := sc) γt γf fr Ω env_exec wc ⊢@{IProp GF}
      ⌜HiEnvEraseCoherent sc.env sc.ctx sc.bridge⌝ ∗
      CharonStateCoreBody (sc := sc) γt γf fr Ω env_exec wc := by
  unfold CharonStateCoreBody InterpAbsDag
  iintro ⟨%H1, %H2, %H3, #H4, H5, H6, H7, H8, #H9, ⟨%hdag, Hd⟩, H11, H12, H13, H14, H15, #H16, H17⟩
  isplitr; · ipureintro; exact hdag.2.2.1
  isplitr; · ipureintro; exact H1
  isplitr; · ipureintro; exact H2
  isplitr; · ipureintro; exact H3
  isplitr; · iexact H4
  isplitl [H5]; · iexact H5
  isplitl [H6]; · iexact H6
  isplitl [H7]; · iexact H7
  isplitl [H8]; · iexact H8
  isplitr; · iexact H9
  isplitl [Hd]
  · isplitr
    · ipureintro; exact hdag
    · iexact Hd
  iframe H11 H12 H13 H14 H15 H16 H17

private theorem call_projOutputDag_hasNoSymB {Ω : SymState} {env : HiTypeEnv T GF Eff pc}
    (hook : ProjRetCompoundHook T GF env Ω) :
    ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
      hook.allowed τ → ProjOutputDag Ω τ v A P S → v.hasNoSymB = true
  | _, _, _, _, _, _, .symbolic _ _ => by simp [SymVal.hasNoSymB]
  | _, _, _, _, _, _, .sharedStatic _ _ => by simp [SymVal.hasNoSymB]
  | _, _, _, _, _, _, .shared _ _ _ _ => by simp [SymVal.hasNoSymB]
  | _, _, _, _, _, _, .«mut» _ _ _ _ => by simp [SymVal.hasNoSymB]
  | _, _, _, _, _, ha, .box _ hi => by
    simpa [SymVal.hasNoSymB] using call_projOutputDag_hasNoSymB hook (hook.allowed_box ha) hi
  | _, _, _, _, _, ha, .pattern _ hi =>
    call_projOutputDag_hasNoSymB hook (hook.allowed_pattern ha) hi
  | _, _, _, _, _, ha, .tuple hl => by
    have hat := hook.allowed_tuple ha
    have haux : ∀ {τs : List SymTy} {vs : List SymVal} {A' P' S'},
        (∀ t ∈ τs, hook.allowed t) → ProjOutputDagList Ω τs vs A' P' S' →
        ∀ u ∈ vs, u.hasNoSymB = true := by
      intro τs vs A' P' S' ha' h
      induction h with
      | nil => intro _ hm; cases hm
      | cons hh _ _ _ ih =>
        intro u hu; rcases List.mem_cons.mp hu with rfl | hus
        · exact call_projOutputDag_hasNoSymB hook (ha' _ (.head _)) hh
        · exact ih (fun t ht => ha' t (.tail _ ht)) u hus
    simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, _root_.true_and, Subtype.forall]
    intro f hf; have hb := haux hat hl f hf; simp [SymVal.hasNoSymB] at hb; exact hb
  | _, _, _, _, _, ha, .sharedUnfold hne hbor _ _ _ _ => False.elim (hook.onSharedUnfold hne hbor ha)
  | _, _, _, _, _, ha, .refMutNested hne hbor _ _ _ _ _ _ => False.elim (hook.onRefMutNested hne hbor ha)
  | _, _, _, _, _, ha, .symProj hbor hflat hhead _ _ => False.elim (hook.onSymProj hbor hflat hhead ha)
termination_by τ _ _ _ _ _ _ => sizeOf τ

/-! ### Silent Kernel Sanity Canaries (`M62`) -/

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Ω : SymState)
    (ρ : RegionVar) :
    (CallArgCompoundHook.flat ([] : List TypeDeclId) env ctx bridge L Γ Γ_symB S γt Ω).allowed
      (.ref ρ (.scalar .Bool) .Mut) ∧
    (ProjRetCompoundHook.flat GF env Ω).allowed (.tuple [.scalar .Bool, .scalar .Char]) := by
  constructor <;> simp [CallArgCompoundHook.flat, ProjRetCompoundHook.flat,
    SymTy.isFlatArgTy, SymTy.isFlatRetTy, SymTy.hasBorrows]

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (ext : ExtSigEnv) (Ω : SymState) (L : LLBC.Loan → LLBC.Loan) (ℓ : LLBC.Loan) :
    ExtRootLoanMapInj ext Ω { entries := [] } L →
    SymHoleHostedLoanShr Ω ℓ →
    ∀ eg ∈ ([] : List (StaticGlobalEntry T GF Eff pc)), L ℓ ≠ eg.staticLoan :=
  fun _ _ _ hm => by cases hm

end Stage7And8FlatCall

end Aeneas.IrisWP
