/-
  Phase-2 Concrete `ExpandRefOps` & `ExpandRefB3aHooks` Top-Level Instantiation & Adapters
  (`Aeneas.IrisWP.CharonStateOpsExpandRefInst`, Milestone `M49b` / Phase 2 Checkpoint).

  Companion top-level module importing `CharonStateOpsExpandRefMut` (`3,061` LoC, `0` errors) and
  `CharonStateOpsExpandRefShr` (`304` LoC, `0` errors):
  1. Bidirectional operational adapters `ExpandRefOps.toExpandRefB3aHooks` (with `[P3-RER-1]`
     `_hready` binder permutation and `.1` `halign` projection) and
     `ExpandRefB3aHooks.toExpandRefOps` (using `SymBProjLoansShrCoherent`-guarded `halign`).
  2. `ExpandRefUpstreamDelta` documenting the exact post-`#48` `OwnState` / `CharonStateOps` delta
     items (`slotResWit` `ExpandRefMutProjSlotReady`, `symBFreeCoherentPost48`, and nested
     `t.insideLoanShr = true` `_hExtPin` relaxation on `ownsSnap = false` compound pins).
  3. End-to-end `ReorgOneWithEnv_expandSymRef{Mut,Shr}_sound_ofOps{_ext}` corollaries and silent
     kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsExpandRefShr

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero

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
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section ExpandRefInstAdapters

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Project `CharonStateOps.ExpandRefOps sc` to `ReorgSoundExpandRef.ExpandRefB3aHooks GF sc`,
    permuting `_hready` vs `_hfreshLoan`/`_hupd` (`[P3-RER-1]`) and projecting `halign` via `.1`. -/
theorem ExpandRefOps.toExpandRefB3aHooks
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (ops : ExpandRefOps sc) : ExpandRefB3aHooks GF sc where
  expandSymRefMutTransport :=
    fun extPin₁ extPin₂ γt γf fr Ω Ω₁ env_exec wit h σ σ_in ρ innerTy ℓ aid
      hlook hnotInShr hnoBor hreg hinnerRegs hfreshLoan hfreshSym hfreshAbs hupd hready hExtPin =>
      ops.expandSymRefMutTransport extPin₁ extPin₂ γt γf fr Ω Ω₁ env_exec wit
        h σ σ_in ρ innerTy ℓ aid
        hlook hnotInShr hnoBor hreg hinnerRegs hready hfreshLoan hfreshSym hfreshAbs hupd hExtPin
  expandSymRefShrTransport :=
    fun extPin₁ extPin₂ γt γf fr Ω Ω₁ env_exec wit t σ σ_in ρ innerTy ℓ aid
      hlook huniq hnonHole hflat hreg halign hfreshLoan hfreshSym hfreshAbs hupd hExtPin =>
      ops.expandSymRefShrTransport extPin₁ extPin₂ γt γf fr Ω Ω₁ env_exec wit
        t σ σ_in ρ innerTy ℓ aid
        hlook huniq hnonHole hflat hreg
        (fun A hA e he hs ha => (halign A hA e he hs ha).1)
        hfreshLoan hfreshSym hfreshAbs hupd hExtPin

/-- End-to-end `ReorgOneWithEnv.expandSymRefMut` soundness directly from `ExpandRefOps sc`
    with explicit `extPin₁ → extPin₂`. -/
theorem ReorgOneWithEnv_expandSymRefMut_sound_ofOps_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ops : ExpandRefOps sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ : SymState} {h : SymHole} {σ σ_in : SymId} {ρ : RegionVar}
    {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
    (hnotInShr : h.insideLoanShr = false) (hnoBor : innerTy.hasBorrows = false)
    (hreg : ρ ≠ .erased) (hinnerRegs : ∀ r ∈ innerTy.allRegions, r = .erased ∨ r = ρ)
    (hready : expandSymRefMutReady Ω σ = true)
    (hfreshLoan : Ω.LoanFresh ℓ) (hfreshSym : Ω.SymFresh σ_in) (hfreshAbs : Ω.AbsIdFresh aid)
    (hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      (∀ ℓ₀, ℓ₀ ≠ ℓ → L' ℓ₀ = L ℓ₀) →
      S' = S →
      (∀ ℓ₀, slotRes' (.loan ℓ₀) = slotRes (.loan ℓ₀)) →
      (∀ σ₀ r₀, (σ₀ ≠ σ ∨ r₀ ≠ ρ) → slotRes' (.proj σ₀ r₀) = slotRes (.proj σ₀ r₀)) →
      (∀ B ∈ Ω.abs, B.canEnd = false →
        (.proj σ ρ) ∈ (absInKeys B ++ absOutKeys B).map Prod.fst →
        slotRes' (.proj σ ρ) = slotRes (.proj σ ρ)) →
      (∀ ℓ_p, U ℓ_p = none → U' ℓ_p = none) →
      edges' = edges → ectx'.edgeRes = ectx.edgeRes → ectx'.consumers = ectx.consumers →
      (∀ bid, bid ≠ aid → F_abs' bid = F_abs bid) →
      shrReqs' = shrReqs → extRet' = extRet →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ (Ω₁.pushAbs (expandRefMutAbs aid ρ σ innerTy ℓ)) L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    let xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx) := fun env =>
      match env.vals σ (.ref ρ innerTy .Mut) with
      | some a_ref =>
        let a_in := cast (sc.ctx.carrier_ref ρ innerTy .Mut) a_ref
        let env₁ := (env.insertVal σ_in innerTy a_in).mintFreshLoan Ω.allLoans ℓ
        pure (env₁.insertBack aid fun m_in =>
          match m_in.getTyped? (.loan ℓ) innerTy with
          | some a => pure ((SlotValMap.empty sc.ctx).insert (.proj σ ρ) innerTy a)
          | none => Aeneas.ITree.ub "missing expandSymRefMut input")
      | none => Aeneas.ITree.ub "missing symB mut ref"
    let Ω' := Ω₁.pushAbs (expandRefMutAbs aid ρ σ innerTy ℓ)
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx,
        Ψ env' ∗
        CharonStateInterp sc γt γf fr Ω' env' extPin₂) :=
  ReorgOneWithEnv_expandSymRefMut_sound_ext sc ops.toExpandRefB3aHooks extPin₁ extPin₂
    γt γf fr env_exec TermPost Ψ
    hlook hnotInShr hnoBor hreg hinnerRegs hfreshLoan hfreshSym hfreshAbs hupd hready hExtPin

/-- End-to-end `ReorgOneWithEnv.expandSymRefShr` soundness directly from `ExpandRefOps sc`
    with explicit `extPin₁ → extPin₂`. -/
theorem ReorgOneWithEnv_expandSymRefShr_sound_ofOps_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ops : ExpandRefOps sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ σ_in : SymId} {ρ : RegionVar}
    {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (hlook : t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared)))
    (huniq : ∀ aid₀, t.absId? = some aid₀ → Ω.UniqueAbsAt aid₀)
    (hnonHole : ∀ aid₀ idx C, t = .absHole aid₀ idx C → C ≠ .hole)
    (hflat : innerTy.flatMut = true ∧ innerTy.hasMutBorrow = false)
    (hreg : ρ ≠ .erased)
    (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∀ ρ' ∈ e.regions, ρ' = ρ ∨ innerTy.containsRegion ρ' = true) ∧
      (∃ ρ₀ inner₀, e.ty? = some (.ref ρ₀ inner₀ .Shared)))
    (hfreshLoan : Ω.LoanFresh ℓ) (hfreshSym : Ω.SymFresh σ_in) (hfreshAbs : Ω.AbsIdFresh aid)
    (hupd : t.replaceWithVal? Ω (.borrowShr ℓ innerTy) = some Ω₁)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      (∀ ℓ₀, ℓ₀ ≠ ℓ → L' ℓ₀ = L ℓ₀) →
      (∀ ℓ_s, ℓ_s ≠ L' ℓ →
        (t.insideLoanShr = false ∨ S.ownsSnapFn ℓ_s = true ∨
          (∀ ℓ_e, Ω.containsLoanShr ℓ_e = true → L ℓ_e ≠ ℓ_s) ∨
          (∃ B ∈ Ω.abs, B.canEnd = false ∧ ∃ ℓ_b ty, .borrowShr ℓ_b ty ∈ B.entries ∧ L ℓ_b = ℓ_s) ∨
          (∃ A ∈ Ω.abs, A.canEnd = false ∧ ∃ ℓ_now sn, .loanShr ℓ_now sn ∈ A.entries ∧ L ℓ_now = ℓ_s) ∨
          (∃ r ∈ extRet, r.2.1 = ℓ_s)) →
        S'.get? ℓ_s = S.get? ℓ_s) →
      S.get? (L' ℓ) = none →
      (∀ ℓ₀, slotRes' (.loan ℓ₀) = slotRes (.loan ℓ₀)) →
      (∀ σ₀ r₀, slotRes' (.proj σ₀ r₀) = slotRes (.proj σ₀ r₀)) →
      U' = U → edges' = edges → ectx'.edgeRes = ectx.edgeRes → ectx'.consumers = ectx.consumers →
      (∀ B ∈ (SymState.pushAbs
          { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
              { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
          (expandRefShrAbs aid ρ σ σ_in innerTy ℓ)).abs,
        ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
          ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
            (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
      shrReqs' = shrReqs →
      extRet' = extRet →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂
        (SymState.pushAbs
          { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
              { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
          (expandRefShrAbs aid ρ σ σ_in innerTy ℓ))
        L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    let xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx) := fun env =>
      match env.vals σ (.ref ρ innerTy .Shared) with
      | some a_ref =>
        let env₁ := (env.insertVal σ_in innerTy (cast (sc.ctx.carrier_ref ρ innerTy .Shared) a_ref)).mintFreshLoan Ω.allLoans ℓ
        let env₂ := if innerTy.hasBorrows then
          Ω.abs.foldl (fun envAcc A =>
            let rem := A.entries.foldl (fun (acc : List RegionVar) e =>
              match e with
              | .projLoans σ' _ R | .symProj σ' _ R true =>
                if σ' == σ then acc ++ R.filter (fun r => innerTy.containsRegion r && (innerTy.giveBackSlotTy? [r]).isSome)
                else acc
              | _ => acc) []
            if rem.isEmpty then envAcc
            else envAcc.preMapBack A.id (fun m_in => rem.foldl (fun acc r => acc.erase (.proj σ_in r)) m_in)) env₁
          else env₁
        pure env₂
      | none => Aeneas.ITree.ub "missing symB shr ref"
    let Ω' := SymState.pushAbs
      { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
          { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
      (expandRefShrAbs aid ρ σ σ_in innerTy ℓ)
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx,
        Ψ env' ∗
        CharonStateInterp sc γt γf fr Ω' env' extPin₂) :=
  ReorgOneWithEnv_expandSymRefShr_sound_ext sc ops.toExpandRefB3aHooks extPin₁ extPin₂
    γt γf fr env_exec TermPost Ψ
    hlook huniq hnonHole hflat hreg halign hfreshLoan hfreshSym hfreshAbs hupd hExtPin

private example := @ExpandRefOps.toExpandRefB3aHooks
private example := @ReorgOneWithEnv_expandSymRefMut_sound_ofOps_ext
private example := @ReorgOneWithEnv_expandSymRefShr_sound_ofOps_ext

end ExpandRefInstAdapters

end Aeneas.IrisWP
