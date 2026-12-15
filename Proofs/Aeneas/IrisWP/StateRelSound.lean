/-
  Phase-2 Master State-Coarsening Soundness Dispatcher
  (`Aeneas.IrisWP.StateRelSound`, Wave-3B Master Glue over `M53..M56`).

  Upgrades `StateRelSound_stage.lean` to exact Phase-2 `SemanticsITreeStmts.lean` and
  `OwnStateLedgerCore_p2_stage.lean` contracts:
  1. Fixes `StateRelStepWithEnv.mergeAbs` arity (`hstep`, `hnoConflict`, `hnoOrphan`) and
     `StateRelStepWithEnv.mergeParentChild` arity (`hstep`, `hnoConflict`, `hnoNestedParent`,
     `hnoOrphan`, `hparentCanEnd`) (`[P1.4]`).
  2. Fixes `reborrowMutBorAbs` and `reborrowMutLoanAbs` ITree transformers to match
     `SemanticsITreeStmts.lean:1678, 1697` (`if ty.hasBorrows && Ω.abs.any (·.containsLoanMut ℓ₀)`).
  3. Threads the 9-field `extHook : CharonExtPinHook T GF sc` (`OwnStateLedgerCore_p2_stage.lean`)
     through `stateRel_fupd_to_lupd1`, `StateRelLeafHandlers`, `stateRelPureStep_sound`,
     `stateRelStepWithEnv_sound`, `stateRelWithEnv_sound`, and `symPostRefines_sound` (`[P1.6]`).
-/
import Proofs.Aeneas.IrisWP.CharonStateOps
import Proofs.Aeneas.IrisWP.CharonStateOpsPlaceCore
import Proofs.Aeneas.IrisWP.StateRelSoundJoinCore
import Proofs.Aeneas.Sym.StateWF.StateRelWF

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

/-! ## Section 1: Pure `StateRelWithEnv` Preservation & `fupd` → `LUpd1` Lift -/

section StateRelPrelims

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- Every `StateRelWithEnv` derivation terminates at a state satisfying `Ω'.boxDerefPtrsAlive`
    (`[P1-6]`, enforced at `StateRelWithEnv.nil`). -/
theorem StateRelWithEnv.boxDerefPtrsAlive_target
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {xf : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω' xf) :
    Ω'.boxDerefPtrsAlive :=
  h.to_stateRel.2

/-- Multi-step `StateWF` preservation along `StateRelWithEnv` via `StateRelWithEnv.to_stateRel`
    and `StateWF.stateRel` (`Proofs/Aeneas/Sym/StateWF/StateRelWF.lean`). -/
theorem StateRelWithEnv.stateWF_preserved
    {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {xf : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (h : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω' xf) :
    StateWF krate opaqueAdts ext Ω' :=
  hwf.stateRel h.to_stateRel.1

/-- Lift `M54`-shaped `NaPool -∗ wpWith -∗ |={⊤}=> ∃ env', NaPool ∗ CharonStateInterp ∗ Ψ`
    rules into uniform `LUpd1`, threading `extHook₁ → extHook₂ : CharonExtPinHook T GF sc`. -/
theorem stateRel_fupd_to_lupd1_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook₁ extHook₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    (xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    (hfupd :
      CharonStateInterp sc γt γf fr Ω env_exec extHook₁ -∗
      NaPool γt (↑unsyncN) -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
      |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
        NaPool γt (↑unsyncN) ∗
        CharonStateInterp sc γt γf fr Ω' env' extHook₂ ∗
        Ψ env') :
    CharonStateInterp sc γt γf fr Ω env_exec extHook₁ -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook₂) := by
  unfold LUpd1 LUpd
  iintro Hst Hwp Hframe Hpool
  imod hfupd $$ Hst Hpool Hwp with ⟨%env', Hpool', Hst', Hψ⟩
  imodintro
  iframe Hframe Hpool'
  iexists env'
  iframe Hψ Hst'

/-- Invariant-hook specialization of `stateRel_fupd_to_lupd1_ext`. -/
theorem stateRel_fupd_to_lupd1
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    (xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hfupd :
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      NaPool γt (↑unsyncN) -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
      |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
        NaPool γt (↑unsyncN) ∗
        CharonStateInterp sc γt γf fr Ω' env' extHook ∗
        Ψ env') :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) :=
  stateRel_fupd_to_lupd1_ext sc extHook extHook γt γf fr Ω Ω' env_exec TermPost Ψ xf hfupd

end StateRelPrelims

/-! ## Section 2: 25-Rule Leaf Contracts Across `M53`, `M54`, `M55`, and `M56` -/

section StateRelLeafContracts

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- Exact 25-rule Phase-2 `StateRelStepWithEnv` soundness bundle covering all 4 `StateRel`
    modules (`M53`: `ToAbs`, `M54`: `Merge`, `M55`: `SplitProj`, `M56`: `Join`), preserving
    the 9-field pure pinning hook `extHook : CharonExtPinHook T GF sc`. -/
structure StateRelLeafHandlers
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) where
  -- ### `M53`: `StateRelSoundToAbs` (4 explicit rules)
  valToSym_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy}
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty)),
      h.read? Ω = some v → v.hasNoLoansOrBorrows = true →
      (v.isPlain = true ∧ Ω'.boxDerefPtrsAlive ∧
        (h.insideLoanShr = false ∨ ∃ σ_cur, v = .sym σ_cur ty ∧ ty.isSlice = false)) →
      ty.hasBorrows = false →
      (valMatchesErasedTy krate sc.opaqueAdts v ty = true ∧
        fdHoleMatchesStaticTy krate sc.ctx.aliasFuel fd h ty = true) →
      Ω.SymFresh σ → h.write? Ω (.sym σ ty) = some Ω' →
      (∀ env a, valOf env = some a ↔
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v ty a) →
      (boxDerefPtrPlacesInVal v).isEmpty = true →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match valOf env_exec with
         | some a => pure (env_exec.insertVal σ ty a)
         | none => Aeneas.ITree.ub "missing valToSym value") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  valToSymB_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω_mid : SymState} {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy}
      {aid : AbsId} {regions : List RegionVar} {As : List RegionAbs}
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty)),
      h.read? Ω = some v → h.insideBorrowMut = false →
      (h.insideLoanShr = false ∧ Ω_mid.boxDerefPtrsAlive) →
      v.hasNoLoans = true → v.hasNoSymB = true → v.mutBorrowPayloadsPlain = true →
      v.canMove = true → ty.hasBorrows = true → ty.projRegions ≠ [] →
      ty.flatMut = true → regions.all (· != .erased) = true →
      ty.allRegions.all (· != .erased) = true →
      (valMatchesErasedTy krate sc.opaqueAdts v ty = true ∧
        fdHoleMatchesStaticTy krate sc.ctx.aliasFuel fd h ty = true) →
      (mutBorrowsInVal v).all Ω.hasLoanMut = true →
      Ω.SymFresh σ → Ω.AbsIdFresh aid →
      ToAbs krate sc.opaqueAdts v As → h.write? Ω (.symB σ ty) = some Ω_mid →
      (∀ env a, valOf env = some a ↔
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v ty a) →
      absListLoanCompat Ω_mid As = true →
      (boxDerefPtrPlacesInVal v).isEmpty = true →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match valOf env_exec with
         | some a => pure ((env_exec.insertVal σ ty a).insertBack aid
             (fun m => pure (valToSymBRelay sc.opaqueAdts sc.ctx σ ty v m)))
         | none => Aeneas.ITree.ub "missing valToSymB value") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            (Ω_mid.pushAbs
              { id := aid, regions := regions,
                entries := As.flatMap RegionAbs.entries ++
                  ty.projRegions.map (fun r => .projLoans σ ty [r]) }) env' extHook)
  anonToAbs_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω : SymState} {u : LLBC.Unnamed} {v : SymVal}
      {regions : List RegionVar} {As : List RegionAbs}
      {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)},
      Ω.getAnon? u = some v → regions.all (· != .erased) = true →
      ToAbs krate sc.opaqueAdts v As → (∀ A ∈ As, Ω.AbsIdFresh A.id) →
      ToAbsBackSync krate sc.opaqueAdts sc.ctx sc.sglobSig Ω v As xf →
      absListLoanCompat ((Ω.eraseAnon u).pushAbsList As) As = true →
      (boxDerefPtrPlacesInVal v).isEmpty = true →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr ((Ω.eraseAnon u).pushAbsList As) env' extHook)
  borToAbs_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {h : SymHole} {v : SymVal}
      {regions : List RegionVar} {ty : SymTy} {As : List RegionAbs}
      {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)},
      h.read? Ω = some v → v.hasOuterLoan = false → v.isBot = false →
      h.insideBorrowMut = false → (h.insideLoanShr = false ∧ Ω₁.boxDerefPtrsAlive) →
      regions.all (· != .erased) = true →
      (valMatchesErasedTy krate sc.opaqueAdts v ty = true ∧
        fdHoleMatchesStaticTy krate sc.ctx.aliasFuel fd h ty = true) →
      (mutBorrowsInVal v).all Ω.hasLoanMut = true →
      ToAbs krate sc.opaqueAdts v As → (∀ A ∈ As, Ω.AbsIdFresh A.id) →
      h.write? Ω (.bot ty) = some Ω₁ →
      ToAbsBackSync krate sc.opaqueAdts sc.ctx sc.sglobSig Ω v As xf →
      absListLoanCompat (Ω₁.pushAbsList As) As = true →
      (boxDerefPtrPlacesInVal v).isEmpty = true →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr (Ω₁.pushAbsList As) env' extHook)

  -- ### `M54`: `StateRelSoundMerge` (4 `.pureStep` + 3 explicit = 7 rules)
  pushEmptyAbs_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {aid : AbsId} {regions : List RegionVar},
      StateRelStepRel krate sc.opaqueAdts Ω (.pushEmptyAbs aid regions) Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  absPerm_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {aid : AbsId} {es' : List AbsProjEntry},
      StateRelStepRel krate sc.opaqueAdts Ω (.absPerm aid es') Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  absEndDupSharedBorrow_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {aid : AbsId} {idx : Nat},
      StateRelStepRel krate sc.opaqueAdts Ω (.absEndDupSharedBorrow aid idx) Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  absEndSharedLoanDrop_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {aid : AbsId} {idx : Nat},
      StateRelStepRel krate sc.opaqueAdts Ω (.absEndSharedLoanDrop aid idx) Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  clearAbs_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω : SymState} {A : RegionAbs},
      Ω.findAbs? A.id = some A → Ω.UniqueAbsAt A.id →
      A.entries = [] → A.parents = [] → A.canEnd = true →
      (∀ C ∈ Ω.abs, A.id ∉ C.parents) →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (execEndAbsBack sc.ctx A.id [] [] [] env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr (Ω.removeAbs A.id) env' extHook)
  mergeAbs_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω : SymState} {A₁ A₂ A_merged : RegionAbs},
      Ω.findAbs? A₁.id = some A₁ → Ω.findAbs? A₂.id = some A₂ →
      StateRelStepRel krate sc.opaqueAdts Ω (.mergeAbs A₁.id A₂.id A_merged.id)
        (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged) →
      noSelfProjConflict A_merged = true →
      noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true →
      noCrossWireMerge Ω A₁ A₂ = true →
      ((!A₁.canEnd) && (!A₂.canEnd)) = false →
      (!A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents) →
      (!A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents) →
      noDualNestedMutBorPostCancel Ω A₁ A₂ = true →
      let childIds := ((Ω.abs.filter (fun B =>
        B.id != A₁.id && B.id != A₂.id &&
        (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
      let parentIds := ((A₁.parents ++ A₂.parents).filter
        (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
        A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (pure (env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds
          (keepMergedNonEdge A_merged))) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  mergeParentChild_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω : SymState} {A₁ A₂ A_merged : RegionAbs},
      Ω.findAbs? A₁.id = some A₁ → Ω.findAbs? A₂.id = some A₂ →
      StateRelStepRel krate sc.opaqueAdts Ω (.mergeParentChild A₁.id A₂.id A_merged.id)
        (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged) →
      noSelfProjConflict A_merged = true →
      noUnsplitParentNestedFor A₁.regions A₂ = true →
      noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true →
      A₂.canEnd = true →
      noCrossWireMerge Ω A₁ A₂ = true →
      ((!A₁.canEnd) && (!A₂.canEnd)) = false →
      (!A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents) →
      (!A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents) →
      noDualNestedMutBorPostCancel Ω A₁ A₂ = true →
      let childIds := ((Ω.abs.filter (fun B =>
        B.id != A₁.id && B.id != A₂.id &&
        (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
      let parentIds := ((A₁.parents ++ A₂.parents).filter
        (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
        A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (pure (env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds
          (keepMergedNonEdge A_merged))) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)

  -- ### `M55`: `StateRelSoundSplitProj` (2 `.pureStep` + 6 explicit = 8 rules)
  freshSharedBorrow_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {h : SymHole} {ℓ : LLBC.Loan} {u : LLBC.Unnamed} {ty : SymTy}
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty)),
      StateRelStepRel krate sc.opaqueAdts Ω (.freshSharedBorrow h ℓ u ty) Ω' →
      h.insideLoanShr = false →
      (∀ env a, valOf env = some a ↔
        ∃ snap, h.read? Ω = some (.loanShr ℓ snap) ∧
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals snap ty a) →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match valOf env_exec with
         | some _ => pure env_exec
         | none => Aeneas.ITree.ub "freshSharedBorrow snapshot eval failed") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  splitProjTuple_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {aid : AbsId} {idx : Nat},
      StateRelStepRel krate sc.opaqueAdts Ω (.splitProjTuple aid idx) Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  splitProjRegions_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {aid : AbsId} {idx : Nat} {R₁ R₂ : List RegionVar},
      StateRelStepRel krate sc.opaqueAdts Ω (.splitProjRegions aid idx R₁ R₂) Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  freshSharedLoan_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {h : SymHole} {v : SymVal} {ℓ_new : LLBC.Loan},
      h.read? Ω = some v → h.hasPhysicalPlace = true → (h.isLocal = true → h.ctx.hasNoSlice = true) →
      (h.insideLoanShr = false ∧ Ω'.boxDerefPtrsAlive) → v.isLoanShr = false →
      v.hasLoans = false → v.srHasNoBot = true →
      v.hasResBorrow = false → v.hasIgnored = false →
      v.hasNoSymB = true → (mutBorrowsInVal v).all Ω.hasLoanMut = true →
      Ω.LoanFresh ℓ_new →
      h.write? Ω (.loanShr ℓ_new v) = some Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure (env_exec.mintFreshLoan Ω.allLoans ℓ_new)) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  splitProjAdt_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω : SymState} {A : RegionAbs} {idx : Nat} {e : AbsProjEntry}
      {pre suf repl : List AbsProjEntry},
      Ω.findAbs? A.id = some A → Ω.UniqueAbsAt A.id →
      A.entries = pre ++ [e] ++ suf → pre.length = idx →
      splitProjAdtEntry? krate sc.opaqueAdts 16 e = some repl →
      checkProjSlotTyCoherent (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)) = true →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (splitProjAdtBackWrap krate sc.opaqueAdts sc.ctx A.id e env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)) env' extHook)
  freshMutLoanAbs_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {h : SymHole} {v : SymVal} {ℓ_new : LLBC.Loan}
      {aid : AbsId} {regions : List RegionVar} {ty? : Option SymTy} {ty : SymTy}
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty)),
      h.read? Ω = some v → h.hasPhysicalPlace = true →
      (h.insideLoanShr = false ∧ Ω₁.boxDerefPtrsAlive) → v.isPlain = true →
      ty?.orElse (fun _ => v.ty?) = some ty → ty.hasBorrows = false →
      (valMatchesErasedTy krate sc.opaqueAdts v ty = true ∧
        fdHoleMatchesStaticTy krate sc.ctx.aliasFuel fd h ty = true) →
      regions.all (· != .erased) = true →
      Ω.LoanFresh ℓ_new → Ω.AbsIdFresh aid →
      h.write? Ω (.loanMut ℓ_new ty) = some Ω₁ →
      (∀ env a, valOf env = some a ↔
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v ty a) →
      (boxDerefPtrPlacesInVal v).isEmpty = true →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match valOf env_exec with
         | some a => pure ((env_exec.mintFreshLoan Ω.allLoans ℓ_new).insertBack aid
             (fun _ => pure ((SlotValMap.empty sc.ctx).insert (.loan ℓ_new) ty a)))
         | none => Aeneas.ITree.ub "missing freshMutLoanAbs value") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            (Ω₁.pushAbs { id := aid, regions := regions, entries := [.borrowMut ℓ_new (.ignored ty)] }) env' extHook)
  reborrowMutBorAbs_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {h : SymHole} {ℓ₀ ℓ_new : LLBC.Loan} {v : SymVal}
      {aid : AbsId} {regions : List RegionVar} {ty? : Option SymTy} {ty : SymTy},
      h.read? Ω = some (.borrowMut ℓ₀ v) → h.insideLoanShr = false →
      v.srHasNoBot = true → ty?.orElse (fun _ => v.ty?) = some ty →
      ((!ty.hasBorrows) || ty.nestedMutShapeOk) = true →
      valMatchesErasedTy krate sc.opaqueAdts v ty = true →
      regions.all (· != .erased) = true →
      Ω.hasLoanMut ℓ₀ = true →
      Ω.LoanFresh ℓ_new → Ω.AbsIdFresh aid →
      h.write? Ω (.borrowMut ℓ_new v) = some Ω₁ →
      loanMutEraseTyCompat Ω ℓ₀ ty = true →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (let env₀ := env_exec.mintFreshLoan Ω.allLoans ℓ_new
         let env₁ :=
           if ty.hasBorrows && Ω.abs.any (fun A => A.containsLoanMut ℓ₀) then env₀.aliasInnerLoan ℓ_new ℓ₀
           else env₀
         pure (env₁.insertBack aid fun m_in =>
           match m_in.getTyped? (.loan ℓ_new) ty with
           | some a => pure ((SlotValMap.empty sc.ctx).insert (.loan ℓ₀) ty a)
           | none => Aeneas.ITree.ub "missing reborrowMutBorAbs input")) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            (Ω₁.pushAbs
              { id := aid, regions := regions,
                entries := [.borrowMut ℓ₀ (.ignored ty), .loanMut ℓ_new ty] }) env' extHook)
  reborrowMutLoanAbs_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {h : SymHole} {ℓ₀ ℓ_new : LLBC.Loan} {ty : SymTy}
      {aid : AbsId} {regions : List RegionVar},
      h.read? Ω = some (.loanMut ℓ₀ ty) → h.hasPhysicalPlace = true →
      h.insideLoanShr = false →
      ((!ty.hasBorrows) || ty.nestedMutShapeOk) = true →
      regions.all (· != .erased) = true →
      Ω.LoanFresh ℓ_new → Ω.AbsIdFresh aid →
      h.write? Ω (.loanMut ℓ_new ty) = some Ω₁ →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (let env₀ := env_exec.mintFreshLoan Ω.allLoans ℓ_new
         let env₁ :=
           if ty.hasBorrows && Ω.abs.any (fun A => A.containsLoanMut ℓ₀) then env₀.aliasInnerLoan ℓ_new ℓ₀
           else env₀
         pure (env₁.insertBack aid fun m_in =>
           match m_in.getTyped? (.loan ℓ₀) ty with
           | some a => pure ((SlotValMap.empty sc.ctx).insert (.loan ℓ_new) ty a)
           | none => Aeneas.ITree.ub "missing reborrowMutLoanAbs input")) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            (Ω₁.pushAbs
              { id := aid, regions := regions,
                entries := [.borrowMut ℓ_new (.ignored ty), .loanMut ℓ₀ ty] }) env' extHook)

  -- ### `M56`: `StateRelSoundJoin` (4 `.pureStep` + 2 explicit = 6 rules)
  weakenToBot_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {h : SymHole} {ty : SymTy},
      StateRelStepRel krate sc.opaqueAdts Ω (.weakenToBot h ty) Ω' →
      PureStateRelStepOk Ω Ω' (.weakenToBot h ty) →
      (∀ x C, h = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) →
        ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty →
          LocalHoleDeinitOk sc C τ_x pty) →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  moveToAnon_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {h : SymHole} {u : LLBC.Unnamed} {ty : SymTy},
      StateRelStepRel krate sc.opaqueAdts Ω (.moveToAnon h u ty) Ω' →
      PureStateRelStepOk Ω Ω' (.moveToAnon h u ty) →
      (h = .localHole 1 .hole →
        sc.dropRoot? = none ∨ ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans) →
      (∀ x C, h = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) →
        ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty →
          LocalHoleDeinitOk sc C τ_x pty) →
      (∀ x, h = .localHole x .hole → (x ≠ 1 ∨ sc.dropRoot? = none) →
        ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty →
          SymPolyTyCompat sc.env τ_x pty) →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  eraseAnon_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {u : LLBC.Unnamed},
      StateRelStepRel krate sc.opaqueAdts Ω (.eraseAnon u) Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  eraseAllAnons_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState},
      StateRelStepRel krate sc.opaqueAdts Ω .eraseAllAnons Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  substSymB_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω : SymState} {σ_new σ_old : SymId},
      Ω.containsSymB σ_old →
      Ω.SymFresh σ_new → Ω.ValidSubstSymB σ_old →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (pure ((env_exec.copySymBindings σ_new σ_old).renameSymBKey σ_new σ_old)) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr (Ω.substSymB σ_new σ_old) env' extHook)
  substLoan_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω : SymState} {ℓ_new ℓ_old : LLBC.Loan},
      Ω.LoanFresh ℓ_new → Ω.ValidSubstLoan ℓ_old →
      Ω.getStaticLoan? ℓ_old = none →
      (∀ cfg, sc.dropRoot? = some cfg → StateWF krate sc.opaqueAdts sc.ext Ω →
        cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new) →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old)) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr (Ω.substLoan ℓ_new ℓ_old) env' extHook)

end StateRelLeafContracts

/-! ## Section 3: Master `StateRelStepWithEnv`, `StateRelWithEnv`, & `SymPostRefines` Soundness -/

section MasterStateRelSoundness

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- Per-step static local-typing & `dropRoot?` side conditions required by `StateRelLeafHandlers`
    on `weakenToBot`, `moveToAnon`, and `substLoan` (`LocalHoleMovePayloadOk`,
    `BoxDerefPtrCoherence`, and `substSymB` are unconditionally discharged internally via
    Mode-A/Mode-B `PureStateRelStepOk`, `srj_boxDerefPtrCoherence_localHole_bot_or_move`,
    and `copySymBindings`). -/
inductive StateRelStepSideCond
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (_γt : LLBCThreadId) (_γf : GName) (_fr : StackFrame (BasicMem T))
    (_env_exec : SymExecEnv sc.ctx) :
    SymState → StateRelStep → SymState →
    (SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)) → Prop where
  | weakenToBot {Ω Ω' : SymState} {h : SymHole} {ty : SymTy} {xf} :
      (∀ x C, h = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) →
        ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty →
          LocalHoleDeinitOk sc C τ_x pty) →
      StateRelStepSideCond sc _γt _γf _fr _env_exec Ω (.weakenToBot h ty) Ω' xf
  | moveToAnon {Ω Ω' : SymState} {h : SymHole} {u : LLBC.Unnamed} {ty : SymTy} {xf} :
      (h = .localHole 1 .hole →
        sc.dropRoot? = none ∨ ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans) →
      (∀ x C, h = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) →
        ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty →
          LocalHoleDeinitOk sc C τ_x pty) →
      (∀ x, h = .localHole x .hole → (x ≠ 1 ∨ sc.dropRoot? = none) →
        ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty →
          SymPolyTyCompat sc.env τ_x pty) →
      StateRelStepSideCond sc _γt _γf _fr _env_exec Ω (.moveToAnon h u ty) Ω' xf
  | substLoan {Ω Ω' : SymState} {ℓ_new ℓ_old : LLBC.Loan} {xf} :
      (∀ cfg, sc.dropRoot? = some cfg → StateWF krate sc.opaqueAdts sc.ext Ω →
        cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new) →
      StateRelStepSideCond sc _γt _γf _fr _env_exec Ω (.substLoan ℓ_new ℓ_old) Ω' xf
  | other {Ω Ω' : SymState} {step : StateRelStep} {xf} :
      (match step with
       | .weakenToBot .. | .moveToAnon .. | .substLoan .. => False
       | _ => True) →
      StateRelStepSideCond sc _γt _γf _fr _env_exec Ω step Ω' xf

theorem StateRelStepSideCond.substLoan_none
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (hnone : sc.dropRoot? = none)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) {Ω Ω' : SymState} {ℓ_new ℓ_old : LLBC.Loan} {xf} :
    StateRelStepSideCond sc γt γf fr env_exec Ω (.substLoan ℓ_new ℓ_old) Ω' xf :=
  .substLoan (fun _ hc _ => by rw [hnone] at hc; cases hc)

/-- Multi-step side-condition witness mirroring `StateRelWithEnv` across every intermediate step. -/
inductive StateRelTraceSideCond
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) :
    ∀ {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)},
      StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
      SymExecEnv sc.ctx → Prop where
  | nil (Ω₀ : SymState) (halive : Ω₀.boxDerefPtrsAlive) (env_exec : SymExecEnv sc.ctx) :
      StateRelTraceSideCond sc γt γf fr (.nil Ω₀ halive) env_exec
  | cons {Ω₀ Ω₁ Ω₂ : SymState} {step : StateRelStep}
      {xf₁ xf₂ : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      {hstep : StateRelStepWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₀ step Ω₁ xf₁}
      {hrest : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ Ω₂ xf₂}
      {env_exec : SymExecEnv sc.ctx} :
      StateRelStepSideCond sc γt γf fr env_exec Ω₀ step Ω₁ xf₁ →
      (∀ env₁ : SymExecEnv sc.ctx, StateRelTraceSideCond sc γt γf fr hrest env₁) →
      StateRelTraceSideCond sc γt γf fr (.cons hstep hrest) env_exec

theorem StateRelTraceSideCond.of_stepSide
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (hside : ∀ {Ω₀ Ω₁ : SymState} {step : StateRelStep}
      {xf₁ : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (env₀ : SymExecEnv sc.ctx),
      StateRelStepWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₀ step Ω₁ xf₁ →
      StateRelStepSideCond sc γt γf fr env₀ Ω₀ step Ω₁ xf₁)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (env_exec : SymExecEnv sc.ctx) :
    StateRelTraceSideCond sc γt γf fr hrel env_exec := by
  induction hrel generalizing env_exec with
  | nil Ω₀ halive => exact .nil Ω₀ halive env_exec
  | cons hstep _ ih => exact .cons (hside env_exec hstep) ih

/-- Pure function-level static side-condition bundle for `StateRelWithEnv` (`[P1-1]`/`[P1-2]`/`[P1-4]`/`[P1-9]`):
    depends ONLY on `sc` (zero per-step, per-state, or per-`env_exec` obligations) and discharges
    `StateRelStepSideCond` and `StateRelTraceSideCond` uniformly across all `StateRelStepWithEnv`
    and `StateRelWithEnv` derivations (both ordinary functions and `drop_glue`). -/
structure StateRelStaticSideOk (sc : CharonStateCtx T GF Eff pc krate fd) : Prop where
  hFuel : BundleFuelStable T pc.bundle
  hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx
  hdropLoanExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans
  hlocalCompat : ∀ x τ_x pty, (x ≠ 1 ∨ sc.dropRoot? = none) →
    sc.localTy? x = some τ_x → sc.localPty? x = some pty → SymPolyTyCompat sc.env τ_x pty

theorem StateRelStaticSideOk.stepSideCond
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (hok : StateRelStaticSideOk sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx)
    {Ω Ω' : SymState} {step : StateRelStep}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hstep : StateRelStepWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω step Ω' xf) :
    StateRelStepSideCond sc γt γf fr env_exec Ω step Ω' xf := by
  cases hstep with
  | @pureStep _ _ step hrel hpure hpureOk =>
    cases step with
    | weakenToBot h ty =>
      refine .weakenToBot fun x C hh hndg_x τ_x pty hty_x hpty_x => ?_
      subst hh
      cases hrel with
      | weakenToBot _ hnb _ _ _ _ =>
        exact ⟨hok.hFuel, hok.hDeinit,
          Or.inr ⟨Or.inr ⟨hnb, hpureOk.2⟩, hok.hlocalCompat x τ_x pty hndg_x hty_x hpty_x⟩⟩
    | moveToAnon h u ty =>
      refine .moveToAnon
        (fun _ => Or.inr hok.hdropLoanExt)
        (fun x C hh hndg_x τ_x pty hty_x hpty_x => ?_)
        (fun x _ hndg_x τ_x pty hty_x hpty_x => hok.hlocalCompat x τ_x pty hndg_x hty_x hpty_x)
      subst hh
      cases hrel with
      | moveToAnon hread _ _ hnb _ _ _ _ =>
        have hp2 := hpureOk.2
        simp only [hread] at hp2
        exact ⟨hok.hFuel, hok.hDeinit,
          Or.inr ⟨Or.inr ⟨hnb, hp2.1⟩, hok.hlocalCompat x τ_x pty hndg_x hty_x hpty_x⟩⟩
    | eraseAnon _ | eraseAllAnons | splitProjTuple ..
    | splitProjRegions .. | absEndSharedLoanDrop .. | absEndDupSharedBorrow ..
    | absPerm .. | pushEmptyAbs .. =>
      exact .other trivial
    | _ =>
      exact False.elim hpure
  | substLoan hfresh hvalid _ =>
    refine .substLoan fun cfg hdg hwf => ?_
    have hext := hok.hdropLoanExt cfg hdg
    exact ⟨fun h => by
        subst h
        exact hvalid.elim (fun hm => hwf.countingWF.mutCons.extDisjMut cfg.ptrLoan hext hm.1)
          (fun hs => hwf.countingWF.mutCons.extDisjShr cfg.ptrLoan hext hs.1),
      fun h => by
        subst h
        exact hwf.countingWF.mutCons.loanFresh_not_mem_extLoans hfresh hext⟩
  | freshSharedBorrow .. | freshSharedLoan .. | clearAbs .. | splitProjAdt .. | valToSym ..
  | valToSymB .. | substSymB .. | anonToAbs .. | borToAbs ..
  | freshMutLoanAbs .. | reborrowMutBorAbs .. | reborrowMutLoanAbs ..
  | mergeAbs .. | mergeParentChild .. =>
    exact .other trivial

theorem StateRelStaticSideOk.traceSideCond
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (hok : StateRelStaticSideOk sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (env_exec : SymExecEnv sc.ctx) :
    StateRelTraceSideCond sc γt γf fr hrel env_exec :=
  StateRelTraceSideCond.of_stepSide γt γf fr
    (fun env₀ hstep => hok.stepSideCond γt γf fr env₀ hstep) hrel env_exec

/-- Exhaustive 25-constructor `.pureStep` dispatcher preserving `extHook`. -/
theorem stateRelPureStep_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (leaves : StateRelLeafHandlers sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {step : StateRelStep}
    (hrel : StateRelStepRel krate sc.opaqueAdts Ω step Ω')
    (hpure : match step with
      | .weakenToBot .. | .moveToAnon .. | .eraseAnon .. | .eraseAllAnons
      | .splitProjTuple .. | .splitProjRegions ..
      | .absEndSharedLoanDrop .. | .absEndDupSharedBorrow ..
      | .absPerm .. | .pushEmptyAbs .. => True
      | _ => False)
    (hpureOk : PureStateRelStepOk Ω Ω' step)
    (hside : StateRelStepSideCond sc γt γf fr env_exec Ω step Ω' (fun env => pure env)) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) := by
  cases step with
  | weakenToBot h ty =>
    cases hside with
    | weakenToBot hdeinit =>
      exact leaves.weakenToBot_sound γt γf fr env_exec TermPost Ψ hrel hpureOk hdeinit
    | other hf => exact False.elim hf
  | moveToAnon h u ty =>
    cases hside with
    | moveToAnon hndg hdeinit hcomp_hole =>
      exact leaves.moveToAnon_sound γt γf fr env_exec TermPost Ψ hrel hpureOk hndg hdeinit hcomp_hole
    | other hf => exact False.elim hf
  | eraseAnon u =>
    exact leaves.eraseAnon_sound γt γf fr env_exec TermPost Ψ hrel
  | eraseAllAnons =>
    exact leaves.eraseAllAnons_sound γt γf fr env_exec TermPost Ψ hrel
  | splitProjTuple aid idx =>
    exact leaves.splitProjTuple_sound γt γf fr env_exec TermPost Ψ hrel
  | splitProjRegions aid idx R₁ R₂ =>
    exact leaves.splitProjRegions_sound γt γf fr env_exec TermPost Ψ hrel
  | absEndSharedLoanDrop aid idx =>
    exact leaves.absEndSharedLoanDrop_sound γt γf fr env_exec TermPost Ψ hrel
  | absEndDupSharedBorrow aid idx =>
    exact leaves.absEndDupSharedBorrow_sound γt γf fr env_exec TermPost Ψ hrel
  | absPerm aid es' =>
    exact leaves.absPerm_sound γt γf fr env_exec TermPost Ψ hrel
  | pushEmptyAbs aid regions =>
    exact leaves.pushEmptyAbs_sound γt γf fr env_exec TermPost Ψ hrel
  | _ =>
    exact False.elim hpure

/-- **Master `StateRelStepWithEnv` Soundness (`LUpd1`)**:
    dispatches all **16** constructors of `StateRelStepWithEnv` (`SemanticsITreeStmts.lean`)
    with exact Phase-2 arities and `extHook : CharonExtPinHook T GF sc`. -/
theorem stateRelStepWithEnv_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (leaves : StateRelLeafHandlers sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {step : StateRelStep}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hstep : StateRelStepWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω step Ω' xf)
    (hside : StateRelStepSideCond sc γt γf fr env_exec Ω step Ω' xf) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) := by
  cases hstep with
  | pureStep hrel hpure hpureOk =>
    dsimp only []
    exact stateRelPureStep_sound sc leaves γt γf fr env_exec TermPost Ψ
      hrel (by cases step <;> simp_all) hpureOk hside
  | freshSharedBorrow valOf hrel _hlook hnotInShr hval =>
    dsimp only []
    exact leaves.freshSharedBorrow_sound γt γf fr env_exec TermPost Ψ valOf hrel hnotInShr hval
  | freshSharedLoan h1 hloc hnoSlice h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    dsimp only []
    exact leaves.freshSharedLoan_sound γt γf fr env_exec TermPost Ψ
      h1 (by simp [SymHole.hasPhysicalPlace, hloc]) (fun _ => hnoSlice) h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | @clearAbs A h1 h2 h3 h4 h5 h6 =>
    exact leaves.clearAbs_sound γt γf fr env_exec TermPost Ψ (Ω := Ω) (A := A) h1 h2 h3 h4 h5 h6
  | @splitProjAdt A idx e pre suf repl h1 h2 h3 h4 h5 h6 =>
    exact leaves.splitProjAdt_sound γt γf fr env_exec TermPost Ψ
      (Ω := Ω) (A := A) (idx := idx) (e := e) (pre := pre) (suf := suf) (repl := repl)
      h1 h2 h3 h4 h5 h6
  | valToSym valOf h1 h2 hbox h4 h5 h6 h7 h8 h9 =>
    dsimp only []
    exact leaves.valToSym_sound γt γf fr env_exec TermPost Ψ valOf h1 h2 h4 h5 h6 h7 h8 h9 hbox
  | valToSymB valOf h1 h2 h3 h4 hbox h6 h7 h8 h9 h10 h11 h12 htyNoErased h14 h15 h16 h17 h18 h19 h20 h21 =>
    dsimp only []
    exact leaves.valToSymB_sound γt γf fr env_exec TermPost Ψ valOf
      h1 h2 h3 h4 h6 h7 h8 h9 h10 h11 h12 htyNoErased h14 h15 h16 h17 h18 h19 h20 h21 hbox
  | substSymB h1 h2 h3 =>
    dsimp only []
    exact leaves.substSymB_sound γt γf fr env_exec TermPost Ψ h1 h2 h3
  | substLoan h1 h2 h3 =>
    dsimp only []
    cases hside with
    | substLoan hptr_ne =>
      exact leaves.substLoan_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 hptr_ne
    | other hf => exact False.elim hf
  | anonToAbs h1 hbox h3 h4 h5 h6 h7 =>
    exact leaves.anonToAbs_sound γt γf fr env_exec TermPost Ψ h1 h3 h4 h5 h6 h7 hbox
  | borToAbs h1 hbox h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    exact leaves.borToAbs_sound γt γf fr env_exec TermPost Ψ
      h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hbox
  | freshMutLoanAbs valOf h1 h2 h3 h4 hbox h6 h7 h8 h9 h10 h11 h12 h13 =>
    dsimp only []
    exact leaves.freshMutLoanAbs_sound γt γf fr env_exec TermPost Ψ valOf
      h1 h2 h3 h4 h6 h7 h8 h9 h10 h11 h12 h13 hbox
  | reborrowMutBorAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    dsimp only []
    exact leaves.reborrowMutBorAbs_sound γt γf fr env_exec TermPost Ψ
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | reborrowMutLoanAbs h1 h2 h3 h4 h5 h6 h7 h8 =>
    dsimp only []
    exact leaves.reborrowMutLoanAbs_sound γt γf fr env_exec TermPost Ψ
      h1 h2 h3 h4 h5 h6 h7 h8
  | @mergeAbs A₁ A₂ A_merged hA₁ hA₂ hrel hnoConflict hnoOrphan hnoCrossWire hcanEnd_ne hnonEnd₁ hnonEnd₂ hnoDualBor =>
    dsimp only []
    exact leaves.mergeAbs_sound γt γf fr env_exec TermPost Ψ
      (Ω := Ω) (A₁ := A₁) (A₂ := A₂) (A_merged := A_merged)
      hA₁ hA₂ hrel hnoConflict hnoOrphan hnoCrossWire hcanEnd_ne hnonEnd₁ hnonEnd₂ hnoDualBor
  | @mergeParentChild A₁ A₂ A_merged hA₁ hA₂ hrel hnoConflict hnoNested hnoOrphan hparentCanEnd hnoCrossWire hcanEnd_ne hnonEnd₁ hnonEnd₂ hnoDualBor =>
    dsimp only []
    exact leaves.mergeParentChild_sound γt γf fr env_exec TermPost Ψ
      (Ω := Ω) (A₁ := A₁) (A₂ := A₂) (A_merged := A_merged)
      hA₁ hA₂ hrel hnoConflict hnoNested hnoOrphan hparentCanEnd hnoCrossWire hcanEnd_ne hnonEnd₁ hnonEnd₂ hnoDualBor

/-- **Master `StateRelWithEnv` Soundness (`LUpd1`, 0 laters)** preserving `extHook`. -/
theorem stateRelWithEnv_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (leaves : StateRelLeafHandlers sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf) :
    ∀ (env_exec : SymExecEnv sc.ctx) (Ψ : SymExecEnv sc.ctx → IProp GF),
      StateRelTraceSideCond sc γt γf fr hrel env_exec →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx,
          ⌜Ω'.boxDerefPtrsAlive⌝ ∗
          Ψ env' ∗
          CharonStateInterp sc γt γf fr Ω' env' extHook) := by
  intro env_exec Ψ hside
  induction hside generalizing Ψ with
  | nil Ω₀ halive env_exec =>
    iintro Hst Hwp
    unfold LUpd1 LUpd
    iintro Hframe Hpool
    irevert Hwp; rw [wpWith_pure]; iintro Hwp
    imod Hwp with Hψ
    imodintro
    iframe Hframe Hpool
    iexists env_exec
    isplitr; · { ipureintro; exact halive }
    iframe Hψ Hst
  | @cons Ω₀ Ω₁ Ω₂ step xf₁ xf₂ hstep _ env_exec hstep_sc _ ih =>
    iintro Hst Hwp
    ihave Hwp_b := wpWith_bind_inv (xf₁ env_exec) xf₂ Ψ $$ Hwp
    ihave Hone := stateRelStepWithEnv_sound sc leaves γt γf fr env_exec TermPost
      (fun env₁ => wpWith (sc.MSpecs γt) ⊤ TermPost (xf₂ env₁) Ψ) hstep hstep_sc $$ Hst Hwp_b
    iapply (LUpd_bind sc.env.hκ.toInstCtx γt γf) $$ Hone
    iintro ⟨%env₁, Hwp₂, Hst₁⟩
    iapply (ih env₁ (fun env' => Ψ env')) $$ Hst₁ Hwp₂

/-- **Master `SymPostRefines` Soundness (`LUpd1`)** preserving `extHook`. -/
theorem symPostRefines_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (leaves : StateRelLeafHandlers sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    {post₁ post₂ : SymPost}
    {xf : SymOutcome → SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (href : SymPostRefines krate sc.opaqueAdts sc.ctx sc.sglobSig post₁ post₂ xf)
    (o : SymOutcome) {Ω₁ : SymState} (hp₁ : post₁.get o = some Ω₁)
    (env_exec : SymExecEnv sc.ctx) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    ∃ Ω₂ : SymState,
      post₂.get o = some Ω₂ ∧
      Ω₂.boxDerefPtrsAlive = true ∧
      (∀ (hside : StateRelTraceSideCond sc γt γf fr (href o Ω₁ hp₁).choose_spec.2 env_exec),
        CharonStateInterp sc γt γf fr Ω₁ env_exec extHook -∗
        wpWith (sc.MSpecs γt) ⊤ TermPost (xf o env_exec) Ψ -∗
        LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
          iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω₂ env' extHook)) := by
  let Ω₂ := (href o Ω₁ hp₁).choose
  let hsp := (href o Ω₁ hp₁).choose_spec
  refine ⟨Ω₂, hsp.1, StateRelWithEnv.boxDerefPtrsAlive_target hsp.2, fun hside => ?_⟩
  iintro Hst Hwp
  ihave Hupd := stateRelWithEnv_sound sc leaves γt γf fr TermPost hsp.2 env_exec Ψ hside $$ Hst Hwp
  iapply (LUpd_mono sc.env.hκ.toInstCtx γt γf) $$ [] Hupd
  iintro ⟨%env', _, Hψ, Hst'⟩
  iexists env'
  iframe Hψ Hst'

/-- Trace-free `StateRelWithEnv` soundness under pure function-level `StateRelStaticSideOk sc`. -/
theorem stateRelWithEnv_sound_of_staticOk
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (leaves : StateRelLeafHandlers sc extHook)
    (hok : StateRelStaticSideOk sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (env_exec : SymExecEnv sc.ctx) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx,
        ⌜Ω'.boxDerefPtrsAlive⌝ ∗
        Ψ env' ∗
        CharonStateInterp sc γt γf fr Ω' env' extHook) :=
  stateRelWithEnv_sound sc leaves γt γf fr TermPost hrel env_exec Ψ
    (hok.traceSideCond γt γf fr hrel env_exec)

/-- Trace-free `SymPostRefines` soundness under pure function-level `StateRelStaticSideOk sc`. -/
theorem symPostRefines_sound_of_staticOk
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (leaves : StateRelLeafHandlers sc extHook)
    (hok : StateRelStaticSideOk sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    {post₁ post₂ : SymPost}
    {xf : SymOutcome → SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (href : SymPostRefines krate sc.opaqueAdts sc.ctx sc.sglobSig post₁ post₂ xf)
    (o : SymOutcome) {Ω₁ : SymState} (hp₁ : post₁.get o = some Ω₁)
    (env_exec : SymExecEnv sc.ctx) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    ∃ Ω₂ : SymState,
      post₂.get o = some Ω₂ ∧
      Ω₂.boxDerefPtrsAlive = true ∧
      (CharonStateInterp sc γt γf fr Ω₁ env_exec extHook -∗
        wpWith (sc.MSpecs γt) ⊤ TermPost (xf o env_exec) Ψ -∗
        LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
          iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω₂ env' extHook)) := by
  obtain ⟨Ω₂, hp₂, halive, hupd⟩ :=
    symPostRefines_sound sc leaves γt γf fr TermPost href o hp₁ env_exec Ψ
  exact ⟨Ω₂, hp₂, halive, hupd (hok.traceSideCond γt γf fr _ env_exec)⟩

end MasterStateRelSoundness

/-! ## Section 4: `LAstWP` & `CharonSimInv` Consumer Bridges (`M60` / `M61` / `M66`) -/

section StateRelConsumerBridges

private theorem stateRel_lupd1_mask_shift
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} {κ₁ κ₂ : InstCtx T GF pc sem} (hκ : κ₁ = κ₂)
    (γt : LLBCThreadId) (γf : GName) (E₁ E₂ : CoPset) (P : IProp GF) :
    LUpd1 κ₂ γt γf ⊤ E₁ P ∗ NaPool γt E₁ ⊢@{IProp GF}
      LUpd1 κ₁ γt γf ⊤ E₂ iprop(NaPool γt E₁ ∗ P) := by
  subst hκ
  unfold LUpd1 LUpd
  iintro ⟨Hu, Hpu⟩ Hframe Hpe
  imod Hu $$ Hframe Hpu with ⟨Hframe', Hpu', HP⟩
  imodintro
  iframe Hframe' Hpe Hpu' HP

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- Lift `stateRelWithEnv_sound` over `CharonSimInv` to `LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask`. -/
theorem stateRelWithEnv_entryLUpd1
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc sc.env.hκ.sem}
    (hκ : ctx.κ = sc.env.hκ.toInstCtx)
    (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (leaves : StateRelLeafHandlers sc)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
    (hside : StateRelTraceSideCond sc ci.γt ci.γf fr hrel env_exec)
    (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env' : SymExecEnv sc.ctx,
        ⌜Ω'.boxDerefPtrsAlive⌝ ∗
        Ψ env' ∗
        CharonSimInv sc ci TermPost extPin fr Ω' env') := by
  iintro Hsim Hwp
  icases CharonSimInv_elim $$ Hsim with ⟨%hNoUb, Hstate, Hpu, Hext⟩
  ihave Hupd := stateRelWithEnv_sound sc leaves ci.γt ci.γf fr TermPost hrel env_exec Ψ hside
    $$ Hstate Hwp
  ihave Hupd_entry := stateRel_lupd1_mask_shift hκ ci.γt ci.γf (↑unsyncN) ci.entryMask _
    $$ [Hupd Hpu]
  · iframe Hupd Hpu
  iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hext] Hupd_entry
  iintro ⟨Hpu', %env', %halive, Hψ, Hstate'⟩
  iexists env'
  isplitr; · { ipureintro; exact halive }
  isplitl [Hψ]; · iexact Hψ
  iapply (CharonSimInv_intro hNoUb) $$ Hstate' Hpu' Hext

/-- Direct `LAstWP` pre-coarsening bridge (`SymEval.stateRelPre`, `SymEval.loop`, & `StmtSoundDrop`). -/
theorem stateRelWithEnv_lastWP_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc sc.env.hκ.sem}
    (hκ : ctx.κ = sc.env.hκ.toInstCtx)
    (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (leaves : StateRelLeafHandlers sc)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
    (hside : StateRelTraceSideCond sc ci.γt ci.γf fr hrel env_exec)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {stmts : List MiniRust.LLBC.Reg.Statement} {laPost : LAstPost T GF}
    {st : AstState T ctx ci (stmts.map MiniRust.LLBC.Reg.Statement.erase)} :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Ψ -∗
    (∀ env' : SymExecEnv sc.ctx,
      ⌜Ω'.boxDerefPtrsAlive⌝ -∗
      Ψ env' -∗
      CharonSimInv sc ci TermPost extPin fr Ω' env' -∗
      LAstWP ctx ci TermPost ci.entryMask (stmts.map MiniRust.LLBC.Reg.Statement.erase) laPost st) -∗
    LAstWP ctx ci TermPost ci.entryMask (stmts.map MiniRust.LLBC.Reg.Statement.erase) laPost st := by
  iintro Hsim Hwp Hk
  ihave Hupd := stateRelWithEnv_entryLUpd1 sc hκ ci TermPost extPin leaves hrel fr env_exec hside Ψ
    $$ Hsim Hwp
  iapply (last_lupd (ctx := ctx) (ci := ci)) $$ Hupd
  iintro ⟨%env', %halive, Hψ, Hsim'⟩
  iapply Hk $$ %env' [] Hψ Hsim'
  ipureintro; exact halive

/-- `extHook`-parameterized `LUpd1` bridge over `CharonStateInterp ... extHook` + `NaPool`
    for `FnSoundInitAndFinal` (`M64`). -/
theorem stateRelWithEnv_extHook_lastWP_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc sc.env.hκ.sem}
    (hκ : ctx.κ = sc.env.hκ.toInstCtx)
    (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (extHook : CharonExtPinHook T GF sc)
    (leaves : StateRelLeafHandlers sc extHook)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
    (hside : StateRelTraceSideCond sc ci.γt ci.γf fr hrel env_exec)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {stmts : List MiniRust.LLBC.Reg.Statement} {laPost : LAstPost T GF}
    {st : AstState T ctx ci (stmts.map MiniRust.LLBC.Reg.Statement.erase)} :
    CharonStateInterp sc ci.γt ci.γf fr Ω env_exec extHook -∗
    NaPool ci.γt (↑unsyncN) -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Ψ -∗
    (∀ env' : SymExecEnv sc.ctx,
      ⌜Ω'.boxDerefPtrsAlive⌝ -∗
      Ψ env' -∗
      CharonStateInterp sc ci.γt ci.γf fr Ω' env' extHook -∗
      NaPool ci.γt (↑unsyncN) -∗
      LAstWP ctx ci TermPost ci.entryMask (stmts.map MiniRust.LLBC.Reg.Statement.erase) laPost st) -∗
    LAstWP ctx ci TermPost ci.entryMask (stmts.map MiniRust.LLBC.Reg.Statement.erase) laPost st := by
  iintro Hstate Hpool Hwp Hk
  ihave Hupd := stateRelWithEnv_sound sc leaves ci.γt ci.γf fr TermPost hrel env_exec Ψ hside
    $$ Hstate Hwp
  ihave Hupd_entry := stateRel_lupd1_mask_shift hκ ci.γt ci.γf (↑unsyncN) ci.entryMask _
    $$ [Hupd Hpool]
  · iframe Hupd Hpool
  iapply (last_lupd (ctx := ctx) (ci := ci)) $$ Hupd_entry
  iintro ⟨Hpool', %env', %halive, Hψ, Hstate'⟩
  iapply Hk $$ %env' [] Hψ Hstate' Hpool'
  ipureintro; exact halive

/-- `{extHook}`-parameterized `CharonSimInv` `entryMask` lift under pure `StateRelStaticSideOk sc`
    (resolving `[MISMATCH-3]` with zero per-trace side conditions). -/
theorem stateRelWithEnv_entryLUpd1_of_staticOk
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc sc.env.hκ.sem}
    (hκ : ctx.κ = sc.env.hκ.toInstCtx)
    (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    {extHook : CharonExtPinHook T GF sc}
    (leaves : StateRelLeafHandlers sc extHook)
    (hok : StateRelStaticSideOk sc)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
    (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env' : SymExecEnv sc.ctx,
        ⌜Ω'.boxDerefPtrsAlive⌝ ∗
        Ψ env' ∗
        CharonSimInv sc ci TermPost extPin fr Ω' env' extHook) := by
  iintro Hsim Hwp
  icases CharonSimInv_elim $$ Hsim with ⟨%hNoUb, Hstate, Hpu, Hext⟩
  ihave Hupd := stateRelWithEnv_sound_of_staticOk sc leaves hok ci.γt ci.γf fr TermPost hrel env_exec Ψ
    $$ Hstate Hwp
  ihave Hupd_entry := stateRel_lupd1_mask_shift hκ ci.γt ci.γf (↑unsyncN) ci.entryMask _
    $$ [Hupd Hpu]
  · iframe Hupd Hpu
  iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hext] Hupd_entry
  iintro ⟨Hpu', %env', %halive, Hψ, Hstate'⟩
  iexists env'
  isplitr; · { ipureintro; exact halive }
  isplitl [Hψ]; · iexact Hψ
  iapply (CharonSimInv_intro hNoUb) $$ Hstate' Hpu' Hext

/-- Concrete instantiation of `StateRelStaticSideOk sc` directly from `CharonFunStaticWf sc ctx`
    and `InstCtxDeinitOk sc.env.hκ.toInstCtx` (`[P1-1]`, zero `hcompatWf` obligation). -/
theorem StateRelStaticSideOk.of_funStaticWf
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx) :
    StateRelStaticSideOk sc where
  hFuel := hwf.hFuel
  hDeinit := hDeinit
  hdropLoanExt cfg hdg := by
    rw [(hwf.hdropGuard 1).resolve_left (by decide)] at hdg
    cases hdg
  hlocalCompat x τ_x pty _ hty_x hpty_x := by
    have info := hwf.localInfo x τ_x hty_x
    have hpty_eq : info.pty = pty := Option.some.inj (info.hpty.symm.trans hpty_x)
    unfold SymPolyTyCompat
    rw [hwf.hκ, ← hpty_eq]
    exact info.hcompat

/-- Drop-glue constructor of `StateRelStaticSideOk sc` when `sc.dropRoot? = some cfg`. -/
theorem StateRelStaticSideOk.of_withDrop
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hFuel : BundleFuelStable T pc.bundle)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hdropLoanExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans)
    (hlocalCompat : ∀ x τ_x pty, (x ≠ 1 ∨ sc.dropRoot? = none) →
      sc.localTy? x = some τ_x → sc.localPty? x = some pty → SymPolyTyCompat sc.env τ_x pty) :
    StateRelStaticSideOk sc :=
  ⟨hFuel, hDeinit, hdropLoanExt, hlocalCompat⟩

end StateRelConsumerBridges

/-! ## Section 5: Silent Kernel Sanity Canaries (`private example`) -/

section StateRelSoundCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (leaves : StateRelLeafHandlers sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {step : StateRelStep}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hstep : StateRelStepWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω step Ω' xf)
    (hside : StateRelStepSideCond sc γt γf fr env_exec Ω step Ω' xf) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) :=
  stateRelStepWithEnv_sound sc leaves γt γf fr env_exec TermPost Ψ hstep hside

private example
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (leaves : StateRelLeafHandlers sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (hside : StateRelTraceSideCond sc γt γf fr hrel env_exec) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx,
        ⌜Ω'.boxDerefPtrsAlive⌝ ∗ Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) :=
  stateRelWithEnv_sound sc leaves γt γf fr TermPost hrel env_exec Ψ hside

end StateRelSoundCanaries

end Aeneas.IrisWP
