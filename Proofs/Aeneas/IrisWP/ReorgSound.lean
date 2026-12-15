/-
  Wave-3B Master Borrow-Reorganization Soundness Dispatcher
  (`Aeneas.IrisWP.ReorgSound`, Wave-3B Master Glue over `M48..M52`).

  Unifies all **17** constructors of `Aeneas.Sym.ReorgOneWithEnv` and structural induction over
  `Aeneas.Sym.ReorgWithEnv` (`Proofs/Aeneas/Sym/SemanticsITreeStmts.lean`) across the
  6 Wave-3B per-rule modules:
  - `M48` (`ReorgSoundBorrows`): `endShrLoan`, `endShrBorHole`, `activateResBor`,
      `endMutLoanLocal`, `endMutLoanAbs` (5 constructors),
  - `M49a` (`ReorgSoundExpandAdt`): `expandSymTuple`, `expandSymBTuple`, `expandSymStruct`,
      `expandSymBStruct`, `expandSymBox`, `expandSymBBox` (6 constructors),
  - `M49b` (`ReorgSoundExpandRef`): `expandSymRefMut`, `expandSymRefShr` (2 constructors),
  - `M50` (`ReorgSoundSplitPending`): `splitPendingMutBorrow`, `splitPendingMutBorrowMulti`
      (2 constructors),
  - `M51` (`ReorgSoundEndAbsFlat`): `endAbsFlat` (1 constructor),
  - `M52` (`ReorgSoundEndAbsDag`): `endAbsDag` (1 constructor).

  Contents:
  - **Section 1 (`LUpd1AnySteps`, Pure `StateWF` & `boxDerefPtrsAlive` Preservation)**:
      Existential-step update wrapper `LUpd1AnySteps` (absorbing `LUpd1` at `n = 0`),
      plus `ReorgWithEnv.boxDerefPtrsAlive_target` and `ReorgWithEnv.stateWF_preserved`.
  - **Section 2 (`ReorgLeafHandlers`, `ReorgFreezeLeafHandlers`, & `ReorgExtPinStable`)**:
      Exact 17-constructor 0-step `LUpd1` module contract matching `M48..M52` 1-to-1 (`[P1-RS-3]`:
      `endShrLoan` and `activateResBor` are always 0-step `LUpd1` via `ShareStepsZero`),
      `ReorgExtPinStable` (`[P1-RS-2]`) + `mkReorgLeafHandlers{_ext}` + `mkReorgFreezeLeafHandlers{_ext}`.
  - **Section 3 (Master `ReorgOneWithEnv` & `ReorgWithEnv` Soundness Theorems)**:
      - `reorgOneWithEnv_sound` (exhaustive 17-constructor dispatch → `LUpd1`, `[P1-RS-3]`),
      - `reorgWithEnv_cps_sound` (inductive composition over `ReorgWithEnv` into any goal `G`
        closed under `LUpd1AnySteps`, preserving `⌜Ω'.boxDerefPtrsAlive⌝`),
      - `reorgOneWithEnv_lupd1_sound` & `reorgWithEnv_sound` (exhaustive 17-constructor dispatch
        + structural induction over `ReorgWithEnv` → `LUpd1`).
  - **Section 4 (`LAstWP` & `CharonSimInv` Consumer Bridges for `M60` / `M66` / `M64`)**:
      - `reorgWithEnv_lastWP_sound` (zero-credit `CharonSimInv` + `LAstWP` absorption via `last_lupd`,
        parameterized by implicit `extHook`),
      - `reorgWithEnv_extHook_lastWP_sound` (`extHook`-parameterized `LUpd1` + `LAstWP` bridge),
      - `[P1-RSM-1]`: removes unsound `hcredits` / `reorgWithEnv_lastWP_steps_sound`.
-/
import Proofs.Aeneas.IrisWP.CharonStateOps
import Proofs.LLBC.AstWP
import Proofs.Aeneas.IrisWP.ReorgSoundBorrows
import Proofs.Aeneas.IrisWP.ReorgSoundBorrowsNested
import Proofs.Aeneas.IrisWP.ReorgSoundExpandAdt
import Proofs.Aeneas.IrisWP.ReorgSoundExpandRef
import Proofs.Aeneas.IrisWP.ReorgSoundSplitPending
import Proofs.Aeneas.IrisWP.ReorgSoundEndAbsFlat
import Proofs.Aeneas.IrisWP.ReorgSoundEndAbsDagFire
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

/-! ## Section 1: `LUpd1AnySteps` & Pure `ReorgWithEnv` Preservation Helpers -/

section ReorgPrelims

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

/-- Existential-step logical update over `LLBCFrame` and `NaPool`:
    definitionally identical to `M48`'s `ReorgOneWithEnv_endShrLoan_sound` and
    `ReorgOneWithEnv_activateResBor_sound` conclusions, while subsuming `LUpd1` at `n = 0`. -/
noncomputable def LUpd1AnySteps (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (E F : CoPset) (P : IProp GF) : IProp GF :=
  iprop(LLBCFrame κ γt γf -∗ NaPool γt F -∗
    ∃ n : Nat, |={E}[∅]▷=>^[n] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F ∗ P))

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Lift any 0-step `LUpd1` derivation into `LUpd1AnySteps` (`n := 0`). -/
theorem LUpd1AnySteps_of_LUpd1 {κ : InstCtx T GF pc sem} {γt : LLBCThreadId} {γf : GName}
    {E F : CoPset} {P : IProp GF} :
    LUpd1 κ γt γf E F P ⊢@{IProp GF} LUpd1AnySteps κ γt γf E F P := by
  unfold LUpd1 LUpd LUpd1AnySteps
  iintro Hupd Hframe Hpool
  iexists 0
  dsimp only [step_fupdN]
  iapply Hupd $$ Hframe Hpool

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Lift any fixed-step `LUpd1Steps n` derivation into `LUpd1AnySteps`. -/
theorem LUpd1AnySteps_of_LUpd1Steps (n : Nat) {κ : InstCtx T GF pc sem}
    {γt : LLBCThreadId} {γf : GName} {E F : CoPset} {P : IProp GF} :
    LUpd1Steps n κ γt γf E F P ⊢@{IProp GF} LUpd1AnySteps κ γt γf E F P := by
  unfold LUpd1Steps LUpd1AnySteps
  iintro Hupd Hframe Hpool
  iexists n
  iapply Hupd $$ Hframe Hpool

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Monotonicity of `LUpd1AnySteps`. -/
theorem LUpd1AnySteps_mono {κ : InstCtx T GF pc sem} {γt : LLBCThreadId} {γf : GName}
    {E F : CoPset} {P Q : IProp GF} :
    ⊢@{IProp GF} (P -∗ Q) -∗ LUpd1AnySteps κ γt γf E F P -∗ LUpd1AnySteps κ γt γf E F Q := by
  unfold LUpd1AnySteps
  iintro Hpq Hupd Hframe Hpool
  icases Hupd $$ Hframe Hpool with ⟨%n, Hsteps⟩
  iexists n
  have h1 : (P -∗ Q) ∗ (|={E}[∅]▷=>^[n] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F ∗ P)) ⊢@{IProp GF}
      |={E}[∅]▷=>^[n] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F ∗ Q) := by
    refine step_fupdN_frame_left.trans (step_fupdN_mono (fupd_frame_left.trans (BIFUpdate.mono ?_)))
    iintro ⟨Hw, Hfr, Hpl, HP⟩; iframe Hfr Hpl; iapply Hw; iexact HP
  iapply h1
  isplitl [Hpq]; · iexact Hpq
  · iexact Hsteps

/-- Every `ReorgWithEnv` derivation terminates at a state satisfying `Ω'.boxDerefPtrsAlive`
    (`[P1-6]`, enforced at `ReorgWithEnv.nil`). -/
theorem ReorgWithEnv.boxDerefPtrsAlive_target
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {xf : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf) :
    Ω'.boxDerefPtrsAlive := by
  induction h with
  | nil _ halive => exact halive
  | cons _ _ ih => exact ih

/-- Multi-step `StateWF` preservation along `ReorgWithEnv` via `ReorgOneWithEnv.to_reorgOne`
    and `StateWF.reorgOne` (`Proofs/Aeneas/Sym/StateWF/ReorgWF.lean`). -/
theorem ReorgWithEnv.stateWF_preserved
    {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {xf : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (h : ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf) :
    StateWF krate opaqueAdts ext Ω' := by
  induction h with
  | nil => exact hwf
  | cons hstep _ ih => exact ih (hwf.reorgOne hstep.to_reorgOne)

end ReorgPrelims

/-! ## Section 2: 17-Constructor Per-Rule Leaf Contracts (`M48..M52`) -/

section ReorgLeafContracts

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- Exact 17-constructor Wave-3B `ReorgOneWithEnv` soundness bundle matching the exported
    theorem signatures of `M48` (`ReorgSoundBorrows`), `M49a` (`ReorgSoundExpandAdt`),
    `M49b` (`ReorgSoundExpandRef`), `M50` (`ReorgSoundSplitPending`),
    `M51` (`ReorgSoundEndAbsFlat`), and `M52` (`ReorgSoundEndAbsDag`) 1-for-1. -/
structure ReorgLeafHandlers
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : Type where
  /-- `M48` (1/5): `ReorgOneWithEnv.endShrLoan` (`LUpd1`, `[P1-RS-3]`). -/
  endShrLoan_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal},
      h_loan.read? Ω = some (.loanShr ℓ snap) →
      ¬ Ω.containsBorrowShrRes ℓ →
      snap.containsLoan ℓ = false →
      (∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid) →
      h_loan.replaceWithVal? Ω snap = some Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  /-- `M48` (2/5): `ReorgOneWithEnv.endShrBorHole` (`LUpd1`). -/
  endShrBorHole_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {h_bor : SymHole} {v v_bot : SymVal},
      h_bor.read? Ω = some v →
      ((∃ ℓ ty, v = .borrowShr ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Shared)) ∨
       (∃ ℓ ty, v = .borrowRes ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Mut)) ∨
       (∃ ty, v = .borrowFake ty ∧ v_bot = .bot (.ref .erased ty .Shared))) →
      h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
      h_bor.write? Ω v_bot = some Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  /-- `M48` (3/5): `ReorgOneWithEnv.activateResBor` (`LUpd1`, `[P1-RS-3]`, `[P1-B23-RS-2]`). -/
  activateResBor_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ Ω₂ Ω₃ Ω' : SymState} {h_loan h_bor : SymHole}
      {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy} {v v_bor : SymVal},
      h_loan.read? Ω = some (.loanShr ℓ v) →
      h_bor.read? Ω = some (.borrowRes ℓ ty_bor) →
      ((ty_loan = ty_bor ∧ v_bor = v) ∨
        ∃ elemTy elemTy' elemTy₀ es,
          ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
          v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧
          elemTy'.eqUpToRegions elemTy = true) →
      h_loan.insideLoanShr = false →
      h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
      v.canEndMutBor = true →
      h_bor.write? Ω (.bot (.ref .erased ty_bor .Mut)) = some Ω₁ →
      h_loan.write? Ω₁ v = some Ω₂ →
      Ω₂.LoanFresh ℓ →
      h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃ →
      h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  /-- `M50` (1/2): `ReorgOneWithEnv.splitPendingMutBorrow` (`LUpd1`). -/
  splitPendingMutBorrow_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ Ω₂ : SymState} {outerId pipeId : AbsId} {idx : Nat} {h_bor : SymHole}
      {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
      {R_reg : List RegionVar} {A_pipe : RegionAbs}
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in)),
      outerId ≠ pipeId →
      (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in) →
      Ω.UniqueAbsAt outerId →
      h_bor.read? Ω = some (.borrowMut ℓ v_inner) →
      h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
      ty_in.hasBorrows = true ∧ ty_in.flatMut = true →
      v_inner.canSplitPendingMut = true ∧
        (boxDerefPtrPlacesInVal v_inner).isEmpty = true ∧ noBoxDerefIntoMutHole Ω h_bor = true →
      splitPendingArgOK R_reg v_inner ty_in = true →
      R_reg.Nodup ∧ .erased ∉ R_reg →
      h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁ →
      ¬ Ω₁.containsBorrowMut ℓ →
      (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
        (splitPendingByTy R_reg v_inner ty_in).1 = some Ω₂ →
      Ω₂.findAbs? pipeId = some A_pipe →
      Ω₂.UniqueAbsAt pipeId →
      outerId ∈ A_pipe.parents →
      (∀ r ∈ R_reg, Ω.abs.countP (fun A_c => A_c.parents.contains outerId && A_c.regions.contains r) == 1) →
      (∃ A_p, Ω.findAbs? pipeId = some A_p ∧ ∀ r ∈ R_reg, r ∈ A_p.regions) →
      (∃ A_outer, Ω.findAbs? outerId = some A_outer ∧
        ∀ r ∈ ty_in.allRegions, r ≠ .erased → (ty_in.giveBackSlotTy? [r]).isSome →
          r ∈ A_outer.regions ++ R_reg) →
      (∀ outerEs, valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs →
        outerEs.flatMap symAbsOutKeysOfEntry = []) →
      (∀ env a, valOf env = some a ↔
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v_inner ty_in a) →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match valOf env_exec with
         | none => Aeneas.ITree.ub "missing splitPendingMutBorrow value"
         | some a =>
           let vo := (splitPendingByTy R_reg v_inner ty_in).1
           let env_pa := env_exec.partialApplyKey outerId (.loan ℓ) ty_in a
           let env₁ :=
             if vo.hasBorrows then
               env_pa.postMapBack outerId
                 (fun m_out => (splitPendingOuterMap sc.ctx R_reg v_inner ty_in a).union m_out)
             else env_pa
           pure (env₁.postMapBack pipeId
             (splitPendingPostMap sc.ctx (env_exec.innerOrigin ℓ) R_reg v_inner ty_in))) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            (Ω₂.updateAbsEntries pipeId
              (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)) env' extHook)
  /-- `M50` (2/2): `ReorgOneWithEnv.splitPendingMutBorrowMulti` (`LUpd1`). -/
  splitPendingMutBorrowMulti_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ Ω₂ : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
      {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} {targets : List SplitPendingTarget}
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in)),
      targets ≠ [] →
      (targets.map SplitPendingTarget.pipeId).Nodup →
      targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg) →
      (∀ t ∈ targets, t.R_reg.Nodup ∧ .erased ∉ t.R_reg) →
      (∀ t ∈ targets, outerId ≠ t.pipeId) →
      (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in) →
      Ω.UniqueAbsAt outerId →
      h_bor.read? Ω = some (.borrowMut ℓ v_inner) →
      h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
      ty_in.hasBorrows = true ∧ ty_in.nestedMutShapeOk = true →
      v_inner.canSplitPendingMut = true ∧
        (boxDerefPtrPlacesInVal v_inner).isEmpty = true ∧ noBoxDerefIntoMutHole Ω h_bor = true →
      splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true →
      (∀ t ∈ targets, splitPendingTargetNoOverlap t.R_reg v_inner ty_in = true) →
      h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁ →
      ¬ Ω₁.containsBorrowMut ℓ →
      (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
        (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some Ω₂ →
      (∀ t ∈ targets, ∃ A_pipe,
        Ω₂.findAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧ outerId ∈ A_pipe.parents) →
      (∀ t ∈ targets, ∀ r ∈ t.R_reg,
        Ω.abs.countP (fun A_c => A_c.parents.contains outerId && A_c.regions.contains r) == 1) →
      (∀ t ∈ targets, ∃ A_p, Ω.findAbs? t.pipeId = some A_p ∧ ∀ r ∈ t.R_reg, r ∈ A_p.regions) →
      (∃ A_outer, Ω.findAbs? outerId = some A_outer ∧
        ∀ r ∈ ty_in.allRegions, r ≠ .erased → (ty_in.giveBackSlotTy? [r]).isSome →
          r ∈ A_outer.regions ++ targets.flatMap SplitPendingTarget.R_reg) →
      (∀ outerEs, valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some outerEs →
        outerEs.flatMap symAbsOutKeysOfEntry = []) →
      (∀ env a, valOf env = some a ↔
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v_inner ty_in a) →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match valOf env_exec with
         | none => Aeneas.ITree.ub "missing splitPendingMutBorrowMulti value"
         | some a =>
           let R_all := targets.flatMap SplitPendingTarget.R_reg
           let vo := (splitPendingByTyDag R_all v_inner ty_in).1
           let env_pa := env_exec.partialApplyKey outerId (.loan ℓ) ty_in a
           let env₁ :=
             if vo.hasBorrows then
               env_pa.postMapBack outerId
                 (fun m_out => (splitPendingOuterMap sc.ctx R_all v_inner ty_in a).union m_out)
             else env_pa
           let ℓ_orig := env_exec.innerOrigin ℓ
           pure (targets.foldl (fun envAcc t =>
             envAcc.postMapBack t.pipeId
               (splitPendingPostMap sc.ctx ℓ_orig t.R_reg v_inner ty_in)) env₁)) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr (updateAbsListMultiSplit Ω₂ targets v_inner ty_in) env' extHook)
  /-- `M48` (4/5): `ReorgOneWithEnv.endMutLoanLocal` (`LUpd1`). -/
  endMutLoanLocal_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ Ω' : SymState} {h_loan : SymLoanTarget} {h_bor : SymHole}
      {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal},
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
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (endMutLoanLocalEnv sc.ctx ty v_in env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  /-- `M48` (5/5): `ReorgOneWithEnv.endMutLoanAbs` (`LUpd1`). -/
  endMutLoanAbs_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ Ω' : SymState} {aid : AbsId} {idx : Nat} {C : SymValCtx}
      {h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty)),
      (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanMut ℓ ty) →
      h_bor.read? Ω = some (.borrowMut ℓ v_in) →
      (SymLoanTarget.absHole aid idx C).insideLoanShr = false →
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
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match valOf env_exec with
         | some a => pure (env_exec.partialApplyKey aid (.loan ℓ) ty a)
         | none => Aeneas.ITree.ub "missing endMutLoan value") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  /-- `M49a` (1/6): `ReorgOneWithEnv.expandSymTuple` (`LUpd1`). -/
  expandSymTuple_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {t : SymLoanTarget} {σ : SymId}
      {elemTys : List SymTy} {σs : List SymId},
      t.read? Ω = some (.sym σ (.tuple elemTys)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) →
      (∀ ty ∈ elemTys, ty.hasBorrows = false ∧ ty.isSlice = false) →
      σs.length = elemTys.length →
      σs.Nodup →
      (∀ σ' ∈ σs, Ω.SymFresh σ') →
      t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty)) = some Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.tuple elemTys) with
         | none => Aeneas.ITree.ub "missing sym tuple"
         | some a_tup =>
           let tup := cast (sc.ctx.carrier_tuple elemTys) a_tup
           match bindSymsRightProd? sc.ctx σs elemTys tup env_exec.vals with
           | some Γ' => pure (env_exec.withVals (fun _ => Γ'))
           | none => Aeneas.ITree.ub "tuple arity mismatch") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  /-- `M49a` (2/6): `ReorgOneWithEnv.expandSymBTuple` (`LUpd1`). -/
  expandSymBTuple_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ : SymId}
      {elemTys : List SymTy} {σs : List SymId},
      t.read? Ω = some (.symB σ (.tuple elemTys)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) →
      σs.length = elemTys.length →
      σs.Nodup →
      (∀ σ' ∈ σs, Ω.SymFresh σ') →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans ∧
          (SymTy.tuple ts').eqUpToRegions (.tuple elemTys) = true) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple elemTys).containsRegion ρ = true)) →
      t.replaceWithVal? Ω
        (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) = some Ω₁ →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.tuple elemTys) with
         | none => Aeneas.ITree.ub "missing symB tuple"
         | some a_tup =>
           let tup := cast (sc.ctx.carrier_tuple elemTys) a_tup
           match bindSymsRightProd? sc.ctx σs elemTys tup env_exec.vals with
           | some Γ' =>
             pure (prePackTupleBacks sc.ctx Ω₁.abs σ σs elemTys tup
               (env_exec.withVals (fun _ => Γ')))
           | none => Aeneas.ITree.ub "tuple arity mismatch") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            { Ω₁ with abs := Ω₁.abs.map fun A =>
                { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } } env' extHook)
  /-- `M49a` (3/6): `ReorgOneWithEnv.expandSymStruct` (`LUpd1`). -/
  expandSymStruct_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {t : SymLoanTarget} {σ : SymId}
      {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
      {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
      {σs : List SymId},
      t.read? Ω = some (.sym σ (.adt id rs ts cs trs)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      ((∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
        (∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in))) →
      structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (var?, fieldTys) →
      ((SymTy.adt id rs ts cs trs).hasBorrows = false ∧
        ∀ ty ∈ fieldTys, ty.hasBorrows = false ∧ ty.isSlice = false) →
      σs.length = fieldTys.length →
      σs.Nodup →
      (∀ σ' ∈ σs, Ω.SymFresh σ') →
      t.replaceWithVal? Ω
        (let fs := (σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty
         match var? with
         | none => .tuple fs
         | some (vid, disc) => .variant id vid disc fs) = some Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.adt id rs ts cs trs) with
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
               match bindSymPairsTyped? sc.ctx (σs.zip fieldTys)
                   (unpackRightProd sc.ctx fts tup) env_exec.vals with
               | some Γ' => pure (env_exec.withVals (fun _ => Γ'))
               | none => Aeneas.ITree.ub "variant struct arity mismatch"
             | none => Aeneas.ITree.ub "unpackVariant failed") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  /-- `M49a` (4/6): `ReorgOneWithEnv.expandSymBStruct` (`LUpd1`). -/
  expandSymBStruct_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ : SymId}
      {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
      {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
      {σs : List SymId},
      t.read? Ω = some (.symB σ (.adt id rs ts cs trs)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      ((∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
        (∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in))) →
      structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (var?, fieldTys) →
      σs.length = fieldTys.length →
      σs.Nodup →
      (∀ σ' ∈ σs, Ω.SymFresh σ') →
      (∀ tᵢ ∈ fieldTys, ∀ ρ ∈ tᵢ.allRegions,
        ρ = .erased ∨ (SymTy.adt id rs ts cs trs).containsRegion ρ = true) →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ id' rs' ts' cs' trs', e.ty? = some (.adt id' rs' ts' cs' trs') ∧ e.kind = .projLoans ∧
          (SymTy.adt id' rs' ts' cs' trs').eqUpToRegions (.adt id rs ts cs trs) = true) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple fieldTys).containsRegion ρ = true)) →
      t.replaceWithVal? Ω
        (let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty
         match var? with
         | none => .tuple fs
         | some (vid, disc) => .variant id vid disc fs) = some Ω₁ →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.adt id rs ts cs trs) with
         | none => Aeneas.ITree.ub "missing symB struct"
         | some a_adt =>
           match var? with
           | none =>
             match sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt with
             | some tup =>
               match bindSymsRightProd? sc.ctx σs fieldTys tup env_exec.vals with
               | some Γ' =>
                 pure (prePackAdtBacks sc.ctx Ω₁.abs σ id rs ts cs trs none fieldTys tup
                   (σs.zip fieldTys) (env_exec.withVals (fun _ => Γ')))
               | none => Aeneas.ITree.ub "struct arity mismatch"
             | none => Aeneas.ITree.ub "unpackStruct failed"
           | some (vid, _) =>
             match sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt with
             | some (_, _, ⟨fts, tup⟩) =>
               match bindSymPairsTyped? sc.ctx (σs.zip fieldTys)
                   (unpackRightProd sc.ctx fts tup) env_exec.vals with
               | some Γ' =>
                 pure (prePackAdtBacks sc.ctx Ω₁.abs σ id rs ts cs trs (some vid) fts tup
                   (σs.zip fieldTys) (env_exec.withVals (fun _ => Γ')))
               | none => Aeneas.ITree.ub "variant struct arity mismatch"
             | none => Aeneas.ITree.ub "unpackVariant failed") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            { Ω₁ with abs := Ω₁.abs.map fun A =>
                { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } } env' extHook)
  /-- `M49a` (5/6): `ReorgOneWithEnv.expandSymBox` (`LUpd1`). -/
  expandSymBox_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy},
      t.read? Ω = some (.sym σ (.box innerTy)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) →
      innerTy.hasBorrows = false ∧ innerTy.isSlice = false →
      Ω.SymFresh σ' →
      t.replaceWithVal? Ω (.box (.sym σ' innerTy)) = some Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.box innerTy) with
         | some a_box => pure (env_exec.insertVal σ' innerTy (cast (sc.ctx.carrier_box innerTy) a_box))
         | none => Aeneas.ITree.ub "missing sym box") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  /-- `M49a` (6/6): `ReorgOneWithEnv.expandSymBBox` (`LUpd1`). -/
  expandSymBBox_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy},
      t.read? Ω = some (.symB σ (.box innerTy)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) →
      Ω.SymFresh σ' →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans ∧
          (SymTy.box bt).eqUpToRegions (.box innerTy) = true) ∧
        (∀ ρ ∈ e.regions, innerTy.containsRegion ρ = true)) →
      t.replaceWithVal? Ω (.box (SymVal.mkSym σ' innerTy)) = some Ω₁ →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.box innerTy) with
         | some a_box =>
           let env₁ := env_exec.insertVal σ' innerTy (cast (sc.ctx.carrier_box innerTy) a_box)
           pure (prePackBoxBacks sc.ctx Ω₁.abs σ σ' innerTy env₁)
         | none => Aeneas.ITree.ub "missing symB box") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            { Ω₁ with abs := Ω₁.abs.map fun A =>
                { A with entries := expandSymBoxInEntries σ σ' innerTy A.entries } } env' extHook)
  /-- `M49b` (1/2): `ReorgOneWithEnv.expandSymRefMut` (`LUpd1`). -/
  expandSymRefMut_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {h : SymHole} {σ σ_in : SymId} {ρ : RegionVar}
      {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId},
      h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)) →
      h.insideLoanShr = false →
      innerTy.hasBorrows = false →
      ρ ≠ .erased →
      (∀ r ∈ innerTy.allRegions, r = .erased ∨ r = ρ) →
      Ω.LoanFresh ℓ → Ω.SymFresh σ_in → Ω.AbsIdFresh aid →
      h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁ →
      expandSymRefMutReady Ω σ = true →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.ref ρ innerTy .Mut) with
         | some a_ref =>
           let env₁ := (env_exec.insertVal σ_in innerTy
             (cast (sc.ctx.carrier_ref ρ innerTy .Mut) a_ref)).mintFreshLoan Ω.allLoans ℓ
           pure (env₁.insertBack aid fun m_in =>
             match m_in.getTyped? (.loan ℓ) innerTy with
             | some a => pure ((SlotValMap.empty sc.ctx).insert (.proj σ ρ) innerTy a)
             | none => Aeneas.ITree.ub "missing expandSymRefMut input")
         | none => Aeneas.ITree.ub "missing symB mut ref") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            (Ω₁.pushAbs (RegionAbs.mk aid [ρ] []
              [.projBorrows σ (.ref ρ innerTy .Mut) [ρ], .loanMut ℓ innerTy] true)) env' extHook)
  /-- `M49b` (2/2): `ReorgOneWithEnv.expandSymRefShr` (`LUpd1`). -/
  expandSymRefShr_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ σ_in : SymId} {ρ : RegionVar}
      {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId},
      t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared)) →
      (∀ aid₀, t.absId? = some aid₀ → Ω.UniqueAbsAt aid₀) →
      (∀ aid₀ idx C, t = .absHole aid₀ idx C → C ≠ .hole) →
      innerTy.flatMut = true ∧ innerTy.hasMutBorrow = false →
      ρ ≠ .erased →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∀ ρ' ∈ e.regions, ρ' = ρ ∨ innerTy.containsRegion ρ' = true) ∧
        (∃ ρ₀ inner₀, e.ty? = some (.ref ρ₀ inner₀ .Shared))) →
      Ω.LoanFresh ℓ → Ω.SymFresh σ_in → Ω.AbsIdFresh aid →
      t.replaceWithVal? Ω (.borrowShr ℓ innerTy) = some Ω₁ →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.ref ρ innerTy .Shared) with
         | some a_ref =>
           let env₁ := (env_exec.insertVal σ_in innerTy
             (cast (sc.ctx.carrier_ref ρ innerTy .Shared) a_ref)).mintFreshLoan Ω.allLoans ℓ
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
         | none => Aeneas.ITree.ub "missing symB shr ref") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            (SymState.pushAbs
              { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
                  { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
              (RegionAbs.mk aid [ρ] []
                [.projBorrows σ (.ref ρ innerTy .Shared) [ρ],
                 .loanShr ℓ (SymVal.mkSym σ_in innerTy)] true)) env' extHook)
  /-- `M51` (1/1): `ReorgOneWithEnv.endAbsFlat` (`LUpd1`). -/
  endAbsFlat_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A →
      Ω.UniqueAbsAt aid →
      A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (execEndAbsBack sc.ctx aid outSyms projLinks [] env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  /-- `M52` (1/1): `ReorgOneWithEnv.endAbsDag` (`LUpd1`). -/
  endAbsDag_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A →
      Ω.UniqueAbsAt aid →
      A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (execEndAbsBack sc.ctx aid outSyms projLinks
          ((Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id) env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr (Ω_mid.removeParentAll aid) env' extHook)

/-- Freeze-loan (`n = 0` / `LUpd1`) wrapper around `ReorgLeafHandlers` (`[P1-RS-3]`:
    since `ShareStepsZero` holds unconditionally on `sc.env.hκ.toInstCtx`, `endShrLoan_lupd1`
    and `activateResBor_lupd1` default directly to `base.endShrLoan_sound` / `base.activateResBor_sound`). -/
structure ReorgFreezeLeafHandlers
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : Type where
  base : ReorgLeafHandlers sc extHook
  endShrLoan_lupd1 :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal},
      h_loan.read? Ω = some (.loanShr ℓ snap) →
      ¬ Ω.containsBorrowShrRes ℓ →
      snap.containsLoan ℓ = false →
      (∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid) →
      h_loan.replaceWithVal? Ω snap = some Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) :=
    base.endShrLoan_sound
  activateResBor_lupd1 :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ Ω₂ Ω₃ Ω' : SymState} {h_loan h_bor : SymHole}
      {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy} {v v_bor : SymVal},
      h_loan.read? Ω = some (.loanShr ℓ v) →
      h_bor.read? Ω = some (.borrowRes ℓ ty_bor) →
      ((ty_loan = ty_bor ∧ v_bor = v) ∨
        ∃ elemTy elemTy' elemTy₀ es,
          ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
          v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧
          elemTy'.eqUpToRegions elemTy = true) →
      h_loan.insideLoanShr = false →
      h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
      v.canEndMutBor = true →
      h_bor.write? Ω (.bot (.ref .erased ty_bor .Mut)) = some Ω₁ →
      h_loan.write? Ω₁ v = some Ω₂ →
      Ω₂.LoanFresh ℓ →
      h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃ →
      h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) :=
    base.activateResBor_sound

/-- Per-rule `M49a` (`ReorgSoundExpandAdt`) constructors (`expandSymTuple`, `expandSymBTuple`,
    `expandSymStruct`, `expandSymBStruct`, `expandSymBox`, `expandSymBBox`), paired with
    concretely-wired `M48`, `M49b`, `M50`, `M51` (`mkEndAbsFlatHandler*`), and `M52`
    (`mkEndAbsDagHandler*`) inside `mkReorgLeafHandlers{_ext}`. -/
structure ReorgExpandAdtLeafHandlers
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : Type where
  expandSymTuple_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {t : SymLoanTarget} {σ : SymId}
      {elemTys : List SymTy} {σs : List SymId},
      t.read? Ω = some (.sym σ (.tuple elemTys)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) →
      (∀ ty ∈ elemTys, ty.hasBorrows = false ∧ ty.isSlice = false) →
      σs.length = elemTys.length →
      σs.Nodup →
      (∀ σ' ∈ σs, Ω.SymFresh σ') →
      t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty)) = some Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.tuple elemTys) with
         | none => Aeneas.ITree.ub "missing sym tuple"
         | some a_tup =>
           let tup := cast (sc.ctx.carrier_tuple elemTys) a_tup
           match bindSymsRightProd? sc.ctx σs elemTys tup env_exec.vals with
           | some Γ' => pure (env_exec.withVals (fun _ => Γ'))
           | none => Aeneas.ITree.ub "tuple arity mismatch") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  expandSymBTuple_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ : SymId}
      {elemTys : List SymTy} {σs : List SymId},
      t.read? Ω = some (.symB σ (.tuple elemTys)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) →
      σs.length = elemTys.length →
      σs.Nodup →
      (∀ σ' ∈ σs, Ω.SymFresh σ') →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans ∧
          (SymTy.tuple ts').eqUpToRegions (.tuple elemTys) = true) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple elemTys).containsRegion ρ = true)) →
      t.replaceWithVal? Ω
        (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) = some Ω₁ →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.tuple elemTys) with
         | none => Aeneas.ITree.ub "missing symB tuple"
         | some a_tup =>
           let tup := cast (sc.ctx.carrier_tuple elemTys) a_tup
           match bindSymsRightProd? sc.ctx σs elemTys tup env_exec.vals with
           | some Γ' =>
             pure (prePackTupleBacks sc.ctx Ω₁.abs σ σs elemTys tup
               (env_exec.withVals (fun _ => Γ')))
           | none => Aeneas.ITree.ub "tuple arity mismatch") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            { Ω₁ with abs := Ω₁.abs.map fun A =>
                { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } } env' extHook)
  expandSymStruct_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {t : SymLoanTarget} {σ : SymId}
      {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
      {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
      {σs : List SymId},
      t.read? Ω = some (.sym σ (.adt id rs ts cs trs)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      ((∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
        (∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in))) →
      structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (var?, fieldTys) →
      ((SymTy.adt id rs ts cs trs).hasBorrows = false ∧
        ∀ ty ∈ fieldTys, ty.hasBorrows = false ∧ ty.isSlice = false) →
      σs.length = fieldTys.length →
      σs.Nodup →
      (∀ σ' ∈ σs, Ω.SymFresh σ') →
      t.replaceWithVal? Ω
        (let fs := (σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty
         match var? with
         | none => .tuple fs
         | some (vid, disc) => .variant id vid disc fs) = some Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.adt id rs ts cs trs) with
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
               match bindSymPairsTyped? sc.ctx (σs.zip fieldTys)
                   (unpackRightProd sc.ctx fts tup) env_exec.vals with
               | some Γ' => pure (env_exec.withVals (fun _ => Γ'))
               | none => Aeneas.ITree.ub "variant struct arity mismatch"
             | none => Aeneas.ITree.ub "unpackVariant failed") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  expandSymBStruct_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ : SymId}
      {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
      {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
      {σs : List SymId},
      t.read? Ω = some (.symB σ (.adt id rs ts cs trs)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      ((∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
        (∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in))) →
      structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (var?, fieldTys) →
      σs.length = fieldTys.length →
      σs.Nodup →
      (∀ σ' ∈ σs, Ω.SymFresh σ') →
      (∀ tᵢ ∈ fieldTys, ∀ ρ ∈ tᵢ.allRegions,
        ρ = .erased ∨ (SymTy.adt id rs ts cs trs).containsRegion ρ = true) →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ id' rs' ts' cs' trs', e.ty? = some (.adt id' rs' ts' cs' trs') ∧ e.kind = .projLoans ∧
          (SymTy.adt id' rs' ts' cs' trs').eqUpToRegions (.adt id rs ts cs trs) = true) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple fieldTys).containsRegion ρ = true)) →
      t.replaceWithVal? Ω
        (let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty
         match var? with
         | none => .tuple fs
         | some (vid, disc) => .variant id vid disc fs) = some Ω₁ →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.adt id rs ts cs trs) with
         | none => Aeneas.ITree.ub "missing symB struct"
         | some a_adt =>
           match var? with
           | none =>
             match sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt with
             | some tup =>
               match bindSymsRightProd? sc.ctx σs fieldTys tup env_exec.vals with
               | some Γ' =>
                 pure (prePackAdtBacks sc.ctx Ω₁.abs σ id rs ts cs trs none fieldTys tup
                   (σs.zip fieldTys) (env_exec.withVals (fun _ => Γ')))
               | none => Aeneas.ITree.ub "struct arity mismatch"
             | none => Aeneas.ITree.ub "unpackStruct failed"
           | some (vid, _) =>
             match sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt with
             | some (_, _, ⟨fts, tup⟩) =>
               match bindSymPairsTyped? sc.ctx (σs.zip fieldTys)
                   (unpackRightProd sc.ctx fts tup) env_exec.vals with
               | some Γ' =>
                 pure (prePackAdtBacks sc.ctx Ω₁.abs σ id rs ts cs trs (some vid) fts tup
                   (σs.zip fieldTys) (env_exec.withVals (fun _ => Γ')))
               | none => Aeneas.ITree.ub "variant struct arity mismatch"
             | none => Aeneas.ITree.ub "unpackVariant failed") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            { Ω₁ with abs := Ω₁.abs.map fun A =>
                { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } } env' extHook)
  expandSymBox_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy},
      t.read? Ω = some (.sym σ (.box innerTy)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) →
      innerTy.hasBorrows = false ∧ innerTy.isSlice = false →
      Ω.SymFresh σ' →
      t.replaceWithVal? Ω (.box (.sym σ' innerTy)) = some Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.box innerTy) with
         | some a_box => pure (env_exec.insertVal σ' innerTy (cast (sc.ctx.carrier_box innerTy) a_box))
         | none => Aeneas.ITree.ub "missing sym box") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  expandSymBBox_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy},
      t.read? Ω = some (.symB σ (.box innerTy)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) →
      Ω.SymFresh σ' →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans ∧
          (SymTy.box bt).eqUpToRegions (.box innerTy) = true) ∧
        (∀ ρ ∈ e.regions, innerTy.containsRegion ρ = true)) →
      t.replaceWithVal? Ω (.box (SymVal.mkSym σ' innerTy)) = some Ω₁ →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.box innerTy) with
         | some a_box =>
           let env₁ := env_exec.insertVal σ' innerTy (cast (sc.ctx.carrier_box innerTy) a_box)
           pure (prePackBoxBacks sc.ctx Ω₁.abs σ σ' innerTy env₁)
         | none => Aeneas.ITree.ub "missing symB box") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            { Ω₁ with abs := Ω₁.abs.map fun A =>
                { A with entries := expandSymBoxInEntries σ σ' innerTy A.entries } } env' extHook)

/-- Remaining per-rule `ReorgOneWithEnv` constructors (`M49a` `ReorgSoundExpandAdt`,
    `M51` `ReorgSoundEndAbsFlat`, `M52` `ReorgSoundEndAbsDag`) paired with the concretely-instantiated
    `M48`, `M49b`, and `M50` constructors in `mkReorgLeafHandlers_ofRemaining{_ext}`. -/
structure ReorgRemainingLeafHandlers
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : Type where
  expandSymTuple_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {t : SymLoanTarget} {σ : SymId}
      {elemTys : List SymTy} {σs : List SymId},
      t.read? Ω = some (.sym σ (.tuple elemTys)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) →
      (∀ ty ∈ elemTys, ty.hasBorrows = false ∧ ty.isSlice = false) →
      σs.length = elemTys.length →
      σs.Nodup →
      (∀ σ' ∈ σs, Ω.SymFresh σ') →
      t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty)) = some Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.tuple elemTys) with
         | none => Aeneas.ITree.ub "missing sym tuple"
         | some a_tup =>
           let tup := cast (sc.ctx.carrier_tuple elemTys) a_tup
           match bindSymsRightProd? sc.ctx σs elemTys tup env_exec.vals with
           | some Γ' => pure (env_exec.withVals (fun _ => Γ'))
           | none => Aeneas.ITree.ub "tuple arity mismatch") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  expandSymBTuple_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ : SymId}
      {elemTys : List SymTy} {σs : List SymId},
      t.read? Ω = some (.symB σ (.tuple elemTys)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) →
      σs.length = elemTys.length →
      σs.Nodup →
      (∀ σ' ∈ σs, Ω.SymFresh σ') →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans ∧
          (SymTy.tuple ts').eqUpToRegions (.tuple elemTys) = true) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple elemTys).containsRegion ρ = true)) →
      t.replaceWithVal? Ω
        (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) = some Ω₁ →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.tuple elemTys) with
         | none => Aeneas.ITree.ub "missing symB tuple"
         | some a_tup =>
           let tup := cast (sc.ctx.carrier_tuple elemTys) a_tup
           match bindSymsRightProd? sc.ctx σs elemTys tup env_exec.vals with
           | some Γ' =>
             pure (prePackTupleBacks sc.ctx Ω₁.abs σ σs elemTys tup
               (env_exec.withVals (fun _ => Γ')))
           | none => Aeneas.ITree.ub "tuple arity mismatch") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            { Ω₁ with abs := Ω₁.abs.map fun A =>
                { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } } env' extHook)
  expandSymStruct_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {t : SymLoanTarget} {σ : SymId}
      {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
      {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
      {σs : List SymId},
      t.read? Ω = some (.sym σ (.adt id rs ts cs trs)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      ((∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
        (∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in))) →
      structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (var?, fieldTys) →
      ((SymTy.adt id rs ts cs trs).hasBorrows = false ∧
        ∀ ty ∈ fieldTys, ty.hasBorrows = false ∧ ty.isSlice = false) →
      σs.length = fieldTys.length →
      σs.Nodup →
      (∀ σ' ∈ σs, Ω.SymFresh σ') →
      t.replaceWithVal? Ω
        (let fs := (σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty
         match var? with
         | none => .tuple fs
         | some (vid, disc) => .variant id vid disc fs) = some Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.adt id rs ts cs trs) with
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
               match bindSymPairsTyped? sc.ctx (σs.zip fieldTys)
                   (unpackRightProd sc.ctx fts tup) env_exec.vals with
               | some Γ' => pure (env_exec.withVals (fun _ => Γ'))
               | none => Aeneas.ITree.ub "variant struct arity mismatch"
             | none => Aeneas.ITree.ub "unpackVariant failed") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  expandSymBStruct_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ : SymId}
      {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
      {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
      {σs : List SymId},
      t.read? Ω = some (.symB σ (.adt id rs ts cs trs)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      ((∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
        (∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in))) →
      structAdtFields? krate sc.opaqueAdts id rs ts cs trs = some (var?, fieldTys) →
      σs.length = fieldTys.length →
      σs.Nodup →
      (∀ σ' ∈ σs, Ω.SymFresh σ') →
      (∀ tᵢ ∈ fieldTys, ∀ ρ ∈ tᵢ.allRegions,
        ρ = .erased ∨ (SymTy.adt id rs ts cs trs).containsRegion ρ = true) →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ id' rs' ts' cs' trs', e.ty? = some (.adt id' rs' ts' cs' trs') ∧ e.kind = .projLoans ∧
          (SymTy.adt id' rs' ts' cs' trs').eqUpToRegions (.adt id rs ts cs trs) = true) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple fieldTys).containsRegion ρ = true)) →
      t.replaceWithVal? Ω
        (let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty
         match var? with
         | none => .tuple fs
         | some (vid, disc) => .variant id vid disc fs) = some Ω₁ →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.adt id rs ts cs trs) with
         | none => Aeneas.ITree.ub "missing symB struct"
         | some a_adt =>
           match var? with
           | none =>
             match sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt with
             | some tup =>
               match bindSymsRightProd? sc.ctx σs fieldTys tup env_exec.vals with
               | some Γ' =>
                 pure (prePackAdtBacks sc.ctx Ω₁.abs σ id rs ts cs trs none fieldTys tup
                   (σs.zip fieldTys) (env_exec.withVals (fun _ => Γ')))
               | none => Aeneas.ITree.ub "struct arity mismatch"
             | none => Aeneas.ITree.ub "unpackStruct failed"
           | some (vid, _) =>
             match sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt with
             | some (_, _, ⟨fts, tup⟩) =>
               match bindSymPairsTyped? sc.ctx (σs.zip fieldTys)
                   (unpackRightProd sc.ctx fts tup) env_exec.vals with
               | some Γ' =>
                 pure (prePackAdtBacks sc.ctx Ω₁.abs σ id rs ts cs trs (some vid) fts tup
                   (σs.zip fieldTys) (env_exec.withVals (fun _ => Γ')))
               | none => Aeneas.ITree.ub "variant struct arity mismatch"
             | none => Aeneas.ITree.ub "unpackVariant failed") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            { Ω₁ with abs := Ω₁.abs.map fun A =>
                { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } } env' extHook)
  expandSymBox_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy},
      t.read? Ω = some (.sym σ (.box innerTy)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) →
      innerTy.hasBorrows = false ∧ innerTy.isSlice = false →
      Ω.SymFresh σ' →
      t.replaceWithVal? Ω (.box (.sym σ' innerTy)) = some Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.box innerTy) with
         | some a_box => pure (env_exec.insertVal σ' innerTy (cast (sc.ctx.carrier_box innerTy) a_box))
         | none => Aeneas.ITree.ub "missing sym box") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  expandSymBBox_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy},
      t.read? Ω = some (.symB σ (.box innerTy)) →
      (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) →
      (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) →
      Ω.SymFresh σ' →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans ∧
          (SymTy.box bt).eqUpToRegions (.box innerTy) = true) ∧
        (∀ ρ ∈ e.regions, innerTy.containsRegion ρ = true)) →
      t.replaceWithVal? Ω (.box (SymVal.mkSym σ' innerTy)) = some Ω₁ →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (match env_exec.vals σ (.box innerTy) with
         | some a_box =>
           let env₁ := env_exec.insertVal σ' innerTy (cast (sc.ctx.carrier_box innerTy) a_box)
           pure (prePackBoxBacks sc.ctx Ω₁.abs σ σ' innerTy env₁)
         | none => Aeneas.ITree.ub "missing symB box") Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr
            { Ω₁ with abs := Ω₁.abs.map fun A =>
                { A with entries := expandSymBoxInEntries σ σ' innerTy A.entries } } env' extHook)
  endAbsFlat_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A →
      Ω.UniqueAbsAt aid →
      A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (execEndAbsBack sc.ctx aid outSyms projLinks [] env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook)
  endAbsDag_sound :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A →
      Ω.UniqueAbsAt aid →
      A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (execEndAbsBack sc.ctx aid outSyms projLinks
          ((Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id) env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr (Ω_mid.removeParentAll aid) env' extHook)

/-- Bundled external-pin hook step-preservation obligations for constructing `ReorgLeafHandlers sc extHook`
    and `ReorgFreezeLeafHandlers sc extHook` across `M48`, `M49b`, and `M50` (`[P1-RS-2]`). -/
structure ReorgExtPinStable
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc) : Prop where
  borrows :
    ∀ {Ω Ω' : SymState} {xf} (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
      (_hisBorrow :
        (∃ h_loan ℓ snap h1 h2 h3 h4 h5,
          (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
            ⟨Ω', _, ReorgOneWithEnv.endShrLoan (h_loan := h_loan) (ℓ := ℓ) (snap := snap) h1 h2 h3 h4 h5⟩) ∨
        (∃ h_bor v v_bot h1 h2 h3 h4,
          (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
            ⟨Ω', _, ReorgOneWithEnv.endShrBorHole (h_bor := h_bor) (v := v) (v_bot := v_bot) h1 h2 h3 h4⟩) ∨
        (∃ Ω₁ Ω₂ Ω₃ h_loan h_bor ℓ ty_bor ty_loan v v_bor h1 h2 hc h3 h4 h5 h6 h7 h8 h9 h10,
          (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
            ⟨Ω', _, ReorgOneWithEnv.activateResBor (Ω₁ := Ω₁) (Ω₂ := Ω₂) (Ω₃ := Ω₃)
              (h_loan := h_loan) (h_bor := h_bor) (ℓ := ℓ) (ty_bor := ty_bor) (ty_loan := ty_loan)
              (v := v) (v_bor := v_bor)
              h1 h2 hc h3 h4 h5 h6 h7 h8 h9 h10⟩) ∨
        (∃ Ω₁ h_loan h_bor ℓ ty v_in v_out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
          (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
            ⟨Ω', _, ReorgOneWithEnv.endMutLoanLocal (Ω₁ := Ω₁) (h_loan := h_loan) (h_bor := h_bor)
              (ℓ := ℓ) (ty := ty) (v_in := v_in) (v_out := v_out)
              h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩) ∨
        (∃ Ω₁ aid idx C h_bor ℓ ty v_in v_out,
          ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty),
          ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12,
          (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
            ⟨Ω', _, ReorgOneWithEnv.endMutLoanAbs (Ω₁ := Ω₁) (aid := aid) (idx := idx) (C := C)
              (h_bor := h_bor) (ℓ := ℓ) (ty := ty) (v_in := v_in) (v_out := v_out)
              valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12⟩))
      (_hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
      L S slotRes U edges ectx F_abs shrReqs extRet L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = L →
      (∀ ℓ_p, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_p ty ∈ B.entries) →
        S'.get? (L ℓ_p) = S.get? (L ℓ_p)) →
      (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
        S'.get? (L ℓ_now) = S.get? (L ℓ_now)) →
      (∀ r ∈ extRet, r ∈ extRet') →
      (∀ r ∈ extRet', S'.get? r.2.1 = S.get? r.2.1 ∧
        (r ∉ extRet → S'.get? r.2.1 = some r.2.2.2)) →
      (∀ ℓ_p, (∃ A₀ ∈ Ω.abs, A₀.canEnd = false ∧ ∃ sn, .loanShr ℓ_p sn ∈ A₀.entries) →
        (∃ A' ∈ Ω'.abs, A'.canEnd = false ∧ ∃ sn', .loanShr ℓ_p sn' ∈ A'.entries) ∨
        (∃ r ∈ extRet', r.2.1 = L ℓ_p ∧ (r.2.2.2.isScaledHi = true → r.2.2.1 = 1)) ∨
        (∃ pin, S.get? (L ℓ_p) = some pin ∧ pin.isCallRetHi = true)) →
      slotRes' = slotRes →
      (∀ ℓ_p, U ℓ_p = none → U' ℓ_p = none) →
      edges' = edges → ectx' = ectx →
      ((Ω'.abs = Ω.abs ∧ F_abs' = F_abs) ∨
        (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
          ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
            (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id))) →
      (∀ id p, p ∈ shrReqs' id → p ∈ shrReqs id) →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extHook Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'
  expandRef :
    ∀ {Ω Ω' : SymState} {xf} (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
      (_hisRef :
        (∃ h σ σ_in ρ innerTy ℓ aid Ω₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
          (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
            ⟨_, _, ReorgOneWithEnv.expandSymRefMut (h := h) (σ := σ) (σ_in := σ_in)
              (ρ := ρ) (innerTy := innerTy) (ℓ := ℓ) (aid := aid) (Ω₁ := Ω₁)
              h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩) ∨
        (∃ t σ σ_in ρ innerTy ℓ aid Ω₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
          (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
            ⟨_, _, ReorgOneWithEnv.expandSymRefShr (t := t) (σ := σ) (σ_in := σ_in)
              (ρ := ρ) (innerTy := innerTy) (ℓ := ℓ) (aid := aid) (Ω₁ := Ω₁)
              h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩))
      (_hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
      L S slotRes U edges ectx F_abs shrReqs extRet L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      (∀ ℓ₀, Ω.containsLoan ℓ₀ → L' ℓ₀ = L ℓ₀) →
      (((match Ω'.abs.reverse with | A :: _ => !A.entries.any AbsProjEntry.isLoanShr | [] => false) = true → S' = S) ∧
        ∀ ℓ_s, (S.get? ℓ_s).isSome = true →
          (S.ownsSnapFn ℓ_s = true ∨
            (∀ ℓ_e, Ω.containsLoanShr ℓ_e = true → L ℓ_e ≠ ℓ_s) ∨
            (∃ B ∈ Ω.abs, B.canEnd = false ∧ ∃ ℓ_b ty, .borrowShr ℓ_b ty ∈ B.entries ∧ L ℓ_b = ℓ_s) ∨
            (∃ A ∈ Ω.abs, A.canEnd = false ∧ ∃ ℓ_now sn, .loanShr ℓ_now sn ∈ A.entries ∧ L ℓ_now = ℓ_s) ∨
            (∃ r ∈ extRet, r.2.1 = ℓ_s)) →
          S'.get? ℓ_s = S.get? ℓ_s) →
      (∀ ℓ₀, slotRes' (.loan ℓ₀) = slotRes (.loan ℓ₀)) →
      (∀ (p : SymId × RegionVar), (∃ B ∈ Ω.abs, B.canEnd = false ∧ (.proj p.1 p.2) ∈ (absInKeys B ++ absOutKeys B).map Prod.fst) →
        slotRes' (.proj p.1 p.2) = slotRes (.proj p.1 p.2)) →
      (∀ ℓ_p, U ℓ_p = none → U' ℓ_p = none) →
      edges' = edges → ectx'.edgeRes = ectx.edgeRes → ectx'.consumers = ectx.consumers →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
        ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
      (∀ bid, bid ∈ Ω.abs.map RegionAbs.id → shrReqs' bid = shrReqs bid) →
      extRet' = extRet →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extHook Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'
  splitPending :
    ∀ {Ω Ω' : SymState} {xf} (env_exec : SymExecEnv sc.ctx)
      (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
      (_hisSplit :
        (∃ Ω₁ Ω₂ outerId pipeId idx h_bor ℓ ty_in v_inner R_reg A_pipe,
          ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in),
          ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20,
          (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
            ⟨_, _, ReorgOneWithEnv.splitPendingMutBorrow (Ω₁ := Ω₁) (Ω₂ := Ω₂) (outerId := outerId) (pipeId := pipeId)
              (idx := idx) (h_bor := h_bor) (ℓ := ℓ) (ty_in := ty_in) (v_inner := v_inner) (R_reg := R_reg) (A_pipe := A_pipe)
              valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20⟩) ∨
        (∃ Ω₁ Ω₂ outerId idx h_bor ℓ ty_in v_inner targets,
          ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in),
          ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22,
          (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
            ⟨_, _, ReorgOneWithEnv.splitPendingMutBorrowMulti (Ω₁ := Ω₁) (Ω₂ := Ω₂) (outerId := outerId)
              (idx := idx) (h_bor := h_bor) (ℓ := ℓ) (ty_in := ty_in) (v_inner := v_inner) (targets := targets)
              valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22⟩))
      L S slotRes U edges ectx F_abs shrReqs extRet ectx' F_abs',
      StateWF krate sc.opaqueAdts sc.ext Ω →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id →
        ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
      (∃ ℓ ts ty_in?, ectx' = dagSplitPending_ectx_removeInner ectx (env_exec.innerOrigin ℓ) ts ty_in?) →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extHook Ω' L S slotRes U edges ectx' F_abs' shrReqs extRet
  expandAdt :
    ∀ {Ω Ω' : SymState} {xf} (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
      (_hisExpand : IsExpandAdtStep sc.ctx sc.sglobSig sc.opaqueAdts hstep),
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet slotRes' F_abs',
      (slotRes' = slotRes ∨
        (∃ Ω₁ t σ σ' innerTy h1 h2 h3 h4 h5 h6,
          (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
            ⟨_, _, ReorgOneWithEnv.expandSymBBox (Ω₁ := Ω₁) (t := t) (σ := σ) (σ' := σ') (innerTy := innerTy) h1 h2 h3 h4 h5 h6⟩ ∧
          slotRes' = slotRes.precomp (boxSlotResKey σ σ')) ∨
        (∃ σs : List SymId, (∀ s ∈ σs, Ω.SymFresh s) ∧
          ∀ k τ a, (∀ s ∈ σs, ∀ r, k ≠ .proj s r) → slotRes' k τ a = slotRes k τ a)) →
      ((F_abs' = F_abs ∧
          ∃ (t : SymLoanTarget) (w : SymVal), (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) ∧
            (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
            t.replaceWithVal? Ω w = some Ω') ∨
        ∃ (Ω₁ : SymState) (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry),
        (∃ (t : SymLoanTarget) (w : SymVal), (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) ∧
          (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
          t.replaceWithVal? Ω w = some Ω₁) ∧
        (∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs) ∧
        (∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ' τ rs, e' = .projLoans σ' τ rs ∧ Ω.SymFresh σ') ∧
        Ω'.abs = Ω₁.abs.map (fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] }) ∧
        F_abs' = fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (F_abs aid) | none => F_abs aid) →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extHook Ω' L S slotRes' U edges ectx F_abs' shrReqs extRet
  endAbsFlat :
    ∀ {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet (F_abs' : AbsId → List AbsEntryFrac),
      (∀ id, shrReqs id = []) →
      (∀ B ∈ Ω'.abs, B.entries.length = (F_abs' B.id).length) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
          p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extHook Ω' L S slotRes U edges (ectx.clearAbs aid) F_abs' shrReqs extRet
  endAbsDag :
    ∀ (env_exec : SymExecEnv sc.ctx) {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet
        (slotRes' : SlotResMap sc.ctx GF) (edges' : List (HandoffEdge sc.ctx GF))
        (ectx' : EdgeResCtx sc.ctx GF) (F_abs' : AbsId → List AbsEntryFrac),
        let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
        let Ω_fin := Ω_mid.removeParentAll aid
        (∀ id, shrReqs id = []) →
        slotRes' = dagEnd_slotRes' slotRes env_exec.innerOrigin outSyms →
        edges' = edges.filter (fun e => e.prodId != aid) →
        ectx' = dagEnd_ectx' ectx aid childIds env_exec.innerOrigin outSyms →
        (∀ B ∈ Ω_fin.abs, B.entries.length = (F_abs' B.id).length) →
        (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
          (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
            (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
        (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
          (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
            (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
        (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
          ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
            p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω_fin L S slotRes' U edges' ectx' F_abs' shrReqs extRet

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem ReorgExtPinStable.trivial (sc : CharonStateCtx T GF Eff pc krate fd) :
    ReorgExtPinStable sc (fun _ _ _ _ _ _ _ _ _ _ => True) where
  borrows := by intros; trivial
  expandRef := by intros; trivial
  splitPending := by intros; trivial
  expandAdt := by intros; trivial
  endAbsFlat := by intros; trivial
  endAbsDag := by intros; trivial

private theorem rs_mem_left_of_mem_zip {α β : Type} {a : α} {b : β} :
    ∀ {xs : List α} {ys : List β}, (a, b) ∈ xs.zip ys → a ∈ xs
  | _ :: xs, _ :: ys, h => by
    rcases List.mem_cons.mp h with hhd | htl
    · exact List.mem_cons_self .. |> fun hm => (Prod.mk.inj hhd).1 ▸ hm
    · exact List.mem_cons_of_mem _ (rs_mem_left_of_mem_zip htl)
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem rs_congr_wp {sc : CharonStateCtx T GF Eff pc krate fd}
    {P R : IProp GF} {M} {E} {TP} {Ψ : SymExecEnv sc.ctx → IProp GF}
    {t₁ t₂ : _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)} (ht : t₁ = t₂)
    (h : P -∗ wpWith M E TP t₁ Ψ -∗ R) : P -∗ wpWith M E TP t₂ Ψ -∗ R := ht ▸ h

/-- `extHook`-parameterized `ReorgExpandAdtLeafHandlers sc extHook` builder from `ExpandAdtB3aHooks GF sc`
    and `ReorgExtPinStable.expandAdt` (`M49a`, `[P1-B107-6]`). -/
noncomputable def mkReorgExpandAdtLeafHandlers_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (adtHooks : ExpandAdtB3aHooks GF sc)
    (hStab : ReorgExtPinStable sc extHook) :
    ReorgExpandAdtLeafHandlers sc extHook where
  expandSymTuple_sound := by
    intro γt γf fr env_exec _TermPost _Ψ Ω Ω' t σ elemTys σs h1 h2 h3 h4 h5 h6 h7 h8
    refine rs_congr_wp ?_ (CharonStateInterp_expandSymTuple_ext sc adtHooks.ecoh adtHooks.hbcoh adtHooks.delta
      extHook extHook γt γf fr (env_exec := env_exec) h1 h2 h3 h4 h5 h6 h7 h8
      fun L S sr U ed ec Fa sq er hp =>
      hStab.expandAdt (.expandSymTuple h1 h2 h3 h4 h5 h6 h7 h8)
        (.inl ⟨_, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩)
        L S sr U ed ec Fa sq er sr Fa (Or.inl rfl) (Or.inl rfl) hp)
    cases (env_exec.vals σ (.tuple elemTys)) with
    | none => rfl
    | some a_tup =>
      dsimp only
      cases bindSymsRightProd? sc.ctx σs elemTys (cast (sc.ctx.carrier_tuple elemTys) a_tup) env_exec.vals <;> rfl
  expandSymBTuple_sound := by
    intro γt γf fr env_exec _TermPost _Ψ Ω Ω₁ t σ elemTys σs h1 h2 h3 h4 h5 h6 h7 h8
    let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.tuple _) _ => σ₀ == σ | _ => false
    let rep : AbsProjEntry → List AbsProjEntry := fun e => (σs.zip elemTys).filterMap fun (σᵢ, tᵢ) =>
      let Rᵢ := e.regions.filter (tᵢ.containsRegion ·)
      if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
    refine rs_congr_wp ?_ (CharonStateInterp_expandSymBTuple_ext sc adtHooks.hbcoh adtHooks.delta
      extHook extHook γt γf fr (env_exec := env_exec) h1 h2 h3 h4 h5 h6 h7 h8
      fun L S sr U ed ec Fa sq er sr' hpres hp =>
      hStab.expandAdt (.expandSymBTuple h1 h2 h3 h4 h5 h6 h7 h8)
        (.inr (.inl ⟨_, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩))
        L S sr U ed ec Fa sq er sr' _ (Or.inr (Or.inr ⟨σs, h6, hpres⟩))
        (Or.inr ⟨Ω₁, pred, rep, ⟨t, _, h2, h3, h8⟩,
          (fun e he => by cases e <;> simp [pred] at he; exact ⟨_, _, _, rfl⟩),
          (fun e _ e' hm => by
            obtain ⟨⟨σᵢ, tᵢ⟩, hmz, hs⟩ := List.mem_filterMap.mp hm
            dsimp only at hs; split at hs
            · rw [← Option.some.inj hs]; exact ⟨σᵢ, tᵢ, _, rfl, h6 σᵢ (rs_mem_left_of_mem_zip hmz)⟩
            · simp at hs),
          (by
            congr 1; apply List.map_congr_left; intro A _; congr 1
            induction A.entries with
            | nil => rfl
            | cons e es ih =>
              rw [List.flatMap_cons, ← ih]
              cases e with
              | projLoans _ bt _ =>
                cases bt <;> simp [expandSymTupleInEntries, pred, rep, AbsProjEntry.regions] <;> split <;> rfl
              | _ => simp [expandSymTupleInEntries, pred]), rfl⟩) hp)
    cases (env_exec.vals σ (.tuple elemTys)) with
    | none => rfl
    | some a_tup =>
      dsimp only
      cases bindSymsRightProd? sc.ctx σs elemTys (cast (sc.ctx.carrier_tuple elemTys) a_tup) env_exec.vals <;> rfl
  expandSymStruct_sound := by
    intro γt γf fr env_exec _TermPost _Ψ Ω Ω' t σ id rs ts cs trs var? fieldTys σs h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine rs_congr_wp ?_ (CharonStateInterp_expandSymStruct_ext sc adtHooks.ecoh adtHooks.hbcoh adtHooks.hadt_erase
      adtHooks.delta extHook extHook γt γf fr (env_exec := env_exec) h1 h2 h3 h4 h5
      h6 h7 h8 (by cases var? <;> exact h9) fun L S sr U ed ec Fa sq er hp =>
      hStab.expandAdt (.expandSymStruct h1 h2 h3 h4 h5 h6 h7 h8 (by cases var? <;> exact h9))
        (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, (by cases var? <;> exact h9), rfl⟩)))
        L S sr U ed ec Fa sq er sr Fa (Or.inl rfl) (Or.inl rfl) hp)
    dsimp only [ExpandSymStructXf]
    cases (env_exec.vals σ (.adt id rs ts cs trs)) with
    | none => rfl
    | some a_adt =>
      cases var? with
      | none =>
        cases (sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt) with
        | none => rfl
        | some tup => cases (bindSymsRightProd? sc.ctx σs fieldTys tup env_exec.vals) <;> rfl
      | some p =>
        rcases p with ⟨vid, disc⟩
        cases (sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt) with
        | none => rfl
        | some v =>
          rcases v with ⟨_, _, ⟨fts, tup⟩⟩
          cases (bindSymPairsTyped? sc.ctx (σs.zip fieldTys) (unpackRightProd sc.ctx fts tup) env_exec.vals) <;> rfl
  expandSymBStruct_sound := by
    intro γt γf fr env_exec _TermPost _Ψ Ω Ω₁ t σ id rs ts cs trs var? fieldTys σs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.adt _ _ _ _ _) _ => σ₀ == σ | _ => false
    let rep : AbsProjEntry → List AbsProjEntry := fun e => (σs.zip fieldTys).filterMap fun (σᵢ, tᵢ) =>
      let Rᵢ := e.regions.filter (tᵢ.containsRegion ·)
      if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
    refine rs_congr_wp ?_ (CharonStateInterp_expandSymBStruct_ext sc adtHooks.hbcoh adtHooks.hadt_erase
      adtHooks.delta extHook extHook γt γf fr (env_exec := env_exec) h1 h2 h3 h4 h5 h6 h7 h8 h9
      (by cases var? <;> exact h10)
      fun L S sr U ed ec Fa sq er sr' hpres hp =>
      hStab.expandAdt (.expandSymBStruct h1 h2 h3 h4 h5 h6 h7 h8 h9 (by cases var? <;> exact h10))
        (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, (by cases var? <;> exact h10), rfl⟩))))
        L S sr U ed ec Fa sq er sr' _ (Or.inr (Or.inr ⟨σs, h7, hpres⟩))
        (Or.inr ⟨Ω₁, pred, rep, ⟨t, _, h2, h3.1, h10⟩,
          (fun e he => by cases e <;> simp [pred] at he; exact ⟨_, _, _, rfl⟩),
          (fun e _ e' hm => by
            obtain ⟨⟨σᵢ, tᵢ⟩, hmz, hs⟩ := List.mem_filterMap.mp hm
            dsimp only at hs; split at hs
            · rw [← Option.some.inj hs]; exact ⟨σᵢ, tᵢ, _, rfl, h7 σᵢ (rs_mem_left_of_mem_zip hmz)⟩
            · simp at hs),
          (by
            congr 1; apply List.map_congr_left; intro A _; congr 1
            induction A.entries with
            | nil => rfl
            | cons e es ih =>
              rw [List.flatMap_cons, ← ih]
              cases e with
              | projLoans _ bt _ =>
                cases bt <;> simp [expandSymStructInEntries, pred, rep, AbsProjEntry.regions] <;> split <;> rfl
              | _ => simp [expandSymStructInEntries, pred]), rfl⟩) hp)
    dsimp only [ExpandSymBStructXf]
    cases (env_exec.vals σ (.adt id rs ts cs trs)) with
    | none => rfl
    | some a_adt =>
      cases var? with
      | none =>
        cases (sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt) with
        | none => rfl
        | some tup => cases (bindSymsRightProd? sc.ctx σs fieldTys tup env_exec.vals) <;> rfl
      | some p =>
        rcases p with ⟨vid, disc⟩
        cases (sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt) with
        | none => rfl
        | some v =>
          rcases v with ⟨_, _, ⟨fts, tup⟩⟩
          cases (bindSymPairsTyped? sc.ctx (σs.zip fieldTys) (unpackRightProd sc.ctx fts tup) env_exec.vals) <;> rfl
  expandSymBox_sound := by
    intro γt γf fr env_exec _TermPost _Ψ Ω Ω' t σ σ' innerTy h1 h2 h3 h4 h5 h6
    refine rs_congr_wp (by cases (env_exec.vals σ (.box innerTy)) <;> rfl)
      (CharonStateInterp_expandSymBox_ext sc adtHooks.hbcoh adtHooks.delta extHook extHook γt γf fr
        (env_exec := env_exec) h1 h2 h3 h4 h5 h6 fun L S sr U ed ec Fa sq er hp =>
        hStab.expandAdt (.expandSymBox h1 h2 h3 h4 h5 h6)
          (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, h1, h2, h3, h4, h5, h6, rfl⟩)))))
          L S sr U ed ec Fa sq er sr Fa (Or.inl rfl) (Or.inl rfl) hp)
  expandSymBBox_sound := by
    intro γt γf fr env_exec _TermPost _Ψ Ω Ω₁ t σ σ' innerTy h1 h2 h3 h4 h5 h6
    let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.box _) _ => σ₀ == σ | _ => false
    let rep : AbsProjEntry → List AbsProjEntry := fun
      | .projLoans _ _ R =>
        let Rᵢ := R.filter (innerTy.containsRegion ·)
        if innerTy.hasBorrows && !Rᵢ.isEmpty then [.projLoans σ' innerTy Rᵢ] else []
      | _ => []
    refine rs_congr_wp (by cases (env_exec.vals σ (.box innerTy)) <;> rfl)
      (CharonStateInterp_expandSymBBox_ext sc adtHooks.hbcoh adtHooks.delta extHook extHook γt γf fr
        (env_exec := env_exec) h1 h2 h3 h4 h5 h6
        fun L S sr U ed ec Fa sq er hp =>
        hStab.expandAdt (.expandSymBBox h1 h2 h3 h4 h5 h6)
          (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, h1, h2, h3, h4, h5, h6, rfl⟩)))))
          L S sr U ed ec Fa sq er _ _ (Or.inr (Or.inl ⟨Ω₁, t, σ, σ', innerTy, h1, h2, h3, h4, h5, h6, rfl, rfl⟩))
          (Or.inr ⟨Ω₁, pred, rep, ⟨t, _, h2, h3, h6⟩,
            (fun e he => by cases e <;> simp [pred] at he; exact ⟨_, _, _, rfl⟩),
            (fun e _ e' hm => by
              cases e <;> simp [rep] at hm
              exact ⟨σ', innerTy, _, hm.2, h4⟩),
            (by
              congr 1; apply List.map_congr_left; intro A _; congr 1
              induction A.entries with
              | nil => rfl
              | cons e es ih =>
                rw [List.flatMap_cons, ← ih]
                cases e with
                | projLoans _ bt _ =>
                  cases bt <;> simp [expandSymBoxInEntries, pred, rep] <;> split <;> try split <;> rfl
                | _ => simp [expandSymBoxInEntries, pred]), rfl⟩) hp)

/-- Default-hook `ReorgExpandAdtLeafHandlers` builder from `ExpandAdtB3aHooks GF sc`. -/
noncomputable def mkReorgExpandAdtLeafHandlers
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (adtHooks : ExpandAdtB3aHooks GF sc) :
    ReorgExpandAdtLeafHandlers sc :=
  mkReorgExpandAdtLeafHandlers_ext sc _ adtHooks (ReorgExtPinStable.trivial sc)

/-- `extHook`-parameterized `ReorgRemainingLeafHandlers` builder wiring `mkEndAbsFlatHandler_withExtPin`
    (`M51`) and `mkEndAbsDagHandler_withExtPin` (`M52`) onto `ReorgExpandAdtLeafHandlers` (`M49a`). -/
noncomputable def ReorgRemainingLeafHandlers.of_expandAdt_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (adt : ReorgExpandAdtLeafHandlers sc extHook)
    (hres_endAbsFlat : ∀ {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      ∀ p ∈ outSyms, Nonempty (sc.ctx.carrier p.2.2) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget sc.env p.2.2 = true))
    (hextPin_endAbsFlat : ∀ {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet (F_abs' : AbsId → List AbsEntryFrac),
      (∀ id, shrReqs id = []) →
      (∀ B ∈ Ω'.abs, B.entries.length = (F_abs' B.id).length) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
          p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extHook Ω' L S slotRes U edges (ectx.clearAbs aid) F_abs' shrReqs extRet)
    (hside_endAbsDag : ∀ {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)}
      (_hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
      (hA : Ω.findAbs? aid = some A) (_huniq : Ω.UniqueAbsAt aid)
      (hcanEnd : A.canEndNow = true)
      (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid),
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndAbsDagSideCond sc hA hcanEnd hrel)
    (hnested_endAbsDag : ∀ (γt : LLBCThreadId) {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ L S slotRes U extShrLoans,
        EndAbsDagNestedOutHook sc γt L S slotRes U (Ω_mid.removeParentAll aid) outSyms extShrLoans)
    (hextPin_endAbsDag : ∀ (env_exec : SymExecEnv sc.ctx) {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet
        (slotRes' : SlotResMap sc.ctx GF) (edges' : List (HandoffEdge sc.ctx GF))
        (ectx' : EdgeResCtx sc.ctx GF) (F_abs' : AbsId → List AbsEntryFrac),
        let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
        let Ω_fin := Ω_mid.removeParentAll aid
        (∀ id, shrReqs id = []) →
        slotRes' = dagEnd_slotRes' slotRes env_exec.innerOrigin outSyms →
        edges' = edges.filter (fun e => e.prodId != aid) →
        ectx' = dagEnd_ectx' ectx aid childIds env_exec.innerOrigin outSyms →
        (∀ B ∈ Ω_fin.abs, B.entries.length = (F_abs' B.id).length) →
        (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
          (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
            (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
        (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
          (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
            (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
        (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
          ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
            p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω_fin L S slotRes' U edges' ectx' F_abs' shrReqs extRet) :
    ReorgRemainingLeafHandlers sc extHook where
  expandSymTuple_sound := adt.expandSymTuple_sound
  expandSymBTuple_sound := adt.expandSymBTuple_sound
  expandSymStruct_sound := adt.expandSymStruct_sound
  expandSymBStruct_sound := adt.expandSymBStruct_sound
  expandSymBox_sound := adt.expandSymBox_sound
  expandSymBBox_sound := adt.expandSymBBox_sound
  endAbsFlat_sound := mkEndAbsFlatHandler_withExtPin sc extHook hres_endAbsFlat hextPin_endAbsFlat
  endAbsDag_sound := mkEndAbsDagHandler_withExtPin sc extHook hside_endAbsDag hnested_endAbsDag hextPin_endAbsDag

/-- `extHook`-parameterized builder assembling `ReorgLeafHandlers sc extHook` directly from
    Phase-2 `BorrowsB3aHooks`, `ExpandRefB3aHooks`, `SplitPendingB3aHooks`, `ReorgRemainingLeafHandlers`,
    and `ReorgExtPinStable sc extHook` (`[P1-RS-1, 2]`, `[P1-RS-3]`, `[P1-B23-RS-4]`). -/
noncomputable def mkReorgLeafHandlers_ofRemaining_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (bHooks : BorrowsB3aHooks GF sc)
    (eHooks : ExpandRefB3aHooks GF sc)
    (spHooks : SplitPendingB3aHooks GF sc)
    (rem : ReorgRemainingLeafHandlers sc extHook)
    (hStab : ReorgExtPinStable sc extHook) :
    ReorgLeafHandlers sc extHook where
  endShrLoan_sound := by
    intro γt γf fr env_exec TermPost Ψ Ω Ω' h_loan ℓ snap h1 h2 h3 h4 h5
    exact ReorgOneWithEnv_borrows_sound_ext sc bHooks extHook extHook γt γf fr env_exec TermPost Ψ
      (.endShrLoan h1 h2 h3 h4 h5) (.inl ⟨_, _, _, h1, h2, h3, h4, h5, rfl⟩)
      (hStab.borrows (.endShrLoan h1 h2 h3 h4 h5) (.inl ⟨_, _, _, h1, h2, h3, h4, h5, rfl⟩))
  endShrBorHole_sound := by
    intro γt γf fr env_exec TermPost Ψ Ω Ω' h_bor v v_bot h1 h2 h3 h4
    exact ReorgOneWithEnv_borrows_sound_ext sc bHooks extHook extHook γt γf fr env_exec TermPost Ψ
      (.endShrBorHole h1 h2 h3 h4) (.inr (.inl ⟨_, _, _, h1, h2, h3, h4, rfl⟩))
      (hStab.borrows (.endShrBorHole h1 h2 h3 h4) (.inr (.inl ⟨_, _, _, h1, h2, h3, h4, rfl⟩)))
  activateResBor_sound := by
    intro γt γf fr env_exec TermPost Ψ Ω Ω₁ Ω₂ Ω₃ Ω' h_loan h_bor ℓ ty_bor ty_loan v v_bor h1 h2 hc h3 h4 h5 h6 h7 h8 h9 h10
    exact ReorgOneWithEnv_borrows_sound_ext sc bHooks extHook extHook γt γf fr env_exec TermPost Ψ
      (.activateResBor h1 h2 hc h3 h4 h5 h6 h7 h8 h9 h10)
      (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, h1, h2, hc, h3, h4, h5, h6, h7, h8, h9, h10, rfl⟩)))
      (hStab.borrows (.activateResBor h1 h2 hc h3 h4 h5 h6 h7 h8 h9 h10)
        (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, h1, h2, hc, h3, h4, h5, h6, h7, h8, h9, h10, rfl⟩))))
  splitPendingMutBorrow_sound := by
    intro γt γf fr env_exec TermPost Ψ Ω Ω₁ Ω₂ outerId pipeId idx h_bor ℓ ty_in v_inner R_reg A_pipe
      valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    exact rs_congr_wp (by cases (valOf env_exec) <;> rfl)
      (ReorgOneWithEnv_splitPending_sound_ext sc spHooks extHook extHook γt γf fr env_exec TermPost Ψ
        (.splitPendingMutBorrow valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20)
        (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, valOf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, rfl⟩)
        (hStab.splitPending env_exec (.splitPendingMutBorrow valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20)
          (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, valOf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, rfl⟩)))
  splitPendingMutBorrowMulti_sound := by
    intro γt γf fr env_exec TermPost Ψ Ω Ω₁ Ω₂ outerId idx h_bor ℓ ty_in v_inner targets
      valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
    exact rs_congr_wp (by cases (valOf env_exec) <;> rfl)
      (ReorgOneWithEnv_splitPending_sound_ext sc spHooks extHook extHook γt γf fr env_exec TermPost Ψ
        (.splitPendingMutBorrowMulti valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22)
        (.inr ⟨_, _, _, _, _, _, _, _, _, valOf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, rfl⟩)
        (hStab.splitPending env_exec (.splitPendingMutBorrowMulti valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22)
          (.inr ⟨_, _, _, _, _, _, _, _, _, valOf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, rfl⟩)))
  endMutLoanLocal_sound := by
    intro γt γf fr env_exec TermPost Ψ Ω Ω₁ Ω' h_loan h_bor ℓ ty v_in v_out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ReorgOneWithEnv_borrows_sound_ext sc bHooks extHook extHook γt γf fr env_exec TermPost Ψ
      (.endMutLoanLocal h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
      (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, rfl⟩))))
      (hStab.borrows (.endMutLoanLocal h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
        (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, rfl⟩)))))
  endMutLoanAbs_sound := by
    intro γt γf fr env_exec TermPost Ψ Ω Ω₁ Ω' aid idx C h_bor ℓ ty v_in v_out valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact rs_congr_wp (by cases (valOf env_exec) <;> rfl)
      (ReorgOneWithEnv_borrows_sound_ext sc bHooks extHook extHook γt γf fr env_exec TermPost Ψ
        (.endMutLoanAbs valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
        (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, valOf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl⟩))))
        (hStab.borrows (.endMutLoanAbs valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
          (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, valOf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl⟩))))))
  expandSymTuple_sound := rem.expandSymTuple_sound
  expandSymBTuple_sound := rem.expandSymBTuple_sound
  expandSymStruct_sound := rem.expandSymStruct_sound
  expandSymBStruct_sound := rem.expandSymBStruct_sound
  expandSymBox_sound := rem.expandSymBox_sound
  expandSymBBox_sound := rem.expandSymBBox_sound
  expandSymRefMut_sound := by
    intro γt γf fr env_exec TermPost Ψ Ω Ω₁ h σ σ_in ρ innerTy ℓ aid h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    refine rs_congr_wp ?_
      (ReorgOneWithEnv_expandSymRef_sound_ext sc eHooks extHook extHook γt γf fr env_exec TermPost Ψ
        (.expandSymRefMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
        (.inl ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, rfl⟩)
        (hStab.expandRef (.expandSymRefMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
          (.inl ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, rfl⟩)))
    dsimp only
    cases (env_exec.vals σ (.ref ρ innerTy .Mut)) with
    | none => rfl
    | some a_ref =>
      dsimp only; congr 1; congr 1; funext m_in
      cases (m_in.getTyped? (.loan ℓ) innerTy) <;> rfl
  expandSymRefShr_sound := by
    intro γt γf fr env_exec TermPost Ψ Ω Ω₁ t σ σ_in ρ innerTy ℓ aid h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    refine rs_congr_wp ?_
      (ReorgOneWithEnv_expandSymRef_sound_ext sc eHooks extHook extHook γt γf fr env_exec TermPost Ψ
        (.expandSymRefShr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
        (.inr ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, rfl⟩)
        (hStab.expandRef (.expandSymRefShr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
          (.inr ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, rfl⟩)))
    dsimp only
    cases (env_exec.vals σ (.ref ρ innerTy .Shared)) with
    | none => rfl
    | some a_ref =>
      dsimp only
      split
      · congr 1
      · rfl
  endAbsFlat_sound := rem.endAbsFlat_sound
  endAbsDag_sound := rem.endAbsDag_sound

/-- Default-hook `mkReorgLeafHandlers_ofRemaining` (`extHook := fun _ _ _ _ _ _ _ _ _ _ => True`). -/
noncomputable def mkReorgLeafHandlers_ofRemaining
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (bHooks : BorrowsB3aHooks GF sc)
    (eHooks : ExpandRefB3aHooks GF sc)
    (spHooks : SplitPendingB3aHooks GF sc)
    (rem : ReorgRemainingLeafHandlers sc) :
    ReorgLeafHandlers sc :=
  mkReorgLeafHandlers_ofRemaining_ext sc bHooks eHooks spHooks rem (ReorgExtPinStable.trivial sc)

/-- `extHook`-parameterized `ReorgFreezeLeafHandlers sc extHook` builder from `ReorgRemainingLeafHandlers` (`[P1-RS-3]`). -/
noncomputable def mkReorgFreezeLeafHandlers_ofRemaining_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (bHooks : BorrowsB3aHooks GF sc)
    (eHooks : ExpandRefB3aHooks GF sc)
    (spHooks : SplitPendingB3aHooks GF sc)
    (rem : ReorgRemainingLeafHandlers sc extHook)
    (hStab : ReorgExtPinStable sc extHook) :
    ReorgFreezeLeafHandlers sc extHook :=
  { base := mkReorgLeafHandlers_ofRemaining_ext sc bHooks eHooks spHooks rem hStab }

/-- Default-hook `ReorgFreezeLeafHandlers` builder from `ReorgRemainingLeafHandlers`. -/
noncomputable def mkReorgFreezeLeafHandlers_ofRemaining
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (bHooks : BorrowsB3aHooks GF sc)
    (eHooks : ExpandRefB3aHooks GF sc)
    (spHooks : SplitPendingB3aHooks GF sc)
    (rem : ReorgRemainingLeafHandlers sc) :
    ReorgFreezeLeafHandlers sc :=
  mkReorgFreezeLeafHandlers_ofRemaining_ext sc bHooks eHooks spHooks rem (ReorgExtPinStable.trivial sc)

/-- `extHook`-parameterized builder assembling `ReorgLeafHandlers sc extHook` by directly wiring
    `M48` (`BorrowsB3aHooks`), `M49b` (`ExpandRefB3aHooks`), `M50` (`SplitPendingB3aHooks`),
    `M49a` (`ReorgExpandAdtLeafHandlers`), `M51` (`mkEndAbsFlatHandler_withExtPin`), and
    `M52` (`mkEndAbsDagHandler_withExtPin`) (`[P1-RS-1, 2]`, `[P1-RS-3]`, `[P1-B23-RS-4]`, `[P1-B109-2]`). -/
noncomputable def mkReorgLeafHandlers_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (bHooks : BorrowsB3aHooks GF sc)
    (eHooks : ExpandRefB3aHooks GF sc)
    (spHooks : SplitPendingB3aHooks GF sc)
    (adt : ReorgExpandAdtLeafHandlers sc extHook)
    (hres_endAbsFlat : ∀ {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      ∀ p ∈ outSyms, Nonempty (sc.ctx.carrier p.2.2) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget sc.env p.2.2 = true))
    (hside_endAbsDag : ∀ {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)}
      (_hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
      (hA : Ω.findAbs? aid = some A) (_huniq : Ω.UniqueAbsAt aid)
      (hcanEnd : A.canEndNow = true)
      (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid),
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndAbsDagSideCond sc hA hcanEnd hrel)
    (hnested_endAbsDag : ∀ (γt : LLBCThreadId) {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ L S slotRes U extShrLoans,
        EndAbsDagNestedOutHook sc γt L S slotRes U (Ω_mid.removeParentAll aid) outSyms extShrLoans)
    (hStab : ReorgExtPinStable sc extHook) :
    ReorgLeafHandlers sc extHook :=
  mkReorgLeafHandlers_ofRemaining_ext sc bHooks eHooks spHooks
    (ReorgRemainingLeafHandlers.of_expandAdt_ext sc extHook adt
      hres_endAbsFlat hStab.endAbsFlat hside_endAbsDag hnested_endAbsDag hStab.endAbsDag)
    hStab

/-- `extHook`-parameterized `ReorgFreezeLeafHandlers sc extHook` builder directly wiring
    `M48`, `M49b`, `M50`, `M49a`, `M51` (`mkEndAbsFlatHandler_withExtPin`), and
    `M52` (`mkEndAbsDagHandler_withExtPin`) (`[P1-RS-3]`, `[P1-B109-2]`). -/
noncomputable def mkReorgFreezeLeafHandlers_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (bHooks : BorrowsB3aHooks GF sc)
    (eHooks : ExpandRefB3aHooks GF sc)
    (spHooks : SplitPendingB3aHooks GF sc)
    (adt : ReorgExpandAdtLeafHandlers sc extHook)
    (hres_endAbsFlat : ∀ {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      ∀ p ∈ outSyms, Nonempty (sc.ctx.carrier p.2.2) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget sc.env p.2.2 = true))
    (hside_endAbsDag : ∀ {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)}
      (_hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
      (hA : Ω.findAbs? aid = some A) (_huniq : Ω.UniqueAbsAt aid)
      (hcanEnd : A.canEndNow = true)
      (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid),
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndAbsDagSideCond sc hA hcanEnd hrel)
    (hnested_endAbsDag : ∀ (γt : LLBCThreadId) {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ L S slotRes U extShrLoans,
        EndAbsDagNestedOutHook sc γt L S slotRes U (Ω_mid.removeParentAll aid) outSyms extShrLoans)
    (hStab : ReorgExtPinStable sc extHook) :
    ReorgFreezeLeafHandlers sc extHook :=
  { base := mkReorgLeafHandlers_ext sc bHooks eHooks spHooks adt
      hres_endAbsFlat hside_endAbsDag hnested_endAbsDag hStab }

/-- Full `extHook`-parameterized `ReorgLeafHandlers` builder directly from `ExpandAdtB3aHooks GF sc`
    plus `M48`, `M49b`, `M50`, `M51`, and `M52` (all **17/17** `ReorgOneWithEnv` constructors). -/
noncomputable def mkReorgLeafHandlers_ofHooks_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (bHooks : BorrowsB3aHooks GF sc)
    (eHooks : ExpandRefB3aHooks GF sc)
    (spHooks : SplitPendingB3aHooks GF sc)
    (adtHooks : ExpandAdtB3aHooks GF sc)
    (hres_endAbsFlat : ∀ {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      ∀ p ∈ outSyms, Nonempty (sc.ctx.carrier p.2.2) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget sc.env p.2.2 = true))
    (hside_endAbsDag : ∀ {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)}
      (_hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
      (hA : Ω.findAbs? aid = some A) (_huniq : Ω.UniqueAbsAt aid)
      (hcanEnd : A.canEndNow = true)
      (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid),
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndAbsDagSideCond sc hA hcanEnd hrel)
    (hnested_endAbsDag : ∀ (γt : LLBCThreadId) {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ L S slotRes U extShrLoans,
        EndAbsDagNestedOutHook sc γt L S slotRes U (Ω_mid.removeParentAll aid) outSyms extShrLoans)
    (hStab : ReorgExtPinStable sc extHook) :
    ReorgLeafHandlers sc extHook :=
  mkReorgLeafHandlers_ext sc bHooks eHooks spHooks
    (mkReorgExpandAdtLeafHandlers_ext sc extHook adtHooks hStab)
    hres_endAbsFlat hside_endAbsDag hnested_endAbsDag hStab

/-- Full `extHook`-parameterized `ReorgFreezeLeafHandlers` builder directly from `ExpandAdtB3aHooks GF sc`. -/
noncomputable def mkReorgFreezeLeafHandlers_ofHooks_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (bHooks : BorrowsB3aHooks GF sc)
    (eHooks : ExpandRefB3aHooks GF sc)
    (spHooks : SplitPendingB3aHooks GF sc)
    (adtHooks : ExpandAdtB3aHooks GF sc)
    (hres_endAbsFlat : ∀ {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      ∀ p ∈ outSyms, Nonempty (sc.ctx.carrier p.2.2) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget sc.env p.2.2 = true))
    (hside_endAbsDag : ∀ {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)}
      (_hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
      (hA : Ω.findAbs? aid = some A) (_huniq : Ω.UniqueAbsAt aid)
      (hcanEnd : A.canEndNow = true)
      (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid),
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndAbsDagSideCond sc hA hcanEnd hrel)
    (hnested_endAbsDag : ∀ (γt : LLBCThreadId) {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ L S slotRes U extShrLoans,
        EndAbsDagNestedOutHook sc γt L S slotRes U (Ω_mid.removeParentAll aid) outSyms extShrLoans)
    (hStab : ReorgExtPinStable sc extHook) :
    ReorgFreezeLeafHandlers sc extHook :=
  { base := mkReorgLeafHandlers_ofHooks_ext sc bHooks eHooks spHooks adtHooks
      hres_endAbsFlat hside_endAbsDag hnested_endAbsDag hStab }

end ReorgLeafContracts

/-! ## Section 3: Master `ReorgOneWithEnv` & `ReorgWithEnv` Soundness Theorems -/

section MasterReorgSoundness

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- **Master `ReorgOneWithEnv` Soundness (`LUpd1`, 0 laters, `[P1-RS-3]`)**:
    dispatches all **17** constructors of `ReorgOneWithEnv` (`SemanticsITreeStmts.lean:743`)
    across `M48`, `M49a`, `M49b`, `M50`, `M51`, and `M52` with zero later credits. -/
theorem reorgOneWithEnv_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (leaves : ReorgLeafHandlers sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) := by
  cases hstep with
  | endShrLoan h1 h2 h3 h4 h5 =>
    exact leaves.endShrLoan_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5
  | endShrBorHole h1 h2 h3 h4 =>
    exact leaves.endShrBorHole_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4
  | activateResBor h1 h2 hc h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact leaves.activateResBor_sound γt γf fr env_exec TermPost Ψ h1 h2 hc h3 h4 h5 h6 h7 h8 h9 h10
  | splitPendingMutBorrow valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 =>
    refine rs_congr_wp ?_
      (leaves.splitPendingMutBorrow_sound γt γf fr env_exec TermPost Ψ valOf
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20)
    dsimp only; cases (valOf env_exec) <;> rfl
  | splitPendingMutBorrowMulti valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 =>
    refine rs_congr_wp ?_
      (leaves.splitPendingMutBorrowMulti_sound γt γf fr env_exec TermPost Ψ valOf
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22)
    dsimp only; cases (valOf env_exec) <;> rfl
  | endMutLoanLocal h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact leaves.endMutLoanLocal_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | endMutLoanAbs valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    refine rs_congr_wp ?_
      (leaves.endMutLoanAbs_sound γt γf fr env_exec TermPost Ψ valOf
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
    dsimp only; cases (valOf env_exec) <;> rfl
  | @expandSymTuple _ _ σ elemTys σs h1 h2 h3 h4 h5 h6 h7 h8 =>
    refine rs_congr_wp ?_ (leaves.expandSymTuple_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6 h7 h8)
    dsimp only; cases (env_exec.vals σ (.tuple elemTys)) with
    | none => rfl
    | some a_tup =>
      dsimp only
      cases bindSymsRightProd? sc.ctx σs elemTys (cast (sc.ctx.carrier_tuple elemTys) a_tup) env_exec.vals <;> rfl
  | @expandSymBTuple _ _ σ elemTys σs h1 h2 h3 h4 h5 h6 h7 h8 =>
    refine rs_congr_wp ?_ (leaves.expandSymBTuple_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6 h7 h8)
    dsimp only; cases (env_exec.vals σ (.tuple elemTys)) with
    | none => rfl
    | some a_tup =>
      dsimp only
      cases bindSymsRightProd? sc.ctx σs elemTys (cast (sc.ctx.carrier_tuple elemTys) a_tup) env_exec.vals <;> rfl
  | @expandSymStruct _ _ σ id rs ts cs trs var? fieldTys σs h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    refine rs_congr_wp ?_ (leaves.expandSymStruct_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6 h7 h8 (by cases var? <;> exact h9))
    dsimp only; cases (env_exec.vals σ (.adt id rs ts cs trs)) with
    | none => rfl
    | some a_adt =>
      dsimp only; cases var? with
      | none =>
        dsimp only; cases (sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt) with
        | none => rfl
        | some tup => dsimp only; cases (bindSymsRightProd? sc.ctx σs fieldTys tup env_exec.vals) <;> rfl
      | some p =>
        rcases p with ⟨vid, disc⟩
        dsimp only; cases (sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt) with
        | none => rfl
        | some v =>
          rcases v with ⟨_, _, ⟨fts, tup⟩⟩
          dsimp only; cases (bindSymPairsTyped? sc.ctx (σs.zip fieldTys) (unpackRightProd sc.ctx fts tup) env_exec.vals) <;> rfl
  | @expandSymBStruct _ _ σ id rs ts cs trs var? fieldTys σs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    refine rs_congr_wp ?_ (leaves.expandSymBStruct_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 (by cases var? <;> exact h10))
    dsimp only; cases (env_exec.vals σ (.adt id rs ts cs trs)) with
    | none => rfl
    | some a_adt =>
      dsimp only; cases var? with
      | none =>
        dsimp only; cases (sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt) with
        | none => rfl
        | some tup => dsimp only; cases (bindSymsRightProd? sc.ctx σs fieldTys tup env_exec.vals) <;> rfl
      | some p =>
        rcases p with ⟨vid, disc⟩
        dsimp only; cases (sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt) with
        | none => rfl
        | some v =>
          rcases v with ⟨_, _, ⟨fts, tup⟩⟩
          dsimp only; cases (bindSymPairsTyped? sc.ctx (σs.zip fieldTys) (unpackRightProd sc.ctx fts tup) env_exec.vals) <;> rfl
  | @expandSymBox _ _ σ σ' innerTy h1 h2 h3 h4 h5 h6 =>
    exact rs_congr_wp (by dsimp only; cases (env_exec.vals σ (.box innerTy)) <;> rfl)
      (leaves.expandSymBox_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6)
  | @expandSymBBox _ _ σ σ' innerTy h1 h2 h3 h4 h5 h6 =>
    exact rs_congr_wp (by dsimp only; cases (env_exec.vals σ (.box innerTy)) <;> rfl)
      (leaves.expandSymBBox_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6)
  | @expandSymRefMut _ _ σ σ_in ρ innerTy ℓ aid h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    refine rs_congr_wp ?_ (leaves.expandSymRefMut_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
    dsimp only; cases (env_exec.vals σ (.ref ρ innerTy .Mut)) with
    | none => rfl
    | some a_ref =>
      dsimp only; congr 1; congr 1; funext m_in
      cases (m_in.getTyped? (.loan ℓ) innerTy) <;> rfl
  | @expandSymRefShr _ _ σ σ_in ρ innerTy ℓ aid h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    refine rs_congr_wp ?_ (leaves.expandSymRefShr_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
    dsimp only; cases (env_exec.vals σ (.ref ρ innerTy .Shared)) with
    | none => rfl
    | some a_ref =>
      dsimp only; split
      · congr 1
      · rfl
  | endAbsFlat h1 h2 h3 h4 h5 =>
    exact leaves.endAbsFlat_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5
  | endAbsDag h1 h2 h3 h4 =>
    exact leaves.endAbsDag_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4

/-- **Master `ReorgWithEnv` Multi-Step CPS Soundness**:
    by structural induction over `ReorgWithEnv` (`nil` and `cons`), composes an arbitrary chain
    of `LUpd1AnySteps` steps (`wpWith_pure` + `wpWith_bind_inv`) into any goal `G : IProp GF`
    closed under `LUpd1AnySteps` (such as `LAstWP` or `LUpd1`), establishing
    `⌜Ω'.boxDerefPtrsAlive⌝ ∗ Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env'` at the end! -/
theorem reorgWithEnv_cps_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (leaves : ReorgLeafHandlers sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    {G : IProp GF}
    (habsorb_fupd : (|={⊤}=> G) ⊢@{IProp GF} G)
    (habsorb_steps : ∀ P : IProp GF,
      LUpd1AnySteps sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) P -∗ (P -∗ G) -∗ G)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hreorg : ReorgWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf) :
    ∀ (env_exec : SymExecEnv sc.ctx) (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
      (∀ env' : SymExecEnv sc.ctx,
        ⌜Ω'.boxDerefPtrsAlive⌝ -∗
        Ψ env' -∗
        CharonStateInterp sc γt γf fr Ω' env' extHook -∗ G) -∗
      G := by
  induction hreorg with
  | nil Ω₀ halive =>
    intro env_exec Ψ
    iintro Hst Hwp Hk
    iapply habsorb_fupd
    irevert Hwp; rw [wpWith_pure]; iintro Hwp
    imod Hwp with Hψ
    imodintro
    iapply Hk $$ %env_exec [] Hψ Hst
    ipureintro; exact halive
  | @cons Ω₀ Ω₁ Ω₂ xf₁ xf₂ hstep _ ih =>
    intro env_exec Ψ
    iintro Hst Hwp Hk
    ihave Hwp_b := wpWith_bind_inv (xf₁ env_exec) xf₂ Ψ $$ Hwp
    ihave Hone0 := reorgOneWithEnv_sound sc leaves γt γf fr env_exec TermPost
      (fun env₁ => wpWith (sc.MSpecs γt) ⊤ TermPost (xf₂ env₁) Ψ) hstep $$ Hst Hwp_b
    ihave Hone := LUpd1AnySteps_of_LUpd1 $$ Hone0
    iapply (habsorb_steps _) $$ Hone
    iintro ⟨%env₁, Hwp₂, Hst₁⟩
    iapply (ih env₁ Ψ) $$ Hst₁ Hwp₂ Hk

/-- **Master Freeze-Loan `ReorgOneWithEnv` Soundness (`LUpd1`, 0 laters)**:
    dispatches all **17** constructors directly into `LUpd1` (zero later credits required). -/
theorem reorgOneWithEnv_lupd1_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (leaves : ReorgFreezeLeafHandlers sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) := by
  cases hstep with
  | endShrLoan h1 h2 h3 h4 h5 =>
    exact leaves.endShrLoan_lupd1 γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5
  | endShrBorHole h1 h2 h3 h4 =>
    exact leaves.base.endShrBorHole_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4
  | activateResBor h1 h2 hc h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact leaves.activateResBor_lupd1 γt γf fr env_exec TermPost Ψ h1 h2 hc h3 h4 h5 h6 h7 h8 h9 h10
  | splitPendingMutBorrow valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 =>
    refine rs_congr_wp ?_
      (leaves.base.splitPendingMutBorrow_sound γt γf fr env_exec TermPost Ψ valOf
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20)
    dsimp only; cases (valOf env_exec) <;> rfl
  | splitPendingMutBorrowMulti valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 =>
    refine rs_congr_wp ?_
      (leaves.base.splitPendingMutBorrowMulti_sound γt γf fr env_exec TermPost Ψ valOf
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22)
    dsimp only; cases (valOf env_exec) <;> rfl
  | endMutLoanLocal h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact leaves.base.endMutLoanLocal_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | endMutLoanAbs valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    refine rs_congr_wp ?_
      (leaves.base.endMutLoanAbs_sound γt γf fr env_exec TermPost Ψ valOf
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
    dsimp only; cases (valOf env_exec) <;> rfl
  | @expandSymTuple _ _ σ elemTys σs h1 h2 h3 h4 h5 h6 h7 h8 =>
    refine rs_congr_wp ?_ (leaves.base.expandSymTuple_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6 h7 h8)
    dsimp only; cases (env_exec.vals σ (.tuple elemTys)) with
    | none => rfl
    | some a_tup =>
      dsimp only
      cases bindSymsRightProd? sc.ctx σs elemTys (cast (sc.ctx.carrier_tuple elemTys) a_tup) env_exec.vals <;> rfl
  | @expandSymBTuple _ _ σ elemTys σs h1 h2 h3 h4 h5 h6 h7 h8 =>
    refine rs_congr_wp ?_ (leaves.base.expandSymBTuple_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6 h7 h8)
    dsimp only; cases (env_exec.vals σ (.tuple elemTys)) with
    | none => rfl
    | some a_tup =>
      dsimp only
      cases bindSymsRightProd? sc.ctx σs elemTys (cast (sc.ctx.carrier_tuple elemTys) a_tup) env_exec.vals <;> rfl
  | @expandSymStruct _ _ σ id rs ts cs trs var? fieldTys σs h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    refine rs_congr_wp ?_ (leaves.base.expandSymStruct_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6 h7 h8 (by cases var? <;> exact h9))
    dsimp only; cases (env_exec.vals σ (.adt id rs ts cs trs)) with
    | none => rfl
    | some a_adt =>
      dsimp only; cases var? with
      | none =>
        dsimp only; cases (sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt) with
        | none => rfl
        | some tup => dsimp only; cases (bindSymsRightProd? sc.ctx σs fieldTys tup env_exec.vals) <;> rfl
      | some p =>
        rcases p with ⟨vid, disc⟩
        dsimp only; cases (sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt) with
        | none => rfl
        | some v =>
          rcases v with ⟨_, _, ⟨fts, tup⟩⟩
          dsimp only; cases (bindSymPairsTyped? sc.ctx (σs.zip fieldTys) (unpackRightProd sc.ctx fts tup) env_exec.vals) <;> rfl
  | @expandSymBStruct _ _ σ id rs ts cs trs var? fieldTys σs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    refine rs_congr_wp ?_ (leaves.base.expandSymBStruct_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 (by cases var? <;> exact h10))
    dsimp only; cases (env_exec.vals σ (.adt id rs ts cs trs)) with
    | none => rfl
    | some a_adt =>
      dsimp only; cases var? with
      | none =>
        dsimp only; cases (sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt) with
        | none => rfl
        | some tup => dsimp only; cases (bindSymsRightProd? sc.ctx σs fieldTys tup env_exec.vals) <;> rfl
      | some p =>
        rcases p with ⟨vid, disc⟩
        dsimp only; cases (sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt) with
        | none => rfl
        | some v =>
          rcases v with ⟨_, _, ⟨fts, tup⟩⟩
          dsimp only; cases (bindSymPairsTyped? sc.ctx (σs.zip fieldTys) (unpackRightProd sc.ctx fts tup) env_exec.vals) <;> rfl
  | @expandSymBox _ _ σ σ' innerTy h1 h2 h3 h4 h5 h6 =>
    exact rs_congr_wp (by dsimp only; cases (env_exec.vals σ (.box innerTy)) <;> rfl)
      (leaves.base.expandSymBox_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6)
  | @expandSymBBox _ _ σ σ' innerTy h1 h2 h3 h4 h5 h6 =>
    exact rs_congr_wp (by dsimp only; cases (env_exec.vals σ (.box innerTy)) <;> rfl)
      (leaves.base.expandSymBBox_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6)
  | @expandSymRefMut _ _ σ σ_in ρ innerTy ℓ aid h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    refine rs_congr_wp ?_ (leaves.base.expandSymRefMut_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
    dsimp only; cases (env_exec.vals σ (.ref ρ innerTy .Mut)) with
    | none => rfl
    | some a_ref =>
      dsimp only; congr 1; congr 1; funext m_in
      cases (m_in.getTyped? (.loan ℓ) innerTy) <;> rfl
  | @expandSymRefShr _ _ σ σ_in ρ innerTy ℓ aid h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    refine rs_congr_wp ?_ (leaves.base.expandSymRefShr_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
    dsimp only; cases (env_exec.vals σ (.ref ρ innerTy .Shared)) with
    | none => rfl
    | some a_ref =>
      dsimp only; split
      · congr 1
      · rfl
  | endAbsFlat h1 h2 h3 h4 h5 =>
    exact leaves.base.endAbsFlat_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5
  | endAbsDag h1 h2 h3 h4 =>
    exact leaves.base.endAbsDag_sound γt γf fr env_exec TermPost Ψ h1 h2 h3 h4

/-- **Master `ReorgWithEnv` Soundness (`LUpd1`, 0 laters)**:
    composes any finite sequence of `ReorgOneWithEnv` steps in `LUpd1`, establishing
    `⌜Ω'.boxDerefPtrsAlive⌝ ∗ Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env'`. -/
theorem reorgWithEnv_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (leaves : ReorgFreezeLeafHandlers sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hreorg : ReorgWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf) :
    ∀ (env_exec : SymExecEnv sc.ctx) (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx,
          ⌜Ω'.boxDerefPtrsAlive⌝ ∗
          Ψ env' ∗
          CharonStateInterp sc γt γf fr Ω' env' extHook) := by
  induction hreorg with
  | nil Ω₀ halive =>
    intro env_exec Ψ
    unfold LUpd1 LUpd
    iintro Hst Hwp Hframe Hpool
    irevert Hwp; rw [wpWith_pure]; iintro Hwp
    imod Hwp with Hψ
    imodintro
    iframe Hframe Hpool
    iexists env_exec
    isplitr; · { ipureintro; exact halive }
    iframe Hψ Hst
  | @cons Ω₀ Ω₁ Ω₂ xf₁ xf₂ hstep _ ih =>
    intro env_exec Ψ
    unfold LUpd1 LUpd
    iintro Hst Hwp Hframe Hpool
    ihave Hwp_b := wpWith_bind_inv (xf₁ env_exec) xf₂ Ψ $$ Hwp
    ihave Hone := reorgOneWithEnv_lupd1_sound sc leaves γt γf fr env_exec TermPost
      (fun env₁ => wpWith (sc.MSpecs γt) ⊤ TermPost (xf₂ env₁) Ψ) hstep $$ Hst Hwp_b
    irevert Hone; unfold LUpd1 LUpd; iintro Hone
    imod Hone $$ Hframe Hpool with ⟨Hframe₁, Hpool₁, %env₁, Hwp₂, Hst₁⟩
    ihave Htwo := ih env₁ Ψ $$ Hst₁ Hwp₂
    irevert Htwo; unfold LUpd1 LUpd; iintro Htwo
    iapply Htwo $$ Hframe₁ Hpool₁

end MasterReorgSoundness

/-! ## Section 4: `LAstWP` & `CharonSimInv` Consumer Bridges (`M60` / `M66`) -/

section ReorgConsumerBridges

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- Direct `LAstWP` pre-reorganization bridge (`SymEval.reorgPre` in `StmtSoundControl` `M60`):
    absorbs `reorgWithEnv_sound` (`LUpd1` over `↑unsyncN`, which is carried inside `CharonSimInv`
    outside `LAstWP`'s `ci.entryMask`) into `LAstWP` via `last_lupd` with zero later credits,
    threaded over arbitrary `extHook : CharonExtPinHook T GF sc`! -/
theorem reorgWithEnv_lastWP_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hκ : ctx.κ = sc.env.hκ.toInstCtx)
    (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    {extHook : CharonExtPinHook T GF sc}
    (leaves : ReorgFreezeLeafHandlers sc extHook)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hreorg : ReorgWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {stmts : List MiniRust.LLBC.Reg.Statement} {laPost : LAstPost T GF}
    {st : AstState T ctx ci (stmts.map MiniRust.LLBC.Reg.Statement.erase)} :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Ψ -∗
    (∀ env' : SymExecEnv sc.ctx,
      ⌜Ω'.boxDerefPtrsAlive⌝ -∗
      Ψ env' -∗
      CharonSimInv sc ci TermPost extPin fr Ω' env' extHook -∗
      LAstWP ctx ci TermPost ci.entryMask (stmts.map MiniRust.LLBC.Reg.Statement.erase) laPost st) -∗
    LAstWP ctx ci TermPost ci.entryMask (stmts.map MiniRust.LLBC.Reg.Statement.erase) laPost st := by
  iintro Hsim Hwp Hk
  icases CharonSimInv_elim $$ Hsim with ⟨%hNoUb, Hstate, Hpool_un, Hext⟩
  ihave Hupd := reorgWithEnv_sound sc leaves ci.γt ci.γf fr TermPost hreorg env_exec Ψ
    $$ Hstate Hwp
  have hcast :
      iprop(LUpd1 sc.env.hκ.toInstCtx ci.γt ci.γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx,
          ⌜Ω'.boxDerefPtrsAlive⌝ ∗ Ψ env' ∗ CharonStateInterp sc ci.γt ci.γf fr Ω' env' extHook) ∗
      NaPool ci.γt (↑unsyncN)) ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(NaPool ci.γt (↑unsyncN) ∗
          ∃ env' : SymExecEnv sc.ctx,
            ⌜Ω'.boxDerefPtrsAlive⌝ ∗ Ψ env' ∗ CharonStateInterp sc ci.γt ci.γf fr Ω' env' extHook) := by
    rw [hκ]
    unfold LUpd1 LUpd
    iintro ⟨Hu, Hpu⟩ Hframe Hpe
    imod Hu $$ Hframe Hpu with ⟨Hframe', Hpu', Hres⟩
    imodintro
    iframe Hframe' Hpe Hpu' Hres
  ihave Hupd_entry := hcast $$ [Hupd Hpool_un]
  · iframe Hupd Hpool_un
  iapply (last_lupd (ctx := ctx) (ci := ci)) $$ Hupd_entry
  iintro ⟨Hpool_un', %env', %halive, Hψ, Hstate'⟩
  ihave Hsim' := CharonSimInv_intro hNoUb $$ Hstate' Hpool_un' Hext
  iapply Hk $$ %env' [] Hψ Hsim'
  ipureintro; exact halive

/-- `extHook`-parameterized `LUpd1` + `LAstWP` bridge over `CharonStateInterp ... extHook` + `NaPool`
    (`FnSoundInitAndFinal` / `[P1.6]`, `[P1-RSM-1]`, `[P1-B23-RS-6]`: zero later credits needed on `LUpd1`). -/
theorem reorgWithEnv_extHook_lastWP_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hκ : ctx.κ = sc.env.hκ.toInstCtx)
    (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (extHook : CharonExtPinHook T GF sc)
    (leaves : ReorgFreezeLeafHandlers sc extHook)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hreorg : ReorgWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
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
  ihave Hupd := reorgWithEnv_sound sc leaves ci.γt ci.γf fr TermPost hreorg env_exec Ψ
    $$ Hstate Hwp
  have hcast :
      iprop(LUpd1 sc.env.hκ.toInstCtx ci.γt ci.γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx,
          ⌜Ω'.boxDerefPtrsAlive⌝ ∗ Ψ env' ∗ CharonStateInterp sc ci.γt ci.γf fr Ω' env' extHook) ∗
      NaPool ci.γt (↑unsyncN)) ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(NaPool ci.γt (↑unsyncN) ∗
          ∃ env' : SymExecEnv sc.ctx,
            ⌜Ω'.boxDerefPtrsAlive⌝ ∗ Ψ env' ∗ CharonStateInterp sc ci.γt ci.γf fr Ω' env' extHook) := by
    rw [hκ]; unfold LUpd1 LUpd
    iintro ⟨Hu, Hpu⟩ Hframe Hpe
    imod Hu $$ Hframe Hpu with ⟨Hframe', Hpu', Hres⟩
    imodintro; iframe Hframe' Hpe Hpu' Hres
  ihave Hupd_entry := hcast $$ [Hupd Hpool]
  · iframe Hupd Hpool
  iapply (last_lupd (ctx := ctx) (ci := ci)) $$ Hupd_entry
  iintro ⟨Hpool', %env', %halive, Hψ, Hstate'⟩
  iapply Hk $$ %env' [] Hψ Hstate' Hpool'
  ipureintro; exact halive

end ReorgConsumerBridges

end Aeneas.IrisWP
