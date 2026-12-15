/-
  Wave-3C Phase-2 `M65` Module: `<Ty as Destruct>::drop_glue` & Shallow `Box::drop`
  Soundness (`Proofs.Aeneas.IrisWP.FnSoundDropGlue`).

  Phase-2 Concrete Upgrades:
  1. `shallowBoxDrop_fn_sound` & `crateShallowBoxDrop_fn_sound`: Charon's `<Box<T, Global> as Drop>::drop`
     against `OwnStateSpecs.shallowBoxDropFnSpec`.
  2. `SymEvalStmtsSoundHyp` (`[P1-FST-1]` + `[P1-3]`): unified Wave-3C body-execution contract
     with all 3 entry-frame premises (`st₀.th`, `fr₀.func = ac.mfn`, `specMapSorted fr₀.locals`)
     alongside `hNoUb`, matching `FnSoundTop_p2_stage.lean` and `StmtSound*`.
  3. Concrete `mkDropGlueEntryInterp` (`DropGlueEntryInterpHyp`, via `AstEntryFrame` +
     `lfn_wp_of_AstFun_entryReg_ctx`) and `mkDropGlueExitTeardown` (`DropGlueExitTeardownHyp`, via
     `CharonStateInterpBody_dropGlueRoot_extract_final`, `StateWF.finalSymDropGlue`,
     `LLBCFrame.take_stack_slot`, `deinit_ownValPlace`, `dg_ownValLoanFrac_hasNoLoans_of_clean`,
     and `unitHiTyRel`), built directly against 20-conjunct Phase-2 `CharonStateInterpBody`
     (`OwnStateLedgerCore_p2_stage.lean`) + `CallShrWandsBag.empty` + `DropGlueRootSlot`.
  4. `dropGlue_fn_sound`, `crateDropGlue_fn_sound`, `dropGlue_fn_sound_concrete`,
     `crateDropGlue_fn_sound_concrete`, `mkDropGlueEntryInit_sym`, & `mkDropGlueSoundHyp_sized`.
-/
import Proofs.Aeneas.IrisWP.OwnStateLedger
import Proofs.Aeneas.IrisWP.OwnStateFrame
import Proofs.Aeneas.IrisWP.OwnStateSpecs
import Proofs.Aeneas.HiRel.DeinitRaw
import Proofs.Aeneas.Stdlib.BoxOpsWP
import Proofs.Aeneas.Sym.StateWF.NestedAndDagWFCore
import Proofs.Aeneas.Sym.StateWF.FinalSymWF
import Proofs.LLBC.AstWP
import Proofs.LLBC.LiveTactics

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

/-! ## Section 1: Shallow `<Box<T, Global> as Drop>::drop(&mut b)` (`shallowBoxDropFnSpec`) -/

section ShallowBoxDropSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {pc : ProgCtx T}

/-- Lift a compiled `shallowBoxDropCoreSpec` `lfn_spec` proof (e.g. `BoxOpsWPCore.shallowBoxDropCore_lfn_spec`)
    directly to `lfn_wp pc TermPost mfn (shallowBoxDropFnSpec ...)`. -/
theorem shallowBoxDrop_fn_sound (TermPost : TerminationInfo → IProp GF)
    (mfn : Function) (boxPointee : PointeeInfo) (boxTy innerTy : _root_.MiniRust.Ty)
    (p_b : MrPlace) :
    lfn_spec pc TermPost mfn (shallowBoxDropCoreSpec pc boxPointee boxTy innerTy p_b) ⊢@{IProp GF}
      lfn_wp pc TermPost mfn (shallowBoxDropFnSpec pc boxPointee boxTy innerTy p_b) := by
  rw [shallowBoxDropFnSpec_eq_coreSpec]
  unfold lfn_spec
  exact intuitionistically_elim

/-- Ready-to-register `CrateShallowBoxDropEntry` soundness obligation for `CrateFnSpecsCharon_loeb`:
    discharges `lfn_wp pc TermPost mfn (shallowBoxDropFnSpec pc e.boxPointee e.boxTy e.innerTy p_b)`
    directly from `BoxOpsWP.crateShallowBoxDropEntry_lfn_wp_of_core`. -/
theorem crateShallowBoxDrop_fn_sound (TermPost : TerminationInfo → IProp GF)
    (e : CrateShallowBoxDropEntry) (mfn : Function) (p_b : MrPlace) :
    lfn_spec pc TermPost mfn (shallowBoxDropCoreSpec pc e.boxPointee e.boxTy e.innerTy p_b) ⊢@{IProp GF}
      lfn_wp pc TermPost mfn (shallowBoxDropFnSpec pc e.boxPointee e.boxTy e.innerTy p_b) :=
  crateShallowBoxDropEntry_lfn_wp_of_core TermPost e mfn p_b

end ShallowBoxDropSound

/-! ## Section 2: Abstract Statement-List Execution Contract (`SymEvalStmtsSoundHyp`, `[P1-FST-1]`) -/

section SymEvalStmtSoundInterface

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Phase-2 Wave-3C body-execution contract (proved by `M59..M63` for arbitrary
    `SymEvalStmtsCharon` derivations), shared between `FnSoundDropGlue` and `FnSoundTop`
    with entry-frame well-formedness (`[P1-FST-1]`) and strict `hNoUb`. -/
def SymEvalStmtsSoundHyp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : Prop :=
  ∀ (ci : AstCallerInfo T ac)
    (fr₀ : StackFrame (BasicMem T))
    (st₀ : AstState T ac ci ac.sb.body.statements)
    (Ω₀ Ω_end : SymState)
    (env₀ : SymExecEnv sc.ctx)
    (it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx)))
    (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hcallees : CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv callees),
    ac.krate = krate.erase →
    ac.fd = fd.erase →
    sc.env.hκ.toInstCtx = ac.κ →
    SymEvalStmtsCharon krate sc.opaqueAdts sc.ctx sc.sglobSig
      ((hsc_ctx.trans hcallees.hstd).symm ▸
        callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
      ((hsc_ctx.trans hcallees.hstd).symm ▸
        callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
      ac.sb.argCount
      Ω₀ ((fd.body.map (fun sb => sb.body.statements)).getD []) (SymPost.ofRet Ω_end) it →
    StateWF krate sc.opaqueAdts sc.ext Ω₀ →
    sc.MSpecs = MSpecs →
    st₀.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr₀],
               state := .Enabled, unwind_payloads := ci.up } →
    fr₀.func = ac.mfn →
    LLBC.IrisExt.specMapSorted fr₀.locals →
    (∀ x s, Ω₀.getLocal? x = some s → x < UInt32.size) →
    (∀ l ptr, fr₀.locals.get l = some ptr → ∃ x s, Ω₀.getLocal? x = some s ∧ l = ⟨mkName x⟩) →
    (∃ ret_ptr, fr₀.locals.get { raw := mkName 0 } = some ret_ptr) →
    (∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝) →
    □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv -∗
    CharonStateInterp sc ci.γt ci.γf fr₀ Ω₀ env₀ extHook -∗
    NaPool ci.γt (↑unsyncN) -∗
    wpWith (MSpecs ci.γt) ⊤ TermPost (it env₀) Φ_ex -∗
    (∀ (fr_end : StackFrame (BasicMem T)) (deadRest : List _root_.MiniRust.LLBC.Statement)
       (st_ret : AstState T ac ci (.Return :: deadRest)) (env_end : SymExecEnv sc.ctx)
       (laPost_r : LAstPost T GF),
      ⌜st_ret.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                     state := .Enabled, unwind_payloads := ci.up } ∧
        fr_end.func = ac.mfn ∧ LLBC.IrisExt.specMapSorted fr_end.locals ∧
        (∀ x s, Ω_end.getLocal? x = some s → x < UInt32.size) ∧
        (∀ l ptr, fr_end.locals.get l = some ptr →
          ∃ x s, Ω_end.getLocal? x = some s ∧ l = ⟨mkName x⟩)⌝ -∗
      CharonStateInterp sc ci.γt ci.γf fr_end Ω_end env_end extHook -∗
      NaPool ci.γt (↑unsyncN) -∗
      Φ_ex (.ret env_end) -∗
      LAstWP ac ci TermPost ci.entryMask (.Return :: deadRest) laPost_r st_ret) -∗
    LAstWP ac ci TermPost ci.entryMask ac.sb.body.statements LAstPost.empty st₀

end SymEvalStmtSoundInterface

/-! ## Section 3: Entry Initialization, Exit Teardown, & `dropGlue_fn_sound` -/

section DropGlueSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Entry bundle tying `BorrowChecksDropGlue`'s symbolic entry `(ty, ptrLoan, v_init, Ω₀)`
    to the caller-provided `H.ownHiPlace γt p a v` and `EvalSymVal` at `env₀.vals`. -/
structure DropGlueEntryInit {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ty : SymTy) (ptrLoan : LLBC.Loan) (v_init : SymVal) (Ω₀ : SymState)
    (H : HiTyRel T GF Eff pc) (mk : PointerMetaKind) (p : MrPlace) (a : H.HiTy) : Type 2 where
  cfg        : DropGlueRootSlotCfg sc.env
  hcfg_loan  : cfg.ptrLoan = ptrLoan
  hcfg_ty    : cfg.innerSymTy = ty
  hcfg_H     : cfg.H_ty = H
  hcfg_mk    : cfg.ptrMk = mk
  hcfg_p     : cfg.p_target = p
  hdropRoot  : sc.dropRoot? = some cfg
  hlocalTy0  : sc.localTy? 0 = some .unit
  hlocalPty0 : ∃ pty₀ rty₀, sc.localPty? 0 = some pty₀ ∧
    sc.env.hκ.toInstCtx.resolvePoly? pty₀ false 64 = .ok rty₀ ∧
    rty₀.ty = MiniRust.unitTy ∧
    PolyTyMatchesSem sc.env.hκ.toInstCtx pty₀ (unitHiTyRel (GF := GF) (Eff := Eff) pc).semInterp
  hlocalDead : ∀ x τ_d, x ≠ 0 → x ≠ 1 → Ω₀.getLocal? x = some (.dead τ_d) →
    ∃ τ_x pty_x, sc.localTy? x = some τ_x ∧ sc.localPty? x = some pty_x
  hlocalLt   : ∀ x τ_d, Ω₀.getLocal? x = some (.dead τ_d) → x < UInt32.size
  hargGt1    : sc.argCount = 1
  hext       : sc.ext = { mutLoans := [ptrLoan] }
  hptr_notStat : ∀ eg ∈ sc.sglob.entries, ptrLoan ≠ eg.staticLoan
  Γ₀         : SymValTypedEnv T GF Eff pc
  Γ_symB₀    : SymBValEnv
  env₀       : SymExecEnv sc.ctx
  hstatUniq  : env₀.vals.StatTypeUniq := by
    intro _ _ _ h1 _; simp +zetaDelta [SymValEnv.empty, SymExecEnv.empty] at h1
  hio        : env₀.innerOrigin = id
  hbacks     : env₀.backs = (fun _ _ => pure (SlotValMap.empty sc.ctx))
  hEnv       : HiEnvEraseCoherent sc.env sc.ctx sc.bridge
  a_l1       : sc.ctx.carrier ty
  hrel_a     : ∀ hres : sc.env.resolve? ty = some H, sc.bridge.rel ty H hres a_l1 a
  heval      : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₀ env₀.vals v_init ty a_l1
  hanons     : Ω₀.anons = ∅
  hstat      : Ω₀.staticLoans = ∅
  habs       : Ω₀.abs = []
  hdeadRest  : ∀ x, x ≠ 0 → x ≠ 1 → ∀ s, Ω₀.getLocal? x = some s → ∃ τ, s = .dead τ
  hvalWF     : ValWF krate false v_init false
  hnoLB      : v_init.hasLoans = false ∧ v_init.hasBorrows = false
  hnoBoxDeref : boxDerefPtrPlacesInVal v_init = []
  huniqSym   : (symsInVal v_init).Nodup
  hused      : env₀.usedOrigins = Ω₀.allLoans
  hraw_own   : ∀ γt p_loc,
    live_place_pts T pc.env p_loc (.own 1) (.Ptr p.ptr) (.Ptr (.Raw mk)) ⊢@{IProp GF}
      ownValPlace sc.env.hκ.toInstCtx γt p_loc cfg.rawPtrPty (.rawPtr p.ptr)
  hcoh       : ∀ (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan),
    (∀ eg ∈ sc.sglob.entries, L eg.staticLoan = eg.staticLoan) →
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω₀ Γ₀ Γ_symB₀ S L env₀
  hvalFrac   : ∀ (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (F_1 : BorShrFracMap) (v_llbc : LLBCVal),
    H.ownRel γt a v_llbc ⊢@{IProp GF}
      OwnValLoanFrac sc.env L Γ₀ Γ_symB₀ S γt F_1 v_init ty v_llbc

/-! ### 3.1 Pure & Structural Helpers for Concrete Entry / Exit -/

private theorem dg_extTreeMap_erase_cons_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v : β} (hm : m[k]? = some v) :
    m.toList.Perm ((k, v) :: (m.erase k).toList) := by
  have hnd1 := cntExtTreeMap_toList_nodup m
  have hnd_er := cntExtTreeMap_toList_nodup (m.erase k)
  have hnotin : (k, v) ∉ (m.erase k).toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]; simp
  have hnd2 : ((k, v) :: (m.erase k).toList).Nodup := List.nodup_cons.mpr ⟨hnotin, hnd_er⟩
  apply cntPerm_of_nodup_iff hnd1 hnd2
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_cons,
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro hk'
    by_cases heq : k' = k
    · subst heq; rw [hm] at hk'; cases hk'; exact Or.inl rfl
    · exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm heq, hk'])
  · rintro (heq | hmem)
    · cases heq; exact hm
    · split at hmem
      · cases hmem
      · exact hmem

private theorem dg_unitTy_layout? (T : Type) [Target T] :
    MiniRust.unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := rfl

private theorem dg_symValCtx_plug_hasLoans_true (C : SymValCtx) :
    ∀ {w : SymVal}, w.hasLoans = true → (C.plug w).hasLoans = true := by
  induction C with
  | hole => intro _ hw; exact hw
  | box C ih => intro w hw; simp only [SymValCtx.plug, SymVal.hasLoans]; exact ih hw
  | borrowMut _ C ih => intro w hw; simp only [SymValCtx.plug, SymVal.hasLoans]; exact ih hw
  | loanShr _ _ => intro w _; simp [SymValCtx.plug, SymVal.hasLoans]
  | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
    intro w hw
    simp only [SymValCtx.plug, SymVal.hasLoans, List.any_eq_true, List.mem_attach]
    exact ⟨⟨C.plug w, by simp⟩, trivial, ih hw⟩

private theorem dg_symVal_containsLoanShr_false_of_hasLoans {v : SymVal} (h : v.hasLoans = false)
    (ℓ : LLBC.Loan) : v.containsLoanShr ℓ = false := by
  induction v using SymVal.ind with
  | loanShr _ _ _ => simp [SymVal.hasLoans] at h
  | box _ ih | borrowMut _ _ ih =>
    simp [SymVal.hasLoans] at h; simpa [SymVal.containsLoanShr] using ih h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.hasLoans, List.any_eq_false] at h
    rw [SymVal.containsLoanShr, List.any_eq_false]; intro ⟨f, hf⟩ _
    dsimp only; have hih := ih f hf (Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht))
    simp [hih]
  | _ => simp [SymVal.containsLoanShr]

private theorem dg_symVal_containsBorrowShrRes_false_of_hasBorrows {v : SymVal} (h : v.hasBorrows = false)
    (ℓ : LLBC.Loan) : v.containsBorrowShrRes ℓ = false := by
  induction v using SymVal.ind with
  | borrowShr _ _ | borrowRes _ _ | borrowMut _ _ _ => simp [SymVal.hasBorrows] at h
  | box _ ih | loanShr _ _ ih =>
    simp [SymVal.hasBorrows] at h; simpa [SymVal.containsBorrowShrRes] using ih h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.hasBorrows, List.any_eq_false] at h
    rw [SymVal.containsBorrowShrRes, List.any_eq_false]; intro ⟨f, hf⟩ _
    dsimp only; have hih := ih f hf (Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht))
    simp [hih]
  | _ => simp [SymVal.containsBorrowShrRes]

private theorem dg_symVal_containsSymB_false_of_wf_noBorrows {krate : Crate} :
    ∀ {v : SymVal}, ValWF krate false v false → v.hasBorrows = false → ∀ σ, v.containsSymB σ = false
  | .symB _ _, _, hb, _ | .borrowMut _ _, _, hb, _ => by simp [SymVal.hasBorrows] at hb
  | .box inner, hwf, hb, σ => by
    rw [ValWF.box_iff] at hwf; simp only [SymVal.hasBorrows] at hb
    simpa [SymVal.containsSymB] using dg_symVal_containsSymB_false_of_wf_noBorrows hwf hb σ
  | .loanShr ℓ snap, hwf, hb, σ => by
    rw [ValWF.loanShr_iff] at hwf; simp only [SymVal.hasBorrows] at hb
    simpa [SymVal.containsSymB] using dg_symVal_containsSymB_false_of_wf_noBorrows hwf.2 hb σ
  | .tuple fs, hwf, hb, σ => by
    rw [ValWF.tuple_iff] at hwf; rw [SymVal.hasBorrows, List.any_eq_false] at hb
    rw [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hf⟩ _
    have hb_f := Bool.eq_false_iff.mpr fun ht => hb ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    simp [dg_symVal_containsSymB_false_of_wf_noBorrows (hwf f hf) hb_f σ]
  | .variant tyId vid disc fs, hwf, hb, σ => by
    rw [ValWF.variant_iff] at hwf; rw [SymVal.hasBorrows, List.any_eq_false] at hb
    rw [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hf⟩ _
    have hb_f := Bool.eq_false_iff.mpr fun ht => hb ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    simp [dg_symVal_containsSymB_false_of_wf_noBorrows (hwf.2 f hf) hb_f σ]
  | .array elemTy es, hwf, hb, σ => by
    rw [ValWF.array_iff] at hwf; rw [SymVal.hasBorrows, List.any_eq_false] at hb
    rw [SymVal.containsSymB, List.any_eq_false]; intro ⟨e, he⟩ _
    have hb_e := Bool.eq_false_iff.mpr fun ht => hb ⟨e, he⟩ (List.mem_attach _ _) (by simpa using ht)
    simp [dg_symVal_containsSymB_false_of_wf_noBorrows (hwf e he) hb_e σ]
  | .slice elemTy es, hwf, hb, σ => by
    rw [ValWF.slice_iff] at hwf; rw [SymVal.hasBorrows, List.any_eq_false] at hb
    rw [SymVal.containsSymB, List.any_eq_false]; intro ⟨e, he⟩ _
    have hb_e := Bool.eq_false_iff.mpr fun ht => hb ⟨e, he⟩ (List.mem_attach _ _) (by simpa using ht)
    simp [dg_symVal_containsSymB_false_of_wf_noBorrows (hwf e he) hb_e σ]
  | .bool _, _, _, _ | .int _ _, _, _, _ | .char _, _, _, _ | .fnDef _, _, _, _
  | .boxDerefPtr _ _, _, _, _ | .bot _, _, _, _ | .loanMut _ _, _, _, _
  | .borrowShr _ _, _, _, _ | .borrowRes _ _, _, _, _ | .borrowFake _, _, _, _
  | .sym _ _, _, _, _ | .ignored _, _, _, _ => by
    simp [SymVal.containsSymB]

private theorem dg_symVal_containsSymBTy_false_of_wf_noBorrows {krate : Crate}
    {v : SymVal} (hwf : ValWF krate false v false) (hb : v.hasBorrows = false)
    {σ : SymId} {τ : SymTy} (h : SymValContainsSymBTy σ τ v) : False := by
  have hc : v.containsSymB σ = true := by
    clear hwf hb
    induction h with
    | symB => simp [SymVal.containsSymB]
    | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSymB] using ih
    | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
      simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hm, ih⟩
  rw [dg_symVal_containsSymB_false_of_wf_noBorrows hwf hb σ] at hc
  cases hc

private theorem dg_symVal_hasLoanMutAt_false_of_hasLoans {v : SymVal} (h : v.hasLoans = false)
    {ℓ : LLBC.Loan} {ty : SymTy} (hm : SymValHasLoanMutAt ℓ ty v) : False := by
  induction hm with
  | loanMut => simp [SymVal.hasLoans] at h
  | borrowMut _ ih => simp only [SymVal.hasLoans] at h; exact ih h
  | loanShr _ _ => simp [SymVal.hasLoans] at h
  | box _ ih => simp only [SymVal.hasLoans] at h; exact ih h
  | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
    rw [SymVal.hasLoans, List.any_eq_false] at h
    exact ih (Bool.eq_false_iff.mpr fun ht => h ⟨_, hf⟩ (List.mem_attach _ _) (by simpa using ht))

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem dropGlue_extRootLoanMapInj {krate : Crate} {fd : FunDecl}
    {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal} {Ω₀ : SymState}
    {H : HiTyRel T GF Eff pc} {mk : PointerMetaKind} {p : MrPlace} {a : H.HiTy}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (init : DropGlueEntryInit sc ty ptrLoan v_init Ω₀ H mk p a)
    (hinit : InitSymDropGlue ty ptrLoan v_init Ω₀)
    (ℓ_phys : LLBC.Loan)
    (hnotStat : ∀ e ∈ sc.sglob.entries, ℓ_phys ≠ e.staticLoan) :
    ExtRootLoanMapInj sc.ext Ω₀ sc.sglob (fun ℓ => if ℓ == ptrLoan then ℓ_phys else ℓ) := by
  have hbm_only : ∀ ℓ, Ω₀.containsBorrowMut ℓ → ℓ = ptrLoan := fun ℓ hbm => by
    rcases hbm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, _⟩
    · by_cases h0 : x = 0
      · rw [h0, hinit.retBot] at hx; cases hx; simp [SymVal.containsBorrowMut] at hv
      · by_cases h1 : x = 1
        · rw [h1, hinit.argPtrInit] at hx; cases hx
          simp only [SymVal.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at hv
          rcases hv with rfl | hv'
          · rfl
          · exfalso
            have hb_of_cm : ∀ (w : SymVal), w.containsBorrowMut ℓ = true → w.hasBorrows = true := by
              intro w; induction w using SymVal.ind with
              | borrowMut _ _ _ => intro _; simp [SymVal.hasBorrows]
              | box _ ih | loanShr _ _ ih =>
                intro hw; simp only [SymVal.hasBorrows]; exact ih (by simpa [SymVal.containsBorrowMut] using hw)
              | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
                intro hw
                simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hw
                rcases hw with ⟨f, hf, hcf⟩
                simp only [SymVal.hasBorrows, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
                exact ⟨f, hf, ih f hf hcf⟩
              | _ => intro hw; simp [SymVal.containsBorrowMut] at hw
            have hb_t := hb_of_cm v_init hv'
            rw [init.hnoLB.2] at hb_t; cases hb_t
        · obtain ⟨τ, hτ⟩ := init.hdeadRest x h0 h1 _ hx; cases hτ
    · simp only [SymState.getAnon?, init.hanons, Std.ExtTreeMap.getElem?_empty] at hu; cases hu
    · rw [init.habs] at hA; cases hA
  have hphys_only : ∀ ℓ, IsExtPhysicalRootLoan sc.ext Ω₀ sc.sglob ℓ → ℓ = ptrLoan := by
    intro ℓ hp
    rcases hp with ⟨h, snap, hr⟩ | ⟨_, _, _, hst⟩ | ⟨h, ty', hr⟩ | ⟨_, hbm⟩
    · exfalso
      cases h with
      | localHole x C =>
        simp only [SymHole.read?] at hr
        cases hx : Ω₀.getLocal? x <;> rw [hx] at hr <;> try cases hr
        rename_i slot; cases slot with | dead _ => cases hr | live v_r =>
        by_cases h0 : x = 0
        · rw [h0, hinit.retBot] at hx; cases hx; cases C <;> simp [SymValCtx.extract?] at hr
        · by_cases h1 : x = 1
          · rw [h1, hinit.argPtrInit] at hx; cases hx; dsimp only at hr
            cases C with
            | hole => simp [SymValCtx.extract?] at hr
            | borrowMut _ C' =>
              have hno := init.hnoLB.1
              have hsub : v_init.hasLoans = true := by
                rw [(SymVal.borrowMut.inj (SymValCtx.extract?_eq_some_iff.mp hr)).2]
                exact dg_symValCtx_plug_hasLoans_true C' (by simp [SymVal.hasLoans])
              rw [hno] at hsub; cases hsub
            | _ => simp [SymValCtx.extract?] at hr
          · obtain ⟨τ, hτ⟩ := init.hdeadRest x h0 h1 _ hx; cases hτ
      | anonHole u C => simp only [SymHole.read?, SymState.getAnon?, init.hanons, Std.ExtTreeMap.getElem?_empty] at hr; cases hr
    · simp only [SymState.getStaticLoan?, init.hstat] at hst; cases hst
    · exfalso
      cases h with
      | localHole x C =>
        simp only [SymHole.read?] at hr
        cases hx : Ω₀.getLocal? x <;> rw [hx] at hr <;> try cases hr
        rename_i slot; cases slot with | dead _ => cases hr | live v_r =>
        by_cases h0 : x = 0
        · rw [h0, hinit.retBot] at hx; cases hx; cases C <;> simp [SymValCtx.extract?] at hr
        · by_cases h1 : x = 1
          · rw [h1, hinit.argPtrInit] at hx; cases hx; dsimp only at hr
            cases C with
            | hole => simp [SymValCtx.extract?] at hr
            | borrowMut _ C' =>
              have hno := init.hnoLB.1
              have hsub : v_init.hasLoans = true := by
                rw [(SymVal.borrowMut.inj (SymValCtx.extract?_eq_some_iff.mp hr)).2]
                exact dg_symValCtx_plug_hasLoans_true C' (by simp [SymVal.hasLoans])
              rw [hno] at hsub; cases hsub
            | _ => simp [SymValCtx.extract?] at hr
          · obtain ⟨τ, hτ⟩ := init.hdeadRest x h0 h1 _ hx; cases hτ
      | anonHole u C => simp only [SymHole.read?, SymState.getAnon?, init.hanons, Std.ExtTreeMap.getElem?_empty] at hr; cases hr
    · exact hbm_only ℓ hbm
  refine ⟨fun e _ ty' hst => by simp [SymState.getStaticLoan?, init.hstat] at hst, ?_, ?_,
      fun _ _ _ ⟨A, hA, _⟩ => by rw [init.habs] at hA; cases hA⟩
  · intro ℓ₁ ℓ₂ h1 h2 _
    rw [hphys_only ℓ₁ h1, hphys_only ℓ₂ h2]
  · intro ℓ hhost e he heq
    have hp : IsExtPhysicalRootLoan sc.ext Ω₀ sc.sglob ℓ := by
      rcases hhost with hs | hm | ⟨hmut, hbm⟩
      · exact .inl hs
      · exact .inr (.inr (.inl hm))
      · exact .inr (.inr (.inr ⟨hmut, hbm⟩))
    have rflℓ := hphys_only ℓ hp
    subst rflℓ
    simp only [beq_self_eq_true, ↓reduceIte] at heq
    exact hnotStat e he heq

/-- Exit teardown contract for the local slots of `fr_end` at `FinalSymDropGlue`, recovering
    `stackSlotTok`, `live_place_pts ... unitValue unitTy` on local `0` (`ret_ptr`), and
    `listSep (live_local_slot_res T pc.env ac.mfn)` on all remaining slots in `fr_end.locals.entries`. -/
def DropGlueExitTeardownHyp
    {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (ty : SymTy) (ptrLoan : LLBC.Loan) (v_init : SymVal) (Ω_end : SymState)
    (cfg : DropGlueRootSlotCfg sc.env) : Prop :=
  ∀ (γt : LLBCThreadId) (γf : GName) (E F : CoPset)
    (fr_end : StackFrame (BasicMem T)) (env_end : SymExecEnv sc.ctx),
    fr_end.func = ac.mfn →
    LLBC.IrisExt.specMapSorted fr_end.locals →
    (∀ x s, Ω_end.getLocal? x = some s → x < UInt32.size) →
    (∀ l ptr, fr_end.locals.get l = some ptr → ∃ x s, Ω_end.getLocal? x = some s ∧ l = ⟨mkName x⟩) →
    FinalSymDropGlue ty ptrLoan v_init Ω_end →
    sc.dropRoot? = some cfg →
    sc.env.hκ.toInstCtx = ac.κ →
    CharonStateInterp sc γt γf fr_end Ω_end env_end ⊢@{IProp GF}
      LUpd1 ac.κ γt γf E F
        (iprop(∃ (ret_local_ptr : ThinPointer (BasicProvenance Unit))
            (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
            (rest_slots : List (LocalName × ThinPointer (BasicProvenance Unit))),
          ⌜List.Perm fr_end.locals.entries ((ac.mfn.ret, ret_local_ptr) :: rest_slots) ∧
            ret_local_ptr.provenance = some (ret_id, ()) ∧
            ac.mfn.locals.get ac.mfn.ret = some MiniRust.unitTy ∧
            MiniRust.unitTy.layout? T = some (.Sized ret_sz ret_al) ∧
            MiniRust.unitTy.Wf T pc.env.prog⌝ ∗
          stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
          live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1)
            unitValue MiniRust.unitTy ∗
          listSep (live_local_slot_res T pc.env ac.mfn) rest_slots ∗
          cfg.H_ty.deinitPlace cfg.p_target))

/-- Entry initialization contract packaging `live_frame_ret_pts`, `live_frame_args_pts`,
    `H.ownHiPlace γt p a v`, `PlaceInboundsFor H p`, and `sc.sglob.inv` into `AstEntryFrame` +
    `LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask (CharonStateInterp sc ci.γt ci.γf fr₀ Ω₀ init.env₀)`. -/
def DropGlueEntryInterpHyp
    {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (ty : SymTy) (ptrLoan : LLBC.Loan) (v_init : SymVal) (Ω₀ : SymState)
    (H : HiTyRel T GF Eff pc) (mk : PointerMetaKind) (p : MrPlace) (a : H.HiTy) : Type 2 :=
  Σ (init : DropGlueEntryInit sc ty ptrLoan v_init Ω₀ H mk p a),
    PLift (∀ (ci : AstCallerInfo T ac)
      (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × _root_.MiniRust.Ty)) (v_llbc : LLBCVal)
      (fr₀ : StackFrame (BasicMem T)),
      args = [(.Ptr p.ptr, .Ptr (.Raw mk))] →
      ac.sb.argCount = 1 →
      arg_ptrs.length = ac.sb.argCount →
      ac.mfn.locals.get ⟨mkName 1⟩ = some (.Ptr (.Raw mk)) →
      PlaceMetaOkFor mk p →
      p.aligned = true →
      p.ptr.thin_pointer.addr ≠ 0 →
      fr₀.func = ac.mfn →
      List.Perm fr₀.locals.entries ((ac.mfn.ret, ret_ptr) :: ac.mfn.args.zip arg_ptrs) →
      LLBC.IrisExt.specMapSorted fr₀.locals →
      sc.env.hκ.toInstCtx = ac.κ →
      sc.sglob.inv -∗
      AstEntryFrame ac ci ∅ -∗
      live_frame_ret_pts T pc.env fr₀ ret_ptr MiniRust.unitTy -∗
      live_frame_args_pts T pc.env fr₀ ac.mfn.args arg_ptrs args -∗
      H.ownHiPlace ci.γt p a v_llbc -∗
      PlaceInboundsFor H p -∗
      |==> ∃ Ω_rt : RtLocMap GhostSlotVal,
        AstEntryFrame ac ci Ω_rt ∗
        LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask (CharonStateInterp sc ci.γt ci.γf fr₀ Ω₀ init.env₀))

/-! ### 3.2 Concrete `mkDropGlueEntryInterp` Builder (`DropGlueEntryInterpHyp`) -/

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem dg_bigSepL_of_mem {α : Type _} {xs : List α} {Φ : α → IProp GF}
    (h : ∀ x ∈ xs, ⊢@{IProp GF} Φ x) : ⊢@{IProp GF} ([∗list] x ∈ xs, Φ x) := by
  induction xs with
  | nil => iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons x xs ih =>
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl []
    · iapply (h x (.head _))
    · iapply (ih fun y hy => h y (.tail _ hy))

/-- Concrete builder discharging `DropGlueEntryInterpHyp` against Phase-2 `CharonStateInterpBody`
    (`OwnStateLedgerCore_p2_stage.lean`) from any sized `DropGlueEntryInit` + `InitSymDropGlue`. -/
def mkDropGlueEntryInterp
    {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (ty : SymTy) (ptrLoan : LLBC.Loan) (v_init : SymVal) (Ω₀ : SymState)
    (H : HiTyRel T GF Eff pc) (mk : PointerMetaKind) (p : MrPlace) (a : H.HiTy)
    (_hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (_hmk : mk = .None)
    (init : DropGlueEntryInit sc ty ptrLoan v_init Ω₀ H mk p a)
    (hinit : InitSymDropGlue ty ptrLoan v_init Ω₀)
    (hmfn_ret : ac.mfn.locals.get ac.mfn.ret = some MiniRust.unitTy) :
    DropGlueEntryInterpHyp sc ac ty ptrLoan v_init Ω₀ H mk p a :=
  ⟨init, ⟨fun ci ret_ptr arg_ptrs args v_llbc fr₀
      hargs hac_cnt hap_len harg1_fty hmeta hal_p haddr_p hfr0_func hperm0 hsort0 hsc_κ => by
  subst hargs
  obtain ⟨pty₀, rty₀, hpty0, hres0, hrty0, _⟩ := init.hlocalPty0
  obtain ⟨_, _, _, hpf_ret, _, _, _, _, hpf_args, _⟩ := astFunLowered_extract ac.hlower ac.hsb
  have hmfn_ret_nm : ac.mfn.ret = ⟨mkName 0⟩ := by rw [ac.hinst.ret_eq, hpf_ret]
  have hmfn_args_nm : ac.mfn.args = [⟨mkName 1⟩] := by
    rw [ac.hinst.args_eq, hpf_args, hac_cnt]; rfl
  have hap1 : arg_ptrs.length = 1 := hap_len.trans hac_cnt
  rcases arg_ptrs with _ | ⟨arg_ptr, _ | _⟩ <;> simp at hap1
  rw [hmfn_args_nm]
  unfold live_frame_ret_pts live_frame_args_pts live_frame_arg_pts
  dsimp only [List.zip, List.zipWith, listSep]
  iintro #Hsglob Hef0 ⟨%ret_id, %ret_sz, %ret_al, %⟨hget0, hprov0, hpos0, hal0, hlay0, hinb0⟩, Htok0, Hun0⟩ ⟨Harg1, _⟩ Hhi #Hinb_p
  icases Harg1 with ⟨%arg_id, %arg_sz, %arg_al, %callee_ty,
    %⟨hget1, hfty1, hcompat1, hprov1, hpos1, hal1, hlay1_cal, hinb1⟩, Htok1, Hpts1⟩
  have hlay1_ptr : (Ty.Ptr (.Raw mk)).layout? T = some (.Sized arg_sz arg_al) :=
    (checkAbiCompatibility_layout T (.Ptr (.Raw mk)) callee_ty hcompat1).1.trans hlay1_cal
  icases stackSlotTok_live_place_pts_uninit_pts_ne pc.env hprov0 hlay0 hprov1 hlay1_ptr
    $$ [Htok0 Hun0] [Htok1 Hpts1] with ⟨⟨Htok0, Hun0⟩, ⟨Htok1, Hpts1⟩, %hne_ids⟩
  · iframe Htok0 Hun0
  · iframe Htok1 Hpts1
  icases stackSlotTok_extract_info ret_id .Stack ret_ptr.addr ret_sz ret_al $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  icases stackSlotTok_extract_info arg_id .Stack arg_ptr.addr arg_sz arg_al $$ Htok1 with ⟨Htok1, #Hinfo1⟩
  have hres0_ac : ac.κ.resolvePoly? pty₀ false 64 = .ok rty₀ := hsc_κ ▸ hres0
  have hlay0_ac : rty₀.ty.layout? T = some (.Sized ret_sz ret_al) := hrty0.symm ▸ hlay0
  obtain ⟨_, hgp0⟩ := getPolyTy?_of_resolvePoly? ac.κ hres0_ac
  have hplace0_eq : stackPlace ret_id ret_ptr.addr = { ptr := ret_ptr.widen none, aligned := true } := by
    rcases ret_ptr with ⟨ba, pr⟩; simp only [stackPlace, ThinPointer.widen] at hprov0 ⊢; rw [hprov0]
  have hres1_ac : ac.κ.resolvePoly? init.cfg.rawPtrPty false 64 = .ok init.cfg.rawPtrRty :=
    hsc_κ ▸ init.cfg.hres_ptr
  have hraw_ty_mk : init.cfg.rawPtrRty.ty = .Ptr (.Raw mk) := by
    rw [init.cfg.hraw_ty, init.hcfg_mk]
  have hlay1_ac : init.cfg.rawPtrRty.ty.layout? T = some (.Sized arg_sz arg_al) :=
    hraw_ty_mk.symm ▸ hlay1_ptr
  have hplace1_eq : stackPlace arg_id arg_ptr.addr = { ptr := arg_ptr.widen none, aligned := true } := by
    rcases arg_ptr with ⟨ba, pr⟩; simp only [stackPlace, ThinPointer.widen] at hprov1 ⊢; rw [hprov1]
  ihave Hun0' : ownValPlace ac.κ ci.γt (stackPlace ret_id ret_ptr.addr) pty₀ .bot $$ [Hun0]
  · rw [ownValPlace_bot ac.κ hres0_ac hgp0 ci.γt (stackPlace ret_id ret_ptr.addr), hrty0, hplace0_eq]
    iexact Hun0
  ihave Hval1 : ownValPlace ac.κ ci.γt (stackPlace arg_id arg_ptr.addr) init.cfg.rawPtrPty (.rawPtr p.ptr) $$ [Hpts1]
  · rw [← hsc_κ]
    iapply (init.hraw_own ci.γt (stackPlace arg_id arg_ptr.addr))
    rw [hplace1_eq]; iexact Hpts1
  imod (astEntry_insert_stack_slot ac ci ∅ (astEntry_get?_empty (.alloc ret_id))
      hres0_ac hlay0_ac (v := .bot)) $$ Hef0 Htok0 Hun0' with ⟨Hef1, Hown0⟩
  have hnone1 : Iris.Std.get? (Iris.Std.insert (∅ : RtLocMap GhostSlotVal) (.alloc ret_id) ⟨pty₀, .bot⟩)
      (.alloc arg_id) = none :=
    (astEntry_get?_insert_ne ∅ (fun h => hne_ids (RtLoc.alloc.inj h))).trans (astEntry_get?_empty _)
  imod (astEntry_insert_stack_slot ac ci _ hnone1 hres1_ac hlay1_ac
      (v := .rawPtr p.ptr)) $$ Hef1 Htok1 Hval1 with ⟨Hef2, Hown1⟩
  imodintro
  iexists _
  isplitl [Hef2]; · iexact Hef2
  iapply (LUpd_fupd ac.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
  iintro
  imod (alloc_fresh_phys_root_loan sc.sglob [] p ⊤) with ⟨%ℓ_phys, %⟨_, hnotStat⟩, #Haddr⟩
  imodintro
  let L₀ : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ptrLoan then ℓ_phys else ℓ
  let S₀ : ShrLoanPin T GF Eff pc := ShrLoanPin.empty
  let F_loc₀ : LocalId → BorShrFracMap := fun _ => BorShrFracMap.empty
  let llbcLoc₀ : LocalId → LLBCVal := fun x => if x == 1 then .rawPtr p.ptr else .bot
  let slotRes₀ : SlotResMap sc.ctx GF := fun _ _ _ => iprop(emp)
  let ectx₀ : EdgeResCtx sc.ctx GF := {}
  let loanTy?₀ : LLBC.Loan → Option _root_.MiniRust.Ty :=
    fun ℓ => if ℓ == ℓ_phys then some H.semInterp.resolvedTy.ty else none
  have hwf₀ : StateWF krate sc.opaqueAdts sc.ext Ω₀ := by
    rw [init.hext]
    exact StateWF.of_initSymDropGlue hinit init.hanons init.hstat init.habs init.hdeadRest
      init.hvalWF init.hnoLB init.huniqSym
  have hinj₀ : ExtRootLoanMapInj sc.ext Ω₀ sc.sglob L₀ :=
    dropGlue_extRootLoanMapInj sc init hinit ℓ_phys hnotStat
  have hno_symB : ∀ σ, ¬ Ω₀.containsSymB σ := fun σ hc => by
    rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, _⟩
    · by_cases h0 : x = 0
      · rw [h0, hinit.retBot] at hx; cases hx; simp [SymVal.containsSymB] at hv
      · by_cases h1 : x = 1
        · rw [h1, hinit.argPtrInit] at hx; cases hx
          simp only [SymVal.containsSymB] at hv
          rw [dg_symVal_containsSymB_false_of_wf_noBorrows init.hvalWF init.hnoLB.2 σ] at hv
          cases hv
        · obtain ⟨τ, hτ⟩ := init.hdeadRest x h0 h1 _ hx; cases hτ
    · simp only [SymState.getAnon?, init.hanons, Std.ExtTreeMap.getElem?_empty] at hu; cases hu
    · rw [init.habs] at hA; cases hA
  have hpin₀ : AllShrRefLoansPinned Ω₀ init.Γ_symB₀ S₀ L₀ ([] : List SymVal) [] := by
    refine ⟨fun x v hx ℓ hlr => ?_, fun u v hu => ?_, fun A hA => ?_, fun σ e hc => ?_, fun _ hm => by cases hm⟩
    · exfalso
      by_cases h0 : x = 0
      · rw [h0, hinit.retBot] at hx; cases hx; rcases hlr with h | h <;> simp [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] at h
      · by_cases h1 : x = 1
        · rw [h1, hinit.argPtrInit] at hx; cases hx
          rcases hlr with h | h
          · simp only [SymVal.containsLoanShr] at h
            rw [dg_symVal_containsLoanShr_false_of_hasLoans init.hnoLB.1 ℓ] at h; cases h
          · simp only [SymVal.containsBorrowShrRes] at h
            rw [dg_symVal_containsBorrowShrRes_false_of_hasBorrows init.hnoLB.2 ℓ] at h; cases h
        · obtain ⟨τ, hτ⟩ := init.hdeadRest x h0 h1 _ hx; cases hτ
    · simp only [SymState.getAnon?, init.hanons, Std.ExtTreeMap.getElem?_empty] at hu; cases hu
    · rw [init.habs] at hA; cases hA
    · exfalso; rcases hc with hc | hc; exact hno_symB σ hc; cases hc
  have huns₀ : UnsizeReadyInv sc.ctx slotRes₀ L₀ (fun _ => none) Ω₀ := by
    have hno_mut : ∀ ℓ ty', ¬ hasLoanMutAt Ω₀ ℓ ty' := fun ℓ ty' hm => by
      rcases hm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, _⟩
      · by_cases h0 : x = 0
        · rw [h0, hinit.retBot] at hx; cases hx; cases hv
        · by_cases h1 : x = 1
          · rw [h1, hinit.argPtrInit] at hx; cases hx; cases hv with
            | borrowMut hm' => exact dg_symVal_hasLoanMutAt_false_of_hasLoans init.hnoLB.1 hm'
          · obtain ⟨τ, hτ⟩ := init.hdeadRest x h0 h1 _ hx; cases hτ
      · simp only [SymState.getAnon?, init.hanons, Std.ExtTreeMap.getElem?_empty] at hu; cases hu
      · rw [init.habs] at hA; cases hA
    exact ⟨fun _ _ _ _ ⟨_, _, _, _, hm, _⟩ => absurd hm (hno_mut _ _),
      fun _ _ _ hm => absurd hm (hno_mut _ _),
      fun _ _ _ _ hm => absurd hm (hno_mut _ _),
      fun _ _ _ _ _ _ hm => absurd hm (hno_mut _ _)⟩
  have hsb₀ : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω₀ init.Γ₀ init.Γ_symB₀ init.env₀.vals init.env₀ :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun σ _ hc => absurd hc (hno_symB σ)⟩
  have hwire₀ : CharonWireCoherent Ω₀ init.env₀.innerOrigin ectx₀ :=
    ⟨(fun _ hA => by rw [init.habs] at hA; cases hA),
     (fun _ hA => by rw [init.habs] at hA; cases hA),
     (fun _ hA => by rw [init.habs] at hA; cases hA),
     (fun _ hA => by rw [init.habs] at hA; cases hA),
     (fun _ hA => by rw [init.habs] at hA; cases hA),
     (fun _ hA => by rw [init.habs] at hA; cases hA),
     (fun _ hA => by rw [init.habs] at hA; cases hA)⟩
  have hall_bdp₀ : Ω₀.allBoxDerefPtrPlaces = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr; intro bp hmem
    simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap] at hmem
    rcases hmem with ⟨⟨x, sl⟩, hx, hbp⟩ | ⟨⟨u, v⟩, hu, _⟩
    · have hgetx := (Ω₀.getLocal?_eq_some_iff_mem_toList x sl).mpr hx
      by_cases h0 : x = 0
      · rw [h0, hinit.retBot] at hgetx; injection hgetx with hs; subst hs; simp [boxDerefPtrPlacesInVal] at hbp
      · by_cases h1 : x = 1
        · rw [h1, hinit.argPtrInit] at hgetx; injection hgetx with hs; subst hs
          simp [boxDerefPtrPlacesInVal, init.hnoBoxDeref] at hbp
        · obtain ⟨τ, hτ⟩ := init.hdeadRest x h0 h1 _ hgetx; subst hτ; cases hbp
    · have hu' := (Ω₀.getAnon?_eq_some_iff_mem_toList u v).mpr hu
      simp [SymState.getAnon?, init.hanons] at hu'
  have hno_hosted : ∀ ℓ_r, ¬ SymHoleHostedLoanShr Ω₀ ℓ_r := fun ℓ_r ⟨h, snap, hr⟩ => by
    cases h with
    | localHole x C =>
      simp only [SymHole.read?] at hr
      cases hx : Ω₀.getLocal? x <;> rw [hx] at hr <;> try cases hr
      rename_i sl; cases sl with | dead _ => cases hr | live v_r =>
      by_cases h0 : x = 0
      · rw [h0, hinit.retBot] at hx; cases hx; cases C <;> simp [SymValCtx.extract?] at hr
      · by_cases h1 : x = 1
        · rw [h1, hinit.argPtrInit] at hx; cases hx; dsimp only at hr
          cases C with
          | hole => simp [SymValCtx.extract?] at hr
          | borrowMut _ C' =>
            have hsub : v_init.hasLoans = true := by
              rw [(SymVal.borrowMut.inj (SymValCtx.extract?_eq_some_iff.mp hr)).2]
              exact dg_symValCtx_plug_hasLoans_true C' (by simp [SymVal.hasLoans])
            rw [init.hnoLB.1] at hsub; cases hsub
          | _ => simp [SymValCtx.extract?] at hr
        · obtain ⟨τ, hτ⟩ := init.hdeadRest x h0 h1 _ hx; cases hτ
    | anonHole u C => simp only [SymHole.read?, SymState.getAnon?, init.hanons, Std.ExtTreeMap.getElem?_empty] at hr; cases hr
  let ledger₀ : LocalShrLoanLedger T GF Eff pc sc.env L₀ init.Γ₀ init.Γ_symB₀ S₀ ci.γt
      Ω₀ F_loc₀ (fun _ => BorShrFracMap.empty) (fun _ => []) [] :=
    { entries := [], nodupRoot := .nil, covers := fun ℓ h => absurd h (hno_hosted ℓ) }
  let absLedger₀ : AbsShrLoanLedger T GF Eff pc sc.env L₀ init.Γ_symB₀ S₀ ci.γt
      Ω₀ F_loc₀ (fun _ => BorShrFracMap.empty) (fun _ => []) (fun _ => []) []
      (CallShrWandsBag.empty S₀ L₀ ci.γt).cancelledFracSym :=
    { entries := [], nodupRoot := .nil, covers := fun _ ⟨A, hA, _⟩ => by rw [init.habs] at hA; cases hA }
  let statRes₀ : StaticShrLoanReserve T GF Eff pc sc.sglob S₀ L₀ ci.γt (Ω₀.crateStaticView sc.sglobSig) :=
    { entries := [], nodupLoans := .nil
      staticL := fun _ hx => by cases hx
      inView := fun _ hx => by cases hx
      covers := fun ℓ ty h => by
        rw [crateStaticView_getStaticLoan?] at h
        split at h <;> simp [SymState.getStaticLoan?, init.hstat] at h }
  let dynStatRes₀ : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig
      S₀ L₀ ci.γt init.env₀.vals Ω₀ :=
    { entries := [], nodupLoans := .nil
      covers := fun _ _ h _ => by simp [SymState.getStaticLoan?, init.hstat] at h
      statUniq := init.hstatUniq }
  let wit₀ : CharonStateWit sc ci.γt Ω₀ init.env₀ :=
    { L := L₀, Γ := init.Γ₀, Γ_symB := init.Γ_symB₀, vals_symB := init.env₀.vals, S := S₀
      anonTy? := fun _ => none, F_loc := F_loc₀, F_anon := fun _ => BorShrFracMap.empty
      F_abs := fun _ => [], complSyms := [], llbcLoc := llbcLoc₀, llbcAnon := fun _ => .bot
      slotRes := slotRes₀, U := fun _ => none, ectx := ectx₀, edges := []
      loanTy? := loanTy?₀, ledger := ledger₀, absLedger := absLedger₀
      statRes := statRes₀, dynStatRes := dynStatRes₀ }
  have hproj₀ : ProjSlotTyCoherent Ω₀ := fun σ r τ₁ τ₂ h1 _ => by
    exfalso
    rcases h1 with ⟨A, hA, _⟩ | ⟨hb, _⟩
    · rw [init.habs] at hA; cases hA
    · rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, _⟩ | ⟨A, hA, _⟩
      · by_cases h0 : x = 0
        · rw [h0, hinit.retBot] at hx; cases hx; cases hv
        · by_cases h1 : x = 1
          · rw [h1, hinit.argPtrInit] at hx; cases hx; cases hv with
            | borrowMut hv' => exact dg_symVal_containsSymBTy_false_of_wf_noBorrows init.hvalWF init.hnoLB.2 hv'
          · obtain ⟨τ, hτ⟩ := init.hdeadRest x h0 h1 _ hx; cases hτ
      · simp only [SymState.getAnon?, init.hanons, Std.ExtTreeMap.getElem?_empty] at hu; cases hu
      · rw [init.habs] at hA; cases hA
  have hdag₀ : ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs L₀ init.Γ₀ init.Γ_symB₀ S₀ ci.γt
        slotRes₀ (fun _ => none) ectx₀ [] (fun _ => []) Ω₀ init.env₀ := by
    unfold InterpAbsDag
    isplitr
    · ipureintro
      refine ⟨⟨by simp [init.habs], EdgeResScoped.empty,
          (fun _ hA => by rw [init.habs] at hA; cases hA),
          (fun _ hA => by rw [init.habs] at hA; cases hA),
          by simp [init.habs], by simp [init.habs],
          (fun _ hA => by rw [init.habs] at hA; cases hA),
          fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
        (fun _ h => by cases h), init.hEnv, hproj₀,
        (fun _ hA => by rw [init.habs] at hA; cases hA),
        SlotResEraseCoherent_emp sc.ctx L₀ (fun _ => none) (· ∈ Ω₀.allLoans),
        fun _ _ => congrFun init.hbacks _, (fun ℓ h => by rw [init.hio, init.hused]; exact h),
        (fun _ hA => by rw [init.habs] at hA; cases hA),
        (fun _ hA => by rw [init.habs] at hA; cases hA)⟩
    · rw [init.habs]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  have hperm_locs0 : Ω₀.locals.toList.Perm
      ((1, .live (.borrowMut ptrLoan v_init)) :: (0, .live (.bot .unit)) ::
        ((Ω₀.locals.erase 1).erase 0).toList) := by
    have hp1 := dg_extTreeMap_erase_cons_perm Ω₀.locals hinit.argPtrInit
    have hget_er0 : (Ω₀.locals.erase 1)[0]? = some (.live (.bot .unit)) := by
      have h0 := hinit.retBot; simp only [SymState.getLocal?] at h0
      rw [Std.ExtTreeMap.getElem?_erase]; simp [h0]
    exact hp1.trans ((dg_extTreeMap_erase_cons_perm (Ω₀.locals.erase 1) hget_er0).cons _)
  have hfr0_dead_none : ∀ x τ_d, x ≠ 0 → x ≠ 1 → Ω₀.getLocal? x = some (.dead τ_d) →
      fr₀.locals.get ⟨mkName x⟩ = none := by
    intro x τ_d hx0 hx1 hgx
    apply LLBC.IrisExt.specMap_get_none_of_not_mem
    intro ptr hm
    have hmem_z := hperm0.subset hm
    rcases List.mem_cons.mp hmem_z with h0 | h1
    · have hk := (Prod.mk.inj h0).1; rw [hmfn_ret_nm] at hk
      have heq := mkName_inj (init.hlocalLt x τ_d hgx) (by decide) (LocalName.mk.inj hk)
      exact hx0 heq
    · rw [hmfn_args_nm, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at h1
      have hk := (Prod.mk.inj h1).1
      have heq := mkName_inj (init.hlocalLt x τ_d hgx) (by decide) (LocalName.mk.inj hk)
      exact hx1 heq
  have hlocal_dead_all : ⊢@{IProp GF}
      [∗list] q ∈ ((Ω₀.locals.erase 1).erase 0).toList,
        OwnLocalSlot sc.env L₀ init.Γ₀ init.Γ_symB₀ S₀ ci.γt ci.γf fr₀
          sc.localTy? sc.localPty? sc.argCount F_loc₀ sc.dropRoot? llbcLoc₀ q.1 q.2 := by
    refine dg_bigSepL_of_mem fun ⟨x, sl⟩ hm => ?_
    have hg := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm
    rw [Std.ExtTreeMap.getElem?_erase] at hg
    by_cases h0 : x = 0
    · subst h0; simp at hg
    · have hc0 : ¬ (compare (0 : LocalId) x = .eq) := fun h => h0 (Std.LawfulEqCmp.eq_of_compare h).symm
      simp only [hc0, ↓reduceIte, Std.ExtTreeMap.getElem?_erase] at hg
      by_cases h1 : x = 1
      · subst h1; simp at hg
      · have hc1 : ¬ (compare (1 : LocalId) x = .eq) := fun h => h1 (Std.LawfulEqCmp.eq_of_compare h).symm
        simp only [hc1, ↓reduceIte] at hg
        obtain ⟨τ_d, rfl⟩ := init.hdeadRest x h0 h1 sl hg
        obtain ⟨τ_x, pty_x, hty_x, hpty_x⟩ := init.hlocalDead x τ_d h0 h1 hg
        have hns : Bool.or (x == 0) (decide (x ≤ sc.argCount)) = false := by
          rw [init.hargGt1]; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
          refine ⟨h0, fun hle => ?_⟩
          cases x with
          | zero => exact h0 rfl
          | succ n => cases n with
            | zero => exact h1 rfl
            | succ _ => exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hle)
        rw [OwnLocalSlot_dead_unalloc_eq sc.env L₀ init.Γ₀ init.Γ_symB₀ S₀ ci.γt ci.γf fr₀
          F_loc₀ llbcLoc₀ (Or.inl h1) hty_x hpty_x hns τ_d]
        ipureintro; exact ⟨by simp [llbcLoc₀, h1], hfr0_dead_none x τ_d h0 h1 hg⟩
  ihave #Hloc0 : localPlace T fr₀ 0 ret_id ret_ptr.addr rty₀.ty ret_sz ret_al $$ []
  · unfold localPlace
    have hfty0_eq : fr₀.func.locals.get ⟨mkName 0⟩ = some rty₀.ty := by
      rw [hfr0_func, ← hmfn_ret_nm, hrty0]; exact hmfn_ret
    have hptr0_eq : fr₀.locals.get ⟨mkName 0⟩ = some { addr := ret_ptr.addr, provenance := some (ret_id, ()) } := by
      have h0' : fr₀.locals.get ⟨mkName 0⟩ = some ret_ptr := by rwa [hfr0_func, hmfn_ret_nm] at hget0
      rcases ret_ptr with ⟨ba, pr⟩; simp only at hprov0 ⊢; rw [hprov0] at h0'; exact h0'
    isplitr; · ipureintro; exact ⟨hfty0_eq, hptr0_eq⟩
    iexact Hinfo0
  ihave #Hloc1 : localPlace T fr₀ 1 arg_id arg_ptr.addr init.cfg.rawPtrRty.ty arg_sz arg_al $$ []
  · unfold localPlace
    have hfty1_eq : fr₀.func.locals.get ⟨mkName 1⟩ = some init.cfg.rawPtrRty.ty := by
      rw [hfr0_func, hraw_ty_mk]; exact harg1_fty
    have hptr1_eq : fr₀.locals.get ⟨mkName 1⟩ = some { addr := arg_ptr.addr, provenance := some (arg_id, ()) } := by
      rcases arg_ptr with ⟨ba, pr⟩; simp only at hprov1 ⊢; rw [hprov1] at hget1; exact hget1
    isplitr; · ipureintro; exact ⟨hfty1_eq, hptr1_eq⟩
    iexact Hinfo1
  irevert Hhi; unfold HiTyRel.ownHiPlace; iintro ⟨HownRel, HsemPlace⟩
  ihave Hfrac1 : OwnValLoanFrac sc.env L₀ init.Γ₀ init.Γ_symB₀ S₀ ci.γt (F_loc₀ 1) v_init init.cfg.innerSymTy v_llbc $$ [HownRel]
  · rw [init.hcfg_ty]; iapply (init.hvalFrac S₀ L₀ ci.γt (F_loc₀ 1) v_llbc); iexact HownRel
  ihave HsemPlace' : init.cfg.H_ty.semInterp.ownPlace ci.γt init.cfg.p_target v_llbc $$ [HsemPlace]
  · rw [init.hcfg_H, init.hcfg_p]; iexact HsemPlace
  ihave #Haddr_cfg : (L₀ init.cfg.ptrLoan ↦addr init.cfg.p_target) $$ []
  · rw [init.hcfg_loan, init.hcfg_p]; simp only [L₀, beq_self_eq_true, ↓reduceIte]; iexact Haddr
  have hslot_eq : LocalSlot.live (.borrowMut ptrLoan v_init) = .live (.borrowMut init.cfg.ptrLoan v_init) := by
    rw [init.hcfg_loan]
  ihave Hloc1_slot : OwnLocalSlot sc.env L₀ init.Γ₀ init.Γ_symB₀ S₀ ci.γt ci.γf fr₀
      sc.localTy? sc.localPty? sc.argCount F_loc₀ sc.dropRoot? llbcLoc₀
      1 (.live (.borrowMut ptrLoan v_init)) $$ [Hown1 HsemPlace' Hfrac1]
  · rw [init.hdropRoot, OwnLocalSlot_dropRoot_eq]
    isplitr; · ipureintro; rw [init.hcfg_p]; simp [llbcLoc₀]
    rw [hslot_eq]
    iapply (DropGlueRootSlot_of_init sc.env L₀ init.Γ₀ init.Γ_symB₀ S₀ ci.γt ci.γf fr₀
      (F_loc₀ 1) init.cfg v_init (id₁ := arg_id) (ba₁ := arg_ptr.addr) (sz₁ := arg_sz) (al₁ := arg_al)
      hlay1_ac hpos1 hal1 hinb1) $$ [] [Hown1] [] [HsemPlace'] [Hfrac1]
    · iexact Hloc1
    · rw [init.hcfg_p]; iexact Hown1
    · iexact Haddr_cfg
    · iexact HsemPlace'
    · iexact Hfrac1
  ihave Hloc0_slot : OwnLocalSlot sc.env L₀ init.Γ₀ init.Γ_symB₀ S₀ ci.γt ci.γf fr₀
      sc.localTy? sc.localPty? sc.argCount F_loc₀ sc.dropRoot? llbcLoc₀
      0 (.live (.bot .unit)) $$ [Hown0]
  · rw [OwnLocalSlot_live_eq sc.env L₀ init.Γ₀ init.Γ_symB₀ S₀ ci.γt ci.γf fr₀
      sc.argCount F_loc₀ llbcLoc₀ (Or.inl (by decide)) init.hlocalTy0 hpty0 (.bot .unit)]
    iexists ret_id, ret_ptr.addr, ret_sz, ret_al, rty₀
    isplitr; · ipureintro; exact ⟨hres0, hrty0.symm ▸ hlay0, hpos0, hal0, hinb0⟩
    isplitr; · iexact Hloc0
    simp only [llbcLoc₀, (by decide : (0 == 1) = false), Bool.false_eq_true, ↓reduceIte]
    isplitl [Hown0]; · iexact Hown0
    iapply OwnValLoanFrac_bot_zero_res; itrivial
  iapply (CharonStateInterp_intro wit₀)
  unfold CharonStateInterpBody
  isplitr; · ipureintro; exact hwf₀
  isplitr; · ipureintro; exact init.hcoh S₀ L₀ (fun eg heg => by simp [L₀, (init.hptr_notStat eg heg).symm])
  isplitr; · ipureintro; exact hinj₀
  isplitr; · ipureintro; exact ⟨hwire₀, hpin₀, huns₀, hsb₀, (fun _ hm => by cases hm),
      ⟨(fun _ hm => by cases hm), (fun _ hs => by cases hs)⟩,
      ⟨(fun _ hm => by cases hm), (fun _ hs => by cases hs)⟩,
      CallShrWandsBag.symBFreeCoherent_empty init.Γ_symB₀,
      CallShrWandsBag.fAbsFreeCoherent_empty Ω₀ (fun _ => [])
        (fun A hA => by rw [init.habs] at hA; cases hA) (fun _ _ _ hf => by cases hf), trivial⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc1_slot Hloc0_slot]
  · unfold OwnLocalSlots
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm_locs0).2
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    isplitl [Hloc1_slot]; · iexact Hloc1_slot
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    isplitl [Hloc0_slot]; · iexact Hloc0_slot
    iapply hlocal_dead_all
  isplitl []; · unfold OwnAnonSlots; rw [init.hanons, cntExtTreeMap_empty_toList]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · unfold OwnAnonPolyVals; rw [init.hanons, cntExtTreeMap_empty_toList]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · unfold AnonMutPayloads; rw [init.hanons, cntExtTreeMap_empty_toList]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitr; · iapply (BoxDerefPtrCoherence_of_nil sc.env fr₀ sc.localPty? llbcLoc₀ (fun _ => .bot) hall_bdp₀)
  isplitl []; · iapply hdag₀
  isplitl []; · iapply (InterpAbsShrDagEager_empty sc.env L₀ init.Γ₀ init.Γ_symB₀ S₀ ci.γt (fun _ => []) init.habs)
  isplitl []; · iapply (CallShrWandsBag.empty_inv S₀ L₀ ci.γt).mpr; itrivial
  isplitl []; · dsimp only [wit₀, ledger₀, LocalShrLoanLedger.inv]; iapply (dg_bigSepL_of_mem fun _ h => by cases h)
  isplitl []; · dsimp only [wit₀, absLedger₀, AbsShrLoanLedger.inv]; iapply (dg_bigSepL_of_mem fun _ h => by cases h)
  isplitl []; · dsimp only [wit₀, statRes₀, StaticShrLoanReserve.inv]; iapply (dg_bigSepL_of_mem fun _ h => by cases h)
  isplitl []; · dsimp only [wit₀, dynStatRes₀, DynStaticShrLoanReserve.inv]; iapply (dg_bigSepL_of_mem fun _ h => by cases h)
  isplitl []; · iapply (ComplSymsTokBag_nil sc.env.krate L₀ init.Γ_symB₀ S₀ ci.γt).mpr; itrivial
  isplitr
  · iapply (LoanPlaceBounds.insert_hi ℓ_phys H p hal_p) $$ [] Haddr Hinb_p
    iapply LoanPlaceBounds.empty
  iapply (CharonExtRetInv_nil (ctx := sc.ctx) (CallShrWandsBag.empty S₀ L₀ ci.γt).relays).mpr; itrivial⟩⟩

/-! ### 3.3 Concrete `mkDropGlueExitTeardown` Builder (`DropGlueExitTeardownHyp`) -/

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem dg_ownValLoanFrac_hasNoLoans_of_clean {krate : Crate}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (v_sym : SymVal) (τ : SymTy) (F : BorShrFracMap) (v_llbc : LLBCVal),
      v_sym.hasLoans = false → v_sym.hasMutOrResBorrows = false →
      v_sym.dagHasSymB = false → ValWF krate false v_sym true →
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
        ⌜v_llbc.hasNoLoans = true⌝ := by
  have hlist : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy) (vs : List LLBCVal) (F₀ : BorShrFracMap),
      (∀ g ∈ gs, g.hasLoans = false ∧ g.hasMutOrResBorrows = false ∧ g.dagHasSymB = false ∧ ValWF krate false g true) →
      (∀ g ∈ gs, ∀ τ₀ F₁ v₀, g.hasLoans = false → g.hasMutOrResBorrows = false → g.dagHasSymB = false → ValWF krate false g true →
        ownValLoanFracCore env L Γ Γ_symB S γt true F₁ g τ₀ v₀ ⊢@{IProp GF} ⌜v₀.hasNoLoans = true⌝) →
      ownValLoanFracListCore env L Γ Γ_symB S γt true F₀ k gs τs vs ⊢@{IProp GF} ⌜vs.all LLBCVal.hasNoLoans = true⌝ := by
    intro k gs; induction gs generalizing k with
    | nil => intro τs vs F₀ _ _; cases τs <;> cases vs <;> rw [ownValLoanFracListCore.eq_def] <;>
        first | (iintro _; ipureintro; rfl) | (iintro %hf; exact False.elim hf)
    | cons g gs ihg => intro τs vs F₀ hg hi; cases τs with
      | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
      | cons t ts => cases vs with
        | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
        | cons v vs =>
          rw [ownValLoanFracListCore.eq_def]; iintro ⟨Hh, Htl⟩
          have hg0 := hg g (.head _)
          icases (hi g (.head _) t (F₀.atIdx k) v hg0.1 hg0.2.1 hg0.2.2.1 hg0.2.2.2) $$ Hh with %h1
          icases (ihg (k + 1) ts vs F₀ (fun z hz => hg z (.tail _ hz)) (fun z hz => hi z (.tail _ hz))) $$ Htl with %h2
          ipureintro; simp [h1, h2]
  have hcore : ∀ (v_sym : SymVal) (τ : SymTy) (F : BorShrFracMap) (v_llbc : LLBCVal),
      v_sym.hasLoans = false → v_sym.hasMutOrResBorrows = false →
      v_sym.dagHasSymB = false → ValWF krate false v_sym true →
      ownValLoanFracCore env L Γ Γ_symB S γt true F v_sym τ v_llbc ⊢@{IProp GF}
        ⌜v_llbc.hasNoLoans = true⌝ := by
    intro v_sym; induction v_sym using SymVal.ind with
    | bot _ =>
      intro τ F v_llbc _ _ _ _; rw [ownValLoanFracCore.eq_def]; iintro %h; subst h; ipureintro; rfl
    | loanMut _ _ => intro _ _ _ hl; simp [SymVal.hasLoans] at hl
    | loanShr _ _ _ => intro _ _ _ hl; simp [SymVal.hasLoans] at hl
    | borrowMut _ _ _ => intro _ _ _ _ hm; simp [SymVal.hasMutOrResBorrows] at hm
    | borrowRes _ _ => intro _ _ _ _ hm; simp [SymVal.hasMutOrResBorrows] at hm
    | symB _ _ => intro _ _ _ _ _ hd; simp [SymVal.dagHasSymB] at hd
    | ignored _ => intro _ _ _ _ _ _ hwf; simp at hwf
    | sym σ _ =>
      intro τ F v_llbc _ _ _ _
      rw [ownValLoanFracCore.eq_def]; dsimp only
      cases env.resolve? τ with
      | none => iintro %hf; exact False.elim hf
      | some H_τ =>
        iintro ⟨%a, _, Hrel⟩
        iapply H_τ.ownRel_hasNoLoans γt a v_llbc; iexact Hrel
    | bool b =>
      intro τ F v_llbc _ _ _ _
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.bool b) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ih => rw [ownValLoanFracCore.eq_def]; exact ih
        | scalar s => cases s with
          | Bool => rw [ownValLoanFracCore.eq_def]; iintro %h; subst h; ipureintro; rfl
          | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | int it n =>
      intro τ F v_llbc _ _ _ _
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.int it n) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ih => rw [ownValLoanFracCore.eq_def]; exact ih
        | scalar s => cases s with
          | Integer _ => rw [ownValLoanFracCore.eq_def]; iintro %⟨_, h⟩; subst h; ipureintro; rfl
          | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | char c =>
      intro τ F v_llbc _ _ _ _
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.char c) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ih => rw [ownValLoanFracCore.eq_def]; exact ih
        | scalar s => cases s with
          | Char => rw [ownValLoanFracCore.eq_def]; iintro %h; subst h; ipureintro; rfl
          | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | fnDef fp =>
      intro τ F v_llbc _ _ _ _
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.fnDef fp) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ih => rw [ownValLoanFracCore.eq_def]; exact ih
        | fnDef _ _ => rw [ownValLoanFracCore.eq_def]; iintro %h; subst h; ipureintro; rfl
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | boxDerefPtr bp it =>
      intro τ F v_llbc _ _ _ _
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.boxDerefPtr bp it) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ih => rw [ownValLoanFracCore.eq_def]; exact ih
        | rawPtr _ _ => rw [ownValLoanFracCore.eq_def]; iintro ⟨%_, %⟨h, _⟩⟩; subst h; ipureintro; rfl
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | borrowShr ℓ tb =>
      intro τ F v_llbc _ _ _ _
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.borrowShr ℓ tb) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ih => rw [ownValLoanFracCore.eq_def]; exact ih
        | ref _ innerTy k =>
          cases k with
          | Mut => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
          | Shared =>
            rw [ownValLoanFracCore.eq_def]; dsimp only
            cases hS : S.get? (L ℓ) with
            | none => dsimp only; iintro %hf; exact False.elim hf
            | some e =>
              cases huns : isUnsizedTarget env innerTy
              · simp only [Bool.false_eq_true, ↓reduceIte]
                iintro ⟨%_, %⟨h, _⟩, _⟩; subst h; ipureintro; rfl
              · simp only [↓reduceIte]
                iintro ⟨%_, %_, %⟨h, _⟩, _⟩; subst h; ipureintro; rfl
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | borrowFake tb =>
      intro τ F v_llbc _ _ _ _
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.borrowFake tb) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ih => rw [ownValLoanFracCore.eq_def]; exact ih
        | ref _ _ _ => rw [ownValLoanFracCore.eq_def]; iintro ⟨%_, %_, %h, _⟩; subst h; ipureintro; rfl
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | box inner ih =>
      intro τ F v_llbc hl hm hd hwf
      simp only [SymVal.hasLoans] at hl; simp only [SymVal.hasMutOrResBorrows] at hm
      simp only [SymVal.dagHasSymB] at hd; rw [ValWF.box_iff] at hwf
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.box inner) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ihp => rw [ownValLoanFracCore.eq_def]; exact ihp
        | box innerTy =>
          rw [ownValLoanFracCore.eq_def]; cases v_llbc with
          | box _ inner_v => exact (ih innerTy F.atInner inner_v hl hm hd hwf).trans (by iintro %hn; ipureintro; exact hn)
          | _ => iintro %hf; exact False.elim hf
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | tuple fs ih =>
      intro τ F v_llbc hl hm hd hwf
      have hl' : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
        simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hl; exact hl ⟨f, hf⟩
      have hm' : ∀ f ∈ fs, f.hasMutOrResBorrows = false := fun f hf => by
        simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hm; exact hm ⟨f, hf⟩
      have hd' : ∀ f ∈ fs, f.dagHasSymB = false := fun f hf => by
        simp only [SymVal.dagHasSymB, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hd; exact hd ⟨f, hf⟩
      have hwf' := (ValWF.tuple_iff _).mp hwf
      have hsub : ∀ f ∈ fs, f.hasLoans = false ∧ f.hasMutOrResBorrows = false ∧ f.dagHasSymB = false ∧ ValWF krate false f true :=
        fun f hf => ⟨hl' f hf, hm' f hf, hd' f hf, hwf' f hf⟩
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.tuple fs) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ihp => rw [ownValLoanFracCore.eq_def]; exact ihp
        | tuple τs =>
          rw [ownValLoanFracCore.eq_def]; cases v_llbc with
          | tuple vs =>
            dsimp only; split
            · exact (hlist 0 fs τs vs F hsub ih).trans (by iintro %ha; ipureintro; simpa using ha)
            · iintro %hf; exact False.elim hf
          | _ => iintro %hf; exact False.elim hf
        | adt id rs ts cs trs =>
          rw [ownValLoanFracCore.eq_def]; cases v_llbc with
          | tuple vs =>
            dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs with
            | none => iintro %hf; exact False.elim hf
            | some fTys =>
              dsimp only; split
              · exact (hlist 0 fs fTys vs F hsub ih).trans (by iintro %ha; ipureintro; simpa using ha)
              · iintro %hf; exact False.elim hf
          | _ => iintro %hf; exact False.elim hf
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | variant tyId vid disc fs ih =>
      intro τ F v_llbc hl hm hd hwf
      have hl' : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
        simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hl; exact hl ⟨f, hf⟩
      have hm' : ∀ f ∈ fs, f.hasMutOrResBorrows = false := fun f hf => by
        simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hm; exact hm ⟨f, hf⟩
      have hd' : ∀ f ∈ fs, f.dagHasSymB = false := fun f hf => by
        simp only [SymVal.dagHasSymB, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hd; exact hd ⟨f, hf⟩
      have hwf' := ((ValWF.variant_iff _ _ _ _).mp hwf).2
      have hsub : ∀ f ∈ fs, f.hasLoans = false ∧ f.hasMutOrResBorrows = false ∧ f.dagHasSymB = false ∧ ValWF krate false f true :=
        fun f hf => ⟨hl' f hf, hm' f hf, hd' f hf, hwf' f hf⟩
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.variant tyId vid disc fs) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ihp => rw [ownValLoanFracCore.eq_def]; exact ihp
        | adt tyId' rs ts cs trs =>
          rw [ownValLoanFracCore.eq_def]; cases v_llbc with
          | variant d' vs =>
            dsimp only; split
            · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
              | none => iintro %hf; exact False.elim hf
              | some vTys =>
                dsimp only; split
                · exact (hlist 0 fs vTys vs F hsub ih).trans (by iintro %ha; ipureintro; simpa using ha)
                · iintro %hf; exact False.elim hf
            · iintro %hf; exact False.elim hf
          | _ => iintro %hf; exact False.elim hf
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | array elemTy es ih =>
      intro τ F v_llbc hl hm hd hwf
      have hl' : ∀ f ∈ es, f.hasLoans = false := fun f hf => by
        simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hl; exact hl ⟨f, hf⟩
      have hm' : ∀ f ∈ es, f.hasMutOrResBorrows = false := fun f hf => by
        simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hm; exact hm ⟨f, hf⟩
      have hd' : ∀ f ∈ es, f.dagHasSymB = false := fun f hf => by
        simp only [SymVal.dagHasSymB, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hd; exact hd ⟨f, hf⟩
      have hwf' := (ValWF.array_iff _ _).mp hwf
      have hsub : ∀ f ∈ es, f.hasLoans = false ∧ f.hasMutOrResBorrows = false ∧ f.dagHasSymB = false ∧ ValWF krate false f true :=
        fun f hf => ⟨hl' f hf, hm' f hf, hd' f hf, hwf' f hf⟩
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.array elemTy es) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ihp => rw [ownValLoanFracCore.eq_def]; exact ihp
        | array elemTy' _ =>
          rw [ownValLoanFracCore.eq_def]; cases v_llbc with
          | array vs =>
            dsimp only; split
            · exact (hlist 0 es _ vs F hsub ih).trans (by iintro %ha; ipureintro; simpa using ha)
            · iintro %hf; exact False.elim hf
          | _ => iintro %hf; exact False.elim hf
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | slice elemTy es ih =>
      intro τ F v_llbc hl hm hd hwf
      have hl' : ∀ f ∈ es, f.hasLoans = false := fun f hf => by
        simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hl; exact hl ⟨f, hf⟩
      have hm' : ∀ f ∈ es, f.hasMutOrResBorrows = false := fun f hf => by
        simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hm; exact hm ⟨f, hf⟩
      have hd' : ∀ f ∈ es, f.dagHasSymB = false := fun f hf => by
        simp only [SymVal.dagHasSymB, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hd; exact hd ⟨f, hf⟩
      have hwf' := (ValWF.slice_iff _ _).mp hwf
      have hsub : ∀ f ∈ es, f.hasLoans = false ∧ f.hasMutOrResBorrows = false ∧ f.dagHasSymB = false ∧ ValWF krate false f true :=
        fun f hf => ⟨hl' f hf, hm' f hf, hd' f hf, hwf' f hf⟩
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.slice elemTy es) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ihp => rw [ownValLoanFracCore.eq_def]; exact ihp
        | slice elemTy' =>
          rw [ownValLoanFracCore.eq_def]; cases v_llbc with
          | slice vs =>
            dsimp only; split
            · exact (hlist 0 es _ vs F hsub ih).trans (by iintro %ha; ipureintro; simpa using ha)
            · iintro %hf; exact False.elim hf
          | _ => iintro %hf; exact False.elim hf
        | array elemTy' _ =>
          rw [ownValLoanFracCore.eq_def]; cases v_llbc with
          | array vs =>
            dsimp only; split
            · exact (hlist 0 es _ vs F hsub ih).trans (by iintro %ha; ipureintro; simpa using ha)
            · iintro %hf; exact False.elim hf
          | _ => iintro %hf; exact False.elim hf
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
  intro v_sym τ F v_llbc hl hm hd hwf
  unfold OwnValLoanFrac
  exact hcore v_sym τ F v_llbc hl hm hd hwf

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem dg_ownValLoanFrac_retUnit_eq {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {F0 : BorShrFracMap}
    {v_ret : SymVal} {v_llbc : LLBCVal}
    (hshape : v_ret = .tuple [] ∨ ∃ σ, v_ret = .sym σ (.tuple [])) :
    OwnValLoanFrac env L Γ Γ_symB S γt F0 v_ret .unit v_llbc ⊢@{IProp GF} ⌜v_llbc = .unit⌝ := by
  rcases hshape with rfl | ⟨σ, rfl⟩
  · exact (OwnValLoanFrac_unit_ownRel env L Γ Γ_symB S γt F0 v_llbc).trans
      (by rw [unitHiTyRel_ownRel])
  · refine (OwnValLoanFrac_sym_of_resolve_iff env L Γ Γ_symB S γt F0 σ (.tuple []) .unit v_llbc
      (resolveSymHiTyRel?_unit env)).mp.trans ?_
    iintro ⟨%a, _, Hrel⟩
    have hrel_eq : (unitHiTyRel (GF := GF) (Eff := Eff) pc).ownRel γt a v_llbc = iprop(⌜v_llbc = .unit⌝) := rfl
    irevert Hrel; rw [hrel_eq]; iintro %hv; ipureintro; exact hv

private theorem dg_erase1_erase0_mem_iff {Ω : SymState} {x : LocalId} {s : LocalSlot} :
    (x, s) ∈ ((Ω.locals.erase 1).erase 0).toList ↔ x ≠ 0 ∧ x ≠ 1 ∧ Ω.getLocal? x = some s := by
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro h
    by_cases h0 : x = 0
    · subst h0; simp at h
    · have hc0 : ¬ (compare (0 : LocalId) x = .eq) := fun hc => h0 (Std.LawfulEqCmp.eq_of_compare hc).symm
      simp only [hc0, ↓reduceIte, Std.ExtTreeMap.getElem?_erase] at h
      by_cases h1 : x = 1
      · subst h1; simp at h
      · have hc1 : ¬ (compare (1 : LocalId) x = .eq) := fun hc => h1 (Std.LawfulEqCmp.eq_of_compare hc).symm
        simp only [hc1, ↓reduceIte] at h
        exact ⟨h0, h1, h⟩
  · rintro ⟨h0, h1, hx⟩
    have hc0 : ¬ (compare (0 : LocalId) x = .eq) := fun hc => h0 (Std.LawfulEqCmp.eq_of_compare hc).symm
    have hc1 : ¬ (compare (1 : LocalId) x = .eq) := fun hc => h1 (Std.LawfulEqCmp.eq_of_compare hc).symm
    simp only [hc0, ↓reduceIte, Std.ExtTreeMap.getElem?_erase, hc1]
    exact hx

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem dg_tear_other_locals {krate : Crate} {fd : FunDecl}
    (hFuel : BundleFuelStable T pc.bundle)
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr_end : StackFrame (BasicMem T)) (Ω_end : SymState) {env_end : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω_end env_end)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω_end)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hclean : ∀ x s, x ≠ 0 → x ≠ 1 → Ω_end.getLocal? x = some s →
      match s with
      | .dead _ => True
      | .live v => v.hasLoans = false ∧ v.dagHasSymB = false ∧ v.hasMutOrResBorrows = false) :
    ∀ (xs : List (LocalId × LocalSlot)),
      (∀ p ∈ xs, p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ Ω_end.getLocal? p.1 = some p.2) →
      LLBCFrame sc.env.hκ.toInstCtx γt γf -∗
      ([∗list] p ∈ xs,
        OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr_end
          sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc p.1 p.2) ==∗
        LLBCFrame sc.env.hκ.toInstCtx γt γf ∗
        listSep (live_local_slot_res T pc.env fr_end.func) (xs.filterMap fun p =>
          match fr_end.locals.get ⟨mkName p.1⟩ with | some ptr => some (⟨mkName p.1⟩, ptr) | none => none)
  | [], _ => by
    iintro Hfr _; imodintro; isplitl [Hfr]
    · iexact Hfr
    · dsimp only [List.filterMap, listSep]; itrivial
  | (x, sl) :: ps, hps => by
    have ⟨hne0, hne1, hgetx⟩ := hps (x, sl) (.head _)
    iintro Hfr Hlist
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨Hx, Hps⟩
    have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨h1, _⟩ => hne1 h1
    cases htyx : sc.localTy? x with
    | none =>
      have hHx_eq : OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr_end
          sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc x sl = iprop(⌜False⌝) := by
        simp [OwnLocalSlot, ite_eq_right hneg, htyx]
      irevert Hx; rw [hHx_eq]; iintro %hf; exact False.elim hf
    | some τ_x =>
      cases hptyx : sc.localPty? x with
      | none =>
        have hHx_eq : OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr_end
            sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc x sl = iprop(⌜False⌝) := by
          simp [OwnLocalSlot, ite_eq_right hneg, htyx, hptyx]
        irevert Hx; rw [hHx_eq]; iintro %hf; exact False.elim hf
      | some pty =>
        cases sl with
        | live v_sym =>
          have hHx_eq := OwnLocalSlot_live_eq (dropRoot? := sc.dropRoot?) sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr_end
            sc.argCount wit.F_loc wit.llbcLoc (Or.inl hne1) htyx hptyx v_sym
          irevert Hx; rw [hHx_eq]
          iintro ⟨%id, %ba, %sz, %al, %rty, %⟨hres, hlay, _, _, _⟩, Hloc, Hown, Hfrac⟩
          irevert Hloc; unfold localPlace; iintro ⟨%⟨hfty, hloc_ptr⟩, #Hi0⟩
          have hwf_v : ValWF krate false v_sym true := hwf.partialWF.localsWF x (.live v_sym) hgetx
          have hcl := hclean x (.live v_sym) hne0 hne1 hgetx
          icases dg_ownValLoanFrac_hasNoLoans_of_clean sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
            v_sym τ_x (wit.F_loc x) (wit.llbcLoc x) hcl.1 hcl.2.2 hcl.2.1 hwf_v $$ Hfrac with %hnoLoans
          imod (LLBCFrame.take_stack_slot sc.env.hκ.toInstCtx γt γf id pty (wit.llbcLoc x)) $$ Hown Hfr with
            ⟨Hfr1, %ba1, %sz1, %al1, %rty1, %⟨hres1, _⟩, Htok1, Hval⟩
          icases stackSlotTok_extract_info id .Stack ba1 sz1 al1 $$ Htok1 with ⟨Htok1, #Hi1⟩
          ihave %heq := alloc_info_agree (T := T) id .Stack .Stack ba1 ba sz1 sz al1 al $$ Hi1 Hi0
          obtain ⟨_, rfl, rfl, rfl⟩ := heq
          have hrty_eq : rty1 = rty := Except.ok.inj (hres1.symm.trans hres); subst rty1
          ihave Hun := deinit_ownValPlace hFuel sc.env.hκ.toInstCtx hDeinit hres γt
            (stackPlace id ba1) (wit.llbcLoc x) hnoLoans $$ Hval
          ihave Hslot := ast_local_slot_res_of_uninit pc.env fr_end.func ⟨mkName x⟩
            { addr := ba1, provenance := some (id, ()) } id sz1 al1 rty.ty hfty hlay rfl $$ [Htok1 Hun]
          · isplitl [Htok1]
            · iexact Htok1
            · have hst_eq : ({ ptr := ThinPointer.widen { addr := ba1, provenance := some (id, ()) } none, aligned := true } : MrPlace) =
                  stackPlace id ba1 := rfl
              rw [hst_eq]; iexact Hun
          imod (dg_tear_other_locals hFuel sc γt γf fr_end Ω_end wit hwf hDeinit hclean ps
              (fun q hq => hps q (.tail _ hq))) $$ Hfr1 Hps with ⟨Hfr2, Hrest_sep⟩
          imodintro; isplitl [Hfr2]; · iexact Hfr2
          dsimp only [List.filterMap_cons]
          rw [hloc_ptr]
          dsimp only [listSep]; iframe Hslot Hrest_sep
        | dead τ_d =>
          cases hskip : Bool.or (x == 0) (decide (x ≤ sc.argCount)) with
          | true =>
            have hHx_eq := OwnLocalSlot_dead_prealloc_eq (dropRoot? := sc.dropRoot?) sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr_end
              wit.F_loc wit.llbcLoc (Or.inl hne1) htyx hptyx hskip τ_d
            irevert Hx; rw [hHx_eq]
            iintro ⟨%_, %id, %ba, %sz, %al, %rty, %⟨hres, hlay, _, _, _⟩, Hloc, Hown⟩
            irevert Hloc; unfold localPlace; iintro ⟨%⟨hfty, hloc_ptr⟩, #Hi0⟩
            imod (LLBCFrame.take_stack_slot sc.env.hκ.toInstCtx γt γf id pty .bot) $$ Hown Hfr with
              ⟨Hfr1, %ba1, %sz1, %al1, %rty1, %⟨hres1, _⟩, Htok1, Hval⟩
            icases stackSlotTok_extract_info id .Stack ba1 sz1 al1 $$ Htok1 with ⟨Htok1, #Hi1⟩
            ihave %heq := alloc_info_agree (T := T) id .Stack .Stack ba1 ba sz1 sz al1 al $$ Hi1 Hi0
            obtain ⟨_, rfl, rfl, rfl⟩ := heq
            have hrty_eq : rty1 = rty := Except.ok.inj (hres1.symm.trans hres); subst rty1
            ihave Hun := deinit_ownValPlace hFuel sc.env.hκ.toInstCtx hDeinit hres γt
              (stackPlace id ba1) .bot rfl $$ Hval
            ihave Hslot := ast_local_slot_res_of_uninit pc.env fr_end.func ⟨mkName x⟩
              { addr := ba1, provenance := some (id, ()) } id sz1 al1 rty.ty hfty hlay rfl $$ [Htok1 Hun]
            · isplitl [Htok1]
              · iexact Htok1
              · have hst_eq : ({ ptr := ThinPointer.widen { addr := ba1, provenance := some (id, ()) } none, aligned := true } : MrPlace) =
                    stackPlace id ba1 := rfl
                rw [hst_eq]; iexact Hun
            imod (dg_tear_other_locals hFuel sc γt γf fr_end Ω_end wit hwf hDeinit hclean ps
                (fun q hq => hps q (.tail _ hq))) $$ Hfr1 Hps with ⟨Hfr2, Hrest_sep⟩
            imodintro; isplitl [Hfr2]; · iexact Hfr2
            dsimp only [List.filterMap_cons]
            rw [hloc_ptr]
            dsimp only [listSep]; iframe Hslot Hrest_sep
          | false =>
            have hHx_eq := OwnLocalSlot_dead_unalloc_eq (argCount := sc.argCount) (dropRoot? := sc.dropRoot?)
              sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr_end wit.F_loc wit.llbcLoc (Or.inl hne1) htyx hptyx hskip τ_d
            irevert Hx; rw [hHx_eq]
            iintro %⟨_, hnone⟩
            imod (dg_tear_other_locals hFuel sc γt γf fr_end Ω_end wit hwf hDeinit hclean ps
                (fun q hq => hps q (.tail _ hq))) $$ Hfr Hps with ⟨Hfr2, Hrest_sep⟩
            imodintro; isplitl [Hfr2]; · iexact Hfr2
            simp only [List.filterMap_cons, hnone]; iexact Hrest_sep

/-- Concrete exit teardown theorem for `<Ty as Destruct>::drop_glue(*mut Ty)` (`M65`):
    extracts `cfg.H_ty.deinitPlace cfg.p_target` via `CharonStateInterpBody_dropGlueRoot_extract_final`,
    tears down local `0` (`ret_ptr`) to `live_place_pts ... unitValue unitTy`, deinitializes
    local `1` (`*mut Ty`) and all other live/pre-allocated slots via `LLBCFrame.take_stack_slot`
    and `deinit_ownValPlace` (`dg_ownValLoanFrac_hasNoLoans_of_clean`), and yields the exact
    postcondition of `DropGlueExitTeardownHyp`. -/
theorem mkDropGlueExitTeardown
    {krate : Crate} {fd : FunDecl}
    (hFuel : BundleFuelStable T pc.bundle)
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (ty : SymTy) (ptrLoan : LLBC.Loan) (v_init : SymVal) (Ω_end : SymState)
    (cfg : DropGlueRootSlotCfg sc.env)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hext : sc.ext = { mutLoans := [ptrLoan] })
    (hlocalTy0 : sc.localTy? 0 = some .unit)
    (hlocalPty0 : ∃ pty₀ rty₀, sc.localPty? 0 = some pty₀ ∧
      sc.env.hκ.toInstCtx.resolvePoly? pty₀ false 64 = .ok rty₀ ∧
      rty₀.ty = MiniRust.unitTy ∧
      PolyTyMatchesSem sc.env.hκ.toInstCtx pty₀ (unitHiTyRel (GF := GF) (Eff := Eff) pc).semInterp)
    (hmfn_ret : ac.mfn.locals.get ac.mfn.ret = some MiniRust.unitTy)
    (γt : LLBCThreadId) (γf : GName) (E F : CoPset)
    (fr_end : StackFrame (BasicMem T)) (env_end : SymExecEnv sc.ctx)
    (hfr_func : fr_end.func = ac.mfn)
    (hfr_sort : LLBC.IrisExt.specMapSorted fr_end.locals)
    (hloc_lt : ∀ x s, Ω_end.getLocal? x = some s → x < UInt32.size)
    (hfr_dom : ∀ l ptr, fr_end.locals.get l = some ptr →
      ∃ x s, Ω_end.getLocal? x = some s ∧ l = ⟨mkName x⟩)
    (hfin : FinalSymDropGlue ty ptrLoan v_init Ω_end)
    (hcfg : sc.dropRoot? = some cfg)
    (hκ : sc.env.hκ.toInstCtx = ac.κ) :
    CharonStateInterp sc γt γf fr_end Ω_end env_end ⊢@{IProp GF}
      LUpd1 ac.κ γt γf E F
        (iprop(∃ (ret_local_ptr : ThinPointer (BasicProvenance Unit))
            (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
            (rest_slots : List (LocalName × ThinPointer (BasicProvenance Unit))),
          ⌜List.Perm fr_end.locals.entries ((ac.mfn.ret, ret_local_ptr) :: rest_slots) ∧
            ret_local_ptr.provenance = some (ret_id, ()) ∧
            ac.mfn.locals.get ac.mfn.ret = some MiniRust.unitTy ∧
            MiniRust.unitTy.layout? T = some (.Sized ret_sz ret_al) ∧
            MiniRust.unitTy.Wf T pc.env.prog⌝ ∗
          stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
          live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1)
            unitValue MiniRust.unitTy ∗
          listSep (live_local_slot_res T pc.env ac.mfn) rest_slots ∗
          cfg.H_ty.deinitPlace cfg.p_target)) := by
  obtain ⟨pty₀, rty₀, hpty0, hres0, hrty0, hcoh_unit⟩ := hlocalPty0
  obtain ⟨_, _, _, hpf_ret, _⟩ := astFunLowered_extract ac.hlower ac.hsb
  have hmfn_ret_nm : ac.mfn.ret = ⟨mkName 0⟩ := by rw [ac.hinst.ret_eq, hpf_ret]
  refine CharonStateInterp_elim fun wit => ?_
  refine (CharonStateInterpBody_dropGlueRoot_extract_final sc γt γf fr_end Ω_end env_end wit
    cfg hcfg hfin.targetBot).trans ?_
  iintro ⟨⟨%id₁, %ba₁, %sz₁, %al₁, %rty₁, %⟨_, _, hres₁, hlay₁, _⟩, Hloc₁, Hown₁, _, Hdeinit, Hrem_locs⟩, Hrest⟩
  irevert Hrest; unfold CharonStateRestExceptLocals; iintro ⟨%hwf, _⟩
  have hwf' : StateWF krate sc.opaqueAdts { mutLoans := [ptrLoan] } Ω_end := hext ▸ hwf
  have facts := StateWF.finalSymDropGlue hwf' hfin
  obtain ⟨v_ret, hget0, _, hret_shape, _⟩ := facts.retUnit
  have hget_er0 : (Ω_end.locals.erase 1)[0]? = some (.live v_ret) := by
    simp only [SymState.getLocal?] at hget0
    rw [Std.ExtTreeMap.getElem?_erase]; simp [hget0]
  have hperm_rem : (Ω_end.locals.erase 1).toList.Perm
      ((0, .live v_ret) :: ((Ω_end.locals.erase 1).erase 0).toList) :=
    dg_extTreeMap_erase_cons_perm (Ω_end.locals.erase 1) hget_er0
  ihave Hrem_locs' : ([∗list] p ∈ (Ω_end.locals.erase 1).toList,
      OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr_end
        sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc p.1 p.2) $$ [Hrem_locs]
  · rw [hcfg]; iexact Hrem_locs
  ihave Hcons := (BigSepL.bigSepL_perm (PROP := IProp GF) hperm_rem).1 $$ Hrem_locs'
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hcons with ⟨H0, Hother⟩
  have hH0_eq := OwnLocalSlot_live_eq (dropRoot? := sc.dropRoot?) sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr_end
    sc.argCount wit.F_loc wit.llbcLoc (Or.inl (by decide)) hlocalTy0 hpty0 v_ret
  irevert H0; rw [hH0_eq]
  iintro ⟨%ret_id, %ret_ba, %ret_sz, %ret_al, %ret_rty, %⟨hres0', hlay0', _, _, _⟩, Hloc₀, Hown₀, Hfrac₀⟩
  icases dg_ownValLoanFrac_retUnit_eq hret_shape $$ Hfrac₀ with %hllbc0
  have hrty0_eq : ret_rty = rty₀ := Except.ok.inj (hres0'.symm.trans hres0); subst ret_rty
  have hlay0_unit : MiniRust.unitTy.layout? T = some (.Sized ret_sz ret_al) := hrty0 ▸ hlay0'
  have hszal0 : ret_sz = Size.ZERO ∧ ret_al = Align.ONE := by
    rw [dg_unitTy_layout? T] at hlay0_unit; exact LayoutStrategy.Sized.inj (Option.some.inj hlay0_unit.symm)
  rcases hszal0 with ⟨rfl, rfl⟩
  irevert Hloc₀; unfold localPlace; iintro ⟨%⟨_, hptr0⟩, #Hinfo0⟩
  irevert Hloc₁; iintro ⟨%⟨hfty₁, hptr₁⟩, #Hinfo1⟩
  let ret_local_ptr : ThinPointer (BasicProvenance Unit) := { addr := ret_ba, provenance := some (ret_id, ()) }
  let ptr₁ : ThinPointer (BasicProvenance Unit) := { addr := ba₁, provenance := some (id₁, ()) }
  rw [← hκ]
  unfold LUpd1 LUpd
  iintro Hframe Hpool
  imod (LLBCFrame.take_stack_slot sc.env.hκ.toInstCtx γt γf ret_id pty₀ (wit.llbcLoc 0)) $$ Hown₀ Hframe with
    ⟨Hframe1, %ba0', %sz0', %al0', %rty0', %⟨hres0'', _⟩, Htok0, Hval0⟩
  icases stackSlotTok_extract_info ret_id .Stack ba0' sz0' al0' $$ Htok0 with ⟨Htok0, #Hi0'⟩
  ihave %heq0 := alloc_info_agree (T := T) ret_id .Stack .Stack ret_ba ba0' Size.ZERO sz0' Align.ONE al0' $$ Hinfo0 Hi0'
  obtain ⟨_, rfl, rfl, rfl⟩ := heq0
  have hrty0'' : rty0' = rty₀ := Except.ok.inj (hres0''.symm.trans hres0); subst rty0'
  ihave Hval0' : ownValPlace sc.env.hκ.toInstCtx γt (stackPlace ret_id ret_ba) pty₀ .unit $$ [Hval0]
  · rw [← hllbc0]; iexact Hval0
  ihave Hsem0 := (hcoh_unit γt (stackPlace ret_id ret_ba) .unit).1 $$ Hval0'
  ihave Hhi0 : (unitHiTyRel (GF := GF) (Eff := Eff) pc).ownHiPlace γt (stackPlace ret_id ret_ba) () .unit $$ [Hsem0]
  · unfold HiTyRel.ownHiPlace; isplitr
    · rw [unitHiTyRel_ownRel]; ipureintro; rfl
    · iexact Hsem0
  icases ((unitHiTyRel (GF := GF) (Eff := Eff) pc).hi_load_val_hiPlace γt (stackPlace ret_id ret_ba) () .unit rfl)
    $$ Hhi0 with ⟨%mv0, Hpts0, _, HhiOwn0⟩
  icases (unitHiTyRel_hiOwnVal_iff pc γt () mv0).1 $$ HhiOwn0 with %hmv0
  subst hmv0
  have hplace0_eq : ({ ptr := ret_local_ptr.widen none, aligned := true } : MrPlace) = stackPlace ret_id ret_ba := rfl
  ihave Hpts0' : live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) unitValue MiniRust.unitTy $$ [Hpts0]
  · have hty_u : (unitHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.resolvedTy.ty = MiniRust.unitTy := rfl
    have hval_u : (Value.Tuple [] : MrValue) = unitValue := rfl
    rw [hplace0_eq, ← hty_u, ← hval_u]; iexact Hpts0
  imod (LLBCFrame.take_stack_slot sc.env.hκ.toInstCtx γt γf id₁ cfg.rawPtrPty (.rawPtr cfg.p_target.ptr))
      $$ Hown₁ Hframe1 with ⟨Hframe2, %ba1', %sz1', %al1', %rty1', %⟨hres1', _⟩, Htok1', Hval1⟩
  icases stackSlotTok_extract_info id₁ .Stack ba1' sz1' al1' $$ Htok1' with ⟨Htok1', #Hi1'⟩
  ihave %heq1 := alloc_info_agree (T := T) id₁ .Stack .Stack ba₁ ba1' sz₁ sz1' al₁ al1' $$ Hinfo1 Hi1'
  obtain ⟨_, rfl, rfl, rfl⟩ := heq1
  have hrty1' : rty1' = rty₁ := Except.ok.inj (hres1'.symm.trans hres₁); subst rty1'
  ihave Hun1 := deinit_ownValPlace hFuel sc.env.hκ.toInstCtx hDeinit hres₁ γt
    (stackPlace id₁ ba₁) (.rawPtr cfg.p_target.ptr) rfl $$ Hval1
  ihave Hres₁ := ast_local_slot_res_of_uninit pc.env fr_end.func ⟨mkName 1⟩ ptr₁ id₁ sz₁ al₁ rty₁.ty
    hfty₁ hlay₁ rfl $$ [Htok1' Hun1]
  · isplitl [Htok1']
    · iexact Htok1'
    · have hst1_eq : ({ ptr := ptr₁.widen none, aligned := true } : MrPlace) = stackPlace id₁ ba₁ := rfl
      rw [hst1_eq]; iexact Hun1
  have hclean' : ∀ x s, x ≠ 0 → x ≠ 1 → Ω_end.getLocal? x = some s →
      match s with
      | .dead _ => True
      | .live v => v.hasLoans = false ∧ v.dagHasSymB = false ∧ v.hasMutOrResBorrows = false :=
    fun x s h0 h1 hx => by
      have hc := facts.otherLocalsClean x s h0 h1 hx
      cases s with | dead _ => trivial | live v => exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
  imod (dg_tear_other_locals hFuel sc γt γf fr_end Ω_end wit hwf hDeinit hclean'
      ((Ω_end.locals.erase 1).erase 0).toList (fun ⟨x, s⟩ hm => dg_erase1_erase0_mem_iff.mp hm))
      $$ Hframe2 Hother with ⟨Hframe3, Hother_res⟩
  imodintro
  iframe Hframe3 Hpool
  let other_slots : List (LocalName × ThinPointer (BasicProvenance Unit)) :=
    ((Ω_end.locals.erase 1).erase 0).toList.filterMap fun p =>
      match fr_end.locals.get ⟨mkName p.1⟩ with | some ptr => some (⟨mkName p.1⟩, ptr) | none => none
  let rest_slots := (⟨mkName 1⟩, ptr₁) :: other_slots
  have hperm_end : List.Perm fr_end.locals.entries ((ac.mfn.ret, ret_local_ptr) :: rest_slots) := by
    have hnd_fr : fr_end.locals.entries.Nodup :=
      (specMap_nodup_keys_of_sorted hfr_sort).of_map Prod.fst fun _ _ hne h => hne (congrArg Prod.fst h)
    have hnd_other : (other_slots.map Prod.fst).Nodup := by
      have hnd_keys : (((Ω_end.locals.erase 1).erase 0).toList.map Prod.fst).Nodup := by
        have hpw := cntExtTreeMap_toList_pairwise_ne ((Ω_end.locals.erase 1).erase 0)
        generalize ((Ω_end.locals.erase 1).erase 0).toList = ps at hpw
        induction ps with
        | nil => exact .nil
        | cons p ps ih =>
          rw [List.pairwise_cons] at hpw
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hpw.2⟩
          obtain ⟨q, hq, heq⟩ := List.mem_map.mp hm
          exact hpw.1 q hq heq.symm
      have hmem_xs : ∀ p ∈ ((Ω_end.locals.erase 1).erase 0).toList,
          p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ Ω_end.getLocal? p.1 = some p.2 :=
        fun _ hp => dg_erase1_erase0_mem_iff.mp hp
      dsimp only [other_slots]
      generalize ((Ω_end.locals.erase 1).erase 0).toList = xs at hnd_keys hmem_xs
      induction xs with
      | nil => exact List.nodup_nil
      | cons kv xs ih =>
        rcases kv with ⟨xk, sk⟩
        simp only [List.map_cons, List.nodup_cons] at hnd_keys
        have hx_mem := hmem_xs (xk, sk) (.head _)
        have hih := ih hnd_keys.2 (fun q hq => hmem_xs q (.tail _ hq))
        dsimp only [List.filterMap_cons]
        cases hg : fr_end.locals.get ⟨mkName xk⟩ with
        | none => exact hih
        | some ptr =>
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, hih⟩
          rw [List.mem_map] at hm
          rcases hm with ⟨⟨lk, pk⟩, hmem_f, hlk⟩
          simp only [List.mem_filterMap] at hmem_f
          rcases hmem_f with ⟨⟨xk', sk'⟩, hx'_mem, hfm⟩
          split at hfm <;> cases hfm
          have hx'_lt := hloc_lt xk' sk' (hmem_xs (xk', sk') (.tail _ hx'_mem)).2.2
          have hx_lt := hloc_lt xk sk hx_mem.2.2
          have heq_x := mkName_inj hx'_lt hx_lt (LocalName.mk.inj hlk)
          exact hnd_keys.1 (List.mem_map.mpr ⟨(xk', sk'), hx'_mem, heq_x⟩)
    have hnot_in_other : ∀ {n : Nat}, n < UInt32.size →
        (∀ s, (n, s) ∈ ((Ω_end.locals.erase 1).erase 0).toList → False) →
        ⟨mkName n⟩ ∉ other_slots.map Prod.fst := by
      intro n hn hno hm
      rw [List.mem_map] at hm
      rcases hm with ⟨⟨lk, pk⟩, hmem_f, hlk⟩
      simp only [other_slots, List.mem_filterMap] at hmem_f
      rcases hmem_f with ⟨⟨xk, sk⟩, hxk_mem, hfm⟩
      split at hfm <;> cases hfm
      have hxk_m := dg_erase1_erase0_mem_iff.mp hxk_mem
      have hxk_lt := hloc_lt xk sk hxk_m.2.2
      have heq := mkName_inj hxk_lt hn (LocalName.mk.inj hlk)
      subst heq
      exact hno sk hxk_mem
    have h0_not_in_other : ac.mfn.ret ∉ other_slots.map Prod.fst := by
      rw [hmfn_ret_nm]
      exact hnot_in_other (by decide) fun _ hm => (dg_erase1_erase0_mem_iff.mp hm).1 rfl
    have h1_not_in_other : (⟨mkName 1⟩ : LocalName) ∉ other_slots.map Prod.fst :=
      hnot_in_other (by decide) fun _ hm => (dg_erase1_erase0_mem_iff.mp hm).2.1 rfl
    have h0_ne_1 : ac.mfn.ret ≠ ⟨mkName 1⟩ := by
      rw [hmfn_ret_nm]; intro h
      exact (by decide : (0 : Nat) ≠ 1) (mkName_inj (by decide) (by decide) (LocalName.mk.inj h))
    have hnd_all_keys : (((ac.mfn.ret, ret_local_ptr) :: rest_slots).map Prod.fst).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨h1_not_in_other, hnd_other⟩⟩
      simp only [rest_slots, List.map_cons, List.mem_cons]
      rintro (h | h)
      · exact h0_ne_1 h
      · exact h0_not_in_other h
    have hnd_all : ((ac.mfn.ret, ret_local_ptr) :: rest_slots).Nodup :=
      hnd_all_keys.of_map Prod.fst fun _ _ hne h => hne (congrArg Prod.fst h)
    refine cntPerm_of_nodup_iff hnd_fr hnd_all ?_
    intro ⟨l, ptr⟩
    constructor
    · intro hmem
      have hget := LLBC.IrisExt.specMap_get_of_sorted_mem hfr_sort hmem
      obtain ⟨x, s, hx_get, rfl⟩ := hfr_dom l ptr hget
      by_cases h0 : x = 0
      · subst h0
        have hptr_eq : ptr = ret_local_ptr := Option.some.inj (hget.symm.trans hptr0)
        subst hptr_eq; rw [hmfn_ret_nm]; exact .head _
      · by_cases h1 : x = 1
        · subst h1
          have hptr_eq : ptr = ptr₁ := Option.some.inj (hget.symm.trans hptr₁)
          subst hptr_eq; exact .tail _ (.head _)
        · refine .tail _ (.tail _ ?_)
          dsimp only [other_slots]; apply List.mem_filterMap.mpr
          exact ⟨(x, s), dg_erase1_erase0_mem_iff.mpr ⟨h0, h1, hx_get⟩, by simp [hget]⟩
    · intro hmem
      apply LLBC.IrisExt.specMap_entries_mem_of_get_some
      rcases List.mem_cons.mp hmem with h0 | h1
      · injection h0 with hl hp; subst hl hp; rw [hmfn_ret_nm]; exact hptr0
      · rcases List.mem_cons.mp h1 with h1' | hrest
        · injection h1' with hl hp; subst hl hp; exact hptr₁
        · dsimp only [other_slots] at hrest; rw [List.mem_filterMap] at hrest
          rcases hrest with ⟨⟨xk, sk⟩, _, hfm⟩
          cases hg : fr_end.locals.get ⟨mkName xk⟩ <;> simp [hg] at hfm
          rcases hfm with ⟨rfl, rfl⟩
          exact hg
  iexists ret_local_ptr, ret_id, Size.ZERO, Align.ONE, rest_slots
  isplitr
  · ipureintro; exact ⟨hperm_end, rfl, hmfn_ret, dg_unitTy_layout? T, (_root_.LLBC.unitResolvedTy_wf pc).ty_wf⟩
  isplitl [Htok0]; · iexact Htok0
  isplitl [Hpts0']; · iexact Hpts0'
  isplitl [Hres₁ Hother_res]
  · dsimp only [rest_slots, listSep]
    rw [← hfr_func]
    iframe Hres₁ Hother_res
  · iexact Hdeinit

/-- Package `mkDropGlueExitTeardown` directly as `DropGlueExitTeardownHyp` with zero external domain assumptions. -/
theorem mkDropGlueExitTeardownHyp
    {krate : Crate} {fd : FunDecl}
    (hFuel : BundleFuelStable T pc.bundle)
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (ty : SymTy) (ptrLoan : LLBC.Loan) (v_init : SymVal) (Ω_end : SymState)
    (cfg : DropGlueRootSlotCfg sc.env)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hext : sc.ext = { mutLoans := [ptrLoan] })
    (hlocalTy0 : sc.localTy? 0 = some .unit)
    (hlocalPty0 : ∃ pty₀ rty₀, sc.localPty? 0 = some pty₀ ∧
      sc.env.hκ.toInstCtx.resolvePoly? pty₀ false 64 = .ok rty₀ ∧
      rty₀.ty = MiniRust.unitTy ∧
      PolyTyMatchesSem sc.env.hκ.toInstCtx pty₀ (unitHiTyRel (GF := GF) (Eff := Eff) pc).semInterp)
    (hmfn_ret : ac.mfn.locals.get ac.mfn.ret = some MiniRust.unitTy) :
    DropGlueExitTeardownHyp sc ac ty ptrLoan v_init Ω_end cfg :=
  fun _ _ _ _ fr_end env_end hfn hsort hloc_lt hfr_dom hfin hcfg hκ =>
    mkDropGlueExitTeardown hFuel sc ac ty ptrLoan v_init Ω_end cfg hDeinit hext
      hlocalTy0 hlocalPty0 hmfn_ret _ _ _ _ fr_end env_end hfn hsort hloc_lt
      hfr_dom hfin hcfg hκ

/-! ### 3.4 `dropGlue_fn_sound`, `crateDropGlue_fn_sound`, & Concrete Wrappers -/

omit [LLBCBaseGS GF] in
/-- Discharge `AstEntryDerefAll` on the single raw-pointer argument `(.Ptr p.ptr, .Ptr (.Raw mk))`
    of `<Ty as Destruct>::drop_glue(*mut Ty)` using `AstEntryDerefAll_of_noSafePtrs`. -/
theorem dropGlue_entryDerefAll (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (mfn : Function) (argLoc : LocalName) (p : MrPlace) (mk : PointerMetaKind)
    (hargs : mfn.args = [argLoc])
    (hargTy : mfn.locals.get argLoc = some (.Ptr (.Raw mk)))
    (hwf : (Ty.Ptr (.Raw mk)).Wf T pc.env.prog) :
    AstEntryDerefAll pc TermPost tid mfn iprop(True) mfn.args [(.Ptr p.ptr, .Ptr (.Raw mk))] := by
  rw [hargs]
  refine AstEntryDerefAll_of_noSafePtrs (D := iprop(True)) rfl ?_
  intro loc cval cty hmem
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩
  exact ⟨.Ptr (.Raw mk), hargTy, hwf, rfl, by unfold Ty.hasNoSafePtrs; rfl⟩

private theorem dropGlue_it_eq'
    {krate : Crate} {fd : FunDecl} {ty : SymTy} {v_init : SymVal} {Ω₀ : SymState}
    {adtMap : AdtCarrierMap}
    {tyCarriers : Fin fd.generics.numTypes → Type}
    {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    {opaqueAdts opaqueAdts' : List TypeDeclId}
    {stdCtx sc_ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd stdCtx}
    {sglobSig' : StaticGlobalSig Eff krate fd sc_ctx}
    {dropModel : evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap →
      _root_.ITree.ITree (termE ⊕ₑ Eff) Unit}
    {it_body : SymExecEnv stdCtx →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv stdCtx))}
    (hctx : stdCtx = sc_ctx)
    (hsglob : HEq sglobSig' sglobSig)
    (hopq : opaqueAdts' = opaqueAdts)
    (a_l1 : sc_ctx.carrier ty) (env₀ : SymExecEnv sc_ctx)
    (hio : env₀.innerOrigin = id)
    (hused : env₀.usedOrigins = Ω₀.allLoans)
    (hbacks : env₀.backs = fun _ _ => pure (SlotValMap.empty sc_ctx))
    (heval : EvalSymVal krate opaqueAdts' sc_ctx sglobSig' Ω₀ env₀.vals v_init ty a_l1)
    (h_car_eq : stdCtx.carrier ty = evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap 64)
    (h_cast_eq : sc_ctx.carrier ty = evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap 64)
    (hmodel : ∀ (a_self : stdCtx.carrier ty) (env0 : SymExecEnv stdCtx),
      env0.innerOrigin = id →
      env0.usedOrigins = Ω₀.allLoans →
      env0.backs = (fun _ _ => pure (SlotValMap.empty stdCtx)) →
      EvalSymVal krate opaqueAdts stdCtx sglobSig Ω₀ env0.vals v_init ty a_self →
      dropModel (cast h_car_eq a_self) =
        (it_body env0 >>= fun | SymExitVal.ret _ => pure () | _ => Aeneas.ITree.ub "non-return exit in drop_glue")) :
    dropModel (cast h_cast_eq a_l1) =
      ((cast (by rw [hctx]) (it_body (cast (by rw [← hctx]) env₀)) :
          _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc_ctx))) >>= fun
        | SymExitVal.ret _ => pure ()
        | _ => Aeneas.ITree.ub "non-return exit in drop_glue") := by
  subst hctx hsglob hopq
  have hce : h_car_eq = h_cast_eq := Subsingleton.elim _ _
  rw [← hce]
  exact hmodel a_l1 env₀ hio hused hbacks heval

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem dropGlue_symEval_transport {krate : Crate} {fd : FunDecl}
    {opaqueAdts opaqueAdts' : List TypeDeclId}
    {sc_ctx stdCtx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd sc_ctx}
    {sglobStd : StaticGlobalSig Eff krate fd stdCtx}
    {dropOracle callOracle dropOut callOut : _} {argCount argCount' : Nat}
    {Ω₀ Ω_end : SymState} {stmts stmts' : List MiniRust.LLBC.Reg.Statement}
    {it : SymExecEnv stdCtx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv stdCtx))}
    {it_sc : SymExecEnv sc_ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc_ctx))}
    (hsc : sc_ctx = stdCtx)
    (hsglob : HEq sglobSig sglobStd)
    (hopq : opaqueAdts' = opaqueAdts)
    (harg : argCount' = argCount)
    (hstmts : stmts' = stmts)
    (hdrop : dropOut = hsc.symm ▸ dropOracle)
    (hcall : callOut = hsc.symm ▸ callOracle)
    (hit_sc : ∀ env, it_sc env = cast (by rw [hsc]) (it (cast (by rw [hsc]) env)))
    (hev : SymEvalStmtsCharon krate opaqueAdts stdCtx sglobStd dropOracle callOracle argCount Ω₀ stmts
      (SymPost.ofRet Ω_end) it) :
    SymEvalStmtsCharon krate opaqueAdts' sc_ctx sglobSig
      dropOut callOut argCount' Ω₀ stmts' (SymPost.ofRet Ω_end) it_sc := by
  have h : it_sc = fun env => cast (by rw [hsc]) (it (cast (by rw [hsc]) env)) := funext hit_sc
  rw [h, hdrop, hcall]
  subst hsc hsglob hopq harg hstmts
  exact hev

/-- End-to-end Wave-3C soundness theorem for sized `<Ty as Destruct>::drop_glue(*mut Ty)` (`M65`),
    scoped explicitly to sized pointees (`hsized`, `hmk : mk = .None`), using
    `lfn_wp_of_AstFun_entryReg_ctx` and Phase-2 `SymEvalStmtsSoundHyp` (`[P1-FST-1]`, `[P1-DG-2]`). -/
theorem dropGlue_fn_sound
    {krate : Crate} {fd : FunDecl} {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {dropModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap →
      _root_.ITree.ITree (termE ⊕ₑ Eff) Unit}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (bc : BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel
      dropModel opaqueAdts calleeSpecs l1Env)
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (H : HiTyRel T GF Eff pc) (mk : PointerMetaKind) (p : MrPlace) (a : H.HiTy)
    (Ψ : Unit → IProp GF)
    (_hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (_hmk : mk = .None)
    (hac_krate : ac.krate = krate.erase) (hac_fd : ac.fd = fd.erase)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hsc_opaque : sc.opaqueAdts = opaqueAdts)
    (hsc_sglob : HEq sc.sglobSig (l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
    (hsc_κ : sc.env.hκ.toInstCtx = ac.κ)
    (hsc_mspecs : sc.MSpecs = MSpecs)
    (hcallees : CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv calleeSpecs)
    (hmfn_ret : ac.mfn.locals.get ac.mfn.ret = some MiniRust.unitTy)
    (hargLoc : ∃ argLoc, ac.mfn.args = [argLoc] ∧
      ac.mfn.locals.get argLoc = some (.Ptr (.Raw mk)))
    (hwf_ptr : (Ty.Ptr (.Raw mk)).Wf T pc.env.prog)
    (hres_ty : sc.env.resolve? ty = some H)
    (hdrop_eq : ∀ (a_l1 : sc.ctx.carrier ty) (a_hi : H.HiTy),
      sc.bridge.rel ty H hres_ty a_l1 a_hi →
      dropModel hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts
        (cast (by rw [hsc_ctx, hcallees.hstd]; rfl) a_l1) = H.dropItree a_hi)
    (hEntry : DropGlueEntryInterpHyp sc ac ty ptrLoan v_init bc.Ω₀ H mk p a)
    (hStmts : SymEvalStmtsSoundHyp sc ac TermPost tbl MSpecs fnEnv hvalid calleeSpecs)
    (hExit : ∀ Ω_end, DropGlueExitTeardownHyp sc ac ty ptrLoan v_init Ω_end hEntry.1.cfg) :
    sc.sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_wp pc TermPost ac.mfn (dropGlueFnSpec pc MSpecs TermPost H mk p a Ψ) := by
  rcases hEntry with ⟨init, ⟨hmkEntry⟩⟩
  rcases hargLoc with ⟨argLoc, hmfn_args, hmfn_argTy⟩
  obtain ⟨_, _, _, hpf_ret, _, _, _, _, hpf_args, _⟩ := astFunLowered_extract ac.hlower ac.hsb
  have hlen_mfn : ac.mfn.args.length = ac.sb.argCount := by rw [ac.hinst.args_eq, hpf_args]; simp
  have hac_cnt : ac.sb.argCount = 1 := by rw [← hlen_mfn, hmfn_args]; rfl
  have hmfn_ret_nm : ac.mfn.ret = ⟨mkName 0⟩ := by rw [ac.hinst.ret_eq, hpf_ret]
  have hmfn_args_nm : ac.mfn.args = [⟨mkName 1⟩] := by
    rw [ac.hinst.args_eq, hpf_args, hac_cnt]; rfl
  have hargLoc_eq : argLoc = ⟨mkName 1⟩ := by
    have h := ac.hinst.args_eq
    rw [hmfn_args, hpf_args, hac_cnt] at h
    exact (List.cons.inj h).1
  have harg1_fty : ac.mfn.locals.get ⟨mkName 1⟩ = some (.Ptr (.Raw mk)) := hargLoc_eq ▸ hmfn_argTy
  iapply (lfn_wp_of_AstFun_entryReg_ctx ac TermPost (dropGlueFnSpec pc MSpecs TermPost H mk p a Ψ)
    iprop(sc.sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv))
  intro ci ret_ptr arg_ptrs args hap_len hargs_len
  iintro ⟨#Hsglob, #Hcrate⟩ Hpre
  irevert Hpre; unfold dropGlueFnSpec; iintro Hpre
  icases Hpre with ⟨%v_hi, %⟨rfl, hmeta, hal_p, haddr_p⟩, Hhi, #Hinb, Hpool, Hwp_drop⟩
  iexists iprop(True)
  isplitr
  · ipureintro
    exact dropGlue_entryDerefAll TermPost ci.tid ac.mfn argLoc p mk hmfn_args hmfn_argTy hwf_ptr
  isplitr; · itrivial
  iintro %fr₀ %st₀ %⟨hth0, hfr0_func, hfr0_pop, hfr0_ex, hperm0, hsort0, _⟩ Hef0 Hret0 Hargs0 HtokRet _
  have hret_eq : ci.callee_ret_ty = MiniRust.unitTy := by
    have h1 := ci.hret_ty; rw [hmfn_ret] at h1; exact Option.some.inj h1.symm
  irevert Hret0; rw [hret_eq]; iintro Hret0
  obtain ⟨hsglob_val, Ω_end, it_body, hsymEval, hfin, hmodel⟩ :=
    bc.hcert hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts
  have hdrop_model_eq :
      dropModel hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts
        (cast (by rw [hsc_ctx, hcallees.hstd]; rfl) init.a_l1) =
      H.dropItree a :=
    hdrop_eq init.a_l1 a (init.hrel_a hres_ty)
  have hstd_sc : hvalid.stdCtx = sc.ctx := (hsc_ctx.trans hcallees.hstd).symm
  have hstd_raw :
      ({ tyCarriers := hvalid.tyCarriers, constVals := hvalid.constVals, layouts := hvalid.layouts,
         dicts := hvalid.dicts, adtMap := adtMap, aliasFuel := aliasFuel,
         adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts,
         copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts } :
        PolyTyCtx Eff krate fd) = sc.ctx := hstd_sc
  have hit_eq :
      H.dropItree a =
      ((cast (by rw [hstd_raw]) (it_body (cast (by rw [← hstd_raw]) init.env₀)) :
          _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))) >>= fun
        | SymExitVal.ret _ => pure ()
        | _ => Aeneas.ITree.ub "non-return exit in drop_glue") := by
    rw [← hdrop_model_eq]
    have hd := dropGlue_it_eq' hstd_raw hsc_sglob hsc_opaque init.a_l1 init.env₀
      init.hio init.hused init.hbacks init.heval rfl
      (by unfold ValidHiInst.stdCtx PolyTyCtx.carrier at *; rw [hsc_ctx, hcallees.hstd]; rfl)
      (fun a_self env0 hio0 hused0 hbacks0 hev0 => hmodel a_self env0 hio0 hused0 hbacks0 hev0)
    refine (congrArg (fun q => dropModel hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts
      (cast q init.a_l1)) (Subsingleton.elim _ _)).trans (hd.trans ?_)
    exact congrArg (_ >>= ·) (funext fun ex => by cases ex <;> rfl)
  have hwf₀ : StateWF krate sc.opaqueAdts sc.ext bc.Ω₀ := by
    rw [init.hext]
    exact StateWF.of_initSymDropGlue bc.hinit init.hanons init.hstat init.habs init.hdeadRest
      init.hvalWF init.hnoLB init.huniqSym
  imod (hmkEntry ci ret_ptr arg_ptrs [(.Ptr p.ptr, .Ptr (.Raw mk))] v_hi fr₀ rfl hac_cnt hap_len
    harg1_fty hmeta hal_p haddr_p hfr0_func hperm0 hsort0 hsc_κ)
    $$ Hsglob Hef0 Hret0 Hargs0 Hhi Hinb with ⟨%Ω_rt, Hef_rt, Hcsi_upd⟩
  imodintro
  iexists Ω_rt
  isplitl [Hef_rt]; · iexact Hef_rt
  iapply last_lupd'
  iapply (LUpd_mono ac.κ ci.γt ci.γf) $$ [Hpool Hwp_drop HtokRet] Hcsi_upd
  iintro Hcsi0
  let it_sc : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx)) :=
    fun env => cast (by rw [hstd_sc.symm]; rfl) (it_body (cast (by rw [hstd_sc.symm]; rfl) env))
  have hsymEval_sc :
      SymEvalStmtsCharon krate sc.opaqueAdts sc.ctx sc.sglobSig
        ((hsc_ctx.trans hcallees.hstd).symm ▸
          calleeSpecs.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
            (layouts := hvalid.layouts) (dicts := hvalid.dicts)
            (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
            (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        ((hsc_ctx.trans hcallees.hstd).symm ▸
          calleeSpecs.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
            (layouts := hvalid.layouts) (dicts := hvalid.dicts)
            (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
            (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        ac.sb.argCount bc.Ω₀ ((fd.body.map (fun sb => sb.body.statements)).getD []) (SymPost.ofRet Ω_end) it_sc := by
    have hac_sb : ac.sb = bc.sb.erase := by
      have h1 := ac.hsb
      simp only [hac_fd, FunDecl.erase, bc.hsb, Option.map_some, Option.some.injEq] at h1
      exact h1.symm
    exact dropGlue_symEval_transport
      (dropOracle := calleeSpecs.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
      (callOracle := calleeSpecs.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
      (hsc_ctx.trans hcallees.hstd) hsc_sglob hsc_opaque
      (by rw [hac_sb]; rfl)
      (by simp [bc.hsb])
      rfl rfl (fun _ => rfl) hsymEval
  let Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF := fun ex =>
    wpWith (MSpecs ci.γt) ⊤ TermPost
      (match ex with
       | .ret _ => pure ()
       | _ => Aeneas.ITree.ub "non-return exit in drop_glue") Ψ
  irevert Hwp_drop; rw [hit_eq]; iintro Hwp_drop
  ihave Hwp_split := wpWith_bind_inv (it_sc init.env₀)
    (fun | SymExitVal.ret _ => pure () | _ => Aeneas.ITree.ub "non-return exit in drop_glue") Ψ $$ Hwp_drop
  have hloc_lt_0 : ∀ x s, bc.Ω₀.getLocal? x = some s → x < UInt32.size := by
    intro x s hx
    by_cases h0 : x = 0
    · subst h0; decide
    · by_cases h1 : x = 1
      · subst h1; decide
      · obtain ⟨τ, rfl⟩ := init.hdeadRest x h0 h1 s hx
        exact init.hlocalLt x τ hx
  have hfr0_dom : ∀ l ptr, fr₀.locals.get l = some ptr →
      ∃ x s, bc.Ω₀.getLocal? x = some s ∧ l = ⟨mkName x⟩ := by
    intro l ptr hget
    have hm := hperm0.subset (LLBC.IrisExt.specMap_entries_mem_of_get_some hget)
    rcases List.mem_cons.mp hm with h0 | h1
    · obtain ⟨rfl, _⟩ := Prod.mk.inj h0
      exact ⟨0, .live (.bot .unit), bc.hinit.retBot, hmfn_ret_nm⟩
    · rw [hmfn_args_nm] at h1
      rcases arg_ptrs with _ | ⟨ap, _⟩
      · simp [hac_cnt] at hap_len
      · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at h1
        obtain ⟨rfl, _⟩ := Prod.mk.inj h1
        exact ⟨1, .live (.borrowMut ptrLoan v_init), bc.hinit.argPtrInit, rfl⟩
  have hfr0_ret0 : ∃ rp, fr₀.locals.get { raw := mkName 0 } = some rp :=
    ⟨ret_ptr, hmfn_ret_nm ▸ LLBC.IrisExt.specMap_get_of_perm_sorted hsort0 hperm0 (.head _)⟩
  iapply (hStmts ci fr₀ st₀ bc.Ω₀ Ω_end init.env₀ it_sc Φ_ex hsc_ctx hcallees
    hac_krate hac_fd hsc_κ hsymEval_sc hwf₀ hsc_mspecs hth0 hfr0_func hsort0 hloc_lt_0 hfr0_dom hfr0_ret0 hNoUb)
    $$ Hcrate Hcsi0 Hpool Hwp_split
  · iintro %fr_end %deadRest %st_ret %env_end %laPost_r %⟨hth_ret, hfr_end_func, hfr_end_sort, hloc_lt_end, hfr_end_dom⟩ Hcsi_end Hpool_end Hwp_ret
    iapply last_lupd'
    have Hpure_ret :
        wpWith (MSpecs ci.γt) ⊤ TermPost (pure () : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit) Ψ ⊢@{IProp GF}
        LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask (Ψ ()) := by
      iintro Hw
      irevert Hw; rw [wpWith_pure]; iintro Hw
      iapply (LUpd_fupd ac.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
      imod Hw; imodintro; iexact Hw
    iapply (LUpd_bind ac.κ ci.γt ci.γf) $$ [Hwp_ret]
    · iapply Hpure_ret; iexact Hwp_ret
    · iintro Hψ
      ihave Htear := hExit Ω_end ci.γt ci.γf ⊤ ci.entryMask fr_end env_end
        hfr_end_func hfr_end_sort hloc_lt_end hfr_end_dom hfin init.hdropRoot hsc_κ $$ Hcsi_end
      iapply (LUpd_mono ac.κ ci.γt ci.γf) $$ [Hpool_end Hψ HtokRet] Htear
      iintro ⟨%ret_local_ptr, %ret_id, %ret_sz, %ret_al, %rest_slots,
        %⟨hperm_end, hprov_end, _, hlay_end, hwf_unit⟩, Hrtok, Hrpts, Hrest_slots, Hdeinit⟩
      have hDeref_unit :
          iprop(NaPool ci.γt (↑unsyncN) ∗ Ψ () ∗ init.cfg.H_ty.deinitPlace init.cfg.p_target) ⊢@{IProp GF}
            WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang unitValue ci.callee_ret_ty).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
              {{ fun () => iprop(NaPool ci.γt (↑unsyncN) ∗ Ψ () ∗ init.cfg.H_ty.deinitPlace init.cfg.p_target) }} := by
        rw [hret_eq]
        iintro HD
        have hno_unit : MiniRust.unitTy.hasNoSafePtrs = true := by
          unfold MiniRust.unitTy Ty.hasNoSafePtrs Ty.hasNoSafePtrsFields; decide
        have hvv_unit : (emp : IProp GF) ⊢@{IProp GF} val_valid T pc.env unitValue MiniRust.unitTy := by
          iintro _
          unfold unitValue MiniRust.unitTy val_valid tuple_fields_valid
          isplitr; · ipureintro; rfl
          itrivial
        ihave Hvv := hvv_unit $$ []
        · itrivial
        ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost)
          _root_.MiniRust.Iris.NoErrPost ci.tid (Ms := ⊤) pc.env unitValue MiniRust.unitTy hno_unit $$ Hvv
        iapply (wpi_wand) $$ Hdf [HD]
        iintro %u _; cases u; iexact HD
      iapply (last_return_general (ctx := ac) (ci := ci) (TermPost := TermPost)
        (F := ci.entryMask) (Post := (dropGlueFnSpec pc MSpecs TermPost H mk p a Ψ).Post ci.γt)
        CoPset.subseteq_refl fr_end
        (by rw [hth_ret]; simp) ret_local_ptr unitValue ret_id ret_sz ret_al rest_slots
        iprop(NaPool ci.γt (↑unsyncN) ∗ Ψ () ∗ init.cfg.H_ty.deinitPlace init.cfg.p_target)
        hperm_end hprov_end (by rw [hret_eq]; exact hlay_end) (by rw [hret_eq]; exact hwf_unit) hDeref_unit)
      isplitl [Hpool_end Hψ Hdeinit]; · iframe Hpool_end Hψ Hdeinit
      isplitl [Hrtok]; · iexact Hrtok
      isplitl [Hrpts]; · irevert Hrpts; rw [hret_eq]; iintro Hrpts; iexact Hrpts
      isplitl [Hrest_slots]; · iexact Hrest_slots
      isplitl [HtokRet]; · unfold dropGlueFnSpec; dsimp only; iexact HtokRet
      iintro ⟨Hpool', Hψ', Hde'⟩
      unfold dropGlueFnSpec
      isplitr; · ipureintro; rfl
      irevert Hde'; rw [init.hcfg_H, init.hcfg_p]; iintro Hde'
      iframe Hde' Hpool' Hψ'

/-- Ready-to-register `CrateDropGlueEntry` soundness theorem for `CrateFnSpecsCharon_loeb`:
    specialized directly at `(e.H, e.metaKind)` for `fnEnv.dropGlues`. -/
theorem crateDropGlue_fn_sound
    {krate : Crate} {fd : FunDecl} {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {dropModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap →
      _root_.ITree.ITree (termE ⊕ₑ Eff) Unit}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (bc : BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel
      dropModel opaqueAdts calleeSpecs l1Env)
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (e : CrateDropGlueEntry T GF Eff pc)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (p : MrPlace) (a : e.H.HiTy) (Ψ : Unit → IProp GF)
    (hsized : e.H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hmk : e.metaKind = .None)
    (hac_krate : ac.krate = krate.erase) (hac_fd : ac.fd = fd.erase)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hsc_opaque : sc.opaqueAdts = opaqueAdts)
    (hsc_sglob : HEq sc.sglobSig (l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
    (hsc_κ : sc.env.hκ.toInstCtx = ac.κ)
    (hsc_mspecs : sc.MSpecs = MSpecs)
    (hcallees : CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv calleeSpecs)
    (hmfn_ret : ac.mfn.locals.get ac.mfn.ret = some MiniRust.unitTy)
    (hargLoc : ∃ argLoc, ac.mfn.args = [argLoc] ∧
      ac.mfn.locals.get argLoc = some (.Ptr (.Raw e.metaKind)))
    (hwf_ptr : (Ty.Ptr (.Raw e.metaKind)).Wf T pc.env.prog)
    (hres_ty : sc.env.resolve? ty = some e.H)
    (hdrop_eq : ∀ (a_l1 : sc.ctx.carrier ty) (a_hi : e.H.HiTy),
      sc.bridge.rel ty e.H hres_ty a_l1 a_hi →
      dropModel hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts
        (cast (by rw [hsc_ctx, hcallees.hstd]; rfl) a_l1) = e.H.dropItree a_hi)
    (hEntry : DropGlueEntryInterpHyp sc ac ty ptrLoan v_init bc.Ω₀ e.H e.metaKind p a)
    (hStmts : SymEvalStmtsSoundHyp sc ac TermPost tbl MSpecs fnEnv hvalid calleeSpecs)
    (hExit : ∀ Ω_end, DropGlueExitTeardownHyp sc ac ty ptrLoan v_init Ω_end hEntry.1.cfg) :
    sc.sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_wp pc TermPost ac.mfn (dropGlueFnSpec pc MSpecs TermPost e.H e.metaKind p a Ψ) :=
  dropGlue_fn_sound bc sc ac tbl MSpecs TermPost hNoUb fnEnv hvalid e.H e.metaKind p a Ψ hsized hmk
    hac_krate hac_fd hsc_ctx hsc_opaque hsc_sglob hsc_κ hsc_mspecs hcallees
    hmfn_ret hargLoc hwf_ptr hres_ty hdrop_eq hEntry hStmts hExit

/-- Concrete Phase-2 drop-glue soundness theorem wiring `mkDropGlueEntryInterp` and
    `mkDropGlueExitTeardownHyp` directly with zero abstract `DropGlueEntryInterpHyp` or
    `DropGlueExitTeardownHyp` parameters (`[P1-DG-2]` sized-pointee scope). -/
theorem dropGlue_fn_sound_concrete
    {krate : Crate} {fd : FunDecl} {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {dropModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap →
      _root_.ITree.ITree (termE ⊕ₑ Eff) Unit}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hFuel : BundleFuelStable T pc.bundle)
    (bc : BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel
      dropModel opaqueAdts calleeSpecs l1Env)
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (H : HiTyRel T GF Eff pc) (mk : PointerMetaKind) (p : MrPlace) (a : H.HiTy)
    (Ψ : Unit → IProp GF)
    (hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hmk : mk = .None)
    (hac_krate : ac.krate = krate.erase) (hac_fd : ac.fd = fd.erase)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hsc_opaque : sc.opaqueAdts = opaqueAdts)
    (hsc_sglob : HEq sc.sglobSig (l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
    (hsc_κ : sc.env.hκ.toInstCtx = ac.κ)
    (hsc_mspecs : sc.MSpecs = MSpecs)
    (hcallees : CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv calleeSpecs)
    (hmfn_ret : ac.mfn.locals.get ac.mfn.ret = some MiniRust.unitTy)
    (hargLoc : ∃ argLoc, ac.mfn.args = [argLoc] ∧
      ac.mfn.locals.get argLoc = some (.Ptr (.Raw mk)))
    (hwf_ptr : (Ty.Ptr (.Raw mk)).Wf T pc.env.prog)
    (hres_ty : sc.env.resolve? ty = some H)
    (hdrop_eq : ∀ (a_l1 : sc.ctx.carrier ty) (a_hi : H.HiTy),
      sc.bridge.rel ty H hres_ty a_l1 a_hi →
      dropModel hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts
        (cast (by rw [hsc_ctx, hcallees.hstd]; rfl) a_l1) = H.dropItree a_hi)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (init : DropGlueEntryInit sc ty ptrLoan v_init bc.Ω₀ H mk p a)
    (hStmts : SymEvalStmtsSoundHyp sc ac TermPost tbl MSpecs fnEnv hvalid calleeSpecs) :
    sc.sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_wp pc TermPost ac.mfn (dropGlueFnSpec pc MSpecs TermPost H mk p a Ψ) :=
  dropGlue_fn_sound bc sc ac tbl MSpecs TermPost hNoUb fnEnv hvalid H mk p a Ψ hsized hmk
    hac_krate hac_fd hsc_ctx hsc_opaque hsc_sglob hsc_κ hsc_mspecs hcallees
    hmfn_ret hargLoc hwf_ptr hres_ty hdrop_eq
    (mkDropGlueEntryInterp sc ac ty ptrLoan v_init bc.Ω₀ H mk p a hsized hmk init bc.hinit hmfn_ret)
    hStmts
    (fun Ω_end => mkDropGlueExitTeardownHyp hFuel sc ac ty ptrLoan v_init Ω_end init.cfg
      hDeinit init.hext init.hlocalTy0 init.hlocalPty0 hmfn_ret)

/-- Concrete `CrateDropGlueEntry` specialization wiring `mkDropGlueEntryInterp` and
    `mkDropGlueExitTeardownHyp` directly with zero uninstantiated entry/teardown contracts
    (`[P1-DG-2]` sized-pointee scope). -/
theorem crateDropGlue_fn_sound_concrete
    {krate : Crate} {fd : FunDecl} {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {dropModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap →
      _root_.ITree.ITree (termE ⊕ₑ Eff) Unit}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hFuel : BundleFuelStable T pc.bundle)
    (bc : BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel
      dropModel opaqueAdts calleeSpecs l1Env)
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (e : CrateDropGlueEntry T GF Eff pc)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (p : MrPlace) (a : e.H.HiTy) (Ψ : Unit → IProp GF)
    (hsized : e.H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hmk : e.metaKind = .None)
    (hac_krate : ac.krate = krate.erase) (hac_fd : ac.fd = fd.erase)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hsc_opaque : sc.opaqueAdts = opaqueAdts)
    (hsc_sglob : HEq sc.sglobSig (l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
    (hsc_κ : sc.env.hκ.toInstCtx = ac.κ)
    (hsc_mspecs : sc.MSpecs = MSpecs)
    (hcallees : CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv calleeSpecs)
    (hmfn_ret : ac.mfn.locals.get ac.mfn.ret = some MiniRust.unitTy)
    (hargLoc : ∃ argLoc, ac.mfn.args = [argLoc] ∧
      ac.mfn.locals.get argLoc = some (.Ptr (.Raw e.metaKind)))
    (hwf_ptr : (Ty.Ptr (.Raw e.metaKind)).Wf T pc.env.prog)
    (hres_ty : sc.env.resolve? ty = some e.H)
    (hdrop_eq : ∀ (a_l1 : sc.ctx.carrier ty) (a_hi : e.H.HiTy),
      sc.bridge.rel ty e.H hres_ty a_l1 a_hi →
      dropModel hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts
        (cast (by rw [hsc_ctx, hcallees.hstd]; rfl) a_l1) = e.H.dropItree a_hi)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (init : DropGlueEntryInit sc ty ptrLoan v_init bc.Ω₀ e.H e.metaKind p a)
    (hStmts : SymEvalStmtsSoundHyp sc ac TermPost tbl MSpecs fnEnv hvalid calleeSpecs) :
    sc.sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_wp pc TermPost ac.mfn (dropGlueFnSpec pc MSpecs TermPost e.H e.metaKind p a Ψ) :=
  dropGlue_fn_sound_concrete hFuel bc sc ac tbl MSpecs TermPost hNoUb fnEnv hvalid e.H e.metaKind p a Ψ
    hsized hmk hac_krate hac_fd hsc_ctx hsc_opaque hsc_sglob hsc_κ hsc_mspecs hcallees
    hmfn_ret hargLoc hwf_ptr hres_ty hdrop_eq hDeinit init hStmts

private theorem dg_entry_local_eq {ty : SymTy} {ptrLoan : LLBC.Loan} {v₀ : SymVal} {Ω₀ : SymState}
    (hinit : InitSymDropGlue ty ptrLoan v₀ Ω₀)
    (hdeadRest : ∀ x, x ≠ 0 → x ≠ 1 → ∀ s, Ω₀.getLocal? x = some s → ∃ τ, s = .dead τ)
    {x : LocalId} {v : SymVal} (hx : Ω₀.getLocal? x = some (.live v)) :
    v = .bot .unit ∨ v = .borrowMut ptrLoan v₀ := by
  by_cases h0 : x = 0
  · rw [h0, hinit.retBot] at hx; exact Or.inl (LocalSlot.live.inj (Option.some.inj hx)).symm
  · by_cases h1 : x = 1
    · rw [h1, hinit.argPtrInit] at hx; exact Or.inr (LocalSlot.live.inj (Option.some.inj hx)).symm
    · obtain ⟨_, hτ⟩ := hdeadRest x h0 h1 _ hx; cases hτ

/-- Convenience `DropGlueEntryInit` constructor for the canonical `v_init = .sym σ₀ ty` entry
    shape under `InitSymDropGlue` (`[P2-FSDG-1]`), automatically populating `Γ₀`, `Γ_symB₀`,
    `env₀`, `hstatUniq`, `heval`, `hvalWF`, `hnoLB`, `hnoBoxDeref`, `huniqSym`, `hcoh`, and
    `hvalFrac`. -/
noncomputable def mkDropGlueEntryInit_sym
    {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ty : SymTy) (ptrLoan : LLBC.Loan) (σ₀ : SymId) (Ω₀ : SymState)
    (H : HiTyRel T GF Eff pc) (mk : PointerMetaKind) (p : MrPlace) (a : H.HiTy)
    (cfg : DropGlueRootSlotCfg sc.env)
    (hcfg_loan : cfg.ptrLoan = ptrLoan) (hcfg_ty : cfg.innerSymTy = ty)
    (hcfg_H : cfg.H_ty = H) (hcfg_mk : cfg.ptrMk = mk) (hcfg_p : cfg.p_target = p)
    (hdropRoot : sc.dropRoot? = some cfg)
    (hlocalTy0 : sc.localTy? 0 = some .unit)
    (hlocalPty0 : ∃ pty₀ rty₀, sc.localPty? 0 = some pty₀ ∧
      sc.env.hκ.toInstCtx.resolvePoly? pty₀ false 64 = .ok rty₀ ∧ rty₀.ty = MiniRust.unitTy ∧
      PolyTyMatchesSem sc.env.hκ.toInstCtx pty₀ (unitHiTyRel (GF := GF) (Eff := Eff) pc).semInterp)
    (hlocalDead : ∀ x τ_d, x ≠ 0 → x ≠ 1 → Ω₀.getLocal? x = some (.dead τ_d) →
      ∃ τ_x pty_x, sc.localTy? x = some τ_x ∧ sc.localPty? x = some pty_x)
    (hlocalLt : ∀ x τ_d, Ω₀.getLocal? x = some (.dead τ_d) → x < UInt32.size)
    (hargGt1 : sc.argCount = 1)
    (hext : sc.ext = { mutLoans := [ptrLoan] })
    (hptr_notStat : ∀ eg ∈ sc.sglob.entries, ptrLoan ≠ eg.staticLoan)
    (hEnv : HiEnvEraseCoherent sc.env sc.ctx sc.bridge)
    (hres_ty : sc.env.resolve? ty = some H)
    (a_l1 : sc.ctx.carrier ty)
    (hrel_a1 : sc.bridge.rel ty H hres_ty a_l1 a)
    (hinit : InitSymDropGlue ty ptrLoan (.sym σ₀ ty) Ω₀)
    (hanons : Ω₀.anons = ∅) (hstat : Ω₀.staticLoans = ∅) (habs : Ω₀.abs = [])
    (hdeadRest : ∀ x, x ≠ 0 → x ≠ 1 → ∀ s, Ω₀.getLocal? x = some s → ∃ τ, s = .dead τ)
    (hsigValid : StaticGlobalSigValid Ω₀ sc.sglobSig := by intro _ _ h; cases h)
    (hraw_own : ∀ γt p_loc,
      live_place_pts T pc.env p_loc (.own 1) (.Ptr p.ptr) (.Ptr (.Raw mk)) ⊢@{IProp GF}
        ownValPlace sc.env.hκ.toInstCtx γt p_loc cfg.rawPtrPty (.rawPtr p.ptr)) :
    DropGlueEntryInit sc ty ptrLoan (.sym σ₀ ty) Ω₀ H mk p a where
  cfg := cfg
  hcfg_loan := hcfg_loan; hcfg_ty := hcfg_ty; hcfg_H := hcfg_H; hcfg_mk := hcfg_mk; hcfg_p := hcfg_p
  hdropRoot := hdropRoot; hlocalTy0 := hlocalTy0; hlocalPty0 := hlocalPty0
  hlocalDead := hlocalDead; hlocalLt := hlocalLt; hargGt1 := hargGt1
  hext := hext; hptr_notStat := hptr_notStat
  Γ₀ := SymValTypedEnv.empty.insert σ₀ H a
  Γ_symB₀ := SymBValEnv.empty
  env₀ := { vals := (SymValEnv.empty sc.ctx).insert σ₀ ty a_l1, usedOrigins := Ω₀.allLoans }
  hstatUniq := fun _ _ _ h1 _ => by simp [SymValEnv.insert_stat, SymValEnv.empty_stat] at h1
  hio := rfl; hbacks := rfl; hEnv := hEnv; a_l1 := a_l1; hrel_a := fun _ => hrel_a1
  heval := .sym (SymValEnv.insert_self _ σ₀ ty a_l1) ((eqUpToErasedRegions_iff ty ty).mpr rfl) rfl
  hanons := hanons; hstat := hstat; habs := habs; hdeadRest := hdeadRest
  hvalWF := ValWF.sym σ₀ ty
  hnoLB := by simp [SymVal.hasLoans, SymVal.hasBorrows]
  hnoBoxDeref := by simp [boxDerefPtrPlacesInVal]
  huniqSym := by simp [symsInVal, collectInVal.eq_def]
  hused := rfl; hraw_own := hraw_own
  hcoh := fun _ _ _ =>
    { staticSigValid := hsigValid
      staticLoansWf := StaticGlobalEnv.StaticLoansWf_filter_of_all sc.sglob
        (fun _ _ h => by simp [hstat] at h)
      symCoherent := fun σ τ' hc => by
        rcases hc with ⟨x, v, hx, hv⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩
        · rcases dg_entry_local_eq hinit hdeadRest hx with rfl | rfl
          · cases hv
          · cases hv with | borrowMut hv' => cases hv' with | sym =>
            exact Or.inl ⟨H, hres_ty, a, a_l1, SymValTypedEnv.binds_insert_self _ σ₀ H a,
              SymValEnv.insert_self _ σ₀ ty a_l1, hrel_a1⟩
        · simp [SymState.getAnon?, hanons] at hu
        · rw [habs] at hA; cases hA
      symBCoherent := fun _ _ hc => by
        rcases hc with ⟨x, v, hx, hv⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩
        · rcases dg_entry_local_eq hinit hdeadRest hx with rfl | rfl <;> cases hv
          rename_i hv'; cases hv'
        · simp [SymState.getAnon?, hanons] at hu
        · rw [habs] at hA; cases hA
      symBPlainSymCoherent := fun _ _ _ _ _ hg _ => by simp [SymBValEnv.empty, SymBValEnv.get?] at hg
      symBInnerCoherent := fun _ _ _ hg => by simp [SymBValEnv.empty, SymBValEnv.get?] at hg
      pinCoherent := fun _ _ _ _ _ _ ⟨h, hr⟩ _ => by
        cases h with
        | localHole x C =>
          simp only [SymHole.read?] at hr
          cases hx : Ω₀.getLocal? x <;> rw [hx] at hr <;> try cases hr
          rename_i sl; cases sl with | dead _ => cases hr | live _ =>
          rcases dg_entry_local_eq hinit hdeadRest hx with rfl | rfl
          · cases C <;> simp [SymValCtx.extract?] at hr
          · dsimp only at hr; cases C with
            | borrowMut _ C' => cases C' <;> simp [SymValCtx.extract?] at hr
            | _ => simp [SymValCtx.extract?] at hr
        | anonHole _ _ => simp [SymHole.read?, SymState.getAnon?, hanons] at hr
      sglobCoherent := fun gid entry h => by
        have h0 := (hsigValid gid entry h).1; simp [SymState.getStaticLoan?, hstat] at h0
      shrLoanSnapEval := fun _ _ _ hc _ _ => by
        rcases hc with ⟨x, v, hx, hv⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩
        · rcases dg_entry_local_eq hinit hdeadRest hx with rfl | rfl <;> cases hv
          rename_i hv'; cases hv'
        · simp [SymState.getAnon?, hanons] at hu
        · rw [habs] at hA; cases hA
      resLoanSnapEval := fun _ _ _ hc _ _ => by
        rcases hc with ⟨x, v, hx, hv⟩ | ⟨_, _, hu, _⟩
        · rcases dg_entry_local_eq hinit hdeadRest hx with rfl | rfl <;> cases hv
          rename_i hv'; cases hv'
        · simp [SymState.getAnon?, hanons] at hu }
  hvalFrac := fun S L γt F_1 v_llbc =>
    (OwnValLoanFrac_sym_iff sc.env L (SymValTypedEnv.empty.insert σ₀ H a) SymBValEnv.empty
      S γt F_1 σ₀ ty ty v_llbc a hres_ty (SymValTypedEnv.binds_insert_self _ σ₀ H a)).mpr

/-- Direct constructor outputting the exact `FnSoundTop.DropGlueSoundHyp` obligation
    (`∀ mfn p a Ψ, hNoUb → prog.functions.get e.fnName = some mfn → sglob.inv ∗ □ ▷ CrateFnSpecsCharon ⊢ lfn_wp ...`)
    for any sized `CrateDropGlueEntry` (`[P2-FSDG-1]`). -/
theorem mkDropGlueSoundHyp_sized
    {krate : Crate} {fd : FunDecl} {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {dropModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap →
      _root_.ITree.ITree (termE ⊕ₑ Eff) Unit}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hFuel : BundleFuelStable T pc.bundle)
    (bc : BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel
      dropModel opaqueAdts calleeSpecs l1Env)
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (sglob : StaticGlobalEnv T GF Eff pc)
    (e : CrateDropGlueEntry T GF Eff pc)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hsized : e.H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hmk : e.metaKind = .None)
    (hcallees : CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv calleeSpecs)
    (hwf_ptr : (Ty.Ptr (.Raw e.metaKind)).Wf T pc.env.prog)
    (mkCtx : ∀ (mfn : Function) (p : MrPlace) (a : e.H.HiTy),
      pc.env.prog.functions.get e.fnName = some mfn →
      Σ (sc : CharonStateCtx T GF Eff pc krate fd) (ac : AstFunCtx T GF pc SemCtx.empty),
        PLift (ac.mfn = mfn ∧ ac.krate = krate.erase ∧ ac.fd = fd.erase ∧
          sc.sglob = sglob ∧ sc.opaqueAdts = opaqueAdts ∧
          HEq sc.sglobSig (l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts) ∧
          sc.env.hκ.toInstCtx = ac.κ ∧ sc.MSpecs = MSpecs ∧
          ac.mfn.locals.get ac.mfn.ret = some MiniRust.unitTy ∧
          (∃ argLoc, ac.mfn.args = [argLoc] ∧
            ac.mfn.locals.get argLoc = some (.Ptr (.Raw e.metaKind))) ∧
          (∃ (hsc_ctx : sc.ctx = hvalid.ctx) (hres_ty : sc.env.resolve? ty = some e.H),
            ∀ (a_l1 : sc.ctx.carrier ty) (a_hi : e.H.HiTy),
              sc.bridge.rel ty e.H hres_ty a_l1 a_hi →
              dropModel hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts
                (cast (by rw [hsc_ctx, hcallees.hstd]; rfl) a_l1) = e.H.dropItree a_hi) ∧
          InstCtxDeinitOk sc.env.hκ.toInstCtx ∧
          SymEvalStmtsSoundHyp sc ac TermPost tbl MSpecs fnEnv hvalid calleeSpecs) ×
        DropGlueEntryInit sc ty ptrLoan v_init bc.Ω₀ e.H e.metaKind p a) :
    ∀ (mfn : Function) (p : MrPlace) (a : e.H.HiTy) (Ψ : Unit → IProp GF),
      (∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝) →
      pc.env.prog.functions.get e.fnName = some mfn →
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        lfn_wp pc TermPost mfn (dropGlueFnSpec pc MSpecs TermPost e.H e.metaKind p a Ψ) := by
  intro mfn p a Ψ hNoUb hfn
  obtain ⟨sc, ac, ⟨⟨hmfn, hac_k, hac_f, hsc_sg, hsc_op, hsc_sgs, hsc_κ, hsc_ms,
      hmfn_ret, hargLoc, ⟨hsc_ctx, hres_ty, hdrop_eq⟩, hDeinit, hStmts⟩⟩, init⟩ := mkCtx mfn p a hfn
  rw [← hmfn, ← hsc_sg]
  exact crateDropGlue_fn_sound_concrete hFuel bc sc ac tbl MSpecs TermPost hNoUb fnEnv e hvalid p a Ψ
    hsized hmk hac_k hac_f hsc_ctx hsc_op hsc_sgs hsc_κ hsc_ms hcallees
    hmfn_ret hargLoc hwf_ptr hres_ty hdrop_eq hDeinit init hStmts

end DropGlueSound

/-! ## Section 4: Silent Kernel Sanity Canaries (`private example`) -/

section DropGlueSoundCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private example
    {krate : Crate} {fd : FunDecl} {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {dropModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap →
      _root_.ITree.ITree (termE ⊕ₑ Eff) Unit}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hFuel : BundleFuelStable T pc.bundle)
    (bc : BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel
      dropModel opaqueAdts calleeSpecs l1Env)
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (e : CrateDropGlueEntry T GF Eff pc)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (p : MrPlace) (a : e.H.HiTy) (Ψ : Unit → IProp GF)
    (hsized : e.H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hmk : e.metaKind = .None)
    (hac_krate : ac.krate = krate.erase) (hac_fd : ac.fd = fd.erase)
    (hsc_ctx : sc.ctx = hvalid.ctx) (hsc_opaque : sc.opaqueAdts = opaqueAdts)
    (hsc_sglob : HEq sc.sglobSig (l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
    (hsc_κ : sc.env.hκ.toInstCtx = ac.κ) (hsc_mspecs : sc.MSpecs = MSpecs)
    (hcallees : CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv calleeSpecs)
    (hmfn_ret : ac.mfn.locals.get ac.mfn.ret = some MiniRust.unitTy)
    (hargLoc : ∃ argLoc, ac.mfn.args = [argLoc] ∧
      ac.mfn.locals.get argLoc = some (.Ptr (.Raw e.metaKind)))
    (hwf_ptr : (Ty.Ptr (.Raw e.metaKind)).Wf T pc.env.prog)
    (hres_ty : sc.env.resolve? ty = some e.H)
    (hdrop_eq : ∀ (a_l1 : sc.ctx.carrier ty) (a_hi : e.H.HiTy),
      sc.bridge.rel ty e.H hres_ty a_l1 a_hi →
      dropModel hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts
        (cast (by rw [hsc_ctx, hcallees.hstd]; rfl) a_l1) = e.H.dropItree a_hi)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (init : DropGlueEntryInit sc ty ptrLoan v_init bc.Ω₀ e.H e.metaKind p a)
    (hStmts : SymEvalStmtsSoundHyp sc ac TermPost tbl MSpecs fnEnv hvalid calleeSpecs) :
    sc.sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_wp pc TermPost ac.mfn (dropGlueFnSpec pc MSpecs TermPost e.H e.metaKind p a Ψ) :=
  crateDropGlue_fn_sound_concrete hFuel bc sc ac tbl MSpecs TermPost hNoUb fnEnv e hvalid p a Ψ
    hsized hmk hac_krate hac_fd hsc_ctx hsc_opaque hsc_sglob hsc_κ hsc_mspecs hcallees
    hmfn_ret hargLoc hwf_ptr hres_ty hdrop_eq hDeinit init hStmts

private example
    (TermPost : TerminationInfo → IProp GF)
    (e : CrateShallowBoxDropEntry) (mfn : Function) (p_b : MrPlace) :
    lfn_spec pc TermPost mfn (shallowBoxDropCoreSpec pc e.boxPointee e.boxTy e.innerTy p_b) ⊢@{IProp GF}
      lfn_wp pc TermPost mfn (shallowBoxDropFnSpec pc e.boxPointee e.boxTy e.innerTy p_b) :=
  crateShallowBoxDrop_fn_sound TermPost e mfn p_b

private noncomputable example := @mkDropGlueEntryInit_sym (T := T) (GF := GF) (Eff := Eff) (pc := pc)
private example := @mkDropGlueSoundHyp_sized (T := T) (GF := GF) (Eff := Eff) (pc := pc)

end DropGlueSoundCanaries

end Aeneas.IrisWP
