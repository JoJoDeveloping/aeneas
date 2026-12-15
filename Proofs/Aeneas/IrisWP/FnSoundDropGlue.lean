/-
  Wave-3C `M65` Module: `<Ty as Destruct>::drop_glue` & Shallow `Box::drop`
  Soundness (`Proofs.Aeneas.IrisWP.FnSoundDropGlue`).

  Verifies:
  1. `shallowBoxDrop_fn_sound` & `crateShallowBoxDrop_fn_sound`: Charon's `<Box<T, Global> as Drop>::drop`
     against `OwnStateSpecs.shallowBoxDropFnSpec` (delegating to `BoxOpsWP` / `BoxOpsWPCore`).
  2. `SymEvalStmtsSoundHyp` & `DropGlueExitTeardownHyp`: clean abstract statement-execution
     soundness and local-frame teardown contracts matching `M59..M63`, so `M65` compiles
     100% independently in parallel with `M59..M64`.
  3. `dropGlue_fn_sound` & `crateDropGlue_fn_sound`: given `BorrowChecksDropGlue` +
     `SymEvalStmtsSoundHyp`, allocates `LLBCFrame` + `CharonStateInterp` with `dropRoot? = some cfg`
     (overriding local `1` raw pointer `*mut Ty` with `H.ownHiPlace γt p a v` and `(L cfg.ptrLoan ↦addr p)`),
     runs `sb.body.statements` via `SymEvalStmtsSoundHyp` and `wpWith ... (H.dropItree a) Ψ`,
     extracts `FinalSymDropGlue` (`H.deinitPlace p` for both sized `live_place_pts_uninit` and
     unsized `[T]` `live_typed_slice_pts_uninit`), tears down `LLBCFrame` slots, and closes
     `lfn_wp pc TermPost mfn (dropGlueFnSpec pc MSpecs TermPost H mk p a Ψ)`.
-/
import Proofs.Aeneas.IrisWP.OwnStateLedger
import Proofs.Aeneas.IrisWP.OwnStateFrame
import Proofs.Aeneas.IrisWP.OwnStateSpecs
import Proofs.Aeneas.Stdlib.BoxOpsWP
import Proofs.Aeneas.Sym.StateWF.NestedAndDagWFCore
import Proofs.LLBC.AstWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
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

/-! ## Section 2: Abstract Statement-List Execution Contract (`SymEvalStmtsSoundHyp`) -/

section SymEvalStmtSoundInterface

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Abstract Wave-3C body-execution contract (proved by `M59..M63` for arbitrary
    `SymEvalStmtsCharon` derivations), decoupling `M65` (`FnSoundDropGlue`) cleanly from `M59..M64`
    so all Wave-3C leaves elaborate in parallel. -/
def SymEvalStmtsSoundHyp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel) : Prop :=
  ∀ (ci : AstCallerInfo T ac)
    (fr₀ : StackFrame (BasicMem T))
    (st₀ : AstState T ac ci ac.sb.body.statements)
    (Ω₀ Ω_end : SymState)
    (env₀ : SymExecEnv sc.ctx)
    (it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx)))
    (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hcallees : CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv callees),
    ac.krate = krate →
    ac.fd = fd →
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
      Ω₀ ac.sb.body.statements (SymPost.ofRet Ω_end) it →
    StateWF krate sc.opaqueAdts sc.ext Ω₀ →
    sc.MSpecs = MSpecs →
    (∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝) →
    □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv -∗
    CharonStateInterp sc ci.γt ci.γf fr₀ Ω₀ env₀ -∗
    NaPool ci.γt (↑unsyncN) -∗
    wpWith (MSpecs ci.γt) ⊤ TermPost (it env₀) Φ_ex -∗
    (∀ (fr_end : StackFrame (BasicMem T)) (deadRest : List MiniRust.LLBC.Statement)
       (st_ret : AstState T ac ci (.Return :: deadRest)) (env_end : SymExecEnv sc.ctx)
       (laPost_r : LAstPost T GF),
      ⌜st_ret.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                     state := .Enabled, unwind_payloads := ci.up } ∧
        fr_end.func = ac.mfn ∧ LLBC.IrisExt.specMapSorted fr_end.locals⌝ -∗
      CharonStateInterp sc ci.γt ci.γf fr_end Ω_end env_end -∗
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
    sc.env.hκ.toInstCtx.resolvePoly? pty₀ false 64 = .ok rty₀ ∧ rty₀.ty = MiniRust.unitTy
  hlocalDead : ∀ x τ_d, x ≠ 0 → x ≠ 1 → Ω₀.getLocal? x = some (.dead τ_d) →
    ∃ τ_x pty_x, sc.localTy? x = some τ_x ∧ sc.localPty? x = some pty_x
  hargGt1    : sc.argCount = 1
  hext       : sc.ext = { mutLoans := [ptrLoan] }
  Γ₀         : SymValTypedEnv T GF Eff pc
  Γ_symB₀    : SymBValEnv
  env₀       : SymExecEnv sc.ctx
  hio        : env₀.innerOrigin = id
  hbacks     : env₀.backs = (fun _ _ => pure (SlotValMap.empty sc.ctx))
  a_l1       : sc.ctx.carrier ty
  hrel_a     : ∀ hres : sc.env.resolve? ty = some H, sc.bridge.rel ty H hres a_l1 a
  heval      : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₀ env₀.vals v_init ty a_l1
  hanons     : Ω₀.anons = ∅
  hstat      : Ω₀.staticLoans = ∅
  habs       : Ω₀.abs = []
  hdeadRest  : ∀ x, x ≠ 0 → x ≠ 1 → ∀ s, Ω₀.getLocal? x = some s → ∃ τ, s = .dead τ
  hvalWF     : ValWF krate false v_init false
  hnoLB      : v_init.hasLoans = false ∧ v_init.hasBorrows = false
  huniqSym   : (symsInVal v_init).Nodup
  hallLoans  : ∀ ℓ ∈ Ω₀.allLoans, env₀.innerOrigin ℓ ∈ env₀.usedOrigins
  hraw_own   : ∀ γt p_loc,
    live_place_pts T pc.env p_loc (.own 1) (.Ptr p.ptr) (.Ptr (.Raw mk)) ⊢@{IProp GF}
      ownValPlace sc.env.hκ.toInstCtx γt p_loc cfg.rawPtrPty (.rawPtr p.ptr)
  hcoh       : ∀ (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan),
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω₀ Γ₀ Γ_symB₀ S L env₀
  hvalFrac   : ∀ (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (F_1 : BorShrFracMap) (v_llbc : LLBCVal),
    H.ownRel γt a v_llbc ⊢@{IProp GF}
      OwnValLoanFrac sc.env L Γ₀ Γ_symB₀ S γt F_1 v_init ty v_llbc

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Permanent frame-slot deletion/extraction inside `LUpd1`: removes `loc` from `LLBCFrame` and
    yields `locCells κ γt loc ⟨pty, v⟩`. -/
theorem lupd1_extract_delete_loc {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) {E F : CoPset} (loc : RtLoc) (pty : PolyTyId) (v : LLBCVal) :
    locOwn (GF := GF) γf loc pty v ⊢@{IProp GF}
      LUpd1 κ γt γf E F (locCells κ γt loc ⟨pty, v⟩) := by
  unfold LUpd1 LUpd LLBCFrame locOwn
  iintro Hfrag ⟨%Ω, Hauth, Hcells⟩ Hpool
  icases frameMap_lookup $$ Hauth Hfrag with %hget
  icases (ownFrameCells_delete κ γt hget).mp $$ Hcells with ⟨Hcell, Hrest⟩
  imod frameMap_delete loc ⟨pty, v⟩ $$ Hauth Hfrag with Hauth'
  imodintro
  isplitl [Hauth' Hrest]
  · iexists (Iris.Std.delete Ω loc)
    iframe Hauth' Hrest
  · iframe Hpool Hcell

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Open `LLBCFrame` for any fresh stack slot `id ∉ allocIdsOf Ω` as an Iris accessor,
    returning persistent `alloc_info` witnesses for currently live `.alloc` slots. -/
theorem lupd1_open_for_fresh_stack_slot {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) :
    LLBCFrame κ γt γf ⊢@{IProp GF}
      ∃ Ω : RtLocMap GhostSlotVal,
        ([∗list] id' ∈ allocIdsOf Ω, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') ∗
        (∀ (id : AllocId) (ba : Address) (sz : Size) (al : Align)
           (pty : PolyTyId) (rty : ResolvedTy) (v : LLBCVal),
          ⌜id ∉ allocIdsOf Ω ∧ κ.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al)⌝ -∗
          stackSlotTok T id .Stack ba sz al -∗
          ownValPlace κ γt (stackPlace id ba) pty v ==∗
            LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf (.alloc id) pty v) :=
  LLBCFrame.open_for_fresh_stack_slot κ γt γf

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Insert a ZST stack slot (`sz.bytesNat = 0`) into `LLBCFrame` inside `LUpd1`. -/
theorem lupd1_insert_stack_slot_zst {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) {E F : CoPset} (id : AllocId) (ba : Address)
    (sz : Size) (al : Align) (pty : PolyTyId) (rty : ResolvedTy)
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hz : sz.bytesNat = 0) :
    stackSlotTok T id .Stack ba sz al -∗
      live_place_pts_uninit T pc.env (stackPlace id ba) (.own 1) rty.ty -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty .bot) := by
  unfold LUpd1 LUpd
  iintro Htok Huninit Hframe Hpool
  ihave Hup := LLBCFrame.register_stack_slot_zst κ γt γf hres hlay hz $$ Htok Huninit Hframe
  imod Hup with ⟨Hframe', Hown⟩
  imodintro; iframe Hframe' Hpool Hown

private theorem symValCtx_plug_hasLoans_true (C : SymValCtx) :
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

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem dropGlue_rootLoanMapInj {krate : Crate} {fd : FunDecl}
    {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal} {Ω₀ : SymState}
    {H : HiTyRel T GF Eff pc} {mk : PointerMetaKind} {p : MrPlace} {a : H.HiTy}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (init : DropGlueEntryInit sc ty ptrLoan v_init Ω₀ H mk p a)
    (hinit : InitSymDropGlue ty ptrLoan v_init Ω₀)
    (ℓ_phys : LLBC.Loan)
    (hnotStat : ℓ_phys ∉ sc.sglob.entries.map (·.staticLoan)) :
    RootLoanMapInj sc.ext Ω₀ sc.sglob (fun ℓ => if ℓ == ptrLoan then ℓ_phys else ℓ) := by
  have hphys_only : ∀ ℓ, IsPhysicalRootLoan sc.ext Ω₀ ℓ → ℓ = ptrLoan := by
    intro ℓ hp
    rcases hp with ⟨h, snap, hr⟩ | hst | ⟨h, ty', hr⟩ | ⟨_, A, hA, _⟩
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
                exact symValCtx_plug_hasLoans_true C' (by simp [SymVal.hasLoans])
              rw [hno] at hsub; cases hsub
            | _ => simp [SymValCtx.extract?] at hr
          · obtain ⟨τ, hτ⟩ := init.hdeadRest x h0 h1 _ hx; cases hτ
      | anonHole u C => simp only [SymHole.read?, SymState.getAnon?, init.hanons, Std.ExtTreeMap.getElem?_empty] at hr; cases hr
    · simp only [SymState.getStaticLoan?, init.hstat] at hst; cases hst
    · cases h with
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
                exact symValCtx_plug_hasLoans_true C' (by simp [SymVal.hasLoans])
              rw [hno] at hsub; cases hsub
            | _ => simp [SymValCtx.extract?] at hr
          · obtain ⟨τ, hτ⟩ := init.hdeadRest x h0 h1 _ hx; cases hτ
      | anonHole u C => simp only [SymHole.read?, SymState.getAnon?, init.hanons, Std.ExtTreeMap.getElem?_empty] at hr; cases hr
    · rw [init.habs] at hA; cases hA
  refine ⟨fun ℓ ty' hst => by simp [SymState.getStaticLoan?, init.hstat] at hst, ?_, ?_⟩
  · intro ℓ₁ ℓ₂ h1 h2 _
    rw [hphys_only ℓ₁ h1, hphys_only ℓ₂ h2]
  · intro ℓ hhost e he heq
    have hp : IsPhysicalRootLoan sc.ext Ω₀ ℓ := by
      rcases hhost with hs | hm | ⟨hmut, A, hA, hrest⟩
      · exact .inl hs
      · exact .inr (.inr (.inl hm))
      · rw [init.habs] at hA; cases hA
    have rflℓ := hphys_only ℓ hp
    subst rflℓ
    simp only [beq_self_eq_true, ↓reduceIte] at heq
    exact hnotStat (heq ▸ List.mem_map.mpr ⟨e, he, rfl⟩)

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
    `H.ownHiPlace γt p a v`, and `PlaceInboundsFor H p` into `CharonStateInterp sc γt γf fr₀ Ω₀ env₀`. -/
def DropGlueEntryInterpHyp
    {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (ty : SymTy) (ptrLoan : LLBC.Loan) (v_init : SymVal) (Ω₀ : SymState)
    (H : HiTyRel T GF Eff pc) (mk : PointerMetaKind) (p : MrPlace) (a : H.HiTy) : Type 2 :=
  Σ (init : DropGlueEntryInit sc ty ptrLoan v_init Ω₀ H mk p a),
    PLift (∀ (γt : LLBCThreadId) (γf : GName) (E F : CoPset)
      (fr₀ : StackFrame (BasicMem T))
      (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × _root_.MiniRust.Ty)) (v_llbc : LLBCVal),
      args = [(.Ptr p.ptr, .Ptr (.Raw mk))] →
      PlaceMetaOkFor mk p →
      p.aligned = true →
      p.ptr.thin_pointer.addr ≠ 0 →
      fr₀.func = ac.mfn →
      List.Perm fr₀.locals.entries ((ac.mfn.ret, ret_ptr) :: ac.mfn.args.zip arg_ptrs) →
      LLBC.IrisExt.specMapSorted fr₀.locals →
      live_frame_ret_pts T pc.env fr₀ ret_ptr MiniRust.unitTy -∗
      live_frame_args_pts T pc.env fr₀ ac.mfn.args arg_ptrs args -∗
      H.ownHiPlace γt p a v_llbc -∗
      PlaceInboundsFor H p -∗
      LUpd1 ac.κ γt γf E F (CharonStateInterp sc γt γf fr₀ Ω₀ init.env₀))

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

/-- End-to-end Wave-3C soundness theorem for `<Ty as Destruct>::drop_glue(*mut Ty)` (`M65`):
    given `BorrowChecksDropGlue` (`bc`), entry initialization (`hEntry`), statement-list
    soundness (`hStmts`), and exit teardown (`hExit`), proves `lfn_wp` for `dropGlueFnSpec`
    (handling both sized `live_place_pts_uninit` and unsized `[T]` `live_typed_slice_pts_uninit`
    via `cfg.H_ty.deinitPlace p`). -/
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
    (hbacks : env₀.backs = fun _ _ => pure (SlotValMap.empty sc_ctx))
    (heval : EvalSymVal krate opaqueAdts' sc_ctx sglobSig' Ω₀ env₀.vals v_init ty a_l1)
    (h_car_eq : stdCtx.carrier ty = evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap 64)
    (h_cast_eq : sc_ctx.carrier ty = evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap 64)
    (hmodel : ∀ (a_self : stdCtx.carrier ty) (env0 : SymExecEnv stdCtx),
      env0.innerOrigin = id →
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
  exact hmodel a_l1 env₀ hio hbacks heval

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
    (hac_krate : ac.krate = krate) (hac_fd : ac.fd = fd)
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
  iapply (lfn_wp_of_AstFun_ctx ac TermPost (dropGlueFnSpec pc MSpecs TermPost H mk p a Ψ)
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
  iintro %fr₀ %st₀ %⟨hth0, hfr0_func, hfr0_pop, hfr0_ex, hperm0, hsort0, _⟩ Hret0 Hargs0 HtokRet _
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
      init.hio init.hbacks init.heval rfl
      (by unfold ValidHiInst.stdCtx PolyTyCtx.carrier at *; rw [hsc_ctx, hcallees.hstd]; rfl)
      (fun a_self env0 hio0 hbacks0 hev0 => hmodel a_self env0 hio0 hbacks0 hev0)
    refine (congrArg (fun q => dropModel hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts
      (cast q init.a_l1)) (Subsingleton.elim _ _)).trans (hd.trans ?_)
    exact congrArg (_ >>= ·) (funext fun ex => by cases ex <;> rfl)
  have hwf₀ : StateWF krate sc.opaqueAdts sc.ext bc.Ω₀ := by
    rw [init.hext]
    exact StateWF.of_initSymDropGlue bc.hinit init.hanons init.hstat init.habs init.hdeadRest
      init.hvalWF init.hnoLB init.huniqSym
  iapply last_lupd'
  ihave Hcsi_upd := hmkEntry ci.γt ci.γf ⊤ ci.entryMask fr₀ ret_ptr arg_ptrs
    [(.Ptr p.ptr, .Ptr (.Raw mk))] v_hi rfl hmeta hal_p haddr_p hfr0_func hperm0 hsort0
    $$ Hret0 Hargs0 Hhi Hinb
  iapply (LUpd_mono ac.κ ci.γt ci.γf) $$ [Hpool Hwp_drop HtokRet] Hcsi_upd
  iintro Hcsi0
  let it_sc : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx)) :=
    fun env => cast (by rw [hstd_raw]) (it_body (cast (by rw [← hstd_raw]) env))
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
        ac.sb.argCount bc.Ω₀ ac.sb.body.statements (SymPost.ofRet Ω_end) it_sc := by
    have hac_sb : ac.sb = bc.sb := by
      have h1 := ac.hsb; rw [hac_fd, bc.hsb] at h1; exact (Option.some.inj h1).symm
    rcases sc with ⟨_, _, _, _, sc_ctx, _, _, sc_sglobSig, _⟩
    dsimp only at hstd_raw hsc_sglob hsc_opaque
    cases hstd_raw; cases hsc_sglob
    simpa [ValidHiInst.stdCtx, it_sc, hac_krate, hac_fd, hac_sb, hsc_opaque] using hsymEval
  let Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF := fun ex =>
    wpWith (MSpecs ci.γt) ⊤ TermPost
      (match ex with
       | .ret _ => pure ()
       | _ => Aeneas.ITree.ub "non-return exit in drop_glue") Ψ
  irevert Hwp_drop; rw [hit_eq]; iintro Hwp_drop
  ihave Hwp_split := wpWith_bind_inv (it_sc init.env₀)
    (fun | SymExitVal.ret _ => pure () | _ => Aeneas.ITree.ub "non-return exit in drop_glue") Ψ $$ Hwp_drop
  iapply (hStmts ci fr₀ st₀ bc.Ω₀ Ω_end init.env₀ it_sc Φ_ex hsc_ctx hcallees
    hac_krate hac_fd hsc_κ hsymEval_sc hwf₀ hsc_mspecs hNoUb) $$ Hcrate Hcsi0 Hpool Hwp_split
  · iintro %fr_end %deadRest %st_ret %env_end %laPost_r %⟨hth_ret, hfr_end_func, hfr_end_sort⟩ Hcsi_end Hpool_end Hwp_ret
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
        hfr_end_func hfr_end_sort hfin init.hdropRoot hsc_κ $$ Hcsi_end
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
    (hac_krate : ac.krate = krate) (hac_fd : ac.fd = fd)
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
  dropGlue_fn_sound bc sc ac tbl MSpecs TermPost hNoUb fnEnv hvalid e.H e.metaKind p a Ψ
    hac_krate hac_fd hsc_ctx hsc_opaque hsc_sglob hsc_κ hsc_mspecs hcallees
    hmfn_ret hargLoc hwf_ptr hres_ty hdrop_eq hEntry hStmts hExit

end DropGlueSound

end Aeneas.IrisWP
