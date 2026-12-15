/-
  Wave-3C Phase-2 Concrete Entry Decomposition, Borrow-Bearing Return Extraction,
  Concrete DAG `hin_bridge`s, & Exit Assembly (`Aeneas.IrisWP.FnSoundInitAndFinalExit`,
  Milestone `M64` Part 3 / `[P2-B1]`).

  Imports `FnSoundInitAndFinal` (`FnSoundInitAndFinal_p2_stage.lean`) and `FnSoundTop`
  (`FnSoundTop_p2_stage.lean`), keeping every M64 module `≤ 3,350` LoC with zero `sorry`s:
  - **Section 1**: Concrete `AstEntryDerefAll`, `InitArgDecompSpec` entry decomposition (`[P1-4]`,
      `[P2-B1]`, `[P2-2]` `OwnCallArgs → InitArgDecompSpec` adapter).
  - **Section 2**: Concrete borrow-bearing & structural `ownCallValCore` return extractors (`[P1-5]`,
      `[P2-1]`: borrow-free, `.pattern`, sized/unsized `&'a mut T`, sized/unsized `&'a T`, `.box`,
      nested `&'a mut`, and structural `ownCallValCore` / `ownCallValListCore` builders).
  - **Section 3**: Concrete `writeSlotKeysRightProd` / `readSlotKeysRightProd?` ↔ `WireSlotBag`
      bridges (`finalSymDag_main_hin_bridge_of_wire`, `finalSymDag_pipe_hin_bridge_of_wire`,
      `finalSymDag_{main,pipe}_wireRoute_of_entries`), concrete `ShrReturnWands`, and direct
      `FnSoundTop.FnInitAndFinalHyp` construction (`mkFnInitAndFinalHyp`, `[P1-6]`).
  - **Section 4**: Silent kernel sanity canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.FnSoundInitAndFinal
import Proofs.Aeneas.IrisWP.FnSoundTop
import Proofs.LLBC.ValOwnFix
import Proofs.LLBC.LivePlaceWP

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

/-! ## Section 1: Concrete `AstEntryDerefAll` & `InitArgDecompSpec` Entry Bridge (`[P2-B1]`) -/

section ConcreteEntryDecomp

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Frame-preserving `AstEntryDerefAll` witness for a single `(loc, (mv, arg_ty))` entry
    within `D := OwnCallArgs ...`. -/
def EntryArgDerefClause (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (mfn : Function) (D : IProp GF)
    (loc : LocalName) (mv : MrValue) (arg_ty : _root_.MiniRust.Ty) : Prop :=
  ∃ callee_ty : _root_.MiniRust.Ty,
    mfn.locals.get loc = some callee_ty ∧
    callee_ty.Wf T pc.env.prog ∧
    arg_ty = callee_ty ∧
    (callee_ty.hasNoSafePtrs = true ∨
      (D ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang mv callee_ty).run) @>
        langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}))

omit [LLBCBaseGS GF] in
/-- Convert pointwise `EntryArgDerefClause` across `locs.zip args` directly into `AstEntryDerefAll`. -/
theorem astEntryDerefAll_of_clauses (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (mfn : Function) (D : IProp GF) :
    ∀ (locs : List LocalName) (args : SpecList (MrValue × _root_.MiniRust.Ty)),
      args.length = locs.length →
      (∀ loc mv arg_ty, (loc, (mv, arg_ty)) ∈ locs.zip args →
        EntryArgDerefClause pc TermPost tid mfn D loc mv arg_ty) →
      AstEntryDerefAll pc TermPost tid mfn D locs args
  | [], [], _, _ => by simp [AstEntryDerefAll]
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _ => by simp at hlen
  | loc :: locs, (mv, arg_ty) :: rest, hlen, hcl => by
    obtain ⟨callee_ty, hmfn, hwf, heq, hsafe⟩ := hcl loc mv arg_ty (.head _)
    exact ⟨callee_ty, hmfn, hwf, heq, hsafe,
      astEntryDerefAll_of_clauses pc TermPost tid mfn D locs rest (Nat.succ.inj hlen)
        (fun l v t hm => hcl l v t (.tail _ hm))⟩

/-- Discharge `WPi (checkValueDerefLang mv ty)` for any `OwnBorrowFreeArg` leaf while preserving
    the exact `OwnBorrowFreeArg` resource (`H_τ.hiOwnVal_acc_deref` + `H_τ.hi_check_deref`). -/
theorem ownBorrowFreeArg_checkValueDeref
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (γt : LLBCThreadId)
    (τ : SymTy) (a_l1 : ctx.carrier τ) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) :
    OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang mv ty_mr).run) @>
        langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
        {{ fun () => OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr }} := by
  cases hres : env.resolve? τ with
  | none =>
    have hbf : OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr = iprop(⌜False⌝) := by
      unfold OwnBorrowFreeArg
      split <;> rename_i heq
      · rfl
      · rw [hres] at heq; cases heq
    rw [hbf]
    iintro %hf; exact False.elim hf
  | some H =>
    have hbf : OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr =
        iprop(∃ a_hi : H.HiTy,
          ⌜ty_mr = H.semInterp.resolvedTy.ty ∧ bridge.rel τ H hres a_l1 a_hi⌝ ∗
          H.hiOwnVal γt a_hi mv) := by
      unfold OwnBorrowFreeArg
      split <;> rename_i heq
      · rw [hres] at heq; cases heq
      · cases Option.some.inj (hres.symm.trans heq); rfl
    rw [hbf]
    iintro ⟨%a_hi, %⟨hty, hbr⟩, Hown⟩
    rw [hty]
    icases H.hiOwnVal_acc_deref γt a_hi mv $$ Hown with ⟨Htok, Hback⟩
    ihave Hdf := H.hi_check_deref (threadWP pc.env TermPost) ⊤ tid mv $$ Htok
    iapply wpi_wand $$ Hdf [Hback]
    iintro %u Htok'; cases u
    iexists a_hi; isplitr; · ipureintro; exact ⟨rfl, hbr⟩
    iapply Hback; iexact Htok'

/-- Concrete `checkValueDerefLang` proof for a mutable borrow argument `(&'ρ mut innerTy)` with
    `!innerTy.hasBorrows`, given `H_in.ownHiPlace ∗ PlaceInboundsFor H_in` and sized `H_in`
    (`hi_load_val` + `iwp_checkValueDerefLang_ptr_live` + `wpi_fupd` + `hi_store_val`). -/
theorem mutBorrowBind_checkValueDeref
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (γt : LLBCThreadId)
    (H_in : HiTyRel T GF Eff pc) (p : MrPlace) (a_hi : H_in.HiTy) (v_in : LLBCVal)
    (pt : PointeeInfo) (sz : Size) (al : Align)
    (hlay : H_in.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al))
    (hsz_comp : pc.env.computeSize pt.layout p.ptr.metadata = .ret sz) :
    H_in.ownHiPlace γt p a_hi v_in ∗ PlaceInboundsFor H_in p ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p.ptr) (.Ptr (.Ref .Mutable pt))).run) @>
        langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
        {{ fun () => iprop((∃ v', H_in.ownHiPlace γt p a_hi v') ∗ PlaceInboundsFor H_in p) }} := by
  have hsized : H_in.semInterp.resolvedTy.pointee.layout.isSized = true := by
    have hl := H_in.semInterp.tyWf.layout_eq
    rw [hlay] at hl; rw [Option.some.inj hl.symm]; rfl
  iintro ⟨Hown, #Hinb⟩
  irevert Hown; unfold HiTyRel.ownHiPlace; iintro Hown
  icases (H_in.hi_load_val γt p a_hi v_in hsized) $$ Hown with ⟨%mv, Hpts, _, Hval⟩
  ihave #Hinb_l := PlaceInboundsFor_sized_live hlay $$ Hinb
  have hsp : (PtrType.Ref .Mutable pt).safePointee = some pt := rfl
  ihave Hdf := iwp_checkValueDerefLang_ptr_live (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤)
    pc.env p (.own 1) mv H_in.semInterp.resolvedTy.ty (.Ref .Mutable pt) pt sz al hsp hsz_comp hlay
    $$ [Hpts]
  · iframe Hpts Hinb_l
  iapply wpi_fupd
  iapply wpi_wand $$ Hdf [Hval]
  iintro %u Hpts'; cases u
  imod H_in.hi_store_val γt p a_hi mv ⊤ hsized CoPset.subseteq_top $$ [Hpts' Hval] with ⟨%v', Hown'⟩
  · iframe Hpts' Hval
  imodintro; isplitl [Hown']; · iexists v'; iexact Hown'
  · iexact Hinb

/-- Concrete `checkValueDerefLang` proof for an unsized or general mutable borrow argument
    (e.g. `&'ρ mut [T]`) given a `ptr_inbounds_alive` accessor `hMutDeref` (`[P3-2]`). -/
theorem mutBorrowBind_inbounds_checkValueDeref
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (γt : LLBCThreadId)
    (H_in : HiTyRel T GF Eff pc) (p : MrPlace) (a_hi : H_in.HiTy) (v_in : LLBCVal)
    (pt : PointeeInfo) (sz : Size)
    (hsp : (PtrType.Ref .Mutable pt).safePointee = some pt)
    (hsz_comp : pc.env.computeSize pt.layout p.ptr.metadata = .ret sz)
    (hMutDeref : H_in.ownHiPlace γt p a_hi v_in ∗ PlaceInboundsFor H_in p ⊢@{IProp GF}
      ∃ dq : DFrac, ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq ∗
        (ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq -∗
          H_in.ownHiPlace γt p a_hi v_in ∗ PlaceInboundsFor H_in p)) :
    H_in.ownHiPlace γt p a_hi v_in ∗ PlaceInboundsFor H_in p ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p.ptr) (.Ptr (.Ref .Mutable pt))).run) @>
        langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
        {{ fun () => iprop(H_in.ownHiPlace γt p a_hi v_in ∗ PlaceInboundsFor H_in p) }} := by
  apply iwp_checkValueDerefLang_ptr (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid
    pc.env p.ptr (.Ref .Mutable pt)
  iintro Hown
  icases hMutDeref $$ Hown with ⟨%dq, Hpi, Hback⟩
  ihave Hdf := iwp_checkPtrDerefLang_inbounds_alive (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤)
    pc.env p.ptr (.Ref .Mutable pt) pt sz dq hsp hsz_comp $$ Hpi
  iapply wpi_wand $$ Hdf [Hback]
  iintro %u Hpi'; cases u
  iapply Hback; iexact Hpi'

/-- Concrete `checkValueDerefLang` proof for an immutable shared borrow argument `(&'ρ innerTy)`
    given a shared-place `ptr_inbounds_alive` accessor `hShrDeref`. -/
theorem shrBorrowBind_checkValueDeref
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (γt : LLBCThreadId)
    (b : ShrPlaceBind T GF Eff pc) (pt : PointeeInfo) (sz : Size)
    (hsp : (PtrType.Ref .Immutable pt).safePointee = some pt)
    (hsz_comp : pc.env.computeSize pt.layout b.place.ptr.metadata = .ret sz)
    (hShrDeref : b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗ PlaceInboundsFor b.H_in b.place ⊢@{IProp GF}
      ∃ dq : DFrac, ptr_inbounds_alive T b.place.ptr.thin_pointer sz.bytes dq ∗
        (ptr_inbounds_alive T b.place.ptr.thin_pointer sz.bytes dq -∗
          b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗ PlaceInboundsFor b.H_in b.place)) :
    b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗ PlaceInboundsFor b.H_in b.place ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr b.place.ptr) (.Ptr (.Ref .Immutable pt))).run) @>
        langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
        {{ fun () => iprop(b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗ PlaceInboundsFor b.H_in b.place) }} := by
  apply iwp_checkValueDerefLang_ptr (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid
    pc.env b.place.ptr (.Ref .Immutable pt)
  iintro Hshr
  icases hShrDeref $$ Hshr with ⟨%dq, Hpi, Hback⟩
  ihave Hdf := iwp_checkPtrDerefLang_inbounds_alive (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤)
    pc.env b.place.ptr (.Ref .Immutable pt) pt sz dq hsp hsz_comp $$ Hpi
  iapply wpi_wand $$ Hdf [Hback]
  iintro %u Hpi'; cases u
  iapply Hback; iexact Hpi'

/-- `[P2-2]` Thin constructor wrapping a concrete `OwnCallArgs → |==> CharonStateInterpBody`
    derivation into `InitArgDecompSpec`. -/
noncomputable def initArgDecompSpec_of_concrete
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (F_mask : CoPset) (callee_ret_ty : _root_.MiniRust.Ty)
    (initRes : InitSymResult) (binds : AeneasCallBinds T GF Eff pc sc.ctx initRes.info)
    (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty)
    (pinBindsInv : (LLBC.Loan → LLBC.Loan) → ShrLoanPin T GF Eff pc → SlotResMap sc.ctx GF →
      List LLBC.Loan → IProp GF := fun _ _ _ _ => iprop(emp))
    (hBuild :
      sc.sglob.inv ∗
      OwnCallArgs sc.env sc.ctx sc.bridge opaqueSpec binds γt args ∗
      frameMapAuth (GF := GF) γf (∅ : RtLocMap GhostSlotVal) ∗
      ownFrameCells sc.env.hκ.toInstCtx γt (∅ : RtLocMap GhostSlotVal) ∗
      live_frame_ret_pts T pc.env fr (fr.locals.get fr.func.ret |>.getD default) callee_ret_ty ∗
      live_frame_args_pts T pc.env fr fr.func.args (fr.func.args.filterMap fr.locals.get) args ⊢@{IProp GF}
        |==> ∃ (Ω_rt : RtLocMap GhostSlotVal) (pack : InitSymPack sc γt initRes binds),
          ⌜CharonFnExtPinInv sc γt initRes pack.L₀ pack.S₀ pack.slotRes₀
              pack.initOutShrPhysLoans initRes.state pack.env₀ pack.wit₀⌝ ∗
          frameMapAuth (GF := GF) γf Ω_rt ∗
          ownFrameCells sc.env.hκ.toInstCtx γt Ω_rt ∗
          LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ F_mask
            (iprop(CharonStateInterpBody sc γt γf fr initRes.state pack.env₀ pack.wit₀
                (charonExtPinHook sc γt initRes pack.L₀ pack.S₀ pack.slotRes₀ pack.initOutShrPhysLoans) ∗
              pinBindsInv pack.L₀ pack.S₀ pack.slotRes₀ pack.initOutShrPhysLoans))) :
    InitArgDecompSpec sc γt γf fr F_mask callee_ret_ty initRes binds args opaqueSpec pinBindsInv :=
  ⟨hBuild⟩

/-- Concrete entry initialization theorem (`[P1-4]` + `[P2-B1]`): allocates `(Ω_rt, pack)`
    inside `|==>` via `InitArgDecompSpec` and `initSymDag_stateInterp_init`, matching
    `FnSoundTop.FnInitAndFinalHyp.entryInit` (`extPin` + `extStable`) 1-for-1! -/
theorem fnInit_entryInit_of_decomp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (opaqueAdts : List TypeDeclId) (initRes : InitSymResult)
    (sc : CharonStateCtx T GF Eff pc krate fd) (ac : AstFunCtx T GF pc SemCtx.empty)
    (TermPost : TerminationInfo → IProp GF) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsc_ctx : sc.ctx = hvalid.ctx) (hstd : hvalid.ctx = hvalid.stdCtx)
    (hsc_κ : sc.env.hκ.toInstCtx = ac.κ) (hScOpaque : sc.opaqueAdts = opaqueAdts)
    (hext_sc : sc.ext = ExtSigEnv.ofInitEntries initRes.info initRes.extEntries initRes.extEntriesPipe)
    (hEnv : HiEnvEraseCoherent sc.env sc.ctx sc.bridge)
    (hScEnv : HEq sc.env hvalid.env) (hScBridge : HEq sc.bridge hvalid.bridge)
    (hScSglob : HEq sc.sglobSig (l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
    {extStable : CharonExtPinHook T GF sc → Prop}
    (extPin : AstCallerInfo T ac → AeneasCallBinds T GF Eff pc hvalid.ctx info →
      CharonExtPinHook T GF sc → IProp GF)
    (pinBindsInv : (LLBC.Loan → LLBC.Loan) → ShrLoanPin T GF Eff pc → SlotResMap sc.ctx GF →
      List LLBC.Loan → IProp GF := fun _ _ _ _ => iprop(emp))
    (ci : AstCallerInfo T ac)
    (ret_ptr : ThinPointer (BasicProvenance Unit))
    (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (hinit : InitSymDag krate fd aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
      initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state)
    (hDerefAll : AstEntryDerefAll pc TermPost ci.tid ac.mfn
      (OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds ci.γt args)
      ac.mfn.args args)
    (hMkDecomp : ∀ (fr0 : StackFrame (BasicMem T)),
      let hieq : initRes.info = info :=
        Option.some.inj ((fn_initSymDag_inferSigSlots_eq hinit).symm.trans hinf)
      let binds_sc : AeneasCallBinds T GF Eff pc sc.ctx initRes.info :=
        cast (by rw [hsc_ctx, hieq]) binds
      fr0.func = ac.mfn →
      fr0.locals.get ac.mfn.ret = some ret_ptr →
      InitArgDecompSpec sc ci.γt ci.γf fr0 ci.entryMask ci.callee_ret_ty initRes binds_sc args
        opaqueSpec pinBindsInv)
    (hExtPinIntro : ∀ L₀ S₀ slotRes₀ initOutShrPhysLoans,
      let extHook := charonExtPinHook sc ci.γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      extStable extHook ∧
      (pinBindsInv L₀ S₀ slotRes₀ initOutShrPhysLoans ⊢@{IProp GF} extPin ci binds extHook))
    (hFr0_loc_eq : ∀ (fr0 : StackFrame (BasicMem T)),
      fr0.func = ac.mfn →
      List.Perm fr0.locals.entries ((ac.mfn.ret, ret_ptr) :: ac.mfn.args.zip arg_ptrs) →
      LLBC.IrisExt.specMapSorted fr0.locals →
      (∀ (d : ThinPointer (BasicProvenance Unit)), (fr0.locals.get fr0.func.ret |>.getD d) = ret_ptr) ∧
      fr0.locals.get ac.mfn.ret = some ret_ptr)
    (hPermFilterMap : ∀ (fr0 : StackFrame (BasicMem T)),
      fr0.func = ac.mfn →
      List.Perm fr0.locals.entries ((ac.mfn.ret, ret_ptr) :: ac.mfn.args.zip arg_ptrs) →
      LLBC.IrisExt.specMapSorted fr0.locals →
      fr0.func.args.filterMap fr0.locals.get = arg_ptrs) :
    ⊢@{IProp GF}
      OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds ci.γt args -∗
      sc.sglob.inv -∗
      ∃ D : IProp GF,
        ⌜AstEntryDerefAll pc TermPost ci.tid ac.mfn D ac.mfn.args args⌝ ∗
        D ∗
        (∀ (fr0 : StackFrame (BasicMem T))
           (st0 : AstState T ac ci ac.sb.body.statements),
          ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
            fr0.func = ac.mfn ∧
            fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
            fr0.extra = () ∧
            List.Perm fr0.locals.entries ((ac.mfn.ret, ret_ptr) :: ac.mfn.args.zip arg_ptrs) ∧
            LLBC.IrisExt.specMapSorted fr0.locals ∧
            (∀ l p, fr0.locals.get l = some p →
              ∃ lid pty, (lid, pty) ∈ ac.pf.locals ∧ l = ⟨mkName lid⟩)⌝ -∗
          AstEntryFrame ac ci ∅ -∗
          live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
          live_frame_args_pts T pc.env fr0 ac.mfn.args arg_ptrs args -∗
          D -∗
          |==> ∃ (Ω_rt : RtLocMap GhostSlotVal) (env₀ : SymExecEnv sc.ctx)
              (extHook : CharonExtPinHook T GF sc),
            ⌜let env₀_v : SymExecEnv hvalid.ctx := cast (by rw [hsc_ctx]) env₀
             let hieq : initRes.info = info :=
               Option.some.inj ((fn_initSymDag_inferSigSlots_eq hinit).symm.trans hinf)
             extStable extHook ∧
             env₀_v.innerOrigin = id ∧
             env₀_v.usedOrigins = initRes.state.allLoans ∧
             env₀_v.backs = initParamBacks hvalid.ctx initRes ∧
             InitParamEnv krate opaqueAdts hvalid.ctx
               (hstd.symm ▸ l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
               initRes.state initRes.info initRes.paramVals
               (cast (by rw [hieq]) binds.a_args)
               env₀_v.vals⌝ ∗
            AstEntryFrame ac ci Ω_rt ∗
            LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask
              (iprop(CharonStateInterp sc ci.γt ci.γf fr0 initRes.state env₀ extHook ∗
                extPin ci binds extHook))) := by
  let hieq : initRes.info = info :=
    Option.some.inj ((fn_initSymDag_inferSigSlots_eq hinit).symm.trans hinf)
  let binds_sc : AeneasCallBinds T GF Eff pc sc.ctx initRes.info :=
    cast (by rw [hsc_ctx, hieq]) binds
  have hinit_sc : InitSymDag krate fd sc.ctx.aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
      initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state := by
    have h1 : sc.ctx.aliasFuel = aliasFuel := by rw [hsc_ctx, hstd]; rfl
    rw [h1]; exact hinit
  iintro Hargs #Hsglob
  iexists (OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds ci.γt args)
  isplitr; · ipureintro; exact hDerefAll
  isplitl [Hargs]; · iexact Hargs
  iintro %fr0 %st0 %⟨_, hfn0, _, _, hperm0, hsort0, _⟩ Hef0 Hret0 Hargs0 HcallArgs
  obtain ⟨hfr_getD, hfr_some⟩ := hFr0_loc_eq fr0 hfn0 hperm0 hsort0
  have hargs_fm := hPermFilterMap fr0 hfn0 hperm0 hsort0
  let dec := hMkDecomp fr0 hfn0 hfr_some
  have hret_pts_eq :
      live_frame_ret_pts (GF := GF) T pc.env fr0 (fr0.locals.get fr0.func.ret |>.getD default) ci.callee_ret_ty =
      live_frame_ret_pts (GF := GF) T pc.env fr0 ret_ptr ci.callee_ret_ty := by
    rw [hfr_getD default]
  have hargs_sc :
      OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds ci.γt args =
      OwnCallArgs sc.env sc.ctx sc.bridge opaqueSpec binds_sc ci.γt args := by
    cases hvalid; dsimp only at hsc_ctx hScEnv hScBridge hieq
    subst hsc_ctx
    cases hScEnv; cases hScBridge
    dsimp only [binds_sc]
    cases hieq; rfl
  irevert Hef0; unfold AstEntryFrame; iintro ⟨Hauth, Hcells⟩
  have hstep := initSymDag_stateInterp_init sc ci.γt ci.γf fr0 ci.entryMask ci.callee_ret_ty
    initRes binds_sc args opaqueSpec pinBindsInv hinit_sc hext_sc hEnv dec
  imod hstep $$ [Hsglob HcallArgs Hauth Hcells Hret0 Hargs0] with ⟨%Ω_rt, %pack, Hauth', Hcells', Hupd⟩
  · isplitr; · iexact Hsglob
    isplitl [HcallArgs]; · rw [← hargs_sc]; iexact HcallArgs
    isplitl [Hauth]; · iexact Hauth
    isplitl [Hcells]; · rw [hsc_κ]; iexact Hcells
    isplitl [Hret0]; · rw [hret_pts_eq]; iexact Hret0
    · rw [hargs_fm, hfn0]; iexact Hargs0
  obtain ⟨hext_st, hext_pf⟩ := hExtPinIntro pack.L₀ pack.S₀ pack.slotRes₀ pack.initOutShrPhysLoans
  imodintro
  iexists Ω_rt, pack.env₀, (charonExtPinHook sc ci.γt initRes pack.L₀ pack.S₀ pack.slotRes₀ pack.initOutShrPhysLoans)
  isplitr
  · ipureintro
    have hp_param := pack.hinit_param (fn_initSymDag_inferSigSlots_eq hinit_sc)
    have hpack_cast :
        (cast (by rw [hsc_ctx]) pack.env₀ : SymExecEnv hvalid.ctx).innerOrigin = id ∧
        (cast (by rw [hsc_ctx]) pack.env₀ : SymExecEnv hvalid.ctx).usedOrigins = initRes.state.allLoans ∧
        (cast (by rw [hsc_ctx]) pack.env₀ : SymExecEnv hvalid.ctx).backs = initParamBacks hvalid.ctx initRes ∧
        InitParamEnv krate opaqueAdts hvalid.ctx
          (hstd.symm ▸ l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          initRes.state initRes.info initRes.paramVals
          (cast (by rw [hieq]) binds.a_args)
          (cast (by rw [hsc_ctx]) pack.env₀ : SymExecEnv hvalid.ctx).vals := by
      have aux : ∀ (op₁ op₂ : List TypeDeclId) (hop : op₁ = op₂)
          (c₁ c₂ c_std : PolyTyCtx Eff krate fd) (hc : c₁ = c₂) (hcs : c₂ = c_std)
          (sg₁ : StaticGlobalSig Eff krate fd c₁)
          (sg_std : StaticGlobalSig Eff krate fd c_std)
          (hsg : HEq sg₁ sg_std)
          (i₁ i₂ : InferredSigSlots) (hi : i₁ = i₂)
          (b₁ : AeneasCallBinds T GF Eff pc c₁ i₁)
          (b₂ : AeneasCallBinds T GF Eff pc c₂ i₂)
          (hb : HEq b₁ b₂)
          (e : SymExecEnv c₁)
          (h_io : e.innerOrigin = id)
          (h_used : e.usedOrigins = initRes.state.allLoans)
          (h_backs : e.backs = initParamBacks c₁ initRes)
          (h_param : ∀ h_eq : i₁ = initRes.info,
            InitParamEnv krate op₁ c₁ sg₁ initRes.state initRes.info initRes.paramVals
              (cast (by rw [h_eq]) b₁.a_args) e.vals),
          ∀ (h_eq1 : initRes.info = i₂) (h_eq2 : i₁ = initRes.info),
            (cast (by rw [hc]) e : SymExecEnv c₂).innerOrigin = id ∧
            (cast (by rw [hc]) e : SymExecEnv c₂).usedOrigins = initRes.state.allLoans ∧
            (cast (by rw [hc]) e : SymExecEnv c₂).backs = initParamBacks c₂ initRes ∧
            InitParamEnv krate op₂ c₂ (hcs.symm ▸ sg_std)
              initRes.state initRes.info initRes.paramVals
              (cast (by rw [h_eq1]) b₂.a_args) (cast (by rw [hc]) e : SymExecEnv c₂).vals := by
        intro op₁ op₂ hop c₁ c₂ c_std hc hcs sg₁ sg_std hsg i₁ i₂ hi b₁ b₂ hb e h1 h2 h3 h4 he1 he2
        subst hop; subst hc; subst hcs; cases hsg; subst hi; cases hb
        refine ⟨h1, h2, h3, ?_⟩
        cases he2
        exact h4 rfl
      exact aux sc.opaqueAdts opaqueAdts hScOpaque sc.ctx hvalid.ctx hvalid.stdCtx hsc_ctx hstd
        sc.sglobSig (l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        hScSglob initRes.info info hieq binds_sc binds (cast_heq _ binds)
        pack.env₀ pack.henv_io pack.henv_used pack.henv_backs
        (fun _ => hp_param) hieq rfl
    exact ⟨hext_st, hpack_cast⟩
  isplitl [Hauth' Hcells']
  · rw [← hsc_κ]; iframe Hauth' Hcells'
  · rw [← hsc_κ]
    iapply (LUpd_mono sc.env.hκ.toInstCtx ci.γt ci.γf) $$ [] Hupd
    iintro ⟨Hcsi, _, HpinBinds⟩
    isplitl [Hcsi]; · iexact Hcsi
    iapply hext_pf; iexact HpinBinds

end ConcreteEntryDecomp

/-! ## Section 2: Borrow-Bearing `OwnValPlace → OwnCallRet` Extractors (`[P2-B1]`) -/

section ConcreteReturnCallRet

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Helper: derive `⌜p.aligned = true⌝ ∗ PlaceInboundsFor H p` directly from
    `LoanPlaceBounds T loanTy?` + `(ℓ_p ↦addr p)` (`[P1-5]`). -/
theorem aligned_and_placeInboundsFor_of_loanPlaceBounds {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    (H : HiTyRel T GF Eff pc) (ℓ_p : LLBC.Loan) (p : MrPlace)
    (hlt : loanTy? ℓ_p = some H.semInterp.resolvedTy.ty) :
    LoanPlaceBounds T loanTy? -∗ (ℓ_p ↦addr p) -∗ (⌜p.aligned = true⌝ ∗ PlaceInboundsFor H p) :=
  LoanPlaceBounds.lookup_hi hlt

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Helper: derive `PlaceInboundsFor H p` from `LoanPlaceBounds T loanTy?` + `(ℓ_p ↦addr p)`. -/
theorem placeInboundsFor_of_loanPlaceBounds {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    (H : HiTyRel T GF Eff pc) (ℓ_p : LLBC.Loan) (p : MrPlace)
    (hlt : loanTy? ℓ_p = some H.semInterp.resolvedTy.ty) :
    LoanPlaceBounds T loanTy? -∗ (ℓ_p ↦addr p) -∗ PlaceInboundsFor H p := by
  iintro Hlb Haddr
  icases aligned_and_placeInboundsFor_of_loanPlaceBounds H ℓ_p p hlt $$ Hlb Haddr with ⟨_, #Hinb⟩
  iexact Hinb

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ownCallRet_of_output_eq
    (sc : CharonStateCtx T GF Eff pc krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (retCur : CallBindCursor T GF Eff pc) (γt : LLBCThreadId)
    {τ : SymTy} (hout_eq : info.sig.output = τ) (a_ret : sc.ctx.carrier τ) (rv : MrValue)
    (ty_ret : _root_.MiniRust.Ty)
    (hpop :
      let (ok, cur_rem) := popCallValBindsVal sc.ctx opaqueSpec γt false τ a_ret retCur
      ok = true ∧ ∀ ρ, cur_rem.mutBinds ρ = [] ∧ cur_rem.nestedMutBinds ρ = [] ∧
        cur_rem.shrBinds ρ = [] ∧ cur_rem.compoundShrBinds ρ = [] ∧
        cur_rem.projMutBinds ρ = [] ∧ cur_rem.nestedProjMutBinds ρ = []) :
    ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt 32 false τ a_ret rv ty_ret retCur ⊢@{IProp GF}
      OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec (info := info) retCur γt (cast (by rw [hout_eq]) a_ret) rv := by
  unfold OwnCallRet
  have haux : ∀ (τ₀ : SymTy) (h : τ₀ = τ),
      ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt 32 false τ a_ret rv ty_ret retCur ⊢@{IProp GF}
        ∃ ty_r,
          ⌜let (ok, cur_rem) := popCallValBindsVal sc.ctx opaqueSpec γt false τ₀ (cast (by rw [h]) a_ret) retCur
           ok = true ∧ ∀ ρ, cur_rem.mutBinds ρ = [] ∧ cur_rem.nestedMutBinds ρ = [] ∧
             cur_rem.shrBinds ρ = [] ∧ cur_rem.compoundShrBinds ρ = [] ∧
             cur_rem.projMutBinds ρ = [] ∧ cur_rem.nestedProjMutBinds ρ = []⌝ ∗
          ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt 32 false τ₀ (cast (by rw [h]) a_ret) rv ty_r retCur := by
    intro τ₀ h; subst h; simp only [cast_eq]; iintro Hc; iexists ty_ret
    isplitr
    · ipureintro; exact hpop
    · iexact Hc
  exact haux info.sig.output hout_eq

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Concrete `OwnCallRet` extractor for any **`&'ρ mut innerTy`** (`!innerTy.hasBorrows`,
    non-erased `ρ ≠ .erased`, `!isUnsizedTarget sc.env innerTy`) return value!
    Unpacks `ownValPlace_refMut` + `OwnValLoanFrac` at `.borrowMut ℓ inner_v` directly into
    `live_place_pts` + `MutPlaceBind` (`retCur.mutBinds ρ`) + `OwnCallRet`, zero `sorry`s! -/
theorem finalSymDag_retCall_refMut_borrowFree
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {info : InferredSigSlots} (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (ret_local_ptr : ThinPointer (BasicProvenance Unit)) (callee_ty : _root_.MiniRust.Ty)
    (ret_id : AllocId) (ret_pty inner_pty : PolyTyId) (ret_rty : ResolvedTy)
    {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {inner_v : SymVal} {v_llbc : LLBCVal}
    {F0 : BorShrFracMap}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    {H_in : HiTyRel T GF Eff pc}
    (a_ret : sc.ctx.carrier (.ref ρ innerTy .Mut))
    (hout_eq : info.sig.output = .ref ρ innerTy .Mut)
    (hne_reg : ρ ≠ .erased)
    (hnb_in : innerTy.hasBorrows = false)
    (hnotUns : isUnsizedTarget sc.env innerTy = false)
    (hres_in : sc.env.resolve? innerTy = some H_in)
    (hres_ref : sc.env.hκ.toInstCtx.resolvePoly? ret_pty false 64 = .ok ret_rty)
    (hgp_ref : getPolyTy? pc.bundle ret_pty = .ok (.Ref .Mutable inner_pty))
    (_hty_ref : ret_rty.ty = .Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee))
    (hcal_eq : ret_rty.ty = callee_ty)
    (hcoh_in : PolyTyMatchesSem sc.env.hκ.toInstCtx inner_pty H_in.semInterp)
    (hloan_ty : loanTy? (L ℓ) = some H_in.semInterp.resolvedTy.ty)
    (hrel_in : ∀ F_sub v_sub_llbc,
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F_sub inner_v innerTy v_sub_llbc ⊢@{IProp GF}
        ∃ a_hi : H_in.HiTy,
          ⌜sc.bridge.rel innerTy H_in hres_in (cast (sc.ctx.carrier_ref ρ innerTy .Mut) a_ret) a_hi⌝ ∗
          H_in.ownRel γt a_hi v_sub_llbc)
    (hprov : ret_local_ptr.provenance = some (ret_id, ())) :
    OwnValPlace sc.env L Γ Γ_symB S γt F0 (stackPlace ret_id ret_local_ptr.addr)
        (.borrowMut ℓ inner_v) info.sig.output ret_pty v_llbc ∗
    LoanPlaceBounds T loanTy? ⊢@{IProp GF}
      ∃ (retCur : CallBindCursor T GF Eff pc) (rv : MrValue),
        live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) rv callee_ty ∗
        OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec (info := info) retCur γt (cast (by rw [hout_eq]) a_ret) rv := by
  iintro ⟨Hown, #Hlb⟩
  irevert Hown; unfold OwnValPlace; iintro ⟨Hfrac, Hval⟩
  have hfrac_mut :
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F0 (.borrowMut ℓ inner_v) info.sig.output v_llbc ⊢@{IProp GF}
        ∃ v_in : LLBCVal, ⌜v_llbc = .borrowMut (L ℓ) v_in⌝ ∗
          OwnValLoanFrac sc.env L Γ Γ_symB S γt F0.atInner inner_v innerTy v_in := by
    rw [hout_eq]
    unfold OwnValLoanFrac
    rw [ownValLoanFracCore.eq_def]; dsimp only
    simp only [hnotUns, Bool.false_eq_true, ↓reduceIte]
    cases v_llbc with
    | borrowMut ℓ' v_in =>
      iintro ⟨%hℓ, Hfi⟩; iexists v_in; isplitr; · ipureintro; rw [hℓ]
      · iexact Hfi
    | borrowRes ℓ_r =>
      dsimp only
      split
      · rename_i hna; cases hna
      · iintro %hf; exact False.elim hf
    | _ => dsimp only; iintro %hf; exact False.elim hf
  icases hfrac_mut $$ Hfrac with ⟨%v_in, %hv_eq, Hfrac_in⟩
  subst hv_eq
  irevert Hval; rw [ownValPlace_refMut sc.env.hκ.toInstCtx hres_ref hgp_ref γt (stackPlace ret_id ret_local_ptr.addr) (L ℓ) v_in]; iintro Hval
  icases Hval with ⟨%p_target, Hpts, #Haddr, Hval_in⟩
  icases hrel_in F0.atInner v_in $$ Hfrac_in with ⟨%a_hi, %hrel_hi, HownRel⟩
  ihave HsemPlace := (hcoh_in γt p_target v_in).1 $$ Hval_in
  ihave HhiPlace := (BI.entails_refl (PROP := IProp GF) (P := H_in.ownHiPlace γt p_target a_hi v_in)) $$ [HownRel HsemPlace]
  · unfold HiTyRel.ownHiPlace; iframe HownRel HsemPlace
  icases aligned_and_placeInboundsFor_of_loanPlaceBounds H_in (L ℓ) p_target hloan_ty $$ Hlb Haddr with ⟨%hal_target, #Hinb⟩
  let b_ret : MutPlaceBind T GF Eff pc :=
    { innerTy := innerTy, H_in := H_in, place := p_target, loan := L ℓ, ty_mr := H_in.semInterp.resolvedTy.ty }
  let retCur : CallBindCursor T GF Eff pc :=
    { mutBinds := fun r => if r == ρ then [b_ret] else [] }
  have hplace_eq : ({ ptr := ret_local_ptr.widen none, aligned := true } : MrPlace) =
      stackPlace ret_id ret_local_ptr.addr := by
    rcases ret_local_ptr with ⟨addr, prov⟩; simp only [ThinPointer.widen] at hprov ⊢; subst hprov; rfl
  iexists retCur, (.Ptr p_target.ptr)
  isplitl [Hpts]
  · rw [hplace_eq, ← hcal_eq]; iexact Hpts
  · have hpop : popCallValBindsVal sc.ctx opaqueSpec γt false (.ref ρ innerTy .Mut) a_ret retCur =
        (true, {}) := by
      rw [popCallValBindsVal_ref_mut_borrowFree sc.ctx opaqueSpec γt false ρ innerTy a_ret retCur hne_reg hnb_in]
      simp [popCallMutBind, retCur]
      funext r; by_cases hr : r = ρ <;> simp [hr]
    iapply (ownCallRet_of_output_eq sc opaqueSpec (info := info) retCur γt hout_eq a_ret (.Ptr p_target.ptr)
      (.Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee)) (by rw [hpop]; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
    rw [ownCallValCore.eq_def]
    have hb : (SymTy.ref ρ innerTy .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
    simp only [hb, Bool.not_true, Bool.false_and, Bool.not_false, ↓reduceIte,
      beq_false_of_ne hne_reg, popCallMutBind, beq_self_eq_true, hnb_in, retCur, Bool.false_eq_true]
    split
    · rename_i hres; rw [hres_in] at hres; cases hres
    · rename_i H_in_1 hres
      cases Option.some.inj (hres_in.symm.trans hres)
      iexists v_in, a_hi
      isplitr
      · ipureintro; exact ⟨rfl, rfl, hal_target, rfl, hnb_in, rfl, hrel_hi⟩
      iframe Haddr HhiPlace Hinb

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Concrete `OwnCallRet` extractor for any **`&'ρ innerTy`** (`!innerTy.hasBorrows`,
    covering both active `&'a T` and `&'static T`!) return value via `ownValPlace_refShr` +
    `OwnValLoanFrac` at `.borrowShr ℓ tb` + `ShrLoanPin` pin recovery (`hShrRecover`). -/
theorem finalSymDag_retCall_refShr_borrowFree
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {info : InferredSigSlots} (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (ret_local_ptr : ThinPointer (BasicProvenance Unit)) (callee_ty : _root_.MiniRust.Ty)
    (ret_id : AllocId) (ret_pty inner_pty : PolyTyId) (ret_rty : ResolvedTy)
    {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {tb : SymTy} {v_llbc : LLBCVal}
    {F0 : BorShrFracMap}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    (a_ret : sc.ctx.carrier (.ref ρ innerTy .Shared))
    (H_in : HiTyRel T GF Eff pc)
    (hout_eq : info.sig.output = .ref ρ innerTy .Shared)
    (hnb_in : innerTy.hasBorrows = false)
    (hnotUns : isUnsizedTarget sc.env innerTy = false)
    (hres_in : sc.env.resolve? innerTy = some H_in)
    (hres_ref : sc.env.hκ.toInstCtx.resolvePoly? ret_pty false 64 = .ok ret_rty)
    (hgp_ref : getPolyTy? pc.bundle ret_pty = .ok (.Ref .Immutable inner_pty))
    (_hty_ref : ret_rty.ty = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee))
    (hcal_eq : ret_rty.ty = callee_ty)
    (hne_llbc : v_llbc ≠ .bot) (hno_llbc : v_llbc.hasOuterLoan = false)
    (hloan_ty : loanTy? (L ℓ) = some H_in.semInterp.resolvedTy.ty)
    (hShrRecover : ∀ (e : ShrLoanPinEntry T GF Eff pc) (q : Qp) (p_target : MrPlace),
      S.get? (L ℓ) = some e →
      e.tokOf γt q (L ℓ) ∗ ((L ℓ) ↦addr p_target) ⊢@{IProp GF}
        ∃ (q' : Qp) (a_hi : H_in.HiTy) (w : H_in.ShrWit) (u : LLBCVal),
          ⌜sc.bridge.rel innerTy H_in hres_in (cast (sc.ctx.carrier_ref ρ innerTy .Shared) a_ret) a_hi⌝ ∗
          H_in.shrHiPlace γt q' p_target a_hi w u)
    (hprov : ret_local_ptr.provenance = some (ret_id, ())) :
    OwnValPlace sc.env L Γ Γ_symB S γt F0 (stackPlace ret_id ret_local_ptr.addr)
        (.borrowShr ℓ tb) info.sig.output ret_pty v_llbc ∗
    LoanPlaceBounds T loanTy? ⊢@{IProp GF}
      ∃ (retCur : CallBindCursor T GF Eff pc) (rv : MrValue),
        live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) rv callee_ty ∗
        OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec (info := info) retCur γt (cast (by rw [hout_eq]) a_ret) rv := by
  iintro ⟨Hown, #Hlb⟩
  irevert Hown; unfold OwnValPlace; iintro ⟨Hfrac, Hval⟩
  have hfrac_shr :
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F0 (.borrowShr ℓ tb) info.sig.output v_llbc ⊢@{IProp GF}
        ∃ (e : ShrLoanPinEntry T GF Eff pc) (q : Qp),
          ⌜v_llbc = .borrowShr (L ℓ) ∧ S.get? (L ℓ) = some e ∧ F0.get? [] ℓ = some q⌝ ∗
          e.tokOf γt q (L ℓ) := by
    rw [hout_eq]
    unfold OwnValLoanFrac
    rw [ownValLoanFracCore.eq_def]; dsimp only
    cases hS : S.get? (L ℓ) with
    | none => iintro %hf; exact False.elim hf
    | some e =>
      simp only [hnotUns, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨%q, %⟨hv, hf⟩, Htok⟩
      iexists e, q; isplitr; · ipureintro; exact ⟨hv, rfl, hf⟩
      iexact Htok
  icases hfrac_shr $$ Hfrac with ⟨%e, %q, %⟨hv_eq, hS_eq, _⟩, Htok⟩
  irevert Hval; rw [ownValPlace_refShr sc.env.hκ.toInstCtx hres_ref hgp_ref γt (stackPlace ret_id ret_local_ptr.addr) hne_llbc hno_llbc]; iintro Hval
  icases Hval with ⟨%ℓ', %p_target, %hv_shr, Hpts, #Haddr⟩
  have hℓ_eq : ℓ' = L ℓ := by rw [hv_eq] at hv_shr; injection hv_shr with h; exact h.symm
  subst hℓ_eq
  icases aligned_and_placeInboundsFor_of_loanPlaceBounds H_in (L ℓ) p_target hloan_ty $$ Hlb Haddr with ⟨%hal_target, #Hinb⟩
  icases hShrRecover e q p_target hS_eq $$ [Htok Haddr] with ⟨%q', %a_hi, %w, %u, %hrel_hi, Hshr⟩
  · iframe Htok Haddr
  let b_ret : ShrPlaceBind T GF Eff pc :=
    { innerTy := innerTy, H_in := H_in, place := p_target, loan := L ℓ, q := q', a_hi := a_hi, w := w, u := u }
  let retCur : CallBindCursor T GF Eff pc :=
    { shrBinds := fun r => if r == ρ then [b_ret] else [] }
  have hplace_eq : ({ ptr := ret_local_ptr.widen none, aligned := true } : MrPlace) =
      stackPlace ret_id ret_local_ptr.addr := by
    rcases ret_local_ptr with ⟨addr, prov⟩; simp only [ThinPointer.widen] at hprov ⊢; subst hprov; rfl
  iexists retCur, (.Ptr p_target.ptr)
  isplitl [Hpts]
  · rw [hplace_eq, ← hcal_eq]; iexact Hpts
  · have hpop : popCallValBindsVal sc.ctx opaqueSpec γt false (.ref ρ innerTy .Shared) a_ret retCur =
        (true, {}) := by
      rw [popCallValBindsVal_ref_shr_borrowFree sc.ctx opaqueSpec γt false ρ innerTy a_ret retCur hnb_in]
      simp [popCallShrBind, retCur]
      funext r; by_cases hr : r = ρ <;> simp [hr]
    iapply (ownCallRet_of_output_eq sc opaqueSpec (info := info) retCur γt hout_eq a_ret (.Ptr p_target.ptr)
      (.Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee)) (by rw [hpop]; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
    rw [ownCallValCore.eq_def]
    have hb : (SymTy.ref ρ innerTy .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
    simp only [hb, Bool.not_true, Bool.false_and, Bool.not_false, ↓reduceIte,
      hnb_in, popCallShrBind, beq_self_eq_true, retCur, Bool.false_eq_true]
    split
    · rename_i hres; rw [hres_in] at hres; cases hres
    · rename_i H_in_1 hres
      cases Option.some.inj (hres_in.symm.trans hres)
      iexists rfl
      isplitr
      · ipureintro; exact ⟨rfl, rfl, hal_target, rfl, hnb_in, hrel_hi⟩
      iframe Haddr Hshr Hinb

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `[P2-1]` Concrete `OwnCallRet` extractor for **unsized `&'ρ mut innerTy`** (`!innerTy.hasBorrows`,
    `isUnsizedTarget sc.env innerTy = true`, e.g. `&'a mut [T]` / `&'a mut str`), unpacking
    `OwnValLoanFrac_borrowMut_unsized_iff` + `ownValPlace_refMut_borrowRes` + `LoanPlaceBounds`. -/
theorem finalSymDag_retCall_refMut_unsized
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {info : InferredSigSlots} (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (ret_local_ptr : ThinPointer (BasicProvenance Unit)) (callee_ty : _root_.MiniRust.Ty)
    (ret_id : AllocId) (ret_pty inner_pty : PolyTyId) (ret_rty : ResolvedTy)
    {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {inner_v : SymVal} {v_llbc : LLBCVal}
    {F0 : BorShrFracMap}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    (a_ret : sc.ctx.carrier (.ref ρ innerTy .Mut))
    (H_in : HiTyRel T GF Eff pc)
    (hout_eq : info.sig.output = .ref ρ innerTy .Mut)
    (hne_reg : ρ ≠ .erased)
    (hnb_in : innerTy.hasBorrows = false)
    (hres_in : sc.env.resolve? innerTy = some H_in)
    (hunsized : H_in.semInterp.resolvedTy.pointee.layout.isSized = false)
    (hres_ref : sc.env.hκ.toInstCtx.resolvePoly? ret_pty false 64 = .ok ret_rty)
    (hgp_ref : getPolyTy? pc.bundle ret_pty = .ok (.Ref .Mutable inner_pty))
    (_hty_ref : ret_rty.ty = .Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee))
    (hcal_eq : ret_rty.ty = callee_ty)
    (hloan_ty : ∀ ℓ_w, v_llbc = .borrowRes ℓ_w → loanTy? ℓ_w = some H_in.semInterp.resolvedTy.ty)
    (hrel_in : ∀ F_sub v_sub_llbc,
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F_sub inner_v innerTy v_sub_llbc ⊢@{IProp GF}
        ∃ a_hi : H_in.HiTy,
          ⌜sc.bridge.rel innerTy H_in hres_in (cast (sc.ctx.carrier_ref ρ innerTy .Mut) a_ret) a_hi⌝ ∗
          H_in.ownRel γt a_hi v_sub_llbc)
    (hprov : ret_local_ptr.provenance = some (ret_id, ())) :
    OwnValPlace sc.env L Γ Γ_symB S γt F0 (stackPlace ret_id ret_local_ptr.addr)
        (.borrowMut ℓ inner_v) info.sig.output ret_pty v_llbc ∗
    LoanPlaceBounds T loanTy? ⊢@{IProp GF}
      ∃ (retCur : CallBindCursor T GF Eff pc) (rv : MrValue),
        live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) rv callee_ty ∗
        OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec (info := info) retCur γt (cast (by rw [hout_eq]) a_ret) rv := by
  have hsem : sc.env.resolveSem? innerTy = some H_in.semInterp := by
    simp [HiTypeEnv.resolveSem?, hres_in]
  iintro ⟨Hown, #Hlb⟩
  irevert Hown; unfold OwnValPlace; iintro ⟨Hfrac, Hval⟩
  have hfrac_uns :
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F0 (.borrowMut ℓ inner_v) info.sig.output v_llbc ⊢@{IProp GF}
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F0 (.borrowMut ℓ inner_v) (.ref ρ innerTy .Mut) v_llbc := by
    rw [hout_eq]
  ihave Hfrac := hfrac_uns $$ Hfrac
  icases (OwnValLoanFrac_borrowMut_unsized_iff sc.env L Γ Γ_symB S γt F0 ℓ inner_v ρ innerTy
      v_llbc hsem hunsized).1 $$ Hfrac with
    ⟨%ℓ_w, %p_target, %v_in, %hv_eq, #Haddr_w, _, Hpl, Hfrac_in⟩
  subst hv_eq
  irevert Hval; rw [ownValPlace_refMut_borrowRes sc.env.hκ.toInstCtx hres_ref hgp_ref γt (stackPlace ret_id ret_local_ptr.addr) ℓ_w]; iintro Hval
  icases Hval with ⟨%p'', Hpts, #Haddr_w2⟩
  ihave %hp_eq := loanAddrTok_agree_wand $$ Haddr_w2 Haddr_w
  subst p''
  icases aligned_and_placeInboundsFor_of_loanPlaceBounds H_in ℓ_w p_target (hloan_ty ℓ_w rfl) $$ Hlb Haddr_w with
    ⟨%hal_target, #Hinb⟩
  icases hrel_in F0.atInner v_in $$ Hfrac_in with ⟨%a_hi, %hrel_hi, HownRel⟩
  ihave HhiPlace := (BI.entails_refl (PROP := IProp GF) (P := H_in.ownHiPlace γt p_target a_hi v_in)) $$ [HownRel Hpl]
  · unfold HiTyRel.ownHiPlace; iframe HownRel Hpl
  let b_ret : MutPlaceBind T GF Eff pc :=
    { innerTy := innerTy, H_in := H_in, place := p_target, loan := ℓ_w, ty_mr := H_in.semInterp.resolvedTy.ty }
  let retCur : CallBindCursor T GF Eff pc :=
    { mutBinds := fun r => if r == ρ then [b_ret] else [] }
  have hplace_eq : ({ ptr := ret_local_ptr.widen none, aligned := true } : MrPlace) =
      stackPlace ret_id ret_local_ptr.addr := by
    rcases ret_local_ptr with ⟨addr, prov⟩; simp only [ThinPointer.widen] at hprov ⊢; subst hprov; rfl
  iexists retCur, (.Ptr p_target.ptr)
  isplitl [Hpts]
  · rw [hplace_eq, ← hcal_eq]; iexact Hpts
  · have hpop : popCallValBindsVal sc.ctx opaqueSpec γt false (.ref ρ innerTy .Mut) a_ret retCur =
        (true, {}) := by
      rw [popCallValBindsVal_ref_mut_borrowFree sc.ctx opaqueSpec γt false ρ innerTy a_ret retCur hne_reg hnb_in]
      simp [popCallMutBind, retCur]
      funext r; by_cases hr : r = ρ <;> simp [hr]
    iapply (ownCallRet_of_output_eq sc opaqueSpec (info := info) retCur γt hout_eq a_ret (.Ptr p_target.ptr)
      (.Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee)) (by rw [hpop]; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
    have hmut_unfold :
        ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt 32 false (.ref ρ innerTy .Mut)
          a_ret (.Ptr p_target.ptr) (.Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee)) retCur =
        iprop(∃ v_in' a_hi',
          ⌜(Value.Ptr p_target.ptr : MrValue) = Value.Ptr b_ret.place.ptr ∧
            (Ty.Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee) : _root_.MiniRust.Ty) =
              Ty.Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee) ∧
            b_ret.place.aligned = true ∧
            b_ret.innerTy.eraseSlotTy = innerTy.eraseSlotTy ∧
            b_ret.innerTy.hasBorrows = false ∧
            b_ret.H_in = H_in ∧
            sc.bridge.rel innerTy H_in hres_in (cast (sc.ctx.carrier_ref ρ innerTy .Mut) a_ret) a_hi'⌝ ∗
          (b_ret.loan ↦addr b_ret.place) ∗
          H_in.ownHiPlace γt b_ret.place a_hi' v_in' ∗
          PlaceInboundsFor H_in b_ret.place) := by
      conv => lhs; rw [ownCallValCore.eq_def]
      have hb : (SymTy.ref ρ innerTy .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
      simp only [hb, Bool.not_true, Bool.false_and, Bool.not_false, ↓reduceIte,
        beq_false_of_ne hne_reg, popCallMutBind, beq_self_eq_true, hnb_in, retCur, Bool.false_eq_true]
      split
      · rename_i hres; rw [hres_in] at hres; cases hres
      · rename_i H_in_1 hres
        cases Option.some.inj (hres_in.symm.trans hres)
        simp
    rw [hmut_unfold]
    iexists v_in, a_hi
    isplitr
    · ipureintro; exact ⟨rfl, rfl, hal_target, rfl, hnb_in, rfl, hrel_hi⟩
    iframe Haddr_w HhiPlace Hinb

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `[P2-1]` Concrete `OwnCallRet` extractor for **`.pattern base pat`** return types,
    stripping `.pattern` cleanly around any inner return extractor. -/
theorem finalSymDag_retCall_pattern
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {info : InferredSigSlots} (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (ret_local_ptr : ThinPointer (BasicProvenance Unit)) (callee_ty : _root_.MiniRust.Ty)
    (ret_id : AllocId) (ret_pty : PolyTyId)
    {base : SymTy} {pat : TcbTypePattern} {v_ret : SymVal} {v_llbc : LLBCVal}
    {F0 : BorShrFracMap}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    (a_ret : sc.ctx.carrier (.pattern base pat))
    (hout_eq : info.sig.output = .pattern base pat)
    (hpat_res : ∀ H_b, sc.env.resolve? base = some H_b → sc.env.resolve? (.pattern base pat) = some H_b)
    (hpat_rel : ∀ H_b h1 h2 a b, sc.bridge.rel base H_b h1 a b →
      sc.bridge.rel (.pattern base pat) H_b h2 (cast (sc.ctx.carrier_pattern base pat).symm a) b)
    (hfrac_pat : OwnValLoanFrac sc.env L Γ Γ_symB S γt F0 v_ret (.pattern base pat) v_llbc ⊢@{IProp GF}
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F0 v_ret base v_llbc)
    (hinner :
      OwnValPlace sc.env L Γ Γ_symB S γt F0 (stackPlace ret_id ret_local_ptr.addr)
          v_ret base ret_pty v_llbc ∗
      LoanPlaceBounds T loanTy? ⊢@{IProp GF}
        ∃ (retCur : CallBindCursor T GF Eff pc) (rv : MrValue) (ty_ret : _root_.MiniRust.Ty),
          ⌜let (ok, cur_rem) := popCallValBindsVal sc.ctx opaqueSpec γt false base (cast (sc.ctx.carrier_pattern base pat) a_ret) retCur
           ok = true ∧ ∀ ρ, cur_rem.mutBinds ρ = [] ∧ cur_rem.nestedMutBinds ρ = [] ∧
             cur_rem.shrBinds ρ = [] ∧ cur_rem.compoundShrBinds ρ = [] ∧
             cur_rem.projMutBinds ρ = [] ∧ cur_rem.nestedProjMutBinds ρ = []⌝ ∗
          live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) rv callee_ty ∗
          ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt 32 false base
            (cast (sc.ctx.carrier_pattern base pat) a_ret) rv ty_ret retCur) :
    OwnValPlace sc.env L Γ Γ_symB S γt F0 (stackPlace ret_id ret_local_ptr.addr)
        v_ret info.sig.output ret_pty v_llbc ∗
    LoanPlaceBounds T loanTy? ⊢@{IProp GF}
      ∃ (retCur : CallBindCursor T GF Eff pc) (rv : MrValue),
        live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) rv callee_ty ∗
        OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec (info := info) retCur γt (cast (by rw [hout_eq]) a_ret) rv := by
  iintro ⟨Hown, #Hlb⟩
  irevert Hown; unfold OwnValPlace; iintro ⟨Hfrac, Hval⟩
  have hfrac_p :
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F0 v_ret info.sig.output v_llbc ⊢@{IProp GF}
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F0 v_ret base v_llbc := by
    rw [hout_eq]; exact hfrac_pat
  ihave Hfrac := hfrac_p $$ Hfrac
  icases hinner $$ [Hfrac Hval Hlb] with ⟨%retCur, %rv, %ty_ret, %hpop, Hpts, Hcore⟩
  · isplitl [Hfrac Hval]
    · unfold OwnValPlace; iframe Hfrac Hval
    · iexact Hlb
  iexists retCur, rv
  isplitl [Hpts]; · iexact Hpts
  have hpop_eq : popCallValBindsVal sc.ctx opaqueSpec γt false (.pattern base pat) a_ret retCur =
      popCallValBindsVal sc.ctx opaqueSpec γt false base (cast (sc.ctx.carrier_pattern base pat) a_ret) retCur := by
    conv => lhs; rw [popCallValBindsVal.eq_def]
    have hp : (SymTy.pattern base pat).hasBorrows = base.hasBorrows := by simp [SymTy.hasBorrows]
    have hbt : (SymTy.pattern base pat).hasBoxTop = base.hasBoxTop := by simp [SymTy.hasBoxTop]
    simp only [hp, hbt, Option.isSome_none, Bool.false_and, Bool.not_false, Bool.and_true]
    by_cases hbx : (!base.hasBorrows) = true
    · simp only [hbx, ↓reduceIte]
      conv => rhs; rw [popCallValBindsVal.eq_def]
      simp only [Option.isSome_none, Bool.false_and, Bool.not_false, Bool.and_true, hbx, ↓reduceIte]
    · simp only [hbx, Bool.false_eq_true, ↓reduceIte]
  iapply (ownCallRet_of_output_eq sc opaqueSpec (info := info) retCur γt hout_eq a_ret rv ty_ret (by rw [hpop_eq]; exact hpop))
  by_cases hb : base.hasBorrows = true
  · have hpat_core :
        ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt 32 false (.pattern base pat) a_ret rv ty_ret retCur =
        ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt 32 false base
          (cast (sc.ctx.carrier_pattern base pat) a_ret) rv ty_ret retCur := by
      conv => lhs; rw [ownCallValCore.eq_def]
      simp [SymTy.hasBorrows, hb]
    rw [hpat_core]; iexact Hcore
  · have hbf : base.hasBorrows = false := Bool.eq_false_iff.mpr hb
    have hcore' : ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt 32 false (.pattern base pat) a_ret rv ty_ret retCur =
        OwnBorrowFreeArg sc.env sc.ctx sc.bridge γt (.pattern base pat) a_ret rv ty_ret := by
      rw [ownCallValCore.eq_def]; simp [SymTy.hasBorrows, hbf]
    have hcore_b : ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt 32 false base
        (cast (sc.ctx.carrier_pattern base pat) a_ret) rv ty_ret retCur =
        OwnBorrowFreeArg sc.env sc.ctx sc.bridge γt base (cast (sc.ctx.carrier_pattern base pat) a_ret) rv ty_ret := by
      rw [ownCallValCore.eq_def]; simp [hbf]
    rw [hcore']; unfold OwnBorrowFreeArg
    cases hr : sc.env.resolve? base with
    | none =>
      have hcore_none : ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt 32 false base
          (cast (sc.ctx.carrier_pattern base pat) a_ret) rv ty_ret retCur = iprop(⌜False⌝) := by
        rw [hcore_b]; unfold OwnBorrowFreeArg
        split <;> rename_i heq
        · rfl
        · rw [hr] at heq; cases heq
      irevert Hcore; rw [hcore_none]; iintro %hf; exact False.elim hf
    | some H_b =>
      have hcore_some : ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt 32 false base
          (cast (sc.ctx.carrier_pattern base pat) a_ret) rv ty_ret retCur =
          iprop(∃ a_hi : H_b.HiTy,
            ⌜ty_ret = H_b.semInterp.resolvedTy.ty ∧
              sc.bridge.rel base H_b hr (cast (sc.ctx.carrier_pattern base pat) a_ret) a_hi⌝ ∗
            H_b.hiOwnVal γt a_hi rv) := by
        rw [hcore_b]; unfold OwnBorrowFreeArg
        split <;> rename_i heq
        · rw [hr] at heq; cases heq
        · cases Option.some.inj (hr.symm.trans heq); rfl
      irevert Hcore; rw [hcore_some]; iintro Hcore
      have hrp := hpat_res H_b hr
      split <;> rename_i heq
      · rw [hrp] at heq; cases heq
      · cases Option.some.inj (hrp.symm.trans heq)
        icases Hcore with ⟨%a_hi, %⟨hty_eq, hbr⟩, Hown⟩
        iexists a_hi; isplitr
        · ipureintro; refine ⟨hty_eq, ?_⟩
          have ha_eq : a_ret = cast (sc.ctx.carrier_pattern base pat).symm (cast (sc.ctx.carrier_pattern base pat) a_ret) := by
            simp
          rw [ha_eq]
          exact hpat_rel H_b hr heq (cast (sc.ctx.carrier_pattern base pat) a_ret) a_hi hbr
        · iexact Hown

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `[P2-1]` Concrete `OwnCallRet` extractor for **unsized `&'ρ innerTy`** (`!innerTy.hasBorrows`,
    e.g. `&'a [T]` / `&'a str`), combining `OwnValLoanFrac_borrowShr_tokOf` + `ownValPlace_refShr` +
    `aligned_and_placeInboundsFor_of_loanPlaceBounds`. -/
theorem finalSymDag_retCall_refShr_unsized
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {info : InferredSigSlots} (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (ret_local_ptr : ThinPointer (BasicProvenance Unit)) (callee_ty : _root_.MiniRust.Ty)
    (ret_id : AllocId) (ret_pty inner_pty : PolyTyId) (ret_rty : ResolvedTy)
    {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {tb : SymTy} {v_llbc : LLBCVal}
    {F0 : BorShrFracMap}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    (a_ret : sc.ctx.carrier (.ref ρ innerTy .Shared))
    (H_in : HiTyRel T GF Eff pc)
    (hout_eq : info.sig.output = .ref ρ innerTy .Shared)
    (hnb_in : innerTy.hasBorrows = false)
    (hres_in : sc.env.resolve? innerTy = some H_in)
    (hres_ref : sc.env.hκ.toInstCtx.resolvePoly? ret_pty false 64 = .ok ret_rty)
    (hgp_ref : getPolyTy? pc.bundle ret_pty = .ok (.Ref .Immutable inner_pty))
    (_hty_ref : ret_rty.ty = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee))
    (hcal_eq : ret_rty.ty = callee_ty)
    (hne_llbc : v_llbc ≠ .bot) (hno_llbc : v_llbc.hasOuterLoan = false)
    (hloan_ty : ∀ ℓ_w, v_llbc = .borrowShr ℓ_w → loanTy? ℓ_w = some H_in.semInterp.resolvedTy.ty)
    (hShrRecover : ∀ (e : ShrLoanPinEntry T GF Eff pc) (ℓ_w : LLBC.Loan) (q : Qp) (p_target : MrPlace),
      S.get? (L ℓ) = some e → v_llbc = .borrowShr ℓ_w →
      e.tokOf γt q (L ℓ) ∗ (ℓ_w ↦addr p_target) ⊢@{IProp GF}
        ∃ (q' : Qp) (a_hi : H_in.HiTy) (w : H_in.ShrWit) (u : LLBCVal),
          ⌜sc.bridge.rel innerTy H_in hres_in (cast (sc.ctx.carrier_ref ρ innerTy .Shared) a_ret) a_hi⌝ ∗
          (ℓ_w ↦addr p_target) ∗ H_in.shrHiPlace γt q' p_target a_hi w u)
    (hprov : ret_local_ptr.provenance = some (ret_id, ())) :
    OwnValPlace sc.env L Γ Γ_symB S γt F0 (stackPlace ret_id ret_local_ptr.addr)
        (.borrowShr ℓ tb) info.sig.output ret_pty v_llbc ∗
    LoanPlaceBounds T loanTy? ⊢@{IProp GF}
      ∃ (retCur : CallBindCursor T GF Eff pc) (rv : MrValue),
        live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) rv callee_ty ∗
        OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec (info := info) retCur γt (cast (by rw [hout_eq]) a_ret) rv := by
  iintro ⟨Hown, #Hlb⟩
  irevert Hown; unfold OwnValPlace; iintro ⟨Hfrac, Hval⟩
  have hfrac_shr_ty :
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F0 (.borrowShr ℓ tb) info.sig.output v_llbc ⊢@{IProp GF}
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F0 (.borrowShr ℓ tb) (.ref ρ innerTy .Shared) v_llbc := by
    rw [hout_eq]
  ihave Hfrac := hfrac_shr_ty $$ Hfrac
  have hS_ex :
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F0 (.borrowShr ℓ tb) (.ref ρ innerTy .Shared) v_llbc ⊢@{IProp GF}
        ∃ e : ShrLoanPinEntry T GF Eff pc, ⌜S.get? (L ℓ) = some e⌝ := by
    unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
    cases hS : S.get? (L ℓ) with
    | none => iintro %hf; exact False.elim hf
    | some e => iintro _; iexists e; ipureintro; rfl
  icases hS_ex $$ Hfrac with ⟨%e, %hS_eq⟩
  icases OwnValLoanFrac_borrowShr_tokOf sc.env L Γ Γ_symB S γt F0 ℓ tb ρ innerTy v_llbc hS_eq $$ Hfrac with ⟨%ℓ_w, %q, %⟨hv_eq, _⟩, Htok⟩
  irevert Hval; rw [ownValPlace_refShr sc.env.hκ.toInstCtx hres_ref hgp_ref γt (stackPlace ret_id ret_local_ptr.addr) hne_llbc hno_llbc]; iintro Hval
  icases Hval with ⟨%ℓ', %p_target, %hv_shr, Hpts, #Haddr⟩
  have hℓ_eq : ℓ' = ℓ_w := by rw [hv_eq] at hv_shr; injection hv_shr with h; exact h.symm
  subst hℓ_eq
  icases aligned_and_placeInboundsFor_of_loanPlaceBounds H_in ℓ' p_target (hloan_ty ℓ' hv_eq) $$ Hlb Haddr with
    ⟨%hal_target, #Hinb⟩
  icases hShrRecover e ℓ' q p_target hS_eq hv_eq $$ [Htok Haddr] with
    ⟨%q', %a_hi, %w, %u, %hrel_hi, #Haddr_w, Hshr⟩
  · iframe Htok Haddr
  let b_ret : ShrPlaceBind T GF Eff pc :=
    { innerTy := innerTy, H_in := H_in, place := p_target, loan := ℓ', q := q', a_hi := a_hi, w := w, u := u }
  let retCur : CallBindCursor T GF Eff pc :=
    { shrBinds := fun r => if r == ρ then [b_ret] else [] }
  have hplace_eq : ({ ptr := ret_local_ptr.widen none, aligned := true } : MrPlace) =
      stackPlace ret_id ret_local_ptr.addr := by
    rcases ret_local_ptr with ⟨addr, prov⟩; simp only [ThinPointer.widen] at hprov ⊢; subst hprov; rfl
  iexists retCur, (.Ptr p_target.ptr)
  isplitl [Hpts]
  · rw [hplace_eq, ← hcal_eq]; iexact Hpts
  · have hpop : popCallValBindsVal sc.ctx opaqueSpec γt false (.ref ρ innerTy .Shared) a_ret retCur =
        (true, {}) := by
      rw [popCallValBindsVal_ref_shr_borrowFree sc.ctx opaqueSpec γt false ρ innerTy a_ret retCur hnb_in]
      simp [popCallShrBind, retCur]
      funext r; by_cases hr : r = ρ <;> simp [hr]
    iapply (ownCallRet_of_output_eq sc opaqueSpec (info := info) retCur γt hout_eq a_ret (.Ptr p_target.ptr)
      (.Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee)) (by rw [hpop]; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
    rw [ownCallValCore.eq_def]
    have hb : (SymTy.ref ρ innerTy .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
    simp only [hb, Bool.not_true, Bool.false_and, Bool.not_false, ↓reduceIte,
      hnb_in, popCallShrBind, beq_self_eq_true, retCur, Bool.false_eq_true]
    split
    · rename_i hres; rw [hres_in] at hres; cases hres
    · rename_i H_in_1 hres
      cases Option.some.inj (hres_in.symm.trans hres)
      iexists rfl
      isplitr
      · ipureintro; exact ⟨rfl, rfl, hal_target, rfl, hnb_in, hrel_hi⟩
      iframe Haddr_w Hshr Hinb

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `[P2-1]` Wrap any structural `ownCallValCore` + drained `popCallValBindsVal` derivation
    directly into `OwnCallRet`. -/
theorem finalSymDag_retCall_of_ownCallValCore
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {info : InferredSigSlots} (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (a_ret : sc.ctx.carrier info.sig.output) (rv : MrValue) (ty_ret : _root_.MiniRust.Ty)
    (retCur : CallBindCursor T GF Eff pc)
    (hpop :
      let (ok, cur_rem) := popCallValBindsVal sc.ctx opaqueSpec γt false info.sig.output a_ret retCur
      ok = true ∧ ∀ ρ, cur_rem.mutBinds ρ = [] ∧ cur_rem.nestedMutBinds ρ = [] ∧
        cur_rem.shrBinds ρ = [] ∧ cur_rem.compoundShrBinds ρ = [] ∧
        cur_rem.projMutBinds ρ = [] ∧ cur_rem.nestedProjMutBinds ρ = []) :
    ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt 32 false info.sig.output a_ret rv ty_ret retCur ⊢@{IProp GF}
      OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec retCur γt a_ret rv := by
  iintro Hcore
  unfold OwnCallRet
  iexists ty_ret
  isplitr; · ipureintro; exact hpop
  iexact Hcore

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `[P2-1]` Structural `ownCallValListCore` + `popCallValListBindsVal` cons step for
    tuples, transparent structs, and enums (`[τ₁, τ₂, ...]`). -/
theorem finalSymDag_ownCallValListCore_cons
    (sc : CharonStateCtx T GF Eff pc krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (adtFuel : Nat) (underMut : Bool) (underShr : Option RegionVar)
    (τ : SymTy) (τs : List SymTy) (a : sc.ctx.carrier τ)
    (as' : List (Σ t : SymTy, sc.ctx.carrier t))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (mrs : List (MrValue × _root_.MiniRust.Ty))
    (cur : CallBindCursor T GF Eff pc) :
    let cur₁ := (popCallValBindsVal sc.ctx opaqueSpec γt underMut τ a cur underShr).2
    ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt adtFuel underMut τ a mv ty_mr cur underShr ∗
    ownCallValListCore sc.env sc.ctx sc.bridge opaqueSpec γt adtFuel underMut τs as' mrs cur₁ underShr ⊢@{IProp GF}
      ownCallValListCore sc.env sc.ctx sc.bridge opaqueSpec γt adtFuel underMut
        (τ :: τs) (⟨τ, a⟩ :: as') ((mv, ty_mr) :: mrs) cur underShr := by
  intro cur₁
  conv => rhs; rw [ownCallValListCore.eq_def]
  simp only [↓reduceDIte]
  exact BI.entails_refl (PROP := IProp GF)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `[P2-1]` Structural `.box inner` return extraction: unpacks `ownValPlace_box` + `OwnValLoanFrac_box_iff`
    when `underShr = none` and `innerTy.hasBorrows = true`, producing `live_place_pts ∗ OwnCallRet`. -/
theorem finalSymDag_retCall_box
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {info : InferredSigSlots} {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc}
    (ret_local_ptr : ThinPointer (BasicProvenance Unit)) (callee_ty : _root_.MiniRust.Ty)
    (ret_id : AllocId) (box_pty inner_pty : PolyTyId) (box_rty : ResolvedTy)
    {innerTy : SymTy} {inner_sym : SymVal} {p_heap : MrPlace} {inner_v : LLBCVal}
    {F0 : BorShrFracMap}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    (a_ret : sc.ctx.carrier info.sig.output)
    (hout_eq : info.sig.output = .box innerTy)
    (hbor : innerTy.hasBorrows = true)
    (hres_box : sc.env.hκ.toInstCtx.resolvePoly? box_pty false 64 = .ok box_rty)
    (hgp_box : getPolyTy? pc.bundle box_pty = .ok (.Box inner_pty none))
    (hcal_eq : box_rty.ty = callee_ty)
    (hprov : ret_local_ptr.provenance = some (ret_id, ()))
    (hinner : ∀ (sz_in : Size) (al_in : Align),
      p_heap.ptr.metadata = none → p_heap.aligned = true → 0 < p_heap.ptr.thin_pointer.addr →
      OwnValPlace sc.env L Γ Γ_symB S γt F0.atInner p_heap inner_sym innerTy inner_pty inner_v ∗
      LoanPlaceBounds T loanTy? ⊢@{IProp GF}
        ∃ (retCur : CallBindCursor T GF Eff pc) (mv_in : MrValue) (ty_in : _root_.MiniRust.Ty),
          ⌜SpecInt.inBounds (p_heap.ptr.thin_pointer.addr + sz_in.bytes) .Unsigned (Target.ptrSize T) = true ∧
            ty_in.layout? T = some (.Sized sz_in al_in) ∧
            (let (ok, cur_rem) := popCallValBindsVal sc.ctx opaqueSpec γt false innerTy
               (cast (sc.ctx.carrier_box innerTy) (cast (by rw [hout_eq]) a_ret)) retCur none
             ok = true ∧ ∀ ρ, cur_rem.mutBinds ρ = [] ∧ cur_rem.nestedMutBinds ρ = [] ∧
               cur_rem.shrBinds ρ = [] ∧ cur_rem.compoundShrBinds ρ = [] ∧
               cur_rem.projMutBinds ρ = [] ∧ cur_rem.nestedProjMutBinds ρ = [])⌝ ∗
          live_place_pts T pc.env p_heap (.own 1) mv_in ty_in ∗
          ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt 32 false innerTy
            (cast (sc.ctx.carrier_box innerTy) (cast (by rw [hout_eq]) a_ret)) mv_in ty_in retCur none) :
    OwnValPlace sc.env L Γ Γ_symB S γt F0 (stackPlace ret_id ret_local_ptr.addr)
        (.box inner_sym) info.sig.output box_pty (.box p_heap inner_v) ∗
    LoanPlaceBounds T loanTy? ⊢@{IProp GF}
      ∃ (retCur : CallBindCursor T GF Eff pc) (rv : MrValue),
        live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) rv callee_ty ∗
        OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec retCur γt a_ret rv := by
  iintro ⟨Hown, #Hlb⟩
  irevert Hown; unfold OwnValPlace; iintro ⟨Hfrac, Hval⟩
  have hfrac_box :
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F0 (.box inner_sym) info.sig.output (.box p_heap inner_v) ⊢@{IProp GF}
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F0.atInner inner_sym innerTy inner_v := by
    rw [hout_eq]
    exact (OwnValLoanFrac_box_iff sc.env L Γ Γ_symB S γt F0 inner_sym innerTy p_heap inner_v).1
  ihave Hfrac_in := hfrac_box $$ Hfrac
  irevert Hval; rw [ownValPlace_box sc.env.hκ.toInstCtx hres_box hgp_box γt (stackPlace ret_id ret_local_ptr.addr) p_heap inner_v]; iintro Hval
  icases Hval with ⟨%bid, %sz_in, %al_in, %⟨hprov_b, hmeta_b, hal_b, hpos_b, hal_b2, _⟩, Hpts, Htok_b, Hval_in⟩
  icases hinner sz_in al_in hmeta_b hal_b hpos_b $$ [Hfrac_in Hval_in Hlb] with
    ⟨%retCur, %mv_in, %ty_in, %⟨hinb_b, hlay_b, hpop_in⟩, Hpts_in, Hcore_in⟩
  · isplitl [Hfrac_in Hval_in]
    · unfold OwnValPlace; iframe Hfrac_in Hval_in
    · iexact Hlb
  have hplace_eq : ({ ptr := ret_local_ptr.widen none, aligned := true } : MrPlace) =
      stackPlace ret_id ret_local_ptr.addr := by
    rcases ret_local_ptr with ⟨addr, prov⟩; simp only [ThinPointer.widen] at hprov ⊢; subst hprov; rfl
  iexists retCur, (.Ptr p_heap.ptr)
  isplitl [Hpts]
  · rw [hplace_eq, ← hcal_eq]; iexact Hpts
  · unfold OwnCallRet
    have hpop : popCallValBindsVal sc.ctx opaqueSpec γt false info.sig.output a_ret retCur =
        popCallValBindsVal sc.ctx opaqueSpec γt false innerTy
          (cast (sc.ctx.carrier_box innerTy) (cast (by rw [hout_eq]) a_ret)) retCur none := by
      have hsub : ∀ (τ₁ : SymTy) (a₁ : sc.ctx.carrier τ₁) (heq : τ₁ = .box innerTy),
          popCallValBindsVal sc.ctx opaqueSpec γt false τ₁ a₁ retCur =
          popCallValBindsVal sc.ctx opaqueSpec γt false innerTy
            (cast (sc.ctx.carrier_box innerTy) (cast (by rw [heq]) a₁)) retCur none := by
        intro τ₁ a₁ heq; subst heq
        rw [popCallValBindsVal.eq_def]; simp [SymTy.hasBorrows, hbor]
      exact hsub info.sig.output a_ret hout_eq
    rw [hpop]
    iexists box_rty.ty
    isplitr; · ipureintro; exact hpop_in
    have hbox_core : ∀ (τ₁ : SymTy) (a₁ : sc.ctx.carrier τ₁) (heq : τ₁ = .box innerTy),
        ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt 32 false (.box innerTy)
            (cast (by rw [heq]) a₁) (.Ptr p_heap.ptr) box_rty.ty retCur =
        ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt 32 false τ₁ a₁ (.Ptr p_heap.ptr) box_rty.ty retCur := by
      intro τ₁ a₁ heq; subst heq; rfl
    have hbb : (SymTy.box innerTy).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]; exact hbor
    have hbox_unfold :
        ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt 32 false (.box innerTy)
          (cast (by rw [hout_eq]) a_ret) (.Ptr p_heap.ptr) box_rty.ty retCur =
        iprop(∃ p_heap' bid' mv_in' ty_in',
          ⌜(Value.Ptr p_heap.ptr : MrValue) = Value.Ptr p_heap'.ptr⌝ ∗
          boxHeapPointeeRes pc p_heap' bid' mv_in' ty_in' ∗
          ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt 32 false innerTy
            (cast (sc.ctx.carrier_box innerTy) (cast (by rw [hout_eq]) a_ret)) mv_in' ty_in' retCur none) := by
      conv => lhs; rw [ownCallValCore.eq_def]
      dsimp only
      simp only [hbb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [← hbox_core info.sig.output a_ret hout_eq, hbox_unfold]
    iexists p_heap, bid, mv_in, ty_in
    isplitr; · ipureintro; rfl
    isplitl [Htok_b Hpts_in]
    · have hpack : ∀ (ty_i : _root_.MiniRust.Ty), ty_i.layout? T = some (.Sized sz_in al_in) →
          stackSlotTok T bid .Heap p_heap.ptr.thin_pointer.addr sz_in al_in ∗
          live_place_pts T pc.env p_heap (.own 1) mv_in ty_i ⊢@{IProp GF}
            boxHeapPointeeRes pc p_heap bid mv_in ty_i := by
        intro ty_i hli
        cases ty_i with
        | Slice _ => dsimp only [Ty.layout?] at hli; split at hli <;> cases hli
        | _ =>
          unfold boxHeapPointeeRes; dsimp only
          iintro ⟨Ht, Hp⟩; iexists sz_in, al_in
          isplitr; · ipureintro; exact ⟨hprov_b, hmeta_b, hal_b, hpos_b, hal_b2, hinb_b, hli⟩
          iframe Ht Hp
      iapply (hpack ty_in hlay_b); iframe Htok_b Hpts_in
    · iexact Hcore_in

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `[P2-1]` Structural nested `&'ρ mut innerTy` (`innerTy.hasBorrows = true`) `ownCallValCore`
    builder: prepends `b_ret : MutPlaceBind` at `ρ` and recurses into `ownCallValCore` (`underMut := true`). -/
theorem finalSymDag_ownCallValCore_refMut_nested
    (sc : CharonStateCtx T GF Eff pc krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (adtFuel : Nat)
    (ρ : RegionVar) (innerTy : SymTy) (a_l1 : sc.ctx.carrier (.ref ρ innerTy .Mut))
    (b_ret : MutPlaceBind T GF Eff pc) (pt : PointeeInfo) (mv_in : MrValue)
    (cur_sub : CallBindCursor T GF Eff pc)
    (hne : ρ ≠ .erased) (hinner : b_ret.innerTy = innerTy) (hbor : innerTy.hasBorrows = true)
    (hnone : sc.env.resolve? innerTy = none) (hal : b_ret.place.aligned = true)
    (hlay_mr : b_ret.ty_mr.layout? T = some pt.layout)
    (hlay_H : b_ret.H_in.semInterp.resolvedTy.ty.layout? T = some pt.layout) :
    let cur' : CallBindCursor T GF Eff pc :=
      { cur_sub with mutBinds := fun r => if r == ρ then b_ret :: cur_sub.mutBinds r else cur_sub.mutBinds r }
    (b_ret.loan ↦addr b_ret.place) ∗
    liveOwnedPointeePts pc b_ret.place mv_in b_ret.ty_mr ∗
    PlaceInboundsForTy T b_ret.ty_mr b_ret.place ∗
    ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt (adtFuel + 1) true innerTy
      (cast (sc.ctx.carrier_ref ρ innerTy .Mut) a_l1) mv_in b_ret.ty_mr cur_sub none ⊢@{IProp GF}
      ownCallValCore sc.env sc.ctx sc.bridge opaqueSpec γt (adtFuel + 1) false
        (.ref ρ innerTy .Mut) a_l1 (.Ptr b_ret.place.ptr) (.Ptr (.Ref .Mutable pt)) cur' none := by
  intro cur'
  have hcur_eq : (popCallMutBind false cur' ρ).1 = some b_ret ∧
      (popCallMutBind false cur' ρ).2 = cur_sub := by
    simp only [popCallMutBind, cur', Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    cases cur_sub; dsimp only
    congr 1; funext r; by_cases hr : r = ρ <;> simp [hr]
  conv => rhs; rw [ownCallValCore.eq_def]
  dsimp only
  have hb : (SymTy.ref ρ innerTy .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  simp only [hb, Bool.not_true, Bool.false_and, ↓reduceIte,
    beq_false_of_ne hne, hcur_eq.1, hcur_eq.2, hbor, Bool.false_eq_true]
  iintro ⟨Haddr, Hpts, Hinb, Hcore⟩
  iexists pt, mv_in
  isplitr
  · ipureintro; exact ⟨trivial, rfl, hlay_mr, hal, hinner, hinner.symm ▸ hbor, hinner.symm ▸ hnone, hlay_H⟩
  iframe Haddr Hpts Hinb Hcore

end ConcreteReturnCallRet

/-! ## Section 3: Concrete `main` / `pipe` `hin_bridge`s, `ShrReturnWands`, & Exit Assembly -/

section ConcreteBackBridges

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Cast-free linear payload list matching `writeSlotKeysRightProd` arity `(ks, τs, a)`. -/
noncomputable def SlotPayloadsOfRightProd {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat) :
    List BackSlotKey → (τs : List SymTy) → rightProdType (τs.map ctx.carrier) → IProp GF
  | [], [], _ => iprop(emp)
  | [k], [τ], a =>
    iprop(⌜SlotCarrierBridgeRel env ctx bridge τ a⌝ ∗
      LoanMutSlotPayload env ctx bridge L γt slotRes U k τ a)
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs, (a₁, tl) =>
    iprop((⌜SlotCarrierBridgeRel env ctx bridge τ₁ a₁⌝ ∗
        LoanMutSlotPayload env ctx bridge L γt slotRes U k₁ τ₁ a₁) ∗
      SlotPayloadsOfRightProd env ctx bridge L γt slotRes U (k₂ :: ks) (τ₂ :: τs) tl)
  | _, _, _ => iprop(⌜False⌝)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Self-contained `writeSlotKeysRightProd` → `WireSlotBag` bridge using
    `writeSlotKeysRightProd_eq_of_not_mem` and `SlotPayloadsOfRightProd`. -/
theorem writeSlotKeysRightProd_to_wireSlotBag
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat) :
    ∀ (ks : List BackSlotKey) (τs : List SymTy) (m m' : SlotValMap ctx)
      (a : rightProdType (τs.map ctx.carrier)),
      ks.Nodup → ks.length = τs.length →
      writeSlotKeysRightProd ctx m ks τs a = some m' →
      SlotPayloadsOfRightProd env ctx bridge L γt slotRes U ks τs a ⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes U (ks.zip τs) m'
  | [], [], _, _, (), _, _, _ => by
    unfold WireSlotBag SlotPayloadsOfRightProd
    rw [List.zip_nil_left]; exact (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
  | [k], [τ], m, m', a, _, _, hw => by
    simp only [writeSlotKeysRightProd, Option.some.injEq] at hw; subst hw
    unfold WireSlotBag SlotPayloadsOfRightProd
    rw [List.zip_cons_cons, List.zip_nil_right]
    refine .trans ?_ (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
    iintro ⟨%hbr, Hpay⟩
    unfold SlotResEntry; iexists a
    isplitr; · ipureintro; exact ⟨SlotValMap.getTyped?_insert_self m k τ a, hbr⟩
    · iexact Hpay
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs, m, m', (a₁, tl), hnd, hlen, hw => by
    rw [List.nodup_cons] at hnd; rw [writeSlotKeysRightProd] at hw
    have ih := writeSlotKeysRightProd_to_wireSlotBag env ctx bridge L γt slotRes U
      (k₂ :: ks) (τ₂ :: τs) (m.insert k₁ τ₁ a₁) m' tl hnd.2 (Nat.succ.inj hlen) hw
    unfold WireSlotBag at ih ⊢
    dsimp only [SlotPayloadsOfRightProd]
    rw [List.zip_cons_cons]
    refine .trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    iintro ⟨⟨%hbr₁, Hpay₁⟩, Htl⟩
    have hget₁ : m'.getTyped? k₁ τ₁ = some a₁ := by
      unfold SlotValMap.getTyped?
      rw [writeSlotKeysRightProd_eq_of_not_mem (k₂ :: ks) (τ₂ :: τs) (m.insert k₁ τ₁ a₁) m' tl k₁ hnd.1 hw]
      exact SlotValMap.getTyped?_insert_self m k₁ τ₁ a₁
    isplitl [Hpay₁]
    · unfold SlotResEntry; iexists a₁; isplitr; · ipureintro; exact ⟨hget₁, hbr₁⟩
      · iexact Hpay₁
    · iapply ih; iexact Htl
  | [], _ :: _, _, _, _, _, hlen, _ | _ :: _, [], _, _, _, _, hlen, _
  | [_], _ :: _ :: _, _, _, _, _, hlen, _ | _ :: _ :: _, [_], _, _, _, _, hlen, _ => by
    simp at hlen

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Concrete `WireSlotBag` extraction from `readSlotKeysRightProd?`: given `WireSlotBag` over
    `ks.zip τs` on `m_out`, extracts `a_out : rightProdType (τs.map ctx.carrier)` with
    `readSlotKeysRightProd? ctx m_out ks τs = some a_out` together with pointwise
    `SlotResEntry` resources for every slot in `(ks.zip τs)`! -/
theorem readSlotKeysRightProd?_of_wireSlotBag
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (m_out : SlotValMap ctx) :
    ∀ (ks : List BackSlotKey) (τs : List SymTy),
      ks.length = τs.length →
      WireSlotBag env ctx bridge L γt slotRes U (ks.zip τs) m_out ⊢@{IProp GF}
        ∃ a_out : rightProdType (τs.map ctx.carrier),
          ⌜readSlotKeysRightProd? ctx m_out ks τs = some a_out⌝ ∗
          WireSlotBag env ctx bridge L γt slotRes U (ks.zip τs) m_out := by
  intro ks; induction ks with
  | nil =>
    intro τs hlen; cases τs with
    | cons _ _ => simp at hlen
    | nil =>
      iintro Hbag
      iexists (); isplitr; · ipureintro; rfl
      · iexact Hbag
  | cons k₁ ks ih =>
    intro τs hlen; cases τs with
    | nil => simp at hlen
    | cons τ₁ τs =>
      cases ks with
      | nil =>
        cases τs with
        | cons _ _ => simp at hlen
        | nil =>
          unfold WireSlotBag
          rw [List.zip_cons_cons, List.zip_nil_right]
          refine (BigSepL.bigSepL_singleton (PROP := IProp GF)).mp.trans ?_
          iintro Hs
          icases SlotResEntry_extract_key $$ Hs with ⟨%hhas, Hs⟩
          obtain ⟨a₁, ha₁⟩ := Option.isSome_iff_exists.mp hhas
          iexists a₁
          isplitr; · ipureintro; simp [readSlotKeysRightProd?, ha₁]
          · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; iexact Hs
      | cons k₂ ks =>
        cases τs with
        | nil => simp at hlen
        | cons τ₂ τs =>
          have hlen' : (k₂ :: ks).length = (τ₂ :: τs).length := Nat.succ.inj hlen
          unfold WireSlotBag at ih ⊢
          rw [List.zip_cons_cons]
          refine (BigSepL.bigSepL_cons (PROP := IProp GF)).mp.trans ?_
          iintro ⟨Hhd, Htl⟩
          icases SlotResEntry_extract_key $$ Hhd with ⟨%hhas, Hhd⟩
          obtain ⟨a₁, ha₁⟩ := Option.isSome_iff_exists.mp hhas
          icases ih (τ₂ :: τs) hlen' $$ Htl with ⟨%tl, %htl, Htl'⟩
          iexists (a₁, tl)
          isplitr; · ipureintro; simp [readSlotKeysRightProd?, bind, Option.bind, ha₁, htl]
          · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hhd Htl'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `[P1-FIFC-2]` For any initial abstraction `A` (`A.id ∈ initResAbsIds initRes`),
    `CharonFnExtPinInv` guarantees `edgesExtraIn = []`, `edgesExtraOut = []`, and
    all incident `ectx.edgeRes` channels simplify to `emp`. -/
theorem finalSymDag_initAbs_noEdges_spec
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (initRes : InitSymResult)
    {L₀ : LLBC.Loan → LLBC.Loan} {S₀ : ShrLoanPin T GF Eff pc}
    {slotRes₀ : SlotResMap sc.ctx GF} {initOutShrPhysLoans : List LLBC.Loan}
    {Ω_end : SymState} {env_end : SymExecEnv sc.ctx} {wit : CharonStateWit sc γt Ω_end env_end}
    (hpin : CharonFnExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_end env_end wit)
    (A : RegionAbs) (haid : A.id ∈ initResAbsIds initRes) :
    edgesExtraIn wit.edges A.id = [] ∧
    edgesExtraOut wit.edges A.id = [] ∧
    (∀ m, ([∗list] pid ∈ A.parents, wit.ectx.edgeRes pid A.id m) ⊣⊢@{IProp GF} iprop(emp)) ∧
    (∀ m, ([∗list] cid ∈ wit.ectx.consumers A.id, wit.ectx.edgeRes A.id cid m) ⊣⊢@{IProp GF} iprop(emp)) := by
  have haux : ∀ (xs : List AbsId) (f : AbsId → IProp GF),
      (∀ x ∈ xs, f x ⊣⊢@{IProp GF} iprop(emp)) →
      ([∗list] x ∈ xs, f x) ⊣⊢@{IProp GF} iprop(emp) := by
    intro xs f hf; induction xs with
    | nil => exact BigSepL.bigSepL_nil
    | cons x xs ih =>
      refine BigSepL.bigSepL_cons.trans ?_
      refine (BI.sep_congr (hf x (.head _)) (ih fun y hy => hf y (.tail _ hy))).trans ?_
      exact BI.emp_sep
  exact ⟨List.map_eq_nil_iff.mpr (List.filter_eq_nil_iff.mpr fun e he hc =>
      (hpin.noInitEdges e he).2 (beq_iff_eq.mp hc ▸ haid)),
    List.map_eq_nil_iff.mpr (List.filter_eq_nil_iff.mpr fun e he hp =>
      (hpin.noInitEdges e he).1 (beq_iff_eq.mp hp ▸ haid)),
    fun m => haux A.parents _ fun pid _ => hpin.noInitEdgeRes pid A.id m (Or.inr haid),
    fun m => haux (wit.ectx.consumers A.id) _ fun cid _ => hpin.noInitEdgeRes A.id cid m (Or.inl haid)⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `[P2-2]` Thin adapter forwarding a `WireSlotBag`-routed `main` closure step `hInWire`
    (typically built with `finalSymDag_wireRoute_{in,out}_of_entries`) into
    `finalSymDag_mainBackClosure_of_ownAbsDag` to yield `MainBackClosureSpec` directly. -/
theorem finalSymDag_main_hin_bridge_of_wire
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (initRes : InitSymResult)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (binds : AeneasCallBinds T GF Eff pc sc.ctx initRes.info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc sc.ctx)
    {Ω_end : SymState} {env_end : SymExecEnv sc.ctx} {wit : CharonStateWit sc γt Ω_end env_end}
    (contract : FinalSymContract) (hinfo : contract.info = initRes.info) (ρ : RegionVar)
    (spec : BackClosureSpec) (A : RegionAbs)
    (hInWire : ∀ a_in,
      OwnMainSlotTuple sc.env sc.ctx sc.bridge opaqueSpec γt ρ
        (initRes.info.sig.output.directMutSlotTysAt ρ).length (initRes.info.sig.output.projMutSlotTysAt ρ).length
        (if initRes.info.sig.nestedInnerRegions.contains ρ then initRes.info.sig.output.nestedMutInnerSlotsAt ρ else []).length
        (initRes.info.sig.output.projMutOrigAdtTysAt ρ)
        (if initRes.info.sig.nestedInnerRegions.contains ρ then initRes.info.sig.output.nestedMutOrigInnerTysAt ρ else [])
        (retCur.mutBinds ρ) (retCur.projMutBinds ρ) (retCur.nestedMutBinds ρ) (retCur.nestedProjMutBinds ρ)
        (wirePreds.mainInWire ρ) (unpackRightProd sc.ctx (mainInSlotTysAt initRes.info ρ) a_in) ⊢@{IProp GF}
      ∃ m₀ : SlotValMap sc.ctx,
        ⌜writeSlotKeysRightProd sc.ctx (SlotValMap.empty sc.ctx)
            (finalSpecInKeys contract.info ρ false spec.inEntries (some contract.retVal) env_end.innerOrigin)
            (mainInSlotTysAt contract.info ρ) (cast (by rw [hinfo]) a_in) = some m₀⌝ ∗
        InterpAbsInEntries sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U m₀ A.entries ∗
        WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (wit.ectx.inWiresOf A.id) m₀ ∗
        ([∗list] pid ∈ A.parents, wit.ectx.edgeRes pid A.id m₀) ∗
        ([∗list] p ∈ edgesExtraIn wit.edges A.id, p.2 m₀) ∗
        (∀ m_out : SlotValMap sc.ctx,
          ⌜OutputKeyDom A (wit.ectx.outWiresOf A.id) (wit.ectx.retiredWires A.id) m_out⌝ -∗
          InterpAbsOutEntries sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U m_out A.entries (wit.F_abs A.id) -∗
          WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (wit.ectx.outWiresOf A.id) m_out -∗
          ([∗list] cid ∈ wit.ectx.consumers A.id, wit.ectx.edgeRes A.id cid m_out) -∗
          ([∗list] p ∈ edgesExtraOut wit.edges A.id, p.2 m_out) -∗
          let m_final := m_out.union (routeRetNestedLoans sc.ctx contract.info.sig.nestedInnerRegions
            contract.info.sig.output contract.retVal m₀ env_end.innerOrigin)
          iprop(∃ a_out : rightProdType ((mainOutSlotTysAt initRes.info ρ).map sc.ctx.carrier),
            ⌜readSlotKeysRightProd? sc.ctx m_final
                (finalSpecOutKeys initRes ρ false spec.outEntries (some contract.retVal) env_end.innerOrigin)
                (mainOutSlotTysAt contract.info ρ) = some (cast (by rw [hinfo]) a_out)⌝ ∗
            OwnMainSlotTuple sc.env sc.ctx sc.bridge opaqueSpec γt ρ
              (initRes.info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length
              (initRes.info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length
              (if initRes.info.sig.nestedInnerRegions.contains ρ then initRes.info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ) else []).length
              (initRes.info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt ρ))
              (if initRes.info.sig.nestedInnerRegions.contains ρ then initRes.info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ) else [])
              (binds.mutBinds ρ) (binds.projMutBinds ρ) (binds.nestedMutBinds ρ) (binds.nestedProjMutBinds ρ)
              (wirePreds.mainOutWire ρ) (unpackRightProd sc.ctx (mainOutSlotTysAt initRes.info ρ) a_out)
              (fun r => binds.shrBinds r ++ retCur.shrBinds r) wirePreds.nestedInTicket)))
    (TermPost : TerminationInfo → IProp GF)
    (hfind : contract.backClosures.find? (fun s => s.region == ρ && !s.isPipe) = some spec)
    (hAid : A.id = spec.absId) :
    OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx env_end wit.edges A (wit.F_abs A.id) ⊢@{IProp GF}
      MainBackClosureSpec sc.env sc.ctx sc.bridge opaqueSpec sc.MSpecs TermPost binds retCur wirePreds γt ρ
        (cast (by rw [hinfo]) (synthesizeSlotClosure sc.ctx initRes contract env_end ρ false
          (mainInSlotTysAt contract.info ρ) (mainOutSlotTysAt contract.info ρ))) :=
  finalSymDag_mainBackClosure_of_ownAbsDag sc γt initRes opaqueSpec TermPost binds retCur wirePreds
    contract hinfo ρ spec A hfind hAid hInWire

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `[P2-2]` Thin adapter forwarding a `WireSlotBag`-routed `pipe` closure step `hInWire`
    (typically built with `finalSymDag_wireRoute_{in,out}_of_entries`) into
    `finalSymDag_pipeBackClosure_of_ownAbsDag` to yield `PipeBackClosureSpec` directly. -/
theorem finalSymDag_pipe_hin_bridge_of_wire
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (initRes : InitSymResult)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (binds : AeneasCallBinds T GF Eff pc sc.ctx initRes.info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc sc.ctx)
    {Ω_end : SymState} {env_end : SymExecEnv sc.ctx} {wit : CharonStateWit sc γt Ω_end env_end}
    (contract : FinalSymContract) (hinfo : contract.info = initRes.info) (ρ : RegionVar)
    (spec : BackClosureSpec) (A : RegionAbs)
    (hInWire : ∀ a_in,
      OwnPipeInNestedSlots sc.env sc.ctx sc.bridge opaqueSpec wirePreds γt ρ
        (collectOuterMutLoansForInnerList sc.ctx opaqueSpec γt ρ false initRes.info.sig.inputs
          (unpackRightProd sc.ctx initRes.info.sig.inputs binds.a_args) binds.toCursor).1
        (binds.nestedProjMutBinds ρ)
        ((unpackRightProd sc.ctx (pipeInSlotTysAt initRes.info ρ) a_in).take
          (initRes.info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ)).length)
        (fun r => binds.shrBinds r ++ retCur.shrBinds r) -∗
      ([∗list] k ↦ p ∈ (unpackRightProd sc.ctx (pipeInSlotTysAt initRes.info ρ) a_in).drop
          (initRes.info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ)).length, wirePreds.pipeInWire ρ k p.1 p.2) -∗
      ∃ m₀ : SlotValMap sc.ctx,
        ⌜writeSlotKeysRightProd sc.ctx (SlotValMap.empty sc.ctx)
            (finalSpecInKeys contract.info ρ true spec.inEntries (some contract.retVal) env_end.innerOrigin)
            (pipeInSlotTysAt contract.info ρ) (cast (by rw [hinfo]) a_in) = some m₀⌝ ∗
        InterpAbsInEntries sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U m₀ A.entries ∗
        WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (wit.ectx.inWiresOf A.id) m₀ ∗
        ([∗list] pid ∈ A.parents, wit.ectx.edgeRes pid A.id m₀) ∗
        ([∗list] p ∈ edgesExtraIn wit.edges A.id, p.2 m₀) ∗
        (∀ m_out : SlotValMap sc.ctx,
          ⌜OutputKeyDom A (wit.ectx.outWiresOf A.id) (wit.ectx.retiredWires A.id) m_out⌝ -∗
          InterpAbsOutEntries sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U m_out A.entries (wit.F_abs A.id) -∗
          WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (wit.ectx.outWiresOf A.id) m_out -∗
          ([∗list] cid ∈ wit.ectx.consumers A.id, wit.ectx.edgeRes A.id cid m_out) -∗
          ([∗list] p ∈ edgesExtraOut wit.edges A.id, p.2 m_out) -∗
          ∃ a_out : rightProdType ((pipeOutSlotTysAt initRes.info ρ).map sc.ctx.carrier),
            ⌜readSlotKeysRightProd? sc.ctx m_out
                (finalSpecOutKeys initRes ρ true spec.outEntries (some contract.retVal) env_end.innerOrigin)
                (pipeOutSlotTysAt contract.info ρ) = some (cast (by rw [hinfo]) a_out)⌝ ∗
            OwnPipeOutNestedSlots sc.env sc.ctx sc.bridge opaqueSpec wirePreds γt ρ 0
              (initRes.info.sig.output.nestedMutOrigInnerTysAt ρ) (retCur.nestedProjMutBinds ρ)
              ((unpackRightProd sc.ctx (pipeOutSlotTysAt initRes.info ρ) a_out).take
                (initRes.info.sig.output.nestedMutInnerSlotsAt ρ).length)
              (fun r => binds.shrBinds r ++ retCur.shrBinds r) ∗
            ([∗list] k ↦ p ∈ (unpackRightProd sc.ctx (pipeOutSlotTysAt initRes.info ρ) a_out).drop
                (initRes.info.sig.output.nestedMutInnerSlotsAt ρ).length, wirePreds.pipeOutWire ρ k p.1 p.2)))
    (TermPost : TerminationInfo → IProp GF)
    (hfind : contract.backClosures.find? (fun s => s.region == ρ && s.isPipe) = some spec)
    (hAid : A.id = spec.absId) :
    OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx env_end wit.edges A (wit.F_abs A.id) ⊢@{IProp GF}
      PipeBackClosureSpec sc.env sc.ctx sc.bridge opaqueSpec sc.MSpecs TermPost binds retCur wirePreds γt ρ
        (cast (by rw [hinfo]) (synthesizeSlotClosure sc.ctx initRes contract env_end ρ true
          (pipeInSlotTysAt contract.info ρ) (pipeOutSlotTysAt contract.info ρ))) :=
  finalSymDag_pipeBackClosure_of_ownAbsDag sc γt initRes opaqueSpec TermPost binds retCur wirePreds
    contract hinfo ρ spec A hfind hAid hInWire

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem wireSlotBag_perm {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat} {ks₁ ks₂ : List (BackSlotKey × SymTy)}
    (hperm : ks₁.Perm ks₂) (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L γt slotRes U ks₁ m ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U ks₂ m :=
  BigSepL.bigSepL_perm (PROP := IProp GF) hperm

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem wireSlotBag_congr_getTyped? {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {ks : List (BackSlotKey × SymTy)} {m₁ m₂ : SlotValMap ctx}
    (h : ∀ p ∈ ks, m₁.getTyped? p.1 p.2 = m₂.getTyped? p.1 p.2) :
    WireSlotBag env ctx bridge L γt slotRes U ks m₁ ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U ks m₂ := by
  induction ks with
  | nil => simp only [WireSlotBag_nil]; exact .rfl
  | cons p ks ih =>
    refine (WireSlotBag_cons env ctx bridge L γt slotRes p ks m₁).trans ?_
    refine .trans ?_ (WireSlotBag_cons env ctx bridge L γt slotRes p ks m₂).symm
    have hhd : SlotResEntry env ctx bridge L γt slotRes U p.1 p.2 m₁ =
        SlotResEntry env ctx bridge L γt slotRes U p.1 p.2 m₂ := by
      unfold SlotResEntry; rw [h p (.head _)]
    rw [hhd]
    exact BI.sep_congr .rfl (ih fun q hq => h q (.tail _ hq))

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `[P2-2]` Concrete `WireSlotBag` input-side routing adapter for `main`/`pipe`:
    given `writeSlotKeysRightProd ... = some m₀` and `SlotPayloadsOfRightProd`, produces
    `InterpAbsInEntries ... m₀ A.entries` and `WireSlotBag ... (ectx.inWiresOf A.id) m₀`
    by splitting `WireSlotBag` along permutations of `(inKeys ++ inWires)`. -/
theorem finalSymDag_wireRoute_in_of_entries
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (L : LLBC.Loan → LLBC.Loan) (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (ectx : EdgeResCtx sc.ctx GF) (A : RegionAbs)
    (ks : List BackSlotKey) (τs : List SymTy)
    (m₀ : SlotValMap sc.ctx) (a_in : rightProdType (τs.map sc.ctx.carrier))
    (hnd : ks.Nodup) (hlen : ks.length = τs.length)
    (hw : writeSlotKeysRightProd sc.ctx (SlotValMap.empty sc.ctx) ks τs a_in = some m₀)
    (hperm : (ks.zip τs).Perm (A.entries.flatMap absInKeysOfEntry ++ ectx.inWiresOf A.id)) :
    SlotPayloadsOfRightProd sc.env sc.ctx sc.bridge L γt slotRes U ks τs a_in ⊢@{IProp GF}
      InterpAbsInEntries sc.env sc.ctx sc.bridge L γt slotRes U m₀ A.entries ∗
      WireSlotBag sc.env sc.ctx sc.bridge L γt slotRes U (ectx.inWiresOf A.id) m₀ := by
  refine (writeSlotKeysRightProd_to_wireSlotBag sc.env sc.ctx sc.bridge L γt slotRes U ks τs
    (SlotValMap.empty sc.ctx) m₀ a_in hnd hlen hw).trans ?_
  refine (wireSlotBag_perm sc.env sc.ctx sc.bridge L γt slotRes (U := U) hperm m₀).1.trans ?_
  refine (WireSlotBag_append sc.env sc.ctx sc.bridge L γt slotRes (U := U) _ _ m₀).1.trans ?_
  iintro ⟨Hin, Hwire⟩
  isplitl [Hin]
  · iapply (InterpAbsInEntries_equiv_wireSlotBag sc.env sc.ctx sc.bridge L γt slotRes (U := U) m₀ A.entries).2
    iexact Hin
  · iexact Hwire

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `[P2-2]` Concrete `WireSlotBag` output-side routing adapter for `main`/`pipe`:
    converts `InterpAbsOutEntries ... m_out A.entries` + `WireSlotBag ... (ectx.outWiresOf A.id) m_out`
    into `readSlotKeysRightProd? sc.ctx m_final ks_out τs_out = some a_out` and
    `WireSlotBag ... (ks_out.zip τs_out) m_final`. -/
theorem finalSymDag_wireRoute_out_of_entries
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {slotRes : SlotResMap sc.ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx sc.ctx GF} {A : RegionAbs} {fs : List AbsEntryFrac}
    (hlen_A : A.entries.length = fs.length)
    (m_out m_final : SlotValMap sc.ctx)
    (ks_out : List BackSlotKey) (τs_out : List SymTy)
    (hlen_k : ks_out.length = τs_out.length)
    (hm_agree : ∀ p ∈ ks_out.zip τs_out, m_final.getTyped? p.1 p.2 = m_out.getTyped? p.1 p.2)
    (hperm : (A.entries.flatMap absOutKeysOfEntry ++ ectx.outWiresOf A.id).Perm (ks_out.zip τs_out)) :
    InterpAbsOutEntries sc.env sc.ctx sc.bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs -∗
    WireSlotBag sc.env sc.ctx sc.bridge L γt slotRes U (ectx.outWiresOf A.id) m_out -∗
      ∃ a_out : rightProdType (τs_out.map sc.ctx.carrier),
        ⌜readSlotKeysRightProd? sc.ctx m_final ks_out τs_out = some a_out⌝ ∗
        WireSlotBag sc.env sc.ctx sc.bridge L γt slotRes U (ks_out.zip τs_out) m_final := by
  iintro Hout Hwire
  ihave Hbag_abs := (InterpAbsOutEntries_equiv_wireSlotBag sc.env sc.ctx sc.bridge L Γ Γ_symB S γt
    slotRes (U := U) m_out A.entries fs hlen_A).1 $$ Hout
  ihave Hbag_all := (WireSlotBag_append sc.env sc.ctx sc.bridge L γt slotRes (U := U)
      (A.entries.flatMap absOutKeysOfEntry) (ectx.outWiresOf A.id) m_out).2 $$ [Hbag_abs Hwire]
  · iframe Hbag_abs Hwire
  ihave Hbag_ks := (wireSlotBag_perm sc.env sc.ctx sc.bridge L γt slotRes (U := U) hperm m_out).1 $$ Hbag_all
  ihave Hbag_fin := (wireSlotBag_congr_getTyped? (U := U) fun p hp => (hm_agree p hp).symm).1 $$ Hbag_ks
  iapply (readSlotKeysRightProd?_of_wireSlotBag sc.env sc.ctx sc.bridge L γt slotRes U m_final ks_out τs_out hlen_k)
  iexact Hbag_fin

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Concrete shared-borrow return recovery for `InitSymResult` calls (`binds.compoundShrBinds ρ = []`)
    over `(wit.Γ_symB_free, wit.F_abs_free)`, `wit.callShrBag.inv`, `absLedger'.inv`, and
    `wit.extShrRetired` with effectful unparking `NaPool γt (↑unsyncN) -∗ ... -∗ |={⊤}=> ...`
    (`[P1-B16-FIF-4]`). -/
theorem finalSymDag_shrReturnWands_of_initExtShr
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (initRes : InitSymResult)
    {L₀ : LLBC.Loan → LLBC.Loan} {S₀ : ShrLoanPin T GF Eff pc}
    {slotRes₀ : SlotResMap sc.ctx GF} {initOutShrPhysLoans : List LLBC.Loan}
    {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc}
    (binds : AeneasCallBinds T GF Eff pc sc.ctx initRes.info) (retCur : CallBindCursor T GF Eff pc)
    {Ω_end : SymState} {env_end : SymExecEnv sc.ctx} {wit : CharonStateWit sc γt Ω_end env_end}
    {F_loc' : LocalId → BorShrFracMap} {F_anon' : LLBC.Unnamed → BorShrFracMap}
    (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω_end
      F_loc' F_anon' wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym)
    (hpin : CharonFnExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_end env_end wit)
    (hnd : (Ω_end.abs.map RegionAbs.id).Nodup)
    (hbi : ∀ ρ ∈ initRes.info.sig.activeRegions, binds.compoundShrBinds ρ = [])
    (hret_to_in :
      InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω_end ∗
      wit.callShrBag.inv ∗ absLedger'.inv ∗
      ([∗list] r ∈ wit.extShrRetired, CharonExtRetEntryProp wit.callShrBag.relays r) ⊢@{IProp GF}
      [∗list] ρ ∈ initRes.info.sig.activeRegions,
        (NaPool γt (↑unsyncN) -∗
          ([∗list] b_ret ∈ retCur.shrBinds ρ,
              (b_ret.loan ↦addr b_ret.place) ∗ b_ret.H_in.shrHiPlace γt b_ret.q b_ret.place b_ret.a_hi b_ret.w b_ret.u) -∗
          |={⊤}=> NaPool γt (↑unsyncN) ∗
            ([∗list] b_in ∈ binds.shrBinds ρ,
              (b_in.loan ↦addr b_in.place) ∗ b_in.H_in.shrHiPlace γt b_in.q b_in.place b_in.a_hi b_in.w b_in.u))) :
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω_end ∗
    wit.callShrBag.inv ∗ absLedger'.inv ∗
    ([∗list] r ∈ wit.extShrRetired, CharonExtRetEntryProp wit.callShrBag.relays r) ⊢@{IProp GF}
      ShrReturnWands opaqueSpec binds retCur γt := by
  have _ := hpin; have _ := hnd
  exact finalSymDag_shrReturnWands_flat sc γt initRes binds retCur absLedger' hbi hret_to_in

/-- `[P1-6]` Direct `FnSoundTop.FnInitAndFinalHyp` builder wiring `entryInit`, `finalTeardown`,
    and `extPin : AstCallerInfo T ac → AeneasCallBinds ... → CharonExtPinHook T GF sc → IProp GF`
    directly into `FnSoundTop.fn_sound_of_borrowChecks` (`0` intermediate concrete wrapper struct!). -/
noncomputable def mkFnInitAndFinalHyp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (opaqueAdts : List TypeDeclId) (initRes : InitSymResult)
    (sc : CharonStateCtx T GF Eff pc krate fd) (ac : AstFunCtx T GF pc SemCtx.empty)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (extStable : CharonExtPinHook T GF sc → Prop := fun _ => True)
    (hsc_ctx : sc.ctx = hvalid.ctx) (hstd : hvalid.ctx = hvalid.stdCtx)
    (extPin : AstCallerInfo T ac → AeneasCallBinds T GF Eff pc hvalid.ctx info →
      CharonExtPinHook T GF sc → IProp GF)
    (hEntry :
      ∀ (ci : AstCallerInfo T ac)
        (ret_ptr : ThinPointer (BasicProvenance Unit))
        (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
        (args : SpecList (MrValue × _root_.MiniRust.Ty))
        (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info),
        arg_ptrs.length = ac.sb.argCount →
        args.length = ac.sb.argCount →
        ∀ (hinit : InitSymDag krate fd aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
            initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state),
        StaticGlobalSigValid initRes.state
          (l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts) →
        ⊢@{IProp GF}
          OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds ci.γt args -∗
          sc.sglob.inv -∗
          ∃ D : IProp GF,
            ⌜AstEntryDerefAll pc TermPost ci.tid ac.mfn D ac.mfn.args args⌝ ∗
            D ∗
            (∀ (fr0 : StackFrame (BasicMem T))
               (st0 : AstState T ac ci ac.sb.body.statements),
              ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
                fr0.func = ac.mfn ∧
                fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
                fr0.extra = () ∧
                List.Perm fr0.locals.entries ((ac.mfn.ret, ret_ptr) :: ac.mfn.args.zip arg_ptrs) ∧
                LLBC.IrisExt.specMapSorted fr0.locals ∧
                (∀ l p, fr0.locals.get l = some p →
                  ∃ lid pty, (lid, pty) ∈ ac.pf.locals ∧ l = ⟨mkName lid⟩)⌝ -∗
              AstEntryFrame ac ci ∅ -∗
              live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
              live_frame_args_pts T pc.env fr0 ac.mfn.args arg_ptrs args -∗
              D -∗
              |==> ∃ (Ω_rt : RtLocMap GhostSlotVal) (env₀ : SymExecEnv sc.ctx)
                  (extHook : CharonExtPinHook T GF sc),
                ⌜let env₀_v : SymExecEnv hvalid.ctx := cast (by rw [hsc_ctx]) env₀
                 let hieq : initRes.info = info :=
                   Option.some.inj ((fn_initSymDag_inferSigSlots_eq hinit).symm.trans hinf)
                 extStable extHook ∧
                 env₀_v.innerOrigin = id ∧
                 env₀_v.usedOrigins = initRes.state.allLoans ∧
                 env₀_v.backs = initParamBacks hvalid.ctx initRes ∧
                 InitParamEnv krate opaqueAdts hvalid.ctx
                   (hstd.symm ▸ l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
                   initRes.state initRes.info initRes.paramVals
                   (cast (by rw [hieq]) binds.a_args)
                   env₀_v.vals⌝ ∗
                AstEntryFrame ac ci Ω_rt ∗
                LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask
                  (iprop(CharonStateInterp sc ci.γt ci.γf fr0 initRes.state env₀ extHook ∗
                    extPin ci binds extHook))))
    (hFinal :
      ∀ (ci : AstCallerInfo T ac) (extHook : CharonExtPinHook T GF sc)
        (fr_end : StackFrame (BasicMem T))
        (Ω_end Ω_fin : SymState) (contract : FinalSymContract)
        (valOf : SymExecEnv hvalid.ctx → Option (hvalid.ctx.carrier contract.info.sig.output))
        (env_end : SymExecEnv sc.ctx)
        (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
        (a_ret : hvalid.ctx.carrier contract.info.sig.output)
        (res_spec :
          if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info adtMap
          else hvalid.ctx.carrier info.sig.output),
        fr_end.func = ac.mfn →
        LLBC.IrisExt.specMapSorted fr_end.locals →
        FinalSymDag krate initRes Ω_end opaqueAdts Ω_fin contract →
        FinalRetExtract krate opaqueAdts fd hvalid.ctx
          (hstd.symm ▸ l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          Ω_end contract valOf →
        (∀ hmut : contract.info.sig.hasNonStaticMutSignature = true,
          ∃ hinf_eq : contract.info = info,
            res_spec = cast (by subst hinf_eq; simp [hadt, hmut])
              (a_ret, synthesizeFinalBackTuple hvalid.ctx initRes contract (cast (by rw [hsc_ctx]) env_end))) →
        (∀ hno : contract.info.sig.hasNonStaticMutSignature = false,
          ∃ hinf_eq : contract.info = info,
            res_spec = cast (by subst hinf_eq; simp [hno]) a_ret) →
        valOf (cast (by rw [hsc_ctx]) env_end) = some a_ret →
        CharonStateInterp sc ci.γt ci.γf fr_end Ω_end env_end extHook -∗
        extPin ci binds extHook -∗
        NaPool ci.γt (↑unsyncN) -∗
        LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask
          (iprop(∃ (ret_local_ptr : ThinPointer (BasicProvenance Unit)) (ret_val : MrValue)
              (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
              (rest_slots : List (LocalName × ThinPointer (BasicProvenance Unit)))
              (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc hvalid.ctx)
              (D_ret : IProp GF),
            ⌜List.Perm fr_end.locals.entries ((ac.mfn.ret, ret_local_ptr) :: rest_slots) ∧
              ret_local_ptr.provenance = some (ret_id, ()) ∧
              ci.callee_ret_ty.layout? T = some (.Sized ret_sz ret_al) ∧
              ci.callee_ret_ty.Wf T pc.env.prog ∧
              (D_ret ⊢@{IProp GF}
                WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val ci.callee_ret_ty).run) @>
                  langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D_ret }})⌝ ∗
            D_ret ∗
            stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
            live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1)
              ret_val ci.callee_ret_ty ∗
            listSep (live_local_slot_res T pc.env ac.mfn) rest_slots ∗
            (D_ret -∗
              NaPool ci.γt (↑unsyncN) ∗
              OwnCallRetAndBacks hvalid.env hvalid.ctx hvalid.bridge opaqueSpec MSpecs TermPost
                binds retCur wirePreds ci.γt (cast (by rw [hadt]) res_spec) ret_val)))) :
    FnInitAndFinalHyp hvalid opaqueAdts initRes sc ac TermPost MSpecs opaqueSpec info hinf hadt extStable where
  hsc_ctx       := hsc_ctx
  hstd          := hstd
  extPin        := extPin
  entryInit     := hEntry
  finalTeardown := hFinal

/-- `[P2-B16-FIFE-1]` Concrete `extPin` predicate tying `CharonExtPinHook` inside `FnInitAndFinalHyp`
    to `charonExtPinHook sc ci.γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans`. -/
noncomputable def charonFnExtPin
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (initRes : InitSymResult)
    (sc : CharonStateCtx T GF Eff pc krate fd) (ac : AstFunCtx T GF pc SemCtx.empty)
    (info : InferredSigSlots)
    (pinBindsInv : AstCallerInfo T ac → AeneasCallBinds T GF Eff pc hvalid.ctx info →
      (LLBC.Loan → LLBC.Loan) → ShrLoanPin T GF Eff pc → SlotResMap sc.ctx GF →
      List LLBC.Loan → IProp GF := fun _ _ _ _ _ _ => iprop(emp))
    (ci : AstCallerInfo T ac) (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (extHook : CharonExtPinHook T GF sc) : IProp GF :=
  iprop(∃ (L₀ : LLBC.Loan → LLBC.Loan) (S₀ : ShrLoanPin T GF Eff pc)
      (slotRes₀ : SlotResMap sc.ctx GF) (initOutShrPhysLoans : List LLBC.Loan),
    ⌜extHook = charonExtPinHook sc ci.γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans⌝ ∗
    pinBindsInv ci binds L₀ S₀ slotRes₀ initOutShrPhysLoans)

/-- `[P2-B16-FIFE-1]` Concrete exit teardown theorem assembling `charonFnExtPin`,
    `finalSymDag_extract_ownCallRet`, `BackTupleSpec`, and `ShrReturnWands` into the exact
    `FnInitAndFinalHyp.finalTeardown` postcondition (`LUpd1` + `OwnCallRetAndBacks`). -/
theorem finalSymDag_teardown_to_callRetAndBacks
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (opaqueAdts : List TypeDeclId) (initRes : InitSymResult)
    (sc : CharonStateCtx T GF Eff pc krate fd) (ac : AstFunCtx T GF pc SemCtx.empty)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (info : InferredSigSlots) (hadt : hvalid.ctx.adtMap = adtMap)
    (pinBindsInv : AstCallerInfo T ac → AeneasCallBinds T GF Eff pc hvalid.ctx info →
      (LLBC.Loan → LLBC.Loan) → ShrLoanPin T GF Eff pc → SlotResMap sc.ctx GF →
      List LLBC.Loan → IProp GF := fun _ _ _ _ _ _ => iprop(emp))
    (hsc_ctx : sc.ctx = hvalid.ctx) (hstd : hvalid.ctx = hvalid.stdCtx)
    (hsc_κ : sc.env.hκ.toInstCtx = ac.κ) (hScOpaque : sc.opaqueAdts = opaqueAdts)
    (_hScEnv : HEq sc.env hvalid.env) (_hScBridge : HEq sc.bridge hvalid.bridge)
    (hScSglob : HEq sc.sglobSig (l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
    (ci : AstCallerInfo T ac) (extHook : CharonExtPinHook T GF sc)
    (fr_end : StackFrame (BasicMem T))
    (Ω_end Ω_fin : SymState) (contract : FinalSymContract)
    (valOf : SymExecEnv hvalid.ctx → Option (hvalid.ctx.carrier contract.info.sig.output))
    (env_end : SymExecEnv sc.ctx)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (a_ret : hvalid.ctx.carrier contract.info.sig.output)
    (res_spec :
      if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info adtMap
      else hvalid.ctx.carrier info.sig.output)
    (hfunc_end : fr_end.func = ac.mfn)
    (hsort_end : LLBC.IrisExt.specMapSorted fr_end.locals)
    (hfin : FinalSymDag krate initRes Ω_end opaqueAdts Ω_fin contract)
    (hret_ext : FinalRetExtract krate opaqueAdts fd hvalid.ctx
      (hstd.symm ▸ l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
      Ω_end contract valOf)
    (hmut_eq : ∀ hmut : contract.info.sig.hasNonStaticMutSignature = true,
      ∃ hinf_eq : contract.info = info,
        res_spec = cast (by subst hinf_eq; simp [hadt, hmut])
          (a_ret, synthesizeFinalBackTuple hvalid.ctx initRes contract (cast (by rw [hsc_ctx]) env_end)))
    (hnomut_eq : ∀ hno : contract.info.sig.hasNonStaticMutSignature = false,
      ∃ hinf_eq : contract.info = info,
        res_spec = cast (by subst hinf_eq; simp [hno]) a_ret)
    (hval : valOf (cast (by rw [hsc_ctx]) env_end) = some a_ret)
    (ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (hloc0 : fr_end.locals.get ⟨mkName 0⟩ = some ret_local_ptr)
    (hperm : List.Perm fr_end.locals.entries ((ac.mfn.ret, ret_local_ptr) :: (pref ++ suff)))
    (hndg0 : 0 ≠ 1 ∨ sc.dropRoot? = none)
    (hty0 : sc.localTy? 0 = some contract.info.sig.output)
    (hpty0 : ∃ pty0, sc.localPty? 0 = some pty0)
    (hret_ty_eq : ∀ {rty : ResolvedTy} {ret_pty : PolyTyId},
      sc.localPty? 0 = some ret_pty → sc.env.hκ.toInstCtx.resolvePoly? ret_pty false 64 = .ok rty →
      rty.ty = ci.callee_ret_ty)
    (hwf_ret : ci.callee_ret_ty.Wf T pc.env.prog)
    (htear_other : ∀ wit : CharonStateWit sc ci.γt Ω_end env_end,
      ∀ {L₀ : LLBC.Loan → LLBC.Loan} {S₀ : ShrLoanPin T GF Eff pc}
        {slotRes₀ : SlotResMap sc.ctx GF} {initOutShrPhysLoans : List LLBC.Loan},
      CharonFnExtPinInv sc ci.γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_end env_end wit →
      StateWF krate sc.opaqueAdts sc.ext Ω_end →
      let F_loc' : LocalId → BorShrFracMap := fun x => if x == 0 then wit.F_loc 0 else BorShrFracMap.empty
      let F_anon' : LLBC.Unnamed → BorShrFracMap := fun u => if (wit.anonTy? u).isSome then BorShrFracMap.empty else wit.F_anon u
      LLBCFrame sc.env.hκ.toInstCtx ci.γt ci.γf -∗
      ([∗list] p ∈ (Ω_end.locals.erase 0).toList,
        OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr_end
          sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc p.1 p.2) -∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt wit.anonTy? wit.F_anon wit.llbcAnon Ω_end -∗
      wit.absLedger.inv ==∗
        LLBCFrame sc.env.hκ.toInstCtx ci.γt ci.γf ∗
        listSep (live_local_slot_res T pc.env fr_end.func) (pref ++ suff) ∗
        ∃ absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S ci.γt Ω_end
            F_loc' F_anon' wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym,
          ⌜absLedger'.entries.map (·.ℓ_root) = wit.absLedger.entries.map (·.ℓ_root)⌝ ∗
          absLedger'.inv)
    (hret_call : ∀ (wit : CharonStateWit sc ci.γt Ω_end env_end)
      {L₀ : LLBC.Loan → LLBC.Loan} {S₀ : ShrLoanPin T GF Eff pc}
      {slotRes₀ : SlotResMap sc.ctx GF} {initOutShrPhysLoans : List LLBC.Loan}
      (ret_id : AllocId) (ret_pty : PolyTyId) (rty : ResolvedTy),
      CharonFnExtPinInv sc ci.γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_end env_end wit →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω_end wit.Γ wit.Γ_symB wit.S wit.L env_end wit.vals_symB wit.extShrLoans →
      Ω_end.getLocal? 0 = some (.live contract.retVal) →
      sc.localPty? 0 = some ret_pty → sc.env.hκ.toInstCtx.resolvePoly? ret_pty false 64 = .ok rty →
      rty.ty = ci.callee_ret_ty →
      OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_loc 0)
        (stackPlace ret_id ret_local_ptr.addr) contract.retVal contract.info.sig.output ret_pty (wit.llbcLoc 0) ∗
      LoanPlaceBounds T wit.loanTy? ∗
      pinBindsInv ci binds L₀ S₀ slotRes₀ initOutShrPhysLoans ==∗
        ∃ (retCur : CallBindCursor T GF Eff pc) (rv : MrValue),
          live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) rv ci.callee_ret_ty ∗
          OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec retCur ci.γt
            (cast (by rw [hsc_ctx]) a_ret) rv ∗
          pinBindsInv ci binds L₀ S₀ slotRes₀ initOutShrPhysLoans)
    (hWrapBacksAndShr : ∀ (wit : CharonStateWit sc ci.γt Ω_end env_end)
      {L₀ : LLBC.Loan → LLBC.Loan} {S₀ : ShrLoanPin T GF Eff pc}
      {slotRes₀ : SlotResMap sc.ctx GF} {initOutShrPhysLoans : List LLBC.Loan}
      (retCur : CallBindCursor T GF Eff pc) (rv : MrValue)
      (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S ci.γt Ω_end
        (fun x => if x == 0 then wit.F_loc 0 else BorShrFracMap.empty)
        (fun u => if (wit.anonTy? u).isSome then BorShrFracMap.empty else wit.F_anon u)
        wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym),
      CharonFnExtPinInv sc ci.γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_end env_end wit →
      StateWF krate sc.opaqueAdts sc.ext Ω_end →
      CharonWireCoherent Ω_end env_end.innerOrigin wit.ectx →
      ExtRootLoanMapInj sc.ext Ω_end sc.sglob wit.L →
      CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag →
      CallShrWandsBag.fAbsFreeCoherent Ω_end wit.F_abs wit.F_abs_free wit.callShrBag →
      absLedger'.entries.map (·.ℓ_root) = wit.absLedger.entries.map (·.ℓ_root) →
      OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec retCur ci.γt
        (cast (by rw [hsc_ctx]) a_ret) rv -∗
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S ci.γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω_end env_end -∗
      InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S ci.γt wit.shrReqs wit.F_abs_free Ω_end -∗
      wit.callShrBag.inv -∗
      absLedger'.inv -∗ wit.statRes.inv -∗ wit.dynStatRes.inv -∗
      ([∗list] r ∈ wit.extShrRetired, CharonExtRetEntryProp wit.callShrBag.relays r) -∗
      pinBindsInv ci binds L₀ S₀ slotRes₀ initOutShrPhysLoans -∗
      NaPool ci.γt (↑unsyncN) -∗
      |={⊤}=> ∃ (retCur_v : CallBindCursor T GF Eff pc)
          (wirePreds : DagWirePreds T GF Eff pc hvalid.ctx) (D_ret : IProp GF),
        ⌜D_ret ⊢@{IProp GF}
          WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang rv ci.callee_ret_ty).run) @>
            langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D_ret }}⌝ ∗
        D_ret ∗
        (D_ret -∗
          NaPool ci.γt (↑unsyncN) ∗
          OwnCallRetAndBacks hvalid.env hvalid.ctx hvalid.bridge opaqueSpec MSpecs TermPost
            binds retCur_v wirePreds ci.γt (cast (by rw [hadt]) res_spec) rv)) :
    CharonStateInterp sc ci.γt ci.γf fr_end Ω_end env_end extHook -∗
    charonFnExtPin hvalid initRes sc ac info pinBindsInv ci binds extHook -∗
    NaPool ci.γt (↑unsyncN) -∗
    LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask
      (iprop(∃ (ret_local_ptr : ThinPointer (BasicProvenance Unit)) (ret_val : MrValue)
          (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
          (rest_slots : List (LocalName × ThinPointer (BasicProvenance Unit)))
          (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc hvalid.ctx)
          (D_ret : IProp GF),
        ⌜List.Perm fr_end.locals.entries ((ac.mfn.ret, ret_local_ptr) :: rest_slots) ∧
          ret_local_ptr.provenance = some (ret_id, ()) ∧
          ci.callee_ret_ty.layout? T = some (.Sized ret_sz ret_al) ∧
          ci.callee_ret_ty.Wf T pc.env.prog ∧
          (D_ret ⊢@{IProp GF}
            WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val ci.callee_ret_ty).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D_ret }})⌝ ∗
        D_ret ∗
        stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
        live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1)
          ret_val ci.callee_ret_ty ∗
        listSep (live_local_slot_res T pc.env ac.mfn) rest_slots ∗
        (D_ret -∗
          NaPool ci.γt (↑unsyncN) ∗
          OwnCallRetAndBacks hvalid.env hvalid.ctx hvalid.bridge opaqueSpec MSpecs TermPost
            binds retCur wirePreds ci.γt (cast (by rw [hadt]) res_spec) ret_val))) := by
  have _ := hsort_end; have _ := hmut_eq; have _ := hnomut_eq
  iintro Hst Hext Hpool_u
  irevert Hext; unfold charonFnExtPin; iintro Hext
  icases Hext with ⟨%L₀, %S₀, %slotRes₀, %initOutShrPhysLoans, %hext_eq, HpinBinds⟩
  rw [hext_eq]
  rw [← hsc_κ]
  unfold LUpd1 LUpd
  iintro Hframe Hpool_m
  have hret_ext_sc : FinalRetExtract krate sc.opaqueAdts fd sc.ctx sc.sglobSig Ω_end contract
      (cast (by rw [← hsc_ctx]) valOf) := by
    have aux : ∀ (op₁ op₂ : List TypeDeclId) (hop : op₁ = op₂)
        (ctx₁ ctx₂ ctx_std : PolyTyCtx Eff krate fd) (hctx : ctx₁ = ctx₂) (hcs : ctx₂ = ctx_std)
        (sg₁ : StaticGlobalSig Eff krate fd ctx₁)
        (sg_std : StaticGlobalSig Eff krate fd ctx_std)
        (hsg : HEq sg₁ sg_std)
        (v : SymExecEnv ctx₂ → Option (ctx₂.carrier contract.info.sig.output)),
        FinalRetExtract krate op₂ fd ctx₂ (hcs.symm ▸ sg_std) Ω_end contract v →
        FinalRetExtract krate op₁ fd ctx₁ sg₁ Ω_end contract (cast (by rw [← hctx]) v) := by
      intro op₁ op₂ hop ctx₁ ctx₂ ctx_std hctx hcs sg₁ sg_std hsg v hr
      subst hop; subst hctx; subst hcs; cases hsg; exact hr
    exact aux sc.opaqueAdts opaqueAdts hScOpaque sc.ctx hvalid.ctx hvalid.stdCtx hsc_ctx hstd
      sc.sglobSig (l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
      hScSglob valOf hret_ext
  have hfin_sc : FinalSymDag krate initRes Ω_end sc.opaqueAdts Ω_fin contract := by
    rw [hScOpaque]; exact hfin
  let valOf_sc : SymExecEnv sc.ctx → Option (sc.ctx.carrier contract.info.sig.output) :=
    cast (by rw [← hsc_ctx]) valOf
  let a_ret_sc : sc.ctx.carrier contract.info.sig.output :=
    cast (by rw [← hsc_ctx]) a_ret
  have hval_sc : valOf_sc env_end = some a_ret_sc := by
    have aux : ∀ (ctx₁ ctx₂ : PolyTyCtx Eff krate fd) (h : ctx₁ = ctx₂)
        (v : SymExecEnv ctx₂ → Option (ctx₂.carrier contract.info.sig.output))
        (e : SymExecEnv ctx₁) (a : ctx₂.carrier contract.info.sig.output),
        v (cast (by rw [h]) e) = some a →
        (cast (by rw [← h]) v : SymExecEnv ctx₁ → Option (ctx₁.carrier contract.info.sig.output)) e =
          some (cast (by rw [← h]) a) := by
      intro ctx₁ ctx₂ h v e a hv; subst h; exact hv
    exact aux sc.ctx hvalid.ctx hsc_ctx valOf env_end a_ret hval
  imod finalSymDag_extract_ownCallRet sc ci.γt ci.γf fr_end initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      opaqueSpec (pinBindsInv ci binds L₀ S₀ slotRes₀ initOutShrPhysLoans)
      hfin_sc hret_ext_sc a_ret_sc
      hval_sc ret_local_ptr ci.callee_ret_ty pref suff hndg0 hty0 hpty0 hloc0
      (fun wit hpin hwf => htear_other wit hpin hwf)
      (fun wit ret_id ret_pty rty hpin hcoh hloc hpt hres hty =>
        hret_call wit ret_id ret_pty rty hpin hcoh hloc hpt hres hty)
      (fun hpt hres => hret_ty_eq hpt hres) $$ [Hst Hframe HpinBinds] with
    ⟨%wit, %retCur, %rv, %ret_id, %ret_sz, %ret_al, %absLedger',
      %⟨hpin, hprov, hlay, hwf, hwire, hinj, hsymBF, hfAbsF, hm_led⟩,
      Hframe2, Hret_tok, Hlive0, Hother, HcallRet, Hdag, Hshr, Hbag, HabsLed', Hstat, Hdyn, Hret, HpinBinds'⟩
  · iframe Hst Hframe HpinBinds
  imod hWrapBacksAndShr wit retCur rv absLedger' hpin hwf hwire hinj hsymBF hfAbsF hm_led
      $$ HcallRet Hdag Hshr Hbag HabsLed' Hstat Hdyn Hret HpinBinds' Hpool_u with
    ⟨%retCur_v, %wirePreds, %D_ret, %hderef, HD, Hback_wand⟩
  imodintro
  iframe Hframe2 Hpool_m
  iexists ret_local_ptr, rv, ret_id, ret_sz, ret_al, (pref ++ suff), retCur_v, wirePreds, D_ret
  isplitr
  · ipureintro; exact ⟨hperm, hprov, hlay, hwf_ret, hderef⟩
  isplitl [HD]; · iexact HD
  isplitl [Hret_tok]; · iexact Hret_tok
  isplitl [Hlive0]; · iexact Hlive0
  isplitl [Hother]; · rw [← hfunc_end]; iexact Hother
  · iexact Hback_wand

/-- `[P2-B16-FIFE-1]` End-to-end `FnSoundTop.FnInitAndFinalHyp` assembly wiring
    `fnInit_entryInit_of_decomp`, `charonFnExtPin`, and `finalSymDag_teardown_to_callRetAndBacks`. -/
noncomputable def mkFnInitAndFinalHyp_of_decompAndExit
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (opaqueAdts : List TypeDeclId) (initRes : InitSymResult)
    (sc : CharonStateCtx T GF Eff pc krate fd) (ac : AstFunCtx T GF pc SemCtx.empty)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (extStable : CharonExtPinHook T GF sc → Prop := fun _ => True)
    (pinBindsInv : AstCallerInfo T ac → AeneasCallBinds T GF Eff pc hvalid.ctx info →
      (LLBC.Loan → LLBC.Loan) → ShrLoanPin T GF Eff pc → SlotResMap sc.ctx GF →
      List LLBC.Loan → IProp GF := fun _ _ _ _ _ _ => iprop(emp))
    (hsc_ctx : sc.ctx = hvalid.ctx) (hstd : hvalid.ctx = hvalid.stdCtx)
    (hsc_κ : sc.env.hκ.toInstCtx = ac.κ) (hScOpaque : sc.opaqueAdts = opaqueAdts)
    (hext_sc : sc.ext = ExtSigEnv.ofInitEntries initRes.info initRes.extEntries initRes.extEntriesPipe)
    (hEnv : HiEnvEraseCoherent sc.env sc.ctx sc.bridge)
    (hScEnv : HEq sc.env hvalid.env) (hScBridge : HEq sc.bridge hvalid.bridge)
    (hScSglob : HEq sc.sglobSig (l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
    (hEntryDecomp : ∀ (ci : AstCallerInfo T ac)
      (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × _root_.MiniRust.Ty))
      (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
      (hinit : InitSymDag krate fd aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
        initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state),
      AstEntryDerefAll pc TermPost ci.tid ac.mfn
        (OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds ci.γt args)
        ac.mfn.args args ×'
      (∀ (fr0 : StackFrame (BasicMem T)),
        let hieq : initRes.info = info :=
          Option.some.inj ((fn_initSymDag_inferSigSlots_eq hinit).symm.trans hinf)
        let binds_sc : AeneasCallBinds T GF Eff pc sc.ctx initRes.info :=
          cast (by rw [hsc_ctx, hieq]) binds
        fr0.func = ac.mfn →
        fr0.locals.get ac.mfn.ret = some ret_ptr →
        InitArgDecompSpec sc ci.γt ci.γf fr0 ci.entryMask ci.callee_ret_ty initRes binds_sc args
          opaqueSpec (pinBindsInv ci binds)) ×'
      (∀ (fr0 : StackFrame (BasicMem T)),
        fr0.func = ac.mfn →
        List.Perm fr0.locals.entries ((ac.mfn.ret, ret_ptr) :: ac.mfn.args.zip arg_ptrs) →
        LLBC.IrisExt.specMapSorted fr0.locals →
        (∀ (d : ThinPointer (BasicProvenance Unit)), (fr0.locals.get fr0.func.ret |>.getD d) = ret_ptr) ∧
        fr0.locals.get ac.mfn.ret = some ret_ptr ∧
        fr0.func.args.filterMap fr0.locals.get = arg_ptrs) ×'
      (∀ L₀ S₀ slotRes₀ initOutShrPhysLoans,
        extStable (charonExtPinHook sc ci.γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans)))
    (hExitTeardown : ∀ (ci : AstCallerInfo T ac)
      (fr_end : StackFrame (BasicMem T))
      (Ω_end Ω_fin : SymState) (contract : FinalSymContract)
      (valOf : SymExecEnv hvalid.ctx → Option (hvalid.ctx.carrier contract.info.sig.output))
      (env_end : SymExecEnv sc.ctx)
      (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
      (a_ret : hvalid.ctx.carrier contract.info.sig.output)
      (res_spec :
        if info.sig.hasNonStaticMutSignature then
          hvalid.ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info adtMap
        else hvalid.ctx.carrier info.sig.output),
      fr_end.func = ac.mfn →
      LLBC.IrisExt.specMapSorted fr_end.locals →
      FinalSymDag krate initRes Ω_end opaqueAdts Ω_fin contract →
      FinalRetExtract krate opaqueAdts fd hvalid.ctx
        (hstd.symm ▸ l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        Ω_end contract valOf →
      (∀ hmut : contract.info.sig.hasNonStaticMutSignature = true,
        ∃ hinf_eq : contract.info = info,
          res_spec = cast (by subst hinf_eq; simp [hadt, hmut])
            (a_ret, synthesizeFinalBackTuple hvalid.ctx initRes contract (cast (by rw [hsc_ctx]) env_end))) →
      (∀ hno : contract.info.sig.hasNonStaticMutSignature = false,
        ∃ hinf_eq : contract.info = info,
          res_spec = cast (by subst hinf_eq; simp [hno]) a_ret) →
      valOf (cast (by rw [hsc_ctx]) env_end) = some a_ret →
      Σ' (ret_local_ptr : ThinPointer (BasicProvenance Unit))
         (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit)))
         (hloc0 : fr_end.locals.get ⟨mkName 0⟩ = some ret_local_ptr)
         (hperm : List.Perm fr_end.locals.entries ((ac.mfn.ret, ret_local_ptr) :: (pref ++ suff))),
        (0 ≠ 1 ∨ sc.dropRoot? = none) ∧
        sc.localTy? 0 = some contract.info.sig.output ∧
        (∃ pty0, sc.localPty? 0 = some pty0) ∧
        (∀ {rty : ResolvedTy} {ret_pty : PolyTyId},
          sc.localPty? 0 = some ret_pty → sc.env.hκ.toInstCtx.resolvePoly? ret_pty false 64 = .ok rty →
          rty.ty = ci.callee_ret_ty) ∧
        ci.callee_ret_ty.Wf T pc.env.prog ∧
        (∀ wit : CharonStateWit sc ci.γt Ω_end env_end,
          ∀ {L₀ : LLBC.Loan → LLBC.Loan} {S₀ : ShrLoanPin T GF Eff pc}
            {slotRes₀ : SlotResMap sc.ctx GF} {initOutShrPhysLoans : List LLBC.Loan},
          CharonFnExtPinInv sc ci.γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_end env_end wit →
          StateWF krate sc.opaqueAdts sc.ext Ω_end →
          let F_loc' : LocalId → BorShrFracMap := fun x => if x == 0 then wit.F_loc 0 else BorShrFracMap.empty
          let F_anon' : LLBC.Unnamed → BorShrFracMap := fun u => if (wit.anonTy? u).isSome then BorShrFracMap.empty else wit.F_anon u
          LLBCFrame sc.env.hκ.toInstCtx ci.γt ci.γf -∗
          ([∗list] p ∈ (Ω_end.locals.erase 0).toList,
            OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr_end
              sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc p.1 p.2) -∗
          OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt wit.anonTy? wit.F_anon wit.llbcAnon Ω_end -∗
          wit.absLedger.inv ==∗
            LLBCFrame sc.env.hκ.toInstCtx ci.γt ci.γf ∗
            listSep (live_local_slot_res T pc.env fr_end.func) (pref ++ suff) ∗
            ∃ absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S ci.γt Ω_end
                F_loc' F_anon' wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym,
              ⌜absLedger'.entries.map (·.ℓ_root) = wit.absLedger.entries.map (·.ℓ_root)⌝ ∗
              absLedger'.inv) ∧
        (∀ (wit : CharonStateWit sc ci.γt Ω_end env_end)
          {L₀ : LLBC.Loan → LLBC.Loan} {S₀ : ShrLoanPin T GF Eff pc}
          {slotRes₀ : SlotResMap sc.ctx GF} {initOutShrPhysLoans : List LLBC.Loan}
          (ret_id : AllocId) (ret_pty : PolyTyId) (rty : ResolvedTy),
          CharonFnExtPinInv sc ci.γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_end env_end wit →
          SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
            Ω_end wit.Γ wit.Γ_symB wit.S wit.L env_end wit.vals_symB wit.extShrLoans →
          Ω_end.getLocal? 0 = some (.live contract.retVal) →
          sc.localPty? 0 = some ret_pty → sc.env.hκ.toInstCtx.resolvePoly? ret_pty false 64 = .ok rty →
          rty.ty = ci.callee_ret_ty →
          OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_loc 0)
            (stackPlace ret_id ret_local_ptr.addr) contract.retVal contract.info.sig.output ret_pty (wit.llbcLoc 0) ∗
          LoanPlaceBounds T wit.loanTy? ∗
          pinBindsInv ci binds L₀ S₀ slotRes₀ initOutShrPhysLoans ==∗
            ∃ (retCur : CallBindCursor T GF Eff pc) (rv : MrValue),
              live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) rv ci.callee_ret_ty ∗
              OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec retCur ci.γt
                (cast (by rw [hsc_ctx]) a_ret) rv ∗
              pinBindsInv ci binds L₀ S₀ slotRes₀ initOutShrPhysLoans) ∧
        (∀ (wit : CharonStateWit sc ci.γt Ω_end env_end)
          {L₀ : LLBC.Loan → LLBC.Loan} {S₀ : ShrLoanPin T GF Eff pc}
          {slotRes₀ : SlotResMap sc.ctx GF} {initOutShrPhysLoans : List LLBC.Loan}
          (retCur : CallBindCursor T GF Eff pc) (rv : MrValue)
          (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S ci.γt Ω_end
            (fun x => if x == 0 then wit.F_loc 0 else BorShrFracMap.empty)
            (fun u => if (wit.anonTy? u).isSome then BorShrFracMap.empty else wit.F_anon u)
            wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym),
          CharonFnExtPinInv sc ci.γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_end env_end wit →
          StateWF krate sc.opaqueAdts sc.ext Ω_end →
          CharonWireCoherent Ω_end env_end.innerOrigin wit.ectx →
          ExtRootLoanMapInj sc.ext Ω_end sc.sglob wit.L →
          CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag →
          CallShrWandsBag.fAbsFreeCoherent Ω_end wit.F_abs wit.F_abs_free wit.callShrBag →
          absLedger'.entries.map (·.ℓ_root) = wit.absLedger.entries.map (·.ℓ_root) →
          OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec retCur ci.γt
            (cast (by rw [hsc_ctx]) a_ret) rv -∗
          InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S ci.γt
            wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω_end env_end -∗
          InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S ci.γt wit.shrReqs wit.F_abs_free Ω_end -∗
          wit.callShrBag.inv -∗
          absLedger'.inv -∗ wit.statRes.inv -∗ wit.dynStatRes.inv -∗
          ([∗list] r ∈ wit.extShrRetired, CharonExtRetEntryProp wit.callShrBag.relays r) -∗
          pinBindsInv ci binds L₀ S₀ slotRes₀ initOutShrPhysLoans -∗
          NaPool ci.γt (↑unsyncN) -∗
          |={⊤}=> ∃ (retCur_v : CallBindCursor T GF Eff pc)
              (wirePreds : DagWirePreds T GF Eff pc hvalid.ctx) (D_ret : IProp GF),
            ⌜D_ret ⊢@{IProp GF}
              WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang rv ci.callee_ret_ty).run) @>
                langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D_ret }}⌝ ∗
            D_ret ∗
            (D_ret -∗
              NaPool ci.γt (↑unsyncN) ∗
              OwnCallRetAndBacks hvalid.env hvalid.ctx hvalid.bridge opaqueSpec MSpecs TermPost
                binds retCur_v wirePreds ci.γt (cast (by rw [hadt]) res_spec) rv))) :
    FnInitAndFinalHyp hvalid opaqueAdts initRes sc ac TermPost MSpecs opaqueSpec info hinf hadt extStable :=
  mkFnInitAndFinalHyp hvalid opaqueAdts initRes sc ac TermPost MSpecs opaqueSpec info hinf hadt extStable
    hsc_ctx hstd (charonFnExtPin hvalid initRes sc ac info pinBindsInv)
    (fun ci ret_ptr arg_ptrs args binds _ _ hinit _ =>
      let hd := hEntryDecomp ci ret_ptr arg_ptrs args binds hinit
      fnInit_entryInit_of_decomp hvalid opaqueAdts initRes sc ac TermPost opaqueSpec info hinf
        hsc_ctx hstd hsc_κ hScOpaque hext_sc hEnv hScEnv hScBridge hScSglob
        (charonFnExtPin hvalid initRes sc ac info pinBindsInv) (pinBindsInv ci binds)
        ci ret_ptr arg_ptrs args binds hinit hd.1 hd.2.1
        (fun L₀ S₀ slotRes₀ initOutShrPhysLoans =>
          ⟨hd.2.2.2 L₀ S₀ slotRes₀ initOutShrPhysLoans, by
            iintro Hp; unfold charonFnExtPin; iexists L₀, S₀, slotRes₀, initOutShrPhysLoans
            isplitr
            · ipureintro; rfl
            · iexact Hp⟩)
        (fun fr0 hfn hpm hst => ⟨(hd.2.2.1 fr0 hfn hpm hst).1, (hd.2.2.1 fr0 hfn hpm hst).2.1⟩)
        (fun fr0 hfn hpm hst => (hd.2.2.1 fr0 hfn hpm hst).2.2))
    (fun ci extHook fr_end Ω_end Ω_fin contract valOf env_end binds a_ret res_spec
        hfn hsort hfin hret hmut hnomut hval =>
      let ⟨ret_local_ptr, pref, suff, hloc0, hperm,
          hndg0, hty0, hpty0, hret_ty_eq, hwf_ret, htear_other, hret_call, hWrap⟩ :=
        hExitTeardown ci fr_end Ω_end Ω_fin contract valOf env_end binds a_ret res_spec
          hfn hsort hfin hret hmut hnomut hval
      finalSymDag_teardown_to_callRetAndBacks hvalid opaqueAdts initRes sc ac TermPost MSpecs opaqueSpec
        info hadt pinBindsInv hsc_ctx hstd hsc_κ hScOpaque hScEnv hScBridge hScSglob ci extHook fr_end Ω_end Ω_fin
        contract valOf env_end binds a_ret res_spec hfn hsort hfin hret hmut hnomut hval
        ret_local_ptr pref suff hloc0 hperm hndg0 hty0 hpty0 hret_ty_eq hwf_ret
        htear_other hret_call hWrap)

/-- `[P2-B38-2]` Pure-domain variant of `mkFnInitAndFinalHyp_of_decompAndExit` that pre-wires
    `finalSymDag_tearNonRetSlots` so per-function proofs only supply pure frame-domain facts
    `(hndg_all, hloc_perm)` alongside `hret_call` and `hWrapBacksAndShr`. -/
noncomputable def mkFnInitAndFinalHyp_of_decompAndPureExit
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (opaqueAdts : List TypeDeclId) (initRes : InitSymResult)
    (sc : CharonStateCtx T GF Eff pc krate fd) (ac : AstFunCtx T GF pc SemCtx.empty)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (extStable : CharonExtPinHook T GF sc → Prop := fun _ => True)
    (pinBindsInv : AstCallerInfo T ac → AeneasCallBinds T GF Eff pc hvalid.ctx info →
      (LLBC.Loan → LLBC.Loan) → ShrLoanPin T GF Eff pc → SlotResMap sc.ctx GF →
      List LLBC.Loan → IProp GF := fun _ _ _ _ _ _ => iprop(emp))
    (hsc_ctx : sc.ctx = hvalid.ctx) (hstd : hvalid.ctx = hvalid.stdCtx)
    (hsc_κ : sc.env.hκ.toInstCtx = ac.κ) (hScOpaque : sc.opaqueAdts = opaqueAdts)
    (hext_sc : sc.ext = ExtSigEnv.ofInitEntries initRes.info initRes.extEntries initRes.extEntriesPipe)
    (hEnv : HiEnvEraseCoherent sc.env sc.ctx sc.bridge)
    (hScEnv : HEq sc.env hvalid.env) (hScBridge : HEq sc.bridge hvalid.bridge)
    (hScSglob : HEq sc.sglobSig (l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
    (hFuel : BundleFuelStable T pc.bundle)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hEntryDecomp : ∀ (ci : AstCallerInfo T ac)
      (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × _root_.MiniRust.Ty))
      (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
      (hinit : InitSymDag krate fd aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
        initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state),
      AstEntryDerefAll pc TermPost ci.tid ac.mfn
        (OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds ci.γt args)
        ac.mfn.args args ×'
      (∀ (fr0 : StackFrame (BasicMem T)),
        let hieq : initRes.info = info :=
          Option.some.inj ((fn_initSymDag_inferSigSlots_eq hinit).symm.trans hinf)
        let binds_sc : AeneasCallBinds T GF Eff pc sc.ctx initRes.info :=
          cast (by rw [hsc_ctx, hieq]) binds
        fr0.func = ac.mfn →
        fr0.locals.get ac.mfn.ret = some ret_ptr →
        InitArgDecompSpec sc ci.γt ci.γf fr0 ci.entryMask ci.callee_ret_ty initRes binds_sc args
          opaqueSpec (pinBindsInv ci binds)) ×'
      (∀ (fr0 : StackFrame (BasicMem T)),
        fr0.func = ac.mfn →
        List.Perm fr0.locals.entries ((ac.mfn.ret, ret_ptr) :: ac.mfn.args.zip arg_ptrs) →
        LLBC.IrisExt.specMapSorted fr0.locals →
        (∀ (d : ThinPointer (BasicProvenance Unit)), (fr0.locals.get fr0.func.ret |>.getD d) = ret_ptr) ∧
        fr0.locals.get ac.mfn.ret = some ret_ptr ∧
        fr0.func.args.filterMap fr0.locals.get = arg_ptrs) ×'
      (∀ L₀ S₀ slotRes₀ initOutShrPhysLoans,
        extStable (charonExtPinHook sc ci.γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans)))
    (hExitTeardown : ∀ (ci : AstCallerInfo T ac)
      (fr_end : StackFrame (BasicMem T))
      (Ω_end Ω_fin : SymState) (contract : FinalSymContract)
      (valOf : SymExecEnv hvalid.ctx → Option (hvalid.ctx.carrier contract.info.sig.output))
      (env_end : SymExecEnv sc.ctx)
      (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
      (a_ret : hvalid.ctx.carrier contract.info.sig.output)
      (res_spec :
        if info.sig.hasNonStaticMutSignature then
          hvalid.ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info adtMap
        else hvalid.ctx.carrier info.sig.output),
      fr_end.func = ac.mfn →
      LLBC.IrisExt.specMapSorted fr_end.locals →
      FinalSymDag krate initRes Ω_end opaqueAdts Ω_fin contract →
      FinalRetExtract krate opaqueAdts fd hvalid.ctx
        (hstd.symm ▸ l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        Ω_end contract valOf →
      (∀ hmut : contract.info.sig.hasNonStaticMutSignature = true,
        ∃ hinf_eq : contract.info = info,
          res_spec = cast (by subst hinf_eq; simp [hadt, hmut])
            (a_ret, synthesizeFinalBackTuple hvalid.ctx initRes contract (cast (by rw [hsc_ctx]) env_end))) →
      (∀ hno : contract.info.sig.hasNonStaticMutSignature = false,
        ∃ hinf_eq : contract.info = info,
          res_spec = cast (by subst hinf_eq; simp [hno]) a_ret) →
      valOf (cast (by rw [hsc_ctx]) env_end) = some a_ret →
      Σ' (ret_local_ptr : ThinPointer (BasicProvenance Unit))
         (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit)))
         (hloc0 : fr_end.locals.get ⟨mkName 0⟩ = some ret_local_ptr)
         (hperm : List.Perm fr_end.locals.entries ((ac.mfn.ret, ret_local_ptr) :: (pref ++ suff))),
        (0 ≠ 1 ∨ sc.dropRoot? = none) ∧
        sc.localTy? 0 = some contract.info.sig.output ∧
        (∃ pty0, sc.localPty? 0 = some pty0) ∧
        (∀ {rty : ResolvedTy} {ret_pty : PolyTyId},
          sc.localPty? 0 = some ret_pty → sc.env.hκ.toInstCtx.resolvePoly? ret_pty false 64 = .ok rty →
          rty.ty = ci.callee_ret_ty) ∧
        ci.callee_ret_ty.Wf T pc.env.prog ∧
        (∀ x ∈ (Ω_end.locals.erase 0).toList.map Prod.fst, x ≠ 1 ∨ sc.dropRoot? = none) ∧
        (pref ++ suff).Perm
          ((Ω_end.locals.erase 0).toList.filterMap fun p =>
            match fr_end.locals.get ⟨mkName p.1⟩ with | some ptr => some (⟨mkName p.1⟩, ptr) | none => none) ∧
        (∀ (wit : CharonStateWit sc ci.γt Ω_end env_end)
          {L₀ : LLBC.Loan → LLBC.Loan} {S₀ : ShrLoanPin T GF Eff pc}
          {slotRes₀ : SlotResMap sc.ctx GF} {initOutShrPhysLoans : List LLBC.Loan}
          (ret_id : AllocId) (ret_pty : PolyTyId) (rty : ResolvedTy),
          CharonFnExtPinInv sc ci.γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_end env_end wit →
          SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
            Ω_end wit.Γ wit.Γ_symB wit.S wit.L env_end wit.vals_symB wit.extShrLoans →
          Ω_end.getLocal? 0 = some (.live contract.retVal) →
          sc.localPty? 0 = some ret_pty → sc.env.hκ.toInstCtx.resolvePoly? ret_pty false 64 = .ok rty →
          rty.ty = ci.callee_ret_ty →
          OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_loc 0)
            (stackPlace ret_id ret_local_ptr.addr) contract.retVal contract.info.sig.output ret_pty (wit.llbcLoc 0) ∗
          LoanPlaceBounds T wit.loanTy? ∗
          pinBindsInv ci binds L₀ S₀ slotRes₀ initOutShrPhysLoans ==∗
            ∃ (retCur : CallBindCursor T GF Eff pc) (rv : MrValue),
              live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) rv ci.callee_ret_ty ∗
              OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec retCur ci.γt
                (cast (by rw [hsc_ctx]) a_ret) rv ∗
              pinBindsInv ci binds L₀ S₀ slotRes₀ initOutShrPhysLoans) ∧
        (∀ (wit : CharonStateWit sc ci.γt Ω_end env_end)
          {L₀ : LLBC.Loan → LLBC.Loan} {S₀ : ShrLoanPin T GF Eff pc}
          {slotRes₀ : SlotResMap sc.ctx GF} {initOutShrPhysLoans : List LLBC.Loan}
          (retCur : CallBindCursor T GF Eff pc) (rv : MrValue)
          (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S ci.γt Ω_end
            (fun x => if x == 0 then wit.F_loc 0 else BorShrFracMap.empty)
            (fun u => if (wit.anonTy? u).isSome then BorShrFracMap.empty else wit.F_anon u)
            wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym),
          CharonFnExtPinInv sc ci.γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_end env_end wit →
          StateWF krate sc.opaqueAdts sc.ext Ω_end →
          CharonWireCoherent Ω_end env_end.innerOrigin wit.ectx →
          ExtRootLoanMapInj sc.ext Ω_end sc.sglob wit.L →
          CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag →
          CallShrWandsBag.fAbsFreeCoherent Ω_end wit.F_abs wit.F_abs_free wit.callShrBag →
          absLedger'.entries.map (·.ℓ_root) = wit.absLedger.entries.map (·.ℓ_root) →
          OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec retCur ci.γt
            (cast (by rw [hsc_ctx]) a_ret) rv -∗
          InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S ci.γt
            wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω_end env_end -∗
          InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S ci.γt wit.shrReqs wit.F_abs_free Ω_end -∗
          wit.callShrBag.inv -∗
          absLedger'.inv -∗ wit.statRes.inv -∗ wit.dynStatRes.inv -∗
          ([∗list] r ∈ wit.extShrRetired, CharonExtRetEntryProp wit.callShrBag.relays r) -∗
          pinBindsInv ci binds L₀ S₀ slotRes₀ initOutShrPhysLoans -∗
          NaPool ci.γt (↑unsyncN) -∗
          |={⊤}=> ∃ (retCur_v : CallBindCursor T GF Eff pc)
              (wirePreds : DagWirePreds T GF Eff pc hvalid.ctx) (D_ret : IProp GF),
            ⌜D_ret ⊢@{IProp GF}
              WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang rv ci.callee_ret_ty).run) @>
                langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D_ret }}⌝ ∗
            D_ret ∗
            (D_ret -∗
              NaPool ci.γt (↑unsyncN) ∗
              OwnCallRetAndBacks hvalid.env hvalid.ctx hvalid.bridge opaqueSpec MSpecs TermPost
                binds retCur_v wirePreds ci.γt (cast (by rw [hadt]) res_spec) rv))) :
    FnInitAndFinalHyp hvalid opaqueAdts initRes sc ac TermPost MSpecs opaqueSpec info hinf hadt extStable :=
  mkFnInitAndFinalHyp_of_decompAndExit hvalid opaqueAdts initRes sc ac TermPost MSpecs opaqueSpec
    info hinf hadt extStable pinBindsInv hsc_ctx hstd hsc_κ hScOpaque hext_sc hEnv hScEnv hScBridge hScSglob
    hEntryDecomp
    (fun ci fr_end Ω_end Ω_fin contract valOf env_end binds a_ret res_spec
        hfn hsort hfin hret hmut hnomut hval =>
      let ⟨ret_local_ptr, pref, suff, hloc0, hperm,
          hndg0, hty0, hpty0, hret_ty_eq, hwf_ret, hndg_all, hloc_perm, hret_call, hWrap⟩ :=
        hExitTeardown ci fr_end Ω_end Ω_fin contract valOf env_end binds a_ret res_spec
          hfn hsort hfin hret hmut hnomut hval
      ⟨ret_local_ptr, pref, suff, hloc0, hperm, hndg0, hty0, hpty0, hret_ty_eq, hwf_ret,
        fun wit {_ _ _ _} _ hwf => finalSymDag_tearNonRetSlots hFuel sc ci.γt ci.γf fr_end initRes wit
          (hScOpaque ▸ hfin) hwf hDeinit hndg_all pref suff hloc_perm,
        hret_call, hWrap⟩)

end ConcreteBackBridges

/-! ## Section 4: Silent Kernel Sanity Canaries (`private example`) -/

section ExitSanityCanaries

private noncomputable example : @ownBorrowFreeArg_checkValueDeref = @ownBorrowFreeArg_checkValueDeref := rfl
private noncomputable example : @mutBorrowBind_checkValueDeref = @mutBorrowBind_checkValueDeref := rfl
private noncomputable example : @mutBorrowBind_inbounds_checkValueDeref = @mutBorrowBind_inbounds_checkValueDeref := rfl
private noncomputable example : @shrBorrowBind_checkValueDeref = @shrBorrowBind_checkValueDeref := rfl
private noncomputable example : @initArgDecompSpec_of_concrete = @initArgDecompSpec_of_concrete := rfl
private noncomputable example : @fnInit_entryInit_of_decomp = @fnInit_entryInit_of_decomp := rfl
private noncomputable example : @aligned_and_placeInboundsFor_of_loanPlaceBounds = @aligned_and_placeInboundsFor_of_loanPlaceBounds := rfl
private noncomputable example : @finalSymDag_retCall_refMut_borrowFree = @finalSymDag_retCall_refMut_borrowFree := rfl
private noncomputable example : @finalSymDag_retCall_refShr_borrowFree = @finalSymDag_retCall_refShr_borrowFree := rfl
private noncomputable example : @finalSymDag_retCall_refMut_unsized = @finalSymDag_retCall_refMut_unsized := rfl
private noncomputable example : @finalSymDag_retCall_refShr_unsized = @finalSymDag_retCall_refShr_unsized := rfl
private noncomputable example : @finalSymDag_retCall_pattern = @finalSymDag_retCall_pattern := rfl
private noncomputable example : @finalSymDag_retCall_box = @finalSymDag_retCall_box := rfl
private noncomputable example : @finalSymDag_ownCallValCore_refMut_nested = @finalSymDag_ownCallValCore_refMut_nested := rfl
private noncomputable example : @writeSlotKeysRightProd_to_wireSlotBag = @writeSlotKeysRightProd_to_wireSlotBag := rfl
private noncomputable example : @readSlotKeysRightProd?_of_wireSlotBag = @readSlotKeysRightProd?_of_wireSlotBag := rfl
private noncomputable example : @finalSymDag_main_hin_bridge_of_wire = @finalSymDag_main_hin_bridge_of_wire := rfl
private noncomputable example : @finalSymDag_pipe_hin_bridge_of_wire = @finalSymDag_pipe_hin_bridge_of_wire := rfl
private noncomputable example : @finalSymDag_wireRoute_in_of_entries = @finalSymDag_wireRoute_in_of_entries := rfl
private noncomputable example : @finalSymDag_wireRoute_out_of_entries = @finalSymDag_wireRoute_out_of_entries := rfl
private noncomputable example : @finalSymDag_shrReturnWands_of_initExtShr = @finalSymDag_shrReturnWands_of_initExtShr := rfl
private noncomputable example : @mkFnInitAndFinalHyp = @mkFnInitAndFinalHyp := rfl
private noncomputable example : @charonFnExtPin = @charonFnExtPin := rfl
private noncomputable example : @finalSymDag_teardown_to_callRetAndBacks = @finalSymDag_teardown_to_callRetAndBacks := rfl
private noncomputable example : @mkFnInitAndFinalHyp_of_decompAndExit = @mkFnInitAndFinalHyp_of_decompAndExit := rfl
private noncomputable example : @mkFnInitAndFinalHyp_of_decompAndPureExit = @mkFnInitAndFinalHyp_of_decompAndPureExit := rfl

end ExitSanityCanaries

end Aeneas.IrisWP
