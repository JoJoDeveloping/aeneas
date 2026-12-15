/-
  Phase-2 Reference-Misc Core Bundle, Pure Slice/Ref Helpers, & `borrowShr`/`borrowRes` Unsize Body
  (`Aeneas.IrisWP.EvalRvalSoundInstRefCore`, Milestone `M58` Part 2 / Instantiation Bridge).

  Target module path: `Proofs.Aeneas.IrisWP.EvalRvalSoundInstRefCore`
  Companion core module imported by `EvalRvalSoundInstRefMisc` (keeping every file strictly
  `≤ 3,450` LoC, `0` `sorry`s, `0` banned tokens):
  - **Section 1**: `CharonPlaceStepPinFocusWf` & Pure Reference/Slice/Layout Helpers.
  - **Section 2**: `StateWF`, `AnonMutPayloads`, & `CharonStateInterpBodyPending` unsize
    body-swap lemmas for `borrowShr` (`#27`) and `borrowRes` (`#29`).
-/
import Proofs.Aeneas.IrisWP.EvalRvalSoundInstAgg
import Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsFocus
import Proofs.Aeneas.IrisWP.OwnStateLedger
import Proofs.LLBC.ValOwnDst
import Proofs.LLBC.LivePlaceDst
import Proofs.LLBC.LivePlaceWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `CharonPlaceStepPinFocusWf` & Pure Reference/Slice/Layout Helpers -/

section PlaceStepPinFocusWfAndHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

/-- Shared Phase-2 concrete `placeStepPin`, slice-bridge, shareability, & read-target focusing
    obligations beyond `(hwf : CharonFunStaticWf sc ctx)` and `(hbase : CharonEvalStaticWf sc ctx)`.
    Every linear/Iris field is guarded on `CharonSimInv` / `CharonStateInterpBody` + `placeStepPin`,
    holding directly at the concrete `CharonFunStaticWf` / `CharonEvalStaticWf` constructor layer. -/
structure CharonPlaceStepPinFocusWf
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc SemCtx.empty)
    (hwf : CharonFunStaticWf sc ctx)
    (hbase : CharonEvalStaticWf sc ctx) : Type 2 where
  hpin_eq :
    hbase.placeStepPin = hwf.exprWf.placeStepPin
  hShareAll :
    ∀ (pty : PolyTyId) (rty : ResolvedTy),
      ctx.κ.resolvePoly? pty false 64 = .ok rty →
      ShareablePoly ctx.κ pty
  hBorrowsFreeze :
    ∀ {τ_pl : SymTy} {t_sub : TyApp} {rty_sub : ResolvedTy},
      SymTyAppCompat sc.env τ_pl t_sub →
      TyApp.resolve? T pc ctx.κ t_sub false 64 = .ok rty_sub →
      τ_pl.hasBorrows = true →
      rty_sub.pointee.freeze = true
  sliceCoh :
    CbSliceSemBridgeCoh sc.env
  huns_only_slice :
    ∀ τ_u, isUnsizedTarget sc.env τ_u = true → ∃ el, ovsStripPatternsCore τ_u = .slice el
  sliceSem_some :
    ∀ elemTy : SymTy,
      elemTy.hasBorrows = false →
      (∃ t : TyApp, SymTyAppCompat sc.env elemTy t) →
      (sc.env.resolveSem? (.slice elemTy)).isSome = true
  slice_elem_coh :
    ∀ {elemTy : SymTy} {I_slice : SemTyInterp T GF pc} {t_elem : TyApp} {rty_el : ResolvedTy},
      sc.env.resolveSem? (.slice elemTy) = some I_slice →
      SymTyAppCompat sc.env elemTy t_elem →
      TyApp.resolve? T pc ctx.κ t_elem false 64 = .ok rty_el →
      I_slice.resolvedTy.ty = .Slice rty_el.ty ∧
      ∃ (I_elem : SemTyInterp T GF pc) (br : SliceSemBridge pc I_elem I_slice),
        I_elem.resolvedTy.ty = rty_el.ty ∧
        (∀ γt p_e u, I_elem.ownPlace γt p_e u ⊣⊢@{IProp GF}
          (evalTyAppPreds sc.env.hκ.toInstCtx t_elem).ownPlace γt p_e u)
  hasLoanShrArray_findSome :
    ∀ {Ω : SymState} {ℓ : LLBC.Loan} {len : Nat},
      Ω.UniqueLoanDefs →
      Ω.hasLoanShrArray ℓ len = true →
      ∃ t_loan snap_et es,
        findLoanShr? Ω ℓ = some t_loan ∧
        t_loan.isHoleTarget = true ∧
        t_loan.read? Ω = some (.loanShr ℓ (.array snap_et es)) ∧
        es.length = len
  evalSymVal_array_to_slice :
    ∀ {Ω : SymState} {Γ : SymValEnv sc.ctx} {snap_et elemTy elemTy₂ : SymTy}
      {es : List SymVal} {len : Nat} {a_arr : sc.ctx.carrier (.array elemTy len)},
      elemTy.eqUpToErasedRegions elemTy₂ = true →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Γ (.array snap_et es) (.array elemTy len) a_arr →
      ∃ a_sl : sc.ctx.carrier (.slice elemTy₂),
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Γ (.array snap_et es) (.slice elemTy₂) a_sl
  unsizeMut_noBoxDeref :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (ℓ : LLBC.Loan) (ρ : RegionVar) (elemTy : SymTy) (len : Nat) (es : List SymVal)
      (mv_op : MrValue) (ty_op : Ty),
      Ω₁.hasLoanMutArray ℓ len = true →
      CharonSimInvPending sc ci TermPost extPin fr Ω₁
        [(.borrowMut ℓ (.array elemTy es), .ref ρ (.array elemTy len) .Mut, mv_op, ty_op)]
        env₁ extHook ⊢@{IProp GF}
        ⌜boxDerefPtrPlacesInVal (.array elemTy es) = []⌝ ∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(.borrowMut ℓ (.array elemTy es), .ref ρ (.array elemTy len) .Mut, mv_op, ty_op)]
          env₁ extHook
  placeStepPin_metadata_none :
    ∀ (fr : StackFrame (BasicMem T)) (Ω₁ : SymState)
      (pl : MiniRust.LLBC.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : Ty)
      (sz : Size) (al : Align),
      subTy.layout? T = some (.Sized sz al) →
      hbase.placeStepPin fr Ω₁ pl sp p_sub subTy ⊢@{IProp GF} ⌜p_sub.ptr.metadata = none⌝
  ownPlace_checkPtrDeref_inhabited :
    (∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
        {τ_pl : SymTy} {t_sub : TyApp} {rty_sub : ResolvedTy}
        (mutbl : Mutability) (p_sub : MrPlace) (v_llbc : LLBCVal),
        SymTyAppCompat sc.env τ_pl t_sub →
        TyApp.resolve? T pc ctx.κ t_sub false 64 = .ok rty_sub →
        rty_sub.pointee.layout.isSized = true →
        p_sub.ptr.metadata = none →
        v_llbc ≠ .bot →
        v_llbc.hasOuterLoan = false →
        (evalTyAppPreds ctx.κ t_sub).ownPlace ci.γt p_sub v_llbc ⊢@{IProp GF}
          (⌜rty_sub.pointee.inhabited = true⌝ ∗
            ptr_valid T pc.env p_sub.ptr (.Ref mutbl rty_sub.pointee) ∗
            (evalTyAppPreds ctx.κ t_sub).ownPlace ci.γt p_sub v_llbc)) ∧
    (∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
        {τ_pl : SymTy} {t_sub : TyApp} {rty_sub : ResolvedTy}
        (mutbl : Mutability) (p_sub : MrPlace) (v_llbc : LLBCVal),
        SymTyAppCompat sc.env τ_pl t_sub →
        TyApp.resolve? T pc ctx.κ t_sub false 64 = .ok rty_sub →
        rty_sub.pointee.layout.isSized = true →
        p_sub.ptr.metadata = none →
        v_llbc ≠ .bot →
        v_llbc.hasOuterLoan = false →
        (evalTyAppPreds ctx.κ t_sub).ownPlace ci.γt p_sub v_llbc ⊢@{IProp GF}
          WPi (embedLangStep ci.tid
              (pc.env.checkPtrDerefLang p_sub.ptr (.Ref mutbl rty_sub.pointee)).run) @>
            langH T (threadWP pc.env TermPost) NoErrPost; ⊤
            {{ fun () => (evalTyAppPreds ctx.κ t_sub).ownPlace ci.γt p_sub v_llbc }}) ∧
    (∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
        {τ_pl : SymTy} {H : HiTyRel T GF Eff pc}
        (mutbl : Mutability) (p_sub : MrPlace) (v_llbc : LLBCVal),
        sc.env.resolve? τ_pl = some H →
        H.semInterp.resolvedTy.pointee.layout.isSized = true →
        p_sub.ptr.metadata = none →
        v_llbc ≠ .bot →
        v_llbc.hasOuterLoan = false →
        H.semInterp.ownPlace ci.γt p_sub v_llbc ⊢@{IProp GF}
          (⌜H.semInterp.resolvedTy.pointee.inhabited = true⌝ ∗
            ptr_valid T pc.env p_sub.ptr (.Ref mutbl H.semInterp.resolvedTy.pointee) ∗
            H.semInterp.ownPlace ci.γt p_sub v_llbc)) ∧
    (∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
        {τ_pl : SymTy} {H : HiTyRel T GF Eff pc}
        (mutbl : Mutability) (p_sub : MrPlace) (v_llbc : LLBCVal),
        sc.env.resolve? τ_pl = some H →
        H.semInterp.resolvedTy.pointee.layout.isSized = true →
        p_sub.ptr.metadata = none →
        v_llbc ≠ .bot →
        v_llbc.hasOuterLoan = false →
        H.semInterp.ownPlace ci.γt p_sub v_llbc ⊢@{IProp GF}
          WPi (embedLangStep ci.tid
              (pc.env.checkPtrDerefLang p_sub.ptr (.Ref mutbl H.semInterp.resolvedTy.pointee)).run) @>
            langH T (threadWP pc.env TermPost) NoErrPost; ⊤
            {{ fun () => H.semInterp.ownPlace ci.γt p_sub v_llbc }})
  shrPlace_checkPtrDeref_inhabited :
    (∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
        {τ_pl : SymTy} {t_sub : TyApp} {rty_sub : ResolvedTy}
        (q : Qp) (p_sub : MrPlace) (u_llbc : LLBCVal),
        SymTyAppCompat sc.env τ_pl t_sub →
        TyApp.resolve? T pc ctx.κ t_sub false 64 = .ok rty_sub →
        rty_sub.pointee.layout.isSized = true →
        p_sub.ptr.metadata = none →
        0 < q →
        (evalTyAppPreds ctx.κ t_sub).shrPlace ci.γt q p_sub u_llbc ⊢@{IProp GF}
          (⌜rty_sub.pointee.inhabited = true⌝ ∗
            ptr_valid T pc.env p_sub.ptr (.Ref .Immutable rty_sub.pointee) ∗
            (evalTyAppPreds ctx.κ t_sub).shrPlace ci.γt q p_sub u_llbc)) ∧
    (∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
        {τ_pl : SymTy} {t_sub : TyApp} {rty_sub : ResolvedTy}
        (q : Qp) (p_sub : MrPlace) (u_llbc : LLBCVal),
        SymTyAppCompat sc.env τ_pl t_sub →
        TyApp.resolve? T pc ctx.κ t_sub false 64 = .ok rty_sub →
        rty_sub.pointee.layout.isSized = true →
        p_sub.ptr.metadata = none →
        0 < q →
        (evalTyAppPreds ctx.κ t_sub).shrPlace ci.γt q p_sub u_llbc ⊢@{IProp GF}
          WPi (embedLangStep ci.tid
              (pc.env.checkPtrDerefLang p_sub.ptr (.Ref .Immutable rty_sub.pointee)).run) @>
            langH T (threadWP pc.env TermPost) NoErrPost; ⊤
            {{ fun () => (evalTyAppPreds ctx.κ t_sub).shrPlace ci.γt q p_sub u_llbc }}) ∧
    (∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
        {τ_pl : SymTy} {H : HiTyRel T GF Eff pc}
        (q : Qp) (p_sub : MrPlace) (u_llbc : LLBCVal),
        sc.env.resolve? τ_pl = some H →
        H.semInterp.resolvedTy.pointee.layout.isSized = true →
        p_sub.ptr.metadata = none →
        0 < q →
        H.semInterp.shrPlace ci.γt q p_sub u_llbc ⊢@{IProp GF}
          (⌜H.semInterp.resolvedTy.pointee.inhabited = true⌝ ∗
            ptr_valid T pc.env p_sub.ptr (.Ref .Immutable H.semInterp.resolvedTy.pointee) ∗
            H.semInterp.shrPlace ci.γt q p_sub u_llbc)) ∧
    (∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
        {τ_pl : SymTy} {H : HiTyRel T GF Eff pc}
        (q : Qp) (p_sub : MrPlace) (u_llbc : LLBCVal),
        sc.env.resolve? τ_pl = some H →
        H.semInterp.resolvedTy.pointee.layout.isSized = true →
        p_sub.ptr.metadata = none →
        0 < q →
        H.semInterp.shrPlace ci.γt q p_sub u_llbc ⊢@{IProp GF}
          WPi (embedLangStep ci.tid
              (pc.env.checkPtrDerefLang p_sub.ptr (.Ref .Immutable H.semInterp.resolvedTy.pointee)).run) @>
            langH T (threadWP pc.env TermPost) NoErrPost; ⊤
            {{ fun () => H.semInterp.shrPlace ci.γt q p_sub u_llbc }})
  arrayShrPin_valLlbc :
    ∀ {γt : LLBCThreadId} {γf : GName} {fr : StackFrame (BasicMem T)}
      {Ω₁ : SymState} {v_bor : SymVal} {env₁ : SymExecEnv sc.ctx}
      (wit : CharonStateWit sc γt (pushPendingAnon Ω₁ v_bor) env₁)
      (extHook : CharonExtPinHook T GF sc)
      (ℓ : LLBC.Loan) (len : Nat) (e : ShrLoanPinEntry T GF Eff pc),
      Ω₁.hasLoanShrArray ℓ len = true →
      wit.S.get? (wit.L ℓ) = some e →
      (CharonStateInterpBodyPending sc γt γf fr Ω₁ [v_bor] env₁ wit extHook ⊢@{IProp GF}
        ⌜∃ vs, e.valLlbc = .array vs ∧ vs.length = len⌝ ∗
        CharonStateInterpBodyPending sc γt γf fr Ω₁ [v_bor] env₁ wit extHook)
  refSharedReuse_focus_read :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : Ty)
      (t : SymReadTarget) (ℓ : LLBC.Loan) (snap : SymVal) (ty : SymTy) (ρ : RegionVar)
      (a_val : sc.ctx.carrier ty) (ptrTy : PolyTyId) (pt : PtrType),
      CharonExtPinExprStable sc extHook →
      checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      PlaceBoundsOk Ω₁ sp → ResolvePlaceRead Ω₁ sp t →
      t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ snap) →
      (∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true) →
      valMatchesErasedTy krate sc.opaqueAdts snap ty = true →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals snap ty a_val →
      (∃ pt_poly, pc.bundle.polyTypes[ptrTy]? = some (.Ref .Immutable pt_poly) ∧
        TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty pt_poly) →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptrTy = .ok (.Ptr pt) →
      SymPlaceFocusRel hbase fr Ω₁ pl sp p_sub subTy -∗
      CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (pointee : PointeeInfo) (D : IProp GF),
          ⌜pt = .Ref .Immutable pointee ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkPtrDerefLang p_sub.ptr pt).run) @>
              langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          ptr_valid T pc.env p_sub.ptr pt ∗
          D ∗
          (ptr_valid T pc.env p_sub.ptr pt ∗ D -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInvPending sc ci TermPost extPin fr Ω₁
                [(.borrowShr ℓ ty, .ref ρ ty .Shared, .Ptr p_sub.ptr, .Ptr pt)]
                (env₁.mintFreshLoan Ω₁.allLoans ℓ) extHook))))
  refSharedStatic_focus_read :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : Ty)
      (gid : GlobalDeclId) (entry : Aeneas.Sym.StaticGlobalEntry Eff krate fd sc.ctx)
      (ptrTy : PolyTyId) (pt : PtrType),
      CharonExtPinExprStable sc extHook →
      checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      PlaceBoundsOk Ω₁ sp → ResolvePlaceRead Ω₁ sp (.global gid []) →
      sc.sglobSig gid = some entry →
      Ω₁.getStaticLoan? entry.loanId = some entry.symTy →
      (∃ pt_poly, pc.bundle.polyTypes[ptrTy]? = some (.Ref .Immutable pt_poly) ∧
        TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty pt_poly) →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptrTy = .ok (.Ptr pt) →
      SymPlaceFocusRel hbase fr Ω₁ pl sp p_sub subTy -∗
      CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (pointee : PointeeInfo) (D : IProp GF),
          ⌜pt = .Ref .Immutable pointee ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkPtrDerefLang p_sub.ptr pt).run) @>
              langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          ptr_valid T pc.env p_sub.ptr pt ∗
          D ∗
          (ptr_valid T pc.env p_sub.ptr pt ∗ D -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInvPending sc ci TermPost extPin fr Ω₁
                [(.borrowShr entry.loanId entry.symTy, .ref .erased entry.symTy .Shared, .Ptr p_sub.ptr, .Ptr pt)]
                env₁ extHook))))
  refFake_focus_read :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : Ty)
      (t : SymReadTarget) (v : SymVal) (ty : SymTy)
      (a_val : sc.ctx.carrier ty) (ptrTy : PolyTyId) (pt : PtrType),
      CharonExtPinExprStable sc extHook →
      checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      PlaceBoundsOk Ω₁ sp → ResolvePlaceRead Ω₁ sp t →
      ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t v ty →
      (∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true) →
      semValMatchesErasedTy krate sc.opaqueAdts v ty = true →
      v.srHasNoBot = true →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v ty a_val →
      (∃ pt_poly, pc.bundle.polyTypes[ptrTy]? = some (.Ref .Immutable pt_poly) ∧
        TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty pt_poly) →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptrTy = .ok (.Ptr pt) →
      SymPlaceFocusRel hbase fr Ω₁ pl sp p_sub subTy -∗
      CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (pointee : PointeeInfo) (D : IProp GF),
          ⌜pt = .Ref .Immutable pointee ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkPtrDerefLang p_sub.ptr pt).run) @>
              langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          ptr_valid T pc.env p_sub.ptr pt ∗
          D ∗
          (ptr_valid T pc.env p_sub.ptr pt ∗ D -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInvPending sc ci TermPost extPin fr Ω₁
                [(.borrowFake ty, .ref .erased ty .Shared, .Ptr p_sub.ptr, .Ptr pt)]
                env₁ extHook))))
  boxDerefTransmute_focus_read :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
      (kind : CastKind) (op : MiniRust.LLBC.Operand) (boxPl : MiniRust.LLBC.Place)
      (boxSp : SymPlace) (innerTy : SymTy) (rk : RefKind) (h_box : SymHole) (inner : SymVal)
      (destTy : MiniRust.LLBC.Ty) (tgt : PolyTyId) (innerExpr : PolyValueExpr)
      (targetTy : Ty) (mInner : ValueExpr),
      CharonExtPinExprStable sc extHook →
      checkRvalAstWf krate fd sc.ctx.aliasFuel (.UnaryOp (.Cast kind) op) destTy = true →
      (kind = .Other "BoxDerefTransmute" ∨ ∃ t, kind = .Transmute t ∧
        (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel t 0).map (·.substRegion RegionVar.normalizeSig) =
          some (.rawPtr innerTy rk)) →
      extractBoxPlaceAndTy? krate sc.ctx.aliasFuel op = some (boxPl, boxSp, innerTy) →
      checkPlaceAstWf krate fd sc.ctx.aliasFuel boxPl = true →
      PlaceBoundsOk Ω boxSp → ResolvePlace Ω boxSp h_box →
      h_box.read? Ω = some (.box inner) →
      RvalueLowers ctx.krate ctx.ptrSize pc.bundle (.UnaryOp (.Cast kind) op) destTy
        (.UnOp (.Cast (.Transmute tgt)) innerExpr) →
      RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.rawPtr innerTy rk) →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv tgt = .ok targetTy →
      ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv innerExpr mInner →
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ⊢@{IProp GF}
        ∃ (old_ty : Ty) (v_in : MrValue) (oldAl newAl : Align) (sz : Size) (bytes : AbstractBytes T)
          (raw_val : MrValue) (D : IProp GF),
          ⌜old_ty.layout T = .ret (.Sized sz oldAl) ∧
            targetTy.layout T = .ret (.Sized sz newAl) ∧
            old_ty.encode T v_in = .ret bytes ∧
            OptionT.run (targetTy.decode T bytes) = .ret (some raw_val) ∧
            (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang raw_val targetTy).run) @>
              langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          val_valid T pc.env raw_val targetTy ∗
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask
            { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
            mInner (fun v' ty' => iprop(⌜v' = v_in ∧ ty' = old_ty⌝ ∗ D)) ∗
          (val_valid T pc.env raw_val targetTy ∗ D -∗
            CharonSimInvPending sc ci TermPost extPin fr Ω
              [(.boxDerefPtr boxSp innerTy, .rawPtr innerTy rk, raw_val, targetTy)] env_exec extHook)
  placeStepPin_enum_variant_acc :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {ptId : PolyTyId} {variants : SpecMap Int Variant} {dt : IntType} {d_m : Discriminator}
      {sz : Size} {al : Align}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : Ty)
      (t : SymReadTarget) (v_sym : SymVal) (adtTy : SymTy),
      checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      symPlaceMatchesPlace pl sp = true →
      PlaceBoundsOk Ω₁ sp → ResolvePlaceRead Ω₁ sp t →
      ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t v_sym adtTy →
      TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty ptId →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok (.Enum variants dt d_m sz al) →
      hbase.placeStepPin fr Ω₁ pl sp p_sub subTy -∗
      CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (dq : DFrac) (d : Int) (data : MrValue),
          ⌜subTy = .Enum variants dt d_m sz al ∧
            (Ty.Enum variants dt d_m sz al).Wf T pc.env.prog ∧
            SpecInt.inBounds sz.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            (∀ tyId vid disc fs, v_sym = .variant tyId vid disc fs → d = disc) ∧
            (∀ σ id rs ts cs trs a_enum vid disc
                (payload : (fieldTys : List SymTy) × rightProdType (fieldTys.map sc.ctx.carrier)),
              adtTy = .adt id rs ts cs trs →
              (v_sym = .sym σ (.adt id rs ts cs trs) ∨ v_sym = .symB σ (.adt id rs ts cs trs)) →
              env₁.vals σ (.adt id rs ts cs trs) = some a_enum →
              sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_enum = some (vid, disc, payload) →
              d = disc)⌝ ∗
          live_place_pts T pc.env p_sub dq (.Variant d data) (.Enum variants dt d_m sz al) ∗
          live_place_inbounds T p_sub sz ∗
          (live_place_pts T pc.env p_sub dq (.Variant d data) (.Enum variants dt d_m sz al) -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook))))
  placeStepPin_slice_meta_valid :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      {ptrTy innerPtId : PolyTyId}
      (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Place) (sp : SymPlace) (p_sl : MrPlace) (subTy : Ty)
      (t : SymReadTarget) (v : SymVal)
      (elemTy : SymTy) (a_sl : sc.ctx.carrier (.slice elemTy))
      (mk : PointerMetaKind),
      checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      symPlaceMatchesPlace pl sp = true →
      PlaceBoundsOk Ω₁ sp → ResolvePlaceRead Ω₁ sp t →
      ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t v (.slice elemTy) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v (.slice elemTy) a_sl →
      pc.bundle.polyTypes[ptrTy]? = some (.RawPtr innerPtId) →
      TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty innerPtId →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptrTy = .ok (.Ptr (.Raw mk)) →
      let xs : List (sc.ctx.carrier elemTy) := cast (sc.ctx.carrier_slice elemTy) a_sl
      hbase.placeStepPin fr Ω₁ pl sp p_sl subTy -∗
      CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(⌜mk = .ElementCount ∧
            SpecInt.inBounds p_sl.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            p_sl.ptr.metadata = some (.ElementCount (Int.ofNat xs.length)) ∧
            (IntType.usizeTy T).canRepresent (Int.ofNat xs.length) = true⌝ ∗
          CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_inst_symTy_eqUpToRegions_ref_right
    {ρ : RegionVar} {inner : SymTy} {rk : RefKind} {τ' : SymTy}
    (h : (SymTy.ref ρ inner rk).eqUpToRegions τ' = true) :
    ∃ ρ' inner', τ' = .ref ρ' inner' rk ∧ inner.eqUpToRegions inner' = true := by
  have hsh := symTy_eqUpToRegions_iff_regionShapeEq.mp h
  cases τ' with
  | ref ρ' inner' rk' =>
    rw [RegionShapeEq, ophShapeErase.eq_def, ophShapeErase.eq_def] at hsh
    injection hsh with he _ hrk
    subst hrk
    exact ⟨ρ', inner', rfl, symTy_eqUpToRegions_iff_regionShapeEq.mpr he⟩
  | _ =>
    rw [RegionShapeEq, ophShapeErase.eq_def, ophShapeErase.eq_def] at hsh
    cases hsh

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_inst_symTy_eqUpToRegions_slice_right
    {elemTy : SymTy} {τ' : SymTy}
    (h : (SymTy.slice elemTy).eqUpToRegions τ' = true) :
    ∃ elemTy', τ' = .slice elemTy' ∧ elemTy.eqUpToRegions elemTy' = true := by
  have hsh := symTy_eqUpToRegions_iff_regionShapeEq.mp h
  cases τ' with
  | slice elemTy' =>
    rw [RegionShapeEq, ophShapeErase.eq_def, ophShapeErase.eq_def] at hsh
    injection hsh with he
    exact ⟨elemTy', rfl, symTy_eqUpToRegions_iff_regionShapeEq.mpr he⟩
  | _ =>
    rw [RegionShapeEq, ophShapeErase.eq_def, ophShapeErase.eq_def] at hsh
    cases hsh

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_inst_discriminant_not_isBare_of_wf
    {krate : Crate} {fd : FunDecl} {aliasFuel : Nat}
    {pl : MiniRust.LLBC.Place} {destTy : MiniRust.LLBC.Ty} {it : IntegerTy}
    (hrvWf : checkRvalAstWf krate fd aliasFuel (.Discriminant pl) destTy = true)
    (hdest : RvalDestTyMatches krate aliasFuel destTy (.scalar (.Integer it)))
    (hnotScal : ∀ it_d, destTy ≠ .Scalar (.Integer it_d)) :
    False := by
  simp only [checkRvalAstWf, Bool.and_eq_true] at hrvWf
  have hchk := hrvWf.1.2
  rcases hdest with ⟨τ_dest, hmap, heq⟩
  obtain rfl := symTy_eqUpToRegions_scalar_right heq
  simp only [Option.map_eq_some_iff] at hmap
  rcases hmap with ⟨τ₀, hof, hsub⟩
  have hτ₀_scal : τ₀ = .scalar (.Integer it) := by
    cases τ₀ with
    | scalar s =>
      rw [SymTy.substRegion.eq_def] at hsub
      injection hsub with hs; subst hs; rfl
    | _ =>
      rw [SymTy.substRegion.eq_def] at hsub
      cases hsub
  subst hτ₀_scal
  unfold checkScalarTyMatchesSym at hchk
  rw [hof] at hchk
  have heq_llbc : destTy = .Scalar (.Integer it) := by
    cases destTy with
    | Scalar s =>
      cases s with
      | Integer it' =>
        simp only [llbcTyEq, IntegerTy.beq, beq_iff_eq] at hchk
        simp [hchk]
      | _ => simp [llbcTyEq] at hchk
    | _ => simp [llbcTyEq] at hchk
  exact hnotScal it heq_llbc

theorem ers_inst_strip_ref_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ρ : RegionVar} {innerTy : SymTy} {rk : RefKind} {t : TyApp}
    (hcomp : SymTyAppCompat sc.env (.ref ρ innerTy rk) t) :
    ∃ id tyApps cArgs trArgs rty rTys rTrs innerPty,
      let t_core := TyApp.poly id tyApps cArgs trArgs
      let innerApp := TyApp.poly innerPty tyApps cArgs trArgs
      let mutbl : Mutability := match rk with | .Shared => .Immutable | .Mut => .Mutable
      SymTyAppCompat sc.env (.ref ρ innerTy rk) t_core ∧
      TyApp.TraitRefsWf T pc.env.prog t_core ∧ TyAppNoCycleStubs t_core ∧
      TyApp.resolve? T pc ctx.κ t_core false 64 = .ok rty ∧
      (∀ rty₀, TyApp.resolve? T pc ctx.κ t false 64 = .ok rty₀ → rty.ty = rty₀.ty) ∧
      TyApp.resolveList? T pc ctx.κ tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc ctx.κ trArgs = .ok rTrs ∧
      getPolyTy? pc.bundle id = .ok (.Ref mutbl innerPty) ∧
      rty.pointee.layout.isSized = true ∧
      SymTyAppCompat sc.env innerTy innerApp ∧
      (∀ rty_in pt,
        TyApp.resolve? T pc ctx.κ innerApp false 64 = .ok rty_in →
        rty.ty = .Ptr pt →
        pt = .Ref mutbl rty_in.pointee) := by
  have hκ := hwf.hκ
  have hrec : ∀ {τ' : SymTy} {t' : TyApp}, SymTyAppCompat sc.env τ' t' → τ' = .ref ρ innerTy rk →
      ∃ id tyApps cArgs trArgs rty rTys rTrs innerPty,
        let t_core := TyApp.poly id tyApps cArgs trArgs
        let innerApp := TyApp.poly innerPty tyApps cArgs trArgs
        let mutbl : Mutability := match rk with | .Shared => .Immutable | .Mut => .Mutable
        SymTyAppCompat sc.env (.ref ρ innerTy rk) t_core ∧
        TyApp.TraitRefsWf T pc.env.prog t_core ∧ TyAppNoCycleStubs t_core ∧
        TyApp.resolve? T pc ctx.κ t_core false 64 = .ok rty ∧
        (∀ rty₀, TyApp.resolve? T pc ctx.κ t' false 64 = .ok rty₀ → rty.ty = rty₀.ty) ∧
        TyApp.resolveList? T pc ctx.κ tyApps true 64 = .ok rTys ∧
        TyApp.resolveTraitArgs? T pc ctx.κ trArgs = .ok rTrs ∧
        getPolyTy? pc.bundle id = .ok (.Ref mutbl innerPty) ∧
        rty.pointee.layout.isSized = true ∧
        SymTyAppCompat sc.env innerTy innerApp ∧
        (∀ rty_in pt,
          TyApp.resolve? T pc ctx.κ innerApp false 64 = .ok rty_in →
          rty.ty = .Ptr pt →
          pt = .Ref mutbl rty_in.pointee) := by
    intro τ' t' hc; induction hc with
    | @typeVar _ _ _ _ _ _ _ rty_w _ _ hr_w _ _ _ _ hr_a _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, innerPty, rest⟩
      refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, innerPty,
        rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, (fun rty₀ h0 => by
          rw [hκ] at hr_w hr_a; rw [hr_w] at h0; cases h0; exact rest.2.2.2.2.1 rty_w hr_a),
        rest.2.2.2.2.2⟩
    | @adtAlias _ _ _ _ _ rty_w _ _ _ _ _ _ _ _ _ _ hr_w _ _ _ _ _ _ hr_a _ _ _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, innerPty, rest⟩
      refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, innerPty,
        rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, (fun rty₀ h0 => by
          rw [hκ] at hr_w hr_a; rw [hr_w] at h0; cases h0; exact rest.2.2.2.2.1 rty_w hr_a),
        rest.2.2.2.2.2⟩
    | @patternPoly _ _ _ _ _ _ _ rty_w rty_b _ _ hr_w _ _ _ hr_b hty_eq _ _ _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, innerPty, rest⟩
      refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, innerPty,
        rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, (fun rty₀ h0 => by
          rw [hκ] at hr_w hr_b; rw [hr_w] at h0; cases h0; exact (rest.2.2.2.2.1 rty_b hr_b).trans hty_eq),
        rest.2.2.2.2.2⟩
    | @refShr _ _ id tyApps cArgs trArgs rty rTys rTrs innerPty sz al hres hrl htrs hgp hlay hc_in =>
      intro heq; cases heq
      let t_core := TyApp.poly id tyApps cArgs trArgs
      have hc_self : SymTyAppCompat sc.env (.ref ρ innerTy .Shared) t_core :=
        .refShr hres hrl htrs hgp hlay hc_in
      obtain ⟨rty_w, htr_w, hnc_w, hres_w, _⟩ := hwf.exprWf.compat_resolves_wf _ t_core hc_self
      rw [hκ] at hres hrl htrs; rw [hres] at hres_w; cases hres_w
      have hsz : rty.pointee.layout.isSized = true := by
        have rty_wf := TyApp.resolve?_wf pc ctx.κ htr_w hres
        have hl := rty_wf.layout_eq; rw [hlay, Option.some.injEq] at hl
        rw [← hl]; simp [LayoutStrategy.isSized]
      refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, innerPty,
        hc_self, htr_w, hnc_w, hres, (fun rty₀ h0 => by rw [hres] at h0; cases h0; rfl),
        hrl, htrs, hgp, hsz, hc_in, fun rty_in pt hr_in hty_eq => ?_⟩
      have hres_ref : MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false 64 = .ok rty := by
        have h0 := hres
        rw [TyApp.resolve?_poly pc ctx.κ id tyApps cArgs trArgs false 64] at h0
        simp only [hrl, htrs, bind, Except.bind] at h0; exact h0
      have hres_in_m : MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } innerPty false 64 = .ok rty_in := by
        have h0 := hr_in
        rw [TyApp.resolve?_poly pc ctx.κ innerPty tyApps cArgs trArgs false 64] at h0
        simp only [hrl, htrs, bind, Except.bind] at h0; exact h0
      have hres_pt : MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } innerPty true 63 = .ok rty_in := by
        have h0 : MiniRust.Poly.resolvePoly? T pc.bundle
            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } innerPty false 63 = .ok rty_in :=
          hwf.hFuel.up63 hres_in_m
        exact hwf.hFuel.allowPointee h0
      rw [MiniRust.Poly.resolvePoly?.eq_def] at hres_ref
      simp only [hgp, bind, Except.bind, pure, Except.pure] at hres_ref
      rw [hres_pt] at hres_ref
      dsimp only at hres_ref
      have hty_r : rty.ty = .Ptr (.Ref .Immutable rty_in.pointee) := by
        cases hs : scalarResolved? T (.Ptr (.Ref .Immutable rty_in.pointee)) (inhabited := rty_in.pointee.inhabited) with
        | error _ => simp [hs] at hres_ref
        | ok rs =>
          simp only [hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hres_ref
          have h1 := congrArg ResolvedTy.ty hres_ref.symm
          exact h1.trans (ers_scalarResolved_bind_ty_eq T _ _ hs)
      rw [hty_r, _root_.MiniRust.Ty.Ptr.injEq] at hty_eq
      exact hty_eq.symm
    | @refMut _ _ id tyApps cArgs trArgs rty rTys rTrs innerPty sz al hres hrl htrs hgp hlay hc_in =>
      intro heq; cases heq
      let t_core := TyApp.poly id tyApps cArgs trArgs
      have hc_self : SymTyAppCompat sc.env (.ref ρ innerTy .Mut) t_core :=
        .refMut hres hrl htrs hgp hlay hc_in
      obtain ⟨rty_w, htr_w, hnc_w, hres_w, _⟩ := hwf.exprWf.compat_resolves_wf _ t_core hc_self
      rw [hκ] at hres hrl htrs; rw [hres] at hres_w; cases hres_w
      have hsz : rty.pointee.layout.isSized = true := by
        have rty_wf := TyApp.resolve?_wf pc ctx.κ htr_w hres
        have hl := rty_wf.layout_eq; rw [hlay, Option.some.injEq] at hl
        rw [← hl]; simp [LayoutStrategy.isSized]
      refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, innerPty,
        hc_self, htr_w, hnc_w, hres, (fun rty₀ h0 => by rw [hres] at h0; cases h0; rfl),
        hrl, htrs, hgp, hsz, hc_in, fun rty_in pt hr_in hty_eq => ?_⟩
      have hres_ref : MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false 64 = .ok rty := by
        have h0 := hres
        rw [TyApp.resolve?_poly pc ctx.κ id tyApps cArgs trArgs false 64] at h0
        simp only [hrl, htrs, bind, Except.bind] at h0; exact h0
      have hres_in_m : MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } innerPty false 64 = .ok rty_in := by
        have h0 := hr_in
        rw [TyApp.resolve?_poly pc ctx.κ innerPty tyApps cArgs trArgs false 64] at h0
        simp only [hrl, htrs, bind, Except.bind] at h0; exact h0
      have hres_pt : MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } innerPty true 63 = .ok rty_in := by
        have h0 : MiniRust.Poly.resolvePoly? T pc.bundle
            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } innerPty false 63 = .ok rty_in :=
          hwf.hFuel.up63 hres_in_m
        exact hwf.hFuel.allowPointee h0
      rw [MiniRust.Poly.resolvePoly?.eq_def] at hres_ref
      simp only [hgp, bind, Except.bind, pure, Except.pure] at hres_ref
      rw [hres_pt] at hres_ref
      dsimp only at hres_ref
      have hty_r : rty.ty = .Ptr (.Ref .Mutable rty_in.pointee) := by
        cases hs : scalarResolved? T (.Ptr (.Ref .Mutable rty_in.pointee)) (inhabited := rty_in.pointee.inhabited) with
        | error _ => simp [hs] at hres_ref
        | ok rs =>
          simp only [hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hres_ref
          have h1 := congrArg ResolvedTy.ty hres_ref.symm
          exact h1.trans (ers_scalarResolved_bind_ty_eq T _ _ hs)
      rw [hty_r, _root_.MiniRust.Ty.Ptr.injEq] at hty_eq
      exact hty_eq.symm
    | @hiResolved τ₀ _ _ _ _ _ hsh hres _ _ _ _ _ _ _ =>
      intro heq; subst heq
      cases τ₀ with
      | ref _ _ _ =>
        dsimp only [HiTypeEnv.resolve?] at hres
        rw [resolveSymHiTyRel?.eq_def] at hres; cases hres
      | _ =>
        rw [RegionShapeEq, ophShapeErase.eq_def, ophShapeErase.eq_def] at hsh
        cases τ₀ <;> cases hsh
    | _ => intro heq; cases heq
  exact hrec hcomp rfl

theorem ers_inst_strip_slice_compat
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {elemTy : SymTy} {t : TyApp}
    (hcomp : SymTyAppCompat sc.env (.slice elemTy) t) :
    ∃ id tyApps cArgs trArgs rty rty_el rTys rTrs elemPty mElem elemSz elemAl,
      let t_core := TyApp.poly id tyApps cArgs trArgs
      let elemApp := TyApp.poly elemPty tyApps cArgs trArgs
      SymTyAppCompat sc.env (.slice elemTy) t_core ∧
      TyApp.TraitRefsWf T pc.env.prog t_core ∧ TyAppNoCycleStubs t_core ∧
      TyApp.resolve? T pc ctx.κ t_core false 64 = .ok rty ∧
      (∀ rty₀, TyApp.resolve? T pc ctx.κ t false 64 = .ok rty₀ → rty.ty = rty₀.ty ∧ rty.pointee = rty₀.pointee) ∧
      TyApp.resolveList? T pc ctx.κ tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc ctx.κ trArgs = .ok rTrs ∧
      getPolyTy? pc.bundle id = .ok (.Slice elemPty) ∧
      rty.ty = .Slice mElem ∧ rty.pointee.layout = .Slice elemSz elemAl ∧
      rty.pointee.inhabited = true ∧
      TyApp.resolve? T pc ctx.κ elemApp false 64 = .ok rty_el ∧
      rty_el.ty = mElem ∧ mElem.layout? T = some (.Sized elemSz elemAl) ∧
      SymTyAppCompat sc.env elemTy elemApp := by
  have hκ := hwf.hκ
  have hrec : ∀ {τ' : SymTy} {t' : TyApp}, SymTyAppCompat sc.env τ' t' → τ' = .slice elemTy →
      ∃ id tyApps cArgs trArgs rty rty_el rTys rTrs elemPty mElem elemSz elemAl,
        let t_core := TyApp.poly id tyApps cArgs trArgs
        let elemApp := TyApp.poly elemPty tyApps cArgs trArgs
        SymTyAppCompat sc.env (.slice elemTy) t_core ∧
        TyApp.TraitRefsWf T pc.env.prog t_core ∧ TyAppNoCycleStubs t_core ∧
        TyApp.resolve? T pc ctx.κ t_core false 64 = .ok rty ∧
        (∀ rty₀, TyApp.resolve? T pc ctx.κ t' false 64 = .ok rty₀ → rty.ty = rty₀.ty ∧ rty.pointee = rty₀.pointee) ∧
        TyApp.resolveList? T pc ctx.κ tyApps true 64 = .ok rTys ∧
        TyApp.resolveTraitArgs? T pc ctx.κ trArgs = .ok rTrs ∧
        getPolyTy? pc.bundle id = .ok (.Slice elemPty) ∧
        rty.ty = .Slice mElem ∧ rty.pointee.layout = .Slice elemSz elemAl ∧
        rty.pointee.inhabited = true ∧
        TyApp.resolve? T pc ctx.κ elemApp false 64 = .ok rty_el ∧
        rty_el.ty = mElem ∧ mElem.layout? T = some (.Sized elemSz elemAl) ∧
        SymTyAppCompat sc.env elemTy elemApp := by
    intro τ' t' hc; induction hc with
    | @typeVar _ _ _ _ _ _ _ rty_w _ _ hr_w _ _ _ _ hr_a _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rty_el, rTys, rTrs, elemPty, mElem, elemSz, elemAl, rest⟩
      refine ⟨id, tyApps, cArgs, trArgs, rty, rty_el, rTys, rTrs, elemPty, mElem, elemSz, elemAl,
        rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, (fun rty₀ h0 => by
          rw [hκ] at hr_w hr_a; rw [hr_w] at h0; cases h0; exact rest.2.2.2.2.1 rty_w hr_a),
        rest.2.2.2.2.2⟩
    | @adtAlias _ _ _ _ _ rty_w _ _ _ _ _ _ _ _ _ _ hr_w _ _ _ _ _ _ hr_a _ _ _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rty_el, rTys, rTrs, elemPty, mElem, elemSz, elemAl, rest⟩
      refine ⟨id, tyApps, cArgs, trArgs, rty, rty_el, rTys, rTrs, elemPty, mElem, elemSz, elemAl,
        rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, (fun rty₀ h0 => by
          rw [hκ] at hr_w hr_a; rw [hr_w] at h0; cases h0; exact rest.2.2.2.2.1 rty_w hr_a),
        rest.2.2.2.2.2⟩
    | @patternPoly _ id_p base_p pat?_p tyApps_p cArgs_p trArgs_p rty_w rty_b rTys_p rTrs_p
        hr_w hrl_p htrs_p hgp_p hr_b hty_eq _ _ _ _ ih =>
      intro heq
      rcases ih heq with ⟨id, tyApps, cArgs, trArgs, rty, rty_el, rTys, rTrs, elemPty, mElem, elemSz, elemAl, rest⟩
      rw [hκ] at hr_w hr_b hrl_p htrs_p
      have hres_pm : MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys_p, constArgs := cArgs_p, traitArgs := rTrs_p } id_p false 64 = .ok rty_w := by
        have h0 := hr_w
        rw [TyApp.resolve?_poly pc ctx.κ id_p tyApps_p cArgs_p trArgs_p false 64] at h0
        simp only [hrl_p, htrs_p, bind, Except.bind] at h0; exact h0
      have hres_bm : MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys_p, constArgs := cArgs_p, traitArgs := rTrs_p } base_p false 64 = .ok rty_b := by
        have h0 := hr_b
        rw [TyApp.resolve?_poly pc ctx.κ base_p tyApps_p cArgs_p trArgs_p false 64] at h0
        simp only [hrl_p, htrs_p, bind, Except.bind] at h0; exact h0
      have hres_b_63 : MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys_p, constArgs := cArgs_p, traitArgs := rTrs_p } base_p false 63 = .ok rty_b :=
        hwf.hFuel.up63 hres_bm
      rw [MiniRust.Poly.resolvePoly?.eq_def] at hres_pm
      simp only [hgp_p, bind, Except.bind] at hres_pm
      rw [hres_b_63] at hres_pm
      dsimp only at hres_pm
      have hpt_eq : rty_b.pointee = rty_w.pointee := by
        cases pat?_p with
        | none =>
          simp only [Pure.pure, Except.pure, Except.ok.injEq] at hres_pm
          rw [← hres_pm]
        | some pat =>
          simp only [Pure.pure, Except.pure, Except.ok.injEq] at hres_pm
          have hty_p : rty_w.ty = .PatternedPrim rty_b.ty pat := by rw [← hres_pm]
          rw [hty_eq] at hty_p
          cases hty_p
      refine ⟨id, tyApps, cArgs, trArgs, rty, rty_el, rTys, rTrs, elemPty, mElem, elemSz, elemAl,
        rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, (fun rty₀ h0 => by
          rw [h0] at hr_w; cases hr_w
          have h1 := rest.2.2.2.2.1 rty_b hr_b
          exact ⟨h1.1.trans hty_eq, h1.2.trans hpt_eq⟩),
        rest.2.2.2.2.2⟩
    | @slice _ _ id tyApps cArgs trArgs rty rTys rTrs elemPty hres hrl htrs hgp _ hc_el =>
      intro heq; cases heq
      let t_core := TyApp.poly id tyApps cArgs trArgs
      let elemApp := TyApp.poly elemPty tyApps cArgs trArgs
      have hc_self : SymTyAppCompat sc.env (.slice elemTy) t_core :=
        .slice hres hrl htrs hgp (fun e hr => ‹_› e hr) hc_el
      obtain ⟨rty_w, htr_w, hnc_w, hres_w, _⟩ := hwf.exprWf.compat_resolves_wf _ t_core hc_self
      rw [hκ] at hres hrl htrs; rw [hres] at hres_w; cases hres_w
      obtain ⟨rty_el, htr_el, hnc_el, hres_el, _⟩ := hwf.exprWf.compat_resolves_wf _ elemApp hc_el
      have hres_sl_m : MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false 64 = .ok rty := by
        have h0 := hres
        rw [TyApp.resolve?_poly pc ctx.κ id tyApps cArgs trArgs false 64] at h0
        simp only [hrl, htrs, bind, Except.bind] at h0; exact h0
      have hres_el_m : MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } elemPty false 64 = .ok rty_el := by
        have h0 := hres_el
        rw [TyApp.resolve?_poly pc ctx.κ elemPty tyApps cArgs trArgs false 64] at h0
        simp only [hrl, htrs, bind, Except.bind] at h0; exact h0
      have hres_el_63 : MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } elemPty false 63 = .ok rty_el :=
        hwf.hFuel.up63 hres_el_m
      rw [MiniRust.Poly.resolvePoly?.eq_def] at hres_sl_m
      simp only [hgp, bind, Except.bind, pure, Except.pure] at hres_sl_m
      rw [hres_el_63] at hres_sl_m
      dsimp only at hres_sl_m
      cases hlay_s : (_root_.MiniRust.Ty.Slice rty_el.ty).layout? T with
      | none => simp [hlay_s] at hres_sl_m
      | some lay_s =>
        simp only [hlay_s] at hres_sl_m
        cases hce : rty_el.pointee.unsafe_cells <;> simp [hce] at hres_sl_m
        simp only [Except.ok.injEq] at hres_sl_m
        have hty_sl : rty.ty = .Slice rty_el.ty := by rw [← hres_sl_m]
        have hinh_sl : rty.pointee.inhabited = true := by rw [← hres_sl_m]
        have hlay_el_s : ∃ elemSz elemAl, rty_el.ty.layout? T = some (.Sized elemSz elemAl) ∧
            lay_s = .Slice elemSz elemAl := by
          unfold _root_.MiniRust.Ty.layout? at hlay_s
          cases hel : rty_el.ty.layout? T with
          | none => simp [hel] at hlay_s
          | some l0 =>
            cases l0 <;> simp [hel] at hlay_s
            rename_i esz eal
            exact ⟨esz, eal, rfl, hlay_s.symm⟩
        obtain ⟨elemSz, elemAl, hlay_el, rfl⟩ := hlay_el_s
        have hpt_lay : rty.pointee.layout = .Slice elemSz elemAl := by rw [← hres_sl_m]
        exact ⟨id, tyApps, cArgs, trArgs, rty, rty_el, rTys, rTrs, elemPty, rty_el.ty, elemSz, elemAl,
          hc_self, htr_w, hnc_w, hres, (fun rty₀ h0 => by rw [hres] at h0; cases h0; exact ⟨rfl, rfl⟩),
          hrl, htrs, hgp, hty_sl, hpt_lay, hinh_sl, hres_el, rfl, hlay_el, hc_el⟩
    | @hiResolved τ₀ _ _ _ _ _ hsh hres hsz _ _ _ _ _ _ =>
      intro heq; subst heq
      cases τ₀ with
      | slice elem =>
        dsimp only [HiTypeEnv.resolve?] at hres
        rw [resolveSymHiTyRel?.eq_def] at hres; dsimp only at hres
        cases hel : resolveSymHiTyRel? sc.env elem with
        | none => rw [hel] at hres; cases hres
        | some H_el =>
          rw [hel] at hres; dsimp only at hres
          split at hres <;> try cases hres
          have huns := (sliceSemBridge_direct pc H_el.semInterp ‹_› H_el.zeroShareSteps).slice_unsized
          change (sliceHiTyRel H_el _).semInterp.resolvedTy.pointee.layout.isSized = false at huns
          rw [hsz] at huns; cases huns
      | _ =>
        rw [RegionShapeEq, ophShapeErase.eq_def, ophShapeErase.eq_def] at hsh
        cases τ₀ <;> cases hsh
    | _ => intro heq; cases heq
  exact hrec hcomp rfl

theorem ers_inst_array_layout_parts
    {elemMr : Ty} {len : Nat} {arrSz elemSz : Size} {elemAl : Align}
    (harr : (_root_.MiniRust.Ty.Array elemMr (Int.ofNat len)).layout? T = some (.Sized arrSz elemAl))
    (hel : elemMr.layout? T = some (.Sized elemSz elemAl)) :
    elemSz.mulM (Int.ofNat len) = .ret arrSz := by
  unfold _root_.MiniRust.Ty.layout? at harr
  rw [hel] at harr; dsimp only at harr
  cases hm : elemSz.mulM (Int.ofNat len) with
  | panic _ => simp [hm] at harr
  | ret tot =>
    simp only [hm, Option.some.injEq, LayoutStrategy.Sized.injEq] at harr
    rw [harr.1]

theorem ers_inst_ptrValid_widen_array_to_slice
    {mutbl : Mutability} {pt_arr pt_sl : PointeeInfo}
    {thin_ptr : MrThinPtr} {len : Nat}
    {arrSz elemSz : Size} {elemAl : Align}
    (harr_lay : pt_arr.layout = .Sized arrSz elemAl)
    (hsl_lay : pt_sl.layout = .Slice elemSz elemAl)
    (hmul : elemSz.mulM (Int.ofNat len) = .ret arrSz)
    (hinh_sl : pt_sl.inhabited = true)
    (hcan : (IntType.usizeTy T).canRepresent (Int.ofNat len) = true) :
    ptr_valid T pc.env (ThinPointer.widen thin_ptr none) (.Ref mutbl pt_arr) ⊢@{IProp GF}
      ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len))))
        (.Ref mutbl pt_sl) := by
  unfold ptr_valid
  simp only [PtrType.metaKind, PtrType.safePointee, ThinPointer.widen]
  have hsl_mk : pt_sl.layout.metaKind = .ElementCount := by rw [hsl_lay]; rfl
  have harr_mk : pt_arr.layout.metaKind = .None := by rw [harr_lay]; rfl
  rw [hsl_mk, harr_mk]
  iintro ⟨%hinb, _, %sz_a, %al_a, %hpsz_a, %hpal_a, %hsz_inb, %hnz, %hal_ok, _⟩
  have heq_sa : sz_a = arrSz ∧ al_a = elemAl := by
    rw [harr_lay] at hpsz_a hpal_a
    simp [GlobalEnv.computeSize, GlobalEnv.computeAlign, LayoutStrategy.computeSizeAndAlign] at hpsz_a hpal_a
    exact ⟨hpsz_a.symm, hpal_a.symm⟩
  obtain ⟨rfl, rfl⟩ := heq_sa
  isplitr; · ipureintro; exact hinb
  isplitr; · ipureintro; exact hcan
  iexists arrSz, elemAl
  ipureintro
  have hcsa : pt_sl.layout.computeSizeAndAlign (some (.ElementCount (Int.ofNat len))) pc.env.vtableLookup =
      .ret (arrSz, elemAl) := by
    rw [hsl_lay]
    simp only [LayoutStrategy.computeSizeAndAlign, bind, PanicM.bind, pure, PanicM.pure]
    change (do let total ← elemSz.mulM (Int.ofNat len); return (total, elemAl)) = .ret (arrSz, elemAl)
    rw [hmul]; rfl
  refine ⟨?_, ?_, hsz_inb, hnz, hal_ok, hinh_sl⟩
  · simp [GlobalEnv.computeSize, hcsa]; rfl
  · simp [GlobalEnv.computeAlign, hcsa]; rfl

theorem ers_inst_checkPtrDeref_array_to_slice
    {mutbl : Mutability} {pt_arr pt_sl : PointeeInfo}
    {thin_ptr : MrThinPtr} {len : Nat}
    {arrSz elemSz : Size} {elemAl : Align}
    (harr_lay : pt_arr.layout = .Sized arrSz elemAl)
    (hsl_lay : pt_sl.layout = .Slice elemSz elemAl)
    (hmul : elemSz.mulM (Int.ofNat len) = .ret arrSz) :
    (pc.env.checkPtrDerefLang (ThinPointer.widen thin_ptr (some (.ElementCount (Int.ofNat len))))
        (.Ref mutbl pt_sl)).run =
      (pc.env.checkValueDerefLang (.Ptr (ThinPointer.widen thin_ptr none))
        (.Ptr (.Ref mutbl pt_arr))).run := by
  unfold GlobalEnv.checkValueDerefLang GlobalEnv.checkPtrDerefLang
  simp only [PtrType.safePointee, ThinPointer.widen]
  have hsz_sl : pc.env.computeSize pt_sl.layout (some (.ElementCount (Int.ofNat len))) = .ret arrSz := by
    rw [hsl_lay]
    simp only [GlobalEnv.computeSize, LayoutStrategy.computeSizeAndAlign, bind, PanicM.bind, pure, PanicM.pure]
    change ExceptT.run (do
      let p ← (do let total ← elemSz.mulM (Int.ofNat len); return (total, elemAl)); return p.1) = _
    rw [hmul]; rfl
  have hsz_arr : pc.env.computeSize pt_arr.layout none = .ret arrSz := by
    rw [harr_lay]
    simp [GlobalEnv.computeSize, LayoutStrategy.computeSizeAndAlign]; rfl
  have hl_sl : (liftM (pc.env.computeSize pt_sl.layout (some (.ElementCount (Int.ofNat len)))) :
      LangStepM (BasicMem T) Size) = pure arrSz := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hsz_sl]; rfl
  have hl_arr : (liftM (pc.env.computeSize pt_arr.layout none) : LangStepM (BasicMem T) Size) = pure arrSz := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hsz_arr]; rfl
  rw [hl_sl, hl_arr]

end PlaceStepPinFocusWfAndHelpers

/-! ## Section 2: Array-to-Slice Unsizing (`#27`, `#28`, `#29`) -/

section ArrayUnsizeRepack

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

theorem ers_inst_swap_pending_stateWF_borrowShr_slice
    {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv} {Ω₁ : SymState}
    {ℓ : LLBC.Loan} {elemTy elemTy' : SymTy} {len : Nat}
    (hwf : StateWF krate opaqueAdts ext (pushPendingAnons Ω₁ [.borrowShr ℓ (.array elemTy len)])) :
    StateWF krate opaqueAdts ext (pushPendingAnons Ω₁ [.borrowShr ℓ (.slice elemTy')]) := by
  have h0 : StateWFWithPending krate opaqueAdts ext Ω₁ ([] ++ [.borrowShr ℓ (.array elemTy len)]) := hwf
  exact h0.repack_tail (ValWF.borrowShr ℓ (.slice elemTy'))
    (fun _ => by simp [mutLoansInVal])
    (fun _ => by simp [mutBorrowsInVal])
    (fun _ => by simp [shrLoansInVal])
    (fun _ => by simp [shrBorrowsInVal])
    (fun _ => by simp [resBorrowsInVal])
    (fun _ => by simp [symsInVal])
    (fun σ ρ => by simp [SymVal.countSymBRegion])

theorem ers_inst_swap_pending_stateWF_borrowRes_slice
    {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv} {Ω₁ : SymState}
    {ℓ : LLBC.Loan} {elemTy elemTy' : SymTy} {len : Nat}
    (hwf : StateWF krate opaqueAdts ext (pushPendingAnons Ω₁ [.borrowRes ℓ (.array elemTy len)])) :
    StateWF krate opaqueAdts ext (pushPendingAnons Ω₁ [.borrowRes ℓ (.slice elemTy')]) := by
  let Ω_old := pushPendingAnon Ω₁ (.borrowRes ℓ (.array elemTy len))
  let Ω_new := pushPendingAnon Ω₁ (.borrowRes ℓ (.slice elemTy'))
  let u := Ω₁.freshAnon
  have hfr : Ω₁.AnonFresh u := Ω₁.freshAnon_isFresh
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfr
  have hpWF0 := hwf.partialWF
  have hcWF0 := hwf.countingWF
  have hperm_old : Ω_old.anons.toList.Perm ((u, .borrowRes ℓ (.array elemTy len)) :: Ω₁.anons.toList) := by
    simpa [Ω_old, pushPendingAnon] using osf_extTreeMap_insert_none_perm Ω₁.anons (.borrowRes ℓ (.array elemTy len)) hfr
  have hperm_new : Ω_new.anons.toList.Perm ((u, .borrowRes ℓ (.slice elemTy')) :: Ω₁.anons.toList) := by
    simpa [Ω_new, pushPendingAnon] using osf_extTreeMap_insert_none_perm Ω₁.anons (.borrowRes ℓ (.slice elemTy')) hfr
  have hcount_an : ∀ (fv : SymVal → List Nat) (a : Nat),
      fv (.borrowRes ℓ (.slice elemTy')) = fv (.borrowRes ℓ (.array elemTy len)) →
      (Ω_new.anons.toList.flatMap fun p => fv p.2).count a =
        (Ω_old.anons.toList.flatMap fun p => fv p.2).count a := fun fv a hfv => by
    rw [(hperm_new.flatMap _).count_eq, (hperm_old.flatMap _).count_eq]
    simp only [List.flatMap_cons, List.count_append, hfv]
  have hML_eq : ∀ ℓ', Ω_new.allMutLoans.count ℓ' = Ω_old.allMutLoans.count ℓ' := fun ℓ' => by
    rw [count_allMutLoans_eq, count_allMutLoans_eq, hcount_an mutLoansInVal ℓ' rfl]; rfl
  have hMB_eq : ∀ ℓ', Ω_new.allMutBorrows.count ℓ' = Ω_old.allMutBorrows.count ℓ' := fun ℓ' => by
    rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, hcount_an mutBorrowsInVal ℓ' rfl]; rfl
  have hSL_eq : ∀ ℓ', Ω_new.allShrLoans.count ℓ' = Ω_old.allShrLoans.count ℓ' := fun ℓ' => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, hcount_an shrLoansInVal ℓ' rfl]; rfl
  have hSRB_an_eq : ∀ ℓ',
      (Ω_new.anons.toList.flatMap fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2).count ℓ' =
      (Ω_old.anons.toList.flatMap fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2).count ℓ' := fun ℓ' =>
    hcount_an (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ' rfl
  have hSRB_eq : ∀ ℓ', Ω_new.allShrResBorrows.count ℓ' = Ω_old.allShrResBorrows.count ℓ' := fun ℓ' => by
    rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq, hSRB_an_eq ℓ']; rfl
  have hex_an_iff : ∀ (P : SymVal → Bool),
      (∀ w, P w = true → w ≠ .borrowRes ℓ (.slice elemTy') ∧ w ≠ .borrowRes ℓ (.array elemTy len)) →
      (∃ u' w, Ω_new.getAnon? u' = some w ∧ P w = true) →
      (∃ u' w, Ω_old.getAnon? u' = some w ∧ P w = true) := fun P hne ⟨u', w, hu', hPw⟩ => by
    by_cases huu : u' = u
    · subst huu
      simp only [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'
      subst hu'; exact absurd rfl (hne _ hPw).1
    · refine ⟨u', w, ?_, hPw⟩
      simpa [Ω_old, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ huu] using hu'
  have hex_res_iff : ∀ ℓ',
      (∃ u' w, Ω_new.getAnon? u' = some w ∧ w.containsBorrowRes ℓ' = true) →
      (∃ u' w, Ω_old.getAnon? u' = some w ∧ w.containsBorrowRes ℓ' = true) := fun ℓ' ⟨u', w, hu', hc⟩ => by
    by_cases huu : u' = u
    · subst huu
      simp only [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'
      subst hu'
      exact ⟨u, _, by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self], by simpa [SymVal.containsBorrowRes] using hc⟩
    · exact ⟨u', w, by simpa [Ω_old, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ huu] using hu', hc⟩
  have hnoMix' : Ω_new.NoMixedLoans := by
    intro ℓ' hls
    have hls₀ : Ω_old.containsLoanShr ℓ' := by
      rcases hls with h | ⟨u', w, hu', hc⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hex_an_iff _ (fun w hw => ⟨by rintro rfl; cases hw, by rintro rfl; cases hw⟩) ⟨u', w, hu', hc⟩))
      · exact Or.inr (Or.inr h)
    have h0 := hpWF0.noMixedLoans ℓ' hls₀
    refine ⟨fun hm => h0.1 ?_, fun hb => h0.2 ?_⟩
    · rcases hm with h | ⟨u', w, hu', hc⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hex_an_iff _ (fun w hw => ⟨by rintro rfl; cases hw, by rintro rfl; cases hw⟩) ⟨u', w, hu', hc⟩))
      · exact Or.inr (Or.inr h)
    · rcases hb with h | ⟨u', w, hu', hc⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hex_an_iff _ (fun w hw => ⟨by rintro rfl; cases hw, by rintro rfl; cases hw⟩) ⟨u', w, hu', hc⟩))
      · exact Or.inr (Or.inr h)
  have hpWF' : PartialStateWF krate Ω_new :=
    { localsWF := hpWF0.localsWF
      anonsWF := fun u' w hu' => by
        by_cases huu : u' = u
        · subst huu
          simp only [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'
          subst hu'; exact (ValWF.borrowRes_iff ℓ (.slice elemTy')).mpr rfl
        · exact hpWF0.anonsWF u' w (by simpa [Ω_old, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ huu] using hu')
      absWF := hpWF0.absWF
      allUniqueAbs := hpWF0.allUniqueAbs
      parentsWF := hpWF0.parentsWF
      noMixedLoans := hnoMix'
      staticLoansWF := fun ℓ' ty hget =>
        have hst₀ := hpWF0.staticLoansWF ℓ' ty hget
        ⟨(hnoMix' ℓ' (Or.inr (Or.inr (Or.inl (by change (Ω_new.getStaticLoan? ℓ').isSome = true; rw [hget]; rfl))))).1,
         (hnoMix' ℓ' (Or.inr (Or.inr (Or.inl (by change (Ω_new.getStaticLoan? ℓ').isSome = true; rw [hget]; rfl))))).2,
         fun hr => hst₀.2.2 (hr.elim Or.inl (fun ha => Or.inr (hex_res_iff ℓ' ha)))⟩
      uniqueSym := srelWF_uniqueSym_of_le hpWF0.uniqueSym fun σ => by
        rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq, hcount_an symsInVal σ rfl]
        exact Nat.le_refl _
      uniqueLoanDefs := srelWF_uniqueLoanDefs_of_le hpWF0.uniqueLoanDefs fun ℓ' => by
        rw [allLoanDefs_count_eq_mut_add_shr, allLoanDefs_count_eq_mut_add_shr, hML_eq ℓ', hSL_eq ℓ']
      uniqueBorrowMut := srelWF_uniqueBorrowMut_of_le hpWF0.uniqueBorrowMut fun ℓ' => by
        exact Nat.le_of_eq (hMB_eq ℓ') }
  have hcWF' : CountingWF ext Ω_new :=
    cntCountingWF_of_counts_abs_eq hcWF0 rfl hML_eq hMB_eq (fun ℓ' => Nat.le_of_eq (hSL_eq ℓ'))
      (fun ℓ' hpos => by
        have hback := (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω_old).mp hcWF0.shrBacked.backed ℓ'
          (by rw [← hSRB_eq ℓ']; exact hpos)
        rw [← hSL_eq ℓ'] at hback; exact hback)
      (fun ℓ' hl => (cntLocalShrResCount_eq_zero_iff Ω_old ℓ').mpr (hcWF0.shrBacked.extShrNotOutside ℓ' hl).1)
      (fun ℓ' hl => by rw [hSRB_an_eq ℓ']; exact (cntAnonShrResCount_eq_zero_iff Ω_old ℓ').mpr (hcWF0.shrBacked.extShrNotOutside ℓ' hl).2.1)
      (fun _ _ _ => rfl)
      (fun σ ρ _ => by
        have h1 := (hperm_new.map fun p => p.2.countSymBRegion σ ρ).sum_eq
        have h2 := (hperm_old.map fun p => p.2.countSymBRegion σ ρ).sum_eq
        change (Ω_new.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum = _ at h1
        change (Ω_old.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum = _ at h2
        dsimp only [projBorrowRegionCount]; rw [h1, h2]; rfl)
  simpa [pushPendingAnons_cons, pushPendingAnons_nil] using (⟨hpWF', hcWF'⟩ : StateWF krate opaqueAdts ext Ω_new)

theorem ers_inst_swap_pending_stateWF_borrowMut_slice
    {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv} {Ω₁ : SymState}
    {ℓ : LLBC.Loan} {elemTy elemTy' : SymTy} {es : List SymVal}
    (hwf : StateWF krate opaqueAdts ext (pushPendingAnons Ω₁ [.borrowMut ℓ (.array elemTy es)])) :
    StateWF krate opaqueAdts ext (pushPendingAnons Ω₁ [.borrowMut ℓ (.slice elemTy' es)]) := by
  have hwf_es : ValWF krate false (.borrowMut ℓ (.slice elemTy' es)) := by
    have han := hwf.partialWF.anonsWF Ω₁.freshAnon (.borrowMut ℓ (.array elemTy es))
      (by simp [pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon, SymState.getAnon?_setAnon_self])
    simpa [ValWF.borrowMut_iff, ValWF.array_iff, ValWF.slice_iff] using han
  have h0 : StateWFWithPending krate opaqueAdts ext Ω₁ ([] ++ [.borrowMut ℓ (.array elemTy es)]) := hwf
  exact h0.repack_tail hwf_es
    (fun _ => by simp [mutLoansInVal, collectInVal_array, collectInVal_slice])
    (fun _ => by simp [mutBorrowsInVal, collectInVal_array, collectInVal_slice])
    (fun _ => by simp [shrLoansInVal, collectInVal_array, collectInVal_slice])
    (fun _ => by simp [shrBorrowsInVal, collectInVal_array, collectInVal_slice])
    (fun _ => by simp [resBorrowsInVal, collectInVal_array, collectInVal_slice])
    (fun _ => by simp [symsInVal, collectInVal_array, collectInVal_slice])
    (fun σ ρ => by
      simp [SymVal.countSymBRegion, symVal_countSymBRegion_array, symVal_countSymBRegion_slice])

theorem ers_inst_symVal_contains_eq_borrowMut_arr_slice (ℓ : LLBC.Loan) (et1 et2 : SymTy) (es : List SymVal) :
    (∀ ℓ', (SymVal.borrowMut ℓ (.slice et2 es)).containsLoan ℓ' = (SymVal.borrowMut ℓ (.array et1 es)).containsLoan ℓ') ∧
    (∀ ℓ', (SymVal.borrowMut ℓ (.slice et2 es)).containsLoanMut ℓ' = (SymVal.borrowMut ℓ (.array et1 es)).containsLoanMut ℓ') ∧
    (∀ ℓ', (SymVal.borrowMut ℓ (.slice et2 es)).containsLoanShr ℓ' = (SymVal.borrowMut ℓ (.array et1 es)).containsLoanShr ℓ') ∧
    (∀ ℓ', (SymVal.borrowMut ℓ (.slice et2 es)).containsBorrowShr ℓ' = (SymVal.borrowMut ℓ (.array et1 es)).containsBorrowShr ℓ') ∧
    (∀ ℓ', (SymVal.borrowMut ℓ (.slice et2 es)).containsBorrowRes ℓ' = (SymVal.borrowMut ℓ (.array et1 es)).containsBorrowRes ℓ') ∧
    (∀ ℓ', (SymVal.borrowMut ℓ (.slice et2 es)).containsBorrowShrRes ℓ' = (SymVal.borrowMut ℓ (.array et1 es)).containsBorrowShrRes ℓ') ∧
    (∀ ℓ', (SymVal.borrowMut ℓ (.slice et2 es)).containsBorrowMut ℓ' = (SymVal.borrowMut ℓ (.array et1 es)).containsBorrowMut ℓ') ∧
    (∀ σ, (SymVal.borrowMut ℓ (.slice et2 es)).containsSym σ = (SymVal.borrowMut ℓ (.array et1 es)).containsSym σ) ∧
    (∀ σ, (SymVal.borrowMut ℓ (.slice et2 es)).containsSymB σ = (SymVal.borrowMut ℓ (.array et1 es)).containsSymB σ) ∧
    (∀ σ τ, symValContainsSymTy σ τ (.borrowMut ℓ (.slice et2 es)) ↔
      symValContainsSymTy σ τ (.borrowMut ℓ (.array et1 es))) ∧
    (∀ σ τ, symValContainsSymBTy σ τ (.borrowMut ℓ (.slice et2 es)) ↔
      symValContainsSymBTy σ τ (.borrowMut ℓ (.array et1 es))) ∧
    (∀ ℓ' ty, symValContainsBorrowShrTy ℓ' ty (.borrowMut ℓ (.slice et2 es)) ↔
      symValContainsBorrowShrTy ℓ' ty (.borrowMut ℓ (.array et1 es))) ∧
    (∀ ℓ' ty, symValContainsBorrowResTy ℓ' ty (.borrowMut ℓ (.slice et2 es)) ↔
      symValContainsBorrowResTy ℓ' ty (.borrowMut ℓ (.array et1 es))) ∧
    (∀ ℓ' ty, SymValHasLoanMutAt ℓ' ty (.borrowMut ℓ (.slice et2 es)) ↔
      SymValHasLoanMutAt ℓ' ty (.borrowMut ℓ (.array et1 es))) ∧
    (boxDerefPtrPlacesInVal (.borrowMut ℓ (.slice et2 es)) =
      boxDerefPtrPlacesInVal (.borrowMut ℓ (.array et1 es))) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro σ τ; simp [symValContainsSymTy]
  · intro σ τ; simp [symValContainsSymBTy]
  · intro ℓ' ty; simp [symValContainsBorrowShrTy]
  · intro ℓ' ty; simp [symValContainsBorrowResTy]
  · intro ℓ' ty; simp [SymValHasLoanMutAt]

/-! ### Self-Contained Pure Array/Loan/Region/AnonMut Helpers -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_refmisc_rat_sum_eq_zero_of_nonneg {α : Type} (f : α → Rat) :
    ∀ (xs : List α), (∀ x ∈ xs, 0 ≤ f x) → (xs.map f).sum = 0 → ∀ x ∈ xs, f x = 0
  | [], _, _, x, hx => by cases hx
  | a :: xs, hnn, hsum, x, hx => by
    simp only [List.map_cons, List.sum_cons] at hsum
    have ha : 0 ≤ f a := hnn a (.head _)
    have htl : 0 ≤ (xs.map f).sum := List.sum_nonneg (fun r hr => by
      simp only [List.mem_map] at hr; rcases hr with ⟨y, hy, rfl⟩; exact hnn y (.tail _ hy))
    have ha0 : f a = 0 := by linarith
    have hs0 : (xs.map f).sum = 0 := by linarith
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ha0
    · exact ers_refmisc_rat_sum_eq_zero_of_nonneg f xs (fun y hy => hnn y (.tail _ hy)) hs0 x hmem

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_refmisc_rat_sum_zero_of_forall_zero {α : Type} (f : α → Rat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = 0) → (xs.map f).sum = 0
  | [], _ => rfl
  | a :: xs, hz => by
    simp only [List.map_cons, List.sum_cons, hz a (.head _), zero_add]
    exact ers_refmisc_rat_sum_zero_of_forall_zero f xs (fun y hy => hz y (.tail _ hy))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_refmisc_findSome?_eq_some_mem {α β : Type} {xs : List α} {f : α → Option β} {b : β}
    (h : xs.findSome? f = some b) : ∃ x ∈ xs, f x = some b := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.findSome?_cons] at h
    cases hf : f a with
    | none => simp only [hf] at h; rcases ih h with ⟨x, hx, hfx⟩; exact ⟨x, .tail _ hx, hfx⟩
    | some b' => simp only [hf, Option.some.injEq] at h; subst h; exact ⟨a, .head _, hf⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_refmisc_findSome?_eq_none_iff {α β : Type} {xs : List α} {f : α → Option β} :
    xs.findSome? f = none ↔ ∀ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.findSome?_cons, List.mem_cons, forall_eq_or_imp]
    cases hf : f a <;> simp [hf, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_refmisc_list_findSome?_of_perm_unique {α β : Type} {xs ys : List α}
    (hp : xs.Perm ys) (f : α → Option β)
    (huniq : ∀ a ∈ xs, ∀ b ∈ xs, (f a).isSome → (f b).isSome → f a = f b) :
    xs.findSome? f = ys.findSome? f := by
  cases hx : xs.findSome? f with
  | none =>
    rw [ers_refmisc_findSome?_eq_none_iff] at hx ⊢
    intro y hy; exact hx y (hp.symm.subset hy)
  | some b =>
    obtain ⟨a, ha, hfa⟩ := ers_refmisc_findSome?_eq_some_mem hx
    cases hy : ys.findSome? f with
    | none =>
      rw [ers_refmisc_findSome?_eq_none_iff] at hy
      have ha_y : a ∈ ys := hp.subset ha
      rw [hy a ha_y] at hfa; cases hfa
    | some b' =>
      obtain ⟨c, hc, hfc⟩ := ers_refmisc_findSome?_eq_some_mem hy
      have hc_x : c ∈ xs := hp.symm.subset hc
      have heq := huniq a ha c hc_x (by simp [hfa]) (by simp [hfc])
      rw [hfa, hfc] at heq; exact Option.some.inj heq |> congrArg some

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_refmisc_findLoanShrInVal?_none_of_not_containsLoanShr {ℓ : LLBC.Loan} {v : SymVal}
    (hnl : v.hasLoans = false) : findLoanShrInVal? ℓ v = none := by
  by_contra hne
  cases hc : findLoanShrInVal? ℓ v with
  | none => exact hne hc
  | some C =>
    obtain ⟨snap, hex⟩ := findLoanShrInVal?_sound ℓ v C hc
    have hc_shr : v.containsLoanShr ℓ = true := by
      rw [← hex]; exact SymVal.containsLoanShr_plug_self C (.loanShr ℓ snap)
    rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanShr hc_shr)] at hnl; cases hnl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_refmisc_findLoanShr?_pushPendingAnon_eq
    {Ω : SymState} {v : SymVal}
    (huniq : Ω.UniqueLoanDefs)
    (hnl : v.hasLoans = false) (ℓ : LLBC.Loan) :
    findLoanShr? (pushPendingAnon Ω v) ℓ = findLoanShr? Ω ℓ := by
  let u_new := Ω.freshAnon
  let Ω_p := pushPendingAnon Ω v
  have hfr_none : Ω.getAnon? u_new = none := by
    have hfr := Ω.freshAnon_isFresh; simpa [SymState.AnonFresh, SymState.getAnon?] using hfr
  have hperm_an : Ω_p.anons.toList.Perm ((u_new, v) :: Ω.anons.toList) :=
    osf_extTreeMap_insert_none_perm Ω.anons v hfr_none
  have huniq_an : ∀ a ∈ Ω_p.anons.toList, ∀ b ∈ Ω_p.anons.toList,
      (match Ω_p.getAnon? a.1 with | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole a.1 C)) | none => none).isSome →
      (match Ω_p.getAnon? b.1 with | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole b.1 C)) | none => none).isSome →
      (match Ω_p.getAnon? a.1 with | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole a.1 C)) | none => none) =
      (match Ω_p.getAnon? b.1 with | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole b.1 C)) | none => none) := by
    intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h1 h2
    have hmem_of : ∀ {u₀ : LLBC.Unnamed},
        (match Ω_p.getAnon? u₀ with | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole u₀ C)) | none => none).isSome →
        u₀ ≠ u_new ∧ ∃ w₀ C₀, Ω.getAnon? u₀ = some w₀ ∧ C₀.extract? w₀ = some (.loanShr ℓ _) := by
      intro u₀ hs
      by_cases hu : u₀ = u_new
      · subst hu
        simp only [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self,
          ers_refmisc_findLoanShrInVal?_none_of_not_containsLoanShr hnl, Option.map_none] at hs
        cases hs
      · have hg : Ω_p.getAnon? u₀ = Ω.getAnon? u₀ := by
          simp [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu]
        rw [hg] at hs
        cases ho : Ω.getAnon? u₀ with
        | none => rw [ho] at hs; cases hs
        | some w₀ =>
          rw [ho] at hs
          cases hf : findLoanShrInVal? ℓ w₀ with
          | none => simp [hf] at hs
          | some C₀ =>
            obtain ⟨sn₀, hex⟩ := findLoanShrInVal?_sound ℓ w₀ C₀ hf
            exact ⟨hu, w₀, C₀, ho, by rw [← hex]; exact SymValCtx.extract?_plug _ _⟩
    obtain ⟨_, w₁, C₁, hw1, hc1⟩ := hmem_of h1
    obtain ⟨_, w₂, C₂, hw2, hc2⟩ := hmem_of h2
    have heq_u : u₁ = u₂ := by
      by_contra hne12
      have hsub1 : w₁.containsLoanShr ℓ = true := by
        rw [(SymValCtx.extract?_eq_some_iff C₁ w₁ _).mp hc1]; exact SymVal.containsLoanShr_plug_self _ _
      have hsub2 : w₂.containsLoanShr ℓ = true := by
        rw [(SymValCtx.extract?_eq_some_iff C₂ w₂ _).mp hc2]; exact SymVal.containsLoanShr_plug_self _ _
      have hcnt1 : 1 ≤ (shrLoansInVal w₁).count ℓ :=
        Nat.succ_le_of_lt (List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ w₁).mp hsub1))
      have hcnt2 : 1 ≤ (shrLoansInVal w₂).count ℓ :=
        Nat.succ_le_of_lt (List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ w₂).mp hsub2))
      have hp_an := osf_extTreeMap_erase_cons_perm Ω.anons hw1
      have hw2' : (Ω.eraseAnon u₁).getAnon? u₂ = some w₂ := by
        simpa [SymState.eraseAnon, SymState.getAnon?, Std.ExtTreeMap.getElem?_erase,
          Std.LawfulEqCmp.compare_eq_iff_eq, hne12] using hw2
      have hm2 : (u₂, w₂) ∈ (Ω.anons.erase u₁).toList :=
        Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hw2'
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hm2
      have hcnt_an : 2 ≤ (Ω.anons.toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ := by
        have hperm_flat : (Ω.anons.toList.flatMap (fun p => shrLoansInVal p.2)).Perm
            (shrLoansInVal w₁ ++ (pre ++ (u₂, w₂) :: post).flatMap (fun p => shrLoansInVal p.2)) := by
          rw [← hsplit]; simpa using (hp_an.flatMap fun p => shrLoansInVal p.2)
        rw [hperm_flat.count_eq]
        simp only [List.count_append, List.flatMap_append, List.flatMap_cons, List.count_append]
        omega
      have hcnt_all : 2 ≤ Ω.allLoanDefs.count ℓ := by
        have hle : (Ω.anons.toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ ≤ Ω.allLoanDefs.count ℓ := by
          simp [SymState.allLoanDefs, SymState.allShrLoans, List.count_append]; omega
        omega
      have hu_le := (List.nodup_iff_count_le_one.mp huniq) ℓ
      omega
    subst heq_u; rfl
  have han_eq : Ω_p.anons.toList.findSome? (fun p =>
      match Ω_p.getAnon? p.1 with
      | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole p.1 C))
      | none => none) =
      Ω.anons.toList.findSome? (fun p =>
      match Ω.getAnon? p.1 with
      | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole p.1 C))
      | none => none) := by
    rw [ers_refmisc_list_findSome?_of_perm_unique hperm_an _ huniq_an]
    simp only [List.findSome?_cons, Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self,
      ers_refmisc_findLoanShrInVal?_none_of_not_containsLoanShr hnl, Option.map_none]
    have hcongr : ∀ (xs : List (LLBC.Unnamed × SymVal)),
        (∀ p ∈ xs, p.1 ≠ u_new) →
        xs.findSome? (fun p =>
          match Ω_p.getAnon? p.1 with
          | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole p.1 C))
          | none => none) =
        xs.findSome? (fun p =>
          match Ω.getAnon? p.1 with
          | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole p.1 C))
          | none => none) := by
      intro xs hne; induction xs with
      | nil => rfl
      | cons x xs ih =>
        have hx := hne x (.head _)
        simp only [List.findSome?_cons, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hx,
          ih (fun p hp => hne p (.tail _ hp))]
    exact hcongr Ω.anons.toList fun p hp => by
      have hm := (Ω.getAnon?_eq_some_iff_mem_toList p.1 p.2).mpr hp
      intro heq; subst heq; rw [hfr_none] at hm; cases hm
  unfold findLoanShr?
  simp only [Ω_p, pushPendingAnon, SymState.setAnon_locals, SymState.setAnon_abs, SymState.getLocal?,
    SymState.findAbs?, SymState.getStaticLoan?] at *
  rw [han_eq]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_refmisc_uniqueLoanDefs_pushPendingAnon_plain {Ω : SymState} {v : SymVal}
    (huniq : Ω.UniqueLoanDefs) (hnl : v.hasLoans = false) :
    (pushPendingAnon Ω v).UniqueLoanDefs := by
  have hfr : Ω.getAnon? Ω.freshAnon = none := by
    have h := Ω.freshAnon_isFresh; simpa [SymState.AnonFresh, SymState.getAnon?] using h
  have hperm := osf_extTreeMap_insert_none_perm Ω.anons v hfr
  have hm0 : mutLoansInVal v = [] := by
    cases hml : mutLoansInVal v with
    | nil => rfl
    | cons ℓ _ =>
      have hcon : v.containsLoan ℓ = true := SymVal.containsLoan_of_containsLoanMut
        ((mem_mutLoansInVal_iff ℓ v).mpr (by rw [hml]; exact .head _))
      rw [SymVal.hasLoans_of_containsLoan hcon] at hnl; cases hnl
  have hs0 : shrLoansInVal v = [] := by
    cases hsl : shrLoansInVal v with
    | nil => rfl
    | cons ℓ _ =>
      have hcon : v.containsLoan ℓ = true := SymVal.containsLoan_of_containsLoanShr
        ((mem_shrLoansInVal_iff ℓ v).mpr (by rw [hsl]; exact .head _))
      rw [SymVal.hasLoans_of_containsLoan hcon] at hnl; cases hnl
  have hmut_p : (pushPendingAnon Ω v).allMutLoans.Perm Ω.allMutLoans := by
    simp only [SymState.allMutLoans, pushPendingAnon, SymState.setAnon_locals, SymState.setAnon_abs]
    refine List.Perm.append_left _ (List.Perm.append_right _ ?_)
    have := hperm.flatMap fun p => mutLoansInVal p.2
    simpa [hm0] using this
  have hshr_p : (pushPendingAnon Ω v).allShrLoans.Perm Ω.allShrLoans := by
    simp only [SymState.allShrLoans, pushPendingAnon, SymState.setAnon_locals, SymState.setAnon_abs, SymState.setAnon]
    refine List.Perm.append_left _ (List.Perm.append_right _ ?_)
    have := hperm.flatMap fun p => shrLoansInVal p.2
    simpa [hs0] using this
  exact ((hmut_p.append hshr_p).nodup_iff).mpr huniq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_refmisc_uniqueLoanDefs_of_pushPendingAnon_plain {Ω : SymState} {v : SymVal}
    (huniq : (pushPendingAnon Ω v).UniqueLoanDefs) (hnl : v.hasLoans = false) :
    Ω.UniqueLoanDefs := by
  have hfr : Ω.getAnon? Ω.freshAnon = none := by
    have h := Ω.freshAnon_isFresh; simpa [SymState.AnonFresh, SymState.getAnon?] using h
  have hperm := osf_extTreeMap_insert_none_perm Ω.anons v hfr
  have hm0 : mutLoansInVal v = [] := by
    cases hml : mutLoansInVal v with
    | nil => rfl
    | cons ℓ _ =>
      have hcon : v.containsLoan ℓ = true := SymVal.containsLoan_of_containsLoanMut
        ((mem_mutLoansInVal_iff ℓ v).mpr (by rw [hml]; exact .head _))
      rw [SymVal.hasLoans_of_containsLoan hcon] at hnl; cases hnl
  have hs0 : shrLoansInVal v = [] := by
    cases hsl : shrLoansInVal v with
    | nil => rfl
    | cons ℓ _ =>
      have hcon : v.containsLoan ℓ = true := SymVal.containsLoan_of_containsLoanShr
        ((mem_shrLoansInVal_iff ℓ v).mpr (by rw [hsl]; exact .head _))
      rw [SymVal.hasLoans_of_containsLoan hcon] at hnl; cases hnl
  have hmut_p : (pushPendingAnon Ω v).allMutLoans.Perm Ω.allMutLoans := by
    simp only [SymState.allMutLoans, pushPendingAnon, SymState.setAnon_locals, SymState.setAnon_abs]
    refine List.Perm.append_left _ (List.Perm.append_right _ ?_)
    have := hperm.flatMap fun p => mutLoansInVal p.2
    simpa [hm0] using this
  have hshr_p : (pushPendingAnon Ω v).allShrLoans.Perm Ω.allShrLoans := by
    simp only [SymState.allShrLoans, pushPendingAnon, SymState.setAnon_locals, SymState.setAnon_abs, SymState.setAnon]
    refine List.Perm.append_left _ (List.Perm.append_right _ ?_)
    have := hperm.flatMap fun p => shrLoansInVal p.2
    simpa [hs0] using this
  exact ((hmut_p.append hshr_p).nodup_iff).mp huniq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_refmisc_staticLoan_none_of_hole_loanShr {Ω : SymState}
    (huniq : Ω.UniqueLoanDefs) {t_loan : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (ht : t_loan.isHoleTarget = true) (hread : t_loan.read? Ω = some (.loanShr ℓ snap)) :
    Ω.getStaticLoan? ℓ = none := by
  by_contra hne
  cases hst : Ω.getStaticLoan? ℓ with
  | none => exact hne hst
  | some ty_s =>
    have hmem_st : (ℓ, ty_s) ∈ Ω.staticLoans.toList :=
      (Ω.getStaticLoan?_eq_some_iff_mem_toList ℓ ty_s).mp hst
    have hcnt_st : 1 ≤ (Ω.staticLoans.toList.map Prod.fst).count ℓ :=
      Nat.succ_le_of_lt (List.count_pos_iff.mpr (List.mem_map.mpr ⟨(ℓ, ty_s), hmem_st, rfl⟩))
    have hcnt_hole : 1 ≤ (Ω.locals.toList.flatMap (fun (_, s) => s.shrLoans) ++
        Ω.anons.toList.flatMap (fun (_, v) => shrLoansInVal v) ++
        Ω.abs.flatMap shrLoansInAbs).count ℓ := by
      cases t_loan with
      | staticLoan _ _ _ | global _ _ => cases ht
      | absHole aid idx C =>
        simp only [SymReadTarget.read?] at hread
        cases ha : Ω.findAbs? aid with
        | none => rw [ha] at hread; cases hread
        | some A =>
          rw [ha] at hread
          have hA_mem := (Ω.findAbs?_eq_some_iff A).mp ha
          cases he : A.entries[idx]? with
          | none => rw [he] at hread; cases hread
          | some e =>
            rw [he] at hread
            have he_mem := List.mem_of_getElem? he
            cases e with
            | loanShr ℓ' w =>
              dsimp only at hread; injection hread with hr; subst hr
              have hcnt_e : 1 ≤ (shrLoansInAbs A).count ℓ := by
                have hmem_l : ℓ ∈ shrLoansInAbs A := by
                  simp only [shrLoansInAbs, List.mem_flatMap]
                  exact ⟨.loanShr ℓ w, he_mem, by simp [shrLoansInVal]⟩
                exact Nat.succ_le_of_lt (List.count_pos_iff.mpr hmem_l)
              have hcnt_abs : 1 ≤ (Ω.abs.flatMap shrLoansInAbs).count ℓ := by
                have hmem_l : ℓ ∈ Ω.abs.flatMap shrLoansInAbs := List.mem_flatMap.mpr ⟨A, hA_mem, by
                  exact Nat.pos_of_ne_zero (by intro h0; rw [← List.count_pos_iff] at *; exact absurd (List.count_eq_zero.mp h0) (by
                    have := Nat.lt_of_lt_of_le Nat.zero_lt_one hcnt_e; exact List.count_pos_iff.mp this))⟩
                exact Nat.succ_le_of_lt (List.count_pos_iff.mpr hmem_l)
              simp only [List.count_append]; omega
            | borrowMut _ w | loanMut _ w =>
              simp [SymValCtx.extract?_eq_some_iff] at hread; cases hread
              · have hc_shr : w.containsLoanShr ℓ = true := by
                  rw [‹w = _›]; exact SymVal.containsLoanShr_plug_self _ _
                have hcnt_abs : 1 ≤ (Ω.abs.flatMap shrLoansInAbs).count ℓ := by
                  refine Nat.succ_le_of_lt (List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨A, hA_mem, ?_⟩))
                  simp only [shrLoansInAbs, List.mem_flatMap]
                  exact ⟨_, he_mem, (mem_shrLoansInVal_iff ℓ w).mp hc_shr⟩
                simp only [List.count_append]; omega
            | _ => cases hread
      | symHole sh =>
        cases sh with
        | localHole x C =>
          simp only [SymHole.read?] at hread
          cases hx : Ω.getLocal? x with
          | none => rw [hx] at hread; cases hread
          | some s =>
            rw [hx] at hread; cases s with
            | dead _ => cases hread
            | live w =>
              dsimp only at hread
              have hw_eq := (SymValCtx.extract?_eq_some_iff C w (.loanShr ℓ snap)).mp hread
              have hc_shr : w.containsLoanShr ℓ = true := by
                rw [hw_eq]; exact SymVal.containsLoanShr_plug_self _ _
              have hx_mem := (Ω.getLocal?_eq_some_iff_mem_toList x (.live w)).mp hx
              have hcnt_loc : 1 ≤ (Ω.locals.toList.flatMap fun (_, s) => s.shrLoans).count ℓ := by
                refine Nat.succ_le_of_lt (List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨(x, .live w), hx_mem, ?_⟩))
                exact (mem_shrLoansInVal_iff ℓ w).mp hc_shr
              simp only [List.count_append]; omega
        | anonHole u C =>
          simp only [SymHole.read?] at hread
          cases hu : Ω.getAnon? u with
          | none => rw [hu] at hread; cases hread
          | some w =>
            rw [hu] at hread
            have hw_eq := (SymValCtx.extract?_eq_some_iff C w (.loanShr ℓ snap)).mp hread
            have hc_shr : w.containsLoanShr ℓ = true := by
              rw [hw_eq]; exact SymVal.containsLoanShr_plug_self _ _
            have hu_mem := (Ω.getAnon?_eq_some_iff_mem_toList u w).mp hu
            have hcnt_an : 1 ≤ (Ω.anons.toList.flatMap fun (_, v) => shrLoansInVal v).count ℓ := by
              refine Nat.succ_le_of_lt (List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨(u, w), hu_mem, ?_⟩))
              exact (mem_shrLoansInVal_iff ℓ w).mp hc_shr
            simp only [List.count_append]; omega
    have hle : 2 ≤ Ω.allLoanDefs.count ℓ := by
      simp only [SymState.allLoanDefs, SymState.allShrLoans, List.count_append] at *
      omega
    have hu := (List.nodup_iff_count_le_one.mp huniq) ℓ
    omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_refmisc_evalSymVal_congr_anons_stat
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
    (P_stat : LLBC.Loan → Prop)
    (hstat_keep : ∀ ℓ ty, Ω₁.getStaticLoan? ℓ = some ty → P_stat ℓ)
    (hloc : Ω₂.locals = Ω₁.locals)
    (habs : Ω₂.abs = Ω₁.abs)
    (hstat : ∀ ℓ, Ω₂.getStaticLoan? ℓ = Ω₁.getStaticLoan? ℓ)
    (hfind : ∀ ℓ t, t.isHoleTarget = true → findLoanShr? Ω₁ ℓ = some t → findLoanShr? Ω₂ ℓ = some t)
    (hread : ∀ ℓ sh sn, (SymHole.read? Ω₁ sh = some (.loanShr ℓ sn)) → SymHole.read? Ω₂ sh = some (.loanShr ℓ sn))
    (hvals : ∀ σ τ, Γ₂ σ τ = Γ₁ σ τ)
    (hstat_env : ∀ ℓ ty, P_stat ℓ → Γ₂.stat ℓ ty = Γ₁.stat ℓ ty)
    (P_ev : SymVal → Prop)
    (hP_sub : ∀ v, P_ev v → True) :
    (∀ {v τ a}, EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ Γ₁ v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ v τ a) ∧
    (∀ {vs τ as'}, EvalSymValList krate opaqueAdts ctx sglobSig Ω₁ Γ₁ vs τ as' →
      EvalSymValList krate opaqueAdts ctx sglobSig Ω₂ Γ₂ vs τ as') ∧
    (∀ {vs τs tup}, EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₁ Γ₁ vs τs tup →
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₂ Γ₂ vs τs tup) := by
  mutual_induction EvalSymVal
  all_goals intro_rules <;> try exact .bool _
  all_goals try exact .uint _ _ _ ‹_›
  all_goals try exact .sint _ _ _ ‹_›
  all_goals try exact .char _
  all_goals try exact .fnDef ‹_› ‹_›
  all_goals try exact .boxDerefPtr ‹_› ‹_›
  · exact .sym (by rw [hvals]; exact ‹_›) ‹_› ‹_›
  · exact .symB (by rw [hvals]; exact ‹_›) ‹_› ‹_›
  · exact .symSliceAsArray (by rw [hvals]; exact ‹_›) ‹_› ‹_›
  · exact .symArrayAsSlice (by rw [hvals]; exact ‹_›) ‹_› ‹_›
  · exact .box ‹_›
  · exact .borrowMut ‹_›
  · rename_i ht hread_t _ ih
    have hr2 : SymReadTarget.read? Ω₂ _ = some (.loanShr _ _) := by
      cases ‹SymReadTarget› with
      | symHole sh => exact hread _ sh _ hread_t
      | absHole _ _ _ => simpa [SymReadTarget.read?, habs] using hread_t
      | staticLoan _ _ _ | global _ _ => cases ht
    exact .borrowShrLocal (hfind _ _ ht ‹_›) ht hr2 ih
  · rename_i ht hread_t _ ih
    have hr2 : SymReadTarget.read? Ω₂ _ = some (.loanShr _ _) := by
      cases ‹SymReadTarget› with
      | symHole sh => exact hread _ sh _ hread_t
      | absHole _ _ _ => simpa [SymReadTarget.read?, habs] using hread_t
      | staticLoan _ _ _ | global _ _ => cases ht
    exact .borrowRes (hfind _ _ ht ‹_›) ht hr2 ih
  · exact .borrowShrStatic ‹_› ‹_› ‹_› ‹_›
  · rename_i hst _ hg _ _
    exact .borrowShrDynStatic (by rw [hstat]; exact hst) ‹_› (by rw [hstat_env _ _ (hstat_keep _ _ hst)]; exact hg) ‹_› ‹_›
  · exact .loanShr ‹_›
  · exact .array ‹_› ‹_› ‹_›
  · exact .slice ‹_› ‹_›
  · exact .arrayAsSlice ‹_› ‹_›
  · exact .sliceAsArray ‹_› ‹_›
  · exact .tuple ‹_› ‹_› ‹_›
  · exact .pattern ‹_› ‹_›
  · exact .structAdt ‹_› ‹_› ‹_›
  · exact .enumAdt ‹_› ‹_› ‹_›
  · exact .nil _
  · exact .cons ‹_› ‹_›
  · exact .nil
  · exact .single ‹_›
  · exact .cons ‹_› ‹_›

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_refmisc_resolvePlace_localHole {Ω : SymState} {bp : SymPlace} {hb : SymHole}
    (hres : ResolvePlace Ω bp hb) : ∃ x C, hb = .localHole x C := by
  induction hres with
  | loc _ => exact ⟨_, .hole, rfl⟩
  | fieldTuple _ _ _ ih | fieldVariant _ _ _ ih | indexArray _ _ _ ih | indexSlice _ _ _ ih
  | derefMut _ _ ih | derefBox _ _ ih =>
    rcases ih with ⟨x, C, rfl⟩; exact ⟨x, _, rfl⟩
  | derefBoxPtr _ _ _ _ _ ihb =>
    rcases ihb with ⟨x, C, rfl⟩; exact ⟨x, _, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_refmisc_resolvePlace_congr_locals {Ω₁ Ω₂ : SymState}
    (hloc : Ω₂.locals = Ω₁.locals) {bp : SymPlace} {hb : SymHole}
    (hres : ResolvePlace Ω₁ bp hb) : ResolvePlace Ω₂ bp hb := by
  have hread_loc : ∀ {h : SymHole} {v : SymVal}, (∃ x C, h = .localHole x C) →
      h.read? Ω₁ = some v → h.read? Ω₂ = some v := fun ⟨x, C, heq⟩ hr => by
    subst heq; simpa [SymHole.read?, SymState.getLocal?, hloc] using hr
  induction hres with
  | loc hl => exact .loc (by simpa [SymState.getLocal?, hloc] using hl)
  | fieldTuple hp hr hf ih => exact .fieldTuple ih (hread_loc (ers_refmisc_resolvePlace_localHole hp) hr) hf
  | fieldVariant hp hr hf ih => exact .fieldVariant ih (hread_loc (ers_refmisc_resolvePlace_localHole hp) hr) hf
  | indexArray hp hr hi ih => exact .indexArray ih (hread_loc (ers_refmisc_resolvePlace_localHole hp) hr) hi
  | indexSlice hp hr hi ih => exact .indexSlice ih (hread_loc (ers_refmisc_resolvePlace_localHole hp) hr) hi
  | derefMut hp hr ih => exact .derefMut ih (hread_loc (ers_refmisc_resolvePlace_localHole hp) hr)
  | derefBox hp hr ih => exact .derefBox ih (hread_loc (ers_refmisc_resolvePlace_localHole hp) hr)
  | derefBoxPtr hp hr hb hrb ihp ihb =>
    exact .derefBoxPtr ihp (hread_loc (ers_refmisc_resolvePlace_localHole hp) hr)
      ihb (hread_loc (ers_refmisc_resolvePlace_localHole hb) hrb)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_refmisc_eqUpToErasedRegions_slice_right
    {elemTy : SymTy} {τ : SymTy}
    (h : (SymTy.slice elemTy).eqUpToErasedRegions τ = true) :
    ∃ elemTy', τ = .slice elemTy' ∧ elemTy.eqUpToErasedRegions elemTy' = true := by
  rw [eqUpToErasedRegions_iff, EqUpToRegions] at h
  cases τ with
  | slice elemTy' =>
    simp only [SymTy.eraseAllRegions, SymTy.substRegion.eq_def] at h
    injection h with he
    exact ⟨elemTy', rfl, (eqUpToErasedRegions_iff _ _).mpr he⟩
  | _ =>
    rw [SymTy.eraseAllRegions, SymTy.substRegion.eq_def] at h
    rw [SymTy.eraseAllRegions, SymTy.substRegion.eq_def] at h
    cases h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_refmisc_containsLoanMutArray_implies_hasLoanMutAt
    (ℓ : LLBC.Loan) (len : Nat) :
    ∀ v : SymVal, v.containsLoanMutArray ℓ len = true → ∃ e_arr, SymValHasLoanMutAt ℓ (.array e_arr len) v
  | .loanMut ℓ' (.array e_arr len'), h => by
    simp only [SymVal.containsLoanMutArray, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨e_arr, by simp [SymValHasLoanMutAt]⟩
  | .borrowMut _ inner, h => by
    obtain ⟨e_arr, h1⟩ := ers_refmisc_containsLoanMutArray_implies_hasLoanMutAt ℓ len inner h
    exact ⟨e_arr, by simp [SymValHasLoanMutAt, h1]⟩
  | .loanShr _ inner, h => by
    obtain ⟨e_arr, h1⟩ := ers_refmisc_containsLoanMutArray_implies_hasLoanMutAt ℓ len inner h
    exact ⟨e_arr, by simp [SymValHasLoanMutAt, h1]⟩
  | .box inner, h => by
    obtain ⟨e_arr, h1⟩ := ers_refmisc_containsLoanMutArray_implies_hasLoanMutAt ℓ len inner h
    exact ⟨e_arr, by simp [SymValHasLoanMutAt, h1]⟩
  | .tuple fs, h => by
    simp only [SymVal.containsLoanMutArray, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩
    obtain ⟨e_arr, h1⟩ := ers_refmisc_containsLoanMutArray_implies_hasLoanMutAt ℓ len f hcf
    exact ⟨e_arr, by simp only [SymValHasLoanMutAt]; exact ⟨f, hf, h1⟩⟩
  | .variant _ _ _ fs, h => by
    simp only [SymVal.containsLoanMutArray, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩
    obtain ⟨e_arr, h1⟩ := ers_refmisc_containsLoanMutArray_implies_hasLoanMutAt ℓ len f hcf
    exact ⟨e_arr, by simp only [SymValHasLoanMutAt]; exact ⟨f, hf, h1⟩⟩
  | .array _ fs, h => by
    simp only [SymVal.containsLoanMutArray, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩
    obtain ⟨e_arr, h1⟩ := ers_refmisc_containsLoanMutArray_implies_hasLoanMutAt ℓ len f hcf
    exact ⟨e_arr, by simp only [SymValHasLoanMutAt]; exact ⟨f, hf, h1⟩⟩
  | .slice _ fs, h => by
    simp only [SymVal.containsLoanMutArray, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩
    obtain ⟨e_arr, h1⟩ := ers_refmisc_containsLoanMutArray_implies_hasLoanMutAt ℓ len f hcf
    exact ⟨e_arr, by simp only [SymValHasLoanMutAt]; exact ⟨f, hf, h1⟩⟩
  | .loanMut _ (.scalar _), h | .loanMut _ (.tuple _), h | .loanMut _ (.slice _), h
  | .loanMut _ (.adt _ _ _ _ _), h | .loanMut _ (.box _), h | .loanMut _ (.ref _ _ _), h
  | .loanMut _ (.rawPtr _ _), h | .loanMut _ (.pattern _ _), h | .loanMut _ (.fnDef _ _), h
  | .loanMut _ (.fnPtr _ _), h | .loanMut _ (.typeVar _), h | .loanMut _ (.traitType _ _), h
  | .loanMut _ .never, h
  | .borrowShr _ _, h | .borrowRes _ _, h | .borrowFake _, h | .bool _, h | .int _ _, h
  | .char _, h | .fnDef _, h | .boxDerefPtr _ _, h | .sym _ _, h | .symB _ _, h
  | .bot _, h | .ignored _, h => by
    simp [SymVal.containsLoanMutArray] at h
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := list_mem_sizeOf_lt hf; omega)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_refmisc_hasLoanMutArray_implies_hasLoanMutAt
    {Ω : SymState} {ℓ : LLBC.Loan} {len : Nat}
    (h : Ω.hasLoanMutArray ℓ len = true) :
    ∃ e_arr, hasLoanMutAt Ω ℓ (.array e_arr len) := by
  unfold SymState.hasLoanMutArray at h
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with (⟨⟨x, s⟩, hx, hs⟩ | ⟨⟨u, v⟩, hu, hv⟩) | ⟨A, hA, e, he, hce⟩
  · cases s with
    | dead _ => cases hs
    | live v =>
      obtain ⟨e_arr, hv'⟩ := ers_refmisc_containsLoanMutArray_implies_hasLoanMutAt ℓ len v hs
      exact ⟨e_arr, Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hx, hv'⟩⟩
  · obtain ⟨e_arr, hv'⟩ := ers_refmisc_containsLoanMutArray_implies_hasLoanMutAt ℓ len v hv
    exact ⟨e_arr, Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hu, hv'⟩)⟩
  · cases e with
    | loanMut ℓ' ty' =>
      cases ty' with
      | array e_arr len' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hce
        rcases hce with ⟨rfl, rfl⟩
        exact ⟨e_arr, Or.inr (Or.inr ⟨A, hA, .loanMut ℓ (.array e_arr len), he, Or.inl rfl⟩)⟩
      | _ => cases hce
    | borrowMut ℓ' v =>
      obtain ⟨e_arr, hv'⟩ := ers_refmisc_containsLoanMutArray_implies_hasLoanMutAt ℓ len v hce
      exact ⟨e_arr, Or.inr (Or.inr ⟨A, hA, .borrowMut ℓ' v, he, Or.inr (Or.inl ⟨ℓ', v, rfl, hv'⟩)⟩)⟩
    | loanShr ℓ' v =>
      obtain ⟨e_arr, hv'⟩ := ers_refmisc_containsLoanMutArray_implies_hasLoanMutAt ℓ len v hce
      exact ⟨e_arr, Or.inr (Or.inr ⟨A, hA, .loanShr ℓ' v, he, Or.inr (Or.inr ⟨ℓ', v, rfl, hv'⟩)⟩)⟩
    | _ => cases hce

theorem ers_refmisc_hsl_unsized
    {env : HiTypeEnv T GF Eff pc} (hcoh : CbSliceSemBridgeCoh env) :
    ∀ τ_in e_sl, isUnsizedTarget env τ_in = false → env.resolve? τ_in = none →
      ovsStripPatternsCore τ_in ≠ .slice e_sl := by
  intro τ_in e_sl hu _ heq
  dsimp only [isUnsizedTarget] at hu
  cases hr : env.resolveSem? τ_in with
  | none => rw [hr, heq] at hu; cases hu
  | some I =>
    rw [hr] at hu
    have hr_sl : env.resolveSem? (.slice e_sl) = some I := by
      rw [← heq, hcoh.stripPatSem, hr]
    have huns := (hcoh.sliceCoh hr_sl).1
    rw [huns] at hu; cases hu

mutual
  private theorem ers_refmisc_anonValMutPayloads_congr_U
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
      (U₁ U₂ : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
      (hsl : ∀ τ_in e_sl, isUnsizedTarget env τ_in = false → env.resolve? τ_in = none →
        ovsStripPatternsCore τ_in ≠ .slice e_sl) :
      ∀ (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        AnonValMutPayloads env ctx bridge L γt slotRes U₁ opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc ⊢@{IProp GF}
          AnonValMutPayloads env ctx bridge L γt slotRes U₂ opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc
    | v, .pattern τ_in _, v_llbc => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact ers_refmisc_anonValMutPayloads_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl v τ_in v_llbc
    | v, .box τ_in, _ => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases hv : v with
      | box w => exact ers_refmisc_anonValMutPayloads_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl w τ_in _
      | _ => try dsimp only; exact .rfl
    | v, .ref _ τ_in kd, _ => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases kd with
      | Shared => try dsimp only; exact .rfl
      | Mut =>
        cases hv : v with
        | borrowMut ℓ w =>
          dsimp only
          cases hu : isUnsizedTarget env τ_in with
          | true => simp only [↓reduceIte]; exact .rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hr : env.resolve? τ_in with
            | some _ => dsimp only; exact .rfl
            | none =>
              dsimp only
              iintro ⟨%a_in, %hp, Hw, Hpins⟩; iexists a_in
              isplitr; { ipureintro; exact hp }
              isplitl [Hw]
              · iintro %L' %Γ' %ΓB' %S' %vB' %Fw %hc Hfr
                rw [← LoanMutSlotPayload_congr_loan env ctx bridge γt slotRes (.loan ℓ) τ_in a_in
                  (fun _ _ => rfl) (fun _ _ ⟨e_sl, heq⟩ => absurd heq (hsl τ_in e_sl hu hr))]
                ihave Hres := Hw $$ %L' %Γ' %ΓB' %S' %vB' %Fw %hc Hfr
                iexact Hres
              · iexact Hpins
        | _ => dsimp only; exact .rfl
    | v, .tuple τs, _ => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases hv : v with
      | tuple vs => exact ers_refmisc_anonValMutPayloadsList_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl vs τs _
      | _ => try dsimp only; exact .rfl
    | v, .adt id rs ts cs trs, _ => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases hv : v with
      | tuple vs =>
        dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => exact .rfl | some fTys =>
          exact ers_refmisc_anonValMutPayloadsList_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl vs fTys _
      | variant tyId vid disc vs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | none => exact .rfl | some vTys =>
            exact ers_refmisc_anonValMutPayloadsList_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl vs vTys _
        · exact .rfl
      | _ => try dsimp only; exact .rfl
    | v, .array elemTy _, _ | v, .slice elemTy, _ => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases hv : v with
      | array _ es | slice _ es =>
        exact ers_refmisc_anonValMutPayloadsList_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl es (es.map fun _ => elemTy) _
      | _ => try dsimp only; exact .rfl
    | _, .scalar _, _ | _, .rawPtr _ _, _ | _, .fnPtr _ _, _
    | _, .fnDef _ _, _ | _, .typeVar _, _ | _, .traitType _ _, _ | _, .never, _ => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  termination_by v τ => (sizeOf v, sizeOf τ)
  decreasing_by
    all_goals try rw [hv]
    all_goals simp_wf
    all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

  private theorem ers_refmisc_anonValMutPayloadsList_congr_U
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
      (U₁ U₂ : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
      (hsl : ∀ τ_in e_sl, isUnsizedTarget env τ_in = false → env.resolve? τ_in = none →
        ovsStripPatternsCore τ_in ≠ .slice e_sl) :
      ∀ (vs : List SymVal) (τs : List SymTy) (vs_l : List LLBCVal),
        AnonValMutPayloadsList env ctx bridge L γt slotRes U₁ opaqueAdts sglobSig Ω env_exec placePin vs τs vs_l ⊢@{IProp GF}
          AnonValMutPayloadsList env ctx bridge L γt slotRes U₂ opaqueAdts sglobSig Ω env_exec placePin vs τs vs_l
    | v :: vs, τ :: τs, vs_l => by
      rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
      exact BI.sep_mono
        (ers_refmisc_anonValMutPayloads_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl v τ (vs_l.headD .unit))
        (ers_refmisc_anonValMutPayloadsList_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl vs τs vs_l.tail)
    | [], _, _ | _ :: _, [], _ => by
      rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
  termination_by vs _ => (sizeOf vs, 0)
  decreasing_by
    all_goals simp_wf
    all_goals (apply Prod.Lex.left; omega)
end

theorem ers_refmisc_anonMutPayloads_congr_U
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U₁ U₂ : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal)
    (hsl : ∀ τ_in e_sl, isUnsizedTarget env τ_in = false → env.resolve? τ_in = none →
      ovsStripPatternsCore τ_in ≠ .slice e_sl) :
    AnonMutPayloads env ctx bridge L γt slotRes U₁ opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes U₂ opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon := by
  unfold AnonMutPayloads
  apply BigSepL.bigSepL_mono; intro _ ⟨u, v⟩ _
  unfold AnonMutSlot
  cases anonTy? u <;> cases anonApp? u <;> try exact .rfl
  exact ers_refmisc_anonValMutPayloads_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl v _ (llbcAnon u)

theorem ers_inst_swap_pending_body_borrowShr_slice
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    {hwf : CharonFunStaticWf sc ctx} {hbase : CharonEvalStaticWf sc ctx}
    (hpinWf : CharonPlaceStepPinFocusWf sc ctx hwf hbase)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω₁ : SymState} {env₁ : SymExecEnv sc.ctx}
    {ℓ ℓ_w : LLBC.Loan} {elemTy : SymTy} {len : Nat}
    (wit : CharonStateWit sc γt (pushPendingAnons Ω₁ [.borrowShr ℓ (.array elemTy len)]) env₁)
    (extHook : CharonExtPinHook T GF sc)
    (hstab : CharonExtPinExprStable sc extHook)
    (hwf_next : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnons Ω₁ [.borrowShr ℓ (.slice elemTy)]))
    {t_loan : SymReadTarget} {snap_et : SymTy} {es : List SymVal}
    (hfind : findLoanShr? Ω₁ ℓ = some t_loan)
    (ht : t_loan.isHoleTarget = true)
    (hread : t_loan.read? Ω₁ = some (.loanShr ℓ (.array snap_et es)))
    (_hlen : es.length = len)
    {llbcAnon' : LLBC.Unnamed → LLBCVal}
    (τ_new' : SymTy) (t_new' : TyApp)
    (hll_eq : ∀ w, w ≠ Ω₁.freshAnon → llbcAnon' w = wit.llbcAnon w)
    (_hll_u : llbcAnon' Ω₁.freshAnon = .borrowShr ℓ_w) :
    CharonStateInterpBodyPending sc γt γf fr Ω₁ [.borrowShr ℓ (.array elemTy len)] env₁ wit extHook ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt (pushPendingAnons Ω₁ [.borrowShr ℓ (.slice elemTy)]) env₁,
        ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.S = wit.S ∧
          wit'.anonTy? Ω₁.freshAnon = some τ_new' ∧ wit'.anonApp? Ω₁.freshAnon = some t_new' ∧
          wit'.F_anon = wit.F_anon ∧ wit'.llbcAnon = llbcAnon'⌝ ∗
        CharonStateInterpBodyPending sc γt γf fr Ω₁ [.borrowShr ℓ (.slice elemTy)] env₁ wit' extHook := by
  let v_old := SymVal.borrowShr ℓ (.array elemTy len)
  let v_new := SymVal.borrowShr ℓ (.slice elemTy)
  let Ω_old := pushPendingAnon Ω₁ v_old
  let Ω_new := pushPendingAnon Ω₁ v_new
  let u := Ω₁.freshAnon
  let anonTy'? := fun w => if w = u then some τ_new' else wit.anonTy? w
  let anonApp'? := fun w => if w = u then some t_new' else wit.anonApp? w
  have hfr : Ω₁.AnonFresh u := Ω₁.freshAnon_isFresh
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfr
  have hperm_old : Ω_old.anons.toList.Perm ((u, v_old) :: Ω₁.anons.toList) :=
    osf_extTreeMap_insert_none_perm Ω₁.anons v_old hfr
  have hperm_new : Ω_new.anons.toList.Perm ((u, v_new) :: Ω₁.anons.toList) :=
    osf_extTreeMap_insert_none_perm Ω₁.anons v_new hfr
  have hne_u : ∀ u' w, Ω₁.getAnon? u' = some w → u' ≠ u := fun u' w hu' heq => by
    subst heq; rw [hfr] at hu'; cases hu'
  have heq_an_ne : ∀ u' w, Ω_new.getAnon? u' = some w → u' ≠ u → Ω₁.getAnon? u' = some w := fun u' w hu' hne => by
    simpa [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hne] using hu'
  have hloc_01 : Ω_new.locals = Ω_old.locals := by simp [Ω_new, Ω_old, pushPendingAnon]
  have habs_01 : Ω_new.abs = Ω_old.abs := by simp [Ω_new, Ω_old, pushPendingAnon]
  have hstat_01 : ∀ ℓ', Ω_new.getStaticLoan? ℓ' = Ω_old.getStaticLoan? ℓ' := fun ℓ' => by
    simp [Ω_new, Ω_old, pushPendingAnon, SymState.getStaticLoan?]
  have hhost_eq : ∀ ℓ', SymHoleHostedLoanShr Ω_new ℓ' ↔ SymHoleHostedLoanShr Ω_old ℓ' := by
    intro ℓ'; constructor <;> rintro ⟨h, hr⟩ <;> cases h with
    | localHole x C => exact ⟨.localHole x C, by simpa [Ω_old, Ω_new, pushPendingAnon, SymHole.read?] using hr⟩
    | anonHole u' C =>
      by_cases huu : u' = u
      · subst huu; simp [Ω_new, Ω_old, pushPendingAnon, SymHole.read?, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr
        exfalso; cases C <;> simp [SymValCtx.plug] at hr
      · exact ⟨.anonHole u' C, by simpa [Ω_old, Ω_new, pushPendingAnon, SymHole.read?, SymState.getAnon?_setAnon_ne _ _ _ huu] using hr⟩
  have hmut_eq : ∀ ℓ', SymHoleHostedLoanMut Ω_new ℓ' ↔ SymHoleHostedLoanMut Ω_old ℓ' := by
    intro ℓ'; constructor <;> rintro ⟨h, t_m, hr⟩ <;> cases h with
    | localHole x C => exact ⟨.localHole x C, t_m, by simpa [Ω_old, Ω_new, pushPendingAnon, SymHole.read?] using hr⟩
    | anonHole u' C =>
      by_cases huu : u' = u
      · subst huu; simp [Ω_new, Ω_old, pushPendingAnon, SymHole.read?, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr
        exfalso; cases C <;> simp [SymValCtx.plug] at hr
      · exact ⟨.anonHole u' C, t_m, by simpa [Ω_old, Ω_new, pushPendingAnon, SymHole.read?, SymState.getAnon?_setAnon_ne _ _ _ huu] using hr⟩
  have hsum_phys_eq : ∀ (wit0 : CharonStateWit sc γt Ω_old env₁) ℓ_p,
      stateShrFracSumPhys wit0.S.ownsSnapFn krate Ω_new wit0.Γ_symB wit0.L wit0.F_loc wit0.F_anon wit0.F_abs ℓ_p wit0.complSyms =
      stateShrFracSumPhys wit0.S.ownsSnapFn krate Ω_old wit0.Γ_symB wit0.L wit0.F_loc wit0.F_anon wit0.F_abs ℓ_p wit0.complSyms := by
    intro wit0 ℓ_p
    have hp0 := (hperm_old.map fun (w, v) =>
        valShrFracSum wit0.S.ownsSnapFn wit0.L (wit0.F_anon w) ℓ_p v +
          valSymBShrFracSum wit0.S.ownsSnapFn wit0.Γ_symB wit0.L ℓ_p v).sum_eq
    have hp1 := (hperm_new.map fun (w, v) =>
        valShrFracSum wit0.S.ownsSnapFn wit0.L (wit0.F_anon w) ℓ_p v +
          valSymBShrFracSum wit0.S.ownsSnapFn wit0.Γ_symB wit0.L ℓ_p v).sum_eq
    unfold stateShrFracSumPhys
    rw [hloc_01, habs_01, hp0, hp1]
    simp only [List.map_cons, List.sum_cons, v_new, v_old]
    have hf_eq : valShrFracSum wit0.S.ownsSnapFn wit0.L (wit0.F_anon u) ℓ_p (.borrowShr ℓ (.slice elemTy)) =
        valShrFracSum wit0.S.ownsSnapFn wit0.L (wit0.F_anon u) ℓ_p (.borrowShr ℓ (.array elemTy len)) := by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    have hsb_eq : valSymBShrFracSum wit0.S.ownsSnapFn wit0.Γ_symB wit0.L ℓ_p (.borrowShr ℓ (.slice elemTy)) =
        valSymBShrFracSum wit0.S.ownsSnapFn wit0.Γ_symB wit0.L ℓ_p (.borrowShr ℓ (.array elemTy len)) := by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    rw [hf_eq, hsb_eq]
  have hsum_sym_eq : ∀ (wit0 : CharonStateWit sc γt Ω_old env₁) ℓ_r,
      stateShrFracSumSym (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) krate Ω_new wit0.Γ_symB wit0.F_loc wit0.F_anon wit0.F_abs ℓ_r wit0.complSyms =
      stateShrFracSumSym (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) krate Ω_old wit0.Γ_symB wit0.F_loc wit0.F_anon wit0.F_abs ℓ_r wit0.complSyms := by
    intro wit0 ℓ_r
    have hp0 := (hperm_old.map fun (w, v) =>
        valShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon w) ℓ_r v +
          valSymBShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) wit0.Γ_symB id ℓ_r v).sum_eq
    have hp1 := (hperm_new.map fun (w, v) =>
        valShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon w) ℓ_r v +
          valSymBShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) wit0.Γ_symB id ℓ_r v).sum_eq
    unfold stateShrFracSumSym stateShrFracSumPhys
    rw [hloc_01, habs_01, hp0, hp1]
    simp only [List.map_cons, List.sum_cons, v_new, v_old]
    have hf_eq : valShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon u) ℓ_r (.borrowShr ℓ (.slice elemTy)) =
        valShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon u) ℓ_r (.borrowShr ℓ (.array elemTy len)) := by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    have hsb_eq : valSymBShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) wit0.Γ_symB id ℓ_r (.borrowShr ℓ (.slice elemTy)) =
        valSymBShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) wit0.Γ_symB id ℓ_r (.borrowShr ℓ (.array elemTy len)) := by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    rw [hf_eq, hsb_eq]
  have hres0 : ∀ (wit0 : CharonStateWit sc γt Ω_old env₁) ℓ_v,
      stateResOnlyFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) Ω_new id wit0.F_loc wit0.F_anon wit0.F_abs ℓ_v =
      stateResOnlyFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) Ω_old id wit0.F_loc wit0.F_anon wit0.F_abs ℓ_v := by
    intro wit0 ℓ_v
    have hp0 := (hperm_old.map fun (w, v) =>
        valResFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon w) ℓ_v v).sum_eq
    have hp1 := (hperm_new.map fun (w, v) =>
        valResFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon w) ℓ_v v).sum_eq
    unfold stateResOnlyFracSum
    rw [hloc_01, habs_01, hp0, hp1]
    simp only [List.map_cons, List.sum_cons, v_new, v_old]
    have hf_eq : valResFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon u) ℓ_v (.borrowShr ℓ (.slice elemTy)) =
        valResFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon u) ℓ_v (.borrowShr ℓ (.array elemTy len)) := by
      rw [valResFracSum.eq_def, valResFracSum.eq_def]
    rw [hf_eq]
  unfold CharonStateInterpBodyPending
  iintro ⟨%hwf0, %hcoh0, %hinj0, %⟨hwire0, hpin0, huns0, hsb0, hret0, hls0, has0, hbf0, hff0, hext0⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have huniq_base : Ω₁.UniqueLoanDefs :=
    ers_refmisc_uniqueLoanDefs_of_pushPendingAnon_plain hwf0.partialWF.uniqueLoanDefs (by simp [v_old, SymVal.hasLoans])
  have hfind_01 : ∀ ℓ', findLoanShr? Ω_new ℓ' = findLoanShr? Ω_old ℓ' := fun ℓ' => by
    rw [show Ω_new = pushPendingAnon Ω₁ v_new from rfl,
        show Ω_old = pushPendingAnon Ω₁ v_old from rfl,
        ers_refmisc_findLoanShr?_pushPendingAnon_eq huniq_base (by simp [v_new, SymVal.hasLoans]) ℓ',
        ers_refmisc_findLoanShr?_pushPendingAnon_eq huniq_base (by simp [v_old, SymVal.hasLoans]) ℓ']
  have hfind_old : findLoanShr? Ω_old ℓ = some t_loan :=
    (ers_refmisc_findLoanShr?_pushPendingAnon_eq huniq_base (by simp [v_old, SymVal.hasLoans]) ℓ).trans hfind
  have hst_none : Ω₁.getStaticLoan? ℓ = none :=
    ers_refmisc_staticLoan_none_of_hole_loanShr huniq_base ht hread
  have hread_shr_new_to_old : ∀ (h : SymHole) ℓ_r w,
      h.read? Ω_new = some (.loanShr ℓ_r w) → h.read? Ω_old = some (.loanShr ℓ_r w) := by
    intro h ℓ_r w hr
    cases h with
    | localHole x C => simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr
    | anonHole u' C =>
      by_cases hu : u' = u
      · subst hu; simp [SymHole.read?, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr
        exfalso; cases C <;> simp [SymValCtx.plug] at hr
      · simpa [SymHole.read?, Ω_old, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu] using hr
  have hread_shr_old_to_new : ∀ (h : SymHole) ℓ_r w,
      h.read? Ω_old = some (.loanShr ℓ_r w) → h.read? Ω_new = some (.loanShr ℓ_r w) := by
    intro h ℓ_r w hr
    cases h with
    | localHole x C => simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr
    | anonHole u' C =>
      by_cases hu : u' = u
      · subst hu; simp [SymHole.read?, Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr
        exfalso; cases C <;> simp [SymValCtx.plug] at hr
      · simpa [SymHole.read?, Ω_old, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu] using hr
  have hread_tgt_01 : ∀ (t : SymReadTarget) ℓ' sn, t.isHoleTarget = true →
      t.read? Ω_old = some (.loanShr ℓ' sn) → t.read? Ω_new = some (.loanShr ℓ' sn) := fun t ℓ' sn ht' hr => by
    cases t with
    | symHole sh => exact hread_shr_old_to_new sh ℓ' sn hr
    | absHole _ _ _ => simpa [SymReadTarget.read?, habs_01] using hr
    | staticLoan _ _ _ | global _ _ => cases ht'
  have hev_01 : ∀ {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_old env₁.vals v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_new env₁.vals v τ a := fun hev =>
    (ers_refmisc_evalSymVal_congr_anons_stat (fun _ => True) (fun _ _ => trivial)
      hloc_01 habs_01 hstat_01 (fun ℓ' t ht' hf => by rw [hfind_01 ℓ']; exact hf)
      (fun ℓ' sh sn hr => hread_shr_old_to_new sh ℓ' sn hr)
      (fun _ _ => rfl) (fun _ _ _ => trivial) (fun _ => True) (fun _ h => h)).1 hev
  have hev_gh_01 : ∀ {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_old.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_new.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a := fun hev => by
    have hloc_g : (Ω_new.withGhostStaticLoans wit.extShrLoans).locals =
        (Ω_old.withGhostStaticLoans wit.extShrLoans).locals := by
      simpa [SymState.withGhostStaticLoans] using hloc_01
    have habs_g : (Ω_new.withGhostStaticLoans wit.extShrLoans).abs =
        (Ω_old.withGhostStaticLoans wit.extShrLoans).abs := by
      simpa [SymState.withGhostStaticLoans] using habs_01
    have hstat_g : ∀ ℓ', (Ω_new.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ' =
        (Ω_old.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ' := fun ℓ' => by
      simp [SymState.withGhostStaticLoans, SymState.getStaticLoan?, hstat_01 ℓ']
    have huniq_gh : (Ω₁.withGhostStaticLoans wit.extShrLoans).UniqueLoanDefs := by
      simpa [SymState.withGhostStaticLoans, SymState.allLoanDefs] using huniq_base
    have hfind_gh : ∀ ℓ', findLoanShr? (Ω_new.withGhostStaticLoans wit.extShrLoans) ℓ' =
        findLoanShr? (Ω_old.withGhostStaticLoans wit.extShrLoans) ℓ' := fun ℓ' => by
      have hc0 : Ω_old.withGhostStaticLoans wit.extShrLoans =
          pushPendingAnon (Ω₁.withGhostStaticLoans wit.extShrLoans) v_old := by
        simp [Ω_old, SymState.withGhostStaticLoans, pushPendingAnon, SymState.setAnon, SymState.freshAnon]
      have hc1 : Ω_new.withGhostStaticLoans wit.extShrLoans =
          pushPendingAnon (Ω₁.withGhostStaticLoans wit.extShrLoans) v_new := by
        simp [Ω_new, SymState.withGhostStaticLoans, pushPendingAnon, SymState.setAnon, SymState.freshAnon]
      rw [hc0, hc1, ers_refmisc_findLoanShr?_pushPendingAnon_eq huniq_gh (by simp [v_new, SymVal.hasLoans]) ℓ',
          ers_refmisc_findLoanShr?_pushPendingAnon_eq huniq_gh (by simp [v_old, SymVal.hasLoans]) ℓ']
    exact (ers_refmisc_evalSymVal_congr_anons_stat (fun _ => True) (fun _ _ => trivial)
      hloc_g habs_g hstat_g (fun ℓ' t ht' hf => by rw [hfind_gh ℓ']; exact hf)
      (fun ℓ' sh sn hr => by
        rw [SymState.withGhostStaticLoans_readTarget_read? _ _ rfl (t := .symHole sh)] at hr ⊢
        exact hread_shr_old_to_new sh ℓ' sn hr)
      (fun _ _ => rfl) (fun _ _ _ => trivial) (fun _ => True) (fun _ h => h)).1 hev
  have hsub_symB : ∀ σ_b, Ω_new.containsSymB σ_b → Ω_old.containsSymB σ_b := fun σ_b hc => by
    rcases hc with ⟨x, w, hx, hs⟩ | ⟨u', w, hu', hs⟩ | ⟨A, hA, e, he, hs⟩
    · exact Or.inl ⟨x, w, by rwa [← hloc_01], hs⟩
    · by_cases hu_eq : u' = u
      · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
        cases hs
      · have hbase : Ω₁.getAnon? u' = some w := heq_an_ne u' w hu' hu_eq
        exact Or.inr (Or.inl ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase, hs⟩)
    · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], e, he, hs⟩)
  have hsb_b : ∀ ℓ_r, SymStateContainsBorrowShr Ω_new ℓ_r ↔ SymStateContainsBorrowShr Ω_old ℓ_r := fun ℓ_r => by
    constructor
    · rintro (⟨x, w, hx, hc⟩ | ⟨u', w, hu', hc⟩ | ⟨A, hA, hAc⟩)
      · exact Or.inl ⟨x, w, by rwa [← hloc_01], hc⟩
      · by_cases hu_eq : u' = u
        · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
          simp only [SymVal.containsBorrowShr, beq_iff_eq] at hc; subst hc
          exact Or.inr (Or.inl ⟨u, v_old, by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self], by simp [v_old, SymVal.containsBorrowShr]⟩)
        · have hbase : Ω₁.getAnon? u' = some w := heq_an_ne u' w hu' hu_eq
          exact Or.inr (Or.inl ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase, hc⟩)
      · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], hAc⟩)
    · rintro (⟨x, w, hx, hc⟩ | ⟨u', w, hu', hc⟩ | ⟨A, hA, hAc⟩)
      · exact Or.inl ⟨x, w, by rwa [hloc_01], hc⟩
      · by_cases hu_eq : u' = u
        · subst hu_eq; simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
          simp only [SymVal.containsBorrowShr, beq_iff_eq] at hc; subst hc
          exact Or.inr (Or.inl ⟨u, v_new, by simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self], by simp [v_new, SymVal.containsBorrowShr]⟩)
        · have hbase : Ω₁.getAnon? u' = some w := by
            simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu'
          exact Or.inr (Or.inl ⟨u', w, by simpa [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase, hc⟩)
      · exact Or.inr (Or.inr ⟨A, by rwa [habs_01], hAc⟩)
  have hsh_eq : ∀ ℓ_r ℓ_p,
      RootShrShadowed krate wit.S.ownsSnapFn Ω_new wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms ↔
      RootShrShadowed krate wit.S.ownsSnapFn Ω_old wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms := by
    intro ℓ_r ℓ_p
    constructor <;> rintro ⟨⟨h1, h2, h3, h4⟩, ⟨ha1, ha2⟩⟩
    · refine ⟨⟨fun x w hx => (h1 x w (by rwa [← hloc_01])).imp id (hsb_b ℓ_r).mp,
        fun u' w hu' => ?_,
        fun A hA => (h3 A (by rwa [← habs_01])).imp id (hsb_b ℓ_r).mp,
        h4.imp id (hsb_b ℓ_r).mp⟩,
        ⟨fun ℓ_v hv hl => by rw [← hsum_sym_eq wit ℓ_v]; exact (ha1 ℓ_v hv hl).imp id (hsb_b ℓ_r).mp,
         fun ℓ_v hv hl => by rw [← hres0 wit ℓ_v]; exact ha2 ℓ_v hv hl⟩⟩
      by_cases hu_eq : u' = u
      · subst hu_eq; simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
        exact (h2 u v_new (by simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self])).imp
          (fun hz => by rw [valSymBShrFracSum.eq_def] at hz ⊢; exact hz) (hsb_b ℓ_r).mp
      · have hbase : Ω₁.getAnon? u' = some w := by
          simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu'
        exact (h2 u' w (by simpa [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase)).imp id (hsb_b ℓ_r).mp
    · refine ⟨⟨fun x w hx => (h1 x w (by rwa [hloc_01])).imp id (hsb_b ℓ_r).mpr,
        fun u' w hu' => ?_,
        fun A hA => (h3 A (by rwa [habs_01])).imp id (hsb_b ℓ_r).mpr,
        h4.imp id (hsb_b ℓ_r).mpr⟩,
        ⟨fun ℓ_v hv hl => by rw [hsum_sym_eq wit ℓ_v]; exact (ha1 ℓ_v hv hl).imp id (hsb_b ℓ_r).mpr,
         fun ℓ_v hv hl => by rw [hres0 wit ℓ_v]; exact ha2 ℓ_v hv hl⟩⟩
      by_cases hu_eq : u' = u
      · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
        exact (h2 u v_old (by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self])).imp
          (fun hz => by rw [valSymBShrFracSum.eq_def] at hz ⊢; exact hz) (hsb_b ℓ_r).mpr
      · have hbase : Ω₁.getAnon? u' = some w := heq_an_ne u' w hu' hu_eq
        exact (h2 u' w (by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase)).imp id (hsb_b ℓ_r).mpr
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω_new wit.Γ wit.Γ_symB wit.S wit.L env₁ wit.vals_symB wit.extShrLoans :=
    { staticSigValid := fun gid entry hg => by
        simpa [StaticGlobalSigValid, SymState.getStaticLoan?, hstat_01] using hcoh0.staticSigValid gid entry hg
      staticLoansWf := by simpa [Ω_new, Ω_old, pushPendingAnon] using hcoh0.staticLoansWf
      symCoherent := fun σ τ' hc => by
        refine hcoh0.symCoherent σ τ' ?_
        rcases hc with ⟨x, w, hx, hs⟩ | ⟨u', w, hu', hs⟩
        · exact Or.inl ⟨x, w, by rwa [← hloc_01], hs⟩
        · by_cases hu_eq : u' = u
          · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'; cases hs
          · exact Or.inr ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hs⟩
      symBCoherent := fun σ τ' hc => by
        have hc0 : SymStateContainsEnvSymBTy Ω_old σ τ' := by
          rcases hc with ⟨x, w, hx, hs⟩ | ⟨u', w, hu', hs⟩
          · exact Or.inl ⟨x, w, by rwa [← hloc_01], hs⟩
          · by_cases hu_eq : u' = u
            · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'; cases hs
            · exact Or.inr ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hs⟩
        rcases hcoh0.symBCoherent σ τ' hc0 with
          ⟨e, a_l1, heq, hg, heqo, hval, hev⟩ | ⟨el, len', e, a_sl, a_arr, heq, rfl, heqo, hg, hsl, harr, hlen', hca, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, hg, heqo, hval, hev_gh_01 hev⟩
        · exact Or.inr ⟨el, len', e, a_sl, a_arr, heq, rfl, heqo, hg, hsl, harr, hlen', hca, hev_gh_01 hev⟩
      symBPlainSymCoherent := fun σ_b e σ τ₀ hcB hg hcs =>
        hcoh0.symBPlainSymCoherent σ_b e σ τ₀ (hsub_symB σ_b hcB) hg hcs
      symBInnerCoherent := fun σ_b e hcB hg =>
        SymBInnerCoherent_congr (fun _ => True) (fun _ _ _ _ hev => hev_gh_01 hev) e.inner e.valSym e.origTy
          (fun _ _ => trivial) (hcoh0.symBInnerCoherent σ_b e (hsub_symB σ_b hcB) hg)
      pinCoherent := fun ℓ_root snap H a_hi w u' ⟨h, hr⟩ hpin => by
        obtain ⟨τ_s, hres, a_l1, hbr, hev⟩ :=
          hcoh0.pinCoherent ℓ_root snap H a_hi w u' ⟨h, hread_shr_new_to_old h ℓ_root snap hr⟩ hpin
        exact ⟨τ_s, hres, a_l1, hbr, hev_01 hev⟩
      sglobCoherent := hcoh0.sglobCoherent
      shrLoanSnapEval := fun ℓ' ty_b τ hc heq_er hcar => by
        have hsplit : (ℓ' = ℓ ∧ ty_b = .slice elemTy) ∨
            ((∃ x v, Ω_old.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
             (∃ u' v, Ω_old.getAnon? u' = some v ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
             (∃ A ∈ Ω_old.abs, (.borrowShr ℓ' ty_b ∈ A.entries) ∨
               (∃ ℓ₀ v, .loanShr ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
               (∃ ℓ₀ v, .borrowMut ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ' ty_b v))) := by
          rcases hc with ⟨x, w, hx, hb⟩ | ⟨u', w, hu', hb⟩ | ⟨A, hA, hAc⟩
          · exact Or.inr (Or.inl ⟨x, w, by rwa [← hloc_01], hb⟩)
          · by_cases hu_eq : u' = u
            · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
              cases hb; exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr (Or.inl ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hb⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨A, by rwa [← habs_01], hAc⟩))
        rcases hsplit with ⟨rfl, rfl⟩ | hc0
        · obtain ⟨elemTy₂, rfl, helem_er⟩ := ers_refmisc_eqUpToErasedRegions_slice_right heq_er
          have hocc_old : (∃ x v, Ω_old.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ (.array elemTy len) v) ∨
              (∃ u' v, Ω_old.getAnon? u' = some v ∧ symValContainsBorrowShrTy ℓ (.array elemTy len) v) ∨
              (∃ A ∈ Ω_old.abs, (.borrowShr ℓ (.array elemTy len) ∈ A.entries) ∨
                (∃ ℓ₀ v, .loanShr ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ (.array elemTy len) v) ∨
                (∃ ℓ₀ v, .borrowMut ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ (.array elemTy len) v)) :=
            Or.inr (Or.inl ⟨u, v_old, by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self], .borrowShr⟩)
          rcases hcoh0.shrLoanSnapEval ℓ (.array elemTy len) (.array elemTy len) hocc_old
              (by simp [SymTy.eqUpToErasedRegions]) rfl with
            ⟨t_l0, snap0, hf0, ht0, hr0, a_arr, hev_arr⟩ | ⟨gid, entry, hsg, rfl, _⟩ | ⟨ty_s, a_st, hst, _⟩
          · rw [hfind_old] at hf0; injection hf0 with hteq; subst hteq
            have hr0_1 : t_loan.read? Ω₁ = some (.loanShr ℓ snap0) := by
              cases t_loan with
              | symHole sh =>
                cases sh with
                | localHole x C => simpa [SymHole.read?, SymState.getLocal?, Ω_old, pushPendingAnon] using hr0
                | anonHole u' C =>
                  by_cases hu_eq : u' = u
                  · subst hu_eq; simp [SymHole.read?, Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr0
                    exfalso; cases C <;> simp [SymValCtx.plug] at hr0
                  · simpa [SymHole.read?, Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hr0
              | absHole _ _ _ => simpa [SymReadTarget.read?, Ω_old, pushPendingAnon] using hr0
              | staticLoan _ _ _ | global _ _ => cases ht
            rw [hread] at hr0_1; injection hr0_1 with hlsn; injection hlsn with hsn; subst hsn
            obtain ⟨a_sl, hev_sl⟩ := hpinWf.evalSymVal_array_to_slice helem_er hev_arr
            exact Or.inl ⟨t_loan, .array snap_et es, (hfind_01 ℓ).symm ▸ hfind_old, ht,
              hread_tgt_01 t_loan ℓ (.array snap_et es) ht (by rw [hfind_old] at hf0; exact hr0_1 ▸ hr0),
              a_sl, hev_01 hev_sl⟩
          · have hst := (hcoh0.staticSigValid gid entry hsg).1
            simp only [Ω_old, pushPendingAnon, SymState.getStaticLoan?, SymState.setAnon_staticLoans] at hst
            rw [hst_none] at hst; cases hst
          · simp only [Ω_old, pushPendingAnon, SymState.getStaticLoan?, SymState.setAnon_staticLoans] at hst
            rw [hst_none] at hst; cases hst
        · rcases hcoh0.shrLoanSnapEval ℓ' ty_b τ hc0 heq_er hcar with ⟨t_l, sn, hf, ht', hr, a_sn, hev⟩ | h2 | h3
          · exact Or.inl ⟨t_l, sn, (hfind_01 ℓ').symm ▸ hf, ht', hread_tgt_01 t_l ℓ' sn ht' hr, a_sn, hev_01 hev⟩
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨h3.choose, h3.choose_spec.choose, hstat_01 ℓ' ▸ h3.choose_spec.choose_spec.1, h3.choose_spec.choose_spec.2⟩)
      resLoanSnapEval := fun ℓ' ty_b τ hc heq_er hcar => by
        have hc0 : (∃ x v, Ω_old.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ' ty_b v) ∨
            (∃ u' v, Ω_old.getAnon? u' = some v ∧ symValContainsBorrowResTy ℓ' ty_b v) := by
          rcases hc with ⟨x, w, hx, hb⟩ | ⟨u', w, hu', hb⟩
          · exact Or.inl ⟨x, w, by rwa [← hloc_01], hb⟩
          · by_cases hu_eq : u' = u
            · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'; cases hb
            · exact Or.inr ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hb⟩
        obtain ⟨t_l, sn, hf, ht', hr, a_sn, hev⟩ := hcoh0.resLoanSnapEval ℓ' ty_b τ hc0 heq_er hcar
        exact ⟨t_l, sn, (hfind_01 ℓ').symm ▸ hf, ht', hread_tgt_01 t_l ℓ' sn ht' hr, a_sn, hev_01 hev⟩ }
  have hext' : extHook Ω_new wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired :=
    hstab Ω_old Ω_new wit.L wit.L wit.S wit.S wit.slotRes wit.slotRes wit.U wit.U
      wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
      habs_01 (fun ℓ' ty hst => ⟨hstat_01 ℓ' ▸ hst, rfl⟩)
      (fun _ _ => rfl) (fun _ _ h => h) (fun _ _ => rfl) rfl hext0
  have hmap_led : ∀ e ∈ wit.ledger.entries,
      LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω_new
        wit.F_loc wit.F_anon wit.F_abs wit.complSyms := fun e he =>
    { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
      place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
      F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
      hosted := (hhost_eq e.ℓ_root).mpr e.hosted
      hL := e.hL, hS := e.hS
      hsum := by rw [hsum_phys_eq wit e.ℓ_phys]; exact e.hsum
      hshadow := (hsh_eq e.ℓ_root e.ℓ_phys).mpr e.hshadow
      unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac }
  obtain ⟨led', hled_i, hsnap_eq, hled_src⟩ := os_localLedger_transport_full wit.ledger hmap_led
    (fun _ _ => rfl) (fun _ _ => rfl) (fun ℓ' h => (hhost_eq ℓ').mp h) (fun _ _ => rfl)
  obtain ⟨absLed', habs_i, habs_src⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω_new)
    (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs)
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms)
    (cancelledSym₂ := wit.callShrBag.cancelledFracSym)
    (fun ℓ_r ⟨A, hA, sn, hs⟩ => ⟨A, by rwa [← habs_01], sn, hs⟩)
    (fun e _ => e.hL) (fun e _ => e.hS)
    (fun e _ _ => let ⟨A₀, hA₀, hid₀, sn₀, hs₀⟩ := e.hosted; ⟨A₀, by rwa [← habs_01], hid₀, sn₀, hs₀⟩)
    (fun e _ A hA hid hcan q hq => e.hq_tot A (by rwa [← habs_01]) hid hcan q hq)
    (fun e _ => congrArg (· + _) (hsum_sym_eq wit e.ℓ_root))
  have hstat_view : Ω_new.crateStaticView sc.sglobSig = Ω_old.crateStaticView sc.sglobSig := by
    simp only [SymState.crateStaticView, SymState.getStaticLoan?, Ω_new, Ω_old, pushPendingAnon]
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω_new.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => by simpa [hstat_view] using wit.statRes.inView x hx
      covers := fun ℓ' τ hst => wit.statRes.covers ℓ' τ (by simpa [hstat_view] using hst) }
  obtain ⟨dynStatRes', hdync⟩ := wit.dynStatRes.transport_congr
    (S₂ := wit.S) (L₂ := wit.L) (vals₂ := env₁.vals) (Ω₂ := Ω_new)
    (fun ℓ' symTy hst _ => by rwa [← hstat_01 ℓ'])
    (fun _ _ _ => rfl) (fun _ d _ => d.hpin) (fun _ d _ => d.hstat)
  have hinj' : ExtRootLoanMapInj sc.ext Ω_new sc.sglob wit.L :=
    hinj0.mono
      (fun ℓ' _ _ hst => by rwa [← hstat_01 ℓ'])
      (fun ℓ' hr => by
        rcases hr with h1 | ⟨eg, heg, rfl, hst⟩ | h3 | h4
        · exact Or.inl ((hhost_eq ℓ').mp h1)
        · exact Or.inr (Or.inl ⟨eg, heg, rfl, by rwa [← hstat_01 _]⟩)
        · exact Or.inr (Or.inr (Or.inl ((hmut_eq ℓ').mp h3)))
        · rcases h4 with ⟨hext, hx, w, hxw, hb⟩ | ⟨hext, hu', w, huw, hb⟩ | ⟨hext, A, hA, e, he, hb⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, hx, w, by rwa [← hloc_01], hb⟩)))
          · by_cases hu_eq : hu' = u
            · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at huw; subst huw
              cases hb
            · have hbase : Ω₁.getAnon? hu' = some w := heq_an_ne hu' w huw hu_eq
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, hu', w, by
                simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase, hb⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hext, A, by rwa [← habs_01], e, he, hb⟩)))))
      (fun ℓ' hns => by
        rcases hns with h1 | h3 | h4
        · exact Or.inl ((hhost_eq ℓ').mp h1)
        · exact Or.inr (Or.inl ((hmut_eq ℓ').mp h3))
        · rcases h4 with ⟨hext, hx, w, hxw, hb⟩ | ⟨hext, hu', w, huw, hb⟩ | ⟨hext, A, hA, e, he, hb⟩
          · exact Or.inr (Or.inr (Or.inl ⟨hext, hx, w, by rwa [← hloc_01], hb⟩))
          · by_cases hu_eq : hu' = u
            · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at huw; subst huw
              cases hb
            · have hbase : Ω₁.getAnon? hu' = some w := heq_an_ne hu' w huw hu_eq
              exact Or.inr (Or.inr (Or.inl ⟨hext, hu', w, by
                simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase, hb⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hext, A, by rwa [← habs_01], e, he, hb⟩))))
      (fun ℓ' h => (hhost_eq ℓ').mp h)
      (fun ℓ' ⟨A, hA, sn, hsn⟩ => ⟨A, by rwa [← habs_01], sn, hsn⟩)
  have hwire' : CharonWireCoherent Ω_new env₁.innerOrigin wit.ectx :=
    CharonWireCoherent_of_abs_eq habs_01 hwire0
  have hpin_all' : AllShrRefLoansPinned Ω_new wit.Γ_symB wit.S wit.L (led'.entries.map (·.snap)) wit.complSyms := by
    refine ⟨fun x v hx ℓ' hc => hpin0.1 x v (by rwa [← hloc_01]) ℓ' hc,
      fun u' v hu' ℓ' hc => ?_,
      fun A hA => hpin0.2.2.1 A (by rwa [← habs_01]),
      fun σ e hc => hpin0.2.2.2.1 σ e (hc.imp hsub_symB id),
      hsnap_eq ▸ hpin0.2.2.2.2⟩
    by_cases hu_eq : u' = u
    · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
      exact hpin0.2.1 u v_old (by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self]) ℓ'
        (hc.imp (fun h => by cases h) (fun h => by simpa [SymVal.containsBorrowShrRes, v_new, v_old] using h))
    · have hbase : Ω₁.getAnon? u' = some v := heq_an_ne u' v hu' hu_eq
      exact hpin0.2.1 u' v (by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase) ℓ' hc
  have hloans_sub : ∀ ℓ', ℓ' ∈ Ω_new.allLoans → ℓ' ∈ Ω_old.allLoans := fun ℓ' hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with ⟨x, w, hx, hl⟩ | ⟨u', w, hu', hl⟩ | ⟨A, hA, hl⟩
    · exact Or.inl ⟨x, w, by rwa [← hloc_01], hl⟩
    · by_cases hu_eq : u' = u
      · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'; cases hl
      · exact Or.inr (Or.inl ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hl⟩)
    · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], hl⟩)
  have hmut_rev : ∀ ℓ' e len', Ω_new.hasLoanMutAt ℓ' e len' = true → Ω_old.hasLoanMutAt ℓ' e len' = true := by
    intro ℓ' e len' hm
    obtain ⟨h_l, hr_l⟩ := hasLoanMutAt_implies_read? hm
    cases h_l with
    | localHole x C =>
      exact read?_loanMut_implies_hasLoanMutAt (t := .symHole (.localHole x C))
        (by simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr_l)
    | anonHole u' C =>
      by_cases hu_eq : u' = u
      · subst hu_eq; simp only [SymHole.read?, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr_l
        have hcon := (SymValCtx.extract?_eq_some_iff C v_new (.loanMut ℓ' (.array e len'))).mp hr_l ▸
          SymVal.containsLoanMut_plug_self C (.loanMut ℓ' (.array e len'))
        cases hcon
      · exact read?_loanMut_implies_hasLoanMutAt (t := .symHole (.anonHole u' C))
          (by simpa [SymHole.read?, Ω_old, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hr_l)
  have huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω_new :=
    ⟨fun ℓ' e₁ e₂ len' ⟨h1, ℓ_a, e_a, l_a, h2, h3⟩ =>
        huns0.1 ℓ' e₁ e₂ len' ⟨hloans_sub ℓ' h1, ℓ_a, e_a, l_a, hmut_rev ℓ_a e_a l_a h2, h3⟩,
     fun ℓ_a e_a l_a h1 hU A hA =>
        huns0.2.1 ℓ_a e_a l_a (hmut_rev ℓ_a e_a l_a h1) hU A (by rwa [← habs_01]),
     fun ℓ' e_a l_a n h1 => huns0.2.2.1 ℓ' e_a l_a n (hmut_rev ℓ' e_a l_a h1),
     fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ h1 h2 => huns0.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ (hmut_rev ℓ₁ e₁ l₁ h1) (hmut_rev ℓ₂ e₂ l₂ h2)⟩
  have hsyms_sub : ∀ s, s ∈ Ω_new.allSyms → s ∈ Ω_old.allSyms := fun s hs => by
    rw [mem_allSyms_iff_containsSym] at hs ⊢
    rcases hs with ⟨x, w, hx, hcs⟩ | ⟨u', w, hu', hcs⟩ | ⟨A, hA, hcs⟩
    · exact Or.inl ⟨x, w, by rwa [← hloc_01], hcs⟩
    · by_cases hu_eq : u' = u
      · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'; cases hcs
      · exact Or.inr (Or.inl ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hcs⟩)
    · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], hcs⟩)
  have hsb' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω_new wit.Γ wit.Γ_symB wit.vals_symB env₁ :=
    ⟨fun s hs τ => hsb0.1 s (hsyms_sub s hs) τ,
     fun ℓ' ty hst => hsb0.2.1 ℓ' ty (by rwa [← hstat_01 ℓ']),
     fun σ e hc hg => hsb0.2.2 σ e (hsub_symB σ hc) hg⟩
  have hqret' : ∀ e ∈ led'.entries, e.q_ret.isSome = true := fun e he => by
    obtain ⟨e₀, he₀, rfl⟩ := hled_src e he; exact hret0 e₀ he₀
  have hlocSide' : wit.localShrSide.Covers led' (some wit.callShrBag.addrPins) :=
    hls0.transport_ledger fun e he => by
      obtain ⟨e₀, he₀, rfl⟩ := hled_src e he
      exact ⟨e₀, he₀, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have habsSide' : wit.absShrSide.Covers (absLed'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) :=
    AbsShrSidecar.Covers.of_addrPins (fun p hp => by
      simp only [List.mem_map] at hp; rcases hp with ⟨e', he', rfl⟩
      obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_src e' he'
      obtain ⟨s, hs, s1, s2, s3, s4⟩ := has0.lookup (List.mem_map_of_mem he)
      exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩) has0.2
  have hff' : CallShrWandsBag.fAbsFreeCoherent Ω_new wit.F_abs wit.F_abs_free wit.callShrBag := by
    simpa [CallShrWandsBag.fAbsFreeCoherent, habs_01] using hff0
  have han_base : ∀ w, (Ω₁.getAnon? w).isSome →
      anonTy'? w = wit.anonTy? w ∧ anonApp'? w = wit.anonApp? w ∧ llbcAnon' w = wit.llbcAnon w := fun w hw => by
    obtain ⟨v_w, hv_w⟩ := Option.isSome_iff_exists.mp hw
    have hne := hne_u w v_w hv_w
    exact ⟨by simp [anonTy'?, hne], by simp [anonApp'?, hne], hll_eq w hne⟩
  have halive_p : Ω_new.boxDerefPtrsAlive := hwf_next.partialWF.boxDerefPtrsAlive
  have hbdp_p : BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc llbcAnon' Ω_new := by
    refine BoxDerefPtrCoherence_of_preserve sc.env sc.localPty? halive_p ?_ ?_ $$ Hbdp
    · intro bp hmem
      rcases mem_allBoxDerefPtrPlaces_iff.mp hmem with ⟨x, w, hx, hbp⟩ | ⟨u', w, hu', hbp⟩
      · exact mem_allBoxDerefPtrPlaces_iff.mpr (Or.inl ⟨x, w, by rwa [← hloc_01], hbp⟩)
      · by_cases hu_eq : u' = u
        · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
          simp [boxDerefPtrPlacesInVal] at hbp
        · exact mem_allBoxDerefPtrPlaces_iff.mpr (Or.inr ⟨u', w, by
            simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hbp⟩)
    · intro bp hb inner p_heap inner_v _ hres0 hr0 hll0 hraw0
      have hres_p : ResolvePlace Ω_new bp hb := ers_refmisc_resolvePlace_congr_locals hloc_01.symm hres0
      rcases ers_refmisc_resolvePlace_localHole hres0 with ⟨x_b, C_b, rfl⟩
      have hr_p : (SymHole.localHole x_b C_b).read? Ω_new = some (.box inner) := by
        simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr0
      have hraw_p : ∀ h_src it, h_src.read? Ω_new = some (.boxDerefPtr bp it) →
          holeLLBCVal? wit.llbcLoc llbcAnon' h_src = some (.rawPtr p_heap.ptr) := by
        intro h_src it hr_s
        cases h_src with
        | localHole x C => exact hraw0 (.localHole x C) it (by simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr_s)
        | anonHole u' C =>
          by_cases hu_eq : u' = u
          · subst hu_eq; simp [SymHole.read?, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr_s
            exfalso; cases C <;> simp [SymValCtx.plug] at hr_s
          · have hr0_s : (SymHole.anonHole u' C).read? Ω_old = some (.boxDerefPtr bp it) := by
              simpa [SymHole.read?, Ω_old, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hr_s
            have h0 := hraw0 (.anonHole u' C) it hr0_s
            simpa [holeLLBCVal?, hll_eq u' hu_eq] using h0
      exact ⟨inner, inner_v, hres_p, hr_p, hll0, hraw_p,
        (fun _ _ _ => FramePreservesLocal_refl _ _), fun _ _ hhb => by cases hhb⟩
  let wit' : CharonStateWit sc γt Ω_new env₁ :=
    { L := wit.L, Γ := wit.Γ, Γ_symB := wit.Γ_symB, vals_symB := wit.vals_symB, S := wit.S
      anonTy? := anonTy'?, anonApp? := anonApp'?, F_loc := wit.F_loc, F_anon := wit.F_anon
      F_abs := wit.F_abs, complSyms := wit.complSyms, llbcLoc := wit.llbcLoc, llbcAnon := llbcAnon'
      slotRes := wit.slotRes, U := wit.U, ectx := wit.ectx, edges := wit.edges
      shrReqs := wit.shrReqs, shrReqsNil := wit.shrReqsNil, loanTy? := wit.loanTy?
      ledger := led', callShrBag := wit.callShrBag, callShrBagRetPinned := wit.callShrBagRetPinned
      callShrBagParkedPinned := wit.callShrBagParkedPinned, callShrSubpinsPinned := wit.callShrSubpinsPinned
      absLedger := absLed', statRes := statRes', dynStatRes := dynStatRes'
      extShrRetired := wit.extShrRetired, localShrSide := wit.localShrSide, absShrSide := wit.absShrSide
      placePin := wit.placePin, slotResWit := wit.slotResWit
      Γ_symB_free := wit.Γ_symB_free, F_abs_free := wit.F_abs_free
      extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub }
  iexists wit'
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, by simp [wit', anonTy'?], by simp [wit', anonApp'?], rfl, rfl⟩
  unfold CharonStateInterpBodyPending
  isplitr; · ipureintro; exact hwf_next
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj'
  isplitr
  · ipureintro; exact ⟨hwire', hpin_all', huns', hsb', hqret', hlocSide', habsSide', hbf0, hff', hext'⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]
  · change OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
        sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω_old ⊢@{IProp GF} _
    iexact Hloc
  isplitl [Han]
  · ihave Han1 := (by
      unfold OwnAnonSlots
      refine BigSepL.bigSepL_mono (fun _ ⟨w, v⟩ hm => ?_)
      have hw := (Ω₁.getAnon?_eq_some_iff_mem_toList w v).mpr (List.mem_of_getElem? hm)
      rw [OwnAnonSlot_congr_llbc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon
        (llbcAnon₂ := llbcAnon') (fun w' h => by subst h; exact (han_base w (by simp [hw])).2.2.symm) w v]
      exact .rfl) $$ Han
    iapply (OwnAnonSlots_congr_ctx sc.env γt llbcAnon' Ω₁
      (fun w hw => (han_base w hw).1.symm)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1
    iexact Han1
  isplitl [Hpoly]
  · iapply (OwnAnonPolyVals_congr_ctx sc.env γt Ω₁
      (fun w _ hw => (han_base w (by simp [hw])).1.symm)
      (fun w _ hw => (han_base w (by simp [hw])).2.1.symm)
      (fun w _ hw => (han_base w (by simp [hw])).2.2.symm)).1
    iexact Hpoly
  isplitl [HanonMut]
  · iapply (AnonMutPayloads_congr_ctx sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₁ env₁ wit.anonApp? wit.llbcAnon
      (fun w _ hw => (han_base w (by simp [hw])).1.symm)
      (fun w _ hw => (han_base w (by simp [hw])).2.1.symm)
      (fun w _ hw => (han_base w (by simp [hw])).2.2.symm)).1
    iexact HanonMut
  isplitr; · iexact hbdp_p
  isplitl [Hdag]
  · irevert Hdag; unfold InterpAbsDag; rw [← habs_01]; iintro H'; iexact H'
  isplitl [HshrDag]
  · irevert HshrDag; unfold InterpAbsShrDagEager; rw [← habs_01]; iintro H'; iexact H'
  isplitl [Hbag]; · unfold CallShrWandsBag.inv; dsimp only [wit']; iexact Hbag
  isplitl [Hled]; · iapply hled_i; iexact Hled
  isplitl [HabsLed]; · iapply habs_i; iexact HabsLed
  isplitl [Hstat]; · iexact Hstat
  isplitl [Hdyn]; · iapply hdync; iexact Hdyn
  iframe Hcomp Hlb Hret

theorem ers_inst_swap_pending_body_borrowRes_slice
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    {hwf : CharonFunStaticWf sc ctx} {hbase : CharonEvalStaticWf sc ctx}
    (hpinWf : CharonPlaceStepPinFocusWf sc ctx hwf hbase)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω₁ : SymState} {env₁ : SymExecEnv sc.ctx}
    {ℓ ℓ_w : LLBC.Loan} {elemTy : SymTy} {len : Nat}
    (wit : CharonStateWit sc γt (pushPendingAnons Ω₁ [.borrowRes ℓ (.array elemTy len)]) env₁)
    (extHook : CharonExtPinHook T GF sc)
    (hstab : CharonExtPinExprStable sc extHook)
    (hwf_next : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnons Ω₁ [.borrowRes ℓ (.slice elemTy)]))
    {t_loan : SymReadTarget} {snap_et : SymTy} {es : List SymVal}
    (hfind : findLoanShr? Ω₁ ℓ = some t_loan)
    (ht : t_loan.isHoleTarget = true)
    (hread : t_loan.read? Ω₁ = some (.loanShr ℓ (.array snap_et es)))
    (_hlen : es.length = len)
    {llbcAnon' : LLBC.Unnamed → LLBCVal}
    (τ_new' : SymTy) (t_new' : TyApp)
    (hll_eq : ∀ w, w ≠ Ω₁.freshAnon → llbcAnon' w = wit.llbcAnon w)
    (_hll_u : llbcAnon' Ω₁.freshAnon = .borrowRes ℓ_w) :
    CharonStateInterpBodyPending sc γt γf fr Ω₁ [.borrowRes ℓ (.array elemTy len)] env₁ wit extHook ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt (pushPendingAnons Ω₁ [.borrowRes ℓ (.slice elemTy)]) env₁,
        ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.S = wit.S ∧
          wit'.anonTy? Ω₁.freshAnon = some τ_new' ∧ wit'.anonApp? Ω₁.freshAnon = some t_new' ∧
          wit'.F_anon = wit.F_anon ∧ wit'.llbcAnon = llbcAnon'⌝ ∗
        CharonStateInterpBodyPending sc γt γf fr Ω₁ [.borrowRes ℓ (.slice elemTy)] env₁ wit' extHook := by
  let v_old := SymVal.borrowRes ℓ (.array elemTy len)
  let v_new := SymVal.borrowRes ℓ (.slice elemTy)
  let Ω_old := pushPendingAnon Ω₁ v_old
  let Ω_new := pushPendingAnon Ω₁ v_new
  let u := Ω₁.freshAnon
  let anonTy'? := fun w => if w = u then some τ_new' else wit.anonTy? w
  let anonApp'? := fun w => if w = u then some t_new' else wit.anonApp? w
  have hfr : Ω₁.AnonFresh u := Ω₁.freshAnon_isFresh
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfr
  have hperm_old : Ω_old.anons.toList.Perm ((u, v_old) :: Ω₁.anons.toList) :=
    osf_extTreeMap_insert_none_perm Ω₁.anons v_old hfr
  have hperm_new : Ω_new.anons.toList.Perm ((u, v_new) :: Ω₁.anons.toList) :=
    osf_extTreeMap_insert_none_perm Ω₁.anons v_new hfr
  have hne_u : ∀ u' w, Ω₁.getAnon? u' = some w → u' ≠ u := fun u' w hu' heq => by
    subst heq; rw [hfr] at hu'; cases hu'
  have heq_an_ne : ∀ u' w, Ω_new.getAnon? u' = some w → u' ≠ u → Ω₁.getAnon? u' = some w := fun u' w hu' hne => by
    simpa [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hne] using hu'
  have hloc_01 : Ω_new.locals = Ω_old.locals := by simp [Ω_new, Ω_old, pushPendingAnon]
  have habs_01 : Ω_new.abs = Ω_old.abs := by simp [Ω_new, Ω_old, pushPendingAnon]
  have hstat_01 : ∀ ℓ', Ω_new.getStaticLoan? ℓ' = Ω_old.getStaticLoan? ℓ' := fun ℓ' => by
    simp [Ω_new, Ω_old, pushPendingAnon, SymState.getStaticLoan?]
  have hhost_eq : ∀ ℓ', SymHoleHostedLoanShr Ω_new ℓ' ↔ SymHoleHostedLoanShr Ω_old ℓ' := by
    intro ℓ'; constructor <;> rintro ⟨h, hr⟩ <;> cases h with
    | localHole x C => exact ⟨.localHole x C, by simpa [Ω_old, Ω_new, pushPendingAnon, SymHole.read?] using hr⟩
    | anonHole u' C =>
      by_cases huu : u' = u
      · subst huu; simp [Ω_new, Ω_old, pushPendingAnon, SymHole.read?, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr
        exfalso; cases C <;> simp [SymValCtx.plug] at hr
      · exact ⟨.anonHole u' C, by simpa [Ω_old, Ω_new, pushPendingAnon, SymHole.read?, SymState.getAnon?_setAnon_ne _ _ _ huu] using hr⟩
  have hmut_eq : ∀ ℓ', SymHoleHostedLoanMut Ω_new ℓ' ↔ SymHoleHostedLoanMut Ω_old ℓ' := by
    intro ℓ'; constructor <;> rintro ⟨h, t_m, hr⟩ <;> cases h with
    | localHole x C => exact ⟨.localHole x C, t_m, by simpa [Ω_old, Ω_new, pushPendingAnon, SymHole.read?] using hr⟩
    | anonHole u' C =>
      by_cases huu : u' = u
      · subst huu; simp [Ω_new, Ω_old, pushPendingAnon, SymHole.read?, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr
        exfalso; cases C <;> simp [SymValCtx.plug] at hr
      · exact ⟨.anonHole u' C, t_m, by simpa [Ω_old, Ω_new, pushPendingAnon, SymHole.read?, SymState.getAnon?_setAnon_ne _ _ _ huu] using hr⟩
  have hsum_phys_eq : ∀ (wit0 : CharonStateWit sc γt Ω_old env₁) ℓ_p,
      stateShrFracSumPhys wit0.S.ownsSnapFn krate Ω_new wit0.Γ_symB wit0.L wit0.F_loc wit0.F_anon wit0.F_abs ℓ_p wit0.complSyms =
      stateShrFracSumPhys wit0.S.ownsSnapFn krate Ω_old wit0.Γ_symB wit0.L wit0.F_loc wit0.F_anon wit0.F_abs ℓ_p wit0.complSyms := by
    intro wit0 ℓ_p
    have hp0 := (hperm_old.map fun (w, v) =>
        valShrFracSum wit0.S.ownsSnapFn wit0.L (wit0.F_anon w) ℓ_p v +
          valSymBShrFracSum wit0.S.ownsSnapFn wit0.Γ_symB wit0.L ℓ_p v).sum_eq
    have hp1 := (hperm_new.map fun (w, v) =>
        valShrFracSum wit0.S.ownsSnapFn wit0.L (wit0.F_anon w) ℓ_p v +
          valSymBShrFracSum wit0.S.ownsSnapFn wit0.Γ_symB wit0.L ℓ_p v).sum_eq
    unfold stateShrFracSumPhys
    rw [hloc_01, habs_01, hp0, hp1]
    simp only [List.map_cons, List.sum_cons, v_new, v_old]
    have hf_eq : valShrFracSum wit0.S.ownsSnapFn wit0.L (wit0.F_anon u) ℓ_p (.borrowRes ℓ (.slice elemTy)) =
        valShrFracSum wit0.S.ownsSnapFn wit0.L (wit0.F_anon u) ℓ_p (.borrowRes ℓ (.array elemTy len)) := by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    have hsb_eq : valSymBShrFracSum wit0.S.ownsSnapFn wit0.Γ_symB wit0.L ℓ_p (.borrowRes ℓ (.slice elemTy)) =
        valSymBShrFracSum wit0.S.ownsSnapFn wit0.Γ_symB wit0.L ℓ_p (.borrowRes ℓ (.array elemTy len)) := by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    rw [hf_eq, hsb_eq]
  have hsum_sym_eq : ∀ (wit0 : CharonStateWit sc γt Ω_old env₁) ℓ_r,
      stateShrFracSumSym (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) krate Ω_new wit0.Γ_symB wit0.F_loc wit0.F_anon wit0.F_abs ℓ_r wit0.complSyms =
      stateShrFracSumSym (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) krate Ω_old wit0.Γ_symB wit0.F_loc wit0.F_anon wit0.F_abs ℓ_r wit0.complSyms := by
    intro wit0 ℓ_r
    have hp0 := (hperm_old.map fun (w, v) =>
        valShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon w) ℓ_r v +
          valSymBShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) wit0.Γ_symB id ℓ_r v).sum_eq
    have hp1 := (hperm_new.map fun (w, v) =>
        valShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon w) ℓ_r v +
          valSymBShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) wit0.Γ_symB id ℓ_r v).sum_eq
    unfold stateShrFracSumSym stateShrFracSumPhys
    rw [hloc_01, habs_01, hp0, hp1]
    simp only [List.map_cons, List.sum_cons, v_new, v_old]
    have hf_eq : valShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon u) ℓ_r (.borrowRes ℓ (.slice elemTy)) =
        valShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon u) ℓ_r (.borrowRes ℓ (.array elemTy len)) := by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    have hsb_eq : valSymBShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) wit0.Γ_symB id ℓ_r (.borrowRes ℓ (.slice elemTy)) =
        valSymBShrFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) wit0.Γ_symB id ℓ_r (.borrowRes ℓ (.array elemTy len)) := by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    rw [hf_eq, hsb_eq]
  have hres0 : ∀ (wit0 : CharonStateWit sc γt Ω_old env₁) ℓ_v,
      stateResOnlyFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) Ω_new id wit0.F_loc wit0.F_anon wit0.F_abs ℓ_v =
      stateResOnlyFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) Ω_old id wit0.F_loc wit0.F_anon wit0.F_abs ℓ_v := by
    intro wit0 ℓ_v
    have hp0 := (hperm_old.map fun (w, v) =>
        valResFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon w) ℓ_v v).sum_eq
    have hp1 := (hperm_new.map fun (w, v) =>
        valResFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon w) ℓ_v v).sum_eq
    unfold stateResOnlyFracSum
    rw [hloc_01, habs_01, hp0, hp1]
    simp only [List.map_cons, List.sum_cons, v_new, v_old]
    have hf_eq : valResFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon u) ℓ_v (.borrowRes ℓ (.slice elemTy)) =
        valResFracSum (fun ℓ => wit0.S.ownsSnapFn (wit0.L ℓ)) id (wit0.F_anon u) ℓ_v (.borrowRes ℓ (.array elemTy len)) := by
      rw [valResFracSum.eq_def, valResFracSum.eq_def]
    rw [hf_eq]
  unfold CharonStateInterpBodyPending
  iintro ⟨%hwf0, %hcoh0, %hinj0, %⟨hwire0, hpin0, huns0, hsb0, hret0, hls0, has0, hbf0, hff0, hext0⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have huniq_base : Ω₁.UniqueLoanDefs :=
    ers_refmisc_uniqueLoanDefs_of_pushPendingAnon_plain hwf0.partialWF.uniqueLoanDefs (by simp [v_old, SymVal.hasLoans])
  have hfind_01 : ∀ ℓ', findLoanShr? Ω_new ℓ' = findLoanShr? Ω_old ℓ' := fun ℓ' => by
    rw [show Ω_new = pushPendingAnon Ω₁ v_new from rfl,
        show Ω_old = pushPendingAnon Ω₁ v_old from rfl,
        ers_refmisc_findLoanShr?_pushPendingAnon_eq huniq_base (by simp [v_new, SymVal.hasLoans]) ℓ',
        ers_refmisc_findLoanShr?_pushPendingAnon_eq huniq_base (by simp [v_old, SymVal.hasLoans]) ℓ']
  have hfind_old : findLoanShr? Ω_old ℓ = some t_loan :=
    (ers_refmisc_findLoanShr?_pushPendingAnon_eq huniq_base (by simp [v_old, SymVal.hasLoans]) ℓ).trans hfind
  have hread_shr_new_to_old : ∀ (h : SymHole) ℓ_r w,
      h.read? Ω_new = some (.loanShr ℓ_r w) → h.read? Ω_old = some (.loanShr ℓ_r w) := by
    intro h ℓ_r w hr
    cases h with
    | localHole x C => simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr
    | anonHole u' C =>
      by_cases hu : u' = u
      · subst hu; simp [SymHole.read?, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr
        exfalso; cases C <;> simp [SymValCtx.plug] at hr
      · simpa [SymHole.read?, Ω_old, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu] using hr
  have hread_shr_old_to_new : ∀ (h : SymHole) ℓ_r w,
      h.read? Ω_old = some (.loanShr ℓ_r w) → h.read? Ω_new = some (.loanShr ℓ_r w) := by
    intro h ℓ_r w hr
    cases h with
    | localHole x C => simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr
    | anonHole u' C =>
      by_cases hu : u' = u
      · subst hu; simp [SymHole.read?, Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr
        exfalso; cases C <;> simp [SymValCtx.plug] at hr
      · simpa [SymHole.read?, Ω_old, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu] using hr
  have hread_tgt_01 : ∀ (t : SymReadTarget) ℓ' sn, t.isHoleTarget = true →
      t.read? Ω_old = some (.loanShr ℓ' sn) → t.read? Ω_new = some (.loanShr ℓ' sn) := fun t ℓ' sn ht' hr => by
    cases t with
    | symHole sh => exact hread_shr_old_to_new sh ℓ' sn hr
    | absHole _ _ _ => simpa [SymReadTarget.read?, habs_01] using hr
    | staticLoan _ _ _ | global _ _ => cases ht'
  have hev_01 : ∀ {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_old env₁.vals v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_new env₁.vals v τ a := fun hev =>
    (ers_refmisc_evalSymVal_congr_anons_stat (fun _ => True) (fun _ _ => trivial)
      hloc_01 habs_01 hstat_01 (fun ℓ' t ht' hf => by rw [hfind_01 ℓ']; exact hf)
      (fun ℓ' sh sn hr => hread_shr_old_to_new sh ℓ' sn hr)
      (fun _ _ => rfl) (fun _ _ _ => trivial) (fun _ => True) (fun _ h => h)).1 hev
  have hev_gh_01 : ∀ {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_old.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_new.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a := fun hev => by
    have hloc_g : (Ω_new.withGhostStaticLoans wit.extShrLoans).locals =
        (Ω_old.withGhostStaticLoans wit.extShrLoans).locals := by
      simpa [SymState.withGhostStaticLoans] using hloc_01
    have habs_g : (Ω_new.withGhostStaticLoans wit.extShrLoans).abs =
        (Ω_old.withGhostStaticLoans wit.extShrLoans).abs := by
      simpa [SymState.withGhostStaticLoans] using habs_01
    have hstat_g : ∀ ℓ', (Ω_new.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ' =
        (Ω_old.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ' := fun ℓ' => by
      simp [SymState.withGhostStaticLoans, SymState.getStaticLoan?, hstat_01 ℓ']
    have huniq_gh : (Ω₁.withGhostStaticLoans wit.extShrLoans).UniqueLoanDefs := by
      simpa [SymState.withGhostStaticLoans, SymState.allLoanDefs] using huniq_base
    have hfind_gh : ∀ ℓ', findLoanShr? (Ω_new.withGhostStaticLoans wit.extShrLoans) ℓ' =
        findLoanShr? (Ω_old.withGhostStaticLoans wit.extShrLoans) ℓ' := fun ℓ' => by
      have hc0 : Ω_old.withGhostStaticLoans wit.extShrLoans =
          pushPendingAnon (Ω₁.withGhostStaticLoans wit.extShrLoans) v_old := by
        simp [Ω_old, SymState.withGhostStaticLoans, pushPendingAnon, SymState.setAnon, SymState.freshAnon]
      have hc1 : Ω_new.withGhostStaticLoans wit.extShrLoans =
          pushPendingAnon (Ω₁.withGhostStaticLoans wit.extShrLoans) v_new := by
        simp [Ω_new, SymState.withGhostStaticLoans, pushPendingAnon, SymState.setAnon, SymState.freshAnon]
      rw [hc0, hc1, ers_refmisc_findLoanShr?_pushPendingAnon_eq huniq_gh (by simp [v_new, SymVal.hasLoans]) ℓ',
          ers_refmisc_findLoanShr?_pushPendingAnon_eq huniq_gh (by simp [v_old, SymVal.hasLoans]) ℓ']
    exact (ers_refmisc_evalSymVal_congr_anons_stat (fun _ => True) (fun _ _ => trivial)
      hloc_g habs_g hstat_g (fun ℓ' t ht' hf => by rw [hfind_gh ℓ']; exact hf)
      (fun ℓ' sh sn hr => by
        rw [SymState.withGhostStaticLoans_readTarget_read? _ _ rfl (t := .symHole sh)] at hr ⊢
        exact hread_shr_old_to_new sh ℓ' sn hr)
      (fun _ _ => rfl) (fun _ _ _ => trivial) (fun _ => True) (fun _ h => h)).1 hev
  have hsub_symB : ∀ σ_b, Ω_new.containsSymB σ_b → Ω_old.containsSymB σ_b := fun σ_b hc => by
    rcases hc with ⟨x, w, hx, hs⟩ | ⟨u', w, hu', hs⟩ | ⟨A, hA, e, he, hs⟩
    · exact Or.inl ⟨x, w, by rwa [← hloc_01], hs⟩
    · by_cases hu_eq : u' = u
      · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'; cases hs
      · exact Or.inr (Or.inl ⟨u', w, by
          simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hs⟩)
    · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], e, he, hs⟩)
  have hsb_b : ∀ ℓ_r, SymStateContainsBorrowShr Ω_new ℓ_r ↔ SymStateContainsBorrowShr Ω_old ℓ_r := fun ℓ_r => by
    constructor
    · rintro (⟨x, w, hx, hc⟩ | ⟨u', w, hu', hc⟩ | ⟨A, hA, hAc⟩)
      · exact Or.inl ⟨x, w, by rwa [← hloc_01], hc⟩
      · by_cases hu_eq : u' = u
        · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'; cases hc
        · exact Or.inr (Or.inl ⟨u', w, by
            simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hc⟩)
      · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], hAc⟩)
    · rintro (⟨x, w, hx, hc⟩ | ⟨u', w, hu', hc⟩ | ⟨A, hA, hAc⟩)
      · exact Or.inl ⟨x, w, by rwa [hloc_01], hc⟩
      · by_cases hu_eq : u' = u
        · subst hu_eq; simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'; cases hc
        · have hbase : Ω₁.getAnon? u' = some w := by
            simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu'
          exact Or.inr (Or.inl ⟨u', w, by simpa [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase, hc⟩)
      · exact Or.inr (Or.inr ⟨A, by rwa [habs_01], hAc⟩)
  have hsh_eq : ∀ ℓ_r ℓ_p,
      RootShrShadowed krate wit.S.ownsSnapFn Ω_new wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms ↔
      RootShrShadowed krate wit.S.ownsSnapFn Ω_old wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms := by
    intro ℓ_r ℓ_p
    constructor <;> rintro ⟨⟨h1, h2, h3, h4⟩, ⟨ha1, ha2⟩⟩
    · refine ⟨⟨fun x w hx => (h1 x w (by rwa [← hloc_01])).imp id (hsb_b ℓ_r).mp,
        fun u' w hu' => ?_,
        fun A hA => (h3 A (by rwa [← habs_01])).imp id (hsb_b ℓ_r).mp,
        h4.imp id (hsb_b ℓ_r).mp⟩,
        ⟨fun ℓ_v hv hl => by rw [← hsum_sym_eq wit ℓ_v]; exact (ha1 ℓ_v hv hl).imp id (hsb_b ℓ_r).mp,
         fun ℓ_v hv hl => by rw [← hres0 wit ℓ_v]; exact ha2 ℓ_v hv hl⟩⟩
      by_cases hu_eq : u' = u
      · subst hu_eq; simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
        exact (h2 u v_new (by simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self])).imp
          (fun hz => by rw [valSymBShrFracSum.eq_def] at hz ⊢; exact hz) (hsb_b ℓ_r).mp
      · have hbase : Ω₁.getAnon? u' = some w := by
          simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu'
        exact (h2 u' w (by simpa [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase)).imp id (hsb_b ℓ_r).mp
    · refine ⟨⟨fun x w hx => (h1 x w (by rwa [hloc_01])).imp id (hsb_b ℓ_r).mpr,
        fun u' w hu' => ?_,
        fun A hA => (h3 A (by rwa [habs_01])).imp id (hsb_b ℓ_r).mpr,
        h4.imp id (hsb_b ℓ_r).mpr⟩,
        ⟨fun ℓ_v hv hl => by rw [hsum_sym_eq wit ℓ_v]; exact (ha1 ℓ_v hv hl).imp id (hsb_b ℓ_r).mpr,
         fun ℓ_v hv hl => by rw [hres0 wit ℓ_v]; exact ha2 ℓ_v hv hl⟩⟩
      by_cases hu_eq : u' = u
      · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
        exact (h2 u v_old (by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self])).imp
          (fun hz => by rw [valSymBShrFracSum.eq_def] at hz ⊢; exact hz) (hsb_b ℓ_r).mpr
      · have hbase : Ω₁.getAnon? u' = some w := heq_an_ne u' w hu' hu_eq
        exact (h2 u' w (by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase)).imp id (hsb_b ℓ_r).mpr
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω_new wit.Γ wit.Γ_symB wit.S wit.L env₁ wit.vals_symB wit.extShrLoans :=
    { staticSigValid := fun gid entry hg => by
        simpa [StaticGlobalSigValid, SymState.getStaticLoan?, hstat_01] using hcoh0.staticSigValid gid entry hg
      staticLoansWf := by simpa [Ω_new, Ω_old, pushPendingAnon] using hcoh0.staticLoansWf
      symCoherent := fun σ τ' hc => by
        refine hcoh0.symCoherent σ τ' ?_
        rcases hc with ⟨x, w, hx, hs⟩ | ⟨u', w, hu', hs⟩
        · exact Or.inl ⟨x, w, by rwa [← hloc_01], hs⟩
        · by_cases hu_eq : u' = u
          · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'; cases hs
          · exact Or.inr ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hs⟩
      symBCoherent := fun σ τ' hc => by
        have hc0 : SymStateContainsEnvSymBTy Ω_old σ τ' := by
          rcases hc with ⟨x, w, hx, hs⟩ | ⟨u', w, hu', hs⟩
          · exact Or.inl ⟨x, w, by rwa [← hloc_01], hs⟩
          · by_cases hu_eq : u' = u
            · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'; cases hs
            · exact Or.inr ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hs⟩
        rcases hcoh0.symBCoherent σ τ' hc0 with
          ⟨e, a_l1, heq, hg, heqo, hval, hev⟩ | ⟨el, len', e, a_sl, a_arr, heq, rfl, heqo, hg, hsl, harr, hlen', hca, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, hg, heqo, hval, hev_gh_01 hev⟩
        · exact Or.inr ⟨el, len', e, a_sl, a_arr, heq, rfl, heqo, hg, hsl, harr, hlen', hca, hev_gh_01 hev⟩
      symBPlainSymCoherent := fun σ_b e σ τ₀ hcB hg hcs =>
        hcoh0.symBPlainSymCoherent σ_b e σ τ₀ (hsub_symB σ_b hcB) hg hcs
      symBInnerCoherent := fun σ_b e hcB hg =>
        SymBInnerCoherent_congr (fun _ => True) (fun _ _ _ _ hev => hev_gh_01 hev) e.inner e.valSym e.origTy
          (fun _ _ => trivial) (hcoh0.symBInnerCoherent σ_b e (hsub_symB σ_b hcB) hg)
      pinCoherent := fun ℓ_root snap H a_hi w u' ⟨h, hr⟩ hpin => by
        obtain ⟨τ_s, hres, a_l1, hbr, hev⟩ :=
          hcoh0.pinCoherent ℓ_root snap H a_hi w u' ⟨h, hread_shr_new_to_old h ℓ_root snap hr⟩ hpin
        exact ⟨τ_s, hres, a_l1, hbr, hev_01 hev⟩
      sglobCoherent := hcoh0.sglobCoherent
      shrLoanSnapEval := fun ℓ' ty_b τ hc heq_er hcar => by
        have hc0 : (∃ x v, Ω_old.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
            (∃ u' v, Ω_old.getAnon? u' = some v ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
            (∃ A ∈ Ω_old.abs, (.borrowShr ℓ' ty_b ∈ A.entries) ∨
              (∃ ℓ₀ v, .loanShr ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
              (∃ ℓ₀ v, .borrowMut ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ' ty_b v)) := by
          rcases hc with ⟨x, w, hx, hb⟩ | ⟨u', w, hu', hb⟩ | ⟨A, hA, hAc⟩
          · exact Or.inl ⟨x, w, by rwa [← hloc_01], hb⟩
          · by_cases hu_eq : u' = u
            · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'; cases hb
            · exact Or.inr (Or.inl ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hb⟩)
          · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], hAc⟩)
        rcases hcoh0.shrLoanSnapEval ℓ' ty_b τ hc0 heq_er hcar with ⟨t_l, sn, hf, ht', hr, a_sn, hev⟩ | h2 | h3
        · exact Or.inl ⟨t_l, sn, (hfind_01 ℓ').symm ▸ hf, ht', hread_tgt_01 t_l ℓ' sn ht' hr, a_sn, hev_01 hev⟩
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h3.choose, h3.choose_spec.choose, hstat_01 ℓ' ▸ h3.choose_spec.choose_spec.1, h3.choose_spec.choose_spec.2⟩)
      resLoanSnapEval := fun ℓ' ty_b τ hc heq_er hcar => by
        have hsplit : (ℓ' = ℓ ∧ ty_b = .slice elemTy) ∨
            ((∃ x v, Ω_old.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ' ty_b v) ∨
             (∃ u' v, Ω_old.getAnon? u' = some v ∧ symValContainsBorrowResTy ℓ' ty_b v)) := by
          rcases hc with ⟨x, w, hx, hb⟩ | ⟨u', w, hu', hb⟩
          · exact Or.inr (Or.inl ⟨x, w, by rwa [← hloc_01], hb⟩)
          · by_cases hu_eq : u' = u
            · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
              cases hb; exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hb⟩)
        rcases hsplit with ⟨rfl, rfl⟩ | hc0
        · obtain ⟨elemTy₂, rfl, helem_er⟩ := ers_refmisc_eqUpToErasedRegions_slice_right heq_er
          have hocc_old : (∃ x v, Ω_old.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ (.array elemTy len) v) ∨
              (∃ u' v, Ω_old.getAnon? u' = some v ∧ symValContainsBorrowResTy ℓ (.array elemTy len) v) :=
            Or.inr (Or.inl ⟨u, v_old, by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self], .borrowRes⟩)
          obtain ⟨t_l0, snap0, hf0, ht0, hr0, a_arr, hev_arr⟩ :=
            hcoh0.resLoanSnapEval ℓ (.array elemTy len) (.array elemTy len) hocc_old
              (by simp [SymTy.eqUpToErasedRegions]) rfl
          rw [hfind_old] at hf0; injection hf0 with hteq; subst hteq
          have hr0_1 : t_loan.read? Ω₁ = some (.loanShr ℓ snap0) := by
            cases t_loan with
            | symHole sh =>
              cases sh with
              | localHole x C => simpa [SymHole.read?, SymState.getLocal?, Ω_old, pushPendingAnon] using hr0
              | anonHole u' C =>
                by_cases hu_eq : u' = u
                · subst hu_eq; simp [SymHole.read?, Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr0
                  exfalso; cases C <;> simp [SymValCtx.plug] at hr0
                · simpa [SymHole.read?, Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hr0
            | absHole _ _ _ => simpa [SymReadTarget.read?, Ω_old, pushPendingAnon] using hr0
            | staticLoan _ _ _ | global _ _ => cases ht
          rw [hread] at hr0_1; injection hr0_1 with hlsn; injection hlsn with hsn; subst hsn
          obtain ⟨a_sl, hev_sl⟩ := hpinWf.evalSymVal_array_to_slice helem_er hev_arr
          exact ⟨t_loan, .array snap_et es, (hfind_01 ℓ).symm ▸ hfind_old, ht,
            hread_tgt_01 t_loan ℓ (.array snap_et es) ht (by rw [hfind_old] at hf0; exact hr0_1 ▸ hr0),
            a_sl, hev_01 hev_sl⟩
        · obtain ⟨t_l, sn, hf, ht', hr, a_sn, hev⟩ := hcoh0.resLoanSnapEval ℓ' ty_b τ hc0 heq_er hcar
          exact ⟨t_l, sn, (hfind_01 ℓ').symm ▸ hf, ht', hread_tgt_01 t_l ℓ' sn ht' hr, a_sn, hev_01 hev⟩ }
  have hext' : extHook Ω_new wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired :=
    hstab Ω_old Ω_new wit.L wit.L wit.S wit.S wit.slotRes wit.slotRes wit.U wit.U
      wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
      habs_01 (fun ℓ' ty hst => ⟨hstat_01 ℓ' ▸ hst, rfl⟩)
      (fun _ _ => rfl) (fun _ _ h => h) (fun _ _ => rfl) rfl hext0
  have hmap_led : ∀ e ∈ wit.ledger.entries,
      LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω_new
        wit.F_loc wit.F_anon wit.F_abs wit.complSyms := fun e he =>
    { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
      place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
      F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
      hosted := (hhost_eq e.ℓ_root).mpr e.hosted
      hL := e.hL, hS := e.hS
      hsum := by rw [hsum_phys_eq wit e.ℓ_phys]; exact e.hsum
      hshadow := (hsh_eq e.ℓ_root e.ℓ_phys).mpr e.hshadow
      unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac }
  obtain ⟨led', hled_i, hsnap_eq, hled_src⟩ := os_localLedger_transport_full wit.ledger hmap_led
    (fun _ _ => rfl) (fun _ _ => rfl) (fun ℓ' h => (hhost_eq ℓ').mp h) (fun _ _ => rfl)
  obtain ⟨absLed', habs_i, habs_src⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω_new)
    (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs)
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms)
    (cancelledSym₂ := wit.callShrBag.cancelledFracSym)
    (fun ℓ_r ⟨A, hA, sn, hs⟩ => ⟨A, by rwa [← habs_01], sn, hs⟩)
    (fun e _ => e.hL) (fun e _ => e.hS)
    (fun e _ _ => let ⟨A₀, hA₀, hid₀, sn₀, hs₀⟩ := e.hosted; ⟨A₀, by rwa [← habs_01], hid₀, sn₀, hs₀⟩)
    (fun e _ A hA hid hcan q hq => e.hq_tot A (by rwa [← habs_01]) hid hcan q hq)
    (fun e _ => congrArg (· + _) (hsum_sym_eq wit e.ℓ_root))
  have hstat_view : Ω_new.crateStaticView sc.sglobSig = Ω_old.crateStaticView sc.sglobSig := by
    simp only [SymState.crateStaticView, SymState.getStaticLoan?, Ω_new, Ω_old, pushPendingAnon]
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω_new.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => by simpa [hstat_view] using wit.statRes.inView x hx
      covers := fun ℓ' τ hst => wit.statRes.covers ℓ' τ (by simpa [hstat_view] using hst) }
  obtain ⟨dynStatRes', hdync⟩ := wit.dynStatRes.transport_congr
    (S₂ := wit.S) (L₂ := wit.L) (vals₂ := env₁.vals) (Ω₂ := Ω_new)
    (fun ℓ' symTy hst _ => by rwa [← hstat_01 ℓ'])
    (fun _ _ _ => rfl) (fun _ d _ => d.hpin) (fun _ d _ => d.hstat)
  have hinj' : ExtRootLoanMapInj sc.ext Ω_new sc.sglob wit.L :=
    hinj0.mono
      (fun ℓ' _ _ hst => by rwa [← hstat_01 ℓ'])
      (fun ℓ' hr => by
        rcases hr with h1 | ⟨eg, heg, rfl, hst⟩ | h3 | h4
        · exact Or.inl ((hhost_eq ℓ').mp h1)
        · exact Or.inr (Or.inl ⟨eg, heg, rfl, by rwa [← hstat_01 _]⟩)
        · exact Or.inr (Or.inr (Or.inl ((hmut_eq ℓ').mp h3)))
        · rcases h4 with ⟨hext, hx, w, hxw, hb⟩ | ⟨hext, hu', w, huw, hb⟩ | ⟨hext, A, hA, e, he, hb⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, hx, w, by rwa [← hloc_01], hb⟩)))
          · by_cases hu_eq : hu' = u
            · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at huw; subst huw
              cases hb
            · have hbase : Ω₁.getAnon? hu' = some w := heq_an_ne hu' w huw hu_eq
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, hu', w, by
                simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase, hb⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hext, A, by rwa [← habs_01], e, he, hb⟩)))))
      (fun ℓ' hns => by
        rcases hns with h1 | h3 | h4
        · exact Or.inl ((hhost_eq ℓ').mp h1)
        · exact Or.inr (Or.inl ((hmut_eq ℓ').mp h3))
        · rcases h4 with ⟨hext, hx, w, hxw, hb⟩ | ⟨hext, hu', w, huw, hb⟩ | ⟨hext, A, hA, e, he, hb⟩
          · exact Or.inr (Or.inr (Or.inl ⟨hext, hx, w, by rwa [← hloc_01], hb⟩))
          · by_cases hu_eq : hu' = u
            · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at huw; subst huw
              cases hb
            · have hbase : Ω₁.getAnon? hu' = some w := heq_an_ne hu' w huw hu_eq
              exact Or.inr (Or.inr (Or.inl ⟨hext, hu', w, by
                simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase, hb⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hext, A, by rwa [← habs_01], e, he, hb⟩))))
      (fun ℓ' h => (hhost_eq ℓ').mp h)
      (fun ℓ' ⟨A, hA, sn, hsn⟩ => ⟨A, by rwa [← habs_01], sn, hsn⟩)
  have hwire' : CharonWireCoherent Ω_new env₁.innerOrigin wit.ectx :=
    CharonWireCoherent_of_abs_eq habs_01 hwire0
  have hpin_all' : AllShrRefLoansPinned Ω_new wit.Γ_symB wit.S wit.L (led'.entries.map (·.snap)) wit.complSyms := by
    refine ⟨fun x v hx ℓ' hc => hpin0.1 x v (by rwa [← hloc_01]) ℓ' hc,
      fun u' v hu' ℓ' hc => ?_,
      fun A hA => hpin0.2.2.1 A (by rwa [← habs_01]),
      fun σ e hc => hpin0.2.2.2.1 σ e (hc.imp hsub_symB id),
      hsnap_eq ▸ hpin0.2.2.2.2⟩
    by_cases hu_eq : u' = u
    · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
      exact hpin0.2.1 u v_old (by simp [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_self]) ℓ'
        (hc.imp (fun h => by cases h) (fun h => by simpa [SymVal.containsBorrowShrRes, v_new, v_old] using h))
    · have hbase : Ω₁.getAnon? u' = some v := heq_an_ne u' v hu' hu_eq
      exact hpin0.2.1 u' v (by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hbase) ℓ' hc
  have hloans_sub : ∀ ℓ', ℓ' ∈ Ω_new.allLoans → ℓ' ∈ Ω_old.allLoans := fun ℓ' hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with ⟨x, w, hx, hl⟩ | ⟨u', w, hu', hl⟩ | ⟨A, hA, hl⟩
    · exact Or.inl ⟨x, w, by rwa [← hloc_01], hl⟩
    · by_cases hu_eq : u' = u
      · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'; cases hl
      · exact Or.inr (Or.inl ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hl⟩)
    · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], hl⟩)
  have hmut_rev : ∀ ℓ' e len', Ω_new.hasLoanMutAt ℓ' e len' = true → Ω_old.hasLoanMutAt ℓ' e len' = true := by
    intro ℓ' e len' hm
    obtain ⟨h_l, hr_l⟩ := hasLoanMutAt_implies_read? hm
    cases h_l with
    | localHole x C =>
      exact read?_loanMut_implies_hasLoanMutAt (t := .symHole (.localHole x C))
        (by simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr_l)
    | anonHole u' C =>
      by_cases hu_eq : u' = u
      · subst hu_eq; simp only [SymHole.read?, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr_l
        have hcon := (SymValCtx.extract?_eq_some_iff C v_new (.loanMut ℓ' (.array e len'))).mp hr_l ▸
          SymVal.containsLoanMut_plug_self C (.loanMut ℓ' (.array e len'))
        cases hcon
      · exact read?_loanMut_implies_hasLoanMutAt (t := .symHole (.anonHole u' C))
          (by simpa [SymHole.read?, Ω_old, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hr_l)
  have huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω_new :=
    ⟨fun ℓ' e₁ e₂ len' ⟨h1, ℓ_a, e_a, l_a, h2, h3⟩ =>
        huns0.1 ℓ' e₁ e₂ len' ⟨hloans_sub ℓ' h1, ℓ_a, e_a, l_a, hmut_rev ℓ_a e_a l_a h2, h3⟩,
     fun ℓ_a e_a l_a h1 hU A hA =>
        huns0.2.1 ℓ_a e_a l_a (hmut_rev ℓ_a e_a l_a h1) hU A (by rwa [← habs_01]),
     fun ℓ' e_a l_a n h1 => huns0.2.2.1 ℓ' e_a l_a n (hmut_rev ℓ' e_a l_a h1),
     fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ h1 h2 => huns0.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ (hmut_rev ℓ₁ e₁ l₁ h1) (hmut_rev ℓ₂ e₂ l₂ h2)⟩
  have hsyms_sub : ∀ s, s ∈ Ω_new.allSyms → s ∈ Ω_old.allSyms := fun s hs => by
    rw [mem_allSyms_iff_containsSym] at hs ⊢
    rcases hs with ⟨x, w, hx, hcs⟩ | ⟨u', w, hu', hcs⟩ | ⟨A, hA, hcs⟩
    · exact Or.inl ⟨x, w, by rwa [← hloc_01], hcs⟩
    · by_cases hu_eq : u' = u
      · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'; cases hcs
      · exact Or.inr (Or.inl ⟨u', w, by simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hcs⟩)
    · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], hcs⟩)
  have hsb' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω_new wit.Γ wit.Γ_symB wit.vals_symB env₁ :=
    ⟨fun s hs τ => hsb0.1 s (hsyms_sub s hs) τ,
     fun ℓ' ty hst => hsb0.2.1 ℓ' ty (by rwa [← hstat_01 ℓ']),
     fun σ e hc hg => hsb0.2.2 σ e (hsub_symB σ hc) hg⟩
  have hqret' : ∀ e ∈ led'.entries, e.q_ret.isSome = true := fun e he => by
    obtain ⟨e₀, he₀, rfl⟩ := hled_src e he; exact hret0 e₀ he₀
  have hlocSide' : wit.localShrSide.Covers led' (some wit.callShrBag.addrPins) :=
    hls0.transport_ledger fun e he => by
      obtain ⟨e₀, he₀, rfl⟩ := hled_src e he
      exact ⟨e₀, he₀, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have habsSide' : wit.absShrSide.Covers (absLed'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) :=
    AbsShrSidecar.Covers.of_addrPins (fun p hp => by
      simp only [List.mem_map] at hp; rcases hp with ⟨e', he', rfl⟩
      obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_src e' he'
      obtain ⟨s, hs, s1, s2, s3, s4⟩ := has0.lookup (List.mem_map_of_mem he)
      exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩) has0.2
  have hff' : CallShrWandsBag.fAbsFreeCoherent Ω_new wit.F_abs wit.F_abs_free wit.callShrBag := by
    simpa [CallShrWandsBag.fAbsFreeCoherent, habs_01] using hff0
  have han_base : ∀ w, (Ω₁.getAnon? w).isSome →
      anonTy'? w = wit.anonTy? w ∧ anonApp'? w = wit.anonApp? w ∧ llbcAnon' w = wit.llbcAnon w := fun w hw => by
    obtain ⟨v_w, hv_w⟩ := Option.isSome_iff_exists.mp hw
    have hne := hne_u w v_w hv_w
    exact ⟨by simp [anonTy'?, hne], by simp [anonApp'?, hne], hll_eq w hne⟩
  have halive_p : Ω_new.boxDerefPtrsAlive := hwf_next.partialWF.boxDerefPtrsAlive
  have hbdp_p : BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc llbcAnon' Ω_new := by
    refine BoxDerefPtrCoherence_of_preserve sc.env sc.localPty? halive_p ?_ ?_ $$ Hbdp
    · intro bp hmem
      rcases mem_allBoxDerefPtrPlaces_iff.mp hmem with ⟨x, w, hx, hbp⟩ | ⟨u', w, hu', hbp⟩
      · exact mem_allBoxDerefPtrPlaces_iff.mpr (Or.inl ⟨x, w, by rwa [← hloc_01], hbp⟩)
      · by_cases hu_eq : u' = u
        · subst hu_eq; simp [Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu'; subst hu'
          simp [boxDerefPtrPlacesInVal] at hbp
        · exact mem_allBoxDerefPtrPlaces_iff.mpr (Or.inr ⟨u', w, by
            simpa [Ω_old, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using heq_an_ne u' w hu' hu_eq, hbp⟩)
    · intro bp hb inner p_heap inner_v _ hres0 hr0 hll0 hraw0
      have hres_p : ResolvePlace Ω_new bp hb := ers_refmisc_resolvePlace_congr_locals hloc_01.symm hres0
      rcases ers_refmisc_resolvePlace_localHole hres0 with ⟨x_b, C_b, rfl⟩
      have hr_p : (SymHole.localHole x_b C_b).read? Ω_new = some (.box inner) := by
        simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr0
      have hraw_p : ∀ h_src it, h_src.read? Ω_new = some (.boxDerefPtr bp it) →
          holeLLBCVal? wit.llbcLoc llbcAnon' h_src = some (.rawPtr p_heap.ptr) := by
        intro h_src it hr_s
        cases h_src with
        | localHole x C => exact hraw0 (.localHole x C) it (by simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr_s)
        | anonHole u' C =>
          by_cases hu_eq : u' = u
          · subst hu_eq; simp [SymHole.read?, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr_s
            exfalso; cases C <;> simp [SymValCtx.plug] at hr_s
          · have hr0_s : (SymHole.anonHole u' C).read? Ω_old = some (.boxDerefPtr bp it) := by
              simpa [SymHole.read?, Ω_old, Ω_new, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hr_s
            have h0 := hraw0 (.anonHole u' C) it hr0_s
            simpa [holeLLBCVal?, hll_eq u' hu_eq] using h0
      exact ⟨inner, inner_v, hres_p, hr_p, hll0, hraw_p,
        (fun _ _ _ => FramePreservesLocal_refl _ _), fun _ _ hhb => by cases hhb⟩
  let wit' : CharonStateWit sc γt Ω_new env₁ :=
    { L := wit.L, Γ := wit.Γ, Γ_symB := wit.Γ_symB, vals_symB := wit.vals_symB, S := wit.S
      anonTy? := anonTy'?, anonApp? := anonApp'?, F_loc := wit.F_loc, F_anon := wit.F_anon
      F_abs := wit.F_abs, complSyms := wit.complSyms, llbcLoc := wit.llbcLoc, llbcAnon := llbcAnon'
      slotRes := wit.slotRes, U := wit.U, ectx := wit.ectx, edges := wit.edges
      shrReqs := wit.shrReqs, shrReqsNil := wit.shrReqsNil, loanTy? := wit.loanTy?
      ledger := led', callShrBag := wit.callShrBag, callShrBagRetPinned := wit.callShrBagRetPinned
      callShrBagParkedPinned := wit.callShrBagParkedPinned, callShrSubpinsPinned := wit.callShrSubpinsPinned
      absLedger := absLed', statRes := statRes', dynStatRes := dynStatRes'
      extShrRetired := wit.extShrRetired, localShrSide := wit.localShrSide, absShrSide := wit.absShrSide
      placePin := wit.placePin, slotResWit := wit.slotResWit
      Γ_symB_free := wit.Γ_symB_free, F_abs_free := wit.F_abs_free
      extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub }
  iexists wit'
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, by simp [wit', anonTy'?], by simp [wit', anonApp'?], rfl, rfl⟩
  unfold CharonStateInterpBodyPending
  isplitr; · ipureintro; exact hwf_next
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj'
  isplitr
  · ipureintro; exact ⟨hwire', hpin_all', huns', hsb', hqret', hlocSide', habsSide', hbf0, hff', hext'⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]
  · change OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
        sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω_old ⊢@{IProp GF} _
    iexact Hloc
  isplitl [Han]
  · ihave Han1 := (by
      unfold OwnAnonSlots
      refine BigSepL.bigSepL_mono (fun _ ⟨w, v⟩ hm => ?_)
      have hw := (Ω₁.getAnon?_eq_some_iff_mem_toList w v).mpr (List.mem_of_getElem? hm)
      rw [OwnAnonSlot_congr_llbc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon
        (llbcAnon₂ := llbcAnon') (fun w' h => by subst h; exact (han_base w (by simp [hw])).2.2.symm) w v]
      exact .rfl) $$ Han
    iapply (OwnAnonSlots_congr_ctx sc.env γt llbcAnon' Ω₁
      (fun w hw => (han_base w hw).1.symm)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1
    iexact Han1
  isplitl [Hpoly]
  · iapply (OwnAnonPolyVals_congr_ctx sc.env γt Ω₁
      (fun w _ hw => (han_base w (by simp [hw])).1.symm)
      (fun w _ hw => (han_base w (by simp [hw])).2.1.symm)
      (fun w _ hw => (han_base w (by simp [hw])).2.2.symm)).1
    iexact Hpoly
  isplitl [HanonMut]
  · iapply (AnonMutPayloads_congr_ctx sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₁ env₁ wit.anonApp? wit.llbcAnon
      (fun w _ hw => (han_base w (by simp [hw])).1.symm)
      (fun w _ hw => (han_base w (by simp [hw])).2.1.symm)
      (fun w _ hw => (han_base w (by simp [hw])).2.2.symm)).1
    iexact HanonMut
  isplitr; · iexact hbdp_p
  isplitl [Hdag]
  · irevert Hdag; unfold InterpAbsDag; rw [← habs_01]; iintro H'; iexact H'
  isplitl [HshrDag]
  · irevert HshrDag; unfold InterpAbsShrDagEager; rw [← habs_01]; iintro H'; iexact H'
  isplitl [Hbag]; · unfold CallShrWandsBag.inv; dsimp only [wit']; iexact Hbag
  isplitl [Hled]; · iapply hled_i; iexact Hled
  isplitl [HabsLed]; · iapply habs_i; iexact HabsLed
  isplitl [Hstat]; · iexact Hstat
  isplitl [Hdyn]; · iapply hdync; iexact Hdyn
  iframe Hcomp Hlb Hret


end ArrayUnsizeRepack

end Aeneas.IrisWP