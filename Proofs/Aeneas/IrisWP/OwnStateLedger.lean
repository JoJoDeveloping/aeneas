/-
  Phase-2 Sealed State Interpretation Focusers (`Locals`, `drop_glue`, `Anon`), Ledgers,
  `LoanPlaceBounds`, Unsized Array Pin, Static/Dynamic `'static`
  Reserves, & `AbsShrLoanLedger_substLoan` (`Aeneas.IrisWP.OwnStateLedger`, Milestone `M47`
  Part 1b / Phase 2).

  Imports `OwnStateLedgerEvac` (`OwnStateLedgerEvac_p2_stage.lean`) so all companion files
  (`Core`, `Evac`, `OwnStateLedger`) stay cleanly `≤ 2,700` LoC (`0` `sorry`s, `0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.OwnStateLedgerEvac

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section LedgerAPI

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-! ## Section 3: Locals, `drop_glue`, & Anonymous Slot Focusers (`extPin`-Preserving) -/

theorem CharonStateInterpBody_lupd_local_ownValPlace_acc
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {E F : CoPset} {x : LocalId} {v_sym : SymVal} {τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hget : Ω.getLocal? x = some (.live v_sym))
    (hty : sc.localTy? x = some τ_x) (hpty : sc.localPty? x = some pty)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      LUpd1 sc.env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al) ∧
            0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr x id ba rty.ty sz al ∗
          alloc_info (T := T) id .Stack ba sz al ∗
          OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_loc x) (stackPlace id ba)
            v_sym τ_x pty (wit.llbcLoc x) ∗
          (∀ (v_sym' : SymVal) (v_llbc' : LLBCVal) (F_x' : BorShrFracMap) (E' F' : CoPset),
            OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_x' (stackPlace id ba)
              v_sym' τ_x pty v_llbc' -∗
            LUpd1 sc.env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
                sc.localTy? sc.localPty? sc.argCount
                (fun y => if y = x then F_x' else wit.F_loc y) sc.dropRoot?
                (fun y => if y = x then v_llbc' else wit.llbcLoc y)
                (Ω.setLocal x (.live v_sym')))))) ∗
        CharonStateRestExceptLocals sc γt fr Ω env_exec wit extPin := by
  refine (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit extPin).1.trans ?_
  iintro ⟨Hloc, Hrest⟩
  isplitl [Hloc]
  · iapply (OwnLocalSlots_lupd_live_ownValPlace_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      wit.F_loc wit.llbcLoc (E := E) (F := F) Ω hndg hget hty hpty)
    iexact Hloc
  · iexact Hrest

theorem CharonStateInterpBody_lupd_dead_uninit_acc
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {E F : CoPset} {x : LocalId} {τ_d τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hget : Ω.getLocal? x = some (.dead τ_d))
    (hty : sc.localTy? x = some τ_x) (hpty : sc.localPty? x = some pty)
    (hskip : Bool.or (x == 0) (decide (x ≤ sc.argCount)) = true)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      LUpd1 sc.env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜wit.llbcLoc x = .bot ∧ sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al) ∧
            0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr x id ba rty.ty sz al ∗
          alloc_info (T := T) id .Stack ba sz al ∗
          ownValPlace sc.env.hκ.toInstCtx γt (stackPlace id ba) pty .bot ∗
          (∀ (v_sym' : SymVal) (v_llbc' : LLBCVal) (F_x' : BorShrFracMap) (E' F' : CoPset),
            OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_x' (stackPlace id ba)
              v_sym' τ_x pty v_llbc' -∗
            LUpd1 sc.env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
                sc.localTy? sc.localPty? sc.argCount
                (fun y => if y = x then F_x' else wit.F_loc y) sc.dropRoot?
                (fun y => if y = x then v_llbc' else wit.llbcLoc y)
                (Ω.setLocal x (.live v_sym')))))) ∗
        CharonStateRestExceptLocals sc γt fr Ω env_exec wit extPin := by
  refine (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit extPin).1.trans ?_
  iintro ⟨Hloc, Hrest⟩
  isplitl [Hloc]
  · iapply (OwnLocalSlots_lupd_dead_uninit_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      wit.F_loc wit.llbcLoc (E := E) (F := F) Ω hndg hget hty hpty hskip)
    iexact Hloc
  · iexact Hrest

theorem CharonStateInterpBody_lupd_live_bot_uninit_acc
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {E F : CoPset} {x : LocalId} {τ_b τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hget : Ω.getLocal? x = some (.live (.bot τ_b)))
    (hty : sc.localTy? x = some τ_x) (hpty : sc.localPty? x = some pty)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      LUpd1 sc.env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜wit.llbcLoc x = .bot ∧ sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al) ∧
            0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr x id ba rty.ty sz al ∗
          alloc_info (T := T) id .Stack ba sz al ∗
          ownValPlace sc.env.hκ.toInstCtx γt (stackPlace id ba) pty .bot ∗
          (∀ (v_sym' : SymVal) (v_llbc' : LLBCVal) (F_x' : BorShrFracMap) (E' F' : CoPset),
            OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_x' (stackPlace id ba)
              v_sym' τ_x pty v_llbc' -∗
            LUpd1 sc.env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
                sc.localTy? sc.localPty? sc.argCount
                (fun y => if y = x then F_x' else wit.F_loc y) sc.dropRoot?
                (fun y => if y = x then v_llbc' else wit.llbcLoc y)
                (Ω.setLocal x (.live v_sym')))))) ∗
        CharonStateRestExceptLocals sc γt fr Ω env_exec wit extPin := by
  refine (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit extPin).1.trans ?_
  iintro ⟨Hloc, Hrest⟩
  isplitl [Hloc]
  · iapply (OwnLocalSlots_lupd_live_bot_uninit_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      wit.F_loc wit.llbcLoc (E := E) (F := F) Ω hndg hget hty hpty)
    iexact Hloc
  · iexact Hrest

theorem CharonStateInterpBody_lupd_dropGlueRoot_acc
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {E F : CoPset} (cfg : DropGlueRootSlotCfg sc.env) (hcfg : sc.dropRoot? = some cfg)
    {ℓ : LLBC.Loan} {v_in : SymVal}
    (hget : Ω.getLocal? 1 = some (.live (.borrowMut ℓ v_in)))
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      LUpd1 sc.env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id₁ : AllocId) (ba₁ : Address) (sz₁ : Size) (al₁ : Align) (rty₁ : ResolvedTy),
          ⌜ℓ = cfg.ptrLoan ∧ wit.llbcLoc 1 = .rawPtr cfg.p_target.ptr ∧
            sc.env.hκ.toInstCtx.resolvePoly? cfg.rawPtrPty false 64 = .ok rty₁ ∧
            rty₁.ty.layout? T = some (.Sized sz₁ al₁) ∧ rty₁.ty = .Ptr (.Raw cfg.ptrMk) ∧
            0 < ba₁ ∧ al₁.isAligned ba₁ = true ∧
            SpecInt.inBounds (ba₁ + sz₁.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr 1 id₁ ba₁ rty₁.ty sz₁ al₁ ∗
          alloc_info (T := T) id₁ .Stack ba₁ sz₁ al₁ ∗
          ownValPlace sc.env.hκ.toInstCtx γt (stackPlace id₁ ba₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr) ∗
          (wit.L cfg.ptrLoan ↦addr cfg.p_target) ∗
          (∃ v_in_llbc : LLBCVal,
            cfg.H_ty.semInterp.ownPlace γt cfg.p_target v_in_llbc ∗
            OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_loc 1).atInner v_in cfg.innerSymTy v_in_llbc) ∗
          (∀ (v_in' : SymVal) (v_in_llbc' : LLBCVal) (F_1' : BorShrFracMap) (E' F' : CoPset),
            ownValPlace sc.env.hκ.toInstCtx γt (stackPlace id₁ ba₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr) -∗
            cfg.H_ty.semInterp.ownPlace γt cfg.p_target v_in_llbc' -∗
            OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_1'.atInner v_in' cfg.innerSymTy v_in_llbc' -∗
            LUpd1 sc.env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
                sc.localTy? sc.localPty? sc.argCount
                (fun y => if y = 1 then F_1' else wit.F_loc y) (some cfg) wit.llbcLoc
                (Ω.setLocal 1 (.live (.borrowMut cfg.ptrLoan v_in'))))))) ∗
        CharonStateRestExceptLocals sc γt fr Ω env_exec wit extPin := by
  refine (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit extPin).1.trans ?_
  iintro ⟨Hloc, Hrest⟩
  isplitl [Hloc]
  · irevert Hloc; rw [hcfg]; iintro Hloc
    iapply (OwnLocalSlots_dropGlueRoot_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      wit.F_loc cfg wit.llbcLoc (E := E) (F := F) Ω hget)
    iexact Hloc
  · iexact Hrest

theorem CharonStateInterpBody_dropGlueRoot_extract_final
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (cfg : DropGlueRootSlotCfg sc.env) (hcfg : sc.dropRoot? = some cfg)
    {ℓ : LLBC.Loan} {ty_b : SymTy}
    (hget : Ω.getLocal? 1 = some (.live (.borrowMut ℓ (.bot ty_b))))
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      (∃ (id₁ : AllocId) (ba₁ : Address) (sz₁ : Size) (al₁ : Align) (rty₁ : ResolvedTy),
        ⌜ℓ = cfg.ptrLoan ∧ wit.llbcLoc 1 = .rawPtr cfg.p_target.ptr ∧
          sc.env.hκ.toInstCtx.resolvePoly? cfg.rawPtrPty false 64 = .ok rty₁ ∧
          rty₁.ty.layout? T = some (.Sized sz₁ al₁) ∧ rty₁.ty = .Ptr (.Raw cfg.ptrMk) ∧
          0 < ba₁ ∧ al₁.isAligned ba₁ = true ∧
          SpecInt.inBounds (ba₁ + sz₁.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        localPlace T fr 1 id₁ ba₁ rty₁.ty sz₁ al₁ ∗
        locOwn (GF := GF) γf (.alloc id₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr) ∗
        (wit.L cfg.ptrLoan ↦addr cfg.p_target) ∗
        cfg.H_ty.deinitPlace cfg.p_target ∗
        ([∗list] p ∈ (Ω.locals.erase 1).toList,
          OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
            sc.localTy? sc.localPty? sc.argCount wit.F_loc (some cfg) wit.llbcLoc p.1 p.2)) ∗
      CharonStateRestExceptLocals sc γt fr Ω env_exec wit extPin := by
  refine (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit extPin).1.trans ?_
  iintro ⟨Hloc, Hrest⟩
  isplitl [Hloc]
  · irevert Hloc; rw [hcfg]; iintro Hloc
    iapply (OwnLocalSlots_dropGlueRoot_extract_final sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      wit.F_loc cfg wit.llbcLoc Ω hget)
    iexact Hloc
  · iexact Hrest

theorem CharonStateInterpBody_storageLive_skip
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {x : LocalId} {τ_d τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hget : Ω.getLocal? x = some (.dead τ_d))
    (hty : sc.localTy? x = some τ_x) (hpty : sc.localPty? x = some pty)
    (hskip : Bool.or (x == 0) (decide (x ≤ sc.argCount)) = true)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc
        (Ω.storageLive x τ_x) ∗
      CharonStateRestExceptLocals sc γt fr Ω env_exec wit extPin := by
  refine (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit extPin).1.trans ?_
  iintro ⟨Hloc, Hrest⟩
  isplitl [Hloc]
  · iapply (OwnLocalSlots_storageLive_skip sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      wit.F_loc wit.llbcLoc hndg hget hty hpty hskip)
    iexact Hloc
  · iexact Hrest

theorem CharonStateInterpBody_storageLive_fresh
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) {fr fr' : StackFrame (BasicMem T)}
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {x : LocalId} {τ_d τ_x : SymTy} {pty : PolyTyId}
    {id : AllocId} {ba : Address} {sz : Size} {al : Align} {rty : ResolvedTy}
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hget : Ω.getLocal? x = some (.dead τ_d))
    (hty : sc.localTy? x = some τ_x) (hpty : sc.localPty? x = some pty)
    (hns : Bool.or (x == 0) (decide (x ≤ sc.argCount)) = false)
    (hres : sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hpos : 0 < ba) (hal : al.isAligned ba = true)
    (hinb : SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true)
    (hpres : ∀ y, y ≠ x → FramePreservesLocal fr fr' y)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin -∗
      localPlace T fr' x id ba rty.ty sz al -∗
      locOwn (GF := GF) γf (.alloc id) pty .bot -∗
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr'
        sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc
        (Ω.storageLive x τ_x) ∗
      CharonStateRestExceptLocals sc γt fr Ω env_exec wit extPin := by
  iintro Hbody #Hloc' Hown
  icases (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit extPin).1 $$ Hbody with ⟨Hloc, Hrest⟩
  isplitl [Hloc Hown]
  · iapply (OwnLocalSlots_storageLive_fresh sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf
      wit.F_loc wit.llbcLoc hndg hget hty hpty hns hres hlay hpos hal hinb hpres)
      $$ Hloc Hloc' Hown
  · iexact Hrest

theorem CharonStateInterpBody_storageDead_skip_acc
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {x : LocalId} {τ_x τ_d : SymTy} {pty : PolyTyId} {v_sym : SymVal}
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hget : Ω.getLocal? x = some (.live v_sym))
    (hkill : Ω.killLocal x τ_d = some Ω')
    (hty : sc.localTy? x = some τ_x) (hpty : sc.localPty? x = some pty)
    (hskip : Bool.or (x == 0) (decide (x ≤ sc.argCount)) = true)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      (∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
        ⌜sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          0 < ba ∧ al.isAligned ba = true ∧
          SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        localPlace T fr x id ba rty.ty sz al ∗
        locOwn (GF := GF) γf (.alloc id) pty (wit.llbcLoc x) ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_loc x) v_sym τ_x (wit.llbcLoc x) ∗
        (locOwn (GF := GF) γf (.alloc id) pty .bot -∗
          OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
            sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot?
            (fun y => if y = x then .bot else wit.llbcLoc y) Ω')) ∗
      CharonStateRestExceptLocals sc γt fr Ω env_exec wit extPin := by
  refine (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit extPin).1.trans ?_
  iintro ⟨Hloc, Hrest⟩
  isplitl [Hloc]
  · iapply (OwnLocalSlots_storageDead_skip_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      wit.F_loc wit.llbcLoc hndg hget hkill hty hpty hskip)
    iexact Hloc
  · iexact Hrest

theorem CharonStateInterpBody_storageDead_deinit_acc
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {x : LocalId} {τ_x τ_d : SymTy} {pty : PolyTyId} {v_sym : SymVal}
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hget : Ω.getLocal? x = some (.live v_sym))
    (hkill : Ω.killLocal x τ_d = some Ω')
    (hty : sc.localTy? x = some τ_x) (hpty : sc.localPty? x = some pty)
    (hns : Bool.or (x == 0) (decide (x ≤ sc.argCount)) = false)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      (∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
        ⌜sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          0 < ba ∧ al.isAligned ba = true ∧
          SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        localPlace T fr x id ba rty.ty sz al ∗
        locOwn (GF := GF) γf (.alloc id) pty (wit.llbcLoc x) ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_loc x) v_sym τ_x (wit.llbcLoc x) ∗
        (∀ fr' : StackFrame (BasicMem T),
          ⌜fr'.locals.get ⟨mkName x⟩ = none ∧ ∀ y, y ≠ x → FramePreservesLocal fr fr' y⌝ -∗
          OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr'
            sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot?
            (fun y => if y = x then .bot else wit.llbcLoc y) Ω')) ∗
      CharonStateRestExceptLocals sc γt fr Ω env_exec wit extPin := by
  refine (CharonStateInterpBody_split_locals sc γt γf fr Ω env_exec wit extPin).1.trans ?_
  iintro ⟨Hloc, Hrest⟩
  isplitl [Hloc]
  · iapply (OwnLocalSlots_storageDead_deinit_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      wit.F_loc wit.llbcLoc hndg hget hkill hty hpty hns)
    iexact Hloc
  · iexact Hrest

theorem CharonStateInterpBody_alloc_anon
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (_γf : GName) (_fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {u : LLBC.Unnamed} (v_sym : SymVal) (τ_u : SymTy) (F_u : BorShrFracMap) (v_llbc : LLBCVal)
    (hnone : Ω.getAnon? u = none) :
    OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_u v_sym τ_u v_llbc -∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω -∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
        (fun w => if w = u then some τ_u else wit.anonTy? w)
        (fun w => if w = u then F_u else wit.F_anon w)
        (fun w => if w = u then v_llbc else wit.llbcAnon w)
        (Ω.setAnon u v_sym) :=
  OwnAnonSlots_alloc_ext sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon
    Ω v_sym τ_u F_u v_llbc hnone

theorem CharonStateInterpBody_focus_anon
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (_γf : GName) (_fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {u : LLBC.Unnamed} {v_sym : SymVal} (hsome : Ω.getAnon? u = some v_sym) :
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ⊢@{IProp GF}
      ∃ τ_u : SymTy,
        ⌜wit.anonTy? u = some τ_u⌝ ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u) v_sym τ_u (wit.llbcAnon u) ∗
        (∀ (v_sym' : SymVal) (v_llbc' : LLBCVal) (F_u' : BorShrFracMap),
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_u' v_sym' τ_u v_llbc' -∗
          OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy?
            (fun w => if w = u then F_u' else wit.F_anon w)
            (fun w => if w = u then v_llbc' else wit.llbcAnon w)
            (Ω.setAnon u v_sym')) :=
  OwnAnonSlots_focus_val sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hsome

theorem CharonStateInterpBody_erase_anon
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (_γf : GName) (_fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {u : LLBC.Unnamed} {v_sym : SymVal} (hsome : Ω.getAnon? u = some v_sym) :
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ⊢@{IProp GF}
      ∃ τ_u : SymTy,
        ⌜wit.anonTy? u = some τ_u⌝ ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u) v_sym τ_u (wit.llbcAnon u) ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.eraseAnon u) :=
  OwnAnonSlots_erase_plain sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hsome

/-! ## Section 4: Ledgers (`SymHole` & `Abs`), `LoanPlaceBounds`, & Unsized Array Pin -/

theorem CharonStateInterpBody_endShrLoan_extract
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (_γf : GName) (_fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {ℓ_root : LLBC.Loan} (hosted : SymHoleHostedLoanShr Ω ℓ_root)
    (hno : ¬ Ω.containsBorrowShrRes ℓ_root) (E F_na : CoPset) (hsub : ↑syncN ⊆ E) :
    wit.ledger.inv ⊢@{IProp GF}
      ∃ (e : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
          wit.F_loc wit.F_anon wit.F_abs wit.complSyms)
        (rem : List (LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
          wit.F_loc wit.F_anon wit.F_abs wit.complSyms)),
        ⌜e.ℓ_root = ℓ_root ∧ (rem.map LocalShrLoanLedgerEntry.ℓ_root).Nodup ∧
          (∀ e' ∈ rem, e'.ℓ_root ≠ ℓ_root) ∧
          (∀ ℓ', ℓ' ≠ ℓ_root → SymHoleHostedLoanShr Ω ℓ' → ∃ e' ∈ rem, e'.ℓ_root = ℓ')⌝ ∗
        ([∗list] x ∈ rem, x.retTok) ∗
        ((e.ℓ_phys ↦addr e.place) -∗ NaPool γt F_na -∗
          |={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' e.pin.valLlbc⌝ ∗
            ownValPlace sc.env.hκ.toInstCtx γt e.place e.polyTy v' ∗
            (if e.pin.ownsSnap then e.ownSnapRel v' else emp) ∗
            NaPool γt F_na) :=
  LocalShrLoanLedger_endShrLoan_extract wit.ledger hosted hno E F_na hsub

theorem CharonStateInterpBody_activateResBor_extract
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (_γf : GName) (_fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {ℓ_root : LLBC.Loan} (hosted : SymHoleHostedLoanShr Ω ℓ_root)
    (hnoShr : ¬ SymStateContainsBorrowShr Ω ℓ_root) (E F_na : CoPset) (hsub : ↑syncN ⊆ E) :
    wit.ledger.inv ⊢@{IProp GF}
      ∃ (e : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
          wit.F_loc wit.F_anon wit.F_abs wit.complSyms)
        (rem : List (LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
          wit.F_loc wit.F_anon wit.F_abs wit.complSyms)),
        ⌜e.ℓ_root = ℓ_root ∧ (rem.map LocalShrLoanLedgerEntry.ℓ_root).Nodup ∧
          (∀ e' ∈ rem, e'.ℓ_root ≠ ℓ_root) ∧
          (∀ ℓ', ℓ' ≠ ℓ_root → SymHoleHostedLoanShr Ω ℓ' → ∃ e' ∈ rem, e'.ℓ_root = ℓ')⌝ ∗
        ([∗list] x ∈ rem, x.retTok) ∗
        (∀ (F_bor : BorShrFracMap) (ty_b : SymTy) (ρ : RegionVar) (innerTy : SymTy)
           (v_res_llbc : LLBCVal),
          ⌜stateResOnlyFracSum wit.S.ownsSnapFn Ω wit.L wit.F_loc wit.F_anon wit.F_abs e.ℓ_phys =
              optQpVal (F_bor.get? [] ℓ_root)⌝ -∗
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_bor (.borrowRes ℓ_root ty_b)
            (.ref ρ innerTy .Mut) v_res_llbc -∗
          (e.ℓ_phys ↦addr e.place) -∗ NaPool γt F_na -∗
          |={E}=> ∃ (ℓ_w : LLBC.Loan) (v' : LLBCVal),
            ⌜ShareRel v' e.pin.valLlbc ∧ v_res_llbc = .borrowRes ℓ_w⌝ ∗
            (⌜ℓ_w = e.ℓ_phys ∧ (isUnsizedTarget sc.env innerTy = true → ∀ vs, e.pin.valLlbc ≠ .array vs)⌝ ∨
              ⌜isUnsizedTarget sc.env innerTy = true⌝ ∗
                ∃ (p_thin p_wide : MrPlace) (N : Nat),
                  (e.ℓ_phys ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
                  ⌜p_thin.ptr.metadata = none ∧
                    p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                    p_wide.aligned = p_thin.aligned ∧
                    (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
                    (∃ vs, e.pin.valLlbc = .array vs ∧ vs.length = N)⌝) ∗
            ownValPlace sc.env.hκ.toInstCtx γt e.place e.polyTy v' ∗
            (if e.pin.ownsSnap then e.ownSnapRel v' else emp) ∗
            NaPool γt F_na) :=
  LocalShrLoanLedger_activateResBor_extract wit.ledger hosted hnoShr E F_na hsub

theorem CharonStateInterpBody_absLedger_extract
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (_γf : GName) (_fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {ℓ_root : LLBC.Loan} (hosted : AbsHostedLoanShr Ω ℓ_root)
    (hno : ¬ Ω.containsBorrowShrRes ℓ_root)
    (hsymB : SymBShrReachableShadowed sc.env.krate (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ))
      Ω wit.Γ_symB id wit.F_abs ℓ_root ℓ_root wit.complSyms)
    (hcanc0 : wit.callShrBag.cancelledFracSym ℓ_root = 0 := by rfl) :
    wit.absLedger.inv ⊢@{IProp GF}
      ∃ (e : AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω
          wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym)
        (rem : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω
          wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym)),
        ⌜e.ℓ_root = ℓ_root ∧ e.q_ret = some e.q_tot ∧
          (rem.map AbsShrLoanLedgerEntry.ℓ_root).Nodup ∧
          (∀ e' ∈ rem, e'.ℓ_root ≠ ℓ_root) ∧
          (∀ ℓ', ℓ' ≠ ℓ_root → AbsHostedLoanShr Ω ℓ' → ∃ e' ∈ rem, e'.ℓ_root = ℓ')⌝ ∗
        e.retTok ∗ ([∗list] x ∈ rem, x.retTok) :=
  wit.absLedger.extract_of_not_containsBorrowShrRes hosted hno hsymB hcanc0

theorem CharonStateInterpBody_loanPlaceBounds_lookup
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {ℓ_phys : LLBC.Loan} {ty_mr : _root_.MiniRust.Ty} {p : MrPlace}
    (hget : wit.loanTy? ℓ_phys = some ty_mr)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin -∗
      (ℓ_phys ↦addr p) -∗
      (⌜p.aligned = true⌝ ∗ PlaceInboundsForTy T ty_mr p) ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17, H18, #Hlb, H20⟩ #Haddr
  ihave #Hinb := (LoanPlaceBounds.lookup (GF := GF) hget) $$ Hlb Haddr
  isplitr; { iexact Hinb }
  · iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 Hlb H20

theorem CharonStateInterpBody_loanPlaceBounds_insert
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (ℓ₀ : LLBC.Loan) (ty₀ : _root_.MiniRust.Ty) (p₀ : MrPlace) (hal : p₀.aligned = true)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin -∗
      (ℓ₀ ↦addr p₀) -∗
      PlaceInboundsForTy T ty₀ p₀ -∗
      CharonStateInterpBody sc γt γf fr Ω env_exec
        { wit with loanTy? := fun ℓ => if ℓ == ℓ₀ then some ty₀ else wit.loanTy? ℓ } extPin := by
  unfold CharonStateInterpBody
  iintro ⟨H1, H2, H3, %⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, hp6, c11⟩, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17, H18, #Hlb, H20⟩ #Haddr #Hinb
  ihave #Hlb' := (LoanPlaceBounds.insert (GF := GF) ℓ₀ ty₀ p₀ hal) $$ Hlb Haddr Hinb
  iframe H1 H2 H3 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 Hlb' H20
  ipureintro; exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, ⟨hp6.1, hp6.2, hp6.3, hp6.4, hp6.5⟩, c11⟩

mutual
  private theorem osl_anonValMutPayloads_congr_U {krate : Crate} {fd : FunDecl}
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
      exact osl_anonValMutPayloads_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl v τ_in v_llbc
    | v, .box τ_in, _ => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases hv : v with
      | box w => exact osl_anonValMutPayloads_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl w τ_in _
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
      | tuple vs => exact osl_anonValMutPayloadsList_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl vs τs _
      | _ => try dsimp only; exact .rfl
    | v, .adt id rs ts cs trs, _ => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases hv : v with
      | tuple vs =>
        dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => exact .rfl | some fTys =>
          exact osl_anonValMutPayloadsList_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl vs fTys _
      | variant tyId vid disc vs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | none => exact .rfl | some vTys =>
            exact osl_anonValMutPayloadsList_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl vs vTys _
        · exact .rfl
      | _ => try dsimp only; exact .rfl
    | v, .array elemTy _, _ | v, .slice elemTy, _ => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases hv : v with
      | array _ es | slice _ es =>
        exact osl_anonValMutPayloadsList_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl es (es.map fun _ => elemTy) _
      | _ => try dsimp only; exact .rfl
    | _, .scalar _, _ | _, .rawPtr _ _, _ | _, .fnPtr _ _, _
    | _, .fnDef _ _, _ | _, .typeVar _, _ | _, .traitType _ _, _ | _, .never, _ => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  termination_by v τ => (sizeOf v, sizeOf τ)
  decreasing_by
    all_goals try rw [hv]
    all_goals simp_wf
    all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

  private theorem osl_anonValMutPayloadsList_congr_U {krate : Crate} {fd : FunDecl}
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
        (osl_anonValMutPayloads_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl v τ (vs_l.headD .unit))
        (osl_anonValMutPayloadsList_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl vs τs vs_l.tail)
    | [], _, _ | _ :: _, [], _ => by
      rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
  termination_by vs _ => (sizeOf vs, 0)
  decreasing_by
    all_goals simp_wf
    all_goals (apply Prod.Lex.left; omega)
end

private theorem osl_anonMutPayloads_congr_U {krate : Crate} {fd : FunDecl}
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
  exact osl_anonValMutPayloads_congr_U env ctx bridge L γt slotRes U₁ U₂ opaqueAdts sglobSig Ω env_exec placePin hsl v _ (llbcAnon u)

theorem CharonStateInterpBody_registerUnsizedLoan_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (ℓ_arr : LLBC.Loan) (len : Nat)
    (harr : ∃ e_arr, hasLoanMutAt Ω ℓ_arr (.array e_arr len))
    (hsl_unsized : ∀ τ_in e_sl, isUnsizedTarget sc.env τ_in = false → sc.env.resolve? τ_in = none →
      ovsStripPatternsCore τ_in ≠ .slice e_sl)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin :
      let U' : LLBC.Loan → Option Nat := fun ℓp => if ℓp == wit.L ℓ_arr then some len else wit.U ℓp
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω wit.L wit.S wit.slotRes U' wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    let U' : LLBC.Loan → Option Nat := fun ℓp => if ℓp == wit.L ℓ_arr then some len else wit.U ℓp
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      CharonStateInterpBody sc γt γf fr Ω env_exec { wit with U := U' } extPin := by
  intro U'
  rcases harr with ⟨e_arr, harr⟩
  unfold CharonStateInterpBody
  iintro ⟨#H1, #H2, #H3, %⟨hwire, hpin_all, ⟨hsr_ready, hsl_disj, hlen_u, hlen_same⟩, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
    #H5, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, Hrest⟩
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, hio, hwu, hru⟩, HdagL⟩
  have hsr' : SlotResEraseCoherent sc.ctx wit.slotRes wit.L U' (· ∈ Ω.allLoans) := by
    refine ⟨hsr.1, fun ℓ e₁ e₂ len' hact heq her hnb a₁ a₂ hU' hlen hcast => ?_⟩
    by_cases hhit : wit.L ℓ = wit.L ℓ_arr
    · have hlen_eq : len' = len := by
        simp only [U', beq_iff_eq.mpr hhit, ↓reduceIte, Option.some.injEq] at hU'; exact hU'.symm
      subst hlen_eq
      cases hU0 : wit.U (wit.L ℓ) with
      | none => exact hsr_ready ℓ e₁ e₂ len' ⟨hact, ℓ_arr, e_arr, len', harr, hhit⟩ hU0 heq her hnb a₁ a₂ hlen hcast
      | some len₀ =>
        have hlen0_eq : len₀ = len' := hlen_u ℓ_arr e_arr len' len₀ harr (hhit ▸ hU0)
        exact hsr.2 ℓ e₁ e₂ len' hact heq her hnb a₁ a₂ (hlen0_eq ▸ hU0) hlen hcast
    · have hU_eq : wit.U (wit.L ℓ) = some len' := by
        dsimp only [U'] at hU'; simp only [beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte] at hU'; exact hU'
      exact hsr.2 ℓ e₁ e₂ len' hact heq her hnb a₁ a₂ hU_eq hlen hcast
  have huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L U' Ω := by
    refine ⟨fun ℓ e₁ e₂ len' hact hU' => hsr_ready ℓ e₁ e₂ len' hact (by
        by_cases hhit : wit.L ℓ = wit.L ℓ_arr
        · simp [U', hhit] at hU'
        · simpa only [U', beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte] using hU'),
      fun ℓ₀ e₀ len₀ hm₀ hU0 => hsl_disj ℓ₀ e₀ len₀ hm₀ (by
        by_cases hhit : wit.L ℓ₀ = wit.L ℓ_arr
        · simp [U', hhit] at hU0
        · simpa only [U', beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte] using hU0),
      fun ℓ e₀ len₀ n hm₀ hU' => by
        by_cases hhit : wit.L ℓ = wit.L ℓ_arr
        · simp only [U', beq_iff_eq.mpr hhit, ↓reduceIte, Option.some.injEq] at hU'
          exact hU'.symm.trans (hlen_same ℓ_arr ℓ e_arr e₀ len len₀ harr hm₀ hhit.symm)
        · have hU0 : wit.U (wit.L ℓ) = some n := by
            dsimp only [U'] at hU'; simp only [beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte] at hU'; exact hU'
          exact hlen_u ℓ e₀ len₀ n hm₀ hU0,
      hlen_same⟩
  have hdag_repack : ([∗list] A ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec := by
    iintro Hlist; unfold InterpAbsDag; isplitr
    · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, hio, hwu, hru⟩
    · iexact Hlist
  ihave Hdag0 := hdag_repack $$ HdagL
  ihave Hdag' := InterpAbsDag_congr_ctx wit.Γ wit.Γ wit.Γ_symB wit.Γ_symB wit.S wit.S
    (fun _ _ => rfl) hsr' (fun A hA ℓ τ hor ⟨e_sl, hsl⟩ => by
      cases hU0 : wit.U (wit.L ℓ_arr) with
      | some len₀ =>
        have hlen_eq : len₀ = len := hlen_u ℓ_arr e_arr len len₀ harr hU0
        by_cases hhit : wit.L ℓ = wit.L ℓ_arr
        · simp [U', hhit, hU0, hlen_eq]
        · simp only [U', beq_false_of_ne hhit, Bool.false_eq_true, ↓reduceIte]
      | none =>
        have hne : wit.L ℓ ≠ wit.L ℓ_arr := by
          rcases hor with hl | ⟨v, hb, hpt⟩
          · exact (hsl_disj ℓ_arr e_arr len harr hU0 A hA).1 ℓ τ e_sl hl hsl
          · exact (hsl_disj ℓ_arr e_arr len harr hU0 A hA).2 ℓ v τ e_sl hb hpt hsl
        simp only [U', beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]) $$ Hdag0
  isplitr; { iexact H1 }
  isplitr; { iexact H2 }
  isplitr; { iexact H3 }
  isplitr; { ipureintro; exact ⟨hwire, hpin_all, huns', hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, ⟨hp6.1, hp6.2, hp6.3, hp6.4, hp6.5⟩, hExtPin hextPin⟩ }
  isplitr; { iexact H5 }
  isplitl [Hloc]; { iexact Hloc }
  isplitl [Han]; { iexact Han }
  isplitl [Hpoly]; { iexact Hpoly }
  isplitl [HanonMut]
  · iapply (osl_anonMutPayloads_congr_U sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U U'
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon hsl_unsized)
    iexact HanonMut
  isplitr; { iexact Hbdp }
  isplitl [Hdag']
  · irevert Hdag'; unfold InterpAbsDag; iintro ⟨%hh, Hl⟩; isplitr; { ipureintro; exact hh }; iexact Hl
  · iexact Hrest

theorem CharonStateInterpBody_registerUnsizedLoan
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (ℓ_arr : LLBC.Loan) (len : Nat)
    (harr : ∃ e_arr, hasLoanMutAt Ω ℓ_arr (.array e_arr len))
    (hsl_unsized : ∀ τ_in e_sl, isUnsizedTarget sc.env τ_in = false → sc.env.resolve? τ_in = none →
      ovsStripPatternsCore τ_in ≠ .slice e_sl) :
    let U' : LLBC.Loan → Option Nat := fun ℓp => if ℓp == wit.L ℓ_arr then some len else wit.U ℓp
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      CharonStateInterpBody sc γt γf fr Ω env_exec { wit with U := U' } :=
  CharonStateInterpBody_registerUnsizedLoan_withExtPin sc γt γf fr Ω env_exec wit ℓ_arr len harr hsl_unsized
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun h => h)

theorem CharonStateInterp_registerUnsizedLoan_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (ℓ_arr : LLBC.Loan) (len : Nat)
    (harr : ∃ e_arr, hasLoanMutAt Ω ℓ_arr (.array e_arr len))
    (hsl_unsized : ∀ τ_in e_sl, isUnsizedTarget sc.env τ_in = false → sc.env.resolve? τ_in = none →
      ovsStripPatternsCore τ_in ≠ .slice e_sl)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extShrRetired,
      ExtRootLoanMapInj sc.ext Ω sc.sglob L →
      UnsizeReadyInv sc.ctx slotRes L U Ω →
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
      extPin Ω L S slotRes (fun ℓp => if ℓp == L ℓ_arr then some len else U ℓp)
        edges ectx F_abs shrReqs extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω env_exec extPin := by
  refine CharonStateInterp_elim fun wit => ?_
  have hpure : CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L ∧
        UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
    unfold CharonStateInterpBody
    iintro ⟨%hwf, %hcoh, %hinj, %hextra, Hrest⟩
    isplitr; { ipureintro; exact ⟨hinj, hextra.2.2.1⟩ }
    isplitr; { ipureintro; exact hwf }
    isplitr; { ipureintro; exact hcoh }
    isplitr; { ipureintro; exact hinj }
    isplitr; { ipureintro; exact hextra }
    iexact Hrest
  refine hpure.trans ?_
  iintro ⟨%⟨hinj, huns⟩, Hb⟩
  iapply (CharonStateInterp_intro _)
  iapply (CharonStateInterpBody_registerUnsizedLoan_withExtPin sc γt γf fr Ω env_exec wit
    ℓ_arr len harr hsl_unsized extPin (hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs
      wit.shrReqs wit.extShrRetired hinj huns))
  iexact Hb

theorem CharonStateInterp_registerUnsizedLoan
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (ℓ_arr : LLBC.Loan) (len : Nat)
    (harr : ∃ e_arr, hasLoanMutAt Ω ℓ_arr (.array e_arr len))
    (hsl_unsized : ∀ τ_in e_sl, isUnsizedTarget sc.env τ_in = false → sc.env.resolve? τ_in = none →
      ovsStripPatternsCore τ_in ≠ .slice e_sl) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω env_exec :=
  CharonStateInterp_registerUnsizedLoan_withExtPin sc γt γf fr Ω env_exec ℓ_arr len harr hsl_unsized
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ h => h)

/-! ## Section 5: Crate-Global (`StaticShrLoanReserve`) & Dynamic `'static` (`DynStaticShrLoanReserve`) Reserves -/

private theorem os_containsSymB_of_ovsAbsEntryContainsSymB (e : AbsProjEntry) (σ : SymId)
    (h : ovsAbsEntryContainsSymB e σ = true) : e.containsSymB σ = true := by
  cases e <;> simp only [ovsAbsEntryContainsSymB, AbsProjEntry.containsSymB] at h ⊢ <;>
    first | exact h | cases h

theorem CharonStateInterpBody_statRes_halve_pinned
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {ℓ : LLBC.Loan} {symTy : SymTy}
    {H_p : HiTyRel T GF Eff pc} {a_p : H_p.HiTy} {w_pin : H_p.ShrWit} {u_pin : LLBCVal}
    (hstat : (Ω.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some symTy) (hpin : wit.S.Pins ℓ H_p a_p w_pin u_pin)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ (q_read : Qp) (wit' : CharonStateWit sc γt Ω env_exec),
        ⌜wit'.L = wit.L ∧ wit'.S = wit.S ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧
          wit'.vals_symB = wit.vals_symB ∧ wit'.U = wit.U ∧ wit'.ectx = wit.ectx ∧
          wit'.edges = wit.edges ∧ wit'.slotRes = wit.slotRes ∧ wit'.shrReqs = wit.shrReqs ∧
          wit'.loanTy? = wit.loanTy? ∧ wit'.extShrRetired = wit.extShrRetired ∧
          wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
          wit'.llbcAnon = wit.llbcAnon ∧ wit'.placePin = wit.placePin ∧
          wit'.extShrLoans = wit.extShrLoans⌝ ∗
        hiLoanShrTok H_p γt q_read ℓ a_p w_pin u_pin ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin := by
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, hp6, c11⟩, #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  icases StaticShrLoanReserve_halve_pinned wit.statRes hstat hpin $$ Hstat with
    ⟨%q_read, %statRes', Htok, Hstat'⟩
  let wit' : CharonStateWit sc γt Ω env_exec := { wit with statRes := statRes' }
  iexists q_read, wit'
  isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ }
  isplitl [Htok]; { iexact Htok }
  isplitr; { ipureintro; exact hwf }
  isplitr; { ipureintro; exact hcoh }
  isplitr; { ipureintro; exact hinj }
  isplitr; { ipureintro; exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, ⟨hp6.1, hp6.2, hp6.3, hp6.4, hp6.5⟩, c11⟩ }
  iframe Hsglob Hloc Han Hpoly HanonMut Hbdp Hdag HshrDag Hbag Hled HabsLed Hstat' Hdyn Hcomp Hlb Hret

theorem os_callShrWandsBag_mono_S {S₁ S₂ : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} (bag : CallShrWandsBag T GF Eff pc S₁ L γt)
    (hmono : ∀ ℓ pin, S₁.get? ℓ = some pin → S₂.get? ℓ = some pin)
    (hret : ∀ w ∈ bag.wands, ∀ p ∈ w.retCollected, (S₁.get? (L p.1)).isSome = true)
    (hpark : ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, (S₁.get? (L p.ℓ_in)).isSome = true) :
    ∃ bag' : CallShrWandsBag T GF Eff pc S₂ L γt,
      (bag.inv ⊢@{IProp GF} bag'.inv) ∧
      (∀ w' ∈ bag'.wands, ∀ p ∈ w'.retCollected, (S₂.get? (L p.1)).isSome = true) ∧
      (∀ w' ∈ bag'.wands, ∀ p ∈ w'.parkedIn, (S₂.get? (L p.ℓ_in)).isSome = true) ∧
      (∀ Γ_symB Γ_symB_free, CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free bag →
        CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free bag') ∧
      (∀ Ω F_abs F_abs_free, CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag →
        CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag') ∧
      (∀ s' ∈ bag'.subpins, ∃ s ∈ bag.subpins, s'.e_half = s.e_half) ∧
      (∀ ℓ_r, bag'.cancelledFracSym ℓ_r = bag.cancelledFracSym ℓ_r) ∧
      bag'.addrPins = bag.addrPins ∧
      (∀ r ∈ bag.relays, ∃ r' ∈ bag'.relays, r'.ℓ_phys = r.ℓ_phys ∧ r'.q_tot = r.q_tot ∧ r'.pin = r.pin) := by
  have hweak : ∀ reqs, InterpAbsLoanShrIn S₂ L γt reqs ⊢@{IProp GF} InterpAbsLoanShrIn S₁ L γt reqs := fun reqs => by
    unfold InterpAbsLoanShrIn; refine BigSepL.bigSepL_mono fun {_} {p} _ => ?_
    cases h1 : S₁.get? (L p.1) with
    | none => iintro _; itrivial
    | some pin => rw [hmono (L p.1) pin h1]
  have hcol_eq : ∀ reqs, (∀ p ∈ reqs, (S₁.get? (L p.1)).isSome = true) →
      InterpAbsLoanShrIn S₁ L γt reqs ⊢@{IProp GF} InterpAbsLoanShrIn S₂ L γt reqs := fun reqs hp => by
    unfold InterpAbsLoanShrIn; refine BigSepL.bigSepL_mono fun {_} {p} hm => ?_
    cases h1 : S₁.get? (L p.1) with
    | none => have h := hp p (List.mem_of_getElem? hm); rw [h1] at h; cases h
    | some pin => rw [hmono (L p.1) pin h1]
  let trW : ∀ w ∈ bag.wands, CallShrRegionWand T GF Eff pc S₂ L γt := fun w hw =>
    { ownerAid := w.ownerAid, retLoans := w.retLoans, retCollected := w.retCollected, parkedIn := w.parkedIn
      held := w.held, inTokensProp := w.inTokensProp
      wand := by
        iintro Hh Hp Hreqs; ihave H1 := w.wand $$ Hh; ihave H2 := H1 $$ Hp
        iapply H2; iapply (hweak w.retLoans); iexact Hreqs
      hinTokens := w.hinTokens.trans (hcol_eq _ fun q hq => by
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact hpark w hw p hp) }
  let trS : SubpinShrParkEntry T GF Eff pc S₁ γt → SubpinShrParkEntry T GF Eff pc S₂ γt := fun s =>
    { σ := s.σ, ℓ_phys_sub := s.ℓ_phys_sub, ℓ_old_phys := s.ℓ_old_phys
      q_old := s.q_old, pin_old := s.pin_old, e_full := s.e_full, e_half := s.e_half
      pin_sub := s.pin_sub, hpin_sub := hmono s.ℓ_phys_sub s.pin_sub s.hpin_sub
      hrecombine := s.hrecombine }
  let trR : CallRelayLedgerEntry T GF Eff pc S₁ L γt → CallRelayLedgerEntry T GF Eff pc S₂ L γt := fun r =>
    { ℓ_root := r.ℓ_root, ℓ_phys := r.ℓ_phys, pin := r.pin, q_ret := r.q_ret, q_tot := r.q_tot
      hL := r.hL, hS := hmono r.ℓ_phys r.pin r.hS }
  let bag' : CallShrWandsBag T GF Eff pc S₂ L γt :=
    { wands := bag.wands.attach.map fun p => trW p.1 p.2
      subpins := bag.subpins.map trS, relays := bag.relays.map trR, addrPins := bag.addrPins }
  have hcanc_eq : ∀ ℓ_r, bag'.cancelledFracSym ℓ_r = bag.cancelledFracSym ℓ_r := fun ℓ_r => by
    unfold CallShrWandsBag.cancelledFracSym CallShrWandsBag.cancelledFracWs; dsimp only [bag']
    congr 1
    suffices h : ∀ (ws : List (CallShrRegionWand T GF Eff pc S₁ L γt))
        (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S₂ L γt),
        (∀ w hw, (tw w hw).parkedIn = w.parkedIn) →
        ((ws.attach.map fun p => tw p.1 p.2).flatMap fun w =>
          w.parkedIn.map fun p => if p.isCancelled && p.ℓ_in == ℓ_r then p.q_in.val else 0) =
        (ws.flatMap fun w =>
          w.parkedIn.map fun p => if p.isCancelled && p.ℓ_in == ℓ_r then p.q_in.val else 0) from
      h bag.wands trW fun _ _ => rfl
    intro ws; induction ws with
    | nil => intro _ _; rfl
    | cons w ws ih =>
      intro tw hp; simp only [List.attach_cons, List.map_cons, List.flatMap_cons, List.map_map, Function.comp_def, hp w (.head _)]
      exact congrArg (_ ++ ·) (ih (fun z hz => tw z (.tail _ hz)) (fun z hz => hp z (.tail _ hz)))
  have hpark_frac_eq : ∀ aid idx, bag'.parkedActiveFracAt aid idx = bag.parkedActiveFracAt aid idx :=
    os_bag_parkedActiveFracAt_congr bag' bag (by
      dsimp only [bag']; rw [List.map_map]
      suffices h : ∀ (ws : List (CallShrRegionWand T GF Eff pc S₁ L γt))
          (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S₂ L γt),
          (∀ w hw, (tw w hw).parkedIn = w.parkedIn) →
          (ws.attach.map fun p => (tw p.1 p.2).parkedIn.map fun q => (q.isCancelled, q.aid, q.idx, q.q_in)) =
            ws.map fun w => w.parkedIn.map fun q => (q.isCancelled, q.aid, q.idx, q.q_in) from
        h bag.wands trW fun _ _ => rfl
      intro ws; induction ws with
      | nil => intro _ _; rfl
      | cons w ws ih =>
        intro tw hp; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hp w (.head _)]
        exact congrArg _ (ih (fun z hz => tw z (.tail _ hz)) (fun z hz => hp z (.tail _ hz))))
  refine ⟨bag', ?_, ?_, ?_, ?_, ?_, ?_, hcanc_eq, rfl,
    fun r hr => ⟨trR r, List.mem_map_of_mem hr, rfl, rfl, rfl⟩⟩
  · unfold CallShrWandsBag.inv; dsimp only [bag']
    refine BI.sep_mono ?_ (BI.sep_mono (by rw [BigSepL.bigSepL_map]; exact BigSepL.bigSepL_mono fun {_} {_} _ => .rfl) .rfl)
    rw [BigSepL.bigSepL_map]
    suffices haux : ∀ (ws : List (CallShrRegionWand T GF Eff pc S₁ L γt))
        (hret_ws : ∀ w ∈ ws, ∀ p ∈ w.retCollected, (S₁.get? (L p.1)).isSome = true)
        (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S₂ L γt),
        (∀ w hw, (tw w hw).held = w.held ∧ (tw w hw).retCollected = w.retCollected) →
        ([∗list] w ∈ ws, w.inv) ⊢@{IProp GF} ([∗list] p ∈ ws.attach, (tw p.1 p.2).inv) from
      haux bag.wands hret trW (fun _ _ => ⟨rfl, rfl⟩)
    intro ws; induction ws with | nil => intro _ _ _; exact .rfl | cons w ws ih =>
      intro hret_ws tw htw; simp only [List.attach_cons]; iintro H
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hw, Hws⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hw]
      · unfold CallShrRegionWand.inv; rw [(htw w (.head _)).1, (htw w (.head _)).2]
        iapply (BI.sep_mono .rfl (hcol_eq w.retCollected (hret_ws w (.head _)))) $$ Hw
      · rw [BigSepL.bigSepL_map]
        iapply (ih (fun z hz => hret_ws z (.tail _ hz)) (fun z hz => tw z (.tail _ hz)) (fun z hz => htw z (.tail _ hz)))
        iexact Hws
  · intro w' hw' p hp; simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
    rcases hw' with ⟨w, hw, rfl⟩; obtain ⟨pin, hpin⟩ := Option.isSome_iff_exists.mp (hret w hw p hp)
    rw [hmono (L p.1) pin (by simpa using hpin)]; rfl
  · intro w' hw' p hp; simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
    rcases hw' with ⟨w, hw, rfl⟩; obtain ⟨pin, hpin⟩ := Option.isSome_iff_exists.mp (hpark w hw p hp)
    rw [hmono (L p.ℓ_in) pin (by simpa using hpin)]; rfl
  · intro Γ_symB Γ_symB_free ⟨hsub, hnd, hsym⟩
    refine ⟨by simp [bag', hsub], by dsimp only [bag', trS]; rw [List.map_map]; exact hnd, fun σ => ⟨fun hno => ?_, fun s' hs' heq => ?_⟩⟩
    · exact (hsym σ).1 fun s hs => hno (trS s) (List.mem_map_of_mem hs)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'; exact (hsym σ).2 s hs heq
  · intro Ω F_abs F_abs_free ⟨hpk, ⟨hndr, hrrel⟩, hloop, hwl⟩
    have hwl' : CallShrWandsBag.WandListWf Ω bag'.wands bag'.relays := by
      have haux : ∀ (ws : List (CallShrRegionWand T GF Eff pc S₁ L γt)) (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S₂ L γt),
          (∀ w hw, (tw w hw).ownerAid = w.ownerAid ∧ (tw w hw).retLoans = w.retLoans ∧
            (tw w hw).retCollected = w.retCollected ∧ (tw w hw).parkedIn = w.parkedIn) →
          CallShrWandsBag.WandListWf Ω ws bag.relays →
          CallShrWandsBag.WandListWf Ω (ws.attach.map fun p => tw p.1 p.2) bag'.relays := by
        intro ws; induction ws with | nil => intro _ _ _; trivial | cons w ws ih =>
          intro tw htw hw_w; obtain ⟨ho, hrl, hrc, hpk_w⟩ := htw w (.head _)
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
          refine ⟨⟨hrl ▸ hw_w.1.1, fun p hp =>
              let ⟨h1, pin, hpin, hsc⟩ := hw_w.1.2 p (hrl ▸ hp)
              ⟨h1, pin, hmono (L p.1) pin hpin, hsc⟩⟩,
            fun p hp w' hw' q hq => by
              rw [List.mem_map] at hw'; rcases hw' with ⟨⟨u, hu⟩, _, rfl⟩
              exact hw_w.2.1 p (hrl ▸ hp) u hu q ((htw u (.tail _ hu)).2.1 ▸ hq),
            fun p hp => ⟨fun q hq => (hw_w.2.2.1 p (hrl ▸ hp)).1 q (hpk_w ▸ hq), fun u hu q hq => by
              rw [List.mem_map] at hu; rcases hu with ⟨⟨u₀, hu₀⟩, _, rfl⟩
              exact (hw_w.2.2.1 p (hrl ▸ hp)).2 u₀ hu₀ q ((htw u₀ (.tail _ hu₀)).2.2.2 ▸ hq)⟩,
            fun p hp hnc => by rw [ho]; exact hw_w.2.2.2.1 p (hpk_w ▸ hp) hnc,
            fun p hp hqc =>
              ⟨(hw_w.2.2.2.2.1 p (hpk_w ▸ hp) hqc).1.elim
                  (fun ⟨A, hA, hid, sn, hsn⟩ => Or.inl ⟨A, hA, hid.trans ho.symm, sn, hsn⟩)
                  (fun ⟨r, hr, h1⟩ => Or.inr ⟨trR r, List.mem_map_of_mem hr, h1⟩),
               fun u hu pr hpr hnc_pr he => by
                 rw [List.mem_map] at hu; rcases hu with ⟨⟨u₀, hu₀⟩, _, rfl⟩
                 exact (htw u₀ (.tail _ hu₀)).1.trans
                   (((hw_w.2.2.2.2.1 p (hpk_w ▸ hp) hqc).2 u₀ hu₀ pr ((htw u₀ (.tail _ hu₀)).2.1 ▸ hpr) ((htw u₀ (.tail _ hu₀)).2.2.1 ▸ hnc_pr) he).trans ho.symm)⟩,
            hrc ▸ hw_w.2.2.2.2.2.1, hrl ▸ hrc ▸ hw_w.2.2.2.2.2.2.1,
            fun p hp hnc => (hw_w.2.2.2.2.2.2.2.1 p (hrl ▸ hp) (hrc ▸ hnc)).elim
              (fun ⟨A, hA, hid, sn, hsn⟩ => Or.inl ⟨A, hA, hid.trans ho.symm, sn, hsn⟩)
              (fun ⟨r, hr, h1, h2⟩ => Or.inr ⟨trR r, List.mem_map_of_mem hr, h1, h2⟩),
            ih (fun z hz => tw z (.tail _ hz)) (fun z hz => htw z (.tail _ hz)) hw_w.2.2.2.2.2.2.2.2⟩
      exact haux bag.wands trW (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) hwl
    refine ⟨fun w' hw' p hp hnc => ?_, ⟨by dsimp only [bag', trR]; rw [List.map_map]; exact hndr, fun r' hr' => ?_⟩, fun A hA => ?_, hwl'⟩
    · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
      rcases hw' with ⟨w, hw, rfl⟩; exact hpk w hw p hp hnc
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      obtain ⟨hnc, hsm⟩ := hrrel r hr
      exact ⟨hnc, by dsimp only [trR]; rw [hcanc_eq r.ℓ_root]; exact hsm⟩
    · obtain ⟨hnp, hl1, hl2, hAloop⟩ := hloop A hA
      refine ⟨hnp, hl1, hl2, fun idx e he => ?_⟩; have h0 := hAloop idx e he
      cases e with
      | borrowShr ℓ_in _ =>
        refine ⟨fun w' hw' p hp => ?_, ?_⟩
        · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
          rcases hw' with ⟨w, hw, rfl⟩; exact h0.1 w hw p hp
        · rw [hpark_frac_eq A.id idx]; exact h0.2
      | _ => exact h0
  · intro s' hs'; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'; exact ⟨s, hs, rfl⟩

theorem CharonStateInterpBody_statRes_lookup_or_pin_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {ℓ : LLBC.Loan} {symTy : SymTy} (hstat : (Ω.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some symTy)
    (hlit : ∀ eg ∈ sc.sglob.entries, eg.staticLoan = ℓ → ∃ gName vaultN, eg.backing = .literal gName vaultN)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ S' : ShrLoanPin T GF Eff pc,
      (∀ ℓ', ℓ' ≠ ℓ → S'.get? ℓ' = wit.S.get? ℓ') →
      (∀ ℓ' pin', wit.S.get? ℓ' = some pin' → S'.get? ℓ' = some pin') →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω wit.L S' wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      |={⊤}=> ∃ (S' : ShrLoanPin T GF Eff pc) (eg : StaticGlobalEntry T GF Eff pc)
        (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_read : Qp)
        (wit' : CharonStateWit sc γt Ω env_exec),
        ⌜wit'.S = S' ∧ eg ∈ sc.sglob.entries ∧ eg.staticLoan = ℓ ∧ eg.symTy = symTy ∧
          wit'.L ℓ = ℓ ∧ S'.Pins ℓ eg.H eg.hiVal w_pin u_pin ∧
          (∀ ℓ', ℓ' ≠ ℓ → S'.get? ℓ' = wit.S.get? ℓ') ∧
          (∀ ℓ' H' a' w' u', wit.S.Pins ℓ' H' a' w' u' → S'.Pins ℓ' H' a' w' u') ∧
          wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
          wit'.U = wit.U ∧ wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧
          wit'.slotRes = wit.slotRes ∧ wit'.shrReqs = wit.shrReqs ∧ wit'.loanTy? = wit.loanTy? ∧
          wit'.extShrRetired = wit.extShrRetired ∧
          wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
          wit'.llbcAnon = wit.llbcAnon ∧ wit'.placePin = wit.placePin ∧
          wit'.Γ_symB_free = wit.Γ_symB_free ∧ wit'.F_abs_free = wit.F_abs_free ∧
          wit'.extShrLoans = wit.extShrLoans⌝ ∗
        hiLoanShrTok eg.H γt q_read ℓ eg.hiVal w_pin u_pin ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin := by
  obtain ⟨x, hx_mem, hx⟩ := wit.statRes.covers ℓ symTy hstat
  have hL_id : wit.L ℓ = ℓ := by
    have hstL := wit.statRes.staticL x hx_mem
    rwa [hx] at hstL
  rcases x with ⟨⟨ℓ₀, τ₀⟩, entry⟩; dsimp only at hx; cases hx
  cases entry with
  | pinned eg hmem hloan hsym w_pin u_pin _ hpin =>
    unfold CharonStateInterpBody
    iintro ⟨%hwf, %hcoh, %hinj, %⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, hp6, c11⟩, #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    icases StaticShrLoanReserve_halve_pinned wit.statRes hstat hpin $$ Hstat with
      ⟨%q_read, %statRes', Htok, Hstat'⟩
    imodintro
    let wit' : CharonStateWit sc γt Ω env_exec := { wit with statRes := statRes' }
    iexists wit.S, eg, w_pin, u_pin, q_read, wit'
    isplitr
    · ipureintro; exact ⟨rfl, hmem, hloan, hsym, hL_id, hpin, (fun _ _ => rfl), fun _ _ _ _ _ h => h,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    isplitl [Htok]; { iexact Htok }
    isplitr; { ipureintro; exact hwf }
    isplitr; { ipureintro; exact hcoh }
    isplitr; { ipureintro; exact hinj }
    isplitr; { ipureintro; exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, ⟨hp6.1, hp6.2, hp6.3, hp6.4, hp6.5⟩, c11⟩ }
    iframe Hsglob Hloc Han Hpoly HanonMut Hbdp Hdag HshrDag Hbag Hled HabsLed Hstat' Hdyn Hcomp Hlb Hret
  | unmaterialized eg₀ _ _ _ hunp =>
    unfold CharonStateInterpBody
    iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
      #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
    have hdag_repack : ([∗list] A ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec := by
      iintro Hlist; unfold InterpAbsDag; isplitr
      · ipureintro; exact ⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩
      · iexact Hlist
    ihave Hdag0 := hdag_repack $$ HdagL
    have hne_pin : ∀ {ℓ'}, (wit.S.get? (wit.L ℓ')).isSome = true → wit.L ℓ' ≠ ℓ := fun hp heq => by
      rw [heq, hunp] at hp; cases hp
    have hloc_fr : ∀ x v, Ω.getLocal? x = some (.live v) → ∀ ℓ', wit.L ℓ' = ℓ →
        v.containsLoanShr ℓ' = false ∧ v.containsBorrowShrRes ℓ' = false := fun x v hx ℓ' heq =>
      ⟨Bool.eq_false_iff.mpr fun h => hne_pin (hpin_all.1 x v hx ℓ' (Or.inl h)) heq,
       Bool.eq_false_iff.mpr fun h => hne_pin (hpin_all.1 x v hx ℓ' (Or.inr h)) heq⟩
    have han_fr : ∀ u v, Ω.getAnon? u = some v → ∀ ℓ', wit.L ℓ' = ℓ →
        v.containsLoanShr ℓ' = false ∧ v.containsBorrowShrRes ℓ' = false := fun u v hu ℓ' heq =>
      ⟨Bool.eq_false_iff.mpr fun h => hne_pin (hpin_all.2.1 u v hu ℓ' (Or.inl h)) heq,
       Bool.eq_false_iff.mpr fun h => hne_pin (hpin_all.2.1 u v hu ℓ' (Or.inr h)) heq⟩
    have habs_fr : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ ℓ',
        (e.containsLoanShr ℓ' = true ∨ e.containsBorrowShrRes ℓ' = true) → wit.L ℓ' ≠ ℓ :=
      fun A hA e he ℓ' hlr => hne_pin (hpin_all.2.2.1 A hA e he ℓ' hlr)
    have hsb_fr : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
        (∀ ℓ', wit.L ℓ' = ℓ → e.valSym.containsBorrowShrRes ℓ' = false) ∧
        (∀ ℓ', wit.L ℓ' = ℓ → e.inner.containsLoanShr ℓ' = false ∧ e.inner.containsBorrowShrRes ℓ' = false) := fun σ e hc hg =>
      ⟨fun ℓ' heq => Bool.eq_false_iff.mpr fun h => hne_pin ((hpin_all.2.2.2.1 σ e hc hg).1 ℓ' h) heq,
       fun ℓ' heq =>
        ⟨Bool.eq_false_iff.mpr fun h => hne_pin ((hpin_all.2.2.2.1 σ e hc hg).2 ℓ' (Or.inl h)) heq,
         Bool.eq_false_iff.mpr fun h => hne_pin ((hpin_all.2.2.2.1 σ e hc hg).2 ℓ' (Or.inr h)) heq⟩⟩
    have hled_fr : ∀ e ∈ wit.ledger.entries, ∀ ℓ', wit.L ℓ' = ℓ →
        e.snap.containsLoanShr ℓ' = false ∧ e.snap.containsBorrowShrRes ℓ' = false := fun e he ℓ' heq =>
      ⟨Bool.eq_false_iff.mpr fun h => hne_pin (hpin_all.2.2.2.2 e.snap (List.mem_map_of_mem he) ℓ' (Or.inl h)) heq,
       Bool.eq_false_iff.mpr fun h => hne_pin (hpin_all.2.2.2.2 e.snap (List.mem_map_of_mem he) ℓ' (Or.inr h)) heq⟩
    imod (StaticShrLoanReserve_lookup_or_pin wit.statRes hstat (fun _ => hlit)) $$
      [Hstat] with ⟨%S', %eg, %w_pin, %u_pin, %q_read, %statRes', %⟨hmem, rfl, hsym, hpin', hS'_ne, hS'_mono⟩, Htok, Hstat'⟩
    · iframe Hsglob Hstat
    have hS_snap : ∀ ℓ', wit.L ℓ' ≠ eg.staticLoan → S'.get? (wit.L ℓ') = wit.S.get? (wit.L ℓ') :=
      fun _ hne => hS'_ne _ hne
    have hloc_S : ∀ x v, Ω.getLocal? x = some (.live v) →
        ∀ ℓ', (v.containsLoanShr ℓ' = true ∨ v.containsBorrowShrRes ℓ' = true) →
          S'.get? (wit.L ℓ') = wit.S.get? (wit.L ℓ') := fun x v hx ℓ' hlr =>
      hS_snap ℓ' fun heq => by
        have hf := hloc_fr x v hx ℓ' heq
        rcases hlr with h1 | h2
        · rw [hf.1] at h1; cases h1
        · rw [hf.2] at h2; cases h2
    have han_S : ∀ u v, Ω.getAnon? u = some v →
        ∀ ℓ', (v.containsLoanShr ℓ' = true ∨ v.containsBorrowShrRes ℓ' = true) →
          S'.get? (wit.L ℓ') = wit.S.get? (wit.L ℓ') := fun u v hu ℓ' hlr =>
      hS_snap ℓ' fun heq => by
        have hf := han_fr u v hu ℓ' heq
        rcases hlr with h1 | h2
        · rw [hf.1] at h1; cases h1
        · rw [hf.2] at h2; cases h2
    have habs_S : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ ℓ',
        (e.containsLoanShr ℓ' = true ∨ e.containsBorrowShrRes ℓ' = true) →
          S'.get? (wit.L ℓ') = wit.S.get? (wit.L ℓ') := fun A hA e he ℓ' hlr =>
      hS_snap ℓ' (habs_fr A hA e he ℓ' hlr)
    have hsb_ext : ∀ P : SymId → Prop,
        (∀ σ e, P σ → wit.Γ_symB.get? σ = some e →
          (∀ ℓ', wit.L ℓ' = eg.staticLoan → e.valSym.containsBorrowShrRes ℓ' = false) ∧
          (∀ ℓ', wit.L ℓ' = eg.staticLoan → e.inner.containsLoanShr ℓ' = false ∧ e.inner.containsBorrowShrRes ℓ' = false)) →
        ∀ σ entry, P σ → wit.Γ_symB.get? σ = some entry →
          (∀ ℓ', (entry.valSym.containsLoan ℓ' = true ∨ entry.inner.containsLoan ℓ' = true) → wit.L ℓ' = wit.L ℓ') ∧
          (∀ σ', (entry.valSym.containsSym σ' = true ∨ entry.inner.containsPlainSym σ' = true) → wit.Γ.get? σ' = wit.Γ.get? σ') ∧
          (∀ ℓ', (entry.valSym.containsLoanShr ℓ' = true ∨ entry.valSym.containsBorrowShrRes ℓ' = true ∨
              entry.inner.containsLoanShr ℓ' = true ∨ entry.inner.containsBorrowShrRes ℓ' = true) →
            S'.get? (wit.L ℓ') = wit.S.get? (wit.L ℓ')) := fun P hP σ entry hs hg =>
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun ℓ' hlr => by
        apply hS_snap; intro heq
        rcases hlr with h1 | h2 | h3 | h4
        · have hl := os_containsLoanShr_imp_hasLoans_false entry.noLoans ℓ'; rw [hl] at h1; cases h1
        · have hb := (hP σ entry hs hg).1 ℓ' heq; rw [hb] at h2; cases h2
        · have hf := (hP σ entry hs hg).2 ℓ' heq; rw [hf.1] at h3; cases h3
        · have hf := (hP σ entry hs hg).2 ℓ' heq; rw [hf.2] at h4; cases h4⟩
    have ho_eq_val : ∀ v : SymVal,
        (∀ ℓ', wit.L ℓ' = eg.staticLoan → v.containsLoanShr ℓ' = false) →
        ∀ ℓ', v.containsLoanShr ℓ' = true → S'.ownsSnapFn (wit.L ℓ') = wit.S.ownsSnapFn (wit.L ℓ') :=
      fun v hv ℓ' hc => by
        have hne : wit.L ℓ' ≠ eg.staticLoan := fun heq => by rw [hv ℓ' heq] at hc; cases hc
        simp [ShrLoanPin.ownsSnapFn, hS_snap ℓ' hne]
    have ho_eq_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ ℓ',
        e.containsLoanShr ℓ' = true → S'.ownsSnapFn (wit.L ℓ') = wit.S.ownsSnapFn (wit.L ℓ') :=
      fun A hA e he ℓ' hc => by
        have hne : wit.L ℓ' ≠ eg.staticLoan := habs_fr A hA e he ℓ' (Or.inl hc)
        simp [ShrLoanPin.ownsSnapFn, hS_snap ℓ' hne]
    have hphys_gen : ∀ (o₁ o₂ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) ℓ_phys,
        (∀ v : SymVal, (∀ ℓ', wit.L ℓ' = eg.staticLoan → v.containsLoanShr ℓ' = false) →
          ∀ ℓ', v.containsLoanShr ℓ' = true → o₁ (L₀ ℓ') = o₂ (L₀ ℓ')) →
        (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ ℓ', e.containsLoanShr ℓ' = true → o₁ (L₀ ℓ') = o₂ (L₀ ℓ')) →
        stateShrFracSumPhys o₁ sc.env.krate Ω wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_phys wit.complSyms =
        stateShrFracSumPhys o₂ sc.env.krate Ω wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_phys wit.complSyms := by
      intro o₁ o₂ L₀ ℓ_phys hv_eq ha_eq; unfold stateShrFracSumPhys
      have hloc : (Ω.locals.toList.map (fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o₁ L₀ (wit.F_loc p.1) ℓ_phys v + valSymBShrFracSum o₁ wit.Γ_symB L₀ ℓ_phys v)).sum =
          (Ω.locals.toList.map (fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o₂ L₀ (wit.F_loc p.1) ℓ_phys v + valSymBShrFracSum o₂ wit.Γ_symB L₀ ℓ_phys v)).sum := by
        refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, s⟩ hm => ?_
        cases s with | dead _ => rfl | live v =>
          have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm; dsimp only
          rw [os_valShrFracSum_congr_ownsSnap _ _ L₀ (wit.F_loc x) ℓ_phys v (hv_eq v fun ℓ' h => (hloc_fr x v hx ℓ' h).1),
              os_valSymBShrFracSum_congr_ownsSnap _ _ wit.Γ_symB L₀ ℓ_phys v (hv_eq v fun ℓ' h => (hloc_fr x v hx ℓ' h).1)]
      have han : (Ω.anons.toList.map (fun p => valShrFracSum o₁ L₀ (wit.F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum o₁ wit.Γ_symB L₀ ℓ_phys p.2)).sum =
          (Ω.anons.toList.map (fun p => valShrFracSum o₂ L₀ (wit.F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum o₂ wit.Γ_symB L₀ ℓ_phys p.2)).sum := by
        refine os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => ?_
        have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm; dsimp only
        rw [os_valShrFracSum_congr_ownsSnap _ _ L₀ (wit.F_anon u) ℓ_phys v (hv_eq v fun ℓ' h => (han_fr u v hu ℓ' h).1),
            os_valSymBShrFracSum_congr_ownsSnap _ _ wit.Γ_symB L₀ ℓ_phys v (hv_eq v fun ℓ' h => (han_fr u v hu ℓ' h).1)]
      have habs : (Ω.abs.map (fun A => absEntriesShrFracSum o₁ L₀ A.entries (wit.F_abs A.id) ℓ_phys + absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_phys A.entries + absEntriesSymBShrFracSum o₁ wit.Γ_symB L₀ A.entries (wit.F_abs A.id) ℓ_phys)).sum =
          (Ω.abs.map (fun A => absEntriesShrFracSum o₂ L₀ A.entries (wit.F_abs A.id) ℓ_phys + absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_phys A.entries + absEntriesSymBShrFracSum o₂ wit.Γ_symB L₀ A.entries (wit.F_abs A.id) ℓ_phys)).sum := by
        refine os_rat_sum_eq Ω.abs _ _ fun A hA => ?_
        have h1 := os_absEntries_congr_ownsSnap o₁ o₂ wit.Γ_symB L₀ ℓ_phys A.entries (wit.F_abs A.id) (ha_eq A hA)
        rw [h1.1, h1.2.1]
      change ((Ω.locals.toList.map (fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o₁ L₀ (wit.F_loc p.1) ℓ_phys v + valSymBShrFracSum o₁ wit.Γ_symB L₀ ℓ_phys v)).sum +
          (Ω.anons.toList.map (fun p => valShrFracSum o₁ L₀ (wit.F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum o₁ wit.Γ_symB L₀ ℓ_phys p.2)).sum) +
          (Ω.abs.map (fun A => absEntriesShrFracSum o₁ L₀ A.entries (wit.F_abs A.id) ℓ_phys + absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_phys A.entries + absEntriesSymBShrFracSum o₁ wit.Γ_symB L₀ A.entries (wit.F_abs A.id) ℓ_phys)).sum +
          complSymsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_phys wit.complSyms =
        ((Ω.locals.toList.map (fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o₂ L₀ (wit.F_loc p.1) ℓ_phys v + valSymBShrFracSum o₂ wit.Γ_symB L₀ ℓ_phys v)).sum +
          (Ω.anons.toList.map (fun p => valShrFracSum o₂ L₀ (wit.F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum o₂ wit.Γ_symB L₀ ℓ_phys p.2)).sum) +
          (Ω.abs.map (fun A => absEntriesShrFracSum o₂ L₀ A.entries (wit.F_abs A.id) ℓ_phys + absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_phys A.entries + absEntriesSymBShrFracSum o₂ wit.Γ_symB L₀ A.entries (wit.F_abs A.id) ℓ_phys)).sum +
          complSymsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_phys wit.complSyms
      rw [hloc, han, habs]
    have hphys_eq : ∀ ℓ_phys,
        stateShrFracSumPhys S'.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_phys wit.complSyms =
        stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_phys wit.complSyms :=
      fun ℓ_phys => hphys_gen S'.ownsSnapFn wit.S.ownsSnapFn wit.L ℓ_phys ho_eq_val ho_eq_abs
    have hsh_tr : ∀ ℓ_root ℓ_phys,
        RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_root ℓ_phys wit.complSyms →
        RootShrShadowed sc.env.krate S'.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_root ℓ_phys wit.complSyms := by
      intro ℓ_root ℓ_phys ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩
      refine ⟨⟨fun x v hx => ?_, fun u v hu => ?_, fun A hA => ?_, hcp⟩, ⟨fun ℓ_v hne hL => ?_, fun ℓ_v hne hL => ?_⟩⟩
      · rw [os_valSymBShrFracSum_congr_ownsSnap _ _ wit.Γ_symB wit.L ℓ_phys v (ho_eq_val v fun ℓ' h => (hloc_fr x v hx ℓ' h).1)]; exact hl x v hx
      · rw [os_valSymBShrFracSum_congr_ownsSnap _ _ wit.Γ_symB wit.L ℓ_phys v (ho_eq_val v fun ℓ' h => (han_fr u v hu ℓ' h).1)]; exact ha u v hu
      · rw [(os_absEntries_congr_ownsSnap S'.ownsSnapFn wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys A.entries (wit.F_abs A.id) (ho_eq_abs A hA)).2.1]; exact hab A hA
      · rw [show stateShrFracSumSym (fun ℓ => S'.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms =
            stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms from
          hphys_gen (fun ℓ => S'.ownsSnapFn (wit.L ℓ)) (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id ℓ_v ho_eq_val ho_eq_abs]
        exact hs ℓ_v hne hL
      · rw [show stateResOnlyFracSum (fun ℓ => S'.ownsSnapFn (wit.L ℓ)) Ω id wit.F_loc wit.F_anon wit.F_abs ℓ_v =
            stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω id wit.F_loc wit.F_anon wit.F_abs ℓ_v from by
          unfold stateResOnlyFracSum; congr 1
          · congr 1
            · refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, s⟩ hm => ?_
              cases s with | dead _ => rfl | live v =>
                exact os_valResFracSum_congr_ownsSnap _ _ id (wit.F_loc x) ℓ_v v (ho_eq_val v fun ℓ' h => (hloc_fr x v ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm) ℓ' h).1)
            · refine os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm =>
                os_valResFracSum_congr_ownsSnap _ _ id (wit.F_anon u) ℓ_v v (ho_eq_val v fun ℓ' h => (han_fr u v ((Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm) ℓ' h).1)
          · refine os_rat_sum_eq Ω.abs _ _ fun A hA =>
              (os_absEntries_congr_ownsSnap (fun ℓ => S'.ownsSnapFn (wit.L ℓ)) (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ))
                wit.Γ_symB id ℓ_v A.entries (wit.F_abs A.id) (ho_eq_abs A hA)).2.2]
        exact hr ℓ_v hne hL
    obtain ⟨ledger', hLedTrans, hsn_eq, hled_entries⟩ := os_localLedger_transport_full wit.ledger
      (fun e he =>
        have hne_p : e.ℓ_phys ≠ eg.staticLoan := fun hp => by have hS := e.hS; rw [hp, hunp] at hS; cases hS
        { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
          place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap
          ownSnapRel := e.ownSnapRel, hosted := e.hosted, hL := e.hL
          hS := (hS'_ne e.ℓ_phys hne_p).trans e.hS
          hsnap_noLoans := e.hsnap_noLoans, hsnap_noBdp := e.hsnap_noBdp, howns_noBor := e.howns_noBor
          hsum := by rw [hphys_eq e.ℓ_phys]; exact e.hsum
          hshadow := hsh_tr e.ℓ_root e.ℓ_phys e.hshadow, unshareWand := e.unshareWand
          ownSnapToFrac := fun v' => by
            have hsn_in := os_localLedgerEntry_snap_syms_in_state e
            refine (e.ownSnapToFrac v').trans
              (OwnValLoanFrac_congr_ctx sc.env γt (fun _ _ => rfl) (fun _ _ => rfl)
                (fun _ _ => rfl)
                (hsb_ext (fun σ => e.snap.containsSymB σ = true)
                  (fun s e₀ hs₀ hg₀ => hsb_fr s e₀ (Or.inl (hsn_in.2.2 s hs₀)) hg₀))
                (fun ℓ' hlr =>
                  hS_snap ℓ' fun heq => by
                    have hf := hled_fr e he ℓ' heq
                    rcases hlr with h1 | h2
                    · rw [hf.1] at h1; cases h1
                    · rw [hf.2] at h2; cases h2)
                (fun _ _ => rfl)).2 })
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => h)
    have hmonoS : ∀ ℓp, (wit.S.get? ℓp).isSome = true → (S'.get? ℓp).isSome = true := fun ℓp h0 => by
      have hne : ℓp ≠ eg.staticLoan := fun h => by rw [h, hunp] at h0; cases h0
      rwa [hS'_ne ℓp hne]
    have hpin_all' : AllShrRefLoansPinned Ω wit.Γ_symB S' wit.L (ledger'.entries.map (·.snap)) wit.complSyms :=
      hsn_eq ▸ hpin_all.mono_S hmonoS
    have hmonoS_pin : ∀ ℓp pin, wit.S.get? ℓp = some pin → S'.get? ℓp = some pin := fun ℓp pin hp => by
      have hne : ℓp ≠ eg.staticLoan := fun h => by rw [h, hunp] at hp; cases hp
      rwa [hS'_ne ℓp hne]
    obtain ⟨bag', hBagTrans, hbag'_ret, hbag'_park, hbag_sb, hbag_fa, hbag_sub, hbag_canc, hbag_addr, hbag_rel⟩ :=
      os_callShrWandsBag_mono_S wit.callShrBag hmonoS_pin wit.callShrBagRetPinned wit.callShrBagParkedPinned
    obtain ⟨absLedger', hAbsTrans, habs_entries⟩ := wit.absLedger.transport_congr_full
      (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := S') (Ω₂ := Ω)
      (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs)
      (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms) (cancelledSym₂ := bag'.cancelledFracSym)
      (fun _ h => h) (fun e _ => e.hL)
      (fun e _ => (hS'_ne e.ℓ_phys (fun hp => by have hS := e.hS; rw [hp, hunp] at hS; cases hS)).trans e.hS)
      (fun e _ _ => e.hosted) (fun e _ => e.hq_tot)
      (fun e _ => by
        rw [hbag_canc e.ℓ_root]
        exact congrArg (· + _) (hphys_gen (fun ℓ => S'.ownsSnapFn (wit.L ℓ)) (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ))
          id e.ℓ_root ho_eq_val ho_eq_abs))
    have hqret' : ∀ e' ∈ ledger'.entries, e'.q_ret.isSome = true := fun e' he' => by
      obtain ⟨e, he, rfl⟩ := hled_entries e' he'; exact hqret e he
    have hlocSide' : wit.localShrSide.Covers ledger' (some bag'.addrPins) := by
      rw [hbag_addr]
      exact hlocSide.transport_ledger fun e' he' => by
        obtain ⟨e, he, rfl⟩ := hled_entries e' he'
        exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    have habsSide' : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some bag'.addrPins) := by
      rw [hbag_addr]
      exact AbsShrSidecar.Covers.of_addrPins (fun p hp => by
        simp only [List.mem_map] at hp; rcases hp with ⟨e', he', rfl⟩
        obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_entries e' he'
        obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide.lookup (List.mem_map_of_mem he)
        exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩) habsSide.2
    obtain ⟨dynStatRes', hDynTrans⟩ := wit.dynStatRes.transport_congr
      (fun _ _ h _ => h) (fun _ _ _ => rfl)
      (fun p e hm => by
        have hpin_p := e.hpin
        have hne_p : wit.L p.1 ≠ eg.staticLoan := fun heq => by
          have hs_e : (wit.S.get? (wit.L p.1)).isSome = true := by simp [ShrLoanPin.Pins] at hpin_p; rw [hpin_p]; rfl
          rw [heq, hunp] at hs_e; cases hs_e
        unfold ShrLoanPin.Pins at hpin_p ⊢; rw [hS'_ne (wit.L p.1) hne_p]; exact hpin_p)
      (fun p e _ => e.hstat) wit.dynStatRes.statUniq
    have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω wit.Γ wit.Γ_symB S' wit.L env_exec wit.vals_symB wit.extShrLoans :=
      { hcoh with
        pinCoherent := fun ℓ_r sn H_r a_r w_r u_r ⟨h_r, hr_r⟩ hp_r => by
          have hne : wit.L ℓ_r ≠ eg.staticLoan := fun heq => by
            rcases h_r with ⟨x, C⟩ | ⟨u, C⟩
            · simp only [SymHole.read?] at hr_r; cases hx : Ω.getLocal? x <;> simp [hx] at hr_r
              rename_i s; cases s <;> simp at hr_r; rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hr_r
              have hc0 := os_extract_containsLoanShr_false C (.loanShr ℓ_r sn) (hr_r ▸ (hloc_fr x v₀ hx ℓ_r heq).1)
              simp only [SymVal.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc0; exact hc0.1 rfl
            · simp only [SymHole.read?] at hr_r; cases hu : Ω.getAnon? u <;> simp [hu] at hr_r
              rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hr_r
              have hc0 := os_extract_containsLoanShr_false C (.loanShr ℓ_r sn) (hr_r ▸ (han_fr u v₀ hu ℓ_r heq).1)
              simp only [SymVal.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc0; exact hc0.1 rfl
          unfold ShrLoanPin.Pins at hp_r; rw [hS_snap ℓ_r hne] at hp_r
          exact hcoh.pinCoherent ℓ_r sn H_r a_r w_r u_r ⟨h_r, hr_r⟩ hp_r }
    ihave Hdag' := InterpAbsDag_congr_ctx wit.Γ wit.Γ wit.Γ_symB wit.Γ_symB wit.S S'
      (fun _ _ => rfl) hsr_d $$ Hdag0
    have hsub_pin' : ∀ s' ∈ bag'.subpins,
        (∀ ℓ', s'.e_half.valSym.containsBorrowShrRes ℓ' = true → (S'.get? (wit.L ℓ')).isSome = true) ∧
        (∀ ℓ', (s'.e_half.inner.containsLoanShr ℓ' = true ∨ s'.e_half.inner.containsBorrowShrRes ℓ' = true) →
          (S'.get? (wit.L ℓ')).isSome = true) := by
      intro s' hs_m
      obtain ⟨s, hs_old, heq⟩ := hbag_sub s' hs_m
      have hp := wit.callShrSubpinsPinned s hs_old
      rw [heq]
      exact ⟨fun ℓ' h => hmonoS _ (hp.1 ℓ' h), fun ℓ' h => hmonoS _ (hp.2 ℓ' h)⟩
    imodintro
    let wit' : CharonStateWit sc γt Ω env_exec :=
      { wit with
        S := S'
        ledger := ledger'
        callShrBag := bag'
        callShrBagRetPinned := hbag'_ret
        callShrBagParkedPinned := hbag'_park
        callShrSubpinsPinned := hsub_pin'
        absLedger := absLedger'
        statRes := statRes'
        dynStatRes := dynStatRes' }
    have hp6' : CharonPass6Coh sc γt Ω env_exec wit' :=
      { slotResWitSome := hp6.slotResWitSome
        ledgerPolyCompat := fun e' he' => by obtain ⟨e, he, rfl⟩ := hled_entries e' he'; exact hp6.ledgerPolyCompat e he
        absShrAligned := fun A hA ℓ' snap hsn s hs hsr => by
          obtain ⟨h1, hno_sb, htop⟩ := hp6.absShrAligned A hA ℓ' snap hsn s hs hsr
          refine ⟨h1, hno_sb, fun ht => ?_⟩
          obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := htop ht
          refine ⟨c1, c2, c3, c4, c5, c6, fun ℓ₀ hlr₀ => ?_⟩
          dsimp only [wit']
          rw [habs_S A hA (.loanShr ℓ' snap) hsn ℓ₀
            (hlr₀.imp (fun h => by simp [AbsProjEntry.containsLoanShr, h]) (fun h => by simpa [AbsProjEntry.containsBorrowShrRes] using h))]
          exact c7 ℓ₀ hlr₀
        endableFlatMut := hp6.endableFlatMut
        opaqueBagCoh := hp6.opaqueBagCoh }
    iexists S', eg, w_pin, u_pin, q_read, wit'
    isplitr
    · ipureintro; exact ⟨rfl, hmem, rfl, hsym, hL_id, hpin', hS'_ne, hS'_mono,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    isplitl [Htok]; { iexact Htok }
    isplitr; { ipureintro; exact hwf }
    isplitr; { ipureintro; exact hcoh' }
    isplitr; { ipureintro; exact hinj }
    isplitr; { ipureintro; exact ⟨hwire, hpin_all', huns, hsbLeaf, hqret', hlocSide', habsSide',
      hbag_sb wit.Γ_symB wit.Γ_symB_free hsymBFree, hbag_fa Ω wit.F_abs wit.F_abs_free hfAbsFree, hp6',
      hExtPin S' hS'_ne hmonoS_pin hextPin⟩ }
    isplitr; { iexact Hsglob }
    isplitl [Hloc]
    · iapply (OwnLocalSlots_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot?
        wit.llbcLoc Ω (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
        (fun _ _ _ _ _ => rfl)
        (fun x v hx σ entry hs hg =>
          have hh := hsb_ext (fun s => Ω.containsSymB s)
            (fun s e₀ hs₀ hg₀ => hsb_fr s e₀ (Or.inl hs₀) hg₀)
            σ entry (Or.inl ⟨x, v, hx, hs⟩) hg
          ⟨hh.1, hh.2.1, fun ℓ' hlr => (hh.2.2 ℓ' hlr).symm⟩)
        (fun x v hx ℓ' hlr => (hloc_S x v hx ℓ' hlr).symm) (fun _ _ _ _ => rfl)).1
      iexact Hloc
    isplitl [Han]
    · iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon Ω (fun _ _ => rfl)
        (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
        (fun u v hu σ entry hs hg =>
          have hh := hsb_ext (fun s => Ω.containsSymB s)
            (fun s e₀ hs₀ hg₀ => hsb_fr s e₀ (Or.inl hs₀) hg₀)
            σ entry (Or.inr (Or.inl ⟨u, v, hu, hs⟩)) hg
          ⟨hh.1, hh.2.1, fun ℓ' hlr => (hh.2.2 ℓ' hlr).symm⟩)
        (fun u v hu ℓ' hlr => (han_S u v hu ℓ' hlr).symm) (fun _ _ _ _ => rfl)).1
      iexact Han
    isplitl [Hpoly]; { iexact Hpoly }
    isplitl [HanonMut]; { iexact HanonMut }
    isplitr; { iexact Hbdp }
    isplitl [Hdag']
    · irevert Hdag'; unfold InterpAbsDag; iintro ⟨%hh, Hl⟩; isplitr; { ipureintro; exact hh }; iexact Hl
    isplitl [HshrDag]
    · iapply (InterpAbsShrDagEager_congr_ctx (env := sc.env) (L₁ := wit.L) (L₂ := wit.L)
        wit.Γ wit.Γ wit.Γ_symB_free wit.Γ_symB_free wit.S S'
        (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
        (fun A hA e he σ entry hov hg => by
          have hfr_e : (∀ ℓ', wit.L ℓ' = eg.staticLoan → entry.valSym.containsBorrowShrRes ℓ' = false) ∧
              (∀ ℓ', wit.L ℓ' = eg.staticLoan → entry.inner.containsLoanShr ℓ' = false ∧ entry.inner.containsBorrowShrRes ℓ' = false) := by
            by_cases hsub : ∃ s ∈ wit.callShrBag.subpins, s.σ = σ
            · rcases hsub with ⟨s, hs_m, rfl⟩
              have ⟨_, hf_h⟩ := (hsymBFree.2.2 s.σ).2 s hs_m rfl
              rw [hf_h] at hg; cases hg
              have hp_s := wit.callShrSubpinsPinned s hs_m
              refine ⟨fun ℓ' heq => Bool.eq_false_iff.mpr fun h => hne_pin (hp_s.1 ℓ' h) heq,
                fun ℓ' heq =>
                  ⟨Bool.eq_false_iff.mpr fun h => hne_pin (hp_s.2 ℓ' (Or.inl h)) heq,
                   Bool.eq_false_iff.mpr fun h => hne_pin (hp_s.2 ℓ' (Or.inr h)) heq⟩⟩
            · have hf_eq := (hsymBFree.2.2 σ).1 fun s hs_m heq => hsub ⟨s, hs_m, heq⟩
              rw [hf_eq] at hg
              have hc_sb := os_containsSymB_of_ovsAbsEntryContainsSymB e σ hov
              exact hsb_fr σ entry (Or.inl (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc_sb⟩⟩))) hg
          refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun ℓ' hlr => (hS_snap ℓ' fun heq => by
            rcases hlr with h1 | h2 | h3 | h4
            · have hl := os_containsLoanShr_imp_hasLoans_false entry.noLoans ℓ'; rw [hl] at h1; cases h1
            · rw [hfr_e.1 ℓ' heq] at h2; cases h2
            · rw [(hfr_e.2 ℓ' heq).1] at h3; cases h3
            · rw [(hfr_e.2 ℓ' heq).2] at h4; cases h4).symm⟩)
        (fun A hA e he ℓ' hlr => (habs_S A hA e he ℓ' hlr).symm)).1
      iexact HshrDag
    isplitl [Hbag]; { iapply hBagTrans; iexact Hbag }
    isplitl [Hled]; { iapply hLedTrans; iexact Hled }
    isplitl [HabsLed]; { iapply hAbsTrans; iexact HabsLed }
    isplitl [Hstat']; { iexact Hstat' }
    isplitl [Hdyn]; { iapply hDynTrans; iexact Hdyn }
    isplitl [Hcomp]
    · iapply (ComplSymsTokBag_congr_env sc.env.krate γt wit.complSyms (fun _ _ => rfl)
        (fun σ hσ entry hg ℓ' hlr => ⟨rfl, (hS_snap ℓ' fun heq => by
          have hf := hsb_fr σ entry (Or.inr hσ) hg
          rcases hlr with h1 | h2
          · rw [hf.1 ℓ' heq] at h1; cases h1
          · rw [(hf.2 ℓ' heq).2] at h2; cases h2).symm⟩)).1
      iexact Hcomp
    isplitr; { iexact Hlb }; iapply (CharonExtRetInv_congr fun r hr _ => hbag_rel r hr); iexact Hret

theorem CharonStateInterpBody_statRes_lookup_or_pin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {ℓ : LLBC.Loan} {symTy : SymTy} (hstat : (Ω.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some symTy)
    (hlit : ∀ eg ∈ sc.sglob.entries, eg.staticLoan = ℓ → ∃ gName vaultN, eg.backing = .literal gName vaultN) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      |={⊤}=> ∃ (S' : ShrLoanPin T GF Eff pc) (eg : StaticGlobalEntry T GF Eff pc)
        (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_read : Qp)
        (wit' : CharonStateWit sc γt Ω env_exec),
        ⌜wit'.S = S' ∧ eg ∈ sc.sglob.entries ∧ eg.staticLoan = ℓ ∧ eg.symTy = symTy ∧
          wit'.L ℓ = ℓ ∧ S'.Pins ℓ eg.H eg.hiVal w_pin u_pin ∧
          (∀ ℓ', ℓ' ≠ ℓ → S'.get? ℓ' = wit.S.get? ℓ') ∧
          (∀ ℓ' H' a' w' u', wit.S.Pins ℓ' H' a' w' u' → S'.Pins ℓ' H' a' w' u') ∧
          wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
          wit'.U = wit.U ∧ wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧
          wit'.slotRes = wit.slotRes ∧ wit'.shrReqs = wit.shrReqs ∧ wit'.loanTy? = wit.loanTy? ∧
          wit'.extShrRetired = wit.extShrRetired ∧
          wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
          wit'.llbcAnon = wit.llbcAnon ∧ wit'.placePin = wit.placePin ∧
          wit'.Γ_symB_free = wit.Γ_symB_free ∧ wit'.F_abs_free = wit.F_abs_free ∧
          wit'.extShrLoans = wit.extShrLoans⌝ ∗
        hiLoanShrTok eg.H γt q_read ℓ eg.hiVal w_pin u_pin ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' :=
  CharonStateInterpBody_statRes_lookup_or_pin_withExtPin sc γt γf fr Ω env_exec wit hstat hlit
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ h => h)

theorem CharonStateInterp_statRes_lookup_or_pin_with_pins_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {ℓ : LLBC.Loan} {symTy : SymTy}
    (hstat : (Ω.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some symTy)
    (hlit : ∀ eg ∈ sc.sglob.entries, eg.staticLoan = ℓ → ∃ gName vaultN, eg.backing = .literal gName vaultN)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ L S S' slotRes U edges ectx F_abs shrReqs extShrRetired,
      (∀ ℓ', ℓ' ≠ ℓ → S'.get? ℓ' = S.get? ℓ') →
      (∀ ℓ' pin', S.get? ℓ' = some pin' → S'.get? ℓ' = some pin') →
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
      extPin Ω L S' slotRes U edges ectx F_abs shrReqs extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      |={⊤}=> ∃ (wit' : CharonStateWit sc γt Ω env_exec) (eg : StaticGlobalEntry T GF Eff pc)
        (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_read : Qp),
        ⌜eg ∈ sc.sglob.entries ∧ eg.staticLoan = ℓ ∧ eg.symTy = symTy ∧
          wit'.L ℓ = ℓ ∧ wit'.S.Pins ℓ eg.H eg.hiVal w_pin u_pin⌝ ∗
        hiLoanShrTok eg.H γt q_read ℓ eg.hiVal w_pin u_pin ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin := by
  refine CharonStateInterp_elim fun wit =>
    (CharonStateInterpBody_statRes_lookup_or_pin_withExtPin sc γt γf fr Ω env_exec wit hstat hlit
      extPin (hExtPin wit.L wit.S · wit.slotRes wit.U wit.edges wit.ectx wit.F_abs
        wit.shrReqs wit.extShrRetired)).trans ?_
  iintro H; imod H with ⟨%S', %eg, %w_pin, %u_pin, %q_read, %wit', %hm, Htok, Hb⟩
  imodintro; iexists wit', eg, w_pin, u_pin, q_read
  rcases hm with ⟨hS_eq, hmem, hloan, hsym, hL_id, hpin, _⟩
  isplitr; { ipureintro; exact ⟨hmem, hloan, hsym, hL_id, hS_eq ▸ hpin⟩ }
  isplitl [Htok]; { iexact Htok }
  iexact Hb

theorem CharonStateInterp_statRes_lookup_or_pin_with_pins (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {ℓ : LLBC.Loan} {symTy : SymTy}
    (hstat : (Ω.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some symTy)
    (hlit : ∀ eg ∈ sc.sglob.entries, eg.staticLoan = ℓ → ∃ gName vaultN, eg.backing = .literal gName vaultN) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      |={⊤}=> ∃ (wit' : CharonStateWit sc γt Ω env_exec) (eg : StaticGlobalEntry T GF Eff pc)
        (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_read : Qp),
        ⌜eg ∈ sc.sglob.entries ∧ eg.staticLoan = ℓ ∧ eg.symTy = symTy ∧
          wit'.L ℓ = ℓ ∧ wit'.S.Pins ℓ eg.H eg.hiVal w_pin u_pin⌝ ∗
        hiLoanShrTok eg.H γt q_read ℓ eg.hiVal w_pin u_pin ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' :=
  CharonStateInterp_statRes_lookup_or_pin_with_pins_withExtPin sc γt γf fr Ω env_exec hstat hlit
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => h)

theorem CharonStateInterp_statRes_borrowShr_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {ℓ : LLBC.Loan} {symTy : SymTy} (ρ : RegionVar) (innerTy : SymTy)
    (hstat : (Ω.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some symTy)
    (hlit : ∀ eg ∈ sc.sglob.entries, eg.staticLoan = ℓ → ∃ gName vaultN, eg.backing = .literal gName vaultN)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ L S S' slotRes U edges ectx F_abs shrReqs extShrRetired,
      (∀ ℓ', ℓ' ≠ ℓ → S'.get? ℓ' = S.get? ℓ') →
      (∀ ℓ' pin', S.get? ℓ' = some pin' → S'.get? ℓ' = some pin') →
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
      extPin Ω L S' slotRes U edges ectx F_abs shrReqs extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      |={⊤}=> ∃ (wit' : CharonStateWit sc γt Ω env_exec) (eg : StaticGlobalEntry T GF Eff pc)
        (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_read : Qp),
        ⌜eg ∈ sc.sglob.entries ∧ eg.staticLoan = ℓ ∧ eg.symTy = symTy ∧
          wit'.L ℓ = ℓ ∧ wit'.S.Pins ℓ eg.H eg.hiVal w_pin u_pin⌝ ∗
        OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S γt
          (BorShrFracMap.const q_read) (.borrowShr ℓ symTy) (.ref ρ innerTy .Shared) (.borrowShr ℓ) ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin := by
  refine (CharonStateInterp_statRes_lookup_or_pin_with_pins_withExtPin sc γt γf fr Ω env_exec hstat hlit
    extPin hExtPin).trans ?_
  iintro H; imod H with ⟨%wit', %eg, %w_pin, %u_pin, %q_read, %⟨hmem, hloan, hsym, hL_id, hpin⟩, Htok, Hb⟩
  imodintro; iexists wit', eg, w_pin, u_pin, q_read
  isplitr; { ipureintro; exact ⟨hmem, hloan, hsym, hL_id, hpin⟩ }
  isplitl [Htok]
  · have hpin_L : wit'.S.Pins (wit'.L ℓ) eg.H eg.hiVal w_pin u_pin := by rwa [hL_id]
    have hnat := OwnValLoanFrac_borrowShr_of_native sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S γt
      (BorShrFracMap.const q_read) ℓ symTy ρ innerTy (q := q_read) (by simp [BorShrFracMap.const]) hpin_L
    rw [hL_id] at hnat; iapply hnat; rw [ShrLoanPinEntry.tokOf_hi_one]; iexact Htok
  · iexact Hb

theorem CharonStateInterp_statRes_borrowShr (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {ℓ : LLBC.Loan} {symTy : SymTy} (ρ : RegionVar) (innerTy : SymTy)
    (hstat : (Ω.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some symTy)
    (hlit : ∀ eg ∈ sc.sglob.entries, eg.staticLoan = ℓ → ∃ gName vaultN, eg.backing = .literal gName vaultN) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      |={⊤}=> ∃ (wit' : CharonStateWit sc γt Ω env_exec) (eg : StaticGlobalEntry T GF Eff pc)
        (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_read : Qp),
        ⌜eg ∈ sc.sglob.entries ∧ eg.staticLoan = ℓ ∧ eg.symTy = symTy ∧
          wit'.L ℓ = ℓ ∧ wit'.S.Pins ℓ eg.H eg.hiVal w_pin u_pin⌝ ∗
        OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S γt
          (BorShrFracMap.const q_read) (.borrowShr ℓ symTy) (.ref ρ innerTy .Shared) (.borrowShr ℓ) ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' :=
  CharonStateInterp_statRes_borrowShr_withExtPin sc γt γf fr Ω env_exec ρ innerTy hstat hlit
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => h)

theorem CharonStateInterp_sglobSig_lookup_or_pin_with_pins_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {gid : GlobalDeclId}
    {entry : Aeneas.Sym.StaticGlobalEntry Eff krate fd sc.ctx} (hsglob : sc.sglobSig gid = some entry)
    (hlit : ∀ eg ∈ sc.sglob.entries, eg.staticLoan = entry.loanId → ∃ gName vaultN, eg.backing = .literal gName vaultN)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ L S S' slotRes U edges ectx F_abs shrReqs extShrRetired,
      (∀ ℓ', ℓ' ≠ entry.loanId → S'.get? ℓ' = S.get? ℓ') →
      (∀ ℓ' pin', S.get? ℓ' = some pin' → S'.get? ℓ' = some pin') →
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
      extPin Ω L S' slotRes U edges ectx F_abs shrReqs extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      |={⊤}=> ∃ (wit' : CharonStateWit sc γt Ω env_exec) (eg : StaticGlobalEntry T GF Eff pc)
        (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_read : Qp),
        ⌜eg ∈ sc.sglob.entries ∧ eg.staticLoan = entry.loanId ∧ eg.symTy = entry.symTy ∧
          wit'.L entry.loanId = entry.loanId ∧ wit'.S.Pins entry.loanId eg.H eg.hiVal w_pin u_pin⌝ ∗
        hiLoanShrTok eg.H γt q_read entry.loanId eg.hiVal w_pin u_pin ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin := by
  refine CharonStateInterp_elim fun wit => ?_
  iintro Hbody
  have hpure : CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜(Ω.crateStaticView sc.sglobSig).getStaticLoan? entry.loanId = some entry.symTy⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
    unfold CharonStateInterpBody; iintro ⟨%hwf, %hcoh, %hinj, %hextra, Hrest⟩
    have hstat0 : Ω.getStaticLoan? entry.loanId = some entry.symTy :=
      (hcoh.staticSigValid gid entry hsglob).1
    have hcv : (Ω.crateStaticView sc.sglobSig).getStaticLoan? entry.loanId = some entry.symTy :=
      (crateStaticView_getStaticLoan?_of_sglobSig sc.sglobSig Ω hsglob).trans hstat0
    isplitr; { ipureintro; exact hcv }
    isplitr; { ipureintro; exact hwf }
    isplitr; { ipureintro; exact hcoh }
    isplitr; { ipureintro; exact hinj }
    isplitr; { ipureintro; exact hextra }
    iexact Hrest
  icases hpure $$ Hbody with ⟨%hstat, Hbody⟩
  ihave Hres := (CharonStateInterpBody_statRes_lookup_or_pin_withExtPin sc γt γf fr Ω env_exec wit hstat hlit
    extPin (hExtPin wit.L wit.S · wit.slotRes wit.U wit.edges wit.ectx wit.F_abs
      wit.shrReqs wit.extShrRetired)) $$ Hbody
  imod Hres with ⟨%S', %eg, %w_pin, %u_pin, %q_read, %wit', %hm, Htok, Hb⟩
  imodintro; iexists wit', eg, w_pin, u_pin, q_read
  rcases hm with ⟨hS_eq, hmem, hloan, hsym, hL_id, hpin, _⟩
  isplitr; { ipureintro; exact ⟨hmem, hloan, hsym, hL_id, hS_eq ▸ hpin⟩ }
  isplitl [Htok]; { iexact Htok }
  iexact Hb

theorem CharonStateInterp_sglobSig_lookup_or_pin_with_pins (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {gid : GlobalDeclId}
    {entry : Aeneas.Sym.StaticGlobalEntry Eff krate fd sc.ctx} (hsglob : sc.sglobSig gid = some entry)
    (hlit : ∀ eg ∈ sc.sglob.entries, eg.staticLoan = entry.loanId → ∃ gName vaultN, eg.backing = .literal gName vaultN) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      |={⊤}=> ∃ (wit' : CharonStateWit sc γt Ω env_exec) (eg : StaticGlobalEntry T GF Eff pc)
        (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_read : Qp),
        ⌜eg ∈ sc.sglob.entries ∧ eg.staticLoan = entry.loanId ∧ eg.symTy = entry.symTy ∧
          wit'.L entry.loanId = entry.loanId ∧ wit'.S.Pins entry.loanId eg.H eg.hiVal w_pin u_pin⌝ ∗
        hiLoanShrTok eg.H γt q_read entry.loanId eg.hiVal w_pin u_pin ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' :=
  CharonStateInterp_sglobSig_lookup_or_pin_with_pins_withExtPin sc γt γf fr Ω env_exec hsglob hlit
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => h)

theorem CharonStateInterp_statRes_lookup_or_pin_withExtPin (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {ℓ : LLBC.Loan} {symTy : SymTy}
    (hstat : (Ω.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some symTy)
    (hlit : ∀ eg ∈ sc.sglob.entries, eg.staticLoan = ℓ → ∃ gName vaultN, eg.backing = .literal gName vaultN)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ L S S' slotRes U edges ectx F_abs shrReqs extShrRetired,
      (∀ ℓ', ℓ' ≠ ℓ → S'.get? ℓ' = S.get? ℓ') →
      (∀ ℓ' pin', S.get? ℓ' = some pin' → S'.get? ℓ' = some pin') →
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
      extPin Ω L S' slotRes U edges ectx F_abs shrReqs extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      |={⊤}=> ∃ (eg : StaticGlobalEntry T GF Eff pc) (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_read : Qp),
        ⌜eg ∈ sc.sglob.entries ∧ eg.staticLoan = ℓ ∧ eg.symTy = symTy⌝ ∗
        hiLoanShrTok eg.H γt q_read ℓ eg.hiVal w_pin u_pin ∗
        CharonStateInterp sc γt γf fr Ω env_exec extPin := by
  refine (CharonStateInterp_statRes_lookup_or_pin_with_pins_withExtPin sc γt γf fr Ω env_exec hstat hlit
    extPin hExtPin).trans ?_
  iintro H; imod H with ⟨%wit', %eg, %w_pin, %u_pin, %q_read, %⟨hmem, hloan, hsym, _, _⟩, Htok, Hb⟩
  imodintro; iexists eg, w_pin, u_pin, q_read
  isplitr; { ipureintro; exact ⟨hmem, hloan, hsym⟩ }
  isplitl [Htok]; { iexact Htok }
  iapply (CharonStateInterp_intro wit'); iexact Hb

theorem CharonStateInterp_statRes_lookup_or_pin (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {ℓ : LLBC.Loan} {symTy : SymTy}
    (hstat : (Ω.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some symTy)
    (hlit : ∀ eg ∈ sc.sglob.entries, eg.staticLoan = ℓ → ∃ gName vaultN, eg.backing = .literal gName vaultN) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      |={⊤}=> ∃ (eg : StaticGlobalEntry T GF Eff pc) (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_read : Qp),
        ⌜eg ∈ sc.sglob.entries ∧ eg.staticLoan = ℓ ∧ eg.symTy = symTy⌝ ∗
        hiLoanShrTok eg.H γt q_read ℓ eg.hiVal w_pin u_pin ∗
        CharonStateInterp sc γt γf fr Ω env_exec :=
  CharonStateInterp_statRes_lookup_or_pin_withExtPin sc γt γf fr Ω env_exec hstat hlit
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => h)

/-! ### Dynamic `&'static T` Reserve Extraction & Unified Static Borrow Helper -/

/-- Zero-step halving extraction for a dynamic `&'static T` shared loan `(ℓ, symTy) ∈ Ω.staticLoans`
    (`∀ gid e, sc.sglobSig gid = some e → e.loanId ≠ ℓ`), preserving `{extPin}` by `rfl`. -/
theorem CharonStateInterpBody_dynStatRes_halve_pinned
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {ℓ : LLBC.Loan} {symTy : SymTy}
    (hstat : Ω.getStaticLoan? ℓ = some symTy)
    (hnonGlob : ∀ gid e, sc.sglobSig gid = some e → e.loanId ≠ ℓ)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ (e : DynStaticShrLoanReserveEntry T GF sc.env sc.ctx sc.bridge wit.S wit.L γt env_exec.vals ℓ symTy)
        (wit' : CharonStateWit sc γt Ω env_exec),
        ⌜wit'.L = wit.L ∧ wit'.S = wit.S ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧
          wit'.vals_symB = wit.vals_symB ∧ wit'.U = wit.U ∧ wit'.ectx = wit.ectx ∧
          wit'.edges = wit.edges ∧ wit'.slotRes = wit.slotRes ∧ wit'.shrReqs = wit.shrReqs ∧
          wit'.loanTy? = wit.loanTy? ∧ wit'.extShrRetired = wit.extShrRetired ∧
          wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
          wit'.llbcAnon = wit.llbcAnon ∧ wit'.placePin = wit.placePin ∧
          wit'.Γ_symB_free = wit.Γ_symB_free ∧ wit'.F_abs_free = wit.F_abs_free ∧
          wit'.extShrLoans = wit.extShrLoans⌝ ∗
        hiLoanShrTok e.H γt e.q_res.half (wit.L ℓ) e.a_hi e.w_pin e.u_pin ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin := by
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, hp6, c11⟩, #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  icases wit.dynStatRes.halve_pinned hstat hnonGlob $$ Hdyn with ⟨%e, %dyn', Htok, Hdyn'⟩
  let wit' : CharonStateWit sc γt Ω env_exec := { wit with dynStatRes := dyn' }
  iexists e, wit'
  isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ }
  isplitl [Htok]; { iexact Htok }
  isplitr; { ipureintro; exact hwf }
  isplitr; { ipureintro; exact hcoh }
  isplitr; { ipureintro; exact hinj }
  isplitr; { ipureintro; exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, ⟨hp6.1, hp6.2, hp6.3, hp6.4, hp6.5⟩, c11⟩ }
  iframe Hsglob Hloc Han Hpoly HanonMut Hbdp Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn' Hcomp Hlb Hret

/-- Direct 0-step `OwnValLoanFrac` dynamic-`'static` borrow producer (`EvalOperand.copy` /
    `ReadTargetVal` for `ProjOutputDag.sharedStatic` `&'static T` args). -/
theorem CharonStateInterp_dynStatRes_borrowShr
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {ℓ : LLBC.Loan} {symTy : SymTy} (ρ : RegionVar) (innerTy : SymTy)
    (hstat : Ω.getStaticLoan? ℓ = some symTy)
    (hnonGlob : ∀ gid e, sc.sglobSig gid = some e → e.loanId ≠ ℓ)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      ∃ (wit' : CharonStateWit sc γt Ω env_exec)
        (e : DynStaticShrLoanReserveEntry T GF sc.env sc.ctx sc.bridge wit'.S wit'.L γt env_exec.vals ℓ symTy),
        OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S γt
          (BorShrFracMap.const e.q_res.half) (.borrowShr ℓ symTy) (.ref ρ innerTy .Shared) (.borrowShr (wit'.L ℓ)) ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin := by
  refine CharonStateInterp_elim fun wit => ?_
  refine (CharonStateInterpBody_dynStatRes_halve_pinned sc γt γf fr Ω env_exec wit hstat hnonGlob extPin).trans ?_
  iintro ⟨%e, %wit', %⟨hL, hS, _⟩, Htok, Hb⟩
  have hpin' : wit'.S.Pins (wit'.L ℓ) e.H e.a_hi e.w_pin e.u_pin := by
    rw [hL, hS]; exact e.hpin
  let e' : DynStaticShrLoanReserveEntry T GF sc.env sc.ctx sc.bridge wit'.S wit'.L γt env_exec.vals ℓ symTy :=
    { H := e.H, hres := e.hres, a_hi := e.a_hi, a_l1 := e.a_l1, w_pin := e.w_pin, u_pin := e.u_pin
      q_res := e.q_res, hstat := e.hstat, hrel := e.hrel, hpin := hpin' }
  iexists wit', e'
  isplitl [Htok]
  · have hnat := OwnValLoanFrac_borrowShr_of_native sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S γt
      (BorShrFracMap.const e.q_res.half) ℓ symTy ρ innerTy (q := e.q_res.half)
      (by simp [BorShrFracMap.const]) hpin'
    iapply hnat; rw [ShrLoanPinEntry.tokOf_hi_one, hL]; iexact Htok
  · iexact Hb

/-- Unified crate-global OR dynamic-`'static` borrow producer keyed on `(Ω.getStaticLoan? ℓ = some symTy)`
    (`{extPin}`-preserving version for `Consumer A` and `M64`). -/
theorem CharonStateInterp_anyStatic_borrowShr_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {ℓ : LLBC.Loan} {symTy : SymTy} (ρ : RegionVar) (innerTy : SymTy)
    (hstat : Ω.getStaticLoan? ℓ = some symTy)
    (hlit : ∀ eg ∈ sc.sglob.entries, eg.staticLoan = ℓ → ∃ gName vaultN, eg.backing = .literal gName vaultN)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ L S S' slotRes U edges ectx F_abs shrReqs extShrRetired,
      (∀ ℓ', ℓ' ≠ ℓ → S'.get? ℓ' = S.get? ℓ') →
      (∀ ℓ' pin', S.get? ℓ' = some pin' → S'.get? ℓ' = some pin') →
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
      extPin Ω L S' slotRes U edges ectx F_abs shrReqs extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      |={⊤}=> ∃ (wit' : CharonStateWit sc γt Ω env_exec) (q_read : Qp),
        OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S γt
          (BorShrFracMap.const q_read) (.borrowShr ℓ symTy) (.ref ρ innerTy .Shared) (.borrowShr (wit'.L ℓ)) ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin := by
  open Classical in
  by_cases hglob : ∃ gid e, sc.sglobSig gid = some e ∧ e.loanId = ℓ
  · have hcv : (Ω.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some symTy :=
      (crateStaticView_getStaticLoan?_eq_some_iff sc.sglobSig Ω ℓ symTy).mpr ⟨hstat, hglob⟩
    refine (CharonStateInterp_statRes_borrowShr_withExtPin sc γt γf fr Ω env_exec ρ innerTy hcv hlit
      extPin hExtPin).trans ?_
    iintro H; imod H with ⟨%wit', %eg, %w_pin, %u_pin, %q_read, %⟨_, _, _, hL_id, _⟩, Hfrac, Hb⟩
    imodintro; iexists wit', q_read; rw [hL_id]; iframe Hfrac Hb
  · have hng : ∀ gid e, sc.sglobSig gid = some e → e.loanId ≠ ℓ := fun gid e hsg heq =>
      hglob ⟨gid, e, hsg, heq⟩
    refine (CharonStateInterp_dynStatRes_borrowShr sc γt γf fr Ω env_exec ρ innerTy hstat hng extPin).trans ?_
    iintro ⟨%wit', %e, Hfrac, Hb⟩
    imodintro; iexists wit', e.q_res.half; iframe Hfrac Hb

/-- Unified crate-global OR dynamic-`'static` borrow producer keyed on `(Ω.getStaticLoan? ℓ = some symTy)`. -/
theorem CharonStateInterp_anyStatic_borrowShr
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {ℓ : LLBC.Loan} {symTy : SymTy} (ρ : RegionVar) (innerTy : SymTy)
    (hstat : Ω.getStaticLoan? ℓ = some symTy)
    (hlit : ∀ eg ∈ sc.sglob.entries, eg.staticLoan = ℓ → ∃ gName vaultN, eg.backing = .literal gName vaultN) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      |={⊤}=> ∃ (wit' : CharonStateWit sc γt Ω env_exec) (q_read : Qp),
        OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S γt
          (BorShrFracMap.const q_read) (.borrowShr ℓ symTy) (.ref ρ innerTy .Shared) (.borrowShr (wit'.L ℓ)) ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' :=
  CharonStateInterp_anyStatic_borrowShr_withExtPin sc γt γf fr Ω env_exec ρ innerTy hstat hlit
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => h)

/-! ### `AbsShrLoanLedger_substLoan` (`[P1-Subst-2.6]`) -/

private theorem osl_substLoan_ren_beq {ℓ_new ℓ_old ℓ₁ ℓ₂ : LLBC.Loan}
    (h1 : ℓ₁ ≠ ℓ_new) (h2 : ℓ₂ ≠ ℓ_new) :
    ((if ℓ₁ == ℓ_old then ℓ_new else ℓ₁) == (if ℓ₂ == ℓ_old then ℓ_new else ℓ₂)) = (ℓ₁ == ℓ₂) := by
  grind

private theorem os_shrReqsLookup_substLoan (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ (reqs : List (LLBC.Loan × Qp)) (ℓ : LLBC.Loan),
      (∀ p ∈ reqs, p.1 ≠ ℓ_new) → ℓ ≠ ℓ_new →
      shrReqsLookup (reqs.map fun p => (if p.1 == ℓ_old then ℓ_new else p.1, p.2))
        (if ℓ == ℓ_old then ℓ_new else ℓ) = shrReqsLookup reqs ℓ
  | [], _, _, _ => by simp [shrReqsLookup]
  | (k, q) :: reqs, ℓ, hfr, hne_ℓ => by
    have hk_ne : k ≠ ℓ_new := hfr (k, q) (.head _)
    simp only [shrReqsLookup, List.map_cons, List.find?_cons, osl_substLoan_ren_beq hk_ne hne_ℓ]
    split
    · rfl
    · exact os_shrReqsLookup_substLoan ℓ_new ℓ_old reqs ℓ (fun p hp => hfr p (.tail _ hp)) hne_ℓ

private theorem osl_rat_perm_sum_eq : ∀ {xs ys : List Rat}, xs.Perm ys → xs.sum = ys.sum
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [osl_rat_perm_sum_eq h]
  | _, _, .swap _ _ _ => by simp only [List.sum_cons]; grind
  | _, _, .trans h1 h2 => (osl_rat_perm_sum_eq h1).trans (osl_rat_perm_sum_eq h2)

private theorem osl_containsLoanShr_and_borrowShrRes_of_containsLoan_false {ℓ : LLBC.Loan} {v : SymVal}
    (h : v.containsLoan ℓ = false) :
    v.containsLoanShr ℓ = false ∧ v.containsBorrowShrRes ℓ = false := by
  refine ⟨Bool.eq_false_iff.mpr fun hs => ?_, Bool.eq_false_iff.mpr fun hb => ?_⟩
  · rw [SymVal.containsLoan_of_containsLoanShr hs] at h; cases h
  · rw [SymVal.containsLoan_of_containsBorrowShrRes hb] at h; cases h

private theorem osl_valShrFracSum_sym_substLoan (ownsSnap : LLBC.Loan → Bool)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_old ℓ_root : LLBC.Loan)
    (hroot : ℓ_root ≠ ℓ_new) (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
    ∀ (F : BorShrFracMap) (v : SymVal),
      v.containsLoanShr ℓ_new = false → v.containsBorrowShrRes ℓ_new = false →
      valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (F.renameLoan ℓ_new ℓ_old)
          (if ℓ_root == ℓ_old then ℓ_new else ℓ_root) (v.substLoan ℓ_new ℓ_old) =
        valShrFracSum (fun ℓ => ownsSnap (L ℓ)) id F ℓ_root v := by
  intro F v hls hbs; induction v using SymVal.ind generalizing F with
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    simp only [SymVal.containsBorrowShrRes, beq_eq_false_iff_ne] at hbs
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    have h2 : (F.renameLoan ℓ_new ℓ_old).get? [] (if ℓ == ℓ_old then ℓ_new else ℓ) = F.get? [] ℓ := by
      by_cases h0 : ℓ = ℓ_old <;> simp [h0, BorShrFracMap.renameLoan, hbs.symm]
    simp only [SymVal.substLoan, id_eq, osl_substLoan_ren_beq hbs.symm hroot, h2]
  | loanShr ℓ snap ih =>
    simp only [SymVal.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hls
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    simp only [SymVal.substLoan, id_eq, osib_substLoan_loan_eq hL_new hL_ne hls.1.symm]
    split
    · rfl
    · exact ih F.atInner hls.2 (by simpa [SymVal.containsBorrowShrRes] using hbs)
  | box _ ih | borrowMut _ _ ih =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.substLoan]
    exact ih F.atInner (by simpa [SymVal.containsLoanShr] using hls)
      (by simpa [SymVal.containsBorrowShrRes] using hbs)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.containsLoanShr, List.any_eq_false] at hls
    rw [SymVal.containsBorrowShrRes, List.any_eq_false] at hbs
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan]
    suffices ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, ∀ F', g.containsLoanShr ℓ_new = false → g.containsBorrowShrRes ℓ_new = false →
          valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (F'.renameLoan ℓ_new ℓ_old)
            (if ℓ_root == ℓ_old then ℓ_new else ℓ_root) (g.substLoan ℓ_new ℓ_old) =
            valShrFracSum (fun ℓ => ownsSnap (L ℓ)) id F' ℓ_root g) →
        (∀ g ∈ gs, g.containsLoanShr ℓ_new = false) →
        (∀ g ∈ gs, g.containsBorrowShrRes ℓ_new = false) →
        valShrFracSumList (fun ℓ => ownsSnap (L' ℓ)) id (F.renameLoan ℓ_new ℓ_old)
            (if ℓ_root == ℓ_old then ℓ_new else ℓ_root) k (gs.map (SymVal.substLoan ℓ_new ℓ_old)) =
          valShrFracSumList (fun ℓ => ownsSnap (L ℓ)) id F ℓ_root k gs from
      this 0 fs ih
        (fun f hf => Bool.eq_false_iff.mpr fun hc => hls ⟨f, hf⟩ (List.mem_attach _ _) hc)
        (fun f hf => Bool.eq_false_iff.mpr fun hc => hbs ⟨f, hf⟩ (List.mem_attach _ _) hc)
    intro k gs hih hgs_l hgs_b; induction gs generalizing k with
    | nil => simp [valShrFracSumList.eq_def]
    | cons g gs ihg =>
      rw [List.map_cons, valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only
      have hrn : (F.renameLoan ℓ_new ℓ_old).atIdx k = (F.atIdx k).renameLoan ℓ_new ℓ_old := rfl
      rw [hrn, hih g (.head _) (F.atIdx k) (hgs_l g (.head _)) (hgs_b g (.head _)),
          ihg (k + 1) (fun z hz => hih z (.tail _ hz)) (fun z hz => hgs_l z (.tail _ hz))
            (fun z hz => hgs_b z (.tail _ hz))]
  | _ => rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp [SymVal.substLoan]

private theorem osl_typedValShrFracSum_sym_substLoan (krate : Crate) (ℓ_new ℓ_old ℓ_root : LLBC.Loan)
    (hroot : ℓ_root ≠ ℓ_new) (R : List RegionVar) (F : BorShrFracMap) (v : SymVal) (τ : SymTy)
    (hfr : v.containsBorrowShrRes ℓ_new = false) :
    typedValShrFracSum krate id R (F.renameLoan ℓ_new ℓ_old)
        (if ℓ_root == ℓ_old then ℓ_new else ℓ_root) (v.substLoan ℓ_new ℓ_old) τ =
      typedValShrFracSum krate id R F ℓ_root v τ := by
  have hF_eq : ∀ p ℓ, ℓ ≠ ℓ_new → (F.renameLoan ℓ_new ℓ_old).get? p (if ℓ == ℓ_old then ℓ_new else ℓ) = F.get? p ℓ :=
    fun p ℓ hne => by by_cases h0 : ℓ = ℓ_old <;> simp [h0, BorShrFracMap.renameLoan, hne]
  have hlist : ∀ (F₁ F₂ : BorShrFracMap)
      (hF : ∀ p ℓ, ℓ ≠ ℓ_new → F₁.get? p (if ℓ == ℓ_old then ℓ_new else ℓ) = F₂.get? p ℓ)
      (k : Nat) (gs : List SymVal) (τs : List SymTy),
      (∀ g ∈ gs, ∀ F₁' F₂' τ', g.containsBorrowShrRes ℓ_new = false →
        (∀ p ℓ, ℓ ≠ ℓ_new → F₁'.get? p (if ℓ == ℓ_old then ℓ_new else ℓ) = F₂'.get? p ℓ) →
        typedValShrFracSum krate id R F₁' (if ℓ_root == ℓ_old then ℓ_new else ℓ_root) (g.substLoan ℓ_new ℓ_old) τ' =
          typedValShrFracSum krate id R F₂' ℓ_root g τ') →
      (∀ g ∈ gs, g.containsBorrowShrRes ℓ_new = false) →
      typedValShrFracSumList krate id R F₁ (if ℓ_root == ℓ_old then ℓ_new else ℓ_root) k (gs.map (SymVal.substLoan ℓ_new ℓ_old)) τs =
        typedValShrFracSumList krate id R F₂ ℓ_root k gs τs := by
    intro F₁ F₂ hF k gs; induction gs generalizing k with
    | nil => intro τs _ _; cases τs <;> simp [typedValShrFracSumList.eq_def]
    | cons g gs ihg =>
      intro τs hih hgs; cases τs with | nil => simp [typedValShrFracSumList.eq_def] | cons t ts =>
        rw [List.map_cons, typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]; dsimp only
        rw [hih g (.head _) (F₁.atIdx k) (F₂.atIdx k) t (hgs g (.head _)) (fun p => hF (k :: p)),
            ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) (fun z hz => hgs z (.tail _ hz))]
  have aux : ∀ (F₁ F₂ : BorShrFracMap) (v : SymVal) (τ : SymTy), v.containsBorrowShrRes ℓ_new = false →
      (∀ p ℓ, ℓ ≠ ℓ_new → F₁.get? p (if ℓ == ℓ_old then ℓ_new else ℓ) = F₂.get? p ℓ) →
      typedValShrFracSum krate id R F₁ (if ℓ_root == ℓ_old then ℓ_new else ℓ_root) (v.substLoan ℓ_new ℓ_old) τ =
        typedValShrFracSum krate id R F₂ ℓ_root v τ := by
    intro F₁ F₂ v τ hfv hF; induction v using SymVal.ind generalizing F₁ F₂ τ with
    | borrowShr ℓ _ =>
      simp only [SymVal.containsBorrowShrRes, beq_eq_false_iff_ne] at hfv
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]
      cases ovsStripPatterns τ with
      | ref _ _ k =>
        cases k with
        | Mut => simp [SymVal.substLoan]
        | Shared => simp only [SymVal.substLoan, id_eq, osl_substLoan_ren_beq hfv.symm hroot, hF [] ℓ hfv.symm]
      | _ => simp [SymVal.substLoan]
    | box _ ih =>
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan]
      cases ovsStripPatterns τ with
      | box iTy => exact ih F₁.atInner F₂.atInner iTy (by simpa [SymVal.containsBorrowShrRes] using hfv) (fun p => hF (0 :: p))
      | _ => rfl
    | tuple fs ih =>
      rw [SymVal.containsBorrowShrRes, List.any_eq_false] at hfv
      have hm : ∀ f ∈ fs, f.containsBorrowShrRes ℓ_new = false := fun f hf => Bool.eq_false_iff.mpr fun hc => hfv ⟨f, hf⟩ (List.mem_attach _ _) hc
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan]
      cases ovsStripPatterns τ with
      | tuple τs => exact hlist F₁ F₂ hF 0 fs τs ih hm
      | adt id rs ts cs trs =>
        dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl | some fTys => exact hlist F₁ F₂ hF 0 fs fTys ih hm
      | _ => rfl
    | variant _ _ _ fs ih =>
      rw [SymVal.containsBorrowShrRes, List.any_eq_false] at hfv
      have hm : ∀ f ∈ fs, f.containsBorrowShrRes ℓ_new = false := fun f hf => Bool.eq_false_iff.mpr fun hc => hfv ⟨f, hf⟩ (List.mem_attach _ _) hc
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan]
      cases ovsStripPatterns τ with
      | adt id rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate _ _ _ rs ts cs trs with
          | none => rfl | some vTys => exact hlist F₁ F₂ hF 0 fs vTys ih hm
        · rfl
      | _ => rfl
    | array _ fs ih =>
      rw [SymVal.containsBorrowShrRes, List.any_eq_false] at hfv
      have hm : ∀ f ∈ fs, f.containsBorrowShrRes ℓ_new = false := fun f hf => Bool.eq_false_iff.mpr fun hc => hfv ⟨f, hf⟩ (List.mem_attach _ _) hc
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan]
      cases ovsStripPatterns τ with
      | array elemTy' _ =>
        dsimp only; simp only [List.length_map]; exact hlist F₁ F₂ hF 0 fs (List.replicate fs.length elemTy') ih hm
      | _ => rfl
    | slice _ fs ih =>
      rw [SymVal.containsBorrowShrRes, List.any_eq_false] at hfv
      have hm : ∀ f ∈ fs, f.containsBorrowShrRes ℓ_new = false := fun f hf => Bool.eq_false_iff.mpr fun hc => hfv ⟨f, hf⟩ (List.mem_attach _ _) hc
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan]
      cases ovsStripPatterns τ with
      | array elemTy' _ | slice elemTy' =>
        dsimp only; simp only [List.length_map]; exact hlist F₁ F₂ hF 0 fs (List.replicate fs.length elemTy') ih hm
      | _ => rfl
    | _ => rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp [SymVal.substLoan]
  exact aux (F.renameLoan ℓ_new ℓ_old) F v τ hfr hF_eq

private theorem osl_symBInnerFracSumCore_sym_substLoan (krate : Crate) (ℓ_new ℓ_old ℓ_root : LLBC.Loan)
    (hroot : ℓ_root ≠ ℓ_new) (R : List RegionVar) :
    ∀ (snap : SymBInnerSnap) (v : SymVal) (τ : SymTy), snap.containsBorrowShrRes ℓ_new = false →
      symBInnerFracSumCore krate id R (if ℓ_root == ℓ_old then ℓ_new else ℓ_root)
          (snap.substLoan ℓ_new ℓ_old) (v.substLoan ℓ_new ℓ_old) τ =
        symBInnerFracSumCore krate id R ℓ_root snap v τ := by
  intro snap v τ hfr; induction snap using SymBInnerSnap.ind generalizing v τ with
  | none => simp [SymBInnerSnap.substLoan_none, symBInnerFracSumCore.eq_def]
  | shr v_in F_in sub _ _ _ ih =>
    rw [SymBInnerSnap.containsBorrowShrRes.eq_def, Bool.or_eq_false_iff] at hfr
    rw [SymBInnerSnap.substLoan.eq_def]; dsimp only
    rw [symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]; dsimp only
    cases ovsStripPatterns τ with
    | ref _ innerTy rk =>
      cases rk with | Mut => rfl | Shared =>
        dsimp only
        rw [osl_typedValShrFracSum_sym_substLoan krate ℓ_new ℓ_old ℓ_root hroot R F_in v_in innerTy hfr.1, ih v_in innerTy hfr.2]
    | _ => rfl
  | fields ss ih =>
    rw [SymBInnerSnap.substLoan.eq_def]; dsimp only; rw [SymBInnerSnap.map_attach_substLoan,
      symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]; dsimp only
    have hfr_ss := SymBInnerSnap.containsBorrowShrRes_fields_false hfr
    have hlist : ∀ (xs : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ x ∈ xs, ∀ v' τ', x.containsBorrowShrRes ℓ_new = false →
          symBInnerFracSumCore krate id R (if ℓ_root == ℓ_old then ℓ_new else ℓ_root)
            (x.substLoan ℓ_new ℓ_old) (v'.substLoan ℓ_new ℓ_old) τ' =
            symBInnerFracSumCore krate id R ℓ_root x v' τ') →
        (∀ x ∈ xs, x.containsBorrowShrRes ℓ_new = false) →
        symBInnerFracSumListCore krate id R (if ℓ_root == ℓ_old then ℓ_new else ℓ_root)
            (xs.map (SymBInnerSnap.substLoan ℓ_new ℓ_old)) (fs.map (SymVal.substLoan ℓ_new ℓ_old)) τs =
          symBInnerFracSumListCore krate id R ℓ_root xs fs τs := by
      intro xs; induction xs with
      | nil => intro fs τs _ _; dsimp only [List.map]; rw [symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]; cases fs <;> cases τs <;> rfl
      | cons x xs ihx =>
        intro fs τs hih hxs; cases fs with
        | nil => dsimp only [List.map]; rw [symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]
        | cons f fs => cases τs with
          | nil => dsimp only [List.map]; rw [symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]
          | cons t ts =>
            dsimp only [List.map]
            rw [symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]; dsimp only
            rw [hih x (.head _) f t (hxs x (.head _)),
              ihx fs ts (fun z hz => hih z (.tail _ hz)) (fun z hz => hxs z (.tail _ hz))]
    cases v with
    | box inner =>
      simp only [SymVal.substLoan]; cases ovsStripPatterns τ with
      | box innerTy =>
        cases ss with | nil => rfl | cons s ss' => cases ss' with
          | nil => exact ih s (.head _) inner innerTy (hfr_ss s (.head _)) | cons _ _ => rfl
      | _ => rfl
    | borrowMut _ inner =>
      simp only [SymVal.substLoan]; cases ovsStripPatterns τ with
      | ref _ innerTy rk =>
        cases rk with | Shared => rfl | Mut =>
          cases ss with | nil => rfl | cons s ss' => cases ss' with
            | nil => exact ih s (.head _) inner innerTy (hfr_ss s (.head _)) | cons _ _ => rfl
      | _ => rfl
    | tuple fs =>
      simp only [SymVal.substLoan, osib_map_attach_substLoan]; cases ovsStripPatterns τ with
      | tuple τs => dsimp only; simp only [List.length_map]; split ; { exact hlist ss fs τs ih hfr_ss }; { rfl }
      | adt id rs ts cs trs =>
        dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl | some fTys => dsimp only; simp only [List.length_map]; split ; { exact hlist ss fs fTys ih hfr_ss }; { rfl }
      | _ => rfl
    | variant tyId vid disc fs =>
      simp only [SymVal.substLoan, osib_map_attach_substLoan]; cases ovsStripPatterns τ with
      | adt tyId' rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => rfl | some vTys => dsimp only; simp only [List.length_map]; split ; { exact hlist ss fs vTys ih hfr_ss }; { rfl }
        · rfl
      | _ => rfl
    | array _ es =>
      simp only [SymVal.substLoan, osib_map_attach_substLoan]; cases ovsStripPatterns τ with
      | array elemTy' _ => dsimp only; simp only [List.length_map]; split ; { exact hlist ss es _ ih hfr_ss }; { rfl }
      | _ => rfl
    | slice _ es =>
      simp only [SymVal.substLoan, osib_map_attach_substLoan]; cases ovsStripPatterns τ with
      | array elemTy' _ | slice elemTy' => dsimp only; simp only [List.length_map]; split ; { exact hlist ss es _ ih hfr_ss }; { rfl }
      | _ => rfl
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _
    | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
      simp only [SymVal.substLoan]

private theorem osl_symBInner_shrFracSum_sym_substLoan (ownsSnap : LLBC.Loan → Bool)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_old ℓ_root : LLBC.Loan)
    (hroot : ℓ_root ≠ ℓ_new) (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
    ∀ s : SymBInnerSnap, s.containsBorrowShrRes ℓ_new = false →
      (s.substLoan ℓ_new ℓ_old).shrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (if ℓ_root == ℓ_old then ℓ_new else ℓ_root) =
        s.shrFracSum (fun ℓ => ownsSnap (L ℓ)) id ℓ_root := by
  intro s hfr; induction s using SymBInnerSnap.ind with
  | none => simp [SymBInnerSnap.substLoan_none]
  | shr v_in F_in sub _ hnl _ ih =>
    rw [SymBInnerSnap.containsBorrowShrRes.eq_def] at hfr; dsimp only at hfr; rw [Bool.or_eq_false_iff] at hfr
    rw [SymBInnerSnap.substLoan.eq_def]; dsimp only
    rw [SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
    rw [osl_valShrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_root hroot hL_new hL_ne F_in v_in
      (os_containsLoanShr_imp_hasLoans_false hnl ℓ_new) hfr.1, ih hfr.2]
  | fields ss ih =>
    rw [SymBInnerSnap.substLoan.eq_def]; dsimp only; rw [SymBInnerSnap.map_attach_substLoan,
      SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
    have hfr_ss := SymBInnerSnap.containsBorrowShrRes_fields_false hfr
    suffices hlist : ∀ xs : List SymBInnerSnap,
        (∀ x ∈ xs, x.containsBorrowShrRes ℓ_new = false →
          (x.substLoan ℓ_new ℓ_old).shrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (if ℓ_root == ℓ_old then ℓ_new else ℓ_root) =
            x.shrFracSum (fun ℓ => ownsSnap (L ℓ)) id ℓ_root) →
        (∀ x ∈ xs, x.containsBorrowShrRes ℓ_new = false) →
        SymBInnerSnap.shrFracSumList (fun ℓ => ownsSnap (L' ℓ)) id (if ℓ_root == ℓ_old then ℓ_new else ℓ_root)
            (xs.map (SymBInnerSnap.substLoan ℓ_new ℓ_old)) =
          SymBInnerSnap.shrFracSumList (fun ℓ => ownsSnap (L ℓ)) id ℓ_root xs from
      hlist ss ih hfr_ss
    intro xs hih hxs; induction xs with
    | nil => dsimp only [List.map]; rw [SymBInnerSnap.shrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def]
    | cons x xs ihx =>
      dsimp only [List.map]; rw [SymBInnerSnap.shrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def]; dsimp only
      rw [hih x (.head _) (hxs x (.head _)), ihx (fun z hz => hih z (.tail _ hz)) (fun z hz => hxs z (.tail _ hz))]

theorem os_stateShrFracSumSym_substLoan (krate : Crate) (ownsSnap : LLBC.Loan → Bool)
    {L L' : LLBC.Loan → LLBC.Loan} {Γ_symB : SymBValEnv} {Ω : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    (ℓ_new ℓ_old ℓ_root : LLBC.Loan) (hfresh : Ω.LoanFresh ℓ_new) (hroot : ℓ_root ≠ ℓ_new)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false)
    (hfr_in : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.inner.containsLoanShr ℓ_new = false ∧ e.inner.containsBorrowShrRes ℓ_new = false) :
    stateShrFracSumSym (fun ℓ => ownsSnap (L' ℓ)) krate (Ω.substLoan ℓ_new ℓ_old) (Γ_symB.substLoan ℓ_new ℓ_old)
        (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
        (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old))
        (if ℓ_root == ℓ_old then ℓ_new else ℓ_root) complSyms =
      stateShrFracSumSym (fun ℓ => ownsSnap (L ℓ)) krate Ω Γ_symB F_loc F_anon F_abs ℓ_root complSyms := by
  let ℓ_root' := if ℓ_root == ℓ_old then ℓ_new else ℓ_root
  have hfr_loc : ∀ x v, Ω.getLocal? x = some (.live v) → v.containsLoan ℓ_new = false := fun x v hx =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inl ⟨x, v, hx, hc⟩)
  have hfr_an : ∀ u v, Ω.getAnon? u = some v → v.containsLoan ℓ_new = false := fun u v hu =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
  have hfr_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.containsLoan ℓ_new = false := fun A hA e he =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
  have hsymB_val : ∀ (P_sym : SymId → Prop),
      (∀ σ e, P_sym σ → Γ_symB.get? σ = some e →
        e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false) →
      (∀ σ e, P_sym σ → Γ_symB.get? σ = some e →
        e.inner.containsLoanShr ℓ_new = false ∧ e.inner.containsBorrowShrRes ℓ_new = false) →
      ∀ v : SymVal, v.containsLoan ℓ_new = false → (∀ σ, v.containsSymB σ = true → P_sym σ) →
        valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_new ℓ_old) id ℓ_root' (v.substLoan ℓ_new ℓ_old) =
          valSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id ℓ_root v := by
    intro P_sym hsb hin v hfv hPv; induction v using SymVal.ind with
    | symB σ _ =>
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; simp only [SymVal.substLoan, SymBValEnv.get?_substLoan]
      cases hg : Γ_symB.get? σ with | none => rfl | some e =>
        have hPσ := hPv σ (by simp [SymVal.containsSymB])
        dsimp only [Option.map_some, SymBValEntry.substLoan]
        rw [osl_valShrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_root hroot hL_new hL_ne e.fracMap e.valSym
            (hsb σ e hPσ hg).1 (hsb σ e hPσ hg).2,
          osl_symBInner_shrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_root hroot hL_new hL_ne e.inner (hin σ e hPσ hg).2]
    | loanShr ℓ snap ih =>
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfv
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
      simp only [SymVal.substLoan, id_eq, osib_substLoan_loan_eq hL_new hL_ne hfv.1.symm]; split
      · rfl
      · exact ih hfv.2 fun σ hs => hPv σ (by simpa [SymVal.containsSymB] using hs)
    | box _ ih =>
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; simp only [SymVal.substLoan]
      exact ih (by simpa [SymVal.containsLoan] using hfv) fun σ hs => hPv σ (by simpa [SymVal.containsSymB] using hs)
    | borrowMut _ _ ih =>
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfv
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; simp only [SymVal.substLoan]
      exact ih hfv.2 fun σ hs => hPv σ (by simpa [SymVal.containsSymB] using hs)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      rw [SymVal.containsLoan, List.any_eq_false] at hfv
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan]
      suffices hlist : ∀ gs : List SymVal,
          (∀ g ∈ gs, valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_new ℓ_old) id ℓ_root' (g.substLoan ℓ_new ℓ_old) =
            valSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id ℓ_root g) →
          valSymBShrFracSumList (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_new ℓ_old) id ℓ_root' (gs.map (SymVal.substLoan ℓ_new ℓ_old)) =
            valSymBShrFracSumList (fun ℓ => ownsSnap (L ℓ)) Γ_symB id ℓ_root gs from
        hlist fs fun g hg => ih g hg (Bool.eq_false_iff.mpr fun hc => hfv ⟨g, hg⟩ (List.mem_attach _ _) hc)
          fun σ hs => hPv σ (by rw [SymVal.containsSymB, List.any_eq_true]; exact ⟨⟨g, hg⟩, List.mem_attach _ _, hs⟩)
      intro gs hih; induction gs with
      | nil => dsimp only [List.map]; rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]
      | cons g gs ihg =>
        dsimp only [List.map]; rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only
        rw [hih g (.head _), ihg fun z hz => hih z (.tail _ hz)]
    | _ => rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; simp [SymVal.substLoan]
  have hperm_loc := cntExtTreeMap_map_toList_perm Ω.locals (LocalSlot.substLoan ℓ_new ℓ_old)
  have hperm_an := cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substLoan ℓ_new ℓ_old)
  unfold stateShrFracSumSym stateShrFracSumPhys; dsimp only [SymState.substLoan]
  have hloc :
      ((Ω.locals.map fun _ => LocalSlot.substLoan ℓ_new ℓ_old).toList.map fun p =>
        match p.2 with
        | .dead _ => (0 : Rat)
        | .live v => valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id ((F_loc p.1).renameLoan ℓ_new ℓ_old) ℓ_root' v +
            valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_new ℓ_old) id ℓ_root' v).sum =
      (Ω.locals.toList.map fun p =>
        match p.2 with
        | .dead _ => (0 : Rat)
        | .live v => valShrFracSum (fun ℓ => ownsSnap (L ℓ)) id (F_loc p.1) ℓ_root v +
            valSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id ℓ_root v).sum := by
    let f_loc : LocalId × LocalSlot → Rat := fun p => match p.2 with
      | .dead _ => (0 : Rat)
      | .live v => valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id ((F_loc p.1).renameLoan ℓ_new ℓ_old) ℓ_root' v +
          valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_new ℓ_old) id ℓ_root' v
    have hp := osl_rat_perm_sum_eq (hperm_loc.map f_loc); rw [List.map_map] at hp
    refine hp.trans (congrArg List.sum (List.map_congr_left fun ⟨x, s⟩ hm => ?_))
    cases s with | dead _ => rfl | live v =>
      have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
      have hfl := osl_containsLoanShr_and_borrowShrRes_of_containsLoan_false (hfr_loc x v hx)
      dsimp only [Function.comp_def, f_loc, LocalSlot.substLoan]
      rw [osl_valShrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_root hroot hL_new hL_ne (F_loc x) v hfl.1 hfl.2,
          hsymB_val Ω.containsSymB (fun σ e hΩ => hfr_sb σ e (Or.inl hΩ)) (fun σ e hΩ => hfr_in σ e (Or.inl hΩ)) v (hfr_loc x v hx) fun σ hs => Or.inl ⟨x, v, hx, hs⟩]
  have han :
      ((Ω.anons.map fun _ => SymVal.substLoan ℓ_new ℓ_old).toList.map fun p =>
        valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id ((F_anon p.1).renameLoan ℓ_new ℓ_old) ℓ_root' p.2 +
          valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_new ℓ_old) id ℓ_root' p.2).sum =
      (Ω.anons.toList.map fun p =>
        valShrFracSum (fun ℓ => ownsSnap (L ℓ)) id (F_anon p.1) ℓ_root p.2 +
          valSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id ℓ_root p.2).sum := by
    let f_an : LLBC.Unnamed × SymVal → Rat := fun p =>
      valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id ((F_anon p.1).renameLoan ℓ_new ℓ_old) ℓ_root' p.2 +
        valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_new ℓ_old) id ℓ_root' p.2
    have hp := osl_rat_perm_sum_eq (hperm_an.map f_an); rw [List.map_map] at hp
    refine hp.trans (congrArg List.sum (List.map_congr_left fun ⟨u, v⟩ hm => ?_))
    have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
    have hfa := osl_containsLoanShr_and_borrowShrRes_of_containsLoan_false (hfr_an u v hu)
    dsimp only [Function.comp_def, f_an]
    rw [osl_valShrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_root hroot hL_new hL_ne (F_anon u) v hfa.1 hfa.2,
        hsymB_val Ω.containsSymB (fun σ e hΩ => hfr_sb σ e (Or.inl hΩ)) (fun σ e hΩ => hfr_in σ e (Or.inl hΩ)) v (hfr_an u v hu) fun σ hs => Or.inr (Or.inl ⟨u, v, hu, hs⟩)]
  have habs :
      ((Ω.abs.map (RegionAbs.substLoan ℓ_new ℓ_old)).map fun A =>
        absEntriesShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id A.entries ((F_abs A.id).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) ℓ_root' +
          absProjBorrowsShrFracSum krate (Γ_symB.substLoan ℓ_new ℓ_old) id ℓ_root' A.entries +
          absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_new ℓ_old) id A.entries
            ((F_abs A.id).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) ℓ_root').sum =
      (Ω.abs.map fun A =>
        absEntriesShrFracSum (fun ℓ => ownsSnap (L ℓ)) id A.entries (F_abs A.id) ℓ_root +
          absProjBorrowsShrFracSum krate Γ_symB id ℓ_root A.entries +
          absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id A.entries (F_abs A.id) ℓ_root).sum := by
    rw [List.map_map]; refine congrArg List.sum (List.map_congr_left fun A hA => ?_)
    dsimp only [Function.comp_def, RegionAbs.substLoan]
    have hfrA := hfr_abs A hA
    have hzip : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
        (∀ e ∈ es, e.containsLoan ℓ_new = false) →
        (∀ e ∈ es, e ∈ A.entries) →
        absEntriesShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (es.map (AbsProjEntry.substLoan ℓ_new ℓ_old))
            (fs.map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) ℓ_root' =
          absEntriesShrFracSum (fun ℓ => ownsSnap (L ℓ)) id es fs ℓ_root ∧
        absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_new ℓ_old) id
            (es.map (AbsProjEntry.substLoan ℓ_new ℓ_old)) (fs.map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) ℓ_root' =
          absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id es fs ℓ_root := by
      intro es; induction es with
      | nil => intro fs _ _; simp [absEntriesShrFracSum, absEntriesSymBShrFracSum]
      | cons e es ihes =>
        intro fs hfe hsub; cases fs with
        | nil => simp [absEntriesShrFracSum, absEntriesSymBShrFracSum]
        | cons f fs =>
          have ih := ihes fs (fun z hz => hfe z (.tail _ hz)) (fun z hz => hsub z (.tail _ hz))
          simp only [List.map_cons, absEntriesShrFracSum_cons, absEntriesSymBShrFracSum_cons, ih.1, ih.2]
          have he0 := hfe e (.head _)
          have hmA := hsub e (.head _)
          refine ⟨congrArg (· + _) ?_, congrArg (· + _) ?_⟩
          · cases e with
            | borrowShr ℓ _ =>
              simp only [AbsProjEntry.containsLoan, beq_eq_false_iff_ne] at he0
              cases f <;> simp only [ℓ_root', AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal, id_eq, osl_substLoan_ren_beq he0.symm hroot]
            | borrowMut _ v =>
              simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he0
              have hfv := osl_containsLoanShr_and_borrowShrRes_of_containsLoan_false he0.2
              cases f with
              | sub F_in =>
                have hval := osl_valShrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_root hroot hL_new hL_ne F_in v hfv.1 hfv.2
                cases v <;> simp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, SymVal.substLoan, absEntryFracVal] at hval ⊢ <;>
                  first | rfl | exact hval
              | _ => cases v <;> rfl
            | loanShr ℓ sn =>
              simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he0
              have hfs := osl_containsLoanShr_and_borrowShrRes_of_containsLoan_false he0.2
              cases f with
              | sub F_in =>
                simp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal, id_eq,
                  osib_substLoan_loan_eq hL_new hL_ne he0.1.symm]
                split
                · rfl
                · exact osl_valShrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_root hroot hL_new hL_ne F_in sn hfs.1 hfs.2
              | _ => rfl
            | _ => cases f <;> rfl
          · cases e with
            | borrowMut _ v =>
              simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he0
              cases f with
              | sub _ =>
                have hval := hsymB_val Ω.containsSymB (fun σ e hΩ => hfr_sb σ e (Or.inl hΩ)) (fun σ e hΩ => hfr_in σ e (Or.inl hΩ)) v he0.2
                  fun σ hs => Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hmA, by simpa [AbsProjEntry.containsSymB] using hs⟩⟩)
                cases v <;> simp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, SymVal.substLoan, absEntrySymBShrFracVal] at hval ⊢ <;>
                  first | rfl | exact hval
              | _ => cases v <;> rfl
            | loanShr ℓ sn =>
              simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he0
              cases f with
              | sub _ =>
                simp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntrySymBShrFracVal, id_eq,
                  osib_substLoan_loan_eq hL_new hL_ne he0.1.symm]
                split
                · rfl
                · exact hsymB_val Ω.containsSymB (fun σ e hΩ => hfr_sb σ e (Or.inl hΩ)) (fun σ e hΩ => hfr_in σ e (Or.inl hΩ)) sn he0.2
                    fun σ hs => Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ sn, hmA, by simpa [AbsProjEntry.containsSymB] using hs⟩⟩)
              | _ => rfl
            | _ => cases f <;> rfl
    have hz := hzip A.entries (F_abs A.id) hfrA (fun _ h => h)
    have hpb : absProjBorrowsShrFracSum krate (Γ_symB.substLoan ℓ_new ℓ_old) id ℓ_root' (A.entries.map (AbsProjEntry.substLoan ℓ_new ℓ_old)) =
        absProjBorrowsShrFracSum krate Γ_symB id ℓ_root A.entries := by
      unfold absProjBorrowsShrFracSum; rw [List.map_map]; refine congrArg List.sum (List.map_congr_left fun e he => ?_)
      dsimp only [Function.comp_def]; cases e with
      | projBorrows σ _ R =>
        dsimp only [AbsProjEntry.substLoan]; rw [SymBValEnv.get?_substLoan]
        cases hg : Γ_symB.get? σ with | none => rfl | some entry =>
          have hPσ : Ω.containsSymB σ := Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsSymB]⟩⟩)
          dsimp only [Option.map_some, SymBValEntry.substLoan, symBInnerFracSum]
          rw [osl_typedValShrFracSum_sym_substLoan krate ℓ_new ℓ_old ℓ_root hroot R entry.fracMap entry.valSym entry.origTy (hfr_sb σ entry (Or.inl hPσ) hg).2,
              osl_symBInnerFracSumCore_sym_substLoan krate ℓ_new ℓ_old ℓ_root hroot R entry.inner entry.valSym entry.origTy (hfr_in σ entry (Or.inl hPσ) hg).2]
      | _ => rfl
    rw [hz.1, hz.2, hpb]
  have hcomp : complSymsShrFracSum krate (Γ_symB.substLoan ℓ_new ℓ_old) id ℓ_root' complSyms =
      complSymsShrFracSum krate Γ_symB id ℓ_root complSyms := by
    unfold complSymsShrFracSum; refine congrArg List.sum (List.map_congr_left fun σ hσ => ?_)
    rw [SymBValEnv.get?_substLoan]; cases hg : Γ_symB.get? σ with | none => rfl | some entry =>
      dsimp only [Option.map_some, SymBValEntry.substLoan, symBInnerFracSum]
      rw [osl_typedValShrFracSum_sym_substLoan krate ℓ_new ℓ_old ℓ_root hroot [.erased] entry.fracMap entry.valSym entry.origTy (hfr_sb σ entry (Or.inr hσ) hg).2,
          osl_symBInnerFracSumCore_sym_substLoan krate ℓ_new ℓ_old ℓ_root hroot [.erased] entry.inner entry.valSym entry.origTy (hfr_in σ entry (Or.inr hσ) hg).2]
  exact congr (congrArg (· + ·) (congr (congrArg (· + ·) (congr (congrArg (· + ·) hloc) han)) habs)) hcomp

theorem os_val_substLoan_containsLoan_rev_core (ℓ_new ℓ_old ℓ' : LLBC.Loan) :
    ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).containsLoan ℓ' = true →
      ∃ ℓ₀, v.containsLoan ℓ₀ = true ∧ ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
  intro v; induction v using SymVal.ind with
  | loanMut ℓ₀ _ | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    intro h; exact ⟨ℓ₀, by simp [SymVal.containsLoan], by simpa [SymVal.substLoan, SymVal.containsLoan] using h.symm⟩
  | borrowMut ℓ₀ _ ih | loanShr ℓ₀ _ ih =>
    intro h; simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with heq | hs
    · exact ⟨ℓ₀, by simp [SymVal.containsLoan], by simpa using heq⟩
    · obtain ⟨ℓ₁, h1, he⟩ := ih hs; exact ⟨ℓ₁, by simp [SymVal.containsLoan, h1], he⟩
  | box _ ih =>
    intro h; obtain ⟨ℓ₀, h0, he⟩ := ih (by simpa [SymVal.substLoan, SymVal.containsLoan] using h)
    exact ⟨ℓ₀, by simpa [SymVal.containsLoan] using h0, he⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsLoan,
      List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h
    rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩; obtain ⟨ℓ₀, h0, he⟩ := ih f hf hc
    exact ⟨ℓ₀, by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h0⟩, he⟩
  | _ => intro h; simp [SymVal.substLoan, SymVal.containsLoan] at h

theorem os_substLoan_containsLoan_ren_rev {Ω : SymState} {ℓ_new ℓ_old ℓ₀ : LLBC.Loan}
    (hfresh : Ω.LoanFresh ℓ_new) (hne : ℓ₀ ≠ ℓ_new)
    (hc : (Ω.substLoan ℓ_new ℓ_old).containsLoan (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀)) :
    Ω.containsLoan ℓ₀ := by
  have hinj_ren : ∀ ℓ₁, ℓ₁ ≠ ℓ_new →
      (if ℓ₁ == ℓ_old then ℓ_new else ℓ₁) = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) → ℓ₁ = ℓ₀ := by
    intro ℓ₁ h1 heq
    by_cases a : ℓ₁ = ℓ_old <;> by_cases b : ℓ₀ = ℓ_old
    · exact a.trans b.symm
    · simp [a, b] at heq; exact absurd heq.symm hne
    · simp [a, b] at heq; exact absurd heq h1
    · simpa [a, b] using heq
  rcases hc with ⟨x, v', hx, hc'⟩ | ⟨u, v', hu, hc'⟩ | hst | ⟨A', hA', hc'⟩
  · simp only [SymState.substLoan, SymState.getLocal?, Std.ExtTreeMap.getElem?_map, Option.map_eq_some_iff] at hx
    rcases hx with ⟨s, hs, heq⟩; cases s with | dead _ => cases heq | live v =>
      simp only [LocalSlot.substLoan, LocalSlot.live.injEq] at heq; subst heq
      obtain ⟨ℓ₁, h1, hren⟩ := os_val_substLoan_containsLoan_rev_core ℓ_new ℓ_old _ v hc'
      have h1_ne : ℓ₁ ≠ ℓ_new := fun h => hfresh (h ▸ Or.inl ⟨x, v, hs, h1⟩)
      exact Or.inl ⟨x, v, hs, hinj_ren ℓ₁ h1_ne hren.symm ▸ h1⟩
  · simp only [SymState.substLoan, SymState.getAnon?, Std.ExtTreeMap.getElem?_map, Option.map_eq_some_iff] at hu
    rcases hu with ⟨v, hv, rfl⟩
    obtain ⟨ℓ₁, h1, hren⟩ := os_val_substLoan_containsLoan_rev_core ℓ_new ℓ_old _ v hc'
    have h1_ne : ℓ₁ ≠ ℓ_new := fun h => hfresh (h ▸ Or.inr (Or.inl ⟨u, v, hv, h1⟩))
    exact Or.inr (Or.inl ⟨u, v, hv, hinj_ren ℓ₁ h1_ne hren.symm ▸ h1⟩)
  · simp only [SymState.substLoan, SymState.getStaticLoan?] at hst
    by_cases h0 : ℓ₀ = ℓ_old
    · simp only [h0, beq_self_eq_true, ↓reduceIte] at hst
      exact absurd (Or.inr (Or.inr (Or.inl hst))) hfresh
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hst
      exact Or.inr (Or.inr (Or.inl hst))
  · simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
    simp only [RegionAbs.substLoan, RegionAbs.containsLoan, List.any_eq_true, List.mem_map] at hc'
    rcases hc' with ⟨_, ⟨e, he, rfl⟩, hce⟩
    have hrev : ∃ ℓ₁, e.containsLoan ℓ₁ = true ∧ (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) = (if ℓ₁ == ℓ_old then ℓ_new else ℓ₁) := by
      cases e with
      | loanMut ℓ₁ _ | borrowShr ℓ₁ _ =>
        exact ⟨ℓ₁, by simp [AbsProjEntry.containsLoan],
          beq_iff_eq.mp (by simpa [AbsProjEntry.substLoan, AbsProjEntry.containsLoan] using hce)⟩
      | borrowMut ℓ₁ v =>
        simp only [AbsProjEntry.substLoan, AbsProjEntry.containsLoan, Bool.or_eq_true] at hce
        rcases hce with h | h
        · exact ⟨ℓ₁, by simp [AbsProjEntry.containsLoan], beq_iff_eq.mp h⟩
        · obtain ⟨ℓ₂, h2, hr⟩ := os_val_substLoan_containsLoan_rev_core ℓ_new ℓ_old _ v h
          exact ⟨ℓ₂, by simp [AbsProjEntry.containsLoan, h2], hr⟩
      | loanShr ℓ₁ v =>
        simp only [AbsProjEntry.substLoan, AbsProjEntry.containsLoan, Bool.or_eq_true] at hce
        rcases hce with h | h
        · exact ⟨ℓ₁, by simp [AbsProjEntry.containsLoan], beq_iff_eq.mp h⟩
        · obtain ⟨ℓ₂, h2, hr⟩ := os_val_substLoan_containsLoan_rev_core ℓ_new ℓ_old _ v h
          exact ⟨ℓ₂, by simp [AbsProjEntry.containsLoan, h2], hr⟩
      | _ => simp [AbsProjEntry.substLoan, AbsProjEntry.containsLoan] at hce
    obtain ⟨ℓ₁, h1, hren⟩ := hrev
    have h1_ne : ℓ₁ ≠ ℓ_new := fun h => hfresh (h ▸ Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, h1⟩⟩)))
    exact Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hinj_ren ℓ₁ h1_ne hren.symm ▸ h1⟩⟩))

theorem os_callShrWandsBag_substLoan {S : ShrLoanPin T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} (bag : CallShrWandsBag T GF Eff pc S L γt) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr : (∀ w ∈ bag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ_new) ∧
        (∀ p ∈ w.retCollected, p.1 ≠ ℓ_new) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_new)) ∧
      (∀ r ∈ bag.relays, r.ℓ_root ≠ ℓ_new))
    (hret : ∀ w ∈ bag.wands, ∀ p ∈ w.retCollected, (S.get? (L p.1)).isSome = true)
    (hpark : ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, (S.get? (L p.ℓ_in)).isSome = true) :
    ∃ bag' : CallShrWandsBag T GF Eff pc S L' γt,
      (bag.inv ⊢@{IProp GF} bag'.inv) ∧
      (∀ w' ∈ bag'.wands, ∀ p ∈ w'.retCollected, (S.get? (L' p.1)).isSome = true) ∧
      (∀ w' ∈ bag'.wands, ∀ p ∈ w'.parkedIn, (S.get? (L' p.ℓ_in)).isSome = true) ∧
      (∀ Γ_symB Γ_symB_free, CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free bag →
        CallShrWandsBag.symBFreeCoherent (Γ_symB.substLoan ℓ_new ℓ_old) (Γ_symB_free.substLoan ℓ_new ℓ_old) bag') ∧
      (∀ Ω F_abs F_abs_free, Ω.LoanFresh ℓ_new →
        CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag →
        CallShrWandsBag.fAbsFreeCoherent (Ω.substLoan ℓ_new ℓ_old)
          (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old))
          (fun aid => (F_abs_free aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) bag') ∧
      (∀ s' ∈ bag'.subpins, ∃ s ∈ bag.subpins, s'.e_half = s.e_half.substLoan ℓ_new ℓ_old) ∧
      (∀ ℓ_r, ℓ_r ≠ ℓ_new → bag'.cancelledFracSym (if ℓ_r == ℓ_old then ℓ_new else ℓ_r) = bag.cancelledFracSym ℓ_r) ∧
      bag'.addrPins = bag.addrPins ∧
      (∀ r ∈ bag.relays, ∃ r' ∈ bag'.relays, r'.ℓ_phys = r.ℓ_phys ∧ r'.q_tot = r.q_tot ∧ r'.pin = r.pin) := by
  let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
  let trW : ∀ w ∈ bag.wands, CallShrRegionWand T GF Eff pc S L' γt := fun w hw =>
    { ownerAid := w.ownerAid, retLoans := w.retLoans.map fun p => (ren p.1, p.2)
      retCollected := w.retCollected.map fun p => (ren p.1, p.2)
      parkedIn := w.parkedIn.map fun p => { p with ℓ_in := ren p.ℓ_in }
      held := w.held, inTokensProp := w.inTokensProp
      wand := by
        iintro Hh Hp Hreqs; ihave H1 := w.wand $$ Hh; ihave H2 := H1 $$ Hp
        iapply H2; iapply (os_interpAbsLoanShrIn_substLoan γt ℓ_new ℓ_old hL_new hL_ne w.retLoans (hfr.1 w hw).1).1; iexact Hreqs
      hinTokens := w.hinTokens.trans (by
        have hmap : ((w.parkedIn.map fun p => { p with ℓ_in := ren p.ℓ_in }).map fun p => (p.ℓ_in, p.q_in)) =
            (w.parkedIn.map fun p => (p.ℓ_in, p.q_in)).map fun p => (ren p.1, p.2) := by
          simp only [List.map_map]; rfl
        rw [hmap]; exact (os_interpAbsLoanShrIn_substLoan γt ℓ_new ℓ_old hL_new hL_ne _ fun q hq => by
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact (hfr.1 w hw).2.2 p hp).2) }
  let trS : SubpinShrParkEntry T GF Eff pc S γt → SubpinShrParkEntry T GF Eff pc S γt := fun s =>
    { s with e_full := s.e_full.substLoan ℓ_new ℓ_old, e_half := s.e_half.substLoan ℓ_new ℓ_old }
  let trR : ∀ r ∈ bag.relays, CallRelayLedgerEntry T GF Eff pc S L' γt := fun r hr =>
    { ℓ_root := ren r.ℓ_root, ℓ_phys := r.ℓ_phys, pin := r.pin, q_ret := r.q_ret, q_tot := r.q_tot
      hL := (osib_substLoan_loan_eq hL_new hL_ne (hfr.2 r hr)).trans r.hL, hS := r.hS }
  let bag' : CallShrWandsBag T GF Eff pc S L' γt :=
    { wands := bag.wands.attach.map fun p => trW p.1 p.2
      subpins := bag.subpins.map trS, relays := bag.relays.attach.map fun p => trR p.1 p.2
      addrPins := bag.addrPins }
  have hcanc_eq : ∀ ℓ_r, ℓ_r ≠ ℓ_new → bag'.cancelledFracSym (ren ℓ_r) = bag.cancelledFracSym ℓ_r := fun ℓ_r hne_r =>
    CallShrWandsBag.cancelledFracSym_substLoan bag bag' ℓ_new ℓ_old ℓ_r (by
      dsimp only [bag']; rw [List.map_map]
      suffices h : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt))
          (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S L' γt),
          (∀ w hw, (tw w hw).parkedIn = w.parkedIn.map fun p => { p with ℓ_in := ren p.ℓ_in }) →
          (ws.attach.map fun p => (tw p.1 p.2).parkedIn) = ws.map fun w => w.parkedIn.map fun p => { p with ℓ_in := ren p.ℓ_in } from
        h bag.wands trW fun _ _ => rfl
      intro ws; induction ws with | nil => intro _ _; rfl | cons w ws ih =>
        intro tw hp; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hp w (.head _)]
        exact congrArg _ (ih (fun z hz => tw z (.tail _ hz)) (fun z hz => hp z (.tail _ hz))))
      (fun w hw => (hfr.1 w hw).2.2) hne_r
  have hpark_frac_eq : ∀ aid idx, bag'.parkedActiveFracAt aid idx = bag.parkedActiveFracAt aid idx :=
    os_bag_parkedActiveFracAt_congr bag' bag (by
      dsimp only [bag']; rw [List.map_map]
      suffices h : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt))
          (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S L' γt),
          (∀ w hw, (tw w hw).parkedIn = w.parkedIn.map fun p => { p with ℓ_in := ren p.ℓ_in }) →
          (ws.attach.map fun p => (tw p.1 p.2).parkedIn.map fun q => (q.isCancelled, q.aid, q.idx, q.q_in)) =
            ws.map fun w => w.parkedIn.map fun q => (q.isCancelled, q.aid, q.idx, q.q_in) from
        h bag.wands trW fun _ _ => rfl
      intro ws; induction ws with
      | nil => intro _ _; rfl
      | cons w ws ih =>
        intro tw hp; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hp w (.head _)]
        exact congrArg _ (ih (fun z hz => tw z (.tail _ hz)) (fun z hz => hp z (.tail _ hz))))
  refine ⟨bag', ?_, ?_, ?_, ?_, ?_, ?_, hcanc_eq, rfl,
    fun r hr => ⟨trR r hr, List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_attach _ _, rfl⟩, rfl, rfl, rfl⟩⟩
  · unfold CallShrWandsBag.inv; dsimp only [bag']
    refine BI.sep_mono ?_ (BI.sep_mono ?_ .rfl)
    · rw [BigSepL.bigSepL_map]
      suffices haux : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt))
          (hfr_ws : ∀ w ∈ ws, ∀ p ∈ w.retCollected, p.1 ≠ ℓ_new)
          (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S L' γt),
          (∀ w hw, (tw w hw).held = w.held ∧ (tw w hw).retCollected = w.retCollected.map fun p => (ren p.1, p.2)) →
          ([∗list] w ∈ ws, w.inv) ⊢@{IProp GF} ([∗list] p ∈ ws.attach, (tw p.1 p.2).inv) from
        haux bag.wands (fun w hw => (hfr.1 w hw).2.1) trW (fun _ _ => ⟨rfl, rfl⟩)
      intro ws; induction ws with | nil => intro _ _ _; exact .rfl | cons w ws ih =>
        intro hfr_ws tw htw; simp only [List.attach_cons]; iintro H
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hw, Hws⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hw]
        · unfold CallShrRegionWand.inv; rw [(htw w (.head _)).1, (htw w (.head _)).2]
          iapply (BI.sep_mono .rfl (os_interpAbsLoanShrIn_substLoan γt ℓ_new ℓ_old hL_new hL_ne w.retCollected (hfr_ws w (.head _))).2) $$ Hw
        · rw [BigSepL.bigSepL_map]
          iapply (ih (fun z hz => hfr_ws z (.tail _ hz)) (fun z hz => tw z (.tail _ hz)) (fun z hz => htw z (.tail _ hz)))
          iexact Hws
    · rw [BigSepL.bigSepL_map]
      suffices haux : ∀ (rs : List (CallRelayLedgerEntry T GF Eff pc S L γt))
          (tr : ∀ r ∈ rs, CallRelayLedgerEntry T GF Eff pc S L' γt),
          (∀ r hr, (tr r hr).retTok = r.retTok) →
          ([∗list] r ∈ rs, r.retTok) ⊢@{IProp GF} ([∗list] p ∈ rs.attach, (tr p.1 p.2).retTok) from
        haux bag.relays trR fun _ _ => rfl
      intro rs; induction rs with | nil => intro _ _; exact .rfl | cons r rs ih =>
        intro tr htr; simp only [List.attach_cons]; iintro H
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hr, Hrs⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hr]; { rw [htr r (.head _)]; iexact Hr }
        · rw [BigSepL.bigSepL_map]; iapply (ih (fun z hz => tr z (.tail _ hz)) (fun z hz => htr z (.tail _ hz))); iexact Hrs
  · intro w' hw' p hp; simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
    rcases hw' with ⟨w, hw, rfl⟩; dsimp only [trW] at hp; rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
    rw [osib_substLoan_loan_eq hL_new hL_ne ((hfr.1 w hw).2.1 p₀ hp₀)]; exact hret w hw p₀ hp₀
  · intro w' hw' p hp; simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
    rcases hw' with ⟨w, hw, rfl⟩; dsimp only [trW] at hp; rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
    rw [osib_substLoan_loan_eq hL_new hL_ne ((hfr.1 w hw).2.2 p₀ hp₀)]; exact hpark w hw p₀ hp₀
  · intro Γ_symB Γ_symB_free ⟨hsub, hnd, hsym⟩
    refine ⟨by simp [bag', hsub], by dsimp only [bag', trS]; rw [List.map_map]; exact hnd, fun σ => ⟨fun hno => ?_, fun s' hs' heq => ?_⟩⟩
    · simp only [SymBValEnv.get?_substLoan, (hsym σ).1 fun s hs => hno (trS s) (List.mem_map_of_mem hs)]
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
      have ⟨h1, h2⟩ := (hsym σ).2 s hs heq; simp [trS, SymBValEnv.get?_substLoan, h1, h2]
  · intro Ω F_abs F_abs_free hfresh ⟨hpk, ⟨hndr, hrrel⟩, hf, hwl⟩
    have hnd_r' : (bag'.relays.map (·.ℓ_root)).Nodup := by
      have hmap : bag'.relays.map (·.ℓ_root) = (bag.relays.map (·.ℓ_root)).map ren := by
        dsimp only [bag']; rw [List.map_map, List.map_map]
        suffices h : ∀ (rs : List (CallRelayLedgerEntry T GF Eff pc S L γt))
            (tr : ∀ r ∈ rs, CallRelayLedgerEntry T GF Eff pc S L' γt),
            (∀ r hr, (tr r hr).ℓ_root = ren r.ℓ_root) →
            (rs.attach.map fun p => (tr p.1 p.2).ℓ_root) = rs.map fun r => ren r.ℓ_root from
          h bag.relays trR fun _ _ => rfl
        intro rs; induction rs with | nil => intro _ _; rfl | cons r rs ih =>
          intro tr hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hr r (.head _)]
          exact congrArg _ (ih (fun z hz => tr z (.tail _ hz)) (fun z hz => hr z (.tail _ hz)))
      rw [hmap]; exact os_nodup_ren_loan hndr ℓ_new ℓ_old fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; exact hfr.2 r hr
    have hren_inj : ∀ {a b : LLBC.Loan}, a ≠ ℓ_new → b ≠ ℓ_new → ren a = ren b → a = b := fun {a b} ha hb heq => by
      by_cases ca : a = ℓ_old <;> by_cases cb : b = ℓ_old <;> simp_all [ren, Ne.symm]
    have hwl' : CallShrWandsBag.WandListWf (Ω.substLoan ℓ_new ℓ_old) bag'.wands bag'.relays := by
      have haux : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt)) (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S L' γt),
          (∀ w hw, (tw w hw).ownerAid = w.ownerAid ∧ (tw w hw).retLoans = (w.retLoans.map fun p => (ren p.1, p.2)) ∧
            (tw w hw).retCollected = (w.retCollected.map fun p => (ren p.1, p.2)) ∧
            (tw w hw).parkedIn = w.parkedIn.map fun p => { p with ℓ_in := ren p.ℓ_in }) →
          (∀ w ∈ ws, (∀ p ∈ w.retLoans, p.1 ≠ ℓ_new) ∧ (∀ p ∈ w.retCollected, p.1 ≠ ℓ_new) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_new)) →
          CallShrWandsBag.WandListWf Ω ws bag.relays →
          CallShrWandsBag.WandListWf (Ω.substLoan ℓ_new ℓ_old) (ws.attach.map fun p => tw p.1 p.2) bag'.relays := by
        intro ws; induction ws with | nil => intro _ _ _ _; trivial | cons w ws ih =>
          intro tw htw hfrw hw_w
          obtain ⟨ho, hrl, hrc, hpk_w⟩ := htw w (.head _)
          have hfw := hfrw w (.head _)
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
          refine ⟨⟨by
                rw [hrl]
                have h1 : ((w.retLoans.map fun p => (ren p.1, p.2)).map Prod.fst) = (w.retLoans.map Prod.fst).map ren := by
                  simp [List.map_map]
                rw [h1]
                exact os_nodup_ren_loan hw_w.1.1 ℓ_new ℓ_old fun ℓ hℓ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hℓ; exact hfw.1 p hp,
              fun p' hp' => by
                rw [hrl, List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
                obtain ⟨h1, pin, hpin, hsc⟩ := hw_w.1.2 p hp
                exact ⟨h1, pin, (osib_substLoan_loan_eq hL_new hL_ne (hfw.1 p hp)).symm ▸ hpin, hsc⟩⟩,
            fun p' hp' w' hw' q' hq' => by
              rw [hrl, List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
              rw [List.mem_map] at hw'; rcases hw' with ⟨⟨u, hu⟩, _, rfl⟩
              rw [(htw u (.tail _ hu)).2.1, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
              exact fun he => hw_w.2.1 p hp u hu q hq (hren_inj ((hfrw u (.tail _ hu)).1 q hq) (hfw.1 p hp) he),
            fun p' hp' => by
              rw [hrl, List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
              refine ⟨fun q' hq' => by
                  rw [hpk_w, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
                  exact fun he => (hw_w.2.2.1 p hp).1 q hq (hren_inj (hfw.2.2 q hq) (hfw.1 p hp) he),
                fun u' hu' q' hq' => by
                  rw [List.mem_map] at hu'; rcases hu' with ⟨⟨u, hu⟩, _, rfl⟩
                  rw [(htw u (.tail _ hu)).2.2.2, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
                  exact fun he => (hw_w.2.2.1 p hp).2 u hu q hq (hren_inj ((hfrw u (.tail _ hu)).2.2 q hq) (hfw.1 p hp) he)⟩,
            fun q' hq' hnc => by rw [hpk_w, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩; rw [ho]; exact hw_w.2.2.2.1 q hq hnc,
            fun q' hq' hqc => by
              rw [hpk_w, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
              obtain ⟨hsrc, hown⟩ := hw_w.2.2.2.2.1 q hq hqc
              refine ⟨hsrc.elim (fun ⟨A, hA, hid, sn, hsn⟩ => Or.inl ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA,
                  hid.trans ho.symm, sn.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨.loanShr q.ℓ_in sn, hsn, rfl⟩⟩)
                  (fun ⟨r, hr, h1⟩ => Or.inr ⟨trR r hr, by simp [bag', List.mem_map]; exact ⟨r, hr, rfl⟩, by simp [trR, h1]⟩),
                fun u' hu' pr' hpr' hnc' he => by
                  rw [List.mem_map] at hu'; rcases hu' with ⟨⟨u, hu⟩, _, rfl⟩
                  rw [(htw u (.tail _ hu)).2.1, List.mem_map] at hpr'; rcases hpr' with ⟨pr, hpr, rfl⟩
                  have hnc : pr ∉ u.retCollected := fun hm => hnc' (by rw [(htw u (.tail _ hu)).2.2.1]; exact List.mem_map_of_mem hm)
                  exact (htw u (.tail _ hu)).1.trans ((hown u hu pr hpr hnc (hren_inj ((hfrw u (.tail _ hu)).1 pr hpr) (hfw.2.2 q hq) he)).trans ho.symm)⟩,
            by
              rw [hrc]
              have h1 : ((w.retCollected.map fun p => (ren p.1, p.2)).map Prod.fst) = (w.retCollected.map Prod.fst).map ren := by
                simp [List.map_map]
              rw [h1]
              exact os_nodup_ren_loan hw_w.2.2.2.2.2.1 ℓ_new ℓ_old fun ℓ hℓ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hℓ; exact hfw.2.1 p hp,
            fun c' hc' => by rw [hrc, List.mem_map] at hc'; rcases hc' with ⟨c, hc, rfl⟩; rw [hrl]; exact List.mem_map_of_mem (hw_w.2.2.2.2.2.2.1 c hc),
            fun p' hp' hnc => by
              rw [hrl, List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
              have hpn : p ∉ w.retCollected := fun hm => hnc (by rw [hrc]; exact List.mem_map_of_mem hm)
              rcases hw_w.2.2.2.2.2.2.2.1 p hp hpn with ⟨A, hA, hid, sn, hsn⟩ | ⟨r, hr, h1, h2⟩
              · exact Or.inl ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, hid.trans ho.symm,
                  sn.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨.loanShr p.1 sn, hsn, rfl⟩⟩
              · exact Or.inr ⟨trR r hr, by simp [bag', List.mem_map]; exact ⟨r, hr, rfl⟩, by simp [trR, h1], h2⟩,
            ih (fun z hz => tw z (.tail _ hz)) (fun z hz => htw z (.tail _ hz)) (fun z hz => hfrw z (.tail _ hz)) hw_w.2.2.2.2.2.2.2.2⟩
      exact haux bag.wands trW (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) hfr.1 hwl
    refine ⟨fun w' hw' p' hp' hnc => ?_, ⟨hnd_r', fun r' hr' => ?_⟩, fun A' hA' => ?_, hwl'⟩
    · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
      rcases hw' with ⟨w, hw, rfl⟩; dsimp only [trW] at hp'; rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
      obtain ⟨A, hA, hid, ty, he⟩ := hpk w hw p hp hnc
      exact ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, hid, ty, by
        dsimp only [RegionAbs.substLoan]; rw [List.getElem?_map, he]; rfl⟩
    · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hr'
      rcases hr' with ⟨r, hr, rfl⟩; obtain ⟨hnc, hsm⟩ := hrrel r hr
      exact ⟨fun hc => hnc (os_substLoan_containsLoan_ren_rev hfresh (hfr.2 r hr) hc),
        by dsimp only [trR]; rw [hcanc_eq r.ℓ_root (hfr.2 r hr)]; exact hsm⟩
    · simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      obtain ⟨hnp, hl1, hl2, hloop⟩ := hf A hA
      have hnp' : ∀ f ∈ (F_abs A.id).map (AbsEntryFrac.substLoan ℓ_new ℓ_old), f ≠ .parked := by
        intro f hf; rcases List.mem_map.mp hf with ⟨f₀, hf₀, rfl⟩
        cases f₀ <;> simp only [AbsEntryFrac.substLoan, ne_eq, reduceCtorEq, not_false_eq_true]
        exact fun _ => hnp .parked hf₀ rfl
      refine ⟨hnp', by simpa [RegionAbs.substLoan] using hl1, by simpa [RegionAbs.substLoan] using hl2, fun idx e' he' => ?_⟩
      dsimp only [RegionAbs.substLoan] at he'; rw [Option.mem_def, List.getElem?_map, Option.map_eq_some_iff] at he'
      rcases he' with ⟨e, he, rfl⟩; have h0 := hloop idx e (Option.mem_def.mpr he)
      cases e with
      | borrowShr ℓ_in ty =>
        dsimp only [AbsProjEntry.substLoan]
        refine ⟨fun w' hw' p' hp' hnc ha hi => ?_, ?_⟩
        · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
          rcases hw' with ⟨w, hw, rfl⟩; dsimp only [trW] at hp'; rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
          rw [h0.1 w hw p hp hnc ha hi]
        · dsimp only [RegionAbs.substLoan]; rw [hpark_frac_eq A.id idx]
          rcases h0.2 with ⟨hz, heq⟩ | ⟨hpos, q_tot, hfa, hdisj⟩
          · exact Or.inl ⟨hz, by simp only [List.getElem?_map, heq]⟩
          · refine Or.inr ⟨hpos, q_tot, by simp only [List.getElem?_map, hfa]; rfl, ?_⟩
            rcases hdisj with ⟨hpk, hqv⟩ | ⟨q_free, hff, hqv⟩
            · exact Or.inl ⟨by simp only [List.getElem?_map, hpk]; rfl, hqv⟩
            · exact Or.inr ⟨q_free, by simp only [List.getElem?_map, hff]; rfl, hqv⟩
      | loanMut _ _ | borrowMut _ _ | loanShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
        dsimp only [AbsProjEntry.substLoan, RegionAbs.substLoan] at h0 ⊢; simp only [List.getElem?_map, h0]
  · intro s' hs'; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'; exact ⟨s, hs, rfl⟩

theorem AbsShrLoanLedger_substLoan_full {env : HiTypeEnv T GF Eff pc}
    {L L' : LLBC.Loan → LLBC.Loan} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {complSyms : List SymId}
    {cancelledSym cancelledSym' : LLBC.Loan → Rat}
    (absLedger : AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)
    (ℓ_new ℓ_old : LLBC.Loan) (hfresh : Ω.LoanFresh ℓ_new)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false)
    (hfr_in : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.inner.containsLoanShr ℓ_new = false ∧ e.inner.containsBorrowShrRes ℓ_new = false)
    (hshr_ne : ∀ A ∈ Ω.abs, ∀ p ∈ shrReqs A.id, p.1 ≠ ℓ_new)
    (hcanc : ∀ e ∈ absLedger.entries,
      cancelledSym' (if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root) = cancelledSym e.ℓ_root := by intros; rfl) :
    let F_loc' : LocalId → BorShrFracMap := fun y => (F_loc y).renameLoan ℓ_new ℓ_old
    let F_anon' : LLBC.Unnamed → BorShrFracMap := fun u => (F_anon u).renameLoan ℓ_new ℓ_old
    let F_abs' : AbsId → List AbsEntryFrac := fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
    let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun aid =>
      (shrReqs aid).map fun p => (if p.1 == ℓ_old then ℓ_new else p.1, p.2)
    ∃ absLedger' : AbsShrLoanLedger T GF Eff pc env L' (Γ_symB.substLoan ℓ_new ℓ_old) S γt
        (Ω.substLoan ℓ_new ℓ_old) F_loc' F_anon' F_abs' shrReqs' complSyms cancelledSym',
      (absLedger.inv ⊢@{IProp GF} absLedger'.inv) ∧
      ∀ e' ∈ absLedger'.entries, ∃ e ∈ absLedger.entries,
        e'.aid = e.aid ∧ e'.ℓ_root = (if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root) ∧
        e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin := by
  intro F_loc' F_anon' F_abs' shrReqs'
  have hfr_abs_e : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.containsLoan ℓ_new = false := fun A hA e he =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
  let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
  let tr : ∀ e ∈ absLedger.entries,
      AbsShrLoanLedgerEntry T GF Eff pc env L' (Γ_symB.substLoan ℓ_new ℓ_old) S γt
        (Ω.substLoan ℓ_new ℓ_old) F_loc' F_anon' F_abs' shrReqs' complSyms cancelledSym' := fun e he =>
    have hne_root : e.ℓ_root ≠ ℓ_new := fun h0 => by
      subst h0; obtain ⟨A, hA, _, snap, hs⟩ := e.hosted
      have := hfr_abs_e A hA (.loanShr e.ℓ_root snap) hs; simp [AbsProjEntry.containsLoan] at this
    have hhost' : ∃ A' ∈ (Ω.substLoan ℓ_new ℓ_old).abs, A'.id = e.aid ∧
        ∃ snap : SymVal, .loanShr (ren e.ℓ_root) snap ∈ A'.entries := by
      obtain ⟨A, hA, hid, snap, hs⟩ := e.hosted
      exact ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, hid, snap.substLoan ℓ_new ℓ_old,
        List.mem_map.mpr ⟨.loanShr e.ℓ_root snap, hs, rfl⟩⟩
    { aid := e.aid, ℓ_root := ren e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
      q_ret := e.q_ret, q_tot := e.q_tot, hosted := hhost'
      hL := (osib_substLoan_loan_eq hL_new hL_ne hne_root).trans e.hL, hS := e.hS
      hq_tot := fun A' hA' hid hc q hq => by
        simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
        rw [os_shrReqsLookup_substLoan ℓ_new ℓ_old (shrReqs e.aid) e.ℓ_root
          (fun p hp => hshr_ne A hA p (hid ▸ hp)) hne_root] at hq
        exact e.hq_tot A hA hid hc q hq
      hscaledQtot := e.hscaledQtot
      hsum := by
        rw [os_stateShrFracSumSym_substLoan env.krate S.ownsSnapFn ℓ_new ℓ_old e.ℓ_root
          hfresh hne_root hL_new hL_ne hfr_sb hfr_in, hcanc e he]
        exact e.hsum }
  let entries' := absLedger.entries.attach.map fun p => tr p.1 p.2
  have hnd' : (entries'.map (·.ℓ_root)).Nodup := by
    have hmap : entries'.map (·.ℓ_root) = (absLedger.entries.map (·.ℓ_root)).map ren := by
      dsimp only [entries']; rw [List.map_map, List.map_map]
      suffices h : ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym))
          (tx : ∀ e ∈ xs, AbsShrLoanLedgerEntry T GF Eff pc env L' (Γ_symB.substLoan ℓ_new ℓ_old) S γt
            (Ω.substLoan ℓ_new ℓ_old) F_loc' F_anon' F_abs' shrReqs' complSyms cancelledSym'),
          (∀ e he, (tx e he).ℓ_root = ren e.ℓ_root) →
          (xs.attach.map fun p => (tx p.1 p.2).ℓ_root) = xs.map fun e => ren e.ℓ_root from
        h absLedger.entries tr fun _ _ => rfl
      intro xs; induction xs with | nil => intro _ _; rfl | cons e es ih =>
        intro tx hrt; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hrt e (.head _)]
        exact congrArg _ (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hrt x (.tail _ hx)))
    rw [hmap]; exact os_nodup_ren_loan absLedger.nodupRoot ℓ_new ℓ_old fun ℓ hℓ => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hℓ; intro h0; subst h0
      obtain ⟨A, hA, _, snap, hs⟩ := e.hosted
      have := hfr_abs_e A hA (.loanShr e.ℓ_root snap) hs; simp [AbsProjEntry.containsLoan] at this
  let absLedger' : AbsShrLoanLedger T GF Eff pc env L' (Γ_symB.substLoan ℓ_new ℓ_old) S γt
      (Ω.substLoan ℓ_new ℓ_old) F_loc' F_anon' F_abs' shrReqs' complSyms cancelledSym' :=
    { entries := entries', nodupRoot := hnd'
      covers := fun ℓ' ⟨A', hA', snap', hs'⟩ => by
        simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
        simp only [RegionAbs.substLoan, List.mem_map] at hs'; rcases hs' with ⟨e₀, he₀, heq⟩
        cases e₀ with
        | loanShr ℓ₀ snap₀ =>
          simp only [AbsProjEntry.substLoan, AbsProjEntry.loanShr.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          obtain ⟨e, he, hroot⟩ := absLedger.covers ℓ₀ ⟨A, hA, snap₀, he₀⟩
          exact ⟨tr e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, by dsimp only [tr]; rw [hroot]⟩
        | _ => simp [AbsProjEntry.substLoan] at heq }
  refine ⟨absLedger', ?_, fun e' he' => ?_⟩
  · unfold AbsShrLoanLedger.inv; dsimp only [absLedger', entries']
    suffices h : ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym))
        (tx : ∀ e ∈ xs, AbsShrLoanLedgerEntry T GF Eff pc env L' (Γ_symB.substLoan ℓ_new ℓ_old) S γt
          (Ω.substLoan ℓ_new ℓ_old) F_loc' F_anon' F_abs' shrReqs' complSyms cancelledSym'),
        (∀ e he, (tx e he).retTok = e.retTok) →
        ([∗list] e ∈ xs, e.retTok) ⊢@{IProp GF} ([∗list] e ∈ (xs.attach.map fun p => tx p.1 p.2), e.retTok) from
      h absLedger.entries tr fun _ _ => rfl
    intro xs; induction xs with | nil => intro _ _; exact .rfl | cons e es ih =>
      intro tx hrt; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
      iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨He, Hes⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [He]; { rw [hrt e (.head _)]; iexact He }
      · iapply (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hrt x (.tail _ hx))); iexact Hes
  · simp only [absLedger', entries', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at he'
    rcases he' with ⟨e, he, rfl⟩; exact ⟨e, he, rfl, rfl, rfl, rfl⟩

theorem AbsShrLoanLedger_substLoan {env : HiTypeEnv T GF Eff pc}
    {L L' : LLBC.Loan → LLBC.Loan} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {complSyms : List SymId}
    {cancelledSym cancelledSym' : LLBC.Loan → Rat}
    (absLedger : AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)
    (ℓ_new ℓ_old : LLBC.Loan) (hfresh : Ω.LoanFresh ℓ_new)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false)
    (hfr_in : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.inner.containsLoanShr ℓ_new = false ∧ e.inner.containsBorrowShrRes ℓ_new = false)
    (hshr_ne : ∀ A ∈ Ω.abs, ∀ p ∈ shrReqs A.id, p.1 ≠ ℓ_new)
    (hcanc : ∀ e ∈ absLedger.entries,
      cancelledSym' (if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root) = cancelledSym e.ℓ_root := by intros; rfl) :
    let F_loc' : LocalId → BorShrFracMap := fun y => (F_loc y).renameLoan ℓ_new ℓ_old
    let F_anon' : LLBC.Unnamed → BorShrFracMap := fun u => (F_anon u).renameLoan ℓ_new ℓ_old
    let F_abs' : AbsId → List AbsEntryFrac := fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
    let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun aid =>
      (shrReqs aid).map fun p => (if p.1 == ℓ_old then ℓ_new else p.1, p.2)
    ∃ absLedger' : AbsShrLoanLedger T GF Eff pc env L' (Γ_symB.substLoan ℓ_new ℓ_old) S γt
        (Ω.substLoan ℓ_new ℓ_old) F_loc' F_anon' F_abs' shrReqs' complSyms cancelledSym',
      absLedger.inv ⊢@{IProp GF} absLedger'.inv :=
  let ⟨absLedger', hi, _⟩ := AbsShrLoanLedger_substLoan_full absLedger ℓ_new ℓ_old hfresh
    hL_new hL_ne hfr_sb hfr_in hshr_ne hcanc
  ⟨absLedger', hi⟩

end LedgerAPI

end Aeneas.IrisWP
