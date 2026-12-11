/-
  LLBC Polymorphic Call-Intrinsic, Special-Op, Dynamic-Trampoline, Promoted-Cache & Unwind WP
  (`LLBC/CallIntrinsicWP.lean`).

  Wave 3 Part 4B (Bridges Wave 1a `IrisExt`, `LLBC.LivePlaceExtWP`, `Poly.MonoSpecialSound`,
  and `Poly.MonoPromotedSound` directly into `LLBC`'s `LFnSpec` / `lfn_spec` / `LCfgWP` /
  `LUnwindFnSpec` over `FunInst` / `TermInst` / `CalleeInst`):

  - Section 1: Special-Op Synthesized Functions (`FunInst.asSpecialOp` / `SpecialOpFunInst` →
    `lfn_spec` / `ldiverging_fn_spec` for `is_val_statically_known`, `needs_drop`,
    `assert_zero_valid`, `assert_inhabited`, `atomic:fence`, `atomic:load`, `atomic:store`,
    `atomic:cxchg`/`cxchgweak`, and `atomic:xadd`/`xsub`/`xchg`/`or`/`and`/`xor`).
  - Section 2: Dynamic Dispatch Trampolines & Supertrait VTable Getters (`SuperVTableGetterBody`,
    `DynDispatchTrampolineBody` direct & chain, `CalleeInst.asDynDispatchTrampoline`,
    `TermInst.asCallDynByValTrampoline` → `lfn_spec` & `LCfgWP`).
  - Section 3: Promoted & Const/Static-Init Cache Functions (`PromotedFunInst.constOrPromotedOuter`,
    `PromotedFunInst.constOrPromotedInner` → `lfn_spec` via `PromotedCacheWP`, plus `R32-M1`
    max-align helper `global_init_res_uninit_place_pts_maxAlign`).
  - Section 4: Extended Intrinsics (`Allocate`, `Deallocate`, `RawEq`, `PointerExposeProvenance`,
    `PointerWithExposedProvenance` lifted from `LivePlaceExtWP` into `LCfgWP`, plus polymorphic
    `TermInst.intrinsic` wrappers reusing `StmtWP` and `LivePlaceExtWP`).
  - Section 5: Unwinding Calls & Unwind Terminators (`LUnwindFnSpec`, `lunwind_fn_wp`,
    `lunwind_fn_spec`, `ldiverging_unwind_fn_spec`, `lcfg_call_unwind_*`, `GetUnwindPayload`,
    `StartUnwind`, `StopUnwind`, `ResumeUnwind` in `LCfgWP` + `TermInst` wrappers).
-/
import Proofs.LLBC.CallCoreWP
import Proofs.LLBC.LivePlaceExtWP
import Proofs.LLBC.IrisExt.LiveAtomicSpecialWP
import Proofs.LLBC.IrisExt.LiveDynTrampolineWP
import Proofs.LLBC.IrisExt.PromotedCacheWP
import Proofs.LLBC.IrisExt.UnwindCallWP
import Proofs.LLBC.Poly.MonoSpecialSound
import Proofs.LLBC.Poly.MonoPromotedSound

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC.IrisExt

/-! ## Section 1: Special-Op Synthesized Functions (`FunInst.specialOp` → `lfn_spec`) -/

section SpecialOpLifting

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

/-- Lift any `live_fn_spec` (which takes no `LLBCThreadId`/`NaPool` directly) into `lfn_spec`,
    framing `NaPool γt F` across the call. -/
theorem lfn_spec_of_live_fn_spec (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (P : SpecList (MrValue × Ty) → IProp GF) (Q : MrValue → IProp GF) :
    live_fn_spec pc.env TermPost func P Q ⊢@{IProp GF}
      lfn_spec pc TermPost func ⟨fun _ args => P args, fun _ rv => Q rv⟩ := by
  unfold live_fn_spec lfn_spec lfn_wp live_fn_wp
  iintro #Hspec
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre Hret Hargs Hdst [Hpool Hcont]
  · ipureintro; exact hp
  · iintro %rv %cth %hjmp Hpost Hpts
    iapply Hcont $$ [] [Hpost Hpool] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost]; · iexact Hpost
      iexact Hpool

/-- Lift any `live_diverging_fn_spec` into `ldiverging_fn_spec`, discarding `NaPool γt F`. -/
theorem ldiverging_fn_spec_of_live_diverging_fn_spec (pc : ProgCtx T)
    (TermPost : TerminationInfo → IProp GF)
    (func : Function) (P : SpecList (MrValue × Ty) → IProp GF) :
    live_diverging_fn_spec pc.env TermPost func P ⊢@{IProp GF}
      ldiverging_fn_spec pc TermPost func (fun _ args => P args) := by
  unfold live_diverging_fn_spec ldiverging_fn_spec ldiverging_fn_wp live_diverging_fn_wp
  iintro #Hspec
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, _Hpool⟩ Hret Hargs
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre Hret Hargs
  ipureintro; exact hp

private theorem specialOp_validatableThin_nil (fn : Function) :
    ValidatableThinSpecialArgs fn (([] : List Nat).map (fun l => .Validate (.Local ⟨mkName l⟩) true)) :=
  fun _ hs => by simp at hs

private theorem specialOp_validatable_1
    (fn : Function) (ptrId : Nat) (ptrTy : Ty)
    (hargs : fn.args = [⟨mkName ptrId⟩])
    (hptr_ty : fn.locals.get ⟨mkName ptrId⟩ = some ptrTy)
    (hptr_no : ptrTy.hasNoSafePtrs = true)
    (args : SpecList (MrValue × Ty))
    (h : ∀ p ∈ fn.args.zip args, p.1 = ⟨mkName ptrId⟩ → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) :
    ValidatableSpecialArgs fn ([ptrId].map (fun l => .Validate (.Local ⟨mkName l⟩) true)) args := by
  intro s hs
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hs
  subst hs
  refine ⟨⟨mkName ptrId⟩, by simp [hargs], rfl, ptrTy, hptr_ty, hptr_no, ?_⟩
  by_cases hthin : IsAbiThinTarget ptrTy
  · exact Or.inl hthin
  · exact Or.inr fun p hp hloc => (h p hp hloc).resolve_right hthin

private theorem specialOp_validatable_2
    (fn : Function) (id1 id2 : Nat) (ty1 ty2 : Ty)
    (hargs : fn.args = [⟨mkName id1⟩, ⟨mkName id2⟩])
    (hty1 : fn.locals.get ⟨mkName id1⟩ = some ty1) (hno1 : ty1.hasNoSafePtrs = true)
    (hty2 : fn.locals.get ⟨mkName id2⟩ = some ty2) (hno2 : ty2.hasNoSafePtrs = true)
    (args : SpecList (MrValue × Ty))
    (h : ∀ p ∈ fn.args.zip args,
      (p.1 = ⟨mkName id1⟩ → p.2.2 = ty1 ∨ IsAbiThinTarget ty1) ∧
      (p.1 = ⟨mkName id2⟩ → p.2.2 = ty2 ∨ IsAbiThinTarget ty2)) :
    ValidatableSpecialArgs fn ([id1, id2].map (fun l => .Validate (.Local ⟨mkName l⟩) true)) args := by
  intro s hs
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at hs
  rcases hs with rfl | rfl
  · refine ⟨⟨mkName id1⟩, by simp [hargs], rfl, ty1, hty1, hno1, ?_⟩
    by_cases hthin : IsAbiThinTarget ty1
    · exact Or.inl hthin
    · exact Or.inr fun p hp hloc => ((h p hp).1 hloc).resolve_right hthin
  · refine ⟨⟨mkName id2⟩, by simp [hargs], rfl, ty2, hty2, hno2, ?_⟩
    by_cases hthin : IsAbiThinTarget ty2
    · exact Or.inl hthin
    · exact Or.inr fun p hp hloc => ((h p hp).2 hloc).resolve_right hthin

private theorem specialOp_validatable_3
    (fn : Function) (id1 id2 id3 : Nat) (ty1 ty2 ty3 : Ty)
    (hargs : fn.args = [⟨mkName id1⟩, ⟨mkName id2⟩, ⟨mkName id3⟩])
    (hty1 : fn.locals.get ⟨mkName id1⟩ = some ty1) (hno1 : ty1.hasNoSafePtrs = true)
    (hty2 : fn.locals.get ⟨mkName id2⟩ = some ty2) (hno2 : ty2.hasNoSafePtrs = true)
    (hty3 : fn.locals.get ⟨mkName id3⟩ = some ty3) (hno3 : ty3.hasNoSafePtrs = true)
    (args : SpecList (MrValue × Ty))
    (h : ∀ p ∈ fn.args.zip args,
      (p.1 = ⟨mkName id1⟩ → p.2.2 = ty1 ∨ IsAbiThinTarget ty1) ∧
      (p.1 = ⟨mkName id2⟩ → p.2.2 = ty2 ∨ IsAbiThinTarget ty2) ∧
      (p.1 = ⟨mkName id3⟩ → p.2.2 = ty3 ∨ IsAbiThinTarget ty3)) :
    ValidatableSpecialArgs fn ([id1, id2, id3].map (fun l => .Validate (.Local ⟨mkName l⟩) true)) args := by
  intro s hs
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at hs
  rcases hs with rfl | rfl | rfl
  · refine ⟨⟨mkName id1⟩, by simp [hargs], rfl, ty1, hty1, hno1, ?_⟩
    by_cases hthin : IsAbiThinTarget ty1
    · exact Or.inl hthin
    · exact Or.inr fun p hp hloc => ((h p hp).1 hloc).resolve_right hthin
  · refine ⟨⟨mkName id2⟩, by simp [hargs], rfl, ty2, hty2, hno2, ?_⟩
    by_cases hthin : IsAbiThinTarget ty2
    · exact Or.inl hthin
    · exact Or.inr fun p hp hloc => ((h p hp).2.1 hloc).resolve_right hthin
  · refine ⟨⟨mkName id3⟩, by simp [hargs], rfl, ty3, hty3, hno3, ?_⟩
    by_cases hthin : IsAbiThinTarget ty3
    · exact Or.inl hthin
    · exact Or.inr fun p hp hloc => ((h p hp).2.2 hloc).resolve_right hthin

/-- Helper inverting `SpecialOpBody` cleanly without dependent elimination unification issues. -/
private theorem specialOpBody_eq_cases {bundle : PolyBundle} {pf : PolyFunction} {env : MonoEnv}
    {baseLocals : SpecMap LocalName Ty} {argTys : List Ty} {retTy : Ty}
    {valStmts : List Statement} {sop : String} {locs : SpecMap LocalName Ty}
    {blks : SpecMap BbName BasicBlock}
    (h : SpecialOpBody T bundle pf env baseLocals argTys retTy valStmts sop locs blks) :
    (sop = "is_val_statically_known" →
      locs = baseLocals ∧
      blks = (SpecMap.empty.insert ⟨mkName 0⟩ {
        statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Constant (.Bool false) .Bool)]
        terminator := .Return, kind := .Regular }).2) ∧
    (((sop == "needs_drop") || sop.startsWith "needs_drop:") = true →
      ∃ (tyArg : ResolvedTy) (needsDropVal : Bool),
        env.tyArgs.head? = some tyArg ∧
        (let destructIdx? : Option Nat :=
           if sop.startsWith "needs_drop:" then (sop.drop 11).toNat? else none
         match destructIdx?.bind (env.traitArgs[·]?) with
         | some dRef =>
           destructRefNeedsDrop? T bundle dRef = .ok needsDropVal ∨
           (∃ err tid assocs isCopyClone,
             destructRefNeedsDrop? T bundle dRef = .error err ∧
             dRef = .Builtin tid assocs isCopyClone ∧
             !tyArg.isPointeeOnly = true ∧ isKnownNoDropTy tyArg.ty = true ∧ needsDropVal = false)
         | none =>
           !tyArg.isPointeeOnly = true ∧ isKnownNoDropTy tyArg.ty = true ∧ needsDropVal = false) ∧
        locs = baseLocals ∧
        blks = (SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Constant (.Bool needsDropVal) .Bool)]
          terminator := .Return, kind := .Regular }).2) ∧
    (sop = "assert_zero_valid" →
      ∃ (tyArg : ResolvedTy) (zeroValid : Bool),
        env.tyArgs.head? = some tyArg ∧
        tyMightPermitZeroInitWithTree (Target.ptrSize T).bytes tyArg.ty tyArg.nicheTree = some zeroValid ∧
        locs = baseLocals ∧
        blks = (SpecMap.empty.insert ⟨mkName 0⟩ (if zeroValid then
          { statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Tuple [] retTy)],
            terminator := .Return, kind := .Regular }
          else
          { statements := valStmts,
            terminator := .Intrinsic .Abort [] (.Local ⟨mkName pf.ret⟩) none,
            kind := .Regular })).2) ∧
    (sop = "assert_inhabited" →
      ∃ (tyArg : ResolvedTy) (inhabited : Bool),
        env.tyArgs.head? = some tyArg ∧
        inhabited = tyLayoutInhabited tyArg.ty ∧
        locs = baseLocals ∧
        blks = (SpecMap.empty.insert ⟨mkName 0⟩ (if inhabited then
          { statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Tuple [] retTy)],
            terminator := .Return, kind := .Regular }
          else
          { statements := valStmts,
            terminator := .Intrinsic .Abort [] (.Local ⟨mkName pf.ret⟩) none,
            kind := .Regular })).2) ∧
    (sop = "atomic:fence" →
      locs = baseLocals ∧
      blks = (SpecMap.empty.insert ⟨mkName 0⟩ {
        statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Tuple [] retTy)]
        terminator := .Return, kind := .Regular }).2) ∧
    (sop = "atomic:load" →
      ∃ ptrId ptrTy, pf.args = [ptrId] ∧ argTys = [ptrTy] ∧ locs = baseLocals ∧
        blks = ((SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts
          terminator := .Intrinsic .AtomicLoad [.Load (.Local ⟨mkName ptrId⟩)] (.Local ⟨mkName pf.ret⟩) (some ⟨mkName 1⟩)
          kind := .Regular
        }).2.insert ⟨mkName 1⟩ { statements := [], terminator := .Return, kind := .Regular }).2) ∧
    (sop = "atomic:store" →
      ∃ ptrId valId ptrTy valTy, pf.args = [ptrId, valId] ∧ argTys = [ptrTy, valTy] ∧ locs = baseLocals ∧
        blks = ((SpecMap.empty.insert ⟨mkName 0⟩ {
          statements := valStmts
          terminator := .Intrinsic .AtomicStore [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName valId⟩)]
            (.Local ⟨mkName pf.ret⟩) (some ⟨mkName 1⟩)
          kind := .Regular
        }).2.insert ⟨mkName 1⟩ { statements := [], terminator := .Return, kind := .Regular }).2) := by
  cases h with
  | isValStaticallyKnown => refine ⟨fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | needsDrop _ tyArg nd hnd hta hcond =>
    refine ⟨?_, fun _ => ⟨tyArg, nd, hta, hcond, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro h'; rw [h'] at hnd; simp at hnd
  | assertZeroValid tyArg zv h1 _ h2 =>
    refine ⟨?_, ?_, fun _ => ⟨tyArg, zv, h1, h2, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;> simp
  | assertInhabited tyArg inh h1 _ h2 =>
    refine ⟨?_, ?_, ?_, fun _ => ⟨tyArg, inh, h1, h2, rfl, rfl⟩, ?_, ?_, ?_⟩ <;> simp
  | atomicFence _ =>
    refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩ <;> simp
  | atomicLoad pid pty h1 h2 _ _ _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ⟨pid, pty, h1, h2, rfl, rfl⟩, ?_⟩ <;> simp
  | atomicStore pid vid pty vty h1 h2 _ _ _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨pid, vid, pty, vty, h1, h2, rfl, rfl⟩⟩ <;> simp
  | atomicCasLoop _ _ _ _ _ _ _ hcas =>
    rcases hcas with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | atomicCompareExchange _ _ _ _ _ _ _ _ _ hcx =>
    rcases hcx with rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

private def expectedCxchgTup (retTy : Ty) (maxLid oldId : Nat) : List ValueExpr :=
  let okExpr := ValueExpr.BinOp (.Rel .Eq) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName oldId⟩))
  match retTy with
  | .Tuple [(_, .Bool), _] _ none => [okExpr, .Load (.Local ⟨mkName (maxLid + 1)⟩)]
  | _ => [.Load (.Local ⟨mkName (maxLid + 1)⟩), okExpr]

private theorem specialOpBody_cxchg_cases {bundle : PolyBundle} {pf : PolyFunction} {env : MonoEnv}
    {baseLocals : SpecMap LocalName Ty} {argTys : List Ty} {retTy : Ty}
    {valStmts : List Statement} {sop : String} {locs : SpecMap LocalName Ty}
    {blks : SpecMap BbName BasicBlock}
    (h : SpecialOpBody T bundle pf env baseLocals argTys retTy valStmts sop locs blks)
    (hcx : sop = "atomic:cxchg" ∨ sop = "atomic:cxchgweak") :
    ∃ ptrId oldId newId ptrTy it newTy maxLid tupElems,
      pf.args = [ptrId, oldId, newId] ∧
      argTys = [ptrTy, .Int it, newTy] ∧
      maxLid = pf.locals.foldl (fun m p => max m p.1) 0 ∧
      tupElems = expectedCxchgTup retTy maxLid oldId ∧
      locs = (baseLocals.insert ⟨mkName (maxLid + 1)⟩ (.Int it)).2 ∧
      blks = ((SpecMap.empty.insert ⟨mkName 0⟩ {
        statements := valStmts ++ [.StorageLive ⟨mkName (maxLid + 1)⟩]
        terminator := .Intrinsic .AtomicCompareExchange
          [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName oldId⟩), .Load (.Local ⟨mkName newId⟩)]
          (.Local ⟨mkName (maxLid + 1)⟩) (some ⟨mkName 1⟩)
        kind := .Regular
      }).2.insert ⟨mkName 1⟩ {
        statements := [.Assign (.Local ⟨mkName pf.ret⟩) (.Tuple tupElems retTy), .StorageDead ⟨mkName (maxLid + 1)⟩]
        terminator := .Return, kind := .Regular
      }).2 := by
  cases h with
  | isValStaticallyKnown | assertZeroValid | assertInhabited | atomicFence | atomicLoad | atomicStore =>
    rcases hcx with h | h <;> exact absurd h (by decide)
  | needsDrop _ _ _ hnd => rcases hcx with rfl | rfl <;> simp at hnd
  | atomicCasLoop _ _ _ _ _ _ _ hcas =>
    rcases hcx with h | h <;> rcases hcas with h' | h' | h' | h' | h' | h' <;>
      exact absurd (h.symm.trans h') (by decide)
  | atomicCompareExchange _ ptrId oldId newId ptrTy it newTy maxLid tupElems _
      hpf_args hargTys _ _ hmlid htup =>
    exact ⟨ptrId, oldId, newId, ptrTy, it, newTy, maxLid, tupElems,
      hpf_args, hargTys, hmlid, htup, rfl, rfl⟩

private def expectedCasLoopNextVal (sop : String) (maxLid valId : Nat) : ValueExpr :=
  match sop with
  | "atomic:xadd" => .BinOp (.Int .Add) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
  | "atomic:xsub" => .BinOp (.Int .Sub) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
  | "atomic:xchg" => .Load (.Local ⟨mkName valId⟩)
  | "atomic:or" => .BinOp (.Int .BitOr) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
  | "atomic:and" => .BinOp (.Int .BitAnd) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
  | _ => .BinOp (.Int .BitXor) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))

private theorem specialOpBody_casLoop_cases {bundle : PolyBundle} {pf : PolyFunction} {env : MonoEnv}
    {baseLocals : SpecMap LocalName Ty} {argTys : List Ty} {retTy : Ty}
    {valStmts : List Statement} {sop : String} {locs : SpecMap LocalName Ty}
    {blks : SpecMap BbName BasicBlock}
    (h : SpecialOpBody T bundle pf env baseLocals argTys retTy valStmts sop locs blks)
    (hcas : sop = "atomic:xadd" ∨ sop = "atomic:xsub" ∨ sop = "atomic:xchg" ∨
      sop = "atomic:or" ∨ sop = "atomic:and" ∨ sop = "atomic:xor") :
    ∃ ptrId valId ptrTy it maxLid nextVal,
      pf.args = [ptrId, valId] ∧
      argTys = [ptrTy, .Int it] ∧
      retTy = .Int it ∧
      maxLid = pf.locals.foldl (fun m p => max m p.1) 0 ∧
      nextVal = expectedCasLoopNextVal sop maxLid valId ∧
      locs = ((((baseLocals.insert ⟨mkName (maxLid + 1)⟩ (.Int it)).2.insert ⟨mkName (maxLid + 2)⟩ (.Int it)).2.insert
        ⟨mkName (maxLid + 3)⟩ (.Int it)).2) ∧
      blks = (((((SpecMap.empty.insert ⟨mkName 0⟩ {
        statements := valStmts ++ [.StorageLive ⟨mkName (maxLid + 1)⟩, .StorageLive ⟨mkName (maxLid + 2)⟩, .StorageLive ⟨mkName (maxLid + 3)⟩]
        terminator := .Intrinsic .AtomicLoad [.Load (.Local ⟨mkName ptrId⟩)] (.Local ⟨mkName (maxLid + 1)⟩) (some ⟨mkName 1⟩)
        kind := .Regular
      }).2.insert ⟨mkName 1⟩ {
        statements := [.Assign (.Local ⟨mkName (maxLid + 3)⟩) nextVal]
        terminator := .Intrinsic .AtomicCompareExchange
          [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName (maxLid + 1)⟩), .Load (.Local ⟨mkName (maxLid + 3)⟩)]
          (.Local ⟨mkName (maxLid + 2)⟩) (some ⟨mkName 2⟩)
        kind := .Regular
      }).2.insert ⟨mkName 2⟩ {
        statements := []
        terminator := .Switch
          (.UnOp (.Cast (.Transmute (.Int u8IntTy)))
            (.BinOp (.Rel .Eq) (.Load (.Local ⟨mkName (maxLid + 2)⟩)) (.Load (.Local ⟨mkName (maxLid + 1)⟩))))
          ((SpecMap.empty.insert 1 ⟨mkName 4⟩).2) ⟨mkName 3⟩
        kind := .Regular
      }).2.insert ⟨mkName 3⟩ {
        statements := [.Assign (.Local ⟨mkName (maxLid + 1)⟩) (.Load (.Local ⟨mkName (maxLid + 2)⟩))]
        terminator := .Goto ⟨mkName 1⟩
        kind := .Regular
      }).2.insert ⟨mkName 4⟩ {
        statements := [
          .Assign (.Local ⟨mkName pf.ret⟩) (.Load (.Local ⟨mkName (maxLid + 2)⟩)),
          .StorageDead ⟨mkName (maxLid + 1)⟩, .StorageDead ⟨mkName (maxLid + 2)⟩, .StorageDead ⟨mkName (maxLid + 3)⟩
        ]
        terminator := .Return
        kind := .Regular
      }).2 := by
  cases h with
  | isValStaticallyKnown | assertZeroValid | assertInhabited | atomicFence | atomicLoad | atomicStore =>
    rcases hcas with h | h | h | h | h | h <;> exact absurd h (by decide)
  | needsDrop _ _ _ hnd => rcases hcas with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hnd
  | atomicCompareExchange _ _ _ _ _ _ _ _ _ hcx =>
    rcases hcas with h | h | h | h | h | h <;> rcases hcx with h' | h' <;>
      exact absurd (h.symm.trans h') (by decide)
  | atomicCasLoop _ ptrId valId ptrTy it maxLid nextVal _ hpf_args hargTys hret _ _ hmlid hnv =>
    exact ⟨ptrId, valId, ptrTy, it, maxLid, nextVal, hpf_args, hargTys, hret, hmlid, hnv, rfl, rfl⟩

/-- `lfn_spec` for `is_val_statically_known` (`FunInst` with `pf.specialOp? = some "is_val_statically_known"`),
    deterministically returning `.Bool false`. -/
theorem lfn_spec_specialOp_isValStaticallyKnown (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = some "is_val_statically_known")
    (hwf_fn : fn.Wf T pc.env.prog)
    (hret_bool : fn.locals.get fn.ret = some .Bool)
    (hval : ValidatableThinSpecialArgs fn (pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true))) :
    ⊢@{IProp GF} lfn_spec pc TermPost fn
      ⟨fun _ _ => iprop(emp), fun _ v => iprop(⌜v = .Bool false⌝)⟩ := by
  have hs := FunInst.asSpecialOp hinst hsop
  rcases hs.body_ok with ⟨baseLocals, argTys, retTy, _, _, _, hbody⟩
  obtain ⟨_, hblks⟩ := (specialOpBody_eq_cases hbody).1 rfl
  let valStmts := pf.args.map (fun l => Statement.Validate (.Local ⟨mkName l⟩) true)
  let b0 : BasicBlock := {
    statements := valStmts ++ [.Assign (.Local fn.ret) (.Constant (.Bool false) .Bool)]
    terminator := .Return, kind := .Regular }
  have hblk0 : fn.blocks.get fn.start = some b0 := by
    rw [hs.start_eq, hblks, specMap_get_insert_self]
    dsimp only [b0]; rw [hs.ret_eq]
  iapply lfn_spec_of_live_fn_spec
  exact live_fn_spec_specialOp_needsDrop hwide pc.env TermPost fn valStmts false b0
    hwf_fn hret_bool hblk0 rfl rfl hval

/-- Zero-argument specialization of `lfn_spec_specialOp_isValStaticallyKnown`. -/
theorem lfn_spec_specialOp_isValStaticallyKnown_nil (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = some "is_val_statically_known")
    (hargs_nil : pf.args = [])
    (hwf_fn : fn.Wf T pc.env.prog)
    (hret_bool : fn.locals.get fn.ret = some .Bool) :
    ⊢@{IProp GF} lfn_spec pc TermPost fn
      ⟨fun _ _ => iprop(emp), fun _ v => iprop(⌜v = .Bool false⌝)⟩ :=
  lfn_spec_specialOp_isValStaticallyKnown hwide pc TermPost hinst hsop hwf_fn hret_bool
    (by rw [hargs_nil]; exact specialOp_validatableThin_nil fn)

/-- `lfn_spec` for `needs_drop::<T>()` (`sop = "needs_drop"` or `"needs_drop:..."`),
    exposing `tyArg`, the `MonoSpecialSound` determination `needsDropVal`, and returning
    `.Bool needsDropVal`. -/
theorem lfn_spec_specialOp_needsDrop (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function} {sop : String}
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = some sop)
    (hnd : ((sop == "needs_drop") || sop.startsWith "needs_drop:") = true)
    (hwf_fn : fn.Wf T pc.env.prog)
    (hret_bool : fn.locals.get fn.ret = some .Bool)
    (hval : ValidatableThinSpecialArgs fn (pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true))) :
    ∃ (tyArg : ResolvedTy) (needsDropVal : Bool),
      env.tyArgs.head? = some tyArg ∧
      (let destructIdx? : Option Nat :=
         if sop.startsWith "needs_drop:" then (sop.drop 11).toNat? else none
       match destructIdx?.bind (env.traitArgs[·]?) with
       | some dRef =>
         destructRefNeedsDrop? T pc.bundle dRef = .ok needsDropVal ∨
         (∃ err tid assocs isCopyClone,
           destructRefNeedsDrop? T pc.bundle dRef = .error err ∧
           dRef = .Builtin tid assocs isCopyClone ∧
           !tyArg.isPointeeOnly = true ∧ isKnownNoDropTy tyArg.ty = true ∧ needsDropVal = false)
       | none =>
         !tyArg.isPointeeOnly = true ∧ isKnownNoDropTy tyArg.ty = true ∧ needsDropVal = false) ∧
      (⊢@{IProp GF} lfn_spec pc TermPost fn
        ⟨fun _ _ => iprop(emp), fun _ v => iprop(⌜v = .Bool needsDropVal⌝)⟩) := by
  have hs := FunInst.asSpecialOp hinst hsop
  rcases hs.body_ok with ⟨baseLocals, argTys, retTy, _, _, _, hbody⟩
  obtain ⟨tyArg, needsDropVal, hta, hcond, _, hblks⟩ := (specialOpBody_eq_cases hbody).2.1 hnd
  let valStmts := pf.args.map (fun l => Statement.Validate (.Local ⟨mkName l⟩) true)
  let b0 : BasicBlock := {
    statements := valStmts ++ [.Assign (.Local fn.ret) (.Constant (.Bool needsDropVal) .Bool)]
    terminator := .Return, kind := .Regular }
  have hblk0 : fn.blocks.get fn.start = some b0 := by
    rw [hs.start_eq, hblks, specMap_get_insert_self]
    dsimp only [b0]; rw [hs.ret_eq]
  refine ⟨tyArg, needsDropVal, hta, hcond, ?_⟩
  iapply lfn_spec_of_live_fn_spec
  exact live_fn_spec_specialOp_needsDrop hwide pc.env TermPost fn valStmts needsDropVal b0
    hwf_fn hret_bool hblk0 rfl rfl hval

/-- `lfn_spec` for `assert_zero_valid::<T>()` when `zeroValid = true`. -/
theorem lfn_spec_specialOp_assertZeroValid_ok (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {tyArg : ResolvedTy}
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = some "assert_zero_valid")
    (hty_arg : env.tyArgs.head? = some tyArg)
    (hzero : tyMightPermitZeroInitWithTree (Target.ptrSize T).bytes tyArg.ty tyArg.nicheTree = some true)
    (hret_unit : fn.locals.get fn.ret = some _root_.MiniRust.unitTy)
    (hwf_fn : fn.Wf T pc.env.prog)
    (hval : ValidatableThinSpecialArgs fn (pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true))) :
    ⊢@{IProp GF} lfn_spec pc TermPost fn
      ⟨fun _ _ => iprop(emp), fun _ v => iprop(⌜v = unitValue⌝)⟩ := by
  have hs := FunInst.asSpecialOp hinst hsop
  rcases hs.body_ok with ⟨baseLocals, argTys, retTy, _, hbl_ret, _, hbody⟩
  obtain ⟨tyArg', zeroValid, hta', hzero', hlocs, hblks⟩ := (specialOpBody_eq_cases hbody).2.2.1 rfl
  rw [hty_arg] at hta'; cases hta'
  rw [hzero] at hzero'; cases hzero'
  have hret_eq : retTy = _root_.MiniRust.unitTy := by
    rw [← hlocs, ← hs.ret_eq] at hbl_ret
    exact Option.some.inj (hbl_ret.symm.trans hret_unit)
  let valStmts := pf.args.map (fun l => Statement.Validate (.Local ⟨mkName l⟩) true)
  let b0 : BasicBlock := {
    statements := valStmts ++ [.Assign (.Local fn.ret) (.Tuple [] retTy)]
    terminator := .Return, kind := .Regular }
  have hblk0 : fn.blocks.get fn.start = some b0 := by
    rw [hs.start_eq, hblks, specMap_get_insert_self]
    dsimp only [b0]; rw [hs.ret_eq]; rfl
  iapply lfn_spec_of_live_fn_spec
  exact live_fn_spec_specialOp_assertZeroValid_ok hwide pc.env TermPost fn retTy valStmts b0
    hwf_fn hret_eq (hret_eq ▸ hret_unit) hblk0 rfl rfl hval

/-- `ldiverging_fn_spec` for `assert_zero_valid::<T>()` when `zeroValid = false` (aborts). -/
theorem ldiverging_fn_spec_specialOp_assertZeroValid_abort (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {tyArg : ResolvedTy} {retTy : Ty}
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = some "assert_zero_valid")
    (hty_arg : env.tyArgs.head? = some tyArg)
    (hzero : tyMightPermitZeroInitWithTree (Target.ptrSize T).bytes tyArg.ty tyArg.nicheTree = some false)
    (hret_ty : fn.locals.get fn.ret = some retTy)
    (hwf_fn : fn.Wf T pc.env.prog)
    (hval : ValidatableThinSpecialArgs fn (pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true))) :
    ⊢@{IProp GF} ldiverging_fn_spec pc TermPost fn (fun _ _ => TermPost .Abort) := by
  have hs := FunInst.asSpecialOp hinst hsop
  rcases hs.body_ok with ⟨baseLocals, argTys, retTy', _, _, _, hbody⟩
  obtain ⟨tyArg', zeroValid, hta', hzero', _, hblks⟩ := (specialOpBody_eq_cases hbody).2.2.1 rfl
  rw [hty_arg] at hta'; cases hta'
  rw [hzero] at hzero'; cases hzero'
  let valStmts := pf.args.map (fun l => Statement.Validate (.Local ⟨mkName l⟩) true)
  let b0 : BasicBlock := {
    statements := valStmts
    terminator := .Intrinsic .Abort [] (.Local fn.ret) none, kind := .Regular }
  have hblk0 : fn.blocks.get fn.start = some b0 := by
    rw [hs.start_eq, hblks, specMap_get_insert_self]
    dsimp only [b0]; rw [hs.ret_eq]; rfl
  iapply ldiverging_fn_spec_of_live_diverging_fn_spec
  exact live_diverging_fn_spec_specialOp_abort hwide pc.env TermPost fn retTy valStmts b0
    hwf_fn hret_ty hblk0 rfl rfl hval

/-- `lfn_spec` for `assert_inhabited::<T>()` when `tyLayoutInhabited tyArg.ty = true`. -/
theorem lfn_spec_specialOp_assertInhabited_ok (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {tyArg : ResolvedTy}
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = some "assert_inhabited")
    (hty_arg : env.tyArgs.head? = some tyArg)
    (hinhab : tyLayoutInhabited tyArg.ty = true)
    (hret_unit : fn.locals.get fn.ret = some _root_.MiniRust.unitTy)
    (hwf_fn : fn.Wf T pc.env.prog)
    (hval : ValidatableThinSpecialArgs fn (pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true))) :
    ⊢@{IProp GF} lfn_spec pc TermPost fn
      ⟨fun _ _ => iprop(emp), fun _ v => iprop(⌜v = unitValue⌝)⟩ := by
  have hs := FunInst.asSpecialOp hinst hsop
  rcases hs.body_ok with ⟨baseLocals, argTys, retTy, _, hbl_ret, _, hbody⟩
  obtain ⟨tyArg', inhabited, hta', hinhab', hlocs, hblks⟩ := (specialOpBody_eq_cases hbody).2.2.2.1 rfl
  rw [hty_arg] at hta'; cases hta'
  have hinh_true : inhabited = true := hinhab'.trans hinhab
  subst hinh_true
  have hret_eq : retTy = _root_.MiniRust.unitTy := by
    rw [← hlocs, ← hs.ret_eq] at hbl_ret
    exact Option.some.inj (hbl_ret.symm.trans hret_unit)
  let valStmts := pf.args.map (fun l => Statement.Validate (.Local ⟨mkName l⟩) true)
  let b0 : BasicBlock := {
    statements := valStmts ++ [.Assign (.Local fn.ret) (.Tuple [] retTy)]
    terminator := .Return, kind := .Regular }
  have hblk0 : fn.blocks.get fn.start = some b0 := by
    rw [hs.start_eq, hblks, specMap_get_insert_self]
    dsimp only [b0]; rw [hs.ret_eq]; rfl
  iapply lfn_spec_of_live_fn_spec
  exact live_fn_spec_specialOp_assertInhabited_ok hwide pc.env TermPost fn retTy valStmts b0
    hwf_fn hret_eq (hret_eq ▸ hret_unit) hblk0 rfl rfl hval

/-- `ldiverging_fn_spec` for `assert_inhabited::<T>()` when `tyLayoutInhabited tyArg.ty = false` (aborts). -/
theorem ldiverging_fn_spec_specialOp_assertInhabited_abort (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {tyArg : ResolvedTy} {retTy : Ty}
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = some "assert_inhabited")
    (hty_arg : env.tyArgs.head? = some tyArg)
    (hinhab : tyLayoutInhabited tyArg.ty = false)
    (hret_ty : fn.locals.get fn.ret = some retTy)
    (hwf_fn : fn.Wf T pc.env.prog)
    (hval : ValidatableThinSpecialArgs fn (pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true))) :
    ⊢@{IProp GF} ldiverging_fn_spec pc TermPost fn (fun _ _ => TermPost .Abort) := by
  have hs := FunInst.asSpecialOp hinst hsop
  rcases hs.body_ok with ⟨baseLocals, argTys, retTy', _, _, _, hbody⟩
  obtain ⟨tyArg', inhabited, hta', hinhab', _, hblks⟩ := (specialOpBody_eq_cases hbody).2.2.2.1 rfl
  rw [hty_arg] at hta'; cases hta'
  have hinh_false : inhabited = false := hinhab'.trans hinhab
  subst hinh_false
  let valStmts := pf.args.map (fun l => Statement.Validate (.Local ⟨mkName l⟩) true)
  let b0 : BasicBlock := {
    statements := valStmts
    terminator := .Intrinsic .Abort [] (.Local fn.ret) none, kind := .Regular }
  have hblk0 : fn.blocks.get fn.start = some b0 := by
    rw [hs.start_eq, hblks, specMap_get_insert_self]
    dsimp only [b0]; rw [hs.ret_eq]; rfl
  iapply ldiverging_fn_spec_of_live_diverging_fn_spec
  exact live_diverging_fn_spec_specialOp_abort hwide pc.env TermPost fn retTy valStmts b0
    hwf_fn hret_ty hblk0 rfl rfl hval

/-- `lfn_spec` for `atomic:fence`. -/
theorem lfn_spec_specialOp_atomicFence (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = some "atomic:fence")
    (hret_unit : fn.locals.get fn.ret = some _root_.MiniRust.unitTy)
    (hwf_fn : fn.Wf T pc.env.prog)
    (hval : ValidatableThinSpecialArgs fn (pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true))) :
    ⊢@{IProp GF} lfn_spec pc TermPost fn
      ⟨fun _ _ => iprop(emp), fun _ v => iprop(⌜v = unitValue⌝)⟩ := by
  have hs := FunInst.asSpecialOp hinst hsop
  rcases hs.body_ok with ⟨baseLocals, argTys, retTy, _, hbl_ret, _, hbody⟩
  obtain ⟨hlocs, hblks⟩ := (specialOpBody_eq_cases hbody).2.2.2.2.1 rfl
  have hret_eq : retTy = _root_.MiniRust.unitTy := by
    rw [← hlocs, ← hs.ret_eq] at hbl_ret
    exact Option.some.inj (hbl_ret.symm.trans hret_unit)
  let valStmts := pf.args.map (fun l => Statement.Validate (.Local ⟨mkName l⟩) true)
  let b0 : BasicBlock := {
    statements := valStmts ++ [.Assign (.Local fn.ret) (.Tuple [] retTy)]
    terminator := .Return, kind := .Regular }
  have hblk0 : fn.blocks.get fn.start = some b0 := by
    rw [hs.start_eq, hblks, specMap_get_insert_self]
    dsimp only [b0]; rw [hs.ret_eq]
  iapply lfn_spec_of_live_fn_spec
  exact live_fn_spec_specialOp_atomicFence hwide pc.env TermPost fn retTy valStmts b0
    hwf_fn hret_eq (hret_eq ▸ hret_unit) hblk0 rfl rfl hval

/-- Invariant-opening `lfn_spec` for `atomic:load` at integer type `Ty.Int int_ty`. -/
theorem lfn_spec_specialOp_atomicLoad_int (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {ptrId : Nat} {ptrTy : Ty} {int_ty : IntType}
    (ptr : ThinPointer (BasicProvenance Unit))
    (size : Size) (tyAlign atomicAlign : Align) (Q : Int → IProp GF)
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = some "atomic:load")
    (hwf_fn : fn.Wf T pc.env.prog)
    (hargs : fn.args = [⟨mkName ptrId⟩])
    (hptr_ty : fn.locals.get ⟨mkName ptrId⟩ = some ptrTy)
    (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hret_ty : fn.locals.get fn.ret = some (.Int int_ty))
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢@{IProp GF} lfn_spec pc TermPost fn
      ⟨fun _ args => iprop(∃ argPtrTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy)] ∧ (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy)⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq oldVal,
            live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) ∗
            (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty)
              ={E, ⊤}=∗ Q oldVal)),
       fun _ v => iprop(∃ oldVal, ⌜v = .Int oldVal⌝ ∗ Q oldVal)⟩ := by
  have hs := FunInst.asSpecialOp hinst hsop
  rcases hs.body_ok with ⟨baseLocals, argTys, retTy, _, _, _, hbody⟩
  obtain ⟨ptrId', ptrTy', hpf_args, _, _, hblks⟩ := (specialOpBody_eq_cases hbody).2.2.2.2.2.1 rfl
  have hpid_eq : (⟨mkName ptrId'⟩ : LocalName) = ⟨mkName ptrId⟩ := by
    have h1 := hs.args_eq; rw [hargs, hpf_args] at h1; exact (List.cons.inj h1).1.symm
  have hbb0 : fn.blocks.get fn.start = some ⟨pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true),
      .Intrinsic .AtomicLoad [.Load (.Local ⟨mkName ptrId⟩)] (.Local fn.ret) (some ⟨mkName 1⟩), .Regular⟩ := by
    rw [hs.start_eq, hs.ret_eq, ← hpid_eq, hblks]
    have hne : (⟨mkName 1⟩ : BbName) ≠ ⟨mkName 0⟩ := fun h =>
      (by decide : (1 : Nat) ≠ 0) (mkName_inj (by decide) (by decide) (BbName.mk.inj h))
    rw [specMap_get_insert_ne _ hne, specMap_get_insert_self]
  have hbb1 : fn.blocks.get ⟨mkName 1⟩ = some ⟨[], .Return, .Regular⟩ := by
    rw [hblks, specMap_get_insert_self]
  iapply lfn_spec_of_live_fn_spec
  refine live_fn_spec_specialOp_atomicLoad_int hwide pc.env TermPost fn ⟨mkName ptrId⟩ ptrTy int_ty
    ⟨mkName 1⟩ (pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true)) _ _
    ptr size tyAlign atomicAlign Q hwf_fn hargs hptr_ty hptr_no hret_ty hbb0 rfl rfl hbb1 rfl rfl
    ?_ hlay hab hmax hal
  intro args h; rw [hpf_args]
  exact specialOp_validatable_1 fn ptrId' ptrTy (by rw [hpid_eq]; exact hargs)
    (by rw [hpid_eq]; exact hptr_ty) hptr_no args (by rw [hpid_eq]; exact h)

/-- Invariant-opening `lfn_spec` for `atomic:load` at `Ty.Bool`. -/
theorem lfn_spec_specialOp_atomicLoad_bool (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {ptrId : Nat} {ptrTy : Ty}
    (ptr : ThinPointer (BasicProvenance Unit)) (Q : Bool → IProp GF)
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = some "atomic:load")
    (hwf_fn : fn.Wf T pc.env.prog)
    (hargs : fn.args = [⟨mkName ptrId⟩])
    (hptr_ty : fn.locals.get ⟨mkName ptrId⟩ = some ptrTy)
    (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hret_ty : fn.locals.get fn.ret = some .Bool)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    ⊢@{IProp GF} lfn_spec pc TermPost fn
      ⟨fun _ args => iprop(∃ argPtrTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy)] ∧ (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy)⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq b,
            live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool ∗
            (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool
              ={E, ⊤}=∗ Q b)),
       fun _ v => iprop(∃ b, ⌜v = .Bool b⌝ ∗ Q b)⟩ := by
  have hs := FunInst.asSpecialOp hinst hsop
  rcases hs.body_ok with ⟨baseLocals, argTys, retTy, _, _, _, hbody⟩
  obtain ⟨ptrId', ptrTy', hpf_args, _, _, hblks⟩ := (specialOpBody_eq_cases hbody).2.2.2.2.2.1 rfl
  have hpid_eq : (⟨mkName ptrId'⟩ : LocalName) = ⟨mkName ptrId⟩ := by
    have h1 := hs.args_eq; rw [hargs, hpf_args] at h1; exact (List.cons.inj h1).1.symm
  have hbb0 : fn.blocks.get fn.start = some ⟨pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true),
      .Intrinsic .AtomicLoad [.Load (.Local ⟨mkName ptrId⟩)] (.Local fn.ret) (some ⟨mkName 1⟩), .Regular⟩ := by
    rw [hs.start_eq, hs.ret_eq, ← hpid_eq, hblks]
    have hne : (⟨mkName 1⟩ : BbName) ≠ ⟨mkName 0⟩ := fun h =>
      (by decide : (1 : Nat) ≠ 0) (mkName_inj (by decide) (by decide) (BbName.mk.inj h))
    rw [specMap_get_insert_ne _ hne, specMap_get_insert_self]
  have hbb1 : fn.blocks.get ⟨mkName 1⟩ = some ⟨[], .Return, .Regular⟩ := by
    rw [hblks, specMap_get_insert_self]
  iapply lfn_spec_of_live_fn_spec
  refine live_fn_spec_specialOp_atomicLoad_bool hwide pc.env TermPost fn ⟨mkName ptrId⟩ ptrTy
    ⟨mkName 1⟩ (pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true)) _ _
    ptr Q hwf_fn hargs hptr_ty hptr_no hret_ty hbb0 rfl rfl hbb1 rfl rfl ?_ hmax
  intro args h; rw [hpf_args]
  exact specialOp_validatable_1 fn ptrId' ptrTy (by rw [hpid_eq]; exact hargs)
    (by rw [hpid_eq]; exact hptr_ty) hptr_no args (by rw [hpid_eq]; exact h)

/-- Invariant-opening `lfn_spec` for `atomic:load` at any thin non-safe pointer `Ty.Ptr pt`. -/
theorem lfn_spec_specialOp_atomicLoad_ptr (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {ptrId : Nat} {ptrTy : Ty} {pt : PtrType}
    (ptr : ThinPointer (BasicProvenance Unit)) (atomicAlign : Align)
    (Q : ThinPointer (BasicProvenance Unit) → IProp GF)
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = some "atomic:load")
    (hwf_fn : fn.Wf T pc.env.prog)
    (hargs : fn.args = [⟨mkName ptrId⟩])
    (hptr_ty : fn.locals.get ⟨mkName ptrId⟩ = some ptrTy)
    (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hmeta : pt.metaKind = .None) (hsafe : pt.safePointee = none)
    (hret_ty : fn.locals.get fn.ret = some (.Ptr pt))
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢@{IProp GF} lfn_spec pc TermPost fn
      ⟨fun _ args => iprop(∃ argPtrTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy)] ∧ (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy)⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq valPtr,
            live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Ptr (valPtr.widen none)) (.Ptr pt) ∗
            (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Ptr (valPtr.widen none)) (.Ptr pt)
              ={E, ⊤}=∗ Q valPtr)),
       fun _ v => iprop(∃ valPtr, ⌜v = .Ptr (valPtr.widen none)⌝ ∗ Q valPtr)⟩ := by
  have hs := FunInst.asSpecialOp hinst hsop
  rcases hs.body_ok with ⟨baseLocals, argTys, retTy, _, _, _, hbody⟩
  obtain ⟨ptrId', ptrTy', hpf_args, _, _, hblks⟩ := (specialOpBody_eq_cases hbody).2.2.2.2.2.1 rfl
  have hpid_eq : (⟨mkName ptrId'⟩ : LocalName) = ⟨mkName ptrId⟩ := by
    have h1 := hs.args_eq; rw [hargs, hpf_args] at h1; exact (List.cons.inj h1).1.symm
  have hbb0 : fn.blocks.get fn.start = some ⟨pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true),
      .Intrinsic .AtomicLoad [.Load (.Local ⟨mkName ptrId⟩)] (.Local fn.ret) (some ⟨mkName 1⟩), .Regular⟩ := by
    rw [hs.start_eq, hs.ret_eq, ← hpid_eq, hblks]
    have hne : (⟨mkName 1⟩ : BbName) ≠ ⟨mkName 0⟩ := fun h =>
      (by decide : (1 : Nat) ≠ 0) (mkName_inj (by decide) (by decide) (BbName.mk.inj h))
    rw [specMap_get_insert_ne _ hne, specMap_get_insert_self]
  have hbb1 : fn.blocks.get ⟨mkName 1⟩ = some ⟨[], .Return, .Regular⟩ := by
    rw [hblks, specMap_get_insert_self]
  iapply lfn_spec_of_live_fn_spec
  refine live_fn_spec_specialOp_atomicLoad_ptr hwide pc.env TermPost fn ⟨mkName ptrId⟩ ptrTy pt
    ⟨mkName 1⟩ (pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true)) _ _
    ptr atomicAlign Q hwf_fn hargs hptr_ty hptr_no hmeta hsafe hret_ty hbb0 rfl rfl hbb1 rfl rfl
    ?_ hab hmax hal
  intro args h; rw [hpf_args]
  exact specialOp_validatable_1 fn ptrId' ptrTy (by rw [hpid_eq]; exact hargs)
    (by rw [hpid_eq]; exact hptr_ty) hptr_no args (by rw [hpid_eq]; exact h)

/-- Invariant-opening `lfn_spec` for `atomic:store` at integer type `Ty.Int int_ty`. -/
theorem lfn_spec_specialOp_atomicStore_int (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {ptrId valId : Nat} {ptrTy : Ty} {int_ty : IntType}
    (ptr : ThinPointer (BasicProvenance Unit)) (val : Int)
    (size : Size) (tyAlign atomicAlign : Align) (Q : IProp GF)
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = some "atomic:store")
    (hwf_fn : fn.Wf T pc.env.prog)
    (hargs : fn.args = [⟨mkName ptrId⟩, ⟨mkName valId⟩])
    (hptr_ty : fn.locals.get ⟨mkName ptrId⟩ = some ptrTy)
    (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : fn.locals.get ⟨mkName valId⟩ = some (.Int int_ty))
    (hret_ty : fn.locals.get fn.ret = some _root_.MiniRust.unitTy)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢@{IProp GF} lfn_spec pc TermPost fn
      ⟨fun _ args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int val, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ oldVal,
            live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Int int_ty) ∗
            (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int val) (.Int int_ty)
              ={E, ⊤}=∗ Q)),
       fun _ v => iprop(⌜v = unitValue⌝ ∗ Q)⟩ := by
  have hs := FunInst.asSpecialOp hinst hsop
  rcases hs.body_ok with ⟨baseLocals, argTys, retTy, _, _, _, hbody⟩
  obtain ⟨ptrId', valId', ptrTy', valTy', hpf_args, _, _, hblks⟩ := (specialOpBody_eq_cases hbody).2.2.2.2.2.2 rfl
  have hids : (⟨mkName ptrId'⟩ : LocalName) = ⟨mkName ptrId⟩ ∧
      (⟨mkName valId'⟩ : LocalName) = ⟨mkName valId⟩ := by
    have h1 := hs.args_eq; rw [hargs, hpf_args] at h1
    exact ⟨(List.cons.inj h1).1.symm, (List.cons.inj (List.cons.inj h1).2).1.symm⟩
  have hbb0 : fn.blocks.get fn.start = some ⟨pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true),
      .Intrinsic .AtomicStore [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName valId⟩)]
        (.Local fn.ret) (some ⟨mkName 1⟩), .Regular⟩ := by
    rw [hs.start_eq, hs.ret_eq, ← hids.1, ← hids.2, hblks]
    have hne : (⟨mkName 1⟩ : BbName) ≠ ⟨mkName 0⟩ := fun h =>
      (by decide : (1 : Nat) ≠ 0) (mkName_inj (by decide) (by decide) (BbName.mk.inj h))
    rw [specMap_get_insert_ne _ hne, specMap_get_insert_self]
  have hbb1 : fn.blocks.get ⟨mkName 1⟩ = some ⟨[], .Return, .Regular⟩ := by
    rw [hblks, specMap_get_insert_self]
  iapply lfn_spec_of_live_fn_spec
  refine live_fn_spec_specialOp_atomicStore_int hwide pc.env TermPost fn ⟨mkName ptrId⟩ ⟨mkName valId⟩
    ptrTy int_ty _root_.MiniRust.unitTy ⟨mkName 1⟩
    (pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true)) _ _
    ptr val size tyAlign atomicAlign Q hwf_fn hargs hptr_ty hptr_no hval_ty rfl hret_ty
    hbb0 rfl rfl hbb1 rfl rfl ?_ hlay hab hmax hal
  intro args h; rw [hpf_args]
  exact specialOp_validatable_2 fn ptrId' valId' ptrTy (.Int int_ty)
    (by rw [hids.1, hids.2]; exact hargs)
    (by rw [hids.1]; exact hptr_ty) hptr_no
    (by rw [hids.2]; exact hval_ty) (by simp [Ty.hasNoSafePtrs])
    args (by rw [hids.1, hids.2]; exact h)

/-- Invariant-opening `lfn_spec` for `atomic:store` at `Ty.Bool`. -/
theorem lfn_spec_specialOp_atomicStore_bool (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {ptrId valId : Nat} {ptrTy : Ty}
    (ptr : ThinPointer (BasicProvenance Unit)) (b : Bool) (Q : IProp GF)
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = some "atomic:store")
    (hwf_fn : fn.Wf T pc.env.prog)
    (hargs : fn.args = [⟨mkName ptrId⟩, ⟨mkName valId⟩])
    (hptr_ty : fn.locals.get ⟨mkName ptrId⟩ = some ptrTy)
    (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : fn.locals.get ⟨mkName valId⟩ = some .Bool)
    (hret_ty : fn.locals.get fn.ret = some _root_.MiniRust.unitTy)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    ⊢@{IProp GF} lfn_spec pc TermPost fn
      ⟨fun _ args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Bool b, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Bool ∨ IsAbiThinTarget .Bool)⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ oldVal,
            live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal .Bool ∗
            (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (.Bool b) .Bool
              ={E, ⊤}=∗ Q)),
       fun _ v => iprop(⌜v = unitValue⌝ ∗ Q)⟩ := by
  have hs := FunInst.asSpecialOp hinst hsop
  rcases hs.body_ok with ⟨baseLocals, argTys, retTy, _, _, _, hbody⟩
  obtain ⟨ptrId', valId', ptrTy', valTy', hpf_args, _, _, hblks⟩ := (specialOpBody_eq_cases hbody).2.2.2.2.2.2 rfl
  have hids : (⟨mkName ptrId'⟩ : LocalName) = ⟨mkName ptrId⟩ ∧
      (⟨mkName valId'⟩ : LocalName) = ⟨mkName valId⟩ := by
    have h1 := hs.args_eq; rw [hargs, hpf_args] at h1
    exact ⟨(List.cons.inj h1).1.symm, (List.cons.inj (List.cons.inj h1).2).1.symm⟩
  have hbb0 : fn.blocks.get fn.start = some ⟨pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true),
      .Intrinsic .AtomicStore [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName valId⟩)]
        (.Local fn.ret) (some ⟨mkName 1⟩), .Regular⟩ := by
    rw [hs.start_eq, hs.ret_eq, ← hids.1, ← hids.2, hblks]
    have hne : (⟨mkName 1⟩ : BbName) ≠ ⟨mkName 0⟩ := fun h =>
      (by decide : (1 : Nat) ≠ 0) (mkName_inj (by decide) (by decide) (BbName.mk.inj h))
    rw [specMap_get_insert_ne _ hne, specMap_get_insert_self]
  have hbb1 : fn.blocks.get ⟨mkName 1⟩ = some ⟨[], .Return, .Regular⟩ := by
    rw [hblks, specMap_get_insert_self]
  iapply lfn_spec_of_live_fn_spec
  refine live_fn_spec_specialOp_atomicStore_bool hwide pc.env TermPost fn ⟨mkName ptrId⟩ ⟨mkName valId⟩
    ptrTy _root_.MiniRust.unitTy ⟨mkName 1⟩
    (pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true)) _ _
    ptr b Q hwf_fn hargs hptr_ty hptr_no hval_ty rfl hret_ty
    hbb0 rfl rfl hbb1 rfl rfl ?_ hmax
  intro args h; rw [hpf_args]
  exact specialOp_validatable_2 fn ptrId' valId' ptrTy .Bool
    (by rw [hids.1, hids.2]; exact hargs)
    (by rw [hids.1]; exact hptr_ty) hptr_no
    (by rw [hids.2]; exact hval_ty) (by simp [Ty.hasNoSafePtrs])
    args (by rw [hids.1, hids.2]; exact h)

/-- Invariant-opening `lfn_spec` for `atomic:store` at any thin non-safe pointer `Ty.Ptr pt`. -/
theorem lfn_spec_specialOp_atomicStore_ptr (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {ptrId valId : Nat} {ptrTy : Ty} {pt : PtrType}
    (ptr valPtr : ThinPointer (BasicProvenance Unit)) (atomicAlign : Align) (Q : IProp GF)
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = some "atomic:store")
    (hwf_fn : fn.Wf T pc.env.prog)
    (hargs : fn.args = [⟨mkName ptrId⟩, ⟨mkName valId⟩])
    (hptr_ty : fn.locals.get ⟨mkName ptrId⟩ = some ptrTy)
    (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hmeta : pt.metaKind = .None) (hsafe : pt.safePointee = none)
    (hval_ty : fn.locals.get ⟨mkName valId⟩ = some (.Ptr pt))
    (hret_ty : fn.locals.get fn.ret = some _root_.MiniRust.unitTy)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢@{IProp GF} lfn_spec pc TermPost fn
      ⟨fun _ args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Ptr (valPtr.widen none), argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Ptr pt ∨ IsAbiThinTarget (.Ptr pt))⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ oldVal,
            live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Ptr pt) ∗
            (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr (valPtr.widen none)) (.Ptr pt)
              ={E, ⊤}=∗ Q)),
       fun _ v => iprop(⌜v = unitValue⌝ ∗ Q)⟩ := by
  have hs := FunInst.asSpecialOp hinst hsop
  rcases hs.body_ok with ⟨baseLocals, argTys, retTy, _, _, _, hbody⟩
  obtain ⟨ptrId', valId', ptrTy', valTy', hpf_args, _, _, hblks⟩ := (specialOpBody_eq_cases hbody).2.2.2.2.2.2 rfl
  have hids : (⟨mkName ptrId'⟩ : LocalName) = ⟨mkName ptrId⟩ ∧
      (⟨mkName valId'⟩ : LocalName) = ⟨mkName valId⟩ := by
    have h1 := hs.args_eq; rw [hargs, hpf_args] at h1
    exact ⟨(List.cons.inj h1).1.symm, (List.cons.inj (List.cons.inj h1).2).1.symm⟩
  have hbb0 : fn.blocks.get fn.start = some ⟨pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true),
      .Intrinsic .AtomicStore [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName valId⟩)]
        (.Local fn.ret) (some ⟨mkName 1⟩), .Regular⟩ := by
    rw [hs.start_eq, hs.ret_eq, ← hids.1, ← hids.2, hblks]
    have hne : (⟨mkName 1⟩ : BbName) ≠ ⟨mkName 0⟩ := fun h =>
      (by decide : (1 : Nat) ≠ 0) (mkName_inj (by decide) (by decide) (BbName.mk.inj h))
    rw [specMap_get_insert_ne _ hne, specMap_get_insert_self]
  have hbb1 : fn.blocks.get ⟨mkName 1⟩ = some ⟨[], .Return, .Regular⟩ := by
    rw [hblks, specMap_get_insert_self]
  have hval_no : (Ty.Ptr pt).hasNoSafePtrs = true := by
    simp [Ty.hasNoSafePtrs, hsafe]
  iapply lfn_spec_of_live_fn_spec
  refine live_fn_spec_specialOp_atomicStore_ptr hwide pc.env TermPost fn ⟨mkName ptrId⟩ ⟨mkName valId⟩
    ptrTy pt _root_.MiniRust.unitTy ⟨mkName 1⟩
    (pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true)) _ _
    ptr valPtr atomicAlign Q hwf_fn hargs hptr_ty hptr_no hmeta hsafe hval_ty rfl hret_ty
    hbb0 rfl rfl hbb1 rfl rfl ?_ hab hmax hal
  intro args h; rw [hpf_args]
  exact specialOp_validatable_2 fn ptrId' valId' ptrTy (.Ptr pt)
    (by rw [hids.1, hids.2]; exact hargs)
    (by rw [hids.1]; exact hptr_ty) hptr_no
    (by rw [hids.2]; exact hval_ty) hval_no
    args (by rw [hids.1, hids.2]; exact h)

/-- Invariant-opening `lfn_spec` for `atomic:cxchg` / `atomic:cxchgweak`. -/
theorem lfn_spec_specialOp_atomicCompareExchange (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {sop : String} {ptrId oldId newId : Nat} {ptrTy : Ty} {int_ty : IntType}
    (o0 o1 : Offset) (hl : TupleHeadLayout) (boolFirst : Bool)
    (ptr : ThinPointer (BasicProvenance Unit)) (currVal newVal : Int)
    (size : Size) (tyAlign atomicAlign : Align) (Q : Int → IProp GF)
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = some sop)
    (hcx : sop = "atomic:cxchg" ∨ sop = "atomic:cxchgweak")
    (hwf_fn : fn.Wf T pc.env.prog) (hvalid_sz : fn.localsValidSize T = true)
    (hargs : fn.args = [⟨mkName ptrId⟩, ⟨mkName oldId⟩, ⟨mkName newId⟩])
    (hptr_ty : fn.locals.get ⟨mkName ptrId⟩ = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hold_ty : fn.locals.get ⟨mkName oldId⟩ = some (.Int int_ty))
    (hnew_ty : fn.locals.get ⟨mkName newId⟩ = some (.Int int_ty))
    (hret_eq : fn.locals.get fn.ret = some (cxchgRetTy int_ty o0 o1 hl boolFirst))
    (hmax_lid : pf.locals.foldl (fun m p => max m p.1) 0 + 1 < UInt32.size)
    (hret_le : pf.ret ≤ pf.locals.foldl (fun m p => max m p.1) 0)
    (hargs_le : ptrId ≤ pf.locals.foldl (fun m p => max m p.1) 0 ∧
      oldId ≤ pf.locals.foldl (fun m p => max m p.1) 0 ∧
      newId ≤ pf.locals.foldl (fun m p => max m p.1) 0)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢@{IProp GF} lfn_spec pc TermPost fn
      ⟨fun _ args => iprop(∃ argPtrTy argOldTy argNewTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int currVal, argOldTy), (.Int newVal, argNewTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argOldTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty)) ∧
          (argNewTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq oldVal,
            ⌜currVal = oldVal → dq = .own 1⌝ ∗
            live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) ∗
            (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq
              (.Int (if currVal = oldVal then newVal else oldVal)) (.Int int_ty)
              ={E, ⊤}=∗ Q oldVal)),
       fun _ v => iprop(∃ oldVal, ⌜v = cxchgRetVal (decide (currVal = oldVal)) oldVal boolFirst⌝ ∗ Q oldVal)⟩ := by
  have hs := FunInst.asSpecialOp hinst hsop
  rcases hs.body_ok with ⟨baseLocals, argTys, retTy, _, hbl_ret, hargs_rel, hbody⟩
  obtain ⟨ptrId', oldId', newId', ptrTy', it', newTy', maxLid', tupElems',
      hpf_args, hargTys, hmlid, htup, hlocs, hblks⟩ := specialOpBody_cxchg_cases hbody hcx
  have hids : (⟨mkName ptrId'⟩ : LocalName) = ⟨mkName ptrId⟩ ∧
      (⟨mkName oldId'⟩ : LocalName) = ⟨mkName oldId⟩ ∧
      (⟨mkName newId'⟩ : LocalName) = ⟨mkName newId⟩ := by
    have h1 := hs.args_eq; rw [hargs, hpf_args] at h1
    have c1 := List.cons.inj h1
    have c2 := List.cons.inj c1.2
    have c3 := List.cons.inj c2.2
    exact ⟨c1.1.symm, c2.1.symm, c3.1.symm⟩
  let prevLoc : LocalName := ⟨mkName (maxLid' + 1)⟩
  have hmlid_b : maxLid' + 1 < UInt32.size := by rw [hmlid]; exact hmax_lid
  have hmlid_eq : maxLid' = pf.locals.foldl (fun m p => max m p.1) 0 := hmlid
  have hprev_ne_ret : prevLoc ≠ fn.ret := by
    rw [hs.ret_eq]; intro heq; dsimp only [prevLoc] at heq
    have := mkName_inj hmlid_b (by omega) (LocalName.mk.inj heq)
    omega
  have hprev_notin_args : prevLoc ∉ fn.args := by
    rw [hargs]; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false]
    rintro (heq | heq | heq) <;> dsimp only [prevLoc] at heq
    · have := mkName_inj hmlid_b (by omega) (LocalName.mk.inj heq); omega
    · have := mkName_inj hmlid_b (by omega) (LocalName.mk.inj heq); omega
    · have := mkName_inj hmlid_b (by omega) (LocalName.mk.inj heq); omega
  have hprev_ne_old : prevLoc ≠ ⟨mkName oldId⟩ := by
    intro heq; dsimp only [prevLoc] at heq
    have := mkName_inj hmlid_b (by omega) (LocalName.mk.inj heq); omega
  have hlocs' : fn.locals = (baseLocals.insert prevLoc (.Int it')).2 := hlocs
  have hret_ty_eq : retTy = cxchgRetTy int_ty o0 o1 hl boolFirst := by
    have h1 := hret_eq
    rw [hlocs', specMap_get_insert_ne _ hprev_ne_ret, hs.ret_eq] at h1
    exact Option.some.inj (hbl_ret.symm.trans h1)
  have hit_eq : it' = int_ty := by
    rw [hpf_args, hargTys] at hargs_rel
    cases hargs_rel with
    | cons _ hrel2 =>
      cases hrel2 with
      | cons hbold _ =>
        have h2 := hold_ty
        rw [hlocs', specMap_get_insert_ne _ hprev_ne_old, ← hids.2.1, hbold] at h2
        exact Ty.Int.inj (Option.some.inj h2)
  subst hit_eq
  have hprev_ty : fn.locals.get prevLoc = some (.Int it') := by
    rw [hlocs']; exact specMap_get_insert_self _ _ _
  have htup_eq : tupElems' = cxchgTupElems prevLoc ⟨mkName oldId⟩ boolFirst := by
    unfold expectedCxchgTup at htup
    rw [hret_ty_eq, hids.2.1] at htup
    cases boolFirst
    · simp only [cxchgRetTy, cxchgTupElems, Bool.false_eq_true, ↓reduceIte] at htup ⊢
      exact htup
    · simp only [cxchgRetTy, cxchgTupElems, ↓reduceIte] at htup ⊢
      exact htup
  have hbb0 : fn.blocks.get fn.start = some ⟨pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true) ++
      [.StorageLive prevLoc],
      .Intrinsic .AtomicCompareExchange
        [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName oldId⟩), .Load (.Local ⟨mkName newId⟩)]
        (.Local prevLoc) (some ⟨mkName 1⟩), .Regular⟩ := by
    rw [hs.start_eq, ← hids.1, ← hids.2.1, ← hids.2.2, hblks]
    have hne : (⟨mkName 1⟩ : BbName) ≠ ⟨mkName 0⟩ := fun h =>
      (by decide : (1 : Nat) ≠ 0) (mkName_inj (by decide) (by decide) (BbName.mk.inj h))
    rw [specMap_get_insert_ne _ hne, specMap_get_insert_self]
  have hbb1 : fn.blocks.get ⟨mkName 1⟩ = some ⟨[.Assign (.Local fn.ret)
      (.Tuple (cxchgTupElems prevLoc ⟨mkName oldId⟩ boolFirst) (cxchgRetTy it' o0 o1 hl boolFirst)),
      .StorageDead prevLoc], .Return, .Regular⟩ := by
    rw [hblks, hs.ret_eq, ← hret_ty_eq, ← htup_eq, specMap_get_insert_self]
  iapply lfn_spec_of_live_fn_spec
  refine live_fn_spec_specialOp_atomicCompareExchange hwide pc.env TermPost fn
    ⟨mkName ptrId⟩ ⟨mkName oldId⟩ ⟨mkName newId⟩ prevLoc ptrTy it' o0 o1 hl boolFirst
    (cxchgRetTy it' o0 o1 hl boolFirst) ⟨mkName 1⟩
    (pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true)) _ _
    ptr currVal newVal size tyAlign atomicAlign Q
    hwf_fn hvalid_sz hargs hptr_ty hptr_no hold_ty hnew_ty hprev_ty hprev_ne_ret hprev_notin_args
    rfl hret_eq hbb0 rfl rfl hbb1 rfl rfl ?_ hlay hab hmax hal
  intro args h; rw [hpf_args]
  exact specialOp_validatable_3 fn ptrId' oldId' newId' ptrTy (.Int it') (.Int it')
    (by rw [hids.1, hids.2.1, hids.2.2]; exact hargs)
    (by rw [hids.1]; exact hptr_ty) hptr_no
    (by rw [hids.2.1]; exact hold_ty) (by simp [Ty.hasNoSafePtrs])
    (by rw [hids.2.2]; exact hnew_ty) (by simp [Ty.hasNoSafePtrs])
    args (by rw [hids.1, hids.2.1, hids.2.2]; exact h)

/-- Invariant-opening `lfn_spec` for the 5-block atomic CAS loop (`atomic:xadd`, `atomic:xsub`,
    `atomic:xchg`, `atomic:or`, `atomic:and`, `atomic:xor`). -/
theorem lfn_spec_specialOp_atomicCasLoop (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {sop : String} {op : CasLoopOp} {ptrId valId : Nat} {ptrTy : Ty} {int_ty : IntType}
    (ptr : ThinPointer (BasicProvenance Unit)) (deltaVal : Int)
    (size : Size) (tyAlign atomicAlign : Align) (R : IProp GF) (Q : Int → IProp GF)
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = some sop)
    (hcas : (sop = "atomic:xadd" ∧ op = .Add) ∨ (sop = "atomic:xsub" ∧ op = .Sub) ∨
      (sop = "atomic:xchg" ∧ op = .Xchg) ∨ (sop = "atomic:or" ∧ op = .BitOr) ∨
      (sop = "atomic:and" ∧ op = .BitAnd) ∨ (sop = "atomic:xor" ∧ op = .BitXor))
    (hwf_fn : fn.Wf T pc.env.prog) (hvalid_sz : fn.localsValidSize T = true)
    (hargs : fn.args = [⟨mkName ptrId⟩, ⟨mkName valId⟩])
    (hptr_ty : fn.locals.get ⟨mkName ptrId⟩ = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : fn.locals.get ⟨mkName valId⟩ = some (.Int int_ty))
    (hret_ty : fn.locals.get fn.ret = some (.Int int_ty))
    (hmax_lid : pf.locals.foldl (fun m p => max m p.1) 0 + 3 < UInt32.size)
    (hret_le : pf.ret ≤ pf.locals.foldl (fun m p => max m p.1) 0)
    (hargs_le : ptrId ≤ pf.locals.foldl (fun m p => max m p.1) 0 ∧
      valId ≤ pf.locals.foldl (fun m p => max m p.1) 0)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢@{IProp GF} lfn_spec pc TermPost fn
      ⟨fun _ args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int deltaVal, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        R ∗
        (□ (R -∗ ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq c0,
            live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Int c0) (.Int int_ty) ∗
            (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Int c0) (.Int int_ty)
              ={E, ⊤}=∗ R))) ∗
        (□ (∀ curVal : Int, R -∗ ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq oldVal,
            ⌜curVal = oldVal → dq = .own 1⌝ ∗
            live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) ∗
            (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq
              (.Int (if curVal = oldVal then evalCasLoopOp op curVal deltaVal int_ty else oldVal))
              (.Int int_ty)
              ={E, ⊤}=∗ if curVal = oldVal then Q oldVal else R)))),
       fun _ v => iprop(∃ oldVal, ⌜v = .Int oldVal⌝ ∗ Q oldVal)⟩ := by
  have hs := FunInst.asSpecialOp hinst hsop
  rcases hs.body_ok with ⟨baseLocals, argTys, retTy, _, hbl_ret, _, hbody⟩
  have hcas_sop : sop = "atomic:xadd" ∨ sop = "atomic:xsub" ∨ sop = "atomic:xchg" ∨
      sop = "atomic:or" ∨ sop = "atomic:and" ∨ sop = "atomic:xor" := by
    rcases hcas with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  obtain ⟨ptrId', valId', ptrTy', it', maxLid', nextVal', hpf_args, _, hret_sop, hmlid, hnv, hlocs, hblks⟩ :=
    specialOpBody_casLoop_cases hbody hcas_sop
  have hids : (⟨mkName ptrId'⟩ : LocalName) = ⟨mkName ptrId⟩ ∧
      (⟨mkName valId'⟩ : LocalName) = ⟨mkName valId⟩ := by
    have h1 := hs.args_eq; rw [hargs, hpf_args] at h1
    exact ⟨(List.cons.inj h1).1.symm, (List.cons.inj (List.cons.inj h1).2).1.symm⟩
  have hmlid_b : maxLid' + 3 < UInt32.size := by rw [hmlid]; exact hmax_lid
  have hmlid_eq : maxLid' = pf.locals.foldl (fun m p => max m p.1) 0 := hmlid
  let curLoc : LocalName := ⟨mkName (maxLid' + 1)⟩
  let prevLoc : LocalName := ⟨mkName (maxLid' + 2)⟩
  let nextLoc : LocalName := ⟨mkName (maxLid' + 3)⟩
  have hcp : curLoc ≠ prevLoc := fun h => by dsimp only [curLoc, prevLoc] at h; have := mkName_inj (by omega) (by omega) (LocalName.mk.inj h); omega
  have hcn : curLoc ≠ nextLoc := fun h => by dsimp only [curLoc, nextLoc] at h; have := mkName_inj (by omega) (by omega) (LocalName.mk.inj h); omega
  have hpn : prevLoc ≠ nextLoc := fun h => by dsimp only [prevLoc, nextLoc] at h; have := mkName_inj (by omega) (by omega) (LocalName.mk.inj h); omega
  have hcr : curLoc ≠ fn.ret := by rw [hs.ret_eq]; intro h; dsimp only [curLoc] at h; have := mkName_inj (by omega) (by omega) (LocalName.mk.inj h); omega
  have hpr : prevLoc ≠ fn.ret := by rw [hs.ret_eq]; intro h; dsimp only [prevLoc] at h; have := mkName_inj (by omega) (by omega) (LocalName.mk.inj h); omega
  have hnr : nextLoc ≠ fn.ret := by rw [hs.ret_eq]; intro h; dsimp only [nextLoc] at h; have := mkName_inj (by omega) (by omega) (LocalName.mk.inj h); omega
  have hca : curLoc ∉ fn.args := by
    rw [hargs]; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false]
    rintro (h | h) <;> dsimp only [curLoc] at h <;> have := mkName_inj (by omega) (by omega) (LocalName.mk.inj h) <;> omega
  have hpa : prevLoc ∉ fn.args := by
    rw [hargs]; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false]
    rintro (h | h) <;> dsimp only [prevLoc] at h <;> have := mkName_inj (by omega) (by omega) (LocalName.mk.inj h) <;> omega
  have hna : nextLoc ∉ fn.args := by
    rw [hargs]; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false]
    rintro (h | h) <;> dsimp only [nextLoc] at h <;> have := mkName_inj (by omega) (by omega) (LocalName.mk.inj h) <;> omega
  have hlocs' : fn.locals = (((baseLocals.insert curLoc (.Int it')).2.insert prevLoc (.Int it')).2.insert
      nextLoc (.Int it')).2 := hlocs
  have hit_eq : it' = int_ty := by
    have h1 := hret_ty
    rw [hlocs', specMap_get_insert_ne _ hnr, specMap_get_insert_ne _ hpr,
      specMap_get_insert_ne _ hcr, hs.ret_eq] at h1
    have h2 := hbl_ret.symm.trans h1
    rw [hret_sop] at h2
    exact Ty.Int.inj (Option.some.inj h2)
  subst hit_eq
  have hcur_ty : fn.locals.get curLoc = some (.Int it') := by
    rw [hlocs', specMap_get_insert_ne _ hcn.symm, specMap_get_insert_ne _ hcp.symm, specMap_get_insert_self]
  have hprev_ty : fn.locals.get prevLoc = some (.Int it') := by
    rw [hlocs', specMap_get_insert_ne _ hpn.symm, specMap_get_insert_self]
  have hnext_ty : fn.locals.get nextLoc = some (.Int it') := by
    rw [hlocs', specMap_get_insert_self]
  have hnv_eq : nextVal' = casLoopNextValExpr op curLoc ⟨mkName valId⟩ := by
    unfold expectedCasLoopNextVal at hnv
    rw [← hids.2]
    rcases hcas with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hnv
  have hne01 : (⟨mkName 0⟩ : BbName) ≠ ⟨mkName 1⟩ := fun h => absurd (mkName_inj (by decide) (by decide) (BbName.mk.inj h)) (by decide)
  have hne02 : (⟨mkName 0⟩ : BbName) ≠ ⟨mkName 2⟩ := fun h => absurd (mkName_inj (by decide) (by decide) (BbName.mk.inj h)) (by decide)
  have hne03 : (⟨mkName 0⟩ : BbName) ≠ ⟨mkName 3⟩ := fun h => absurd (mkName_inj (by decide) (by decide) (BbName.mk.inj h)) (by decide)
  have hne04 : (⟨mkName 0⟩ : BbName) ≠ ⟨mkName 4⟩ := fun h => absurd (mkName_inj (by decide) (by decide) (BbName.mk.inj h)) (by decide)
  have hne12 : (⟨mkName 1⟩ : BbName) ≠ ⟨mkName 2⟩ := fun h => absurd (mkName_inj (by decide) (by decide) (BbName.mk.inj h)) (by decide)
  have hne13 : (⟨mkName 1⟩ : BbName) ≠ ⟨mkName 3⟩ := fun h => absurd (mkName_inj (by decide) (by decide) (BbName.mk.inj h)) (by decide)
  have hne14 : (⟨mkName 1⟩ : BbName) ≠ ⟨mkName 4⟩ := fun h => absurd (mkName_inj (by decide) (by decide) (BbName.mk.inj h)) (by decide)
  have hne23 : (⟨mkName 2⟩ : BbName) ≠ ⟨mkName 3⟩ := fun h => absurd (mkName_inj (by decide) (by decide) (BbName.mk.inj h)) (by decide)
  have hne24 : (⟨mkName 2⟩ : BbName) ≠ ⟨mkName 4⟩ := fun h => absurd (mkName_inj (by decide) (by decide) (BbName.mk.inj h)) (by decide)
  have hne34 : (⟨mkName 3⟩ : BbName) ≠ ⟨mkName 4⟩ := fun h => absurd (mkName_inj (by decide) (by decide) (BbName.mk.inj h)) (by decide)
  have hbb0 : fn.blocks.get fn.start = some ⟨pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true) ++
      [.StorageLive curLoc, .StorageLive prevLoc, .StorageLive nextLoc],
      .Intrinsic .AtomicLoad [.Load (.Local ⟨mkName ptrId⟩)] (.Local curLoc) (some ⟨mkName 1⟩), .Regular⟩ := by
    rw [hs.start_eq, ← hids.1, hblks]
    rw [specMap_get_insert_ne _ hne04.symm, specMap_get_insert_ne _ hne03.symm,
      specMap_get_insert_ne _ hne02.symm, specMap_get_insert_ne _ hne01.symm, specMap_get_insert_self]
  have hbb1 : fn.blocks.get ⟨mkName 1⟩ = some ⟨[.Assign (.Local nextLoc) (casLoopNextValExpr op curLoc ⟨mkName valId⟩)],
      .Intrinsic .AtomicCompareExchange [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local curLoc), .Load (.Local nextLoc)]
        (.Local prevLoc) (some ⟨mkName 2⟩), .Regular⟩ := by
    rw [hblks, ← hids.1, ← hnv_eq]
    rw [specMap_get_insert_ne _ hne14.symm, specMap_get_insert_ne _ hne13.symm,
      specMap_get_insert_ne _ hne12.symm, specMap_get_insert_self]
  have hbb2 : fn.blocks.get ⟨mkName 2⟩ = some ⟨[],
      .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩)))
        (.BinOp (.Rel .Eq) (.Load (.Local prevLoc)) (.Load (.Local curLoc))))
        ((SpecMap.empty.insert 1 ⟨mkName 4⟩).2) ⟨mkName 3⟩, .Regular⟩ := by
    rw [hblks, specMap_get_insert_ne _ hne24.symm, specMap_get_insert_ne _ hne23.symm, specMap_get_insert_self]
  have hbb3 : fn.blocks.get ⟨mkName 3⟩ = some ⟨[.Assign (.Local curLoc) (.Load (.Local prevLoc))],
      .Goto ⟨mkName 1⟩, .Regular⟩ := by
    rw [hblks, specMap_get_insert_ne _ hne34.symm, specMap_get_insert_self]
  have hbb4 : fn.blocks.get ⟨mkName 4⟩ = some ⟨[.Assign (.Local fn.ret) (.Load (.Local prevLoc)),
      .StorageDead curLoc, .StorageDead prevLoc, .StorageDead nextLoc], .Return, .Regular⟩ := by
    rw [hblks, hs.ret_eq, specMap_get_insert_self]
  iapply lfn_spec_of_live_fn_spec
  refine live_fn_spec_specialOp_atomicCasLoop hwide pc.env TermPost fn
    ⟨mkName ptrId⟩ ⟨mkName valId⟩ curLoc prevLoc nextLoc ptrTy it' op
    ⟨mkName 1⟩ ⟨mkName 2⟩ ⟨mkName 3⟩ ⟨mkName 4⟩ ((SpecMap.empty.insert 1 ⟨mkName 4⟩).2)
    (pf.args.map (fun l => .Validate (.Local ⟨mkName l⟩) true)) _ _ _ _ _
    ptr deltaVal size tyAlign atomicAlign R Q
    hwf_fn hvalid_sz hargs hptr_ty hptr_no hval_ty hret_ty hcur_ty hprev_ty hnext_ty
    hcp hcn hpn hcr hpr hnr hca hpa hna
    hbb0 rfl rfl hbb1 rfl rfl hbb2 rfl rfl
    (by rw [specMap_get_insert_ne _ (by decide : (1 : Int) ≠ 0), specMap_get_empty])
    (by rw [specMap_get_insert_self])
    hbb3 rfl rfl hbb4 rfl rfl ?_ hlay hab hmax hal
  intro args h; rw [hpf_args]
  exact specialOp_validatable_2 fn ptrId' valId' ptrTy (.Int it')
    (by rw [hids.1, hids.2]; exact hargs)
    (by rw [hids.1]; exact hptr_ty) hptr_no
    (by rw [hids.2]; exact hval_ty) (by simp [Ty.hasNoSafePtrs])
    args (by rw [hids.1, hids.2]; exact h)

/-- Direct `live_place_pts` corollary of `lfn_spec_specialOp_atomicCasLoop` for the 5-block
    atomic CAS loop (`atomic:xadd`, `atomic:xsub`, `atomic:xchg`, `atomic:or`, `atomic:and`,
    `atomic:xor`). -/
theorem lfn_spec_specialOp_atomicCasLoop_direct (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    {sop : String} {op : CasLoopOp} {ptrId valId : Nat} {ptrTy : Ty} {int_ty : IntType}
    (ptr : ThinPointer (BasicProvenance Unit)) (oldVal deltaVal : Int)
    (size : Size) (tyAlign atomicAlign : Align)
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = some sop)
    (hcas : (sop = "atomic:xadd" ∧ op = .Add) ∨ (sop = "atomic:xsub" ∧ op = .Sub) ∨
      (sop = "atomic:xchg" ∧ op = .Xchg) ∨ (sop = "atomic:or" ∧ op = .BitOr) ∨
      (sop = "atomic:and" ∧ op = .BitAnd) ∨ (sop = "atomic:xor" ∧ op = .BitXor))
    (hwf_fn : fn.Wf T pc.env.prog) (hvalid_sz : fn.localsValidSize T = true)
    (hargs : fn.args = [⟨mkName ptrId⟩, ⟨mkName valId⟩])
    (hptr_ty : fn.locals.get ⟨mkName ptrId⟩ = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : fn.locals.get ⟨mkName valId⟩ = some (.Int int_ty))
    (hret_ty : fn.locals.get fn.ret = some (.Int int_ty))
    (hmax_lid : pf.locals.foldl (fun m p => max m p.1) 0 + 3 < UInt32.size)
    (hret_le : pf.ret ≤ pf.locals.foldl (fun m p => max m p.1) 0)
    (hargs_le : ptrId ≤ pf.locals.foldl (fun m p => max m p.1) 0 ∧
      valId ≤ pf.locals.foldl (fun m p => max m p.1) 0)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢@{IProp GF} lfn_spec pc TermPost fn
      ⟨fun _ args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int deltaVal, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty)),
       fun _ v => iprop(⌜v = .Int oldVal⌝ ∗
        live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1)
          (.Int (evalCasLoopOp op oldVal deltaVal int_ty)) (.Int int_ty))⟩ := by
  let R : IProp GF :=
    live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty)
  let Q : Int → IProp GF := fun v => iprop(⌜v = oldVal⌝ ∗
    live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1)
      (.Int (evalCasLoopOp op oldVal deltaVal int_ty)) (.Int int_ty))
  ihave #Hcas_spec := lfn_spec_specialOp_atomicCasLoop hwide pc TermPost ptr deltaVal size tyAlign atomicAlign R Q
    hinst hsop hcas hwf_fn hvalid_sz hargs hptr_ty hptr_no hval_ty hret_ty hmax_lid hret_le hargs_le
    hlay hab hmax hal
  iapply (lfn_spec_mono pc TermPost fn _ _ ?_ ?_) $$ Hcas_spec
  · intro _γt args; iintro ⟨%ap, %av, %h, Hpts⟩
    iexists ap, av; isplitr; · ipureintro; exact h
    isplitl [Hpts]; · iexact Hpts
    isplitr
    · imodintro; iintro HR_in
      iexists ⊤; imodintro; iexists (.own 1), oldVal
      isplitl [HR_in]; · iexact HR_in
      iintro Hpts'; imodintro; iexact Hpts'
    · imodintro; iintro %curVal HR_in
      iexists ⊤; imodintro; iexists (.own 1), oldVal
      isplitr; · ipureintro; intro _; rfl
      isplitl [HR_in]; · iexact HR_in
      iintro Hpts'; imodintro
      by_cases hdec : curVal = oldVal
      · subst hdec
        simp only [↓reduceIte]
        isplitr; · ipureintro; rfl
        iexact Hpts'
      · simp only [hdec, ↓reduceIte]
        iexact Hpts'
  · intro _γt rv; iintro ⟨%v, %hrv, %hv, Hpts⟩
    subst hv; isplitr; · ipureintro; exact hrv
    iexact Hpts

end SpecialOpLifting

/-! ## Section 2: Dynamic Dispatch Trampolines & Supertrait VTable Getters -/

section DynTrampolineLifting

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

/-- Leaf pointer value expression computed by `DynDispatchTrampolineBody`. -/
def dynTrampolineLeafPtrVal (leafPath : List Nat) (leafTy : Ty) : ValueExpr :=
  let leafPlace := leafPath.foldl (fun acc idx => PlaceExpr.Field acc (Int.ofNat idx)) (.Local ⟨mkName 1⟩)
  match leafTy with
  | .Ptr _ => .Load leafPlace
  | .PatternedPrim (.Ptr pt) _ => .UnOp (.Cast (.Transmute (.Ptr (.Raw pt.metaKind)))) (.Load leafPlace)
  | _ => .Load leafPlace

omit [LLBCBaseGS GF] in
private theorem args_deref_ok_frame (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (D R : IProp GF) :
    ∀ args : SpecList (MrValue × Ty),
      args_deref_ok env TermPost D args ⊢@{IProp GF} args_deref_ok env TermPost iprop(D ∗ R) args := by
  intro args
  induction args with
  | nil => unfold args_deref_ok listSep; exact .rfl
  | cons hd tl ih =>
    change iprop(val_deref_ok env TermPost D hd.fst hd.snd ∗ args_deref_ok env TermPost D tl) ⊢@{IProp GF}
      iprop(val_deref_ok env TermPost iprop(D ∗ R) hd.fst hd.snd ∗ args_deref_ok env TermPost iprop(D ∗ R) tl)
    iintro ⟨#Hhd, Htl⟩
    isplitr
    · unfold val_deref_ok
      imodintro; iintro %tid ⟨HD, HR⟩ Hval
      ihave Hw := Hhd $$ %tid HD Hval
      iapply wpi_wand $$ Hw
      iintro %u HD'; cases u
      iframe HD' HR
    · iapply ih; iexact Htl

/-- Lift `SuperVTableGetterBody` into `lfn_spec`, bridging `MonoSpecialSound.SuperVTableGetterBody`
    via `live_fn_spec_superGetter_body`.

    Note: Both `SuperVTableGetterBody` and `live_fn_spec_superGetter_body` use
    `implicit_writes := true`, while `lfn_spec_superGetter_of_dom` is `implicit_writes`-agnostic. -/
theorem lfn_spec_superGetter_body (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (superVtName : VTableName) (superTraitId : Nat)
    (superVtPtr : ThinPointer (BasicProvenance Unit)) (superVt : VTable)
    (hbody : SuperVTableGetterBody superVtName superTraitId func)
    (hptr : pc.env.vtable_ptrs.get superVtName = some superVtPtr)
    (hinb : SpecInt.inBounds superVtPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hfrom : (pc.env.vtableFromPtr superVtPtr).run = .ret (.ok superVt))
    (htrait : superVt.trait_name = ⟨mkName superTraitId⟩)
    (hwf_ret : (Ty.Ptr (.VTablePtr ⟨mkName superTraitId⟩)).Wf T pc.env.prog) :
    ⊢@{IProp GF} lfn_spec pc TermPost func
      ⟨fun _ _ => iprop(emp), fun _ rv => iprop(⌜rv = .Ptr (superVtPtr.widen none)⌝)⟩ := by
  iapply lfn_spec_of_live_fn_spec
  exact live_fn_spec_superGetter_body hwide pc.env TermPost func superVtName ⟨mkName superTraitId⟩
    ⟨mkName 0⟩ ⟨mkName 0⟩ superVtPtr superVt hptr hinb hfrom htrait hwf_ret hbody

/-- `implicit_writes`-agnostic `lfn_spec` for any supertrait vtable getter function whose start
    block returns `.Constant (.VTablePointer superVtName)`. -/
theorem lfn_spec_superGetter_of_dom (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (superVtName : VTableName) (superTraitName : TraitName)
    (superVtPtr : ThinPointer (BasicProvenance Unit)) (superVt : VTable)
    (hdom : VTablePtrDomValid pc.env superVtName superVtPtr)
    (hvt : pc.env.prog.vtables.get superVtName = some superVt)
    (htrait : superVt.trait_name = superTraitName)
    (hwf_ret : (Ty.Ptr (.VTablePtr superTraitName)).Wf T pc.env.prog)
    (hret_ty : func.locals.get func.ret = some (.Ptr (.VTablePtr superTraitName)))
    (hargs : func.args = [])
    (hblk : func.blocks.get func.start = some {
      statements := [.Assign (.Local func.ret)
        (.Constant (.VTablePointer superVtName) (.Ptr (.VTablePtr superTraitName)))]
      terminator := .Return, kind := .Regular }) :
    ⊢@{IProp GF} lfn_spec pc TermPost func
      ⟨fun _ _ => iprop(emp), fun _ rv => iprop(⌜rv = .Ptr (superVtPtr.widen none)⌝)⟩ := by
  iapply lfn_spec_of_live_fn_spec
  exact live_fn_spec_superGetter_of_dom hwide pc.env TermPost func superVtName superTraitName
    superVtPtr superVt hdom hvt htrait hwf_ret hret_ty hargs hblk

/-- Bridge a direct dynamic-dispatch trampoline (`DynDispatchTrampolineBody ... [] ... func`,
    compatible with `R32-M2` `func.implicit_writes = false`) to `lfn_spec` via
    `live_fn_spec_dynTrampoline_direct_gen`. -/
theorem lfn_spec_dynTrampoline_direct (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {vtableTraitId tid slotIdx : Nat} {effArgTys : List Ty} {retTy : Ty} {abi : CallingConvention}
    (func methodFn : Function)
    (leafPtrVal : ValueExpr)
    (vtPtr : ThinPointer (BasicProvenance Unit)) (vt : VTable)
    (methodFnName : FnName) (methodFnPtr : ThinPointer (BasicProvenance Unit))
    (LeafPred : SpecList (MrValue × Ty) → Prop)
    (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (Post : LLBCThreadId → MrValue → IProp GF)
    (D_arg : SpecList (MrValue × Ty) → IProp GF) (D_ret : IProp GF)
    (hbody : DynDispatchTrampolineBody vtableTraitId tid slotIdx [] effArgTys retTy abi func)
    (hleaf_blk : ∃ bb, func.blocks.get func.start = some bb ∧
      bb.terminator = .Call (.UnOp (.VTableMethodLookup ⟨mkName slotIdx⟩) (.UnOp .GetMetadata leafPtrVal))
        func.calling_convention (func.args.map fun l => .ByValue (.Load (.Local l)))
        (.Local func.ret) (some ⟨mkName 1⟩) none)
    (hvt : (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vt))
    (hmeth : vt.methods.get ⟨mkName slotIdx⟩ = some methodFnName)
    (hfn_ptr : pc.env.fn_ptrs.get methodFnName = some methodFnPtr)
    (hinb_fn : SpecInt.inBounds methodFnPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hne0_fn : methodFnPtr.addr ≠ 0)
    (hfn_from : (pc.env.fnFromPtr (.Ptr (methodFnPtr.widen none))).run = .ret (.ok methodFn))
    (hconv : func.calling_convention = methodFn.calling_convention)
    (hwf_fn : methodFn.Wf T pc.env.prog) (hvsz : methodFn.localsValidSize T = true)
    (hwf_ret : retTy.Wf T pc.env.prog)
    (hm_ret : methodFn.locals.get methodFn.ret = some retTy)
    (hret_compat : checkAbiCompatibility retTy retTy = .ret true)
    (hret_loc : func.locals.get func.ret = some retTy)
    (hargs_wf : ∀ loc ∈ func.args, ∃ ty, func.locals.get loc = some ty ∧ ty.Wf T pc.env.prog)
    (hargs_len : methodFn.args.length = func.args.length)
    (hargs_compat : ∀ p ∈ func.args.zip methodFn.args,
      ∃ fty mty, func.locals.get p.1 = some fty ∧ methodFn.locals.get p.2 = some mty ∧
        checkAbiCompatibility fty mty = .ret true)
    (hleaf : ∀ (R : IProp GF) (tid' : ThreadId) (self : Thread (BasicMem T))
        (fr : StackFrame (BasicMem T))
        (argPtrs : SpecList (ThinPointer (BasicProvenance Unit)))
        (args : SpecList (MrValue × Ty)),
      self.curFrame = .ret fr → fr.func = func →
      args.length = func.args.length → argPtrs.length = func.args.length →
      (∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2) → LeafPred args →
      frame_args_pts T pc.env fr func.args argPtrs args ∗ (D_arg args ∗ R) ∗
        args_deref_ok pc.env TermPost (iprop(D_arg args ∗ R)) args ⊢
        WPi (embedLangStep tid' (self.evalValueLang pc.env leafPtrVal).run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤
          {{ res, ∃ ptr ptr_ty,
            ⌜res = ((.Ptr ptr, .Ptr ptr_ty), self) ∧ ptr_ty.metaKind = .VTablePointer ⟨mkName vtableTraitId⟩ ∧
              ptr.metadata = some (.VTablePointer vtPtr) ∧
              SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
              vt.trait_name = ⟨mkName vtableTraitId⟩⌝ ∗
            frame_args_pts T pc.env fr func.args argPtrs args ∗ (D_arg args ∗ R) }})
    (hret_deref : ∀ (γt : LLBCThreadId) (tid' : ThreadId) (retVal : MrValue) (retTy' : Ty),
      func.locals.get func.ret = some retTy' →
      iprop(Post γt retVal ∗ D_ret ∗ val_valid T pc.env retVal retTy') ⊢
        WPi (embedLangStep tid' (pc.env.checkValueDerefLang retVal retTy').run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => iprop(Post γt retVal ∗ D_ret) }}) :
    ▷ lfn_spec pc TermPost methodFn ⟨Pre, Post⟩ ⊢@{IProp GF}
      lfn_spec pc TermPost func
        ⟨fun γt args => iprop(⌜LeafPred args⌝ ∗
          ⌜∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2⌝ ∗
          D_arg args ∗ (D_arg args -∗ Pre γt args) ∗
          args_deref_ok pc.env TermPost (D_arg args) args ∗ D_ret),
         fun γt rv => iprop(Post γt rv ∗ D_ret)⟩ := by
  rcases hbody.direct_blocks with
    ⟨baseLocals, argLocs, recvTy', leafPath', leafTy', _, _, hargs_eq, hret_eq, hcc_eq, hstart_eq, _,
     _, _, hblk0_raw, hblk1_raw⟩
  have hblk0_gen : func.blocks.get func.start = some {
      statements := func.args.map fun l => .Validate (.Local l) true
      terminator := .Call (.UnOp (.VTableMethodLookup ⟨mkName slotIdx⟩)
        (.UnOp .GetMetadata (dynTrampolineLeafPtrVal leafPath' leafTy')))
        func.calling_convention (func.args.map fun l => .ByValue (.Load (.Local l)))
        (.Local func.ret) (some ⟨mkName 1⟩) none
      kind := .Regular } := by
    rw [hstart_eq, hargs_eq, hret_eq, hcc_eq]; exact hblk0_raw
  have hleaf_eq : leafPtrVal = dynTrampolineLeafPtrVal leafPath' leafTy' := by
    rcases hleaf_blk with ⟨bb, hbb_get, hbb_term⟩
    rw [hblk0_gen] at hbb_get
    have hb_eq := Option.some.inj hbb_get; subst hb_eq
    have ht_eq := (Terminator.Call.inj hbb_term).1
    have hu1 := (ValueExpr.UnOp.inj ht_eq).2
    exact (ValueExpr.UnOp.inj hu1).2.symm
  have hblk0 : func.blocks.get func.start = some {
      statements := func.args.map fun l => .Validate (.Local l) true
      terminator := .Call (.UnOp (.VTableMethodLookup ⟨mkName slotIdx⟩)
        (.UnOp .GetMetadata leafPtrVal))
        func.calling_convention (func.args.map fun l => .ByValue (.Load (.Local l)))
        (.Local func.ret) (some ⟨mkName 1⟩) none
      kind := .Regular } := by
    rw [hleaf_eq]; exact hblk0_gen
  have hblk1 : func.blocks.get ⟨mkName 1⟩ = some {
      statements := [], terminator := .Return, kind := .Regular } := hblk1_raw
  let mspec : LFnSpec GF := ⟨Pre, Post⟩
  iintro #Hmeth_later
  unfold lfn_spec lfn_wp live_fn_wp
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp
    ⟨⟨%hlp, %had, HD, HtoPre, #Hvd, HDret⟩, Hpool⟩ Hret Hargs Hdst Hcont
  ihave Hlive := live_fn_spec_dynTrampoline_direct_gen hwide pc.env TermPost func methodFn ⟨mkName 1⟩
    ⟨mkName slotIdx⟩ leafPtrVal ⟨mkName vtableTraitId⟩ vtPtr vt
    methodFnName methodFnPtr LeafPred
    (fun a => iprop(mspec.Pre γt a ∗ NaPool γt F))
    (fun rv => iprop(mspec.Post γt rv ∗ NaPool γt F))
    (fun a => iprop(D_arg a ∗ NaPool γt F)) D_ret
    hvt hmeth hfn_ptr hinb_fn hne0_fn hfn_from hconv hwf_fn hvsz
    ⟨retTy, hret_loc, hwf_ret, hm_ret, hret_compat⟩
    hargs_wf hargs_len hargs_compat hblk0 hblk1 (hleaf (NaPool γt F))
    (fun tid' retVal retTy' hget => by
      iintro ⟨⟨Hpost, Hp⟩, HD', Hval⟩
      ihave Hderef := hret_deref γt tid' retVal retTy' hget $$ [Hpost HD' Hval]
      · iframe Hpost HD' Hval
      iapply wpi_wand $$ Hderef
      iintro %u ⟨Hpost', HD''⟩; cases u
      isplitl [Hpost' Hp]; · iframe Hpost' Hp
      · iexact HD'') $$ []
  · inext
    have hspec_fn := lfn_spec_to_live_fn_spec pc TermPost methodFn ⟨Pre, Post⟩ γt F
    conv at hspec_fn => lhs; unfold lfn_spec lfn_wp live_fn_wp
    iapply hspec_fn; iexact Hmeth_later
  ieval (unfold live_fn_spec live_fn_wp) at Hlive
  iapply Hlive $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [HD Hpool HtoPre HDret]
    Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr; · ipureintro; exact hlp
    isplitr; · ipureintro; exact had
    isplitl [HD Hpool]; · iframe HD Hpool
    isplitl [HtoPre]
    · iintro ⟨HD', Hp'⟩
      isplitr [Hp']
      · iapply HtoPre $$ HD'
      · iexact Hp'
    isplitr; · iapply args_deref_ok_frame; iexact Hvd
    · iexact HDret
  · iintro %rv %cth %hjmp ⟨⟨Hpost, Hp⟩, HD'⟩ Hpts
    iapply Hcont $$ [] [Hpost HD' Hp] Hpts
    · ipureintro; exact hjmp
    · dsimp only [mspec]
      isplitl [Hpost HD']; · iframe Hpost HD'
      · iexact Hp

/-- Bridge a direct single-pointer dynamic-dispatch trampoline (`leafPath = []`, `leafTy = .Ptr pt`,
    `noSafePtrs` return/args) to `lfn_spec`. -/
theorem lfn_spec_dynTrampoline_direct_ptr_noSafePtrs (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func methodFn : Function) (retBb : BbName) (method : TraitMethodName)
    (recvLoc : LocalName) (pt : PtrType) (vtTrait : TraitName)
    (vtPtr : ThinPointer (BasicProvenance Unit)) (vt : VTable)
    (methodFnName : FnName) (methodFnPtr : ThinPointer (BasicProvenance Unit))
    (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (Post : LLBCThreadId → MrValue → IProp GF)
    (hargs_head : ∃ restLocs, func.args = recvLoc :: restLocs)
    (hrecv_ty : func.locals.get recvLoc = some (.Ptr pt)) (hrecv_wf : (Ty.Ptr pt).Wf T pc.env.prog)
    (hmk : pt.metaKind = .VTablePointer vtTrait)
    (hvt : (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vt)) (htrait : vt.trait_name = vtTrait)
    (hinb_vt : SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hmeth : vt.methods.get method = some methodFnName)
    (hfn_ptr : pc.env.fn_ptrs.get methodFnName = some methodFnPtr)
    (hinb_fn : SpecInt.inBounds methodFnPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hne0_fn : methodFnPtr.addr ≠ 0)
    (hfn_from : (pc.env.fnFromPtr (.Ptr (methodFnPtr.widen none))).run = .ret (.ok methodFn))
    (hconv : func.calling_convention = methodFn.calling_convention)
    (hwf_fn : methodFn.Wf T pc.env.prog) (hvsz : methodFn.localsValidSize T = true)
    (hret_ty : ∃ retTy, func.locals.get func.ret = some retTy ∧ retTy.Wf T pc.env.prog ∧
      methodFn.locals.get methodFn.ret = some retTy ∧ checkAbiCompatibility retTy retTy = .ret true)
    (hargs_wf : ∀ loc ∈ func.args, ∃ ty, func.locals.get loc = some ty ∧ ty.Wf T pc.env.prog)
    (hargs_len : methodFn.args.length = func.args.length)
    (hargs_compat : ∀ p ∈ func.args.zip methodFn.args,
      ∃ fty mty, func.locals.get p.1 = some fty ∧ methodFn.locals.get p.2 = some mty ∧
        checkAbiCompatibility fty mty = .ret true)
    (hargs_no : ∀ loc ∈ func.args, ∀ ty, func.locals.get loc = some ty → ty.hasNoSafePtrs = true)
    (hret_no : ∀ retTy, func.locals.get func.ret = some retTy → retTy.hasNoSafePtrs = true)
    (hblk0 : func.blocks.get func.start = some {
      statements := func.args.map fun l => .Validate (.Local l) true
      terminator := .Call (.UnOp (.VTableMethodLookup method) (.UnOp .GetMetadata (.Load (.Local recvLoc))))
        func.calling_convention (func.args.map fun l => .ByValue (.Load (.Local l)))
        (.Local func.ret) (some retBb) none
      kind := .Regular })
    (hblk_ret : func.blocks.get retBb = some {
      statements := [], terminator := .Return, kind := .Regular }) :
    ▷ lfn_spec pc TermPost methodFn ⟨Pre, Post⟩ ⊢@{IProp GF}
      lfn_spec pc TermPost func
        ⟨fun γt args => iprop(
          ⌜∃ ptr restArgs, args = (.Ptr ptr, .Ptr pt) :: restArgs ∧
            ptr.metadata = some (.VTablePointer vtPtr)⌝ ∗
          ⌜∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2⌝ ∗
          Pre γt args),
         Post⟩ := by
  let mspec : LFnSpec GF := ⟨Pre, Post⟩
  iintro #Hmeth_later
  unfold lfn_spec lfn_wp live_fn_wp
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%hptr, %had, Hpre⟩, Hpool⟩ Hret Hargs Hdst Hcont
  ihave Hlive := live_fn_spec_dynTrampoline_direct_ptr_noSafePtrs hwide pc.env TermPost func methodFn retBb
    method recvLoc pt vtTrait vtPtr vt methodFnName methodFnPtr
    (fun a => iprop(mspec.Pre γt a ∗ NaPool γt F))
    (fun rv => iprop(mspec.Post γt rv ∗ NaPool γt F))
    hargs_head hrecv_ty hrecv_wf hmk hvt htrait hinb_vt hmeth hfn_ptr hinb_fn hne0_fn hfn_from
    hconv hwf_fn hvsz hret_ty hargs_wf hargs_len hargs_compat hargs_no hret_no hblk0 hblk_ret $$ []
  · inext
    have hspec_fn := lfn_spec_to_live_fn_spec pc TermPost methodFn ⟨Pre, Post⟩ γt F
    conv at hspec_fn => lhs; unfold lfn_spec lfn_wp live_fn_wp
    iapply hspec_fn; iexact Hmeth_later
  ieval (unfold live_fn_spec live_fn_wp) at Hlive
  iapply Hlive $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre Hpool] Hret Hargs Hdst Hcont
  · ipureintro; exact hp
  · isplitr; · ipureintro; exact hptr
    isplitr; · ipureintro; exact had
    iframe Hpre Hpool

/-- Bridge a supertrait-chain dynamic-dispatch trampoline (`steps = step0 :: restSteps`) to
    `lfn_spec` via `live_fn_spec_dynTrampoline_chain`.
    Supertrait getter specs use `live_fn_spec` (e.g., from `live_fn_spec_superGetter_body` /
    `live_fn_spec_superGetter_of_dom`), since supertrait getters consume no `NaPool`. -/
theorem lfn_spec_dynTrampoline_chain (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func methodFn : Function) (callBb retBb : BbName) (method : TraitMethodName)
    (leafPtrVal upcastRecvExpr : ValueExpr) (recvLoc : LocalName) (restLocs : List LocalName)
    (vtTrait : TraitName) (vtPtr : ThinPointer (BasicProvenance Unit)) (vt : VTable)
    (step0 : ChainStepData) (restSteps : List ChainStepData)
    (upTrait : TraitName) (upVtPtr : ThinPointer (BasicProvenance Unit)) (upVt : VTable)
    (finalVtLoc : LocalName) (methodFnName : FnName) (methodFnPtr : ThinPointer (BasicProvenance Unit))
    (upRecvTy : Ty)
    (LeafPred : SpecList (MrValue × Ty) → Prop)
    (UpcastRecv : SpecList (MrValue × Ty) → MrValue × Ty → Prop)
    (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (Post : LLBCThreadId → MrValue → IProp GF)
    (D_arg : SpecList (MrValue × Ty) → IProp GF) (D_ret : IProp GF)
    (hargs_split : func.args = recvLoc :: restLocs)
    (hvt : (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vt))
    (hstep0 : ChainStepFrom T pc.env func vt step0)
    (htail : ChainTailFrom T pc.env func step0.nextTraitName step0.nextVtPtr step0.nextVt
      step0.vtLoc step0.nextBb restSteps upTrait upVtPtr upVt finalVtLoc callBb)
    (hnodup_vt : List.Nodup ((step0 :: restSteps).map (·.vtLoc)))
    (hdisj_vt : ∀ s ∈ step0 :: restSteps, s.vtLoc ∉ func.args ∧ s.vtLoc ≠ func.ret)
    (hup_vt : (pc.env.vtableFromPtr upVtPtr).run = .ret (.ok upVt))
    (hup_wf : (Ty.Ptr (.VTablePtr upTrait)).Wf T pc.env.prog)
    (hmeth : upVt.methods.get method = some methodFnName)
    (hfn_ptr : pc.env.fn_ptrs.get methodFnName = some methodFnPtr)
    (hinb_fn : SpecInt.inBounds methodFnPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hne0_fn : methodFnPtr.addr ≠ 0)
    (hfn_from : (pc.env.fnFromPtr (.Ptr (methodFnPtr.widen none))).run = .ret (.ok methodFn))
    (hconv : func.calling_convention = methodFn.calling_convention)
    (hwf_fn : methodFn.Wf T pc.env.prog) (hvsz : methodFn.localsValidSize T = true)
    (hret_ty : ∃ retTy, func.locals.get func.ret = some retTy ∧ retTy.Wf T pc.env.prog ∧
      methodFn.locals.get methodFn.ret = some retTy ∧ checkAbiCompatibility retTy retTy = .ret true)
    (hargs_wf : ∀ loc ∈ func.args, ∃ ty, func.locals.get loc = some ty ∧ ty.Wf T pc.env.prog)
    (hup_recv_wf : upRecvTy.Wf T pc.env.prog)
    (hrecv_compat : ∃ mRecvLoc mRestLocs mRecvTy, methodFn.args = mRecvLoc :: mRestLocs ∧
      mRestLocs.length = restLocs.length ∧ methodFn.locals.get mRecvLoc = some mRecvTy ∧
      checkAbiCompatibility upRecvTy mRecvTy = .ret true)
    (htail_compat : ∀ p ∈ restLocs.zip (methodFn.args.drop 1),
      ∃ fty mty, func.locals.get p.1 = some fty ∧ methodFn.locals.get p.2 = some mty ∧
        checkAbiCompatibility fty mty = .ret true)
    (hblk0 : func.blocks.get func.start = some {
      statements := (func.args.map fun l => .Validate (.Local l) true) ++ [.StorageLive step0.vtLoc]
      terminator := .Call (.UnOp (.VTableMethodLookup step0.stepSlot) (.UnOp .GetMetadata leafPtrVal))
        .Rust [] (.Local step0.vtLoc) (some step0.nextBb) none
      kind := .Regular })
    (hblk_call : func.blocks.get callBb = some {
      statements := []
      terminator := .Call (.UnOp (.VTableMethodLookup method) (.Load (.Local finalVtLoc)))
        func.calling_convention (.ByValue upcastRecvExpr :: (restLocs.map fun l => .ByValue (.Load (.Local l))))
        (.Local func.ret) (some retBb) none
      kind := .Regular })
    (hblk_ret : func.blocks.get retBb = some {
      statements := (step0 :: restSteps).map fun s => .StorageDead s.vtLoc
      terminator := .Return, kind := .Regular })
    (hleaf : ∀ (R : IProp GF) (tid' : ThreadId) (self : Thread (BasicMem T))
        (fr : StackFrame (BasicMem T))
        (argPtrs : SpecList (ThinPointer (BasicProvenance Unit)))
        (args : SpecList (MrValue × Ty)),
      self.curFrame = .ret fr → fr.func = func →
      args.length = func.args.length → argPtrs.length = func.args.length →
      (∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2) → LeafPred args →
      frame_args_pts T pc.env fr func.args argPtrs args ∗ (D_arg args ∗ R) ∗
        args_deref_ok pc.env TermPost (iprop(D_arg args ∗ R)) args ⊢
        WPi (embedLangStep tid' (self.evalValueLang pc.env leafPtrVal).run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤
          {{ res, ∃ ptr ptr_ty,
            ⌜res = ((.Ptr ptr, .Ptr ptr_ty), self) ∧ ptr_ty.metaKind = .VTablePointer vtTrait ∧
              ptr.metadata = some (.VTablePointer vtPtr) ∧
              SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
              vt.trait_name = vtTrait⌝ ∗
            frame_args_pts T pc.env fr func.args argPtrs args ∗ (D_arg args ∗ R) }})
    (hupcast : ∀ (R : IProp GF) (tid' : ThreadId) (self : Thread (BasicMem T))
        (fr : StackFrame (BasicMem T))
        (argPtrs : SpecList (ThinPointer (BasicProvenance Unit)))
        (args : SpecList (MrValue × Ty))
        (vtSlots : List VtSlotEntry) (finalSlot : VtSlotEntry),
      self.curFrame = .ret fr → fr.func = func →
      args.length = func.args.length → argPtrs.length = func.args.length →
      (∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2) → LeafPred args →
      finalSlot ∈ vtSlots → finalSlot.loc = finalVtLoc →
      finalSlot.traitName = upTrait → finalSlot.vtPtr = upVtPtr →
      frame_args_pts T pc.env fr func.args argPtrs args ∗ vt_slots_res T pc.env fr vtSlots ∗
        (D_arg args ∗ R) ∗ args_deref_ok pc.env TermPost (iprop(D_arg args ∗ R)) args ⊢
        WPi (embedLangStep tid' (self.evalValueLang pc.env upcastRecvExpr).run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤
          {{ res, ∃ recvVal recvTy,
            ⌜res = ((recvVal, recvTy), self) ∧ recvTy = upRecvTy ∧ UpcastRecv args (recvVal, recvTy)⌝ ∗
            val_valid T pc.env recvVal recvTy ∗ frame_args_pts T pc.env fr func.args argPtrs args ∗
            vt_slots_res T pc.env fr vtSlots ∗ (D_arg args ∗ R) }})
    (hret_deref : ∀ (γt : LLBCThreadId) (tid' : ThreadId) (retVal : MrValue) (retTy' : Ty),
      func.locals.get func.ret = some retTy' →
      iprop(Post γt retVal ∗ D_ret ∗ val_valid T pc.env retVal retTy') ⊢
        WPi (embedLangStep tid' (pc.env.checkValueDerefLang retVal retTy').run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => iprop(Post γt retVal ∗ D_ret) }}) :
    iprop(▷ lfn_spec pc TermPost methodFn ⟨Pre, Post⟩ ∗
      □ (∀ s, ⌜s ∈ step0 :: restSteps⌝ -∗
        ▷ live_fn_spec pc.env TermPost s.getterFn
          (fun _ => emp) (fun rv => iprop(⌜rv = .Ptr (s.nextVtPtr.widen none)⌝)))) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        ⟨fun γt args => iprop(⌜LeafPred args⌝ ∗
          ⌜∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2⌝ ∗
          D_arg args ∗
          (∀ rv rt, ⌜UpcastRecv args (rv, rt)⌝ -∗ D_arg args -∗ Pre γt ((rv, rt) :: args.drop 1)) ∗
          args_deref_ok pc.env TermPost (D_arg args) args ∗ D_ret),
         fun γt rv => iprop(Post γt rv ∗ D_ret)⟩ := by
  let mspec : LFnSpec GF := ⟨Pre, Post⟩
  iintro ⟨#Hmeth_later, #Hgetters⟩
  unfold lfn_spec lfn_wp live_fn_wp
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp
    ⟨⟨%hlp, %had, HD, Hpre_up, #Hvd, HDret⟩, Hpool⟩ Hret Hargs Hdst Hcont
  ihave Hlive := live_fn_spec_dynTrampoline_chain hwide pc.env TermPost func methodFn callBb retBb
    method leafPtrVal upcastRecvExpr recvLoc restLocs vtTrait vtPtr vt step0 restSteps upTrait upVtPtr
    upVt finalVtLoc methodFnName methodFnPtr upRecvTy LeafPred UpcastRecv
    (fun a => iprop(mspec.Pre γt a ∗ NaPool γt F))
    (fun rv => iprop(mspec.Post γt rv ∗ NaPool γt F))
    (fun a => iprop(D_arg a ∗ NaPool γt F)) D_ret
    hargs_split hvt hstep0 htail hnodup_vt hdisj_vt hup_vt hup_wf hmeth hfn_ptr hinb_fn hne0_fn hfn_from
    hconv hwf_fn hvsz hret_ty hargs_wf hup_recv_wf hrecv_compat htail_compat hblk0 hblk_call hblk_ret
    (hleaf (NaPool γt F)) (hupcast (NaPool γt F))
    (fun tid' retVal retTy' hget => by
      iintro ⟨⟨Hpost, Hp⟩, HD', Hval⟩
      ihave Hderef := hret_deref γt tid' retVal retTy' hget $$ [Hpost HD' Hval]
      · iframe Hpost HD' Hval
      iapply wpi_wand $$ Hderef
      iintro %u ⟨Hpost', HD''⟩; cases u
      isplitl [Hpost' Hp]; · iframe Hpost' Hp
      · iexact HD'') $$ []
  · isplitr
    · inext
      have hspec_fn := lfn_spec_to_live_fn_spec pc TermPost methodFn ⟨Pre, Post⟩ γt F
      conv at hspec_fn => lhs; unfold lfn_spec lfn_wp live_fn_wp
      iapply hspec_fn; iexact Hmeth_later
    · iexact Hgetters
  ieval (unfold live_fn_spec live_fn_wp) at Hlive
  iapply Hlive $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [HD Hpool Hpre_up HDret]
    Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr; · ipureintro; exact hlp
    isplitr; · ipureintro; exact had
    isplitl [HD Hpool]; · iframe HD Hpool
    isplitl [Hpre_up]
    · iintro %rv %rt %hup ⟨HD', Hp'⟩
      isplitr [Hp']
      · iapply Hpre_up $$ [] HD'; ipureintro; exact hup
      · iexact Hp'
    isplitr; · iapply args_deref_ok_frame; iexact Hvd
    · iexact HDret
  · iintro %rv %cth %hjmp ⟨⟨Hpost, Hp⟩, HD'⟩ Hpts
    iapply Hcont $$ [] [Hpost HD' Hp] Hpts
    · ipureintro; exact hjmp
    · dsimp only [mspec]
      isplitl [Hpost HD']; · iframe Hpost HD'
      · iexact Hp

/-- Polymorphic `TermInst` `.Call` dispatcher for `.dynDispatch` callees resolved via
    `DynTrampolineTableWf`, bridging `TermInst.asCallDynByValTrampoline` into `lcfg_call_uninit`. -/
theorem lcfg_call_poly_dynTrampoline_uninit {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    {tbl : MonoTables} {callee : PolyCallee} {cc : CallingConvention}
    {args : List PolyArgumentExpr} {ret : PolyPlaceExpr} {nb : Nat} {unwindOpt : Option Nat}
    {fnName : FnName} {fn : Function} {mArgs : List ArgumentExpr} {mRet : PlaceExpr}
    {tidD : Nat} {dynTys : List ResolvedTy} {dynConsts : List Int} {methodId : Nat}
    {mCallTys : List ResolvedTy} {mCallConsts : List Int} {mCallTrs : List ResolvedTraitRef}
    {dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy)}
    {dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo)}
    {dynSuperPath : List Nat}
    {dynAssocArgKeys : List (Option DynTraitArgKey)}
    {dynAssocValKeys : List NominalTyKey}
    {dynNonSelfArgKey? : Option DynTraitArgKey}
    (spec : LFnSpec GF) (P : IProp GF)
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.Call callee cc args ret (some nb) unwindOpt)
      (.Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) cc mArgs mRet
        (some ⟨mkName nb⟩) (unwindOpt.map (fun b => ⟨mkName b⟩))))
    (hres : resolveCalleeFull? T pc.bundle κ.monoEnv callee =
      .ok (.dynDispatch tidD dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
        dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?))
    (htbl : DynTrampolineTableWf T pc.bundle pc.env.prog tbl)
    (hfn : pc.env.prog.functions.get fnName = some fn)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) cc mArgs mRet
      (some ⟨mkName nb⟩) (unwindOpt.map (fun b => ⟨mkName b⟩)))
    (hstep : ∀ (rawRecvTy? : Option PtrType),
      DynDispatchTrampolineInst T pc.bundle tidD dynTys dynConsts methodId
        mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
        dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? rawRecvTy? fn →
      (match rawRecvTy? with
       | none => ListRel (ArgInst T pc.bundle pc.env.prog tbl κ.monoEnv) args mArgs
       | some rrt => ∃ recvPlace rest,
           mArgs = .ByValue (.AddrOf recvPlace rrt) :: rest ∧
           ListRel (ArgInst T pc.bundle pc.env.prog tbl κ.monoEnv) args (.InPlace recvPlace :: rest)) →
      P ⊢@{IProp GF}
        let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self
              (.Constant (.FnPointer fnName) (.Ptr .FnPtr))
              (fun callee_val _ => iprop(
                ⌜(pc.env.fnFromPtr callee_val).run = .ret (.ok fn)⌝ ∗
                LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self mArgs
                  (fun evalArgs => iprop(∃ callee_ret_ty,
                    ⌜Function.Wf T fn pc.env.prog ∧
                      Function.localsValidSize T fn = true ∧
                      cc = fn.calling_convention ∧
                      fn.locals.get fn.ret = some callee_ret_ty ∧
                      checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                      fn.args.length = evalArgs.length ∧
                      (∀ loc cval cty, (loc, cval, cty) ∈ fn.args.zip evalArgs →
                        ∃ aty, fn.locals.get loc = some aty ∧
                          checkAbiCompatibility cty aty = .ret true ∧
                          cty.Wf T pc.env.prog)⌝ ∗
                    listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                    lfn_spec pc TermPost fn spec ∗
                    spec.Pre γt evalArgs ∗
                    (∀ ret_val caller_th',
                      ⌜self.jumpToBlock ⟨mkName nb⟩ = .ret caller_th'⌝ -∗
                      spec.Post γt ret_val -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                      LCfgWP κ γt γf TermPost tid F exits caller_th')))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  rcases TermInst.asCallDynByValTrampoline hterm_inst hres htbl hfn with ⟨rrt?, hinst_tr, hmargs⟩
  exact lcfg_call_uninit hwide κ γt γf TermPost tid exits callers caller_fr up blk
    (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) cc mArgs mRet ⟨mkName nb⟩
    (unwindOpt.map (fun b => ⟨mkName b⟩)) fn spec P hbb hlen_stmts hterm (hstep rrt? hinst_tr hmargs)

end DynTrampolineLifting

/-! ## Section 3: Promoted & Const/Static-Init Cache Functions (`PromotedFunInst` → `lfn_spec`) -/

section PromotedCacheLifting

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

private theorem align_isAligned_of_le (a b : Align) (hle : a.bytes ≤ b.bytes) (addr : Address)
    (hb : b.isAligned addr = true) : a.isAligned addr = true := by
  unfold Align.isAligned at hb ⊢
  simp only [beq_iff_eq] at hb ⊢
  have hdvd : a.bytes ∣ b.bytes := by
    have hlog : a.log2 ≤ b.log2 := by
      unfold Align.bytes Align.bytesNat at hle
      have hle_nat : 2 ^ a.log2 ≤ 2 ^ b.log2 := Int.ofNat_le.mp hle
      exact Nat.le_of_not_lt fun hgt =>
        Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hgt) hle_nat
    unfold Align.bytes Align.bytesNat
    exact Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hlog)
  exact Int.emod_eq_zero_of_dvd (Int.dvd_trans hdvd (Int.dvd_of_emod_eq_zero hb))

private theorem specInt_inBounds_unsigned_le_ci {x y : Int} {sz : Size}
    (h0 : 0 ≤ x) (hle : x ≤ y) (hy : SpecInt.inBounds y .Unsigned sz = true) :
    SpecInt.inBounds x .Unsigned sz = true := by
  have hpos : 0 < sz.raw := by
    unfold SpecInt.inBounds at hy
    simp only [Bool.and_eq_true, Bool.not_eq_true', Size.isZero, beq_eq_false_iff_ne, ne_eq] at hy
    exact Nat.pos_of_ne_zero hy.1
  have hiff : ∀ z, SpecInt.inBounds z .Unsigned sz = true ↔ 0 ≤ z ∧ z < Int.ofNat (2 ^ (sz.raw * 8)) := by
    intro z
    have hnz : sz.isZero = false := by simp only [Size.isZero, beq_eq_false_iff_ne, ne_eq]; omega
    have hmpos : (0 : Int) < Int.ofNat (2 ^ (sz.raw * 8)) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
    unfold SpecInt.inBounds SpecInt.bringInBounds
    simp only [hnz, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_iff_eq]
    constructor
    · intro h; rw [h]; exact ⟨Int.emod_nonneg z (by omega), Int.emod_lt_of_pos z hmpos⟩
    · intro ⟨hge, hlt⟩; exact (Int.emod_eq_of_lt hge hlt).symm
  obtain ⟨_, hlt⟩ := (hiff y).mp hy
  exact (hiff x).mpr ⟨h0, by omega⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- `R32-M1` alignment-generalized counterpart to `PromotedCacheInv.global_init_res_uninit_place_pts`
    for static global buffers emitted with `align := if gAlign.bytes > al.bytes then gAlign else al`
    (`MonoPromotedSound.StaticInitEntryWf`).

    Produces `alloc_info id .Global ptr.addr sz maxAlign`, `alloc_alive`, and
    `place_pts_uninit T env (cachePlace ptr) (.own 1) retTy` (plus `al.isAligned ptr.addr = true`).
    Note: upstream `PromotedCacheInv.cacheEntryInitBundle` / `staticInitLockInv_alloc` still
    expect `align := al` in `alloc_info` when `gAlign.bytes > al.bytes`. -/
theorem global_init_res_uninit_place_pts_maxAlign
    (env : GlobalEnv (BasicMem T)) (gname : GlobalName)
    (retTy : Ty) (sz : Size) (al gAlign : Align)
    (hlay : retTy.layout? T = some (.Sized sz al)) :
    let maxAlign := if gAlign.bytes > al.bytes then gAlign else al
    global_init_res T env (gname, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := maxAlign }) ⊢@{IProp GF}
      ∃ (ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId),
        ⌜env.global_ptrs.get gname = some ptr ∧
          ptr.provenance = some (id, ()) ∧
          0 < ptr.addr ∧
          maxAlign.isAligned ptr.addr = true ∧
          al.isAligned ptr.addr = true ∧
          SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
        alloc_info (T := T) id .Global ptr.addr sz maxAlign ∗
        alloc_alive (T := T) id .Global sz (.own 1) ∗
        place_pts_uninit T env (cachePlace ptr) (.own 1) retTy := by
  intro maxAlign
  unfold global_init_res
  iintro ⟨%ptr, %id, %bs, ⟨%hget, %hprov, %hpos, %hmal, %hinb, %hinit⟩, #Hinfo, Halive, Hsl⟩
  have hsz_g : (⟨(List.replicate sz.bytes.toNat (none : Option UInt8)).length⟩ : Size) = sz := by
    cases sz with | mk r => simp [Size.bytes]
  have hlen_sz : (↑(List.replicate sz.bytes.toNat (none : Option UInt8)).length : Int) = sz.bytes := by
    cases sz with | mk r => simp [Size.bytes]
  have hinb_raw : SpecInt.inBounds (ptr.addr + ↑(List.replicate sz.bytes.toNat (none : Option UInt8)).length)
      .Unsigned (Target.ptrSize T) = true := hinb
  have hinb' : SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true := by
    rw [hlen_sz] at hinb_raw; exact hinb_raw
  have hinb0 : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true :=
    specInt_inBounds_unsigned_le_ci (Int.le_of_lt hpos) (by
      have : (0 : Int) ≤ sz.bytes := by simp [Size.bytes]
      omega) hinb'
  have hle_al : al.bytes ≤ maxAlign.bytes := by
    dsimp only [maxAlign]
    split <;> omega
  have hal : al.isAligned ptr.addr = true := align_isAligned_of_le al maxAlign hle_al ptr.addr hmal
  have hbs : bs = List.replicate sz.bytes.toNat .Uninit := by
    unfold initGlobalBytes at hinit
    change (forIn (m := PanicM) [] ((List.replicate sz.bytes.toNat (none : Option UInt8)).map _) _ >>= _) = .ret bs at hinit
    cases hinit; simp [List.map_replicate]
  have hbs_len : bs.length = sz.bytesNat := by rw [hbs]; simp [Size.bytesNat, Size.bytes]
  have hlay_ret := Ty.layout_eq_ret_of_layout? T retTy (.Sized sz al) hlay
  iexists ptr, id
  isplitr; · ipureintro; exact ⟨hget, hprov, hpos, hmal, hal, hinb', hinb0⟩
  isplitr; · rw [hsz_g]; iexact Hinfo
  isplitl [Halive]; · rw [hsz_g]; iexact Halive
  unfold place_pts_uninit place_pts_raw
  iexists bs
  iexists id, .Global, ptr.addr, sz, maxAlign, ⟨0⟩, sz, al
  isplitr
  · ipureintro
    refine ⟨rfl, ?_, ?_, hlay, hlay_ret, hal, hbs_len⟩
    · simpa [ThinPointer.widen] using hprov
    · simp [ThinPointer.widen, Size.bytes]
  isplitr; · rw [hsz_g]; iexact Hinfo
  · iexact Hsl

private theorem specMap_get_foldl_insert_of_not_mem {K V : Type} [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (xs : List (K × V)) (acc : SpecMap K V) (k : K) (hk : ∀ p ∈ xs, p.1 ≠ k) :
    (xs.foldl (fun m p => (m.insert p.1 p.2).2) acc).get k = acc.get k := by
  induction xs generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    have hne : hd.1 ≠ k := hk hd (by simp)
    rw [ih _ (fun p hp => hk p (by simp [hp])), specMap_get_insert_ne _ hne]

private theorem specMap_get_foldl_insert_nodup {K V : Type} [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (xs : List (K × V)) (acc : SpecMap K V) (hnodup : (xs.map Prod.fst).Nodup)
    {k : K} {v : V} (hmem : (k, v) ∈ xs) :
    (xs.foldl (fun m p => (m.insert p.1 p.2).2) acc).get k = some v := by
  induction xs generalizing acc with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [List.foldl_cons, specMap_get_foldl_insert_of_not_mem _ _ _ (fun p hp heq => hnodup.1 ⟨p, hp, heq⟩),
        specMap_get_insert_self]
    · exact ih _ hnodup.2 htl

private theorem constOuterHeaderBlks_lookup (pf : PolyFunction) (retTy : Ty)
    (retBufName flagName lockName : GlobalName) (innerFnName : FnName)
    (preStartBb postStartBb : BbName) (extraBlks : List (BbName × BasicBlock))
    (hdisj : ∀ p ∈ extraBlks, ∀ i < 9, p.1 ≠ cacheBb i) :
    let blks := (constOuterHeaderBlks pf retTy retBufName flagName lockName innerFnName preStartBb postStartBb ++
      extraBlks).foldl (fun acc p => (acc.insert p.1 p.2).2) SpecMap.empty
    let flagTmpLoc : LocalName := ⟨mkName (pf.ret + 1)⟩
    let unitTmpLoc : LocalName := ⟨mkName (pf.ret + 2)⟩
    let retLocal : LocalName := ⟨mkName pf.ret⟩
    blks.get (cacheBb 0) = some ⟨[.StorageLive flagTmpLoc],
      .Intrinsic .AtomicLoad [cachePtrExpr flagName] (.Local flagTmpLoc) (some (cacheBb 1)), .Regular⟩ ∧
    blks.get (cacheBb 1) = some ⟨[],
      .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 2 (cacheBb 4)).2 (cacheBb 2), .Regular⟩ ∧
    blks.get (cacheBb 2) = some ⟨[], .Intrinsic .AtomicCompareExchange
      [cachePtrExpr lockName, cacheConstU8 0, cacheConstU8 1] (.Local flagTmpLoc) (some (cacheBb 3)), .Regular⟩ ∧
    blks.get (cacheBb 3) = some ⟨[],
      .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 preStartBb).2 (cacheBb 2), .Regular⟩ ∧
    blks.get (cacheBb 4) = some ⟨
      [.StorageDead flagTmpLoc, .Assign (.Local retLocal) (.Load (.Deref (cachePtrExpr retBufName) retTy))],
      .Return, .Regular⟩ ∧
    blks.get (cacheBb 5) = some ⟨
      [.StorageDead unitTmpLoc, .Assign (.Local retLocal) (.Load (.Deref (cachePtrExpr retBufName) retTy))],
      .Return, .Regular⟩ ∧
    blks.get (cacheBb 6) = some ⟨[],
      .Intrinsic .AtomicLoad [cachePtrExpr flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩ ∧
    blks.get (cacheBb 7) = some ⟨[],
      .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩ ∧
    blks.get (cacheBb 8) = some ⟨[],
      .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) pf.callingConvention [] (.Local retLocal)
        (some postStartBb) none, .Regular⟩ := by
  intro blks flagTmpLoc unitTmpLoc retLocal
  have hb9 : (9 : Nat) < UInt32.size := by decide
  have hfold : ∀ i < 9,
      blks.get (cacheBb i) =
        ((constOuterHeaderBlks pf retTy retBufName flagName lockName innerFnName preStartBb postStartBb).foldl
          (fun acc p => (acc.insert p.1 p.2).2) SpecMap.empty).get (cacheBb i) := fun i hi => by
    dsimp only [blks]
    rw [List.foldl_append]
    exact specMap_get_foldl_insert_of_not_mem extraBlks _ (cacheBb i) (fun p hp => hdisj p hp i hi)
  have hnd : ((constOuterHeaderBlks pf retTy retBufName flagName lockName innerFnName preStartBb postStartBb).map
      Prod.fst).Nodup := by
    unfold constOuterHeaderBlks
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, _root_.or_false,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      intro hmem
      rcases hmem with h | h | h | h | h | h | h | h <;>
      · have h' := mkName_inj (by decide) (by decide) (BbName.mk.inj h)
        omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfold 0 (by decide)]
    exact specMap_get_foldl_insert_nodup _ _ hnd (by unfold constOuterHeaderBlks; exact .head _)
  · rw [hfold 1 (by decide)]
    exact specMap_get_foldl_insert_nodup _ _ hnd (by unfold constOuterHeaderBlks; exact .tail _ (.head _))
  · rw [hfold 2 (by decide)]
    exact specMap_get_foldl_insert_nodup _ _ hnd (by unfold constOuterHeaderBlks; exact .tail _ (.tail _ (.head _)))
  · rw [hfold 3 (by decide)]
    exact specMap_get_foldl_insert_nodup _ _ hnd (by unfold constOuterHeaderBlks; exact .tail _ (.tail _ (.tail _ (.head _))))
  · rw [hfold 4 (by decide)]
    exact specMap_get_foldl_insert_nodup _ _ hnd (by unfold constOuterHeaderBlks; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · rw [hfold 5 (by decide)]
    exact specMap_get_foldl_insert_nodup _ _ hnd (by unfold constOuterHeaderBlks; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  · rw [hfold 6 (by decide)]
    exact specMap_get_foldl_insert_nodup _ _ hnd (by unfold constOuterHeaderBlks; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · rw [hfold 7 (by decide)]
    exact specMap_get_foldl_insert_nodup _ _ hnd (by unfold constOuterHeaderBlks; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  · rw [hfold 8 (by decide)]
    exact specMap_get_foldl_insert_nodup _ _ hnd (by unfold constOuterHeaderBlks; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))

private theorem appendPublishAndUnlock_forIn_spec (flags : List GlobalName)
    (flagTmpLoc unitTmpLoc : LocalName) (curBbId : Nat) (out : List (BbName × BasicBlock)) (first : Bool) :
    let r := forIn (m := Id) flags (curBbId, out, first) (fun fName acc =>
      ForInStep.yield (acc.1 + 1, acc.2.1 ++ [(⟨mkName acc.1⟩, {
        statements := if acc.2.2 then [.StorageDead flagTmpLoc, .StorageLive unitTmpLoc] else []
        terminator := .Intrinsic .AtomicStore
          [.Constant (.GlobalPointer { name := fName, offset := Size.ZERO }) (.Ptr (.Raw .None)),
           ValueExpr.Constant (.Int 2) (.Int { signed := .Unsigned, size := ⟨1⟩ })]
          (.Local unitTmpLoc) (some ⟨mkName (acc.1 + 1)⟩)
        kind := .Regular
      })], false))
    r.1 = curBbId + flags.length ∧
    r.2.2 = (if flags.isEmpty then first else false) ∧
    ∃ suff, r.2.1 = out ++ suff ∧
      suff.length = flags.length ∧
      ∀ (j : Nat) (hj : j < flags.length),
        suff[j]? = some (⟨mkName (curBbId + j)⟩, {
          statements := if j = 0 && first then [.StorageDead flagTmpLoc, .StorageLive unitTmpLoc] else []
          terminator := .Intrinsic .AtomicStore
            [cachePtrExpr flags[j], cacheConstU8 2] (.Local unitTmpLoc) (some ⟨mkName (curBbId + j + 1)⟩)
          kind := .Regular
        }) := by
  induction flags generalizing curBbId out first with
  | nil =>
    simp only [List.forIn_nil, _root_.Pure.pure, List.length_nil, Nat.add_zero, List.isEmpty_nil, ↓reduceIte]
    exact ⟨trivial, trivial, [], by simp, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | cons f rest ih =>
    rw [List.forIn_cons]
    dsimp only [bind, _root_.Pure.pure]
    let hd : BbName × BasicBlock := (⟨mkName curBbId⟩, {
      statements := if first then [.StorageDead flagTmpLoc, .StorageLive unitTmpLoc] else []
      terminator := .Intrinsic .AtomicStore
        [.Constant (.GlobalPointer { name := f, offset := Size.ZERO }) (.Ptr (.Raw .None)),
         ValueExpr.Constant (.Int 2) (.Int { signed := .Unsigned, size := ⟨1⟩ })]
        (.Local unitTmpLoc) (some ⟨mkName (curBbId + 1)⟩)
      kind := .Regular })
    obtain ⟨h1, h2, suff', hsuff_eq, hlen, hget⟩ := ih (curBbId + 1) (out ++ [hd]) false
    dsimp only [hd] at h1 h2 hsuff_eq
    refine ⟨?_, ?_, hd :: suff', ?_, by simp [hlen], ?_⟩
    · rw [h1]; simp [List.length_cons]; omega
    · rw [h2]; cases rest <;> rfl
    · rw [List.append_assoc] at hsuff_eq; exact hsuff_eq
    · intro j hj
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem_cons_zero,
          Nat.add_zero, hd]
        unfold cachePtrExpr cacheConstU8 cacheRawPtrTy cacheU8IntTy Size.fromBytesConst
        cases first <;> rfl
      | succ j' =>
        simp only [List.getElem?_cons_succ, List.getElem_cons_succ]
        have hstep := hget j' (by simpa using hj)
        rw [show curBbId + 1 + j' = curBbId + (j' + 1) by omega] at hstep
        simpa using hstep

private theorem list_nodup_of_getElem_inj {α : Type} (xs : List α)
    (hinj : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), xs[i] = xs[j] → i = j) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, ih fun i j hi hj heq => ?_⟩
    · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      have h0 : (0 : Nat) = k + 1 := hinj 0 (k + 1) (by simp) (by simp [hk]) (by simpa using hget.symm)
      omega
    · have := hinj (i + 1) (j + 1) (by simp [hi]) (by simp [hj]) (by simpa using heq)
      omega

private theorem appendPublishAndUnlock_nodup (flags : List GlobalName) (lockName : GlobalName)
    (flagTmpLoc unitTmpLoc : LocalName) (nextBbId : Nat) (pubStartBb unlockBb : BbName)
    (pubBlks : List (BbName × BasicBlock)) (nextId1 : Nat)
    (hpub : (pubStartBb, pubBlks, nextId1) =
      appendPublishAndUnlock flags lockName flagTmpLoc unitTmpLoc nextBbId unlockBb)
    (hbd : nextBbId + flags.length + 1 < UInt32.size) :
    (pubBlks.map Prod.fst).Nodup := by
  unfold appendPublishAndUnlock Id.run at hpub
  dsimp only [bind, _root_.Pure.pure] at hpub
  have hfor := appendPublishAndUnlock_forIn_spec flags flagTmpLoc unitTmpLoc nextBbId [] true
  rcases hfor with ⟨hr1, hr2, suff, hsuff, hlen, hget⟩
  let unlockBlk : BasicBlock := {
    statements := if flags.isEmpty then [.StorageDead flagTmpLoc, .StorageLive unitTmpLoc] else []
    terminator := .Intrinsic .AtomicStore [cachePtrExpr lockName, cacheConstU8 0]
      (.Local unitTmpLoc) (some unlockBb)
    kind := .Regular }
  let unlockEntry : BbName × BasicBlock := (⟨mkName (nextBbId + flags.length)⟩, unlockBlk)
  have hpub_blks : pubBlks = suff ++ [unlockEntry] := by
    have h2 := (Prod.mk.inj (Prod.mk.inj hpub).2).1
    rw [hsuff, hr1, hr2] at h2
    unfold unlockEntry unlockBlk cachePtrExpr cacheConstU8
    simpa [cacheRawPtrTy, cacheU8IntTy, Size.fromBytesConst] using h2
  rcases hpub_blks with rfl
  have hkey : ∀ (k : Nat) (_hk : k < (suff ++ [unlockEntry]).length),
      (suff ++ [unlockEntry])[k]?.map Prod.fst = some ⟨mkName (nextBbId + k)⟩ := by
    intro k hk
    simp only [List.length_append, List.length_singleton, hlen] at hk
    by_cases hlt : k < flags.length
    · have hg := hget k hlt
      rw [List.getElem?_append_left (by omega), hg]
      simp
    · have hk_eq : k = flags.length := by omega
      subst hk_eq
      rw [List.getElem?_append_right (by omega)]
      simp [hlen, unlockEntry]
  apply list_nodup_of_getElem_inj
  intro i j hi hj heq
  simp only [List.length_map, List.length_append, List.length_singleton, hlen] at hi hj
  simp only [List.getElem_map] at heq
  have hi_len : i < (suff ++ [unlockEntry]).length := by simp [hi, hlen]
  have hj_len : j < (suff ++ [unlockEntry]).length := by simp [hj, hlen]
  have hi_eq : (⟨mkName (nextBbId + i)⟩ : BbName) = ((suff ++ [unlockEntry])[i]'hi_len).1 := by
    have hm := hkey i hi_len
    rw [List.getElem?_eq_getElem hi_len] at hm
    exact (Option.some.inj hm).symm
  have hj_eq : (⟨mkName (nextBbId + j)⟩ : BbName) = ((suff ++ [unlockEntry])[j]'hj_len).1 := by
    have hm := hkey j hj_len
    rw [List.getElem?_eq_getElem hj_len] at hm
    exact (Option.some.inj hm).symm
  rw [← hi_eq, ← hj_eq] at heq
  have hi_bd : nextBbId + i < UInt32.size := by omega
  have hj_bd : nextBbId + j < UInt32.size := by omega
  have hij := mkName_inj hi_bd hj_bd (BbName.mk.inj heq)
  omega

private theorem appendPublishAndUnlock_chainWf (func : Function) (lockName : GlobalName)
    (flagTmpLoc unitTmpLoc : LocalName) (nextBbId : Nat) (pubStartBb : BbName)
    (pubBlks : List (BbName × BasicBlock)) (nextId1 : Nat) (f0 : GlobalName) (rest : List GlobalName)
    (hpub : (pubStartBb, pubBlks, nextId1) =
      appendPublishAndUnlock (f0 :: rest) lockName flagTmpLoc unitTmpLoc nextBbId (cacheBb 5))
    (hblks : ∀ p ∈ pubBlks, func.blocks.get p.1 = some p.2) :
    PromotedCachePublishChainWf func lockName flagTmpLoc unitTmpLoc pubStartBb
      ⟨mkName (nextBbId + (f0 :: rest).length)⟩ (f0 :: rest) := by
  unfold appendPublishAndUnlock Id.run at hpub
  dsimp only [bind, _root_.Pure.pure] at hpub
  have hfor := appendPublishAndUnlock_forIn_spec (f0 :: rest) flagTmpLoc unitTmpLoc nextBbId [] true
  rcases hfor with ⟨hr1, hr2, suff, hsuff, hlen, hget⟩
  have hpub_start : pubStartBb = ⟨mkName nextBbId⟩ := (Prod.mk.inj hpub).1
  let unlockBlk : BasicBlock := {
    statements := []
    terminator := .Intrinsic .AtomicStore [cachePtrExpr lockName, cacheConstU8 0]
      (.Local unitTmpLoc) (some (cacheBb 5))
    kind := .Regular }
  have hpub_blks : pubBlks = suff ++ [(⟨mkName (nextBbId + (f0 :: rest).length)⟩, unlockBlk)] := by
    have h2 := (Prod.mk.inj (Prod.mk.inj hpub).2).1
    rw [hsuff, hr1, hr2] at h2
    unfold unlockBlk cachePtrExpr cacheConstU8
    simpa [cacheRawPtrTy, cacheU8IntTy, Size.fromBytesConst] using h2
  clear hpub hr1 hr2 hsuff
  have hunlock_mem : (⟨mkName (nextBbId + (f0 :: rest).length)⟩, unlockBlk) ∈ pubBlks := by
    rw [hpub_blks]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hunlock_get := hblks (⟨mkName (nextBbId + (f0 :: rest).length)⟩, unlockBlk) hunlock_mem
  dsimp only at hunlock_get
  have htail : ∀ (k : Nat) (hk : 1 ≤ k) (hk_le : k ≤ (f0 :: rest).length) (zs : List GlobalName)
      (hzs : (f0 :: rest).drop k = zs),
      PromotedCachePublishTailWf func unitTmpLoc ⟨mkName (nextBbId + (f0 :: rest).length)⟩
        ⟨mkName (nextBbId + k)⟩ zs := by
    intro k hk hk_le zs hzs
    induction zs generalizing k with
    | nil =>
      have hlen_le : (f0 :: rest).length ≤ k := by
        have := congrArg List.length hzs; simp at this ⊢; omega
      have hk_eq : k = (f0 :: rest).length := by omega
      subst hk_eq; exact .nil _ rfl
    | cons z ztl ihz =>
      by_cases hk_lt : k < (f0 :: rest).length
      · have hz_eq : (f0 :: rest)[k] = z := by
          have := congrArg List.head? hzs
          rw [List.head?_drop, List.getElem?_eq_getElem hk_lt] at this
          exact Option.some.inj this
        have hg := hget k hk_lt
        let stepBlk : BasicBlock := ⟨[], .Intrinsic .AtomicStore [cachePtrExpr z, cacheConstU8 2] (.Local unitTmpLoc)
          (some ⟨mkName (nextBbId + k + 1)⟩), .Regular⟩
        have hg_step : suff[k]? = some (⟨mkName (nextBbId + k)⟩, stepBlk) := by
          rw [hg]
          simp only [decide_eq_false (by omega : k ≠ 0), Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, hz_eq]
          rfl
        have hstep_mem : (⟨mkName (nextBbId + k)⟩, stepBlk) ∈ pubBlks := by
          rw [hpub_blks, List.mem_append]; left; exact List.mem_of_getElem? hg_step
        have hstep_get := hblks (⟨mkName (nextBbId + k)⟩, stepBlk) hstep_mem
        dsimp only [stepBlk] at hstep_get
        refine .cons ⟨mkName (nextBbId + k)⟩ ⟨mkName (nextBbId + (k + 1))⟩ z ztl ?_ ?_
        · rw [show nextBbId + (k + 1) = nextBbId + k + 1 by omega]
          exact hstep_get
        · exact ihz (k + 1) (by omega) (by omega) (by rw [← List.drop_drop, hzs]; rfl)
      · have hnil : (f0 :: rest).drop k = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hk_lt)
        rw [hnil] at hzs; cases hzs
  have h0_blk := hget 0 (by simp)
  simp only [Nat.add_zero, Bool.and_true, List.getElem_cons_zero] at h0_blk
  let firstBlk : BasicBlock := ⟨[.StorageDead flagTmpLoc, .StorageLive unitTmpLoc],
    .Intrinsic .AtomicStore [cachePtrExpr f0, cacheConstU8 2] (.Local unitTmpLoc)
      (some ⟨mkName (nextBbId + 1)⟩), .Regular⟩
  have h0_mem : (pubStartBb, firstBlk) ∈ pubBlks := by
    rw [hpub_start, hpub_blks, List.mem_append]; left
    exact List.mem_of_getElem? h0_blk
  have h0_get := hblks (pubStartBb, firstBlk) h0_mem
  dsimp only [firstBlk] at h0_get
  dsimp only [unlockBlk] at hunlock_get
  dsimp only [PromotedCachePublishChainWf]
  exact ⟨⟨⟨mkName (nextBbId + 1)⟩, h0_get, htail 1 (by omega) (by simp) rest rfl⟩, hunlock_get⟩

private theorem appendStaticInitChain_fst (entries : List StaticInitEntry) (flagTmpLoc : LocalName)
    (nextBbId : Nat) (afterBb : BbName) :
    (appendStaticInitChain entries flagTmpLoc nextBbId afterBb).1 =
      match entries with | [] => afterBb | _ :: _ => ⟨mkName nextBbId⟩ := by
  cases entries with
  | nil => rfl
  | cons _ _ => unfold appendStaticInitChain Id.run; rfl

private theorem foldl_max_ge_ci (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x rest ih => exact Nat.le_trans (Nat.le_max_left a x) (ih (max a x))

private theorem foldl_max_fst_ge_ci {α : Type} (xs : List (Nat × α)) (a : Nat) :
    a ≤ xs.foldl (fun m p => max m p.1) a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x rest ih => exact Nat.le_trans (Nat.le_max_left a x.1) (ih (max a x.1))

private theorem promTermStep_nl_nb_bound {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {env : MonoEnv} {promotedSubs : List (Nat × GlobalName × Ty)} {effInStaticInit : Bool}
    {localTrees : List (Nat × PointeeOnlyTree)} {uwKindOf : Nat → BbKind → BbKind}
    {term : PolyTerminator} {blkKind : BbKind}
    {loc0 loc1 : SpecMap LocalName Ty} {nl0 nl1 nb0 nb1 : Nat}
    {blks0 blks1 : SpecMap BbName BasicBlock} {s0 s1 : MonoState}
    {termStmts : List Statement} {mTerm : Terminator}
    (h : PromTermStep T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
      term blkKind loc0 nl0 nb0 blks0 s0 termStmts mTerm loc1 nl1 nb1 blks1 s1) :
    nl1 ≤ nl0 + 2 ∧ nb1 ≤ nb0 + 2 := by
  cases h with
  | dropCallNoStage _ _ _ _ _ _ _ _ _ hbr =>
    rcases hbr with ⟨_, _, hnb, _⟩ | ⟨_, _, hnb, _⟩ <;> omega
  | dropCallStage _ _ _ _ _ _ _ _ _ _ _ _ hbr =>
    rcases hbr with ⟨_, _, hnb, _⟩ | ⟨_, _, hnb, _⟩ <;> omega
  | _ => omega

private theorem promBlocksWf_nl_nb_bound {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {env : MonoEnv} {promotedSubs : List (Nat × GlobalName × Ty)} {effInStaticInit : Bool}
    {localTrees : List (Nat × PointeeOnlyTree)} {uwKindOf : Nat → BbKind → BbKind}
    {blocks : List (Nat × PolyBasicBlock)}
    {loc0 loc1 : SpecMap LocalName Ty} {nl0 nl1 nb0 nb1 : Nat}
    {blks0 blks1 : SpecMap BbName BasicBlock}
    (h : PromBlocksWf T bundle prog tbl env promotedSubs effInStaticInit localTrees uwKindOf
      blocks loc0 nl0 nb0 blks0 loc1 nl1 nb1 blks1) :
    nl1 ≤ nl0 + 2 * blocks.length ∧ nb1 ≤ nb0 + 2 * blocks.length := by
  induction h with
  | nil => simp
  | cons hinst _ ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hstep, _⟩ := hinst.block_ok
    have hb := promTermStep_nl_nb_bound hstep
    simp only [List.length_cons]
    omega

private theorem promotedFunInst_outer_cases {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    (h : PromotedFunInst T bundle prog tbl pf env fn)
    (hkind : pf.constInitKind = .ConstOrPromoted)
    (hstart : fn.start = ⟨mkName 0⟩)
    (hmax_bid : 1 + pf.blocks.foldl (fun m p => max m p.1) pf.start + 2 * pf.blocks.length < UInt32.size) :
    ∃ (retTy : Ty) (retBufName flagName lockName : GlobalName) (innerFnName : FnName)
      (innerCyclicGids : List Nat) (preEntries postEntries : List StaticInitEntry)
      (preStartBb postStartBb pubStartBb : BbName)
      (preBlks postBlks pubBlks : List (BbName × BasicBlock))
      (nextId1 nextId2 nextId3 : Nat) (extraBlks : List (BbName × BasicBlock)),
      fn.args = [] ∧
      fn.ret = ⟨mkName pf.ret⟩ ∧
      tbl.constInitCache pf.id env = some (retBufName, flagName) ∧
      tbl.staticInitLock = some lockName ∧
      (∀ gid ∈ innerCyclicGids, gid ∈ postEntries.map (·.gid)) ∧
      (9 + 4 * bundle.globals.size + 2 < UInt32.size → nextId3 < UInt32.size) ∧
      (pubStartBb, pubBlks, nextId1) = appendPublishAndUnlock
        ((preEntries ++ postEntries).map (·.flagName) ++ [flagName]) lockName
        ⟨mkName (pf.ret + 1)⟩ ⟨mkName (pf.ret + 2)⟩ 9 ⟨mkName 5⟩ ∧
      (postStartBb, postBlks, nextId2) = appendStaticInitChain
        postEntries ⟨mkName (pf.ret + 1)⟩ nextId1 pubStartBb ∧
      (preStartBb, preBlks, nextId3) = appendStaticInitChain
        preEntries ⟨mkName (pf.ret + 1)⟩ nextId2 ⟨mkName 6⟩ ∧
      nextId3 = 9 + 4 * (preEntries.length + postEntries.length) + 2 ∧
      extraBlks = preBlks ++ postBlks ++ pubBlks ∧
      (∀ p ∈ extraBlks, ∃ id, 9 ≤ id ∧ id < nextId3 ∧ p.1 = ⟨mkName id⟩) ∧
      tbl.fnOfKey ⟨pf.id, env, true, innerCyclicGids, []⟩ = some innerFnName ∧
      fn.locals = (((SpecMap.empty.insert ⟨mkName pf.ret⟩ retTy).2.insert
        ⟨mkName (pf.ret + 1)⟩ (.Int u8IntTy)).2.insert ⟨mkName (pf.ret + 2)⟩ _root_.MiniRust.unitTy).2 ∧
      fn.blocks = (constOuterHeaderBlks pf retTy retBufName flagName lockName innerFnName preStartBb postStartBb ++
        extraBlks).foldl (fun acc p => (acc.insert p.1 p.2).2) SpecMap.empty := by
  cases h with
  | regularPromoted _ _ _ _ _ _ hk => rw [hkind] at hk; cases hk
  | staticInit _ _ _ _ _ _ hk => rw [hkind] at hk; cases hk
  | constOrPromotedInner _ _ _ _ _ _ _ _ _ _ nextLid nextBid
      _ _ _ _ _ _ _ _ hmb hfn_start _ _ _ _ _ _ _ _ _ _ _ _ hbwf =>
    have hb0 : (0 : Nat) < UInt32.size := by decide
    have hnb_hi := (promBlocksWf_nl_nb_bound hbwf).2
    rw [hstart] at hfn_start
    have hcontra := mkName_inj hb0 (by omega) (BbName.mk.inj hfn_start)
    omega
  | constOrPromotedOuter _ _ _ retTy retBufName flagName lockName innerFnName
      innerCyclicGids preEntries postEntries preStartBb postStartBb pubStartBb
      preBlks postBlks pubBlks nextId1 nextId2 nextId3 extraBlks
      _ _ _ _ _ hfn_args hfn_ret _ _ _ _ _ _ hcache _ hlock _ _ _ _ _ _ hcyc _ hnid3_imp
      hpub hpost hpre hnid3 hextra hids hinner hlocs hblks =>
    exact ⟨retTy, retBufName, flagName, lockName, innerFnName, innerCyclicGids,
      preEntries, postEntries, preStartBb, postStartBb, pubStartBb,
      preBlks, postBlks, pubBlks, nextId1, nextId2, nextId3, extraBlks,
      hfn_args, hfn_ret, hcache, hlock, hcyc, hnid3_imp, hpub, hpost, hpre,
      hnid3, hextra, hids, hinner.1, hlocs, hblks⟩

private theorem promotedFunInst_inner_cases {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    (h : PromotedFunInst T bundle prog tbl pf env fn)
    (hkind : pf.constInitKind = .ConstOrPromoted)
    (hstart_ne : fn.start ≠ ⟨mkName 0⟩) :
    ∃ (postLocals : SpecMap LocalName Ty) (baseBlocks : SpecMap BbName BasicBlock)
      (retTy : Ty) (retBufName flagName lockName : GlobalName) (nextLid nextBid : Nat),
      fn.args = [] ∧
      fn.ret = ⟨mkName pf.ret⟩ ∧
      1 + pf.locals.foldl (fun m p => max m p.1) (pf.args.foldl max pf.ret) ≤ nextLid ∧
      1 + pf.blocks.foldl (fun m p => max m p.1) pf.start ≤ nextBid ∧
      nextLid ≤ 1 + pf.locals.foldl (fun m p => max m p.1) (pf.args.foldl max pf.ret) + 2 * pf.blocks.length ∧
      nextBid ≤ 1 + pf.blocks.foldl (fun m p => max m p.1) pf.start + 2 * pf.blocks.length ∧
      fn.start = ⟨mkName nextBid⟩ ∧
      postLocals.get ⟨mkName pf.ret⟩ = some retTy ∧
      fn.locals = ((postLocals.insert ⟨mkName nextLid⟩ (.Int u8IntTy)).2.insert
        ⟨mkName (nextLid + 1)⟩ _root_.MiniRust.unitTy).2 ∧
      tbl.staticInitLock = some lockName ∧
      tbl.constInitCache pf.id env = some (retBufName, flagName) ∧
      (let storeRetBb : BbName := ⟨mkName (nextBid + 3)⟩
       let blocksRewritten := baseBlocks.entries.foldl (fun acc (bn, b) =>
         let b' := match b.terminator with
           | .Return => if b.kind == .Regular then { b with terminator := .Goto storeRetBb } else b
           | _ => b
         (acc.insert bn b').2) SpecMap.empty
       fn.blocks = (constInnerExtraBlks pf retTy retBufName flagName nextLid nextBid).foldl
         (fun acc p => (acc.insert p.1 p.2).2) blocksRewritten) := by
  cases h with
  | regularPromoted _ _ _ _ _ _ hk => rw [hkind] at hk; cases hk
  | staticInit _ _ _ _ _ _ hk => rw [hkind] at hk; cases hk
  | constOrPromotedOuter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfn_start =>
    exact absurd hfn_start hstart_ne
  | constOrPromotedInner _ _ _ _ postLocals baseBlocks retTy retBufName flagName lockName nextLid nextBid
      _ _ _ _ _ hfn_args hfn_ret hnl_lo hnb_lo hfn_start _ _ _ _ hpl_ret _ hlocs _ _ _ _ _ hbwf
      _ hlock _ _ _ hcache _ hblks =>
    obtain ⟨hnl_hi, hnb_hi⟩ := promBlocksWf_nl_nb_bound hbwf
    exact ⟨postLocals, baseBlocks, retTy, retBufName, flagName, lockName, nextLid, nextBid,
      hfn_args, hfn_ret, hnl_lo, hnb_lo, hnl_hi, hnb_hi, hfn_start, hpl_ret, hlocs, hlock, hcache, hblks⟩

/-- Bridge `PromotedFunInst.constOrPromotedOuter` directly to `lfn_spec` via
    `live_fn_spec_promotedCacheOuter`. Unpacks `PromotedFunInst` (`FunInst.asPromoted`) directly
    so no redundant `fn.blocks`/`fn.locals` boilerplate is needed. -/
theorem lfn_spec_promotedFunInst_constOrPromotedOuter (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    (N : Namespace) (caches : List (PromotedCacheEntry GF))
    (entry : PromotedCacheEntry GF) (lockName : GlobalName)
    (hprom : PromotedFunInst T pc.bundle pc.env.prog tbl pf env fn)
    (houter : pf.constInitKind = .ConstOrPromoted)
    (hstart : fn.start = ⟨mkName 0⟩)
    (hmax_bid : 1 + pf.blocks.foldl (fun m p => max m p.1) pf.start + 2 * pf.blocks.length < UInt32.size)
    (hpf_ret_bd : pf.ret + 2 < UInt32.size)
    (hmax_id_bd : 9 + 4 * pc.bundle.globals.size + 2 < UInt32.size)
    (hlock : tbl.staticInitLock = some lockName)
    (hcache : tbl.constInitCache pf.id env = some (entry.retBufName, entry.flagName))
    (hret_ty : fn.locals.get fn.ret = some entry.retTy)
    (hret_wf : entry.retTy.Wf T pc.env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog)
    (hunit_wf : _root_.MiniRust.unitTy.Wf T pc.env.prog) (hLocalsValid : fn.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hdeps : ∀ (innerFnName : FnName) (innerCyclicGids : List Nat)
      (preEntries postEntries : List StaticInitEntry)
      (preStartBb postStartBb pubStartBb : BbName)
      (preBlks postBlks pubBlks : List (BbName × BasicBlock))
      (nextId1 nextId2 nextId3 : Nat) (extraBlks : List (BbName × BasicBlock)),
      (∀ gid ∈ innerCyclicGids, gid ∈ postEntries.map (·.gid)) →
      (pubStartBb, pubBlks, nextId1) = appendPublishAndUnlock
        ((preEntries ++ postEntries).map (·.flagName) ++ [entry.flagName]) lockName
        ⟨mkName (pf.ret + 1)⟩ ⟨mkName (pf.ret + 2)⟩ 9 ⟨mkName 5⟩ →
      (postStartBb, postBlks, nextId2) = appendStaticInitChain
        postEntries ⟨mkName (pf.ret + 1)⟩ nextId1 pubStartBb →
      (preStartBb, preBlks, nextId3) = appendStaticInitChain
        preEntries ⟨mkName (pf.ret + 1)⟩ nextId2 ⟨mkName 6⟩ →
      nextId3 = 9 + 4 * (preEntries.length + postEntries.length) + 2 →
      nextId3 < UInt32.size →
      extraBlks = preBlks ++ postBlks ++ pubBlks →
      (∀ p ∈ extraBlks, ∃ id, 9 ≤ id ∧ id < nextId3 ∧ p.1 = ⟨mkName id⟩) →
      tbl.fnOfKey ⟨pf.id, env, true, innerCyclicGids, []⟩ = some innerFnName →
      fn.blocks = (constOuterHeaderBlks pf entry.retTy entry.retBufName entry.flagName lockName innerFnName
        preStartBb postStartBb ++ extraBlks).foldl (fun acc p => (acc.insert p.1 p.2).2) SpecMap.empty →
      pubStartBb = ⟨mkName 9⟩ →
      staticInitLockInv T N pc.env lockName caches ∗
        cacheCheckDerefProp T pc.env TermPost entry.retTy entry.P ⊢@{IProp GF}
      ∃ (pubEntries otherCaches : List (PromotedCacheEntry GF)),
        ⌜pubEntries.map (·.flagName) = (preEntries ++ postEntries).map (·.flagName) ++ [entry.flagName] ∧
          entry ∈ pubEntries ∧ caches.Perm (pubEntries ++ otherCaches)⌝ ∗
        livePromotedCacheOuterPrePost T pc.env TermPost N fn lockName caches pubEntries otherCaches
          entry ⟨mkName pf.ret⟩ ⟨mkName (pf.ret + 1)⟩ preStartBb pubStartBb) :
    staticInitLockInv T N pc.env lockName caches ∗
      cacheCheckDerefProp T pc.env TermPost entry.retTy entry.P ⊢@{IProp GF}
      lfn_spec pc TermPost fn ⟨fun _ args => iprop(⌜args = []⌝), fun _ rv => entry.P rv⟩ := by
  obtain ⟨retTy, retBufName, flagName, lockName', innerFnName, innerCyclicGids,
      preEntries, postEntries, preStartBb, postStartBb, pubStartBb,
      preBlks, postBlks, pubBlks, nextId1, nextId2, nextId3, extraBlks,
      hfn_args, hfn_ret, hcache', hlock', hcyc, hnid3_imp, hpub_eq, hpost_eq, hpre_eq, hnid3_eq,
      hextra_eq, hextra_ids, hinner_fn, hconst_locs, hconst_blks⟩ :=
    promotedFunInst_outer_cases hprom houter hstart hmax_bid
  have hlock_eq : lockName' = lockName := Option.some.inj (hlock'.symm.trans hlock)
  subst lockName'
  have hcache_eq := Option.some.inj (hcache'.symm.trans hcache)
  obtain rfl : retBufName = entry.retBufName := (Prod.mk.inj hcache_eq).1
  obtain rfl : flagName = entry.flagName := (Prod.mk.inj hcache_eq).2
  have hnextId_bd : nextId3 < UInt32.size := hnid3_imp hmax_id_bd
  let retLocal : LocalName := ⟨mkName pf.ret⟩
  let flagTmpLoc : LocalName := ⟨mkName (pf.ret + 1)⟩
  let unitTmpLoc : LocalName := ⟨mkName (pf.ret + 2)⟩
  have hdist_rf : retLocal ≠ flagTmpLoc := fun h => absurd (mkName_inj (by omega) (by omega) (LocalName.mk.inj h)) (by omega)
  have hdist_ru : retLocal ≠ unitTmpLoc := fun h => absurd (mkName_inj (by omega) (by omega) (LocalName.mk.inj h)) (by omega)
  have hdist_fu : flagTmpLoc ≠ unitTmpLoc := fun h => absurd (mkName_inj (by omega) (by omega) (LocalName.mk.inj h)) (by omega)
  have hret_eq : retTy = entry.retTy := by
    have h1 := hret_ty
    rw [hconst_locs, hfn_ret] at h1
    change (((SpecMap.empty.insert retLocal retTy).2.insert flagTmpLoc (.Int u8IntTy)).2.insert
      unitTmpLoc _root_.MiniRust.unitTy).2.get retLocal = some entry.retTy at h1
    rw [specMap_get_insert_ne _ hdist_ru.symm, specMap_get_insert_ne _ hdist_rf.symm, specMap_get_insert_self] at h1
    exact Option.some.inj h1
  subst hret_eq
  have hloc_ret : fn.locals.get retLocal = some entry.retTy := by
    show fn.locals.get ⟨mkName pf.ret⟩ = some entry.retTy
    rw [← hfn_ret]; exact hret_ty
  have hloc_flag : fn.locals.get flagTmpLoc = some (.Int cacheU8IntTy) := by
    rw [hconst_locs]
    change (((SpecMap.empty.insert retLocal entry.retTy).2.insert flagTmpLoc (.Int u8IntTy)).2.insert
      unitTmpLoc _root_.MiniRust.unitTy).2.get flagTmpLoc = some (.Int cacheU8IntTy)
    rw [specMap_get_insert_ne _ hdist_fu.symm, specMap_get_insert_self]
  have hloc_unit : fn.locals.get unitTmpLoc = some _root_.MiniRust.unitTy := by
    rw [hconst_locs]
    change (((SpecMap.empty.insert retLocal entry.retTy).2.insert flagTmpLoc (.Int u8IntTy)).2.insert
      unitTmpLoc _root_.MiniRust.unitTy).2.get unitTmpLoc = some _root_.MiniRust.unitTy
    rw [specMap_get_insert_self]
  have hb9 : (9 : Nat) < UInt32.size := by decide
  have hdisj_hdr : ∀ p ∈ extraBlks, ∀ i < 9, p.1 ≠ cacheBb i := fun p hp i hi heq => by
    obtain ⟨id, hid9, hid_lt, hp1⟩ := hextra_ids p hp
    rw [hp1] at heq
    have := mkName_inj (by omega) (by omega) (BbName.mk.inj heq)
    omega
  obtain ⟨hbb0, hbb1, hbb2, hbb3, hbb4, hbb5, _, _, _⟩ := by
    have hb := constOuterHeaderBlks_lookup pf entry.retTy entry.retBufName entry.flagName lockName innerFnName
      preStartBb postStartBb extraBlks hdisj_hdr
    rw [← hconst_blks] at hb; exact hb
  have hpub_start_eq : pubStartBb = ⟨mkName 9⟩ := by
    unfold appendPublishAndUnlock Id.run at hpub_eq
    exact (Prod.mk.inj hpub_eq).1
  have hlen_bd : 9 + ((preEntries ++ postEntries).map (·.flagName) ++ [entry.flagName]).length + 1 < UInt32.size := by
    simp only [List.length_append, List.length_map, List.length_singleton]
    omega
  have hpub_nodup : (pubBlks.map Prod.fst).Nodup :=
    appendPublishAndUnlock_nodup _ lockName flagTmpLoc unitTmpLoc 9 pubStartBb ⟨mkName 5⟩ pubBlks nextId1
      hpub_eq hlen_bd
  have hpub_lookup : ∀ p ∈ pubBlks, fn.blocks.get p.1 = some p.2 := by
    intro ⟨k, v⟩ hp
    rw [hconst_blks, hextra_eq]
    rw [show constOuterHeaderBlks pf entry.retTy entry.retBufName entry.flagName lockName innerFnName preStartBb postStartBb ++
        (preBlks ++ postBlks ++ pubBlks) =
      (constOuterHeaderBlks pf entry.retTy entry.retBufName entry.flagName lockName innerFnName preStartBb postStartBb ++
        preBlks ++ postBlks) ++ pubBlks by simp [List.append_assoc]]
    rw [List.foldl_append]
    exact specMap_get_foldl_insert_nodup pubBlks _ hpub_nodup hp
  have hpub_chain : PromotedCachePublishChainWf fn lockName flagTmpLoc unitTmpLoc pubStartBb
      ⟨mkName (9 + ((preEntries ++ postEntries).map (·.flagName) ++ [entry.flagName]).length)⟩
      ((preEntries ++ postEntries).map (·.flagName) ++ [entry.flagName]) := by
    have ⟨f0, fs, hsplit⟩ : ∃ f0 fs,
        (preEntries ++ postEntries).map (·.flagName) ++ [entry.flagName] = f0 :: fs := by
      cases (preEntries ++ postEntries).map (·.flagName) with
      | nil => exact ⟨entry.flagName, [], rfl⟩
      | cons a tl => exact ⟨a, tl ++ [entry.flagName], rfl⟩
    rw [hsplit] at hpub_eq ⊢
    exact appendPublishAndUnlock_chainWf fn lockName flagTmpLoc unitTmpLoc 9 pubStartBb pubBlks nextId1
      f0 fs hpub_eq hpub_lookup
  iintro ⟨#Hinv, #Hderef⟩
  ihave Hdeps_res := hdeps innerFnName innerCyclicGids preEntries postEntries preStartBb postStartBb pubStartBb
    preBlks postBlks pubBlks nextId1 nextId2 nextId3 extraBlks
    hcyc hpub_eq hpost_eq hpre_eq hnid3_eq hnextId_bd hextra_eq hextra_ids hinner_fn hconst_blks hpub_start_eq $$ [Hinv Hderef]
  · iframe Hinv Hderef
  icases Hdeps_res with ⟨%pubEntries, %otherCaches, ⟨%hpub_flags, %hmem_pub, %hperm_caches⟩, Houter⟩
  let unlockBb : BbName := ⟨mkName (9 + ((preEntries ++ postEntries).map (·.flagName) ++ [entry.flagName]).length)⟩
  have hpub_chain' : PromotedCachePublishChainWf fn lockName flagTmpLoc unitTmpLoc pubStartBb unlockBb
      (pubEntries.map (·.flagName)) := by
    rw [hpub_flags]; exact hpub_chain
  have hwf : PromotedCacheOuterWf fn lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb (pubEntries.map (·.flagName)) :=
    ⟨hfn_args, hstart, hfn_ret, hloc_ret, hloc_flag, hloc_unit, hdist_rf, hdist_ru, hdist_fu,
      hbb0, hbb1, hbb2, hbb3, hbb4, hbb5, hpub_chain'⟩
  iapply lfn_spec_of_live_fn_spec
  iapply (live_fn_spec_promotedCacheOuter hwide pc.env TermPost N fn lockName caches pubEntries otherCaches
    entry retLocal flagTmpLoc unitTmpLoc preStartBb pubStartBb unlockBb hwf hmem_pub hperm_caches
    hret_wf hu8_wf hunit_wf hLocalsValid hmax1)
  isplitr; · iexact Hinv
  isplitr; · iexact Hderef
  · iexact Houter

/-- Specialization of `PromotedFunInst.constOrPromotedOuter` when the outer wrapper has no static
    initializer dependencies (`preEntries = []`, `postEntries = []`), observed directly from
    blocks `cacheBb 3` (`0 => cacheBb 6`) and `cacheBb 8` (`some (cacheBb 9)`).
    Bridges `FunInst` via `FunInst.asPromoted` and `live_fn_spec_promotedCacheOuter_noDeps`. -/
theorem lfn_spec_promotedFunInst_constOrPromotedOuter_noDeps (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    (N : Namespace) (caches : List (PromotedCacheEntry GF))
    (entry : PromotedCacheEntry GF) (lockName : GlobalName)
    (innerFnName : FnName) (innerFn : Function)
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = none)
    (houter : pf.constInitKind = .ConstOrPromoted)
    (hstart : fn.start = ⟨mkName 0⟩)
    (hmax_bid : 1 + pf.blocks.foldl (fun m p => max m p.1) pf.start + 2 * pf.blocks.length < UInt32.size)
    (hpf_ret_bd : pf.ret + 2 < UInt32.size)
    (hmax_id_bd : 9 + 4 * pc.bundle.globals.size + 2 < UInt32.size)
    (hlock : tbl.staticInitLock = some lockName)
    (hcache : tbl.constInitCache pf.id env = some (entry.retBufName, entry.flagName))
    (hret_ty : fn.locals.get fn.ret = some entry.retTy)
    (hbb3_noPre : fn.blocks.get (cacheBb 3) = some ⟨[],
      .Switch (.Load (.Local ⟨mkName (pf.ret + 1)⟩)) (SpecMap.empty.insert 0 (cacheBb 6)).2 (cacheBb 2),
      .Regular⟩)
    (hbb8_noPost : fn.blocks.get (cacheBb 8) = some ⟨[],
      .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) fn.calling_convention []
        (.Local fn.ret) (some (cacheBb 9)) none, .Regular⟩)
    (hmem : entry ∈ caches)
    (hret_wf : entry.retTy.Wf T pc.env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog)
    (hunit_wf : _root_.MiniRust.unitTy.Wf T pc.env.prog) (hLocalsValid : fn.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit))
    (hInnerPtr : pc.env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (pc.env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn pc.env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : fn.calling_convention = innerFn.calling_convention)
    (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy)
    (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true)
    (hInnerArgs : innerFn.args = []) :
    staticInitLockInv T N pc.env lockName caches ∗
      cacheCheckDerefProp T pc.env TermPost entry.retTy entry.P ∗
      lfn_spec pc TermPost innerFn
        ⟨fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env entry 0),
         fun _ ret_val => iprop(entry.P ret_val ∗
           ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env entry fPub)⟩ ⊢@{IProp GF}
      lfn_spec pc TermPost fn ⟨fun _ args => iprop(⌜args = []⌝), fun _ rv => entry.P rv⟩ := by
  have hprom : PromotedFunInst T pc.bundle pc.env.prog tbl pf env fn :=
    FunInst.asPromoted hinst hsop (Or.inr (by rw [houter]; intro h; cases h))
  obtain ⟨retTy, retBufName, flagName, lockName', innerFnName', _innerCyclicGids,
      preEntries, postEntries, preStartBb, postStartBb, pubStartBb,
      preBlks, postBlks, pubBlks, nextId1, nextId2, nextId3, extraBlks,
      hfn_args, hfn_ret, hcache', hlock', _, hnid3_imp, hpub_eq, hpost_eq, hpre_eq, hnid3_eq, hextra_eq, hextra_ids,
      _, hconst_locs, hconst_blks⟩ :=
    promotedFunInst_outer_cases hprom houter hstart hmax_bid
  have hlock_eq : lockName' = lockName := Option.some.inj (hlock'.symm.trans hlock)
  subst lockName'
  have hcache_eq := Option.some.inj (hcache'.symm.trans hcache)
  obtain rfl : retBufName = entry.retBufName := (Prod.mk.inj hcache_eq).1
  obtain rfl : flagName = entry.flagName := (Prod.mk.inj hcache_eq).2
  have hnextId_bd : nextId3 < UInt32.size := hnid3_imp hmax_id_bd
  let retLocal : LocalName := ⟨mkName pf.ret⟩
  let flagTmpLoc : LocalName := ⟨mkName (pf.ret + 1)⟩
  let unitTmpLoc : LocalName := ⟨mkName (pf.ret + 2)⟩
  have hdist_rf : retLocal ≠ flagTmpLoc := fun h => absurd (mkName_inj (by omega) (by omega) (LocalName.mk.inj h)) (by omega)
  have hdist_ru : retLocal ≠ unitTmpLoc := fun h => absurd (mkName_inj (by omega) (by omega) (LocalName.mk.inj h)) (by omega)
  have hdist_fu : flagTmpLoc ≠ unitTmpLoc := fun h => absurd (mkName_inj (by omega) (by omega) (LocalName.mk.inj h)) (by omega)
  have hret_eq : retTy = entry.retTy := by
    have h1 := hret_ty
    rw [hconst_locs, hfn_ret] at h1
    change (((SpecMap.empty.insert retLocal retTy).2.insert flagTmpLoc (.Int u8IntTy)).2.insert
      unitTmpLoc _root_.MiniRust.unitTy).2.get retLocal = some entry.retTy at h1
    rw [specMap_get_insert_ne _ hdist_ru.symm, specMap_get_insert_ne _ hdist_rf.symm, specMap_get_insert_self] at h1
    exact Option.some.inj h1
  subst hret_eq
  have hloc_ret : fn.locals.get retLocal = some entry.retTy := by
    show fn.locals.get ⟨mkName pf.ret⟩ = some entry.retTy
    rw [← hfn_ret]; exact hret_ty
  have hloc_flag : fn.locals.get flagTmpLoc = some (.Int cacheU8IntTy) := by
    rw [hconst_locs]
    change (((SpecMap.empty.insert retLocal entry.retTy).2.insert flagTmpLoc (.Int u8IntTy)).2.insert
      unitTmpLoc _root_.MiniRust.unitTy).2.get flagTmpLoc = some (.Int cacheU8IntTy)
    rw [specMap_get_insert_ne _ hdist_fu.symm, specMap_get_insert_self]
  have hloc_unit : fn.locals.get unitTmpLoc = some _root_.MiniRust.unitTy := by
    rw [hconst_locs]
    change (((SpecMap.empty.insert retLocal entry.retTy).2.insert flagTmpLoc (.Int u8IntTy)).2.insert
      unitTmpLoc _root_.MiniRust.unitTy).2.get unitTmpLoc = some _root_.MiniRust.unitTy
    rw [specMap_get_insert_self]
  have hb9 : (9 : Nat) < UInt32.size := by decide
  have hdisj_hdr : ∀ p ∈ extraBlks, ∀ i < 9, p.1 ≠ cacheBb i := fun p hp i hi heq => by
    obtain ⟨id, hid9, hid_lt, hp1⟩ := hextra_ids p hp
    rw [hp1] at heq
    have := mkName_inj (by omega) (by omega) (BbName.mk.inj heq)
    omega
  obtain ⟨hbb0, hbb1, hbb2, hbb3, hbb4, hbb5, hbb6, hbb7, hbb8⟩ := by
    have hb := constOuterHeaderBlks_lookup pf entry.retTy entry.retBufName entry.flagName lockName innerFnName'
      preStartBb postStartBb extraBlks hdisj_hdr
    rw [← hconst_blks] at hb; exact hb
  have hpub_start_eq : pubStartBb = ⟨mkName 9⟩ := by
    unfold appendPublishAndUnlock Id.run at hpub_eq
    exact (Prod.mk.inj hpub_eq).1
  have hpre_bb_eq : preStartBb = cacheBb 6 := by
    rw [hbb3] at hbb3_noPre
    have hsw := (Terminator.Switch.inj (congrArg BasicBlock.terminator (Option.some.inj hbb3_noPre))).2.1
    have hget0 := congrArg (fun m : SpecMap Int BbName => m.get 0) hsw
    simp only [specMap_get_insert_self] at hget0
    exact Option.some.inj hget0
  have hpost_bb_eq : postStartBb = cacheBb 9 ∧ innerFnName' = innerFnName := by
    rw [hbb8] at hbb8_noPost
    have hcall := Terminator.Call.inj (congrArg BasicBlock.terminator (Option.some.inj hbb8_noPost))
    have hfn_name : innerFnName' = innerFnName := by
      have hc := (ValueExpr.Constant.inj hcall.1).1
      exact Constant.FnPointer.inj hc
    have hnext_bb : some postStartBb = some (cacheBb 9) := hcall.2.2.2.2.1
    exact ⟨Option.some.inj hnext_bb, hfn_name⟩
  obtain ⟨hpost_bb_eq', hfn_name_eq⟩ := hpost_bb_eq
  subst innerFnName'
  have hfor_len := (appendPublishAndUnlock_forIn_spec ((preEntries ++ postEntries).map (·.flagName) ++ [entry.flagName])
    flagTmpLoc unitTmpLoc 9 [] true).1
  have hnid1_val : nextId1 = 9 + ((preEntries ++ postEntries).map (·.flagName) ++ [entry.flagName]).length + 1 := by
    unfold appendPublishAndUnlock Id.run at hpub_eq
    dsimp only [bind, _root_.Pure.pure] at hpub_eq
    have h3 := (Prod.mk.inj (Prod.mk.inj hpub_eq).2).2
    rw [hfor_len] at h3
    exact h3
  have hnid1_lt : nextId1 < UInt32.size := by
    simp only [List.length_append, List.length_map, List.length_singleton] at hnid1_val
    omega
  have hpost_empty : postEntries = [] := by
    cases hpe : postEntries with
    | nil => rfl
    | cons e es =>
      have hfst : postStartBb = ⟨mkName nextId1⟩ := by
        have h := congrArg Prod.fst hpost_eq
        dsimp only at h
        rw [h, hpe, appendStaticInitChain_fst]
      rw [hpost_bb_eq'] at hfst
      have hinj := mkName_inj hb9 hnid1_lt (BbName.mk.inj hfst)
      omega
  subst hpost_empty
  have hnid2_eq : nextId2 = nextId1 := by
    have h := congrArg (fun x => x.2.2) hpost_eq
    unfold appendStaticInitChain at h
    exact h
  have hpre_empty : preEntries = [] := by
    cases hpe : preEntries with
    | nil => rfl
    | cons e es =>
      have hfst : preStartBb = ⟨mkName nextId2⟩ := by
        have h := congrArg Prod.fst hpre_eq
        dsimp only at h
        rw [h, hpe, appendStaticInitChain_fst]
      rw [hpre_bb_eq] at hfst
      have hinj := mkName_inj (by decide : (6 : Nat) < UInt32.size) (by omega) (BbName.mk.inj hfst)
      omega
  subst hpre_empty
  have hlen_bd : 9 + ([entry.flagName]).length + 1 < UInt32.size := by simp; omega
  have hpub_nodup : (pubBlks.map Prod.fst).Nodup :=
    appendPublishAndUnlock_nodup [entry.flagName] lockName flagTmpLoc unitTmpLoc 9 pubStartBb ⟨mkName 5⟩
      pubBlks nextId1 (by simpa using hpub_eq) hlen_bd
  have hpub_lookup : ∀ p ∈ pubBlks, fn.blocks.get p.1 = some p.2 := by
    intro ⟨k, v⟩ hp
    rw [hconst_blks, hextra_eq]
    rw [show constOuterHeaderBlks pf entry.retTy entry.retBufName entry.flagName lockName innerFnName preStartBb postStartBb ++
        (preBlks ++ postBlks ++ pubBlks) =
      (constOuterHeaderBlks pf entry.retTy entry.retBufName entry.flagName lockName innerFnName preStartBb postStartBb ++
        preBlks ++ postBlks) ++ pubBlks by simp [List.append_assoc]]
    rw [List.foldl_append]
    exact specMap_get_foldl_insert_nodup pubBlks _ hpub_nodup hp
  have hpub_chain : PromotedCachePublishChainWf fn lockName flagTmpLoc unitTmpLoc pubStartBb
      ⟨mkName (9 + ([entry.flagName]).length)⟩ [entry.flagName] :=
    appendPublishAndUnlock_chainWf fn lockName flagTmpLoc unitTmpLoc 9 pubStartBb pubBlks nextId1
      entry.flagName [] (by exact hpub_eq) hpub_lookup
  let unlockBb : BbName := ⟨mkName (9 + ([entry.flagName]).length)⟩
  have hbb3' : fn.blocks.get (cacheBb 3) = some ⟨[],
      .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 6)).2 (cacheBb 2), .Regular⟩ :=
    hpre_bb_eq ▸ hbb3
  have hbb7' : fn.blocks.get (cacheBb 7) = some ⟨[],
      .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩ :=
    hbb7
  have hbb8' : fn.blocks.get (cacheBb 8) = some ⟨[],
      .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) fn.calling_convention []
        (.Local retLocal) (some postStartBb) none, .Regular⟩ := by
    have hb8_call := congrArg BasicBlock.terminator (Option.some.inj (hbb8_noPost.symm.trans hbb8))
    have hcc : pf.callingConvention = fn.calling_convention := (Terminator.Call.inj hb8_call).2.1.symm
    rw [← hcc]; exact hbb8
  have hwf : PromotedCacheOuterWf fn lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName] :=
    ⟨hfn_args, hstart, hfn_ret, hloc_ret, hloc_flag, hloc_unit, hdist_rf, hdist_ru, hdist_fu,
      hbb0, hbb1, hbb2, hbb3', hbb4, hbb5, (hpub_start_eq.trans hpost_bb_eq'.symm) ▸ hpub_chain⟩
  iintro ⟨#Hinv, #Hderef, #Hinner⟩
  ieval (unfold lfn_spec lfn_wp)
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  have Hinner_live :
      lfn_spec pc TermPost innerFn
        ⟨fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env entry 0),
         fun _ ret_val => iprop(entry.P ret_val ∗
           ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env entry fPub)⟩ ⊢@{IProp GF}
      live_fn_spec pc.env TermPost innerFn
        (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env entry 0 ∗ NaPool γt F))
        (fun ret_val => iprop(entry.P ret_val ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env entry fPub) ∗ NaPool γt F)) := by
    iintro #Hs
    ihave #Hlv := lfn_spec_to_live_fn_spec pc TermPost innerFn _ γt F $$ Hs
    unfold live_fn_spec live_fn_wp; imodintro
    iintro %tid' %callers' %caller_fr' %nb' %ub' %crp' %st' %up'
      %cfr' %rp' %ap' %args' %crty' %hp' ⟨%ha', Htok', Hp'⟩ Hret' Hargs' Hdst' Hcont'
    iapply Hlv $$ %tid' %callers' %caller_fr' %nb' %ub' %crp' %st' %up'
      %cfr' %rp' %ap' %args' %crty' [] [Htok' Hp'] Hret' Hargs' Hdst'
    · ipureintro; exact hp'
    · dsimp only
      isplitl [Htok']
      · isplitr
        · ipureintro; exact ha'
        · iexact Htok'
      · iexact Hp'
    · iintro %rv %cth %hjmp ⟨⟨HP, Htok⟩, Hp''⟩ Hpts
      iapply Hcont' $$ [] [HP Htok Hp''] Hpts
      · ipureintro; exact hjmp
      · isplitl [HP]
        · iexact HP
        · isplitl [Htok]
          · iexact Htok
          · iexact Hp''
  ihave #Houter_live := live_fn_spec_promotedCacheOuter_noDeps_extra hwide pc.env TermPost N fn lockName caches entry
    innerFnName innerFn retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf hmem hbb6 hbb7' hbb8' hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs (NaPool γt F) $$
    [Hinv Hderef]
  · isplitr; · iexact Hinv
    isplitr; · iexact Hderef
    iapply Hinner_live; iexact Hinner
  ieval (unfold live_fn_spec) at Houter_live
  iapply Houter_live $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up

/-- Bridge `PromotedFunInst.constOrPromotedInner` (via `FunInst.asPromoted`) directly to `lfn_spec`
    via `live_fn_spec_promotedCacheInner`. -/
theorem lfn_spec_promotedFunInst_constOrPromotedInner (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    (N : Namespace) (caches : List (PromotedCacheEntry GF))
    (entry : PromotedCacheEntry GF) (lockName : GlobalName)
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = none)
    (houter : pf.constInitKind = .ConstOrPromoted)
    (hstart_ne : fn.start ≠ ⟨mkName 0⟩)
    (hmax_lid : 1 + pf.locals.foldl (fun m p => max m p.1) (pf.args.foldl max pf.ret) + 2 * pf.blocks.length + 1 < UInt32.size)
    (hmax_bid : 1 + pf.blocks.foldl (fun m p => max m p.1) pf.start + 2 * pf.blocks.length + 5 < UInt32.size)
    (hlock : tbl.staticInitLock = some lockName)
    (hcache : tbl.constInitCache pf.id env = some (entry.retBufName, entry.flagName))
    (hret_ty : fn.locals.get fn.ret = some entry.retTy)
    (hmem : entry ∈ caches)
    (hret_wf : entry.retTy.Wf T pc.env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog)
    (hunit_wf : _root_.MiniRust.unitTy.Wf T pc.env.prog) (hLocalsValid : fn.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (Extra : IProp GF := emp) :
    staticInitLockInv T N pc.env lockName caches ∗
      cacheCheckDerefProp T pc.env TermPost entry.retTy entry.P ∗
      livePromotedCacheInnerBody T pc.env TermPost N fn lockName caches entry ⟨mkName pf.ret⟩
        ⟨mkName pf.start⟩ ⟨mkName (fn.start.raw.raw.toNat + 3)⟩ Extra ⊢@{IProp GF}
      lfn_spec pc TermPost fn
        ⟨fun _ args => iprop(⌜args = []⌝ ∗
          (∃ fIn : Int, ⌜fIn = 0 ∨ fIn = 1 ∨ fIn = 2⌝ ∗
            cacheEntryLockTok T pc.env entry fIn) ∗ Extra),
         fun _ ret_val => iprop(entry.P ret_val ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗
            cacheEntryLockTok T pc.env entry fPub) ∗ Extra)⟩ := by
  have hprom : PromotedFunInst T pc.bundle pc.env.prog tbl pf env fn :=
    FunInst.asPromoted hinst hsop (Or.inr (by rw [houter]; intro h; cases h))
  obtain ⟨postLocals, _baseBlocks, retTy, retBufName, flagName, lockName', nextLid, nextBid,
      hfn_args, hfn_ret, hnl_lo, _hnb_lo, hnl_hi, hnb_hi, hfn_start, hpl_ret, hlocs, hlock', hcache', hblks⟩ :=
    promotedFunInst_inner_cases hprom houter hstart_ne
  have hnl_bd : nextLid + 1 < UInt32.size := by omega
  have hnb_bd : nextBid + 5 < UInt32.size := by omega
  have hret_lt_nl : pf.ret < nextLid := by
    have h1 := foldl_max_ge_ci pf.args pf.ret
    have h2 := foldl_max_fst_ge_ci pf.locals (pf.args.foldl max pf.ret)
    omega
  have hstart_nat : fn.start.raw.raw.toNat = nextBid := by
    have hsz : (2 ^ 32 : Nat) = UInt32.size := rfl
    rw [hfn_start]; exact Nat.mod_eq_of_lt (by omega)
  have hlock_eq : lockName' = lockName := Option.some.inj (hlock'.symm.trans hlock)
  subst lockName'
  have hcache_eq := Option.some.inj (hcache'.symm.trans hcache)
  obtain rfl : retBufName = entry.retBufName := (Prod.mk.inj hcache_eq).1
  obtain rfl : flagName = entry.flagName := (Prod.mk.inj hcache_eq).2
  have hret_eq : retTy = entry.retTy := by
    have h1 := hret_ty
    rw [hlocs, hfn_ret] at h1
    change ((postLocals.insert ⟨mkName nextLid⟩ (.Int u8IntTy)).2.insert ⟨mkName (nextLid + 1)⟩
      _root_.MiniRust.unitTy).2.get ⟨mkName pf.ret⟩ = some entry.retTy at h1
    have hrf : (⟨mkName pf.ret⟩ : LocalName) ≠ ⟨mkName nextLid⟩ := fun h =>
      absurd (mkName_inj (by omega) (by omega) (LocalName.mk.inj h)) (by omega)
    have hru : (⟨mkName pf.ret⟩ : LocalName) ≠ ⟨mkName (nextLid + 1)⟩ := fun h =>
      absurd (mkName_inj (by omega) (by omega) (LocalName.mk.inj h)) (by omega)
    rw [specMap_get_insert_ne _ hru.symm, specMap_get_insert_ne _ hrf.symm] at h1
    exact Option.some.inj (hpl_ret.symm.trans h1)
  subst hret_eq
  let retLocal : LocalName := ⟨mkName pf.ret⟩
  let flagTmpLoc : LocalName := ⟨mkName nextLid⟩
  let unitTmpLoc : LocalName := ⟨mkName (nextLid + 1)⟩
  have hdist_rf : retLocal ≠ flagTmpLoc := fun h => absurd (mkName_inj (by omega) (by omega) (LocalName.mk.inj h)) (by omega)
  have hdist_ru : retLocal ≠ unitTmpLoc := fun h => absurd (mkName_inj (by omega) (by omega) (LocalName.mk.inj h)) (by omega)
  have hdist_fu : flagTmpLoc ≠ unitTmpLoc := fun h => absurd (mkName_inj (by omega) (by omega) (LocalName.mk.inj h)) (by omega)
  have hloc_ret : fn.locals.get retLocal = some entry.retTy := by
    show fn.locals.get ⟨mkName pf.ret⟩ = some entry.retTy
    rw [← hfn_ret]; exact hret_ty
  have hloc_flag : fn.locals.get flagTmpLoc = some (.Int cacheU8IntTy) := by
    rw [hlocs]
    change ((postLocals.insert flagTmpLoc (.Int u8IntTy)).2.insert unitTmpLoc _root_.MiniRust.unitTy).2.get flagTmpLoc =
      some (.Int cacheU8IntTy)
    rw [specMap_get_insert_ne _ hdist_fu.symm, specMap_get_insert_self]
  have hloc_unit : fn.locals.get unitTmpLoc = some _root_.MiniRust.unitTy := by
    rw [hlocs]
    change ((postLocals.insert flagTmpLoc (.Int u8IntTy)).2.insert unitTmpLoc _root_.MiniRust.unitTy).2.get unitTmpLoc =
      some _root_.MiniRust.unitTy
    rw [specMap_get_insert_self]
  let entryBb : BbName := ⟨mkName nextBid⟩
  let checkBb : BbName := ⟨mkName (nextBid + 1)⟩
  let goBb : BbName := ⟨mkName (nextBid + 2)⟩
  let storeRetBb : BbName := ⟨mkName (nextBid + 3)⟩
  let doneRetBb : BbName := ⟨mkName (nextBid + 4)⟩
  let cachedBb : BbName := ⟨mkName (nextBid + 5)⟩
  have hnd : ((constInnerExtraBlks pf entry.retTy entry.retBufName entry.flagName nextLid nextBid).map
      Prod.fst).Nodup := by
    unfold constInnerExtraBlks
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, _root_.or_false,
      List.nodup_nil, not_false_eq_true, _root_.and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      intro hmem
      repeat (first
        | (rcases hmem with h | hmem; · exact absurd (mkName_inj (by omega) (by omega) (BbName.mk.inj h)) (by omega))
        | exact absurd (mkName_inj (by omega) (by omega) (BbName.mk.inj hmem)) (by omega))
  have hbb_entry : fn.blocks.get entryBb = some ⟨[.StorageLive flagTmpLoc],
      .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some checkBb), .Regular⟩ := by
    dsimp only at hblks; rw [hblks]
    exact specMap_get_foldl_insert_nodup _ _ hnd (by unfold constInnerExtraBlks; exact .head _)
  have hbb_check : fn.blocks.get checkBb = some ⟨[],
      .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 goBb).2 cachedBb, .Regular⟩ := by
    dsimp only at hblks; rw [hblks]
    exact specMap_get_foldl_insert_nodup _ _ hnd (by unfold constInnerExtraBlks; exact .tail _ (.head _))
  have hbb_go : fn.blocks.get goBb = some ⟨[.StorageDead flagTmpLoc], .Goto ⟨mkName pf.start⟩, .Regular⟩ := by
    dsimp only at hblks; rw [hblks]
    exact specMap_get_foldl_insert_nodup _ _ hnd (by unfold constInnerExtraBlks; exact .tail _ (.tail _ (.head _)))
  have hbb_store : fn.blocks.get storeRetBb = some ⟨
      [.Assign (.Deref (cachePtrExpr entry.retBufName) entry.retTy) (.Load (.Local retLocal)), .StorageLive unitTmpLoc],
      .Intrinsic .AtomicStore [cachePtrExpr entry.flagName, cacheConstU8 1] (.Local unitTmpLoc) (some doneRetBb),
      .Regular⟩ := by
    dsimp only at hblks; rw [hblks]
    exact specMap_get_foldl_insert_nodup _ _ hnd (by unfold constInnerExtraBlks; exact .tail _ (.tail _ (.tail _ (.head _))))
  have hbb_done : fn.blocks.get doneRetBb = some ⟨[.StorageDead unitTmpLoc], .Return, .Regular⟩ := by
    dsimp only at hblks; rw [hblks]
    exact specMap_get_foldl_insert_nodup _ _ hnd (by unfold constInnerExtraBlks; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have hbb_cached : fn.blocks.get cachedBb = some ⟨
      [.StorageDead flagTmpLoc, .Assign (.Local retLocal) (.Load (.Deref (cachePtrExpr entry.retBufName) entry.retTy))],
      .Return, .Regular⟩ := by
    dsimp only at hblks; rw [hblks]
    exact specMap_get_foldl_insert_nodup _ _ hnd (by unfold constInnerExtraBlks; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have hwf : PromotedCacheInnerWf fn entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb ⟨mkName pf.start⟩ :=
    ⟨hfn_args, hfn_start, hfn_ret, hloc_ret, hloc_flag, hloc_unit, hdist_rf, hdist_ru, hdist_fu,
      hbb_entry, hbb_check, hbb_go, hbb_store, hbb_done, hbb_cached⟩
  rw [hstart_nat]
  iintro Hpre
  iapply lfn_spec_of_live_fn_spec
  iapply (live_fn_spec_promotedCacheInner hwide pc.env TermPost N fn lockName caches entry
    retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb ⟨mkName pf.start⟩
    hwf hmem hret_wf hu8_wf hunit_wf hLocalsValid hmax1 Extra)
  iexact Hpre

/-- Fresh (`fIn = 0`), `emp`-eliminated specialization of `lfn_spec_promotedFunInst_constOrPromotedInner`,
    matching the exact inner `lfn_spec` shape expected by
    `lfn_spec_promotedFunInst_constOrPromotedOuter_noDeps`. -/
theorem lfn_spec_promotedFunInst_constOrPromotedInner_fresh_noExtra (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    (N : Namespace) (caches : List (PromotedCacheEntry GF))
    (entry : PromotedCacheEntry GF) (lockName : GlobalName)
    (hinst : FunInst T pc.bundle pc.env.prog tbl pf env fn)
    (hsop : pf.specialOp? = none)
    (houter : pf.constInitKind = .ConstOrPromoted)
    (hstart_ne : fn.start ≠ ⟨mkName 0⟩)
    (hmax_lid : 1 + pf.locals.foldl (fun m p => max m p.1) (pf.args.foldl max pf.ret) + 2 * pf.blocks.length + 1 < UInt32.size)
    (hmax_bid : 1 + pf.blocks.foldl (fun m p => max m p.1) pf.start + 2 * pf.blocks.length + 5 < UInt32.size)
    (hlock : tbl.staticInitLock = some lockName)
    (hcache : tbl.constInitCache pf.id env = some (entry.retBufName, entry.flagName))
    (hret_ty : fn.locals.get fn.ret = some entry.retTy)
    (hmem : entry ∈ caches)
    (hret_wf : entry.retTy.Wf T pc.env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog)
    (hunit_wf : _root_.MiniRust.unitTy.Wf T pc.env.prog) (hLocalsValid : fn.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    staticInitLockInv T N pc.env lockName caches ∗
      cacheCheckDerefProp T pc.env TermPost entry.retTy entry.P ∗
      livePromotedCacheInnerBody T pc.env TermPost N fn lockName caches entry ⟨mkName pf.ret⟩
        ⟨mkName pf.start⟩ ⟨mkName (fn.start.raw.raw.toNat + 3)⟩ emp ⊢@{IProp GF}
      lfn_spec pc TermPost fn
        ⟨fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env entry 0),
         fun _ ret_val => iprop(entry.P ret_val ∗
           ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env entry fPub)⟩ := by
  iintro Hpre
  ihave #Hinner := lfn_spec_promotedFunInst_constOrPromotedInner hwide pc TermPost N caches entry lockName
    hinst hsop houter hstart_ne hmax_lid hmax_bid hlock hcache hret_ty hmem
    hret_wf hu8_wf hunit_wf hLocalsValid hmax1 emp $$ Hpre
  iapply (lfn_spec_mono pc TermPost fn _ _ ?_ ?_) $$ Hinner
  · intro _γt args; iintro ⟨%ha, Htok⟩
    isplitr; · ipureintro; exact ha
    isplitl [Htok]
    · iexists 0
      isplitr
      · ipureintro; exact Or.inl rfl
      · iexact Htok
    · itrivial
  · intro _γt rv; iintro ⟨HP, Htok, _⟩
    isplitl [HP]; · iexact HP
    iexact Htok

end PromotedCacheLifting

/-! ## Section 4: Extended Intrinsics (`LivePlaceExtWP` + `StmtWP` → `LCfgWP` & `TermInst`) -/

section ExtendedIntrinsicsLCfgWP

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- `LCfgWP` rule for `IntrinsicOp.Allocate`, producing `stackSlotTok T id .Heap addr size align ∗
    live_place_pts_uninit` for a sized type `ty` and storing the allocated pointer in `ret_place`. -/
theorem lcfg_intrinsic_allocate_uninit (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Allocate arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty =>
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(∃ sizeBytes alignBytes szTy alTy size align ty th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ty.layout? T = some (.Sized size align) ∧
                Target.validSize T size = true ∧
                self.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              live_place_pts_uninit T pc.env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (∀ id addr,
                ⌜addr > 0 ∧ align.isAligned addr = true ∧
                  SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
                  SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true⌝ -∗
                stackSlotTok T id .Heap addr size align -∗
                live_place_pts_uninit T pc.env ⟨⟨⟨addr, some (id, ())⟩, none⟩, true⟩ (.own 1) ty -∗
                live_place_pts T pc.env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := some (id, ()) } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  unfold LCfgWP
  iintro HP Hframe Hpool
  iapply (cfg_region_wp_allocate_live_place_uninit hwide pc.env TermPost tid _ callers fr up blk
    arguments ret_expr nb hwf_ptr hblk heq hterm (iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ P)))
  · iintro ⟨Hf, Hp, HP'⟩
    ihave Hstep := hstep $$ HP'
    ihave H1 := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hstep Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, Hargs⟩
    subst th1
    unfold LValTypedListWP
    ihave H2 := Hargs $$ Hf1 Hp1
    iapply wpi_wand $$ H2
    iintro %res2 ⟨%hth2, Hf2, Hp2, %sizeBytes, %alignBytes, %szTy, %alTy, %size, %align, %ty, %th4,
      %hpure, Huninit, Hcont⟩
    rcases res2 with ⟨evalArgs, th2⟩
    dsimp only at hth2; subst th2
    iexists sizeBytes, alignBytes, szTy, alTy, size, align, ty, th4
    isplitr; · ipureintro; exact hpure
    isplitl [Huninit]; · iexact Huninit
    iintro %id %addr %hb Htok Hheap Hpts
    ihave Hcfg := Hcont $$ %id %addr [] Htok Hheap Hpts
    · ipureintro; exact hb
    ieval (unfold LCfgWP) at Hcfg
    iapply Hcfg $$ Hf2 Hp2
  · inext; iframe Hframe Hpool HP

/-- DST `LCfgWP` rule for `IntrinsicOp.Allocate`, producing `stackSlotTok T id .Heap addr size align ∗
    live_dst_place_pts_uninit` for any (possibly unsized) `ty`. -/
theorem lcfg_intrinsic_allocate_dst_uninit (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Allocate arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty =>
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(∃ sizeBytes alignBytes szTy alTy size align ty lay meta? th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ty.layout? T = some lay ∧
                pc.env.computeSize lay meta? = .ret size ∧
                pc.env.computeAlign lay meta? = .ret align ∧
                Target.validSize T size = true ∧
                self.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              live_place_pts_uninit T pc.env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (∀ id addr,
                ⌜addr > 0 ∧ align.isAligned addr = true ∧
                  SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
                  SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true⌝ -∗
                stackSlotTok T id .Heap addr size align -∗
                live_dst_place_pts_uninit T pc.env ⟨⟨⟨addr, some (id, ())⟩, meta?⟩, true⟩ (.own 1) ty -∗
                live_place_pts T pc.env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := some (id, ()) } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP
  iintro HP Hframe Hpool
  iapply (cfg_region_wp_allocate_live_dst_uninit hwide pc.env TermPost tid _ callers fr up blk
    arguments ret_expr nb hwf_ptr hblk heq hterm (iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ P)))
  · iintro ⟨Hf, Hp, HP'⟩
    ihave Hstep := hstep $$ HP'
    ihave H1 := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hstep Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, Hargs⟩
    subst th1
    unfold LValTypedListWP
    ihave H2 := Hargs $$ Hf1 Hp1
    iapply wpi_wand $$ H2
    iintro %res2 ⟨%hth2, Hf2, Hp2, %sizeBytes, %alignBytes, %szTy, %alTy, %size, %align, %ty, %lay, %meta?, %th4,
      %hpure, Huninit, Hcont⟩
    rcases res2 with ⟨evalArgs, th2⟩
    dsimp only at hth2; subst th2
    iexists sizeBytes, alignBytes, szTy, alTy, size, align, ty, lay, meta?, th4
    isplitr; · ipureintro; exact hpure
    isplitl [Huninit]; · iexact Huninit
    iintro %id %addr %hb Htok Hheap Hpts
    ihave Hcfg := Hcont $$ %id %addr [] Htok Hheap Hpts
    · ipureintro; exact hb
    ieval (unfold LCfgWP) at Hcfg
    iapply Hcfg $$ Hf2 Hp2
  · inext; iframe Hframe Hpool HP

/-- Typed `LCfgWP` rule for `IntrinsicOp.Deallocate` consuming
    `stackSlotTok T id .Heap ptr.addr size align ∗ live_place_pts_uninit`. -/
theorem lcfg_intrinsic_deallocate_uninit (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_unit : _root_.MiniRust.unitTy.Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Deallocate arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty =>
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)),
              ∃ sizeBytes alignBytes ptrTy szTy alTy size align id ty th4,
              ⌜ret_ty = _root_.MiniRust.unitTy ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ptr.provenance = some (id, ()) ∧
                ty.layout? T = some (.Sized size align) ∧
                self.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              stackSlotTok T id .Heap ptr.addr size align ∗
              live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) ty ∗
              live_place_pts_uninit T pc.env ret_place (.own 1) _root_.MiniRust.unitTy ∗
              (live_place_pts T pc.env ret_place (.own 1) unitValue _root_.MiniRust.unitTy -∗
                LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP
  iintro HP Hframe Hpool
  iapply (cfg_region_wp_deallocate_live_place_uninit hwide pc.env TermPost tid _ callers fr up blk
    arguments ret_expr nb hwf_unit hblk heq hterm (iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ P)))
  · iintro ⟨Hf, Hp, HP'⟩
    ihave Hstep := hstep $$ HP'
    ihave H1 := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hstep Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, Hargs⟩
    subst th1
    unfold LValTypedListWP
    ihave H2 := Hargs $$ Hf1 Hp1
    iapply wpi_wand $$ H2
    iintro %res2 ⟨%hth2, Hf2, Hp2, %ptr, %sizeBytes, %alignBytes, %ptrTy, %szTy, %alTy, %size, %align, %id, %ty, %th4,
      %hpure, Htok, Hun_heap, Huninit, Hcont⟩
    rcases res2 with ⟨evalArgs, th2⟩
    dsimp only at hth2; subst th2
    iexists ptr, sizeBytes, alignBytes, ptrTy, szTy, alTy, size, align, id, ty, th4
    isplitr; · ipureintro; exact hpure
    isplitl [Htok]; · iexact Htok
    isplitl [Hun_heap]; · iexact Hun_heap
    isplitl [Huninit]; · iexact Huninit
    iintro Hpts
    ihave Hcfg := Hcont $$ Hpts
    ieval (unfold LCfgWP) at Hcfg
    iapply Hcfg $$ Hf2 Hp2
  · inext; iframe Hframe Hpool HP

/-- Typed `LCfgWP` rule for `IntrinsicOp.Deallocate` consuming initialized `live_place_pts`. -/
theorem lcfg_intrinsic_deallocate_live (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_unit : _root_.MiniRust.unitTy.Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Deallocate arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty =>
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)),
              ∃ sizeBytes alignBytes ptrTy szTy alTy size align id v ty th4,
              ⌜ret_ty = _root_.MiniRust.unitTy ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ptr.provenance = some (id, ()) ∧
                ty.layout? T = some (.Sized size align) ∧
                self.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              stackSlotTok T id .Heap ptr.addr size align ∗
              live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
              live_place_pts_uninit T pc.env ret_place (.own 1) _root_.MiniRust.unitTy ∗
              (live_place_pts T pc.env ret_place (.own 1) unitValue _root_.MiniRust.unitTy -∗
                LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_intrinsic_deallocate_uninit hwide κ γt γf TermPost tid exits callers fr up
    blk arguments ret_expr nb hwf_unit hblk heq hterm P ?_
  iintro HP
  ihave Hstep := hstep $$ HP
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hstep
  iintro %ret_place %ret_ty Hargs
  iapply (LValTypedListWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hargs
  iintro %evalArgs ⟨%ptr, %sb, %ab, %pt, %st, %al_ty, %sz, %al, %id, %v, %ty, %th4, %hp, Htok, Hpts, Hun, Hk⟩
  iexists ptr, sb, ab, pt, st, al_ty, sz, al, id, ty, th4
  isplitr; · ipureintro; exact hp
  isplitl [Htok]; · iexact Htok
  isplitl [Hpts]; · iapply live_place_pts_to_uninit; iexact Hpts
  isplitl [Hun]; · iexact Hun
  iexact Hk

/-- DST `LCfgWP` rule for `IntrinsicOp.Deallocate` consuming
    `stackSlotTok T id .Heap ptr.addr size align ∗ live_dst_place_pts_uninit`. -/
theorem lcfg_intrinsic_deallocate_dst_uninit (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_unit : _root_.MiniRust.unitTy.Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Deallocate arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty =>
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)),
              ∃ sizeBytes alignBytes ptrTy szTy alTy size align id ty lay meta? th4,
              ⌜ret_ty = _root_.MiniRust.unitTy ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                Size.fromBytes sizeBytes = some size ∧
                Align.fromBytes alignBytes = some align ∧
                ptr.provenance = some (id, ()) ∧
                ty.layout? T = some lay ∧
                pc.env.computeSize lay meta? = .ret size ∧
                self.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              stackSlotTok T id .Heap ptr.addr size align ∗
              live_dst_place_pts_uninit T pc.env { ptr := ptr.widen meta?, aligned := true } (.own 1) ty ∗
              live_place_pts_uninit T pc.env ret_place (.own 1) _root_.MiniRust.unitTy ∗
              (live_place_pts T pc.env ret_place (.own 1) unitValue _root_.MiniRust.unitTy -∗
                LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP
  iintro HP Hframe Hpool
  iapply (cfg_region_wp_deallocate_live_dst_uninit hwide pc.env TermPost tid _ callers fr up blk
    arguments ret_expr nb hwf_unit hblk heq hterm (iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ P)))
  · iintro ⟨Hf, Hp, HP'⟩
    ihave Hstep := hstep $$ HP'
    ihave H1 := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hstep Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, Hargs⟩
    subst th1
    unfold LValTypedListWP
    ihave H2 := Hargs $$ Hf1 Hp1
    iapply wpi_wand $$ H2
    iintro %res2 ⟨%hth2, Hf2, Hp2, %ptr, %sb, %ab, %pt, %st, %al_ty, %sz, %al, %id, %ty, %lay, %meta?, %th4,
      %hp, Htok, Hun_heap, Huninit, Hcont⟩
    rcases res2 with ⟨evalArgs, th2⟩
    dsimp only at hth2; subst th2
    iexists ptr, sb, ab, pt, st, al_ty, sz, al, id, ty, lay, meta?, th4
    isplitr; · ipureintro; exact hp
    isplitl [Htok]; · iexact Htok
    isplitl [Hun_heap]; · iexact Hun_heap
    isplitl [Huninit]; · iexact Huninit
    iintro Hpts
    ihave Hcfg := Hcont $$ Hpts
    ieval (unfold LCfgWP) at Hcfg
    iapply Hcfg $$ Hf2 Hp2
  · inext; iframe Hframe Hpool HP

/-- `LCfgWP` rule for `IntrinsicOp.RawEq` on fractional `live_place_pts` assertions. -/
theorem lcfg_intrinsic_rawEq (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_bool : (Ty.Bool : Ty).Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .RawEq arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty =>
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(∃ leftPtr rightPtr mutbl pointee size align ty dq1 v1 dq2 v2 th4,
              ⌜ret_ty = .Bool ∧
                evalArgs = [(.Ptr leftPtr, .Ptr (.Ref mutbl pointee)),
                  (.Ptr rightPtr, .Ptr (.Ref mutbl pointee))] ∧
                pointee.layout = .Sized size align ∧
                ty.layout? T = some (.Sized size align) ∧
                (∀ bs, OptionT.run (ty.decode T bs) = ITree.ret (some v1) →
                  ∃ raw : List UInt8, bs.mapM AbstractByte.data = some raw) ∧
                (∀ bs, OptionT.run (ty.decode T bs) = ITree.ret (some v2) →
                  ∃ raw : List UInt8, bs.mapM AbstractByte.data = some raw) ∧
                self.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              live_place_pts T pc.env { ptr := leftPtr, aligned := true } dq1 v1 ty ∗
              live_place_pts T pc.env { ptr := rightPtr, aligned := true } dq2 v2 ty ∗
              live_place_pts_uninit T pc.env ret_place (.own 1) .Bool ∗
              (∀ b : Bool,
                ⌜∃ bs1 bs2 raw1 raw2,
                  OptionT.run (ty.decode T bs1) = ITree.ret (some v1) ∧
                  OptionT.run (ty.decode T bs2) = ITree.ret (some v2) ∧
                  bs1.mapM AbstractByte.data = some raw1 ∧
                  bs2.mapM AbstractByte.data = some raw2 ∧
                  b = (raw1 == raw2)⌝ -∗
                live_place_pts T pc.env { ptr := leftPtr, aligned := true } dq1 v1 ty -∗
                live_place_pts T pc.env { ptr := rightPtr, aligned := true } dq2 v2 ty -∗
                live_place_pts T pc.env ret_place (.own 1) (.Bool b) .Bool -∗
                LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP
  iintro HP Hframe Hpool
  iapply (cfg_region_wp_rawEq_live_place_pts hwide pc.env TermPost tid _ callers fr up blk
    arguments ret_expr nb hwf_bool hblk heq hterm (iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ P)))
  · iintro ⟨Hf, Hp, HP'⟩
    ihave Hstep := hstep $$ HP'
    ihave H1 := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hstep Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, Hargs⟩
    subst th1
    unfold LValTypedListWP
    ihave H2 := Hargs $$ Hf1 Hp1
    iapply wpi_wand $$ H2
    iintro %res2 ⟨%hth2, Hf2, Hp2, %lp, %rp, %mutbl, %pointee, %sz, %al, %ty, %dq1, %v1, %dq2, %v2, %th4,
      %hp, H1', H2', Huninit, Hcont⟩
    rcases res2 with ⟨evalArgs, th2⟩
    dsimp only at hth2; subst th2
    iexists lp, rp, mutbl, pointee, sz, al, ty, dq1, v1, dq2, v2, th4
    isplitr; · ipureintro; exact hp
    isplitl [H1']; · iexact H1'
    isplitl [H2']; · iexact H2'
    isplitl [Huninit]; · iexact Huninit
    iintro %b %hb Hp1' Hp2' Hret
    ihave Hcfg := Hcont $$ %b [] Hp1' Hp2' Hret
    · ipureintro; exact hb
    ieval (unfold LCfgWP) at Hcfg
    iapply Hcfg $$ Hf2 Hp2
  · inext; iframe Hframe Hpool HP

/-- ZST (`size.isZero = true`) `LCfgWP` rule for `IntrinsicOp.RawEq`. -/
theorem lcfg_intrinsic_rawEq_zst (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_bool : (Ty.Bool : Ty).Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .RawEq arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty =>
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(∃ leftPtr rightPtr mutbl pointee size align th4,
              ⌜ret_ty = .Bool ∧
                evalArgs = [(.Ptr leftPtr, .Ptr (.Ref mutbl pointee)),
                  (.Ptr rightPtr, .Ptr (.Ref mutbl pointee))] ∧
                pointee.layout = .Sized size align ∧
                size.isZero = true ∧
                align.isAligned leftPtr.thin_pointer.addr = true ∧
                align.isAligned rightPtr.thin_pointer.addr = true ∧
                self.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              live_place_pts_uninit T pc.env ret_place (.own 1) .Bool ∗
              (live_place_pts T pc.env ret_place (.own 1) (.Bool true) .Bool -∗
                LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP
  iintro HP Hframe Hpool
  iapply (cfg_region_wp_rawEq_zst_live hwide pc.env TermPost tid _ callers fr up blk
    arguments ret_expr nb hwf_bool hblk heq hterm (iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ P)))
  · iintro ⟨Hf, Hp, HP'⟩
    ihave Hstep := hstep $$ HP'
    ihave H1 := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hstep Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, Hargs⟩
    subst th1
    unfold LValTypedListWP
    ihave H2 := Hargs $$ Hf1 Hp1
    iapply wpi_wand $$ H2
    iintro %res2 ⟨%hth2, Hf2, Hp2, %lp, %rp, %mutbl, %pointee, %sz, %al, %th4, %hp, Huninit, Hcont⟩
    rcases res2 with ⟨evalArgs, th2⟩
    dsimp only at hth2; subst th2
    iexists lp, rp, mutbl, pointee, sz, al, th4
    isplitr; · ipureintro; exact hp
    isplitl [Huninit]; · iexact Huninit
    iintro Hret
    ihave Hcfg := Hcont $$ Hret
    ieval (unfold LCfgWP) at Hcfg
    iapply Hcfg $$ Hf2 Hp2
  · inext; iframe Hframe Hpool HP

/-- `LCfgWP` rule for `IntrinsicOp.PointerExposeProvenance`. -/
theorem lcfg_intrinsic_pointerExposeProvenance (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_usize : (Ty.Int (IntType.usizeTy T)).Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .PointerExposeProvenance arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty =>
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)), ∃ ptrTy th4,
              ⌜ret_ty = .Int (IntType.usizeTy T) ∧
                evalArgs = [(.Ptr (ptr.widen none), ptrTy)] ∧
                SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
                self.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              live_place_pts_uninit T pc.env ret_place (.own 1) (.Int (IntType.usizeTy T)) ∗
              ((match ptr.provenance with
                | none => (emp : IProp GF)
                | some p => is_exposed (T := T) p) -∗
                live_place_pts T pc.env ret_place (.own 1) (.Int ptr.addr) (.Int (IntType.usizeTy T)) -∗
                LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP
  iintro HP Hframe Hpool
  iapply (cfg_region_wp_pointerExposeProvenance_live hwide pc.env TermPost tid _ callers fr up blk
    arguments ret_expr nb hwf_usize hblk heq hterm (iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ P)))
  · iintro ⟨Hf, Hp, HP'⟩
    ihave Hstep := hstep $$ HP'
    ihave H1 := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hstep Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, Hargs⟩
    subst th1
    unfold LValTypedListWP
    ihave H2 := Hargs $$ Hf1 Hp1
    iapply wpi_wand $$ H2
    iintro %res2 ⟨%hth2, Hf2, Hp2, %ptr, %ptrTy, %th4, %hp, Huninit, Hcont⟩
    rcases res2 with ⟨evalArgs, th2⟩
    dsimp only at hth2; subst th2
    iexists ptr, ptrTy, th4
    isplitr; · ipureintro; exact hp
    isplitl [Huninit]; · iexact Huninit
    iintro Hexp Hpts
    ihave Hcfg := Hcont $$ Hexp Hpts
    ieval (unfold LCfgWP) at Hcfg
    iapply Hcfg $$ Hf2 Hp2
  · inext; iframe Hframe Hpool HP

/-- Disjunctive `LCfgWP` rule for `IntrinsicOp.PointerWithExposedProvenance`. -/
theorem lcfg_intrinsic_pointerWithExposedProvenance (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .PointerWithExposedProvenance arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty =>
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(∃ addr argTy th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int addr, argTy)] ∧
                SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true ∧
                self.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              live_place_pts_uninit T pc.env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              ((live_place_pts T pc.env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := none } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                  LCfgWP κ γt γf TermPost tid F exits th4) ∨
               (∃ p, is_exposed (T := T) p ∗
                 (is_exposed (T := T) p -∗
                   live_place_pts T pc.env ret_place (.own 1)
                     (.Ptr (({ addr := addr, provenance := some p } :
                       ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                   LCfgWP κ γt γf TermPost tid F exits th4))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP
  iintro HP Hframe Hpool
  iapply (cfg_region_wp_pointerWithExposedProvenance_live hwide pc.env TermPost tid _ callers fr up blk
    arguments ret_expr nb hwf_ptr hblk heq hterm (iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ P)))
  · iintro ⟨Hf, Hp, HP'⟩
    ihave Hstep := hstep $$ HP'
    ihave H1 := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hstep Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, Hargs⟩
    subst th1
    unfold LValTypedListWP
    ihave H2 := Hargs $$ Hf1 Hp1
    iapply wpi_wand $$ H2
    iintro %res2 ⟨%hth2, Hf2, Hp2, %addr, %argTy, %th4, %hp, Huninit, Hdisj⟩
    rcases res2 with ⟨evalArgs, th2⟩
    dsimp only at hth2; subst th2
    iexists addr, argTy, th4
    isplitr; · ipureintro; exact hp
    isplitl [Huninit]; · iexact Huninit
    icases Hdisj with (Hnone | ⟨%p, Hexp, Hcont⟩)
    · ileft; iintro Hpts; ihave Hcfg := Hnone $$ Hpts; ieval (unfold LCfgWP) at Hcfg; iapply Hcfg $$ Hf2 Hp2
    · iright; iexists p; isplitl [Hexp]; · iexact Hexp
      iintro Hexp' Hpts; ihave Hcfg := Hcont $$ Hexp' Hpts; ieval (unfold LCfgWP) at Hcfg; iapply Hcfg $$ Hf2 Hp2
  · inext; iframe Hframe Hpool HP

/-- Branch 1 (`provenance := none`) `LCfgWP` rule for `PointerWithExposedProvenance`. -/
theorem lcfg_intrinsic_pointerWithExposedProvenance_none (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .PointerWithExposedProvenance arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty =>
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(∃ addr argTy th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int addr, argTy)] ∧
                SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true ∧
                self.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              live_place_pts_uninit T pc.env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (live_place_pts T pc.env ret_place (.own 1)
                (.Ptr (({ addr := addr, provenance := none } :
                  ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_intrinsic_pointerWithExposedProvenance hwide κ γt γf TermPost tid exits callers fr up
    blk arguments ret_expr nb hwf_ptr hblk heq hterm P ?_
  iintro HP
  ihave Hstep := hstep $$ HP
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hstep
  iintro %rp %rt Hargs
  iapply (LValTypedListWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hargs
  iintro %ea ⟨%a, %al_ty, %th4, %hp, Hun, Hk⟩
  iexists a, al_ty, th4; isplitr; · ipureintro; exact hp
  isplitl [Hun]; · iexact Hun
  ileft; iexact Hk

/-- Branch 2 (`provenance := some p`, given `is_exposed p`) `LCfgWP` rule for
    `PointerWithExposedProvenance`. -/
theorem lcfg_intrinsic_pointerWithExposedProvenance_exposed (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .PointerWithExposedProvenance arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty =>
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(∃ addr argTy p th4,
              ⌜ret_ty = .Ptr (.Raw .None) ∧
                evalArgs = [(.Int addr, argTy)] ∧
                SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true ∧
                self.jumpToBlock nb = .ret th4 ∧
                th4.state = .Enabled⌝ ∗
              is_exposed (T := T) p ∗
              live_place_pts_uninit T pc.env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
              (is_exposed (T := T) p -∗
                live_place_pts T pc.env ret_place (.own 1)
                  (.Ptr (({ addr := addr, provenance := some p } :
                    ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_intrinsic_pointerWithExposedProvenance hwide κ γt γf TermPost tid exits callers fr up
    blk arguments ret_expr nb hwf_ptr hblk heq hterm P ?_
  iintro HP
  ihave Hstep := hstep $$ HP
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hstep
  iintro %rp %rt Hargs
  iapply (LValTypedListWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hargs
  iintro %ea ⟨%a, %al_ty, %p, %th4, %hp, Hexp, Hun, Hk⟩
  iexists a, al_ty, th4; isplitr; · ipureintro; exact hp
  isplitl [Hun]; · iexact Hun
  iright; iexists p; isplitl [Hexp]; · iexact Hexp
  iexact Hk

/-! ### Polymorphic `TermInst.intrinsic` Wrappers -/

/-- Polymorphic `TermInst` wrapper for `PolyIntrinsicOp.PrintStdout`, inverting `TermInst.intrinsic`
    so callers receive `ValueInst` / `PlaceInst` witnesses directly. -/
theorem lcfg_poly_intrinsic_printStdout (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) {tbl : MonoTables} {args : List PolyValueExpr} {ret : PolyPlaceExpr}
    {nb : Nat} {mTerm : Terminator}
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.Intrinsic .PrintStdout args ret (some nb)) mTerm)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = mTerm)
    (hunit_wf : _root_.MiniRust.unitTy.Wf T pc.env.prog)
    (s : String) (P : IProp GF)
    (hstep : ∀ (mArgs : List ValueExpr) (mRet : PlaceExpr),
      ListRel (ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv) args mArgs →
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv ret mRet →
      P ⊢@{IProp GF}
        let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
          (fun ret_place ret_ty =>
            LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mArgs
              (fun evalArgs => iprop(⌜ret_ty = _root_.MiniRust.unitTy ∧
                (∀ p ∈ evalArgs, (∃ i, p.1 = .Int i) ∨ (∃ b, p.1 = .Bool b))⌝ ∗
                output_is pc.env.stdout s ∗
                live_place_pts_uninit T pc.env ret_place (.own 1) _root_.MiniRust.unitTy ∗
                (∀ th4, ⌜self.jumpToBlock ⟨mkName nb⟩ = .ret th4⌝ -∗
                  output_is pc.env.stdout (s ++ evalPrintOutput evalArgs) -∗
                  live_place_pts T pc.env ret_place (.own 1) unitValue _root_.MiniRust.unitTy -∗
                  LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases hterm_inst with
  | intrinsic _ _ _ _ mArgs mRet hargs hmret =>
    exact lcfg_intrinsic_printStdout hwide κ γt γf TermPost tid exits callers fr up blk
      mArgs mRet ⟨mkName nb⟩ hblk heq hterm hunit_wf s P (hstep mArgs mRet hargs hmret)

/-- Polymorphic `TermInst` wrapper for `PolyIntrinsicOp.PrintStderr`. -/
theorem lcfg_poly_intrinsic_printStderr (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) {tbl : MonoTables} {args : List PolyValueExpr} {ret : PolyPlaceExpr}
    {nb : Nat} {mTerm : Terminator}
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.Intrinsic .PrintStderr args ret (some nb)) mTerm)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = mTerm)
    (hunit_wf : _root_.MiniRust.unitTy.Wf T pc.env.prog)
    (s : String) (P : IProp GF)
    (hstep : ∀ (mArgs : List ValueExpr) (mRet : PlaceExpr),
      ListRel (ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv) args mArgs →
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv ret mRet →
      P ⊢@{IProp GF}
        let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
          (fun ret_place ret_ty =>
            LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mArgs
              (fun evalArgs => iprop(⌜ret_ty = _root_.MiniRust.unitTy ∧
                (∀ p ∈ evalArgs, (∃ i, p.1 = .Int i) ∨ (∃ b, p.1 = .Bool b))⌝ ∗
                output_is pc.env.stderr s ∗
                live_place_pts_uninit T pc.env ret_place (.own 1) _root_.MiniRust.unitTy ∗
                (∀ th4, ⌜self.jumpToBlock ⟨mkName nb⟩ = .ret th4⌝ -∗
                  output_is pc.env.stderr (s ++ evalPrintOutput evalArgs) -∗
                  live_place_pts T pc.env ret_place (.own 1) unitValue _root_.MiniRust.unitTy -∗
                  LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases hterm_inst with
  | intrinsic _ _ _ _ mArgs mRet hargs hmret =>
    exact lcfg_intrinsic_printStderr hwide κ γt γf TermPost tid exits callers fr up blk
      mArgs mRet ⟨mkName nb⟩ hblk heq hterm hunit_wf s P (hstep mArgs mRet hargs hmret)

/-- Polymorphic `TermInst` wrapper for `PolyIntrinsicOp.Assume`. -/
theorem lcfg_poly_intrinsic_assume (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) {tbl : MonoTables} {args : List PolyValueExpr} {ret : PolyPlaceExpr}
    {nb : Nat} {mTerm : Terminator}
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.Intrinsic .Assume args ret (some nb)) mTerm)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = mTerm)
    (hunit_wf : _root_.MiniRust.unitTy.Wf T pc.env.prog)
    (P : IProp GF)
    (hstep : ∀ (mArgs : List ValueExpr) (mRet : PlaceExpr),
      ListRel (ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv) args mArgs →
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv ret mRet →
      P ⊢@{IProp GF}
        let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
          (fun ret_place ret_ty =>
            LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mArgs
              (fun evalArgs => iprop(∃ b argTy,
                ⌜ret_ty = _root_.MiniRust.unitTy ∧ evalArgs = [(.Bool b, argTy)] ∧ b = true⌝ ∗
                live_place_pts_uninit T pc.env ret_place (.own 1) _root_.MiniRust.unitTy ∗
                (∀ th4, ⌜self.jumpToBlock ⟨mkName nb⟩ = .ret th4⌝ -∗
                  live_place_pts T pc.env ret_place (.own 1) unitValue _root_.MiniRust.unitTy -∗
                  LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases hterm_inst with
  | intrinsic _ _ _ _ mArgs mRet hargs hmret =>
    exact lcfg_intrinsic_assume hwide κ γt γf TermPost tid exits callers fr up blk
      mArgs mRet ⟨mkName nb⟩ hblk heq hterm hunit_wf P (hstep mArgs mRet hargs hmret)

/-- Polymorphic `TermInst` wrapper for `PolyIntrinsicOp.Exit`. -/
theorem lcfg_poly_intrinsic_exit
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) {tbl : MonoTables} {args : List PolyValueExpr} {ret : PolyPlaceExpr}
    {nextOpt : Option Nat} {mTerm : Terminator}
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.Intrinsic .Exit args ret nextOpt) mTerm)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = mTerm)
    (P : IProp GF)
    (hstep : ∀ (mArgs : List ValueExpr) (mRet : PlaceExpr),
      ListRel (ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv) args mArgs →
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv ret mRet →
      P ⊢@{IProp GF}
        let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F₁ F₂ self mRet
          (fun _ _ => LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F₂ F₃
            self mArgs (fun _ => iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak)))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F₁ exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases hterm_inst with
  | intrinsic _ _ _ _ mArgs mRet hargs hmret =>
    iintro HP
    iapply (lcfg_intrinsic_exit κ γt γf TermPost tid exits callers fr up blk mArgs mRet
      (nextOpt.map (fun b => ⟨mkName b⟩)) hblk heq hterm)
    inext; iapply (hstep mArgs mRet hargs hmret); iexact HP

/-- Polymorphic `TermInst` wrapper for `PolyIntrinsicOp.Abort`. -/
theorem lcfg_poly_intrinsic_abort
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) {tbl : MonoTables} {args : List PolyValueExpr} {ret : PolyPlaceExpr}
    {nextOpt : Option Nat} {mTerm : Terminator}
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.Intrinsic .Abort args ret nextOpt) mTerm)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = mTerm)
    (P : IProp GF)
    (hstep : ∀ (mArgs : List ValueExpr) (mRet : PlaceExpr),
      ListRel (ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv) args mArgs →
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv ret mRet →
      P ⊢@{IProp GF}
        let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F₁ F₂ self mRet
          (fun _ _ => LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F₂ F₃
            self mArgs (fun _ => TermPost .Abort))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F₁ exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases hterm_inst with
  | intrinsic _ _ _ _ mArgs mRet hargs hmret =>
    iintro HP
    iapply (LCfgWP_abort κ γt γf TermPost tid exits callers fr up blk mArgs mRet
      (nextOpt.map (fun b => ⟨mkName b⟩)) hblk heq hterm)
    inext; iapply (hstep mArgs mRet hargs hmret); iexact HP

/-- Polymorphic `TermInst` wrapper for `PolyIntrinsicOp.Allocate` (sized uninit allocation). -/
theorem lcfg_poly_intrinsic_allocate_uninit (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) {tbl : MonoTables} {args : List PolyValueExpr} {ret : PolyPlaceExpr}
    {nb : Nat} {mTerm : Terminator}
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.Intrinsic .Allocate args ret (some nb)) mTerm)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = mTerm)
    (P : IProp GF)
    (hstep : ∀ (mArgs : List ValueExpr) (mRet : PlaceExpr),
      ListRel (ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv) args mArgs →
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv ret mRet →
      P ⊢@{IProp GF}
        let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
          (fun ret_place ret_ty =>
            LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mArgs
              (fun evalArgs => iprop(∃ sizeBytes alignBytes szTy alTy size align ty th4,
                ⌜ret_ty = .Ptr (.Raw .None) ∧
                  evalArgs = [(.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                  Size.fromBytes sizeBytes = some size ∧
                  Align.fromBytes alignBytes = some align ∧
                  ty.layout? T = some (.Sized size align) ∧
                  Target.validSize T size = true ∧
                  self.jumpToBlock ⟨mkName nb⟩ = .ret th4 ∧
                  th4.state = .Enabled⌝ ∗
                live_place_pts_uninit T pc.env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
                (∀ id addr,
                  ⌜addr > 0 ∧ align.isAligned addr = true ∧
                    SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
                    SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true⌝ -∗
                  stackSlotTok T id .Heap addr size align -∗
                  live_place_pts_uninit T pc.env ⟨⟨⟨addr, some (id, ())⟩, none⟩, true⟩ (.own 1) ty -∗
                  live_place_pts T pc.env ret_place (.own 1)
                    (.Ptr (({ addr := addr, provenance := some (id, ()) } :
                      ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                  LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases hterm_inst with
  | intrinsic _ _ _ _ mArgs mRet hargs hmret =>
    exact lcfg_intrinsic_allocate_uninit hwide κ γt γf TermPost tid exits callers fr up blk
      mArgs mRet ⟨mkName nb⟩ hwf_ptr hblk heq hterm P (hstep mArgs mRet hargs hmret)

/-- Polymorphic `TermInst` wrapper for `PolyIntrinsicOp.Allocate` (DST uninit allocation). -/
theorem lcfg_poly_intrinsic_allocate_dst_uninit (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) {tbl : MonoTables} {args : List PolyValueExpr} {ret : PolyPlaceExpr}
    {nb : Nat} {mTerm : Terminator}
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.Intrinsic .Allocate args ret (some nb)) mTerm)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = mTerm)
    (P : IProp GF)
    (hstep : ∀ (mArgs : List ValueExpr) (mRet : PlaceExpr),
      ListRel (ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv) args mArgs →
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv ret mRet →
      P ⊢@{IProp GF}
        let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
          (fun ret_place ret_ty =>
            LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mArgs
              (fun evalArgs => iprop(∃ sizeBytes alignBytes szTy alTy size align ty lay meta? th4,
                ⌜ret_ty = .Ptr (.Raw .None) ∧
                  evalArgs = [(.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                  Size.fromBytes sizeBytes = some size ∧
                  Align.fromBytes alignBytes = some align ∧
                  ty.layout? T = some lay ∧
                  pc.env.computeSize lay meta? = .ret size ∧
                  pc.env.computeAlign lay meta? = .ret align ∧
                  Target.validSize T size = true ∧
                  self.jumpToBlock ⟨mkName nb⟩ = .ret th4 ∧
                  th4.state = .Enabled⌝ ∗
                live_place_pts_uninit T pc.env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
                (∀ id addr,
                  ⌜addr > 0 ∧ align.isAligned addr = true ∧
                    SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
                    SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true⌝ -∗
                  stackSlotTok T id .Heap addr size align -∗
                  live_dst_place_pts_uninit T pc.env ⟨⟨⟨addr, some (id, ())⟩, meta?⟩, true⟩ (.own 1) ty -∗
                  live_place_pts T pc.env ret_place (.own 1)
                    (.Ptr (({ addr := addr, provenance := some (id, ()) } :
                      ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                  LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases hterm_inst with
  | intrinsic _ _ _ _ mArgs mRet hargs hmret =>
    exact lcfg_intrinsic_allocate_dst_uninit hwide κ γt γf TermPost tid exits callers fr up blk
      mArgs mRet ⟨mkName nb⟩ hwf_ptr hblk heq hterm P (hstep mArgs mRet hargs hmret)

/-- Polymorphic `TermInst` wrapper for `PolyIntrinsicOp.Deallocate` (uninitialized sized place). -/
theorem lcfg_poly_intrinsic_deallocate_uninit (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) {tbl : MonoTables} {args : List PolyValueExpr} {ret : PolyPlaceExpr}
    {nb : Nat} {mTerm : Terminator}
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.Intrinsic .Deallocate args ret (some nb)) mTerm)
    (hwf_unit : _root_.MiniRust.unitTy.Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = mTerm)
    (P : IProp GF)
    (hstep : ∀ (mArgs : List ValueExpr) (mRet : PlaceExpr),
      ListRel (ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv) args mArgs →
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv ret mRet →
      P ⊢@{IProp GF}
        let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
          (fun ret_place ret_ty =>
            LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mArgs
              (fun evalArgs => iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)),
                ∃ sizeBytes alignBytes ptrTy szTy alTy size align id ty th4,
                ⌜ret_ty = _root_.MiniRust.unitTy ∧
                  evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                  Size.fromBytes sizeBytes = some size ∧
                  Align.fromBytes alignBytes = some align ∧
                  ptr.provenance = some (id, ()) ∧
                  ty.layout? T = some (.Sized size align) ∧
                  self.jumpToBlock ⟨mkName nb⟩ = .ret th4 ∧
                  th4.state = .Enabled⌝ ∗
                stackSlotTok T id .Heap ptr.addr size align ∗
                live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) ty ∗
                live_place_pts_uninit T pc.env ret_place (.own 1) _root_.MiniRust.unitTy ∗
                (live_place_pts T pc.env ret_place (.own 1) unitValue _root_.MiniRust.unitTy -∗
                  LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases hterm_inst with
  | intrinsic _ _ _ _ mArgs mRet hargs hmret =>
    exact lcfg_intrinsic_deallocate_uninit hwide κ γt γf TermPost tid exits callers fr up blk
      mArgs mRet ⟨mkName nb⟩ hwf_unit hblk heq hterm P (hstep mArgs mRet hargs hmret)

/-- Polymorphic `TermInst` wrapper for `PolyIntrinsicOp.Deallocate` (initialized sized place). -/
theorem lcfg_poly_intrinsic_deallocate_live (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) {tbl : MonoTables} {args : List PolyValueExpr} {ret : PolyPlaceExpr}
    {nb : Nat} {mTerm : Terminator}
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.Intrinsic .Deallocate args ret (some nb)) mTerm)
    (hwf_unit : _root_.MiniRust.unitTy.Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = mTerm)
    (P : IProp GF)
    (hstep : ∀ (mArgs : List ValueExpr) (mRet : PlaceExpr),
      ListRel (ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv) args mArgs →
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv ret mRet →
      P ⊢@{IProp GF}
        let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
          (fun ret_place ret_ty =>
            LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mArgs
              (fun evalArgs => iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)),
                ∃ sizeBytes alignBytes ptrTy szTy alTy size align id v ty th4,
                ⌜ret_ty = _root_.MiniRust.unitTy ∧
                  evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                  Size.fromBytes sizeBytes = some size ∧
                  Align.fromBytes alignBytes = some align ∧
                  ptr.provenance = some (id, ()) ∧
                  ty.layout? T = some (.Sized size align) ∧
                  self.jumpToBlock ⟨mkName nb⟩ = .ret th4 ∧
                  th4.state = .Enabled⌝ ∗
                stackSlotTok T id .Heap ptr.addr size align ∗
                live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
                live_place_pts_uninit T pc.env ret_place (.own 1) _root_.MiniRust.unitTy ∗
                (live_place_pts T pc.env ret_place (.own 1) unitValue _root_.MiniRust.unitTy -∗
                  LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases hterm_inst with
  | intrinsic _ _ _ _ mArgs mRet hargs hmret =>
    exact lcfg_intrinsic_deallocate_live hwide κ γt γf TermPost tid exits callers fr up blk
      mArgs mRet ⟨mkName nb⟩ hwf_unit hblk heq hterm P (hstep mArgs mRet hargs hmret)

/-- Polymorphic `TermInst` wrapper for `PolyIntrinsicOp.Deallocate` (uninitialized DST place). -/
theorem lcfg_poly_intrinsic_deallocate_dst_uninit (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) {tbl : MonoTables} {args : List PolyValueExpr} {ret : PolyPlaceExpr}
    {nb : Nat} {mTerm : Terminator}
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.Intrinsic .Deallocate args ret (some nb)) mTerm)
    (hwf_unit : _root_.MiniRust.unitTy.Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = mTerm)
    (P : IProp GF)
    (hstep : ∀ (mArgs : List ValueExpr) (mRet : PlaceExpr),
      ListRel (ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv) args mArgs →
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv ret mRet →
      P ⊢@{IProp GF}
        let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
          (fun ret_place ret_ty =>
            LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mArgs
              (fun evalArgs => iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)),
                ∃ sizeBytes alignBytes ptrTy szTy alTy size align id ty lay meta? th4,
                ⌜ret_ty = _root_.MiniRust.unitTy ∧
                  evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int sizeBytes, szTy), (.Int alignBytes, alTy)] ∧
                  Size.fromBytes sizeBytes = some size ∧
                  Align.fromBytes alignBytes = some align ∧
                  ptr.provenance = some (id, ()) ∧
                  ty.layout? T = some lay ∧
                  pc.env.computeSize lay meta? = .ret size ∧
                  self.jumpToBlock ⟨mkName nb⟩ = .ret th4 ∧
                  th4.state = .Enabled⌝ ∗
                stackSlotTok T id .Heap ptr.addr size align ∗
                live_dst_place_pts_uninit T pc.env { ptr := ptr.widen meta?, aligned := true } (.own 1) ty ∗
                live_place_pts_uninit T pc.env ret_place (.own 1) _root_.MiniRust.unitTy ∗
                (live_place_pts T pc.env ret_place (.own 1) unitValue _root_.MiniRust.unitTy -∗
                  LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases hterm_inst with
  | intrinsic _ _ _ _ mArgs mRet hargs hmret =>
    exact lcfg_intrinsic_deallocate_dst_uninit hwide κ γt γf TermPost tid exits callers fr up blk
      mArgs mRet ⟨mkName nb⟩ hwf_unit hblk heq hterm P (hstep mArgs mRet hargs hmret)

/-- Polymorphic `TermInst` wrapper for `PolyIntrinsicOp.RawEq`. -/
theorem lcfg_poly_intrinsic_rawEq (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) {tbl : MonoTables} {args : List PolyValueExpr} {ret : PolyPlaceExpr}
    {nb : Nat} {mTerm : Terminator}
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.Intrinsic .RawEq args ret (some nb)) mTerm)
    (hwf_bool : (Ty.Bool : Ty).Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = mTerm)
    (P : IProp GF)
    (hstep : ∀ (mArgs : List ValueExpr) (mRet : PlaceExpr),
      ListRel (ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv) args mArgs →
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv ret mRet →
      P ⊢@{IProp GF}
        let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
          (fun ret_place ret_ty =>
            LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mArgs
              (fun evalArgs => iprop(∃ leftPtr rightPtr mutbl pointee size align ty dq1 v1 dq2 v2 th4,
                ⌜ret_ty = .Bool ∧
                  evalArgs = [(.Ptr leftPtr, .Ptr (.Ref mutbl pointee)),
                    (.Ptr rightPtr, .Ptr (.Ref mutbl pointee))] ∧
                  pointee.layout = .Sized size align ∧
                  ty.layout? T = some (.Sized size align) ∧
                  (∀ bs, OptionT.run (ty.decode T bs) = ITree.ret (some v1) →
                    ∃ raw : List UInt8, bs.mapM AbstractByte.data = some raw) ∧
                  (∀ bs, OptionT.run (ty.decode T bs) = ITree.ret (some v2) →
                    ∃ raw : List UInt8, bs.mapM AbstractByte.data = some raw) ∧
                  self.jumpToBlock ⟨mkName nb⟩ = .ret th4 ∧
                  th4.state = .Enabled⌝ ∗
                live_place_pts T pc.env { ptr := leftPtr, aligned := true } dq1 v1 ty ∗
                live_place_pts T pc.env { ptr := rightPtr, aligned := true } dq2 v2 ty ∗
                live_place_pts_uninit T pc.env ret_place (.own 1) .Bool ∗
                (∀ b : Bool,
                  ⌜∃ bs1 bs2 raw1 raw2,
                    OptionT.run (ty.decode T bs1) = ITree.ret (some v1) ∧
                    OptionT.run (ty.decode T bs2) = ITree.ret (some v2) ∧
                    bs1.mapM AbstractByte.data = some raw1 ∧
                    bs2.mapM AbstractByte.data = some raw2 ∧
                    b = (raw1 == raw2)⌝ -∗
                  live_place_pts T pc.env { ptr := leftPtr, aligned := true } dq1 v1 ty -∗
                  live_place_pts T pc.env { ptr := rightPtr, aligned := true } dq2 v2 ty -∗
                  live_place_pts T pc.env ret_place (.own 1) (.Bool b) .Bool -∗
                  LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases hterm_inst with
  | intrinsic _ _ _ _ mArgs mRet hargs hmret =>
    exact lcfg_intrinsic_rawEq hwide κ γt γf TermPost tid exits callers fr up blk
      mArgs mRet ⟨mkName nb⟩ hwf_bool hblk heq hterm P (hstep mArgs mRet hargs hmret)

/-- Polymorphic `TermInst` wrapper for `PolyIntrinsicOp.RawEq` on ZSTs. -/
theorem lcfg_poly_intrinsic_rawEq_zst (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) {tbl : MonoTables} {args : List PolyValueExpr} {ret : PolyPlaceExpr}
    {nb : Nat} {mTerm : Terminator}
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.Intrinsic .RawEq args ret (some nb)) mTerm)
    (hwf_bool : (Ty.Bool : Ty).Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = mTerm)
    (P : IProp GF)
    (hstep : ∀ (mArgs : List ValueExpr) (mRet : PlaceExpr),
      ListRel (ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv) args mArgs →
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv ret mRet →
      P ⊢@{IProp GF}
        let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
          (fun ret_place ret_ty =>
            LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mArgs
              (fun evalArgs => iprop(∃ leftPtr rightPtr mutbl pointee size align th4,
                ⌜ret_ty = .Bool ∧
                  evalArgs = [(.Ptr leftPtr, .Ptr (.Ref mutbl pointee)),
                    (.Ptr rightPtr, .Ptr (.Ref mutbl pointee))] ∧
                  pointee.layout = .Sized size align ∧
                  size.isZero = true ∧
                  align.isAligned leftPtr.thin_pointer.addr = true ∧
                  align.isAligned rightPtr.thin_pointer.addr = true ∧
                  self.jumpToBlock ⟨mkName nb⟩ = .ret th4 ∧
                  th4.state = .Enabled⌝ ∗
                live_place_pts_uninit T pc.env ret_place (.own 1) .Bool ∗
                (live_place_pts T pc.env ret_place (.own 1) (.Bool true) .Bool -∗
                  LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases hterm_inst with
  | intrinsic _ _ _ _ mArgs mRet hargs hmret =>
    exact lcfg_intrinsic_rawEq_zst hwide κ γt γf TermPost tid exits callers fr up blk
      mArgs mRet ⟨mkName nb⟩ hwf_bool hblk heq hterm P (hstep mArgs mRet hargs hmret)

/-- Polymorphic `TermInst` wrapper for `PolyIntrinsicOp.PointerExposeProvenance`. -/
theorem lcfg_poly_intrinsic_pointerExposeProvenance (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) {tbl : MonoTables} {args : List PolyValueExpr} {ret : PolyPlaceExpr}
    {nb : Nat} {mTerm : Terminator}
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.Intrinsic .PointerExposeProvenance args ret (some nb)) mTerm)
    (hwf_usize : (Ty.Int (IntType.usizeTy T)).Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = mTerm)
    (P : IProp GF)
    (hstep : ∀ (mArgs : List ValueExpr) (mRet : PlaceExpr),
      ListRel (ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv) args mArgs →
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv ret mRet →
      P ⊢@{IProp GF}
        let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
          (fun ret_place ret_ty =>
            LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mArgs
              (fun evalArgs => iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)), ∃ ptrTy th4,
                ⌜ret_ty = .Int (IntType.usizeTy T) ∧
                  evalArgs = [(.Ptr (ptr.widen none), ptrTy)] ∧
                  SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
                  self.jumpToBlock ⟨mkName nb⟩ = .ret th4 ∧
                  th4.state = .Enabled⌝ ∗
                live_place_pts_uninit T pc.env ret_place (.own 1) (.Int (IntType.usizeTy T)) ∗
                ((match ptr.provenance with
                  | none => (emp : IProp GF)
                  | some p => is_exposed (T := T) p) -∗
                  live_place_pts T pc.env ret_place (.own 1) (.Int ptr.addr) (.Int (IntType.usizeTy T)) -∗
                  LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases hterm_inst with
  | intrinsic _ _ _ _ mArgs mRet hargs hmret =>
    exact lcfg_intrinsic_pointerExposeProvenance hwide κ γt γf TermPost tid exits callers fr up blk
      mArgs mRet ⟨mkName nb⟩ hwf_usize hblk heq hterm P (hstep mArgs mRet hargs hmret)

/-- Polymorphic `TermInst` wrapper for `PolyIntrinsicOp.PointerWithExposedProvenance`. -/
theorem lcfg_poly_intrinsic_pointerWithExposedProvenance (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) {tbl : MonoTables} {args : List PolyValueExpr} {ret : PolyPlaceExpr}
    {nb : Nat} {mTerm : Terminator}
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.Intrinsic .PointerWithExposedProvenance args ret (some nb)) mTerm)
    (hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = mTerm)
    (P : IProp GF)
    (hstep : ∀ (mArgs : List ValueExpr) (mRet : PlaceExpr),
      ListRel (ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv) args mArgs →
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv ret mRet →
      P ⊢@{IProp GF}
        let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
          (fun ret_place ret_ty =>
            LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mArgs
              (fun evalArgs => iprop(∃ addr argTy th4,
                ⌜ret_ty = .Ptr (.Raw .None) ∧
                  evalArgs = [(.Int addr, argTy)] ∧
                  SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true ∧
                  self.jumpToBlock ⟨mkName nb⟩ = .ret th4 ∧
                  th4.state = .Enabled⌝ ∗
                live_place_pts_uninit T pc.env ret_place (.own 1) (.Ptr (.Raw .None)) ∗
                ((live_place_pts T pc.env ret_place (.own 1)
                    (.Ptr (({ addr := addr, provenance := none } :
                      ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                    LCfgWP κ γt γf TermPost tid F exits th4) ∨
                 (∃ p, is_exposed (T := T) p ∗
                   (is_exposed (T := T) p -∗
                     live_place_pts T pc.env ret_place (.own 1)
                       (.Ptr (({ addr := addr, provenance := some p } :
                         ThinPointer (BasicProvenance Unit)).widen none)) (.Ptr (.Raw .None)) -∗
                     LCfgWP κ γt γf TermPost tid F exits th4))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases hterm_inst with
  | intrinsic _ _ _ _ mArgs mRet hargs hmret =>
    exact lcfg_intrinsic_pointerWithExposedProvenance hwide κ γt γf TermPost tid exits callers fr up blk
      mArgs mRet ⟨mkName nb⟩ hwf_ptr hblk heq hterm P (hstep mArgs mRet hargs hmret)

end ExtendedIntrinsicsLCfgWP

/-! ## Section 5: Unwinding Calls & Unwind Terminators (`UnwindCallWP` + `LivePlaceExtWP` → `LCfgWP`) -/

section UnwindLCfgWP

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

/-- Thread-ID-indexed LLBC unwind-capable function specification triple `(Pre, Post, UwPost)`,
    threading `LLBCThreadId` and `NaPool γt F` into both normal and unwind continuations. -/
structure LUnwindFnSpec (GF : BundledGFunctors) where
  Pre    : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF
  Post   : LLBCThreadId → (MrValue × Ty) → IProp GF
  UwPost : LLBCThreadId → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF

/-- Weakest precondition for an unwinding-capable MiniRust `Function` parameterized over
    `LLBCThreadId` and `NaPool γt F`, built over `live_unwind_fn_wp`. -/
noncomputable def lunwind_fn_wp (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LUnwindFnSpec GF) : IProp GF :=
  iprop(∀ (γt : LLBCThreadId) (F : CoPset)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit))),
    live_unwind_fn_wp pc.env TermPost func
      (fun args => iprop(spec.Pre γt args ∗ NaPool γt F))
      (fun rvt => iprop(spec.Post γt rvt ∗ NaPool γt F))
      (fun up' => iprop(spec.UwPost γt up' ∗ NaPool γt F))
      tid callers caller_fr (some nb) ub caller_ret_ptr st up)

/-- Persistent specification for an unwinding-capable LLBC function. -/
noncomputable def lunwind_fn_spec (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LUnwindFnSpec GF) : IProp GF :=
  iprop(□ lunwind_fn_wp pc TermPost func spec)

instance lunwind_fn_spec_persistent (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LUnwindFnSpec GF) :
    Persistent (PROP := IProp GF) (lunwind_fn_spec pc TermPost func spec) := by
  unfold lunwind_fn_spec; infer_instance

/-- Unwinding-only (`Post := False`) weakest precondition for a diverging/panicking LLBC function. -/
noncomputable def ldiverging_unwind_fn_wp (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (UwPost : LLBCThreadId → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) : IProp GF :=
  iprop(∀ (γt : LLBCThreadId) (F : CoPset)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (next_block ub : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit))),
    live_unwind_diverging_fn_wp pc.env TermPost func
      (fun args => iprop(Pre γt args ∗ NaPool γt F))
      (fun up' => iprop(UwPost γt up' ∗ NaPool γt F))
      tid callers caller_fr next_block ub caller_ret_ptr st up)

/-- Persistent specification for an unwinding-only LLBC function. -/
noncomputable def ldiverging_unwind_fn_spec (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (UwPost : LLBCThreadId → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) : IProp GF :=
  iprop(□ ldiverging_unwind_fn_wp pc TermPost func Pre UwPost)

instance ldiverging_unwind_fn_spec_persistent (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (UwPost : LLBCThreadId → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) :
    Persistent (PROP := IProp GF) (ldiverging_unwind_fn_spec pc TermPost func Pre UwPost) := by
  unfold ldiverging_unwind_fn_spec; infer_instance

/-- Convert `lunwind_fn_spec` at `(γt, F)` directly into `live_unwind_fn_spec`. -/
theorem lunwind_fn_spec_to_live (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LUnwindFnSpec GF) (γt : LLBCThreadId) (F : CoPset) :
    lunwind_fn_spec pc TermPost func spec ⊢@{IProp GF}
      live_unwind_fn_spec pc.env TermPost func
        (fun args => iprop(spec.Pre γt args ∗ NaPool γt F))
        (fun rvt => iprop(spec.Post γt rvt ∗ NaPool γt F))
        (fun up' => iprop(spec.UwPost γt up' ∗ NaPool γt F)) := by
  unfold lunwind_fn_spec lunwind_fn_wp live_unwind_fn_spec
  iintro #Hspec; imodintro
  iintro %tid %callers %caller_fr %nb %ub %crp %st %up
  iapply Hspec $$ %γt %F %tid %callers %caller_fr %nb %ub %crp %st %up

/-- Convert `ldiverging_unwind_fn_spec` at `(γt, F)` into `live_unwind_diverging_fn_spec`. -/
theorem ldiverging_unwind_fn_spec_to_live (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (UwPost : LLBCThreadId → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (γt : LLBCThreadId) (F : CoPset) :
    ldiverging_unwind_fn_spec pc TermPost func Pre UwPost ⊢@{IProp GF}
      live_unwind_diverging_fn_spec pc.env TermPost func
        (fun args => iprop(Pre γt args ∗ NaPool γt F))
        (fun up' => iprop(UwPost γt up' ∗ NaPool γt F)) := by
  unfold ldiverging_unwind_fn_spec ldiverging_unwind_fn_wp live_unwind_diverging_fn_spec
  iintro #Hspec; imodintro
  iintro %tid %callers %caller_fr %nb %ub %crp %st %up
  iapply Hspec $$ %γt %F %tid %callers %caller_fr %nb %ub %crp %st %up

/-- Löb induction for a single (possibly recursive) `lunwind_fn_spec`. -/
theorem lunwind_fn_spec_loeb (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LUnwindFnSpec GF) :
    □ (▷ lunwind_fn_spec pc TermPost func spec -∗ lunwind_fn_wp pc TermPost func spec) ⊢@{IProp GF}
      lunwind_fn_spec pc TermPost func spec := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically (P := lunwind_fn_spec pc TermPost func spec))
  imodintro; iintro #Hlater
  unfold lunwind_fn_spec; imodintro; iapply Hbody $$ Hlater

/-- Löb induction for `ldiverging_unwind_fn_spec`. -/
theorem ldiverging_unwind_fn_spec_loeb (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (UwPost : LLBCThreadId → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) :
    □ (▷ ldiverging_unwind_fn_spec pc TermPost func Pre UwPost -∗
      ldiverging_unwind_fn_wp pc TermPost func Pre UwPost) ⊢@{IProp GF}
      ldiverging_unwind_fn_spec pc TermPost func Pre UwPost := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically
    (P := ldiverging_unwind_fn_spec pc TermPost func Pre UwPost))
  imodintro; iintro #Hlater
  unfold ldiverging_unwind_fn_spec; imodintro; iapply Hbody $$ Hlater

/-- Lift any `lfn_spec` directly into `lunwind_fn_spec` with `UwPost := fun _ _ => False`. -/
theorem lunwind_fn_spec_of_lfn_spec (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LFnSpec GF) :
    lfn_spec pc TermPost func spec ⊢@{IProp GF}
      lunwind_fn_spec pc TermPost func ⟨spec.Pre, fun γt (v, _) => spec.Post γt v, fun _ _ => iprop(False)⟩ := by
  unfold lfn_spec lfn_wp lunwind_fn_spec lunwind_fn_wp live_unwind_fn_wp live_fn_wp
  iintro #Hfn; imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %crp %st %up
    %cfr %rp %ap %args %crty %hp ⟨Hpre, Hp⟩ Hret Hargs Hdst Hcont
  iapply Hfn $$ %γt %F %tid %callers %caller_fr %nb %ub %crp %st %up
    %cfr %rp %ap %args %crty [] [Hpre Hp] Hret Hargs Hdst
  · ipureintro; exact hp
  · dsimp only; iframe Hpre Hp
  · iintro %rv %cth %hjmp ⟨Hpost, Hp'⟩ Hpts
    ihave Hrc := BI.and_elim_l $$ Hcont
    ihave ⟨%nb', %cth', %⟨hnb_eq, hjmp'⟩, Hk⟩ := Hrc $$ %rv [Hpost Hp']
    · isplitl [Hpost]; · iexact Hpost
      iexact Hp'
    have hnb : nb' = nb := (Option.some.inj hnb_eq).symm; subst hnb
    have hth : cth' = cth := Specr.ITree.ret.inj (hjmp'.symm.trans hjmp); subst hth
    iapply Hk $$ Hpts

/-- Recover `lfn_spec` from a `lunwind_fn_spec` whose `UwPost` entails `False`. -/
theorem lunwind_fn_spec_to_lfn_spec (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret_ty : Ty) (hret : func.locals.get func.ret = some ret_ty)
    (spec : LUnwindFnSpec GF) (hUw : ∀ γt up', spec.UwPost γt up' ⊢@{IProp GF} iprop(False)) :
    lunwind_fn_spec pc TermPost func spec ⊢@{IProp GF}
      lfn_spec pc TermPost func ⟨spec.Pre, fun γt v => spec.Post γt (v, ret_ty)⟩ := by
  unfold lunwind_fn_spec lunwind_fn_wp lfn_spec lfn_wp live_fn_wp live_unwind_fn_wp
  iintro #Huw; imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %crp %st %up
    %cfr %rp %ap %args %crty %hp ⟨Hpre, Hp⟩ Hret Hargs Hdst Hcont
  have hcrty : crty = ret_ty := Option.some.inj (hp.2.1.symm.trans hret)
  subst crty
  iapply Huw $$ %γt %F %tid %callers %caller_fr %nb %ub %crp %st %up
    %cfr %rp %ap %args %ret_ty [] [Hpre Hp] Hret Hargs Hdst
  · ipureintro; exact hp
  · dsimp only; iframe Hpre Hp
  · isplit
    · iintro %rv ⟨Hpost, Hp'⟩
      have hjmp := Thread.jumpToBlock_append_singleton callers caller_fr st up nb
      iexists nb, { stack := callers ++ [caller_fr.jumpToBlock nb], state := st, unwind_payloads := up }
      isplitr [Hpost Hp' Hcont]; · ipureintro; exact ⟨rfl, hjmp⟩
      iintro Hpts
      iapply Hcont $$ [] [Hpost Hp'] Hpts
      · ipureintro; exact hjmp
      · isplitl [Hpost]; · iexact Hpost
        iexact Hp'
    · iintro %up' %_ ⟨Huw_p, _⟩
      ihave Hf := hUw γt up' $$ Huw_p
      iexfalso; iexact Hf

/-- Verify a `lunwind_fn_wp` obligation under an explicit persistent/spatial caller context `P : IProp GF`,
    allocating a fresh empty `LLBCFrame κ γt γf` and entering `LCfgWP κ γt γf TermPost tid F (fun _ _ => False)`
    on the callee frame. -/
theorem lunwind_fn_wp_of_LCfgWP_ctx {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LUnwindFnSpec GF)
    (P : IProp GF)
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset)
      (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
      (caller_fr callee_fr : StackFrame (BasicMem T))
      (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty)) (callee_ret_ty : Ty)
      (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      P -∗
      ⌜st = .Enabled ∧
        func.locals.get func.ret = some callee_ret_ty ∧
        callee_fr.func = func ∧
        callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        callee_fr.next_block = func.start ∧
        callee_fr.next_stmt = 0 ∧
        callee_fr.extra = () ∧
        List.Perm callee_fr.locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) ∧
        func.args.length = args.length ∧
        arg_ptrs.length = args.length ∧
        specMapSorted callee_fr.locals⌝ -∗
      spec.Pre γt args -∗
      live_frame_ret_pts T pc.env callee_fr ret_ptr callee_ret_ty -∗
      live_frame_args_pts T pc.env callee_fr func.args arg_ptrs args -∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
      ((∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up } :
            Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          spec.Post γt (ret_val, callee_ret_ty) -∗
          NaPool γt F -∗
          live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
          threadWP pc.env TermPost tid caller_th') ∧
        (∀ up',
          ⌜∃ p, up' = up ++ [p]⌝ -∗
          spec.UwPost γt up' -∗
          NaPool γt F -∗
          ∃ uwBb caller_th',
            ⌜ub = some uwBb ∧
              ({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up' } :
                Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ ∗
            (live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
              threadWP pc.env TermPost tid caller_th'))) -∗
      LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up }) :
    P ⊢@{IProp GF} lunwind_fn_wp pc TermPost func spec := by
  unfold lunwind_fn_wp live_unwind_fn_wp
  iintro HP %γt %F %tid %callers %caller_fr %nb %ub %crp %st %up
    %cfr %rp %ap %args %crty %hp ⟨Hpre, Hp⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  imod (LLBCFrame.alloc_empty κ γt) with ⟨%γf, Hframe⟩
  imodintro
  iapply (LCfgWP_adequacy κ γt γf TermPost tid (fun _ _ => iprop(False)))
  isplitl [HP Hpre Hret Hargs Hdst Hcont]
  · iapply (hbody γt γf F tid callers caller_fr cfr nb ub crp rp ap args crty st up) $$
      HP [] Hpre Hret Hargs Hdst [Hcont]
    · ipureintro; exact hp
    · isplit
      · iintro %rv %cth %hjmp Hp' Hpool' Hpts
        ihave Hrc := BI.and_elim_l $$ Hcont
        ihave ⟨%nb', %cth', %⟨hnb_eq, hjmp'⟩, Hk⟩ := Hrc $$ %rv [Hp' Hpool']
        · isplitl [Hp']; · iexact Hp'
          iexact Hpool'
        have hnb : nb' = nb := (Option.some.inj hnb_eq).symm; subst hnb
        have hth : cth' = cth := Specr.ITree.ret.inj (hjmp'.symm.trans hjmp); subst hth
        iapply Hk $$ Hpts
      · iintro %up' %hexp Huw Hpool'
        ihave Huc := BI.and_elim_r $$ Hcont
        ihave ⟨%uwBb, %cth, %⟨hub_eq, hjmp⟩, Hk⟩ := Huc $$ %up' [] [Huw Hpool']
        · ipureintro; exact hexp
        · isplitl [Huw]; · iexact Huw
          iexact Hpool'
        iexists uwBb, cth
        isplitr [Hk]
        · ipureintro; exact ⟨hub_eq, hjmp⟩
        · iexact Hk
  · iframe Hframe Hp
    iintro %bb %th' _ _ _ Hfalse; iexfalso; iexact Hfalse

/-- Verify a `lunwind_fn_wp` obligation by allocating a fresh empty `LLBCFrame κ γt γf` and
    entering `LCfgWP κ γt γf TermPost tid F (fun _ _ => False)` on the callee frame. -/
theorem lunwind_fn_wp_of_LCfgWP {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LUnwindFnSpec GF)
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset)
      (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
      (caller_fr callee_fr : StackFrame (BasicMem T))
      (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty)) (callee_ret_ty : Ty)
      (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      ⌜st = .Enabled ∧
        func.locals.get func.ret = some callee_ret_ty ∧
        callee_fr.func = func ∧
        callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        callee_fr.next_block = func.start ∧
        callee_fr.next_stmt = 0 ∧
        callee_fr.extra = () ∧
        List.Perm callee_fr.locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) ∧
        func.args.length = args.length ∧
        arg_ptrs.length = args.length ∧
        specMapSorted callee_fr.locals⌝ -∗
      spec.Pre γt args -∗
      live_frame_ret_pts T pc.env callee_fr ret_ptr callee_ret_ty -∗
      live_frame_args_pts T pc.env callee_fr func.args arg_ptrs args -∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
      ((∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up } :
            Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          spec.Post γt (ret_val, callee_ret_ty) -∗
          NaPool γt F -∗
          live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
          threadWP pc.env TermPost tid caller_th') ∧
        (∀ up',
          ⌜∃ p, up' = up ++ [p]⌝ -∗
          spec.UwPost γt up' -∗
          NaPool γt F -∗
          ∃ uwBb caller_th',
            ⌜ub = some uwBb ∧
              ({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up' } :
                Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ ∗
            (live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
              threadWP pc.env TermPost tid caller_th'))) -∗
      LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up }) :
    ⊢@{IProp GF} lunwind_fn_wp pc TermPost func spec := by
  iapply (lunwind_fn_wp_of_LCfgWP_ctx κ TermPost func spec iprop(True))
  · intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
      callee_ret_ty st up
    iintro _
    iapply (hbody γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
      callee_ret_ty st up)
  · itrivial

/-- Verify a `ldiverging_unwind_fn_wp` obligation under an explicit persistent/spatial caller
    context `P : IProp GF`, allocating a fresh empty `LLBCFrame κ γt γf` and entering
    `LCfgWP κ γt γf TermPost tid F (fun _ _ => False)` on the callee frame. -/
theorem ldiverging_unwind_fn_wp_of_LCfgWP_ctx {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (UwPost : LLBCThreadId → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (P : IProp GF)
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset)
      (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
      (caller_fr callee_fr : StackFrame (BasicMem T))
      (next_block ub : Option BbName)
      (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty)) (callee_ret_ty : Ty)
      (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      P -∗
      ⌜st = .Enabled ∧
        func.locals.get func.ret = some callee_ret_ty ∧
        callee_fr.func = func ∧
        callee_fr.stack_pop_action = .BackToCaller next_block ub caller_ret_ptr ∧
        callee_fr.next_block = func.start ∧
        callee_fr.next_stmt = 0 ∧
        callee_fr.extra = () ∧
        List.Perm callee_fr.locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) ∧
        func.args.length = args.length ∧
        arg_ptrs.length = args.length ∧
        specMapSorted callee_fr.locals⌝ -∗
      Pre γt args -∗
      live_frame_ret_pts T pc.env callee_fr ret_ptr callee_ret_ty -∗
      live_frame_args_pts T pc.env callee_fr func.args arg_ptrs args -∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
      (∀ up',
        ⌜∃ p, up' = up ++ [p]⌝ -∗
        UwPost γt up' -∗
        NaPool γt F -∗
        ∃ uwBb caller_th',
          ⌜ub = some uwBb ∧
            ({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up' } :
              Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ ∗
          (live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
            threadWP pc.env TermPost tid caller_th')) -∗
      LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up }) :
    P ⊢@{IProp GF} ldiverging_unwind_fn_wp pc TermPost func Pre UwPost := by
  unfold ldiverging_unwind_fn_wp live_unwind_diverging_fn_wp live_unwind_fn_wp
  iintro HP %γt %F %tid %callers %caller_fr %nb %ub %crp %st %up
    %cfr %rp %ap %args %crty %hp ⟨Hpre, Hp⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  imod (LLBCFrame.alloc_empty κ γt) with ⟨%γf, Hframe⟩
  imodintro
  iapply (LCfgWP_adequacy κ γt γf TermPost tid (fun _ _ => iprop(False)))
  isplitl [HP Hpre Hret Hargs Hdst Hcont]
  · iapply (hbody γt γf F tid callers caller_fr cfr nb ub crp rp ap args crty st up) $$
      HP [] Hpre Hret Hargs Hdst [Hcont]
    · ipureintro; exact hp
    · iintro %up' %hexp Huw Hpool'
      ihave Huc := BI.and_elim_r $$ Hcont
      ihave ⟨%uwBb, %cth, %⟨hub_eq, hjmp⟩, Hk⟩ := Huc $$ %up' [] [Huw Hpool']
      · ipureintro; exact hexp
      · isplitl [Huw]; · iexact Huw
        iexact Hpool'
      iexists uwBb, cth
      isplitr [Hk]
      · ipureintro; exact ⟨hub_eq, hjmp⟩
      · iexact Hk
  · iframe Hframe Hp
    iintro %bb %th' _ _ _ Hfalse; iexfalso; iexact Hfalse

/-- Verify a `ldiverging_unwind_fn_wp` obligation by allocating a fresh empty `LLBCFrame κ γt γf`
    and entering `LCfgWP κ γt γf TermPost tid F (fun _ _ => False)` on the callee frame. -/
theorem ldiverging_unwind_fn_wp_of_LCfgWP {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (UwPost : LLBCThreadId → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset)
      (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
      (caller_fr callee_fr : StackFrame (BasicMem T))
      (next_block ub : Option BbName)
      (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty)) (callee_ret_ty : Ty)
      (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      ⌜st = .Enabled ∧
        func.locals.get func.ret = some callee_ret_ty ∧
        callee_fr.func = func ∧
        callee_fr.stack_pop_action = .BackToCaller next_block ub caller_ret_ptr ∧
        callee_fr.next_block = func.start ∧
        callee_fr.next_stmt = 0 ∧
        callee_fr.extra = () ∧
        List.Perm callee_fr.locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) ∧
        func.args.length = args.length ∧
        arg_ptrs.length = args.length ∧
        specMapSorted callee_fr.locals⌝ -∗
      Pre γt args -∗
      live_frame_ret_pts T pc.env callee_fr ret_ptr callee_ret_ty -∗
      live_frame_args_pts T pc.env callee_fr func.args arg_ptrs args -∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
      (∀ up',
        ⌜∃ p, up' = up ++ [p]⌝ -∗
        UwPost γt up' -∗
        NaPool γt F -∗
        ∃ uwBb caller_th',
          ⌜ub = some uwBb ∧
            ({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up' } :
              Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ ∗
          (live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
            threadWP pc.env TermPost tid caller_th')) -∗
      LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up }) :
    ⊢@{IProp GF} ldiverging_unwind_fn_wp pc TermPost func Pre UwPost := by
  iapply (ldiverging_unwind_fn_wp_of_LCfgWP_ctx κ TermPost func Pre UwPost iprop(True))
  · intro γt γf F tid callers caller_fr callee_fr next_block ub caller_ret_ptr ret_ptr arg_ptrs
      args callee_ret_ty st up
    iintro _
    iapply (hbody γt γf F tid callers caller_fr callee_fr next_block ub caller_ret_ptr ret_ptr
      arg_ptrs args callee_ret_ty st up)
  · itrivial

/-- `Terminator.Call ... (some nb) (some uwBb)` rule in `LCfgWP` using `lunwind_fn_spec`,
    handling both normal return (`nb`) and unwind return (`uwBb`) into `LCfgWP`. -/
theorem lcfg_call_unwind_uninit {pc : ProgCtx T} {sem : SemCtx T GF pc} (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb uwBb : BbName) (callee_fn : Function) (spec : LUnwindFnSpec GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) (some uwBb))
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty => iprop(
          ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
          LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self callee_expr
            (fun callee_val _ => iprop(
              ⌜(pc.env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
              LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
                (fun evalArgs => iprop(∃ callee_ret_ty,
                  ⌜Function.Wf T callee_fn pc.env.prog ∧
                    Function.localsValidSize T callee_fn = true ∧
                    caller_conv = callee_fn.calling_convention ∧
                    callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                    checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                    callee_fn.args.length = evalArgs.length ∧
                    (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                      ∃ aty, callee_fn.locals.get loc = some aty ∧
                        checkAbiCompatibility cty aty = .ret true ∧
                        cty.Wf T pc.env.prog)⌝ ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  lunwind_fn_spec pc TermPost callee_fn spec ∗
                  spec.Pre γt evalArgs ∗
                  ((∀ ret_val caller_th',
                      ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                      spec.Post γt (ret_val, callee_ret_ty) -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                      LCfgWP κ γt γf TermPost tid F exits caller_th') ∧
                    (∀ p caller_th',
                      ⌜({ self with unwind_payloads := up ++ [p] } :
                        Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ -∗
                      spec.UwPost γt (up ++ [p]) -∗
                      live_place_pts_uninit T pc.env ret_place (.own 1) callee_ret_ty -∗
                      LCfgWP κ γt γf TermPost tid F exits caller_th'))))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
  unfold LCfgWP
  iintro HP Hframe Hpool
  iapply (cfg_region_wp_call_unwind_live hwide pc.env TermPost tid _ callers caller_fr up
    blk callee_expr caller_conv arguments ret_expr nb uwBb callee_fn
    (fun args => iprop(spec.Pre γt args ∗ NaPool γt F))
    (fun rvt => iprop(spec.Post γt rvt ∗ NaPool γt F))
    (fun up' => iprop(spec.UwPost γt up' ∗ NaPool γt F))
    (iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ P))
    hbb hlen_stmts hterm)
  · iintro ⟨Hf, Hp, HP'⟩
    ihave Hstep := hstep $$ HP'
    ihave H1 := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hstep Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, ⟨%hal, %hmeta⟩, Huninit, Hvl⟩
    subst th1
    isplitl [Huninit]; · iexact Huninit
    iintro Huninit'
    ihave H2 := LValWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hvl Hf1 Hp1
    iapply wpi_wand $$ H2
    iintro %res2
    rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
    iintro ⟨%hth2, Hf2, Hp2, %hfn, Hargs⟩
    subst th2
    isplitr; · ipureintro; exact hfn
    ihave H3 := LArgListWP_elim κ γt γf (threadWP pc.env TermPost) tid $$ Hargs Hf2 Hp2
    iapply (evalArgsWP_mono (threadWP pc.env TermPost) tid pc.env arguments self
      (fun (evalArgs, th3) => iprop(⌜th3 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F ∗
        ∃ callee_ret_ty,
          ⌜Function.Wf T callee_fn pc.env.prog ∧
            Function.localsValidSize T callee_fn = true ∧
            caller_conv = callee_fn.calling_convention ∧
            callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
            checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
            callee_fn.args.length = evalArgs.length ∧
            (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
              ∃ aty, callee_fn.locals.get loc = some aty ∧
                checkAbiCompatibility cty aty = .ret true ∧
                cty.Wf T pc.env.prog)⌝ ∗
          listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
          lunwind_fn_spec pc TermPost callee_fn spec ∗
          spec.Pre γt evalArgs ∗
          ((∀ ret_val caller_th',
              ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
              spec.Post γt (ret_val, callee_ret_ty) -∗
              live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
              LCfgWP κ γt γf TermPost tid F exits caller_th') ∧
            (∀ p caller_th',
              ⌜({ self with unwind_payloads := up ++ [p] } :
                Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ -∗
              spec.UwPost γt (up ++ [p]) -∗
              live_place_pts_uninit T pc.env ret_place (.own 1) callee_ret_ty -∗
              LCfgWP κ γt γf TermPost tid F exits caller_th')))))
    isplitr [H3]
    · iintro %res3
      rcases res3 with ⟨evalArgs, th3⟩
      iintro ⟨%hth3, Hf3, Hp3, %callee_ret_ty, %hpure, Hvals, #Hspec, Hpre, Hconts⟩
      subst th3
      have hrp : ret_place = { ptr := ThinPointer.widen ret_place.ptr.thin_pointer none, aligned := true } := by
        rcases ret_place with ⟨⟨tp, md⟩, al⟩; dsimp only at hal hmeta; subst hal hmeta; rfl
      iexists callee_ret_ty, ret_place.ptr.thin_pointer, callers, caller_fr, up
      isplitr
      · ipureintro
        exact ⟨hpure.1, hpure.2.1, hpure.2.2.1, hpure.2.2.2.1, hpure.2.2.2.2.1,
          hpure.2.2.2.2.2.1, hpure.2.2.2.2.2.2, rfl, hrp⟩
      isplitl [Hvals]; · iexact Hvals
      isplitr [Hpre Huninit' Hf3 Hp3 Hconts]
      · iapply (lunwind_fn_spec_to_live pc TermPost callee_fn spec γt F); iexact Hspec
      isplitl [Hpre Hp3]
      · dsimp only
        isplitl [Hpre]
        · iexact Hpre
        · iexact Hp3
      isplitl [Huninit']
      · rw [← hrp]; iapply (live_place_pts_uninit_cast_abi pc.env ret_place (.own 1) ret_ty callee_ret_ty hpure.2.2.2.2.1); iexact Huninit'
      · isplit
        · iintro %rv %cth %hjmp ⟨Hpost, Hp_b⟩ Hpts_b
          ihave Hrc := BI.and_elim_l $$ Hconts
          ihave Hcfg := Hrc $$ %rv %cth [] Hpost [Hpts_b]
          · ipureintro; exact hjmp
          · rw [← hrp]; iexact Hpts_b
          ieval (unfold LCfgWP) at Hcfg; iapply Hcfg $$ Hf3 Hp_b
        · iintro %p %cth %hjmp ⟨Huw, Hp_b⟩ Hdst_b
          ihave Huc := BI.and_elim_r $$ Hconts
          ihave Hcfg := Huc $$ %p %cth [] Huw [Hdst_b]
          · ipureintro; exact hjmp
          · rw [← hrp]; iexact Hdst_b
          ieval (unfold LCfgWP) at Hcfg; iapply Hcfg $$ Hf3 Hp_b
    · iexact H3
  · inext; iframe Hframe Hpool HP

/-- Dest-deinit-first `Terminator.Call ... (some nb) (some uwBb)` rule in `LCfgWP` using
    `lunwind_fn_spec`. -/
theorem lcfg_call_unwind_live {pc : ProgCtx T} {sem : SemCtx T GF pc} (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb uwBb : BbName) (callee_fn : Function) (spec : LUnwindFnSpec GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) (some uwBb))
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
          ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
          live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
          LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self callee_expr
            (fun callee_val _ => iprop(
              ⌜(pc.env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
              LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
                (fun evalArgs => iprop(∃ callee_ret_ty,
                  ⌜Function.Wf T callee_fn pc.env.prog ∧
                    Function.localsValidSize T callee_fn = true ∧
                    caller_conv = callee_fn.calling_convention ∧
                    callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                    checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                    callee_fn.args.length = evalArgs.length ∧
                    (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                      ∃ aty, callee_fn.locals.get loc = some aty ∧
                        checkAbiCompatibility cty aty = .ret true ∧
                        cty.Wf T pc.env.prog)⌝ ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  lunwind_fn_spec pc TermPost callee_fn spec ∗
                  spec.Pre γt evalArgs ∗
                  ((∀ ret_val caller_th',
                      ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                      spec.Post γt (ret_val, callee_ret_ty) -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                      LCfgWP κ γt γf TermPost tid F exits caller_th') ∧
                    (∀ p caller_th',
                      ⌜({ self with unwind_payloads := up ++ [p] } :
                        Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ -∗
                      spec.UwPost γt (up ++ [p]) -∗
                      live_place_pts_uninit T pc.env ret_place (.own 1) callee_ret_ty -∗
                      LCfgWP κ γt γf TermPost tid F exits caller_th'))))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_call_unwind_uninit hwide κ γt γf TermPost tid exits callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr nb uwBb callee_fn spec P hbb hlen_stmts hterm ?_
  iintro HP
  ihave Hstep := hstep $$ HP
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hstep
  iintro %rp %rt ⟨%v_old, %halm, Hlive, Hk⟩
  isplitr; · ipureintro; exact halm
  isplitl [Hlive]; · iapply live_place_pts_to_uninit; iexact Hlive
  exact .rfl

/-- Diverging unwinding call (`Terminator.Call ... none (some uwBb)`) in `LCfgWP` using
    `ldiverging_unwind_fn_spec`. -/
theorem lcfg_call_unwind_diverging_uninit {pc : ProgCtx T} {sem : SemCtx T GF pc} (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (uwBb : BbName) (callee_fn : Function)
    (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (UwPost : LLBCThreadId → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr none (some uwBb))
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty => iprop(
          ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
          LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self callee_expr
            (fun callee_val _ => iprop(
              ⌜(pc.env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
              LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
                (fun evalArgs => iprop(∃ callee_ret_ty,
                  ⌜Function.Wf T callee_fn pc.env.prog ∧
                    Function.localsValidSize T callee_fn = true ∧
                    caller_conv = callee_fn.calling_convention ∧
                    callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                    checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                    callee_fn.args.length = evalArgs.length ∧
                    (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                      ∃ aty, callee_fn.locals.get loc = some aty ∧
                        checkAbiCompatibility cty aty = .ret true ∧
                        cty.Wf T pc.env.prog)⌝ ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  ldiverging_unwind_fn_spec pc TermPost callee_fn Pre UwPost ∗
                  Pre γt evalArgs ∗
                  (∀ p caller_th',
                    ⌜({ self with unwind_payloads := up ++ [p] } :
                      Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ -∗
                    UwPost γt (up ++ [p]) -∗
                    live_place_pts_uninit T pc.env ret_place (.own 1) callee_ret_ty -∗
                    LCfgWP κ γt γf TermPost tid F exits caller_th')))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
  unfold LCfgWP
  iintro HP Hframe Hpool
  iapply (cfg_region_wp_call_unwind_diverging_live hwide pc.env TermPost tid _ callers caller_fr up
    blk callee_expr caller_conv arguments ret_expr uwBb callee_fn
    (fun args => iprop(Pre γt args ∗ NaPool γt F))
    (fun up' => iprop(UwPost γt up' ∗ NaPool γt F))
    (iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ P))
    hbb hlen_stmts hterm)
  · iintro ⟨Hf, Hp, HP'⟩
    ihave Hstep := hstep $$ HP'
    ihave H1 := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hstep Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, ⟨%hal, %hmeta⟩, Huninit, Hvl⟩
    subst th1
    isplitl [Huninit]; · iexact Huninit
    iintro Huninit'
    ihave H2 := LValWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hvl Hf1 Hp1
    iapply wpi_wand $$ H2
    iintro %res2
    rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
    iintro ⟨%hth2, Hf2, Hp2, %hfn, Hargs⟩
    subst th2
    isplitr; · ipureintro; exact hfn
    ihave H3 := LArgListWP_elim κ γt γf (threadWP pc.env TermPost) tid $$ Hargs Hf2 Hp2
    iapply (evalArgsWP_mono (threadWP pc.env TermPost) tid pc.env arguments self
      (fun (evalArgs, th3) => iprop(⌜th3 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F ∗
        ∃ callee_ret_ty,
          ⌜Function.Wf T callee_fn pc.env.prog ∧
            Function.localsValidSize T callee_fn = true ∧
            caller_conv = callee_fn.calling_convention ∧
            callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
            checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
            callee_fn.args.length = evalArgs.length ∧
            (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
              ∃ aty, callee_fn.locals.get loc = some aty ∧
                checkAbiCompatibility cty aty = .ret true ∧
                cty.Wf T pc.env.prog)⌝ ∗
          listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
          ldiverging_unwind_fn_spec pc TermPost callee_fn Pre UwPost ∗
          Pre γt evalArgs ∗
          (∀ p caller_th',
            ⌜({ self with unwind_payloads := up ++ [p] } :
              Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ -∗
            UwPost γt (up ++ [p]) -∗
            live_place_pts_uninit T pc.env ret_place (.own 1) callee_ret_ty -∗
            LCfgWP κ γt γf TermPost tid F exits caller_th'))))
    isplitr [H3]
    · iintro %res3
      rcases res3 with ⟨evalArgs, th3⟩
      iintro ⟨%hth3, Hf3, Hp3, %callee_ret_ty, %hpure, Hvals, #Hspec, Hpre, Hcont⟩
      subst th3
      have hrp : ret_place = { ptr := ThinPointer.widen ret_place.ptr.thin_pointer none, aligned := true } := by
        rcases ret_place with ⟨⟨tp, md⟩, al⟩; dsimp only at hal hmeta; subst hal hmeta; rfl
      iexists callee_ret_ty, ret_place.ptr.thin_pointer, callers, caller_fr, up
      isplitr
      · ipureintro
        exact ⟨hpure.1, hpure.2.1, hpure.2.2.1, hpure.2.2.2.1, hpure.2.2.2.2.1,
          hpure.2.2.2.2.2.1, hpure.2.2.2.2.2.2, rfl, hrp⟩
      isplitl [Hvals]; · iexact Hvals
      isplitr [Hpre Huninit' Hf3 Hp3 Hcont]
      · iapply (ldiverging_unwind_fn_spec_to_live pc TermPost callee_fn Pre UwPost γt F); iexact Hspec
      isplitl [Hpre Hp3]
      · dsimp only
        isplitl [Hpre]
        · iexact Hpre
        · iexact Hp3
      isplitl [Huninit']
      · rw [← hrp]; iapply (live_place_pts_uninit_cast_abi pc.env ret_place (.own 1) ret_ty callee_ret_ty hpure.2.2.2.2.1); iexact Huninit'
      · iintro %p %cth %hjmp ⟨Huw, Hp_b⟩ Hdst_b
        ihave Hcfg := Hcont $$ %p %cth [] Huw [Hdst_b]
        · ipureintro; exact hjmp
        · rw [← hrp]; iexact Hdst_b
        ieval (unfold LCfgWP) at Hcfg; iapply Hcfg $$ Hf3 Hp_b
    · iexact H3
  · inext; iframe Hframe Hpool HP

/-- `LCfgWP` rule for `.Intrinsic .GetUnwindPayload [] ret_expr (some nb)`. -/
theorem lcfg_intrinsic_getUnwindPayload {pc : ProgCtx T} {sem : SemCtx T GF pc} (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (ret_expr : PlaceExpr) (nb : BbName)
    (ptr_ty : PtrType) (hwf_ptr : (Ty.Ptr ptr_ty).Wf T pc.env.prog)
    (hmeta : ptr_ty.metaKind = .None)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .GetUnwindPayload [] ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty =>
          iprop(∃ (payloadPtr : ThinPointer (BasicProvenance Unit)), ∃ th4,
            ⌜ret_ty = .Ptr ptr_ty ∧
              SpecList.last up = some payloadPtr ∧
              self.jumpToBlock nb = .ret th4 ∧
              th4.state = .Enabled⌝ ∗
            val_valid T pc.env (.Ptr (payloadPtr.widen none)) (.Ptr ptr_ty) ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) (.Ptr ptr_ty) ∗
            (live_place_pts T pc.env ret_place (.own 1) (.Ptr (payloadPtr.widen none)) (.Ptr ptr_ty) -∗
              LCfgWP κ γt γf TermPost tid F exits th4)))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP
  iintro HP Hframe Hpool
  iapply (cfg_region_wp_getUnwindPayload_live hwide pc.env TermPost tid _ callers fr up blk
    ret_expr nb ptr_ty hwf_ptr hmeta hblk heq hterm (iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ P)))
  · iintro ⟨Hf, Hp, HP'⟩
    ihave Hstep := hstep $$ HP'
    ihave H1 := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hstep Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, %payloadPtr, %th4, %hp, Hval, Huninit, Hcont⟩
    subst th1
    iexists payloadPtr, th4
    isplitr; · ipureintro; exact hp
    isplitl [Hval]; · iexact Hval
    isplitl [Huninit]; · iexact Huninit
    iintro Hpts
    ihave Hcfg := Hcont $$ Hpts
    ieval (unfold LCfgWP) at Hcfg
    iapply Hcfg $$ Hf1 Hp1
  · inext; iframe Hframe Hpool HP

/-- `LCfgWP` rule for `Terminator.StartUnwind unwind_payload unwind_block`. -/
theorem lcfg_startUnwind {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (unwind_payload : ValueExpr) (unwind_block : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .StartUnwind unwind_payload unwind_block) (P : IProp GF)
    (hval : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self unwind_payload
        (fun val ty => iprop(∃ (payloadPtr : Pointer (BasicProvenance Unit)), ∃ th2,
          ⌜val = .Ptr payloadPtr ∧ ty = .Ptr (.Raw .None) ∧
            ({ self with unwind_payloads := SpecList.push up payloadPtr.thin_pointer } :
              Thread (BasicMem T)).jumpToBlock unwind_block = .ret th2 ∧
            th2.state = .Enabled⌝ ∗
          LCfgWP κ γt γf TermPost tid F exits th2))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP
  iintro HP Hframe Hpool
  iapply (cfg_region_wp_startUnwind_live pc.env TermPost tid _ callers fr up blk
    unwind_payload unwind_block hblk heq hterm (iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ P)))
  · iintro ⟨Hf, Hp, HP'⟩
    ihave Hval := hval $$ HP'
    ihave H1 := LValWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hval Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨val, ty⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, %payloadPtr, %th2, %hp, Hcont⟩
    subst th1
    iexists payloadPtr, th2
    isplitr; · ipureintro; exact hp
    ieval (unfold LCfgWP) at Hcont
    iapply Hcont $$ Hf1 Hp1
  · inext; iframe Hframe Hpool HP

/-- `LCfgWP` rule for `Terminator.StopUnwind next_block`, popping `payloadPtr`. -/
theorem lcfg_stopUnwind {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (payloadPtr : ThinPointer (BasicProvenance Unit)) (blk : BasicBlock) (next_block : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .StopUnwind next_block) :
    ▷ LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr.jumpToBlock next_block], state := .Enabled, unwind_payloads := up } ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up ++ [payloadPtr] } := by
  unfold LCfgWP
  iintro Hcont Hframe Hpool
  iapply (cfg_region_wp_stopUnwind_live pc.env TermPost tid _ callers fr up payloadPtr blk next_block hblk heq hterm)
  inext
  iapply Hcont $$ Hframe Hpool

/-- `LCfgWP` rule for `Terminator.StopUnwind` when `unwind_payloads` is empty (UB). -/
theorem lcfg_stopUnwind_empty {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (blk : BasicBlock) (next_block : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .StopUnwind next_block) :
    ▷ TermPost (.Ub "StopUnwind: the payload stack is empty") ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := [] } := by
  unfold LCfgWP
  iintro Hterm _Hframe _Hpool
  iapply (cfg_region_wp_stopUnwind_empty_live pc.env TermPost tid _ callers fr blk next_block hblk heq hterm)
  iexact Hterm

/-- Callee-side `LCfgWP` teardown rule for `Terminator.ResumeUnwind`, consuming the callee's
    `LLBCFrame κ γt γf`, feeding `UwPost γt up ∗ NaPool γt F` and `live_place_pts_uninit` on the
    caller's return destination to the `lunwind_fn_wp` / `ldiverging_unwind_fn_wp` unwind
    continuation, extracting `ub = some uwBb`, and transitioning directly into `threadWP`. -/
theorem lcfg_unwind_fn_resumeUnwind {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
    (up_entry up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (next_block ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ret_ty : Ty) (UwPost : LLBCThreadId → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .ResumeUnwind)
    (hpop : fr.stack_pop_action = .BackToCaller next_block ub caller_ret_ptr)
    (hup : ∃ p, up = up_entry ++ [p]) :
    ▷ (listSep (live_local_slot_res T pc.env fr.func) fr.locals.entries ∗
        UwPost γt up ∗
        live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ∗
        (∀ up',
          ⌜∃ p, up' = up_entry ++ [p]⌝ -∗
          UwPost γt up' -∗
          NaPool γt F -∗
          ∃ uwBb caller_th',
            ⌜ub = some uwBb ∧
              ({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up' } :
                Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ ∗
            (live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
              threadWP pc.env TermPost tid caller_th'))) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP
  iintro Hpre _Hframe Hpool
  iapply (cfg_region_wp_unwind_fn_resumeUnwind_live pc.env TermPost tid _ callers caller_fr fr
    up_entry up blk next_block ub caller_ret_ptr callee_ret_ty
    (fun up' => iprop(UwPost γt up' ∗ NaPool γt F)) hblk heq hterm hpop hup)
  inext
  icases Hpre with ⟨Hlocs, Huw, Hdst, Hcont⟩
  isplitl [Hlocs]; · iexact Hlocs
  isplitl [Huw Hpool]
  · isplitl [Huw]
    · iexact Huw
    · iexact Hpool
  isplitl [Hdst]; · iexact Hdst
  iintro %up' %hexp ⟨Huw', Hpool'⟩
  iapply Hcont $$ %up' [] Huw' Hpool'
  ipureintro; exact hexp

/-- `LCfgWP` rule for `Terminator.ResumeUnwind` when `on_unwind = some uwBb`. -/
theorem lcfg_resumeUnwind_goto {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T)) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : Option BbName) (uwBb : BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .ResumeUnwind)
    (hpop : fr.stack_pop_action = .BackToCaller nb (some uwBb) caller_ret_ptr) :
    ▷ (listSep (live_local_slot_res T pc.env fr.func) fr.locals.entries ∗
        LCfgWP κ γt γf TermPost tid F exits
          { stack := callers ++ [caller_fr.jumpToBlock uwBb], state := .Enabled, unwind_payloads := up }) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP
  iintro Hpre Hframe Hpool
  iapply (cfg_region_wp_resumeUnwind_goto_live pc.env TermPost tid _ caller_fr fr callers up blk nb uwBb
    caller_ret_ptr hblk heq hterm hpop)
  inext
  icases Hpre with ⟨Hlocs, Hcont⟩
  isplitl [Hlocs]; · iexact Hlocs
  iapply Hcont $$ Hframe Hpool

/-- `LCfgWP` rule for `Terminator.ResumeUnwind` when `on_unwind = none` (UB). -/
theorem lcfg_resumeUnwind_abort {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .ResumeUnwind)
    (hpop : fr.stack_pop_action = .BackToCaller nb none caller_ret_ptr) :
    ▷ (listSep (live_local_slot_res T pc.env fr.func) fr.locals.entries ∗
        TermPost (.Ub "unwinding from a function where the caller did not specify an unwind_block")) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP
  iintro Hpre _Hframe _Hpool
  iapply (cfg_region_wp_resumeUnwind_abort_live pc.env TermPost tid _ callers fr up blk nb caller_ret_ptr
    hblk heq hterm hpop); iexact Hpre

/-- `LCfgWP` rule for `Terminator.ResumeUnwind` at `.BottomOfStack` (UB). -/
theorem lcfg_resumeUnwind_bottom {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .ResumeUnwind)
    (hpop : fr.stack_pop_action = .BottomOfStack) :
    ▷ (listSep (live_local_slot_res T pc.env fr.func) fr.locals.entries ∗
        TermPost (.Ub "the function at the bottom of the stack must not unwind")) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP
  iintro Hpre _Hframe _Hpool
  iapply (cfg_region_wp_resumeUnwind_bottom_live pc.env TermPost tid _ callers fr up blk
    hblk heq hterm hpop); iexact Hpre

/-- Polymorphic `TermInst` wrapper for `.StartUnwind`. -/
theorem lcfg_poly_startUnwind {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) {tbl : MonoTables} {payload : PolyValueExpr} {ub : Nat} {mTerm : Terminator}
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv (.StartUnwind payload ub) mTerm)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = mTerm) (P : IProp GF)
    (hval : ∀ (mPay : ValueExpr),
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv payload mPay →
      P ⊢@{IProp GF}
        let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mPay
          (fun val ty => iprop(∃ (payloadPtr : Pointer (BasicProvenance Unit)), ∃ th2,
            ⌜val = .Ptr payloadPtr ∧ ty = .Ptr (.Raw .None) ∧
              ({ self with unwind_payloads := SpecList.push up payloadPtr.thin_pointer } :
                Thread (BasicMem T)).jumpToBlock ⟨mkName ub⟩ = .ret th2 ∧
              th2.state = .Enabled⌝ ∗
            LCfgWP κ γt γf TermPost tid F exits th2))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases hterm_inst with
  | startUnwind _ _ mPay hpay =>
    exact lcfg_startUnwind κ γt γf TermPost tid exits callers fr up blk mPay ⟨mkName ub⟩
      hblk heq hterm P (hval mPay hpay)

/-- Polymorphic `TermInst` wrapper for `.StopUnwind`. -/
theorem lcfg_poly_stopUnwind {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (payloadPtr : ThinPointer (BasicProvenance Unit))
    (blk : BasicBlock) {tbl : MonoTables} {nb : Nat} {mTerm : Terminator}
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv (.StopUnwind nb) mTerm)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = mTerm) :
    ▷ LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr.jumpToBlock ⟨mkName nb⟩], state := .Enabled, unwind_payloads := up } ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up ++ [payloadPtr] } := by
  cases hterm_inst with
  | stopUnwind _ =>
    exact lcfg_stopUnwind κ γt γf TermPost tid exits callers fr up payloadPtr blk ⟨mkName nb⟩ hblk heq hterm

/-- Polymorphic `TermInst` wrapper for `.ResumeUnwind` (`on_unwind = some uwBb`). -/
theorem lcfg_poly_resumeUnwind_goto {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T)) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) {tbl : MonoTables} (nb : Option BbName) (uwBb : BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) {mTerm : Terminator}
    (hterm_inst : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv .ResumeUnwind mTerm)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = mTerm)
    (hpop : fr.stack_pop_action = .BackToCaller nb (some uwBb) caller_ret_ptr) :
    ▷ (listSep (live_local_slot_res T pc.env fr.func) fr.locals.entries ∗
        LCfgWP κ γt γf TermPost tid F exits
          { stack := callers ++ [caller_fr.jumpToBlock uwBb], state := .Enabled, unwind_payloads := up }) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  cases hterm_inst with
  | resumeUnwind =>
    exact lcfg_resumeUnwind_goto κ γt γf TermPost tid exits caller_fr fr callers up blk nb uwBb caller_ret_ptr
      hblk heq hterm hpop

end UnwindLCfgWP

end LLBC
