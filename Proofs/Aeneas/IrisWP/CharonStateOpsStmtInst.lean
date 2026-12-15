/-
  Phase-2 Concrete Instantiation of `StmtStateOps` over `CharonDestPre`,
  `CharonSimInvPending`, & `CharonExtPinExprStable`
  (`Aeneas.IrisWP.CharonStateOpsStmtInst`, Wave-3C `M59`).

  Target module path: `Proofs.Aeneas.IrisWP.CharonStateOpsStmtInst`
  Imports: `Proofs.Aeneas.IrisWP.CharonStateOpsStmtCore`

  Provides:
  - **Section 2**: Concrete Proofs of all 10 `StmtStateOps` Methods (`hargCount`, `ret_slot_ptr`,
      `local_info_ok`, `storageLive_extra_acc`, `storageDead_extra_acc`, `setDiscriminant_acc`,
      `assign_simple_uninit_acc`, `assign_boxDerefTransmute_stmt`, `assign_boxAdt_slice_stmt`,
      `extract_return_slots`, `deinit_place_stmt`) and `mkStmtStateOps` (`0` `CharonValWit`).
  - **Section 3**: Silent Kernel Sanity Canaries (`0` banned tokens, zero placeholders).
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsStmtCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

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
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 2: Concrete `StmtStateOps` Field Implementations & `mkStmtStateOps` -/

section StmtStateOpsImpl

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

private theorem cssi_erased_locals_frame_mfn
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ctx.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ctx.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) {fr fr' : StackFrame (BasicMem T)}
    (F_loc : LocalId → BorShrFracMap) (llbcLoc : LocalId → LLBCVal)
    (Ω : SymState) {loc : LocalId} {pty_loc : PolyTyId}
    (hmem_loc : (loc, pty_loc) ∈ ctx.pf.locals)
    (hfn' : fr'.func = ctx.mfn)
    (hpres : ∀ z : LocalName, z ≠ ⟨mkName loc⟩ → fr'.locals.get z = fr.locals.get z) :
    ([∗list] p ∈ (Ω.locals.erase loc).toList,
      OwnLocalSlot sc.env L Γ Γ_symB S γt γf fr
        sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc p.1 p.2) ⊢@{IProp GF}
      ([∗list] p ∈ (Ω.locals.erase loc).toList,
        OwnLocalSlot sc.env L Γ Γ_symB S γt γf fr'
          sc.localTy? sc.localPty? sc.argCount
          (fun y => if y = loc then BorShrFracMap.empty else F_loc y) sc.dropRoot?
          (fun y => if y = loc then .bot else llbcLoc y) p.1 p.2) := by
  apply BigSepL.bigSepL_mono
  intro _ ⟨y, s⟩ hmem
  have hmem' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
  rw [Std.ExtTreeMap.getElem?_erase] at hmem'
  by_cases hyx : y = loc
  · subst hyx; simp at hmem'
  · refine (cssi_ownLocalSlot_frame_mfn hwf hdropArg L Γ Γ_symB S γt γf F_loc llbcLoc s
      hmem_loc hyx hfn' hpres).trans ?_
    simp only [hyx, ↓reduceIte]
    exact .rfl

private theorem cssi_erased_locals_frame_mfn_keepF
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ctx.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ctx.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) {fr fr' : StackFrame (BasicMem T)}
    (F_loc : LocalId → BorShrFracMap) (llbcLoc : LocalId → LLBCVal)
    (Ω : SymState) {loc : LocalId} {pty_loc : PolyTyId}
    (hmem_loc : (loc, pty_loc) ∈ ctx.pf.locals)
    (hfn' : fr'.func = ctx.mfn)
    (hpres : ∀ z : LocalName, z ≠ ⟨mkName loc⟩ → fr'.locals.get z = fr.locals.get z) :
    ([∗list] p ∈ (Ω.locals.erase loc).toList,
      OwnLocalSlot sc.env L Γ Γ_symB S γt γf fr
        sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc p.1 p.2) ⊢@{IProp GF}
      ([∗list] p ∈ (Ω.locals.erase loc).toList,
        OwnLocalSlot sc.env L Γ Γ_symB S γt γf fr'
          sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot?
          (fun y => if y = loc then .bot else llbcLoc y) p.1 p.2) := by
  apply BigSepL.bigSepL_mono
  intro _ ⟨y, s⟩ hmem
  have hmem' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
  rw [Std.ExtTreeMap.getElem?_erase] at hmem'
  by_cases hyx : y = loc
  · subst hyx; simp at hmem'
  · refine (cssi_ownLocalSlot_frame_mfn hwf hdropArg L Γ Γ_symB S γt γf F_loc llbcLoc s
      hmem_loc hyx hfn' hpres).trans ?_
    simp only [hyx, ↓reduceIte]
    exact .rfl

theorem cssi_ret_slot_ptr
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (hret0 : (Ω.getLocal? 0).isSome = true) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      (∃ ret_ptr : ThinPointer (BasicProvenance Unit),
        ⌜fr.locals.get { raw := mkName 0 } = some ret_ptr⌝) ∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook := by
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hst, Hpool, Hext⟩
  icases (CharonStateInterp_elim (fun _ => .rfl)) $$ Hst with ⟨%wit, Hbody⟩
  unfold CharonStateInterpBody at Hbody
  icases Hbody with ⟨%hwfΩ, %hcoh, %hinj, %hextra, #Hsglob, Hloc, Han, Hpoly, HanMut,
    #Hbdp, Hdag, Hshr, Hbag, Hled, Habs, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  obtain ⟨slot0, hget0⟩ := Option.isSome_iff_exists.mp hret0
  icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
    sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hget0).mp $$ Hloc with ⟨H0, Hrest⟩
  have ⟨τ₀, hty₀⟩ := hwf.retLocalTy_some
  have info0 := hwf.localInfo 0 τ₀ hty₀
  have hpty₀ : sc.localPty? 0 = some info0.pty := hwf.pfLocals_localPty 0 info0.pty info0.hmemPf
  have hret_ptr :
      OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
        sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc 0 slot0 ⊢@{IProp GF}
      (∃ ret_ptr : ThinPointer (BasicProvenance Unit),
        ⌜fr.locals.get { raw := mkName 0 } = some ret_ptr⌝) ∗
      OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
        sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc 0 slot0 := by
    cases slot0 with
    | live v0 =>
      rw [OwnLocalSlot_live_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
        sc.argCount wit.F_loc wit.llbcLoc (Or.inl (by decide)) hty₀ hpty₀ v0]
      iintro ⟨%id, %ba, %sz, %al, %rty, %hm, #Hlp, Hown, Hfrac⟩
      iunfold localPlace at Hlp
      icases Hlp with ⟨%⟨_, hfl⟩, _⟩
      isplitr; · iexists { addr := ba, provenance := some (id, ()) }; ipureintro; exact hfl
      iexists id, ba, sz, al, rty; isplitr; · ipureintro; exact hm
      isplitr; · iexact Hlp
      iframe Hown Hfrac
    | dead τ_d =>
      rw [OwnLocalSlot_dead_prealloc_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
        wit.F_loc wit.llbcLoc (Or.inl (by decide)) hty₀ hpty₀ (by simp) τ_d]
      iintro ⟨%hbot, %id, %ba, %sz, %al, %rty, %hm, #Hlp, Hown⟩
      iunfold localPlace at Hlp
      icases Hlp with ⟨%⟨_, hfl⟩, _⟩
      isplitr; · iexists { addr := ba, provenance := some (id, ()) }; ipureintro; exact hfl
      isplitr; · ipureintro; exact hbot
      iexists id, ba, sz, al, rty; isplitr; · ipureintro; exact hm
      isplitr; · iexact Hlp
      iexact Hown
  icases hret_ptr $$ H0 with ⟨⟨%ret_ptr, %hget_fr⟩, H0'⟩
  ihave Hloc' := (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
    sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hget0).mpr $$ [H0' Hrest]
  · iframe H0' Hrest
  isplitr; · iexists ret_ptr; ipureintro; exact hget_fr
  isplitr; · ipureintro; exact hNoUb
  isplitl [Hloc' Han Hpoly HanMut Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hret]
  · iapply (CharonStateInterp_intro wit)
    unfold CharonStateInterpBody
    isplitr; · ipureintro; exact hwfΩ
    isplitr; · ipureintro; exact hcoh
    isplitr; · ipureintro; exact hinj
    isplitr; · ipureintro; exact hextra
    iframe Hsglob Hloc' Han Hpoly HanMut Hbdp Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hlb Hret
  · iframe Hpool Hext

theorem cssi_local_info_ok
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ctx.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ctx.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (loc : LocalId) (τ : SymTy)
    (hloc : Ω.getLocal? loc = some (.dead τ) ∨ (∃ v, Ω.getLocal? loc = some (.live v))) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      ⌜∃ pty rty sz al,
        (loc, pty) ∈ ctx.pf.locals ∧
        ctx.κ.resolvePoly? pty false 64 = .ok rty ∧
        rty.ty.layout? T = some (.Sized sz al) ∧
        rty.ty.Wf T pc.env.prog ∧
        ctx.mfn.locals.get ⟨mkName loc⟩ = some rty.ty⌝ ∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook := by
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hst, Hpool, Hext⟩
  icases (CharonStateInterp_elim (fun _ => .rfl)) $$ Hst with ⟨%wit, Hbody⟩
  unfold CharonStateInterpBody at Hbody
  icases Hbody with ⟨%hwfΩ, %hcoh, %hinj, %hextra, #Hsglob, Hloc, Han, Hpoly, HanMut,
    #Hbdp, Hdag, Hshr, Hbag, Hled, Habs, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  icases cssi_ownLocalSlots_domain hwf hdropArg wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
    wit.F_loc wit.llbcLoc Ω $$ Hloc with ⟨%hdom, Hloc'⟩
  have ⟨τ_y, _, hty_y, _, _⟩ := hdom loc _ (hloc.elim (fun h => h) (fun ⟨v, h⟩ => h))
  have info := hwf.localInfo loc τ_y hty_y
  isplitr
  · ipureintro; exact ⟨info.pty, info.rty, info.sz, info.al, info.hmemPf, info.hres, info.hlay, info.hwf, info.hmfn⟩
  isplitr; · ipureintro; exact hNoUb
  isplitl [Hloc' Han Hpoly HanMut Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hret]
  · iapply (CharonStateInterp_intro wit)
    unfold CharonStateInterpBody
    isplitr; · ipureintro; exact hwfΩ
    isplitr; · ipureintro; exact hcoh
    isplitr; · ipureintro; exact hinj
    isplitr; · ipureintro; exact hextra
    iframe Hsglob Hloc' Han Hpoly HanMut Hbdp Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hlb Hret
  · iframe Hpool Hext

theorem cssi_storageLive_extra_acc
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ctx.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ctx.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {loc : LocalId} {τ_d : SymTy} {pty : PolyTyId} {rty : ResolvedTy} {sz : Size} {al : Align}
    (hgt : loc > ctx.sb.argCount)
    (hdead : Ω.getLocal? loc = some (.dead τ_d) ∨ Ω.getLocal? loc = some (.live (.bot τ_d)))
    (hmem : (loc, pty) ∈ ctx.pf.locals)
    (hres : ctx.κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al)) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      ((⌜fr.locals.get ⟨mkName loc⟩ = none⌝ ∗
        (∀ (id : AllocId) (ba : Address) (fr' : StackFrame (BasicMem T)),
          ⌜0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            fr'.func = ctx.mfn ∧
            fr'.locals = fr.locals.insertOnly ⟨mkName loc⟩ { addr := ba, provenance := some (id, ()) } ∧
            (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y)⌝ -∗
          localPlace T fr' loc id ba rty.ty sz al -∗
          locOwn (GF := GF) ci.γf (.alloc id) pty .bot -∗
          LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
            (CharonSimInv sc ci TermPost extPin fr' (Ω.storageLive loc τ_d) env_exec extPinHook))) ∨
       (∃ (old_id : AllocId) (old_ba : Address),
          localPlace T fr loc old_id old_ba rty.ty sz al ∗
          locOwn (GF := GF) ci.γf (.alloc old_id) pty .bot ∗
          (∀ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit))
             (fr' : StackFrame (BasicMem T)),
            ⌜new_ptr.provenance = some (new_id, ()) ∧
              0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
              SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
              fr'.func = ctx.mfn ∧
              fr'.locals = fr.locals.insertOnly ⟨mkName loc⟩ new_ptr ∧
              (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y)⌝ -∗
            localPlace T fr' loc new_id new_ptr.addr rty.ty sz al -∗
            locOwn (GF := GF) ci.γf (.alloc new_id) pty .bot -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInv sc ci TermPost extPin fr' (Ω.storageLive loc τ_d) env_exec extPinHook)))) := by
  have hgt_sc : loc > sc.argCount := hwf.hargCount ▸ hgt
  have hns : Bool.or (loc == 0) (decide (loc ≤ sc.argCount)) = false := by
    have h1 : loc ≠ 0 := by omega
    have h2 : ¬ (loc ≤ sc.argCount) := by omega
    simp [h1, h2]
  have hpty_sc : sc.localPty? loc = some pty := hwf.pfLocals_localPty loc pty hmem
  have hres_sc : sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty := by rw [hwf.hκ]; exact hres
  have hndg : loc ≠ 1 ∨ sc.dropRoot? = none := by
    cases hdr : sc.dropRoot? with
    | none => exact Or.inr rfl
    | some cfg => exact Or.inl (by have := (hdropArg cfg hdr).1; omega)
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hst, Hpool, Hext⟩
  icases (CharonStateInterp_elim (fun _ => .rfl)) $$ Hst with ⟨%wit, Hbody⟩
  unfold CharonStateInterpBody at Hbody
  icases Hbody with ⟨%hwfΩ, %hcoh, %hinj,
    %⟨hwire, hpin, huns, hleaf, hqret, hls, has, hsbf, hfaf, hextP⟩,
    #Hsglob, Hloc, Han, Hpoly, HanMut, #Hbdp, Hdag, Hshr, Hbag, Hled, Habs, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  icases cssi_ownLocalSlots_domain hwf hdropArg wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
    wit.F_loc wit.llbcLoc Ω $$ Hloc with ⟨%hdom, Hloc⟩
  have hwf₂ : StateWF krate sc.opaqueAdts sc.ext (Ω.storageLive loc τ_d) :=
    StateWF.storageLive_dead_or_bot hwfΩ hdead
  rcases hdead with hd | hb
  · obtain ⟨τ_x, _, hty_x, _, _⟩ := hdom loc _ hd
    icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
      sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hd).mp $$ Hloc
      with ⟨Hslot, Hrest⟩
    rw [OwnLocalSlot_dead_unalloc_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
      wit.F_loc wit.llbcLoc hndg hty_x hpty_sc hns τ_d]
    icases Hslot with %⟨_hbot, hnone⟩
    ileft
    isplitr; · ipureintro; exact hnone
    iintro %id %ba %fr' %⟨hpos, hal, hinb, hfn', _, hne_loc⟩ #Hlp' Hown'
    ihave Hrest' := cssi_erased_locals_frame_mfn hwf hdropArg wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf
      wit.F_loc wit.llbcLoc Ω hmem hfn' hne_loc $$ Hrest
    let F_loc' := fun y => if y = loc then BorShrFracMap.empty else wit.F_loc y
    let llbcLoc' := fun y => if y = loc then .bot else wit.llbcLoc y
    ihave Hloc_new := (OwnLocalSlots_update_of_erased sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr'
      sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω (.live (.bot τ_d)) hd).1 $$ [Hrest' Hown']
    · isplitr [Hrest']
      · rw [OwnLocalSlot_live_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr'
          sc.argCount F_loc' llbcLoc' hndg hty_x hpty_sc (.bot τ_d)]
        iexists id, ba, sz, al, rty
        isplitr; · ipureintro; exact ⟨hres_sc, hlay, hpos, hal, hinb⟩
        isplitr; · iexact Hlp'
        isplitl [Hown']; · simp only [llbcLoc', ↓reduceIte]; iexact Hown'
        iapply (OwnValLoanFrac_bot_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (F_loc' loc) τ_d τ_x (llbcLoc' loc)).mpr
        ipureintro; simp [llbcLoc']
      · iexact Hrest'
    ihave #Hbdp' := cssi_boxDerefPtrCoherence_storageLive hwf hdom (Or.inl hd) hmem hfn' hne_loc $$ Hbdp
    have hcongr_llbc : BoxDerefPtrCoherence sc.env fr' sc.localPty? wit.llbcLoc wit.llbcAnon (Ω.storageLive loc τ_d) ⊢@{IProp GF}
        BoxDerefPtrCoherence sc.env fr' sc.localPty? llbcLoc' wit.llbcAnon (Ω.storageLive loc τ_d) := by
      unfold BoxDerefPtrCoherence
      iintro ⟨%hal_b, #Hlist_b⟩
      isplitr; · ipureintro; exact hal_b
      apply BigSepL.bigSepL_mono; intro _ bp _
      unfold BoxDerefPtrTargetCoh
      iintro ⟨%hb, %in_b, %p_h, %in_v, %⟨hres_b, hrd_b, hll_b, hraw_b⟩, #Hbak_b⟩
      have hhb_ne : ∀ C₀, hb ≠ .localHole loc C₀ := fun C₀ he => by
        subst he; simp only [SymHole.read?, SymState.storageLive_getLocal?_self] at hrd_b
        cases C₀ <;> simp [SymValCtx.extract?] at hrd_b
      have hll_b' : holeLLBCVal? llbcLoc' wit.llbcAnon hb = some (.box p_h in_v) := by
        cases hb with | anonHole _ _ => exact hll_b | localHole y Cy =>
          have hy : y ≠ loc := fun he => hhb_ne Cy (by rw [he])
          simpa [holeLLBCVal?, llbcLoc', hy] using hll_b
      have hraw_b' : ∀ h_src it, h_src.read? (Ω.storageLive loc τ_d) = some (.boxDerefPtr bp it) →
          holeLLBCVal? llbcLoc' wit.llbcAnon h_src = some (.rawPtr p_h.ptr) := fun h_src it hrs => by
        cases h_src with | anonHole _ _ => exact hraw_b _ it hrs | localHole y Cy =>
          by_cases hyx : y = loc
          · subst hyx; simp only [SymHole.read?, SymState.storageLive_getLocal?_self] at hrs
            cases Cy <;> simp [SymValCtx.extract?] at hrs
          · simpa [holeLLBCVal?, llbcLoc', hyx] using hraw_b _ it hrs
      iexists hb, in_b, p_h, in_v
      isplitr; · ipureintro; exact ⟨hres_b, hrd_b, hll_b', hraw_b'⟩
      iexact Hbak_b
    ihave #Hbdp'' := hcongr_llbc $$ Hbdp'
    iapply LUpd1_of_fupd; imodintro
    isplitr; · ipureintro; exact hNoUb
    isplitl [Hloc_new Han Hpoly HanMut Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hret]
    · iapply (cssc_storageLive_repack ci.γt ci.γf fr' env_exec wit hstab hwfΩ hwf₂
        hd trivial (fun _ _ => rfl) hcoh hinj hwire hpin huns hleaf
        hqret hls has hsbf hfaf hextP)
        $$ Hsglob Hloc_new Han Hpoly HanMut Hbdp'' Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hlb Hret
    · iframe Hpool Hext
  · obtain ⟨τ_x, _, hty_x, _, _⟩ := hdom loc _ hb
    icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
      sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hb).mp $$ Hloc
      with ⟨Hslot, Hrest⟩
    rw [OwnLocalSlot_live_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
      sc.argCount wit.F_loc wit.llbcLoc hndg hty_x hpty_sc (.bot τ_d)]
    icases Hslot with ⟨%old_id, %old_ba, %sz', %al', %rty', %⟨hres', hlay', hpos', hal', hinb'⟩, #Hlp_old, Hown_old, Hfrac_old⟩
    have rfl_rty : rty' = rty := Exceptional.ok.inj (hres'.symm.trans hres_sc)
    subst rfl_rty
    have hlay_eq : some (LayoutStrategy.Sized sz' al') = some (LayoutStrategy.Sized sz al) := hlay'.symm.trans hlay
    injection hlay_eq with hls; injection hls with rfl_sz rfl_al; subst rfl_sz rfl_al
    icases (OwnValLoanFrac_bot_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_loc loc) τ_d τ_x (wit.llbcLoc loc)).mp $$ Hfrac_old with %hll_bot
    rw [hll_bot] at Hown_old
    iright
    iexists old_id, old_ba
    isplitr; · iexact Hlp_old
    isplitl [Hown_old]; · iexact Hown_old
    iintro %new_id %new_ptr %fr' %⟨hnp, hpos, hal, hinb, hfn', _, hne_loc⟩ #Hlp' Hown'
    ihave Hrest' := cssi_erased_locals_frame_mfn hwf hdropArg wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf
      wit.F_loc wit.llbcLoc Ω hmem hfn' hne_loc $$ Hrest
    let F_loc' := fun y => if y = loc then BorShrFracMap.empty else wit.F_loc y
    let llbcLoc' := fun y => if y = loc then .bot else wit.llbcLoc y
    ihave Hloc_new := (OwnLocalSlots_update_of_erased sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr'
      sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω (.live (.bot τ_d)) hb).1 $$ [Hrest' Hown']
    · isplitr [Hrest']
      · rw [OwnLocalSlot_live_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr'
          sc.argCount F_loc' llbcLoc' hndg hty_x hpty_sc (.bot τ_d)]
        iexists new_id, new_ptr.addr, sz', al', rty'
        isplitr; · ipureintro; exact ⟨hres_sc, hlay, hpos, hal, hinb⟩
        isplitr; · iexact Hlp'
        isplitl [Hown']; · simp only [llbcLoc', ↓reduceIte]; iexact Hown'
        iapply (OwnValLoanFrac_bot_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (F_loc' loc) τ_d τ_x (llbcLoc' loc)).mpr
        ipureintro; simp [llbcLoc']
      · iexact Hrest'
    ihave #Hbdp' := cssi_boxDerefPtrCoherence_storageLive hwf hdom (Or.inr hb) hmem hfn' hne_loc $$ Hbdp
    have hcongr_llbc : BoxDerefPtrCoherence sc.env fr' sc.localPty? wit.llbcLoc wit.llbcAnon (Ω.storageLive loc τ_d) ⊢@{IProp GF}
        BoxDerefPtrCoherence sc.env fr' sc.localPty? llbcLoc' wit.llbcAnon (Ω.storageLive loc τ_d) := by
      unfold BoxDerefPtrCoherence
      iintro ⟨%hal_b, #Hlist_b⟩
      isplitr; · ipureintro; exact hal_b
      apply BigSepL.bigSepL_mono; intro _ bp _
      unfold BoxDerefPtrTargetCoh
      iintro ⟨%hb_e, %in_b, %p_h, %in_v, %⟨hres_b, hrd_b, hll_b, hraw_b⟩, #Hbak_b⟩
      have hhb_ne : ∀ C₀, hb_e ≠ .localHole loc C₀ := fun C₀ he => by
        subst he; simp only [SymHole.read?, SymState.storageLive_getLocal?_self] at hrd_b
        cases C₀ <;> simp [SymValCtx.extract?] at hrd_b
      have hll_b' : holeLLBCVal? llbcLoc' wit.llbcAnon hb_e = some (.box p_h in_v) := by
        cases hb_e with | anonHole _ _ => exact hll_b | localHole y Cy =>
          have hy : y ≠ loc := fun he => hhb_ne Cy (by rw [he])
          simpa [holeLLBCVal?, llbcLoc', hy] using hll_b
      have hraw_b' : ∀ h_src it, h_src.read? (Ω.storageLive loc τ_d) = some (.boxDerefPtr bp it) →
          holeLLBCVal? llbcLoc' wit.llbcAnon h_src = some (.rawPtr p_h.ptr) := fun h_src it hrs => by
        cases h_src with | anonHole _ _ => exact hraw_b _ it hrs | localHole y Cy =>
          by_cases hyx : y = loc
          · subst hyx; simp only [SymHole.read?, SymState.storageLive_getLocal?_self] at hrs
            cases Cy <;> simp [SymValCtx.extract?] at hrs
          · simpa [holeLLBCVal?, llbcLoc', hyx] using hraw_b _ it hrs
      iexists hb_e, in_b, p_h, in_v
      isplitr; · ipureintro; exact ⟨hres_b, hrd_b, hll_b', hraw_b'⟩
      iexact Hbak_b
    ihave #Hbdp'' := hcongr_llbc $$ Hbdp'
    iapply LUpd1_of_fupd; imodintro
    isplitr; · ipureintro; exact hNoUb
    isplitl [Hloc_new Han Hpoly HanMut Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hret]
    · iapply (cssc_storageLive_repack ci.γt ci.γf fr' env_exec wit hstab hwfΩ hwf₂
        hb (by simp [SymVal.isPlainOrBot]) (fun _ _ => rfl) hcoh hinj hwire hpin huns hleaf
        hqret hls has hsbf hfaf hextP)
        $$ Hsglob Hloc_new Han Hpoly HanMut Hbdp'' Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hlb Hret
    · iframe Hpool Hext

theorem cssi_storageDead_extra_acc
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ctx.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ctx.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (fr : StackFrame (BasicMem T)) (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    {loc : LocalId} {τ : SymTy} {pty : PolyTyId} {rty : ResolvedTy} {sz : Size} {al : Align}
    (hgt : loc > ctx.sb.argCount)
    (hbox : noAliasedBoxDerefPtr Ω (.ofLocal loc) = true)
    (hty : Ω.localSymTy? loc = some τ)
    (hdead : Ω.storageDead loc τ = some Ω₁)
    (hmem : (loc, pty) ∈ ctx.pf.locals)
    (hres : ctx.κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al)) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (((⌜fr.locals.get ⟨mkName loc⟩ = none⌝ ∗
          CharonSimInv sc ci TermPost extPin fr Ω₁ env_exec extPinHook) ∨
         (∃ (id : AllocId) (ba : Address) (v : LLBCVal),
            localPlace T fr loc id ba rty.ty sz al ∗
            locOwn (GF := GF) ci.γf (.alloc id) pty v ∗
            (ownValPlace ctx.κ ci.γt (stackPlace id ba) pty v ==∗
              live_place_pts_uninit T pc.env (stackPlace id ba) (.own 1) rty.ty) ∗
            (∀ (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
               (fr' : StackFrame (BasicMem T)),
              ⌜fr.locals.remove ⟨mkName loc⟩ = (some { addr := ba, provenance := some (id, ()) }, locals') ∧
                locals'.get ⟨mkName loc⟩ = none ∧
                (∀ y, y ≠ ⟨mkName loc⟩ → locals'.get y = fr.locals.get y) ∧
                fr'.func = ctx.mfn ∧ fr'.locals = locals'⌝ -∗
              LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
                (CharonSimInv sc ci TermPost extPin fr' Ω₁ env_exec extPinHook))))) := by
  have hgt_sc : loc > sc.argCount := hwf.hargCount ▸ hgt
  have hns : Bool.or (loc == 0) (decide (loc ≤ sc.argCount)) = false := by
    have h1 : loc ≠ 0 := by omega
    have h2 : ¬ (loc ≤ sc.argCount) := by omega
    simp [h1, h2]
  have hpty_sc : sc.localPty? loc = some pty := hwf.pfLocals_localPty loc pty hmem
  have hres_sc : sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty := by rw [hwf.hκ]; exact hres
  have hndg : loc ≠ 1 ∨ sc.dropRoot? = none := by
    cases hdr : sc.dropRoot? with
    | none => exact Or.inr rfl
    | some cfg => exact Or.inl (by have := (hdropArg cfg hdr).1; omega)
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hst, Hpool, Hext⟩
  icases (CharonStateInterp_elim (fun _ => .rfl)) $$ Hst with ⟨%wit, Hbody⟩
  rcases SymState.storageDead_eq_some_cases hdead with ⟨τ₀, hd, rfl⟩ | ⟨v_loc, hget, hpl, rfl⟩ | ⟨v_loc, u, Ω_mid, hget, hnp, hno, ha, rfl⟩
  · -- Case 1: already `.dead τ₀` (`Ω₁ = Ω`)
    unfold CharonStateInterpBody at Hbody
    icases Hbody with ⟨%hwfΩ, %hcoh, %hinj,
      %⟨hwire, hpin, huns, hleaf, hqret, hls, has, hsbf, hfaf, hextP⟩,
      #Hsglob, Hloc, Han, Hpoly, HanMut, #Hbdp, Hdag, Hshr, Hbag, Hled, Habs, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    icases cssi_ownLocalSlots_domain hwf hdropArg wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
      wit.F_loc wit.llbcLoc Ω $$ Hloc with ⟨%hdom, Hloc⟩
    obtain ⟨τ_x, _, hty_x, _, _⟩ := hdom loc _ hd
    icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
      sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hd).mp $$ Hloc
      with ⟨Hslot, Hrest⟩
    rw [OwnLocalSlot_dead_unalloc_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
      wit.F_loc wit.llbcLoc hndg hty_x hpty_sc hns τ₀]
    icases Hslot with %⟨hbot, hnone⟩
    ihave Hloc_re := (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
      sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hd).mpr $$ [Hrest]
    · rw [OwnLocalSlot_dead_unalloc_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
        wit.F_loc wit.llbcLoc hndg hty_x hpty_sc hns τ₀]
      isplitr; · ipureintro; exact ⟨hbot, hnone⟩
      · iexact Hrest
    iapply LUpd1_of_fupd; imodintro; ileft
    isplitr; · ipureintro; exact hnone
    isplitr; · ipureintro; exact hNoUb
    isplitl [Hloc_re Han Hpoly HanMut Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hret]
    · iapply (CharonStateInterp_intro wit)
      unfold CharonStateInterpBody
      isplitr; · ipureintro; exact hwfΩ
      isplitr; · ipureintro; exact hcoh
      isplitr; · ipureintro; exact hinj
      isplitr; · ipureintro; exact ⟨hwire, hpin, huns, hleaf, hqret, hls, has, hsbf, hfaf, hextP⟩
      iframe Hsglob Hloc_re Han Hpoly HanMut Hbdp Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hlb Hret
    · iframe Hpool Hext
  · -- Case 2: Mode A (`v_loc.isPlainOrBot = true`, direct `killLocal`)
    have hnoLoans : v_loc.hasLoans = false := (cssi_isPlainOrBot_props hpl).1
    icases hwf.exprWf.ownValPlace_deinit_of_loanFrac ci.γt ci.γf fr Ω env_exec wit
      hwf.hDeinit hndg hget hnoLoans $$ Hbody with ⟨%hll_noLoans, Hbody, _⟩
    unfold CharonStateInterpBody at Hbody
    icases Hbody with ⟨%hwfΩ, %hcoh, %hinj,
      %⟨hwire, hpin, huns, hleaf, hqret, hls, has, hsbf, hfaf, hextP⟩,
      #Hsglob, Hloc, Han, Hpoly, HanMut, #Hbdp, Hdag, Hshr, Hbag, Hled, Habs, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    icases cssi_ownLocalSlots_domain hwf hdropArg wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
      wit.F_loc wit.llbcLoc Ω $$ Hloc with ⟨%hdom, Hloc⟩
    have hwf₁ : StateWF krate sc.opaqueAdts sc.ext (Ω.setLocal loc (.dead τ)) := hwfΩ.storageDead hdead
    obtain ⟨τ_x, _, hty_x, _, _⟩ := hdom loc _ hget
    have info := hwf.localInfo loc τ_x hty_x
    have rfl_p : info.pty = pty := Option.some.inj ((hwf.pfLocals_localPty loc info.pty info.hmemPf).symm.trans hpty_sc)
    have hcompat : SymTyAppCompat sc.env τ_x (TyApp.ofPoly ctx.κ pty) := rfl_p ▸ (info.hcompat hndg)
    obtain ⟨rty_c, htr_c, hnc_c, hres_c, _⟩ := hwf.exprWf.compat_resolves_wf τ_x (TyApp.ofPoly ctx.κ pty) hcompat
    have rfl_rc : rty_c = rty := by
      have hres_c' := hres_c
      rw [TyApp.resolve?_ofPoly pc ctx.κ pty false 64] at hres_c'
      exact Except.ok.inj (hres_c'.symm.trans hres)
    subst rfl_rc
    have hsized : rty_c.pointee.layout.isSized = true := by
      have hlay_pt := (ctx.κ.resolvePoly?_wf hres).layout_eq
      rw [hlay] at hlay_pt; injection hlay_pt with hlay_eq; rw [← hlay_eq]; rfl
    icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
      sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hget).mp $$ Hloc
      with ⟨Hslot, Hrest⟩
    rw [OwnLocalSlot_live_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
      sc.argCount wit.F_loc wit.llbcLoc hndg hty_x hpty_sc v_loc]
    icases Hslot with ⟨%id, %ba, %sz', %al', %rty', %⟨hres', hlay', hpos', hal', hinb'⟩, #Hlp, Hown, _Hfrac⟩
    have rfl_rty : rty' = rty_c := Exceptional.ok.inj (hres'.symm.trans hres_sc)
    subst rfl_rty
    have hlay_eq : some (LayoutStrategy.Sized sz' al') = some (LayoutStrategy.Sized sz al) := hlay'.symm.trans hlay
    injection hlay_eq with hls_eq; injection hls_eq with rfl_sz rfl_al; subst rfl_sz rfl_al
    iapply LUpd1_of_fupd; imodintro; iright
    iexists id, ba, (wit.llbcLoc loc)
    isplitr; · iexact Hlp
    isplitl [Hown]; · iexact Hown
    isplitr
    · iintro Hown_p
      imodintro
      iapply (cspi_ownPlace_to_uninit hwf.hFuel hwf.hDeinit ci.γt htr_c hnc_c hres_c hsized hll_noLoans)
      iexact Hown_p
    iintro %locals' %fr' %⟨_, hnone', hne', hfn', hfr_locs⟩
    have hpres_fr : ∀ z : LocalName, z ≠ ⟨mkName loc⟩ → fr'.locals.get z = fr.locals.get z := fun z hz => by
      rw [hfr_locs]; exact hne' z hz
    ihave Hrest' := cssi_erased_locals_frame_mfn hwf hdropArg wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf
      wit.F_loc wit.llbcLoc Ω hmem hfn' hpres_fr $$ Hrest
    let F_loc' := fun y => if y = loc then BorShrFracMap.empty else wit.F_loc y
    let llbcLoc' := fun y => if y = loc then .bot else wit.llbcLoc y
    ihave Hloc_new := (OwnLocalSlots_update_of_erased sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr'
      sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω (.dead τ) hget).1 $$ [Hrest']
    · isplitr [Hrest']
      · rw [OwnLocalSlot_dead_unalloc_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr'
          F_loc' llbcLoc' hndg hty_x hpty_sc hns τ]
        ipureintro; exact ⟨by simp [llbcLoc'], hfr_locs ▸ hnone'⟩
      · iexact Hrest'
    ihave #Hbdp' := cssi_boxDerefPtrCoherence_storageDead hwf hdom hbox hget hmem hfn' hpres_fr
      (Or.inl ⟨rfl, rfl⟩) $$ Hbdp
    iapply LUpd1_of_fupd; imodintro
    isplitr; · ipureintro; exact hNoUb
    isplitl [Hloc_new Han Hpoly HanMut Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hret]
    · iapply (cssc_storageDead_clean_repack ci.γt ci.γf fr' env_exec wit hstab hwfΩ hwf₁
        hget hpl (fun y hy => by simp [F_loc', hy]) hcoh hinj hwire hpin huns hleaf
        hqret hls has hsbf hfaf hextP)
        $$ Hsglob Hloc_new Han Hpoly HanMut Hbdp' Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hlb Hret
    · iframe Hpool Hext
  · -- Case 3: Mode B/A (`!v_loc.isPlainOrBot`, `allocAnon` + `killLocal`)
    have hnp' : v_loc.isPlainOrBot = false := Bool.eq_false_iff.mpr fun h => by simp [h] at hnp
    icases hwf.exprWf.ownValPlace_deinit_of_loanFrac ci.γt ci.γf fr Ω env_exec wit
      hwf.hDeinit hndg hget hno $$ Hbody with ⟨_hll_noLoans, Hbody, Hsplit⟩
    unfold CharonStateInterpBody at Hbody
    icases Hbody with ⟨%hwfΩ, %hcoh, %hinj,
      %⟨hwire, hpin, huns, hleaf, hqret, hls, has, hsbf, hfaf, hextP⟩,
      #Hsglob, Hloc, Han, Hpoly, HanMut, #Hbdp, Hdag, Hshr, Hbag, Hled, Habs, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    icases cssi_ownLocalSlots_domain hwf hdropArg wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
      wit.F_loc wit.llbcLoc Ω $$ Hloc with ⟨%hdom, Hloc⟩
    have hwf₁ : StateWF krate sc.opaqueAdts sc.ext (Ω_mid.setLocal loc (.dead τ)) := hwfΩ.storageDead hdead
    obtain ⟨_, hfr_an, v', hget', _, _, _⟩ := SymState.allocAnon_spec ha
    rw [hget] at hget'; cases hget'
    have hnone : Ω.getAnon? u = none := Option.isNone_iff_eq_none.mp hfr_an
    obtain ⟨τ_x, _, hty_x, _, _⟩ := hdom loc _ hget
    have info := hwf.localInfo loc τ_x hty_x
    have rfl_p : info.pty = pty := Option.some.inj ((hwf.pfLocals_localPty loc info.pty info.hmemPf).symm.trans hpty_sc)
    have hcompat : SymTyAppCompat sc.env τ_x (TyApp.ofPoly ctx.κ pty) := rfl_p ▸ (info.hcompat hndg)
    icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
      sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hget).mp $$ Hloc
      with ⟨Hslot, Hrest⟩
    rw [OwnLocalSlot_live_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr
      sc.argCount wit.F_loc wit.llbcLoc hndg hty_x hpty_sc v_loc]
    icases Hslot with ⟨%id, %ba, %sz', %al', %rty', %⟨hres', hlay', hpos', hal', hinb'⟩, #Hlp, Hown, Hfrac_an⟩
    have rfl_rty : rty' = rty := Exceptional.ok.inj (hres'.symm.trans hres_sc)
    subst rfl_rty
    have hlay_eq : some (LayoutStrategy.Sized sz' al') = some (LayoutStrategy.Sized sz al) := hlay'.symm.trans hlay
    injection hlay_eq with hls_eq; injection hls_eq with rfl_sz rfl_al; subst rfl_sz rfl_al
    ihave Hclean := Hsplit $$ %hnp' %id %ba %pty %rty' %sz' %al' %τ_x []
    · ipureintro; exact ⟨hty_x, hpty_sc, hcompat, hres, hlay⟩
    have hinfo_lp : localPlace T fr loc id ba rty'.ty sz' al' ⊢@{IProp GF}
        alloc_info (T := T) id .Stack ba sz' al' := by
      iunfold localPlace; iintro ⟨_, #Hi⟩; iexact Hi
    ihave #Hinfo := hinfo_lp $$ Hlp
    obtain ⟨ptyDef, hgp⟩ := getPolyTy?_of_resolvePoly? ctx.κ hres
    let Q_an : IProp GF := iprop(∃ optApp : Option TyApp,
      match optApp with
      | some t_u =>
        ⌜SymTyAppCompat sc.env τ_x t_u⌝ ∗
          ownValNoAddrAppOpt sc.env.hκ.toInstCtx ci.γt t_u (wit.llbcLoc loc)
      | none =>
        AnonValMutPayloads sc.env sc.ctx sc.bridge wit.L ci.γt wit.slotRes wit.U
          sc.opaqueAdts sc.sglobSig Ω env_exec (fun _ => []) v_loc τ_x (wit.llbcLoc loc))
    ihave Hupd := lupd_loc_stack_acc_fixed ctx.κ ci.γt ci.γf id pty (wit.llbcLoc loc) .bot
        (Q := Q_an) $$ Hown [Hclean]
    · iintro %ba₀ %sz₀ %al₀ %rty₀ %⟨_hres₀, _hlay₀⟩ Htok Hval Hpool₀
      icases stackSlotTok_extract_info id .Stack ba₀ sz₀ al₀ $$ Htok with ⟨Htok', #Hinfo₀⟩
      ihave %heq_info := alloc_info_agree (T := T) id .Stack .Stack ba ba₀ sz' sz₀ al' al₀ $$ Hinfo Hinfo₀
      obtain ⟨_, rfl, rfl, rfl⟩ := heq_info
      imod (Hclean $$ Hval) with ⟨%optApp, Huninit, Hopt_u⟩
      rw [ownValPlace_bot ctx.κ hres hgp ci.γt (stackPlace id ba)]
      imodintro
      isplitl [Htok']; · iexact Htok'
      isplitl [Huninit]; · iexact Huninit
      isplitl [Hpool₀]; · iexact Hpool₀
      iexists optApp
      cases optApp with
      | none => iexact Hopt_u
      | some t_u => rw [hwf.hκ]; iexact Hopt_u
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$
      [Hfrac_an Hrest Hpool Hext Hsglob Han Hpoly HanMut Hbdp Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hlb Hret] Hupd
    iintro ⟨Hown_bot, %optApp, Hopt_u⟩
    iright
    iexists id, ba, .bot
    isplitr; · iexact Hlp
    isplitl [Hown_bot]; · iexact Hown_bot
    isplitr
    · iintro Hbot
      rw [ownValPlace_bot ctx.κ hres hgp ci.γt (stackPlace id ba)]
      imodintro; iexact Hbot
    iintro %locals' %fr' %⟨_, hnone', hne', hfn', hfr_locs⟩
    have hpres_fr : ∀ z : LocalName, z ≠ ⟨mkName loc⟩ → fr'.locals.get z = fr.locals.get z := fun z hz => by
      rw [hfr_locs]; exact hne' z hz
    ihave Hrest' := cssi_erased_locals_frame_mfn hwf hdropArg wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf
      wit.F_loc wit.llbcLoc Ω hmem hfn' hpres_fr $$ Hrest
    let Ω₁ := (Ω.setAnon u v_loc).setLocal loc (.dead τ)
    let anonTy?' := fun w => if w = u then some τ_x else wit.anonTy? w
    let F_loc' := fun y => if y = loc then BorShrFracMap.empty else wit.F_loc y
    let F_anon' := fun w => if w = u then wit.F_loc loc else wit.F_anon w
    let llbcLoc' := fun y => if y = loc then .bot else wit.llbcLoc y
    let llbcAnon' := fun w => if w = u then wit.llbcLoc loc else wit.llbcAnon w
    have hloc_new :
        ([∗list] p ∈ (Ω.locals.erase loc).toList,
          OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr'
            sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' p.1 p.2) ⊢@{IProp GF}
        OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr'
          sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω₁ := by
      iintro Hrest_in
      unfold OwnLocalSlots
      change ([∗list] p ∈ (Ω.setLocal loc (.dead τ)).locals.toList, _)
      have hperm := cspi_extTreeMap_insert_some_perm Ω.locals (.dead τ) hget
      iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm).2
      rw [BigSepL.bigSepL_cons]
      isplitr [Hrest_in]
      · rw [OwnLocalSlot_dead_unalloc_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt ci.γf fr'
          F_loc' llbcLoc' hndg hty_x hpty_sc hns τ]
        ipureintro; exact ⟨by simp [llbcLoc'], hfr_locs ▸ hnone'⟩
      · iexact Hrest_in
    ihave Hloc_new := hloc_new $$ Hrest'
    have han_old_congr : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
          wit.anonTy? wit.F_anon wit.llbcAnon Ω ⊢@{IProp GF}
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
          anonTy?' F_anon' llbcAnon' Ω := by
      unfold OwnAnonSlots
      apply BigSepL.bigSepL_mono; intro _ ⟨w, vw⟩ hw
      have hw' := (Ω.getAnon?_eq_some_iff_mem_toList w vw).mp (List.mem_of_getElem? hw)
      have hne : w ≠ u := fun he => by subst he; rw [hnone] at hw'; cases hw'
      refine (OwnAnonSlot_congr_llbc sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
        wit.anonTy? wit.F_anon vw (llbcAnon₂ := llbcAnon') (by simp [llbcAnon', hne])).to_entails.1.trans ?_
      exact (OwnAnonSlot_congr_ctx sc.env ci.γt llbcAnon' w vw
        (by simp [anonTy?', hne]) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
        (fun _ _ => rfl) (fun _ _ => by simp [F_anon', hne])).1
    ihave Han_old' := han_old_congr $$ Han
    have hslot_u : OwnAnonSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
        anonTy?' F_anon' llbcAnon' u v_loc =
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_loc loc) v_loc τ_x (wit.llbcLoc loc) := by
      simp [OwnAnonSlot, anonTy?', F_anon', llbcAnon']
    have han_new :
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_loc loc) v_loc τ_x (wit.llbcLoc loc) -∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt anonTy?' F_anon' llbcAnon' Ω -∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt anonTy?' F_anon' llbcAnon' Ω₁ := by
      iintro Hfrac_in Han_in
      unfold OwnAnonSlots
      change ([∗list] p ∈ (Ω.setAnon u v_loc).anons.toList, _)
      have hperm := cspi_extTreeMap_insert_none_perm Ω.anons v_loc hnone
      iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm).2
      rw [BigSepL.bigSepL_cons]
      isplitl [Hfrac_in]
      · rw [hslot_u]; iexact Hfrac_in
      · iexact Han_in
    ihave Han_new := han_new $$ Hfrac_an Han_old'
    ihave #Hbdp' := cssi_boxDerefPtrCoherence_storageDead hwf hdom hbox hget hmem hfn' hpres_fr
      (Or.inr ⟨u, hnone, rfl, rfl⟩) $$ Hbdp
    iapply LUpd1_of_fupd; imodintro
    isplitr; · ipureintro; exact hNoUb
    isplitl [Hloc_new Han_new Hopt_u Hpoly HanMut Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hret]
    · iapply (cssc_storageDead_moveToAnon_repack (optApp := optApp) ci.γt ci.γf fr' env_exec wit hstab hwfΩ hwf₁
        hget hnone hty_x hcoh hinj hwire hpin huns hleaf
        hqret hls has hsbf hfaf hextP)
        $$ Hsglob Hloc_new Han_new Hopt_u Hpoly HanMut Hbdp' Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hlb Hret
    · iframe Hpool Hext

private theorem cssi_extPinExprStable_abs
    {sc : CharonStateCtx T GF Eff pc krate fd} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook) :
    ∀ {Ωa Ωb : SymState}, Ωb.abs = Ωa.abs → Ωb.staticLoans = Ωa.staticLoans →
      ∀ L S slotRes U edges ectx F_abs shrReqs extShrRetired,
        extPinHook Ωa L S slotRes U edges ectx F_abs shrReqs extShrRetired →
        extPinHook Ωb L S slotRes U edges ectx F_abs shrReqs extShrRetired :=
  fun h1 h2 _ _ _ _ _ _ _ _ _ hp => hstab.of_abs_staticLoans_eq h1 h2 hp

theorem cssi_setDiscriminant_acc
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (hrefId : ∀ (dest : MiniRust.LLBC.Reg.Place) (ref : MiniRust.LLBC.Reg.TypeDeclRef) (tid : TypeDeclId)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (vid : VariantId) (disc : Int),
      dest.ty = .Adt ref →
      placeSymTy? krate sc.ctx.aliasFuel dest = some (.adt tid rs ts cs trs) →
      variantDiscriminant? pc.bundle ref.id vid = .ok disc →
      ref.id = tid)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
    {dest : MiniRust.LLBC.Reg.Place} {vid : VariantId} {sp : SymPlace} {h_dest : SymHole}
    {tid : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {td : TypeDecl} {variants : List VariantDecl} {vd : VariantDecl} {v_old : SymVal}
    {ref : MiniRust.LLBC.Reg.TypeDeclRef} {disc : Int}
    {mDest : PolyPlaceExpr} {mmDest : PlaceExpr}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω dest sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlace Ω₁ sp h_dest)
    (hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (hnotInShr : h_dest.insideLoanShr = false)
    (hread : h_dest.read? Ω₁ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (hdestTy : placeSymTy? krate sc.ctx.aliasFuel dest = some (.adt tid rs ts cs trs))
    (htd : (krate.typeDecls[tid]?).join = some td) (henum : td.kind = .Enum variants)
    (hvd : variants[vid]? = some vd) (hfieldless : vd.fields = [])
    (hwrite : h_dest.write? Ω₁ (.variant tid vid vd.discriminant.value []) = some Ω₂)
    (hdisc : dest.ty = .Adt ref) (hvdisc : variantDiscriminant? pc.bundle ref.id vid = .ok disc)
    (hdest_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel dest = true)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest)
    (hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest)
    (Φ_pl : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Φ_pl -∗
    LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ⊤ ci.entryMask ci.entryMask th mmDest
      (fun p ty => iprop(∃ env₁ mrVariants discr_ty disc0 size align var data,
        Φ_pl env₁ ∗
        ⌜ty = .Enum mrVariants discr_ty disc0 size align ∧
          ty.Wf T pc.env.prog ∧
          mrVariants.get disc = some var ∧
          align.isAligned p.ptr.thin_pointer.addr = true ∧
          SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        live_place_pts T pc.env p (.own 1) data var.ty ∗
        live_place_inbounds T p size ∗
        (live_place_pts T pc.env p (.own 1) (.Variant disc data) ty -∗
          LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
            (CharonSimInv sc ci TermPost extPin fr Ω₂ env₁ extPinHook)))) := by
  have hisLoc : h_dest.isLocal = true := ResolvePlace.isLocal hres
  cases h_dest with
  | anonHole _ _ => simp [SymHole.isLocal] at hisLoc
  | localHole x C =>
    have hnsC : C.insideLoanShr = false := hnotInShr
    obtain ⟨s₀, s₁, _, hexpr_r⟩ := hexpr
    have hmatch : symPlaceMatchesPlace dest sp = true := symPlaceMatchesPlace_of_evalPlaceRange hexpr_r
    subst th
    iintro Hsim Hwp
    ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extPinHook).mpr $$ Hsim
    ihave Hstep := hwf.exprWf.placeStep_lockstep_wf [] fr Ω Ω₁ env_exec dest sp it_pl mDest mmDest false
      (fun p ty => iprop(∃ env₁, ∃ (wit₁ : CharonStateWit sc ci.γt Ω₁ env₁),
        Φ_pl env₁ ∗ hwf.exprWf.placeStepPin ⟨wit₁.L, wit₁.S, wit₁.llbcLoc, wit₁.llbcAnon⟩ fr Ω₁ dest sp p ty ∗
        CharonSimInvPendingAt sc ci TermPost extPin fr Ω₁ [] env₁ wit₁ extPinHook))
      Φ_pl (cssi_extPinExprStable_abs hstab) hdest_ast hexpr_r (fun _ _ _ _ hm => by cases hm) hbounds hpl hpi
      $$ HsimP Hwp []
    · dsimp only [List.map, pushPendingAnons, List.foldl, CharonStateWit.placeValWit]
      iintro %env₁ %wit₁ %p_mr %ty_mr _ Hψ #Hpin₀ HsimP₁
      iexists env₁, wit₁; iframe Hψ Hpin₀ HsimP₁
    iapply (LPlaceWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hstep
    unfold CharonSimInvPendingAt CharonStateInterpBodyPending
    dsimp only [List.map, pushPendingAnons, List.foldl]
    iintro %p %ty ⟨%env₁, %wit₁, Hψ, #HstepPin₀,
      ⟨%hNoUb, ⟨⟨%hwf₁, %hcoh₁, %hinj₁,
        %⟨hwire₁, hpin₁, huns₁, hleaf₁, hqret₁, hls₁, has₁, hsbf₁, hfaf₁, hextP₁⟩,
        #Hsglob, Hloc₁, Han₁, Hpoly₁, HanMut₁, #Hbdp₁, Hdag₁, Hshr₁, Hbag₁,
        Hled₁, Habs₁, Hstat₁, Hdyn₁, Hcomp₁, #Hlb₁, Hret₁⟩, _Hpend⟩, Hpool₁, Hext₁⟩⟩
    ihave Hfoc := hwf.exprWf.resolvePlace_focus_wf fr Ω₁ wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S
      wit₁.anonTy? wit₁.anonApp? wit₁.F_loc wit₁.F_anon wit₁.llbcLoc wit₁.llbcAnon wit₁.loanTy?
      dest sp (.localHole x C) v_old (.adt tid rs ts cs trs)
      ci.γt ci.γf ci.entryMask hwf₁ hmatch hbounds hres (Or.inl hbox) hnsC hread hdestTy
      $$ [Hsglob Hloc₁ Han₁ Hpoly₁ Hbdp₁ Hlb₁]
    · iframe Hsglob Hloc₁ Han₁ Hpoly₁ Hbdp₁ Hlb₁
    iapply (LUpd_mono ctx.κ ci.γt ci.γf)
      $$ [Hψ Hpool₁ Hext₁ HanMut₁ Hdag₁ Hshr₁ Hbag₁ Hled₁ Habs₁ Hstat₁ Hdyn₁ Hcomp₁ Hret₁] Hfoc
    iintro ⟨%p_mr, %t_sub, %rty_sub, %v_sub, %P_pl_ctx,
      %⟨hc_sub, _htr_sub, _hnc_sub, hres_sub, _hsz_sub, hwf_sub, _, hv_or⟩,
      #Hinb, #HstepPin₁, Hpl_ctx, Hown_sub, _Hfrac_old, Hclose_loc⟩
    ihave %heq_pt := hwf.exprWf.placeStepPin_agree ⟨wit₁.L, wit₁.S, wit₁.llbcLoc, wit₁.llbcAnon⟩
      fr Ω₁ dest sp p ty p_mr rty_sub.ty $$ [HstepPin₀ HstepPin₁]
    · iframe HstepPin₀ HstepPin₁
    obtain ⟨hp_eq, hty_eq⟩ := heq_pt; subst hp_eq; subst hty_eq
    have hold_nl : v_old.hasLoans = false := by
      simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at hnoLB; exact hnoLB.1
    icases hwf.exprWf.setDiscriminant_decode hc_sub hres_sub htd henum hvd hfieldless
      (hrefId dest ref tid rs ts cs trs vid disc hdisc hdestTy hvdisc) hvdisc ci.γt p v_sub
      (hv_or hold_nl) $$ [Hinb Hown_sub] with
      ⟨%mrVariants, %discr_ty, %disc0, %size, %align, %var, %data, %hdec, Hdata, #Hinb_sz, Hfinish⟩
    · iframe Hinb Hown_sub
    iexists env₁, mrVariants, discr_ty, disc0, size, align, var, data
    isplitl [Hψ]; · iexact Hψ
    isplitr
    · ipureintro
      refine ⟨hdec.1, hdec.1 ▸ hwf_sub, hdec.2.1, hdec.2.2.1, hdec.2.2.2.1, hdec.2.2.2.2.1, hdec.2.2.2.2.2⟩
    isplitl [Hdata]; · iexact Hdata
    isplitr; · iexact Hinb_sz
    iintro Hvar
    icases Hfinish wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S $$ Hvar with
      ⟨%v_sub', %⟨_hnbot, _hnoL, hnbox⟩, Hown', #_Hc', Hfrac'⟩
    let hv_new : SymVal := .variant tid vid vd.discriminant.value []
    have hvWF_new : ValWF krate false hv_new :=
      ValWF.variant_fieldless htd henum hvd hfieldless
    have hnewLB : hv_new.hasNoLoansOrBorrows = true := by
      simp [hv_new, SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]
    have hnewSymB : hv_new.hasNoSymB = true := rfl
    have hnewNoSym : ∀ σ, hv_new.containsSym σ = false := fun σ => by simp [hv_new, SymVal.containsSym]
    have hwf₂ : StateWF krate sc.opaqueAdts sc.ext Ω₂ :=
      (StateWFWithPending.push_copy (StateWFWithPending.nil_iff.mpr hwf₁) hvWF_new
        (by simp [hv_new, SymVal.hasLoans]) (by simp [hv_new, SymVal.hasMutOrResBorrows])
        (fun σ ρ => by rw [symVal_countSymBRegion_variant]; rfl)
        (by simp [hv_new, symsInVal, collectInVal_variant])
        (fun _ hm => by simp [hv_new, symsInVal, collectInVal_variant] at hm)
        (fun _ hm => by simp [hv_new, shrBorrowsInVal, collectInVal_variant] at hm)).hole_write_in
        hread hnoLB rfl hwrite
    have hcoh₂ := cspi_symEnvCoherence_after_plain_write hwf₁ hnsC hread hnoLB hnewLB hnewNoSym hwrite hcoh₁
    have hleaf₂ := cspi_symBLeafCoherent_after_plain_write (sc := sc) hwf₁ hnsC hread hnoLB hnewLB hnewNoSym hwrite hleaf₁
    ihave Hcl := Hclose_loc $$ %Ω₂ %hv_new %v_sub' %wit₁.Γ %BorShrFracMap.empty [] Hpl_ctx Hown' Hfrac'
    · ipureintro
      exact ⟨hwrite, (fun _ hm => by simp [hv_new, boxDerefPtrPlacesInVal] at hm),
        (fun p_h v_in h => False.elim (hnbox p_h v_in h)),
        (fun _ _ _ hb => hb), (fun _ _ => rfl), fun _ _ _ _ _ _ _ => rfl⟩
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$
      [Hpool₁ Hext₁ HanMut₁ Hdag₁ Hshr₁ Hbag₁ Hled₁ Habs₁ Hstat₁ Hdyn₁ Hcomp₁ Hret₁] Hcl
    iintro ⟨%llbcLoc₂, %llbcAnon₂, %hll_an, Hloc₂, Han₂, Hpoly₂, #Hbdp₂⟩
    dsimp only at hll_an; subst hll_an
    isplitr; · ipureintro; exact hNoUb
    isplitl [Hloc₂ Han₂ Hpoly₂ HanMut₁ Hdag₁ Hshr₁ Hbag₁ Hled₁ Habs₁ Hstat₁ Hdyn₁ Hcomp₁ Hret₁]
    · iapply (cssi_reassemble_stateInterp_localHole_noLB ci.γt ci.γf fr env₁ wit₁
        hstab hwf₁ hwf₂ hcoh₂ hleaf₂ (fun y hy => by simp [hy]) (by simp) hnsC hread hnoLB hnewLB hnewSymB hnewNoSym
        hwrite hinj₁ hwire₁ hpin₁ huns₁ hqret₁ hls₁ has₁ hsbf₁ hfaf₁ hextP₁)
        $$ Hsglob Hloc₂ Han₂ Hpoly₂ HanMut₁ Hbdp₂ Hdag₁ Hshr₁ Hbag₁ Hled₁ Habs₁ Hstat₁ Hdyn₁ Hcomp₁ Hlb₁ Hret₁
    · iframe Hpool₁ Hext₁

theorem cssi_assign_simple_uninit_acc
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (_hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (Ω Ω₁ Ω₂ Ω₃ : SymState) (env₂ : SymExecEnv sc.ctx)
    {dest : MiniRust.LLBC.Reg.Place} {rv : MiniRust.LLBC.Reg.Rvalue}
    {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
    {mDest : PolyPlaceExpr}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (p : MrPlace) (mv : MrValue) (tyd tys : _root_.MiniRust.Ty)
    (hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω rv v_new τ_new Ω₁ it_rv)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
    (hbnd : PlaceBoundsOk Ω₂ sp)
    (hres : ResolvePlace Ω₂ sp h_dest)
    (hbox : noAliasedBoxDerefPtr (pushPendingAnons Ω₂ [v_new]) sp = true) (hnotInShr : h_dest.insideLoanShr = false)
    (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest) :
    CharonDestPre sc ci TermPost extPin fr Ω dest p tyd extPinHook -∗
    val_valid T pc.env mv tys -∗
    CharonSimInvPending sc ci TermPost extPin fr Ω₂ [(v_new, τ_new, mv, tys)] env₂ extPinHook -∗
    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      (iprop(⌜tyd = tys ∧ Target.WidePtrWf T ∧ tyd.Wf T pc.env.prog⌝ ∗
        live_place_pts_uninit T pc.env p (.own 1) tyd ∗
        val_valid T pc.env mv tyd ∗
        (if Bool.and (rvalueNeedsRetag rv.erase) (!tyDefinitelyNoRetag ctx.krate dest.ty.erase) then
          iprop(∃ D : IProp GF,
            ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv tyd).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
            D ∗
            (live_place_pts T pc.env p (.own 1) mv tyd -∗ D -∗
              ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                  ⌜Thread.SameRuntime th thV ∧
                    PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                  LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
                    ⊤ ci.entryMask ci.entryMask thV mmDestV
                    (fun p' ty' => iprop(⌜p' = p ∧ ty' = tyd⌝ ∗
                      live_place_pts T pc.env p' (.own 1) mv ty' ∗ D ∗
                      (live_place_pts T pc.env p' (.own 1) mv ty' -∗ D -∗
                        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
                          (CharonSimInv sc ci TermPost extPin fr Ω₃ env₂ extPinHook))))) ∧
                (∀ lid lty,
                  ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                    (!tyHasSafePtr lty) = true⌝ -∗
                  LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
                    (CharonSimInv sc ci TermPost extPin fr Ω₃ env₂ extPinHook)))))
         else
          (live_place_pts T pc.env p (.own 1) mv tyd -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInv sc ci TermPost extPin fr Ω₃ env₂ extPinHook))))) := by
  unfold CharonDestPre
  iintro #HdestPre #_Hvv HsimP
  ihave Hfoc_step := BI.and_elim_r $$ HdestPre
  ihave Hfoc := Hfoc_step $$ %[(v_new, τ_new, mv, tys)] %th %Ω₁ %Ω₂ %env₂ %τ_dest %sp %h_dest %v_old %mDest %it_pl [] HsimP
  · ipureintro; exact ⟨hth, Or.inr ⟨rv, v_new, τ_new, it_rv, hrv⟩, hexpr, hbnd, hres, hbox, hnotInShr, hread, hnoLB, htyDest, hpl⟩
  iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hfoc
  iintro ⟨%t_dst, %rty_dst, %⟨_hc_dst, _hres_dst, _hty_d, hwide_d, hwf_d⟩, Huninit, Hdf⟩
  unfold CharonDestFocused at Hdf
  icases Hdf with ⟨%wit₂, %P_core, %P_pop, %_hNoUb₂, %_hmeta₂, Hpool₂, Hext₂, HP_core, HP_pop, Hpend₂, HrevalV, Hbranches⟩
  ihave Hpop := (BI.and_elim_l $$ Hbranches) $$ %Ω₃ %v_new %τ_new %mv %tys [] HP_core HP_pop Hpend₂
  · ipureintro; exact ⟨rfl, htyEq, hwrite⟩
  iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Huninit Hpool₂ Hext₂ HrevalV] Hpop
  iintro ⟨%P_val, %⟨htyeq, hD_core⟩, #Hvv_d, HP_val, HP_ctx, Hclose⟩
  isplitr; · ipureintro; exact ⟨htyeq, hwide_d, hwf_d⟩
  isplitl [Huninit]; · iexact Huninit
  isplitr; · iexact Hvv_d
  cases hre : Bool.and (rvalueNeedsRetag rv.erase) (!tyDefinitelyNoRetag ctx.krate dest.ty.erase)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Hpts
    iapply Hclose $$ HP_ctx Hpool₂ Hext₂ HP_val Hpts
  · simp only [↓reduceIte]
    let D_tot : IProp GF := iprop(P_val ∗ NaPool ci.γt (↑unsyncN) ∗ P_core ∗ extPin.pinInv)
    have hD_step : D_tot ⊢@{IProp GF}
        WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv tyd).run) @>
          langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D_tot }} := by
      iintro ⟨Hval, Hpool, HPc, Hec⟩
      ihave Hw := hD_core $$ Hval
      iapply wpi_wand $$ [Hpool HPc Hec] Hw
      iintro %u Hval'; cases u; iframe Hval' Hpool HPc Hec
    iexists D_tot
    isplitr; · ipureintro; exact hD_step
    isplitl [HP_val Hpool₂ HP_ctx Hext₂]
    · dsimp only [D_tot]; iframe HP_val Hpool₂ HP_ctx Hext₂
    iintro Hpts ⟨HP_val', Hpool', HP_ctx', Hext'⟩
    isplit
    · iintro %thV %mmDestV %⟨hsame, hpi⟩
      ihave HplV := HrevalV $$ %thV %mmDestV %mv [] HP_ctx' Hpool' Hpts
      · ipureintro; exact ⟨hsame, hpi⟩
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$
        [HP_val' Hext' Hclose] HplV
      iintro %p' %ty' ⟨%hp', HP_ctx'', Hpool'', Hpts'⟩
      isplitr; · ipureintro; exact hp'
      isplitl [Hpts']; · iexact Hpts'
      isplitl [HP_val' Hpool'' HP_ctx'' Hext']
      · dsimp only [D_tot]; iframe HP_val' Hpool'' HP_ctx'' Hext'
      iintro Hpts'' ⟨HP_val''', Hpool''', HP_ctx''', Hext'''⟩
      iapply Hclose $$ HP_ctx''' Hpool''' Hext''' HP_val''' Hpts''
    · iintro %lid %lty _
      iapply Hclose $$ HP_ctx' Hpool' Hext' HP_val' Hpts

theorem cssi_assign_boxDerefTransmute_stmt
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (Ω Ω₁ Ω₂ Ω₃ : SymState) (env_exec : SymExecEnv sc.ctx)
    {dest : MiniRust.LLBC.Reg.Place} {op : MiniRust.LLBC.Reg.Operand}
    {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {srcPlace boxPlace : MiniRust.LLBC.Reg.Place} {elem : MiniRust.LLBC.Reg.ProjectionElem}
    {mDest : PolyPlaceExpr} {tgt : PolyTyId} {innerVal : PolyValueExpr}
    {mmDest : PlaceExpr} {mmRval : ValueExpr}
    (hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω
      (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) v_new τ_new Ω₁ it_rv)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
    (hbnd : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
    (hbox : noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true)
    (hnotInShr : h_dest.insideLoanShr = false)
    (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hop : op = .Copy srcPlace ∨ op = .Move srcPlace)
    (hsrc : srcPlace.kind = .Projection boxPlace elem)
    (hinner : (∃ mBox, elem = .Field none 0 ∧ isLoweredBoxTy ctx.krate boxPlace.ty.erase = true ∧
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle boxPlace.erase mBox ∧ innerVal = .Load mBox) ∨
      OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase innerVal)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest)
    (hty : TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase tgt)
    (hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv
      (.UnOp (.Cast (.Transmute tgt)) innerVal) mmRval)
    (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec) (fun (env₁, _) =>
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env₁) Ψ) -∗
    LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ⊤ ci.entryMask ci.entryMask th (.Assign mmDest mmRval)
      (fun th1 => iprop(⌜th1 = th⌝ ∗ ∃ env₂, Ψ env₂ ∗ CharonSimInv sc ci TermPost extPin fr Ω₃ env₂ extPinHook)) := by
  rcases hrv with ⟨_, _, _, hrv⟩
  cases hrv with
  | boxDerefTransmute _ _ hext hbnd_box hres_box hbox_read _ =>
    rename_i boxPl boxSp innerTy rk h_box inner
    have hisLoc : h_dest.isLocal = true := ResolvePlace.isLocal hres
    cases h_dest with
    | anonHole _ _ => simp [SymHole.isLocal] at hisLoc
    | localHole x C =>
      have hnsC : C.insideLoanShr = false := hnotInShr
      iintro Hsim Hwp
      icases CharonSimInv_stateWF $$ Hsim with ⟨%hwf₀, Hsim⟩
      rw [wpWith_pure] at Hwp
      iapply (LStmtWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      imod Hwp with Hwp_pl
      iapply (LStmtWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      ihave Hit := cspi_evalPlaceExpr_itree_lupd hwf hstab fr env_exec hexpr Ψ $$ Hsim Hwp_pl
      iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hit
      iintro ⟨%env₂, Hψ, Hsim₂⟩
      unfold CharonSimInv at Hsim₂
      icases Hsim₂ with ⟨%hNoUb, Hst₂, Hpool₂, Hext₂⟩
      icases (CharonStateInterp_elim (fun _ => .rfl)) $$ Hst₂ with ⟨%wit₂, Hbody₂⟩
      unfold CharonStateInterpBody at Hbody₂
      icases Hbody₂ with ⟨%hwf₂, %hcoh₂, %hinj₂,
        %⟨hwire₂, hpin₂, huns₂, hleaf₂, hqret₂, hls₂, has₂, hsbf₂, hfaf₂, hextP₂⟩,
        #Hsglob, Hloc₂, Han₂, Hpoly₂, HanMut₂, #Hbdp₂, Hdag₂, Hshr₂, Hbag₂,
        Hled₂, Habs₂, Hstat₂, Hdyn₂, Hcomp₂, #Hlb₂, Hret₂⟩
      iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
      imodintro
      rw [hth]
      ihave Hstmt := hwf.exprWf.boxDerefTransmute_decode fr Ω Ω₂ Ω₃
        wit₂.L wit₂.Γ wit₂.Γ_symB wit₂.S wit₂.anonTy? wit₂.F_loc wit₂.F_anon
        wit₂.llbcLoc wit₂.llbcAnon wit₂.loanTy?
        ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask (ci.callers ++ [ci.caller_fr]) ci.up
        hwf₀ hwf₂ hexpr hext hbnd_box hres_box hbox_read hbnd hres hbox hnsC
        hread hnoLB htyDest htyEq hwrite hop hsrc hinner hpl hty hpi hvi $$
        [Hloc₂ Han₂ Hpool₂]
      · iframe Hsglob Hloc₂ Han₂ Hbdp₂ Hlb₂ Hpool₂
      iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$
        [Hψ Hext₂ Hpoly₂ HanMut₂ Hdag₂ Hshr₂ Hbag₂ Hled₂ Habs₂ Hstat₂ Hdyn₂ Hcomp₂ Hret₂] Hstmt
      iintro %th1 ⟨%hth1, %repl, %p_heap, Hloc₃, Han₂', #Hbdp₃, Hpool₃⟩
      isplitr; · ipureintro; exact hth1
      iexists env₂
      isplitl [Hψ]; · iexact Hψ
      let hv_new : SymVal := .boxDerefPtr boxSp innerTy
      have hvWF_new : ValWF krate false hv_new := trivial
      have hnewLB : hv_new.hasNoLoansOrBorrows = true := rfl
      have hnewSymB : hv_new.hasNoSymB = true := rfl
      have hnewNoSym : ∀ σ, hv_new.containsSym σ = false := fun _ => rfl
      have hwf₃ : StateWF krate sc.opaqueAdts sc.ext Ω₃ :=
        (StateWFWithPending.push_copy (StateWFWithPending.nil_iff.mpr hwf₂) hvWF_new rfl rfl
          (fun σ ρ => symVal_countSymBRegion_leaf hv_new trivial σ ρ)
          (by simp [hv_new, symsInVal, collectInVal.eq_def])
          (fun _ hm => by simp [hv_new, symsInVal, collectInVal.eq_def] at hm)
          (fun _ hm => by simp [hv_new, shrBorrowsInVal, collectInVal.eq_def] at hm)).hole_write_in
          hread hnoLB rfl hwrite
      have hcoh₃ := cspi_symEnvCoherence_after_plain_write hwf₂ hnsC hread hnoLB hnewLB hnewNoSym hwrite hcoh₂
      have hleaf₃ := cspi_symBLeafCoherent_after_plain_write (sc := sc) hwf₂ hnsC hread hnoLB hnewLB hnewNoSym hwrite hleaf₂
      isplitr; · ipureintro; exact hNoUb
      isplitl [Hloc₃ Han₂' Hpoly₂ HanMut₂ Hdag₂ Hshr₂ Hbag₂ Hled₂ Habs₂ Hstat₂ Hdyn₂ Hcomp₂ Hret₂]
      · iapply (cssi_reassemble_stateInterp_localHole_noLB ci.γt ci.γf fr env₂ wit₂
          hstab hwf₂ hwf₃ hcoh₃ hleaf₃ (fun y hy => by simp [hy]) (by simp) hnsC hread hnoLB hnewLB hnewSymB hnewNoSym
          hwrite hinj₂ hwire₂ hpin₂ huns₂ hqret₂ hls₂ has₂ hsbf₂ hfaf₂ hextP₂)
          $$ Hsglob Hloc₃ Han₂' Hpoly₂ HanMut₂ Hbdp₃ Hdag₂ Hshr₂ Hbag₂ Hled₂ Habs₂ Hstat₂ Hdyn₂ Hcomp₂ Hlb₂ Hret₂
      · iframe Hpool₃ Hext₂

private theorem cssi_erased_getTypeDecl_isBox (krate : Crate) (id : TypeDeclId) :
    ((LLBC.getTypeDecl? krate.erase id).map isBoxTypeDecl).getD false =
      (((krate.typeDecls[id]?).join).map
        (fun td => td.itemMeta.langItem == some "OwnedBox")).getD false := by
  have h1 : krate.erase.typeDecls[id]? = (krate.typeDecls[id]?).map (Option.map TypeDecl.erase) := by
    change (krate.typeDecls.toList.map (Option.map TypeDecl.erase))[id]? = _
    rw [List.getElem?_map]; rfl
  simp only [LLBC.getTypeDecl?, h1]
  cases krate.typeDecls[id]? with
  | none => rfl
  | some o => cases o <;> rfl

private theorem cssi_isLoweredBoxTy_tyLowers_boxOrSlice
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {dest : MiniRust.LLBC.Reg.Place} {destTyId : PolyTyId} {τ_dest : SymTy}
    (hbox : isLoweredBoxTy ctx.krate dest.ty.erase = true)
    (hty : TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase destTyId)
    (hres : ∃ rty, ctx.κ.resolvePoly? destTyId false 64 = .ok rty)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest) :
    (∃ inner, τ_dest = .box inner) ∨ (∃ elem, τ_dest = .slice elem) := by
  have hcompat := hwf.exprWf.tyLowers_compat dest.ty destTyId τ_dest hty hres htyDest
  rw [← hwf.hκ] at hcompat
  have hk := hwf.hkrate
  cases hdt : dest.ty with
  | Adt ref =>
    have hbox0 : isLoweredBoxTy krate.erase (.Adt ref.erase) = true := by
      rw [← hk]; simpa [hdt, MiniRust.LLBC.Reg.Ty.erase] using hbox
    have hty0 : checkTyLowersAux krate.erase ctx.ptrSize pc.bundle (.Adt ref.erase) destTyId 64 = true := by
      rw [← hk]; simpa [hdt, MiniRust.LLBC.Reg.Ty.erase] using hty
    have hgp_ex : ∃ ptId allocId?, getPolyTy? pc.bundle destTyId = .ok (.Box ptId allocId?) := by
      unfold checkTyLowersAux at hty0
      cases hpt : pc.bundle.polyTypes[destTyId]? with
      | none => simp [hpt] at hty0
      | some def_ =>
        rw [hpt] at hty0; dsimp only at hty0
        have hcond : ((ref.erase.builtin == some .Box ||
            ((LLBC.getTypeDecl? krate.erase ref.erase.id).map isBoxTypeDecl |>.getD false)) &&
            ref.erase.generics.types.head?.isSome) = true := by
          simpa [isLoweredBoxTy] using hbox0
        rw [hcond] at hty0; simp only [↓reduceIte] at hty0
        cases def_ <;> try (simp at hty0; done)
        rename_i ptId allocId?
        obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hpt
        exact ⟨ptId, allocId?, by simp [getPolyTy?, hlt, hget]⟩
    obtain ⟨ptId, allocId?, hgp⟩ := hgp_ex
    rcases ref with ⟨id, ⟨ts, cs, trs, rs⟩, b⟩
    cases ts with
    | nil => simp [isLoweredBoxTy, MiniRust.LLBC.Reg.TypeDeclRef.erase, MiniRust.LLBC.Reg.GenericArgs.erase] at hbox0
    | cons pt₀ rest_ts =>
      simp only [placeSymTy?, hdt, Option.map_eq_some_iff] at htyDest
      rcases htyDest with ⟨τ₀, hof, rfl⟩
      rw [SymTy.ofLLBCTy?.eq_def] at hof
      cases hb : b with
      | some b_in =>
        subst hb
        cases b_in with
        | Tuple ar =>
          exfalso
          dsimp only at hof
          simp only [↓reduceIte, Option.map_eq_some_iff] at hof
          rcases hof with ⟨τs₀, hlist, rfl⟩
          rw [SymTy.ofLLBCTyList?.eq_def] at hlist
          dsimp only [bind, Option.bind, pure] at hlist
          cases hhd : SymTy.ofLLBCTy? krate sc.ctx.aliasFuel pt₀ 0 <;> simp [hhd] at hlist
          cases htl : SymTy.ofLLBCTyList? krate sc.ctx.aliasFuel rest_ts 0 <;> simp [htl] at hlist
          subst hlist
          rw [SymTy.substRegion.eq_def] at hcompat
          dsimp only [List.attach, List.attachWith, List.pmap, TyApp.ofPoly] at hcompat
          cases hcompat with
          | typeVar _ _ _ hgp' | adtAlias _ _ _ hgp' | patternPoly _ _ _ hgp' | structTuple _ _ _ hgp' =>
            rw [hgp] at hgp'; cases hgp'
          | hiResolved hleaf hshape =>
            rename_i τ_hi _ _
            cases τ_hi with
            | tuple l =>
              cases l with
              | nil => simp [RegionShapeEq, ophShapeErase] at hshape
              | cons _ _ => exact hleaf
            | _ => simp [RegionShapeEq, ophShapeErase] at hshape
        | Str =>
          dsimp only at hof; simp at hof; subst hof
          exact Or.inr ⟨_, by rw [SymTy.substRegion.eq_def]⟩
        | Box =>
          dsimp only at hof; simp only [Option.map_eq_some_iff] at hof
          rcases hof with ⟨pt_s, _, rfl⟩
          exact Or.inl ⟨_, by rw [SymTy.substRegion.eq_def]⟩
        | Array | Slice =>
          have hboxDecl : (((krate.typeDecls[id]?).join).map
              (fun td => td.itemMeta.langItem == some "OwnedBox")).getD false = true := by
            rw [← cssi_erased_getTypeDecl_isBox krate id]
            simpa [isLoweredBoxTy, MiniRust.LLBC.Reg.TypeDeclRef.erase, MiniRust.LLBC.Reg.GenericArgs.erase] using hbox0
          dsimp only at hof
          simp only [hboxDecl, Bool.false_or, ↓reduceIte, Option.map_eq_some_iff] at hof
          rcases hof with ⟨pt_s, _, rfl⟩
          exact Or.inl ⟨_, by rw [SymTy.substRegion.eq_def]⟩
      | none =>
        subst hb
        have hboxDecl : (((krate.typeDecls[id]?).join).map
            (fun td => td.itemMeta.langItem == some "OwnedBox")).getD false = true := by
          rw [← cssi_erased_getTypeDecl_isBox krate id]
          simpa [isLoweredBoxTy, MiniRust.LLBC.Reg.TypeDeclRef.erase, MiniRust.LLBC.Reg.GenericArgs.erase] using hbox0
        dsimp only at hof
        simp only [hboxDecl, Bool.false_or, ↓reduceIte, Option.map_eq_some_iff] at hof
        rcases hof with ⟨pt_s, _, rfl⟩
        exact Or.inl ⟨_, by rw [SymTy.substRegion.eq_def]⟩
  | _ => simp [hdt, MiniRust.LLBC.Reg.Ty.erase, isLoweredBoxTy] at hbox

theorem cssi_assign_boxAdt_tyLowers_impossible
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {dest : MiniRust.LLBC.Reg.Place} {destTyId : PolyTyId} {ref : MiniRust.LLBC.Reg.TypeDeclRef}
    {ptrOp : MiniRust.LLBC.Reg.Operand} {extraOps : List MiniRust.LLBC.Reg.Operand}
    {Ω Ω₁ : SymState} {v_new : SymVal} {τ_new τ_dest : SymTy}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    (hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω
      (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) v_new τ_new Ω₁ it_rv)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (hboxTy : isLoweredBoxTy ctx.krate dest.ty.erase = true)
    (hty : TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase destTyId)
    (hres : ∃ rty, ctx.κ.resolvePoly? destTyId false 64 = .ok rty) :
    False := by
  rcases hrv with ⟨_, _, _, hrv⟩
  rcases cssi_isLoweredBoxTy_tyLowers_boxOrSlice hwf hboxTy hty hres htyDest with ⟨inner, rfl⟩ | ⟨elem, rfl⟩ <;>
    (cases hrv <;> (rw [SymTy.eqUpToRegions.eq_def] at htyEq; simp at htyEq))

theorem cssi_assign_boxAdt_slice_stmt
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T)) (Ω Ω₁ Ω₂ Ω₃ : SymState) (env_exec : SymExecEnv sc.ctx)
    {dest : MiniRust.LLBC.Reg.Place} {ref : MiniRust.LLBC.Reg.TypeDeclRef}
    {ptrOp : MiniRust.LLBC.Reg.Operand} {extraOps : List MiniRust.LLBC.Reg.Operand}
    {rest : List _root_.MiniRust.LLBC.Statement}
    {st : AstState T ctx ci (.Assign dest.erase (.Aggregate (.Adt ref.erase none none) (ptrOp.erase :: extraOps.map MiniRust.LLBC.Reg.Operand.erase)) :: rest)}
    (_hst_fr : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {ptrTmp : Nat} {extraTmps : List Nat} {mDest : PolyPlaceExpr} {destTyId : PolyTyId}
    {withRetag : Bool} {initStmts boxSlice : List PolyStatement} {mRestBox : List _root_.MiniRust.Statement}
    (hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω
      (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) v_new τ_new Ω₁ it_rv)
    (_hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
    (_hbnd : PlaceBoundsOk Ω₂ sp) (_hres : ResolvePlace Ω₂ sp h_dest)
    (_hbox : noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true)
    (_hnotInShr : h_dest.insideLoanShr = false)
    (_hread : h_dest.read? Ω₂ = some v_old) (_hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (_hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hboxTy : isLoweredBoxTy ctx.krate dest.ty.erase = true)
    (_hwt : withRetag = (!tyDefinitelyNoRetag ctx.krate dest.ty.erase))
    (_hnodup : (ptrTmp :: extraTmps).Nodup)
    (_hops : AstBoxAdtOpsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf.locals
      (ctx.sb.locals.map (·.index)) (ptrOp.erase :: extraOps.map MiniRust.LLBC.Reg.Operand.erase) (ptrTmp :: extraTmps) initStmts)
    (_hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest)
    (hty : TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase destTyId)
    (hslice : boxSlice = initStmts ++ [.Assign mDest (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local ptrTmp)))] ++
      ((ptrTmp :: extraTmps).map PolyStatement.StorageDead) ++ (if withRetag then [.Validate mDest false] else []))
    (hinst : StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
      boxSlice (.StorageLive ⟨mkName ptrTmp⟩ :: mRestBox))
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    (Φ_end : StackFrame (BasicMem T) → AstState T ctx ci rest → SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec) (fun (env₁, _) =>
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env₁) Ψ) -∗
    (∀ fr_end (st' : AstState T ctx ci rest) env₂,
      ⌜Thread.SameRuntime st.th st'.th ∧
        st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      Ψ env₂ -∗
      CharonSimInv sc ci TermPost extPin fr_end Ω₃ env₂ extPinHook -∗
      Φ_end fr_end st' env₂) -∗
    LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ⊤ ci.entryMask ci.entryMask st.th (.StorageLive ⟨mkName ptrTmp⟩)
      (fun th1 => iprop(∃ callers1 fr1 callers0 fr0,
        ⌜st.th.stack = callers0 ++ [fr0] ∧ th1.stack = callers1 ++ [fr1] ∧ th1.state = .Enabled ∧
          fr1.func = fr0.func ∧ fr1.next_block = fr0.next_block ∧ fr1.next_stmt = fr0.next_stmt⌝ ∗
        MonoStmtsWP ctx.κ ci.γt ci.γf TermPost ci.tid ci.entryMask
          { th1 with stack := callers1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] }
          mRestBox (fun th_end => iprop(∃ (fr_end : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜Thread.SameRuntime st.th th_end ∧
              th_end = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                         state := .Enabled, unwind_payloads := ci.up } ∧
              st'.th = th_end ∧ fr_end.func = ctx.mfn ∧
              fr_end.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
              fr_end.extra = () ∧ LLBC.IrisExt.specMapSorted fr_end.locals ∧
              (∀ l p, fr_end.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩)⌝ ∗
            (∃ env₂, Φ_end fr_end st' env₂))))) := by
  have hres_dest : ∃ rty, ctx.κ.resolvePoly? destTyId false 64 = .ok rty := by
    have hinst' : StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
        (initStmts ++ (.Assign mDest (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local ptrTmp))) ::
          (((ptrTmp :: extraTmps).map PolyStatement.StorageDead) ++
            (if withRetag then [.Validate mDest false] else []))))
        (.StorageLive ⟨mkName ptrTmp⟩ :: mRestBox) := by
      simpa [hslice, List.append_assoc] using hinst
    obtain ⟨_, _, _, _, htail⟩ := StmtListInst.split_append hinst'
    cases htail with
    | cons _ _ _ _ hst _ =>
      cases hst with
      | assign _ _ _ _ _ hvi =>
        cases hvi with
        | unOp _ _ _ _ _ hlow =>
          dsimp only [lowerUnOpExpr?, resolvePolyTy?, Functor.map, Except.map] at hlow
          cases hr : MiniRust.Poly.resolvePoly? T pc.bundle ctx.κ.monoEnv destTyId false 64 with
          | error _ => simp [hr, bind, Except.bind] at hlow
          | ok rty => exact ⟨rty, hr⟩
  exact False.elim (cssi_assign_boxAdt_tyLowers_impossible hwf hrv htyDest htyEq hboxTy hty hres_dest)

theorem cssi_extract_return_slots
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {v_ret : SymVal}
    (hfn : fr.func = ctx.mfn)
    (hsorted : LLBC.IrisExt.specMapSorted fr.locals)
    (hdom : ∀ l p, fr.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩)
    (hlive : Ω.getLocal? 0 = some (.live v_ret))
    (howned : v_ret.isOwnedReturned = true)
    (hrestClean : ∀ x v, x ≠ 0 → Ω.getLocal? x = some (.live v) → v.hasNoLoansOrBorrows = true)
    (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) (Post : MrValue → IProp GF) :
    (∀ ret_val : MrValue,
      val_valid T pc.env ret_val ci.callee_ret_ty -∗
      NaPool ci.γt (↑unsyncN) -∗
      extPin.pinInv -∗
      Ψ (.ret env_exec) -∗
      Post ret_val) -∗
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
    Ψ (.ret env_exec) -∗
    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      (iprop(∃ (ret_local_ptr : ThinPointer (BasicProvenance Unit)) (ret_val : MrValue)
          (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
          (rest_slots : List (LocalName × ThinPointer (BasicProvenance Unit))) (D : IProp GF),
        ⌜List.Perm fr.locals.entries ((ctx.mfn.ret, ret_local_ptr) :: rest_slots) ∧
          ret_local_ptr.provenance = some (ret_id, ()) ∧
          ci.callee_ret_ty.layout? T = some (.Sized ret_sz ret_al) ∧
          ci.callee_ret_ty.Wf T pc.env.prog ∧
          (D ⊢@{IProp GF}
            WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val ci.callee_ret_ty).run) @>
              langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
        D ∗
        stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
        live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1)
          ret_val ci.callee_ret_ty ∗
        listSep (live_local_slot_res T pc.env ctx.mfn) rest_slots ∗
        (D -∗ Post ret_val))) := by
  unfold CharonSimInv
  iintro Hpost ⟨%_hNoUb, Hst, Hpool, Hext⟩ Hψ
  icases (CharonStateInterp_elim (fun _ => .rfl)) $$ Hst with ⟨%wit, Hbody⟩
  unfold CharonStateInterpBody at Hbody
  icases Hbody with ⟨%hwfΩ, _, _, _, #Hsglob, Hloc, _Han, _Hpoly, _HanMut,
    #_Hbdp, _Hdag, _Hshr, _Hbag, _Hled, _Habs, _Hstat, _Hdyn, _Hcomp, #_Hlb, _Hret⟩
  ihave Hdec := hwf.exprWf.returnSlots_decode fr Ω wit.L wit.Γ wit.Γ_symB wit.S
    wit.F_loc wit.llbcLoc ci TermPost hfn hsorted hdom hwfΩ hlive howned hrestClean $$ [Hloc Hpool]
  · iframe Hloc Hpool
  iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hpost Hext Hψ] Hdec
  iintro ⟨%ret_ptr, %ret_val, %ret_id, %ret_sz, %ret_al, %rest_slots, %D_core,
    %⟨hperm, hprov, hlay, hwf_ret, hD_core⟩, #Hvv, HD_core, Hpool', Htok, Hpts, Hrest⟩
  let D : IProp GF := iprop((D_core ∗ NaPool ci.γt (↑unsyncN)) ∗ extPin.pinInv ∗ Ψ (.ret env_exec))
  have hD : D ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val ci.callee_ret_ty).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }} := by
    iintro ⟨Hcore, Hext_c, Hψ_c⟩
    ihave Hw := hD_core $$ Hcore
    iapply wpi_wand $$ [Hext_c Hψ_c] Hw
    iintro %u Hcore'; cases u; iframe Hcore' Hext_c Hψ_c
  iexists ret_ptr, ret_val, ret_id, ret_sz, ret_al, rest_slots, D
  isplitr; · ipureintro; exact ⟨hperm, hprov, hlay, hwf_ret, hD⟩
  isplitl [HD_core Hpool' Hext Hψ]
  · dsimp only [D]; iframe HD_core Hpool' Hext Hψ
  isplitl [Htok]; · iexact Htok
  isplitl [Hpts]; · iexact Hpts
  isplitl [Hrest]; · iexact Hrest
  iintro ⟨⟨_, Hpool''⟩, Hext'', Hψ''⟩
  iapply (Hpost ret_val) $$ Hvv Hpool'' Hext'' Hψ''

/-- `[P1-9]` & `[P1-B2]` General `SymCtxPlaceTrace`-focused `.Deinit mmPlace` statement transition:
    works uniformly across stack locals, `*(&mut T)`, `*Box<T>`, unsized `&mut [T]` slice elements,
    and `drop_glue`'s `(*_1).field` (`sc.dropRoot? = some cfg`) without stack-only `HasHolePlace`! -/
theorem cssi_deinit_place_stmt
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Reg.Place) (mmPlace : PlaceExpr)
    {sp : SymPlace} {mPlace : PolyPlaceExpr}
    {h_pl : SymHole} {τ_pl : SymTy}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbnd : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlace Ω₁ sp h_pl)
    (hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (hnotInShr : h_pl.insideLoanShr = false)
    (hty : placeSymTy? krate sc.ctx.aliasFuel pl = some τ_pl)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
    (hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace)
    (hread : ∃ v_old, h_pl.read? Ω₁ = some v_old ∧ v_old.hasNoLoansOrBorrows = true)
    (hwrite : h_pl.write? Ω₁ (.bot τ_pl) = some Ω')
    (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
    LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ⊤ ci.entryMask ci.entryMask th (.Deinit mmPlace)
      (fun th1 => iprop(⌜th1 = th⌝ ∗ ∃ env₁, Ψ env₁ ∗
        CharonSimInv sc ci TermPost extPin fr Ω' env₁ extPinHook)) := by
  have hisLoc : h_pl.isLocal = true := ResolvePlace.isLocal hres
  cases h_pl with
  | anonHole _ _ => simp [SymHole.isLocal] at hisLoc
  | localHole x C =>
    have hnsC : C.insideLoanShr = false := hnotInShr
    obtain ⟨v_old, hread_old, hnoLB⟩ := hread
    have hold_nl : v_old.hasLoans = false := by
      simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at hnoLB; exact hnoLB.1
    obtain ⟨s₀, s₁, _, hexpr_r⟩ := hexpr
    have hmatch : symPlaceMatchesPlace pl sp = true := symPlaceMatchesPlace_of_evalPlaceRange hexpr_r
    iintro Hsim Hwp
    iapply (LStmtWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (Φ := fun th1 => LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(⌜th1 = th⌝ ∗ ∃ env₁, Ψ env₁ ∗ CharonSimInv sc ci TermPost extPin fr Ω' env₁ extPinHook))))
      $$ [Hsim Hwp]
    · iapply (lstmt_deinit_uninit_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        th mmPlace _ (iprop(CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ)))
      · iintro ⟨Hsim', Hwp'⟩
        subst th
        ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extPinHook).mpr $$ Hsim'
        ihave Hstep := hwf.exprWf.placeStep_lockstep_wf [] fr Ω Ω₁ env_exec pl sp it_pl mPlace mmPlace false
          (fun p ty => iprop(∃ env₁, ∃ (wit : CharonStateWit sc ci.γt Ω₁ env₁),
            Ψ env₁ ∗ hwf.exprWf.placeStepPin ⟨wit.L, wit.S, wit.llbcLoc, wit.llbcAnon⟩ fr Ω₁ pl sp p ty ∗
            CharonSimInvPendingAt sc ci TermPost extPin fr Ω₁ [] env₁ wit extPinHook))
          Ψ (cssi_extPinExprStable_abs hstab) hpl_ast hexpr_r (fun _ _ _ _ hm => by cases hm) hbnd hpl hpi
          $$ HsimP Hwp' []
        · dsimp only [List.map, pushPendingAnons, List.foldl, CharonStateWit.placeValWit]
          iintro %env₁ %wit %p_mr %ty_mr _ Hψ #Hpin₀ HsimP₁
          iexists env₁, wit; iframe Hψ Hpin₀ HsimP₁
        iapply (LPlaceWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hstep
        unfold CharonSimInvPendingAt CharonStateInterpBodyPending
        dsimp only [List.map, pushPendingAnons, List.foldl]
        iintro %p %ty ⟨%env₁, %wit, Hψ, #HstepPin₀,
          ⟨%hNoUb, ⟨⟨%hwfΩ, %hcoh, %hinj,
            %⟨hwire, hpin, huns, hleaf, hqret, hls, has, hsbf, hfaf, hextP⟩,
            #Hsglob, Hloc, Han, Hpoly, HanMut, #Hbdp, Hdag, Hshr, Hbag,
            Hled, Habs, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩, _Hpend⟩, Hpool, Hext⟩⟩
        ihave Hfoc := hwf.exprWf.resolvePlace_focus_wf fr Ω₁ wit.L wit.Γ wit.Γ_symB wit.S
          wit.anonTy? wit.anonApp? wit.F_loc wit.F_anon wit.llbcLoc wit.llbcAnon wit.loanTy?
          pl sp (.localHole x C) v_old τ_pl ci.γt ci.γf ci.entryMask
          hwfΩ hmatch hbnd hres (Or.inl hbox) hnsC hread_old hty $$ [Hsglob Hloc Han Hpoly Hbdp Hlb]
        · iframe Hsglob Hloc Han Hpoly Hbdp Hlb
        iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$
          [Hψ Hpool Hext HanMut Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hret] Hfoc
        iintro ⟨%p_mr, %t_sub, %rty_sub, %v_sub, %P_pl_ctx,
          %⟨hc_sub, htr_sub, hnc_sub, hres_sub, hsz_sub, _, _, hv_or⟩,
          #_Hinb, #HstepPin₁, Hpl_ctx, Hown_sub, _Hfrac_sub, Hclose_loc⟩
        ihave %heq_pt := hwf.exprWf.placeStepPin_agree ⟨wit.L, wit.S, wit.llbcLoc, wit.llbcAnon⟩
          fr Ω₁ pl sp p ty p_mr rty_sub.ty $$ [HstepPin₀ HstepPin₁]
        · iframe HstepPin₀ HstepPin₁
        obtain ⟨hp_eq, hty_eq⟩ := heq_pt; subst hp_eq; subst hty_eq
        ihave Huninit := cspi_ownPlace_to_uninit hwf.hFuel hwf.hDeinit ci.γt
          htr_sub hnc_sub hres_sub hsz_sub (hv_or hold_nl) $$ Hown_sub
        isplitl [Huninit]; · iexact Huninit
        iintro Huninit'
        ihave Hown_bot := (hwf.exprWf.compat_ownPlace_bot_iff hc_sub hres_sub hsz_sub ci.γt p).mpr $$ Huninit'
        have hfrac_bot : ⊢@{IProp GF} OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
            BorShrFracMap.empty (.bot τ_pl) τ_pl .bot := by
          iapply (OwnValLoanFrac_bot_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt BorShrFracMap.empty τ_pl τ_pl .bot).mpr
          ipureintro; rfl
        ihave Hfrac_bot := hfrac_bot
        let hv_new : SymVal := .bot τ_pl
        have hnewLB : hv_new.hasNoLoansOrBorrows = true := by
          simp [hv_new, SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]
        have hnewSymB : hv_new.hasNoSymB = true := rfl
        have hnewNoSym : ∀ σ, hv_new.containsSym σ = false := fun _ => rfl
        have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' := hwfΩ.hole_write_bot hread_old hnoLB hwrite
        have hcoh' := cspi_symEnvCoherence_after_plain_write hwfΩ hnsC hread_old hnoLB hnewLB hnewNoSym hwrite hcoh
        have hleaf' := cspi_symBLeafCoherent_after_plain_write (sc := sc) hwfΩ hnsC hread_old hnoLB hnewLB hnewNoSym hwrite hleaf
        ihave Hcl := Hclose_loc $$ %Ω' %hv_new %.bot %wit.Γ %BorShrFracMap.empty [] Hpl_ctx Hown_bot Hfrac_bot
        · ipureintro
          exact ⟨hwrite, (fun _ hm => by simp [hv_new, boxDerefPtrPlacesInVal] at hm),
            (fun _ _ h => by cases h), (fun _ _ _ hb => hb), (fun _ _ => rfl), fun _ _ _ _ _ _ _ => rfl⟩
        iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$
          [Hψ Hpool Hext HanMut Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hret] Hcl
        iintro ⟨%llbcLoc', %llbcAnon', %hll_an, Hloc', Han', Hpoly', #Hbdp'⟩
        dsimp only at hll_an; subst hll_an
        isplitr; · ipureintro; rfl
        iexists env₁
        isplitl [Hψ]; · iexact Hψ
        isplitr; · ipureintro; exact hNoUb
        isplitl [Hloc' Han' Hpoly' HanMut Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hret]
        · iapply (cssi_reassemble_stateInterp_localHole_noLB ci.γt ci.γf fr env₁ wit
            hstab hwfΩ hwf' hcoh' hleaf' (fun y hy => by simp [hy]) (by simp) hnsC hread_old hnoLB hnewLB hnewSymB hnewNoSym
            hwrite hinj hwire hpin huns hqret hls has hsbf hfaf hextP)
            $$ Hsglob Hloc' Han' Hpoly' HanMut Hbdp' Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hlb Hret
        · iframe Hpool Hext
      · iframe Hsim Hwp
    · iintro %th1 Hupd; iexact Hupd

/-- Concrete constructor instantiating all 10 methods of `StmtStateOps sc ctx ci TermPost extPin
    extPinHook` from `hwf : CharonFunStaticWf sc ctx` & `hstab : CharonExtPinExprStable sc extPinHook`
    (`M59`, zero `CharonValWit`). -/
noncomputable def mkStmtStateOps
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ctx.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ctx.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    {extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (hrefId : ∀ (dest : MiniRust.LLBC.Reg.Place) (ref : MiniRust.LLBC.Reg.TypeDeclRef) (tid : TypeDeclId)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (vid : VariantId) (disc : Int),
      dest.ty = .Adt ref →
      placeSymTy? krate sc.ctx.aliasFuel dest = some (.adt tid rs ts cs trs) →
      variantDiscriminant? pc.bundle ref.id vid = .ok disc →
      ref.id = tid) :
    StmtStateOps sc ctx ci TermPost extPin extPinHook where
  hargCount                     := hwf.hargCount
  ret_slot_ptr                  := cssi_ret_slot_ptr hwf
  local_info_ok                 := cssi_local_info_ok hwf hdropArg
  storageLive_extra_acc         := cssi_storageLive_extra_acc hwf hdropArg hstab
  storageDead_extra_acc         := cssi_storageDead_extra_acc hwf hdropArg hstab
  setDiscriminant_acc           := cssi_setDiscriminant_acc hwf hstab hrefId
  assign_simple_uninit_acc      := cssi_assign_simple_uninit_acc hwf
  assign_boxDerefTransmute_stmt := cssi_assign_boxDerefTransmute_stmt hwf hstab
  assign_boxAdt_slice_stmt      := cssi_assign_boxAdt_slice_stmt hwf
  assign_boxAdt_tyLowers_impossible := cssi_assign_boxAdt_tyLowers_impossible hwf
  extract_return_slots          := cssi_extract_return_slots hwf
  deinit_place_stmt             := cssi_deinit_place_stmt hwf hstab

end StmtStateOpsImpl

/-! ## Section 3: Silent Kernel Sanity Canaries (`private example`) -/

section StmtInstSanityCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc SemCtx.empty)
    (hwf : CharonFunStaticWf sc ctx)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ctx.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ctx.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (extPinHook : CharonExtPinHook T GF sc)
    (hstab : CharonExtPinExprStable sc extPinHook)
    (hrefId : ∀ (dest : MiniRust.LLBC.Reg.Place) (ref : MiniRust.LLBC.Reg.TypeDeclRef) (tid : TypeDeclId)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (vid : VariantId) (disc : Int),
      dest.ty = .Adt ref →
      placeSymTy? krate sc.ctx.aliasFuel dest = some (.adt tid rs ts cs trs) →
      variantDiscriminant? pc.bundle ref.id vid = .ok disc →
      ref.id = tid) :
    StmtStateOps sc ctx ci TermPost extPin extPinHook :=
  mkStmtStateOps hwf hdropArg ci TermPost extPin hstab hrefId

end StmtInstSanityCanaries

end Aeneas.IrisWP

