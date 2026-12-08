/-
  Live `live_fn_spec` Liftings of Dynamic-Dispatch Trampolines & Supertrait VTable Getters
  (`LLBC/IrisExt/LiveDynTrampolineWP.lean`).

  Lifts the `fn_spec` theorems in `LLBC/IrisExt/DynTrampolineWP.lean` onto `LLBC.live_fn_spec`:
  - Section 1: Supertrait VTable Getter (`live_fn_spec_superGetter*`).
  - Section 2: Direct Dynamic-Dispatch Trampoline (`live_fn_spec_dynTrampoline_direct_*`
    taking `live_fn_spec` for `methodFn` directly, plus `*_of_fn_spec` liftings).
  - Section 3: Supertrait-Chain Dynamic-Dispatch Trampoline (`live_fn_spec_dynTrampoline_chain`
    taking `▷ live_fn_spec` for `methodFn` and `□ (∀ s, ⌜s ∈ steps⌝ -∗ ▷ live_fn_spec ...)`
    for getters via `cfg_region_wp_dynTrampoline_chain_{step,loop}_live`, plus
    `live_fn_spec_dynTrampoline_chain_of_fn_spec`).
-/
import Proofs.LLBC.LivePlaceWP
import Proofs.LLBC.LiveTactics
import Proofs.LLBC.IrisExt.DynTrampolineWP

local stepindex Nat

namespace LLBC.IrisExt

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.LLBC

section Helpers

private theorem trampoline_args_cty_ldtwp {T : Type} [Target T] (prog : Program) :
    ∀ (fls : List LocalName) (floc : SpecMap LocalName Ty)
      (args : SpecList (Value (BasicProvenance Unit) × Ty)),
      (∀ loc ∈ fls, ∃ ty, floc.get loc = some ty ∧ ty.Wf T prog) →
      fls.length = args.length →
      (∀ p ∈ fls.zip args, floc.get p.1 = some p.2.2) →
      ∀ (loc : LocalName) (v : Value (BasicProvenance Unit)) (ty : Ty),
        (loc, (v, ty)) ∈ fls.zip args → floc.get loc = some ty ∧ ty.Wf T prog := by
  intro fls
  induction fls with
  | nil => intro _ args _ _ _ _ _ _ hmem; cases hmem
  | cons fl ftl ih =>
    intro floc args hwf hlen hdyn loc v ty hmem
    cases args with
    | nil => simp at hlen
    | cons a atail =>
      simp only [List.zip_cons_cons, List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · cases hhead
        have hd := hdyn (fl, (v, ty)) (by simp)
        obtain ⟨ty', hget', hwf'⟩ := hwf fl (by simp)
        have heq : ty' = ty := Option.some.inj (hget'.symm.trans hd)
        exact ⟨hd, heq ▸ hwf'⟩
      · exact ih floc atail (fun l hl => hwf l (by simp [hl])) (Nat.succ.inj hlen)
          (fun p hp => hdyn p (by simp [hp])) loc v ty htail

private theorem trampoline_args_compat_ldtwp {T : Type} [Target T] (prog : Program) :
    ∀ (fls mls : List LocalName) (floc mloc : SpecMap LocalName Ty)
      (args : SpecList (Value (BasicProvenance Unit) × Ty)),
      (∀ loc ∈ fls, ∃ ty, floc.get loc = some ty ∧ ty.Wf T prog) →
      mls.length = fls.length →
      (∀ p ∈ fls.zip mls, ∃ fty mty, floc.get p.1 = some fty ∧ mloc.get p.2 = some mty ∧
        checkAbiCompatibility fty mty = .ret true) →
      fls.length = args.length →
      (∀ p ∈ fls.zip args, floc.get p.1 = some p.2.2) →
      mls.length = args.length ∧
      (∀ (loc : LocalName) (cval : Value (BasicProvenance Unit)) (cty : Ty),
        (loc, (cval, cty)) ∈ mls.zip args →
        ∃ aty, mloc.get loc = some aty ∧
          checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T prog) := by
  intro fls
  induction fls with
  | nil =>
    intro mls _ _ args _ hlen_m _ hlen_a _
    cases mls with
    | nil => cases args with | nil => exact ⟨rfl, fun _ _ _ h => by cases h⟩ | cons _ _ => simp at hlen_a
    | cons _ _ => simp at hlen_m
  | cons fl ftl ih =>
    intro mls floc mloc args hwf hlen_m hcompat hlen_a hdyn
    cases mls with
    | nil => simp at hlen_m
    | cons ml mtl =>
      cases args with
      | nil => simp at hlen_a
      | cons a atail =>
        have htail_res := ih mtl floc mloc atail
          (fun l hl => hwf l (by simp [hl])) (Nat.succ.inj hlen_m)
          (fun p hp => hcompat p (by simp [hp])) (Nat.succ.inj hlen_a)
          (fun p hp => hdyn p (by simp [hp]))
        refine ⟨by simp [htail_res.1], ?_⟩
        intro loc cval cty hmem
        simp only [List.zip_cons_cons, List.mem_cons] at hmem
        rcases hmem with hhead | htail
        · cases hhead
          have hdyn_hd := hdyn (fl, (cval, cty)) (by simp)
          obtain ⟨ty', hget', hwf'⟩ := hwf fl (by simp)
          have heq1 : ty' = cty := Option.some.inj (hget'.symm.trans hdyn_hd)
          obtain ⟨fty, mty, hgf, hgm, hcab⟩ := hcompat (fl, ml) (by simp)
          have heq2 : fty = cty := Option.some.inj (hgf.symm.trans hdyn_hd)
          exact ⟨mty, hgm, heq2 ▸ hcab, heq1 ▸ hwf'⟩
        · exact htail_res.2 loc cval cty htail

private theorem trampoline_args_noSafePtrs_ldtwp :
    ∀ (fls : List LocalName) (floc : SpecMap LocalName Ty)
      (args : SpecList (Value (BasicProvenance Unit) × Ty)),
      (∀ loc ∈ fls, ∀ ty, floc.get loc = some ty → ty.hasNoSafePtrs = true) →
      fls.length = args.length →
      (∀ p ∈ fls.zip args, floc.get p.1 = some p.2.2) →
      ∀ p ∈ args, p.2.hasNoSafePtrs = true := by
  intro fls
  induction fls with
  | nil => intro _ args _ hlen _ p hp; cases args with | nil => cases hp | cons _ _ => simp at hlen
  | cons fl ftl ih =>
    intro floc args hno hlen hdyn p hp
    cases args with
    | nil => cases hp
    | cons a atail =>
      rcases List.mem_cons.mp hp with rfl | htl
      · exact hno fl (by simp) p.2 (hdyn (fl, p) (by simp))
      · exact ih floc atail (fun l hl ty hget => hno l (by simp [hl]) ty hget) (Nat.succ.inj hlen)
          (fun q hq => hdyn q (by simp [hq])) p htl

private theorem stackSlotTok_live_place_pts_to_alloc_ptr {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (kind : AllocationKind) (sz : Size) (al : Align) (v : MrValue) (ty : Ty)
    (hprov : ptr.provenance = some (id, ())) (hlay : ty.layout? T = some (.Sized sz al)) :
    stackSlotTok T id kind ptr.addr sz al ∗
      live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ⊢@{IProp GF}
      alloc_info (T := T) id kind ptr.addr sz al ∗ alloc_alive (T := T) id kind sz (.own 1) ∗
      place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty := by
  rcases ptr with ⟨addr, prov⟩; simp only [ThinPointer.widen] at hprov ⊢; subst hprov
  exact stackSlotTok_live_place_pts_to_place_pts_and_alive env id kind addr sz al v ty hlay

end Helpers

/-! ## Section 1: Supertrait VTable Getter (`internSuperVTableGetter?`) `live_fn_spec` -/

section LiveSuperGetter

/-- Live `live_fn_spec` for a 1-block supertrait vtable getter function. -/
theorem live_fn_spec_superGetter {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (superVtName : VTableName) (superTraitName : TraitName)
    (superVtPtr : ThinPointer (BasicProvenance Unit)) (superVt : VTable)
    (hptr : env.vtable_ptrs.get superVtName = some superVtPtr)
    (hinb : SpecInt.inBounds superVtPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hfrom : (env.vtableFromPtr superVtPtr).run = .ret (.ok superVt))
    (htrait : superVt.trait_name = superTraitName)
    (hwf_ret : (Ty.Ptr (.VTablePtr superTraitName)).Wf T env.prog)
    (hret_ty : func.locals.get func.ret = some (.Ptr (.VTablePtr superTraitName)))
    (hargs : func.args = [])
    (hblk : func.blocks.get func.start = some {
      statements := [.Assign (.Local func.ret)
        (.Constant (.VTablePointer superVtName) (.Ptr (.VTablePtr superTraitName)))]
      terminator := .Return, kind := .Regular }) :
    (emp : IProp GF) ⊢ live_fn_spec env TermPost func
      (fun _ => emp) (fun ret_val => iprop(⌜ret_val = .Ptr (superVtPtr.widen none)⌝)) := by
  iintro _; iapply (fn_spec_to_live_fn_spec env TermPost func)
  exact fn_spec_superGetter hwide env TermPost func superVtName superTraitName
    superVtPtr superVt hptr hinb hfrom htrait hwf_ret hret_ty hargs hblk

/-- Live corollary of `fn_spec_superGetter_of_vtable_ptrs`. -/
theorem live_fn_spec_superGetter_of_vtable_ptrs {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (superVtName : VTableName) (superTraitName : TraitName)
    (superVtPtr : ThinPointer (BasicProvenance Unit)) (superVt : VTable)
    (hptr : env.vtable_ptrs.get superVtName = some superVtPtr)
    (hinb : SpecInt.inBounds superVtPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hvt : env.prog.vtables.get superVtName = some superVt)
    (htrait : superVt.trait_name = superTraitName)
    (hinj : ∀ name ptr', (name, ptr') ∈ env.vtable_ptrs.entries → ptr' = superVtPtr → name = superVtName)
    (hwf_ret : (Ty.Ptr (.VTablePtr superTraitName)).Wf T env.prog)
    (hret_ty : func.locals.get func.ret = some (.Ptr (.VTablePtr superTraitName)))
    (hargs : func.args = [])
    (hblk : func.blocks.get func.start = some {
      statements := [.Assign (.Local func.ret)
        (.Constant (.VTablePointer superVtName) (.Ptr (.VTablePtr superTraitName)))]
      terminator := .Return, kind := .Regular }) :
    (emp : IProp GF) ⊢ live_fn_spec env TermPost func
      (fun _ => emp) (fun ret_val => iprop(⌜ret_val = .Ptr (superVtPtr.widen none)⌝)) := by
  iintro _; iapply (fn_spec_to_live_fn_spec env TermPost func)
  exact fn_spec_superGetter_of_vtable_ptrs hwide env TermPost func superVtName superTraitName
    superVtPtr superVt hptr hinb hvt htrait hinj hwf_ret hret_ty hargs hblk

/-- Live corollary of `fn_spec_superGetter_of_dom`. -/
theorem live_fn_spec_superGetter_of_dom {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (superVtName : VTableName) (superTraitName : TraitName)
    (superVtPtr : ThinPointer (BasicProvenance Unit)) (superVt : VTable)
    (hdom : VTablePtrDomValid env superVtName superVtPtr)
    (hvt : env.prog.vtables.get superVtName = some superVt)
    (htrait : superVt.trait_name = superTraitName)
    (hwf_ret : (Ty.Ptr (.VTablePtr superTraitName)).Wf T env.prog)
    (hret_ty : func.locals.get func.ret = some (.Ptr (.VTablePtr superTraitName)))
    (hargs : func.args = [])
    (hblk : func.blocks.get func.start = some {
      statements := [.Assign (.Local func.ret)
        (.Constant (.VTablePointer superVtName) (.Ptr (.VTablePtr superTraitName)))]
      terminator := .Return, kind := .Regular }) :
    (emp : IProp GF) ⊢ live_fn_spec env TermPost func
      (fun _ => emp) (fun ret_val => iprop(⌜ret_val = .Ptr (superVtPtr.widen none)⌝)) := by
  iintro _; iapply (fn_spec_to_live_fn_spec env TermPost func)
  exact fn_spec_superGetter_of_dom hwide env TermPost func superVtName superTraitName
    superVtPtr superVt hdom hvt htrait hwf_ret hret_ty hargs hblk

/-- Live corollary of `fn_spec_superGetter_body` for `SuperVTableGetterBody`. -/
theorem live_fn_spec_superGetter_body {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (superVtName : VTableName) (superTraitName : TraitName)
    (loc0 : LocalName) (bb0 : BbName)
    (superVtPtr : ThinPointer (BasicProvenance Unit)) (superVt : VTable)
    (hptr : env.vtable_ptrs.get superVtName = some superVtPtr)
    (hinb : SpecInt.inBounds superVtPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hfrom : (env.vtableFromPtr superVtPtr).run = .ret (.ok superVt))
    (htrait : superVt.trait_name = superTraitName)
    (hwf_ret : (Ty.Ptr (.VTablePtr superTraitName)).Wf T env.prog)
    (hbody : func = {
      locals := (SpecMap.empty.insert loc0 (.Ptr (.VTablePtr superTraitName))).2
      args := [], ret := loc0, calling_convention := .Rust
      blocks := (SpecMap.empty.insert bb0 {
        statements := [.Assign (.Local loc0)
          (.Constant (.VTablePointer superVtName) (.Ptr (.VTablePtr superTraitName)))]
        terminator := .Return, kind := .Regular }).2
      start := bb0, implicit_writes := true }) :
    (emp : IProp GF) ⊢ live_fn_spec env TermPost func
      (fun _ => emp) (fun ret_val => iprop(⌜ret_val = .Ptr (superVtPtr.widen none)⌝)) := by
  iintro _; iapply (fn_spec_to_live_fn_spec env TermPost func)
  exact fn_spec_superGetter_body hwide env TermPost func superVtName superTraitName
    loc0 bb0 superVtPtr superVt hptr hinb hfrom htrait hwf_ret hbody

end LiveSuperGetter

/-! ## Section 2: Direct Dynamic-Dispatch Trampoline (`superSlotPath = []`) `live_fn_spec` -/

section LiveDirectTrampoline

/-- General `live_fn_spec` for a direct dynamic-dispatch trampoline (`superSlotPath = []`),
    taking a `live_fn_spec` for `methodFn` directly. -/
theorem live_fn_spec_dynTrampoline_direct_gen {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func methodFn : Function) (retBb : BbName) (method : TraitMethodName)
    (leafPtrVal : ValueExpr) (vtTrait : TraitName)
    (vtPtr : ThinPointer (BasicProvenance Unit)) (vt : VTable)
    (methodFnName : FnName) (methodFnPtr : ThinPointer (BasicProvenance Unit))
    (LeafPred : SpecList (Value (BasicProvenance Unit) × Ty) → Prop)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF)
    (D_arg : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) (D_ret : IProp GF)
    (hvt : (env.vtableFromPtr vtPtr).run = .ret (.ok vt))
    (hmeth : vt.methods.get method = some methodFnName)
    (hfn_ptr : env.fn_ptrs.get methodFnName = some methodFnPtr)
    (hinb_fn : SpecInt.inBounds methodFnPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hne0_fn : methodFnPtr.addr ≠ 0)
    (hfn_from : (env.fnFromPtr (.Ptr (methodFnPtr.widen none))).run = .ret (.ok methodFn))
    (hconv : func.calling_convention = methodFn.calling_convention)
    (hwf_fn : methodFn.Wf T env.prog) (hvsz : methodFn.localsValidSize T = true)
    (hret_ty : ∃ retTy, func.locals.get func.ret = some retTy ∧ retTy.Wf T env.prog ∧
      methodFn.locals.get methodFn.ret = some retTy ∧ checkAbiCompatibility retTy retTy = .ret true)
    (hargs_wf : ∀ loc ∈ func.args, ∃ ty, func.locals.get loc = some ty ∧ ty.Wf T env.prog)
    (hargs_len : methodFn.args.length = func.args.length)
    (hargs_compat : ∀ p ∈ func.args.zip methodFn.args,
      ∃ fty mty, func.locals.get p.1 = some fty ∧ methodFn.locals.get p.2 = some mty ∧
        checkAbiCompatibility fty mty = .ret true)
    (hblk0 : func.blocks.get func.start = some {
      statements := func.args.map fun l => .Validate (.Local l) true
      terminator := .Call (.UnOp (.VTableMethodLookup method) (.UnOp .GetMetadata leafPtrVal))
        func.calling_convention (func.args.map fun l => .ByValue (.Load (.Local l)))
        (.Local func.ret) (some retBb) none
      kind := .Regular })
    (hblk_ret : func.blocks.get retBb = some {
      statements := [], terminator := .Return, kind := .Regular })
    (hleaf : ∀ (tid : ThreadId) (self : Thread (BasicMem T)) (fr : StackFrame (BasicMem T))
        (argPtrs : SpecList (ThinPointer (BasicProvenance Unit)))
        (args : SpecList (Value (BasicProvenance Unit) × Ty)),
      self.curFrame = .ret fr → fr.func = func →
      args.length = func.args.length → argPtrs.length = func.args.length →
      (∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2) → LeafPred args →
      frame_args_pts T env fr func.args argPtrs args ∗ D_arg args ∗
        args_deref_ok env TermPost (D_arg args) args ⊢
        WPi (embedLangStep tid (self.evalValueLang env leafPtrVal).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ res, ∃ ptr ptr_ty,
            ⌜res = ((.Ptr ptr, .Ptr ptr_ty), self) ∧ ptr_ty.metaKind = .VTablePointer vtTrait ∧
              ptr.metadata = some (.VTablePointer vtPtr) ∧
              SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
              vt.trait_name = vtTrait⌝ ∗
            frame_args_pts T env fr func.args argPtrs args ∗ D_arg args }})
    (hret_deref : ∀ (tid : ThreadId) (retVal : Value (BasicProvenance Unit)) (retTy : Ty),
      func.locals.get func.ret = some retTy →
      iprop(Post retVal ∗ D_ret ∗ val_valid T env retVal retTy) ⊢
        WPi (embedLangStep tid (env.checkValueDerefLang retVal retTy).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => iprop(Post retVal ∗ D_ret) }}) :
    ▷ live_fn_spec env TermPost methodFn Pre Post ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜LeafPred args⌝ ∗
          ⌜∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2⌝ ∗
          D_arg args ∗ (D_arg args -∗ Pre args) ∗
          args_deref_ok env TermPost (D_arg args) args ∗ D_ret))
        (fun ret_val => iprop(Post ret_val ∗ D_ret)) := by
  iintro #Hmethod_spec
  iunfold live_fn_spec; imodintro; iunfold live_fn_wp
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
  iintro %⟨hst, hret_get, hfn, hpop, hnb, hns, hex, hperm, hlen_args, hlen_ap, _⟩
  iintro ⟨%hleaf_pred, %hargs_dyn, HD_arg, Hto_pre, #Hvd, HD_ret⟩ Hret Hargs Hcaller_ret Hcont
  subst hst; rcases hfn with rfl
  rcases hret_ty with ⟨retTy, hfunc_ret, hwf_ret, hm_ret, hret_compat⟩
  have hret_eq : callee_ret_ty = retTy := Option.some.inj (hret_get.symm.trans hfunc_ret)
  subst callee_ret_ty
  have hcty := trampoline_args_cty_ldtwp env.prog callee_fr.func.args callee_fr.func.locals args
    hargs_wf hlen_args hargs_dyn
  obtain ⟨hm_args_len, hm_args_compat⟩ := trampoline_args_compat_ldtwp env.prog
    callee_fr.func.args methodFn.args callee_fr.func.locals methodFn.locals args
    hargs_wf hargs_len hargs_compat hlen_args hargs_dyn
  icases (live_frame_args_pts_iff env callee_fr callee_fr.func.args arg_ptrs args).mp $$ Hargs with Hargs
  icases live_place_pts_uninit_acc_write env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy $$
    Hcaller_ret with ⟨Hdst_un, Hdst_close⟩
  iunfold live_frame_ret_pts at Hret
  icases Hret with ⟨%ret_id, %ret_sz, %ret_al, %⟨hfr_loc, hprov, _, _, hlay_opt, _⟩, HretTok, HretUninit⟩
  let exits : BbName → Thread (BasicMem T) → IProp GF := fun _ _ => iprop(False)
  iapply (cfg_region_wp_adequacy env TermPost tid exits)
  isplitl [Hto_pre HD_arg HD_ret HretTok HretUninit Hargs Hdst_un Hdst_close Hcont]
  · let blk0 : BasicBlock := {
      statements := callee_fr.func.args.map fun l => .Validate (.Local l) true
      terminator := .Call (.UnOp (.VTableMethodLookup method) (.UnOp .GetMetadata leafPtrVal))
        callee_fr.func.calling_convention (callee_fr.func.args.map fun l => .ByValue (.Load (.Local l)))
        (.Local callee_fr.func.ret) (some retBb) none
      kind := .Regular }
    have hbb0 : callee_fr.func.blocks.get callee_fr.next_block = some blk0 := by rw [hnb]; exact hblk0
    have hstack_eq : callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] := by
      simp [List.append_assoc]
    rw [hstack_eq]
    have hlen_fa_ap : callee_fr.func.args.length = arg_ptrs.length := hlen_args.trans hlen_ap.symm
    iapply (cfg_region_wp_validate_args env TermPost tid exits (callers ++ [caller_fr]) up blk0 []
      (D_arg args) hwide callee_fr.func.args arg_ptrs args callee_fr hbb0
      (by simp [blk0]) hns hlen_fa_ap hlen_ap hcty)
    isplitl [Hargs]; · iexact Hargs
    isplitr; · iexact Hvd
    isplitl [HD_arg]; · iexact HD_arg
    iintro ⟨HD_arg', Hargs'⟩
    let callee_fr1 : StackFrame (BasicMem T) :=
      { callee_fr with next_stmt := Int.ofNat callee_fr.func.args.length }
    have hbb1 : callee_fr1.func.blocks.get callee_fr1.next_block = some blk0 := hbb0
    have hlen1 : (callee_fr1.next_stmt == blk0.statements.len) = true := by
      simp [callee_fr1, blk0, SpecList.len]
    iapply (cfg_region_wp_call_live hwide env TermPost tid exits (callers ++ [caller_fr]) callee_fr1 up blk0
      (.UnOp (.VTableMethodLookup method) (.UnOp .GetMetadata leafPtrVal)) callee_fr.func.calling_convention
      (callee_fr.func.args.map fun l => .ByValue (.Load (.Local l))) (.Local callee_fr.func.ret) retBb
      none methodFn Pre Post
      iprop(stackSlotTok T ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
        live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
        frame_args_pts T env callee_fr callee_fr.func.args arg_ptrs args ∗
        D_arg args ∗ args_deref_ok env TermPost (D_arg args) args ∗
        live_fn_spec env TermPost methodFn Pre Post ∗ D_ret ∗ (D_arg args -∗ Pre args) ∗
        place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
        ((∀ v', place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) v' retTy -∗
            live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) v' retTy) ∧
          (place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy -∗
            live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy)) ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
            Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          iprop(Post ret_val ∗ D_ret) -∗
          live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗
          threadWP env TermPost tid caller_th'))
      hbb1 hlen1 rfl)
    · iintro ⟨HretTok', HretUninit', Hargs'', HD_arg'', #Hvd', #Hms', HD_ret', Hto_pre', Hdst', Hdst_cl', Hcont'⟩
      let th1 : Thread (BasicMem T) := ⟨(callers ++ [caller_fr]) ++ [callee_fr1], .Enabled, up⟩
      have hcur1 : th1.curFrame = ITree.ret callee_fr1 := Thread.curFrame_append_singleton _ _ _ _
      iapply (wpi_apply_frame (Ms := ⊤) (Me := ⊤)
        iprop(live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
          stackSlotTok T ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
          frame_args_pts T env callee_fr callee_fr.func.args arg_ptrs args ∗
          D_arg args ∗ args_deref_ok env TermPost (D_arg args) args ∗
          live_fn_spec env TermPost methodFn Pre Post ∗ D_ret ∗ (D_arg args -∗ Pre args) ∗
          place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
          ((∀ v', place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) v' retTy -∗
              live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) v' retTy) ∧
            (place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy -∗
              live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy)) ∗
          (∀ ret_val caller_th',
            ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
              Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
            iprop(Post ret_val ∗ D_ret) -∗
            live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗
            threadWP env TermPost tid caller_th'))
        (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
          th1 env callee_fr.func.ret callee_fr1 retTy ret_ptr hcur1 hfunc_ret hfr_loc))
      · intro res1
        iintro ⟨%hres1, HretUninit', HretTok'', Hargs''', HD_arg''', #Hvd'', #Hms'', HD_ret'', Hto_pre'', Hdst'', Hdst_cl'', Hcont''⟩
        rcases res1 with ⟨⟨ret_place1, ret_ty1⟩, th1'⟩
        rcases Prod.mk.inj hres1 with ⟨hpt1, hth1⟩; rcases Prod.mk.inj hpt1 with ⟨hplace1, hty1⟩
        subst ret_place1 ret_ty1 th1'
        isplitl [HretUninit']; · iexact HretUninit'
        iintro HretUninit''
        let P_leaf : IProp GF := iprop(frame_args_pts T env callee_fr1 callee_fr.func.args arg_ptrs args ∗
          D_arg args ∗ args_deref_ok env TermPost (D_arg args) args)
        let Φ_lookup : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF := fun x =>
          iprop(⌜x = ((.Ptr (methodFnPtr.widen none), .Ptr .FnPtr), th1)⌝ ∗
            frame_args_pts T env callee_fr1 callee_fr.func.args arg_ptrs args ∗ D_arg args)
        have hlookup : P_leaf ⊢ WPi embedLangStep tid
            (th1.evalValueLang env (.UnOp (.VTableMethodLookup method) (.UnOp .GetMetadata leafPtrVal))).run @>
            langH T (threadWP env TermPost) NoErrPost; ⊤ {{ Φ_lookup }} := by
          refine iwp_evalValue_vtableMethodLookup_of_vtableFromPtr (threadWP env TermPost) NoErrPost tid
            th1 env method (.UnOp .GetMetadata leafPtrVal) Φ_lookup P_leaf ?_
          refine iwp_evalValue_getMetadata_vtable (threadWP env TermPost) NoErrPost tid
            th1 env leafPtrVal _ P_leaf ?_
          iintro ⟨Hargs_lf, HD_arg_lf, #Hvd_lf⟩
          ihave Hlf := hleaf tid th1 callee_fr1 arg_ptrs args hcur1 rfl hlen_args.symm hlen_fa_ap.symm
            hargs_dyn hleaf_pred $$ [Hargs_lf HD_arg_lf]
          · iframe Hargs_lf HD_arg_lf Hvd_lf
          iapply wpi_wand $$ Hlf
          iintro %res_lf ⟨%lptr, %lptr_ty, %⟨hlres, hlmk, hlmeta, hvinb, hltrait⟩, Hargs4, HD_arg4⟩
          subst hlres
          iexists lptr, lptr_ty, vtTrait, vtPtr, vt
          isplitr; · ipureintro; exact ⟨rfl, rfl, hlmk, hlmeta, hvinb, hvt, hltrait⟩
          iintro _
          iexists (vtPtr.widen none), (.VTablePtr vtTrait), vt, methodFnName, methodFnPtr
          isplitr; · ipureintro; exact ⟨rfl, rfl, hvt, hmeth, hfn_ptr, hinb_fn, hne0_fn⟩
          iintro _; isplitr; · ipureintro; exact rfl
          iframe Hargs4 HD_arg4
        ihave Hlookup := hlookup $$ [Hargs''' HD_arg''']
        · isplitl [Hargs''']
          · unfold frame_args_pts
            iapply (listSep_frame_arg_pts_with_frame env callee_fr callee_fr1 rfl rfl _).mp
            iexact Hargs'''
          · iframe HD_arg''' Hvd''
        iapply wpi_wand $$ Hlookup
        iintro %res_fn ⟨%hres_fn, Hargs4, HD_arg4⟩
        subst hres_fn
        isplitr; · ipureintro; exact hfn_from
        iapply (evalArgsWP_load_locals env TermPost tid th1
          callee_fr1 (D_arg args) hcur1 callee_fr.func.args arg_ptrs args hlen_fa_ap hlen_ap hcty)
        isplitl [Hargs4]; · iexact Hargs4
        isplitr; · iexact Hvd''
        isplitl [HD_arg4]; · iexact HD_arg4
        iintro ⟨Hargs5, HD_arg5⟩
        iexists retTy, ret_ptr, (callers ++ [caller_fr]), callee_fr1, up
        isplitr
        · ipureintro; exact ⟨hwf_fn, hvsz, hconv, hm_ret, hret_compat, hm_args_len, hm_args_compat, rfl, rfl⟩
        ihave ⟨Hvals_valid, Hargs5'⟩ :=
          (frame_args_pts_val_valid_dtwp env callee_fr1 callee_fr1.func.args arg_ptrs args hlen_fa_ap hlen_args) $$ Hargs5
        isplitl [Hvals_valid]; · iexact Hvals_valid
        isplitr; · iexact Hms''
        isplitl [Hto_pre'' HD_arg5]; · iapply Hto_pre''; iexact HD_arg5
        isplitl [HretUninit'']; · iexact HretUninit''
        iintro %ret_val %th_after %hjump Hpost_m Hret_pts_live
        have hjump_eq := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) callee_fr1 .Enabled up retBb
        have hth_after : th_after = Thread.mk
            ((callers ++ [caller_fr]) ++ [{ callee_fr1 with next_block := retBb, next_stmt := 0 }])
            .Enabled up := Specr.ITree.ret.inj (hjump.symm.trans hjump_eq)
        subst th_after
        let callee_fr2 : StackFrame (BasicMem T) := { callee_fr1 with next_block := retBb, next_stmt := 0 }
        have hbb2 : callee_fr2.func.blocks.get callee_fr2.next_block = some {
            statements := [], terminator := .Return, kind := .Regular } := hblk_ret
        have hlen2 : (callee_fr2.next_stmt ==
            ({ statements := [], terminator := .Return, kind := .Regular } : BasicBlock).statements.len) = true := rfl
        icases stackSlotTok_live_place_pts_to_alloc_ptr env ret_ptr ret_id .Stack ret_sz ret_al
            ret_val retTy hprov hlay_opt $$ [HretTok'' Hret_pts_live] with ⟨#HretInfo', HretAlive', Hret_pts_after⟩
        · iframe HretTok'' Hret_pts_live
        icases (place_pts_val_valid_dtwp env _ (.own 1) ret_val retTy) $$ Hret_pts_after with ⟨#Hv_ret, Hret_pts_after⟩
        have hth_rw : Thread.mk ((callers ++ [caller_fr]) ++ [callee_fr2]) .Enabled up =
            Thread.mk (callers ++ [caller_fr, callee_fr2]) .Enabled up := by simp [List.append_assoc]
        rw [hth_rw]
        iapply (cfg_region_wp_return_frame_args hwide env TermPost tid exits caller_fr callee_fr2 callers up
          { statements := [], terminator := .Return, kind := .Regular } nb ub caller_ret_ptr ret_ptr
          arg_ptrs args retTy ret_val iprop(Post ret_val ∗ D_ret ∗ val_valid T env ret_val retTy)
          hbb2 hlen2 rfl hpop hfunc_ret hfr_loc hperm hlen_fa_ap hlen_ap hwf_ret)
        · iintro ⟨Hpost_p, HD_ret_p, #Hv_p⟩
          ihave Hw_ret := hret_deref tid ret_val retTy hfunc_ret $$ [Hpost_p HD_ret_p]
          · iframe Hpost_p HD_ret_p Hv_p
          iapply wpi_wand $$ Hw_ret
          iintro %_ ⟨Hpost_p', HD_ret_p'⟩
          iframe Hpost_p' HD_ret_p' Hv_p
        · iframe Hpost_m HD_ret'' Hv_ret
          isplitl [HretAlive']
          · iexists ret_id, ret_sz, ret_al; isplitr; · ipureintro; exact ⟨hprov, hlay_opt⟩
            iframe HretInfo' HretAlive'
          isplitl [Hret_pts_after]; · iexact Hret_pts_after
          isplitl [Hargs5']
          · unfold frame_args_pts
            iapply (listSep_frame_arg_pts_with_frame env callee_fr1 callee_fr2 rfl rfl _).mp
            iexact Hargs5'
          isplitl [Hdst'']; · iexact Hdst''
          iintro ⟨Hpost_pair, HD_ret_pair, _⟩ Hcaller_ret_pts
          iapply threadWP_to_cfg_region_wp
          ihave Hw := BI.and_elim_l $$ Hdst_cl''
          ihave Hlive_pts := Hw $$ %ret_val Hcaller_ret_pts
          iapply Hcont'' $$ [] [Hpost_pair HD_ret_pair] Hlive_pts
          · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
          · iframe Hpost_pair HD_ret_pair
      · isplitr; · itrivial
        iframe HretUninit' HretTok' Hargs'' HD_arg'' Hvd' Hms' HD_ret' Hto_pre' Hdst' Hdst_cl' Hcont'
    · imodintro
      isplitl [HretTok]; · iexact HretTok
      isplitl [HretUninit]; · iexact HretUninit
      isplitl [Hargs']; · iexact Hargs'
      isplitl [HD_arg']; · iexact HD_arg'
      isplitr; · iexact Hvd
      isplitr; · iexact Hmethod_spec
      iframe HD_ret Hto_pre Hdst_un Hdst_close Hcont
  · iintro %bb %th_exit %_ Hfalse; iexfalso; iexact Hfalse

/-- Live direct-pointer (`leafPath = []`) dyn-dispatch trampoline `live_fn_spec`,
    taking `live_fn_spec` for `methodFn` directly. -/
theorem live_fn_spec_dynTrampoline_direct_ptr {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func methodFn : Function) (retBb : BbName) (method : TraitMethodName)
    (recvLoc : LocalName) (pt : PtrType) (vtTrait : TraitName)
    (vtPtr : ThinPointer (BasicProvenance Unit)) (vt : VTable)
    (methodFnName : FnName) (methodFnPtr : ThinPointer (BasicProvenance Unit))
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF)
    (D_arg : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) (D_ret : IProp GF)
    (hargs_head : ∃ restLocs, func.args = recvLoc :: restLocs)
    (hrecv_ty : func.locals.get recvLoc = some (.Ptr pt)) (hrecv_wf : (Ty.Ptr pt).Wf T env.prog)
    (hmk : pt.metaKind = .VTablePointer vtTrait)
    (hvt : (env.vtableFromPtr vtPtr).run = .ret (.ok vt)) (htrait : vt.trait_name = vtTrait)
    (hinb_vt : SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hmeth : vt.methods.get method = some methodFnName)
    (hfn_ptr : env.fn_ptrs.get methodFnName = some methodFnPtr)
    (hinb_fn : SpecInt.inBounds methodFnPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hne0_fn : methodFnPtr.addr ≠ 0)
    (hfn_from : (env.fnFromPtr (.Ptr (methodFnPtr.widen none))).run = .ret (.ok methodFn))
    (hconv : func.calling_convention = methodFn.calling_convention)
    (hwf_fn : methodFn.Wf T env.prog) (hvsz : methodFn.localsValidSize T = true)
    (hret_ty : ∃ retTy, func.locals.get func.ret = some retTy ∧ retTy.Wf T env.prog ∧
      methodFn.locals.get methodFn.ret = some retTy ∧ checkAbiCompatibility retTy retTy = .ret true)
    (hargs_wf : ∀ loc ∈ func.args, ∃ ty, func.locals.get loc = some ty ∧ ty.Wf T env.prog)
    (hargs_len : methodFn.args.length = func.args.length)
    (hargs_compat : ∀ p ∈ func.args.zip methodFn.args,
      ∃ fty mty, func.locals.get p.1 = some fty ∧ methodFn.locals.get p.2 = some mty ∧
        checkAbiCompatibility fty mty = .ret true)
    (hblk0 : func.blocks.get func.start = some {
      statements := func.args.map fun l => .Validate (.Local l) true
      terminator := .Call (.UnOp (.VTableMethodLookup method) (.UnOp .GetMetadata (.Load (.Local recvLoc))))
        func.calling_convention (func.args.map fun l => .ByValue (.Load (.Local l)))
        (.Local func.ret) (some retBb) none
      kind := .Regular })
    (hblk_ret : func.blocks.get retBb = some {
      statements := [], terminator := .Return, kind := .Regular })
    (hret_deref : ∀ (tid : ThreadId) (retVal : Value (BasicProvenance Unit)) (retTy : Ty),
      func.locals.get func.ret = some retTy →
      iprop(Post retVal ∗ D_ret ∗ val_valid T env retVal retTy) ⊢
        WPi (embedLangStep tid (env.checkValueDerefLang retVal retTy).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => iprop(Post retVal ∗ D_ret) }}) :
    ▷ live_fn_spec env TermPost methodFn Pre Post ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(
          ⌜∃ ptr restArgs, args = (.Ptr ptr, .Ptr pt) :: restArgs ∧
            ptr.metadata = some (.VTablePointer vtPtr)⌝ ∗
          ⌜∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2⌝ ∗
          D_arg args ∗ (D_arg args -∗ Pre args) ∗
          args_deref_ok env TermPost (D_arg args) args ∗ D_ret))
        (fun ret_val => iprop(Post ret_val ∗ D_ret)) := by
  refine live_fn_spec_dynTrampoline_direct_gen hwide env TermPost func methodFn retBb method
    (.Load (.Local recvLoc)) vtTrait vtPtr vt methodFnName methodFnPtr
    (fun args => ∃ ptr restArgs, args = (.Ptr ptr, .Ptr pt) :: restArgs ∧
      ptr.metadata = some (.VTablePointer vtPtr))
    Pre Post D_arg D_ret hvt hmeth hfn_ptr hinb_fn hne0_fn hfn_from hconv hwf_fn hvsz hret_ty
    hargs_wf hargs_len hargs_compat hblk0 hblk_ret ?_ hret_deref
  intro tid self fr argPtrs args hcur hfr_func _ hlen_ap _ ⟨ptr, restArgs, hargs_eq, hmeta_eq⟩
  rcases hargs_head with ⟨restLocs, hfunc_args⟩
  subst hargs_eq
  have hap_cons : ∃ rp restPtrs, argPtrs = rp :: restPtrs := by
    rw [hfunc_args] at hlen_ap
    cases argPtrs with | nil => simp at hlen_ap | cons rp rps => exact ⟨rp, rps, rfl⟩
  rcases hap_cons with ⟨rp, restPtrs, rfl⟩
  have hfr_recv : fr.func.locals.get recvLoc = some (.Ptr pt) := by rw [hfr_func]; exact hrecv_ty
  unfold frame_args_pts args_deref_ok; rw [hfunc_args]; simp only [List.zip_cons_cons, listSep]
  iintro ⟨⟨Hhead, Htail⟩, HD, ⟨#Hvd_head, _⟩⟩
  ihave Hld := iwp_evalValue_leafPtrVal_direct TermPost tid self env fr recvLoc rp ptr pt
    (D_arg ((.Ptr ptr, .Ptr pt) :: restArgs)) hcur hfr_recv hrecv_wf $$ [Hhead HD]
  · iframe Hhead Hvd_head HD
  iapply wpi_wand $$ Hld
  iintro %res ⟨%hres, _, Hhead', HD'⟩
  iexists ptr, pt
  isplitr; · ipureintro; exact ⟨hres, hmk, hmeta_eq, hinb_vt, htrait⟩
  iframe Hhead' Htail HD'

/-- `noSafePtrs` specialization of `live_fn_spec_dynTrampoline_direct_ptr`,
    taking `live_fn_spec` for `methodFn` directly. -/
theorem live_fn_spec_dynTrampoline_direct_ptr_noSafePtrs {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func methodFn : Function) (retBb : BbName) (method : TraitMethodName)
    (recvLoc : LocalName) (pt : PtrType) (vtTrait : TraitName)
    (vtPtr : ThinPointer (BasicProvenance Unit)) (vt : VTable)
    (methodFnName : FnName) (methodFnPtr : ThinPointer (BasicProvenance Unit))
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF)
    (hargs_head : ∃ restLocs, func.args = recvLoc :: restLocs)
    (hrecv_ty : func.locals.get recvLoc = some (.Ptr pt)) (hrecv_wf : (Ty.Ptr pt).Wf T env.prog)
    (hmk : pt.metaKind = .VTablePointer vtTrait)
    (hvt : (env.vtableFromPtr vtPtr).run = .ret (.ok vt)) (htrait : vt.trait_name = vtTrait)
    (hinb_vt : SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hmeth : vt.methods.get method = some methodFnName)
    (hfn_ptr : env.fn_ptrs.get methodFnName = some methodFnPtr)
    (hinb_fn : SpecInt.inBounds methodFnPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hne0_fn : methodFnPtr.addr ≠ 0)
    (hfn_from : (env.fnFromPtr (.Ptr (methodFnPtr.widen none))).run = .ret (.ok methodFn))
    (hconv : func.calling_convention = methodFn.calling_convention)
    (hwf_fn : methodFn.Wf T env.prog) (hvsz : methodFn.localsValidSize T = true)
    (hret_ty : ∃ retTy, func.locals.get func.ret = some retTy ∧ retTy.Wf T env.prog ∧
      methodFn.locals.get methodFn.ret = some retTy ∧ checkAbiCompatibility retTy retTy = .ret true)
    (hargs_wf : ∀ loc ∈ func.args, ∃ ty, func.locals.get loc = some ty ∧ ty.Wf T env.prog)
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
    ▷ live_fn_spec env TermPost methodFn Pre Post ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(
          ⌜∃ ptr restArgs, args = (.Ptr ptr, .Ptr pt) :: restArgs ∧
            ptr.metadata = some (.VTablePointer vtPtr)⌝ ∗
          ⌜∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2⌝ ∗
          Pre args))
        Post := by
  have hbase := live_fn_spec_dynTrampoline_direct_ptr hwide env TermPost func methodFn retBb method
    recvLoc pt vtTrait vtPtr vt methodFnName methodFnPtr Pre Post
    (fun _ => iprop(emp)) iprop(emp)
    hargs_head hrecv_ty hrecv_wf hmk hvt htrait hinb_vt hmeth hfn_ptr hinb_fn hne0_fn
    hfn_from hconv hwf_fn hvsz hret_ty hargs_wf hargs_len hargs_compat hblk0 hblk_ret (by
      intro tid retVal retTy hget
      iintro ⟨Hpost, _, #Hv⟩
      iapply (wpi_apply_frame (Ms := ⊤) (Me := ⊤) (Post retVal)
        (iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid
          (Ms := ⊤) env retVal retTy (hret_no retTy hget)))
      · intro u; iintro ⟨_, Hpost'⟩; cases u
        isplitl [Hpost']; · iexact Hpost'
        itrivial
      · iframe Hv Hpost)
  iintro #Hmethod_spec
  ihave #Hspec := hbase $$ Hmethod_spec
  unfold live_fn_spec live_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hmeta
  iintro ⟨%hleaf, %hargs_dyn, Hpre⟩ Hret Hargs Hcaller_ret Hcont
  have hno_args : ∀ p ∈ args, p.2.hasNoSafePtrs = true :=
    trampoline_args_noSafePtrs_ldtwp func.args func.locals args hargs_no hmeta.2.2.2.2.2.2.2.2.1 hargs_dyn
  ihave #Hvd := args_deref_ok_of_noSafePtrs env TermPost (iprop(emp) : IProp GF) args hno_args
  iapply Hspec $$ [] [Hpre] Hret Hargs Hcaller_ret [Hcont]
  · ipureintro; exact hmeta
  · isplitr; · ipureintro; exact hleaf
    isplitr; · ipureintro; exact hargs_dyn
    isplitr; · itrivial
    isplitl [Hpre]; · iintro _; iexact Hpre
    isplitr; · iapply Hvd; itrivial
    itrivial
  · iintro %rv %cth %hj ⟨Hpost, _⟩ Hpts
    iapply Hcont $$ [] Hpost Hpts; ipureintro; exact hj

/-- Lift `fn_spec` of `methodFn` to `live_fn_spec` of a direct trampoline (`_gen`). -/
theorem live_fn_spec_dynTrampoline_direct_gen_of_fn_spec {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func methodFn : Function) (retBb : BbName) (method : TraitMethodName)
    (leafPtrVal : ValueExpr) (vtTrait : TraitName)
    (vtPtr : ThinPointer (BasicProvenance Unit)) (vt : VTable)
    (methodFnName : FnName) (methodFnPtr : ThinPointer (BasicProvenance Unit))
    (LeafPred : SpecList (Value (BasicProvenance Unit) × Ty) → Prop)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF)
    (D_arg : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) (D_ret : IProp GF)
    (hvt : (env.vtableFromPtr vtPtr).run = .ret (.ok vt))
    (hmeth : vt.methods.get method = some methodFnName)
    (hfn_ptr : env.fn_ptrs.get methodFnName = some methodFnPtr)
    (hinb_fn : SpecInt.inBounds methodFnPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hne0_fn : methodFnPtr.addr ≠ 0)
    (hfn_from : (env.fnFromPtr (.Ptr (methodFnPtr.widen none))).run = .ret (.ok methodFn))
    (hconv : func.calling_convention = methodFn.calling_convention)
    (hwf_fn : methodFn.Wf T env.prog) (hvsz : methodFn.localsValidSize T = true)
    (hret_ty : ∃ retTy, func.locals.get func.ret = some retTy ∧ retTy.Wf T env.prog ∧
      methodFn.locals.get methodFn.ret = some retTy ∧ checkAbiCompatibility retTy retTy = .ret true)
    (hargs_wf : ∀ loc ∈ func.args, ∃ ty, func.locals.get loc = some ty ∧ ty.Wf T env.prog)
    (hargs_len : methodFn.args.length = func.args.length)
    (hargs_compat : ∀ p ∈ func.args.zip methodFn.args,
      ∃ fty mty, func.locals.get p.1 = some fty ∧ methodFn.locals.get p.2 = some mty ∧
        checkAbiCompatibility fty mty = .ret true)
    (hblk0 : func.blocks.get func.start = some {
      statements := func.args.map fun l => .Validate (.Local l) true
      terminator := .Call (.UnOp (.VTableMethodLookup method) (.UnOp .GetMetadata leafPtrVal))
        func.calling_convention (func.args.map fun l => .ByValue (.Load (.Local l)))
        (.Local func.ret) (some retBb) none
      kind := .Regular })
    (hblk_ret : func.blocks.get retBb = some {
      statements := [], terminator := .Return, kind := .Regular })
    (hleaf : ∀ (tid : ThreadId) (self : Thread (BasicMem T)) (fr : StackFrame (BasicMem T))
        (argPtrs : SpecList (ThinPointer (BasicProvenance Unit)))
        (args : SpecList (Value (BasicProvenance Unit) × Ty)),
      self.curFrame = .ret fr → fr.func = func →
      args.length = func.args.length → argPtrs.length = func.args.length →
      (∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2) → LeafPred args →
      frame_args_pts T env fr func.args argPtrs args ∗ D_arg args ∗
        args_deref_ok env TermPost (D_arg args) args ⊢
        WPi (embedLangStep tid (self.evalValueLang env leafPtrVal).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ res, ∃ ptr ptr_ty,
            ⌜res = ((.Ptr ptr, .Ptr ptr_ty), self) ∧ ptr_ty.metaKind = .VTablePointer vtTrait ∧
              ptr.metadata = some (.VTablePointer vtPtr) ∧
              SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
              vt.trait_name = vtTrait⌝ ∗
            frame_args_pts T env fr func.args argPtrs args ∗ D_arg args }})
    (hret_deref : ∀ (tid : ThreadId) (retVal : Value (BasicProvenance Unit)) (retTy : Ty),
      func.locals.get func.ret = some retTy →
      iprop(Post retVal ∗ D_ret ∗ val_valid T env retVal retTy) ⊢
        WPi (embedLangStep tid (env.checkValueDerefLang retVal retTy).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => iprop(Post retVal ∗ D_ret) }}) :
    fn_spec env TermPost methodFn Pre Post ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜LeafPred args⌝ ∗
          ⌜∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2⌝ ∗
          D_arg args ∗ (D_arg args -∗ Pre args) ∗
          args_deref_ok env TermPost (D_arg args) args ∗ D_ret))
        (fun ret_val => iprop(Post ret_val ∗ D_ret)) := by
  iintro H; iapply (fn_spec_to_live_fn_spec env TermPost func)
  iapply (fn_spec_dynTrampoline_direct_gen hwide env TermPost func methodFn retBb method
    leafPtrVal vtTrait vtPtr vt methodFnName methodFnPtr LeafPred Pre Post D_arg D_ret
    hvt hmeth hfn_ptr hinb_fn hne0_fn hfn_from hconv hwf_fn hvsz hret_ty
    hargs_wf hargs_len hargs_compat hblk0 hblk_ret hleaf hret_deref); iexact H

/-- Lift `fn_spec` of `methodFn` to `live_fn_spec` of a direct-pointer trampoline (`_ptr`). -/
theorem live_fn_spec_dynTrampoline_direct_ptr_of_fn_spec {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func methodFn : Function) (retBb : BbName) (method : TraitMethodName)
    (recvLoc : LocalName) (pt : PtrType) (vtTrait : TraitName)
    (vtPtr : ThinPointer (BasicProvenance Unit)) (vt : VTable)
    (methodFnName : FnName) (methodFnPtr : ThinPointer (BasicProvenance Unit))
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF)
    (D_arg : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) (D_ret : IProp GF)
    (hargs_head : ∃ restLocs, func.args = recvLoc :: restLocs)
    (hrecv_ty : func.locals.get recvLoc = some (.Ptr pt)) (hrecv_wf : (Ty.Ptr pt).Wf T env.prog)
    (hmk : pt.metaKind = .VTablePointer vtTrait)
    (hvt : (env.vtableFromPtr vtPtr).run = .ret (.ok vt)) (htrait : vt.trait_name = vtTrait)
    (hinb_vt : SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hmeth : vt.methods.get method = some methodFnName)
    (hfn_ptr : env.fn_ptrs.get methodFnName = some methodFnPtr)
    (hinb_fn : SpecInt.inBounds methodFnPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hne0_fn : methodFnPtr.addr ≠ 0)
    (hfn_from : (env.fnFromPtr (.Ptr (methodFnPtr.widen none))).run = .ret (.ok methodFn))
    (hconv : func.calling_convention = methodFn.calling_convention)
    (hwf_fn : methodFn.Wf T env.prog) (hvsz : methodFn.localsValidSize T = true)
    (hret_ty : ∃ retTy, func.locals.get func.ret = some retTy ∧ retTy.Wf T env.prog ∧
      methodFn.locals.get methodFn.ret = some retTy ∧ checkAbiCompatibility retTy retTy = .ret true)
    (hargs_wf : ∀ loc ∈ func.args, ∃ ty, func.locals.get loc = some ty ∧ ty.Wf T env.prog)
    (hargs_len : methodFn.args.length = func.args.length)
    (hargs_compat : ∀ p ∈ func.args.zip methodFn.args,
      ∃ fty mty, func.locals.get p.1 = some fty ∧ methodFn.locals.get p.2 = some mty ∧
        checkAbiCompatibility fty mty = .ret true)
    (hblk0 : func.blocks.get func.start = some {
      statements := func.args.map fun l => .Validate (.Local l) true
      terminator := .Call (.UnOp (.VTableMethodLookup method) (.UnOp .GetMetadata (.Load (.Local recvLoc))))
        func.calling_convention (func.args.map fun l => .ByValue (.Load (.Local l)))
        (.Local func.ret) (some retBb) none
      kind := .Regular })
    (hblk_ret : func.blocks.get retBb = some {
      statements := [], terminator := .Return, kind := .Regular })
    (hret_deref : ∀ (tid : ThreadId) (retVal : Value (BasicProvenance Unit)) (retTy : Ty),
      func.locals.get func.ret = some retTy →
      iprop(Post retVal ∗ D_ret ∗ val_valid T env retVal retTy) ⊢
        WPi (embedLangStep tid (env.checkValueDerefLang retVal retTy).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => iprop(Post retVal ∗ D_ret) }}) :
    fn_spec env TermPost methodFn Pre Post ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(
          ⌜∃ ptr restArgs, args = (.Ptr ptr, .Ptr pt) :: restArgs ∧
            ptr.metadata = some (.VTablePointer vtPtr)⌝ ∗
          ⌜∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2⌝ ∗
          D_arg args ∗ (D_arg args -∗ Pre args) ∗
          args_deref_ok env TermPost (D_arg args) args ∗ D_ret))
        (fun ret_val => iprop(Post ret_val ∗ D_ret)) := by
  iintro H; iapply (fn_spec_to_live_fn_spec env TermPost func)
  iapply (fn_spec_dynTrampoline_direct_ptr hwide env TermPost func methodFn retBb method
    recvLoc pt vtTrait vtPtr vt methodFnName methodFnPtr Pre Post D_arg D_ret
    hargs_head hrecv_ty hrecv_wf hmk hvt htrait hinb_vt hmeth hfn_ptr hinb_fn hne0_fn
    hfn_from hconv hwf_fn hvsz hret_ty hargs_wf hargs_len hargs_compat hblk0 hblk_ret hret_deref); iexact H

/-- Lift `fn_spec` of `methodFn` to `live_fn_spec` of a `noSafePtrs` direct-pointer trampoline. -/
theorem live_fn_spec_dynTrampoline_direct_ptr_noSafePtrs_of_fn_spec {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func methodFn : Function) (retBb : BbName) (method : TraitMethodName)
    (recvLoc : LocalName) (pt : PtrType) (vtTrait : TraitName)
    (vtPtr : ThinPointer (BasicProvenance Unit)) (vt : VTable)
    (methodFnName : FnName) (methodFnPtr : ThinPointer (BasicProvenance Unit))
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF)
    (hargs_head : ∃ restLocs, func.args = recvLoc :: restLocs)
    (hrecv_ty : func.locals.get recvLoc = some (.Ptr pt)) (hrecv_wf : (Ty.Ptr pt).Wf T env.prog)
    (hmk : pt.metaKind = .VTablePointer vtTrait)
    (hvt : (env.vtableFromPtr vtPtr).run = .ret (.ok vt)) (htrait : vt.trait_name = vtTrait)
    (hinb_vt : SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hmeth : vt.methods.get method = some methodFnName)
    (hfn_ptr : env.fn_ptrs.get methodFnName = some methodFnPtr)
    (hinb_fn : SpecInt.inBounds methodFnPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hne0_fn : methodFnPtr.addr ≠ 0)
    (hfn_from : (env.fnFromPtr (.Ptr (methodFnPtr.widen none))).run = .ret (.ok methodFn))
    (hconv : func.calling_convention = methodFn.calling_convention)
    (hwf_fn : methodFn.Wf T env.prog) (hvsz : methodFn.localsValidSize T = true)
    (hret_ty : ∃ retTy, func.locals.get func.ret = some retTy ∧ retTy.Wf T env.prog ∧
      methodFn.locals.get methodFn.ret = some retTy ∧ checkAbiCompatibility retTy retTy = .ret true)
    (hargs_wf : ∀ loc ∈ func.args, ∃ ty, func.locals.get loc = some ty ∧ ty.Wf T env.prog)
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
    fn_spec env TermPost methodFn Pre Post ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(
          ⌜∃ ptr restArgs, args = (.Ptr ptr, .Ptr pt) :: restArgs ∧
            ptr.metadata = some (.VTablePointer vtPtr)⌝ ∗
          ⌜∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2⌝ ∗
          Pre args))
        Post := by
  iintro H; iapply (fn_spec_to_live_fn_spec env TermPost func)
  iapply (fn_spec_dynTrampoline_direct_ptr_noSafePtrs hwide env TermPost func methodFn retBb method
    recvLoc pt vtTrait vtPtr vt methodFnName methodFnPtr Pre Post
    hargs_head hrecv_ty hrecv_wf hmk hvt htrait hinb_vt hmeth hfn_ptr hinb_fn hne0_fn
    hfn_from hconv hwf_fn hvsz hret_ty hargs_wf hargs_len hargs_compat hargs_no hret_no hblk0 hblk_ret)
  iexact H

end LiveDirectTrampoline

/-! ## Section 3: Supertrait-Chain Dyn-Dispatch Trampoline (`superSlotPath ≠ []`) `live_fn_spec` -/

section LiveSupertraitChainTrampoline

/-- Live-call counterpart to `cfg_region_wp_dynTrampoline_chain_step`:
    executes `.StorageLive s.vtLoc` via `iwp_evalStatement_storageLive_live`, calls `s.getterFn`
    via `cfg_region_wp_call_live` consuming `▷ live_fn_spec` from the Iris context, and
    recombines `stackSlotTok` with `live_place_pts` via `stackSlotTok_live_place_pts_to_alloc_ptr`,
    preserving `alloc_alive` across every hop. -/
theorem cfg_region_wp_dynTrampoline_chain_step_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (baseLocals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (prevEntries : List VtSlotEntry)
    (blk : BasicBlock) (prefixStmts : List Statement)
    (curVtExpr : ValueExpr)
    (curTrait : TraitName) (curVtPtr : ThinPointer (BasicProvenance Unit)) (curVt : VTable)
    (s : ChainStepData)
    (retPtr : ThinPointer (BasicProvenance Unit)) (retTy : Ty)
    (argPtrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (D_arg : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) (R_tail : IProp GF)
    (hstep : ChainStepFrom T env fr.func curVt s)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hstmts : blk.statements = prefixStmts ++ [.StorageLive s.vtLoc])
    (hns : fr.next_stmt = Int.ofNat prefixStmts.length)
    (hterm : blk.terminator = .Call (.UnOp (.VTableMethodLookup s.stepSlot) curVtExpr)
      .Rust [] (.Local s.vtLoc) (some s.nextBb) none)
    (hloc : fr.locals = prevEntries.foldl (fun acc e => acc.insertOnly e.loc e.ptr) baseLocals)
    (hdisj_base : ∀ p ∈ baseLocals.entries, p.1 ≠ s.vtLoc)
    (hdisj_prev : ∀ e ∈ prevEntries, e.loc ≠ s.vtLoc)
    (hs_ne_args : s.vtLoc ∉ fr.func.args)
    (hs_ne_ret : s.vtLoc ≠ fr.func.ret)
    (hlen1 : fr.func.args.length = argPtrs.length)
    (hlen2 : argPtrs.length = args.length)
    (hcur_from : (env.vtableFromPtr curVtPtr).run = .ret (.ok curVt))
    (hcur_vt : ∀ (self : Thread (BasicMem T)) (fr1 : StackFrame (BasicMem T)),
      self.curFrame = .ret fr1 →
      fr1.func = fr.func →
      vt_slots_res T env fr1 prevEntries ∗ frame_args_pts T env fr1 fr.func.args argPtrs args ∗
        D_arg args ∗ args_deref_ok env TermPost (D_arg args) args ⊢
        WPi (embedLangStep tid (self.evalValueLang env curVtExpr).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ res, ⌜res = ((.Ptr (curVtPtr.widen none), .Ptr (.VTablePtr curTrait)), self)⌝ ∗
            val_valid T env (.Ptr (curVtPtr.widen none)) (.Ptr (.VTablePtr curTrait)) ∗
            vt_slots_res T env fr1 prevEntries ∗ frame_args_pts T env fr1 fr.func.args argPtrs args ∗
            D_arg args }}) :
    ▷ live_fn_spec env TermPost s.getterFn
        (fun _ => emp) (fun rv => iprop(⌜rv = .Ptr (s.nextVtPtr.widen none)⌝)) ∗
      frame_ret_pts T env fr retPtr retTy ∗
      frame_args_pts T env fr fr.func.args argPtrs args ∗
      D_arg args ∗ args_deref_ok env TermPost (D_arg args) args ∗
      vt_slots_res T env fr prevEntries ∗ R_tail ∗
      iprop(∀ (e : VtSlotEntry),
        ⌜e.loc = s.vtLoc ∧ e.traitName = s.nextTraitName ∧ e.vtPtr = s.nextVtPtr⌝ -∗
        frame_ret_pts T env (chainNextFrame fr baseLocals (prevEntries ++ [e]) s.nextBb) retPtr retTy -∗
        frame_args_pts T env (chainNextFrame fr baseLocals (prevEntries ++ [e]) s.nextBb) fr.func.args argPtrs args -∗
        D_arg args -∗
        vt_slots_res T env (chainNextFrame fr baseLocals (prevEntries ++ [e]) s.nextBb) (prevEntries ++ [e]) -∗
        R_tail -∗
        cfg_region_wp env TermPost tid exits
          (Thread.mk (callers ++ [chainNextFrame fr baseLocals (prevEntries ++ [e]) s.nextBb]) .Enabled up)) ⊢
      cfg_region_wp env TermPost tid exits (Thread.mk (callers ++ [fr]) .Enabled up) := by
  have hnot_mem_fr : ∀ p ∈ fr.locals.entries, p.1 ≠ s.vtLoc := by
    rw [hloc]; exact foldl_insertOnly_not_mem_dtwp (T := T) prevEntries baseLocals s.vtLoc hdisj_base hdisj_prev
  have hrem : fr.locals.remove s.vtLoc = (none, fr.locals) :=
    specMap_remove_not_mem_dtwp fr.locals s.vtLoc hnot_mem_fr
  have hne_stmt : (fr.next_stmt == blk.statements.len) = false := by
    rw [hns, hstmts]; simp [SpecList.len]; omega
  have hstmt_at : blk.statements.indexAtM fr.next_stmt = .ret (.StorageLive s.vtLoc) := by
    rw [hns, hstmts]
    simp [SpecList.indexAtM, Bind.bind, Pure.pure, assertM, Option.unwrapM,
      Specr.ITree.bind, Specr.ITree.pure]
  have hfty : fr.func.locals.indexAtM s.vtLoc = .ret (.Ptr (.VTablePtr s.nextTraitName)) := by
    unfold SpecMap.indexAtM; rw [hstep.vtLoc_ty]; rfl
  have hvsz_slot : Target.validSize T (Target.ptrSize T) = true :=
    vtablePtr_wf_validSize_dtwp hstep.vtLoc_wf
  iintro ⟨#Hgetter, Hret, Hargs, HD_arg, #Hvd, Hslots, HR_tail, Hcont⟩
  let R_live : IProp GF := iprop(
    live_fn_spec env TermPost s.getterFn
      (fun _ => emp) (fun rv => iprop(⌜rv = .Ptr (s.nextVtPtr.widen none)⌝)) ∗
    frame_ret_pts T env fr retPtr retTy ∗
    frame_args_pts T env fr fr.func.args argPtrs args ∗
    D_arg args ∗ args_deref_ok env TermPost (D_arg args) args ∗
    vt_slots_res T env fr prevEntries ∗ R_tail ∗
    iprop(∀ (e : VtSlotEntry),
      ⌜e.loc = s.vtLoc ∧ e.traitName = s.nextTraitName ∧ e.vtPtr = s.nextVtPtr⌝ -∗
      frame_ret_pts T env (chainNextFrame fr baseLocals (prevEntries ++ [e]) s.nextBb) retPtr retTy -∗
      frame_args_pts T env (chainNextFrame fr baseLocals (prevEntries ++ [e]) s.nextBb) fr.func.args argPtrs args -∗
      D_arg args -∗
      vt_slots_res T env (chainNextFrame fr baseLocals (prevEntries ++ [e]) s.nextBb) (prevEntries ++ [e]) -∗
      R_tail -∗
      cfg_region_wp env TermPost tid exits
        (Thread.mk (callers ++ [chainNextFrame fr baseLocals (prevEntries ++ [e]) s.nextBb]) .Enabled up)))
  iapply (cfg_region_wp_stmt env TermPost tid exits callers fr up blk (.StorageLive s.vtLoc)
    hblk hne_stmt hstmt_at R_live)
  · iintro ⟨#Hget', Hret', Hargs', HD_arg', #Hvd', Hslots', HR_tail', Hcont'⟩
    iapply (wpi_apply_frame (Ms := ⊤) (Me := ⊤) R_live
      (iwp_evalStatement_storageLive_live (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
        (Thread.mk (callers ++ [fr]) .Enabled up) env callers fr s.vtLoc
        (.Ptr (.VTablePtr s.nextTraitName)) (Target.ptrSize T) (Target.ptrAlign T) fr.locals
        rfl hfty hstep.vtLoc_layout hrem hvsz_slot))
    · intro th1
      iintro ⟨⟨%vt_id, %vt_addr, %⟨hgt, hal, _, hth1⟩, HvtTok, HvtUninit⟩,
        #Hget'', Hret'', Hargs'', HD_arg'', #Hvd'', Hslots'', HR_tail'', Hcont''⟩
      subst hth1
      let vt_ptr : ThinPointer (BasicProvenance Unit) := { addr := vt_addr, provenance := some (vt_id, ()) }
      let fr_sl : StackFrame (BasicMem T) := { fr with locals := fr.locals.insertOnly s.vtLoc vt_ptr }
      let fr1 : StackFrame (BasicMem T) := { fr_sl with next_stmt := fr.next_stmt + 1 }
      iexists callers, fr_sl
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      have hfr1_eq : ({ fr_sl with next_stmt := fr_sl.next_stmt + 1 } : StackFrame (BasicMem T)) = fr1 := rfl
      dsimp only; rw [hfr1_eq]
      let th1 : Thread (BasicMem T) := Thread.mk (callers ++ [fr1]) .Enabled up
      have hcur1 : th1.curFrame = ITree.ret fr1 := Thread.curFrame_append_singleton _ _ _ _
      have hbb1 : fr1.func.blocks.get fr1.next_block = some blk := hblk
      have hlen_st1 : (fr1.next_stmt == blk.statements.len) = true := by
        dsimp only [fr1, fr_sl]; rw [hns, hstmts]; simp [SpecList.len]
      have hfr1_loc : fr1.locals.get s.vtLoc = some vt_ptr :=
        specMap_get_insertOnly_self_dtwp fr.locals s.vtLoc vt_ptr
      have hfr1_fty : fr1.func.locals.get s.vtLoc = some (.Ptr (.VTablePtr s.nextTraitName)) := hstep.vtLoc_ty
      let P_call : IProp GF := iprop(
        live_place_pts_uninit T env { ptr := vt_ptr.widen none, aligned := true } (.own 1)
          (.Ptr (.VTablePtr s.nextTraitName)) ∗
        stackSlotTok T vt_id .Stack vt_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
        live_fn_spec env TermPost s.getterFn
          (fun _ => emp) (fun rv => iprop(⌜rv = .Ptr (s.nextVtPtr.widen none)⌝)) ∗
        frame_ret_pts T env fr retPtr retTy ∗
        frame_args_pts T env fr fr.func.args argPtrs args ∗
        D_arg args ∗ args_deref_ok env TermPost (D_arg args) args ∗
        vt_slots_res T env fr prevEntries ∗ R_tail ∗
        iprop(∀ (e : VtSlotEntry),
          ⌜e.loc = s.vtLoc ∧ e.traitName = s.nextTraitName ∧ e.vtPtr = s.nextVtPtr⌝ -∗
          frame_ret_pts T env (chainNextFrame fr baseLocals (prevEntries ++ [e]) s.nextBb) retPtr retTy -∗
          frame_args_pts T env (chainNextFrame fr baseLocals (prevEntries ++ [e]) s.nextBb) fr.func.args argPtrs args -∗
          D_arg args -∗
          vt_slots_res T env (chainNextFrame fr baseLocals (prevEntries ++ [e]) s.nextBb) (prevEntries ++ [e]) -∗
          R_tail -∗
          cfg_region_wp env TermPost tid exits
            (Thread.mk (callers ++ [chainNextFrame fr baseLocals (prevEntries ++ [e]) s.nextBb]) .Enabled up)))
      iapply (cfg_region_wp_call_live hwide env TermPost tid exits callers fr1 up blk
        (.UnOp (.VTableMethodLookup s.stepSlot) curVtExpr) .Rust [] (.Local s.vtLoc) s.nextBb none
        s.getterFn (fun _ => emp) (fun rv => iprop(⌜rv = .Ptr (s.nextVtPtr.widen none)⌝)) P_call
        hbb1 hlen_st1 hterm)
      · iintro ⟨HvtU, HvtTok3, #Hget3, Hret3, Hargs3, HD_arg3, #Hvd3, Hslots3, HR_tail3, Hcont3⟩
        iapply (wpi_apply_frame (Ms := ⊤) (Me := ⊤) P_call
          (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
            th1 env s.vtLoc fr1 (.Ptr (.VTablePtr s.nextTraitName)) vt_ptr hcur1 hfr1_fty hfr1_loc))
        · intro res1
          iintro ⟨%hres1, HvtU', HvtTok4, #Hget4, Hret4, Hargs4, HD_arg4, #Hvd4, Hslots4, HR_tail4, Hcont4⟩
          rcases res1 with ⟨⟨rp1, rty1⟩, th1'⟩
          rcases Prod.mk.inj hres1 with ⟨hpt1, rfl⟩
          rcases Prod.mk.inj hpt1 with ⟨hrp1, hrty1⟩
          subst rp1 rty1
          isplitl [HvtU']; · iexact HvtU'
          iintro HvtU''
          let P_vt : IProp GF := iprop(vt_slots_res T env fr1 prevEntries ∗
            frame_args_pts T env fr1 fr.func.args argPtrs args ∗
            D_arg args ∗ args_deref_ok env TermPost (D_arg args) args)
          let Φ_lookup : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF := fun x =>
            iprop(⌜x = ((.Ptr (s.getterFnPtr.widen none), .Ptr .FnPtr), th1)⌝ ∗
              vt_slots_res T env fr1 prevEntries ∗
              frame_args_pts T env fr1 fr.func.args argPtrs args ∗ D_arg args)
          have hlookup : P_vt ⊢ WPi embedLangStep tid
              (th1.evalValueLang env (.UnOp (.VTableMethodLookup s.stepSlot) curVtExpr)).run @>
              langH T (threadWP env TermPost) NoErrPost; ⊤ {{ Φ_lookup }} := by
            refine iwp_evalValue_vtableMethodLookup_of_vtableFromPtr (threadWP env TermPost) NoErrPost tid
              th1 env s.stepSlot curVtExpr Φ_lookup P_vt ?_
            iintro HP_vt
            ihave Hcv := hcur_vt th1 fr1 hcur1 rfl $$ HP_vt
            iapply wpi_wand $$ Hcv
            iintro %res_cv ⟨%hcv, _, Hslots_cv, Hargs_cv, HD_arg_cv⟩
            subst hcv
            iexists (curVtPtr.widen none), (.VTablePtr curTrait), curVt, s.getterFnName, s.getterFnPtr
            isplitr
            · ipureintro; exact ⟨rfl, rfl, hcur_from, hstep.step_method, hstep.getter_ptr,
                hstep.getter_inb, hstep.getter_ne0⟩
            · iintro _
              isplitr; · ipureintro; exact rfl
              iframe Hslots_cv Hargs_cv HD_arg_cv
          ihave Hlookup := hlookup $$ [Hslots4 Hargs4 HD_arg4]
          · isplitl [Hslots4]
            · iapply (vt_slots_res_with_frame (GF := GF) env
                { fr with locals := fr.locals.insertOnly s.vtLoc vt_ptr } fr1 rfl rfl prevEntries).mp
              iapply (vt_slots_res_insertOnly_fresh (GF := GF) env fr prevEntries s.vtLoc vt_ptr hdisj_prev).mpr
              iexact Hslots4
            · isplitl [Hargs4]
              · ihave Hargs4' := (frame_args_pts_insertOnly_vtLoc (GF := GF) env fr s.vtLoc vt_ptr
                  fr.func.args argPtrs args hs_ne_args hlen1 hlen2).mpr $$ Hargs4
                unfold frame_args_pts
                iapply (listSep_frame_arg_pts_with_frame env
                  { fr with locals := fr.locals.insertOnly s.vtLoc vt_ptr } fr1 rfl rfl _).mp
                iexact Hargs4'
              · isplitl [HD_arg4]; · iexact HD_arg4
                iexact Hvd4
          iapply wpi_wand $$ Hlookup
          iintro %res_fn ⟨%hres_fn, Hslots5, Hargs5, HD_arg5⟩
          subst hres_fn
          isplitr; · ipureintro; exact hstep.getter_from
          dsimp only [evalArgsWP]
          iexists (.Ptr (.VTablePtr s.nextTraitName)), vt_ptr, callers, fr1, up
          isplitr
          · ipureintro
            refine ⟨hstep.getter_wf, hstep.getter_vsz, hstep.getter_conv.symm, hstep.getter_ret,
              hstep.vtLoc_abi, ?_, ?_, rfl, rfl⟩
            · simp [hstep.getter_args]
            · intro _ _ _ hmem; simp [hstep.getter_args] at hmem
          isplitr; · unfold listSep; itrivial
          isplitr; · iexact Hget4
          isplitr; · itrivial
          isplitl [HvtU'']; · iexact HvtU''
          iintro %ret_val %th_after %hjump %hret_val Hvt_pts_live
          subst hret_val
          have hjump_eq := Thread.jumpToBlock_append_singleton callers fr1 .Enabled up s.nextBb
          have hth_after : th_after = Thread.mk (callers ++ [{ fr1 with next_block := s.nextBb, next_stmt := 0 }])
              .Enabled up := Specr.ITree.ret.inj (hjump.symm.trans hjump_eq)
          subst th_after
          icases stackSlotTok_live_place_pts_to_alloc_ptr env vt_ptr vt_id .Stack
              (Target.ptrSize T) (Target.ptrAlign T) (.Ptr (s.nextVtPtr.widen none))
              (.Ptr (.VTablePtr s.nextTraitName)) rfl hstep.vtLoc_layout $$ [HvtTok4 Hvt_pts_live] with
            ⟨#HvtI', HvtA', Hvt_pts⟩
          · iframe HvtTok4 Hvt_pts_live
          let newE : VtSlotEntry :=
            ⟨s.vtLoc, vt_ptr, vt_id, Target.ptrSize T, Target.ptrAlign T, s.nextTraitName, s.nextVtPtr⟩
          have hfr_next_eq : ({ fr1 with next_block := s.nextBb, next_stmt := 0 } : StackFrame (BasicMem T)) =
              chainNextFrame fr baseLocals (prevEntries ++ [newE]) s.nextBb := by
            simp only [chainNextFrame, fr1, fr_sl, List.foldl_append, List.foldl_cons, List.foldl_nil]
            rw [hloc]; rfl
          rw [hfr_next_eq]
          let fr_next := chainNextFrame fr baseLocals (prevEntries ++ [newE]) s.nextBb
          have hloc_fn1 : fr1.locals = fr_next.locals := by
            simp only [fr1, fr_sl, fr_next, chainNextFrame, List.foldl_append, List.foldl_cons, List.foldl_nil]
            rw [hloc]; rfl
          have hloc_fn2 : ({ fr with locals := fr.locals.insertOnly s.vtLoc vt_ptr } :
              StackFrame (BasicMem T)).locals = fr_next.locals := hloc_fn1
          ihave Hcall := Hcont4 $$ %newE [] [Hret4] [Hargs5] [HD_arg5] [Hslots5 HvtA' Hvt_pts] [HR_tail4]
          · ipureintro; exact ⟨rfl, rfl, rfl⟩
          · iapply (frame_ret_pts_with_frame (GF := GF) env
              { fr with locals := fr.locals.insertOnly s.vtLoc vt_ptr } fr_next rfl hloc_fn2 retPtr retTy).mp
            iapply (frame_ret_pts_insertOnly_vtLoc (GF := GF) env fr s.vtLoc vt_ptr retPtr retTy hs_ne_ret).mpr
            iexact Hret4
          · unfold frame_args_pts
            iapply (listSep_frame_arg_pts_with_frame env fr1 fr_next hloc_fn1 rfl _).mp
            iexact Hargs5
          · iexact HD_arg5
          · iapply (vt_slots_res_append env fr_next prevEntries [newE]).mpr
            isplitl [Hslots5]
            · iapply (vt_slots_res_with_frame (GF := GF) env fr1 fr_next rfl hloc_fn1 prevEntries).mp
              iexact Hslots5
            · unfold vt_slots_res; simp only [listSep]
              isplitl [HvtA' Hvt_pts]
              · unfold vt_slot_res
                isplitr
                · ipureintro
                  refine ⟨?_, hstep.vtLoc_ty, rfl, hgt, hal, hstep.vtLoc_layout⟩
                  rw [← hloc_fn1]; exact hfr1_loc
                · isplitr; · iexact HvtI'
                  isplitl [HvtA']; · iexact HvtA'
                  iexact Hvt_pts
              · itrivial
          · iexact HR_tail4
          · iexact Hcall
        · isplitr; · itrivial
          isplitl [HvtU]; · iexact HvtU
          isplitl [HvtTok3]; · iexact HvtTok3
          isplitr; · iexact Hget3
          isplitl [Hret3]; · iexact Hret3
          isplitl [Hargs3]; · iexact Hargs3
          isplitl [HD_arg3]; · iexact HD_arg3
          isplitr; · iexact Hvd3
          isplitl [Hslots3]; · iexact Hslots3
          isplitl [HR_tail3]; · iexact HR_tail3
          iexact Hcont3
      · imodintro
        isplitl [HvtUninit]; · iexact HvtUninit
        isplitl [HvtTok]; · iexact HvtTok
        isplitr; · iexact Hget''
        isplitl [Hret'']; · iexact Hret''
        isplitl [Hargs'']; · iexact Hargs''
        isplitl [HD_arg'']; · iexact HD_arg''
        isplitr; · iexact Hvd''
        isplitl [Hslots'']; · iexact Hslots''
        isplitl [HR_tail'']; · iexact HR_tail''
        iexact Hcont''
    · isplitr; · itrivial
      isplitr; · iexact Hget'
      isplitl [Hret']; · iexact Hret'
      isplitl [Hargs']; · iexact Hargs'
      isplitl [HD_arg']; · iexact HD_arg'
      isplitr; · iexact Hvd'
      isplitl [Hslots']; · iexact Hslots'
      isplitl [HR_tail']; · iexact HR_tail'
      iexact Hcont'
  · imodintro
    isplitr; · iexact Hgetter
    isplitl [Hret]; · iexact Hret
    isplitl [Hargs]; · iexact Hargs
    isplitl [HD_arg]; · iexact HD_arg
    isplitr; · iexact Hvd
    isplitl [Hslots]; · iexact Hslots
    isplitl [HR_tail]; · iexact HR_tail
    iexact Hcont

/-- Live-call counterpart to `cfg_region_wp_dynTrampoline_chain_loop`:
    walks all remaining supertrait steps `restSteps`, consuming
    `□ (∀ s, ⌜s ∈ restSteps⌝ -∗ ▷ live_fn_spec env TermPost s.getterFn ...)` from the Iris context. -/
theorem cfg_region_wp_dynTrampoline_chain_loop_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (func : Function) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (baseLocals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (retPtr : ThinPointer (BasicProvenance Unit)) (retTy : Ty)
    (argPtrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (D_arg : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) (R_tail : IProp GF)
    (hlen1 : func.args.length = argPtrs.length)
    (hlen2 : argPtrs.length = args.length) :
    ∀ (restSteps : List ChainStepData)
      (tr0 : TraitName) (vp0 : ThinPointer (BasicProvenance Unit)) (vt0 : VTable)
      (prevLoc : LocalName) (curBb : BbName)
      (trEnd : TraitName) (vpEnd : ThinPointer (BasicProvenance Unit)) (vtEnd : VTable)
      (endLoc : LocalName) (endBb : BbName)
      (prevEntries : List VtSlotEntry) (lastEntry : VtSlotEntry)
      (fr : StackFrame (BasicMem T)),
      ChainTailFrom T env func tr0 vp0 vt0 prevLoc curBb restSteps trEnd vpEnd vtEnd endLoc endBb →
      fr.func = func →
      fr.next_block = curBb →
      fr.next_stmt = 0 →
      fr.locals = (prevEntries ++ [lastEntry]).foldl (fun acc e => acc.insertOnly e.loc e.ptr) baseLocals →
      lastEntry.loc = prevLoc →
      lastEntry.traitName = tr0 →
      lastEntry.vtPtr = vp0 →
      (env.vtableFromPtr vp0).run = .ret (.ok vt0) →
      (Ty.Ptr (.VTablePtr tr0)).Wf T env.prog →
      List.Nodup ((prevEntries.map (·.loc)) ++ [lastEntry.loc] ++ restSteps.map (·.vtLoc)) →
      (∀ s ∈ restSteps, ∀ p ∈ baseLocals.entries, p.1 ≠ s.vtLoc) →
      (∀ e ∈ prevEntries ++ [lastEntry], e.loc ∉ func.args ∧ e.loc ≠ func.ret) →
      (∀ s ∈ restSteps, s.vtLoc ∉ func.args ∧ s.vtLoc ≠ func.ret) →
      □ (∀ s, ⌜s ∈ restSteps⌝ -∗
          ▷ live_fn_spec env TermPost s.getterFn
            (fun _ => emp) (fun rv => iprop(⌜rv = .Ptr (s.nextVtPtr.widen none)⌝))) ∗
        frame_ret_pts T env fr retPtr retTy ∗
        frame_args_pts T env fr func.args argPtrs args ∗
        D_arg args ∗ args_deref_ok env TermPost (D_arg args) args ∗
        vt_slots_res T env fr (prevEntries ++ [lastEntry]) ∗ R_tail ∗
        iprop(∀ (newEntries : List VtSlotEntry) (finalEntry : VtSlotEntry),
          ⌜newEntries.length = restSteps.length ∧
            newEntries.map (·.loc) = restSteps.map (·.vtLoc) ∧
            finalEntry.loc = endLoc ∧ finalEntry.traitName = trEnd ∧ finalEntry.vtPtr = vpEnd ∧
            finalEntry ∈ (prevEntries ++ [lastEntry] ++ newEntries)⌝ -∗
          frame_ret_pts T env (chainNextFrame fr baseLocals (prevEntries ++ [lastEntry] ++ newEntries) endBb) retPtr retTy -∗
          frame_args_pts T env (chainNextFrame fr baseLocals (prevEntries ++ [lastEntry] ++ newEntries) endBb) func.args argPtrs args -∗
          D_arg args -∗
          vt_slots_res T env (chainNextFrame fr baseLocals (prevEntries ++ [lastEntry] ++ newEntries) endBb)
            (prevEntries ++ [lastEntry] ++ newEntries) -∗
          R_tail -∗
          cfg_region_wp env TermPost tid exits
            (Thread.mk (callers ++ [chainNextFrame fr baseLocals (prevEntries ++ [lastEntry] ++ newEntries) endBb]) .Enabled up)) ⊢
        cfg_region_wp env TermPost tid exits (Thread.mk (callers ++ [fr]) .Enabled up) := by
  intro restSteps
  induction restSteps with
  | nil =>
    intro tr0 vp0 vt0 prevLoc curBb trEnd vpEnd vtEnd endLoc endBb prevEntries lastEntry fr
      htail _ hnb hns hloc hloc0 htr0 hvp0 _ _ _ _ _ _
    cases htail with
      | nil =>
        iintro ⟨_, Hret, Hargs, HD_arg, _, Hslots, HR_tail, Hcont⟩
        have hfr_eq : fr = chainNextFrame fr baseLocals (prevEntries ++ [lastEntry] ++ []) curBb := by
          cases fr; dsimp only at hnb hns hloc ⊢
          subst hnb hns
          simp only [chainNextFrame, List.append_nil] at hloc ⊢
          rw [hloc]
          rfl
        ihave Hc := Hcont $$ %([] : List VtSlotEntry) %lastEntry [] [Hret] [Hargs] [HD_arg] [Hslots] [HR_tail]
        · ipureintro; refine ⟨rfl, rfl, hloc0, htr0, hvp0, by simp⟩
        · rw [← hfr_eq]; iexact Hret
        · rw [← hfr_eq]; iexact Hargs
        · iexact HD_arg
        · rw [← hfr_eq]; simp only [List.append_nil]; iexact Hslots
        · iexact HR_tail
        · rw [show Thread.mk (callers ++ [fr]) .Enabled up =
            Thread.mk (callers ++ [chainNextFrame fr baseLocals (prevEntries ++ [lastEntry] ++ []) curBb]) .Enabled up
            from by rw [← hfr_eq]]
          iexact Hc
  | cons s rest ih =>
    intro tr0 vp0 vt0 prevLoc curBb trEnd vpEnd vtEnd endLoc endBb prevEntries lastEntry fr
      htail hfr_fn hnb hns hloc hloc0 htr0 hvp0 hvt0 hwf0 hnodup hdisj_base hdisj_prev hdisj_rest
    cases htail with
    | cons _ _ hbb_eq hstep hblk_s htail_rest =>
      subst hbb_eq hfr_fn
      have hbb_fr : fr.func.blocks.get fr.next_block = some {
          statements := [.StorageLive s.vtLoc]
          terminator := .Call (.UnOp (.VTableMethodLookup s.stepSlot) (.Load (.Local prevLoc)))
            .Rust [] (.Local s.vtLoc) (some s.nextBb) none
          kind := .Regular } := by rw [hnb]; exact hblk_s
      have hnodup' : List.Nodup (prevEntries.map (·.loc) ++ [lastEntry.loc]) ∧
          s.vtLoc ∉ prevEntries.map (·.loc) ++ [lastEntry.loc] ∧
          List.Nodup (rest.map (·.vtLoc)) ∧
          (∀ x ∈ prevEntries ++ [lastEntry], x.loc ≠ s.vtLoc) := by
        simp only [List.map_cons, List.nodup_append, List.nodup_cons, List.mem_append,
          List.mem_cons, List.mem_map] at hnodup
        refine ⟨by
            refine List.nodup_append.mpr ⟨hnodup.1.1, by simp, ?_⟩
            intro a ha b hb heq
            simp only [List.mem_singleton] at hb; subst hb
            rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
            exact hnodup.1.2.2 x.loc ⟨x, hx, rfl⟩ lastEntry.loc (Or.inl rfl) heq,
          ?_, by simp [hnodup.2.1], ?_⟩
        · intro hmem
          simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, _root_.or_false] at hmem
          rcases hmem with h | h
          · exact hnodup.2.2 s.vtLoc (Or.inl h) s.vtLoc (Or.inl rfl) rfl
          · exact hnodup.2.2 s.vtLoc (Or.inr (Or.inl h)) s.vtLoc (Or.inl rfl) rfl
        · intro x hx heq
          have hm : (∃ a, a ∈ prevEntries ∧ a.loc = x.loc) ∨ x.loc = lastEntry.loc ∨ x.loc ∈ ([] : List LocalName) := by
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | hx
            · exact Or.inl ⟨x, hx, rfl⟩
            · rw [hx]; exact Or.inr (Or.inl rfl)
          rw [heq] at hm
          exact hnodup.2.2 s.vtLoc hm s.vtLoc (Or.inl rfl) rfl
      iintro ⟨#Hgetters, Hret, Hargs, HD_arg, #Hvd, Hslots, HR_tail, Hcont⟩
      iapply (cfg_region_wp_dynTrampoline_chain_step_live hwide env TermPost tid exits callers fr up baseLocals
        (prevEntries ++ [lastEntry]) _ [] (.Load (.Local prevLoc)) tr0 vp0 vt0 s
        retPtr retTy argPtrs args D_arg R_tail hstep hbb_fr rfl hns rfl hloc
        (hdisj_base s (by simp)) hnodup'.2.2.2
        (hdisj_rest s (by simp)).1 (hdisj_rest s (by simp)).2 hlen1 hlen2 hvt0 ?_)
      · intro self fr1 hcur1 hfr1_fn
        iintro ⟨Hslots1, Hargs1, HD_arg1, _⟩
        have Hsplit := vt_slots_res_append (GF := GF) env fr1 prevEntries [lastEntry]
        icases Hsplit.mp $$ Hslots1 with ⟨Hprev1, Hlast1⟩
        have h_last_ent : vt_slots_res T env fr1 [lastEntry] ⊢@{IProp GF} vt_slot_res T env fr1 lastEntry := by
          unfold vt_slots_res; simp only [listSep]; iintro ⟨H, _⟩; iexact H
        ihave Hle1 := h_last_ent $$ Hlast1
        ihave Hld := vt_slot_res_load TermPost tid self env fr1 lastEntry
          iprop(vt_slots_res T env fr1 prevEntries ∗ frame_args_pts T env fr1 fr.func.args argPtrs args ∗ D_arg args)
          hcur1 (by rw [htr0]; exact hwf0) $$ [Hle1 Hprev1 Hargs1 HD_arg1]
        · isplitl [Hle1]; · iexact Hle1
          isplitl [Hprev1]; · iexact Hprev1
          isplitl [Hargs1]; · iexact Hargs1
          iexact HD_arg1
        rw [← hloc0, ← htr0, ← hvp0]
        iapply wpi_wand $$ Hld
        iintro %res ⟨%hres, #Hv, Hle1', Hprev1', Hargs1', HD_arg1'⟩
        isplitr; · ipureintro; exact hres
        isplitr; · iexact Hv
        isplitl [Hprev1' Hle1']
        · iapply Hsplit.mpr
          isplitl [Hprev1']; · iexact Hprev1'
          unfold vt_slots_res; simp only [listSep]
          isplitl [Hle1']; · iexact Hle1'
          itrivial
        · isplitl [Hargs1']; · iexact Hargs1'
          iexact HD_arg1'
      · isplitr; · iapply Hgetters; ipureintro; simp
        isplitl [Hret]; · iexact Hret
        isplitl [Hargs]; · iexact Hargs
        isplitl [HD_arg]; · iexact HD_arg
        isplitr; · iexact Hvd
        isplitl [Hslots]; · iexact Hslots
        isplitl [HR_tail]; · iexact HR_tail
        iintro %newE %⟨hne_loc, hne_tr, hne_vp⟩ Hret_n Hargs_n HD_arg_n Hslots_n HR_tail_n
        let fr_next := chainNextFrame fr baseLocals ((prevEntries ++ [lastEntry]) ++ [newE]) s.nextBb
        have hloc_next : fr_next.locals = ((prevEntries ++ [lastEntry]) ++ [newE]).foldl
            (fun acc e => acc.insertOnly e.loc e.ptr) baseLocals := rfl
        have hnodup_next : List.Nodup ((prevEntries ++ [lastEntry]).map (·.loc) ++ [newE.loc] ++
            rest.map (·.vtLoc)) := by
          rw [hne_loc]
          simpa [List.append_assoc, List.map_append] using hnodup
        have hdisj_prev_next : ∀ e ∈ (prevEntries ++ [lastEntry]) ++ [newE],
            e.loc ∉ fr.func.args ∧ e.loc ≠ fr.func.ret := by
          intro e he
          rcases List.mem_append.mp he with he | he
          · exact hdisj_prev e he
          · simp only [List.mem_singleton] at he
            rw [he, hne_loc]; exact hdisj_rest s (by simp)
        iapply (ih s.nextTraitName s.nextVtPtr s.nextVt s.vtLoc s.nextBb
          trEnd vpEnd vtEnd endLoc endBb (prevEntries ++ [lastEntry]) newE fr_next
          htail_rest rfl rfl rfl hloc_next hne_loc hne_tr hne_vp
          hstep.nextVt_from hstep.vtLoc_wf hnodup_next
          (fun t ht => hdisj_base t (by simp [ht])) hdisj_prev_next
          (fun t ht => hdisj_rest t (by simp [ht])))
        isplitr
        · imodintro; iintro %t %ht; iapply Hgetters; ipureintro; exact List.mem_cons_of_mem _ ht
        isplitl [Hret_n]; · iexact Hret_n
        isplitl [Hargs_n]; · iexact Hargs_n
        isplitl [HD_arg_n]; · iexact HD_arg_n
        isplitr; · iexact Hvd
        isplitl [Hslots_n]; · iexact Hslots_n
        isplitl [HR_tail_n]; · iexact HR_tail_n
        iintro %tailEntries %finalE %⟨hlen_t, hmap_t, hf_loc, hf_tr, hf_vp, hf_mem⟩
          Hret_f Hargs_f HD_arg_f Hslots_f HR_tail_f
        have h_eq_all : ((prevEntries ++ [lastEntry]) ++ [newE] ++ tailEntries) =
            (prevEntries ++ [lastEntry] ++ (newE :: tailEntries)) := by
          simp [List.append_assoc]
        have hfr_end_eq : chainNextFrame fr_next baseLocals ((prevEntries ++ [lastEntry]) ++ [newE] ++ tailEntries) endBb =
            chainNextFrame fr baseLocals (prevEntries ++ [lastEntry] ++ (newE :: tailEntries)) endBb := by
          simp only [chainNextFrame, fr_next, h_eq_all]
        ihave Hc := Hcont $$ %(newE :: tailEntries) %finalE [] [Hret_f] [Hargs_f] [HD_arg_f] [Hslots_f] [HR_tail_f]
        · ipureintro
          refine ⟨by simp [hlen_t], by simp [hne_loc, hmap_t], hf_loc, hf_tr, hf_vp, ?_⟩
          rw [← h_eq_all]; exact hf_mem
        · rw [← hfr_end_eq]; iexact Hret_f
        · rw [← hfr_end_eq]; iexact Hargs_f
        · iexact HD_arg_f
        · rw [← hfr_end_eq, ← h_eq_all]; iexact Hslots_f
        · iexact HR_tail_f
        · rw [hfr_end_eq]; iexact Hc

/-- Helper isolating the `StorageDead` + `Return` tail of `live_fn_spec_dynTrampoline_chain`. -/
private theorem live_fn_spec_dynTrampoline_chain_ret {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr callee_fr fr_call : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (baseLocals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (allEntries : List VtSlotEntry) (steps : List ChainStepData)
    (retBb nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
    (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (retTy : Ty) (ret_val : Value (BasicProvenance Unit))
    (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
    (Post : Value (BasicProvenance Unit) → IProp GF) (D_ret : IProp GF)
    (hblk_ret : callee_fr.func.blocks.get retBb = some {
      statements := steps.map fun s => .StorageDead s.vtLoc
      terminator := .Return, kind := .Regular })
    (hfr_call_fn : fr_call.func = callee_fr.func)
    (hfr_call_pop : fr_call.stack_pop_action = callee_fr.stack_pop_action)
    (hpop : callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hfunc_ret : callee_fr.func.locals.get callee_fr.func.ret = some retTy)
    (hwf_ret : retTy.Wf T env.prog)
    (hperm : baseLocals.entries.Perm ((callee_fr.func.ret, ret_ptr) :: List.zip callee_fr.func.args arg_ptrs))
    (hlen_fa_ap : callee_fr.func.args.length = arg_ptrs.length) (hlen_ap : arg_ptrs.length = args.length)
    (hfr_call_loc : fr_call.locals = allEntries.foldl (fun acc e => acc.insertOnly e.loc e.ptr) baseLocals)
    (hfr_call_ret_get : fr_call.locals.get fr_call.func.ret = some ret_ptr)
    (hall_map : allEntries.map (·.loc) = steps.map (·.vtLoc)) (hall_nodup : List.Nodup (allEntries.map (·.loc)))
    (hdisj_all_args : ∀ e ∈ allEntries, e.loc ∉ callee_fr.func.args)
    (hdisj_all_ret : ∀ e ∈ allEntries, e.loc ≠ callee_fr.func.ret)
    (hdisj_all_base : ∀ e ∈ allEntries, ∀ p ∈ baseLocals.entries, p.1 ≠ e.loc)
    (hprov : ret_ptr.provenance = some (ret_id, ())) (hlay_opt : retTy.layout? T = some (.Sized ret_sz ret_al))
    (hret_deref : ∀ (tid' : ThreadId) (rv : Value (BasicProvenance Unit)) (rty : Ty),
      callee_fr.func.locals.get callee_fr.func.ret = some rty →
      iprop(Post rv ∗ D_ret ∗ val_valid T env rv rty) ⊢
        WPi (embedLangStep tid' (env.checkValueDerefLang rv rty).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => iprop(Post rv ∗ D_ret) }}) :
    stackSlotTok T ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
    vt_slots_res T env fr_call allEntries ∗
    frame_args_pts T env fr_call callee_fr.func.args arg_ptrs args ∗
    Post ret_val ∗ D_ret ∗
    live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy ∗
    place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
    ((∀ v', place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) v' retTy -∗
        live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) v' retTy) ∧
      (place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy -∗
        live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy)) ∗
    (∀ ret_val' caller_th',
      ⌜(Thread.mk (callers ++ [caller_fr]) .Enabled up).jumpToBlock nb = .ret caller_th'⌝ -∗
      iprop(Post ret_val' ∗ D_ret) -∗
      live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val' retTy -∗
      threadWP env TermPost tid caller_th') ⊢
      cfg_region_wp env TermPost tid exits
        (Thread.mk ((callers ++ [caller_fr]) ++ [{ fr_call with next_block := retBb, next_stmt := 0 }])
          .Enabled up) := by
  iintro ⟨HretTok, Hslots6, Hargs6, Hpost_m, HD_ret4, Hret_pts_live, Hdst4, Hdst_cl, Hcont4⟩
  icases stackSlotTok_live_place_pts_to_alloc_ptr env ret_ptr ret_id .Stack ret_sz ret_al
      ret_val retTy hprov hlay_opt $$ [HretTok Hret_pts_live] with ⟨#HretI', HretA', Hret_pts_after⟩
  · iframe HretTok Hret_pts_live
  let fr_ret : StackFrame (BasicMem T) := { fr_call with next_block := retBb, next_stmt := 0 }
  let blk_ret : BasicBlock := {
    statements := steps.map fun s => .StorageDead s.vtLoc, terminator := .Return, kind := .Regular }
  have hbb_ret : fr_ret.func.blocks.get fr_ret.next_block = some blk_ret := by
    change fr_call.func.blocks.get retBb = some blk_ret; rw [hfr_call_fn]; exact hblk_ret
  have hstmts_ret : blk_ret.statements = [] ++ allEntries.map (fun e => .StorageDead e.loc) := by
    dsimp only [blk_ret]; rw [List.nil_append]
    have h1 : steps.map (fun s => Statement.StorageDead s.vtLoc) =
        (steps.map (·.vtLoc)).map (fun l => Statement.StorageDead l) := by simp [List.map_map]
    have h2 : allEntries.map (fun e => Statement.StorageDead e.loc) =
        (allEntries.map (·.loc)).map (fun l => Statement.StorageDead l) := by simp [List.map_map]
    rw [h1, h2, hall_map]
  ihave Hslots7 := (vt_slots_res_with_frame (GF := GF) env fr_call fr_ret rfl rfl allEntries).mp $$ Hslots6
  iapply (cfg_region_wp_storageDead_locals env TermPost tid exits (callers ++ [caller_fr]) up
    blk_ret allEntries [] fr_ret baseLocals hbb_ret hstmts_ret rfl hfr_call_loc hall_nodup hdisj_all_base)
  isplitl [Hslots7]; · iexact Hslots7
  simp only [List.length_nil, Nat.zero_add]
  let fr_done : StackFrame (BasicMem T) :=
    StackFrame.mk fr_ret.func baseLocals fr_ret.stack_pop_action fr_ret.next_block
      (Int.ofNat allEntries.length) fr_ret.extra
  have hbb_done : fr_done.func.blocks.get fr_done.next_block = some blk_ret := hbb_ret
  have hlen_done : (fr_done.next_stmt == blk_ret.statements.len) = true := by
    have hlen_all : allEntries.length = steps.length := by simpa using congrArg List.length hall_map
    simp [fr_done, blk_ret, SpecList.len, hlen_all]
  icases (place_pts_val_valid_dtwp env _ (.own 1) ret_val retTy) $$ Hret_pts_after with ⟨#Hv_ret, Hret_pts_after⟩
  have hbase_ret_loc : baseLocals.get fr_done.func.ret = some ret_ptr := by
    have hget_fold : (allEntries.foldl (fun acc x => acc.insertOnly x.loc x.ptr) baseLocals).get callee_fr.func.ret =
        some ret_ptr := by have hg := hfr_call_ret_get; rw [hfr_call_loc, hfr_call_fn] at hg; exact hg
    have hfold_ret : ∀ (es : List VtSlotEntry) (m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))),
        (∀ e ∈ es, e.loc ≠ callee_fr.func.ret) →
        (es.foldl (fun acc x => acc.insertOnly x.loc x.ptr) m).get callee_fr.func.ret =
          m.get callee_fr.func.ret := by
      intro es; induction es with
      | nil => intro _ _; rfl
      | cons ehd etl ih_es =>
        intro m hne_es; simp only [List.foldl_cons]
        rw [ih_es _ (fun x hx => hne_es x (by simp [hx]))]
        exact specMap_get_insertOnly_ne_dtwp m (hne_es ehd (by simp)) ehd.ptr
    have hres := (hfold_ret allEntries baseLocals hdisj_all_ret).symm.trans hget_fold
    change baseLocals.get fr_call.func.ret = some ret_ptr; rw [hfr_call_fn]; exact hres
  have hth_done_eq : Thread.mk ((callers ++ [caller_fr]) ++
      [{ func := fr_ret.func, locals := baseLocals, stack_pop_action := fr_ret.stack_pop_action,
          next_block := fr_ret.next_block, next_stmt := Int.ofNat allEntries.length,
          extra := fr_ret.extra }]) .Enabled up =
      Thread.mk (callers ++ [caller_fr, fr_done]) .Enabled up := by simp [fr_done, List.append_assoc]
  rw [hth_done_eq]
  have hpop_done : fr_done.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr := by
    change fr_call.stack_pop_action = _; rw [hfr_call_pop, hpop]
  have hfunc_ret_done : fr_done.func.locals.get fr_done.func.ret = some retTy := by
    change fr_call.func.locals.get fr_call.func.ret = some retTy; rw [hfr_call_fn]; exact hfunc_ret
  have hperm_done : fr_done.locals.entries.Perm ((fr_done.func.ret, ret_ptr) :: List.zip fr_done.func.args arg_ptrs) := by
    change baseLocals.entries.Perm ((fr_call.func.ret, ret_ptr) :: List.zip fr_call.func.args arg_ptrs)
    rw [hfr_call_fn]; exact hperm
  have hlen_done_args : fr_done.func.args.length = arg_ptrs.length := by
    change fr_call.func.args.length = arg_ptrs.length; rw [hfr_call_fn]; exact hlen_fa_ap
  iapply (cfg_region_wp_return_frame_args hwide env TermPost tid exits caller_fr fr_done callers up
    blk_ret nb ub caller_ret_ptr ret_ptr arg_ptrs args retTy ret_val
    iprop(Post ret_val ∗ D_ret ∗ val_valid T env ret_val retTy)
    hbb_done hlen_done rfl hpop_done hfunc_ret_done hbase_ret_loc hperm_done hlen_done_args hlen_ap hwf_ret)
  · iintro ⟨Hpost_p, HD_ret_p, #Hv_p⟩
    have hfr_done_fn : fr_done.func = callee_fr.func := hfr_call_fn
    ihave Hw_ret := hret_deref tid ret_val retTy (by rw [← hfr_done_fn]; exact hfunc_ret_done) $$ [Hpost_p HD_ret_p]
    · iframe Hpost_p HD_ret_p Hv_p
    iapply wpi_wand $$ Hw_ret; iintro %_ ⟨Hpost_p', HD_ret_p'⟩; iframe Hpost_p' HD_ret_p' Hv_p
  · iframe Hpost_m HD_ret4 Hv_ret
    isplitl [HretA']
    · iexists ret_id, ret_sz, ret_al; isplitr; · ipureintro; exact ⟨hprov, hlay_opt⟩
      iframe HretI' HretA'
    isplitl [Hret_pts_after]; · iexact Hret_pts_after
    isplitl [Hargs6]
    · let midFr : StackFrame (BasicMem T) := { callee_fr with locals := fr_call.locals }
      have h_1 := (listSep_frame_arg_pts_with_frame (GF := GF) env fr_call midFr rfl hfr_call_fn
        (callee_fr.func.args.zip (arg_ptrs.zip args))).mp
      let baseFr : StackFrame (BasicMem T) := { callee_fr with locals := baseLocals }
      have h_mid : midFr = { baseFr with locals := allEntries.foldl (fun acc e => acc.insertOnly e.loc e.ptr) baseLocals } := by
        dsimp only [midFr, baseFr]; congr 1
      have h_2 := (frame_args_pts_insertOnly_foldl (GF := GF) env
        baseFr allEntries callee_fr.func.args arg_ptrs args hlen_fa_ap hlen_ap hdisj_all_args).mp
      have h_3 : listSep (frame_arg_pts T env baseFr) (callee_fr.func.args.zip (arg_ptrs.zip args)) ⊢@{IProp GF}
          listSep (frame_arg_pts T env fr_done) (fr_done.func.args.zip (arg_ptrs.zip args)) := by
        have h_3' := (listSep_frame_arg_pts_with_frame (GF := GF) env baseFr fr_done rfl hfr_call_fn.symm
          (callee_fr.func.args.zip (arg_ptrs.zip args))).mp
        have h_frd_args : fr_done.func.args = callee_fr.func.args := by
          change fr_call.func.args = _; rw [hfr_call_fn]
        rw [h_frd_args]; exact h_3'
      unfold frame_args_pts at h_2 ⊢; rw [h_mid] at h_1
      ihave Hargs6' := h_1 $$ Hargs6; ihave Hargs6'' := h_2 $$ Hargs6'
      iapply h_3; iexact Hargs6''
    isplitl [Hdst4]; · iexact Hdst4
    iintro ⟨Hpost_pair, HD_ret_pair, _⟩ Hcaller_ret_pts
    iapply threadWP_to_cfg_region_wp
    ihave Hw := BI.and_elim_l $$ Hdst_cl
    ihave Hlive_pts := Hw $$ %ret_val Hcaller_ret_pts
    iapply Hcont4 $$ [] [Hpost_pair HD_ret_pair] Hlive_pts
    · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
    · iframe Hpost_pair HD_ret_pair

/-- Full `live_fn_spec` for a supertrait-chain dynamic-dispatch trampoline (`steps = step0 :: restSteps`),
    taking `▷ live_fn_spec` for `methodFn` and `□ (∀ s, ⌜s ∈ step0 :: restSteps⌝ -∗ ▷ live_fn_spec ...)`
    for getters via `cfg_region_wp_dynTrampoline_chain_{step,loop}_live`. -/
theorem live_fn_spec_dynTrampoline_chain {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func methodFn : Function) (callBb retBb : BbName) (method : TraitMethodName)
    (leafPtrVal upcastRecvExpr : ValueExpr) (recvLoc : LocalName) (restLocs : List LocalName)
    (vtTrait : TraitName) (vtPtr : ThinPointer (BasicProvenance Unit)) (vt : VTable)
    (step0 : ChainStepData) (restSteps : List ChainStepData)
    (upTrait : TraitName) (upVtPtr : ThinPointer (BasicProvenance Unit)) (upVt : VTable)
    (finalVtLoc : LocalName) (methodFnName : FnName) (methodFnPtr : ThinPointer (BasicProvenance Unit))
    (upRecvTy : Ty)
    (LeafPred : SpecList (Value (BasicProvenance Unit) × Ty) → Prop)
    (UpcastRecv : SpecList (Value (BasicProvenance Unit) × Ty) → Value (BasicProvenance Unit) × Ty → Prop)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF)
    (D_arg : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) (D_ret : IProp GF)
    (hargs_split : func.args = recvLoc :: restLocs)
    (hvt : (env.vtableFromPtr vtPtr).run = .ret (.ok vt))
    (hstep0 : ChainStepFrom T env func vt step0)
    (htail : ChainTailFrom T env func step0.nextTraitName step0.nextVtPtr step0.nextVt
      step0.vtLoc step0.nextBb restSteps upTrait upVtPtr upVt finalVtLoc callBb)
    (hnodup_vt : List.Nodup ((step0 :: restSteps).map (·.vtLoc)))
    (hdisj_vt : ∀ s ∈ step0 :: restSteps, s.vtLoc ∉ func.args ∧ s.vtLoc ≠ func.ret)
    (hup_vt : (env.vtableFromPtr upVtPtr).run = .ret (.ok upVt))
    (hup_wf : (Ty.Ptr (.VTablePtr upTrait)).Wf T env.prog)
    (hmeth : upVt.methods.get method = some methodFnName)
    (hfn_ptr : env.fn_ptrs.get methodFnName = some methodFnPtr)
    (hinb_fn : SpecInt.inBounds methodFnPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hne0_fn : methodFnPtr.addr ≠ 0)
    (hfn_from : (env.fnFromPtr (.Ptr (methodFnPtr.widen none))).run = .ret (.ok methodFn))
    (hconv : func.calling_convention = methodFn.calling_convention)
    (hwf_fn : methodFn.Wf T env.prog) (hvsz : methodFn.localsValidSize T = true)
    (hret_ty : ∃ retTy, func.locals.get func.ret = some retTy ∧ retTy.Wf T env.prog ∧
      methodFn.locals.get methodFn.ret = some retTy ∧ checkAbiCompatibility retTy retTy = .ret true)
    (hargs_wf : ∀ loc ∈ func.args, ∃ ty, func.locals.get loc = some ty ∧ ty.Wf T env.prog)
    (hup_recv_wf : upRecvTy.Wf T env.prog)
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
    (hleaf : ∀ (tid : ThreadId) (self : Thread (BasicMem T)) (fr : StackFrame (BasicMem T))
        (argPtrs : SpecList (ThinPointer (BasicProvenance Unit)))
        (args : SpecList (Value (BasicProvenance Unit) × Ty)),
      self.curFrame = .ret fr → fr.func = func →
      args.length = func.args.length → argPtrs.length = func.args.length →
      (∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2) → LeafPred args →
      frame_args_pts T env fr func.args argPtrs args ∗ D_arg args ∗
        args_deref_ok env TermPost (D_arg args) args ⊢
        WPi (embedLangStep tid (self.evalValueLang env leafPtrVal).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ res, ∃ ptr ptr_ty,
            ⌜res = ((.Ptr ptr, .Ptr ptr_ty), self) ∧ ptr_ty.metaKind = .VTablePointer vtTrait ∧
              ptr.metadata = some (.VTablePointer vtPtr) ∧
              SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
              vt.trait_name = vtTrait⌝ ∗
            frame_args_pts T env fr func.args argPtrs args ∗ D_arg args }})
    (hupcast : ∀ (tid : ThreadId) (self : Thread (BasicMem T)) (fr : StackFrame (BasicMem T))
        (argPtrs : SpecList (ThinPointer (BasicProvenance Unit)))
        (args : SpecList (Value (BasicProvenance Unit) × Ty))
        (vtSlots : List VtSlotEntry) (finalSlot : VtSlotEntry),
      self.curFrame = .ret fr → fr.func = func →
      args.length = func.args.length → argPtrs.length = func.args.length →
      (∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2) → LeafPred args →
      finalSlot ∈ vtSlots → finalSlot.loc = finalVtLoc →
      finalSlot.traitName = upTrait → finalSlot.vtPtr = upVtPtr →
      frame_args_pts T env fr func.args argPtrs args ∗ vt_slots_res T env fr vtSlots ∗
        D_arg args ∗ args_deref_ok env TermPost (D_arg args) args ⊢
        WPi (embedLangStep tid (self.evalValueLang env upcastRecvExpr).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ res, ∃ recvVal recvTy,
            ⌜res = ((recvVal, recvTy), self) ∧ recvTy = upRecvTy ∧ UpcastRecv args (recvVal, recvTy)⌝ ∗
            val_valid T env recvVal recvTy ∗ frame_args_pts T env fr func.args argPtrs args ∗
            vt_slots_res T env fr vtSlots ∗ D_arg args }})
    (hret_deref : ∀ (tid : ThreadId) (retVal : Value (BasicProvenance Unit)) (retTy : Ty),
      func.locals.get func.ret = some retTy →
      iprop(Post retVal ∗ D_ret ∗ val_valid T env retVal retTy) ⊢
        WPi (embedLangStep tid (env.checkValueDerefLang retVal retTy).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => iprop(Post retVal ∗ D_ret) }}) :
    iprop(▷ live_fn_spec env TermPost methodFn Pre Post ∗
      □ (∀ s, ⌜s ∈ step0 :: restSteps⌝ -∗
        ▷ live_fn_spec env TermPost s.getterFn
          (fun _ => emp) (fun rv => iprop(⌜rv = .Ptr (s.nextVtPtr.widen none)⌝)))) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜LeafPred args⌝ ∗
          ⌜∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2⌝ ∗
          D_arg args ∗
          (∀ rv rt, ⌜UpcastRecv args (rv, rt)⌝ -∗ D_arg args -∗ Pre ((rv, rt) :: args.drop 1)) ∗
          args_deref_ok env TermPost (D_arg args) args ∗ D_ret))
        (fun ret_val => iprop(Post ret_val ∗ D_ret)) := by
  iintro ⟨#Hmethod_spec, #Hgetters⟩
  iunfold live_fn_spec; imodintro; iunfold live_fn_wp
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
  iintro %⟨hst, hret_get, hfn, hpop, hnb, hns, hex, hperm, hlen_args, hlen_ap, _⟩
  iintro ⟨%hleaf_pred, %hargs_dyn, HD_arg, Hpre_up, #Hvd, HD_ret⟩ Hret Hargs Hcaller_ret Hcont
  subst hst; rcases hfn with rfl
  rcases hret_ty with ⟨retTy, hfunc_ret, hwf_ret, hm_ret, hret_compat⟩
  have hret_eq : callee_ret_ty = retTy := Option.some.inj (hret_get.symm.trans hfunc_ret)
  subst callee_ret_ty
  have hcty := trampoline_args_cty_ldtwp env.prog callee_fr.func.args callee_fr.func.locals args
    hargs_wf hlen_args hargs_dyn
  icases (live_frame_ret_pts_iff env callee_fr ret_ptr retTy).mp $$ Hret with Hret
  icases (live_frame_args_pts_iff env callee_fr callee_fr.func.args arg_ptrs args).mp $$ Hargs with Hargs
  icases live_place_pts_uninit_acc_write env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy $$
    Hcaller_ret with ⟨Hdst_un, Hdst_close⟩
  let baseLocals := callee_fr.locals
  have hdisj_base_all : ∀ s ∈ step0 :: restSteps, ∀ p ∈ baseLocals.entries, p.1 ≠ s.vtLoc := by
    intro s hs p hp
    rcases (List.mem_cons.mp (hperm.subset hp)) with rfl | hp'
    · exact (hdisj_vt s hs).2.symm
    · have hm := List.of_mem_zip hp'; intro heq; exact (hdisj_vt s hs).1 (heq ▸ hm.1)
  have hap_cons : ∃ rp restPtrs, arg_ptrs = rp :: restPtrs := by
    have hlen_ap' : arg_ptrs.length = callee_fr.func.args.length := hlen_ap.trans hlen_args.symm
    rw [hargs_split] at hlen_ap'
    cases arg_ptrs with | nil => simp at hlen_ap' | cons rp rps => exact ⟨rp, rps, rfl⟩
  have hargs_cons : ∃ ra restArgs, args = ra :: restArgs := by
    rw [hargs_split] at hlen_args
    cases args with | nil => simp at hlen_args | cons ra ras => exact ⟨ra, ras, rfl⟩
  rcases hap_cons with ⟨rp, restPtrs, hap_eq⟩
  rcases hargs_cons with ⟨ra, restArgs, hargs_eq⟩
  have hlen_fa_ap : callee_fr.func.args.length = arg_ptrs.length := hlen_args.trans hlen_ap.symm
  let exits : BbName → Thread (BasicMem T) → IProp GF := fun _ _ => iprop(False)
  iapply (cfg_region_wp_adequacy env TermPost tid exits)
  isplitl [Hpre_up HD_arg HD_ret Hret Hargs Hdst_un Hdst_close Hcont]
  · let blk0 : BasicBlock := {
      statements := (callee_fr.func.args.map fun l => .Validate (.Local l) true) ++ [.StorageLive step0.vtLoc]
      terminator := .Call (.UnOp (.VTableMethodLookup step0.stepSlot) (.UnOp .GetMetadata leafPtrVal))
        .Rust [] (.Local step0.vtLoc) (some step0.nextBb) none
      kind := .Regular }
    have hbb0 : callee_fr.func.blocks.get callee_fr.next_block = some blk0 := by rw [hnb]; exact hblk0
    have hstack_eq : callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] := by
      simp [List.append_assoc]
    rw [hstack_eq]
    iapply (cfg_region_wp_validate_args env TermPost tid exits (callers ++ [caller_fr]) up blk0
      [.StorageLive step0.vtLoc] (D_arg args) hwide callee_fr.func.args arg_ptrs args callee_fr
      hbb0 rfl hns hlen_fa_ap hlen_ap hcty)
    isplitl [Hargs]; · iexact Hargs
    isplitr; · iexact Hvd
    isplitl [HD_arg]; · iexact HD_arg
    iintro ⟨HD_arg', Hargs'⟩
    let callee_fr1 : StackFrame (BasicMem T) :=
      { callee_fr with next_stmt := Int.ofNat callee_fr.func.args.length }
    let R_tail : IProp GF := iprop(
      ▷ live_fn_spec env TermPost methodFn Pre Post ∗
      (∀ rv rt, ⌜UpcastRecv args (rv, rt)⌝ -∗ D_arg args -∗ Pre ((rv, rt) :: args.drop 1)) ∗
      D_ret ∗
      place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
      ((∀ v', place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) v' retTy -∗
          live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) v' retTy) ∧
        (place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy -∗
          live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy)) ∗
      (∀ ret_val caller_th',
        ⌜(Thread.mk (callers ++ [caller_fr]) .Enabled up).jumpToBlock nb = .ret caller_th'⌝ -∗
        iprop(Post ret_val ∗ D_ret) -∗
        live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗
        threadWP env TermPost tid caller_th'))
    have hbb1 : callee_fr1.func.blocks.get callee_fr1.next_block = some blk0 := hbb0
    have hstmts1 : blk0.statements =
        (callee_fr.func.args.map fun l => Statement.Validate (.Local l) true) ++ [.StorageLive step0.vtLoc] := rfl
    have hns1 : callee_fr1.next_stmt =
        Int.ofNat (callee_fr.func.args.map fun l => Statement.Validate (.Local l) true).length := by
      simp [callee_fr1]
    have hloc1 : callee_fr1.locals = ([] : List VtSlotEntry).foldl (fun acc e => acc.insertOnly e.loc e.ptr) baseLocals := rfl
    iapply (cfg_region_wp_dynTrampoline_chain_step_live hwide env TermPost tid exits (callers ++ [caller_fr])
      callee_fr1 up baseLocals [] blk0 (callee_fr.func.args.map fun l => Statement.Validate (.Local l) true)
      (.UnOp .GetMetadata leafPtrVal) vtTrait vtPtr vt step0 ret_ptr retTy arg_ptrs args D_arg R_tail
      hstep0 hbb1 hstmts1 hns1 rfl hloc1
      (hdisj_base_all step0 (by simp)) (by simp)
      (hdisj_vt step0 (by simp)).1 (hdisj_vt step0 (by simp)).2 hlen_fa_ap hlen_ap hvt ?_)
    · intro self fr_m hcur_m hfn_m
      iintro ⟨_, Hargs_m, HD_arg_m, #Hvd_m⟩
      let Φ_meta : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF := fun res =>
        iprop(⌜res = ((.Ptr (vtPtr.widen none), .Ptr (.VTablePtr vtTrait)), self)⌝ ∗
          val_valid T env (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr vtTrait)) ∗
          vt_slots_res T env fr_m [] ∗ frame_args_pts T env fr_m callee_fr.func.args arg_ptrs args ∗
          D_arg args)
      have hmeta := iwp_evalValue_getMetadata_vtable (threadWP env TermPost) NoErrPost tid
        (Ms := ⊤) self env leafPtrVal Φ_meta
        iprop(frame_args_pts T env fr_m callee_fr.func.args arg_ptrs args ∗
          D_arg args ∗ args_deref_ok env TermPost (D_arg args) args) (by
          iintro ⟨Hargs_m', HD_arg_m', #Hvd_m'⟩
          ihave Hlf := hleaf tid self fr_m arg_ptrs args hcur_m hfn_m hlen_args.symm hlen_fa_ap.symm
            hargs_dyn hleaf_pred $$ [Hargs_m' HD_arg_m']
          · rw [← hfn_m]; iframe Hargs_m' HD_arg_m' Hvd_m'
          iapply (wpi_wand (Ms := ⊤) (Me := ⊤)) $$ Hlf
          iintro %res_lf ⟨%lptr, %lptr_ty, %⟨hlres, hlmk, hlmeta, hvinb, hltrait⟩, Hargs_o, HD_arg_o⟩
          subst hlres
          iexists lptr, lptr_ty, vtTrait, vtPtr, vt
          isplitr; · ipureintro; exact ⟨rfl, rfl, hlmk, hlmeta, hvinb, hvt, hltrait⟩
          iintro #Hv_vt; dsimp only [Φ_meta]
          isplitr; · ipureintro; exact rfl
          isplitr; · iexact Hv_vt
          isplitr; · unfold vt_slots_res; simp only [listSep]; itrivial
          iframe Hargs_o HD_arg_o)
      ihave Hmeta := hmeta $$ [Hargs_m HD_arg_m]
      · iframe Hargs_m HD_arg_m Hvd_m
      iexact Hmeta
    · isplitr; · iapply Hgetters; ipureintro; simp
      isplitl [Hret]
      · iapply (frame_ret_pts_with_frame (GF := GF) env callee_fr callee_fr1 rfl rfl ret_ptr retTy).mp
        iexact Hret
      isplitl [Hargs']
      · unfold frame_args_pts
        iapply (listSep_frame_arg_pts_with_frame env callee_fr callee_fr1 rfl rfl _).mp; iexact Hargs'
      isplitl [HD_arg']; · iexact HD_arg'
      isplitr; · iexact Hvd
      isplitr; · unfold vt_slots_res; simp only [listSep]; itrivial
      isplitl [Hpre_up HD_ret Hdst_un Hdst_close Hcont]
      · isplitr; · iexact Hmethod_spec
        iframe Hpre_up HD_ret Hdst_un Hdst_close Hcont
      iintro %e0 %⟨he0_loc, he0_tr, he0_vp⟩ Hret0 Hargs0 HD_arg0 Hslots0
        ⟨#Hms0, Hpre_up0, HD_ret0, Hdst0, Hdst_cl0, Hcont0⟩
      let fr_s0 := chainNextFrame callee_fr1 baseLocals ([] ++ [e0]) step0.nextBb
      have hnodup_s0 : List.Nodup (([]: List VtSlotEntry).map (·.loc) ++ [e0.loc] ++ restSteps.map (·.vtLoc)) := by
        rw [he0_loc]; simpa using hnodup_vt
      iapply (cfg_region_wp_dynTrampoline_chain_loop_live hwide env TermPost tid exits (callers ++ [caller_fr])
        callee_fr.func up baseLocals ret_ptr retTy arg_ptrs args D_arg R_tail hlen_fa_ap hlen_ap
        restSteps step0.nextTraitName step0.nextVtPtr step0.nextVt step0.vtLoc step0.nextBb
        upTrait upVtPtr upVt finalVtLoc callBb [] e0 fr_s0
        htail rfl rfl rfl rfl he0_loc he0_tr he0_vp hstep0.nextVt_from hstep0.vtLoc_wf
        hnodup_s0 (fun s hs => hdisj_base_all s (by simp [hs]))
        (by intro e he; simp at he; subst he; rw [he0_loc]; exact hdisj_vt step0 (by simp))
        (fun s hs => hdisj_vt s (by simp [hs])))
      isplitr
      · imodintro; iintro %s %hs; iapply Hgetters; ipureintro; simp [hs]
      isplitl [Hret0]; · iexact Hret0
      isplitl [Hargs0]; · iexact Hargs0
      isplitl [HD_arg0]; · iexact HD_arg0
      isplitr; · iexact Hvd
      isplitl [Hslots0]; · iexact Hslots0
      isplitl [Hpre_up0 HD_ret0 Hdst0 Hdst_cl0 Hcont0]
      · isplitr; · iexact Hms0
        iframe Hpre_up0 HD_ret0 Hdst0 Hdst_cl0 Hcont0
      iintro %tailEntries %finalE %⟨hlen_t, hmap_t, hf_loc, hf_tr, hf_vp, hf_mem⟩
        Hret_f Hargs_f HD_arg_f Hslots_f ⟨#Hms_f, Hpre_up_f, HD_ret_f, Hdst_f, Hdst_cl_f, Hcont_f⟩
      let allEntries := [] ++ [e0] ++ tailEntries
      let fr_call := chainNextFrame fr_s0 baseLocals allEntries callBb
      have hall_map : allEntries.map (·.loc) = (step0 :: restSteps).map (·.vtLoc) := by
        simp [allEntries, he0_loc, hmap_t]
      have hall_nodup : List.Nodup (allEntries.map (·.loc)) := by rw [hall_map]; exact hnodup_vt
      have hdisj_all_args : ∀ e ∈ allEntries, e.loc ∉ callee_fr.func.args := by
        intro e he
        rcases List.mem_map.mp (hall_map ▸ List.mem_map_of_mem he) with ⟨s, hs, hloc_s⟩
        rw [← hloc_s]; exact (hdisj_vt s hs).1
      have hdisj_all_ret : ∀ e ∈ allEntries, e.loc ≠ callee_fr.func.ret := by
        intro e he
        rcases List.mem_map.mp (hall_map ▸ List.mem_map_of_mem he) with ⟨s, hs, hloc_s⟩
        rw [← hloc_s]; exact (hdisj_vt s hs).2
      have hdisj_all_base : ∀ e ∈ allEntries, ∀ p ∈ baseLocals.entries, p.1 ≠ e.loc := by
        intro e he
        rcases List.mem_map.mp (hall_map ▸ List.mem_map_of_mem he) with ⟨s, hs, hloc_s⟩
        rw [← hloc_s]; exact hdisj_base_all s hs
      let blk_call : BasicBlock := {
        statements := []
        terminator := .Call (.UnOp (.VTableMethodLookup method) (.Load (.Local finalVtLoc)))
          callee_fr.func.calling_convention
          (.ByValue upcastRecvExpr :: (restLocs.map fun l => .ByValue (.Load (.Local l))))
          (.Local callee_fr.func.ret) (some retBb) none
        kind := .Regular }
      have hbb_call : fr_call.func.blocks.get fr_call.next_block = some blk_call := hblk_call
      let th_call := Thread.mk ((callers ++ [caller_fr]) ++ [fr_call]) .Enabled up
      have hcur_call : th_call.curFrame = ITree.ret fr_call := Thread.curFrame_append_singleton _ _ _ _
      icases (live_frame_ret_pts_iff env fr_call ret_ptr retTy).mpr $$ Hret_f with Hret_live_f
      iunfold live_frame_ret_pts at Hret_live_f
      icases Hret_live_f with ⟨%ret_id, %ret_sz, %ret_al, %⟨hfr_call_loc, hprov, _, _, hlay_opt, _⟩,
        HretTok, HretUninit⟩
      let P_call : IProp GF := iprop(
        live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
        stackSlotTok T ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
        frame_args_pts T env fr_call callee_fr.func.args arg_ptrs args ∗
        vt_slots_res T env fr_call allEntries ∗
        D_arg args ∗ args_deref_ok env TermPost (D_arg args) args ∗
        live_fn_spec env TermPost methodFn Pre Post ∗
        (∀ rv rt, ⌜UpcastRecv args (rv, rt)⌝ -∗ D_arg args -∗ Pre ((rv, rt) :: args.drop 1)) ∗
        D_ret ∗
        place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
        ((∀ v', place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) v' retTy -∗
            live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) v' retTy) ∧
          (place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy -∗
            live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy)) ∗
        (∀ ret_val caller_th',
          ⌜(Thread.mk (callers ++ [caller_fr]) .Enabled up).jumpToBlock nb = .ret caller_th'⌝ -∗
          iprop(Post ret_val ∗ D_ret) -∗
          live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗
          threadWP env TermPost tid caller_th'))
      iapply (cfg_region_wp_call_live hwide env TermPost tid exits (callers ++ [caller_fr]) fr_call up blk_call
        (.UnOp (.VTableMethodLookup method) (.Load (.Local finalVtLoc))) callee_fr.func.calling_convention
        (.ByValue upcastRecvExpr :: (restLocs.map fun l => .ByValue (.Load (.Local l))))
        (.Local callee_fr.func.ret) retBb none methodFn Pre Post P_call hbb_call rfl rfl)
      · iintro ⟨HretU, HretTok', Hargs3, Hslots3, HD_arg3, #Hvd3, #Hms3, Hpre3, HD_ret3, Hdst3, Hdst_cl3, Hcont3⟩
        iapply (wpi_apply_frame (Ms := ⊤) (Me := ⊤) P_call
          (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
            th_call env callee_fr.func.ret fr_call retTy ret_ptr hcur_call hfunc_ret hfr_call_loc))
        · intro res1
          iintro ⟨%hres1, HretU', HretTok'', Hargs4, Hslots4, HD_arg4, #Hvd4, #Hms4,
            Hpre4, HD_ret4, Hdst4, Hdst_cl4, Hcont4⟩
          rcases res1 with ⟨⟨rp1, rty1⟩, th1'⟩
          rcases Prod.mk.inj hres1 with ⟨hpt1, rfl⟩; rcases Prod.mk.inj hpt1 with ⟨hrp1, hrty1⟩
          subst rp1 rty1
          isplitl [HretU']; · iexact HretU'
          iintro HretU''
          let P_vt : IProp GF := vt_slots_res T env fr_call allEntries
          let Φ_lookup : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF := fun x =>
            iprop(⌜x = ((.Ptr (methodFnPtr.widen none), .Ptr .FnPtr), th_call)⌝ ∗
              vt_slots_res T env fr_call allEntries)
          have hlookup : P_vt ⊢ WPi embedLangStep tid
              (th_call.evalValueLang env (.UnOp (.VTableMethodLookup method) (.Load (.Local finalVtLoc)))).run @>
              langH T (threadWP env TermPost) NoErrPost; ⊤ {{ Φ_lookup }} := by
            refine iwp_evalValue_vtableMethodLookup_of_vtableFromPtr (threadWP env TermPost) NoErrPost tid
              th_call env method (.Load (.Local finalVtLoc)) Φ_lookup P_vt ?_
            iintro Hsl_p
            ihave Hld := vt_slots_res_load_mem TermPost tid th_call env fr_call finalVtLoc upTrait upVtPtr
              hcur_call hup_wf allEntries emp finalE hf_mem hf_loc hf_tr hf_vp $$ [Hsl_p]
            · isplitl [Hsl_p]; · iexact Hsl_p
              itrivial
            iapply wpi_wand $$ Hld; iintro %res_ld ⟨%hld, _, Hsl_p', _⟩; subst hld
            iexists (upVtPtr.widen none), (.VTablePtr upTrait), upVt, methodFnName, methodFnPtr
            isplitr; · ipureintro; exact ⟨rfl, rfl, hup_vt, hmeth, hfn_ptr, hinb_fn, hne0_fn⟩
            iintro _; isplitr; · ipureintro; exact rfl
            iexact Hsl_p'
          ihave Hlookup := hlookup $$ Hslots4
          iapply wpi_wand $$ Hlookup; iintro %res_fn ⟨%hres_fn, Hslots5⟩; subst hres_fn
          isplitr; · ipureintro; exact hfn_from
          dsimp only [evalArgsWP, Thread.evalArgumentLang]
          ihave Hup := hupcast tid th_call fr_call arg_ptrs args allEntries finalE
            hcur_call rfl hlen_args.symm hlen_fa_ap.symm hargs_dyn hleaf_pred hf_mem hf_loc hf_tr hf_vp
            $$ [Hargs4 Hslots5 HD_arg4]
          · iframe Hargs4 Hslots5 HD_arg4 Hvd4
          iapply (wpi_wand (Ms := ⊤) (Me := ⊤)) $$ Hup
          iintro %res_up ⟨%recvVal, %recvTy, %⟨hup_res, hrecv_ty_eq, hup_ok⟩, #Hv_recv, Hargs5, Hslots6, HD_arg5⟩
          subst hup_res
          have hargs_split_ent : frame_args_pts T env fr_call callee_fr.func.args arg_ptrs args ⊢@{IProp GF}
              frame_arg_pts T env fr_call (recvLoc, (rp, ra)) ∗
              frame_args_pts T env fr_call restLocs restPtrs restArgs := by
            unfold frame_args_pts; rw [hargs_split, hap_eq, hargs_eq]
            simp only [List.zip_cons_cons, listSep]; exact .rfl
          icases hargs_split_ent $$ Hargs5 with ⟨Harg_hd, Harg_tl⟩
          have hvd_split_ent : args_deref_ok env TermPost (D_arg args) args ⊢@{IProp GF}
              val_deref_ok env TermPost (D_arg args) ra.1 ra.2 ∗
              args_deref_ok env TermPost (D_arg args) restArgs := by
            unfold args_deref_ok; rw [hargs_eq]; simp only [listSep]; exact .rfl
          icases hvd_split_ent $$ Hvd4 with ⟨#Hvd_hd, #Hvd_tl⟩
          have hlen_rest1 : restLocs.length = restPtrs.length := by
            rw [hargs_split, hap_eq] at hlen_fa_ap; simpa using hlen_fa_ap
          have hlen_rest2 : restPtrs.length = restArgs.length := by
            rw [hap_eq, hargs_eq] at hlen_ap; simpa using hlen_ap
          have hcty_rest : ∀ (loc : LocalName) (v : Value (BasicProvenance Unit)) (ty : Ty),
              (loc, (v, ty)) ∈ restLocs.zip restArgs →
              fr_call.func.locals.get loc = some ty ∧ ty.Wf T env.prog := by
            intro loc v ty hmem; apply hcty loc v ty
            rw [hargs_split, hargs_eq, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hmem
          iapply (evalArgsWP_load_locals env TermPost tid th_call fr_call (D_arg args) hcur_call
            restLocs restPtrs restArgs hlen_rest1 hlen_rest2 hcty_rest)
          isplitl [Harg_tl]; · iexact Harg_tl
          isplitr; · iexact Hvd_tl
          isplitl [HD_arg5]; · iexact HD_arg5
          iintro ⟨Harg_tl', HD_arg6⟩
          ihave ⟨Hvals_tl, Harg_tl''⟩ :=
            (frame_args_pts_val_valid_dtwp env fr_call restLocs restPtrs restArgs hlen_rest1
              (hlen_rest1.trans hlen_rest2)) $$ Harg_tl'
          have hargs_recombine : frame_arg_pts T env fr_call (recvLoc, (rp, ra)) ∗
              frame_args_pts T env fr_call restLocs restPtrs restArgs ⊢@{IProp GF}
              frame_args_pts T env fr_call callee_fr.func.args arg_ptrs args := by
            unfold frame_args_pts; rw [hargs_split, hap_eq, hargs_eq]
            simp only [List.zip_cons_cons, listSep]; exact .rfl
          ihave Hargs6 := hargs_recombine $$ [Harg_hd Harg_tl'']
          · iframe Harg_hd Harg_tl''
          rcases hrecv_compat with ⟨mRecvLoc, mRestLocs, mRecvTy, hmargs_eq, hmrest_len, hmrecv_get, hmrecv_compat⟩
          have hdrop_m : methodFn.args.drop 1 = mRestLocs := by rw [hmargs_eq]; rfl
          have htail_compat' : ∀ p ∈ restLocs.zip mRestLocs,
              ∃ fty mty, callee_fr.func.locals.get p.1 = some fty ∧ methodFn.locals.get p.2 = some mty ∧
                checkAbiCompatibility fty mty = .ret true := by simpa [hdrop_m] using htail_compat
          have hrest_wf : ∀ loc ∈ restLocs,
              ∃ ty, callee_fr.func.locals.get loc = some ty ∧ ty.Wf T env.prog :=
            fun loc hloc => hargs_wf loc (by rw [hargs_split]; simp [hloc])
          have hrest_len : restLocs.length = restArgs.length := hlen_rest1.trans hlen_rest2
          have hrest_dyn : ∀ p ∈ restLocs.zip restArgs, callee_fr.func.locals.get p.1 = some p.2.2 :=
            fun p hp => hargs_dyn p (by rw [hargs_split, hargs_eq, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp)
          obtain ⟨hm_rest_len, hm_rest_compat⟩ := trampoline_args_compat_ldtwp env.prog
            restLocs mRestLocs callee_fr.func.locals methodFn.locals restArgs
            hrest_wf hmrest_len htail_compat' hrest_len hrest_dyn
          have hm_args_len : methodFn.args.length = ((recvVal, recvTy) :: restArgs).length := by
            rw [hmargs_eq]; simp [hm_rest_len]
          have hm_args_compat : ∀ (loc : LocalName) (cval : Value (BasicProvenance Unit)) (cty : Ty),
              (loc, (cval, cty)) ∈ methodFn.args.zip ((recvVal, recvTy) :: restArgs) →
              ∃ aty, methodFn.locals.get loc = some aty ∧
                checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T env.prog := by
            rw [hmargs_eq, List.zip_cons_cons]; intro loc cval cty hmem
            rcases List.mem_cons.mp hmem with hhead | htail
            · cases hhead; subst hrecv_ty_eq; exact ⟨mRecvTy, hmrecv_get, hmrecv_compat, hup_recv_wf⟩
            · exact hm_rest_compat loc cval cty htail
          have hdrop_eq : args.drop 1 = restArgs := by rw [hargs_eq]; rfl
          iexists retTy, ret_ptr, (callers ++ [caller_fr]), fr_call, up
          isplitr
          · ipureintro; exact ⟨hwf_fn, hvsz, hconv, hm_ret, hret_compat, hm_args_len, hm_args_compat, rfl, rfl⟩
          isplitl [Hvals_tl]
          · simp only [listSep]; isplitr; · iexact Hv_recv
            iexact Hvals_tl
          isplitr; · iexact Hms4
          isplitl [Hpre4 HD_arg6]
          · rw [← hdrop_eq]; ihave Hpm := Hpre4 $$ %recvVal %recvTy [] HD_arg6
            · ipureintro; exact hup_ok
            · iexact Hpm
          isplitl [HretU'']; · iexact HretU''
          iintro %ret_val %th_after %hjump Hpost_m Hret_pts_live
          have hjump_eq := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr_call .Enabled up retBb
          have hth_after : th_after = Thread.mk ((callers ++ [caller_fr]) ++
              [{ fr_call with next_block := retBb, next_stmt := 0 }]) .Enabled up :=
            Specr.ITree.ret.inj (hjump.symm.trans hjump_eq)
          subst th_after
          iapply (live_fn_spec_dynTrampoline_chain_ret hwide env TermPost tid exits callers caller_fr callee_fr fr_call
            up baseLocals allEntries (step0 :: restSteps) retBb nb ub caller_ret_ptr ret_ptr arg_ptrs args
            retTy ret_val ret_id ret_sz ret_al Post D_ret
            hblk_ret rfl rfl hpop hfunc_ret hwf_ret hperm hlen_fa_ap hlen_ap rfl hfr_call_loc
            hall_map hall_nodup hdisj_all_args hdisj_all_ret hdisj_all_base hprov hlay_opt hret_deref)
          iframe HretTok'' Hslots6 Hargs6 Hpost_m HD_ret4 Hret_pts_live Hdst4 Hdst_cl4 Hcont4
        · isplitr; · itrivial
          isplitl [HretU]; · iexact HretU
          isplitl [HretTok']; · iexact HretTok'
          isplitl [Hargs3]; · iexact Hargs3
          isplitl [Hslots3]; · iexact Hslots3
          isplitl [HD_arg3]; · iexact HD_arg3
          isplitr; · iexact Hvd3
          isplitr; · iexact Hms3
          iframe Hpre3 HD_ret3 Hdst3 Hdst_cl3 Hcont3
      · imodintro
        isplitl [HretUninit]; · iexact HretUninit
        isplitl [HretTok]; · iexact HretTok
        isplitl [Hargs_f]; · iexact Hargs_f
        isplitl [Hslots_f]; · iexact Hslots_f
        isplitl [HD_arg_f]; · iexact HD_arg_f
        isplitr; · iexact Hvd
        isplitr; · iexact Hms_f
        iframe Hpre_up_f HD_ret_f Hdst_f Hdst_cl_f Hcont_f
  · iintro %bb %th_exit %_ Hfalse; iexfalso; iexact Hfalse

/-- Lift `fn_spec` of `methodFn` to `live_fn_spec` of a supertrait-chain trampoline. -/
theorem live_fn_spec_dynTrampoline_chain_of_fn_spec {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func methodFn : Function) (callBb retBb : BbName) (method : TraitMethodName)
    (leafPtrVal upcastRecvExpr : ValueExpr) (recvLoc : LocalName) (restLocs : List LocalName)
    (vtTrait : TraitName) (vtPtr : ThinPointer (BasicProvenance Unit)) (vt : VTable)
    (step0 : ChainStepData) (restSteps : List ChainStepData)
    (upTrait : TraitName) (upVtPtr : ThinPointer (BasicProvenance Unit)) (upVt : VTable)
    (finalVtLoc : LocalName) (methodFnName : FnName) (methodFnPtr : ThinPointer (BasicProvenance Unit))
    (upRecvTy : Ty)
    (LeafPred : SpecList (Value (BasicProvenance Unit) × Ty) → Prop)
    (UpcastRecv : SpecList (Value (BasicProvenance Unit) × Ty) → Value (BasicProvenance Unit) × Ty → Prop)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF)
    (D_arg : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) (D_ret : IProp GF)
    (hargs_split : func.args = recvLoc :: restLocs)
    (hvt : (env.vtableFromPtr vtPtr).run = .ret (.ok vt))
    (hstep0 : ChainStepFrom T env func vt step0)
    (htail : ChainTailFrom T env func step0.nextTraitName step0.nextVtPtr step0.nextVt
      step0.vtLoc step0.nextBb restSteps upTrait upVtPtr upVt finalVtLoc callBb)
    (hnodup_vt : List.Nodup ((step0 :: restSteps).map (·.vtLoc)))
    (hdisj_vt : ∀ s ∈ step0 :: restSteps, s.vtLoc ∉ func.args ∧ s.vtLoc ≠ func.ret)
    (hup_vt : (env.vtableFromPtr upVtPtr).run = .ret (.ok upVt))
    (hup_wf : (Ty.Ptr (.VTablePtr upTrait)).Wf T env.prog)
    (hmeth : upVt.methods.get method = some methodFnName)
    (hfn_ptr : env.fn_ptrs.get methodFnName = some methodFnPtr)
    (hinb_fn : SpecInt.inBounds methodFnPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hne0_fn : methodFnPtr.addr ≠ 0)
    (hfn_from : (env.fnFromPtr (.Ptr (methodFnPtr.widen none))).run = .ret (.ok methodFn))
    (hconv : func.calling_convention = methodFn.calling_convention)
    (hwf_fn : methodFn.Wf T env.prog) (hvsz : methodFn.localsValidSize T = true)
    (hret_ty : ∃ retTy, func.locals.get func.ret = some retTy ∧ retTy.Wf T env.prog ∧
      methodFn.locals.get methodFn.ret = some retTy ∧ checkAbiCompatibility retTy retTy = .ret true)
    (hargs_wf : ∀ loc ∈ func.args, ∃ ty, func.locals.get loc = some ty ∧ ty.Wf T env.prog)
    (hup_recv_wf : upRecvTy.Wf T env.prog)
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
    (hgetters : ∀ s ∈ step0 :: restSteps, (emp : IProp GF) ⊢ fn_spec env TermPost s.getterFn
      (fun _ => emp) (fun rv => iprop(⌜rv = .Ptr (s.nextVtPtr.widen none)⌝)))
    (hleaf : ∀ (tid : ThreadId) (self : Thread (BasicMem T)) (fr : StackFrame (BasicMem T))
        (argPtrs : SpecList (ThinPointer (BasicProvenance Unit)))
        (args : SpecList (Value (BasicProvenance Unit) × Ty)),
      self.curFrame = .ret fr → fr.func = func →
      args.length = func.args.length → argPtrs.length = func.args.length →
      (∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2) → LeafPred args →
      frame_args_pts T env fr func.args argPtrs args ∗ D_arg args ∗
        args_deref_ok env TermPost (D_arg args) args ⊢
        WPi (embedLangStep tid (self.evalValueLang env leafPtrVal).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ res, ∃ ptr ptr_ty,
            ⌜res = ((.Ptr ptr, .Ptr ptr_ty), self) ∧ ptr_ty.metaKind = .VTablePointer vtTrait ∧
              ptr.metadata = some (.VTablePointer vtPtr) ∧
              SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
              vt.trait_name = vtTrait⌝ ∗
            frame_args_pts T env fr func.args argPtrs args ∗ D_arg args }})
    (hupcast : ∀ (tid : ThreadId) (self : Thread (BasicMem T)) (fr : StackFrame (BasicMem T))
        (argPtrs : SpecList (ThinPointer (BasicProvenance Unit)))
        (args : SpecList (Value (BasicProvenance Unit) × Ty))
        (vtSlots : List VtSlotEntry) (finalSlot : VtSlotEntry),
      self.curFrame = .ret fr → fr.func = func →
      args.length = func.args.length → argPtrs.length = func.args.length →
      (∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2) → LeafPred args →
      finalSlot ∈ vtSlots → finalSlot.loc = finalVtLoc →
      finalSlot.traitName = upTrait → finalSlot.vtPtr = upVtPtr →
      frame_args_pts T env fr func.args argPtrs args ∗ vt_slots_res T env fr vtSlots ∗
        D_arg args ∗ args_deref_ok env TermPost (D_arg args) args ⊢
        WPi (embedLangStep tid (self.evalValueLang env upcastRecvExpr).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ res, ∃ recvVal recvTy,
            ⌜res = ((recvVal, recvTy), self) ∧ recvTy = upRecvTy ∧ UpcastRecv args (recvVal, recvTy)⌝ ∗
            val_valid T env recvVal recvTy ∗ frame_args_pts T env fr func.args argPtrs args ∗
            vt_slots_res T env fr vtSlots ∗ D_arg args }})
    (hret_deref : ∀ (tid : ThreadId) (retVal : Value (BasicProvenance Unit)) (retTy : Ty),
      func.locals.get func.ret = some retTy →
      iprop(Post retVal ∗ D_ret ∗ val_valid T env retVal retTy) ⊢
        WPi (embedLangStep tid (env.checkValueDerefLang retVal retTy).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => iprop(Post retVal ∗ D_ret) }}) :
    fn_spec env TermPost methodFn Pre Post ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜LeafPred args⌝ ∗
          ⌜∀ p ∈ func.args.zip args, func.locals.get p.1 = some p.2.2⌝ ∗
          D_arg args ∗
          (∀ rv rt, ⌜UpcastRecv args (rv, rt)⌝ -∗ D_arg args -∗ Pre ((rv, rt) :: args.drop 1)) ∗
          args_deref_ok env TermPost (D_arg args) args ∗ D_ret))
        (fun ret_val => iprop(Post ret_val ∗ D_ret)) := by
  iintro H
  iapply (live_fn_spec_dynTrampoline_chain hwide env TermPost func methodFn callBb retBb method
    leafPtrVal upcastRecvExpr recvLoc restLocs vtTrait vtPtr vt step0 restSteps
    upTrait upVtPtr upVt finalVtLoc methodFnName methodFnPtr upRecvTy
    LeafPred UpcastRecv Pre Post D_arg D_ret
    hargs_split hvt hstep0 htail hnodup_vt hdisj_vt hup_vt hup_wf hmeth hfn_ptr hinb_fn hne0_fn
    hfn_from hconv hwf_fn hvsz hret_ty hargs_wf hup_recv_wf hrecv_compat htail_compat
    hblk0 hblk_call hblk_ret hleaf hupcast hret_deref)
  isplitl [H]
  · inext; iapply (fn_spec_to_live_fn_spec env TermPost methodFn); iexact H
  · imodintro; iintro %s %hs; inext
    iapply (fn_spec_to_live_fn_spec env TermPost s.getterFn)
    iapply (hgetters s hs); itrivial

end LiveSupertraitChainTrampoline

end LLBC.IrisExt
