import Proofs.LLBC.CallWP
import Proofs.LLBC.StructBridge
import Proofs.LLBC.Poly.MonoComplete
import Proofs.MiniRust.Iris.ParAdequacy

/-!
# Open-`GF` Concurrent I/O LLBC Adequacy & Universal-Oracle Polymorphic Adequacy (`LLBC/Adequacy.lean`)

End-to-end Iris-to-`SafeStepsIO` LLBC adequacy layer:
- **Section 1**: `ProgCtx` builders, initial thread/frame allocation, function-pointer extraction,
  `MainFnAbiOk`, and `makeStartFunction` bridge (`mkProgCtx`, `llbc_alloc_main_ctx`,
  `threadWP_makeStartFunction_of_lfn_spec`, `threadWP_makeStartFunction_of_main_spec`).
- **Section 2**: Open-`GF` multi-threaded LLBC adequacy (direct `threadWP` and `MonoBundleSound`
  entry points: `llbc_par_verify_io_step{_lc,_gen,}`, `llbc_par_verify_step{_gen,}`,
  `llbc_poly_main_verify_io_step{_lc,_gen,}`).
- **Section 3**: Universal-oracle polymorphic adequacy (`llbc_poly_verify_io_universal_oracle{_lc,,_closed}`,
  `llbc_poly_verify_universal_oracle{,_closed}`, `llbc_poly_verify_io_monomorphize?{_lc,}`).
-/

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC.IrisExt

section LLBCGFInstances

instance : WsatGpreS LLBCGF := inferInstanceAs (WsatGpreS (extendLLBCGF _))
instance : LcGpreS LLBCGF := inferInstanceAs (LcGpreS (extendLLBCGF _))
instance : InvGpreS LLBCGF := inferInstanceAs (InvGpreS (extendLLBCGF _))
instance : BasicMemPreG LLBCGF := inferInstanceAs (BasicMemPreG (extendLLBCGF _))
instance : TokenG LLBCGF := inferInstanceAs (TokenG (extendLLBCGF _))
instance : OutputPreG LLBCGF := inferInstanceAs (OutputPreG (extendLLBCGF _))
instance : ThreadStatusPreG LLBCGF := inferInstanceAs (ThreadStatusPreG (extendLLBCGF _))
instance : ParLockPreG LLBCGF := inferInstanceAs (ParLockPreG (extendLLBCGF _))
instance : LLBCBasePreG LLBCGF := inferInstanceAs (LLBCBasePreG (extendLLBCGF _))

end LLBCGFInstances

/-! ## Section 1: `ProgCtx` Builders, Initial Thread/Frame Allocation, & `makeStartFunction` Bridge -/

section ProgCtxAndStartBridge

/-- Construct an instantiation-independent `ProgCtx T` from a polymorphic bundle,
    a MiniRust `GlobalEnv` whose `prog` equals `prog`, and the four static/oracle witnesses
    (including finalized-oracle freedom from Pass-1 cycle stubs). -/
def mkProgCtx {T : Type} [Target T]
    (bundle : PolyBundle) (prog : Program) (env : GlobalEnv (BasicMem T))
    (hprog : env.prog = prog)
    (horacle : OracleValid T prog bundle)
    (hpolyWf : BundlePolyTysWf T prog bundle)
    (hexact : ∀ declId, OracleDeclExactNonLegacy T prog bundle declId)
    (hnoCycleStubs : OracleNoCycleStubs bundle) :
    ProgCtx T where
  bundle := bundle
  env := env
  oracleValid := hprog ▸ horacle
  polyTysWf := hprog ▸ hpolyWf
  oracleExact := hprog ▸ hexact
  noCycleStubs := hnoCycleStubs

/-- Allocate the main LLBC thread identifier `γt` (`NaPool γt ⊤`) and an empty initial
    frame `γf` (`LLBCFrame κ γt γf`). -/
theorem llbc_alloc_main_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) :
    ⊢@{IProp GF} |==> ∃ (γt : LLBCThreadId) (γf : GName),
      NaPool γt ⊤ ∗ LLBCFrame κ γt γf := by
  imod (NaPool_alloc (GF := GF)) with ⟨%γt, Hpool⟩
  imod (LLBCFrame.alloc_empty κ γt) with ⟨%γf, Hframe⟩
  imodintro
  iexists γt, γf
  iframe Hpool Hframe

/-- ABI and signature compatibility condition allowing `makeStartFunction mainName`
    to call `mainFn` (`main() -> ()` with `.Rust` calling convention). -/
def MainFnAbiOk (mainFn : Function) : Prop :=
  mainFn.calling_convention = .Rust ∧
  mainFn.args = [] ∧
  ∃ callee_ret_ty,
    mainFn.locals.get mainFn.ret = some callee_ret_ty ∧
    checkAbiCompatibility MiniRust.unitTy callee_ret_ty = .ret true

theorem checkAbiCompatibility_unitTy :
    checkAbiCompatibility MiniRust.unitTy MiniRust.unitTy = .ret true := by
  rw [checkAbiCompatibility.eq_def]
  simp only [MiniRust.unitTy, assertM, checkFieldsAbi, List.length_nil,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Size.ZERO, Align.ONE,
    beq_self_eq_true]
  rfl

theorem MainFnAbiOk.of_unit {mainFn : Function}
    (hcc : mainFn.calling_convention = .Rust)
    (hargs : mainFn.args = [])
    (hret : mainFn.locals.get mainFn.ret = some MiniRust.unitTy) :
    MainFnAbiOk mainFn :=
  ⟨hcc, hargs, MiniRust.unitTy, hret, checkAbiCompatibility_unitTy⟩

private theorem except_wf_bind_ok {α β : Type} {x : WfM α} {f : α → WfM β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem forIn_wfm_all {α : Type}
    (step : α → PUnit → WfM (ForInStep PUnit))
    (hd : ∀ a b u, step a b ≠ .ok (.done u)) :
    ∀ (l0 l : List α) (b : PUnit) (hl : ∃ bs, bs ++ l = l0) (r : PUnit),
      List.forIn'.loop (m := WfM) l0 (fun x _ s => step x s) l b hl = .ok r →
      ∀ x ∈ l, ∃ s1 s2, step x s1 = .ok (.yield s2) := by
  intro l0 l
  induction l with
  | nil => intro _ _ _ _ x hx; cases hx
  | cons y ys ih =>
    intro b hl r hrun x hx
    unfold List.forIn'.loop at hrun
    dsimp only at hrun
    cases hy : step y b with
    | error _ => simp [hy, Bind.bind, Except.bind] at hrun
    | ok st =>
      cases st with
      | done u => exact False.elim (hd y b u hy)
      | yield b' =>
        simp only [hy, Bind.bind, Except.bind] at hrun
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact ⟨b, b', hy⟩
        · have htl : ∃ bs, bs ++ ys = l0 := by
            rcases hl with ⟨bs, rfl⟩; exact ⟨bs ++ [y], by simp⟩
          exact ih b' htl r hrun x hrest

private theorem function_wf_of_program_checkWf {T : Type} [Target T] {prog : Program}
    (hcheck : prog.checkWf T = .ok ()) {fnName : FnName} {fn : Function}
    (hfn : prog.functions.get fnName = some fn) :
    Function.Wf T fn prog := by
  unfold Program.checkWf at hcheck
  obtain ⟨_, _, h1⟩ := except_wf_bind_ok hcheck
  obtain ⟨r, hfor, _⟩ := except_wf_bind_ok h1
  let step : Function → PUnit → WfM (ForInStep PUnit) := fun f _ => do
    f.checkWf T prog
    Pure.pure (ForInStep.yield PUnit.unit)
  have hd : ∀ a b u, step a b ≠ .ok (.done u) := by
    intro a b u hs
    dsimp only [step] at hs
    obtain ⟨_, _, h2⟩ := except_wf_bind_ok hs
    cases h2
  have hfor_loop : List.forIn'.loop (m := WfM) prog.functions.values (fun f _ s => step f s)
      prog.functions.values PUnit.unit ⟨[], rfl⟩ = .ok r := hfor
  have hmem_pair := specMap_get_mem_entries prog.functions fnName fn hfn
  have hmem_val : fn ∈ prog.functions.values := List.mem_map.mpr ⟨(fnName, fn), hmem_pair, rfl⟩
  obtain ⟨_, _, hstep⟩ := forIn_wfm_all step hd prog.functions.values prog.functions.values
    PUnit.unit ⟨[], rfl⟩ r hfor_loop fn hmem_val
  obtain ⟨_, hfn_ok, _⟩ := except_wf_bind_ok hstep
  unfold Function.Wf
  simp [hfn_ok, Except.isOk, Except.toBool]

private theorem function_localsValidSize_of_wf {T : Type} [Target T] {prog : Program} {fn : Function}
    (hwf : Function.Wf T fn prog) :
    fn.localsValidSize T = true := by
  unfold Function.localsValidSize
  rw [List.all_eq_true]
  intro p hp
  have hmem_ty : p.2 ∈ fn.locals.values := List.mem_map.mpr ⟨p, hp, rfl⟩
  have hwf_ok : fn.checkWf T prog = .ok () := by
    unfold Function.Wf at hwf
    cases hc : fn.checkWf T prog with
    | error _ => simp [hc, Except.isOk, Except.toBool] at hwf
    | ok _ => rfl
  unfold Function.checkWf at hwf_ok
  let step : Ty → PUnit → WfM (ForInStep PUnit) := fun ty _ => do
    ty.checkWf T prog
    let some lay := ty.layout? T | throwWf "Function: invalid local variable layout"
    ensureWfPure lay.isSized "Function: unsized local variable"
    Pure.pure (ForInStep.yield PUnit.unit)
  have hd : ∀ a b u, step a b ≠ .ok (.done u) := by
    intro a b u hs
    dsimp only [step] at hs
    obtain ⟨_, _, h1⟩ := except_wf_bind_ok hs
    cases hlay : a.layout? T with
    | none => rw [hlay] at h1; cases h1
    | some lay =>
      rw [hlay] at h1
      obtain ⟨_, _, h2⟩ := except_wf_bind_ok h1
      cases h2
  obtain ⟨r, hfor, _⟩ := except_wf_bind_ok hwf_ok
  have hfor_loop : List.forIn'.loop (m := WfM) fn.locals.values (fun ty _ s => step ty s)
      fn.locals.values PUnit.unit ⟨[], rfl⟩ = .ok r := hfor
  obtain ⟨_, _, hstep⟩ := forIn_wfm_all step hd fn.locals.values fn.locals.values
    PUnit.unit ⟨[], rfl⟩ r hfor_loop p.2 hmem_ty
  dsimp only [step] at hstep
  obtain ⟨_, hty_wf_ok, hrest⟩ := except_wf_bind_ok hstep
  have hty_wf : p.2.Wf T prog := by simp [Ty.Wf, hty_wf_ok, Except.isOk, Except.toBool]
  cases hlay : p.2.layout? T with
  | none => rw [hlay] at hrest; cases hrest
  | some lay =>
    rw [hlay] at hrest
    obtain ⟨_, hisz, _⟩ := except_wf_bind_ok hrest
    have hsz_b : lay.isSized = true := by
      unfold ensureWfPure at hisz
      cases hb : lay.isSized with
      | false => simp [hb] at hisz
      | true => rfl
    cases lay with
    | Sized sz al =>
      dsimp only
      rw [hlay]
      exact ty_wf_layout_sized_validSize T prog p.2 sz al hty_wf hlay
    | Slice _ _ | TraitObject _ | Tuple _ _ => cases hsz_b

/-- From `prog.InitOk T = true` and `prog.functions.get fnName = some fn`, derive both
    `Function.Wf T fn prog` and `fn.localsValidSize T = true`. -/
theorem function_wf_of_initOk {T : Type} [Target T] {prog : Program}
    (hInit : prog.InitOk T = true) {fnName : FnName} {fn : Function}
    (hfn : prog.functions.get fnName = some fn) :
    Function.Wf T fn prog ∧ fn.localsValidSize T = true :=
  have hwf := function_wf_of_program_checkWf (initOk_checkWf hInit) hfn
  ⟨hwf, function_localsValidSize_of_wf hwf⟩

private theorem listSep_split2_mem {GF : BundledGFunctors} {α : Type} (P : α → IProp GF)
    {x y : α} {xs : List α} (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) :
    listSep P xs ⊢ iprop(P x ∗ P y) := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    dsimp only [listSep]
    rcases List.mem_cons.mp hx with rfl | hxzs
    · have hyzs : y ∈ zs := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
      iintro ⟨Hx, Hzs⟩
      isplitl [Hx]; · iexact Hx
      ihave ⟨Hy, _⟩ := listSep_split_mem P hyzs $$ Hzs
      iexact Hy
    · rcases List.mem_cons.mp hy with rfl | hyzs
      · iintro ⟨Hy, Hzs⟩
        ihave ⟨Hx, _⟩ := listSep_split_mem P hxzs $$ Hzs
        iframe Hx Hy
      · iintro ⟨_, Hzs⟩
        iapply (ih hxzs hyzs) $$ Hzs

private theorem fn_init_res_list_ptr_inj {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF]
    {prog : Program} {m₀ : Machine (BasicMem T)} {start_fn : Function} {ret_ty : Ty}
    {t₀ : Thread (BasicMem T)} {retPtr : ThinPointer (BasicProvenance Unit)} {retId : AllocId}
    (hpost : MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId)
    {fnName : FnName} {func : Function} {fnPtr : MrThinPtr} {fnId : AllocId}
    (hfn : prog.functions.get fnName = some func)
    (hptr : m₀.toGlobalEnv.fn_ptrs.get fnName = some fnPtr)
    (hprov : fnPtr.provenance = some (fnId, ()))
    (entries : List (FnName × MrThinPtr))
    (hentries : ∀ p ∈ entries, p ∈ m₀.toGlobalEnv.fn_ptrs.entries) :
    listSep (fn_init_res T m₀.toGlobalEnv) prog.functions.entries ⊢@{IProp GF}
      listSep (fn_init_res T m₀.toGlobalEnv) prog.functions.entries ∗
      ⌜∀ p ∈ entries, p.2 = fnPtr → p.1 = fnName⌝ := by
  induction entries with
  | nil =>
    iintro Hlist
    isplitl [Hlist]; · iexact Hlist
    ipureintro; intro p hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨name, ptr'⟩
    have ih' := ih (fun p hp => hentries p (List.mem_cons_of_mem _ hp))
    have hmem_hd : (name, ptr') ∈ m₀.toGlobalEnv.fn_ptrs.entries :=
      hentries (name, ptr') (List.mem_cons_self ..)
    iintro Hlist
    icases ih' $$ Hlist with ⟨Hlist', %htl⟩
    by_cases hpeq : ptr' = fnPtr
    · by_cases hneq : name = fnName
      · isplitl [Hlist']; · iexact Hlist'
        ipureintro
        intro p hp hp2
        rcases List.mem_cons.mp hp with rfl | hp_tl
        · exact hneq
        · exact htl p hp_tl hp2
      · rcases hpost.fn_ptrs_dom name ptr' hmem_hd with ⟨hget_name, f0, hf0⟩
        have hmem1 : (fnName, func) ∈ prog.functions.entries :=
          specMap_get_mem_entries prog.functions fnName func hfn
        have hmem2 : (name, f0) ∈ prog.functions.entries :=
          specMap_get_mem_entries prog.functions name f0 hf0
        have hne_pair : (fnName, func) ≠ (name, f0) := fun heq =>
          hneq (congrArg Prod.fst heq).symm
        iexfalso
        icases listSep_split2_mem (fn_init_res T m₀.toGlobalEnv) hmem1 hmem2 hne_pair $$ Hlist' with
          ⟨Hfn1, Hfn2⟩
        iunfold fn_init_res at Hfn1 Hfn2
        icases Hfn1 with ⟨%p1, %id1, ⟨%hg1, %hp1, _⟩, _, Hal1⟩
        icases Hfn2 with ⟨%p2, %id2, ⟨%hg2, %hp2, _⟩, _, Hal2⟩
        have hp1_eq : p1 = fnPtr := Option.some.inj (hg1.symm.trans hptr)
        have hp2_eq : p2 = ptr' := Option.some.inj (hg2.symm.trans hget_name)
        have hid1_eq : id1 = fnId := by
          have : (some (id1, ()) : Option (AllocId × Unit)) = some (fnId, ()) := by
            rw [← hp1, hp1_eq, hprov]
          exact (Prod.mk.inj (Option.some.inj this)).1
        have hid2_eq : id2 = fnId := by
          have : (some (id2, ()) : Option (AllocId × Unit)) = some (fnId, ()) := by
            rw [← hp2, hp2_eq, hpeq, hprov]
          exact (Prod.mk.inj (Option.some.inj this)).1
        subst hid1_eq hid2_eq
        icombine Hal1 Hal2 gives %hv
        have h1 : (1 : Qp) + 1 ≤ 1 := hv
        have h2 : ((1 : Qp) : Rat) + ((1 : Qp) : Rat) ≤ ((1 : Qp) : Rat) := h1
        have hone : ((1 : Qp) : Rat) = 1 := by simp
        rw [hone] at h2
        exact absurd h2 (by decide +kernel)
    · isplitl [Hlist']; · iexact Hlist'
      ipureintro
      intro p hp hp2
      rcases List.mem_cons.mp hp with rfl | hp_tl
      · exact absurd hp2 hpeq
      · exact htl p hp_tl hp2

/-- Peek at `listSep (fn_init_res T m₀.toGlobalEnv) prog.functions.entries` without consuming it
    to resolve `fn_ptrs.get fnName = some fnPtr`, injectivity on `fn_ptrs.entries`, and
    `m₀.toGlobalEnv.fnFromPtr (.Ptr (fnPtr.widen none)) = .ret (.ok func)`. -/
theorem fn_init_res_extract_fnFromPtr {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF]
    {prog : Program} {m₀ : Machine (BasicMem T)} {start_fn : Function} {ret_ty : Ty}
    {t₀ : Thread (BasicMem T)} {retPtr : ThinPointer (BasicProvenance Unit)} {retId : AllocId}
    (hpost : MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId)
    {fnName : FnName} {func : Function}
    (hfn : prog.functions.get fnName = some func) :
    listSep (fn_init_res T m₀.toGlobalEnv) prog.functions.entries ⊢@{IProp GF}
      ∃ fnPtr : MrThinPtr,
        ⌜m₀.toGlobalEnv.fn_ptrs.get fnName = some fnPtr ∧
          0 < fnPtr.addr ∧
          (∀ name ptr', (name, ptr') ∈ m₀.toGlobalEnv.fn_ptrs.entries → ptr' = fnPtr → name = fnName) ∧
          (m₀.toGlobalEnv.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok func)⌝ ∗
        listSep (fn_init_res T m₀.toGlobalEnv) prog.functions.entries := by
  have hmem : (fnName, func) ∈ prog.functions.entries :=
    specMap_get_mem_entries prog.functions fnName func hfn
  iintro Hlist
  icases listSep_split_mem (fn_init_res T m₀.toGlobalEnv) hmem $$ Hlist with ⟨Hres, Hback⟩
  iunfold fn_init_res at Hres
  icases Hres with ⟨%fnPtr, %fnId, ⟨%hget, %hprov, %hpos, %hinb⟩, Hinfo, Hal⟩
  ihave Hlist' : listSep (fn_init_res T m₀.toGlobalEnv) prog.functions.entries $$ [Hback Hinfo Hal]
  · iapply Hback
    iunfold fn_init_res
    iexists fnPtr, fnId
    isplitr; · ipureintro; exact ⟨hget, hprov, hpos, hinb⟩
    iframe Hinfo Hal
  icases fn_init_res_list_ptr_inj hpost hfn hget hprov
      m₀.toGlobalEnv.fn_ptrs.entries (fun _ hp => hp) $$ Hlist' with ⟨Hlist'', %hinj⟩
  have hinj' : ∀ name ptr', (name, ptr') ∈ m₀.toGlobalEnv.fn_ptrs.entries → ptr' = fnPtr → name = fnName :=
    fun name ptr' hmem' heq => hinj (name, ptr') hmem' heq
  have hprog_fn : m₀.toGlobalEnv.prog.functions.get fnName = some func := by
    change m₀.prog.functions.get fnName = some func
    rw [hpost.prog_eq]; exact hfn
  have hfrom := fnFromPtr_of_fn_ptrs_dom_basicMem m₀.toGlobalEnv fnName func fnPtr hprog_fn hget hinj'
  iexists fnPtr
  isplitr
  · ipureintro; exact ⟨hget, hpos, hinj', hfrom⟩
  · iexact Hlist''

private theorem makeStartFunction_locals_ret (mainName : FnName) :
    (makeStartFunction mainName).locals.get ⟨mkName 0⟩ = some MiniRust.unitTy := by
  rfl

private theorem makeStartFunction_blocks_0 (mainName : FnName) :
    (makeStartFunction mainName).blocks.get ⟨mkName 0⟩ = some {
      statements := []
      terminator := .Call (.Constant (.FnPointer mainName) (.Ptr .FnPtr)) .Rust []
        (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none
      kind := .Regular
    } := by
  rfl

private theorem makeStartFunction_blocks_1 (mainName : FnName) :
    (makeStartFunction mainName).blocks.get ⟨mkName 1⟩ = some {
      statements := []
      terminator := .Intrinsic .Exit [] (.Local ⟨mkName 0⟩) none
      kind := .Regular
    } := by
  rfl

/-- Step `makeStartFunction mainName` from `MachineNewPost` initial thread `t₀` through `bb0`
    (calling `mainFn` via a verified `lfn_spec`) and `bb1` (`Intrinsic .Exit`), using the
    initial `retId` stack slot and `NaPool γt ⊤`. -/
theorem threadWP_makeStartFunction_of_lfn_spec {T : Type} [Target T] {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (prog : Program) (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
    (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId)
    (mainName : FnName) (mainFn : Function) (mainSpec : LFnSpec GF)
    (fnPtr : MrThinPtr) (γt : LLBCThreadId)
    (hwide : Target.WidePtrWf T)
    (hprog : pc.env.prog = prog)
    (hpost : MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId)
    (hstart : start_fn = makeStartFunction mainName)
    (hmain_fn : prog.functions.get mainName = some mainFn)
    (hmain_wf : Function.Wf T mainFn prog)
    (hmain_vs : mainFn.localsValidSize T = true)
    (hmain_abi : MainFnAbiOk mainFn)
    (hfn_ptr : pc.env.fn_ptrs.get mainName = some fnPtr)
    (hinj : ∀ name ptr', (name, ptr') ∈ pc.env.fn_ptrs.entries → ptr' = fnPtr → name = mainName) :
    NaPool γt ⊤ -∗
      alloc_info (T := T) retId .Stack retPtr.addr Size.ZERO Align.ONE -∗
      alloc_alive (T := T) retId .Stack Size.ZERO (.own 1) -∗
      place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty -∗
      lfn_spec pc TermPost mainFn mainSpec -∗
      mainSpec.Pre γt [] -∗
      (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak)) -∗
      threadWP pc.env TermPost 0 t₀ := by
  let κ0 : InstCtx T GF pc SemCtx.empty := InstCtx.empty
  rcases hmain_abi with ⟨hcc, hargs, callee_ret_ty, hret_loc, hcompat⟩
  have hret_ty_unit : ret_ty = MiniRust.unitTy := by
    have h1 := hpost.ret_ty_eq
    rw [hstart] at h1
    change (makeStartFunction mainName).locals.get ⟨mkName 0⟩ = some ret_ty at h1
    rw [makeStartFunction_locals_ret] at h1
    exact (Option.some.inj h1).symm
  subst hret_ty_unit
  have hmain_prog : pc.env.prog.functions.get mainName = some mainFn := hprog ▸ hmain_fn
  have hmain_wf' : Function.Wf T mainFn pc.env.prog := hprog ▸ hmain_wf
  have hfrom := fnFromPtr_of_fn_ptrs_dom_basicMem pc.env mainName mainFn fnPtr hmain_prog hfn_ptr hinj
  let fr0 : StackFrame (BasicMem T) := {
    func := start_fn
    locals := SpecMap.empty.insertOnly start_fn.ret retPtr
    stack_pop_action := .BottomOfStack
    next_block := start_fn.start
    next_stmt := 0
    extra := ()
  }
  have ht0_eq : t₀ = { stack := [] ++ [fr0], state := .Enabled, unwind_payloads := [] } := by
    rcases t₀ with ⟨stk, st, up⟩
    have hstk := hpost.t0_stack_eq
    have hst := hpost.t0_state_eq
    have hup := hpost.t0_unwind_eq
    dsimp only at hstk hst hup
    subst hstk hst hup
    rfl
  have hretPtr_eq : ({ addr := retPtr.addr, provenance := some (retId, ()) } : MrThinPtr) = retPtr := by
    rcases retPtr with ⟨addr, prov⟩
    have hp := hpost.retPtr_prov
    dsimp only at hp
    rw [hp]
  have hloc_get : fr0.locals.get ⟨mkName 0⟩ = some { addr := retPtr.addr, provenance := some (retId, ()) } := by
    dsimp only [fr0]
    rw [hstart]
    change (SpecMap.empty.insertOnly (⟨mkName 0⟩ : LocalName) retPtr).get ⟨mkName 0⟩ = _
    rw [hretPtr_eq]
    rfl
  have hbb0 : fr0.func.blocks.get fr0.next_block = some {
      statements := []
      terminator := .Call (.Constant (.FnPointer mainName) (.Ptr .FnPtr)) .Rust []
        (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none
      kind := .Regular
    } := by
    dsimp only [fr0]
    rw [hstart]
    exact makeStartFunction_blocks_0 mainName
  have hbb1 : (fr0.jumpToBlock ⟨mkName 1⟩).func.blocks.get (fr0.jumpToBlock ⟨mkName 1⟩).next_block = some {
      statements := []
      terminator := .Intrinsic .Exit [] (.Local ⟨mkName 0⟩) none
      kind := .Regular
    } := by
    dsimp only [fr0, StackFrame.jumpToBlock]
    rw [hstart]
    exact makeStartFunction_blocks_1 mainName
  have hcur0 : ({ stack := [] ++ [fr0], state := .Enabled, unwind_payloads := [] } :
      Thread (BasicMem T)).curFrame = .ret fr0 :=
    Thread.curFrame_append_singleton [] fr0 .Enabled []
  have hcur1 : ({ stack := [] ++ [fr0.jumpToBlock ⟨mkName 1⟩], state := .Enabled, unwind_payloads := [] } :
      Thread (BasicMem T)).curFrame = .ret (fr0.jumpToBlock ⟨mkName 1⟩) :=
    Thread.curFrame_append_singleton [] (fr0.jumpToBlock ⟨mkName 1⟩) .Enabled []
  iintro Hpool #Hinfo _Hal Huninit_raw #HmainSpec Hpre Hexit
  iapply threadWP_fupd
  imod (LLBCFrame.alloc_empty κ0 γt) with ⟨%γf, Hframe⟩
  imodintro
  rw [ht0_eq]
  iapply (LCfgWP_adequacy κ0 γt γf TermPost 0 (F := ⊤) (fun _ _ => iprop(False)))
  isplitr [Hframe Hpool]
  · ihave Huninit : live_place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1)
        MiniRust.unitTy $$ [Huninit_raw]
    · iapply (live_place_pts_uninit_zst pc.env _ (.own 1) MiniRust.unitTy Size.ZERO Align.ONE
        hpost.ret_layout_eq rfl).mpr
      iexact Huninit_raw
    have hfty0 : fr0.func.locals.get ⟨mkName 0⟩ = some MiniRust.unitTy := by
      dsimp only [fr0]; rw [hstart]; exact makeStartFunction_locals_ret mainName
    have hloc0 : alloc_info (T := T) retId .Stack retPtr.addr Size.ZERO Align.ONE ⊢@{IProp GF}
        localPlace T fr0 0 retId retPtr.addr MiniRust.unitTy Size.ZERO Align.ONE := by
      unfold localPlace
      iintro #Hi
      isplitr
      · ipureintro; exact ⟨hfty0, hloc_get⟩
      · iexact Hi
    have hloc1 : alloc_info (T := T) retId .Stack retPtr.addr Size.ZERO Align.ONE ⊢@{IProp GF}
        localPlace T (fr0.jumpToBlock ⟨mkName 1⟩) 0 retId retPtr.addr MiniRust.unitTy Size.ZERO Align.ONE := by
      unfold localPlace StackFrame.jumpToBlock
      iintro #Hi
      isplitr
      · ipureintro; exact ⟨hfty0, hloc_get⟩
      · iexact Hi
    let P_call : IProp GF := iprop(
      alloc_info (T := T) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
      lfn_spec pc TermPost mainFn mainSpec ∗
      live_place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
      mainSpec.Pre γt [] ∗
      (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak)))
    iapply (lcfg_call_uninit hwide κ0 γt γf TermPost 0 (fun _ _ => iprop(False))
      [] fr0 [] _ (.Constant (.FnPointer mainName) (.Ptr .FnPtr)) .Rust []
      (.Local ⟨mkName 0⟩) ⟨mkName 1⟩ none mainFn mainSpec P_call hbb0 rfl rfl)
    · iintro ⟨#Hi_call, #Hms, Hun, Hp, Hex⟩
      ihave Hloc0 := hloc0 $$ Hi_call
      ihave Hpl := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost 0
        { stack := [] ++ [fr0], state := .Enabled, unwind_payloads := [] }
        fr0 0 retId retPtr.addr MiniRust.unitTy Size.ZERO Align.ONE hcur0 $$ Hloc0
      iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost 0) $$ [Hun Hp Hex] Hpl
      iintro %ret_place %rty ⟨%hrp, %hrty⟩
      subst hrp hrty
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      isplitl [Hun]
      · dsimp only [stackPlace, ThinPointer.widen]
        rw [hretPtr_eq]
        iexact Hun
      ihave Hvl := lval_const_fnPointer κ0 γt γf (threadWP pc.env TermPost) NoErrPost 0
        { stack := [] ++ [fr0], state := .Enabled, unwind_payloads := [] }
        mainName (.Ptr .FnPtr) fnPtr hfn_ptr $$ []
      · itrivial
      iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost 0) $$ [Hp Hex] Hvl
      iintro %cval %_ ⟨%hcval, %_⟩
      subst hcval
      isplitr; · ipureintro; exact hfrom
      ihave Hargs := LArgListWP_nil κ0 γt γf (threadWP pc.env TermPost) 0
        { stack := [] ++ [fr0], state := .Enabled, unwind_payloads := [] } (F := ⊤) $$ []
      · itrivial
      iapply (LArgListWP_wand κ0 γt γf (threadWP pc.env TermPost) 0) $$ [Hp Hex] Hargs
      iintro %evalArgs %heval
      subst heval
      iexists callee_ret_ty
      isplitr
      · ipureintro
        refine ⟨hmain_wf', hmain_vs, hcc.symm, hret_loc, hcompat, ?_, ?_⟩
        · simp [hargs]
        · intro loc cval cty hmem
          simp [hargs] at hmem
      isplitr; · dsimp only [listSep]; itrivial
      isplitr; · iexact Hms
      isplitl [Hp]; · iexact Hp
      iintro %ret_val %caller_th' %hjmp Hpost_main _Hret_pts
      have hcth : caller_th' = { stack := [] ++ [fr0.jumpToBlock ⟨mkName 1⟩], state := .Enabled, unwind_payloads := [] } := by
        have h1 := Thread.jumpToBlock_append_singleton [] fr0 .Enabled [] ⟨mkName 1⟩
        exact ITree.ret.inj (hjmp.symm.trans h1)
      subst hcth
      iapply LCfgWP_fupd
      imod Hex $$ %ret_val Hpost_main with Hterm_pair
      imodintro
      iapply (lcfg_intrinsic_exit κ0 γt γf TermPost 0 (fun _ _ => iprop(False))
        [] (fr0.jumpToBlock ⟨mkName 1⟩) [] _ [] (.Local ⟨mkName 0⟩) none hbb1 rfl rfl)
      inext
      ihave Hloc1 := hloc1 $$ Hi_call
      ihave Hpl1 := lplace_local κ0 γt γf (threadWP pc.env TermPost) NoErrPost 0
        { stack := [] ++ [fr0.jumpToBlock ⟨mkName 1⟩], state := .Enabled, unwind_payloads := [] }
        (fr0.jumpToBlock ⟨mkName 1⟩) 0 retId retPtr.addr MiniRust.unitTy Size.ZERO Align.ONE hcur1 $$ Hloc1
      iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost 0) $$ [Hterm_pair] Hpl1
      iintro %_ %_ _
      ihave Hvals1 := LValTypedListWP_nil κ0 γt γf (threadWP pc.env TermPost) NoErrPost 0
        { stack := [] ++ [fr0.jumpToBlock ⟨mkName 1⟩], state := .Enabled, unwind_payloads := [] } (F := ⊤) $$ []
      · itrivial
      iapply (LValTypedListWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost 0) $$ [Hterm_pair] Hvals1
      iintro %_ _
      iexact Hterm_pair
    · inext
      dsimp only [P_call]
      iframe Hinfo HmainSpec Huninit Hpre Hexit
  · iframe Hframe Hpool
    iintro %bb %th' _ _ _ Hfalse
    iexfalso; iexact Hfalse

/-- High-level `makeStartFunction` bridge consuming `prog_init_resources` directly:
    extracts `fn_init_res` for `mainName` (preserving all global/function/vtable resources for
    the user's verification proof), derives `Function.Wf` & `localsValidSize` from `hInit`,
    and steps `start_fn = makeStartFunction mainName` through `mainFn` and `.Exit`. -/
theorem threadWP_makeStartFunction_of_main_spec {T : Type} [Target T] {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (prog : Program) (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
    (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId)
    (mainName : FnName) (mainFn : Function) (γt : LLBCThreadId)
    (hInit : prog.InitOk T = true)
    (hwide : Target.WidePtrWf T)
    (hprog : pc.env.prog = prog)
    (hm0_env : m₀.toGlobalEnv = pc.env)
    (hpost : MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId)
    (hstart : start_fn = makeStartFunction mainName)
    (hmain_fn : prog.functions.get mainName = some mainFn) :
    NaPool γt ⊤ -∗
      prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
      (NaPool γt ⊤ -∗
        listSep (global_init_res T pc.env) prog.globals.entries -∗
        listSep (fn_init_res T pc.env) prog.functions.entries -∗
        listSep (vtable_init_res T pc.env) prog.vtables.entries -∗
        |={⊤}=> ∃ (mainSpec : LFnSpec GF),
          ⌜MainFnAbiOk mainFn⌝ ∗
          NaPool γt ⊤ ∗
          lfn_spec pc TermPost mainFn mainSpec ∗
          mainSpec.Pre γt [] ∗
          (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak))) -∗
      threadWP m₀.toGlobalEnv TermPost 0 t₀ := by
  have ⟨hmain_wf, hmain_vs⟩ := function_wf_of_initOk hInit hmain_fn
  unfold prog_init_resources
  rw [show m₀.toGlobalEnv.prog = prog from hpost.prog_eq]
  iintro Hpool ⟨HretInfo, HretAlive, HretUninit, Hglobs, Hfuns, Hvts⟩ Huser
  icases fn_init_res_extract_fnFromPtr hpost hmain_fn $$ Hfuns with
    ⟨%fnPtr, ⟨%hfn_ptr, _, %hinj, _⟩, Hfuns'⟩
  rw [hm0_env]
  iapply threadWP_fupd
  imod Huser $$ Hpool Hglobs Hfuns' Hvts with
    ⟨%mainSpec, %hmain_abi, Hpool', Hspec, Hpre, Hexit⟩
  imodintro
  have hfn_ptr' : pc.env.fn_ptrs.get mainName = some fnPtr := hm0_env ▸ hfn_ptr
  have hinj' : ∀ name ptr', (name, ptr') ∈ pc.env.fn_ptrs.entries → ptr' = fnPtr → name = mainName :=
    hm0_env ▸ hinj
  iapply (threadWP_makeStartFunction_of_lfn_spec pc TermPost prog m₀ start_fn ret_ty t₀ retPtr retId
    mainName mainFn mainSpec fnPtr γt hwide hprog hpost hstart hmain_fn
    hmain_wf hmain_vs hmain_abi hfn_ptr' hinj')
    $$ Hpool' HretInfo HretAlive HretUninit Hspec Hpre Hexit

end ProgCtxAndStartBridge

/-! ## Section 2: Open-`GF` Multi-Threaded LLBC Adequacy (Direct `threadWP` & `MonoBundleSound`) -/

section OpenParAdequacy

/-- Open-functor multi-threaded LLBC adequacy with full I/O tracking and `numLC` later credits,
    allocating the main LLBC thread identifier `γt : LLBCThreadId` (`NaPool γt ⊤`) automatically. -/
theorem llbc_par_verify_io_step_lc {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF] [LLBCBasePreG GF]
    {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (numLC : Nat)
    (TermPost : ∀ [InvGS GF] [OutputGS GF]
      [ThreadStatusGS GF] [ParLockGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (γt : LLBCThreadId) (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ £ numLC -∗
        NaPool γt ⊤ -∗
        ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        threadWP m₀.toGlobalEnv TermPost 0 t₀) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run := by
  refine minirust_iris_par_verify_io_step_lc (GF := GF) prog hInit numLC TermPost TermOk hTerm ?_
  intro Hinv Hmem Hout Hts Hlk m₀ start_fn ret_ty t₀ retPtr retId
  iintro Hlc %hpost Hres Htc Hlk_cnt Hout0 Herr0
  iapply threadWP_fupd
  imod (NaPool_alloc (GF := GF)) with ⟨%γt, Hpool⟩
  imodintro
  ihave Hth := @hWP Hinv Hmem Hout Hts Hlk γt m₀ start_fn ret_ty t₀ retPtr retId
    $$ Hlc Hpool [] Hres Htc Hlk_cnt Hout0 Herr0
  · ipureintro; exact hpost
  iexact Hth

/-- Open-functor multi-threaded LLBC adequacy with full I/O tracking (`numLC := 0`). -/
theorem llbc_par_verify_io_step_gen {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF] [LLBCBasePreG GF]
    {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (TermPost : ∀ [InvGS GF] [OutputGS GF]
      [ThreadStatusGS GF] [ParLockGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (γt : LLBCThreadId) (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ NaPool γt ⊤ -∗
        ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        threadWP m₀.toGlobalEnv TermPost 0 t₀) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  llbc_par_verify_io_step_lc (GF := GF) prog hInit 0 TermPost TermOk hTerm
    (fun {Hinv Hmem Hout Hts Hlk} γt m₀ start_fn ret_ty t₀ retPtr retId => by
      iintro _ Hpool %hpost Hres Htc Hlk_cnt Hout0 Herr0
      ihave Hth := @hWP Hinv Hmem Hout Hts Hlk γt m₀ start_fn ret_ty t₀ retPtr retId
        $$ Hpool [] Hres Htc Hlk_cnt Hout0 Herr0
      · ipureintro; exact hpost
      iexact Hth)

/-- Closed `LLBCGF` multi-threaded LLBC adequacy with full I/O tracking. -/
theorem llbc_par_verify_io_step {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (TermPost : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
      [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF], TerminationInfo → IProp LLBCGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
        [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS LLBCGF] [BasicMemGS T LLBCGF]
        [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (γt : LLBCThreadId) (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ NaPool γt ⊤ -∗
        ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        threadWP m₀.toGlobalEnv TermPost 0 t₀) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  llbc_par_verify_io_step_gen (GF := LLBCGF) prog hInit TermPost TermOk hTerm hWP

/-- Open-functor non-I/O multi-threaded LLBC adequacy into `Machine.TermOkModLeakAndDeadlock`. -/
theorem llbc_par_verify_step_gen {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF] [LLBCBasePreG GF]
    {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (hWP : ∀ [InvGS GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (γt : LLBCThreadId) (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ NaPool γt ⊤ -∗
        ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources (GF := GF) T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        threadWP m₀.toGlobalEnv (TermOkModLeakAndDeadlockPost (GF := GF)) 0 t₀) :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeakAndDeadlock
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  SafeStepsIO.toSafeSteps <|
    llbc_par_verify_io_step_gen (GF := GF) prog hInit
      (fun {_ _ _ _} => TermOkModLeakAndDeadlockPost (GF := GF))
      (fun info _ _ => Machine.TermOkModLeakAndDeadlock info)
      (fun info _ _ => by
        unfold TermOkModLeakAndDeadlockPost
        iintro ⟨_, %h⟩; imodintro; ipureintro; exact h)
      (fun {Hinv Hmem Hout Hts Hlk} γt m₀ start_fn ret_ty t₀ retPtr retId => by
        iintro Hpool %hpost Hres Htc Hlk_cnt _ _
        ihave Hth := @hWP Hinv Hmem Hout Hts Hlk γt m₀ start_fn ret_ty t₀ retPtr retId
          $$ Hpool [] Hres Htc Hlk_cnt
        · ipureintro; exact hpost
        iexact Hth)

/-- Closed `LLBCGF` non-I/O multi-threaded LLBC adequacy into `Machine.TermOkModLeakAndDeadlock`. -/
theorem llbc_par_verify_step {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (hWP : ∀ [InvGS LLBCGF] [BasicMemGS T LLBCGF]
        [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (γt : LLBCThreadId) (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ NaPool γt ⊤ -∗
        ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources (GF := LLBCGF) T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        threadWP m₀.toGlobalEnv (TermOkModLeakAndDeadlockPost (GF := LLBCGF)) 0 t₀) :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeakAndDeadlock
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  llbc_par_verify_step_gen (GF := LLBCGF) prog hInit hWP

/-- Extract `FnPtrDomValid` for every `(fnName, func)` in `l` satisfying `prog.functions.get fnName = some func`
    while preserving `listSep (fn_init_res T m₀.toGlobalEnv) prog.functions.entries`. -/
private theorem fn_init_res_extract_all_get {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    {prog : Program} {m₀ : Machine (BasicMem T)} {start_fn : Function} {ret_ty : MiniRust.Ty}
    {t₀ : Thread (BasicMem T)} {retPtr : ThinPointer (BasicProvenance Unit)} {retId : AllocId}
    (hpost : MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId) :
    ∀ l : List (FnName × Function),
      listSep (fn_init_res T m₀.toGlobalEnv) prog.functions.entries ⊢@{IProp GF}
        ⌜∀ fnName func, (fnName, func) ∈ l → prog.functions.get fnName = some func →
          ∃ fnPtr : MrThinPtr, FnPtrDomValid m₀.toGlobalEnv fnName fnPtr⌝ ∗
        listSep (fn_init_res T m₀.toGlobalEnv) prog.functions.entries := by
  intro l
  induction l with
  | nil =>
    iintro H
    isplitr
    · ipureintro; intro _ _ h; cases h
    iexact H
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    iintro H
    icases ih $$ H with ⟨%htl, H⟩
    by_cases hk : prog.functions.get k = some v
    · icases fn_init_res_extract_fnFromPtr hpost hk $$ H with ⟨%fnPtr, ⟨%hget, _, %hinj, _⟩, H'⟩
      isplitr
      · ipureintro
        intro fnName func hmem hfn
        rcases List.mem_cons.mp hmem with h_eq | hmem'
        · injection h_eq with h1 h2; subst h1 h2
          exact ⟨fnPtr, hget, hinj⟩
        · exact htl fnName func hmem' hfn
      iexact H'
    · isplitr
      · ipureintro
        intro fnName func hmem hfn
        rcases List.mem_cons.mp hmem with h_eq | hmem'
        · injection h_eq with h1 h2; subst h1 h2
          exact absurd hfn hk
        · exact htl fnName func hmem' hfn
      iexact H

/-- Extract `FnPtrDomValid` for every `(fnName, func)` in `prog.functions` while preserving
    `listSep (fn_init_res T m₀.toGlobalEnv) prog.functions.entries`. -/
theorem fn_init_res_extract_all_dom {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    {prog : Program} {m₀ : Machine (BasicMem T)} {start_fn : Function} {ret_ty : MiniRust.Ty}
    {t₀ : Thread (BasicMem T)} {retPtr : ThinPointer (BasicProvenance Unit)} {retId : AllocId}
    (hpost : MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId) :
    listSep (fn_init_res T m₀.toGlobalEnv) prog.functions.entries ⊢@{IProp GF}
      ⌜∀ fnName func, prog.functions.get fnName = some func →
        ∃ fnPtr : MrThinPtr, FnPtrDomValid m₀.toGlobalEnv fnName fnPtr⌝ ∗
      listSep (fn_init_res T m₀.toGlobalEnv) prog.functions.entries := by
  iintro H
  icases fn_init_res_extract_all_get hpost prog.functions.entries $$ H with ⟨%hall, H'⟩
  isplitr
  · ipureintro
    intro fnName func hfn
    exact hall fnName func (specMap_get_mem_entries prog.functions fnName func hfn) hfn
  iexact H'

/-- Open-functor polymorphic `main` I/O adequacy with `numLC` later credits:
    unpacks `MonoBundleSoundSpec.main_funInstFull`, builds `pc : ProgCtx T`, automatically steps
    `makeStartFunction mainName` via Section 1, and asks only for a proof of `mainSpec`
    (`lfn_spec pc TermPost mainFn mainSpec`) and its precondition `mainSpec.Pre γt []`
    from the initial program resources, with `SemCtx` chosen inside `hWP`. -/
theorem llbc_poly_main_verify_io_step_lc {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF] [LLBCBasePreG GF]
    {T : Type} [Target T]
    (bundle : PolyBundle) (prog : Program)
    (hInit : prog.InitOk T = true)
    (hsound : MonoBundleSound T bundle prog)
    (horacle : OracleValid T prog bundle)
    (hpolyWf : BundlePolyTysWf T prog bundle)
    (hexact : ∀ declId, OracleDeclExactNonLegacy T prog bundle declId)
    (hOracle : OracleNoCycleStubs bundle)
    (hwide : Target.WidePtrWf T)
    (numLC : Nat)
    (TermPost : ∀ [InvGS GF] [OutputGS GF]
      [ThreadStatusGS GF] [ParLockGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (γt : LLBCThreadId) (pc : ProgCtx T)
        (tbl : MonoTables) (mainId : Nat) (mainName : FnName)
        (pf : PolyFunction) (mainFn : Function),
      pc.bundle = bundle →
      pc.env.prog = prog →
      (hpc_stdout : pc.env.stdout = .Stdout) →
      (hpc_stderr : pc.env.stderr = .Stderr) →
      MonoBundleSoundSpec T bundle prog tbl mainId mainName →
      findFun? bundle mainId = .ok pf →
      prog.functions.get mainName = some mainFn →
      FunInstFull T bundle prog tbl pf { tyArgs := [], constArgs := [], traitArgs := [] } mainFn →
      ∃ (mainSpec : LFnSpec GF),
        ⊢ £ numLC -∗
          NaPool γt ⊤ -∗
          listSep (global_init_res T pc.env) prog.globals.entries -∗
          listSep (fn_init_res T pc.env) prog.functions.entries -∗
          ⌜∀ fnName func, prog.functions.get fnName = some func →
            ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ -∗
          listSep (vtable_init_res T pc.env) prog.vtables.entries -∗
          ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
            ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ -∗
          thread_count 1 -∗
          par_lock_count 0 -∗
          output_is .Stdout "" -∗
          output_is .Stderr "" -∗
          |={⊤}=>
            ⌜MainFnAbiOk mainFn⌝ ∗
            NaPool γt ⊤ ∗
            lfn_spec pc TermPost mainFn mainSpec ∗
            mainSpec.Pre γt [] ∗
            (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak))) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run := by
  rcases hsound with ⟨tbl, mainId, mainName, hspec⟩
  obtain ⟨pf, mainFn, hpf, hmain_get, hinst⟩ := hspec.main_funInstFull
  refine llbc_par_verify_io_step_lc (GF := GF) prog hInit numLC TermPost TermOk hTerm ?_
  intro Hinv Hmem Hout Hts Hlk γt m₀ start_fn ret_ty t₀ retPtr retId
  iintro Hlc Hpool %hpost Hres Htc Hlk_cnt Hout0 Herr0
  let pc : ProgCtx T := mkProgCtx bundle prog m₀.toGlobalEnv hpost.prog_eq horacle hpolyWf hexact hOracle
  have hstart : start_fn = makeStartFunction mainName := by
    have h1 := hpost.start_fn_eq
    rw [hspec.hstart_fn] at h1
    exact (Option.some.inj h1).symm
  have hpc_prog : pc.env.prog = prog := hpost.prog_eq
  have hpc_stdout : pc.env.stdout = .Stdout := hpost.stdout_eq
  have hpc_stderr : pc.env.stderr = .Stderr := hpost.stderr_eq
  obtain ⟨mainSpec, Hmain⟩ :=
    @hWP Hinv Hmem Hout Hts Hlk γt pc tbl mainId mainName pf mainFn
      rfl hpc_prog hpc_stdout hpc_stderr hspec hpf hmain_get hinst
  iapply (threadWP_makeStartFunction_of_main_spec pc TermPost prog m₀ start_fn ret_ty t₀ retPtr retId
    mainName mainFn γt hInit hwide hpc_prog rfl hpost hstart hmain_get)
    $$ Hpool Hres [Hlc Htc Hlk_cnt Hout0 Herr0]
  iintro Hpool' Hglobs Hfuns Hvts
  have hextract :
      listSep (fn_init_res T pc.env) prog.functions.entries ⊢@{IProp GF}
        ⌜∀ fnName func, prog.functions.get fnName = some func →
          ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ ∗
        listSep (fn_init_res T pc.env) prog.functions.entries :=
    fn_init_res_extract_all_dom (GF := GF) hpost
  icases hextract $$ Hfuns with ⟨%hfn_ptrs, Hfuns'⟩
  have hextract_vt :
      listSep (vtable_init_res T pc.env) prog.vtables.entries ⊢@{IProp GF}
        ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
          ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ ∗
        listSep (vtable_init_res T pc.env) prog.vtables.entries :=
    LLBC.IrisExt.vtable_init_res_extract_all_dom (GF := GF) hpost
  icases hextract_vt $$ Hvts with ⟨%hvt_ptrs, Hvts'⟩
  ihave Hmain' := Hmain $$ Hlc Hpool' Hglobs Hfuns' [] Hvts' [] Htc Hlk_cnt Hout0 Herr0
  · ipureintro; exact hfn_ptrs
  · ipureintro; exact hvt_ptrs
  imod Hmain' with ⟨%hm_abi, Hpool'', Hfn_spec, Hpre, Hexit⟩
  imodintro
  iexists mainSpec
  isplitr; · ipureintro; exact hm_abi
  iframe Hpool'' Hfn_spec Hpre Hexit

/-- Open-functor polymorphic `main` I/O adequacy (`numLC := 0`). -/
theorem llbc_poly_main_verify_io_step_gen {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF] [LLBCBasePreG GF]
    {T : Type} [Target T]
    (bundle : PolyBundle) (prog : Program)
    (hInit : prog.InitOk T = true)
    (hsound : MonoBundleSound T bundle prog)
    (horacle : OracleValid T prog bundle)
    (hpolyWf : BundlePolyTysWf T prog bundle)
    (hexact : ∀ declId, OracleDeclExactNonLegacy T prog bundle declId)
    (hOracle : OracleNoCycleStubs bundle)
    (hwide : Target.WidePtrWf T)
    (TermPost : ∀ [InvGS GF] [OutputGS GF]
      [ThreadStatusGS GF] [ParLockGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (γt : LLBCThreadId) (pc : ProgCtx T)
        (tbl : MonoTables) (mainId : Nat) (mainName : FnName)
        (pf : PolyFunction) (mainFn : Function),
      pc.bundle = bundle →
      pc.env.prog = prog →
      (hpc_stdout : pc.env.stdout = .Stdout) →
      (hpc_stderr : pc.env.stderr = .Stderr) →
      MonoBundleSoundSpec T bundle prog tbl mainId mainName →
      findFun? bundle mainId = .ok pf →
      prog.functions.get mainName = some mainFn →
      FunInstFull T bundle prog tbl pf { tyArgs := [], constArgs := [], traitArgs := [] } mainFn →
      ∃ (mainSpec : LFnSpec GF),
        ⊢ NaPool γt ⊤ -∗
          listSep (global_init_res T pc.env) prog.globals.entries -∗
          listSep (fn_init_res T pc.env) prog.functions.entries -∗
          ⌜∀ fnName func, prog.functions.get fnName = some func →
            ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ -∗
          listSep (vtable_init_res T pc.env) prog.vtables.entries -∗
          ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
            ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ -∗
          thread_count 1 -∗
          par_lock_count 0 -∗
          output_is .Stdout "" -∗
          output_is .Stderr "" -∗
          |={⊤}=>
            ⌜MainFnAbiOk mainFn⌝ ∗
            NaPool γt ⊤ ∗
            lfn_spec pc TermPost mainFn mainSpec ∗
            mainSpec.Pre γt [] ∗
            (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak))) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  llbc_poly_main_verify_io_step_lc (GF := GF) bundle prog hInit hsound horacle hpolyWf hexact hOracle hwide 0
    TermPost TermOk hTerm
    (fun {Hinv Hmem Hout Hts Hlk} γt pc tbl mainId mainName pf mainFn hbun hpr hst herr hsp hpf hget hinst =>
      let ⟨mainSpec, H⟩ :=
        @hWP Hinv Hmem Hout Hts Hlk γt pc tbl mainId mainName pf mainFn hbun hpr hst herr hsp hpf hget hinst
      ⟨mainSpec, by
        iintro _ Hpool Hglobs Hfuns Hfn_ptrs Hvts Hvt_ptrs Htc Hlk_cnt Hout0 Herr0
        iapply H $$ Hpool Hglobs Hfuns Hfn_ptrs Hvts Hvt_ptrs Htc Hlk_cnt Hout0 Herr0⟩)

/-- Closed `LLBCGF` polymorphic `main` I/O adequacy. -/
theorem llbc_poly_main_verify_io_step {T : Type} [Target T]
    (bundle : PolyBundle) (prog : Program)
    (hInit : prog.InitOk T = true)
    (hsound : MonoBundleSound T bundle prog)
    (horacle : OracleValid T prog bundle)
    (hpolyWf : BundlePolyTysWf T prog bundle)
    (hexact : ∀ declId, OracleDeclExactNonLegacy T prog bundle declId)
    (hOracle : OracleNoCycleStubs bundle)
    (hwide : Target.WidePtrWf T)
    (TermPost : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
      [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF], TerminationInfo → IProp LLBCGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
        [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS LLBCGF] [BasicMemGS T LLBCGF]
        [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (γt : LLBCThreadId) (pc : ProgCtx T)
        (tbl : MonoTables) (mainId : Nat) (mainName : FnName)
        (pf : PolyFunction) (mainFn : Function),
      pc.bundle = bundle →
      pc.env.prog = prog →
      (hpc_stdout : pc.env.stdout = .Stdout) →
      (hpc_stderr : pc.env.stderr = .Stderr) →
      MonoBundleSoundSpec T bundle prog tbl mainId mainName →
      findFun? bundle mainId = .ok pf →
      prog.functions.get mainName = some mainFn →
      FunInstFull T bundle prog tbl pf { tyArgs := [], constArgs := [], traitArgs := [] } mainFn →
      ∃ (mainSpec : LFnSpec LLBCGF),
        ⊢ NaPool γt ⊤ -∗
          listSep (global_init_res T pc.env) prog.globals.entries -∗
          listSep (fn_init_res T pc.env) prog.functions.entries -∗
          ⌜∀ fnName func, prog.functions.get fnName = some func →
            ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ -∗
          listSep (vtable_init_res T pc.env) prog.vtables.entries -∗
          ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
            ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ -∗
          thread_count 1 -∗
          par_lock_count 0 -∗
          output_is .Stdout "" -∗
          output_is .Stderr "" -∗
          |={⊤}=>
            ⌜MainFnAbiOk mainFn⌝ ∗
            NaPool γt ⊤ ∗
            lfn_spec pc TermPost mainFn mainSpec ∗
            mainSpec.Pre γt [] ∗
            (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak))) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  llbc_poly_main_verify_io_step_gen (GF := LLBCGF) bundle prog hInit hsound horacle hpolyWf hexact hOracle
    hwide TermPost TermOk hTerm hWP

end OpenParAdequacy

/-! ## Section 3: Universal-Oracle Polymorphic Adequacy -/

section UniversalOracleAdequacy

/-- Universal-oracle polymorphic LLBC adequacy with full concurrent I/O tracking and `numLC`
    later credits: for ANY `bundle` (`PolyBundle.IdsWf`) and ANY finalized layout
    `oracle : LayoutOracle` satisfying `OracleNoCycleStubs { bundle with oracle }` (true for
    every finalized oracle and decidable concretely) for which
    `monomorphizeWithOracle? T bundle oracle = .ok prog`, a single oracle-parametric verification
    proof `hVerify` yields `SafeStepsIO` on the monomorphized MiniRust machine. -/
theorem llbc_poly_verify_io_universal_oracle_lc {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF] [LLBCBasePreG GF]
    {T : Type} [Target T]
    (bundle : PolyBundle) (hids : PolyBundle.IdsWf bundle)
    (oracle : LayoutOracle) (prog : Program)
    (hmono : monomorphizeWithOracle? T bundle oracle = .ok prog)
    (hInit : prog.InitOk T = true)
    (horacle : OracleValid T (traitsStubProgram bundle) { bundle with oracle })
    (hpolyWf : BundlePolyTysWf T prog { bundle with oracle }.withFreshClosures)
    (hexact : ∀ declId, OracleDeclExactNonLegacy T prog { bundle with oracle }.withFreshClosures declId)
    (hOracle : OracleNoCycleStubs { bundle with oracle })
    (hfn_lt : prog.functions.entries.length < UInt32.size)
    (hvt_lt : prog.vtables.entries.length < UInt32.size)
    (hglob_lt : 1 + bundle.globals.foldl (fun m g => max m g.id) 0 + prog.globals.entries.length < UInt32.size)
    (hwide : Target.WidePtrWf T)
    (numLC : Nat)
    (TermPost : ∀ [InvGS GF] [OutputGS GF]
      [ThreadStatusGS GF] [ParLockGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hVerify : ∀ [InvGS GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (γt : LLBCThreadId) (pc : ProgCtx T)
        (tbl : MonoTables) (mainId : Nat) (mainName : FnName)
        (pf : PolyFunction) (mainFn : Function),
      pc.bundle = { bundle with oracle }.withFreshClosures →
      pc.env.prog = prog →
      (hpc_stdout : pc.env.stdout = .Stdout) →
      (hpc_stderr : pc.env.stderr = .Stderr) →
      MonoBundleSoundSpec T { bundle with oracle }.withFreshClosures prog tbl mainId mainName →
      findFun? { bundle with oracle }.withFreshClosures mainId = .ok pf →
      prog.functions.get mainName = some mainFn →
      FunInstFull T { bundle with oracle }.withFreshClosures prog tbl pf
        { tyArgs := [], constArgs := [], traitArgs := [] } mainFn →
      ∃ (mainSpec : LFnSpec GF),
        ⊢ £ numLC -∗
          NaPool γt ⊤ -∗
          listSep (global_init_res T pc.env) prog.globals.entries -∗
          listSep (fn_init_res T pc.env) prog.functions.entries -∗
          ⌜∀ fnName func, prog.functions.get fnName = some func →
            ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ -∗
          listSep (vtable_init_res T pc.env) prog.vtables.entries -∗
          ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
            ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ -∗
          thread_count 1 -∗
          par_lock_count 0 -∗
          output_is .Stdout "" -∗
          output_is .Stderr "" -∗
          |={⊤}=>
            ⌜MainFnAbiOk mainFn⌝ ∗
            NaPool γt ⊤ ∗
            lfn_spec pc TermPost mainFn mainSpec ∗
            mainSpec.Pre γt [] ∗
            (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak))) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  llbc_poly_main_verify_io_step_lc (GF := GF) { bundle with oracle }.withFreshClosures prog hInit
    (monomorphizeWithOracle?_sound_full hmono hids hOracle hfn_lt hvt_lt hglob_lt)
    (OracleValid.withFreshClosures (OracleValid.of_monomorphizeWithOracle? hmono horacle))
    hpolyWf hexact hOracle hwide numLC TermPost TermOk hTerm hVerify

/-- Universal-oracle polymorphic LLBC adequacy with full concurrent I/O tracking (`numLC := 0`,
    open `GF`). -/
theorem llbc_poly_verify_io_universal_oracle {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF] [LLBCBasePreG GF]
    {T : Type} [Target T]
    (bundle : PolyBundle) (hids : PolyBundle.IdsWf bundle)
    (oracle : LayoutOracle) (prog : Program)
    (hmono : monomorphizeWithOracle? T bundle oracle = .ok prog)
    (hInit : prog.InitOk T = true)
    (horacle : OracleValid T (traitsStubProgram bundle) { bundle with oracle })
    (hpolyWf : BundlePolyTysWf T prog { bundle with oracle }.withFreshClosures)
    (hexact : ∀ declId, OracleDeclExactNonLegacy T prog { bundle with oracle }.withFreshClosures declId)
    (hOracle : OracleNoCycleStubs { bundle with oracle })
    (hfn_lt : prog.functions.entries.length < UInt32.size)
    (hvt_lt : prog.vtables.entries.length < UInt32.size)
    (hglob_lt : 1 + bundle.globals.foldl (fun m g => max m g.id) 0 + prog.globals.entries.length < UInt32.size)
    (hwide : Target.WidePtrWf T)
    (TermPost : ∀ [InvGS GF] [OutputGS GF]
      [ThreadStatusGS GF] [ParLockGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hVerify : ∀ [InvGS GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (γt : LLBCThreadId) (pc : ProgCtx T)
        (tbl : MonoTables) (mainId : Nat) (mainName : FnName)
        (pf : PolyFunction) (mainFn : Function),
      pc.bundle = { bundle with oracle }.withFreshClosures →
      pc.env.prog = prog →
      (hpc_stdout : pc.env.stdout = .Stdout) →
      (hpc_stderr : pc.env.stderr = .Stderr) →
      MonoBundleSoundSpec T { bundle with oracle }.withFreshClosures prog tbl mainId mainName →
      findFun? { bundle with oracle }.withFreshClosures mainId = .ok pf →
      prog.functions.get mainName = some mainFn →
      FunInstFull T { bundle with oracle }.withFreshClosures prog tbl pf
        { tyArgs := [], constArgs := [], traitArgs := [] } mainFn →
      ∃ (mainSpec : LFnSpec GF),
        ⊢ NaPool γt ⊤ -∗
          listSep (global_init_res T pc.env) prog.globals.entries -∗
          listSep (fn_init_res T pc.env) prog.functions.entries -∗
          ⌜∀ fnName func, prog.functions.get fnName = some func →
            ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ -∗
          listSep (vtable_init_res T pc.env) prog.vtables.entries -∗
          ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
            ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ -∗
          thread_count 1 -∗
          par_lock_count 0 -∗
          output_is .Stdout "" -∗
          output_is .Stderr "" -∗
          |={⊤}=>
            ⌜MainFnAbiOk mainFn⌝ ∗
            NaPool γt ⊤ ∗
            lfn_spec pc TermPost mainFn mainSpec ∗
            mainSpec.Pre γt [] ∗
            (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak))) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  llbc_poly_verify_io_universal_oracle_lc (GF := GF) bundle hids oracle prog hmono hInit
    horacle hpolyWf hexact hOracle hfn_lt hvt_lt hglob_lt hwide 0 TermPost TermOk hTerm
    (fun {Hinv Hmem Hout Hts Hlk} γt pc tbl mainId mainName pf mainFn hbun hpr hst herr hsp hpf hget hinst =>
      let ⟨mainSpec, H⟩ :=
        @hVerify Hinv Hmem Hout Hts Hlk γt pc tbl mainId mainName pf mainFn hbun hpr hst herr hsp hpf hget hinst
      ⟨mainSpec, by
        iintro _ Hpool Hglobs Hfuns Hfn_ptrs Hvts Hvt_ptrs Htc Hlk_cnt Hout0 Herr0
        iapply H $$ Hpool Hglobs Hfuns Hfn_ptrs Hvts Hvt_ptrs Htc Hlk_cnt Hout0 Herr0⟩)

/-- Closed `LLBCGF` specialization of `llbc_poly_verify_io_universal_oracle`. -/
theorem llbc_poly_verify_io_universal_oracle_closed {T : Type} [Target T]
    (bundle : PolyBundle) (hids : PolyBundle.IdsWf bundle)
    (oracle : LayoutOracle) (prog : Program)
    (hmono : monomorphizeWithOracle? T bundle oracle = .ok prog)
    (hInit : prog.InitOk T = true)
    (horacle : OracleValid T (traitsStubProgram bundle) { bundle with oracle })
    (hpolyWf : BundlePolyTysWf T prog { bundle with oracle }.withFreshClosures)
    (hexact : ∀ declId, OracleDeclExactNonLegacy T prog { bundle with oracle }.withFreshClosures declId)
    (hOracle : OracleNoCycleStubs { bundle with oracle })
    (hfn_lt : prog.functions.entries.length < UInt32.size)
    (hvt_lt : prog.vtables.entries.length < UInt32.size)
    (hglob_lt : 1 + bundle.globals.foldl (fun m g => max m g.id) 0 + prog.globals.entries.length < UInt32.size)
    (hwide : Target.WidePtrWf T)
    (TermPost : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
      [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF], TerminationInfo → IProp LLBCGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
        [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hVerify : ∀ [InvGS LLBCGF] [BasicMemGS T LLBCGF]
        [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (γt : LLBCThreadId) (pc : ProgCtx T)
        (tbl : MonoTables) (mainId : Nat) (mainName : FnName)
        (pf : PolyFunction) (mainFn : Function),
      pc.bundle = { bundle with oracle }.withFreshClosures →
      pc.env.prog = prog →
      (hpc_stdout : pc.env.stdout = .Stdout) →
      (hpc_stderr : pc.env.stderr = .Stderr) →
      MonoBundleSoundSpec T { bundle with oracle }.withFreshClosures prog tbl mainId mainName →
      findFun? { bundle with oracle }.withFreshClosures mainId = .ok pf →
      prog.functions.get mainName = some mainFn →
      FunInstFull T { bundle with oracle }.withFreshClosures prog tbl pf
        { tyArgs := [], constArgs := [], traitArgs := [] } mainFn →
      ∃ (mainSpec : LFnSpec LLBCGF),
        ⊢ NaPool γt ⊤ -∗
          listSep (global_init_res T pc.env) prog.globals.entries -∗
          listSep (fn_init_res T pc.env) prog.functions.entries -∗
          ⌜∀ fnName func, prog.functions.get fnName = some func →
            ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ -∗
          listSep (vtable_init_res T pc.env) prog.vtables.entries -∗
          ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
            ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ -∗
          thread_count 1 -∗
          par_lock_count 0 -∗
          output_is .Stdout "" -∗
          output_is .Stderr "" -∗
          |={⊤}=>
            ⌜MainFnAbiOk mainFn⌝ ∗
            NaPool γt ⊤ ∗
            lfn_spec pc TermPost mainFn mainSpec ∗
            mainSpec.Pre γt [] ∗
            (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak))) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  llbc_poly_verify_io_universal_oracle (GF := LLBCGF) bundle hids oracle prog hmono hInit
    horacle hpolyWf hexact hOracle hfn_lt hvt_lt hglob_lt hwide TermPost TermOk hTerm hVerify

/-- Open-functor non-I/O universal-oracle polymorphic LLBC adequacy into
    `Machine.TermOkModLeakAndDeadlock`. -/
theorem llbc_poly_verify_universal_oracle {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF] [LLBCBasePreG GF]
    {T : Type} [Target T]
    (bundle : PolyBundle) (hids : PolyBundle.IdsWf bundle)
    (oracle : LayoutOracle) (prog : Program)
    (hmono : monomorphizeWithOracle? T bundle oracle = .ok prog)
    (hInit : prog.InitOk T = true)
    (horacle : OracleValid T (traitsStubProgram bundle) { bundle with oracle })
    (hpolyWf : BundlePolyTysWf T prog { bundle with oracle }.withFreshClosures)
    (hexact : ∀ declId, OracleDeclExactNonLegacy T prog { bundle with oracle }.withFreshClosures declId)
    (hOracle : OracleNoCycleStubs { bundle with oracle })
    (hfn_lt : prog.functions.entries.length < UInt32.size)
    (hvt_lt : prog.vtables.entries.length < UInt32.size)
    (hglob_lt : 1 + bundle.globals.foldl (fun m g => max m g.id) 0 + prog.globals.entries.length < UInt32.size)
    (hwide : Target.WidePtrWf T)
    (hVerify : ∀ [InvGS GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (γt : LLBCThreadId) (pc : ProgCtx T)
        (tbl : MonoTables) (mainId : Nat) (mainName : FnName)
        (pf : PolyFunction) (mainFn : Function),
      pc.bundle = { bundle with oracle }.withFreshClosures →
      pc.env.prog = prog →
      (hpc_stdout : pc.env.stdout = .Stdout) →
      (hpc_stderr : pc.env.stderr = .Stderr) →
      MonoBundleSoundSpec T { bundle with oracle }.withFreshClosures prog tbl mainId mainName →
      findFun? { bundle with oracle }.withFreshClosures mainId = .ok pf →
      prog.functions.get mainName = some mainFn →
      FunInstFull T { bundle with oracle }.withFreshClosures prog tbl pf
        { tyArgs := [], constArgs := [], traitArgs := [] } mainFn →
      ∃ (mainSpec : LFnSpec GF),
        ⊢ NaPool γt ⊤ -∗
          listSep (global_init_res T pc.env) prog.globals.entries -∗
          listSep (fn_init_res T pc.env) prog.functions.entries -∗
          ⌜∀ fnName func, prog.functions.get fnName = some func →
            ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ -∗
          listSep (vtable_init_res T pc.env) prog.vtables.entries -∗
          ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
            ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ -∗
          thread_count 1 -∗
          par_lock_count 0 -∗
          |={⊤}=>
            ⌜MainFnAbiOk mainFn⌝ ∗
            NaPool γt ⊤ ∗
            lfn_spec pc (TermOkModLeakAndDeadlockPost (GF := GF)) mainFn mainSpec ∗
            mainSpec.Pre γt [] ∗
            (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=>
              iprop(TermOkModLeakAndDeadlockPost (GF := GF) .MachineStop ∧
                TermOkModLeakAndDeadlockPost (GF := GF) .MemoryLeak))) :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeakAndDeadlock
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  SafeStepsIO.toSafeSteps <|
    llbc_poly_verify_io_universal_oracle (GF := GF) bundle hids oracle prog hmono hInit
      horacle hpolyWf hexact hOracle hfn_lt hvt_lt hglob_lt hwide
      (fun {_ _ _ _} => TermOkModLeakAndDeadlockPost (GF := GF))
      (fun info _ _ => Machine.TermOkModLeakAndDeadlock info)
      (fun info _ _ => by
        unfold TermOkModLeakAndDeadlockPost
        iintro ⟨_, %h⟩; imodintro; ipureintro; exact h)
      (fun {Hinv Hmem Hout Hts Hlk} γt pc tbl mainId mainName pf mainFn hbun hpr hst herr hsp hpf hget hinst =>
        let ⟨mainSpec, H⟩ :=
          @hVerify Hinv Hmem Hout Hts Hlk γt pc tbl mainId mainName pf mainFn hbun hpr hst herr hsp hpf hget hinst
        ⟨mainSpec, by
          iintro Hpool Hglobs Hfuns Hfn_ptrs Hvts Hvt_ptrs Htc Hlk_cnt _ _
          iapply H $$ Hpool Hglobs Hfuns Hfn_ptrs Hvts Hvt_ptrs Htc Hlk_cnt⟩)

/-- Closed `LLBCGF` non-I/O universal-oracle polymorphic LLBC adequacy into
    `Machine.TermOkModLeakAndDeadlock`. -/
theorem llbc_poly_verify_universal_oracle_closed {T : Type} [Target T]
    (bundle : PolyBundle) (hids : PolyBundle.IdsWf bundle)
    (oracle : LayoutOracle) (prog : Program)
    (hmono : monomorphizeWithOracle? T bundle oracle = .ok prog)
    (hInit : prog.InitOk T = true)
    (horacle : OracleValid T (traitsStubProgram bundle) { bundle with oracle })
    (hpolyWf : BundlePolyTysWf T prog { bundle with oracle }.withFreshClosures)
    (hexact : ∀ declId, OracleDeclExactNonLegacy T prog { bundle with oracle }.withFreshClosures declId)
    (hOracle : OracleNoCycleStubs { bundle with oracle })
    (hfn_lt : prog.functions.entries.length < UInt32.size)
    (hvt_lt : prog.vtables.entries.length < UInt32.size)
    (hglob_lt : 1 + bundle.globals.foldl (fun m g => max m g.id) 0 + prog.globals.entries.length < UInt32.size)
    (hwide : Target.WidePtrWf T)
    (hVerify : ∀ [InvGS LLBCGF] [BasicMemGS T LLBCGF]
        [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (γt : LLBCThreadId) (pc : ProgCtx T)
        (tbl : MonoTables) (mainId : Nat) (mainName : FnName)
        (pf : PolyFunction) (mainFn : Function),
      pc.bundle = { bundle with oracle }.withFreshClosures →
      pc.env.prog = prog →
      (hpc_stdout : pc.env.stdout = .Stdout) →
      (hpc_stderr : pc.env.stderr = .Stderr) →
      MonoBundleSoundSpec T { bundle with oracle }.withFreshClosures prog tbl mainId mainName →
      findFun? { bundle with oracle }.withFreshClosures mainId = .ok pf →
      prog.functions.get mainName = some mainFn →
      FunInstFull T { bundle with oracle }.withFreshClosures prog tbl pf
        { tyArgs := [], constArgs := [], traitArgs := [] } mainFn →
      ∃ (mainSpec : LFnSpec LLBCGF),
        ⊢ NaPool γt ⊤ -∗
          listSep (global_init_res T pc.env) prog.globals.entries -∗
          listSep (fn_init_res T pc.env) prog.functions.entries -∗
          ⌜∀ fnName func, prog.functions.get fnName = some func →
            ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ -∗
          listSep (vtable_init_res T pc.env) prog.vtables.entries -∗
          ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
            ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ -∗
          thread_count 1 -∗
          par_lock_count 0 -∗
          |={⊤}=>
            ⌜MainFnAbiOk mainFn⌝ ∗
            NaPool γt ⊤ ∗
            lfn_spec pc (TermOkModLeakAndDeadlockPost (GF := LLBCGF)) mainFn mainSpec ∗
            mainSpec.Pre γt [] ∗
            (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=>
              iprop(TermOkModLeakAndDeadlockPost (GF := LLBCGF) .MachineStop ∧
                TermOkModLeakAndDeadlockPost (GF := LLBCGF) .MemoryLeak))) :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeakAndDeadlock
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  llbc_poly_verify_universal_oracle (GF := LLBCGF) bundle hids oracle prog hmono hInit
    horacle hpolyWf hexact hOracle hfn_lt hvt_lt hglob_lt hwide hVerify

/-- Direct corollary for `monomorphize? T bundle fuel = .ok prog` with `numLC` later credits,
    discharging `MonoBundleSound` and `OracleValid` via `monomorphize?_sound_full` and
    `OracleValid.of_monomorphize?`. -/
theorem llbc_poly_verify_io_monomorphize?_lc {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF] [LLBCBasePreG GF]
    {T : Type} [Target T]
    (bundle : PolyBundle) (hids : PolyBundle.IdsWf bundle)
    (fuel : Nat) (prog : Program)
    (hmono : monomorphize? T bundle fuel = .ok prog)
    (hInit : prog.InitOk T = true)
    (horacle : OracleValid T (traitsStubProgram bundle) bundle)
    (hpolyWf : BundlePolyTysWf T prog bundle.withFreshClosures)
    (hexact : ∀ declId, OracleDeclExactNonLegacy T prog bundle.withFreshClosures declId)
    (hOracle : OracleNoCycleStubs bundle)
    (hfn_lt : prog.functions.entries.length < UInt32.size)
    (hvt_lt : prog.vtables.entries.length < UInt32.size)
    (hglob_lt : 1 + bundle.globals.foldl (fun m g => max m g.id) 0 + prog.globals.entries.length < UInt32.size)
    (hwide : Target.WidePtrWf T)
    (numLC : Nat)
    (TermPost : ∀ [InvGS GF] [OutputGS GF]
      [ThreadStatusGS GF] [ParLockGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hVerify : ∀ [InvGS GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (γt : LLBCThreadId) (pc : ProgCtx T)
        (tbl : MonoTables) (mainId : Nat) (mainName : FnName)
        (pf : PolyFunction) (mainFn : Function),
      pc.bundle = bundle.withFreshClosures →
      pc.env.prog = prog →
      (hpc_stdout : pc.env.stdout = .Stdout) →
      (hpc_stderr : pc.env.stderr = .Stderr) →
      MonoBundleSoundSpec T bundle.withFreshClosures prog tbl mainId mainName →
      findFun? bundle.withFreshClosures mainId = .ok pf →
      prog.functions.get mainName = some mainFn →
      FunInstFull T bundle.withFreshClosures prog tbl pf { tyArgs := [], constArgs := [], traitArgs := [] } mainFn →
      ∃ (mainSpec : LFnSpec GF),
        ⊢ £ numLC -∗
          NaPool γt ⊤ -∗
          listSep (global_init_res T pc.env) prog.globals.entries -∗
          listSep (fn_init_res T pc.env) prog.functions.entries -∗
          ⌜∀ fnName func, prog.functions.get fnName = some func →
            ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ -∗
          listSep (vtable_init_res T pc.env) prog.vtables.entries -∗
          ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
            ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ -∗
          thread_count 1 -∗
          par_lock_count 0 -∗
          output_is .Stdout "" -∗
          output_is .Stderr "" -∗
          |={⊤}=>
            ⌜MainFnAbiOk mainFn⌝ ∗
            NaPool γt ⊤ ∗
            lfn_spec pc TermPost mainFn mainSpec ∗
            mainSpec.Pre γt [] ∗
            (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak))) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  llbc_poly_main_verify_io_step_lc (GF := GF) bundle.withFreshClosures prog hInit
    (monomorphize?_sound_full hmono hids hOracle hfn_lt hvt_lt hglob_lt)
    (OracleValid.withFreshClosures (OracleValid.of_monomorphize? hmono horacle))
    hpolyWf hexact hOracle hwide numLC TermPost TermOk hTerm hVerify

/-- Direct corollary for `monomorphize? T bundle fuel = .ok prog` (`numLC := 0`, open `GF`). -/
theorem llbc_poly_verify_io_monomorphize? {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF] [LLBCBasePreG GF]
    {T : Type} [Target T]
    (bundle : PolyBundle) (hids : PolyBundle.IdsWf bundle)
    (fuel : Nat) (prog : Program)
    (hmono : monomorphize? T bundle fuel = .ok prog)
    (hInit : prog.InitOk T = true)
    (horacle : OracleValid T (traitsStubProgram bundle) bundle)
    (hpolyWf : BundlePolyTysWf T prog bundle.withFreshClosures)
    (hexact : ∀ declId, OracleDeclExactNonLegacy T prog bundle.withFreshClosures declId)
    (hOracle : OracleNoCycleStubs bundle)
    (hfn_lt : prog.functions.entries.length < UInt32.size)
    (hvt_lt : prog.vtables.entries.length < UInt32.size)
    (hglob_lt : 1 + bundle.globals.foldl (fun m g => max m g.id) 0 + prog.globals.entries.length < UInt32.size)
    (hwide : Target.WidePtrWf T)
    (TermPost : ∀ [InvGS GF] [OutputGS GF]
      [ThreadStatusGS GF] [ParLockGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hVerify : ∀ [InvGS GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (γt : LLBCThreadId) (pc : ProgCtx T)
        (tbl : MonoTables) (mainId : Nat) (mainName : FnName)
        (pf : PolyFunction) (mainFn : Function),
      pc.bundle = bundle.withFreshClosures →
      pc.env.prog = prog →
      (hpc_stdout : pc.env.stdout = .Stdout) →
      (hpc_stderr : pc.env.stderr = .Stderr) →
      MonoBundleSoundSpec T bundle.withFreshClosures prog tbl mainId mainName →
      findFun? bundle.withFreshClosures mainId = .ok pf →
      prog.functions.get mainName = some mainFn →
      FunInstFull T bundle.withFreshClosures prog tbl pf { tyArgs := [], constArgs := [], traitArgs := [] } mainFn →
      ∃ (mainSpec : LFnSpec GF),
        ⊢ NaPool γt ⊤ -∗
          listSep (global_init_res T pc.env) prog.globals.entries -∗
          listSep (fn_init_res T pc.env) prog.functions.entries -∗
          ⌜∀ fnName func, prog.functions.get fnName = some func →
            ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ -∗
          listSep (vtable_init_res T pc.env) prog.vtables.entries -∗
          ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
            ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ -∗
          thread_count 1 -∗
          par_lock_count 0 -∗
          output_is .Stdout "" -∗
          output_is .Stderr "" -∗
          |={⊤}=>
            ⌜MainFnAbiOk mainFn⌝ ∗
            NaPool γt ⊤ ∗
            lfn_spec pc TermPost mainFn mainSpec ∗
            mainSpec.Pre γt [] ∗
            (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak))) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  llbc_poly_verify_io_monomorphize?_lc (GF := GF) bundle hids fuel prog hmono hInit
    horacle hpolyWf hexact hOracle hfn_lt hvt_lt hglob_lt hwide 0 TermPost TermOk hTerm
    (fun {Hinv Hmem Hout Hts Hlk} γt pc tbl mainId mainName pf mainFn hbun hpr hst herr hsp hpf hget hinst =>
      let ⟨mainSpec, H⟩ :=
        @hVerify Hinv Hmem Hout Hts Hlk γt pc tbl mainId mainName pf mainFn hbun hpr hst herr hsp hpf hget hinst
      ⟨mainSpec, by
        iintro _ Hpool Hglobs Hfuns Hfn_ptrs Hvts Hvt_ptrs Htc Hlk_cnt Hout0 Herr0
        iapply H $$ Hpool Hglobs Hfuns Hfn_ptrs Hvts Hvt_ptrs Htc Hlk_cnt Hout0 Herr0⟩)

end UniversalOracleAdequacy

end LLBC
