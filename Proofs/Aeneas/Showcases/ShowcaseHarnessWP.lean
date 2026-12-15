/-
  Wave-5B Shared Showcase Harness & Whole-Program IO Adequacy Helpers
  (`Aeneas.Showcases.ShowcaseHarnessWP`, companion to `M80..M83`).

  Crate-independent (`0` `import_llbc`) verification helpers shared across all 4 real-Rust
  Charon showcases (`PureBorrowsAndEnumLoops`, `GenericBorrowMatrix`, `VecAndRecursiveTree`,
  `CellArcSpinMutexCrate`):
  1. Zero-generic `ValidHiInst` -> `HiInstCtx.empty` / empty `MonoEnv` bridge
     (`validHiInst_monoEnv_empty_of_zeroGen`).
  2. Crate-parametric operational `lfn_spec` / `lfn_wp` proof for `import_llbc`'s synthesized
     2-BB foreign harness shim `extern "C" fn minirust_print(x: u64)` (`MinirustPrintU64ShimCert`,
     `minirustPrintShim_lfn_spec`, `mkShowcaseMinirustPrintExternFunCharon`).
  3. Whole-program `PrintE` + `output_agree` -> `aeneasTermPost` adequacy closers
     (`output_is_to_aeneasTermPost_exit`, `wpWith_printStdout_aeneasTermPost`,
     `wpWith_eq_printStdout_aeneasTermPost`, `wp_to_aeneasTermPost_exit`).
-/
import Proofs.Aeneas.LinkedCrate
import Proofs.Aeneas.AeneasAdequacy
import Proofs.Aeneas.Stdlib.ShowcaseStdlibAdapters
import Proofs.LLBC.StmtWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Showcases

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open _root_.MiniRust.LLBC.Reg
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree
open _root_.Aeneas.IrisWP

/-! ## Section 1: Zero-Generic `ValidHiInst` -> Empty `MonoEnv` Bridge -/

section ZeroGenericValidHiInst

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Any `ValidHiInst` of a zero-generic `FunDecl` (`numTypes = 0`, `numConsts = 0`,
    `numTraitClauses = 0`) has `hvalid.hκ = HiInstCtx.empty`. -/
theorem validHiInst_eq_empty_of_zeroGen
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hnt : fd.generics.numTypes = 0)
    (hnc : fd.generics.numConsts = 0)
    (hntr : fd.generics.numTraitClauses = 0)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) :
    hvalid.hκ = HiInstCtx.empty := by
  have ht : hvalid.hκ.hiTyArgs = [] :=
    List.eq_nil_of_length_eq_zero (hvalid.arityTypes.trans hnt)
  have hc : hvalid.hκ.constArgs = [] :=
    List.eq_nil_of_length_eq_zero (hvalid.arityConsts.trans hnc)
  have htr : hvalid.hκ.traitArgs = [] :=
    List.eq_nil_of_length_eq_zero (hvalid.arityTraits.trans hntr)
  cases hκ_eq : hvalid.hκ with
  | mk tys cs trs =>
    rw [hκ_eq] at ht hc htr
    dsimp only at ht hc htr
    subst ht hc htr
    rfl

/-- Any `ValidHiInst` of a zero-generic `FunDecl` erases to `{ tyArgs := [], constArgs := [], traitArgs := [] }`. -/
theorem validHiInst_monoEnv_empty_of_zeroGen
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hnt : fd.generics.numTypes = 0)
    (hnc : fd.generics.numConsts = 0)
    (hntr : fd.generics.numTraitClauses = 0)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) :
    hvalid.hκ.monoEnv = { tyArgs := [], constArgs := [], traitArgs := [] } := by
  rw [validHiInst_eq_empty_of_zeroGen hnt hnc hntr hvalid]
  rfl

end ZeroGenericValidHiInst

/-! ## Section 2: Crate-Parametric `extern "C" fn minirust_print(x: u64)` Operational WP -/

section MinirustPrintHarnessWP

abbrev harnessU64Ty : MiniRust.Ty := .Int ⟨.Unsigned, ⟨8⟩⟩
abbrev harnessSz0 : Size := Size.ZERO
abbrev harnessAl1 : Align := Align.ONE
abbrev harnessSz8 : Size := ⟨8⟩
abbrev harnessAl8 : Align := ⟨3⟩

def minirustPrintShimBb0 : BasicBlock :=
  { statements := [.Validate (.Local ⟨mkName 1⟩) true]
    terminator := .Intrinsic .PrintStdout [.Load (.Local ⟨mkName 1⟩)] (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩)
    kind := .Regular }

def minirustPrintShimBb1 : BasicBlock :=
  { statements := []
    terminator := .Return
    kind := .Regular }

/-- Syntactic certificate that `mfn` is the 2-basic-block foreign harness shim synthesized by
    `import_llbc (allowHarnessIntrinsics := true)` for `extern "C" fn minirust_print(x: u64)`.
    Every field discharges by `rfl` / `aeneas_kernel_rfl` on concrete imported crates. -/
structure MinirustPrintU64ShimCert (mfn : MiniRust.Function) : Prop where
  hstart : mfn.start = ⟨mkName 0⟩
  hret   : mfn.ret = ⟨mkName 0⟩
  hargs  : mfn.args = [⟨mkName 1⟩]
  hloc0  : mfn.locals.get ⟨mkName 0⟩ = some MiniRust.unitTy
  hloc1  : mfn.locals.get ⟨mkName 1⟩ = some harnessU64Ty
  hbb0   : mfn.blocks.get ⟨mkName 0⟩ = some minirustPrintShimBb0
  hbb1   : mfn.blocks.get ⟨mkName 1⟩ = some minirustPrintShimBb1

theorem harness_widePtrWf : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf
  rfl

private theorem harness_u64_layout :
    harnessU64Ty.layout? X86_64 = some (.Sized harnessSz8 harnessAl8) := rfl

private theorem harness_unit_layout :
    MiniRust.unitTy.layout? X86_64 = some (.Sized harnessSz0 harnessAl1) := rfl

private theorem harness_u64_noSafePtrs : harnessU64Ty.hasNoSafePtrs = true := by cbv

private theorem harness_unit_noSafePtrs : MiniRust.unitTy.hasNoSafePtrs = true := by cbv

private theorem harness_u64_wf (prog : MiniRust.Program) : harnessU64Ty.Wf X86_64 prog :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 prog harnessU64Ty 8 rfl

private theorem harness_unit_wf (prog : MiniRust.Program) : MiniRust.unitTy.Wf X86_64 prog :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 prog MiniRust.unitTy 8 rfl

private abbrev harnessStackPlace (id : AllocId) (ba : Int) : MrPlace := stackPlace id ba

private theorem harness_stackPlace_widen_eq (id : AllocId) (ba : Int) :
    ({ ptr := (⟨ba, some (id, ())⟩ : ThinPointer (BasicProvenance Unit)).widen none,
       aligned := true } : MrPlace) = harnessStackPlace id ba := rfl

private theorem harness_localPlace_of_allocInfo {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (fr : StackFrame (BasicMem X86_64)) (locIdx : Nat) (id : AllocId) (ba : Int)
    (ty : MiniRust.Ty) (sz : Size) (al : Align)
    (hfty : fr.func.locals.get ⟨mkName locIdx⟩ = some ty)
    (hloc : fr.locals.get ⟨mkName locIdx⟩ = some ⟨ba, some (id, ())⟩) :
    alloc_info (T := X86_64) id .Stack ba sz al ⊢@{IProp GF}
      localPlace X86_64 fr locIdx id ba ty sz al := by
  unfold localPlace
  iintro H
  isplitr
  · ipureintro; exact ⟨hfty, hloc⟩
  · iexact H

private theorem u64_val_eq_ofNat_toNat (x : U64) : x.val = Int.ofNat x.toNat := rfl

/-- Crate-parametric `lfn_spec` verification of `extern "C" fn minirust_print(x: u64)` against
    `ShowcaseStdlibAdapters.minirustPrintLFnSpec`. -/
theorem minirustPrintShim_lfn_spec {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF)
    (mfn : MiniRust.Function) (hcert : MinirustPrintU64ShimCert mfn)
    (x : U64) (s : String) :
    ⊢@{IProp GF} lfn_spec pc TermPost mfn (minirustPrintLFnSpec pc.env.stdout x s) := by
  let κ0 : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
  unfold lfn_spec
  imodintro
  iapply (lfn_wp_of_LCfgWP κ0 TermPost mfn (minirustPrintLFnSpec pc.env.stdout x s))
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty st up
  iintro %hp Hpre Hret_fr Hargs_fr HdstU Hcont
  iunfold minirustPrintLFnSpec at Hpre
  icases Hpre with ⟨%hargs, Hout⟩
  rcases hp with ⟨rfl, hret_ty, hfn, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsorted⟩
  have hret_eq : callee_ret_ty = MiniRust.unitTy := by
    rw [hcert.hret, hcert.hloc0] at hret_ty
    exact (Option.some.inj hret_ty).symm
  subst hret_eq hargs
  irevert Hargs_fr; rw [u64_val_eq_ofNat_toNat x]; iintro Hargs_fr
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen2
  · iunfold live_frame_ret_pts at Hret_fr
    icases Hret_fr with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    change some (LayoutStrategy.Sized harnessSz0 harnessAl1) = some (LayoutStrategy.Sized sz0 al0) at hlay0
    cases hlay0
    rw [hcert.hret, hcert.hargs] at hperm
    irevert Hargs_fr
    rw [hcert.hargs, live_frame_args_pts]
    simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
    iintro ⟨Harg1, _⟩
    iunfold live_frame_arg_pts at Harg1
    icases Harg1 with ⟨%id1, %sz1, %al1, %aty1, %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    have haty1 : aty1 = harnessU64Ty := by
      rw [hfn, hcert.hloc1] at hfty1
      exact (Option.some.inj hfty1).symm
    subst haty1
    rw [harness_u64_layout] at hlay1
    cases hlay1
    rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1; subst hprov1
    rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0; subst hprov0
    have hget1 : callee_fr.locals.get ⟨mkName 1⟩ = some ⟨ba1, some (id1, ())⟩ :=
      LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hget0 : callee_fr.locals.get ⟨mkName 0⟩ = some ⟨ba0, some (id0, ())⟩ :=
      LLBC.IrisExt.specMap_get_of_sorted_mem hsorted (hperm.mem_iff.mpr (by simp))
    have hfty1' : callee_fr.func.locals.get ⟨mkName 1⟩ = some harnessU64Ty := by
      rw [hfn]; exact hcert.hloc1
    have hfty0' : callee_fr.func.locals.get ⟨mkName 0⟩ = some MiniRust.unitTy := by
      rw [hfn]; exact hcert.hloc0
    have Hlp1 := harness_localPlace_of_allocInfo (GF := GF) callee_fr 1 id1 ba1
      harnessU64Ty harnessSz8 harnessAl8 hfty1' hget1
    have hbb0 : callee_fr.func.blocks.get callee_fr.next_block = some minirustPrintShimBb0 := by
      rw [hfn, hnb, hcert.hstart]; exact hcert.hbb0
    have hne0 : (callee_fr.next_stmt == minirustPrintShimBb0.statements.len) = false := by
      rw [hns]; rfl
    have hstmt0 : minirustPrintShimBb0.statements.indexAtM callee_fr.next_stmt =
        .ret (.Validate (.Local ⟨mkName 1⟩) true) := by
      rw [hns]; rfl
    let RestPrint : IProp GF := iprop(
      stackSlotTok X86_64 id0 .Stack ba0 harnessSz0 harnessAl1 ∗
      stackSlotTok X86_64 id1 .Stack ba1 harnessSz8 harnessAl8 ∗
      live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        (minirustPrintLFnSpec pc.env.stdout x s).Post γt ret_val -∗
        NaPool γt F -∗
        live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val MiniRust.unitTy -∗
        threadWP pc.env TermPost tid caller_th'))
    irevert Hp1; dsimp only; rw [harness_stackPlace_widen_eq]; iintro Hp1
    irevert Hun0; rw [harness_stackPlace_widen_eq]; iintro Hun0
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp]
    iapply (LCfgWP_stmt κ0 γt γf TermPost tid (fun _ _ => iprop(False))
      (callers ++ [caller_fr]) callee_fr up minirustPrintShimBb0
      (.Validate (.Local ⟨mkName 1⟩) true) hbb0 hne0 hstmt0)
    inext
    have Hval_step :
        iprop(live_place_pts X86_64 pc.env (harnessStackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) harnessU64Ty ∗
          output_is pc.env.stdout s ∗
          live_place_pts_uninit X86_64 pc.env (harnessStackPlace id0 ba0) (.own 1) MiniRust.unitTy ∗
          RestPrint) ⊢@{IProp GF}
        LStmtWP κ0 γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid ⊤ F F
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
          (.Validate (.Local ⟨mkName 1⟩) true)
          (fun th1 => iprop(∃ init1 fr1,
            ⌜th1.stack = init1 ++ [fr1] ∧ th1.state = .Enabled⌝ ∗
            LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False))
              { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] })) := by
      refine lstmt_validate_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid
        { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
        (.Local ⟨mkName 1⟩) true _ _ ?_
      iintro ⟨Hp1, Hout, Hun0, Htok0, Htok1, HdstU, Hcont⟩
      icases stackSlotTok_extract_info id1 .Stack ba1 harnessSz8 harnessAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
      ihave #Hlp1_val := Hlp1 $$ Hinfo1
      ihave Hpl1 := lplace_local κ0 γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid
        { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }
        callee_fr 1 id1 ba1 harnessU64Ty harnessSz8 harnessAl8
        (Thread.curFrame_append_singleton (callers ++ [caller_fr]) callee_fr .Enabled up) $$ Hlp1_val
      iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid) $$
        [Hp1 Hout Hun0 Htok0 Htok1 HdstU Hcont] Hpl1
      iintro %p_v %ty_v ⟨%hp_v, %hty_v⟩; subst hp_v hty_v
      iexists (.Int (Int.ofNat x.toNat))
      isplitr
      · ipureintro
        exact ⟨harness_u64_wf pc.env.prog, harness_widePtrWf, harness_u64_noSafePtrs,
          callers ++ [caller_fr], callee_fr, rfl⟩
      isplitl [Hp1]; · dsimp only [harnessStackPlace]; iexact Hp1
      iintro Hp1; irevert Hp1; dsimp only; iintro Hp1
      iexists callers ++ [caller_fr], callee_fr
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      let fr1 : StackFrame (BasicMem X86_64) := { callee_fr with next_stmt := callee_fr.next_stmt + 1 }
      have heq0_1 : (fr1.next_stmt == minirustPrintShimBb0.statements.len) = true := by
        dsimp only [fr1]; rw [hns]; rfl
      iapply (lcfg_intrinsic_printStdout harness_widePtrWf κ0 γt γf TermPost tid (fun _ _ => iprop(False))
        (callers ++ [caller_fr]) fr1 up minirustPrintShimBb0
        [.Load (.Local ⟨mkName 1⟩)] (.Local ⟨mkName 0⟩) ⟨mkName 1⟩
        hbb0 heq0_1 rfl (harness_unit_wf pc.env.prog) s
        iprop(output_is pc.env.stdout s ∗
          live_place_pts_uninit X86_64 pc.env (harnessStackPlace id0 ba0) (.own 1) MiniRust.unitTy ∗
          live_place_pts X86_64 pc.env (harnessStackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) harnessU64Ty ∗
          RestPrint))
      · iintro ⟨Hout, Hun0, Hp1, Htok0, Htok1, HdstU, Hcont⟩
        icases stackSlotTok_extract_info id1 .Stack ba1 harnessSz8 harnessAl8 $$ Htok1 with ⟨Htok1, #Hinfo1'⟩
        icases stackSlotTok_extract_info id0 .Stack ba0 harnessSz0 harnessAl1 $$ Htok0 with ⟨Htok0, #Hinfo0'⟩
        ihave #Hlp1_fr1 := harness_localPlace_of_allocInfo fr1 1 id1 ba1 harnessU64Ty harnessSz8 harnessAl8 hfty1' hget1 $$ Hinfo1'
        ihave #Hlp0_fr1 := harness_localPlace_of_allocInfo fr1 0 id0 ba0 MiniRust.unitTy harnessSz0 harnessAl1 hfty0' hget0 $$ Hinfo0'
        let th1 : Thread (BasicMem X86_64) :=
          { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up }
        ihave Hpl0 := lplace_local κ0 γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid
          th1 fr1 0 id0 ba0 MiniRust.unitTy harnessSz0 harnessAl1
          (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up) $$ Hlp0_fr1
        iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid) $$
          [Hout Hun0 Hp1 Htok0 Htok1 HdstU Hcont] Hpl0
        iintro %rp %rt ⟨%hrp, %hrt⟩; subst hrp hrt
        ihave Hlv1 := lval_load_local_noSafePtrs_live κ0 γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid
          (F := F) th1 fr1 1 id1 ba1 harnessU64Ty harnessSz8 harnessAl8 (.own 1) (.Int (Int.ofNat x.toNat))
          (Thread.curFrame_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up)
          (harness_u64_wf pc.env.prog) harness_u64_noSafePtrs $$ Hlp1_fr1 Hp1
        iapply (LValTypedListWP_cons κ0 γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid
          (F₁ := F) (F₂ := F) (F₃ := F) _ _ _ _
          iprop(LValWP κ0 γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid ⊤ F F th1
              (.Load (.Local ⟨mkName 1⟩))
              (fun mv mty => iprop(⌜mv = .Int (Int.ofNat x.toNat) ∧ mty = harnessU64Ty⌝ ∗
                live_place_pts X86_64 pc.env (harnessStackPlace id1 ba1) (.own 1) (.Int (Int.ofNat x.toNat)) harnessU64Ty)) ∗
            output_is pc.env.stdout s ∗
            live_place_pts_uninit X86_64 pc.env (harnessStackPlace id0 ba0) (.own 1) MiniRust.unitTy ∗
            RestPrint) ?_)
        · iintro ⟨Hlv1, Hout, Hun0, Htok0, Htok1, HdstU, Hcont⟩
          iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid) $$
            [Hout Hun0 Htok0 Htok1 HdstU Hcont] Hlv1
          iintro %mv %mty ⟨⟨%hmv, %hmty⟩, Hp1⟩; subst hmv hmty
          ihave Hnil := LValTypedListWP_nil κ0 γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (F := F) th1 $$ []
          · itrivial
          iapply (LValTypedListWP_wand κ0 γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid) $$
            [Hout Hun0 Hp1 Htok0 Htok1 HdstU Hcont] Hnil
          iintro %evalArgs %heval; subst heval
          isplitr
          · ipureintro
            refine ⟨rfl, fun p hp => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
            subst hp; exact Or.inl ⟨Int.ofNat x.toNat, rfl⟩
          isplitl [Hout]; · iexact Hout
          isplitl [Hun0]; · iexact Hun0
          iintro %th4 %hjmp Hout' Hret_pts
          have hth4_eq : th4 =
              { stack := (callers ++ [caller_fr]) ++ [fr1.jumpToBlock ⟨mkName 1⟩],
                state := .Enabled, unwind_payloads := up } := by
            have h := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr1 .Enabled up ⟨mkName 1⟩
            rw [h] at hjmp; exact Specr.ITree.ret.inj hjmp.symm
          subst hth4_eq
          let fr2 := fr1.jumpToBlock ⟨mkName 1⟩
          have hbb1 : fr2.func.blocks.get fr2.next_block = some minirustPrintShimBb1 := by
            dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn]; exact hcert.hbb1
          have hloc0_2 : fr2.locals.get fr2.func.ret = some ⟨ba0, some (id0, ())⟩ := by
            dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn, hcert.hret]; exact hget0
          have hperm2 : fr2.locals.entries.Perm [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] := hperm
          obtain ⟨pref, suff, hentries2⟩ := List.append_of_mem (hperm2.mem_iff.mpr (List.mem_cons_self ..))
          have hperm_rest : List.Perm [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] (pref ++ suff) :=
            ((hperm2.symm.trans (by rw [hentries2])).trans List.perm_middle).cons_inv
          have hDeref : (emp : IProp GF) ⊢@{IProp GF}
              WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue MiniRust.unitTy).run) @>
                langH X86_64 (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => emp }} := by
            iintro _
            have hvu : (⊢@{IProp GF} val_valid X86_64 pc.env unitValue MiniRust.unitTy) := by
              unfold val_valid unitValue MiniRust.unitTy tuple_fields_valid
              ipureintro; exact ⟨rfl, trivial⟩
            iapply IrisITree.wpi_wand
            · iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                tid (Ms := ⊤) pc.env unitValue MiniRust.unitTy harness_unit_noSafePtrs)
              istop; exact hvu
            · iintro %u _; cases u; itrivial
          have hret_fr2 : fr2.func.ret = ⟨mkName 0⟩ := by
            dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn]; exact hcert.hret
          rw [← hret_fr2] at hentries2
          rw [List.append_assoc]
          rw [show fr1.jumpToBlock ⟨mkName 1⟩ = fr2 from rfl,
              show ([caller_fr] ++ [fr2] : SpecList (StackFrame (BasicMem X86_64))) = [caller_fr, fr2] from rfl]
          iapply (lcfg_return_live harness_widePtrWf κ0 γt γf TermPost tid (fun _ _ => iprop(False)) (F := F)
            caller_fr fr2 callers up minirustPrintShimBb1 nb ub caller_ret_ptr
            ⟨ba0, some (id0, ())⟩ MiniRust.unitTy unitValue pref suff iprop(emp) hbb1 rfl rfl hpop
            (by dsimp only [fr2, fr1, StackFrame.jumpToBlock]; rw [hfn, hcert.hret]; exact hcert.hloc0)
            hloc0_2 hentries2 (harness_unit_wf pc.env.prog) hDeref)
          isplitr; · itrivial
          isplitl [Htok0]
          · iexists id0, harnessSz0, harnessAl1
            isplitr; · { ipureintro; exact ⟨rfl, harness_unit_layout⟩ }; iexact Htok0
          isplitl [Hret_pts]
          · irevert Hret_pts; rw [harness_stackPlace_widen_eq]; iintro Hret_pts; iexact Hret_pts
          isplitl [Htok1 Hp1]
          · iapply (listSep_perm (live_local_slot_res X86_64 pc.env fr2.func) hperm_rest).mp
            dsimp only [listSep]
            isplitl [Htok1 Hp1]
            · iunfold live_local_slot_res
              iexists id1, harnessSz8, harnessAl8, harnessU64Ty
              isplitr; · { ipureintro; exact ⟨hfty1', harness_u64_layout, rfl⟩ }
              isplitl [Htok1]; · iexact Htok1
              iapply (live_place_pts_to_uninit pc.env _ (.own 1) (.Int (Int.ofNat x.toNat)) harnessU64Ty)
              rw [harness_stackPlace_widen_eq]; iexact Hp1
            · itrivial
          isplitl [HdstU]; · iexact HdstU
          iintro _ Hpool Hcaller_pts
          iapply Hcont $$ [] [Hout'] Hpool Hcaller_pts
          · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
          iunfold minirustPrintLFnSpec
          isplitr; · ipureintro; rfl
          have hout :
              (output_is pc.env.stdout (s ++ evalPrintOutput [(.Int (Int.ofNat x.toNat), harnessU64Ty)]) : IProp GF) =
              output_is pc.env.stdout (s ++ toString x.toNat ++ "\n") := by
            simp [evalPrintOutput, String.append_assoc, Int.repr]
          rw [← hout]; iexact Hout'
        · dsimp only [RestPrint]; iframe Hlv1 Hout Hun0 Htok0 Htok1 HdstU Hcont
      · inext; dsimp only [RestPrint]; iframe Hout Hun0 Hp1 Htok0 Htok1 HdstU Hcont
    iapply Hval_step
    dsimp only [RestPrint]; iframe Hp1 Hout Hun0 Htok0 Htok1 HdstU Hcont

/-- Direct `lfn_wp` corollary of `minirustPrintShim_lfn_spec`. -/
theorem minirustPrintShim_lfn_wp {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF)
    (mfn : MiniRust.Function) (hcert : MinirustPrintU64ShimCert mfn)
    (x : U64) (s : String) :
    ⊢@{IProp GF} lfn_wp pc TermPost mfn (minirustPrintLFnSpec pc.env.stdout x s) := by
  ihave #Hs := minirustPrintShim_lfn_spec pc TermPost mfn hcert x s
  iunfold lfn_spec at Hs
  iexact Hs

/-- 1-call `ExternFunCharon` package for `extern "C" fn minirust_print(x: u64)` on any imported
    showcase crate (`M80..M83`), combining `minirustPrintShim_lfn_wp`,
    `validHiInst_monoEnv_empty_of_zeroGen`, and `mkMinirustPrintExternFunCharon`. -/
noncomputable def mkShowcaseMinirustPrintExternFunCharon
    {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} [sub : PrintE -< Eff]
    {pc : ProgCtx X86_64} (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (hPrintElim : ∀ (γt : LLBCThreadId) (text : String) (M : CoPset) (Ψ : Unit → IProp GF),
      (MSpecs γt).run (sub.map (.printStdout text)).1 M
        (fun o => Ψ ((sub.map (.printStdout text)).2 o)) ⊢@{IProp GF}
        |={M}=> ∃ s_prev : String, output_is pc.env.stdout s_prev ∗
          (output_is pc.env.stdout (s_prev ++ text) ={M}=∗ Ψ ()))
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (hnt : fd.generics.numTypes = 0)
    (hnc : fd.generics.numConsts = 0)
    (hntr : fd.generics.numTraitClauses = 0)
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsigIn : info.sig.inputs = [.scalar (.Integer (.Unsigned .U64))])
    (hsigOut : info.sig.output = .unit)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [])
    (printFnName : FnName) (printMfn : MiniRust.Function)
    (hcert : MinirustPrintU64ShimCert printMfn)
    (hKey : tbl.fnOfKey { funId := funId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } =
      some printFnName)
    (hGet : pc.env.prog.functions.get printFnName = some printMfn) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkMinirustPrintExternFunCharon sglob tbl TermPost MSpecs hPrintElim krate fnEnv
    funId fd hfind adtMap aliasFuel l1Env info hinf hsigIn hsigOut hnoMut hact
    (by
      iintro _ %fnName %mfn ⟨%hk, %hf⟩ %x %s_prev
      have hnm : fnName = printFnName := Option.some.inj (hk.symm.trans hKey)
      subst hnm
      have hm : mfn = printMfn := Option.some.inj (hf.symm.trans hGet)
      rw [hm]
      iapply (minirustPrintShim_lfn_wp pc TermPost printMfn hcert x s_prev))
    (validHiInst_monoEnv_empty_of_zeroGen hnt hnc hntr)

end MinirustPrintHarnessWP

/-! ## Section 3: Whole-Program `PrintE` + `output_agree` -> `aeneasTermPost` Adequacy Closers -/

section PrintOutputAdequacyClosers

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [OutputGS GF]

/-- Standard whole-program stdout/stderr predicate: `stdout = expectedOut ∧ stderr = ""`. -/
def expectedStdoutOnly (expectedOut : String) (out err : String) : Prop :=
  out = expectedOut ∧ err = ""

/-- Discharge `aeneasTermPost allowAbort (expectedStdoutOnly expectedOut) .MachineStop ∧
    aeneasTermPost allowAbort (expectedStdoutOnly expectedOut) .MemoryLeak` directly from
    `output_is .Stdout expectedOut ∗ output_is .Stderr ""` using `output_agree` and Iris additive `∧`. -/
theorem output_is_to_aeneasTermPost_exit
    (allowAbort : Bool) (expectedOut : String) :
    output_is .Stdout expectedOut ∗ output_is .Stderr "" ⊢@{IProp GF}
      iprop(aeneasTermPost (GF := GF) allowAbort (expectedStdoutOnly expectedOut) .MachineStop ∧
        aeneasTermPost (GF := GF) allowAbort (expectedStdoutOnly expectedOut) .MemoryLeak) := by
  iintro Hio
  isplit
  · icases Hio with ⟨Hout, Herr⟩
    dsimp only [aeneasTermPost]
    iintro %out %err Hauth
    ihave %ho := output_agree .Stdout out err expectedOut $$ Hauth Hout
    ihave %he := output_agree .Stderr out err "" $$ Hauth Herr
    imodintro
    ipureintro
    exact ⟨ho.symm, he.symm⟩
  · icases Hio with ⟨Hout, Herr⟩
    dsimp only [aeneasTermPost]
    iintro %out %err Hauth
    ihave %ho := output_agree .Stdout out err expectedOut $$ Hauth Hout
    ihave %he := output_agree .Stderr out err "" $$ Hauth Herr
    imodintro
    ipureintro
    exact ⟨ho.symm, he.symm⟩

/-- Close `wpWith` on `PrintE.printStdout expectedOut` from initial empty streams
    `output_is .Stdout "" ∗ output_is .Stderr ""` directly into the `LinkedCharonCrate` exit goal. -/
theorem wpWith_printStdout_aeneasTermPost
    {Eff : _root_.ITree.Effect.{0}} [sub : PrintE -< Eff]
    (MSpecs : MagicSpecs GF Eff) (allowAbort : Bool) (expectedOut : String)
    (hsub : ∀ (s : String) (M : CoPset) (Ψ : Unit → IProp GF),
      (printMagicSpecs (GF := GF) .Stdout).run (.printStdout s) M Ψ ⊢@{IProp GF}
        MSpecs.run (sub.map (.printStdout s)).1 M (fun o => Ψ ((sub.map (.printStdout s)).2 o))) :
    output_is .Stdout "" ∗ output_is .Stderr "" ⊢@{IProp GF}
      wpWith MSpecs ⊤ (aeneasTermPost (GF := GF) allowAbort (expectedStdoutOnly expectedOut))
        (PrintE.printStdout (E := termE ⊕ₑ Eff) expectedOut)
        (fun () => iprop(aeneasTermPost (GF := GF) allowAbort (expectedStdoutOnly expectedOut) .MachineStop ∧
          aeneasTermPost (GF := GF) allowAbort (expectedStdoutOnly expectedOut) .MemoryLeak)) := by
  iintro ⟨Hout, Herr⟩
  iapply (wpWith_printStdout hsub "" expectedOut)
  isplitl [Hout]; · iexact Hout
  iintro Hout'
  rw [String.empty_append]
  iapply (output_is_to_aeneasTermPost_exit allowAbort expectedOut)
  isplitl [Hout']; · iexact Hout'
  iexact Herr

/-- Close `wpWith` on any `t : ITree (termE ⊕ₑ Eff) Unit` definitionally or provably equal to
    `PrintE.printStdout expectedOut`. -/
theorem wpWith_eq_printStdout_aeneasTermPost
    {Eff : _root_.ITree.Effect.{0}} [sub : PrintE -< Eff]
    (MSpecs : MagicSpecs GF Eff) (allowAbort : Bool) (expectedOut : String)
    (t : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)
    (ht : t = PrintE.printStdout (E := termE ⊕ₑ Eff) expectedOut)
    (hsub : ∀ (s : String) (M : CoPset) (Ψ : Unit → IProp GF),
      (printMagicSpecs (GF := GF) .Stdout).run (.printStdout s) M Ψ ⊢@{IProp GF}
        MSpecs.run (sub.map (.printStdout s)).1 M (fun o => Ψ ((sub.map (.printStdout s)).2 o))) :
    output_is .Stdout "" ∗ output_is .Stderr "" ⊢@{IProp GF}
      wpWith MSpecs ⊤ (aeneasTermPost (GF := GF) allowAbort (expectedStdoutOnly expectedOut)) t
        (fun () => iprop(aeneasTermPost (GF := GF) allowAbort (expectedStdoutOnly expectedOut) .MachineStop ∧
          aeneasTermPost (GF := GF) allowAbort (expectedStdoutOnly expectedOut) .MemoryLeak)) := by
  rw [ht]
  exact wpWith_printStdout_aeneasTermPost MSpecs allowAbort expectedOut hsub

/-- Lift any panic-free functional `wp MSpecs ⊤ t (fun () => output_is .Stdout expectedOut ∗ output_is .Stderr "")`
    directly into `wpWith MSpecs ⊤ (aeneasTermPost allowAbort (expectedStdoutOnly expectedOut)) t ...`
    (supporting both `allowAbort = false` and `allowAbort = true`). -/
theorem wp_to_aeneasTermPost_exit
    {Eff : _root_.ITree.Effect.{0}} (MSpecs : MagicSpecs GF Eff)
    (allowAbort : Bool) (expectedOut : String)
    (t : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit) :
    wp MSpecs ⊤ t (fun () => iprop(output_is .Stdout expectedOut ∗ output_is .Stderr "")) ⊢@{IProp GF}
      wpWith MSpecs ⊤ (aeneasTermPost (GF := GF) allowAbort (expectedStdoutOnly expectedOut)) t
        (fun () => iprop(aeneasTermPost (GF := GF) allowAbort (expectedStdoutOnly expectedOut) .MachineStop ∧
          aeneasTermPost (GF := GF) allowAbort (expectedStdoutOnly expectedOut) .MemoryLeak)) := by
  iintro Hwp
  ihave HwpW := aeneas_wp_pure_lift allowAbort (expectedStdoutOnly expectedOut) t _ $$ Hwp
  iapply (wpWith_wand (MSpecs := MSpecs)
    (TermPost := aeneasTermPost (GF := GF) allowAbort (expectedStdoutOnly expectedOut))) $$ [] HwpW
  iintro %u Hio
  cases u
  iapply (output_is_to_aeneasTermPost_exit allowAbort expectedOut)
  iexact Hio

/-- Specialization of `wpWith_printStdout_aeneasTermPost` when `Eff = PrintE` and
    `MSpecs = printMagicSpecs .Stdout` (`M80`, `M81`, `M82`). -/
theorem wpWith_eq_printStdout_only_aeneasTermPost
    (allowAbort : Bool) (expectedOut : String)
    (t : _root_.ITree.ITree (termE ⊕ₑ PrintE) Unit)
    (ht : t = PrintE.printStdout (E := termE ⊕ₑ PrintE) expectedOut) :
    output_is .Stdout "" ∗ output_is .Stderr "" ⊢@{IProp GF}
      wpWith (printMagicSpecs (GF := GF) .Stdout) ⊤
        (aeneasTermPost (GF := GF) allowAbort (expectedStdoutOnly expectedOut)) t
        (fun () => iprop(aeneasTermPost (GF := GF) allowAbort (expectedStdoutOnly expectedOut) .MachineStop ∧
          aeneasTermPost (GF := GF) allowAbort (expectedStdoutOnly expectedOut) .MemoryLeak)) :=
  wpWith_eq_printStdout_aeneasTermPost (printMagicSpecs (GF := GF) .Stdout) allowAbort expectedOut t ht
    (fun _ _ _ => .rfl)

end PrintOutputAdequacyClosers

/-! ## Section 4: Layer-1 `CallSpecEntry` / `CallSpecOracle` for `minirust_print(x: u64)` -/

section MinirustPrintLayer1Oracle

/-- Layer-1 `CallSpecEntry` for `extern "C" fn minirust_print(x: u64)` matching
    `ShowcaseStdlibAdapters.minirustPrintPolyITreeModel` 1-to-1. -/
noncomputable def mkMinirustPrintCallEntry
    {Eff : _root_.ITree.Effect.{0}} [PrintE -< Eff]
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (info : InferredSigSlots)
    (hisDag : info.isDag = true)
    (hsigIn : info.sig.inputs = [.scalar (.Integer (.Unsigned .U64))])
    (hsigOut : info.sig.output = .unit)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) :
    CallSpecEntry Eff krate ctx where
  info := info
  isDag := hisDag
  inputTys := [.scalar (.Integer (.Unsigned .U64))]
  outputTy := .unit
  hsigIn := hsigIn
  hsigOut := hsigOut
  callModel := fun args =>
    let x : U64 := cast (ctx.carrier_uint .U64) args
    cast (by
      simp only [CallSpecResult, hnoMut, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) (ctx.carrier_tuple []).symm)
      (PrintE.printStdout (E := termE ⊕ₑ Eff) (toString x.toNat ++ "\n"))

/-- `externCallSig?` recognizing only `minirust_print` (`printFunId`). -/
def minirustPrintExternCallSig? (printFunId : FunDeclId) (info : InferredSigSlots) :
    FnOperand → Option InferredSigSlots
  | .Regular fp =>
    match fp.kind with
    | .Fun fid => if fid == printFunId then some info else none
    | _ => none
  | _ => none

/-- `externCallOracle` recognizing only `minirust_print` (`printFunId`). -/
noncomputable def minirustPrintExternCallOracle
    {Eff : _root_.ITree.Effect.{0}} [PrintE -< Eff] {krate : Crate}
    (printFunId : FunDeclId) (info : InferredSigSlots)
    (hisDag : info.isDag = true)
    (hsigIn : info.sig.inputs = [.scalar (.Integer (.Unsigned .U64))])
    (hsigOut : info.sig.output = .unit)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
    CallSpecOracle Eff krate ctx
  | .Regular fp =>
    match fp.kind with
    | .Fun fid =>
      if fid == printFunId then
        some (mkMinirustPrintCallEntry ctx info hisDag hsigIn hsigOut hnoMut)
      else none
    | _ => none
  | _ => none

theorem minirustPrintExternCallOracle_matches
    {Eff : _root_.ITree.Effect.{0}} [PrintE -< Eff] {krate : Crate}
    (printFunId : FunDeclId) (info : InferredSigSlots)
    (hisDag : info.isDag = true)
    (hsigIn : info.sig.inputs = [.scalar (.Integer (.Unsigned .U64))])
    (hsigOut : info.sig.output = .unit)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (fnOp : FnOperand) :
    (minirustPrintExternCallOracle printFunId info hisDag hsigIn hsigOut hnoMut ctx fnOp).map (·.info) =
      minirustPrintExternCallSig? printFunId info fnOp := by
  cases fnOp with
  | Move _ | Const _ => rfl
  | Regular fp =>
    dsimp only [minirustPrintExternCallOracle, minirustPrintExternCallSig?]
    cases fp.kind with
    | Trait _ _ | Builtin _ => rfl
    | Fun fid =>
      by_cases h : (fid == printFunId) = true
      · simp [h, mkMinirustPrintCallEntry]
      · have hf : (fid == printFunId) = false := Bool.eq_false_iff.mpr h
        simp [hf]

end MinirustPrintLayer1Oracle

end Aeneas.Showcases
