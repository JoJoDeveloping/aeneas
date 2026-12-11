/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MiniRust Contributors
-/

import Proofs.LLBC.Showcases.GenericsAndContainersBoxShims

/-!
# Showcase #3 Companion: `Box<u64>` Stdlib/DropGlue Shims & `box_add` (`containers.llbc`)

Completes the `Box<u64>` showcase verification on top of `GenericsAndContainersBoxShims`:
1. **`Layout::from_size_align_unchecked` / `Layout::from_size_alignment_unchecked` & `Layout::new::<u64>`**
   (`gcFn39`, `gcFn59`, `gcFn30`, `gcFn23`).
2. **`Box::<u64>::new` & `Box<u64>` DropGlue** (`boxNewU64Spec`, `boxNewU64RealMfn_live_fn_spec`,
   `boxNewU64RealMfn_lfn_spec`, `boxDropGlueU64Spec`, `boxDropGlueU64Mfn_live_fn_spec`,
   `boxDropGlueU64Mfn_lfn_spec`).
3. **User Rust Function `box_add(a: Box<u64>, b: Box<u64>) -> u64` (`fun[3]`)**:
   - `boxAddSpec` and `boxAdd_lfn_spec`, verified **100% on the structured LLBC AST** via `LAstWP`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

local stepindex Nat

namespace LLBC.Showcases.GenericsAndContainers

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt LLBC.Lib LLBC.Showcases

noncomputable section BoxStdlibShims

local macro "gc_slc" hlive:ident ptr:ident id:ident hprov:ident Htok:ident Hun:ident "at" loc:term "with" hb:term "," hl:term "," hlay:term "," hsz:term : tactic => `(tactic| (
  iapply (live_wp_storageLive_fresh (loc := $loc))
  { exact $hb }; { rfl }; { rfl }; { exact $hl }; { exact $hlay }
  { exact ($hlive).get_none rfl }
  { exact $hsz }
  inext; iintro %$id %addr %_ $Htok:ident $Hun:ident
  let $ptr:ident : MrThinPtr := { addr := addr, provenance := some ($id, ()) }
  have $hprov : ($ptr).provenance = some ($id, ()) := rfl
  have $hlive := (($hlive).insert_fresh (loc := $loc) $ptr (by decide) rfl).2
  try dsimp only))

local macro "gc_sdc" hlive:ident Htok:ident Hpts:ident "at" loc:term "with" hb:term "," hl:term "," hlay:term "," hprov:term : tactic => `(tactic| (
  obtain ⟨locals', hrem_sd, hlive_raw_sd⟩ := ($hlive).remove (loc := $loc) (by decide) (by live_mem)
  repeat first
    | rw [std_removeLocal_nil] at hlive_raw_sd
    | rw [std_removeLocal_cons_eq] at hlive_raw_sd
    | rw [std_removeLocal_cons_ne (gc_ne_of_beq_false rfl)] at hlive_raw_sd
  have $hlive := hlive_raw_sd
  iapply (live_wp_storageDead (loc := $loc) (locals' := locals'))
  { exact $hb }; { rfl }; { rfl }; { exact $hl }; { exact $hlay }; { exact hrem_sd }; { exact $hprov }
  inext; isplitl [$Htok]; { iexact $Htok }; isplitl [$Hpts]; { iexact $Hpts }; try dsimp only))

local macro "gc_sd_unc" hlive:ident Htok:ident Hun:ident "at" loc:term "with" hb:term "," hl:term "," hlay:term "," hprov:term : tactic => `(tactic| (
  obtain ⟨locals', hrem_sd, hlive_raw_sd⟩ := ($hlive).remove (loc := $loc) (by decide) (by live_mem)
  repeat first
    | rw [std_removeLocal_nil] at hlive_raw_sd
    | rw [std_removeLocal_cons_eq] at hlive_raw_sd
    | rw [std_removeLocal_cons_ne (gc_ne_of_beq_false rfl)] at hlive_raw_sd
  have $hlive := hlive_raw_sd
  iapply (live_wp_storageDead_uninit (loc := $loc) (locals' := locals'))
  { exact $hb }; { rfl }; { rfl }; { exact $hl }; { exact $hlay }; { exact hrem_sd }; { exact $hprov }
  inext; isplitl [$Htok]; { iexact $Htok }; isplitl [$Hun]; { iexact $Hun }; try dsimp only))

private theorem gcBox_leMaxSize8_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (func maxSzFn : Function) (maxSzName : FnName) (pMax : MrThinPtr) (ExtraPre ExtraPost : IProp GF)
    (hwf : func.Wf X86_64 env.prog) (hstart : func.start = cacheBb 0) (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (hf0 : func.locals.get (ln 0) = some .Bool) (hf1 : func.locals.get (ln 1) = some u64Ty)
    (hf2 : func.locals.get (ln 2) = some stdAlignTy) (hf3 : func.locals.get (ln 3) = some u64Ty)
    (hf4 : func.locals.get (ln 4) = some u64Ty) (hf5 : func.locals.get (ln 5) = some stdAlignTy)
    (hbb0 : func.blocks.get (cacheBb 0) = some ⟨[.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true, .StorageLive (ln 3), .Assign (.Local (ln 3)) (.Load (.Local (ln 1))), .StorageLive (ln 4), .StorageLive (ln 5), .Assign (.Local (ln 5)) (.Load (.Local (ln 2)))],
      .Call (.Constant (.FnPointer maxSzName) stdFnPtrTy) func.calling_convention [.InPlace (.Local (ln 5))] (.Local (ln 4)) (some (cacheBb 3)) (some (cacheBb 2)), .Regular⟩)
    (hbb3 : func.blocks.get (cacheBb 3) = some ⟨[], .Goto (cacheBb 1), .Regular⟩)
    (hbb1 : func.blocks.get (cacheBb 1) = some ⟨[.StorageDead (ln 5), .Assign (.Local (ln 0)) (.BinOp (.Rel .Le) (.Load (.Local (ln 3))) (.Load (.Local (ln 4)))), .StorageDead (ln 4), .StorageDead (ln 3)], .Return, .Regular⟩)
    (hpMax : env.fn_ptrs.get maxSzName = some pMax) (hfrMax : (env.fnFromPtr (.Ptr (pMax.widen none))).run = .ret (.ok maxSzFn))
    (hwfMax : maxSzFn.Wf X86_64 env.prog) (hvszMax : maxSzFn.localsValidSize X86_64 = true) (hcMax : func.calling_convention = maxSzFn.calling_convention)
    (hrMax : maxSzFn.locals.get maxSzFn.ret = some u64Ty) (haMax : maxSzFn.args = [ln 1]) (ha1Max : maxSzFn.locals.get (ln 1) = some stdAlignTy) :
    live_fn_spec env TermPost maxSzFn
      (fun args => iprop(⌜args = [(stdAlignVal 8, stdAlignTy)]⌝ ∗ ExtraPre))
      (fun rv => iprop(⌜rv = .Int 9223372036854775800⌝ ∗ ExtraPost)) ⊢@{IProp GF}
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Int 8, u64Ty), (stdAlignVal 8, stdAlignTy)]⌝ ∗ ExtraPre))
        (fun rv => iprop(⌜rv = .Bool true⌝ ∗ ExtraPost)) := by
  have hwf0 := (Function.wf_locals_get hwf hf0).1; have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hwf2 := (Function.wf_locals_get hwf hf2).1
  have hlay0 : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay1 : u64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := rfl
  have hlay2 : stdAlignTy.layout? X86_64 = some (.Sized gcSz8 gcAl8) := stdAlignTy_layout? X86_64
  have hsz8 : Target.validSize X86_64 gcSz8 = true := by decide
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_2 env TermPost func (ln 3) (ln 1) (ln 2) .Bool u64Ty stdAlignTy
    (Size.fromBytesConst 1) gcSz8 gcSz8 Align.ONE gcAl8 gcAl8 _ _
    hargs (by rw [hret]; exact hf0) hf1 hf2 (by rw [hret]; decide) (by decide) (by decide)
    (by rw [hret]; decide) (by rw [hret]; decide) (by decide) hlay0 hlay1 hlay2 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨⟨#HsMax, ⟨%harg, Hextra⟩⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, hv2, hty2⟩; subst v2 ty2
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  let t3 := ln 3; let t4 := ln 4; let t5 := ln 5
  std_val_hb containers_widePtrWf hlive hwf1 Hp1 gc_u64_noSafePtrs at hbb0, hf1
  std_val_hb containers_widePtrWf hlive hwf2 Hp2 stdAlignTy_hasNoSafePtrs at hbb0, hf2
  gc_slc hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hlay1, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun3 Hp1 Hp3 with hbb0, hf3, hf1, hwf1, gc_u64_noSafePtrs
  gc_slc hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb0, hf4, hlay1, hsz8
  gc_slc hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb0, hf5, hlay2, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun5 Hp2 Hp5 with hbb0, hf5, hf2, hwf2, stdAlignTy_hasNoSafePtrs
  iapply (std_live_wp_call_1 containers_widePtrWf
    (Pre := fun args => iprop(⌜args = [(stdAlignVal 8, stdAlignTy)]⌝ ∗ ExtraPre))
    (Post := fun rv => iprop(⌜rv = .Int 9223372036854775800⌝ ∗ ExtraPost)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact stdAlignTy_hasNoSafePtrs }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hpMax }; { exact hfrMax }; { exact hwfMax }; { exact hvszMax }
  { exact hcMax }; { exact hrMax }; { exact std_abi_self_u64 }; { exact haMax }; { exact ha1Max }; { exact std_abi_self_align }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hp5]; { iexact Hp5 }
  isplitl [Hextra]; { isplitr; { ipureintro; rfl }; iexact Hextra }; isplitr; { iexact HsMax }
  iintro %rv4 ⟨%hrv4, Hextra⟩ _ Hp4 Hun5; subst hrv4; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb3; dsimp only [StackFrame.jumpToBlock]
  gc_sd_unc hlive Htok5 Hun5 at t5 with hbb1, hf5, hlay2, hprov5
  iapply (gcBox_assign_binOp_locals_uninit (dq1 := .own 1) (dq2 := .own 1)
    (v1 := .Int 8) (v2 := .Int 9223372036854775800) (outVal := .Bool true))
  { exact hbb1 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hf4 }; { exact hlive.get (by live_mem) }
  { exact hwf0 }; { exact hwf1 }; { exact hwf1 }; { exact gc_u64_noSafePtrs }; { exact gc_u64_noSafePtrs }
  { dsimp only [u64Ty, GlobalEnv.evalBinOpLang, Bind.bind, Pure.pure, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.pure, ExceptT.bindCont, Specr.ITree.bind, Specr.ITree.pure]
    have hcmp : compare (8 : Int) 9223372036854775800 = .lt := Int.compare_eq_lt.mpr (by omega)
    rw [hcmp]; rfl }
  { unfold val_valid; ipureintro; trivial }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp3]; { iexact Hp3 }; isplitl [Hp4]; { iexact Hp4 }; iintro Hp0 Hp3 Hp4
  gc_sdc hlive Htok4 Hp4 at t4 with hbb1, hf4, hlay1, hprov4
  gc_sdc hlive Htok3 Hp3 at t3 with hbb1, hf3, hlay1, hprov3
  iapply (std_return_fn_2 containers_widePtrWf (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2)
    (ret_ty := .Bool) (ty1 := u64Ty) (ty2 := stdAlignTy)
    (ret_val := .Bool true) (v1 := .Int 8) (v2 := stdAlignVal 8))
  { rfl }; { exact hbb1 }; { rfl }; { rfl }; { exact hret }; { decide }; { decide }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }
  { exact hprov0 }; { exact hprov1 }; { exact hprov2 }
  { exact hlay0 }; { exact hlay1 }; { exact hlay2 }; { exact hwf0 }; { exact gc_bool_noSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitr; { ipureintro; rfl }; iexact Hextra

private theorem gcBox_isSizeAlignValid63_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (idLay idZst idIsize idUsize : AllocId) :
    let eL := gcLayoutCacheEntry (GF := GF) idLay
    let eZ := gcZstCacheEntry (GF := GF) env idZst
    let eI := gcIsizeMaxCacheEntry (GF := GF) idIsize
    let eU := gcUsizeMaxCacheEntry (GF := GF) idUsize
    let TokIU : IProp GF := iprop((∃ fI : Int, ⌜fI = 0 ∨ fI = 1 ∨ fI = 2⌝ ∗ cacheEntryLockTok X86_64 env eI fI) ∗
      (∃ fU : Int, ⌜fU = 0 ∨ fU = 1 ∨ fU = 2⌝ ∗ cacheEntryLockTok X86_64 env eU fU))
    staticInitLockInv X86_64 gcCacheN env gcLockGlobName [eL, eZ, eI, eU] ⊢@{IProp GF}
      live_fn_spec env TermPost gcFn63
        (fun args => iprop(⌜args = [(.Int 8, u64Ty), (.Int 8, u64Ty)]⌝ ∗ TokIU))
        (fun rv => iprop(⌜rv = .Bool true⌝ ∗ TokIU)) := by
  intro eL eZ eI eU TokIU
  obtain ⟨p133, hp133, hfr133, hwf133, hvsz133⟩ := gc_dom_resolve env hpc hdom ⟨mkName 133⟩ gcFn133 gcFn133_get
  obtain ⟨p134, hp134, hfr134, hwf134, hvsz134⟩ := gc_dom_resolve env hpc hdom ⟨mkName 134⟩ gcFn134 gcFn134_get
  obtain ⟨p121, hp121, hfr121, hwf121, hvsz121⟩ := gc_dom_resolve env hpc hdom ⟨mkName 121⟩ gcFn121 gcFn121_get
  obtain ⟨p120, hp120, hfr120, hwf120, hvsz120⟩ := gc_dom_resolve env hpc hdom ⟨mkName 120⟩ gcFn120 gcFn120_get
  obtain ⟨p119, hp119, hfr119, hwf119, hvsz119⟩ := gc_dom_resolve env hpc hdom ⟨mkName 119⟩ gcFn119 gcFn119_get
  obtain ⟨p102, hp102, hfr102, hwf102, hvsz102⟩ := gc_dom_resolve env hpc hdom ⟨mkName 102⟩ gcFn102 gcFn102_get
  obtain ⟨p80, hp80, hfr80, hwf80, hvsz80⟩ := gc_dom_resolve env hpc hdom ⟨mkName 80⟩ gcFn80 gcFn80_get
  obtain ⟨p81, hp81, hfr81, hwf81, hvsz81⟩ := gc_dom_resolve env hpc hdom ⟨mkName 81⟩ gcFn81 gcFn81_get
  have hwf := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn63_get).1
  have hs121 := gcBox_alignAsUsize8_live_fn_spec env TermPost gcFn121 gcFn133 gcFn134 ⟨mkName 133⟩ ⟨mkName 134⟩ p133 p134
    (gcBox_alignAsNonZero133_live_fn_spec env hpc TermPost) (gcBox_nonZeroGet134_live_fn_spec env hpc TermPost)
    hwf121 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp133 hfr133 hwf133 hvsz133 rfl rfl rfl rfl hp134 hfr134 hwf134 hvsz134 rfl rfl rfl rfl
  have hf0 : gcFn63.locals.get (ln 0) = some .Bool := rfl
  have hf1 : gcFn63.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : gcFn63.locals.get (ln 2) = some u64Ty := rfl
  have hf3 : gcFn63.locals.get (ln 3) = some stdAlignTy := rfl
  have hf4 : gcFn63.locals.get (ln 4) = some gcOptAlignTy := rfl
  have hf5 : gcFn63.locals.get (ln 5) = some u64Ty := rfl
  have hf6 : gcFn63.locals.get (ln 6) = some stdI64Ty := rfl
  have hf7 : gcFn63.locals.get (ln 7) = some u64Ty := rfl
  have hf8 : gcFn63.locals.get (ln 8) = some stdAlignTy := rfl
  have hwf0 := (Function.wf_locals_get hwf hf0).1; have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hwf3 := (Function.wf_locals_get hwf hf3).1; have hwf4 := (Function.wf_locals_get hwf hf4).1
  have hwf6 := (Function.wf_locals_get hwf hf6).1
  have hlay0 : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay1 : u64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := rfl
  have hlay3 : stdAlignTy.layout? X86_64 = some (.Sized gcSz8 gcAl8) := stdAlignTy_layout? X86_64
  have hlay4 : gcOptAlignTy.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by rw [gcOptAlignTy_eq]; rfl
  have hlay6 : stdI64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := rfl
  have hsz8 : Target.validSize X86_64 gcSz8 = true := by decide
  have hno4 : gcOptAlignTy.hasNoSafePtrs = true := by cbv
  have habi4 : checkAbiCompatibility gcOptAlignTy gcOptAlignTy = .ret true :=
    std_abi_self_enum2 gcOptAlignTy
      (0, { ty := .Tuple [] ⟨gcSz8, gcAl8, none⟩ none, tagger := ⟨[(Size.ZERO, (u64IntTy, 0))]⟩ })
      (1, { ty := gcSomeAlignTupTy, tagger := ⟨[]⟩ })
      ⟨.Signed, gcSz8⟩ gcOptAlignDiscr gcSz8 gcAl8 gcOptAlignTy_eq (by decide +kernel)
      std_abi_self_emptyTuple (std_abi_self_tuple1 stdAlignTy ⟨8⟩ ⟨3⟩ std_abi_self_align (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbb0 : gcFn63.blocks.get (cacheBb 0) = some (bbAt gcFn63 (cacheBb 0)) := rfl
  have hbb10 : gcFn63.blocks.get (cacheBb 10) = some (bbAt gcFn63 (cacheBb 10)) := rfl
  have hbb1 : gcFn63.blocks.get (cacheBb 1) = some (bbAt gcFn63 (cacheBb 1)) := rfl
  have hbb3 : gcFn63.blocks.get (cacheBb 3) = some (bbAt gcFn63 (cacheBb 3)) := rfl
  have hbb5 : gcFn63.blocks.get (cacheBb 5) = some (bbAt gcFn63 (cacheBb 5)) := rfl
  have hbb7 : gcFn63.blocks.get (cacheBb 7) = some (bbAt gcFn63 (cacheBb 7)) := rfl
  have hbb11 : gcFn63.blocks.get (cacheBb 11) = some (bbAt gcFn63 (cacheBb 11)) := rfl
  have hbb8 : gcFn63.blocks.get (cacheBb 8) = some (bbAt gcFn63 (cacheBb 8)) := rfl
  have hbb6 : gcFn63.blocks.get (cacheBb 6) = some (bbAt gcFn63 (cacheBb 6)) := rfl
  have hret63 : gcFn63.ret = ln 0 := rfl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_2 env TermPost gcFn63 (ln 3) (ln 1) (ln 2) .Bool u64Ty u64Ty
    (Size.fromBytesConst 1) gcSz8 gcSz8 Align.ONE gcAl8 gcAl8 _ _
    rfl hf0 hf1 hf2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hlay0 hlay1 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨⟨#Hinv, ⟨%harg, HtokIU⟩⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  ihave #Hs119_raw := gcBox_isizeMaxInner_live_fn_spec env hpc TermPost hdom idLay idZst idIsize idUsize emp $$ Hinv
  ihave #Hs119 := (gcBox_live_fn_spec_wand env TermPost gcFn119
      _ (fun args => iprop(⌜args = []⌝ ∗ TokIU))
      _ (fun rv => iprop(⌜rv = .Int 9223372036854775807⌝ ∗ TokIU))
      (fun _ => by iintro ⟨%ha, HI, HU⟩; isplitr; { ipureintro; exact ha }; isplitl [HI]; { iexact HI }; isplitl [HU]; { iexact HU }; itrivial)
      (fun _ => by iintro ⟨%hrv, ⟨%fPub, %hfPub, HtokI⟩, HtokU, _⟩; isplitr; { ipureintro; exact hrv }; isplitl [HtokI]; { iexists fPub; isplitr; { ipureintro; exact Or.inr hfPub }; iexact HtokI }; iexact HtokU)) $$ Hs119_raw
  ihave #Hs102 := (gcBox_maxSizeForAlign8_live_fn_spec env TermPost gcFn102 gcFn119 gcFn120 gcFn121
      ⟨mkName 119⟩ ⟨mkName 120⟩ ⟨mkName 121⟩ p119 p120 p121 TokIU TokIU
      (gcBox_addOverflow120_live_fn_spec env hpc TermPost) hs121
      hwf102 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hp119 hfr119 hwf119 hvsz119 rfl rfl rfl hp120 hfr120 hwf120 hvsz120 rfl rfl rfl rfl rfl
      hp121 hfr121 hwf121 hvsz121 rfl rfl rfl rfl) $$ Hs119
  ihave #Hs81 := (gcBox_leMaxSize8_live_fn_spec env TermPost gcFn81 gcFn102 ⟨mkName 102⟩ p102 TokIU TokIU
      hwf81 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp102 hfr102 hwf102 hvsz102 rfl rfl rfl rfl) $$ Hs102
  ihave #Hs80 := gcBox_alignNew80_live_fn_spec env hpc TermPost hdom
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, hv2, hty2⟩; subst v2 ty2
  dsimp only [fr]; rw [hret63] at hlive
  let t3 := ln 3; let t4 := ln 4; let t5 := ln 5; let t6 := ln 6; let t7 := ln 7; let t8 := ln 8
  std_val_hb containers_widePtrWf hlive hwf1 Hp1 gc_u64_noSafePtrs at hbb0, hf1
  std_val_hb containers_widePtrWf hlive hwf1 Hp2 gc_u64_noSafePtrs at hbb0, hf2
  gc_slc hlive pt6 id6 hprov6 Htok6 Hun6 at t6 with hbb0, hf6, hlay6, hsz8
  iapply (live_wp_storageLive_fresh (loc := t4))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf4 }; { exact hlay4 }; { exact hlive.get_none rfl }; { exact hsz8 }
  inext; iintro %id4 %addr4 %⟨hpos4, hal4, hinb4⟩ Htok4 Hun4
  let pt4 : MrThinPtr := { addr := addr4, provenance := some (id4, ()) }
  have hprov4 : pt4.provenance = some (id4, ()) := rfl
  have hlive := (hlive.insert_fresh (loc := t4) pt4 (by decide) rfl).2
  dsimp only
  gc_slc hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb0, hf5, hlay1, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun5 Hp2 Hp5 with hbb0, hf5, hf2, hwf1, gc_u64_noSafePtrs
  iapply (std_live_wp_call_1 containers_widePtrWf (Pre := fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝))
    (Post := fun rv => iprop(⌜rv = .Variant 1 (.Tuple [stdAlignVal 8])⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact gc_u64_noSafePtrs }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hp80 }; { exact hfr80 }; { exact hwf80 }; { exact hvsz80 }
  { rfl }; { rfl }; { exact habi4 }; { rfl }; { rfl }; { exact std_abi_self_u64 }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hp5]; { iexact Hp5 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact Hs80 }
  iintro %rv4 %hrv4 _ Hp4 Hun5; subst hrv4; dsimp only [StackFrame.jumpToBlock]
  std_val_hb containers_widePtrWf hlive hwf4 Hp4 hno4 at hbb10, hf4
  std_goto_hb hbb10; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb1; dsimp only [StackFrame.jumpToBlock]
  gc_sd_unc hlive Htok5 Hun5 at t5 with hbb3, hf5, hlay1, hprov5
  icases (stackSlotTok_to_live_place_inbounds id4 .Stack addr4 gcSz8 gcAl8) $$ Htok4 with ⟨Htok4, #Hinb4⟩
  have hinb4' : SpecInt.inBounds (addr4 + 8) .Unsigned (Target.ptrSize X86_64) = true := hinb4
  have hinb4_0 : SpecInt.inBounds pt4.addr .Unsigned (Target.ptrSize X86_64) = true :=
    specInt_inBounds_unsigned_le (by dsimp only [pt4]; omega) (by dsimp only [pt4]; omega) hinb4'
  have hf4_eq : gcFn63.locals.get t4 = some (.Enum gcOptAlignVariants ⟨.Signed, gcSz8⟩ gcOptAlignDiscr gcSz8 gcAl8) :=
    gcOptAlignTy_eq ▸ hf4
  have hwf4_eq : (MiniRust.Ty.Enum gcOptAlignVariants ⟨.Signed, gcSz8⟩ gcOptAlignDiscr gcSz8 gcAl8).Wf X86_64 env.prog :=
    gcOptAlignTy_eq ▸ hwf4
  iapply (std_live_wp_assign_intToInt_getDiscriminant_local_uninit containers_widePtrWf (dq := .own 1)
    (dst_int_ty := stdI64IntTy) (d := 1) (data := .Tuple [stdAlignVal 8]))
  { exact hbb3 }; { rfl }; { rfl }; { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hf4_eq }; { exact hlive.get (by live_mem) }
  { exact hwf6 }; { exact hwf4_eq }; { decide }; { decide }; { exact hinb4_0 }; { exact hinb4 }
  inext; isplitl [Hun6]; { iunfold stdI64Ty at Hun6; iexact Hun6 }; isplitl [Hp4]; { rw [← gcOptAlignTy_eq]; iexact Hp4 }; isplitr; { iexact Hinb4 }
  iintro Hp6 Hp4 _
  have hbib1 : stdI64IntTy.bringInBounds 1 = 1 := by decide
  ihave Hp6 := (show live_place_pts X86_64 env { ptr := pt6.widen none, aligned := true } (.own 1) (.Int (stdI64IntTy.bringInBounds 1)) (.Int stdI64IntTy) ⊢
      live_place_pts X86_64 env { ptr := pt6.widen none, aligned := true } (.own 1) (.Int 1) (.Int stdI64IntTy) by
    rw [hbib1]) $$ Hp6
  iapply (std_live_wp_switch_int (dq := .own 1) (it := stdI64IntTy) (d := 1) (target := cacheBb 5))
  { exact hbb3 }; { rfl }; { rfl }; { rfl }; { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hwf6 }
  inext; isplitl [Hp6]; { iexact Hp6 }; iintro Hp6; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb5; dsimp only [StackFrame.jumpToBlock]
  gc_slc hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb7, hf3, hlay3, hsz8
  have hinb4_0' : SpecInt.inBounds (pt4.addr + 0) .Unsigned (Target.ptrSize X86_64) = true := by simpa using hinb4_0
  have haligned4 : ∀ f ∈ ([(Size.ZERO, stdAlignTy)] : List (Offset × MiniRust.Ty)),
      ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) → fal.isAligned (pt4.addr + f.1.bytes) = true := by
    rintro ⟨o, ft⟩ hmem fsz fal hfl; simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨rfl, rfl⟩
    rw [hlay3] at hfl; cases hfl; simpa [pt4, Size.ZERO, Size.bytes] using hal4
  iapply (std_live_wp_assign_field_load_downcast_local_uninit containers_widePtrWf (dq := .own 1)
    (var := { ty := gcSomeAlignTupTy, tagger := ⟨[]⟩ }) (sized_fields := [(Size.ZERO, stdAlignTy)])
    (headLay := ⟨gcSz8, gcAl8, none⟩) (foff := Size.ZERO) (fieldSz := gcSz8) (fieldAl := gcAl8)
    (vals := [stdAlignVal 8]) (v_f := stdAlignVal 8))
  { exact hbb7 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hf4_eq }; { exact hlive.get (by live_mem) }
  { exact hwf4_eq }; { exact hwf3 }; { exact stdAlignTy_hasNoSafePtrs }
  { rfl }; { rfl }; { rfl }; { rfl }; { rfl }; { exact hlay3 }; { decide }; { decide }; { exact hinb4_0' }; { exact haligned4 }
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp4]; { iexact Hp4 }; isplitr; { iexact Hinb4 }
  iintro Hp3 Hp4 _
  ihave Hp4 := (show live_place_pts X86_64 env { ptr := pt4.widen none, aligned := true } (.own 1)
      (.Variant 1 (.Tuple [stdAlignVal 8])) (.Enum gcOptAlignVariants ⟨.Signed, gcSz8⟩ gcOptAlignDiscr gcSz8 gcAl8) ⊢
      live_place_pts X86_64 env { ptr := pt4.widen none, aligned := true } (.own 1)
      (.Variant 1 (.Tuple [stdAlignVal 8])) gcOptAlignTy by rw [gcOptAlignTy_eq]) $$ Hp4
  gc_sdc hlive Htok4 Hp4 at t4 with hbb7, hf4, hlay4, hprov4
  gc_slc hlive pt7 id7 hprov7 Htok7 Hun7 at t7 with hbb7, hf7, hlay1, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun7 Hp1 Hp7 with hbb7, hf7, hf1, hwf1, gc_u64_noSafePtrs
  gc_slc hlive pt8 id8 hprov8 Htok8 Hun8 at t8 with hbb7, hf8, hlay3, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun8 Hp3 Hp8 with hbb7, hf8, hf3, hwf3, stdAlignTy_hasNoSafePtrs
  iapply (std_live_wp_call_2 containers_widePtrWf
    (Pre := fun args => iprop(⌜args = [(.Int 8, u64Ty), (stdAlignVal 8, stdAlignTy)]⌝ ∗ TokIU))
    (Post := fun rv => iprop(⌜rv = .Bool true⌝ ∗ TokIU)))
  { exact hbb7 }; { rfl }; { rfl }; { exact hf7 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact gc_u64_noSafePtrs }
  { exact hf8 }; { exact hlive.get (by live_mem) }; { exact hwf3 }; { exact stdAlignTy_hasNoSafePtrs }
  { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hp81 }; { exact hfr81 }; { exact hwf81 }; { exact hvsz81 }
  { rfl }; { rfl }; { exact std_abi_self_bool }; { rfl }; { rfl }; { rfl }; { exact std_abi_self_u64 }; { exact std_abi_self_align }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp7]; { iexact Hp7 }; isplitl [Hp8]; { iexact Hp8 }
  isplitl [HtokIU]; { isplitr; { ipureintro; rfl }; iexact HtokIU }; isplitr; { iexact Hs81 }
  iintro %rv0 ⟨%hrv0, HtokIU⟩ _ Hp0 Hun7 Hun8; subst hrv0; dsimp only [StackFrame.jumpToBlock]
  std_val_hb containers_widePtrWf hlive hwf0 Hp0 gc_bool_noSafePtrs at hbb11, hf0
  std_goto_hb hbb11; dsimp only [StackFrame.jumpToBlock]
  gc_sd_unc hlive Htok8 Hun8 at t8 with hbb8, hf8, hlay3, hprov8
  gc_sd_unc hlive Htok7 Hun7 at t7 with hbb8, hf7, hlay1, hprov7
  gc_sdc hlive Htok3 Hp3 at t3 with hbb8, hf3, hlay3, hprov3
  std_goto_hb hbb8; dsimp only [StackFrame.jumpToBlock]
  iapply (std_return_fn_2_with1 containers_widePtrWf (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (tex := t6)
    (ret_ty := .Bool) (ty1 := u64Ty) (ty2 := u64Ty) (tyex := stdI64Ty)
    (ret_val := .Bool true) (v1 := .Int 8) (v2 := .Int 8) (vex := .Int 1))
  { rfl }; { exact hbb6 }; { rfl }; { rfl }; { exact hret63 }; { decide }; { decide }; { exact gc_ne_of_beq_false rfl }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hf6 }
  { exact hprov0 }; { exact hprov1 }; { exact hprov2 }; { exact hprov6 }
  { exact hlay0 }; { exact hlay1 }; { exact hlay1 }; { exact hlay6 }; { exact hwf0 }; { exact gc_bool_noSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  isplitl [Htok6]; { iexact Htok6 }; isplitl [Hp6]; { unfold stdI64Ty; iexact Hp6 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitr; { ipureintro; rfl }; iexact HtokIU

private theorem gcBox_preconditionCheck_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (func validFn : Function) (validName : FnName) (pVal : MrThinPtr)
    (arg2Ty : MiniRust.Ty) (arg2Val : MrValue) (Extra : IProp GF)
    (hlay2 : arg2Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8))
    (hno2 : arg2Ty.hasNoSafePtrs = true) (habi2 : checkAbiCompatibility arg2Ty arg2Ty = .ret true)
    (hwf : func.Wf X86_64 env.prog) (hstart : func.start = cacheBb 0) (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (hf0 : func.locals.get (ln 0) = some MiniRust.unitTy) (hf1 : func.locals.get (ln 1) = some u64Ty)
    (hf2 : func.locals.get (ln 2) = some arg2Ty) (hf3 : func.locals.get (ln 3) = some .Bool)
    (hf4 : func.locals.get (ln 4) = some u64Ty) (hf5 : func.locals.get (ln 5) = some arg2Ty)
    (hbb0 : func.blocks.get (cacheBb 0) = some ⟨[.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true, .StorageLive (ln 3), .StorageLive (ln 4), .Assign (.Local (ln 4)) (.Load (.Local (ln 1))), .StorageLive (ln 5), .Assign (.Local (ln 5)) (.Load (.Local (ln 2)))],
      .Call (.Constant (.FnPointer validName) stdFnPtrTy) func.calling_convention [.InPlace (.Local (ln 4)), .InPlace (.Local (ln 5))] (.Local (ln 3)) (some (cacheBb 10)) (some (cacheBb 2)), .Regular⟩)
    (hbb10 : func.blocks.get (cacheBb 10) = some ⟨[.Validate (.Local (ln 3)) false], .Goto (cacheBb 1), .Regular⟩)
    (hbb1 : func.blocks.get (cacheBb 1) = some ⟨[],
      .Switch (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Local (ln 3)))) ⟨[(0, cacheBb 4)]⟩ (cacheBb 3), .Regular⟩)
    (hbb3 : func.blocks.get (cacheBb 3) = some ⟨[], .Goto (cacheBb 5), .Regular⟩)
    (hbb5 : func.blocks.get (cacheBb 5) = some ⟨[.StorageDead (ln 5), .StorageDead (ln 4), .Assign (.Local (ln 0)) (.Tuple [] MiniRust.unitTy), .StorageDead (ln 3)], .Return, .Regular⟩)
    (hpVal : env.fn_ptrs.get validName = some pVal) (hfrVal : (env.fnFromPtr (.Ptr (pVal.widen none))).run = .ret (.ok validFn))
    (hwfVal : validFn.Wf X86_64 env.prog) (hvszVal : validFn.localsValidSize X86_64 = true) (hcVal : func.calling_convention = validFn.calling_convention)
    (hrVal : validFn.locals.get validFn.ret = some .Bool) (haVal : validFn.args = [ln 1, ln 2])
    (ha1Val : validFn.locals.get (ln 1) = some u64Ty) (ha2Val : validFn.locals.get (ln 2) = some arg2Ty) :
    live_fn_spec env TermPost validFn
      (fun args => iprop(⌜args = [(.Int 8, u64Ty), (arg2Val, arg2Ty)]⌝ ∗ Extra))
      (fun rv => iprop(⌜rv = .Bool true⌝ ∗ Extra)) ⊢@{IProp GF}
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Int 8, u64Ty), (arg2Val, arg2Ty)]⌝ ∗ Extra))
        (fun rv => iprop(⌜rv = .Tuple []⌝ ∗ Extra)) := by
  have hwf0 := (Function.wf_locals_get hwf hf0).1; have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hwf2 := (Function.wf_locals_get hwf hf2).1; have hwf3 := (Function.wf_locals_get hwf hf3).1
  have hlay0 : MiniRust.unitTy.layout? X86_64 = some (.Sized Size.ZERO Align.ONE) := rfl
  have hlay1 : u64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := rfl
  have hlay3 : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have ⟨hsz1, hsz8⟩ : Target.validSize X86_64 (Size.fromBytesConst 1) = true ∧ Target.validSize X86_64 gcSz8 = true := by decide
  have hno0 : MiniRust.unitTy.hasNoSafePtrs = true := by cbv
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_2 env TermPost func (ln 3) (ln 1) (ln 2) MiniRust.unitTy u64Ty arg2Ty
    Size.ZERO gcSz8 gcSz8 Align.ONE gcAl8 gcAl8 _ _
    hargs (by rw [hret]; exact hf0) hf1 hf2 (by rw [hret]; decide) (by decide) (by decide)
    (by rw [hret]; decide) (by rw [hret]; decide) (by decide) hlay0 hlay1 hlay2 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨⟨#HsVal, ⟨%harg, Hextra⟩⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, hv2, hty2⟩; subst v2 ty2
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  let t3 := ln 3; let t4 := ln 4; let t5 := ln 5
  std_val_hb containers_widePtrWf hlive hwf1 Hp1 gc_u64_noSafePtrs at hbb0, hf1
  std_val_hb containers_widePtrWf hlive hwf2 Hp2 hno2 at hbb0, hf2
  gc_slc hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hlay3, hsz1
  gc_slc hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb0, hf4, hlay1, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun4 Hp1 Hp4 with hbb0, hf4, hf1, hwf1, gc_u64_noSafePtrs
  gc_slc hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb0, hf5, hlay2, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun5 Hp2 Hp5 with hbb0, hf5, hf2, hwf2, hno2
  iapply (std_live_wp_call_2 containers_widePtrWf
    (Pre := fun args => iprop(⌜args = [(.Int 8, u64Ty), (arg2Val, arg2Ty)]⌝ ∗ Extra))
    (Post := fun rv => iprop(⌜rv = .Bool true⌝ ∗ Extra)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact gc_u64_noSafePtrs }
  { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact hno2 }
  { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hpVal }; { exact hfrVal }; { exact hwfVal }; { exact hvszVal }
  { exact hcVal }; { exact hrVal }; { exact std_abi_self_bool }; { exact haVal }; { exact ha1Val }; { exact ha2Val }
  { exact std_abi_self_u64 }; { exact habi2 }
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp4]; { iexact Hp4 }; isplitl [Hp5]; { iexact Hp5 }
  isplitl [Hextra]; { isplitr; { ipureintro; rfl }; iexact Hextra }; isplitr; { iexact HsVal }
  iintro %rv3 ⟨%hrv3, Hextra⟩ _ Hp3 Hun4 Hun5; subst hrv3; dsimp only [StackFrame.jumpToBlock]
  std_val_hb containers_widePtrWf hlive hwf3 Hp3 gc_bool_noSafePtrs at hbb10, hf3
  std_goto_hb hbb10; dsimp only [StackFrame.jumpToBlock]
  iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
  { exact hbb1 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf3 }
  inext; isplitl [Hp3]; { iexact Hp3 }; isplitr; { itrivial }; iintro Hp3 _; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb3; dsimp only [StackFrame.jumpToBlock]
  gc_sd_unc hlive Htok5 Hun5 at t5 with hbb5, hf5, hlay2, hprov5
  gc_sd_unc hlive Htok4 Hun4 at t4 with hbb5, hf4, hlay1, hprov4
  iapply (std_live_wp_assign_unitTuple_uninit containers_widePtrWf)
  { exact hbb5 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf0 }
  inext; isplitl [Hun0]; { iexact Hun0 }; iintro Hp0
  gc_sdc hlive Htok3 Hp3 at t3 with hbb5, hf3, hlay3, hprov3
  iapply (std_return_fn_2 containers_widePtrWf (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2)
    (ret_ty := MiniRust.unitTy) (ty1 := u64Ty) (ty2 := arg2Ty)
    (ret_val := .Tuple []) (v1 := .Int 8) (v2 := arg2Val))
  { rfl }; { exact hbb5 }; { rfl }; { rfl }; { exact hret }; { decide }; { decide }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }
  { exact hprov0 }; { exact hprov1 }; { exact hprov2 }
  { exact hlay0 }; { exact hlay1 }; { exact hlay2 }; { exact hwf0 }; { exact hno0 }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitr; { ipureintro; rfl }; iexact Hextra

private theorem gcBox_fromSizeAlignUnchecked39_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (idLay idZst idIsize idUsize : AllocId) :
    let eL := gcLayoutCacheEntry (GF := GF) idLay
    let eZ := gcZstCacheEntry (GF := GF) env idZst
    let eI := gcIsizeMaxCacheEntry (GF := GF) idIsize
    let eU := gcUsizeMaxCacheEntry (GF := GF) idUsize
    let TokIU : IProp GF := iprop((∃ fI : Int, ⌜fI = 0 ∨ fI = 1 ∨ fI = 2⌝ ∗ cacheEntryLockTok X86_64 env eI fI) ∗
      (∃ fU : Int, ⌜fU = 0 ∨ fU = 1 ∨ fU = 2⌝ ∗ cacheEntryLockTok X86_64 env eU fU))
    staticInitLockInv X86_64 gcCacheN env gcLockGlobName [eL, eZ, eI, eU] ⊢@{IProp GF}
      live_fn_spec env TermPost gcFn39
        (fun args => iprop(⌜args = [(.Int 8, u64Ty), (.Int 8, u64Ty)]⌝ ∗ TokIU))
        (fun rv => iprop(⌜rv = stdLayoutVal 8 8⌝ ∗ TokIU)) := by
  intro eL eZ eI eU TokIU
  obtain ⟨p63, hp63, hfr63, hwf63, hvsz63⟩ := gc_dom_resolve env hpc hdom ⟨mkName 63⟩ gcFn63 gcFn63_get
  obtain ⟨p51, hp51, hfr51, hwf51, hvsz51⟩ := gc_dom_resolve env hpc hdom ⟨mkName 51⟩ gcFn51 gcFn51_get
  have hwf := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn39_get).1
  have hf0 : gcFn39.locals.get (ln 0) = some stdLayoutTy := rfl
  have hf1 : gcFn39.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : gcFn39.locals.get (ln 2) = some u64Ty := rfl
  have hf3 : gcFn39.locals.get (ln 3) = some .Bool := rfl
  have hf4 : gcFn39.locals.get (ln 4) = some MiniRust.unitTy := rfl
  have hf5 : gcFn39.locals.get (ln 5) = some u64Ty := rfl
  have hf6 : gcFn39.locals.get (ln 6) = some u64Ty := rfl
  have hf7 : gcFn39.locals.get (ln 7) = some u64Ty := rfl
  have hf8 : gcFn39.locals.get (ln 8) = some stdAlignTy := rfl
  have hf9 : gcFn39.locals.get (ln 9) = some u64Ty := rfl
  have hf10 : gcFn39.locals.get (ln 10) = some .Bool := rfl
  have hwf0 := (Function.wf_locals_get hwf hf0).1; have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hwf3 := (Function.wf_locals_get hwf hf3).1; have hwf8 := (Function.wf_locals_get hwf hf8).1
  have hlay0 : stdLayoutTy.layout? X86_64 = some (.Sized gcSz16 gcAl8) := stdLayoutTy_layout? X86_64
  have hlay1 : u64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := rfl
  have hlay3 : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay4 : MiniRust.unitTy.layout? X86_64 = some (.Sized Size.ZERO Align.ONE) := rfl
  have hlay8 : stdAlignTy.layout? X86_64 = some (.Sized gcSz8 gcAl8) := stdAlignTy_layout? X86_64
  have ⟨hsz0, hsz1, hsz8⟩ :
    Target.validSize X86_64 Size.ZERO = true ∧ Target.validSize X86_64 (Size.fromBytesConst 1) = true ∧
    Target.validSize X86_64 gcSz8 = true := by decide
  have hval_tup : val_valid (GF := GF) X86_64 env (.Int 8) u64Ty ∗ val_valid (GF := GF) X86_64 env (stdAlignVal 8) stdAlignTy ⊢
      val_valid (GF := GF) X86_64 env (stdLayoutVal 8 8) stdLayoutTy := by
    iintro ⟨_, _⟩; iapply (stdLayoutTy_val_valid env (by decide) gc_validAlign8); itrivial
  have hbb0 : gcFn39.blocks.get (cacheBb 0) = some (bbAt gcFn39 (cacheBb 0)) := rfl
  have hbb1 : gcFn39.blocks.get (cacheBb 1) = some (bbAt gcFn39 (cacheBb 1)) := rfl
  have hbb6 : gcFn39.blocks.get (cacheBb 6) = some (bbAt gcFn39 (cacheBb 6)) := rfl
  have hbb3 : gcFn39.blocks.get (cacheBb 3) = some (bbAt gcFn39 (cacheBb 3)) := rfl
  have hbb5 : gcFn39.blocks.get (cacheBb 5) = some (bbAt gcFn39 (cacheBb 5)) := rfl
  have hret39 : gcFn39.ret = ln 0 := rfl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_2 env TermPost gcFn39 (ln 3) (ln 1) (ln 2) stdLayoutTy u64Ty u64Ty
    gcSz16 gcSz8 gcSz8 gcAl8 gcAl8 gcAl8 _ _
    rfl hf0 hf1 hf2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hlay0 hlay1 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨⟨#Hinv, ⟨%harg, HtokIU⟩⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  ihave #Hs63 := gcBox_isSizeAlignValid63_live_fn_spec env hpc TermPost hdom idLay idZst idIsize idUsize $$ Hinv
  ihave #Hs51 := (gcBox_preconditionCheck_live_fn_spec env TermPost gcFn51 gcFn63 ⟨mkName 63⟩ p63 u64Ty (.Int 8) TokIU
      hlay1 gc_u64_noSafePtrs std_abi_self_u64 hwf51 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hp63 hfr63 hwf63 hvsz63 rfl rfl rfl rfl rfl) $$ Hs63
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, hv2, hty2⟩; subst v2 ty2
  dsimp only [fr]; rw [hret39] at hlive
  let t3 := ln 3; let t4 := ln 4; let t5 := ln 5; let t6 := ln 6; let t7 := ln 7; let t8 := ln 8; let t9 := ln 9; let t10 := ln 10
  std_val_hb containers_widePtrWf hlive hwf1 Hp1 gc_u64_noSafePtrs at hbb0, hf1
  std_val_hb containers_widePtrWf hlive hwf1 Hp2 gc_u64_noSafePtrs at hbb0, hf2
  gc_slc hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hlay3, hsz1
  gc_slc hlive pt10 id10 hprov10 Htok10 Hun10 at t10 with hbb0, hf10, hlay3, hsz1
  iapply (std_live_wp_assign_const_bool_uninit containers_widePtrWf)
  { exact hbb0 }; { rfl }; { rfl }; { exact hf10 }; { exact hlive.get (by live_mem) }; { exact hwf3 }
  inext; isplitl [Hun10]; { iexact Hun10 }; iintro Hp10
  std_load_un_hb containers_widePtrWf hlive Hun3 Hp10 Hp3 with hbb0, hf3, hf10, hwf3, gc_bool_noSafePtrs
  iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf3 }
  inext; isplitl [Hp3]; { iexact Hp3 }; isplitr; { itrivial }; iintro Hp3 _; dsimp only [StackFrame.jumpToBlock]
  gc_slc hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb1, hf4, hlay4, hsz0
  gc_slc hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb1, hf5, hlay1, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun5 Hp1 Hp5 with hbb1, hf5, hf1, hwf1, gc_u64_noSafePtrs
  gc_slc hlive pt6 id6 hprov6 Htok6 Hun6 at t6 with hbb1, hf6, hlay1, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun6 Hp2 Hp6 with hbb1, hf6, hf2, hwf1, gc_u64_noSafePtrs
  iapply (std_live_wp_call_2 containers_widePtrWf
    (Pre := fun args => iprop(⌜args = [(.Int 8, u64Ty), (.Int 8, u64Ty)]⌝ ∗ TokIU))
    (Post := fun rv => iprop(⌜rv = .Tuple []⌝ ∗ TokIU)))
  { exact hbb1 }; { rfl }; { rfl }; { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact gc_u64_noSafePtrs }
  { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact gc_u64_noSafePtrs }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hp51 }; { exact hfr51 }; { exact hwf51 }; { exact hvsz51 }
  { rfl }; { rfl }; { exact std_abi_self_unit }; { rfl }; { rfl }; { rfl }; { exact std_abi_self_u64 }; { exact std_abi_self_u64 }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hp5]; { iexact Hp5 }; isplitl [Hp6]; { iexact Hp6 }
  isplitl [HtokIU]; { isplitr; { ipureintro; rfl }; iexact HtokIU }; isplitr; { iexact Hs51 }
  iintro %rv4 ⟨%hrv4, HtokIU⟩ _ Hp4 Hun5 Hun6; subst hrv4; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb6; dsimp only [StackFrame.jumpToBlock]
  gc_sd_unc hlive Htok6 Hun6 at t6 with hbb3, hf6, hlay1, hprov6
  gc_sd_unc hlive Htok5 Hun5 at t5 with hbb3, hf5, hlay1, hprov5
  gc_sdc hlive Htok4 Hp4 at t4 with hbb3, hf4, hlay4, hprov4
  std_goto_hb hbb3; dsimp only [StackFrame.jumpToBlock]
  gc_sdc hlive Htok3 Hp3 at t3 with hbb5, hf3, hlay3, hprov3
  gc_slc hlive pt7 id7 hprov7 Htok7 Hun7 at t7 with hbb5, hf7, hlay1, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun7 Hp1 Hp7 with hbb5, hf7, hf1, hwf1, gc_u64_noSafePtrs
  gc_slc hlive pt8 id8 hprov8 Htok8 Hun8 at t8 with hbb5, hf8, hlay8, hsz8
  gc_slc hlive pt9 id9 hprov9 Htok9 Hun9 at t9 with hbb5, hf9, hlay1, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun9 Hp2 Hp9 with hbb5, hf9, hf2, hwf1, gc_u64_noSafePtrs
  iapply (std_live_wp_assign_transmute_u64_to_align_uninit containers_widePtrWf)
  { exact gc_validAlign8 }; { exact hbb5 }; { rfl }; { rfl }; { exact hf8 }; { exact hlive.get (by live_mem) }
  { exact hf9 }; { exact hlive.get (by live_mem) }; { exact hwf8 }; { exact hwf1 }
  inext; isplitl [Hun8]; { iexact Hun8 }; isplitl [Hp9]; { iexact Hp9 }; iintro Hp8 Hp9
  gc_sdc hlive Htok9 Hp9 at t9 with hbb5, hf9, hlay1, hprov9
  iapply (std_live_wp_assign_tuple2_uninit containers_widePtrWf (tup_ty := stdLayoutTy))
  { exact hbb5 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hf7 }; { exact hlive.get (by live_mem) }; { exact hf8 }; { exact hlive.get (by live_mem) }
  { exact hwf0 }; { exact hwf1 }; { exact hwf8 }; { exact gc_u64_noSafePtrs }; { exact stdAlignTy_hasNoSafePtrs }; { exact hval_tup }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp7]; { iexact Hp7 }; isplitl [Hp8]; { iexact Hp8 }; iintro Hp0 Hp7 Hp8
  gc_sdc hlive Htok8 Hp8 at t8 with hbb5, hf8, hlay8, hprov8
  gc_sdc hlive Htok7 Hp7 at t7 with hbb5, hf7, hlay1, hprov7
  iapply (std_return_fn_2_with1 containers_widePtrWf (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (tex := t10)
    (ret_ty := stdLayoutTy) (ty1 := u64Ty) (ty2 := u64Ty) (tyex := .Bool)
    (ret_val := .Tuple [.Int 8, stdAlignVal 8]) (v1 := .Int 8) (v2 := .Int 8) (vex := .Bool true))
  { rfl }; { exact hbb5 }; { rfl }; { rfl }; { exact hret39 }; { decide }; { decide }; { exact gc_ne_of_beq_false rfl }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hf10 }
  { exact hprov0 }; { exact hprov1 }; { exact hprov2 }; { exact hprov10 }
  { exact hlay0 }; { exact hlay1 }; { exact hlay1 }; { exact hlay3 }; { exact hwf0 }; { exact stdLayoutTy_hasNoSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  isplitl [Htok10]; { iexact Htok10 }; isplitl [Hp10]; { iexact Hp10 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitr; { ipureintro; rfl }; iexact HtokIU

private theorem gcBox_fromSizeAlignmentUnchecked59_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    gcStaticCacheInv env ⊢@{IProp GF}
      live_fn_spec env TermPost gcFn59
        (fun args => iprop(⌜args = [(.Int 8, u64Ty), (stdAlignVal 8, stdAlignTy)]⌝))
        (fun rv => iprop(⌜rv = stdLayoutVal 8 8⌝)) := by
  obtain ⟨p42, hp42, hfr42, hwf42, hvsz42⟩ := gc_dom_resolve env hpc hdom ⟨mkName 42⟩ gcFn42 gcFn42_get
  obtain ⟨p92, hp92, hfr92, hwf92, hvsz92⟩ := gc_dom_resolve env hpc hdom ⟨mkName 92⟩ gcFn92 gcFn92_get
  obtain ⟨p73, hp73, hfr73, hwf73, hvsz73⟩ := gc_dom_resolve env hpc hdom ⟨mkName 73⟩ gcFn73 gcFn73_get
  obtain ⟨p20, hp20, hfr20, hwf20, hvsz20⟩ := gc_dom_resolve env hpc hdom ⟨mkName 20⟩ gcFn20 gcFn20_get
  obtain ⟨p127, hp127, hfr127, hwf127, hvsz127⟩ := gc_dom_resolve env hpc hdom ⟨mkName 127⟩ gcFn127 gcFn127_get
  obtain ⟨p112, hp112, hfr112, hwf112, hvsz112⟩ := gc_dom_resolve env hpc hdom ⟨mkName 112⟩ gcFn112 gcFn112_get
  obtain ⟨p96, hp96, hfr96, hwf96, hvsz96⟩ := gc_dom_resolve env hpc hdom ⟨mkName 96⟩ gcFn96 gcFn96_get
  obtain ⟨p78, hp78, hfr78, hwf78, hvsz78⟩ := gc_dom_resolve env hpc hdom ⟨mkName 78⟩ gcFn78 gcFn78_get
  have hwf := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn59_get).1
  have hs73 := gcBox_alignAsUsize8_live_fn_spec env TermPost gcFn73 gcFn42 gcFn92 ⟨mkName 42⟩ ⟨mkName 92⟩ p42 p92
    (gcBox_alignAsNonZero133_live_fn_spec env hpc TermPost) (gcBox_nonZeroGet134_live_fn_spec env hpc TermPost)
    hwf73 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp42 hfr42 hwf42 hvsz42 rfl rfl rfl rfl hp92 hfr92 hwf92 hvsz92 rfl rfl rfl rfl
  have hf0 : gcFn59.locals.get (ln 0) = some stdLayoutTy := rfl
  have hf1 : gcFn59.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : gcFn59.locals.get (ln 2) = some stdAlignTy := rfl
  have hf3 : gcFn59.locals.get (ln 3) = some .Bool := rfl
  have hf4 : gcFn59.locals.get (ln 4) = some MiniRust.unitTy := rfl
  have hf5 : gcFn59.locals.get (ln 5) = some u64Ty := rfl
  have hf6 : gcFn59.locals.get (ln 6) = some stdAlignTy := rfl
  have hf7 : gcFn59.locals.get (ln 7) = some u64Ty := rfl
  have hf8 : gcFn59.locals.get (ln 8) = some stdAlignTy := rfl
  have hf9 : gcFn59.locals.get (ln 9) = some .Bool := rfl
  have hwf0 := (Function.wf_locals_get hwf hf0).1; have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hwf2 := (Function.wf_locals_get hwf hf2).1; have hwf3 := (Function.wf_locals_get hwf hf3).1
  have hlay0 : stdLayoutTy.layout? X86_64 = some (.Sized gcSz16 gcAl8) := stdLayoutTy_layout? X86_64
  have hlay1 : u64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := rfl
  have hlay2 : stdAlignTy.layout? X86_64 = some (.Sized gcSz8 gcAl8) := stdAlignTy_layout? X86_64
  have hlay3 : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay4 : MiniRust.unitTy.layout? X86_64 = some (.Sized Size.ZERO Align.ONE) := rfl
  have ⟨hsz0, hsz1, hsz8⟩ :
    Target.validSize X86_64 Size.ZERO = true ∧ Target.validSize X86_64 (Size.fromBytesConst 1) = true ∧
    Target.validSize X86_64 gcSz8 = true := by decide
  have hval_tup : val_valid (GF := GF) X86_64 env (.Int 8) u64Ty ∗ val_valid (GF := GF) X86_64 env (stdAlignVal 8) stdAlignTy ⊢
      val_valid (GF := GF) X86_64 env (stdLayoutVal 8 8) stdLayoutTy := by
    iintro ⟨_, _⟩; iapply (stdLayoutTy_val_valid env (by decide) gc_validAlign8); itrivial
  have hbb0 : gcFn59.blocks.get (cacheBb 0) = some (bbAt gcFn59 (cacheBb 0)) := rfl
  have hbb1 : gcFn59.blocks.get (cacheBb 1) = some (bbAt gcFn59 (cacheBb 1)) := rfl
  have hbb6 : gcFn59.blocks.get (cacheBb 6) = some (bbAt gcFn59 (cacheBb 6)) := rfl
  have hbb3 : gcFn59.blocks.get (cacheBb 3) = some (bbAt gcFn59 (cacheBb 3)) := rfl
  have hbb5 : gcFn59.blocks.get (cacheBb 5) = some (bbAt gcFn59 (cacheBb 5)) := rfl
  have hret59 : gcFn59.ret = ln 0 := rfl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_2 env TermPost gcFn59 (ln 3) (ln 1) (ln 2) stdLayoutTy u64Ty stdAlignTy
    gcSz16 gcSz8 gcSz8 gcAl8 gcAl8 gcAl8 _ _
    rfl hf0 hf1 hf2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hlay0 hlay1 hlay2 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨⟨#Hcache, %harg⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  iunfold gcStaticCacheInv at Hcache
  icases Hcache with ⟨%idLay, %idZst, %idIsize, %idUsize, #Hinv⟩
  ihave #Hs127_raw := gcBox_isizeMaxOuter_live_fn_spec env hpc TermPost hdom idLay idZst idIsize idUsize $$ Hinv
  ihave #Hs127 := (gcBox_live_fn_spec_wand env TermPost gcFn127
      _ (fun args => iprop(⌜args = []⌝ ∗ emp))
      _ (fun rv => iprop(⌜rv = .Int 9223372036854775807⌝ ∗ emp))
      (fun _ => by iintro ⟨%ha, _⟩; ipureintro; exact ha)
      (fun _ => by iintro %hrv; isplitr; { ipureintro; exact hrv }; itrivial)) $$ Hs127_raw
  ihave #Hs112 := (gcBox_maxSizeForAlign8_live_fn_spec env TermPost gcFn112 gcFn127 gcFn20 gcFn73
      ⟨mkName 127⟩ ⟨mkName 20⟩ ⟨mkName 73⟩ p127 p20 p73 emp emp
      (gcBox_addOverflow120_live_fn_spec env hpc TermPost) hs73
      hwf112 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hp127 hfr127 hwf127 hvsz127 rfl rfl rfl hp20 hfr20 hwf20 hvsz20 rfl rfl rfl rfl rfl
      hp73 hfr73 hwf73 hvsz73 rfl rfl rfl rfl) $$ Hs127
  ihave #Hs96 := (gcBox_leMaxSize8_live_fn_spec env TermPost gcFn96 gcFn112 ⟨mkName 112⟩ p112 emp emp
      hwf96 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp112 hfr112 hwf112 hvsz112 rfl rfl rfl rfl) $$ Hs112
  ihave #Hs78 := (gcBox_preconditionCheck_live_fn_spec env TermPost gcFn78 gcFn96 ⟨mkName 96⟩ p96 stdAlignTy (stdAlignVal 8) emp
      hlay2 stdAlignTy_hasNoSafePtrs std_abi_self_align hwf78 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hp96 hfr96 hwf96 hvsz96 rfl rfl rfl rfl rfl) $$ Hs96
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, hv2, hty2⟩; subst v2 ty2
  dsimp only [fr]; rw [hret59] at hlive
  let t3 := ln 3; let t4 := ln 4; let t5 := ln 5; let t6 := ln 6; let t7 := ln 7; let t8 := ln 8; let t9 := ln 9
  std_val_hb containers_widePtrWf hlive hwf1 Hp1 gc_u64_noSafePtrs at hbb0, hf1
  std_val_hb containers_widePtrWf hlive hwf2 Hp2 stdAlignTy_hasNoSafePtrs at hbb0, hf2
  gc_slc hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hlay3, hsz1
  gc_slc hlive pt9 id9 hprov9 Htok9 Hun9 at t9 with hbb0, hf9, hlay3, hsz1
  iapply (std_live_wp_assign_const_bool_uninit containers_widePtrWf)
  { exact hbb0 }; { rfl }; { rfl }; { exact hf9 }; { exact hlive.get (by live_mem) }; { exact hwf3 }
  inext; isplitl [Hun9]; { iexact Hun9 }; iintro Hp9
  std_load_un_hb containers_widePtrWf hlive Hun3 Hp9 Hp3 with hbb0, hf3, hf9, hwf3, gc_bool_noSafePtrs
  iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf3 }
  inext; isplitl [Hp3]; { iexact Hp3 }; isplitr; { itrivial }; iintro Hp3 _; dsimp only [StackFrame.jumpToBlock]
  gc_slc hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb1, hf4, hlay4, hsz0
  gc_slc hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb1, hf5, hlay1, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun5 Hp1 Hp5 with hbb1, hf5, hf1, hwf1, gc_u64_noSafePtrs
  gc_slc hlive pt6 id6 hprov6 Htok6 Hun6 at t6 with hbb1, hf6, hlay2, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun6 Hp2 Hp6 with hbb1, hf6, hf2, hwf2, stdAlignTy_hasNoSafePtrs
  iapply (std_live_wp_call_2 containers_widePtrWf
    (Pre := fun args => iprop(⌜args = [(.Int 8, u64Ty), (stdAlignVal 8, stdAlignTy)]⌝ ∗ emp))
    (Post := fun rv => iprop(⌜rv = .Tuple []⌝ ∗ emp)))
  { exact hbb1 }; { rfl }; { rfl }; { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact gc_u64_noSafePtrs }
  { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact stdAlignTy_hasNoSafePtrs }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hp78 }; { exact hfr78 }; { exact hwf78 }; { exact hvsz78 }
  { rfl }; { rfl }; { exact std_abi_self_unit }; { rfl }; { rfl }; { rfl }; { exact std_abi_self_u64 }; { exact std_abi_self_align }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hp5]; { iexact Hp5 }; isplitl [Hp6]; { iexact Hp6 }
  isplitr; { isplitr; { ipureintro; rfl }; itrivial }; isplitr; { iexact Hs78 }
  iintro %rv4 ⟨%hrv4, _⟩ _ Hp4 Hun5 Hun6; subst hrv4; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb6; dsimp only [StackFrame.jumpToBlock]
  gc_sd_unc hlive Htok6 Hun6 at t6 with hbb3, hf6, hlay2, hprov6
  gc_sd_unc hlive Htok5 Hun5 at t5 with hbb3, hf5, hlay1, hprov5
  gc_sdc hlive Htok4 Hp4 at t4 with hbb3, hf4, hlay4, hprov4
  std_goto_hb hbb3; dsimp only [StackFrame.jumpToBlock]
  gc_sdc hlive Htok3 Hp3 at t3 with hbb5, hf3, hlay3, hprov3
  gc_slc hlive pt7 id7 hprov7 Htok7 Hun7 at t7 with hbb5, hf7, hlay1, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun7 Hp1 Hp7 with hbb5, hf7, hf1, hwf1, gc_u64_noSafePtrs
  gc_slc hlive pt8 id8 hprov8 Htok8 Hun8 at t8 with hbb5, hf8, hlay2, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun8 Hp2 Hp8 with hbb5, hf8, hf2, hwf2, stdAlignTy_hasNoSafePtrs
  iapply (std_live_wp_assign_tuple2_uninit containers_widePtrWf (tup_ty := stdLayoutTy))
  { exact hbb5 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hf7 }; { exact hlive.get (by live_mem) }; { exact hf8 }; { exact hlive.get (by live_mem) }
  { exact hwf0 }; { exact hwf1 }; { exact hwf2 }; { exact gc_u64_noSafePtrs }; { exact stdAlignTy_hasNoSafePtrs }; { exact hval_tup }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp7]; { iexact Hp7 }; isplitl [Hp8]; { iexact Hp8 }; iintro Hp0 Hp7 Hp8
  gc_sdc hlive Htok8 Hp8 at t8 with hbb5, hf8, hlay2, hprov8
  gc_sdc hlive Htok7 Hp7 at t7 with hbb5, hf7, hlay1, hprov7
  iapply (std_return_fn_2_with1 containers_widePtrWf (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (tex := t9)
    (ret_ty := stdLayoutTy) (ty1 := u64Ty) (ty2 := stdAlignTy) (tyex := .Bool)
    (ret_val := .Tuple [.Int 8, stdAlignVal 8]) (v1 := .Int 8) (v2 := stdAlignVal 8) (vex := .Bool true))
  { rfl }; { exact hbb5 }; { rfl }; { rfl }; { exact hret59 }; { decide }; { decide }; { exact gc_ne_of_beq_false rfl }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hf9 }
  { exact hprov0 }; { exact hprov1 }; { exact hprov2 }; { exact hprov9 }
  { exact hlay0 }; { exact hlay1 }; { exact hlay2 }; { exact hlay3 }; { exact hwf0 }; { exact stdLayoutTy_hasNoSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  isplitl [Htok9]; { iexact Htok9 }; isplitl [Hp9]; { iexact Hp9 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  ipureintro; rfl

private theorem gcBox_layoutInner30_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (idLay idZst idIsize idUsize : AllocId) (ExtraZ : IProp GF) :
    let eL := gcLayoutCacheEntry (GF := GF) idLay
    let eZ := gcZstCacheEntry (GF := GF) env idZst
    let eI := gcIsizeMaxCacheEntry (GF := GF) idIsize
    let eU := gcUsizeMaxCacheEntry (GF := GF) idUsize
    let TokIU : IProp GF := iprop((∃ fI : Int, ⌜fI = 0 ∨ fI = 1 ∨ fI = 2⌝ ∗ cacheEntryLockTok X86_64 env eI fI) ∗
      (∃ fU : Int, ⌜fU = 0 ∨ fU = 1 ∨ fU = 2⌝ ∗ cacheEntryLockTok X86_64 env eU fU))
    staticInitLockInv X86_64 gcCacheN env gcLockGlobName [eL, eZ, eI, eU] ⊢@{IProp GF}
      live_fn_spec env TermPost gcFn30
        (fun args => iprop(⌜args = []⌝ ∗
          (∃ fIn : Int, ⌜fIn = 0 ∨ fIn = 1 ∨ fIn = 2⌝ ∗ cacheEntryLockTok X86_64 env eL fIn) ∗ (TokIU ∗ ExtraZ)))
        (fun ret_val => iprop(⌜ret_val = stdLayoutVal 8 8⌝ ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eL fPub) ∗ (TokIU ∗ ExtraZ))) := by
  intro eL eZ eI eU TokIU
  obtain ⟨p39, hp39, hfr39, hwf39, hvsz39⟩ := gc_dom_resolve env hpc hdom ⟨mkName 39⟩ gcFn39 gcFn39_get
  have hwf30 := function_wf_of_initOk containersMonoProg_initOk gcFn30_get
  have hu8_wf : (MiniRust.Ty.Int cacheU8IntTy).Wf X86_64 env.prog := by
    unfold MiniRust.Ty.Wf cacheU8IntTy MiniRust.Ty.checkWf IntType.checkWf; rfl
  have hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog := hpc ▸ gc_unit_wf _
  have hret_wf : eL.retTy.Wf X86_64 env.prog :=
    (Function.wf_locals_get (hpc ▸ hwf30.1) (rfl : gcFn30.locals.get (ln 0) = some stdLayoutTy)).1
  have hu64_wf : u64Ty.Wf X86_64 env.prog := hpc ▸ gc_u64_wf _
  have hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize X86_64) := by decide
  have hmemL : eL ∈ [eL, eZ, eI, eU] := List.mem_cons_self ..
  have hwfL0 : PromotedCacheInnerWf gcFn30 ⟨mkName 563⟩ ⟨mkName 562⟩ stdLayoutTy
      (ln 0) (ln 1) (ln 2) (cacheBb 4) (cacheBb 5) (cacheBb 6) (cacheBb 7) (cacheBb 8) (cacheBb 9) (cacheBb 0) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hwfL : PromotedCacheInnerWf gcFn30 eL.flagName eL.retBufName eL.retTy
      (ln 0) (ln 1) (ln 2) (cacheBb 4) (cacheBb 5) (cacheBb 6) (cacheBb 7) (cacheBb 8) (cacheBb 9) (cacheBb 0) := by
    dsimp only [eL, gcLayoutCacheEntry]; rw [gcLayoutFlagGlobName_eq, gcLayoutBufGlobName_eq]; exact hwfL0
  change _ ⊢@{IProp GF} live_fn_spec env TermPost gcFn30 _ (fun ret_val => iprop(eL.P ret_val ∗
    (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eL fPub) ∗ (TokIU ∗ ExtraZ)))
  iintro #Hinv
  ihave #Hs39 := gcBox_fromSizeAlignUnchecked39_live_fn_spec env hpc TermPost hdom idLay idZst idIsize idUsize $$ Hinv
  iapply (live_fn_spec_promotedCacheInner containers_widePtrWf env TermPost gcCacheN gcFn30
    gcLockGlobName [eL, eZ, eI, eU] eL (ln 0) (ln 1) (ln 2)
    (cacheBb 4) (cacheBb 5) (cacheBb 6) (cacheBb 7) (cacheBb 8) (cacheBb 9) (cacheBb 0)
    hwfL hmemL hret_wf hu8_wf hunit_wf hwf30.2 hmax1 (iprop(TokIU ∗ ExtraZ)))
  isplitr; · iexact Hinv
  isplitr; · iapply (cacheCheckDerefProp_of_noSafePtrs env TermPost eL.retTy eL.P (by dsimp only [eL, gcLayoutCacheEntry]; exact stdLayoutTy_hasNoSafePtrs))
  unfold livePromotedCacheInnerBody; imodintro
  iintro %tid %callers %caller_fr %fr_in %nb %ub %caller_ret_ptr %ret_ptr %up %rid %rsz %ral %exits
    %⟨hff, hfspa, hfbb, hfstmt, hfex, hflocs, hrprov, _, _, hrlay⟩ #_ _ ⟨HtokIU, HextraZ⟩ Hret_pts Hk
  iunfold live_frame_ret_pts at Hret_pts
  icases Hret_pts with ⟨%rid', %rsz', %ral', %⟨_, hrprov', _, _, hrlay', _⟩, Hrtok, Hrlive_uninit⟩
  have hrid_eq : rid' = rid := by rw [hrprov] at hrprov'; cases hrprov'; rfl
  have hsz_eq : rsz' = rsz := by rw [hrlay] at hrlay'; cases hrlay'; rfl
  have hal_eq : ral' = ral := by rw [hrlay] at hrlay'; cases hrlay'; rfl
  subst hrid_eq hsz_eq hal_eq
  let blk0 := bbAt gcFn30 (cacheBb 0); let blk3 := bbAt gcFn30 (cacheBb 3); let blk1 := bbAt gcFn30 (cacheBb 1)
  have hblk0 : fr_in.func.blocks.get fr_in.next_block = some blk0 := by rw [hff, hfbb]; rfl
  have heq0 : (fr_in.next_stmt == blk0.statements.len) = true := by rw [hfstmt]; rfl
  have hfty0 : fr_in.func.locals.get (ln 0) = some stdLayoutTy := by rw [hff]; rfl
  have hloc0 : fr_in.locals.get (ln 0) = some ret_ptr := by rw [hflocs]; rfl
  rw [show (callers ++ [caller_fr, fr_in] : SpecList (StackFrame (BasicMem X86_64))) = (callers ++ [caller_fr]) ++ [fr_in] by simp]
  iapply (gcBox_call_2_constInts
    (Pre := fun args => iprop(⌜args = [(.Int 8, u64Ty), (.Int 8, u64Ty)]⌝ ∗ TokIU))
    (Post := fun rv => iprop(⌜rv = stdLayoutVal 8 8⌝ ∗ TokIU)))
  { exact hblk0 }; { exact heq0 }; { rfl }; { exact hu64_wf }; { decide }; { exact hu64_wf }; { decide }
  { exact hfty0 }; { exact hloc0 }; { exact hp39 }; { exact hfr39 }; { exact hwf39 }; { exact hvsz39 }
  { rfl }; { rfl }; { exact std_abi_self_layout }; { rfl }; { rfl }; { exact std_abi_self_u64 }; { rfl }; { exact std_abi_self_u64 }
  inext; isplitl [Hrlive_uninit]; { dsimp only [eL, gcLayoutCacheEntry]; iexact Hrlive_uninit }
  isplitl [HtokIU]; { isplitr; { ipureintro; rfl }; iexact HtokIU }; isplitr; { iexact Hs39 }
  iintro %rv0 ⟨%hrv0, HtokIU⟩ _ Hp0; subst hrv0
  let fr3 : StackFrame (BasicMem X86_64) := fr_in.jumpToBlock ⟨mkName 3⟩
  have hblk3 : fr3.func.blocks.get fr3.next_block = some blk3 := by change fr_in.func.blocks.get ⟨mkName 3⟩ = _; rw [hff]; rfl
  iapply (live_wp_validate_local_noSafePtrs containers_widePtrWf env TermPost tid exits (callers ++ [caller_fr]) fr3 up blk3
    (ln 0) false stdLayoutTy ret_ptr (stdLayoutVal 8 8) hblk3 rfl rfl hfty0 hloc0 hret_wf stdLayoutTy_hasNoSafePtrs)
  inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
  let fr3' : StackFrame (BasicMem X86_64) := { fr3 with next_stmt := fr3.next_stmt + 1 }
  iapply (cfg_region_wp_goto env TermPost tid exits (callers ++ [caller_fr]) fr3' up blk3 ⟨mkName 1⟩ hblk3 rfl rfl)
  inext
  let fr1 : StackFrame (BasicMem X86_64) := fr3'.jumpToBlock ⟨mkName 1⟩
  have hblk1 : fr1.func.blocks.get fr1.next_block = some blk1 := by change fr_in.func.blocks.get ⟨mkName 1⟩ = _; rw [hff]; rfl
  iapply (cfg_region_wp_goto env TermPost tid exits (callers ++ [caller_fr]) fr1 up blk1 ⟨mkName 7⟩ hblk1 rfl rfl)
  inext
  let fr_sr : StackFrame (BasicMem X86_64) := fr1.jumpToBlock ⟨mkName 7⟩
  iapply (cfg_region_wp_exit env TermPost tid exits (cacheBb 7)
    { stack := (callers ++ [caller_fr]) ++ [fr_sr], state := .Enabled, unwind_payloads := up })
  isplitr; · (ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) fr_sr .Enabled up)
  rw [show ((callers ++ [caller_fr]) ++ [fr_sr] : SpecList (StackFrame (BasicMem X86_64))) = callers ++ [caller_fr, fr_sr] by simp]
  iapply Hk $$ %fr_sr %(stdLayoutVal 8 8)
  isplitr; · (ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩)
  isplitl [Hrtok]; · iexact Hrtok
  isplitl [Hp0]; · (dsimp only [eL, gcLayoutCacheEntry, cachePlace]; iexact Hp0)
  isplitr; · (dsimp only [eL, gcLayoutCacheEntry]; ipureintro; rfl)
  iframe HtokIU HextraZ

private theorem gcBox_layoutOuter23_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (idLay idZst idIsize idUsize : AllocId) :
    let eL := gcLayoutCacheEntry (GF := GF) idLay
    let eZ := gcZstCacheEntry (GF := GF) env idZst
    let eI := gcIsizeMaxCacheEntry (GF := GF) idIsize
    let eU := gcUsizeMaxCacheEntry (GF := GF) idUsize
    staticInitLockInv X86_64 gcCacheN env gcLockGlobName [eL, eZ, eI, eU] ⊢@{IProp GF}
      live_fn_spec env TermPost gcFn23
        (fun args => iprop(⌜args = []⌝))
        (fun rv => iprop(⌜rv = stdLayoutVal 8 8⌝)) := by
  intro eL eZ eI eU
  obtain ⟨p30, hp30, hfr30, hwf30, hvsz30⟩ := gc_dom_resolve env hpc hdom ⟨mkName 30⟩ gcFn30 gcFn30_get
  have hwf23 := function_wf_of_initOk containersMonoProg_initOk gcFn23_get
  have hu8_wf : (MiniRust.Ty.Int cacheU8IntTy).Wf X86_64 env.prog := by
    unfold MiniRust.Ty.Wf cacheU8IntTy MiniRust.Ty.checkWf IntType.checkWf; rfl
  have hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog := hpc ▸ gc_unit_wf _
  have hret_wf : eL.retTy.Wf X86_64 env.prog :=
    (Function.wf_locals_get (hpc ▸ hwf23.1) (rfl : gcFn23.locals.get (ln 0) = some stdLayoutTy)).1
  have hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize X86_64) := by decide
  have hwfL_out0 : PromotedCacheOuterWf gcFn23 ⟨mkName 561⟩ ⟨mkName 563⟩ ⟨mkName 562⟩ stdLayoutTy
      (ln 0) (ln 1) (ln 2) (cacheBb 6) (cacheBb 9) (cacheBb 10) [⟨mkName 563⟩] :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨cacheBb 10, rfl, .nil _ rfl⟩, rfl⟩
  have hwfL_out : PromotedCacheOuterWf gcFn23 gcLockGlobName eL.flagName eL.retBufName eL.retTy
      (ln 0) (ln 1) (ln 2) (cacheBb 6) (cacheBb 9) (cacheBb 10) [eL.flagName] := by
    dsimp only [eL, gcLayoutCacheEntry]; rw [gcLockGlobName_eq, gcLayoutFlagGlobName_eq, gcLayoutBufGlobName_eq]; exact hwfL_out0
  let ExtraZ : IProp GF := iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env eZ f)
  change _ ⊢@{IProp GF} live_fn_spec env TermPost gcFn23 (fun args => iprop(⌜args = []⌝)) eL.P
  iintro #Hinv
  ihave #Hin30 := gcBox_layoutInner30_live_fn_spec env hpc TermPost hdom idLay idZst idIsize idUsize ExtraZ $$ Hinv
  iapply (gcBox_promotedCacheOuter_withOthers env TermPost gcCacheN gcFn23 gcLockGlobName
    [eL, eZ, eI, eU] [eZ, eI, eU] eL ⟨mkName 30⟩ gcFn30 (ln 0) (ln 1) (ln 2)
    (cacheBb 9) (cacheBb 10) hwfL_out (List.Perm.refl _) rfl rfl rfl hret_wf hu8_wf hunit_wf hwf23.2 hmax1
    stdLayoutTy_hasNoSafePtrs p30 hp30 hfr30 hwf30 hvsz30 rfl rfl std_abi_self_layout rfl)
  isplitr; · iexact Hinv
  iapply (gcBox_live_fn_spec_wand env TermPost gcFn30 _ _ _ _ ?_ ?_) $$ Hin30
  · intro args; iintro ⟨%ha, HtokL0, Hothers⟩
    icases (BigSepL.bigSepL_cons (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).1 $$ Hothers with ⟨HZ, Hothers⟩
    icases (BigSepL.bigSepL_cons (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).1 $$ Hothers with ⟨HI, Hothers⟩
    icases (BigSepL.bigSepL_singleton (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).1 $$ Hothers with HU
    isplitr; · (ipureintro; exact ha)
    isplitl [HtokL0]; · (iexists 0; isplitr; { ipureintro; exact Or.inl rfl }; iexact HtokL0)
    isplitl [HI HU]; · iframe HI HU
    iexact HZ
  · intro rv; iintro ⟨%hrv, HpubL, ⟨⟨HI, HU⟩, HZ⟩⟩
    isplitr; · (dsimp only [eL, gcLayoutCacheEntry]; ipureintro; exact hrv)
    isplitl [HpubL]; · iexact HpubL
    iapply (BigSepL.bigSepL_cons (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).2
    isplitl [HZ]; · iexact HZ
    iapply (BigSepL.bigSepL_cons (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).2
    isplitl [HI]; · iexact HI
    iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).2
    iexact HU

/-! ### 2C. `exchange_malloc`, `Box::<u64>::new`, `Box::drop`, & `Box<u64>` DropGlue -/

private theorem gcBox_layoutSize_thin_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF) (p : MrThinPtr) (dq : DFrac) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn31
        (fun args => iprop(⌜args = [(.Ptr (p.widen none), stdLayoutRefTy)] ∧
            0 < p.addr ∧ (⟨3⟩ : Align).isAligned p.addr = true ∧
            SpecInt.inBounds (p.addr + 16) .Unsigned (Target.ptrSize X86_64) = true ∧ IsValidStdAlign 8⌝ ∗
          live_place_pts X86_64 env { ptr := p.widen none, aligned := true } dq (stdLayoutVal gcSz8.bytes 8) stdLayoutTy ∗
          live_place_inbounds X86_64 { ptr := p.widen none, aligned := true } ⟨16⟩))
        (fun rv => iprop(⌜rv = .Int gcSz8.bytes⌝ ∗
          live_place_pts X86_64 env { ptr := p.widen none, aligned := true } dq (stdLayoutVal gcSz8.bytes 8) stdLayoutTy ∗
          live_place_inbounds X86_64 { ptr := p.widen none, aligned := true } ⟨16⟩)) := by
  exact (gcBox_layoutSize_live_fn_spec env hpc TermPost (p.widen none) dq gcSz8.bytes 8).trans
    (gcBox_live_fn_spec_wand env TermPost gcFn31 _ _ _ _
      (fun _ => by iintro ⟨%⟨ha, h1, h2, h3, h4⟩, Hp, Hinb⟩; isplitr; { ipureintro; exact ⟨ha, rfl, h1, h2, h3, h4⟩ }; iframe Hp Hinb)
      (fun _ => by iintro H; iexact H))

private theorem gcBox_layoutAlign_thin_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF) (p : MrThinPtr) (dq : DFrac) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn85
        (fun args => iprop(⌜args = [(.Ptr (p.widen none), stdLayoutRefTy)] ∧
            0 < p.addr ∧ (⟨3⟩ : Align).isAligned p.addr = true ∧
            SpecInt.inBounds (p.addr + 16) .Unsigned (Target.ptrSize X86_64) = true ∧ IsValidStdAlign 8⌝ ∗
          live_place_pts X86_64 env { ptr := p.widen none, aligned := true } dq (stdLayoutVal gcSz8.bytes 8) stdLayoutTy ∗
          live_place_inbounds X86_64 { ptr := p.widen none, aligned := true } ⟨16⟩))
        (fun rv => iprop(⌜rv = stdAlignVal 8⌝ ∗
          live_place_pts X86_64 env { ptr := p.widen none, aligned := true } dq (stdLayoutVal gcSz8.bytes 8) stdLayoutTy ∗
          live_place_inbounds X86_64 { ptr := p.widen none, aligned := true } ⟨16⟩)) := by
  exact (gcBox_layoutAlign_live_fn_spec env hpc TermPost (p.widen none) dq gcSz8.bytes 8).trans
    (gcBox_live_fn_spec_wand env TermPost gcFn85 _ _ _ _
      (fun _ => by iintro ⟨%⟨ha, h1, h2, h3, h4⟩, Hp, Hinb⟩; isplitr; { ipureintro; exact ⟨ha, rfl, h1, h2, h3, h4⟩ }; iframe Hp Hinb)
      (fun _ => by iintro H; iexact H))

private theorem gcBox_allocAlloc67_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn67
        (fun args => iprop(⌜args = [(stdLayoutVal gcSz8.bytes 8, stdLayoutTy)]⌝))
        (fun rv => iprop(∃ (aid : AllocId) (ptr : MrThinPtr),
          ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ gcAl8.isAligned ptr.addr = true ∧
            SpecInt.inBounds (ptr.addr + gcSz8.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
            SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
            ptr.provenance = some (aid, ())⌝ ∗
          stackSlotTok X86_64 aid .Heap ptr.addr gcSz8 gcAl8 ∗
          live_place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) gcU64Ty)) := by
  obtain ⟨p84, hp84, hfr84, hwf84, hvsz84⟩ := gc_dom_resolve env hpc hdom ⟨mkName 84⟩ gcFn84 gcFn84_get
  obtain ⟨p31, hp31, hfr31, hwf31, hvsz31⟩ := gc_dom_resolve env hpc hdom ⟨mkName 31⟩ gcFn31 gcFn31_get
  obtain ⟨p85, hp85, hfr85, hwf85, hvsz85⟩ := gc_dom_resolve env hpc hdom ⟨mkName 85⟩ gcFn85 gcFn85_get
  obtain ⟨p87, hp87, hfr87, hwf87, hvsz87⟩ := gc_dom_resolve env hpc hdom ⟨mkName 87⟩ gcFn87 gcFn87_get
  have hwf67 := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn67_get).1
  iapply (std_live_fn_spec_allocAlloc containers_widePtrWf rfl env TermPost
    gcFn67 gcFn84 gcFn31 gcFn85 gcFn87 ⟨mkName 84⟩ ⟨mkName 31⟩ ⟨mkName 85⟩ ⟨mkName 87⟩
    p84 p31 p85 p87 (ln 2) (ln 3) (ln 4) (ln 5) (ln 6)
    (cacheBb 0) (cacheBb 9) (cacheBb 1) (cacheBb 10) (cacheBb 3) (cacheBb 11) (cacheBb 5) (cacheBb 12) (cacheBb 7)
    [] [] [.Validate (.Local (ln 5)) false] []
    (some (cacheBb 2)) (some (cacheBb 4)) (some (cacheBb 6)) (some (cacheBb 8))
    false false gcU64Ty gcSz8 gcAl8 8 gc_validAlign8
    hwf67 rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (Or.inl rfl) rfl rfl (Or.inl rfl) rfl rfl (Or.inr rfl) rfl rfl (Or.inl rfl) rfl
    hp84 hfr84 hwf84 hvsz84 rfl rfl rfl
    hp31 hfr31 hwf31 hvsz31 rfl rfl ⟨ln 1, rfl, rfl⟩
    hp85 hfr85 hwf85 hvsz85 rfl rfl ⟨ln 1, rfl, rfl⟩
    hp87 hfr87 hwf87 hvsz87 rfl rfl ⟨ln 1, ln 2, rfl, rfl, rfl⟩)
  isplitr
  · iapply (std_live_fn_spec_rustNoAllocShim containers_widePtrWf env TermPost gcFn84 (cacheBb 0) hwf84 rfl rfl rfl rfl rfl)
  isplitr
  · iintro %p %dq; exact gcBox_layoutSize_thin_spec env hpc TermPost p dq
  isplitr
  · iintro %p %dq; exact gcBox_layoutAlign_thin_spec env hpc TermPost p dq
  · iapply (std_live_fn_spec_rustAlloc containers_widePtrWf env TermPost gcFn87 (ln 3)
      (cacheBb 0) (cacheBb 1) (cacheBb 2) gcU64Ty gcSz8 gcAl8 8
      rfl (by decide) (by decide) rfl rfl rfl gc_validAlign8 (by decide) (by decide)
      hwf87 rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl)

private theorem gcBox_nonNullNew69_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (ptr : MrThinPtr) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn69
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdThinRawTy)] ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Variant 1 (.Tuple [.Ptr (ptr.widen none)])⌝)) := by
  by_cases hnz : ptr.addr = 0
  · unfold live_fn_spec live_fn_wp; imodintro
    iintro %_ %_ %_ %_ %_ %_ %_ %_ %_ %_ %_ %_ %_ %_ %⟨_, _, hne⟩ _ _ _ _
    exact False.elim (hne hnz)
  obtain ⟨p141, hp141, hfr141, hwf141, hvsz141⟩ := gc_dom_resolve env hpc hdom ⟨mkName 141⟩ gcFn141 gcFn141_get
  obtain ⟨p136, hp136, hfr136, hwf136, hvsz136⟩ := gc_dom_resolve env hpc hdom ⟨mkName 136⟩ gcFn136 gcFn136_get
  obtain ⟨p124, hp124, hfr124, hwf124, hvsz124⟩ := gc_dom_resolve env hpc hdom ⟨mkName 124⟩ gcFn124 gcFn124_get
  obtain ⟨p108, hp108, hfr108, hwf108, hvsz108⟩ := gc_dom_resolve env hpc hdom ⟨mkName 108⟩ gcFn108 gcFn108_get
  obtain ⟨p107, hp107, hfr107, hwf107, hvsz107⟩ := gc_dom_resolve env hpc hdom ⟨mkName 107⟩ gcFn107 gcFn107_get
  obtain ⟨p89, hp89, hfr89, hwf89, hvsz89⟩ := gc_dom_resolve env hpc hdom ⟨mkName 89⟩ gcFn89 gcFn89_get
  obtain ⟨p94, hp94, hfr94, hwf94, hvsz94⟩ := gc_dom_resolve env hpc hdom ⟨mkName 94⟩ gcFn94 gcFn94_get
  obtain ⟨p90, hp90, hfr90, hwf90, hvsz90⟩ := gc_dom_resolve env hpc hdom ⟨mkName 90⟩ gcFn90 gcFn90_get
  have hwf69 := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn69_get).1
  have habi_raw := gcBox_rawPtr_abiCompat
  iapply (std_live_fn_spec_nonNullNew containers_widePtrWf env TermPost
    gcFn69 gcFn89 gcFn90 ⟨mkName 89⟩ ⟨mkName 90⟩ (ln 2) (ln 3) (ln 4) (ln 5)
    (cacheBb 0) (cacheBb 1) (cacheBb 3) (cacheBb 5) (cacheBb 7) (cacheBb 9) (cacheBb 10) (cacheBb 11)
    (some (cacheBb 2)) (some (cacheBb 8)) ⟨[(0, cacheBb 5)]⟩ (cacheBb 4)
    (.Raw .None) (.Raw .None) (.Tuple [(Size.ZERO, stdNonNullThinTy)] ⟨gcSz8, gcAl8, none⟩ none)
    p89 p90 ptr rfl rfl habi_raw habi_raw rfl hwf69 rfl rfl rfl
    (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl
    hp89 hfr89 hwf89 hvsz89 rfl rfl rfl rfl
    hp90 hfr90 hwf90 hvsz90 rfl rfl rfl rfl)
  isplitr
  · have hdec_nz : decide (ptr.addr = 0) = false := decide_eq_false hnz
    rw [← hdec_nz]
    iapply (std_live_fn_spec_mutPtrIsNull containers_widePtrWf env TermPost
      gcFn89 gcFn107 gcFn108 ⟨mkName 107⟩ ⟨mkName 108⟩ (ln 2) (ln 3)
      (cacheBb 0) (cacheBb 1) (cacheBb 3) (cacheBb 5) (cacheBb 6) (some (cacheBb 2)) (some (cacheBb 4))
      (.Raw .None) (.Raw .None) (.Raw .None) (.Raw .None) p107 p108 ptr
      rfl rfl rfl rfl hwf89 rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hp107 hfr107 hwf107 hvsz107 rfl rfl rfl rfl habi_raw
      hp108 hfr108 hwf108 hvsz108 rfl rfl rfl rfl habi_raw)
    isplitr
    · iapply (std_live_fn_spec_mutPtrCastConst containers_widePtrWf env TermPost
        gcFn107 (ln 2) (ln 3) (ln 4) (cacheBb 0) (.Raw .None) (.Raw .None) ptr
        rfl rfl rfl rfl (fun _ h => by cases h) (fun h => by cases h) hwf107 rfl rfl rfl
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl)
    · iapply (std_live_fn_spec_constPtrIsNull containers_widePtrWf rfl rfl env TermPost
        gcFn108 gcFn124 ⟨mkName 124⟩ (ln 2) (ln 3) (ln 4) (ln 5)
        (cacheBb 0) (cacheBb 1) (cacheBb 3) (some (cacheBb 2)) (.Raw .None) p124 ptr
        rfl rfl hwf108 rfl rfl rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hp124 hfr124 hwf124 hvsz124 rfl rfl rfl rfl)
      iapply (std_live_fn_spec_constPtrIsNullRuntime containers_widePtrWf env TermPost
        gcFn124 gcFn136 ⟨mkName 136⟩ (ln 2) (ln 3) (cacheBb 0) (cacheBb 1) (cacheBb 3) (some (cacheBb 2)) p136 ptr
        hwf124 rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rfl rfl rfl rfl rfl rfl rfl hp136 hfr136 hwf136 hvsz136 rfl rfl rfl rfl)
      have hs141 := std_live_fn_spec_rawPtrCast containers_widePtrWf env TermPost
        gcFn141 (ln 2) (ln 3) (cacheBb 0) (.Raw .None) (.Raw .None) ptr
        rfl rfl rfl rfl (fun _ h => by cases h) (fun h => by cases h) hwf141 rfl rfl rfl
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rfl rfl rfl rfl rfl
      exact hs141.trans (std_live_fn_spec_constPtrAddr containers_widePtrWf rfl env TermPost
        gcFn136 gcFn141 ⟨mkName 141⟩ (ln 2) (ln 3) (cacheBb 0) (cacheBb 1) (cacheBb 3) (some (cacheBb 2))
        (.Raw .None) (.Raw .None) p141 (ptr.widen none) (Or.inl rfl) rfl ⟨gcSz8, rfl⟩
        hwf136 rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rfl rfl rfl rfl rfl rfl rfl hp141 hfr141 hwf141 hvsz141 rfl rfl rfl rfl habi_raw)
  · iapply (std_live_fn_spec_nonNullNewUnchecked containers_widePtrWf env TermPost
      gcFn90 gcFn94 ⟨mkName 94⟩ (ln 2) (ln 6)
      (cacheBb 0) (cacheBb 1) (cacheBb 3) (cacheBb 4) (cacheBb 7) (cacheBb 8) (some (cacheBb 2))
      .None p94 ptr none (Or.inl rfl) rfl hwf90 rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hp94 hfr94 hwf94 hvsz94 rfl rfl rfl)
    exact gcBox_chkUb94_live_fn_spec env hpc TermPost hdom

private theorem gcBox_castSlice68_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (ptr : MrThinPtr) (len : Int) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn68
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdNonNullThinTy), (.Int len, u64Ty)]⌝))
        (fun rv => iprop(⌜rv = .Ptr (ptr.widen (some (.ElementCount len)))⌝)) := by
  obtain ⟨p88, hp88, hfr88, hwf88, hvsz88⟩ := gc_dom_resolve env hpc hdom ⟨mkName 88⟩ gcFn88 gcFn88_get
  obtain ⟨p35, hp35, hfr35, hwf35, hvsz35⟩ := gc_dom_resolve env hpc hdom ⟨mkName 35⟩ gcFn35 gcFn35_get
  obtain ⟨p135, hp135, hfr135, hwf135, hvsz135⟩ := gc_dom_resolve env hpc hdom ⟨mkName 135⟩ gcFn135 gcFn135_get
  obtain ⟨p123, hp123, hfr123, hwf123, hvsz123⟩ := gc_dom_resolve env hpc hdom ⟨mkName 123⟩ gcFn123 gcFn123_get
  obtain ⟨p105, hp105, hfr105, hwf105, hvsz105⟩ := gc_dom_resolve env hpc hdom ⟨mkName 105⟩ gcFn105 gcFn105_get
  obtain ⟨p94, hp94, hfr94, hwf94, hvsz94⟩ := gc_dom_resolve env hpc hdom ⟨mkName 94⟩ gcFn94 gcFn94_get
  obtain ⟨p106, hp106, hfr106, hwf106, hvsz106⟩ := gc_dom_resolve env hpc hdom ⟨mkName 106⟩ gcFn106 gcFn106_get
  have hwf68 := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn68_get).1
  iapply (std_live_fn_spec_nonNullCastSlice containers_widePtrWf env TermPost
    gcFn68 gcFn88 ⟨mkName 88⟩ p88 (ln 3) (ln 4) (cacheBb 0) (cacheBb 3) (cacheBb 1)
    [.Validate (.Local (ln 0)) false] (some (cacheBb 2)) ptr len
    hwf68 rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl (Or.inr rfl) rfl
    hp88 hfr88 hwf88 hvsz88 rfl rfl ⟨ln 1, ln 2, rfl, rfl, rfl⟩)
  have hf0 : gcFn88.locals.get (ln 0) = some stdNonNullSliceTy := rfl
  have hf1 : gcFn88.locals.get (ln 1) = some stdNonNullThinTy := rfl
  have hf2 : gcFn88.locals.get (ln 2) = some u64Ty := rfl
  have hf3 : gcFn88.locals.get (ln 3) = some (.Ptr (.Raw .ElementCount)) := rfl
  have hf4 : gcFn88.locals.get (ln 4) = some stdThinRawTy := rfl
  have hf5 : gcFn88.locals.get (ln 5) = some stdNonNullThinTy := rfl
  have hf6 : gcFn88.locals.get (ln 6) = some u64Ty := rfl
  have hwf0 := (Function.wf_locals_get hwf88 hf0).1; have hwf1 := (Function.wf_locals_get hwf88 hf1).1
  have hwf2 := (Function.wf_locals_get hwf88 hf2).1; have hwf3 := (Function.wf_locals_get hwf88 hf3).1
  have hwf4 := (Function.wf_locals_get hwf88 hf4).1
  have hlay0 : stdNonNullSliceTy.layout? X86_64 = some (.Sized gcSz16 gcAl8) := rfl
  have hlay1 : stdNonNullThinTy.layout? X86_64 = some (.Sized gcSz8 gcAl8) := rfl
  have hlay2 : u64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := rfl
  have hlay3 : (MiniRust.Ty.Ptr (.Raw .ElementCount)).layout? X86_64 = some (.Sized gcSz16 gcAl8) := rfl
  have ⟨hsz8, hsz16⟩ : Target.validSize X86_64 gcSz8 = true ∧ Target.validSize X86_64 gcSz16 = true := by decide
  have hno3 : (MiniRust.Ty.Ptr (.Raw .ElementCount)).hasNoSafePtrs = true := by cbv
  have hbb0 : gcFn88.blocks.get (cacheBb 0) = some (bbAt gcFn88 (cacheBb 0)) := rfl
  have hbb7 : gcFn88.blocks.get (cacheBb 7) = some (bbAt gcFn88 (cacheBb 7)) := rfl
  have hbb1 : gcFn88.blocks.get (cacheBb 1) = some (bbAt gcFn88 (cacheBb 1)) := rfl
  have hbb8 : gcFn88.blocks.get (cacheBb 8) = some (bbAt gcFn88 (cacheBb 8)) := rfl
  have hbb3 : gcFn88.blocks.get (cacheBb 3) = some (bbAt gcFn88 (cacheBb 3)) := rfl
  have hbb9 : gcFn88.blocks.get (cacheBb 9) = some (bbAt gcFn88 (cacheBb 9)) := rfl
  have hbb5 : gcFn88.blocks.get (cacheBb 5) = some (bbAt gcFn88 (cacheBb 5)) := rfl
  have hret88 : gcFn88.ret = ln 0 := rfl
  refine std_enter_fn_2 env TermPost gcFn88 (ln 3) (ln 1) (ln 2) stdNonNullSliceTy stdNonNullThinTy u64Ty
    gcSz16 gcSz8 gcSz8 gcAl8 gcAl8 gcAl8 _ _
    rfl hf0 hf1 hf2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hlay0 hlay1 hlay2 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨%harg, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, hv2, hty2⟩; subst v2 ty2
  dsimp only [fr]; rw [hret88] at hlive
  icases (live_place_pts_extract_val_valid env { ptr := p1.widen none, aligned := true } (.own 1)
    (.Ptr (ptr.widen none)) stdNonNullThinTy) $$ Hp1 with ⟨Hp1, #Hv1⟩
  icases (std_nonNullThin_val_valid_unpack env (.Ptr (ptr.widen none))) $$ Hv1 with ⟨%p_nn, %⟨hp_nn_eq, hptr_nz⟩, #Hv1_raw⟩
  have hp_nn : p_nn = ptr := by
    injection hp_nn_eq with hpw; exact congrArg Pointer.thin_pointer hpw.symm
  subst p_nn
  ihave %hptr_inb := (show val_valid X86_64 env (.Ptr (ptr.widen none)) (.Ptr (.Raw .None)) ⊢
      ⌜SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true⌝ by
    unfold val_valid ptr_valid; dsimp only [ThinPointer.widen]; iintro ⟨%h, _⟩; ipureintro; exact h) $$ Hv1_raw
  icases (live_place_pts_extract_val_valid env { ptr := p2.widen none, aligned := true } (.own 1)
    (.Int len) u64Ty) $$ Hp2 with ⟨Hp2, #Hv2⟩
  ihave %hlen_rep := (show val_valid X86_64 env (.Int len) u64Ty ⊢ ⌜u64IntTy.canRepresent len = true⌝ by
    unfold val_valid; iintro %h; ipureintro; exact h) $$ Hv2
  ihave #Hs35 := std_live_fn_spec_nonNullAsPtr containers_widePtrWf env TermPost gcFn35 (ln 2) (cacheBb 0)
    .None ptr none (Or.inl rfl) rfl hwf35 rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl
  ihave #Hs135 := live_fn_spec_from_raw_parts_mut containers_widePtrWf env TermPost gcFn135
    (ln 0) (ln 1) (ln 2) (ln 3) (ln 4) (cacheBb 0) (.Raw .None) ptr len rfl rfl hwf135 rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl
  ihave #Hs123 := (live_fn_spec_slice_from_raw_parts_mut containers_widePtrWf env TermPost gcFn123 gcFn135 ⟨mkName 135⟩
    (ln 0) (ln 1) (ln 2) (ln 3) (ln 4) (ln 1) (ln 2) (cacheBb 0) (cacheBb 1) (cacheBb 2) (cacheBb 3)
    (.Raw .None) ptr len [] rfl rfl hwf123 rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl (Or.inl rfl) rfl
    p135 hp135 hfr135 hwf135 hvsz135 rfl rfl rfl rfl rfl) $$ Hs135
  ihave #Hs105 := (live_fn_spec_slice_from_raw_parts_mut containers_widePtrWf env TermPost gcFn105 gcFn123 ⟨mkName 123⟩
    (ln 0) (ln 1) (ln 2) (ln 3) (ln 4) (ln 1) (ln 2) (cacheBb 0) (cacheBb 1) (cacheBb 2) (cacheBb 3)
    (.Raw .None) ptr len [] rfl rfl hwf105 rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl (Or.inl rfl) rfl
    p123 hp123 hfr123 hwf123 hvsz123 rfl rfl rfl rfl rfl) $$ Hs123
  ihave #Hs94 := gcBox_chkUb94_live_fn_spec env hpc TermPost hdom
  ihave #Hs106 := (std_live_fn_spec_nonNullNewUnchecked containers_widePtrWf env TermPost
    gcFn106 gcFn94 ⟨mkName 94⟩ (ln 2) (ln 6)
    (cacheBb 0) (cacheBb 1) (cacheBb 3) (cacheBb 4) (cacheBb 7) (cacheBb 8) (some (cacheBb 2))
    .ElementCount p94 ptr (some (.ElementCount len)) (Or.inr rfl) ⟨len, rfl, hlen_rep⟩ hwf106 rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hp94 hfr94 hwf94 hvsz94 rfl rfl rfl) $$ Hs94
  let t3 := ln 3; let t4 := ln 4; let t5 := ln 5; let t6 := ln 6
  std_val_hb containers_widePtrWf hlive hwf1 Hp1 stdNonNullThinTy_hasNoSafePtrs at hbb0, hf1
  std_val_hb containers_widePtrWf hlive hwf2 Hp2 gc_u64_noSafePtrs at hbb0, hf2
  gc_slc hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hlay3, hsz16
  gc_slc hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb0, hf4, gc_rawPtr_layout, hsz8
  gc_slc hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb0, hf5, hlay1, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun5 Hp1 Hp5 with hbb0, hf5, hf1, hwf1, stdNonNullThinTy_hasNoSafePtrs
  iapply (std_live_wp_call_1 containers_widePtrWf
    (Pre := fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdNonNullThinTy)] ∧
      SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ ptr.addr ≠ 0⌝))
    (Post := fun rv => iprop(⌜rv = .Ptr (ptr.widen none)⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact stdNonNullThinTy_hasNoSafePtrs }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hp35 }; { exact hfr35 }; { exact hwf35 }; { exact hvsz35 }
  { rfl }; { rfl }; { exact gcBox_rawPtr_abiCompat }; { rfl }; { rfl }; { exact std_abi_self_nonNull .None (Or.inl rfl) }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hp5]; { iexact Hp5 }
  isplitr; { ipureintro; exact ⟨rfl, hptr_inb, hptr_nz⟩ }; isplitr; { iexact Hs35 }
  iintro %rv4 %hrv4 _ Hp4 Hun5; subst hrv4; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb7; dsimp only [StackFrame.jumpToBlock]
  gc_sd_unc hlive Htok5 Hun5 at t5 with hbb1, hf5, hlay1, hprov5
  gc_slc hlive pt6 id6 hprov6 Htok6 Hun6 at t6 with hbb1, hf6, hlay2, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun6 Hp2 Hp6 with hbb1, hf6, hf2, hwf2, gc_u64_noSafePtrs
  iapply (std_live_wp_call_2 containers_widePtrWf
    (Pre := fun args => iprop(⌜args = [(.Ptr (ptr.widen none), .Ptr (.Raw .None)), (.Int len, .Int (IntType.usizeTy X86_64))] ∧
      SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ (IntType.usizeTy X86_64).canRepresent len = true⌝))
    (Post := fun rv => iprop(⌜rv = .Ptr (ptr.widen (some (.ElementCount len)))⌝)))
  { exact hbb1 }; { rfl }; { rfl }; { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf4 }; { exact gc_rawPtr_noSafePtrs }
  { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact gc_u64_noSafePtrs }
  { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hp105 }; { exact hfr105 }; { exact hwf105 }; { exact hvsz105 }
  { rfl }; { rfl }; { exact std_abi_self_rawPtr .ElementCount (Or.inr rfl) }; { rfl }; { rfl }; { rfl }
  { exact gcBox_rawPtr_abiCompat }; { exact std_abi_self_u64 }
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp4]; { iexact Hp4 }; isplitl [Hp6]; { iexact Hp6 }
  isplitr; { ipureintro; exact ⟨rfl, hptr_inb, hlen_rep⟩ }
  isplitr; { iexact Hs105 }
  iintro %rv3 %hrv3 _ Hp3 Hun4 Hun6; subst hrv3; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb8; dsimp only [StackFrame.jumpToBlock]
  gc_sd_unc hlive Htok6 Hun6 at t6 with hbb3, hf6, hlay2, hprov6
  gc_sd_unc hlive Htok4 Hun4 at t4 with hbb3, hf4, gc_rawPtr_layout, hprov4
  iapply (std_live_wp_call_1 containers_widePtrWf
    (Pre := fun args => iprop(⌜args = [(.Ptr (ptr.widen (some (.ElementCount len))), .Ptr (.Raw .ElementCount))] ∧
      SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ ptr.addr ≠ 0⌝))
    (Post := fun rv => iprop(⌜rv = .Ptr (ptr.widen (some (.ElementCount len)))⌝)))
  { exact hbb3 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf3 }; { exact hno3 }
  { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hp106 }; { exact hfr106 }; { exact hwf106 }; { exact hvsz106 }
  { rfl }; { rfl }; { exact std_abi_self_nonNull .ElementCount (Or.inr rfl) }; { rfl }; { rfl }
  { exact std_abi_self_rawPtr .ElementCount (Or.inr rfl) }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp3]; { iexact Hp3 }
  isplitr; { ipureintro; exact ⟨rfl, hptr_inb, hptr_nz⟩ }; isplitr; { iexact Hs106 }
  iintro %rv0 %hrv0 _ Hp0 Hun3; subst hrv0; dsimp only [StackFrame.jumpToBlock]
  std_val_hb containers_widePtrWf hlive hwf0 Hp0 stdNonNullSliceTy_hasNoSafePtrs at hbb9, hf0
  std_goto_hb hbb9; dsimp only [StackFrame.jumpToBlock]
  gc_sd_unc hlive Htok3 Hun3 at t3 with hbb5, hf3, hlay3, hprov3
  iapply (std_return_fn_2 containers_widePtrWf (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2)
    (ret_ty := stdNonNullSliceTy) (ty1 := stdNonNullThinTy) (ty2 := u64Ty)
    (ret_val := .Ptr (ptr.widen (some (.ElementCount len)))) (v1 := .Ptr (ptr.widen none)) (v2 := .Int len))
  { rfl }; { exact hbb5 }; { rfl }; { rfl }; { exact hret88 }; { decide }; { decide }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }
  { exact hprov0 }; { exact hprov1 }; { exact hprov2 }
  { exact hlay0 }; { exact hlay1 }; { exact hlay2 }; { exact hwf0 }; { exact stdNonNullSliceTy_hasNoSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  ipureintro; rfl

private theorem gcBox_globalAllocate33_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (p_g : Pointer (BasicProvenance Unit)) (dq_g : DFrac) :
    ⊢@{IProp GF}
      let okPost : MrValue → IProp GF := fun rv => iprop(∃ (aid : AllocId) (ptr : MrThinPtr),
        ⌜rv = .Variant 0 (.Tuple [.Ptr (ptr.widen (some (.ElementCount gcSz8.bytes)))]) ∧
          ptr.addr > 0 ∧ gcAl8.isAligned ptr.addr = true ∧
          SpecInt.inBounds (ptr.addr + gcSz8.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
          ptr.provenance = some (aid, ())⌝ ∗
        stackSlotTok X86_64 aid .Heap ptr.addr gcSz8 gcAl8 ∗
        live_place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) gcU64Ty)
      live_fn_spec env TermPost gcFn33
        (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (stdLayoutVal gcSz8.bytes 8, stdLayoutTy)] ∧
            p_g.metadata = none⌝ ∗
          live_place_pts X86_64 env { ptr := p_g, aligned := true } dq_g (.Tuple []) MiniRust.unitTy ∗
          live_place_inbounds X86_64 { ptr := p_g, aligned := true } ⟨0⟩))
        (fun rv => iprop(okPost rv ∗
          live_place_pts X86_64 env { ptr := p_g, aligned := true } dq_g (.Tuple []) MiniRust.unitTy ∗
          live_place_inbounds X86_64 { ptr := p_g, aligned := true } ⟨0⟩)) := by
  dsimp only
  obtain ⟨p41, hp41, hfr41, hwf41, hvsz41⟩ := gc_dom_resolve env hpc hdom ⟨mkName 41⟩ gcFn41 gcFn41_get
  obtain ⟨p52, hp52, hfr52, hwf52, hvsz52⟩ := gc_dom_resolve env hpc hdom ⟨mkName 52⟩ gcFn52 gcFn52_get
  obtain ⟨p31, hp31, hfr31, hwf31, hvsz31⟩ := gc_dom_resolve env hpc hdom ⟨mkName 31⟩ gcFn31 gcFn31_get
  obtain ⟨p67, hp67, hfr67, hwf67, hvsz67⟩ := gc_dom_resolve env hpc hdom ⟨mkName 67⟩ gcFn67 gcFn67_get
  obtain ⟨p69, hp69, hfr69, hwf69, hvsz69⟩ := gc_dom_resolve env hpc hdom ⟨mkName 69⟩ gcFn69 gcFn69_get
  obtain ⟨p70, hp70, hfr70, hwf70, hvsz70⟩ := gc_dom_resolve env hpc hdom ⟨mkName 70⟩ gcFn70 gcFn70_get
  obtain ⟨p71, hp71, hfr71, hwf71, hvsz71⟩ := gc_dom_resolve env hpc hdom ⟨mkName 71⟩ gcFn71 gcFn71_get
  obtain ⟨p68, hp68, hfr68, hwf68, hvsz68⟩ := gc_dom_resolve env hpc hdom ⟨mkName 68⟩ gcFn68 gcFn68_get
  have hwf33 := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn33_get).1
  iapply (std_live_fn_spec_globalAllocate containers_widePtrWf env TermPost
    gcFn33 gcFn41 ⟨mkName 41⟩ p41 (ln 3) (ln 4) (cacheBb 0) (cacheBb 3) (cacheBb 1)
    [.Validate (.Local (ln 0)) false] (some (cacheBb 2)) p_g dq_g gcU64Ty gcSz8 gcAl8 8
    hwf33 rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl (Or.inr rfl) rfl
    hp41 hfr41 hwf41 hvsz41 rfl rfl ⟨ln 1, ln 2, ln 3, rfl, rfl, rfl, rfl⟩)
  iapply (std_live_fn_spec_allocImpl containers_widePtrWf rfl env TermPost
    gcFn41 gcFn52 ⟨mkName 52⟩ p52 (ln 4) (ln 5) (ln 6) (cacheBb 0) (cacheBb 3) (cacheBb 1)
    [.Validate (.Local (ln 0)) false] (some (cacheBb 2))
    Size.ZERO gcSz16 ⟨Size.fromBytesConst 24, gcAl8, none⟩ p_g dq_g gcU64Ty gcSz8 gcAl8 8 gc_validAlign8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    hwf41 rfl rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (Or.inr rfl) rfl
    hp52 hfr52 hwf52 hvsz52 rfl rfl ⟨ln 1, ln 2, rfl, rfl, rfl⟩)
  iapply (std_live_fn_spec_allocImplRuntime containers_widePtrWf rfl rfl env TermPost
    gcFn52 gcFn31 gcFn67 gcFn69 gcFn70 gcFn71 gcFn68
    ⟨mkName 31⟩ ⟨mkName 67⟩ ⟨mkName 69⟩ ⟨mkName 70⟩ ⟨mkName 71⟩ ⟨mkName 68⟩
    p31 p67 p69 p70 p71 p68
    (ln 3) (ln 4) (ln 8) (ln 9) (ln 10) (ln 12) (ln 13) (ln 14) (ln 15) (ln 16)
    (ln 17) (ln 18) (ln 19) (ln 22) (ln 23) (ln 24) (ln 25)
    (cacheBb 0) (cacheBb 33) (cacheBb 1) (cacheBb 3) (cacheBb 4) (cacheBb 7) (cacheBb 36) (cacheBb 12) (cacheBb 16)
    (cacheBb 38) (cacheBb 18) (cacheBb 39) (cacheBb 21) (cacheBb 40) (cacheBb 23) (cacheBb 26) (cacheBb 28)
    (cacheBb 42) (cacheBb 31) (cacheBb 17) (cacheBb 20)
    [] [] [.Validate (.Local (ln 16)) false] [.Validate (.Local (ln 15)) false]
    [.Validate (.Local (ln 14)) false] [.Validate (.Local (ln 23)) false] []
    (some (cacheBb 2)) (some (cacheBb 13)) (some (cacheBb 19)) (some (cacheBb 22))
    (some (cacheBb 24)) (some (cacheBb 32))
    (switchInfo (bbAt gcFn52 (cacheBb 3))).1 (switchInfo (bbAt gcFn52 (cacheBb 4))).1 (switchInfo (bbAt gcFn52 (cacheBb 23))).1
    (switchInfo (bbAt gcFn52 (cacheBb 3))).2 (switchInfo (bbAt gcFn52 (cacheBb 4))).2 (switchInfo (bbAt gcFn52 (cacheBb 23))).2
    stdI64IntTy gcSz8 gcAl8
    (.Tuple [(Size.ZERO, stdNonNullSliceTy)] ⟨gcSz16, gcAl8, none⟩ none)
    gcU64Ty gcSz8 gcAl8 8 (by decide) gc_validAlign8 rfl (by decide) rfl rfl rfl
    hwf52 rfl rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (Or.inl rfl) rfl rfl rfl rfl rfl (Or.inl rfl) rfl rfl
    rfl (Or.inr rfl) rfl rfl (Or.inr rfl) rfl rfl (Or.inr rfl) rfl rfl rfl
    rfl (Or.inr rfl) rfl rfl rfl (Or.inl rfl)
    hp31 hfr31 hwf31 hvsz31 rfl rfl ⟨ln 1, rfl, rfl⟩
    hp67 hfr67 hwf67 hvsz67 rfl rfl ⟨ln 1, rfl, rfl⟩
    hp69 hfr69 hwf69 hvsz69 rfl rfl ⟨ln 1, rfl, rfl⟩
    hp70 hfr70 hwf70 hvsz70 rfl rfl ⟨ln 1, ln 2, rfl, rfl, rfl⟩
    hp71 hfr71 hwf71 hvsz71 rfl rfl ⟨ln 1, rfl, rfl⟩
    hp68 hfr68 hwf68 hvsz68 rfl rfl ⟨ln 1, ln 2, rfl, rfl, rfl⟩)
  isplitr
  · iintro %p %dq; exact gcBox_layoutSize_thin_spec env hpc TermPost p dq
  isplitr
  · exact gcBox_allocAlloc67_live_fn_spec env hpc TermPost hdom
  isplitr
  · iintro %ptr; exact gcBox_nonNullNew69_live_fn_spec env hpc TermPost hdom ptr
  isplitr
  · iintro %ptr
    exact std_live_fn_spec_optionOkOr_some containers_widePtrWf rfl rfl env TermPost gcFn70
      (ln 3) (ln 4) (ln 5) (ln 7)
      (cacheBb 0) (cacheBb 3) (cacheBb 4) (cacheBb 5) (cacheBb 6) (cacheBb 8) (cacheBb 9) (cacheBb 10)
      stdI64IntTy gcSz8 gcAl8
      (switchInfo (bbAt gcFn70 (cacheBb 0))).1 (switchInfo (bbAt gcFn70 (cacheBb 0))).2
      (switchInfo (bbAt gcFn70 (cacheBb 5))).1 (switchInfo (bbAt gcFn70 (cacheBb 5))).2
      (.Tuple [(Size.ZERO, stdNonNullThinTy)] ⟨gcSz8, gcAl8, none⟩ none) ptr
      rfl (by decide) rfl rfl hwf70 rfl rfl rfl (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl
  isplitr
  · iintro %ptr
    exact std_live_fn_spec_resultBranch_ok containers_widePtrWf rfl rfl env TermPost gcFn71
      (ln 2) (ln 3) (ln 4) (cacheBb 0) (cacheBb 1) (cacheBb 3) (cacheBb 5) (cacheBb 6)
      stdI64IntTy gcSz8 gcAl8
      (switchInfo (bbAt gcFn71 (cacheBb 1))).1 (switchInfo (bbAt gcFn71 (cacheBb 1))).2
      (.Tuple [(Size.ZERO, stdNonNullThinTy)] ⟨gcSz8, gcAl8, none⟩ none) ptr
      rfl (by decide) rfl hwf71 rfl rfl rfl (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · iintro %ptr %len; exact gcBox_castSlice68_live_fn_spec env hpc TermPost hdom ptr len

private theorem gcBox_asMutPtrSlice37_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (ptr : MrThinPtr) (cnt : Int) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn37
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen (some (.ElementCount cnt))), stdNonNullSliceTy)] ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (ptr.widen none)⌝)) := by
  by_cases hrep : (IntType.usizeTy X86_64).canRepresent cnt = true
  · obtain ⟨p74, hp74, hfr74, hwf74, hvsz74⟩ := gc_dom_resolve env hpc hdom ⟨mkName 74⟩ gcFn74 gcFn74_get
    obtain ⟨p55, hp55, hfr55, hwf55, hvsz55⟩ := gc_dom_resolve env hpc hdom ⟨mkName 55⟩ gcFn55 gcFn55_get
    obtain ⟨p45, hp45, hfr45, hwf45, hvsz45⟩ := gc_dom_resolve env hpc hdom ⟨mkName 45⟩ gcFn45 gcFn45_get
    obtain ⟨p35, hp35, hfr35, hwf35, hvsz35⟩ := gc_dom_resolve env hpc hdom ⟨mkName 35⟩ gcFn35 gcFn35_get
    have hwf37 := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn37_get).1
    iapply (std_live_fn_spec_nonNullAsMutPtr_slice containers_widePtrWf env TermPost
      gcFn37 gcFn45 gcFn35 ⟨mkName 45⟩ ⟨mkName 35⟩ (ln 2) (ln 3)
      (cacheBb 0) (cacheBb 1) (cacheBb 3) (cacheBb 5) (cacheBb 6) (some (cacheBb 2)) (some (cacheBb 4))
      p45 p35 ptr cnt hwf37 rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hp45 hfr45 hwf45 hvsz45 rfl rfl rfl rfl
      hp35 hfr35 hwf35 hvsz35 rfl rfl rfl rfl)
    isplitr
    · iapply (std_live_fn_spec_nonNullAsNonNullPtr containers_widePtrWf env TermPost
        gcFn45 gcFn55 ⟨mkName 55⟩ (ln 2) (cacheBb 0) (cacheBb 1) (cacheBb 3) (some (cacheBb 2))
        p55 ptr cnt hwf45 rfl rfl rfl (by decide) (by decide) (by decide)
        rfl rfl rfl rfl rfl rfl hp55 hfr55 hwf55 hvsz55 rfl rfl rfl rfl)
      iapply (std_live_fn_spec_nonNullCast_sliceToThin containers_widePtrWf env TermPost
        gcFn55 gcFn74 ⟨mkName 74⟩ (ln 2) (ln 3) (ln 4) (ln 5) (cacheBb 0) (cacheBb 1) (cacheBb 3) (some (cacheBb 2))
        p74 ptr cnt hwf55 rfl rfl rfl (by decide) (by decide)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hp74 hfr74 hwf74 hvsz74 rfl rfl rfl rfl)
      exact std_live_fn_spec_nonNullAsPtr containers_widePtrWf env TermPost gcFn74 (ln 2) (cacheBb 0)
        .ElementCount ptr (some (.ElementCount cnt)) (Or.inr rfl) ⟨cnt, rfl, hrep⟩
        hwf74 rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact std_live_fn_spec_nonNullAsPtr containers_widePtrWf env TermPost gcFn35 (ln 2) (cacheBb 0)
        .None ptr none (Or.inl rfl) rfl hwf35 rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl
  · refine std_enter_fn_1 env TermPost gcFn37 (ln 2) (ln 1) stdThinRawTy stdNonNullSliceTy
      gcSz8 gcSz16 gcAl8 gcAl8 _ _ rfl rfl rfl (by decide) (by decide) (by decide) gc_rawPtr_layout rfl ?_
    intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
      fr hlive hprov0 hprov1 _ _ _ _
    iintro ⟨%⟨harg, _, _⟩, _, _, _, Hp1, _, _⟩
    simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
    rcases harg with ⟨rfl, rfl⟩
    icases (live_place_pts_extract_val_valid env { ptr := p1.widen none, aligned := true } (.own 1)
      (.Ptr (ptr.widen (some (.ElementCount cnt)))) stdNonNullSliceTy) $$ Hp1 with ⟨_, #Hv1⟩
    icases (std_nonNullSlice_val_valid_unpack env (.Ptr (ptr.widen (some (.ElementCount cnt))))) $$ Hv1 with ⟨%p_nn, %c_nn, %⟨hp_nn_eq, _⟩, #Hv1_raw⟩
    have hc_nn : c_nn = cnt := by
      injection hp_nn_eq with hpw
      have hm := congrArg Pointer.metadata hpw
      dsimp only [ThinPointer.widen] at hm
      cases hm; rfl
    subst c_nn
    ihave %hrep' := (show val_valid X86_64 env (.Ptr (p_nn.widen (some (.ElementCount cnt)))) (.Ptr (.Raw .ElementCount)) ⊢
        ⌜(IntType.usizeTy X86_64).canRepresent cnt = true⌝ by
      unfold val_valid ptr_valid; dsimp only [ThinPointer.widen]; iintro ⟨_, %h, _⟩; ipureintro; exact h) $$ Hv1_raw
    exact False.elim (hrep hrep')

private theorem gcBox_exchangeMalloc24_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (idLay idZst idIsize idUsize : AllocId) :
    let eL := gcLayoutCacheEntry (GF := GF) idLay
    let eZ := gcZstCacheEntry (GF := GF) env idZst
    let eI := gcIsizeMaxCacheEntry (GF := GF) idIsize
    let eU := gcUsizeMaxCacheEntry (GF := GF) idUsize
    staticInitLockInv X86_64 gcCacheN env gcLockGlobName [eL, eZ, eI, eU] ⊢@{IProp GF}
      live_fn_spec env TermPost gcFn24
        (fun args => iprop(⌜args = [(stdLayoutVal gcSz8.bytes 8, stdLayoutTy)]⌝))
        (fun rv => iprop(∃ (aid : AllocId) (ptr : MrThinPtr),
          ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ gcAl8.isAligned ptr.addr = true ∧
            SpecInt.inBounds (ptr.addr + gcSz8.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
            SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
            ptr.provenance = some (aid, ())⌝ ∗
          stackSlotTok X86_64 aid .Heap ptr.addr gcSz8 gcAl8 ∗
          live_place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) gcU64Ty)) := by
  intro eL eZ eI eU
  obtain ⟨p31, hp31, hfr31, hwf31, hvsz31⟩ := gc_dom_resolve env hpc hdom ⟨mkName 31⟩ gcFn31 gcFn31_get
  obtain ⟨p32, hp32, hfr32, hwf32, hvsz32⟩ := gc_dom_resolve env hpc hdom ⟨mkName 32⟩ gcFn32 gcFn32_get
  obtain ⟨p33, hp33, hfr33, hwf33, hvsz33⟩ := gc_dom_resolve env hpc hdom ⟨mkName 33⟩ gcFn33 gcFn33_get
  obtain ⟨p37, hp37, hfr37, hwf37, hvsz37⟩ := gc_dom_resolve env hpc hdom ⟨mkName 37⟩ gcFn37 gcFn37_get
  have hwf24 := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn24_get).1
  iintro #Hinv
  ihave #Hs32 := gcBox_zstConstOuter_live_fn_spec env hpc TermPost hdom idLay idZst idIsize idUsize $$ Hinv
  iapply (std_live_fn_spec_exchangeMalloc containers_widePtrWf rfl rfl env TermPost
    gcFn24 gcFn31 gcFn32 gcFn33 gcFn37
    ⟨mkName 31⟩ ⟨mkName 32⟩ ⟨mkName 33⟩ ⟨mkName 37⟩ gcZstTargetGlobName
    p31 p32 p33 p37
    (ln 2) (ln 3) (ln 4) (ln 7) (ln 8) (ln 9) (ln 10) (ln 11) (ln 12) (ln 15)
    (cacheBb 0) (cacheBb 1) (cacheBb 3) (cacheBb 4) (cacheBb 5) (cacheBb 7) (cacheBb 11) (cacheBb 12)
    (cacheBb 13) (cacheBb 16) (cacheBb 19) (cacheBb 20) (cacheBb 22) (cacheBb 23) (cacheBb 24) (cacheBb 28)
    (some (cacheBb 2)) (some (cacheBb 8)) (some (cacheBb 21))
    [.Validate (.Local (ln 15)) false] [.Validate (.Local (ln 7)) false] []
    gcU64Ty gcSz8 gcAl8 8 gc_validAlign8 (by decide)
    hwf24 rfl rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (Or.inr rfl) rfl (Or.inr rfl) rfl rfl rfl rfl (Or.inl rfl) rfl rfl
    hp31 hfr31 hwf31 hvsz31 rfl rfl ⟨ln 1, rfl, rfl⟩
    hp32 hfr32 hwf32 hvsz32 rfl rfl rfl
    hp33 hfr33 hwf33 hvsz33 rfl rfl ⟨ln 1, ln 2, rfl, rfl, rfl⟩
    hp37 hfr37 hwf37 hvsz37 rfl rfl ⟨ln 1, rfl, rfl⟩)
  isplitr
  · iintro %p %dq; iapply (gcBox_layoutSize_live_fn_spec env hpc TermPost p dq gcSz8.bytes 8)
  isplitr
  · iexact Hs32
  isplitr
  · iintro %p_g %dq_g; iapply (gcBox_globalAllocate33_live_fn_spec env hpc TermPost hdom p_g dq_g)
  · iintro %ptr %cnt; iapply (gcBox_asMutPtrSlice37_live_fn_spec env hpc TermPost hdom ptr cnt)

/-- `LFnSpec` for `Box::<u64>::new(inVal)` (`fun[16]` / `boxNewU64RealMfn`). -/
def boxNewU64Spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (pc : ProgCtx X86_64) (inVal : MrValue) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = [(inVal, gcU64Ty)]⌝ ∗ gcStaticCacheInv pc.env)
  Post := fun _ rv => iprop(∃ (aid : AllocId) (ptr : MrThinPtr),
    ⌜rv = .Ptr (ptr.widen none) ∧ 0 < ptr.addr ∧ gcAl8.isAligned ptr.addr = true ∧
      SpecInt.inBounds (ptr.addr + 8) .Unsigned (Target.ptrSize X86_64) = true ∧
      SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      ptr.provenance = some (aid, ())⌝ ∗
    stackSlotTok X86_64 aid .Heap ptr.addr gcSz8 gcAl8 ∗
    live_place_pts X86_64 pc.env { ptr := ptr.widen none, aligned := true } (.own 1) inVal gcU64Ty)

theorem boxNewU64RealMfn_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (inVal : MrValue) :
    ⊢@{IProp GF} live_fn_spec env TermPost boxNewU64RealMfn
        (fun args => iprop(⌜args = [(inVal, gcU64Ty)]⌝ ∗ gcStaticCacheInv env))
        (fun rv => iprop(∃ (aid : AllocId) (ptr : MrThinPtr),
          ⌜rv = .Ptr (ptr.widen none) ∧ 0 < ptr.addr ∧ gcAl8.isAligned ptr.addr = true ∧
            SpecInt.inBounds (ptr.addr + 8) .Unsigned (Target.ptrSize X86_64) = true ∧
            SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
            ptr.provenance = some (aid, ())⌝ ∗
          stackSlotTok X86_64 aid .Heap ptr.addr gcSz8 gcAl8 ∗
          live_place_pts X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) inVal gcU64Ty)) := by
  rw [gcBox_boxNewReal_eq]
  apply gc_live_fn_spec_absorb_pers_pre
  obtain ⟨p23, hp23, hfr23, hwf23, hvsz23⟩ := gc_dom_resolve env hpc hdom ⟨mkName 23⟩ gcFn23 gcFn23_get
  obtain ⟨p24, hp24, hfr24, hwf24, hvsz24⟩ := gc_dom_resolve env hpc hdom ⟨mkName 24⟩ gcFn24 gcFn24_get
  have hwf7 := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn7_get).1
  change _ ⊢ live_fn_spec env TermPost gcFn7 _
    (fun rv => iprop(∃ (aid : AllocId) (ptr : MrThinPtr),
      ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ gcAl8.isAligned ptr.addr = true ∧
        SpecInt.inBounds (ptr.addr + gcSz8.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
        SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
        ptr.provenance = some (aid, ())⌝ ∗
      stackSlotTok X86_64 aid .Heap ptr.addr gcSz8 gcAl8 ∗
      live_place_pts X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) inVal gcU64Ty))
  iintro #Hcache
  iunfold gcStaticCacheInv at Hcache
  icases Hcache with ⟨%idLay, %idZst, %idIsize, %idUsize, #Hinv⟩
  ihave #Hs23 := gcBox_layoutOuter23_live_fn_spec env hpc TermPost hdom idLay idZst idIsize idUsize $$ Hinv
  ihave #Hs24 := gcBox_exchangeMalloc24_live_fn_spec env hpc TermPost hdom idLay idZst idIsize idUsize $$ Hinv
  iapply (std_live_fn_spec_boxNew_exchangeMalloc containers_widePtrWf env TermPost
    gcFn7 gcFn23 gcFn24 ⟨mkName 23⟩ ⟨mkName 24⟩
    (ln 2) (ln 3) (ln 4) (ln 5) (ln 6) (ln 7) (ln 8) (ln 1)
    (cacheBb 0) (cacheBb 1) (cacheBb 8) (cacheBb 9) none (some (cacheBb 10))
    [] [.StorageDead (ln 8)] gcBoxU64Ty gcU64Ty gcU64Pointee true true gcSz8 gcAl8 8 inVal
    gcBox_boxU64_eq rfl gcBox_u64Pointee_layout gcBox_u64Pointee_inhabited (by decide) rfl gc_u64_noSafePtrs
    hwf7 rfl rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (Or.inl rfl) rfl (Or.inl rfl) rfl
    p23 p24 hp23 hfr23 hwf23 hvsz23 rfl rfl rfl
    hp24 hfr24 hwf24 hvsz24 rfl rfl rfl rfl)
  isplitr; { dsimp only [gcSz8, Size.bytes, Size.fromBytesConst]; iexact Hs23 }; iexact Hs24

theorem boxNewU64RealMfn_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (inVal : MrValue) :
    ⊢@{IProp GF} lfn_spec pc TermPost boxNewU64RealMfn (boxNewU64Spec pc inVal) := by
  iapply (gcBox_lfn_spec_of_live_fn_spec pc TermPost boxNewU64RealMfn (boxNewU64Spec pc inVal)
    _ _ (fun _ _ => rfl) (fun _ _ => rfl))
  exact boxNewU64RealMfn_live_fn_spec pc.env hprog TermPost hdom inVal

private def gcBoxRawTy : MiniRust.Ty :=
  .Tuple [(Size.ZERO, nonNullTy .None), (gcSz8, MiniRust.unitTy)] ⟨gcSz8, gcAl8, none⟩ none

private def gcBoxPointee : PointeeInfo :=
  pointeeOf (gcFnLocTy gcFn38 (ln 1))

private theorem gcBox_layoutForValueRaw47_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (ptr : MrThinPtr) :
    gcStaticCacheInv env ⊢@{IProp GF}
      live_fn_spec env TermPost gcFn47
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdThinRawTy)]⌝))
        (fun rv => iprop(⌜rv = stdLayoutVal gcSz8.bytes 8⌝)) := by
  obtain ⟨p75, hp75, hfr75, hwf75, hvsz75⟩ := gc_dom_resolve env hpc hdom ⟨mkName 75⟩ gcFn75 gcFn75_get
  obtain ⟨p57, hp57, hfr57, hwf57, hvsz57⟩ := gc_dom_resolve env hpc hdom ⟨mkName 57⟩ gcFn57 gcFn57_get
  obtain ⟨p93, hp93, hfr93, hwf93, hvsz93⟩ := gc_dom_resolve env hpc hdom ⟨mkName 93⟩ gcFn93 gcFn93_get
  obtain ⟨p76, hp76, hfr76, hwf76, hvsz76⟩ := gc_dom_resolve env hpc hdom ⟨mkName 76⟩ gcFn76 gcFn76_get
  obtain ⟨p77, hp77, hfr77, hwf77, hvsz77⟩ := gc_dom_resolve env hpc hdom ⟨mkName 77⟩ gcFn77 gcFn77_get
  obtain ⟨p58, hp58, hfr58, hwf58, hvsz58⟩ := gc_dom_resolve env hpc hdom ⟨mkName 58⟩ gcFn58 gcFn58_get
  obtain ⟨p59, hp59, hfr59, hwf59, hvsz59⟩ := gc_dom_resolve env hpc hdom ⟨mkName 59⟩ gcFn59 gcFn59_get
  have hwf47 := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn47_get).1
  iintro #Hcache
  ihave #Hs59 := gcBox_fromSizeAlignmentUnchecked59_live_fn_spec env hpc TermPost hdom $$ Hcache
  iapply (std_live_fn_spec_layoutForValueRaw containers_widePtrWf rfl env TermPost
    gcFn47 gcFn57 gcFn58 gcFn59 ⟨mkName 57⟩ ⟨mkName 58⟩ ⟨mkName 59⟩
    (ln 2) (ln 3) (ln 4) (ln 5) (ln 6) (ln 7) (ln 8) (ln 9) (ln 10) (ln 1) (ln 1) (ln 1) (ln 2)
    (cacheBb 0) (cacheBb 1) (cacheBb 3) (cacheBb 5) (cacheBb 7) (cacheBb 8) (cacheBb 9)
    (some (cacheBb 2)) (some (cacheBb 4)) (some (cacheBb 6))
    [] [.Validate (.Local (ln 7)) false] [.Validate (.Local (ln 0)) false]
    p57 p58 p59 (ptr.widen none) gcSz8.bytes 8
    hwf47 rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (Or.inl rfl) rfl rfl (Or.inr rfl) rfl rfl (Or.inr rfl) rfl
    hp57 hfr57 hwf57 hvsz57 rfl rfl rfl rfl
    hp58 hfr58 hwf58 hvsz58 rfl rfl rfl rfl
    hp59 hfr59 hwf59 hvsz59 rfl rfl rfl rfl rfl)
  isplitr
  · iapply (std_live_fn_spec_sizeOrAlignOfValRaw containers_widePtrWf env TermPost
      gcFn57 gcFn75 ⟨mkName 75⟩ (ln 2) (cacheBb 0) (cacheBb 1) (cacheBb 3) [] (some (cacheBb 2))
      p75 (ptr.widen none) gcSz8.bytes
      hwf57 rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) rfl
      hp75 hfr75 hwf75 hvsz75 rfl rfl rfl rfl)
    iapply (std_live_fn_spec_intrinsicSizeOfVal containers_widePtrWf rfl env TermPost
      gcFn75 (ln 2) (cacheBb 0) (cacheBb 1) gcU64Ty gcSz8 gcAl8 (ptr.widen none)
      hwf75 rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl (by decide) rfl rfl rfl)
  isplitr
  · iapply (std_live_fn_spec_alignmentOfValRaw containers_widePtrWf env TermPost
      gcFn58 gcFn76 gcFn77 ⟨mkName 76⟩ ⟨mkName 77⟩ (ln 2) (ln 3) (ln 4) (ln 1) (ln 1)
      (cacheBb 0) (cacheBb 1) (cacheBb 3) (cacheBb 5) (cacheBb 6) (some (cacheBb 2)) (some (cacheBb 4))
      [] [.Validate (.Local (ln 0)) false] p76 p77 (ptr.widen none) 8
      hwf58 rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl (Or.inl rfl) rfl rfl (Or.inr rfl) rfl
      hp76 hfr76 hwf76 hvsz76 rfl rfl rfl rfl
      hp77 hfr77 hwf77 hvsz77 rfl rfl rfl rfl)
    isplitr
    · iapply (std_live_fn_spec_sizeOrAlignOfValRaw containers_widePtrWf env TermPost
        gcFn76 gcFn93 ⟨mkName 93⟩ (ln 2) (cacheBb 0) (cacheBb 1) (cacheBb 3) [] (some (cacheBb 2))
        p93 (ptr.widen none) 8
        hwf76 rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) rfl
        hp93 hfr93 hwf93 hvsz93 rfl rfl rfl rfl)
      iapply (show ⊢ live_fn_spec env TermPost gcFn93
          (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdThinRawTy)]⌝))
          (fun rv => iprop(⌜rv = .Int 8⌝)) from
        std_live_fn_spec_intrinsicAlignOfVal containers_widePtrWf rfl env TermPost
          gcFn93 (ln 2) (cacheBb 0) (cacheBb 1) gcU64Ty gcSz8 gcAl8 (ptr.widen none)
          hwf93 rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl
          (.ComputeSize gcU64Ty) rfl (by decide) (by decide) rfl (Or.inl rfl) rfl rfl)
    · iapply (gcBox_alignNewUnchecked77_live_fn_spec env hpc TermPost hdom)
  · dsimp only [gcSz8, Size.bytes, Size.fromBytesConst]; iexact Hs59

private theorem gcBox_globalDeallocate50_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (p_g : Pointer (BasicProvenance Unit)) (dq_g : DFrac)
    (aid : AllocId) (ptr : MrThinPtr) (hprov : ptr.provenance = some (aid, ())) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn50
        (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (.Ptr (ptr.widen none), stdNonNullThinTy),
            (stdLayoutVal gcSz8.bytes 8, stdLayoutTy)] ∧ p_g.metadata = none⌝ ∗
          live_place_pts X86_64 env { ptr := p_g, aligned := true } dq_g (.Tuple []) MiniRust.unitTy ∗
          live_place_inbounds X86_64 { ptr := p_g, aligned := true } ⟨0⟩ ∗
          stackSlotTok X86_64 aid .Heap ptr.addr gcSz8 gcAl8 ∗
          live_place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) gcU64Ty))
        (fun rv => iprop(⌜rv = .Tuple []⌝ ∗
          live_place_pts X86_64 env { ptr := p_g, aligned := true } dq_g (.Tuple []) MiniRust.unitTy ∗
          live_place_inbounds X86_64 { ptr := p_g, aligned := true } ⟨0⟩)) := by
  obtain ⟨p62, hp62, hfr62, hwf62, hvsz62⟩ := gc_dom_resolve env hpc hdom ⟨mkName 62⟩ gcFn62 gcFn62_get
  obtain ⟨p79, hp79, hfr79, hwf79, hvsz79⟩ := gc_dom_resolve env hpc hdom ⟨mkName 79⟩ gcFn79 gcFn79_get
  obtain ⟨p31, hp31, hfr31, hwf31, hvsz31⟩ := gc_dom_resolve env hpc hdom ⟨mkName 31⟩ gcFn31 gcFn31_get
  obtain ⟨p85, hp85, hfr85, hwf85, hvsz85⟩ := gc_dom_resolve env hpc hdom ⟨mkName 85⟩ gcFn85 gcFn85_get
  obtain ⟨p115, hp115, hfr115, hwf115, hvsz115⟩ := gc_dom_resolve env hpc hdom ⟨mkName 115⟩ gcFn115 gcFn115_get
  obtain ⟨p99, hp99, hfr99, hwf99, hvsz99⟩ := gc_dom_resolve env hpc hdom ⟨mkName 99⟩ gcFn99 gcFn99_get
  have hwf50 := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn50_get).1
  iapply (std_live_fn_spec_globalDeallocate containers_widePtrWf env TermPost
    gcFn50 gcFn62 ⟨mkName 62⟩ p62 (ln 4) (ln 5) (ln 6) (cacheBb 0) (cacheBb 3) (cacheBb 1)
    [] (some (cacheBb 2)) p_g dq_g aid ptr gcU64Ty gcSz8 gcAl8 8
    hwf50 rfl rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (Or.inl rfl) rfl
    hp62 hfr62 hwf62 hvsz62 rfl rfl ⟨ln 1, ln 2, ln 3, rfl, rfl, rfl, rfl⟩)
  iapply (std_live_fn_spec_deallocateImpl containers_widePtrWf rfl rfl env TermPost
    gcFn62 gcFn79 ⟨mkName 79⟩ p79 (ln 4) (ln 5) (ln 6) (cacheBb 0) (cacheBb 3) (cacheBb 1)
    [] (some (cacheBb 2)) Size.ZERO gcSz8 ⟨Size.fromBytesConst 24, gcAl8, none⟩
    p_g dq_g aid ptr gcU64Ty gcSz8 gcAl8 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    hwf62 rfl rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (Or.inl rfl) rfl
    hp79 hfr79 hwf79 hvsz79 rfl rfl ⟨ln 1, ln 2, rfl, rfl, rfl⟩)
  iapply (std_live_fn_spec_deallocateImplRuntime containers_widePtrWf rfl env TermPost
    gcFn79 gcFn31 gcFn99 ⟨mkName 31⟩ ⟨mkName 99⟩ p31 p99
    (ln 3) (ln 4) (ln 5) (ln 6) (ln 7)
    (cacheBb 0) (cacheBb 10) (cacheBb 1) (cacheBb 3) (cacheBb 4) (cacheBb 6) (cacheBb 11) (cacheBb 8) (cacheBb 7)
    [] [] [.StorageDead (ln 3)] (some (cacheBb 2)) (some (cacheBb 9))
    (switchInfo (bbAt gcFn79 (cacheBb 3))).1 (switchInfo (bbAt gcFn79 (cacheBb 3))).2 false
    aid ptr gcU64Ty gcSz8 gcAl8 8 (by decide) gc_validAlign8 rfl
    hwf79 rfl rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (Or.inl rfl) rfl rfl rfl rfl rfl (Or.inl rfl) rfl rfl (Or.inr rfl)
    hp31 hfr31 hwf31 hvsz31 rfl rfl ⟨ln 1, rfl, rfl⟩
    hp99 hfr99 hwf99 hvsz99 rfl rfl ⟨ln 1, ln 2, rfl, rfl, rfl⟩)
  isplitr
  · iintro %p %dq; exact gcBox_layoutSize_thin_spec env hpc TermPost p dq
  iapply (std_live_fn_spec_deallocNonnull containers_widePtrWf rfl env TermPost
    gcFn99 gcFn31 gcFn85 gcFn115 ⟨mkName 31⟩ ⟨mkName 85⟩ ⟨mkName 115⟩ p31 p85 p115
    (ln 3) (ln 4) (ln 5) (ln 6) (ln 7)
    (cacheBb 0) (cacheBb 7) (cacheBb 1) (cacheBb 8) (cacheBb 3) (cacheBb 9) (cacheBb 5)
    [] [.Validate (.Local (ln 6)) false] []
    (some (cacheBb 2)) (some (cacheBb 4)) (some (cacheBb 6)) false false
    aid ptr gcU64Ty gcSz8 gcAl8 8 gc_validAlign8
    hwf99 rfl rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (Or.inl rfl) rfl rfl (Or.inr rfl) rfl rfl (Or.inl rfl) rfl
    hp31 hfr31 hwf31 hvsz31 rfl rfl ⟨ln 1, rfl, rfl⟩
    hp85 hfr85 hwf85 hvsz85 rfl rfl ⟨ln 1, rfl, rfl⟩
    hp115 hfr115 hwf115 hvsz115 rfl rfl ⟨ln 1, ln 2, ln 3, rfl, rfl, rfl, rfl⟩)
  isplitr
  · iintro %p %dq; exact gcBox_layoutSize_thin_spec env hpc TermPost p dq
  isplitr
  · iintro %p %dq; exact gcBox_layoutAlign_thin_spec env hpc TermPost p dq
  · exact std_live_fn_spec_rustDealloc containers_widePtrWf env TermPost gcFn115 (ln 4)
      (cacheBb 0) (cacheBb 1) (cacheBb 2) aid ptr gcU64Ty gcSz8 gcAl8 8
      rfl (by decide) rfl rfl rfl gc_validAlign8 (by decide) (by decide) hprov
      hwf115 rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl

private theorem gcBox_repack_1arg_raw_to_mutRef {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (callee_fr : StackFrame (BasicMem X86_64))
    (func : Function) (arg_ptrs : SpecList MrThinPtr) (args : SpecList (MrValue × MiniRust.Ty))
    (p_box : Pointer (BasicProvenance Unit))
    (hargs : func.args = [ln 1]) (hff : callee_fr.func = func)
    (hf1 : func.locals.get (ln 1) = some (mutRefTy gcBoxPointee))
    (hlen2 : arg_ptrs.length = args.length)
    (harg_eq : args = [(.Ptr p_box, stdThinRawTy)])
    (hpbox_meta : p_box.metadata = none)
    (hpbox_nz : p_box.thin_pointer.addr ≠ 0)
    (hpbox_al : gcAl8.isAligned p_box.thin_pointer.addr = true) :
    live_frame_args_pts X86_64 env callee_fr func.args arg_ptrs args ⊢@{IProp GF}
      ∃ (p1 : MrThinPtr),
        ⌜arg_ptrs = [p1]⌝ ∗
        live_frame_args_pts X86_64 env callee_fr func.args [p1] [(.Ptr p_box, mutRefTy gcBoxPointee)] := by
  have hlay_raw : stdThinRawTy.layout? X86_64 = some (.Sized gcSz8 gcAl8) := gc_rawPtr_layout
  have hlay_ref : (mutRefTy gcBoxPointee).layout? X86_64 = some (.Sized gcSz8 gcAl8) := rfl
  have hcompat_ref : checkAbiCompatibility (mutRefTy gcBoxPointee) (mutRefTy gcBoxPointee) = .ret true := by
    rw [checkAbiCompatibility.eq_def]; cbv
  subst harg_eq
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen2
  rw [hargs]; unfold live_frame_args_pts; dsimp only [List.zip, List.zipWith, listSep]
  iintro ⟨Ha1, _⟩; iunfold live_frame_arg_pts at Ha1
  icases Ha1 with ⟨%id1, %sz1, %al1, %callee_ty, %⟨hloc1, hfty1, _, hprov1, hp1_pos, hp1_al, hlay1, hp1_inb⟩, Htok1, Hp1⟩
  have hct : callee_ty = mutRefTy gcBoxPointee := by rw [hff, hf1] at hfty1; cases hfty1; rfl
  have hsz : sz1 = gcSz8 := by rw [hct] at hlay1; cases hlay1; rfl
  have hal : al1 = gcAl8 := by rw [hct] at hlay1; cases hlay1; rfl
  have hp1_al' : gcAl8.isAligned p1.addr = true := hal ▸ hp1_al
  have hp1_inb' : SpecInt.inBounds (p1.addr + gcSz8.bytes) .Unsigned (Target.ptrSize X86_64) = true := hsz ▸ hp1_inb
  icases (live_place_pts_extract_val_valid env { ptr := p1.widen none, aligned := true } (.own 1)
    (.Ptr p_box) stdThinRawTy) $$ Hp1 with ⟨Hp1, #Hv1⟩
  ihave %hpbox_inb := (show val_valid X86_64 env (.Ptr p_box) stdThinRawTy ⊢
      ⌜SpecInt.inBounds p_box.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true⌝ by
    unfold val_valid ptr_valid; iintro ⟨%h, _⟩; ipureintro; exact h) $$ Hv1
  have Hval_ref : ⊢@{IProp GF} val_valid X86_64 env (.Ptr p_box) (mutRefTy gcBoxPointee) := by
    unfold mutRefTy val_valid ptr_valid PtrType.metaKind PtrType.safePointee
    isplitr; · ipureintro; exact hpbox_inb
    isplitr; · ipureintro; rw [hpbox_meta]; exact trivial
    iexists gcSz8, gcAl8; ipureintro
    refine ⟨?_, ?_, by decide, hpbox_nz, hpbox_al, rfl⟩
    · rw [hpbox_meta]; rfl
    · rw [hpbox_meta]; rfl
  icases (live_place_pts_decode env { ptr := p1.widen none, aligned := true } (.own 1)
    (.Ptr p_box) stdThinRawTy) $$ Hp1 with ⟨%bs, %hdec_raw, Hraw, _⟩
  have hdec_ref : OptionT.run (@MiniRust.Ty.decode X86_64 _ (BasicProvenance Unit) instBEqProd
      (mutRefTy gcBoxPointee) bs) = .ret (some (.Ptr p_box)) := by
    unfold mutRefTy
    rw [box_decode_ptr_none (.Ref .Mutable gcBoxPointee) bs rfl]
    rw [← box_decode_ptr_none (.Raw .None) bs rfl]
    exact hdec_raw
  ihave Hp1_ref := (live_place_pts_of_decode env { ptr := p1.widen none, aligned := true } (.own 1)
    (.Ptr p_box) bs (mutRefTy gcBoxPointee) hdec_ref) $$ [Hraw] []
  · iapply (live_place_pts_raw_cast_ty env { ptr := p1.widen none, aligned := true } (.own 1)
      bs stdThinRawTy (mutRefTy gcBoxPointee) gcSz8 gcAl8 gcAl8 hlay_raw hlay_ref hp1_al')
    iexact Hraw
  · iapply Hval_ref
  iexists p1
  isplitr; · ipureintro; rfl
  isplitl [Htok1 Hp1_ref]
  · iunfold live_frame_arg_pts
    iexists id1, gcSz8, gcAl8, (mutRefTy gcBoxPointee)
    isplitr
    · ipureintro; exact ⟨hloc1, by rw [hff]; exact hf1, hcompat_ref, hprov1, hp1_pos, hp1_al', hlay_ref, hp1_inb'⟩
    isplitl [Htok1]; · (rw [← hsz, ← hal]; iexact Htok1)
    iexact Hp1_ref
  · itrivial

private theorem gcBox_live_fn_spec_cast_arg1_raw_to_mutRef {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_box : Pointer (BasicProvenance Unit))
    (R : IProp GF) (Post : MrValue → IProp GF)
    (hargs : func.args = [ln 1])
    (hf1 : func.locals.get (ln 1) = some (mutRefTy gcBoxPointee))
    (hpbox_nz : p_box.thin_pointer.addr ≠ 0)
    (hpbox_al : gcAl8.isAligned p_box.thin_pointer.addr = true) :
    live_fn_spec env TermPost func
      (fun args => iprop(⌜args = [(.Ptr p_box, mutRefTy gcBoxPointee)] ∧ p_box.metadata = none⌝ ∗ R))
      Post ⊢@{IProp GF}
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr p_box, stdThinRawTy)] ∧ p_box.metadata = none⌝ ∗ R))
        Post := by
  unfold live_fn_spec live_fn_wp
  iintro #Hspec; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨%⟨harg_eq, hpbox_meta⟩, HR⟩ Hret Hargs Hdst Hcont
  icases (gcBox_repack_1arg_raw_to_mutRef env callee_fr func arg_ptrs args p_box
    hargs hp.2.2.1 hf1 hp.2.2.2.2.2.2.2.2.2.1 harg_eq hpbox_meta hpbox_nz hpbox_al) $$ Hargs with
    ⟨%p1, %harg_ptrs, Hargs_ref⟩
  let arg_ptrs1 : SpecList MrThinPtr := [p1]
  let args1 : SpecList (MrValue × MiniRust.Ty) := [(.Ptr p_box, mutRefTy gcBoxPointee)]
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs1 %args1 %callee_ret_ty
    [] [HR] Hret Hargs_ref Hdst Hcont
  · ipureintro
    rcases hp with ⟨hst, hret_ty, hff, hspa, hnb, hns, hex, hperm, hlen1, _, hsort⟩
    rw [harg_eq] at hlen1; rw [harg_ptrs] at hperm
    exact ⟨hst, hret_ty, hff, hspa, hnb, hns, hex, hperm, hlen1, rfl, hsort⟩
  · isplitr; { ipureintro; exact ⟨rfl, hpbox_meta⟩ }; iexact HR

private theorem gcBox_boxDrop38_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (p_box heapPtr : Pointer (BasicProvenance Unit)) (aid : AllocId)
    (Back : MrValue → IProp GF)
    (hpbox_nz : p_box.thin_pointer.addr ≠ 0)
    (hpbox_al : gcAl8.isAligned p_box.thin_pointer.addr = true)
    (hprov : heapPtr.thin_pointer.provenance = some (aid, ())) :
    let hpPlace : MrPlace := { ptr := heapPtr, aligned := true }
    let p_bx : MrPlace := { ptr := p_box, aligned := true }
    gcStaticCacheInv env ⊢@{IProp GF}
      live_fn_spec env TermPost gcFn38
        (fun args => iprop(⌜args = [(.Ptr p_box, stdThinRawTy)] ∧ p_box.metadata = none⌝ ∗
          liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx (.Ptr heapPtr) Back ∗
          stackSlotTok X86_64 aid .Heap heapPtr.thin_pointer.addr gcSz8 gcAl8 ∗
          live_place_pts_uninit X86_64 env hpPlace (.own 1) gcU64Ty))
        (fun rv => iprop(⌜rv = .Tuple []⌝ ∗
          liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx (.Ptr heapPtr) Back)) := by
  intro hpPlace p_bx
  obtain ⟨p56, hp56, hfr56, hwf56, hvsz56⟩ := gc_dom_resolve env hpc hdom ⟨mkName 56⟩ gcFn56 gcFn56_get
  obtain ⟨p46, hp46, hfr46, hwf46, hvsz46⟩ := gc_dom_resolve env hpc hdom ⟨mkName 46⟩ gcFn46 gcFn46_get
  obtain ⟨p47, hp47, hfr47, hwf47, hvsz47⟩ := gc_dom_resolve env hpc hdom ⟨mkName 47⟩ gcFn47 gcFn47_get
  obtain ⟨p31, hp31, hfr31, hwf31, hvsz31⟩ := gc_dom_resolve env hpc hdom ⟨mkName 31⟩ gcFn31 gcFn31_get
  obtain ⟨p60, hp60, hfr60, hwf60, hvsz60⟩ := gc_dom_resolve env hpc hdom ⟨mkName 60⟩ gcFn60 gcFn60_get
  obtain ⟨p48, hp48, hfr48, hwf48, hvsz48⟩ := gc_dom_resolve env hpc hdom ⟨mkName 48⟩ gcFn48 gcFn48_get
  obtain ⟨p61, hp61, hfr61, hwf61, hvsz61⟩ := gc_dom_resolve env hpc hdom ⟨mkName 61⟩ gcFn61 gcFn61_get
  obtain ⟨p49, hp49, hfr49, hwf49, hvsz49⟩ := gc_dom_resolve env hpc hdom ⟨mkName 49⟩ gcFn49 gcFn49_get
  obtain ⟨p50, hp50, hfr50, hwf50, hvsz50⟩ := gc_dom_resolve env hpc hdom ⟨mkName 50⟩ gcFn50 gcFn50_get
  have hwf38 := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn38_get).1
  have habi_br : checkAbiCompatibility gcBoxRawTy gcBoxRawTy = .ret true := by
    rw [checkAbiCompatibility.eq_def]; cbv
  have hno_u : MiniRust.unitTy.hasNoSafePtrs = true := by cbv
  iintro #Hcache
  iapply (gcBox_live_fn_spec_cast_arg1_raw_to_mutRef env TermPost gcFn38 p_box _ _ rfl rfl hpbox_nz hpbox_al)
  ihave #Hs47 := gcBox_layoutForValueRaw47_live_fn_spec env hpc TermPost hdom heapPtr.thin_pointer $$ Hcache
  ihave #Hs56 := std_live_fn_spec_nonNullAsPtr containers_widePtrWf env TermPost gcFn56 (ln 2) (cacheBb 0)
    .None heapPtr.thin_pointer none (Or.inl rfl) rfl hwf56 rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl
  iapply (show _ ⊢ live_fn_spec env TermPost gcFn38
      (fun args => iprop(⌜args = [(.Ptr p_box, mutRefTy gcBoxPointee)] ∧ p_box.metadata = none⌝ ∗
        liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx (.Ptr heapPtr) Back ∗
        stackSlotTok X86_64 aid .Heap heapPtr.thin_pointer.addr gcSz8 gcAl8 ∗
        live_place_pts_uninit X86_64 env hpPlace (.own 1) gcU64Ty))
      (fun rv => iprop(⌜rv = .Tuple []⌝ ∗
        liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx (.Ptr heapPtr) Back)) from
    std_live_fn_spec_boxDrop containers_widePtrWf rfl env TermPost
      gcFn38 gcFn46 gcFn47 gcFn31 gcFn48 gcFn49 gcFn50
      ⟨mkName 46⟩ ⟨mkName 47⟩ ⟨mkName 31⟩ ⟨mkName 48⟩ ⟨mkName 49⟩ ⟨mkName 50⟩
      (ln 2) (ln 3) (ln 4) (ln 5) (ln 6) (ln 7) (ln 8) (ln 9) (ln 10) (ln 11) (ln 12) (ln 13) (ln 14) (ln 15)
      (ln 1) (ln 1) (ln 1) (ln 1) (ln 1) (ln 2) (ln 3)
      (cacheBb 0) (cacheBb 18) (cacheBb 1) (cacheBb 19) (cacheBb 3) (cacheBb 20) (cacheBb 5) (cacheBb 7)
      (cacheBb 9) (cacheBb 8) (cacheBb 10) (cacheBb 21) (cacheBb 12) (cacheBb 22) (cacheBb 14) (cacheBb 23)
      (cacheBb 16) (cacheBb 11)
      (some (cacheBb 2)) (some (cacheBb 4)) (some (cacheBb 6))
      (some (cacheBb 13)) (some (cacheBb 15)) (some (cacheBb 17))
      [] [.Validate (.Local (ln 3)) false] []
      [.Validate (.Local (ln 13)) false] [.Validate (.Local (ln 12)) false] [] false
      gcBoxU64Ty gcU64Ty gcBoxRawTy gcBoxRawTy MiniRust.unitTy MiniRust.unitTy
      gcU64Pointee gcBoxPointee ⟨gcSz8, gcAl8, none⟩ ⟨gcSz8, gcAl8, none⟩
      ⟨Size.ZERO, Align.ONE, none⟩ ⟨Size.ZERO, Align.ONE, none⟩ gcSz8 gcSz8
      p_box heapPtr gcSz8 gcAl8 8 aid Back
      p46 p47 p31 p48 p49 p50
      gcBox_boxU64_eq rfl rfl (hpc ▸ gc_boxU64_wf _) gcBox_u64Pointee_layout (by decide) gc_validAlign8
      rfl rfl rfl (by decide) rfl rfl rfl rfl
      hwf38 rfl rfl rfl (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (Or.inl rfl) rfl rfl (Or.inr rfl) rfl rfl (Or.inl rfl) rfl rfl rfl rfl
      rfl (Or.inr rfl) rfl rfl (Or.inr rfl) rfl rfl (Or.inl rfl) rfl rfl
      hp46 hfr46 hwf46 hvsz46 rfl rfl rfl rfl
      hp47 hfr47 hwf47 hvsz47 rfl rfl rfl rfl
      hp31 hfr31 hwf31 hvsz31 rfl rfl ⟨ln 1, rfl, rfl⟩
      hp48 hfr48 hwf48 hvsz48 rfl rfl rfl rfl
      hp49 hfr49 hwf49 hvsz49 rfl rfl rfl rfl
      hp50 hfr50 hwf50 hvsz50 rfl rfl rfl rfl rfl rfl)
  isplitr
  · iapply (live_fn_spec_boxed_as_ptr containers_widePtrWf env TermPost gcFn46 gcFn56 ⟨mkName 56⟩
      (ln 0) (ln 1) (ln 2) (ln 1) (cacheBb 0) (cacheBb 1) (cacheBb 2) (cacheBb 3)
      gcBoxRawTy MiniRust.unitTy ⟨gcSz8, gcAl8, none⟩ gcSz8 [] heapPtr.thin_pointer (.Tuple [])
      rfl rfl hno_u hwf46 rfl rfl rfl ⟨by decide, by decide⟩ rfl rfl rfl rfl
      rfl rfl (Or.inl rfl) rfl p56 hp56 hfr56 hwf56 hvsz56 rfl rfl rfl rfl)
    iunfold nonNullTy; iexact Hs56
  isplitr
  · iexact Hs47
  isplitr
  · iintro %p_lay; iapply (gcBox_layoutSize_live_fn_spec env hpc TermPost p_lay (.own (Qp.half 1)) gcSz8.bytes 8)
  isplitr
  · iapply (live_fn_spec_boxed_cast containers_widePtrWf env TermPost gcFn48 gcFn60 ⟨mkName 60⟩
      (ln 0) (ln 1) (ln 2) (ln 3) (ln 4) (ln 1) (cacheBb 0) (cacheBb 1) (cacheBb 2) (cacheBb 3)
      gcBoxRawTy gcBoxRawTy MiniRust.unitTy MiniRust.unitTy
      ⟨gcSz8, gcAl8, none⟩ ⟨gcSz8, gcAl8, none⟩ ⟨Size.ZERO, Align.ONE, none⟩ ⟨Size.ZERO, Align.ONE, none⟩
      gcSz8 gcSz8 [.Validate (.Local (ln 2)) false] heapPtr.thin_pointer
      rfl rfl rfl rfl rfl rfl hwf48 rfl rfl rfl
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (Or.inr rfl) rfl
      p60 hp60 hfr60 hwf60 hvsz60 rfl rfl rfl rfl)
    iapply (show _ ⊢ live_fn_spec env TermPost gcFn60
        (fun args => iprop(⌜args = [(.Ptr (heapPtr.thin_pointer.widen none), nonNullTy .None)] ∧
          SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
          heapPtr.thin_pointer.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (heapPtr.thin_pointer.widen none)⌝)) from
      std_live_fn_spec_nonNullCast containers_widePtrWf env TermPost gcFn60 gcFn56 ⟨mkName 56⟩
        (ln 2) (ln 3) (ln 4) (ln 5) (cacheBb 0) (cacheBb 1) (cacheBb 3) (some (cacheBb 2))
        p56 heapPtr.thin_pointer hwf60 rfl rfl rfl
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hp56 hfr56 hwf56 hvsz56 rfl rfl rfl rfl)
    iexact Hs56
  isplitr
  · iapply (live_fn_spec_boxed_from containers_widePtrWf env TermPost gcFn49 gcFn61 ⟨mkName 61⟩
      (ln 0) (ln 1) (ln 2) (ln 1) (cacheBb 0) (cacheBb 1) (cacheBb 2) (cacheBb 3)
      gcBoxRawTy MiniRust.unitTy ⟨gcSz8, gcAl8, none⟩ gcSz8
      [.Validate (.Local (ln 0)) false] heapPtr.thin_pointer (.Tuple [])
      rfl rfl hno_u hwf49 rfl rfl rfl ⟨by decide, by decide⟩
      rfl rfl rfl rfl rfl rfl (Or.inr rfl) rfl
      p61 hp61 hfr61 hwf61 hvsz61 rfl rfl rfl rfl habi_br)
    iapply (live_fn_spec_boxed_as_non_null_ptr containers_widePtrWf env TermPost gcFn61
      (ln 0) (ln 1) (cacheBb 0) gcBoxRawTy MiniRust.unitTy ⟨gcSz8, gcAl8, none⟩ gcSz8
      heapPtr.thin_pointer (.Tuple []) rfl rfl hno_u hwf61 rfl rfl rfl (by decide) rfl rfl rfl rfl)
  · iintro %p_g; iapply (gcBox_globalDeallocate50_live_fn_spec env hpc TermPost hdom p_g (.own 1) aid heapPtr.thin_pointer hprov)

private theorem gcBox_evalValue_addrOf_deref_raw {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList MrThinPtr) (r : LocalName)
    (r_ptr : MrThinPtr) (p_box : Pointer (BasicProvenance Unit))
    (boxVal : MrValue) (Back : MrValue → IProp GF)
    (hfr : fr.func.locals.get r = some (mutRefTy gcBoxPointee))
    (hr : fr.locals.get r = some r_ptr)
    (hwf_r : (mutRefTy gcBoxPointee).Wf X86_64 env.prog)
    (hmeta : p_box.metadata = none)
    (haligned : gcAl8.isAligned p_box.thin_pointer.addr = true) :
    let th : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    let p_bx : MrPlace := { ptr := p_box, aligned := true }
    live_place_pts X86_64 env { ptr := r_ptr.widen none, aligned := true } (.own 1) (.Ptr p_box) (mutRefTy gcBoxPointee) ∗
      liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx boxVal Back ⊢
      WPi embedLangStep tid (ExceptT.run (th.evalValueLang env (.AddrOf (.Deref (.Load (.Local r)) gcBoxU64Ty) (.Raw .None)))) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤{{ res,
          ⌜res = ((.Ptr p_box, stdThinRawTy), th)⌝ ∗
          val_valid X86_64 env (.Ptr p_box) stdThinRawTy ∗
          live_place_pts X86_64 env { ptr := r_ptr.widen none, aligned := true } (.own 1) (.Ptr p_box) (mutRefTy gcBoxPointee) ∗
          liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx boxVal Back }} := by
  intro th p_bx
  have hsz_r : env.computeSize gcBoxPointee.layout p_box.metadata = .ret gcSz8 := by
    rw [hmeta]; rfl
  have hal_r : env.computeAlign gcBoxPointee.layout p_box.metadata = .ret gcAl8 := by
    rw [hmeta]; rfl
  have hlay_bx : gcBoxU64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := rfl
  have hty_lay := MiniRust.Ty.layout_eq_ret_of_layout? X86_64 gcBoxU64Ty (.Sized gcSz8 gcAl8) hlay_bx
  apply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_deref_safe_live (threadWP env TermPost) NoErrPost tid)
  iintro ⟨Hr, Hh⟩
  icases (live_place_pts_extract_val_valid env { ptr := r_ptr.widen none, aligned := true } (.own 1) (.Ptr p_box)
    (mutRefTy gcBoxPointee)) $$ Hr with ⟨Hr, #Hv_r⟩
  icases (live_ptr_valid_of_val_valid env (.Ptr p_box) (.Ref .Mutable gcBoxPointee)) $$ Hv_r with ⟨%p_ptr', %heq_p, #Hpv⟩
  cases heq_p
  ihave Hld := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid th env fr r (mutRefTy gcBoxPointee)
    r_ptr (.own 1) (.Ptr p_box) iprop(liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx boxVal Back)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr hwf_r
    (live_checkValueDeref_mutRefHandle (threadWP env TermPost) NoErrPost tid env p_bx boxVal gcBoxU64Ty
      (.Ref .Mutable gcBoxPointee) gcBoxPointee gcSz8 gcAl8 Back rfl hsz_r hlay_bx) $$ [Hr Hh]
  · iframe Hr Hh
  iapply IrisITree.wpi_wand $$ Hld; iintro %res1 ⟨%hres1, Hr', Hh'⟩; subst hres1; dsimp only
  iexists p_box, (.Ref .Mutable gcBoxPointee), gcBoxPointee, gcAl8, gcSz8,
    gcBoxPointee.layout, gcAl8, (.own 1), boxVal, gcBoxU64Ty, gcAl8
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hal_r, haligned, hsz_r, hty_lay, hal_r, hlay_bx⟩
  simp only [haligned]
  iunfold liveMutRefD at Hh'
  iunfold mutRefHandle at Hh'
  icases Hh' with ⟨⟨Hpt, #Hinb⟩, Hback⟩
  isplitl [Hpt]; { iexact Hpt }
  isplitr; { iexact Hinb }
  iintro Hpt'
  iexists callers, fr, iprop(liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx boxVal Back)
  isplitr
  · ipureintro; refine ⟨rfl, ?_⟩
    iintro HD
    ihave Hns := iwp_checkPtrDerefLang_nonSafe (threadWP env TermPost) NoErrPost tid env
      p_box (.Raw .None) rfl $$ []
    · itrivial
    iapply IrisITree.wpi_wand $$ Hns; iintro %_ _; iexact HD
  isplitr
  · iunfold ptr_valid at Hpv; icases Hpv with ⟨%hinb0, _⟩
    unfold ptr_valid; dsimp only [PtrType.metaKind, PtrType.safePointee]
    ipureintro; refine ⟨hinb0, ?_, trivial⟩; rw [hmeta]; trivial
  isplitl [Hpt' Hback]
  · iunfold liveMutRefD; iunfold mutRefHandle
    isplitl [Hpt']; · dsimp only [p_bx]; iframe Hpt' Hinb
    iexact Hback
  iintro ⟨#Hpv_raw, Hh''⟩
  isplitr; · itrivial
  isplitr
  · iunfold val_valid; iexact Hpv_raw
  iframe Hr' Hh''

/-- `LFnSpec` for `Box<u64>` drop glue (`boxDropGlueU64Mfn` = `gcFn25`). -/
def boxDropGlueU64Spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (pc : ProgCtx X86_64) (p_box heapPtr : Pointer (BasicProvenance Unit)) (aid : AllocId)
    (inVal : MrValue) (Back : MrValue → IProp GF) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = [(.Ptr p_box, stdThinRawTy)] ∧ p_box.metadata = none⌝ ∗
    liveMutRefD X86_64 pc.env gcBoxU64Ty gcSz8 { ptr := p_box, aligned := true } (.Ptr heapPtr) Back ∗
    stackSlotTok X86_64 aid .Heap heapPtr.thin_pointer.addr gcSz8 gcAl8 ∗
    live_place_pts X86_64 pc.env { ptr := heapPtr, aligned := true } (.own 1) inVal gcU64Ty ∗
    gcStaticCacheInv pc.env)
  Post := fun _ rv => iprop(⌜rv = .Tuple []⌝ ∗
    liveMutRefD X86_64 pc.env gcBoxU64Ty gcSz8 { ptr := p_box, aligned := true } (.Ptr heapPtr) Back)

theorem boxDropGlueU64Mfn_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (p_box heapPtr : Pointer (BasicProvenance Unit)) (aid : AllocId)
    (inVal : MrValue) (Back : MrValue → IProp GF)
    (hpbox_nz : p_box.thin_pointer.addr ≠ 0)
    (hpbox_al : gcAl8.isAligned p_box.thin_pointer.addr = true)
    (hprov : heapPtr.thin_pointer.provenance = some (aid, ())) :
    ⊢@{IProp GF}
      let hpPlace : MrPlace := { ptr := heapPtr, aligned := true }
      let p_bx : MrPlace := { ptr := p_box, aligned := true }
      live_fn_spec env TermPost boxDropGlueU64Mfn
        (fun args => iprop(⌜args = [(.Ptr p_box, stdThinRawTy)] ∧ p_box.metadata = none⌝ ∗
          liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx (.Ptr heapPtr) Back ∗
          stackSlotTok X86_64 aid .Heap heapPtr.thin_pointer.addr gcSz8 gcAl8 ∗
          live_place_pts X86_64 env hpPlace (.own 1) inVal gcU64Ty ∗
          gcStaticCacheInv env))
        (fun rv => iprop(⌜rv = .Tuple []⌝ ∗
          liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx (.Ptr heapPtr) Back)) := by
  let hpPlace : MrPlace := { ptr := heapPtr, aligned := true }
  let p_bx : MrPlace := { ptr := p_box, aligned := true }
  dsimp only
  rw [gcBox_boxDropGlue_eq]
  obtain ⟨p38, hp38, hfr38, hwf38, hvsz38⟩ := gc_dom_resolve env hpc hdom ⟨mkName 38⟩ gcFn38 gcFn38_get
  have hwf25 := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn25_get).1
  have hf0 : gcFn25.locals.get (ln 0) = some MiniRust.unitTy := rfl
  have hf1 : gcFn25.locals.get (ln 1) = some (mutRefTy gcBoxPointee) := rfl
  have hf6 : gcFn25.locals.get (ln 6) = some stdThinRawTy := rfl
  have hf7 : gcFn25.locals.get (ln 7) = some MiniRust.unitTy := rfl
  have hwf0 := (Function.wf_locals_get hwf25 hf0).1
  have hwf1 := (Function.wf_locals_get hwf25 hf1).1
  have hwf6 := (Function.wf_locals_get hwf25 hf6).1
  have hwf_bx : gcBoxU64Ty.Wf X86_64 env.prog := hpc ▸ gc_boxU64_wf _
  have hwf_br : gcBoxRawTy.Wf X86_64 env.prog :=
    (Function.wf_locals_get hwf38 (rfl : gcFn38.locals.get (ln 2) = some gcBoxRawTy)).1
  have hwf_nn : (nonNullTy .None).Wf X86_64 env.prog :=
    (Function.wf_locals_get hwf38 (rfl : gcFn38.locals.get (ln 12) = some stdNonNullThinTy)).1
  have hlay0 : MiniRust.unitTy.layout? X86_64 = some (.Sized Size.ZERO Align.ONE) := rfl
  have hlay1 : (mutRefTy gcBoxPointee).layout? X86_64 = some (.Sized gcSz8 gcAl8) := rfl
  have hlay6 : stdThinRawTy.layout? X86_64 = some (.Sized gcSz8 gcAl8) := gc_rawPtr_layout
  have hlay_bx : gcBoxU64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := rfl
  have ⟨hsz0, hsz8⟩ : Target.validSize X86_64 Size.ZERO = true ∧ Target.validSize X86_64 gcSz8 = true := by decide
  have hno0 : MiniRust.unitTy.hasNoSafePtrs = true := by cbv
  have habi_raw_ref : checkAbiCompatibility stdThinRawTy (mutRefTy gcBoxPointee) = .ret true := by
    rw [checkAbiCompatibility.eq_def]; cbv
  have hbb0 : gcFn25.blocks.get (cacheBb 0) = some (bbAt gcFn25 (cacheBb 0)) := rfl
  have hbb1 : gcFn25.blocks.get (cacheBb 1) = some (bbAt gcFn25 (cacheBb 1)) := rfl
  have hbb2 : gcFn25.blocks.get (cacheBb 2) = some (bbAt gcFn25 (cacheBb 2)) := rfl
  have hbb13 : gcFn25.blocks.get (cacheBb 13) = some (bbAt gcFn25 (cacheBb 13)) := rfl
  have hbb4 : gcFn25.blocks.get (cacheBb 4) = some (bbAt gcFn25 (cacheBb 4)) := rfl
  have hbb8 : gcFn25.blocks.get (cacheBb 8) = some (bbAt gcFn25 (cacheBb 8)) := rfl
  have hret25 : gcFn25.ret = ln 0 := rfl
  iapply (gcBox_live_fn_spec_cast_arg1_raw_to_mutRef env TermPost gcFn25 p_box _ _ rfl rfl hpbox_nz hpbox_al)
  refine std_enter_fn_1 env TermPost gcFn25 (ln 2) (ln 1) MiniRust.unitTy (mutRefTy gcBoxPointee)
    Size.ZERO gcSz8 Align.ONE gcAl8 _ _
    rfl hf0 hf1 (by decide) (by decide) (by decide) hlay0 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨%⟨harg, hpbox_meta⟩, Hbox, Htok_heap, Hp_el, #Hcache⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  ihave #Hs38 := gcBox_boxDrop38_live_fn_spec env hpc TermPost hdom p_box heapPtr aid Back hpbox_nz hpbox_al hprov $$ Hcache
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hret25] at hlive
  have hd_box : liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx (.Ptr heapPtr) Back ⊢
      WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr p_box) (mutRefTy gcBoxPointee))) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤{{ _u,
          liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx (.Ptr heapPtr) Back }} :=
    live_checkValueDeref_mutRefHandle (threadWP env TermPost) NoErrPost tid env p_bx (.Ptr heapPtr) gcBoxU64Ty
      (.Ref .Mutable gcBoxPointee) gcBoxPointee gcSz8 gcAl8 Back rfl (by rw [hpbox_meta]; rfl) hlay_bx
  iapply (live_wp_validate_local_ptr containers_widePtrWf env TermPost tid (fun _ _ => iprop(False))
    (callers ++ [caller_fr]) _ up _ (ln 1) true (mutRefTy gcBoxPointee) p1 (.Ptr p_box)
    (liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx (.Ptr heapPtr) Back))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact hd_box }
  inext; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hbox]; { iexact Hbox }; iintro Hp1 Hbox
  iunfold liveMutRefD at Hbox; iunfold mutRefHandle at Hbox; icases Hbox with ⟨⟨Hbox_pts, #Hbox_inb⟩, Hbox_back⟩
  icases (live_place_pts_extract_val_valid env p_bx (.own 1) (.Ptr heapPtr) gcBoxU64Ty) $$ Hbox_pts with ⟨Hbox_pts, #Hv_box⟩
  have hpv_pure : val_valid X86_64 env (.Ptr heapPtr) gcBoxU64Ty ⊢@{IProp GF}
      ⌜heapPtr.metadata = none ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
        heapPtr.thin_pointer.addr ≠ 0 ∧ gcAl8.isAligned heapPtr.thin_pointer.addr = true⌝ := by
    unfold gcBoxU64Ty val_valid ptr_valid PtrType.metaKind PtrType.safePointee
    iintro ⟨%hinb, %hm, %sz', %al', %hsz', %hal', %_, %hnz', %hal_p, %_⟩
    rcases hmeta_eq : heapPtr.metadata with _ | md
    · rw [hmeta_eq] at hsz' hal'
      change ITree.ret gcSz8 = ITree.ret sz' at hsz'
      change ITree.ret gcAl8 = ITree.ret al' at hal'
      cases hsz'; cases hal'; ipureintro; exact ⟨rfl, hinb, hnz', hal_p⟩
    · rw [hmeta_eq] at hm; exact False.elim hm
  icases hpv_pure $$ Hv_box with %⟨hheap_meta, hheap_inb, hheap_nz, hheap_al⟩
  have hheap_eq : heapPtr.thin_pointer.widen none = heapPtr := by
    cases heapPtr; simp at hheap_meta; subst hheap_meta; rfl
  have hval_box : ⊢@{IProp GF} val_valid X86_64 env (.Ptr (heapPtr.thin_pointer.widen none)) gcBoxU64Ty :=
    box_ptr_val_valid_box_of_alloc env gcU64Pointee heapPtr.thin_pointer gcSz8 gcAl8
      rfl gcBox_u64Pointee_layout gcBox_u64Pointee_inhabited (by decide) hheap_inb hheap_nz hheap_al
  ihave Hbox := (show live_place_pts X86_64 env p_bx (.own 1) (.Ptr heapPtr) gcBoxU64Ty ∗
        live_place_inbounds X86_64 p_bx gcSz8 ∗
        (∀ v', (live_place_pts X86_64 env p_bx (.own 1) v' gcBoxU64Ty ∗ live_place_inbounds X86_64 p_bx gcSz8) ={⊤}=∗ Back v') ⊢
      liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx (.Ptr heapPtr) Back by
    unfold liveMutRefD mutRefHandle; dsimp only; iintro ⟨Hp, #Hinb, Hb⟩
    isplitl [Hp]; { isplitl [Hp]; { iexact Hp }; iexact Hinb }; iexact Hb) $$ [Hbox_pts Hbox_back]
  · iframe Hbox_pts Hbox_inb Hbox_back
  std_goto_hb hbb0; dsimp only [StackFrame.jumpToBlock]
  let t6 := ln 6; let t7 := ln 7
  gc_slc hlive pt6 id6 hprov6 Htok6 Hun6 at t6 with hbb1, hf6, hlay6, hsz8
  iapply (box_step_assign_transmute_field0_deref_boxRawAddr_uninit containers_widePtrWf env TermPost tid
    (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t6 (ln 1) gcU64Pointee gcBoxPointee
    gcBoxU64Ty gcBoxRawTy MiniRust.unitTy ⟨gcSz8, gcAl8, none⟩ ⟨Size.ZERO, Align.ONE, none⟩ gcSz8
    pt6 p1 p_box heapPtr.thin_pointer (.own 1) Back)
  { exact gcBox_boxU64_eq }; { rfl }; { rfl }; { rfl }; { rfl }; { rfl }; { decide }
  { exact hbb1 }; { rfl }; { rfl }; { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hf1 }; { exact hlive.get (by live_mem) }
  { exact hwf6 }; { exact hwf_br }; { exact hwf_nn }; { exact hwf1 }; { exact hwf_bx }; { exact hpbox_meta }
  { rfl }; { rfl }; { exact hpbox_al }; { exact hheap_inb }; { exact hheap_nz }; { exact hval_box }
  inext; isplitl [Hun6]; { iexact Hun6 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Hbox]
  · iapply (show liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx (.Ptr heapPtr) Back ⊢
        liveMutRefD X86_64 env gcBoxU64Ty (Target.ptrSize X86_64) { ptr := p_box, aligned := true }
          (.Ptr (heapPtr.thin_pointer.widen none)) Back by
      rw [hheap_eq]; exact .rfl) $$ Hbox
  iintro Hp6 Hp1 Hbox
  ihave Hbox := (show liveMutRefD X86_64 env gcBoxU64Ty (Target.ptrSize X86_64) { ptr := p_box, aligned := true }
        (.Ptr (heapPtr.thin_pointer.widen none)) Back ⊢
      liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx (.Ptr heapPtr) Back by
    rw [hheap_eq]; exact .rfl) $$ Hbox
  iapply (box_step_placeMention_deref_raw_local env TermPost tid (fun _ _ => iprop(False))
    (callers ++ [caller_fr]) _ up _ t6 gcU64Ty pt6 (.own 1) (heapPtr.thin_pointer.widen none) gcSz8 gcAl8)
  { exact hbb1 }; { rfl }; { rfl }; { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hwf6 }; { rfl }; { rfl }; { exact hheap_al }
  inext; isplitl [Hp6]; { iexact Hp6 }; iintro Hp6
  std_goto_hb hbb1; dsimp only [StackFrame.jumpToBlock]
  gc_slc hlive pt7 id7 hprov7 Htok7 Hun7 at t7 with hbb2, hf7, hlay0, hsz0
  have hloc1_b2 : _ = some p1 := hlive.get (by live_mem : (ln 1, p1) ∈ _)
  ihave Hun_el := live_place_pts_to_uninit env hpPlace (.own 1) inVal gcU64Ty $$ Hp_el
  let Pre38 : SpecList (MrValue × MiniRust.Ty) → IProp GF := fun args =>
    iprop(⌜args = [(.Ptr p_box, stdThinRawTy)] ∧ p_box.metadata = none⌝ ∗
      liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx (.Ptr heapPtr) Back ∗
      stackSlotTok X86_64 aid .Heap heapPtr.thin_pointer.addr gcSz8 gcAl8 ∗
      live_place_pts_uninit X86_64 env hpPlace (.own 1) gcU64Ty)
  let Post38 : MrValue → IProp GF := fun rv =>
    iprop(⌜rv = .Tuple []⌝ ∗ liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx (.Ptr heapPtr) Back)
  iapply (live_wp_call_frame containers_widePtrWf env TermPost tid (fun _ _ => iprop(False))
    (callers ++ [caller_fr]) _ up _ ⟨mkName 38⟩ stdFnPtrTy .Rust
    [.ByValue (.AddrOf (.Deref (.Load (.Local (ln 1))) gcBoxU64Ty) (.Raw .None))]
    t7 (cacheBb 13) (some (cacheBb 14)) gcFn38 p38 pt7 MiniRust.unitTy MiniRust.unitTy Pre38 Post38
    hbb2 rfl rfl hf7 (hlive.get (by live_mem)) hp38 hfr38 hwf38 hvsz38 rfl rfl rfl std_abi_self_unit
    iprop(live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_box) (mutRefTy gcBoxPointee) ∗
      liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx (.Ptr heapPtr) Back ∗
      stackSlotTok X86_64 aid .Heap heapPtr.thin_pointer.addr gcSz8 gcAl8 ∗
      live_place_pts_uninit X86_64 env hpPlace (.own 1) gcU64Ty)
    (live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_box) (mutRefTy gcBoxPointee))
    [(.Ptr p_box, stdThinRawTy)] ?_ rfl ?_)
  · dsimp only [evalArgsWP]
    apply (iwp_evalArgumentLang_byValue (threadWP env TermPost) NoErrPost tid)
    iintro ⟨Hp1', Hbox', Htk', Hun'⟩
    ihave Hev := gcBox_evalValue_addrOf_deref_raw env TermPost tid (callers ++ [caller_fr])
      ⟨gcFn25, (fr_locals.insertOnly t6 pt6).insertOnly t7 pt7, .BackToCaller (some nb) ub caller_ret_ptr, ⟨mkName 2⟩, 0 + 1, ()⟩
      up (ln 1) p1 p_box (.Ptr heapPtr) Back hf1 hloc1_b2 hwf1 hpbox_meta hpbox_al $$ [Hp1' Hbox']
    · iframe Hp1' Hbox'
    iapply IrisITree.wpi_wand $$ Hev
    iintro %res ⟨%hres, #Hv_raw, Hp1', Hbox'⟩; subst hres
    dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · isplitr; { iexact Hv_raw }; itrivial
    isplitl [Hbox' Htk' Hun']
    · dsimp only [Pre38]; isplitr; { ipureintro; exact ⟨rfl, hpbox_meta⟩ }; iframe Hbox' Htk' Hun'
    · iexact Hp1'
  · intro loc cval cty hc
    have hargs38 : gcFn38.args = [ln 1] := rfl
    rw [hargs38] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩
    exact ⟨mutRefTy gcBoxPointee, rfl, habi_raw_ref, hwf6⟩
  · inext; isplitl [Hun7]; { iexact Hun7 }
    isplitl [Hp1 Hbox Htok_heap Hun_el]; { iframe Hp1 Hbox Htok_heap Hun_el }
    isplitr; { iexact Hs38 }
    iintro %rv7 Hp1 ⟨%hrv7, Hbox⟩ Hp7; subst hrv7; dsimp only [StackFrame.jumpToBlock]
    gc_sdc hlive Htok7 Hp7 at t7 with hbb13, hf7, hlay0, hprov7
    std_goto_hb hbb13; dsimp only [StackFrame.jumpToBlock]
    iapply (box_step_placeMention_deref_boxUnit env TermPost tid (fun _ _ => iprop(False))
      (callers ++ [caller_fr]) _ up _ (ln 1) gcBoxPointee gcBoxU64Ty p1 p_box (.own 1) (.Ptr heapPtr) Back)
    { exact hbb4 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact hwf_bx }
    { exact hpbox_meta }; { rfl }; { rfl }; { exact hlay_bx }; { exact hpbox_al }
    inext; isplitl [Hp1]; { iexact Hp1 }
    isplitl [Hbox]
    · iapply (show liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx (.Ptr heapPtr) Back ⊢
          liveMutRefD X86_64 env gcBoxU64Ty (Target.ptrSize X86_64) { ptr := p_box, aligned := true } (.Ptr heapPtr) Back from .rfl) $$ Hbox
    iintro Hp1 Hbox
    std_goto_hb hbb4; dsimp only [StackFrame.jumpToBlock]
    iapply (std_live_wp_assign_unitTuple_uninit containers_widePtrWf)
    { exact hbb8 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf0 }
    inext; isplitl [Hun0]; { iexact Hun0 }; iintro Hp0
    iapply (gcBox_return_fn_1_with1 (callers := callers) (caller_fr := caller_fr)
      (bound := ln 2) (r := ln 0) (a1 := ln 1) (tex := t6)
      (ret_ty := MiniRust.unitTy) (ty1 := mutRefTy gcBoxPointee) (tyex := stdThinRawTy)
      (ret_val := .Tuple []) (v1 := .Ptr p_box) (vex := .Ptr (heapPtr.thin_pointer.widen none)))
    { rfl }; { exact hbb8 }; { rfl }; { rfl }; { exact hret25 }; { decide }; { exact gc_ne_of_beq_false rfl }
    { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf6 }
    { exact hprov0 }; { exact hprov1 }; { exact hprov6 }
    { exact hlay0 }; { exact hlay1 }; { exact hlay6 }; { exact hwf0 }; { exact hno0 }
    isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
    isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
    isplitl [Htok6]; { iexact Htok6 }; isplitl [Hp6]; { iexact Hp6 }
    isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
    isplitr; { ipureintro; rfl }
    iapply (show liveMutRefD X86_64 env gcBoxU64Ty (Target.ptrSize X86_64) { ptr := p_box, aligned := true } (.Ptr heapPtr) Back ⊢
      liveMutRefD X86_64 env gcBoxU64Ty gcSz8 p_bx (.Ptr heapPtr) Back from .rfl) $$ Hbox

theorem boxDropGlueU64Mfn_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (p_box heapPtr : Pointer (BasicProvenance Unit)) (aid : AllocId)
    (inVal : MrValue) (Back : MrValue → IProp GF)
    (hpbox_nz : p_box.thin_pointer.addr ≠ 0)
    (hpbox_al : gcAl8.isAligned p_box.thin_pointer.addr = true)
    (hprov : heapPtr.thin_pointer.provenance = some (aid, ())) :
    ⊢@{IProp GF} lfn_spec pc TermPost boxDropGlueU64Mfn (boxDropGlueU64Spec pc p_box heapPtr aid inVal Back) := by
  iapply (gcBox_lfn_spec_of_live_fn_spec pc TermPost boxDropGlueU64Mfn
    (boxDropGlueU64Spec pc p_box heapPtr aid inVal Back) _ _ (fun _ _ => rfl) (fun _ _ => rfl))
  exact boxDropGlueU64Mfn_live_fn_spec pc.env hprog TermPost hdom p_box heapPtr aid inVal Back hpbox_nz hpbox_al hprov

end BoxStdlibShims

/-! ## Section 3: User Rust Function `box_add(a: Box<u64>, b: Box<u64>) -> u64` (`fun[3]`) on `LAstWP` -/

noncomputable section BoxAddAstProof

private noncomputable def gcBoxProgCtxOf (env : GlobalEnv (BasicMem X86_64))
    (hprog : env.prog = containersMonoProg) : ProgCtx X86_64 where
  bundle := containersProgBundle
  env := env
  oracleValid := hprog ▸ containersProgBundle_oracleValid
  polyTysWf := hprog ▸ containersProgBundle_polyTysWf
  oracleExact := fun d => hprog ▸ containersProgBundle_oracleExact d
  noCycleStubs := containersProgBundle_noCycleStubs

open Lean Meta Elab Command in
local elab "gc_box_def_sb " sbId:ident hsbId:ident " := " fd:term : command =>
  Command.liftTermElabM do
    let fdE ← Term.elabTerm fd (some (mkConst ``MiniRust.LLBC.FunDecl))
    Term.synthesizeSyntheticMVarsNoPostponing
    let fdE ← instantiateMVars fdE
    let bodyOpt := mkApp (mkConst ``MiniRust.LLBC.FunDecl.body) fdE
    let env ← getEnv
    let shouldRecurseCtor (n : Lean.Name) : Bool :=
      Bool.or (n == ``Option.some)
        (Bool.or (n == ``List.cons)
          (Bool.or (n == ``Prod.mk)
            ((`MiniRust.LLBC).isPrefixOf n)))
    let rec normCtor (fuel : Nat) (e : Expr) : MetaM Expr := do
      match fuel with
      | 0 => return e
      | fuel' + 1 =>
        if Bool.or e.isLit (Bool.or e.isSort e.isBVar) then return e
        let w ← match Lean.Kernel.whnf env {} e with
          | .ok w => pure w
          | .error err => throwError "Kernel.whnf failed: {err.toMessageData (← getOptions)}"
        if Bool.or w.isLit w.isSort then return w
        if w.isAppOfArity ``Nat.succ 1 then
          if let .lit (.natVal k) := w.appArg! then return mkNatLit (k + 1)
          return w
        if w.isAppOfArity ``Int.ofNat 1 then
          return mkApp (mkConst ``Int.ofNat) (← normCtor fuel' w.appArg!)
        if w.isAppOfArity ``Int.negSucc 1 then
          return mkApp (mkConst ``Int.negSucc) (← normCtor fuel' w.appArg!)
        if w.isAppOfArity ``String.mk 1 then
          if let .lit (.strVal s) := e then return mkStrLit s
          return w
        let fn := w.getAppFn
        if fn.isConst then
          let cname := fn.constName!
          if shouldRecurseCtor cname then
            if let some (.ctorInfo cv) := env.find? cname then
              let mut a := w.getAppArgs
              for i in [cv.numParams : a.size] do
                a := a.set! i (← normCtor fuel' a[i]!)
              return mkAppN fn a
        return w
    let optSb ← normCtor 256 bodyOpt
    if !optSb.isAppOfArity ``Option.some 2 then
      throwError "gc_box_def_sb: `{fd}.body` did not reduce to `some sb`"
    let sbExpr := optSb.getAppArgs[1]!
    let currNs ← getCurrNamespace
    let sbFullName := currNs ++ sbId.getId
    let hsbFullName := currNs ++ hsbId.getId
    addDecl (.defnDecl {
      name := sbFullName
      levelParams := []
      type := mkConst ``MiniRust.LLBC.StructuredBody
      value := sbExpr
      hints := .abbrev
      safety := .safe
    })
    modifyEnv (Lean.addNoncomputable · sbFullName)
    let optSbTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``MiniRust.LLBC.StructuredBody)
    let someSbConst := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``MiniRust.LLBC.StructuredBody) (mkConst sbFullName)
    addDecl (.thmDecl {
      name := hsbFullName
      levelParams := []
      type := mkApp3 (mkConst ``Eq [Level.one]) optSbTy bodyOpt someSbConst
      value := mkApp2 (mkConst ``Eq.refl [Level.one]) optSbTy someSbConst
    })

gc_box_def_sb boxAddSb boxAddFd_body := boxAddFd

theorem boxAdd_lowered :
    AstFunLowered containersCrate 8 containersProgBundle boxAddFd boxAddPf := by
  gc_prove_lowered

theorem boxAdd_inst :
    AstFunInst X86_64 containersProgBundle containersMonoProg containersTbl boxAddPf emptyMonoEnv boxAddMfn := by
  rw [gcBox_boxAdd_eq]
  exact LLBC.checkAstFunInst_sound X86_64
    (cert := (LLBC.buildAstFunInstCert? X86_64 containersProgBundle containersMonoProg containersTbl boxAddPf emptyMonoEnv gcFn8).getD {})
    (by decide +kernel)

private theorem gcBoxAdd_heapPlace_inbounds8 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (aid : AllocId) (ptr : MrThinPtr) (hp : ptr.provenance = some (aid, ())) :
    alloc_info (T := X86_64) aid .Heap ptr.addr gcSz8 gcAl8 ⊢@{IProp GF}
      live_place_inbounds X86_64 { ptr := ptr.widen none, aligned := true } gcSz8 := by
  have hsp : stackPlace aid ptr.addr = ({ ptr := ptr.widen none, aligned := true } : MrPlace) := by
    unfold stackPlace; cases ptr; dsimp only at hp; subst hp; rfl
  rw [← hsp]
  exact live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) aid .Heap ptr.addr gcSz8 gcAl8

private theorem gcBoxAdd_finish_noSafe_retag {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {dst : Nat} {dstTy : MiniRust.Ty} {sz : Specr.Size} {al : Specr.Align}
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some dstTy) {condB : Bool} {v : MrValue}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF} {st_th : Thread (BasicMem X86_64)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st_th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = ctx.mfn) (id_d : AllocId) (ba_d : Address)
    (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩) :
    alloc_info (T := X86_64) id_d .Stack ba_d sz al -∗
    (live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) v dstTy -∗
      ∀ st' : AstState X86_64 ctx ci rest, ⌜Thread.SameRuntime st_th st'.th⌝ -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    (if condB = true then
      iprop(live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) v dstTy -∗
        (∀ thV mmDestV,
          ⌜Thread.SameRuntime st_th thV ∧ PlaceInst X86_64 pc0.bundle pc0.env.prog ctx.tbl ctx.κ.monoEnv (.Local dst) mmDestV⌝ -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask thV mmDestV
            (fun p' ty' => iprop(⌜p' = stackPlace id_d ba_d ∧ ty' = dstTy⌝ ∗
              live_place_pts X86_64 pc0.env p' (.own 1) v ty' ∗
              (live_place_pts X86_64 pc0.env p' (.own 1) v ty' -∗
                ∀ st' : AstState X86_64 ctx ci rest, ⌜Thread.SameRuntime st_th st'.th⌝ -∗
                  LAstWP ctx ci TermPost ci.entryMask rest post st')))) ∧
        (∀ lid lty,
          ⌜(PolyPlaceExpr.Local dst : PolyPlaceExpr) = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧ (!tyHasSafePtr lty) = true⌝ -∗
          ∀ st' : AstState X86_64 ctx ci rest, ⌜Thread.SameRuntime st_th st'.th⌝ -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st'))
    else
      iprop(live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) v dstTy -∗
        ∀ st' : AstState X86_64 ctx ci rest, ⌜Thread.SameRuntime st_th st'.th⌝ -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) := by
  iintro #Hinfo_d Hk; cases condB <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iexact Hk
  · iintro Hp_d; isplit
    · iintro %thV %mmDV ⟨%hsrV, %hpiDV⟩; rw [gc_placeInst_local hpiDV]
      rcases gc_sameRuntime_frame hsrV hst with ⟨frV, hstV, hfnV, hlocV⟩
      ihave #Hlp_dV := gc_localPlace_of_allocInfo frV dst id_d ba_d dstTy sz al (by rw [hfnV, hfn]; exact hmfn_dst) (hlocV ▸ hget_d) $$ Hinfo_d
      ihave Hpl_dV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid thV frV dst id_d ba_d dstTy sz al (by rw [hstV, Thread.curFrame_append_singleton]) $$ Hlp_dV
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_d Hk] Hpl_dV
      iintro %pV %tyV ⟨%hpV, %htyV⟩; subst hpV htyV
      isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitl [Hp_d]; { iexact Hp_d }; iexact Hk
    · iintro %_ %_ %_ %st' %hsr'; iapply Hk $$ Hp_d %st' []; ipureintro; exact hsr'

private def gcBoxTyResolvesTo (ty : MiniRust.LLBC.Ty) (expected : MiniRust.Ty) : Prop :=
  ∀ pt, TyLowers containersCrate 8 containersProgBundle ty pt → resolvePolyTy? X86_64 containersProgBundle emptyMonoEnv pt = .ok expected
private def gcBoxDirectCalleeResolvesTo (fp : MiniRust.LLBC.FnPtr) (expected : FnName) : Prop :=
  ∀ callee, FnPtrLowers containersCrate 8 containersProgBundle fp callee →
    ∃ key, resolveCalleeFull? X86_64 containersProgBundle emptyMonoEnv callee = .ok (.mono key) ∧ containersTbl.fnOfKey key = some expected
private def gcBoxDropCalleeResolvesTo (fp : MiniRust.LLBC.FnPtr) (expected : FnName) : Prop :=
  ∀ callee, FnPtrLowers containersCrate 8 containersProgBundle fp callee →
    ∃ key, resolveCalleeFull? X86_64 containersProgBundle emptyMonoEnv callee = .ok (.mono key) ∧
      containersTbl.fnOfKey key = some expected ∧ dropCalleeNeedsDropTotal? X86_64 containersProgBundle emptyMonoEnv callee (.mono key) = .ok true

private theorem gcBox_calleeInst_of_resolvesTo {fp : MiniRust.LLBC.FnPtr} {expected fnName : FnName} {callee : PolyCallee} {prog : Program}
    (hchk : gcBoxDirectCalleeResolvesTo fp expected) (hfp : FnPtrLowers containersCrate 8 containersProgBundle fp callee)
    (hci : CalleeInst X86_64 containersProgBundle prog containersTbl emptyMonoEnv callee (some fnName)) : fnName = expected := by
  obtain ⟨key, hres, htbl⟩ := hchk callee hfp; cases hci <;> simp_all

private theorem gcBoxAdd_regularDirectCall {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    (hbundle : pc0.bundle = containersProgBundle) (hk : ctx.krate = containersCrate) (hp : ctx.ptrSize = 8) (hmono : ctx.κ.monoEnv = emptyMonoEnv)
    {fp : MiniRust.LLBC.FnPtr} {expected : FnName} (hchk : gcBoxDirectCalleeResolvesTo fp expected) : RegularDirectCall ctx fp := by
  intro callee rc hfp hres; rw [hk, hp, hbundle] at hfp; rw [hbundle, hmono] at hres
  obtain ⟨key, hres0, _⟩ := hchk callee hfp; rw [hres0] at hres
  have hrc := (Except.ok.inj hres).symm; subst hrc
  exact ⟨fun h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => (by cases h)⟩

private theorem gcBoxAdd_step_boxDerefTransmute {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty} {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    (hbundle : pc0.bundle = containersProgBundle) (hprog : pc0.env.prog = containersMonoProg)
    (hk : ctx.krate = containersCrate) (hp : ctx.ptrSize = 8) (htbl : ctx.tbl = containersTbl) (hmono : ctx.κ.monoEnv = emptyMonoEnv)
    {dst boxLoc : Nat} {dty bty fty : MiniRust.LLBC.Ty}
    (hres_d : gcBoxTyResolvesTo dty stdThinRawTy) (hbty_nn : isNonNullTy containersCrate bty = false) (hbox_ty : isLoweredBoxTy containersCrate bty = true)
    (hfty_none : ∀ pt, checkTyLowers containersCrate 8 containersProgBundle fty pt = false)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some stdThinRawTy)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.Assign { kind := .Local dst, ty := dty }
      (.UnaryOp (.Cast (.Other "BoxDerefTransmute"))
        (.Copy { kind := .Projection { kind := .Local boxLoc, ty := bty } (.Field none 0), ty := fty })) :: rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = ctx.mfn) (id_d id_b : AllocId) (ba_d ba_b : Address)
    (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (ptr : MrThinPtr) (inVal : MrValue) (hptr_inb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true) :
    let hPl : MrPlace := { ptr := ptr.widen none, aligned := true }
    alloc_info (T := X86_64) id_d .Stack ba_d gcSz8 gcAl8 -∗ localPlace X86_64 fr boxLoc id_b ba_b gcBoxU64Ty gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) stdThinRawTy -∗
    live_place_pts X86_64 pc0.env (stackPlace id_b ba_b) (.own 1) (.Ptr (ptr.widen none)) gcBoxU64Ty -∗
    live_place_pts X86_64 pc0.env hPl (.own 1) inVal gcU64Ty -∗ live_place_inbounds X86_64 hPl gcSz8 -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) (.Ptr (ptr.widen none)) stdThinRawTy -∗
      live_place_pts X86_64 pc0.env (stackPlace id_b ba_b) (.own 1) (.Ptr (ptr.widen none)) gcBoxU64Ty -∗
      live_place_pts X86_64 pc0.env hPl (.own 1) inVal gcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  intro hPl; iintro #Hinfo_d #Hlp_b Hun_d Hp_b Hp_h #Hinb_h Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  ihave #Hlp_d := gc_localPlace_of_allocInfo fr dst id_d ba_d stdThinRawTy gcSz8 gcAl8 (hfn ▸ hmfn_dst) hget_d $$ Hinfo_d
  let D : IProp GF := iprop(live_place_pts X86_64 pc0.env hPl (.own 1) inVal gcU64Ty ∗ live_place_inbounds X86_64 hPl gcSz8)
  have hDeref : D ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr (ptr.widen none)) gcBoxU64Ty).run) @>
      langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤ {{ fun () => D }} :=
    live_checkValueDeref_ptr_sized (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env hPl (.own 1)
      inVal gcU64Ty (.Box gcU64Pointee) gcU64Pointee gcSz8 gcAl8 rfl rfl gc_u64_layout
  iapply last_assign_boxDerefTransmute'
  iintro %srcPlace %boxPlace %elem %mDest %tgt %innerVal %mmDest %mmRval %⟨hop_eq, hsrc_k, hdisj, hpl_d, htyl_d, hpi_d, hvi_r⟩
  have hsrc : srcPlace = { kind := .Projection { kind := .Local boxLoc, ty := bty } (.Field none 0), ty := fty } := by
    rcases hop_eq with h | h; { exact (MiniRust.LLBC.Operand.Copy.inj h).symm }; nomatch h
  subst hsrc; dsimp only at hsrc_k
  rcases MiniRust.LLBC.PlaceKind.Projection.inj hsrc_k.symm with ⟨hbp, hel⟩; subst hbp hel
  rw [hk, hp, hbundle] at hpl_d htyl_d hdisj; rw [hbundle, hprog, htbl, hmono] at hpi_d hvi_r
  have hmD := gc_placeLowers_local hpl_d; subst hmD; rw [gc_placeInst_local hpi_d]
  have hres_tgt := hres_d tgt htyl_d
  have hinner : innerVal = .Load (.Local boxLoc) := by
    rcases hdisj with ⟨mBox, _, _, hpl_b, hinv⟩ | hop_l
    · rw [gc_placeLowers_local hpl_b] at hinv; exact hinv
    · exfalso; dsimp only [OperandLowers, checkOperandLowers] at hop_l
      rw [checkOperandLowersAux.eq_def] at hop_l; dsimp only [packedSubsliceInfoAny?] at hop_l
      cases innerVal with
      | Load mp =>
        dsimp only at hop_l; rw [checkPlaceLowersAux.eq_def] at hop_l; dsimp only at hop_l
        simp only [hbty_nn, hbox_ty, Bool.true_or, Bool.false_eq_true, ↓reduceIte] at hop_l
        cases mp with
        | Deref vIn fieldTy =>
          cases vIn with
          | UnOp u1 v1 =>
            cases u1 with
            | Cast c1 =>
              cases c1 with
              | Transmute _ =>
                cases v1 with
                | UnOp u2 v2 =>
                  cases u2 with
                  | GetThinPointer =>
                    cases v2 with
                    | AddrOf _ _ =>
                      dsimp only at hop_l; simp only [Bool.and_eq_true] at hop_l
                      have hfn := hfty_none fieldTy; rw [hop_l.1.2] at hfn; cases hfn
                    | _ => cases hop_l
                  | _ => cases hop_l
                | _ => cases hop_l
              | _ => cases hop_l
            | _ => cases hop_l
          | _ => cases hop_l
        | _ => cases hop_l
      | _ => dsimp only at hop_l; cases hop_l
  subst hinner
  have hmmR : mmRval = .UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local ⟨mkName boxLoc⟩)) := by
    cases hvi_r with
    | unOp _ _ mop mv hmvi huop =>
      rw [gc_valueInst_loadLocal hmvi] at huop; dsimp only [lowerUnOpExpr?] at huop
      rw [hres_tgt] at huop; exact (Except.ok.inj huop).symm
  subst hmmR
  have Hstmt :
      (live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) stdThinRawTy ∗
        live_place_pts X86_64 pc0.env (stackPlace id_b ba_b) (.own 1) (.Ptr (ptr.widen none)) gcBoxU64Ty ∗
        live_place_pts X86_64 pc0.env hPl (.own 1) inVal gcU64Ty ∗
        (live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) (.Ptr (ptr.widen none)) stdThinRawTy -∗
          live_place_pts X86_64 pc0.env (stackPlace id_b ba_b) (.own 1) (.Ptr (ptr.widen none)) gcBoxU64Ty -∗
          live_place_pts X86_64 pc0.env hPl (.own 1) inVal gcU64Ty -∗
          ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') ∗
        localPlace X86_64 fr dst id_d ba_d stdThinRawTy gcSz8 gcAl8 ∗
        localPlace X86_64 fr boxLoc id_b ba_b gcBoxU64Ty gcSz8 gcAl8 ∗ live_place_inbounds X86_64 hPl gcSz8) ⊢@{IProp GF}
      LStmtWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
        (.Assign (.Local ⟨mkName dst⟩) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local ⟨mkName boxLoc⟩))))
        (fun th1 => iprop(⌜th1 = st.th⌝ ∗ ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st')) := by
    refine lstmt_assign_uninit_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F₂ := ci.entryMask) st.th _ _ _ _ ?_
    iintro ⟨Hun_d', Hp_b', Hp_h', Hk', #Hlp_d', #Hlp_b', #Hinb_h'⟩
    ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d stdThinRawTy gcSz8 gcAl8 hcur $$ Hlp_d'
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d' Hp_b' Hp_h' Hk'] Hpl_d
    iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
    have Hcast :
        (live_place_pts X86_64 pc0.env (stackPlace id_b ba_b) (.own 1) (.Ptr (ptr.widen none)) gcBoxU64Ty ∗
          live_place_pts X86_64 pc0.env hPl (.own 1) inVal gcU64Ty ∗
          localPlace X86_64 fr boxLoc id_b ba_b gcBoxU64Ty gcSz8 gcAl8 ∗ live_place_inbounds X86_64 hPl gcSz8) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
          (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local ⟨mkName boxLoc⟩)))
          (fun v ty => iprop(⌜v = .Ptr (ptr.widen none) ∧ ty = stdThinRawTy⌝ ∗
            live_place_pts X86_64 pc0.env (stackPlace id_b ba_b) (.own 1) (.Ptr (ptr.widen none)) gcBoxU64Ty ∗
            live_place_pts X86_64 pc0.env hPl (.own 1) inVal gcU64Ty)) := by
      refine lval_cast_transmute_rawPtr ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th
        (.Raw .None) (.Load (.Local ⟨mkName boxLoc⟩)) rfl rfl (fun _ h => by cases h) (fun h => by cases h) _ _ ?_
      iintro ⟨Hp_b'', Hp_h'', #Hlp_b'', #Hinb_h''⟩
      ihave Hlv_b := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
        st.th fr boxLoc id_b ba_b gcBoxU64Ty gcSz8 gcAl8 (.own 1) (.Ptr (ptr.widen none)) D hcur (hprog ▸ gc_boxU64_wf _) hDeref $$ Hlp_b'' Hp_b'' [Hp_h'']
      · dsimp only [D]; iframe Hp_h'' Hinb_h''
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hlv_b
      iintro %vb %tyb ⟨⟨%hvb, %htyb⟩, Hp_b'', Hp_h'', _⟩; subst hvb htyb
      iexists (.Box gcU64Pointee), ptr
      isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, hptr_inb⟩ }; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iframe Hp_b'' Hp_h''
    ihave Hc := Hcast $$ [Hp_b' Hp_h']; · iframe Hp_b' Hp_h' Hlp_b' Hinb_h'
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d' Hk'] Hc
    iintro %vc %tyc ⟨⟨%hvc, %htyc⟩, Hp_b', Hp_h'⟩; subst hvc htyc
    isplitr; { ipureintro; exact ⟨rfl, containers_widePtrWf, hprog ▸ gc_rawPtr_wf _⟩ }; isplitl [Hun_d']; { iexact Hun_d' }
    isplitr; { unfold val_valid ptr_valid; dsimp only [PtrType.metaKind, PtrType.safePointee, ThinPointer.widen]; ipureintro; exact ⟨hptr_inb, trivial, trivial⟩ }
    iintro Hp_d'; isplitr; { ipureintro; rfl }
    iintro %st' %hsr'; iapply Hk' $$ Hp_d' Hp_b' Hp_h' %st' []; ipureintro; exact hsr'
  iapply Hstmt; iframe Hun_d Hp_b Hp_h Hk Hlp_d Hlp_b Hinb_h

open Lean Meta Elab Tactic Command in
local elab "gc_box_krfl" : tactic => do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let rawGoal ← instantiateMVars (← mvarId.getType)
    let goal ← instantiateMVars (← Meta.zetaReduce rawGoal)
    if !goal.isAppOfArity ``Eq 3 then throwTacticEx `gc_box_krfl mvarId m!"expected equality goal, got {goal}"
    let lvls := goal.getAppFn.constLevels!; let eqArgs := goal.getAppArgs
    let pfBody := mkApp2 (mkConst ``Eq.refl lvls) eqArgs[0]! eqArgs[2]!
    let lvlParams := (collectLevelParams {} goal).params.toList
    let auxName ← mkAuxDeclName `_gc_box_krfl
    addDecl (.thmDecl { name := auxName, levelParams := lvlParams, type := goal, value := pfBody })
    mvarId.assign (← mkExpectedTypeHint (mkConst auxName (lvlParams.map Level.param)) rawGoal)

private def gcBoxCollectIdx {α : Type} (p : α → Bool) : Nat → List α → List Nat
  | _, [] => []
  | i, x :: xs => if p x then i :: gcBoxCollectIdx p (i + 1) xs else gcBoxCollectIdx p (i + 1) xs

private theorem gcBox_mem_collectIdx_aux {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {off k : Nat} {x : α}, xs[k]? = some x → p x = true → off + k ∈ gcBoxCollectIdx p off xs
  | _ :: _, off, 0, _, h, hp => by
    have hxeq := Option.some.inj h; subst hxeq; rw [Nat.add_zero]; unfold gcBoxCollectIdx; rw [hp]; exact List.mem_cons_self
  | _ :: xs, off, k + 1, _, h, hp => by
    unfold gcBoxCollectIdx; have ih := gcBox_mem_collectIdx_aux (xs := xs) (off := off + 1) h hp
    rw [show off + 1 + k = off + (k + 1) by omega] at ih; split; { exact List.mem_cons_of_mem _ ih }; exact ih

private theorem gcBox_eq_of_collectIdx_singleton {α : Type} {p : α → Bool} {arr : Array α} {k target : Nat} {x : α}
    (hc : gcBoxCollectIdx p 0 arr.toList = [target]) (h : arr[k]? = some x) (hp : p x = true) : k = target := by
  have hm := gcBox_mem_collectIdx_aux (off := 0) (Array.getElem?_toList.trans h) hp
  rw [Nat.zero_add, hc, List.mem_singleton] at hm; exact hm

private theorem gcBox_false_of_collectIdx_nil {α : Type} {p : α → Bool} {arr : Array α} {k : Nat} {x : α}
    (hc : gcBoxCollectIdx p 0 arr.toList = []) (h : arr[k]? = some x) : p x = false := by
  cases hp : p x with
  | false => rfl
  | true => have hm := gcBox_mem_collectIdx_aux (off := 0) (Array.getElem?_toList.trans h) hp; rw [hc] at hm; cases hm

private theorem gcBox_tyLowers_u64_eq {fuel : Nat} {pt : PolyTyId}
    (h : checkTyLowersAux containersCrate 8 containersProgBundle (.Scalar (.Integer (.Unsigned .U64))) pt (fuel + 1) = true) : pt = 0 := by
  unfold checkTyLowersAux at h
  cases hd : containersProgBundle.polyTypes[pt]? with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h; cases d <;> try (cases h; done)
    exact gcBox_eq_of_collectIdx_singleton (p := fun | .Int it => it == gcU64Int | _ => false) (by gc_box_krfl) hd h

private theorem gcBoxAdd_u64_res : gcBoxTyResolvesTo (.Scalar (.Integer (.Unsigned .U64))) gcU64Ty := by
  intro pt h; rw [gcBox_tyLowers_u64_eq h]; gc_box_krfl

private theorem gcBoxAdd_step_deref_raw_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty} {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    (hbundle : pc0.bundle = containersProgBundle) (hprog : pc0.env.prog = containersMonoProg)
    (hk : ctx.krate = containersCrate) (hp : ctx.ptrSize = 8) (htbl : ctx.tbl = containersTbl) (hmono : ctx.κ.monoEnv = emptyMonoEnv)
    {dst rawLoc : Nat} {rty : MiniRust.LLBC.Ty} (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some gcU64Ty)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.Assign { kind := .Local dst, ty := .Scalar (.Integer (.Unsigned .U64)) }
      (.Use (.Copy { kind := .Projection { kind := .Local rawLoc, ty := rty } .Deref, ty := .Scalar (.Integer (.Unsigned .U64)) }) true) :: rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = ctx.mfn) (id_d id_r : AllocId) (ba_d ba_r : Address)
    (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (ptr : MrThinPtr) (hptr_al : gcAl8.isAligned ptr.addr = true) (val : UInt64) :
    let hPl : MrPlace := { ptr := ptr.widen none, aligned := true }
    alloc_info (T := X86_64) id_d .Stack ba_d gcSz8 gcAl8 -∗ localPlace X86_64 fr rawLoc id_r ba_r stdThinRawTy gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) gcU64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_r ba_r) (.own 1) (.Ptr (ptr.widen none)) stdThinRawTy -∗
    live_place_pts X86_64 pc0.env hPl (.own 1) (.Int (Int.ofNat val.toNat)) gcU64Ty -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) (.Int (Int.ofNat val.toNat)) gcU64Ty -∗
      live_place_pts X86_64 pc0.env (stackPlace id_r ba_r) (.own 1) (.Ptr (ptr.widen none)) stdThinRawTy -∗
      live_place_pts X86_64 pc0.env hPl (.own 1) (.Int (Int.ofNat val.toNat)) gcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  intro hPl; iintro #Hinfo_d #Hlp_r Hun_d Hp_r Hp_h Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  ihave #Hlp_d := gc_localPlace_of_allocInfo fr dst id_d ba_d gcU64Ty gcSz8 gcAl8 (hfn ▸ hmfn_dst) hget_d $$ Hinfo_d
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl rfl⟩)
  iintro %mD %mR %mmD %mmR %⟨hpl_d, hrl, hpi_d, hvi_r⟩
  rw [hk, hp, hbundle] at hpl_d hrl; rw [hbundle, hprog, htbl, hmono] at hpi_d hvi_r
  have hmD := gc_placeLowers_local hpl_d; subst hmD; rw [gc_placeInst_local hpi_d]
  have hmmR : mmR = .Load (.Deref (.Load (.Local ⟨mkName rawLoc⟩)) gcU64Ty) := by
    dsimp only [RvalueLowers, checkRvalueLowers, OperandLowers, checkOperandLowers] at hrl
    rw [checkOperandLowersAux.eq_def] at hrl; dsimp only [packedSubsliceInfoAny?] at hrl
    cases mR with
    | Load mp =>
      dsimp only at hrl; rw [checkPlaceLowersAux.eq_def] at hrl; dsimp only at hrl
      cases mp with
      | Deref mInner dpt =>
        cases mInner with
        | Load mp0 =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrl
          have hmp0 := gc_placeLowersAux_local hrl.1; subst hmp0
          have hdpt : resolvePolyTy? X86_64 containersProgBundle emptyMonoEnv dpt = .ok gcU64Ty := gcBoxAdd_u64_res dpt hrl.2
          cases hvi_r with
          | load _ mmP hpi_p =>
            cases hpi_p with
            | deref _ _ mmInner mTy hvi_in hr =>
              rw [ite_eq_right Bool.false_ne_true, hdpt] at hr; have ht := (Except.ok.inj hr).symm; subst ht
              rw [gc_valueInst_loadLocal hvi_in]
        | _ => simp only [Bool.false_eq_true, ↓reduceIte] at hrl
      | _ => simp only [Bool.false_eq_true, ↓reduceIte] at hrl
    | _ => dsimp only at hrl; cases hrl
  subst hmmR
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d gcU64Ty gcSz8 gcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_r Hp_h Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have Hload :
      (live_place_pts X86_64 pc0.env (stackPlace id_r ba_r) (.own 1) (.Ptr (ptr.widen none)) stdThinRawTy ∗
        live_place_pts X86_64 pc0.env hPl (.own 1) (.Int (Int.ofNat val.toNat)) gcU64Ty ∗
        localPlace X86_64 fr rawLoc id_r ba_r stdThinRawTy gcSz8 gcAl8) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
        (.Load (.Deref (.Load (.Local ⟨mkName rawLoc⟩)) gcU64Ty))
        (fun v ty => iprop(⌜v = .Int (Int.ofNat val.toNat) ∧ ty = gcU64Ty⌝ ∗
          live_place_pts X86_64 pc0.env (stackPlace id_r ba_r) (.own 1) (.Ptr (ptr.widen none)) stdThinRawTy ∗
          live_place_pts X86_64 pc0.env hPl (.own 1) (.Int (Int.ofNat val.toNat)) gcU64Ty)) := by
    refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F₂ := ci.entryMask) st.th _ _ _ ?_
    refine lplace_deref_raw ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F₂ := ci.entryMask) st.th _ _ _ _ ?_
    iintro ⟨Hp_r', Hp_h', #Hlp_r'⟩
    ihave Hlv_r := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      st.th fr rawLoc id_r ba_r stdThinRawTy gcSz8 gcAl8 (.own 1) (.Ptr (ptr.widen none)) hcur (hprog ▸ gc_rawPtr_wf _) gc_rawPtr_noSafePtrs $$ Hlp_r' Hp_r'
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_h'] Hlv_r
    iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hp_r'⟩; subst hvr htyr
    iexists (ptr.widen none), (.Raw .None), (.Sized gcSz8 gcAl8), gcAl8; isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩ }
    iexists (.own 1), (.Int (Int.ofNat val.toNat)); isplitr; { ipureintro; exact ⟨hprog ▸ gc_u64_wf _, gc_u64_noSafePtrs⟩ }
    isplitl [Hp_h']
    · have hpl_eq : ({ ptr := ptr.widen none, aligned := gcAl8.isAligned (ptr.widen none).thin_pointer.addr } : MrPlace) = hPl := by
        dsimp only [hPl, ThinPointer.widen]; rw [hptr_al]
      iapply (show live_place_pts X86_64 pc0.env hPl (.own 1) (.Int (Int.ofNat val.toNat)) gcU64Ty ⊢
          live_place_pts X86_64 pc0.env { ptr := ptr.widen none, aligned := gcAl8.isAligned (ptr.widen none).thin_pointer.addr } (.own 1) (.Int (Int.ofNat val.toNat)) gcU64Ty by
        rw [hpl_eq]) $$ Hp_h'
    iintro Hp_h'
    ihave Hp_h' := (show live_place_pts X86_64 pc0.env { ptr := ptr.widen none, aligned := gcAl8.isAligned (ptr.widen none).thin_pointer.addr } (.own 1) (.Int (Int.ofNat val.toNat)) gcU64Ty ⊢
        live_place_pts X86_64 pc0.env hPl (.own 1) (.Int (Int.ofNat val.toNat)) gcU64Ty by
      dsimp only [hPl, ThinPointer.widen]; rw [hptr_al]) $$ Hp_h'
    isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iframe Hp_r' Hp_h'
  ihave Hld := Hload $$ [Hp_r Hp_h]; · iframe Hp_r Hp_h Hlp_r
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Hld
  iintro %vd %tyd' ⟨⟨%hvd, %htyd'⟩, Hp_r, Hp_h⟩; subst hvd htyd'
  isplitr; { ipureintro; exact ⟨rfl, containers_widePtrWf, hprog ▸ gc_u64_wf _, gc_u64_noSafePtrs⟩ }
  isplitl [Hun_d]; { iexact Hun_d }; isplitr; { iapply gc_u64_val_valid }
  iapply (gcBoxAdd_finish_noSafe_retag hmfn_dst fr hst hfn id_d ba_d hget_d) $$ Hinfo_d [Hp_r Hp_h Hk]
  iintro Hp_d %st' %hsr'; iapply Hk $$ Hp_d Hp_r Hp_h %st' []; ipureintro; exact hsr'

private theorem gcBoxAdd_step_drop_box {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty} {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    (hbundle : pc0.bundle = containersProgBundle) (hprog : pc0.env.prog = containersMonoProg)
    (hk : ctx.krate = containersCrate) (hp : ctx.ptrSize = 8) (htbl : ctx.tbl = containersTbl) (hmono : ctx.κ.monoEnv = emptyMonoEnv)
    (hfn_dom : ∀ fnName func, pc0.env.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid pc0.env fnName fnPtr)
    {boxLoc : Nat} {bty : MiniRust.LLBC.Ty} {fp : MiniRust.LLBC.FnPtr} {uw : MiniRust.LLBC.Block}
    (hcallee : gcBoxDropCalleeResolvesTo fp boxDropGlueU64Name)
    (hmk_b : ∀ pt, TyLowers containersCrate 8 containersProgBundle bty pt → resolveMetaKind? X86_64 containersProgBundle emptyMonoEnv pt = .ok .None)
    (hmfn_b : ctx.mfn.locals.get ⟨mkName boxLoc⟩ = some gcBoxU64Ty)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.Drop { kind := .Local boxLoc, ty := bty } fp .Precise uw :: rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = ctx.mfn) (id_b : AllocId) (ba_b : Address)
    (hget_b : fr.locals.get ⟨mkName boxLoc⟩ = some ⟨ba_b, some (id_b, ())⟩)
    (hba_b : 0 < ba_b) (hal_b : gcAl8.isAligned ba_b = true) (hinb_b : SpecInt.inBounds (ba_b + 8) .Unsigned (Target.ptrSize X86_64) = true)
    (aid : AllocId) (ptr : MrThinPtr) (inVal : MrValue) (hprov : ptr.provenance = some (aid, ())) :
    let hPl : MrPlace := { ptr := ptr.widen none, aligned := true }
    gcStaticCacheInv pc0.env -∗ alloc_info (T := X86_64) id_b .Stack ba_b gcSz8 gcAl8 -∗
    live_place_pts X86_64 pc0.env (stackPlace id_b ba_b) (.own 1) (.Ptr (ptr.widen none)) gcBoxU64Ty -∗
    stackSlotTok X86_64 aid .Heap ptr.addr gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env hPl (.own 1) inVal gcU64Ty -∗
    ((live_place_pts_uninit X86_64 pc0.env (stackPlace id_b ba_b) (.own 1) gcBoxU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  intro hPl; iintro #Hcache #Hinfo_b Hp_b Htok_h Hp_h Hk
  have hdg_get0 : containersMonoProg.functions.get boxDropGlueU64Name = some boxDropGlueU64Mfn := by
    rw [gcBox_boxDropGlueName_eq, gcBox_boxDropGlue_eq]; exact gcFn25_get
  have hdg_get : pc0.env.prog.functions.get boxDropGlueU64Name = some boxDropGlueU64Mfn := hprog ▸ hdg_get0
  have hwf_vsz := function_wf_of_initOk containersMonoProg_initOk hdg_get0
  have hdirect : gcBoxDirectCalleeResolvesTo fp boxDropGlueU64Name := fun callee hfp => by
    obtain ⟨k, hr, ht, _⟩ := hcallee callee hfp; exact ⟨k, hr, ht⟩
  have hneeds_c : ∀ callee rc, FnPtrLowers ctx.krate ctx.ptrSize pc0.bundle fp callee →
      resolveCalleeFull? X86_64 pc0.bundle ctx.κ.monoEnv callee = .ok rc →
      dropCalleeNeedsDropTotal? X86_64 pc0.bundle ctx.κ.monoEnv callee rc = .ok true := by
    rw [hk, hp, hbundle, hmono]; intro callee rc hfp hr
    obtain ⟨k, hr0, _, hnd⟩ := hcallee callee hfp; rw [hr0] at hr; cases hr; exact hnd
  have hdom_c : ∀ callee fnName, FnPtrLowers ctx.krate ctx.ptrSize pc0.bundle fp callee →
      CalleeInst X86_64 pc0.bundle pc0.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc0.env fnName fnPtr := fun callee fnName hfp hci => by
    rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmono] at hci
    rw [gcBox_calleeInst_of_resolvesTo hdirect hfp hci]; exact hfn_dom boxDropGlueU64Name boxDropGlueU64Mfn hdg_get
  let p_box : Pointer (BasicProvenance Unit) := (stackPlace id_b ba_b).ptr
  have hp_bx_eq : ({ ptr := p_box, aligned := true } : MrPlace) = stackPlace id_b ba_b := rfl
  let Back : MrValue → IProp GF := fun w => live_place_pts X86_64 pc0.env (stackPlace id_b ba_b) (.own 1) w gcBoxU64Ty
  let PreD : SpecList (MrValue × MiniRust.Ty) → IProp GF := fun args =>
    iprop(⌜args = [(.Ptr p_box, stdThinRawTy)] ∧ p_box.metadata = none⌝ ∗
      liveMutRefD X86_64 pc0.env gcBoxU64Ty gcSz8 { ptr := p_box, aligned := true } (.Ptr (ptr.widen none)) Back ∗
      stackSlotTok X86_64 aid .Heap ptr.addr gcSz8 gcAl8 ∗ live_place_pts X86_64 pc0.env hPl (.own 1) inVal gcU64Ty ∗ gcStaticCacheInv pc0.env)
  let PostD : MrValue → IProp GF := fun rv =>
    iprop(⌜rv = .Tuple []⌝ ∗ liveMutRefD X86_64 pc0.env gcBoxU64Ty gcSz8 { ptr := p_box, aligned := true } (.Ptr (ptr.widen none)) Back)
  ihave #Hinb_b := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id_b .Stack ba_b gcSz8 gcAl8 $$ Hinfo_b
  have hinb_b0 : SpecInt.inBounds ba_b .Unsigned (Target.ptrSize X86_64) = true :=
    specInt_inBounds_unsigned_le (by dsimp only [Address] at hba_b ⊢; omega) (by dsimp only [Address] at hba_b ⊢; omega) hinb_b
  have hpbox_nz : p_box.thin_pointer.addr ≠ 0 := by dsimp only [p_box, stackPlace, ThinPointer.widen, Address] at hba_b ⊢; omega
  iapply (Iris.BI.later_intro.trans (last_drop_precise_call_live (ctx := ctx) (ci := ci) hneeds_c hdom_c PreD PostD _ (.refl _)))
  iintro %mPlace %callee %pt %fnName %callee_fn %argPlace %mk %⟨hpl_b, htyl_b, hfp_l, hci, hfn_p, hpi_b, hmk_r⟩
  rw [hk, hp, hbundle] at hpl_b htyl_b hfp_l; rw [hbundle, hprog, htbl, hmono] at hci hpi_b
  have hmP := gc_placeLowers_local hpl_b; subst hmP; rw [gc_placeInst_local hpi_b]
  have hfn_eq := gcBox_calleeInst_of_resolvesTo hdirect hfp_l hci; rw [hfn_eq, hdg_get] at hfn_p
  have hcf : callee_fn = boxDropGlueU64Mfn := (Option.some.inj hfn_p).symm
  have hmk_eq : mk = .None := by rw [hbundle, hmono, hmk_b pt htyl_b] at hmk_r; exact (Except.ok.inj hmk_r).symm
  subst hmk_eq; isplitr
  · rw [hcf]
    have hdg_spec : ⊢@{IProp GF} live_fn_spec pc0.env TermPost boxDropGlueU64Mfn PreD PostD :=
      boxDropGlueU64Mfn_live_fn_spec pc0.env hprog TermPost hfn_dom p_box (ptr.widen none) aid inVal Back hpbox_nz hal_b hprov
    iapply hdg_spec
  iintro %th1 %hext1; rcases hext1 with ⟨c1, fr0', fr1, hst0', hst1', hfn1', hloc1'⟩
  have hfr0_eq : fr0' = fr := by
    rw [hst] at hst0'; have hrev := congrArg List.reverse hst0'
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1.symm
  subst hfr0_eq
  have hcur1 : th1.curFrame = .ret fr1 := by rcases th1 with ⟨sk1, st1, up1⟩; dsimp only at hst1' ⊢; rw [hst1', Thread.curFrame_append_singleton]
  ihave #Hlp_b1 := gc_localPlace_of_allocInfo fr1 boxLoc id_b ba_b gcBoxU64Ty gcSz8 gcAl8 (by rw [hfn1', hfn]; exact hmfn_b) (hloc1' _ _ hget_b) $$ Hinfo_b
  ihave Hpl_b1 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid th1 fr1 boxLoc id_b ba_b gcBoxU64Ty gcSz8 gcAl8 hcur1 $$ Hlp_b1
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_b Htok_h Hp_h Hk] Hpl_b1
  iintro %p_arg %ty_arg ⟨%hp_arg, %hty_arg⟩; subst hp_arg hty_arg
  have habi_dg : checkAbiCompatibility stdThinRawTy (mutRefTy gcBoxPointee) = .ret true := by rw [checkAbiCompatibility.eq_def]; cbv
  isplitr
  · ipureintro; rw [hcf]
    refine ⟨hinb_b0, trivial, hprog ▸ hwf_vsz.1, hwf_vsz.2, ?_, ?_, ⟨ln 1, ?_, mutRefTy gcBoxPointee, ?_, habi_dg, hprog ▸ gc_rawPtr_wf _⟩⟩ <;>
      (rw [gcBox_boxDropGlue_eq]; rfl)
  isplitl [Hp_b Htok_h Hp_h]
  · dsimp only [PreD]; rw [hp_bx_eq]; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
    isplitl [Hp_b]
    · iunfold liveMutRefD; iunfold mutRefHandle; dsimp only [Back]
      isplitl [Hp_b]; { isplitl [Hp_b]; { iexact Hp_b }; unfold stackPlace ThinPointer.widen; iexact Hinb_b }
      iintro %w ⟨Hp_w, _⟩; imodintro; iexact Hp_w
    iframe Htok_h Hp_h Hcache
  iintro %rv_dg ⟨%_, Hbox_out⟩ %st' %hsr'
  iunfold liveMutRefD at Hbox_out; iunfold mutRefHandle at Hbox_out
  irevert Hbox_out; rw [hp_bx_eq]; dsimp only [Back]; iintro ⟨⟨Hp_b', _⟩, _⟩
  ihave Hun_b := live_place_pts_to_uninit pc0.env (stackPlace id_b ba_b) (.own 1) (.Ptr (ptr.widen none)) gcBoxU64Ty $$ Hp_b'
  iapply Hk $$ Hun_b %st' []; ipureintro; exact hsr'

private theorem gcBoxAdd_callArgsLowers_2copyLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {s1 s2 : Nat} {t1 t2 : MiniRust.LLBC.Ty} {cargs : List PolyArgumentExpr}
    (hc : CallArgsLowers krate 8 bundle [.Copy { kind := .Local s1, ty := t1 }, .Copy { kind := .Local s2, ty := t2 }] cargs) :
    cargs = [.ByValue (.Load (.Local s1)), .ByValue (.Load (.Local s2))] := by
  rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩
  · cases hc
  · dsimp only [CallArgsLowers, checkCallArgsLowers] at hc; simp only [Bool.and_false] at hc; cases hc
  · dsimp only [CallArgsLowers, checkCallArgsLowers] at hc; simp only [Bool.and_eq_true, Bool.and_true] at hc; rcases hc with ⟨hc1, hc2⟩
    have h1 : ca1 = .ByValue (.Load (.Local s1)) := by
      cases ca1 with | InPlace _ => dsimp only [checkCallArgLowers] at hc1; cases hc1 | ByValue _ => exact congrArg PolyArgumentExpr.ByValue (gc_opLowers_copyLocal hc1)
    have h2 : ca2 = .ByValue (.Load (.Local s2)) := by
      cases ca2 with | InPlace _ => dsimp only [checkCallArgLowers] at hc2; cases hc2 | ByValue _ => exact congrArg PolyArgumentExpr.ByValue (gc_opLowers_copyLocal hc2)
    rw [h1, h2]
  · dsimp only [CallArgsLowers, checkCallArgsLowers] at hc; simp only [Bool.and_false] at hc; cases hc

private theorem gcBoxAdd_placeLowers_localField0 {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ov fuel : Nat} {ovTy fty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr}
    (hov_nn : isNonNullTy krate ovTy = false) (hov_nb : isLoweredBoxTy krate ovTy = false) (hov_nd : isDynMetadataTy krate ovTy = false)
    (hpl : checkPlaceLowersAux krate 8 bundle { kind := .Projection { kind := .Local ov, ty := ovTy } (.Field none 0), ty := fty } mp (fuel + 2) = true) :
    mp = (PolyPlaceExpr.Local ov).Field 0 := by
  unfold checkPlaceLowersAux at hpl; dsimp only at hpl
  simp only [hov_nn, hov_nb, hov_nd, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hpl
  cases mp with
  | Field mp0 idx => cases idx with | zero => exact congrArg (PolyPlaceExpr.Field · 0) (gc_placeLowersAux_local hpl) | succ _ => cases hpl
  | _ => cases hpl

private theorem gcBoxAdd_placeLowers_localField1 {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ov fuel : Nat} {ovTy fty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr}
    (hov_nb : isLoweredBoxTy krate ovTy = false) (hov_nd : isDynMetadataTy krate ovTy = false)
    (hpl : checkPlaceLowersAux krate 8 bundle { kind := .Projection { kind := .Local ov, ty := ovTy } (.Field none 1), ty := fty } mp (fuel + 2) = true) :
    mp = (PolyPlaceExpr.Local ov).Field 1 := by
  unfold checkPlaceLowersAux at hpl; dsimp only at hpl
  simp only [hov_nb, hov_nd, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hpl
  cases mp with
  | Field mp0 idx =>
    cases idx with | zero => cases hpl | succ m => cases m with | zero => exact congrArg (PolyPlaceExpr.Field · 1) (gc_placeLowersAux_local hpl) | succ _ => cases hpl
  | _ => cases hpl

/-- `LFnSpec` for `containers::box_add(a: Box<u64>, b: Box<u64>) -> u64` (`fun_decls[3]`). -/
def boxAddSpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (pc : ProgCtx X86_64) (aid1 aid2 : AllocId) (ptr1 ptr2 : MrThinPtr)
    (x y : UInt64) (_hnoov : x.toNat + y.toNat < 2 ^ 64) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr (ptr1.widen none), gcBoxU64Ty), (.Ptr (ptr2.widen none), gcBoxU64Ty)] ∧
      0 < ptr1.addr ∧ gcAl8.isAligned ptr1.addr = true ∧
      SpecInt.inBounds (ptr1.addr + 8) .Unsigned (Target.ptrSize X86_64) = true ∧
      SpecInt.inBounds ptr1.addr .Unsigned (Target.ptrSize X86_64) = true ∧ ptr1.provenance = some (aid1, ()) ∧
      0 < ptr2.addr ∧ gcAl8.isAligned ptr2.addr = true ∧
      SpecInt.inBounds (ptr2.addr + 8) .Unsigned (Target.ptrSize X86_64) = true ∧
      SpecInt.inBounds ptr2.addr .Unsigned (Target.ptrSize X86_64) = true ∧ ptr2.provenance = some (aid2, ())⌝ ∗
    stackSlotTok X86_64 aid1 .Heap ptr1.addr gcSz8 gcAl8 ∗
    live_place_pts X86_64 pc.env { ptr := ptr1.widen none, aligned := true } (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty ∗
    stackSlotTok X86_64 aid2 .Heap ptr2.addr gcSz8 gcAl8 ∗
    live_place_pts X86_64 pc.env { ptr := ptr2.widen none, aligned := true } (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty ∗
    gcStaticCacheInv pc.env)
  Post := fun _ rv => iprop(⌜rv = .Int (Int.ofNat (x.toNat + y.toNat))⌝)

private noncomputable def gcBoxSbLocalTy (loc : Nat) : MiniRust.LLBC.Ty :=
  match boxAddSb.locals[loc]? with | some (l : MiniRust.LLBC.LocalDecl) => l.ty | none => .Never
private noncomputable def gcBoxSbUniqueTy : MiniRust.LLBC.Ty :=
  match (boxAddSb.body.statements[5]? : Option MiniRust.LLBC.Statement) with | some (MiniRust.LLBC.Statement.Assign _ (.UnaryOp _ (.Copy p))) => p.ty | _ => .Never
private noncomputable def gcBoxSbDropFp : MiniRust.LLBC.FnPtr :=
  match (boxAddSb.body.statements[15]? : Option MiniRust.LLBC.Statement) with | some (MiniRust.LLBC.Statement.Drop _ fp _ _) => fp | _ => addOverflowU64Fp

private theorem boxAddGen_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF)
    (fd0 : MiniRust.LLBC.FunDecl) (pf0 : PolyFunction) (mfn0 : Function) (hsb0 : fd0.body = some boxAddSb)
    (hlower0 : AstFunLowered containersCrate 8 containersProgBundle fd0 pf0)
    (hinst0 : AstFunInst X86_64 containersProgBundle containersMonoProg containersTbl pf0 emptyMonoEnv mfn0)
    (hmfn_eq : mfn0 = gcFn8) (hres_raw : gcBoxTyResolvesTo (gcBoxSbLocalTy 6) stdThinRawTy)
    (hmk_box : ∀ pt, TyLowers containersCrate 8 containersProgBundle (gcBoxSbLocalTy 1) pt → resolveMetaKind? X86_64 containersProgBundle emptyMonoEnv pt = .ok .None)
    (huniq_none : ∀ pt, checkTyLowers containersCrate 8 containersProgBundle gcBoxSbUniqueTy pt = false)
    (hao_res : gcBoxDirectCalleeResolvesTo addOverflowU64Fp addOverflowU64Name)
    (hdg_res : ∀ regs, gcBoxDropCalleeResolvesTo { gcBoxSbDropFp with generics := { gcBoxSbDropFp.generics with regions := regs } } boxDropGlueU64Name)
    (hdom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (aid1 aid2 : AllocId) (ptr1 ptr2 : MrThinPtr) (x y : UInt64) (hnoov : x.toNat + y.toNat < 2 ^ 64) :
    ⊢@{IProp GF} lfn_spec pc TermPost mfn0 (boxAddSpec pc aid1 aid2 ptr1 ptr2 x y hnoov) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩; rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩
  dsimp only at hprog hdom; subst hprog
  let env0 : GlobalEnv (BasicMem X86_64) := { prog := containersMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs, vtable_ptrs := v_ptrs, stdout := out, stderr := err }
  let pc0 : ProgCtx X86_64 := gcBoxProgCtxOf env0 rfl
  let pcOrig : ProgCtx X86_64 := { bundle := bundle, env := env0, oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  have hspec_eq : boxAddSpec (GF := GF) pcOrig aid1 aid2 ptr1 ptr2 x y hnoov = boxAddSpec (GF := GF) pc0 aid1 aid2 ptr1 ptr2 x y hnoov := rfl
  rw [hspec_eq, lfn_spec_env_eq (pc₁ := pcOrig) (pc₂ := pc0) rfl]
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := InstCtx.empty
  let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty := AstFunCtx.mk κ containersTbl containersCrate 8 fd0 boxAddSb pf0 mfn0 containers_widePtrWf hsb0 hlower0 hinst0
  have hmfn_ret : ctx.mfn.ret = ⟨mkName 0⟩ := by change mfn0.ret = _; rw [hmfn_eq]; rfl
  have hmfn_args : ctx.mfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩] := by change mfn0.args = _; rw [hmfn_eq]; rfl
  have hmfn_l0 : ctx.mfn.locals.get ⟨mkName 0⟩ = some gcU64Ty := by change mfn0.locals.get _ = _; rw [hmfn_eq]; rfl
  have hmfn_l1 : ctx.mfn.locals.get ⟨mkName 1⟩ = some gcBoxU64Ty := by change mfn0.locals.get _ = _; rw [hmfn_eq]; rfl
  have hmfn_l2 : ctx.mfn.locals.get ⟨mkName 2⟩ = some gcBoxU64Ty := by change mfn0.locals.get _ = _; rw [hmfn_eq]; rfl
  have hmfn_l3 : ctx.mfn.locals.get ⟨mkName 3⟩ = some gcU64Ty := by change mfn0.locals.get _ = _; rw [hmfn_eq]; rfl
  have hmfn_l4 : ctx.mfn.locals.get ⟨mkName 4⟩ = some gcU64Ty := by change mfn0.locals.get _ = _; rw [hmfn_eq]; rfl
  have hmfn_l5 : ctx.mfn.locals.get ⟨mkName 5⟩ = some gcTupleU64BoolTy := by change mfn0.locals.get _ = _; rw [hmfn_eq]; rfl
  have hmfn_l6 : ctx.mfn.locals.get ⟨mkName 6⟩ = some stdThinRawTy := by change mfn0.locals.get _ = _; rw [hmfn_eq]; rfl
  have hmfn_l7 : ctx.mfn.locals.get ⟨mkName 7⟩ = some stdThinRawTy := by change mfn0.locals.get _ = _; rw [hmfn_eq]; rfl
  change ⊢@{IProp GF} lfn_spec pc0 TermPost ctx.mfn (boxAddSpec pc0 aid1 aid2 ptr1 ptr2 x y hnoov)
  apply (lfn_spec_of_AstFun ctx); apply (lfn_wp_of_AstFun ctx TermPost (boxAddSpec pc0 aid1 aid2 ptr1 ptr2 x y hnoov))
  intro ci ret_ptr arg_ptrs args hap _; iintro Hpre; iunfold boxAddSpec at Hpre
  icases Hpre with ⟨%⟨ha_eq, hp1_pos, hp1_al, hp1_inb8, hp1_inb0, hp1_prov, hp2_pos, hp2_al, hp2_inb8, hp2_inb0, hp2_prov⟩, Htok_h1, Hp_h1, Htok_h2, Hp_h2, #Hcache⟩
  subst ha_eq; have hap2 : arg_ptrs.length = 2 := hap; rcases arg_ptrs with _ | ⟨ap1, _ | ⟨ap2, _ | _⟩⟩ <;> simp at hap2
  icases stackSlotTok_extract_info aid1 .Heap ptr1.addr gcSz8 gcAl8 $$ Htok_h1 with ⟨Htok_h1, #Hinfo_h1⟩
  icases stackSlotTok_extract_info aid2 .Heap ptr2.addr gcSz8 gcAl8 $$ Htok_h2 with ⟨Htok_h2, #Hinfo_h2⟩
  ihave #Hinb_h1 := gcBoxAdd_heapPlace_inbounds8 aid1 ptr1 hp1_prov $$ Hinfo_h1
  ihave #Hinb_h2 := gcBoxAdd_heapPlace_inbounds8 aid2 ptr2 hp2_prov $$ Hinfo_h2
  let hPl1 : MrPlace := { ptr := ptr1.widen none, aligned := true }; let hPl2 : MrPlace := { ptr := ptr2.widen none, aligned := true }
  let D1 : IProp GF := iprop(live_place_pts X86_64 pc0.env hPl1 (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty ∗ live_place_inbounds X86_64 hPl1 gcSz8)
  let D2 : IProp GF := iprop(live_place_pts X86_64 pc0.env hPl2 (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty ∗ live_place_inbounds X86_64 hPl2 gcSz8)
  let D_entry : IProp GF := iprop(D1 ∗ D2)
  have hDeref1 : D_entry ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr (ptr1.widen none)) gcBoxU64Ty).run) @>
      langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤ {{ fun () => D_entry }} := by
    iintro ⟨HD1, HD2⟩
    ihave Hw := live_checkValueDeref_ptr_sized (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env hPl1 (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty (.Box gcU64Pointee) gcU64Pointee gcSz8 gcAl8 rfl rfl gc_u64_layout $$ HD1
    unfold gcBoxU64Ty; iapply IrisITree.wpi_wand $$ Hw [HD2]; iintro %_ HD1'; dsimp only [D_entry, D1]; iframe HD1' HD2
  have hDeref2 : D_entry ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr (ptr2.widen none)) gcBoxU64Ty).run) @>
      langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤ {{ fun () => D_entry }} := by
    iintro ⟨HD1, HD2⟩
    ihave Hw := live_checkValueDeref_ptr_sized (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env hPl2 (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty (.Box gcU64Pointee) gcU64Pointee gcSz8 gcAl8 rfl rfl gc_u64_layout $$ HD2
    unfold gcBoxU64Ty; iapply IrisITree.wpi_wand $$ Hw [HD1]; iintro %_ HD2'; dsimp only [D_entry, D2]; iframe HD1 HD2'
  have hDeref : AstEntryDerefAll pc0 TermPost ci.tid ctx.mfn D_entry ctx.mfn.args [(.Ptr (ptr1.widen none), gcBoxU64Ty), (.Ptr (ptr2.widen none), gcBoxU64Ty)] := by
    rw [hmfn_args]; exact ⟨gcBoxU64Ty, hmfn_l1, gc_boxU64_wf _, rfl, Or.inr hDeref1, gcBoxU64Ty, hmfn_l2, gc_boxU64_wf _, rfl, Or.inr hDeref2, trivial⟩
  iexists D_entry; isplitr; { ipureintro; exact hDeref }; isplitl [Hp_h1 Hp_h2]; { dsimp only [D_entry, D1, D2]; iframe Hp_h1 Hinb_h1 Hp_h2 Hinb_h2 }
  iintro %fr0 %st0 %⟨hst0, hfn0, _, _, hperm0, hsort0, _⟩ Hret Hargs Htok ⟨⟨Hp_h1, _⟩, ⟨Hp_h2, _⟩⟩
  have hret_ty_eq : ci.callee_ret_ty = gcU64Ty :=
    Option.some.inj (Eq.symm ((show ctx.mfn.locals.get ctx.mfn.ret = some gcU64Ty by rw [hmfn_ret]; exact hmfn_l0).symm.trans ci.hret_ty))
  iunfold live_frame_ret_pts at Hret; icases Hret with ⟨%id0, %sz0, %al0, %⟨_, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
  rw [hret_ty_eq, gc_u64_layout] at hlay0; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm) with ⟨rfl, rfl⟩
  have hret_eq : ret_ptr = ⟨ret_ptr.addr, some (id0, ())⟩ := by cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
  let ba0 : Address := ret_ptr.addr; irevert Hun0; rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iintro Hun0
  icases stackSlotTok_extract_info id0 .Stack ba0 gcSz8 gcAl8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  irevert Hargs; rw [hmfn_args]; unfold live_frame_args_pts; dsimp only [List.zip, List.zipWith, listSep]; iintro ⟨Ha1, Ha2, _⟩
  iunfold live_frame_arg_pts at Ha1; iunfold live_frame_arg_pts at Ha2
  icases Ha1 with ⟨%id1, %sz1, %al1, %cty1, %⟨_, hfty1, _, hprov1, hb1_pos, hb1_al, hlay1, hb1_inb⟩, Htok1, Hp1⟩
  icases Ha2 with ⟨%id2, %sz2, %al2, %cty2, %⟨_, hfty2, _, hprov2, hb2_pos, hb2_al, hlay2, hb2_inb⟩, Htok2, Hp2⟩
  dsimp only at hfty1 hfty2 hprov1 hprov2 hb1_pos hb1_al hb1_inb hb2_pos hb2_al hb2_inb
  rw [hfn0, hmfn_l1] at hfty1; have hct1 := (Option.some.inj hfty1).symm; subst hct1
  rw [hfn0, hmfn_l2] at hfty2; have hct2 := (Option.some.inj hfty2).symm; subst hct2
  rw [gc_boxU64_layout] at hlay1 hlay2
  rcases LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm) with ⟨rfl, rfl⟩
  rcases LayoutStrategy.Sized.inj (Option.some.inj hlay2.symm) with ⟨rfl, rfl⟩
  have hap1_eq : ap1 = ⟨ap1.addr, some (id1, ())⟩ := by cases ap1; exact congrArg (ThinPointer.mk _) hprov1
  have hap2_eq : ap2 = ⟨ap2.addr, some (id2, ())⟩ := by cases ap2; exact congrArg (ThinPointer.mk _) hprov2
  let ba1 : Address := ap1.addr; let ba2 : Address := ap2.addr
  irevert Hp1; rw [hap1_eq, gc_stackPlace_widen_eq]; iintro Hp1; irevert Hp2; rw [hap2_eq, gc_stackPlace_widen_eq]; iintro Hp2
  icases stackSlotTok_extract_info id1 .Stack ba1 gcSz8 gcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
  icases stackSlotTok_extract_info id2 .Stack ba2 gcSz8 gcAl8 $$ Htok2 with ⟨Htok2, #Hinfo2⟩
  have hperm0' : fr0.locals.entries.Perm [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)] := by
    rwa [hmfn_ret, hmfn_args, hret_eq, hap1_eq, hap2_eq] at hperm0
  have hlocs0 : MainLocals fr0.locals [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)] :=
    MainLocals.of_perm_sorted hsort0 hperm0'
  ast_unfold_body
  dsimp only [gcBoxSbLocalTy, gcBoxSbUniqueTy, gcBoxSbDropFp, boxAddSb, List.getElem?_cons_succ, List.getElem?_cons_zero] at hres_raw hmk_box huniq_none hdg_res
  -- [0..4] StorageLive 0 (skip), 5, 6, 7, 3
  iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) rfl); iintro %st1 %hst1
  iapply (gc_step_sl 5 gcTupleU64BoolTy gcSz16 gcAl8 fr0 (hst1.trans hst0) hfn0 hlocs0 rfl hmfn_l5 gc_tupleU64Bool_layout (gc_tupleU64Bool_wf _) rfl)
  iintro %id5 %ba5 %fr_5 %st_5 %⟨hb5_pos, hb5_al, hb5_inb, hfn_5, hlocs_5, hst_5⟩ Htok5 Hun5 #Hinfo5
  iapply (gc_step_sl 6 stdThinRawTy gcSz8 gcAl8 fr_5 hst_5 hfn_5 hlocs_5 rfl hmfn_l6 gc_rawPtr_layout (gc_rawPtr_wf _) rfl)
  iintro %id6 %ba6 %fr_6 %st_6 %⟨_, _, _, hfn_6, hlocs_6, hst_6⟩ Htok6 Hun6 #Hinfo6
  iapply (gc_step_sl 7 stdThinRawTy gcSz8 gcAl8 fr_6 hst_6 hfn_6 hlocs_6 rfl hmfn_l7 gc_rawPtr_layout (gc_rawPtr_wf _) rfl)
  iintro %id7 %ba7 %fr_7 %st_7 %⟨_, _, _, hfn_7, hlocs_7, hst_7⟩ Htok7 Hun7 #Hinfo7
  iapply (gc_step_sl 3 gcU64Ty gcSz8 gcAl8 fr_7 hst_7 hfn_7 hlocs_7 rfl hmfn_l3 gc_u64_layout (gc_u64_wf _) rfl)
  iintro %id3 %ba3 %fr5 %st5 %⟨_, _, _, hfn5, hlocs5, hst5⟩ Htok3 Hun3 #Hinfo3
  -- [5..6] _6 := BoxDerefTransmute (_1.0); _3 := *_6
  ihave #Hlp1_5 := gc_localPlace_of_allocInfo fr5 1 id1 ba1 gcBoxU64Ty gcSz8 gcAl8 (hfn5 ▸ hmfn_l1) (hlocs5.get (by simp)) $$ Hinfo1
  iapply (gcBoxAdd_step_boxDerefTransmute (ctx := ctx) rfl rfl rfl rfl rfl rfl hres_raw (by gc_box_krfl) (by gc_box_krfl) huniq_none hmfn_l6
    fr5 hst5 hfn5 id6 id1 ba6 ba1 (hlocs5.get (by simp)) ptr1 (.Int (Int.ofNat x.toNat)) hp1_inb0) $$ Hinfo6 Hlp1_5 Hun6 Hp1 Hp_h1 Hinb_h1
  iintro Hp6 Hp1 Hp_h1 %st6 %hsr6; rcases gc_sameRuntime_frame hsr6 hst5 with ⟨fr6, hst6, hfn6, hloc6⟩
  have hlocs6 : MainLocals fr6.locals _ := hloc6 ▸ hlocs5; have hfn6_m : fr6.func = ctx.mfn := hfn6.trans hfn5
  ihave #Hlp6_6 := gc_localPlace_of_allocInfo fr6 6 id6 ba6 stdThinRawTy gcSz8 gcAl8 (hfn6_m ▸ hmfn_l6) (hlocs6.get (by simp)) $$ Hinfo6
  iapply (gcBoxAdd_step_deref_raw_u64 (ctx := ctx) rfl rfl rfl rfl rfl rfl hmfn_l3 fr6 hst6 hfn6_m id3 id6 ba3 ba6 (hlocs6.get (by simp)) ptr1 hp1_al x) $$ Hinfo3 Hlp6_6 Hun3 Hp6 Hp_h1
  iintro Hp3 Hp6 Hp_h1 %st7 %hsr7; rcases gc_sameRuntime_frame hsr7 hst6 with ⟨fr7, hst7, hfn7, hloc7⟩
  have hlocs7 : MainLocals fr7.locals _ := hloc7 ▸ hlocs6; have hfn7_m : fr7.func = ctx.mfn := hfn7.trans hfn6_m
  -- [7..9] StorageLive 4; _7 := BoxDerefTransmute (_2.0); _4 := *_7
  iapply (gc_step_sl 4 gcU64Ty gcSz8 gcAl8 fr7 hst7 hfn7_m hlocs7 rfl hmfn_l4 gc_u64_layout (gc_u64_wf _) rfl)
  iintro %id4 %ba4 %fr8 %st8 %⟨_, _, _, hfn8, hlocs8, hst8⟩ Htok4 Hun4 #Hinfo4
  ihave #Hlp2_8 := gc_localPlace_of_allocInfo fr8 2 id2 ba2 gcBoxU64Ty gcSz8 gcAl8 (hfn8 ▸ hmfn_l2) (hlocs8.get (by simp)) $$ Hinfo2
  iapply (gcBoxAdd_step_boxDerefTransmute (ctx := ctx) rfl rfl rfl rfl rfl rfl hres_raw (by gc_box_krfl) (by gc_box_krfl) huniq_none hmfn_l7
    fr8 hst8 hfn8 id7 id2 ba7 ba2 (hlocs8.get (by simp)) ptr2 (.Int (Int.ofNat y.toNat)) hp2_inb0) $$ Hinfo7 Hlp2_8 Hun7 Hp2 Hp_h2 Hinb_h2
  iintro Hp7 Hp2 Hp_h2 %st9 %hsr9; rcases gc_sameRuntime_frame hsr9 hst8 with ⟨fr9, hst9, hfn9, hloc9⟩
  have hlocs9 : MainLocals fr9.locals _ := hloc9 ▸ hlocs8; have hfn9_m : fr9.func = ctx.mfn := hfn9.trans hfn8
  ihave #Hlp7_9 := gc_localPlace_of_allocInfo fr9 7 id7 ba7 stdThinRawTy gcSz8 gcAl8 (hfn9_m ▸ hmfn_l7) (hlocs9.get (by simp)) $$ Hinfo7
  iapply (gcBoxAdd_step_deref_raw_u64 (ctx := ctx) rfl rfl rfl rfl rfl rfl hmfn_l4 fr9 hst9 hfn9_m id4 id7 ba4 ba7 (hlocs9.get (by simp)) ptr2 hp2_al y) $$ Hinfo4 Hlp7_9 Hun4 Hp7 Hp_h2
  iintro Hp4 Hp7 Hp_h2 %st10 %hsr10; rcases gc_sameRuntime_frame hsr10 hst9 with ⟨fr10, hst10, hfn10, hloc10⟩
  have hlocs10 : MainLocals fr10.locals _ := hloc10 ▸ hlocs9; have hfn10_m : fr10.func = ctx.mfn := hfn10.trans hfn9_m
  -- [10] Call _5 := AddWithOverflow(Copy _3, Copy _4)
  have hcur10 : st10.th.curFrame = .ret fr10 := by rw [hst10, Thread.curFrame_append_singleton]
  have hao_get0 : containersMonoProg.functions.get addOverflowU64Name = some addOverflowU64Mfn := by rw [gcBox_addOverflowName_eq, gcBox_addOverflow_eq]; exact gcFn18_get
  have hao_wf := function_wf_of_initOk containersMonoProg_initOk hao_get0
  have hdom_ao : ∀ callee fnName, FnPtrLowers ctx.krate ctx.ptrSize pc0.bundle addOverflowU64Fp callee →
      CalleeInst X86_64 pc0.bundle pc0.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) → ∃ fnPtr, FnPtrDomValid pc0.env fnName fnPtr :=
    fun callee fnName hfp hci => by rw [gcBox_calleeInst_of_resolvesTo hao_res hfp hci]; exact hdom addOverflowU64Name addOverflowU64Mfn hao_get0
  ihave #Hlp3_10 := gc_localPlace_of_allocInfo fr10 3 id3 ba3 gcU64Ty gcSz8 gcAl8 (hfn10_m ▸ hmfn_l3) (hlocs10.get (by simp)) $$ Hinfo3
  ihave #Hlp4_10 := gc_localPlace_of_allocInfo fr10 4 id4 ba4 gcU64Ty gcSz8 gcAl8 (hfn10_m ▸ hmfn_l4) (hlocs10.get (by simp)) $$ Hinfo4
  iapply (Iris.BI.later_intro.trans (last_call_lfn_local_uninit (ctx := ctx) (ci := ci) (lid := 5) rfl rfl gcTupleU64BoolTy
    ⟨ba5, some (id5, ())⟩ hmfn_l5 (gc_tupleU64Bool_wf _) (by cbv) ⟨fr10, by rw [hst10]; exact List.getLast?_concat, hlocs10.get (by simp)⟩
    addOverflowU64Fp (by gc_box_krfl) (gcBoxAdd_regularDirectCall (ctx := ctx) rfl rfl rfl rfl hao_res) hdom_ao (intWithOverflowSpec .Add x y) _ (.refl _)))
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp_ao, habi_ao, hcargs_ao, hci_ao, hfn_ao, hargs_ao⟩
  have hfn_ao_eq := gcBox_calleeInst_of_resolvesTo hao_res hfp_ao hci_ao
  rw [hfn_ao_eq, show pc0.env.prog.functions.get addOverflowU64Name = some addOverflowU64Mfn from hao_get0] at hfn_ao
  have hcf_ao : callee_fn = addOverflowU64Mfn := (Option.some.inj hfn_ao).symm
  have hcc_ao : cc = .Rust := by
    cases cc with
    | Rust => rfl
    | C => exfalso; have hnoC : checkCallRegularAbi containersCrate addOverflowU64Fp .C = false := by gc_box_krfl
           change checkCallRegularAbi containersCrate addOverflowU64Fp .C = true at habi_ao; rw [hnoC] at habi_ao; cases habi_ao
  subst hcc_ao; rw [gcBoxAdd_callArgsLowers_2copyLocal hcargs_ao] at hargs_ao
  cases hargs_ao with
  | cons ha_s1 hl_s2 =>
    cases hl_s2 with
    | cons ha_s2 hnil_ao =>
      cases hnil_ao; cases ha_s1 with
      | byValue _ mv1 hvi1 =>
        cases ha_s2 with
        | byValue _ mv2 hvi2 =>
          rw [gc_valueInst_loadLocal hvi1, gc_valueInst_loadLocal hvi2]; isplitr
          · rw [hcf_ao]; iapply (intWithOverflowMfn_lfn_spec pc0 rfl TermPost addOverflowU64Mfn .Add
              (by rw [gcBox_addOverflow_eq]; rfl) (by rw [gcBox_addOverflow_eq]; rfl) (by rw [gcBox_addOverflow_eq]; rfl)
              (by rw [gcBox_addOverflow_eq]; rfl) (by rw [gcBox_addOverflow_eq]; rfl) (by rw [gcBox_addOverflow_eq]; rfl) (by rw [gcBox_addOverflow_eq]; rfl) x y)
          isplitl [Hun5]; · (rw [gc_stackPlace_widen_eq]; iexact Hun5)
          have Harg2 :
              (localPlace X86_64 fr10 3 id3 ba3 gcU64Ty gcSz8 gcAl8 ∗ localPlace X86_64 fr10 4 id4 ba4 gcU64Ty gcSz8 gcAl8 ∗
                live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty ∗
                live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty) ⊢@{IProp GF}
              LArgListWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid ci.entryMask ci.entryMask st10.th
                [.ByValue (.Load (.Local ⟨mkName 3⟩)), .ByValue (.Load (.Local ⟨mkName 4⟩))]
                (fun vs => iprop(⌜vs = [(.Int (Int.ofNat x.toNat), gcU64Ty), (.Int (Int.ofNat y.toNat), gcU64Ty)]⌝ ∗
                  live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty ∗
                  live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty)) := by
            refine LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st10.th (.ByValue (.Load (.Local ⟨mkName 3⟩))) [.ByValue (.Load (.Local ⟨mkName 4⟩))] _ _ ?_
            iintro ⟨#Hlp3', #Hlp4', Hp3', Hp4'⟩; iapply larg_byValue
            ihave Hlv3 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st10.th fr10 3 id3 ba3 gcU64Ty gcSz8 gcAl8 (.own 1) (.Int (Int.ofNat x.toNat)) hcur10 (gc_u64_wf _) gc_u64_noSafePtrs $$ Hlp3' Hp3'
            iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp4'] Hlv3
            iintro %v3 %t3 ⟨⟨%hv3, %ht3⟩, Hp3'⟩; subst hv3 ht3
            iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st10.th (.ByValue (.Load (.Local ⟨mkName 4⟩))) [] _
              iprop(localPlace X86_64 fr10 4 id4 ba4 gcU64Ty gcSz8 gcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty ∗ live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty))
            · iintro ⟨#Hlp4'', Hp4', Hp3'⟩; iapply larg_byValue
              ihave Hlv4 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st10.th fr10 4 id4 ba4 gcU64Ty gcSz8 gcAl8 (.own 1) (.Int (Int.ofNat y.toNat)) hcur10 (gc_u64_wf _) gc_u64_noSafePtrs $$ Hlp4'' Hp4'
              iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp3'] Hlv4
              iintro %v4 %t4 ⟨⟨%hv4, %ht4⟩, Hp4'⟩; subst hv4 ht4
              ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st10.th $$ []; · itrivial
              iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hp3' Hp4'] Hnil
              iintro %vs %hvs; subst hvs; isplitr; { ipureintro; rfl }; iframe Hp3' Hp4'
            · iframe Hlp4' Hp4' Hp3'
          ihave Hargs10 := Harg2 $$ [Hp3 Hp4]; · iframe Hlp3_10 Hlp4_10 Hp3 Hp4
          iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$
            [Hun0 Htok0 Htok1 Hp1 Htok2 Hp2 Htok3 Htok4 Htok5 Htok6 Hp6 Htok7 Hp7 Htok_h1 Hp_h1 Htok_h2 Hp_h2 Htok] Hargs10
          iintro %vs ⟨%hvs, Hp3, Hp4⟩; subst hvs
          have hao_args : addOverflowU64Mfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩] := by rw [gcBox_addOverflow_eq]; rfl
          have hao_ret : addOverflowU64Mfn.locals.get addOverflowU64Mfn.ret = some gcTupleU64BoolTy := by rw [gcBox_addOverflow_eq]; rfl
          have hao_cc : addOverflowU64Mfn.calling_convention = .Rust := by rw [gcBox_addOverflow_eq]; rfl
          isplitr
          · ipureintro; rw [hcf_ao]
            refine ⟨hao_wf.1, hao_wf.2, hao_cc.symm, hao_ret, gcBox_tupleU64Bool_abiCompat, by rw [hao_args]; rfl, ?_⟩
            intro loc cval cty' hmem; rw [hao_args] at hmem; simp at hmem; rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
              exact ⟨gcU64Ty, by rw [gcBox_addOverflow_eq]; rfl, gcBox_u64_abiCompat, gc_u64_wf _⟩
          isplitr; · (dsimp only [listSep]; isplitr; { iapply gc_u64_val_valid }; isplitr; { iapply gc_u64_val_valid }; itrivial)
          isplitr; · (iunfold intWithOverflowSpec; ipureintro; rfl)
          iintro %rv5 Hpost5 Hp5 %st11 %hsr11; iunfold intWithOverflowSpec at Hpost5; icases Hpost5 with %hrv5
          have hcan_sum : gcU64Int.canRepresent (ovRaw .Add x y) = true := gc_u64_canRep_of_bounds (by dsimp [ovRaw, ovRawInt]; omega) (by dsimp [ovRaw, ovRawInt]; omega)
          have hbib_sum : gcU64Int.bringInBounds (ovRaw .Add x y) = Int.ofNat (x.toNat + y.toNat) :=
            (gc_u64_bringInBounds_of_bounds (by dsimp [ovRaw, ovRawInt]; omega) (by dsimp [ovRaw, ovRawInt]; omega)).trans (by simp [ovRaw, ovRawInt, Int.natCast_add])
          have htup_eq : gcTupleU64BoolTy = tuple2Ty gcU64Ty .Bool gcSz8 gcSz16 gcAl8 := rfl
          rw [hcan_sum, hbib_sum, Bool.not_true] at hrv5; subst hrv5
          irevert Hp5; rw [gc_stackPlace_widen_eq, htup_eq]; iintro Hp5
          rcases gc_sameRuntime_frame hsr11 hst10 with ⟨fr11, hst11, hfn11, hloc11⟩
          have hlocs11 : MainLocals fr11.locals _ := hloc11 ▸ hlocs10; have hfn11_m : fr11.func = ctx.mfn := hfn11.trans hfn10_m
          have hcur11 : st11.th.curFrame = .ret fr11 := by rw [hst11, Thread.curFrame_append_singleton]
          ihave #Hinb5_raw := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id5 .Stack ba5 gcSz16 gcAl8 $$ Hinfo5
          ihave #Hinb5 := (show live_place_inbounds X86_64 { ptr := { thin_pointer := { addr := ba5, provenance := some (id5, ()) }, metadata := none }, aligned := true } gcSz16 ⊢
            live_place_inbounds X86_64 (stackPlace id5 ba5) gcSz16 from .rfl) $$ Hinb5_raw
          have hal5_fields : ∀ f ∈ ([(Size.ZERO, gcU64Ty), (gcSz8, .Bool)] : List (Offset × MiniRust.Ty)),
              ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) → fal.isAligned ((stackPlace id5 ba5).ptr.thin_pointer.addr + Size.bytes f.1) = true := by
            intro f hmem fsz fal hfl; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [gc_u64_layout] at hfl; cases hfl; simpa [stackPlace, ThinPointer.widen, Size.ZERO, Size.bytes] using hb5_al
            · rw [gc_bool_layout] at hfl; cases hfl; unfold Align.isAligned Align.bytes Align.bytesNat gcAl1
              simp only [beq_iff_eq]; exact Int.emod_eq_zero_of_dvd (Int.one_dvd _)
          icases (live_place_pts_tuple2_split pc0.env (stackPlace id5 ba5) (.own 1) (.Int (Int.ofNat (x.toNat + y.toNat))) (.Bool false) gcU64Ty .Bool gcSz8 gcSz16 gcAl8 (gc_tupleU64Bool_wf _) hal5_fields) $$ Hp5 with ⟨%_, %_, #_, Hp5_0, Hp5_1, Hrejoin5⟩
          -- [11] Assert (Move (_5.Field 1) == false)
          have hk_eq : ctx.krate = containersCrate := rfl; have hp_eq : ctx.ptrSize = 8 := rfl; have hb_eq : pc0.bundle = containersProgBundle := rfl
          ihave #Hlp5_11 := gc_localPlace_of_allocInfo fr11 5 id5 ba5 gcTupleU64BoolTy gcSz16 gcAl8 (hfn11_m ▸ hmfn_l5) (hlocs11.get (by simp)) $$ Hinfo5
          iapply last_assert'; iintro %mCond %mmCond %⟨hop_c, hvi_c⟩
          have hmmC : mmCond = .Load ((PlaceExpr.Local ⟨mkName 5⟩).Field 1) := by
            rw [hk_eq, hp_eq, hb_eq] at hop_c; dsimp only [OperandLowers, checkOperandLowers] at hop_c
            rw [checkOperandLowersAux.eq_def] at hop_c; dsimp only [packedSubsliceInfoAny?] at hop_c
            cases mCond with
            | Load mp =>
              dsimp only at hop_c; have hmp := gcBoxAdd_placeLowers_localField1 (fuel := 61) (ov := 5) (by gc_box_krfl) (by gc_box_krfl) hop_c; subst hmp
              cases hvi_c with | load _ mmP hpi_p => cases hpi_p with | field _ _ mmInner hpi_in => rw [gc_placeInst_local hpi_in]; rfl
            | _ => dsimp only at hop_c; cases hop_c
          subst hmmC
          have hb5_16 : SpecInt.inBounds (ba5 + 16) .Unsigned (Target.ptrSize X86_64) = true := hb5_inb
          have hinb5_8 : SpecInt.inBounds (ba5 + 8) .Unsigned (Target.ptrSize X86_64) = true := specInt_inBounds_unsigned_le (by omega) (by omega) hb5_16
          have Hfld1 :
              (localPlace X86_64 fr11 5 id5 ba5 gcTupleU64BoolTy gcSz16 gcAl8 ∗ live_place_inbounds X86_64 (stackPlace id5 ba5) gcSz16 ∗
                live_place_pts X86_64 pc0.env (placeOffset (stackPlace id5 ba5) gcSz8) (.own 1) (.Bool false) .Bool) ⊢@{IProp GF}
              LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st11.th
                (.Load ((PlaceExpr.Local ⟨mkName 5⟩).Field 1))
                (fun v ty => iprop(⌜v = .Bool false ∧ ty = .Bool⌝ ∗ live_place_pts X86_64 pc0.env (placeOffset (stackPlace id5 ba5) gcSz8) (.own 1) (.Bool false) .Bool)) := by
            refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F₂ := ci.entryMask) st11.th _ _ _ ?_
            refine lplace_field_sized ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F₂ := ci.entryMask) st11.th _ _ _ _ ?_
            iintro ⟨#Hlp5_11', #Hinb5', Hp5_1'⟩
            ihave Hpl5_11 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st11.th fr11 5 id5 ba5 gcTupleU64BoolTy gcSz16 gcAl8 hcur11 $$ Hlp5_11'
            icases (std_live_place_pts_to_ptr_inbounds_alive_of_offset pc0.env (stackPlace id5 ba5) gcSz16 gcSz8 (.Bool false) .Bool gcSz1 gcAl1 gcSz8 (by decide) rfl (by decide)) $$ [Hp5_1'] with ⟨%dq_a1, Halive5_1, Hback5_1⟩
            · iframe Hinb5' Hp5_1'
            iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Halive5_1 Hback5_1] Hpl5_11
            iintro %p5 %ty5 ⟨%hp5, %hty5⟩; subst hp5 hty5
            iexists [(Size.ZERO, gcU64Ty), (gcSz8, .Bool)], ⟨gcSz16, gcAl8, none⟩, none, gcSz8, .Bool, (.Sized gcSz16 gcAl8), gcSz16, gcSz1, gcAl1, dq_a1
            isplitr; { ipureintro; exact ⟨rfl, by decide, by decide, rfl, rfl, rfl, by decide, rfl, by decide, hinb5_8⟩ }
            isplitl [Halive5_1]; { iexact Halive5_1 }; iintro Halive5_1; ihave Hp5_1' := Hback5_1 $$ Halive5_1
            iexists (.own 1), (.Bool false); isplitr; { ipureintro; exact ⟨gc_bool_wf _, gc_bool_noSafePtrs⟩ }
            isplitl [Hp5_1']; { iexact Hp5_1' }; iintro Hp5_1'; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iexact Hp5_1'
          ihave Hlv5_1 := Hfld1 $$ [Hp5_1]; · iframe Hlp5_11 Hinb5 Hp5_1
          iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
            [Hp5_0 Hrejoin5 Hun0 Htok0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Hp4 Htok5 Htok6 Hp6 Htok7 Hp7 Htok_h1 Hp_h1 Htok_h2 Hp_h2 Htok] Hlv5_1
          iintro %vb %tyb ⟨⟨%hvb, %htyb⟩, Hp5_1⟩; subst hvb htyb
          iexists false; isplitr; { ipureintro; exact ⟨rfl, rfl, rfl⟩ }; iintro %st12 %hsr12
          rcases gc_sameRuntime_frame hsr12 hst11 with ⟨fr12, hst12, hfn12, hloc12⟩
          have hlocs12 : MainLocals fr12.locals _ := hloc12 ▸ hlocs11; have hfn12_m : fr12.func = ctx.mfn := hfn12.trans hfn11_m
          have hcur12 : st12.th.curFrame = .ret fr12 := by rw [hst12, Thread.curFrame_append_singleton]
          -- [12] _0 := Use (Move (_5.Field 0)) true
          ihave #Hlp0_12 := gc_localPlace_of_allocInfo fr12 0 id0 ba0 gcU64Ty gcSz8 gcAl8 (hfn12_m ▸ hmfn_l0) (hlocs12.get (by simp)) $$ Hinfo0
          ihave #Hlp5_12 := gc_localPlace_of_allocInfo fr12 5 id5 ba5 gcTupleU64BoolTy gcSz16 gcAl8 (hfn12_m ▸ hmfn_l5) (hlocs12.get (by simp)) $$ Hinfo5
          iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl rfl⟩)
          iintro %mD0 %mR0 %mmD0 %mmR0 %⟨hpl_d0, hrl0, hpi_d0, hvi_r0⟩
          have hmD0 := gc_placeLowers_local hpl_d0; subst hmD0; rw [gc_placeInst_local hpi_d0]
          have hmmR0 : mmR0 = .Load ((PlaceExpr.Local ⟨mkName 5⟩).Field 0) := by
            rw [hk_eq, hp_eq, hb_eq] at hrl0; dsimp only [RvalueLowers, checkRvalueLowers, OperandLowers, checkOperandLowers] at hrl0
            rw [checkOperandLowersAux.eq_def] at hrl0; dsimp only [packedSubsliceInfoAny?] at hrl0
            cases mR0 with
            | Load mp =>
              dsimp only at hrl0; have hmp := gcBoxAdd_placeLowers_localField0 (fuel := 61) (ov := 5) (by gc_box_krfl) (by gc_box_krfl) (by gc_box_krfl) hrl0; subst hmp
              cases hvi_r0 with | load _ mmP hpi_p => cases hpi_p with | field _ _ mmInner hpi_in => rw [gc_placeInst_local hpi_in]; rfl
            | _ => dsimp only at hrl0; cases hrl0
          subst hmmR0
          ihave Hpl0_12 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st12.th fr12 0 id0 ba0 gcU64Ty gcSz8 gcAl8 hcur12 $$ Hlp0_12
          iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
            [Hp5_0 Hp5_1 Hrejoin5 Hun0 Htok0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Hp4 Htok5 Htok6 Hp6 Htok7 Hp7 Htok_h1 Hp_h1 Htok_h2 Hp_h2 Htok] Hpl0_12
          iintro %p0 %ty0 ⟨%hp0, %hty0⟩; subst hp0 hty0
          have hinb5_0 : SpecInt.inBounds (ba5 + 0) .Unsigned (Target.ptrSize X86_64) = true := specInt_inBounds_unsigned_le (by omega) (by omega) hb5_16
          have Hfld0 :
              (localPlace X86_64 fr12 5 id5 ba5 gcTupleU64BoolTy gcSz16 gcAl8 ∗
                live_place_pts X86_64 pc0.env (placeOffset (stackPlace id5 ba5) Size.ZERO) (.own 1) (.Int (Int.ofNat (x.toNat + y.toNat))) gcU64Ty) ⊢@{IProp GF}
              LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st12.th
                (.Load ((PlaceExpr.Local ⟨mkName 5⟩).Field 0))
                (fun v ty => iprop(⌜v = .Int (Int.ofNat (x.toNat + y.toNat)) ∧ ty = gcU64Ty⌝ ∗
                  live_place_pts X86_64 pc0.env (placeOffset (stackPlace id5 ba5) Size.ZERO) (.own 1) (.Int (Int.ofNat (x.toNat + y.toNat))) gcU64Ty)) := by
            refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F₂ := ci.entryMask) st12.th _ _ _ ?_
            refine lplace_field_sized ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F₂ := ci.entryMask) st12.th _ _ _ _ ?_
            iintro ⟨#Hlp5_12', Hp5_0'⟩
            ihave Hpl5_12 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st12.th fr12 5 id5 ba5 gcTupleU64BoolTy gcSz16 gcAl8 hcur12 $$ Hlp5_12'
            iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp5_0'] Hpl5_12
            iintro %p5' %ty5' ⟨%hp5', %hty5'⟩; subst hp5' hty5'
            iexists [(Size.ZERO, gcU64Ty), (gcSz8, .Bool)], ⟨gcSz16, gcAl8, none⟩, none, Size.ZERO, gcU64Ty, (.Sized gcSz16 gcAl8), gcSz16, gcSz8, gcAl8, (.own 1)
            isplitr; { ipureintro; exact ⟨rfl, by decide, by decide, rfl, rfl, rfl, by decide, rfl, by decide, hinb5_0⟩ }
            isplitr; { have hz : ptr_inbounds_alive (GF := GF) X86_64 (stackPlace id5 ba5).ptr.thin_pointer Size.ZERO.bytes (.own 1) = iprop(emp) := rfl; rw [hz]; itrivial }
            iintro _; iexists (.own 1), (.Int (Int.ofNat (x.toNat + y.toNat))); isplitr; { ipureintro; exact ⟨gc_u64_wf _, gc_u64_noSafePtrs⟩ }
            isplitl [Hp5_0']; { iexact Hp5_0' }; iintro Hp5_0'; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iexact Hp5_0'
          ihave Hlv5_0 := Hfld0 $$ [Hp5_0]; · iframe Hlp5_12 Hp5_0
          iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
            [Hp5_1 Hrejoin5 Hun0 Htok0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Hp4 Htok5 Htok6 Hp6 Htok7 Hp7 Htok_h1 Hp_h1 Htok_h2 Hp_h2 Htok] Hlv5_0
          iintro %v0 %t0 ⟨⟨%hv0, %ht0⟩, Hp5_0⟩; subst hv0 ht0
          ihave Hp5 := Hrejoin5 $$ Hp5_0 Hp5_1
          ihave Hun5 := live_place_pts_to_uninit pc0.env (stackPlace id5 ba5) (.own 1) _ (tuple2Ty gcU64Ty .Bool gcSz8 gcSz16 gcAl8) $$ Hp5
          irevert Hun5; rw [← htup_eq]; iintro Hun5
          isplitr; { ipureintro; exact ⟨rfl, containers_widePtrWf, gc_u64_wf _, gc_u64_noSafePtrs⟩ }; isplitl [Hun0]; { iexact Hun0 }
          isplitr; { unfold val_valid gcU64Ty; dsimp only; ipureintro; exact gc_u64_canRep_of_bounds (Int.natCast_nonneg _) (by rw [Int.ofNat_eq_natCast]; omega) }
          iapply (gcBoxAdd_finish_noSafe_retag hmfn_l0 fr12 hst12 hfn12_m id0 ba0 (hlocs12.get (by simp))) $$
            Hinfo0 [Hun5 Htok0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Hp4 Htok5 Htok6 Hp6 Htok7 Hp7 Htok_h1 Hp_h1 Htok_h2 Hp_h2 Htok]
          iintro Hp0 %st13 %hsr13; rcases gc_sameRuntime_frame hsr13 hst12 with ⟨fr13, hst13, hfn13, hloc13⟩
          have hlocs13 : MainLocals fr13.locals _ := hloc13 ▸ hlocs12; have hfn13_m : fr13.func = ctx.mfn := hfn13.trans hfn12_m
          -- [13..16] StorageDead 4, StorageDead 3, Drop _2, Drop _1
          iapply (gc_step_sd_live 4 gcU64Ty gcSz8 gcAl8 fr13 hst13 hfn13_m hlocs13 rfl hmfn_l4 gc_u64_layout (gc_u64_wf _) id4 ba4 (.Int (Int.ofNat y.toNat)) (by simp))
          isplitl [Htok4]; { iexact Htok4 }; isplitl [Hp4]; { iexact Hp4 }; iintro %fr14 %st14 %⟨hfn14, hlocs14, hst14⟩; simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs14
          iapply (gc_step_sd_live 3 gcU64Ty gcSz8 gcAl8 fr14 hst14 hfn14 hlocs14 rfl hmfn_l3 gc_u64_layout (gc_u64_wf _) id3 ba3 (.Int (Int.ofNat x.toNat)) (by simp))
          isplitl [Htok3]; { iexact Htok3 }; isplitl [Hp3]; { iexact Hp3 }; iintro %fr15 %st15 %⟨hfn15, hlocs15, hst15⟩; simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs15
          iapply (gcBoxAdd_step_drop_box (ctx := ctx) rfl rfl rfl rfl rfl rfl hdom (hdg_res [.Body 0]) hmk_box hmfn_l2 fr15 hst15 hfn15 id2 ba2 (hlocs15.get (by simp)) hb2_pos hb2_al hb2_inb aid2 ptr2 (.Int (Int.ofNat y.toNat)) hp2_prov) $$ Hcache Hinfo2 Hp2 Htok_h2 Hp_h2
          iintro Hun2 %st16 %hsr16; rcases gc_sameRuntime_frame hsr16 hst15 with ⟨fr16, hst16, hfn16, hloc16⟩
          have hlocs16 : MainLocals fr16.locals _ := hloc16 ▸ hlocs15; have hfn16_m : fr16.func = ctx.mfn := hfn16.trans hfn15
          iapply (gcBoxAdd_step_drop_box (ctx := ctx) rfl rfl rfl rfl rfl rfl hdom (hdg_res [.Body 1]) hmk_box hmfn_l1 fr16 hst16 hfn16_m id1 ba1 (hlocs16.get (by simp)) hb1_pos hb1_al hb1_inb aid1 ptr1 (.Int (Int.ofNat x.toNat)) hp1_prov) $$ Hcache Hinfo1 Hp1 Htok_h1 Hp_h1
          iintro Hun1 %st17 %hsr17; rcases gc_sameRuntime_frame hsr17 hst16 with ⟨fr17, hst17, hfn17, hloc17⟩
          have hlocs17 : MainLocals fr17.locals _ := hloc17 ▸ hlocs16
          -- [17] Return (`rv == x + y`, deallocating `_7, _6, _5, _1, _2`)
          let l1_17 : List (LocalName × ThinPointer (BasicProvenance Unit)) := [(⟨mkName 7⟩, ⟨ba7, some (id7, ())⟩), (⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩), (⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩)]
          let l2_17 : List (LocalName × ThinPointer (BasicProvenance Unit)) := [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)]
          let a0_17 : LocalName × ThinPointer (BasicProvenance Unit) := (⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩)
          let remLocs : List (LocalName × ThinPointer (BasicProvenance Unit)) := l1_17 ++ l2_17
          have hperm17 : fr17.locals.entries.Perm ((ctx.mfn.ret, ret_ptr) :: remLocs) := by
            rw [hmfn_ret, hret_eq]; exact hlocs17.perm.trans (List.perm_middle (l₁ := l1_17) (a := a0_17) (l₂ := l2_17))
          iapply (last_return_entry (ctx := ctx) (ci := ci) (Post := (boxAddSpec pc0 aid1 aid2 ptr1 ptr2 x y hnoov).Post ci.γt)
            fr17 (by rw [hst17]; exact List.getLast?_concat) ret_ptr (.Int (Int.ofNat (x.toNat + y.toNat))) id0 gcSz8 gcAl8
            remLocs hperm17 (by rw [hret_eq]) (hret_ty_eq ▸ gc_u64_layout) (hret_ty_eq ▸ gc_u64_wf _) (hret_ty_eq ▸ gc_u64_noSafePtrs))
          isplitl [Htok0]; { rw [hret_eq]; iexact Htok0 }; isplitl [Hp0]; { rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iexact Hp0 }
          isplitl [Htok7 Hp7 Htok6 Hp6 Htok5 Hun5 Htok1 Hun1 Htok2 Hun2]
          · dsimp only [remLocs, l1_17, l2_17, List.cons_append, List.nil_append, listSep]
            isplitl [Htok7 Hp7]; { iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn ⟨mkName 7⟩ ⟨ba7, some (id7, ())⟩ id7 gcSz8 gcAl8 (.Ptr (ptr2.widen none)) stdThinRawTy hmfn_l7 gc_rawPtr_layout rfl); isplitl [Htok7]; { iexact Htok7 }; rw [gc_stackPlace_widen_eq]; iexact Hp7 }
            isplitl [Htok6 Hp6]; { iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn ⟨mkName 6⟩ ⟨ba6, some (id6, ())⟩ id6 gcSz8 gcAl8 (.Ptr (ptr1.widen none)) stdThinRawTy hmfn_l6 gc_rawPtr_layout rfl); isplitl [Htok6]; { iexact Htok6 }; rw [gc_stackPlace_widen_eq]; iexact Hp6 }
            isplitl [Htok5 Hun5]; { iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn ⟨mkName 5⟩ ⟨ba5, some (id5, ())⟩ id5 gcSz16 gcAl8 gcTupleU64BoolTy hmfn_l5 gc_tupleU64Bool_layout rfl); isplitl [Htok5]; { iexact Htok5 }; rw [gc_stackPlace_widen_eq]; iexact Hun5 }
            isplitl [Htok1 Hun1]; { iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn ⟨mkName 1⟩ ⟨ba1, some (id1, ())⟩ id1 gcSz8 gcAl8 gcBoxU64Ty hmfn_l1 gc_boxU64_layout rfl); isplitl [Htok1]; { iexact Htok1 }; rw [gc_stackPlace_widen_eq]; iexact Hun1 }
            isplitl [Htok2 Hun2]; { iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn ⟨mkName 2⟩ ⟨ba2, some (id2, ())⟩ id2 gcSz8 gcAl8 gcBoxU64Ty hmfn_l2 gc_boxU64_layout rfl); isplitl [Htok2]; { iexact Htok2 }; rw [gc_stackPlace_widen_eq]; iexact Hun2 }
            itrivial
          isplitl [Htok]; { iexact Htok }; iunfold boxAddSpec; ipureintro; rfl

private def gcBoxFindPolyIdx (p : PolyTyDef → Bool) : PolyTyId := (gcBoxCollectIdx p 0 containersProgBundle.polyTypes.toList).headD 0
private def gcBoxFindTrIdx (p : PolyTraitRefDef → Bool) : TraitRefId := (gcBoxCollectIdx p 0 containersProgBundle.traitRefs.toList).headD 0

private theorem gcBox_tyLowers_rawU64_eq {pt : PolyTyId}
    (h : checkTyLowers containersCrate 8 containersProgBundle ((MiniRust.LLBC.Ty.Scalar (.Integer (.Unsigned .U64))).RawPtr .Shared) pt = true) :
    pt = gcBoxFindPolyIdx (fun | .RawPtr s => s == 0 | _ => false) := by
  dsimp only [checkTyLowers] at h; unfold checkTyLowersAux at h
  cases hd : containersProgBundle.polyTypes[pt]? with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h; cases d with
    | VTablePtr vtTid =>
      have hvt : LLBC.vtablePointeeTraitId? containersCrate (MiniRust.LLBC.Ty.Scalar (.Integer (.Unsigned .U64))) = none := rfl
      change (LLBC.vtablePointeeTraitId? containersCrate (MiniRust.LLBC.Ty.Scalar (.Integer (.Unsigned .U64))) == some vtTid) = true at h
      rw [hvt] at h; cases h
    | RawPtr sub =>
      have hvt : (LLBC.vtablePointeeTraitId? containersCrate (MiniRust.LLBC.Ty.Scalar (.Integer (.Unsigned .U64)))).isNone = true := rfl
      change ((LLBC.vtablePointeeTraitId? containersCrate (MiniRust.LLBC.Ty.Scalar (.Integer (.Unsigned .U64)))).isNone &&
        checkTyLowersAux containersCrate 8 containersProgBundle (MiniRust.LLBC.Ty.Scalar (.Integer (.Unsigned .U64))) sub 63) = true at h
      rw [hvt, Bool.true_and] at h; have hs : sub = 0 := gcBox_tyLowers_u64_eq h
      exact gcBox_eq_of_collectIdx_singleton (p := fun | .RawPtr s => s == 0 | _ => false) (by gc_box_krfl) hd (by simp [hs])
    | _ => change false = true at h; cases h

private theorem gcBox_tyLowers_adt0_eq {did : Nat} {regs : List MiniRust.LLBC.Region} {target : PolyTyId} {fuel : Nat}
    (hc : gcBoxCollectIdx (fun | .Adt d [] [] [] => d == did | _ => false) 0 containersProgBundle.polyTypes.toList = [target]) {pt : PolyTyId}
    (h : checkTyLowersAux containersCrate 8 containersProgBundle
      (.Adt { id := did, generics := { regions := regs, types := [], constGenerics := [], traitRefs := [] }, builtin := none }) pt (fuel + 1) = true) : pt = target := by
  unfold checkTyLowersAux at h
  cases hd : containersProgBundle.polyTypes[pt]? with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h; dsimp only [List.head?, Option.isSome] at h; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
    split at h; { cases h }; split at h; { cases h }; cases d <;> try (cases h; done)
    rename_i d' tA cA trA; change (((did == d' && _) && _) && _) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨rfl, htA⟩, hcA⟩, htrA⟩
    cases tA with | cons _ _ => cases htA | nil => cases cA with | cons _ _ => cases hcA | nil => cases trA with | cons _ _ => cases htrA | nil => exact gcBox_eq_of_collectIdx_singleton hc hd (by simp)

private theorem gcBox_tyLowers_boxU64_eq {ref : MiniRust.LLBC.TypeDeclRef} {allocTy : MiniRust.LLBC.Ty} {pt : PolyTyId}
    (hbi : ref.builtin = some MiniRust.LLBC.BuiltinTy.Box)
    (htys : ref.generics.types = [MiniRust.LLBC.Ty.Scalar (.Integer (.Unsigned .U64)), allocTy])
    (halloc : isStdGlobalAllocTyPure containersCrate allocTy = true)
    (h : checkTyLowers containersCrate 8 containersProgBundle (.Adt ref) pt = true) :
    pt = gcBoxFindPolyIdx (fun | .Box s none => s == 0 | _ => false) := by
  dsimp only [checkTyLowers] at h; unfold checkTyLowersAux at h
  cases hd : containersProgBundle.polyTypes[pt]? with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h; dsimp only at h; rw [hbi, htys] at h
    rw [show (some MiniRust.LLBC.BuiltinTy.Box == some MiniRust.LLBC.BuiltinTy.Box) = true from rfl] at h
    dsimp only [List.head?, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.isSome] at h
    simp only [Bool.true_or, Bool.and_true, ↓reduceIte] at h
    cases d with
    | Box sub aid? =>
      cases aid? with
      | some _ => dsimp only at h; rw [halloc] at h; change (_ && (false && _)) = true at h; rw [Bool.false_and, Bool.and_false] at h; cases h
      | none =>
        dsimp only at h; rw [halloc, Bool.and_true] at h; have hs : sub = 0 := gcBox_tyLowers_u64_eq h
        exact gcBox_eq_of_collectIdx_singleton (p := fun | .Box s none => s == 0 | _ => false) (by gc_box_krfl) hd (by simp [hs])
    | _ => change false = true at h; cases h

private theorem gcBox_tyLowers_adt1_u64_nil_false {ref : MiniRust.LLBC.TypeDeclRef}
    (hbox : isLoweredBoxTy containersCrate (.Adt ref) = false) (hnn : isNonNullRef containersCrate ref = false)
    (hdyn : isDynMetadataTy containersCrate (.Adt ref) = false) (hbi : ref.builtin = none)
    (htys : ref.generics.types = [MiniRust.LLBC.Ty.Scalar (.Integer (.Unsigned .U64))])
    (hc : gcBoxCollectIdx (fun | .Adt d' [0] _ _ => d' == ref.id | _ => false) 0 containersProgBundle.polyTypes.toList = []) (pt : PolyTyId) :
    checkTyLowers containersCrate 8 containersProgBundle (.Adt ref) pt = false := by
  dsimp only [isLoweredBoxTy] at hbox; dsimp only [isDynMetadataTy] at hdyn
  rw [htys] at hbox; dsimp only [List.head?, Option.isSome] at hbox; rw [Bool.and_true] at hbox
  cases h : checkTyLowers containersCrate 8 containersProgBundle (.Adt ref) pt with
  | false => rfl
  | true =>
    dsimp only [checkTyLowers] at h; unfold checkTyLowersAux at h
    cases hd : containersProgBundle.polyTypes[pt]? with
    | none => simp [hd] at h
    | some d =>
      rw [hd] at h; dsimp only at h; split at h; { rename_i hcond; rw [hbox] at hcond; cases hcond }
      rw [hnn] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [hdyn] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [hbi, show ((none : Option MiniRust.LLBC.BuiltinTy) == some .Str) = false from rfl] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h; cases d <;> try (cases h; done)
      rename_i d' tA _ _; rw [htys] at h; change (((ref.id == d' && checkTyListLowersAux _ _ _ _ tA 63) && _) && _) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h; have htA := h.1.1.2
      have htA_eq : ∀ {krate bundle} {ts : List PolyTyId}, checkTyListLowersAux krate 8 bundle [MiniRust.LLBC.Ty.Scalar (.Integer (.Unsigned .U64))] ts 63 = true →
          ∃ t0, ts = [t0] ∧ checkTyLowersAux krate 8 bundle (MiniRust.LLBC.Ty.Scalar (.Integer (.Unsigned .U64))) t0 63 = true := by
        intro krate bundle ts hts; cases ts with
        | nil => change false = true at hts; cases hts
        | cons t0 ts1 => cases ts1 with
          | nil => change (checkTyLowersAux krate 8 bundle _ t0 63 && true) = true at hts; rw [Bool.and_true] at hts; exact ⟨t0, rfl, hts⟩
          | cons _ _ => change (checkTyLowersAux krate 8 bundle _ t0 63 && false) = true at hts; rw [Bool.and_false] at hts; cases hts
      obtain ⟨t0, rfl, ht0_l⟩ := htA_eq htA; have ht0 : t0 = 0 := gcBox_tyLowers_u64_eq ht0_l; subst ht0
      have hf := gcBox_false_of_collectIdx_nil hc hd; change (d' == ref.id) = false at hf; rw [h.1.1.1, beq_self_eq_true] at hf; cases hf

private theorem gcBox_traitRefLowers_builtin_eq {tid : Nat} {isNoop isClone : Bool}
    {parents : List MiniRust.LLBC.TraitRef} {tg : MiniRust.LLBC.GenericArgs} {target : TraitRefId} {fuel : Nat}
    (hc : gcBoxCollectIdx (fun | .BuiltinOrAuto pt pn ps [] _ _ => pt == tid && pn == isNoop && ps.length == parents.length | _ => false) 0 containersProgBundle.traitRefs.toList = [target])
    {trId : TraitRefId} (h : checkTraitRefLowersAux containersCrate 8 containersProgBundle { kind := .BuiltinOrAuto isNoop parents [] isClone, traitDeclId := tid, traitGenerics := tg } trId (fuel + 1) = true) : trId = target := by
  unfold checkTraitRefLowersAux at h
  cases hd : containersProgBundle.traitRefs[trId]? with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h; cases d <;> try (cases h; done)
    rename_i ptid pisNoop pIds aIds _ _
    dsimp only at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, _⟩, _⟩, hp_all2⟩, ha_all2⟩
    cases aIds with
    | cons _ _ => cases ha_all2
    | nil =>
      have hlen : parents.length = pIds.length := by
        clear hd hc ha_all2; induction parents generalizing pIds with
        | nil => cases pIds with | nil => rfl | cons _ _ => cases hp_all2
        | cons _ ps ih => cases pIds with | nil => cases hp_all2 | cons _ qs => change (_ && _) = true at hp_all2; simp only [Bool.and_eq_true] at hp_all2; exact congrArg Nat.succ (ih qs hp_all2.2)
      exact gcBox_eq_of_collectIdx_singleton hc hd (by simp [hlen])

private theorem gcBox_traitRefLowers_impl0_eq {pid tid : Nat} {irefRegs : List MiniRust.LLBC.Region}
    {tg : MiniRust.LLBC.GenericArgs} {target : TraitRefId} {fuel : Nat}
    (hc : gcBoxCollectIdx (fun | .TraitImpl p t [] [] [] => p == pid && t == tid | _ => false) 0 containersProgBundle.traitRefs.toList = [target]) {trId : TraitRefId}
    (h : checkTraitRefLowersAux containersCrate 8 containersProgBundle { kind := .TraitImpl { id := pid, generics := { regions := irefRegs, types := [], constGenerics := [], traitRefs := [] } }, traitDeclId := tid, traitGenerics := tg } trId (fuel + 1) = true) : trId = target := by
  unfold checkTraitRefLowersAux at h
  cases hd : containersProgBundle.traitRefs[trId]? with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h; cases d <;> try (cases h; done)
    rename_i p' t' tA cA trA
    dsimp only at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨⟨rfl, rfl⟩, htA⟩, hcA⟩, htrA⟩
    cases tA with | cons _ _ => cases htA | nil => cases cA with | cons _ _ => cases hcA | nil => cases trA with | cons _ _ => cases htrA | nil => exact gcBox_eq_of_collectIdx_singleton hc hd (by simp)

private theorem gcBox_tyList1_eq {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle} {a0 : MiniRust.LLBC.Ty} {b0 : PolyTyId} {bs : List PolyTyId}
    (h0 : ∀ b, checkTyLowersAux krate 8 bundle a0 b 64 = true → b = b0) (h : checkTyListLowersAux krate 8 bundle [a0] bs 64 = true) : bs = [b0] := by
  cases bs with
  | nil => change false = true at h; cases h
  | cons x0 bs1 => cases bs1 with
    | nil => change (checkTyLowersAux krate 8 bundle a0 x0 64 && true) = true at h; rw [Bool.and_true] at h; rw [h0 x0 h]
    | cons _ _ => change (checkTyLowersAux krate 8 bundle a0 x0 64 && false) = true at h; rw [Bool.and_false] at h; cases h

private theorem gcBox_tyList2_eq {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle} {a0 a1 : MiniRust.LLBC.Ty} {b0 b1 : PolyTyId} {bs : List PolyTyId}
    (h0 : ∀ b, checkTyLowersAux krate 8 bundle a0 b 64 = true → b = b0) (h1 : ∀ b, checkTyLowersAux krate 8 bundle a1 b 64 = true → b = b1)
    (h : checkTyListLowersAux krate 8 bundle [a0, a1] bs 64 = true) : bs = [b0, b1] := by
  cases bs with
  | nil => change false = true at h; cases h
  | cons x0 bs1 => change (checkTyLowersAux krate 8 bundle a0 x0 64 && checkTyListLowersAux krate 8 bundle [a1] bs1 64) = true at h; simp only [Bool.and_eq_true] at h; rw [h0 x0 h.1, gcBox_tyList1_eq h1 h.2]

private theorem gcBox_trList1_eq {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle} {a0 : MiniRust.LLBC.TraitRef} {b0 : TraitRefId} {bs : List TraitRefId}
    (h0 : ∀ b, checkTraitRefLowersAux krate 8 bundle a0 b 64 = true → b = b0) (h : checkTraitRefListLowersAux krate 8 bundle [a0] bs 64 = true) : bs = [b0] := by
  cases bs with
  | nil => change false = true at h; cases h
  | cons x0 bs1 => cases bs1 with
    | nil => change (checkTraitRefLowersAux krate 8 bundle a0 x0 64 && true) = true at h; rw [Bool.and_true] at h; rw [h0 x0 h]
    | cons _ _ => change (checkTraitRefLowersAux krate 8 bundle a0 x0 64 && false) = true at h; rw [Bool.and_false] at h; cases h

private theorem gcBox_trList3_eq {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle} {a0 a1 a2 : MiniRust.LLBC.TraitRef} {b0 b1 b2 : TraitRefId} {bs : List TraitRefId}
    (h0 : ∀ b, checkTraitRefLowersAux krate 8 bundle a0 b 64 = true → b = b0) (h1 : ∀ b, checkTraitRefLowersAux krate 8 bundle a1 b 64 = true → b = b1)
    (h2 : ∀ b, checkTraitRefLowersAux krate 8 bundle a2 b 64 = true → b = b2) (h : checkTraitRefListLowersAux krate 8 bundle [a0, a1, a2] bs 64 = true) : bs = [b0, b1, b2] := by
  cases bs with
  | nil => change false = true at h; cases h
  | cons x0 bs1 => cases bs1 with
    | nil => change (checkTraitRefLowersAux krate 8 bundle a0 x0 64 && false) = true at h; rw [Bool.and_false] at h; cases h
    | cons x1 bs2 =>
      change (checkTraitRefLowersAux krate 8 bundle a0 x0 64 && (checkTraitRefLowersAux krate 8 bundle a1 x1 64 && checkTraitRefListLowersAux krate 8 bundle [a2] bs2 64)) = true at h
      simp only [Bool.and_eq_true] at h; rw [h0 x0 h.1, h1 x1 h.2.1, gcBox_trList1_eq h2 h.2.2]

private theorem gcBox_trList5_eq {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle} {a0 a1 a2 a3 a4 : MiniRust.LLBC.TraitRef} {b0 b1 b2 b3 b4 : TraitRefId} {bs : List TraitRefId}
    (h0 : ∀ b, checkTraitRefLowersAux krate 8 bundle a0 b 64 = true → b = b0) (h1 : ∀ b, checkTraitRefLowersAux krate 8 bundle a1 b 64 = true → b = b1)
    (h2 : ∀ b, checkTraitRefLowersAux krate 8 bundle a2 b 64 = true → b = b2) (h3 : ∀ b, checkTraitRefLowersAux krate 8 bundle a3 b 64 = true → b = b3)
    (h4 : ∀ b, checkTraitRefLowersAux krate 8 bundle a4 b 64 = true → b = b4) (h : checkTraitRefListLowersAux krate 8 bundle [a0, a1, a2, a3, a4] bs 64 = true) : bs = [b0, b1, b2, b3, b4] := by
  cases bs with
  | nil => change false = true at h; cases h
  | cons x0 bs1 => cases bs1 with
    | nil => change (checkTraitRefLowersAux krate 8 bundle a0 x0 64 && false) = true at h; rw [Bool.and_false] at h; cases h
    | cons x1 bs2 =>
      change (checkTraitRefLowersAux krate 8 bundle a0 x0 64 && (checkTraitRefLowersAux krate 8 bundle a1 x1 64 && checkTraitRefListLowersAux krate 8 bundle [a2, a3, a4] bs2 64)) = true at h
      simp only [Bool.and_eq_true] at h; rw [h0 x0 h.1, h1 x1 h.2.1, gcBox_trList3_eq h2 h3 h4 h.2.2]

private noncomputable def gcBoxExtractMonoKey (r : Except String ResolvedCallee) : MonoKey :=
  match r with | .ok (.mono k) => k | _ => { funId := 0, env := emptyMonoEnv }
private theorem gcBox_extractMonoKey_ok {r : Except String ResolvedCallee} (h : (match r with | .ok (.mono _) => true | _ => false) = true) :
    r = .ok (.mono (gcBoxExtractMonoKey r)) := by
  rcases r with _ | rc; { cases h }
  cases rc <;> try (cases h; done)
  rfl

private theorem gcBox_directCallee_of_eq {fp : MiniRust.LLBC.FnPtr} {expected : FnName} {c0 : PolyCallee}
    (heq : ∀ callee, FnPtrLowers containersCrate 8 containersProgBundle fp callee → callee = c0)
    (hok : (match resolveCalleeFull? X86_64 containersProgBundle emptyMonoEnv c0 with | .ok (.mono _) => true | _ => false) = true)
    (htbl : (containersTbl.fnOfKey (gcBoxExtractMonoKey (resolveCalleeFull? X86_64 containersProgBundle emptyMonoEnv c0)) == some expected) = true) :
    gcBoxDirectCalleeResolvesTo fp expected := by intro callee hfp; rw [heq callee hfp]; exact ⟨_, gcBox_extractMonoKey_ok hok, beq_iff_eq.mp htbl⟩

private theorem gcBox_dropCallee_of_eq {fp : MiniRust.LLBC.FnPtr} {expected : FnName} {c0 : PolyCallee}
    (heq : ∀ callee, FnPtrLowers containersCrate 8 containersProgBundle fp callee → callee = c0)
    (hok : (match resolveCalleeFull? X86_64 containersProgBundle emptyMonoEnv c0 with | .ok (.mono _) => true | _ => false) = true)
    (htbl : (containersTbl.fnOfKey (gcBoxExtractMonoKey (resolveCalleeFull? X86_64 containersProgBundle emptyMonoEnv c0)) == some expected) = true)
    (hnd : dropCalleeNeedsDropTotal? X86_64 containersProgBundle emptyMonoEnv c0 (.mono (gcBoxExtractMonoKey (resolveCalleeFull? X86_64 containersProgBundle emptyMonoEnv c0))) = .ok true) :
    gcBoxDropCalleeResolvesTo fp expected := by intro callee hfp; rw [heq callee hfp]; exact ⟨_, gcBox_extractMonoKey_ok hok, beq_iff_eq.mp htbl, hnd⟩

/-- Verified **100% structured LLBC AST** (`LAstWP`, zero raw CFG basic-block stepping)
    specification of `containers::box_add(a: Box<u64>, b: Box<u64>) -> u64` (`fun_decls[3]`),
    exercising `Box` deref loads (`*a`, `*b`), checked `u64` addition (`*a + *b`), and
    `DropKind.Precise` heap deallocation of `b` and `a` via `boxDropGlueU64Mfn_live_fn_spec`. -/
theorem boxAdd_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (aid1 aid2 : AllocId) (ptr1 ptr2 : MrThinPtr) (x y : UInt64) (hnoov : x.toNat + y.toNat < 2 ^ 64) :
    ⊢@{IProp GF} lfn_spec pc TermPost boxAddMfn (boxAddSpec pc aid1 aid2 ptr1 ptr2 x y hnoov) := by
  refine boxAddGen_lfn_spec pc hprog TermPost boxAddFd boxAddPf boxAddMfn
    boxAddFd_body boxAdd_lowered boxAdd_inst gcBox_boxAdd_eq ?_ ?_ ?_ ?_ ?_ hdom aid1 aid2 ptr1 ptr2 x y hnoov
  · have hty6 : gcBoxSbLocalTy 6 = (MiniRust.LLBC.Ty.Scalar (.Integer (.Unsigned .U64))).RawPtr .Shared := by gc_box_krfl
    rw [hty6]; intro pt h; rw [gcBox_tyLowers_rawU64_eq h]; gc_box_krfl
  · dsimp only [gcBoxSbLocalTy, boxAddSb, List.getElem?_cons_succ, List.getElem?_cons_zero]
    intro pt h; rw [gcBox_tyLowers_boxU64_eq rfl rfl (by gc_box_krfl) h]; gc_box_krfl
  · dsimp only [gcBoxSbUniqueTy, boxAddSb, List.getElem?_cons_succ, List.getElem?_cons_zero]
    exact gcBox_tyLowers_adt1_u64_nil_false (by gc_box_krfl) (by gc_box_krfl) (by gc_box_krfl) rfl rfl (by gc_box_krfl)
  · have hfp_eq : addOverflowU64Fp = (match (boxAddSb.body.statements[10]? : Option MiniRust.LLBC.Statement) with
        | some (MiniRust.LLBC.Statement.Call { func := .Regular fp, .. } _ _) => fp | _ => gcBoxSbDropFp) := by gc_box_krfl
    rw [hfp_eq, gcBox_addOverflowName_eq]; dsimp only [boxAddSb, List.getElem?_cons_succ, List.getElem?_cons_zero]
    let id0 := gcBoxFindTrIdx (fun | .BuiltinOrAuto pt pn ps [] _ _ => pt == 1 && pn == false && ps.length == 1 | _ => false)
    let id1 := gcBoxFindTrIdx (fun | .TraitImpl p t [] [] [] => p == 4 && t == 4 | _ => false)
    let id2 := gcBoxFindTrIdx (fun | .BuiltinOrAuto pt pn ps [] _ _ => pt == 3 && pn == true && ps.length == 0 | _ => false)
    refine gcBox_directCallee_of_eq (c0 := .Fun { funId := 8, typeArgs := [0], constArgs := [], traitRefs := [id0, id1, id2] }) (fun callee hfp => ?_) (by gc_box_krfl) (by gc_kernel_cbv)
    unfold FnPtrLowers checkFnPtrLowers at hfp; cases callee with
    | Fun fr =>
      rcases fr with ⟨fid', tA, cA, trA⟩; simp only [Bool.and_eq_true, beq_iff_eq] at hfp; rcases hfp with ⟨⟨⟨rfl, hta⟩, hca⟩, htra⟩
      cases cA with | cons _ _ => change false = true at hca; cases hca | nil =>
        rw [gcBox_tyList1_eq (fun _ => gcBox_tyLowers_u64_eq) hta,
          gcBox_trList3_eq (b0 := id0) (b1 := id1) (b2 := id2) (fun _ => gcBox_traitRefLowers_builtin_eq (by gc_box_krfl)) (fun _ => gcBox_traitRefLowers_impl0_eq (by gc_box_krfl)) (fun _ => gcBox_traitRefLowers_builtin_eq (by gc_box_krfl)) htra]
    | _ => cases hfp
  · intro regs; rw [gcBox_boxDropGlueName_eq]; dsimp only [gcBoxSbDropFp, boxAddSb, List.getElem?_cons_succ, List.getElem?_cons_zero]
    let pt1 := gcBoxFindPolyIdx (fun | .Adt d [] [] [] => d == 5 | _ => false)
    let id0 := gcBoxFindTrIdx (fun | .BuiltinOrAuto pt pn ps [] _ _ => pt == 2 && pn == false && ps.length == 0 | _ => false)
    let id1 := gcBoxFindTrIdx (fun | .BuiltinOrAuto pt pn ps [] _ _ => pt == 1 && pn == false && ps.length == 1 | _ => false)
    let id2 := gcBoxFindTrIdx (fun | .TraitImpl p t [] [] [] => p == 6 && t == 5 | _ => false)
    let id3 := gcBoxFindTrIdx (fun | .BuiltinOrAuto pt pn ps [] _ _ => pt == 3 && pn == true && ps.length == 0 | _ => false)
    refine gcBox_dropCallee_of_eq (c0 := .Fun { funId := 33, typeArgs := [0, pt1], constArgs := [], traitRefs := [id0, id1, id2, id3, id3] }) (fun callee hfp => ?_) (by gc_box_krfl) (by gc_kernel_cbv) (by gc_box_krfl)
    unfold FnPtrLowers checkFnPtrLowers at hfp; cases callee with
    | Fun fr =>
      rcases fr with ⟨fid', tA, cA, trA⟩; simp only [Bool.and_eq_true, beq_iff_eq] at hfp; rcases hfp with ⟨⟨⟨rfl, hta⟩, hca⟩, htra⟩
      cases cA with | cons _ _ => change false = true at hca; cases hca | nil =>
        rw [gcBox_tyList2_eq (b0 := 0) (b1 := pt1) (fun _ => gcBox_tyLowers_u64_eq) (fun _ => gcBox_tyLowers_adt0_eq (by gc_box_krfl)) hta,
          gcBox_trList5_eq (b0 := id0) (b1 := id1) (b2 := id2) (b3 := id3) (b4 := id3) (fun _ => gcBox_traitRefLowers_builtin_eq (by gc_box_krfl)) (fun _ => gcBox_traitRefLowers_builtin_eq (by gc_box_krfl)) (fun _ => gcBox_traitRefLowers_impl0_eq (by gc_box_krfl)) (fun _ => gcBox_traitRefLowers_builtin_eq (by gc_box_krfl)) (fun _ => gcBox_traitRefLowers_builtin_eq (by gc_box_krfl)) htra]
    | _ => cases hfp

end BoxAddAstProof
end LLBC.Showcases.GenericsAndContainers
