/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Proofs.LLBC.Showcases.UnsafeCellAndArcImportedCache

/-!
# Showcase #4 (`UnsafeCellAndArcImported`): Concrete `arcMonoProg` Stdlib Shim Instantiations

Companion module to `UnsafeCellAndArcImportedArc.lean` and `UnsafeCellAndArcImportedOps.lean`
instantiating the reusable `Std*WP` `live_fn_spec` / `lfn_spec` combinators (`StdCoreAtomicWP`,
`StdBoxAllocWP`, `StdBoxWP`, `StdCoreShimsWP`, `StdAllocLayoutWP`, `StdAllocLayoutCoreWP`,
`StdAllocPtrWP`, `StdAllocPtrExtWP`) on `arcMonoProg`:
- `atomicNewMfn_live_fn_spec` / `atomicNewMfn_lfn_spec` (`AtomicUsize::new`)
- `boxNewInnerMfn_live_fn_spec` / `boxNewInnerMfn_lfn_spec` (`Box::<ArcInner<u64>>::new`)
- `boxIntoRawInnerMfn_live_fn_spec` / `boxIntoRawInnerMfn_lfn_spec` (`Box::<ArcInner<u64>>::into_raw`)
- `fetchAddMfn_live_fn_spec` / `fetchAddMfn_lfn_spec` (`AtomicUsize::fetch_add(1, Ordering::Relaxed)`)
- `fetchSubMfn_live_fn_spec` / `fetchSubMfn_lfn_spec` (`AtomicUsize::fetch_sub(1, Ordering::Release)`)
- `fenceMfn_live_fn_spec` / `fenceMfn_lfn_spec` (`atomic::fence(Ordering::Acquire)`)
- `boxFromRawInnerMfn_live_fn_spec` / `boxFromRawInnerMfn_lfn_spec` (`Box::<ArcInner<u64>>::from_raw`)
- `boxDropGlueInnerMfn_live_fn_spec` / `boxDropGlueInnerMfn_lfn_spec` (`Box<ArcInner<u64>>::DropGlue`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases.UnsafeCellAndArcImported

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt LLBC.Lib LLBC.Showcases

/-! ## Section 1: Concrete `arcMonoProg` Instantiations of `Std*WP` Callees -/

noncomputable section ArcStdlibInstantiations

local macro "sc" : tactic => `(tactic| shim_cbv)
local macro "dc" : tactic => `(tactic| first | decide +kernel | decide)

arc_norm_mfn atomicNewMfnFast atomicNewMfn_fast_eq := atomicNewMfn
arc_norm_mfn boxNewInnerMfnFast boxNewInnerMfn_fast_eq := boxNewInnerMfn
arc_norm_mfn boxNewUninitMfnFast boxNewUninitMfn_fast_eq := boxNewUninitMfn
arc_norm_mfn boxIntoRawInnerMfnFast boxIntoRawInnerMfn_fast_eq := boxIntoRawInnerMfn
arc_norm_mfn fetchAddMfnFast fetchAddMfn_fast_eq := fetchAddMfn
arc_norm_mfn fetchSubMfnFast fetchSubMfn_fast_eq := fetchSubMfn
arc_norm_mfn fenceMfnFast fenceMfn_fast_eq := fenceMfn
arc_norm_mfn boxFromRawInnerMfnFast boxFromRawInnerMfn_fast_eq := boxFromRawInnerMfn
arc_norm_mfn boxDropGlueInnerMfnFast boxDropGlueInnerMfn_fast_eq := boxDropGlueInnerMfn

def arcBoxInnerPointee : PointeeInfo := pointeeOf arcBoxInnerU64Ty
def arcAtomicUsizePointee : PointeeInfo := pointeeOf arcRefShrAtomicUsizeTy

theorem arcBoxInnerU64_eq : arcBoxInnerU64Ty = stdBoxTy arcBoxInnerPointee := rfl
theorem arcBoxInnerPointee_layout : arcBoxInnerPointee.layout = .Sized arcSz16 arcAl8 := rfl
theorem arcBoxInnerPointee_inhabited : arcBoxInnerPointee.inhabited = true := rfl

theorem arcRefShrAtomicUsize_eq :
    arcRefShrAtomicUsizeTy = .Ptr (.Ref .Immutable arcAtomicUsizePointee) := rfl
theorem arcAtomicUsizePointee_layout :
    arcAtomicUsizePointee.layout = .Sized arcSz8 arcAl8 := rfl
theorem arcAtomicUsizePointee_inhabited :
    arcAtomicUsizePointee.inhabited = true := rfl

theorem arc_usize_abiCompat : checkAbiCompatibility arcUsizeTy arcUsizeTy = .ret true := by
  rw [checkAbiCompatibility.eq_def]; cbv
theorem arc_innerU64_abiCompat : checkAbiCompatibility arcInnerU64Ty arcInnerU64Ty = .ret true := by
  rw [checkAbiCompatibility.eq_def]; cbv
theorem arc_boxInnerU64_abiCompat : checkAbiCompatibility arcBoxInnerU64Ty arcBoxInnerU64Ty = .ret true := by
  rw [checkAbiCompatibility.eq_def]; cbv
theorem arc_refShrAtomicUsize_abiCompat :
    checkAbiCompatibility arcRefShrAtomicUsizeTy arcRefShrAtomicUsizeTy = .ret true := by
  rw [checkAbiCompatibility.eq_def]; cbv
theorem arc_rawPtr_abiCompat : checkAbiCompatibility arcRawPtrTy arcRawPtrTy = .ret true := by
  rw [checkAbiCompatibility.eq_def]; cbv
theorem arc_unit_abiCompat : checkAbiCompatibility arcUnitTy arcUnitTy = .ret true := by
  rw [checkAbiCompatibility.eq_def]; cbv
theorem arc_atomicUsize_abiCompat :
    checkAbiCompatibility arcAtomicUsizeTy arcAtomicUsizeTy = .ret true := by
  rw [checkAbiCompatibility.eq_def]; cbv

theorem arc_atomicUsize_val_valid {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (n : Int) (hrep : arcUsizeInt.canRepresent n = true) :
    ⊢@{IProp GF} val_valid X86_64 env (arcAtomicUsizeVal n) arcAtomicUsizeTy := by
  let ucAlignTy : MiniRust.Ty := match arcAtomicUsizeTy with | .Tuple [(_, t)] _ none => t | _ => arcUsizeTy
  let align8Ty : MiniRust.Ty := match ucAlignTy with | .Tuple [(_, t)] _ none => t | _ => arcUsizeTy
  let hdAt : TupleHeadLayout := match arcAtomicUsizeTy with | .Tuple _ h none => h | _ => ⟨arcSz8, arcAl8, none⟩
  let hdUc : TupleHeadLayout := match ucAlignTy with | .Tuple _ h none => h | _ => ⟨arcSz8, arcAl8, none⟩
  let hdAl : TupleHeadLayout := match align8Ty with | .Tuple _ h none => h | _ => ⟨arcSz8, arcAl8, none⟩
  have he1 : arcAtomicUsizeTy = .Tuple [(Size.ZERO, ucAlignTy)] hdAt none := rfl
  have he2 : ucAlignTy = .Tuple [(Size.ZERO, align8Ty)] hdUc none := rfl
  have he3 : align8Ty = .Tuple [(Size.ZERO, arcUsizeTy)] hdAl none := rfl
  rw [he1]; apply val_valid_tuple1
  rw [he2]; apply val_valid_tuple1
  rw [he3]; apply val_valid_tuple1
  unfold val_valid arcUsizeTy; ipureintro; exact hrep

def arcOrderingVariants : SpecMap Int Variant :=
  match arcOrderingTy with
  | .Enum vs _ _ _ _ => vs
  | _ => SpecMap.empty

def arcOrderingDiscrTy : IntType :=
  match arcOrderingTy with
  | .Enum _ dt _ _ _ => dt
  | _ => stdI64IntTy

def arcOrderingDisc : Discriminator :=
  match arcOrderingTy with
  | .Enum _ _ d _ _ => d
  | _ => .Known 0

def arcOrderingSz : Size :=
  match arcOrderingTy with
  | .Enum _ _ _ sz _ => sz
  | _ => arcSz1

def arcOrderingAl : Align :=
  match arcOrderingTy with
  | .Enum _ _ _ _ al => al
  | _ => arcAl1

theorem arcOrderingTy_eq :
    arcOrderingTy = .Enum arcOrderingVariants arcOrderingDiscrTy arcOrderingDisc arcOrderingSz arcOrderingAl :=
  rfl

/-! ### 1A. `AtomicUsize::new` (`atomicNewMfn`, `FD[17]`) -/

private def atomicNew1Bytes : List (AbstractByte (BasicProvenance Unit)) :=
  match arcUsizeTy.encode X86_64 (.Int 1) with
  | .ret bs => bs
  | _ => []

noncomputable def atomicNewSpec {GF : BundledGFunctors} (n : Int) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = [(.Int n, arcUsizeTy)]⌝)
  Post := fun _ rv => iprop(⌜rv = arcAtomicUsizeVal n⌝)

theorem atomicNewMfn_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF) :
    ⊢@{IProp GF} live_fn_spec env TermPost atomicNewMfn
        (fun args => iprop(⌜args = [(.Int 1, arcUsizeTy)]⌝))
        (fun rv => iprop(⌜rv = arcAtomicUsizeVal 1⌝)) := by
  rw [atomicNewMfn_fast_eq]
  let f := atomicNewMfnFast; let ret := f.ret
  let a0 := f.args[0]?.getD dfltLoc; let b0 := f.start
  let bb0 := bbAt f b0; let tmp := (slLocs bb0.statements)[0]?.getD dfltLoc
  let retagRet := hasValidateLocal bb0.statements ret
  have hwf := (function_wf_of_initOk arcMonoProg_initOk (by shim_cbv : arcMonoProg.functions.get atomicNewName = some f)).1
  have hval_out : ⊢@{IProp GF} val_valid X86_64 env (arcAtomicUsizeVal 1) arcAtomicUsizeTy :=
    arc_atomicUsize_val_valid env 1 (by dc)
  exact live_fn_spec_atomicUsize_new arc_widePtrWf env TermPost f ret a0 tmp b0
    arcUsizeTy arcAtomicUsizeTy arcSz8 arcAl8 arcAl8 1 (arcAtomicUsizeVal 1) atomicNew1Bytes retagRet
    (hpc ▸ hwf) (by shim_cbv) rfl rfl (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv)
    (by dc) arc_atomicUsize_layout arc_u64_noSafePtrs arc_atomicUsize_noSafePtrs
    (by cbv) (by cbv) hval_out (by shim_cbv)

theorem atomicNewMfn_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF) :
    ⊢@{IProp GF} lfn_spec pc TermPost atomicNewMfn (atomicNewSpec (GF := GF) 1) := by
  iapply (lfn_spec_of_live_fn_spec pc TermPost atomicNewMfn (atomicNewSpec 1)
    (fun args => iprop(⌜args = [(.Int 1, arcUsizeTy)]⌝))
    (fun rv => iprop(⌜rv = arcAtomicUsizeVal 1⌝)))
  exact atomicNewMfn_live_fn_spec pc.env hpc TermPost

/-! ### 1B. `Box::<ArcInner<u64>>::new` (`boxNewInnerMfn`, `FD[18]`) -/

arc_def_shim_fn layoutSizeName layoutSizeMfn :=
  callCallee (bbAt boxNewUninitMfnFast boxNewUninitMfnFast.start)

arc_def_shim_fn globalAllocName globalAllocMfn :=
  let b22 := callNextBb (bbAt boxNewUninitMfnFast boxNewUninitMfnFast.start)
  let b1 := gotoBb (bbAt boxNewUninitMfnFast b22); let b3 := gotoBb (bbAt boxNewUninitMfnFast b1)
  let b5 := ((switchInfo (bbAt boxNewUninitMfnFast b3)).1.get 0).getD dfltBb
  let b23 := callNextBb (bbAt boxNewUninitMfnFast b5)
  callCallee (bbAt boxNewUninitMfnFast b23)

arc_def_shim_fn nnAsMutPtrSliceName nnAsMutPtrSliceMfn :=
  let b22 := callNextBb (bbAt boxNewUninitMfnFast boxNewUninitMfnFast.start)
  let b1 := gotoBb (bbAt boxNewUninitMfnFast b22); let b3 := gotoBb (bbAt boxNewUninitMfnFast b1)
  let b5 := ((switchInfo (bbAt boxNewUninitMfnFast b3)).1.get 0).getD dfltBb
  let b23 := callNextBb (bbAt boxNewUninitMfnFast b5); let b24 := callNextBb (bbAt boxNewUninitMfnFast b23)
  let b7 := gotoBb (bbAt boxNewUninitMfnFast b24)
  let b12 := ((switchInfo (bbAt boxNewUninitMfnFast b7)).1.get 0).getD dfltBb
  let b16 := gotoBb (bbAt boxNewUninitMfnFast b12)
  callCallee (bbAt boxNewUninitMfnFast b16)

arc_def_shim_fn allocImplName allocImplMfn := callCallee (bbAt globalAllocMfn globalAllocMfn.start)

arc_def_shim_fn allocImplRtName allocImplRtMfn := callCallee (bbAt allocImplMfn allocImplMfn.start)

arc_def_shim_fn nnAsNnPtrSliceName nnAsNnPtrSliceMfn := callCallee (bbAt nnAsMutPtrSliceMfn nnAsMutPtrSliceMfn.start)

arc_def_shim_fn nnAsPtrU8Name nnAsPtrU8Mfn :=
  let b4 := callNextBb (bbAt nnAsMutPtrSliceMfn nnAsMutPtrSliceMfn.start)
  let b1 := gotoBb (bbAt nnAsMutPtrSliceMfn b4)
  callCallee (bbAt nnAsMutPtrSliceMfn b1)

arc_def_shim_fn nnCastSliceToU8Name nnCastSliceToU8Mfn := callCallee (bbAt nnAsNnPtrSliceMfn nnAsNnPtrSliceMfn.start)

arc_def_shim_fn nnAsPtrSliceName nnAsPtrSliceMfn := callCallee (bbAt nnCastSliceToU8Mfn nnCastSliceToU8Mfn.start)

private theorem arc_layoutSize_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (p_ptr : Pointer (BasicProvenance Unit)) (dq : DFrac) (sz al : Int) :
    let p : MrPlace := { ptr := p_ptr, aligned := true };
    ⊢@{IProp GF} live_fn_spec env TermPost layoutSizeMfn
        (fun args => iprop(⌜args = [(.Ptr p_ptr, stdLayoutRefTy)] ∧ p_ptr.metadata = none ∧
            0 < p_ptr.thin_pointer.addr ∧ (⟨3⟩ : Align).isAligned p_ptr.thin_pointer.addr = true ∧
            SpecInt.inBounds (p_ptr.thin_pointer.addr + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
            IsValidStdAlign al⌝ ∗
          live_place_pts X86_64 env p dq (stdLayoutVal sz al) stdLayoutTy ∗ live_place_inbounds X86_64 p ⟨16⟩))
        (fun rv => iprop(⌜rv = .Int sz⌝ ∗
          live_place_pts X86_64 env p dq (stdLayoutVal sz al) stdLayoutTy ∗ live_place_inbounds X86_64 p ⟨16⟩)) := by
  have hwf := (function_wf_of_initOk arcMonoProg_initOk (by shim_cbv : arcMonoProg.functions.get layoutSizeName = some layoutSizeMfn)).1
  exact std_live_fn_spec_layoutSize arc_widePtrWf rfl env TermPost layoutSizeMfn layoutSizeMfn.start
    p_ptr dq sz al rfl (by shim_cbv) (by shim_cbv) (hpc ▸ hwf) (hpc ▸ arc_stdLayoutTy_wf) (by shim_cbv) (by shim_cbv) (by shim_cbv)

private theorem arc_layoutAlign_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF) (fn : Function)
    (hget : ∃ nm, arcMonoProg.functions.get nm = some fn)
    (hargs : fn.args = [ln 1]) (hret : fn.ret = ln 0)
    (hf0 : fn.locals.get (ln 0) = some stdAlignTy) (hf1 : fn.locals.get (ln 1) = some stdLayoutRefTy)
    (hbb0 : fn.blocks.get fn.start = some ⟨
      [.Validate (.Local (ln 1)) true,
       .Assign (.Local (ln 0)) (.Load (.Field (.Deref (.Load (.Local (ln 1))) stdLayoutTy) 1))],
      .Return, .Regular⟩)
    (p_ptr : Pointer (BasicProvenance Unit)) (dq : DFrac) (sz al : Int) :
    let p : MrPlace := { ptr := p_ptr, aligned := true };
    ⊢@{IProp GF} live_fn_spec env TermPost fn
        (fun args => iprop(⌜args = [(.Ptr p_ptr, stdLayoutRefTy)] ∧ p_ptr.metadata = none ∧
            0 < p_ptr.thin_pointer.addr ∧ (⟨3⟩ : Align).isAligned p_ptr.thin_pointer.addr = true ∧
            SpecInt.inBounds (p_ptr.thin_pointer.addr + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
            IsValidStdAlign al⌝ ∗
          live_place_pts X86_64 env p dq (stdLayoutVal sz al) stdLayoutTy ∗ live_place_inbounds X86_64 p ⟨16⟩))
        (fun rv => iprop(⌜rv = stdAlignVal al⌝ ∗
          live_place_pts X86_64 env p dq (stdLayoutVal sz al) stdLayoutTy ∗ live_place_inbounds X86_64 p ⟨16⟩)) := by
  rcases hget with ⟨nm, hnm⟩
  have hwf := (function_wf_of_initOk arcMonoProg_initOk hnm).1
  exact std_live_fn_spec_layoutAlignment arc_widePtrWf rfl env TermPost fn fn.start
    p_ptr dq sz al rfl hargs hret (hpc ▸ hwf) (hpc ▸ arc_stdLayoutTy_wf) hf0 hf1 hbb0

private theorem arc_layoutSize_thin_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF) (p : MrThinPtr) (dq : DFrac) :
    let pl : MrPlace := { ptr := p.widen none, aligned := true };
    ⊢@{IProp GF} live_fn_spec env TermPost layoutSizeMfn
      (fun args => iprop(⌜args = [(.Ptr (p.widen none), stdLayoutRefTy)] ∧
          0 < p.addr ∧ (⟨3⟩ : Align).isAligned p.addr = true ∧
          SpecInt.inBounds (p.addr + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
          IsValidStdAlign 8⌝ ∗
        live_place_pts X86_64 env pl dq (stdLayoutVal arcSz16.bytes 8) stdLayoutTy ∗ live_place_inbounds X86_64 pl ⟨16⟩))
      (fun rv => iprop(⌜rv = .Int arcSz16.bytes⌝ ∗
        live_place_pts X86_64 env pl dq (stdLayoutVal arcSz16.bytes 8) stdLayoutTy ∗ live_place_inbounds X86_64 pl ⟨16⟩)) :=
  BI.entails_trans (arc_layoutSize_live_fn_spec env hpc TermPost (p.widen none) dq arcSz16.bytes 8)
    (arcBox_live_fn_spec_wand env TermPost layoutSizeMfn _ _ _ _
      (fun _ => by iintro ⟨⟨%ha, %h1, %h2, %h3, %h4⟩, H⟩; isplitr [H]; { ipureintro; exact ⟨ha, rfl, h1, h2, h3, h4⟩ }; iexact H)
      (fun _ => .rfl))

private theorem arc_layoutAlign_thin_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF) (fn : Function)
    (hget : ∃ nm, arcMonoProg.functions.get nm = some fn)
    (hargs : fn.args = [ln 1]) (hret : fn.ret = ln 0)
    (hf0 : fn.locals.get (ln 0) = some stdAlignTy) (hf1 : fn.locals.get (ln 1) = some stdLayoutRefTy)
    (hbb0 : fn.blocks.get fn.start = some ⟨
      [.Validate (.Local (ln 1)) true,
       .Assign (.Local (ln 0)) (.Load (.Field (.Deref (.Load (.Local (ln 1))) stdLayoutTy) 1))],
      .Return, .Regular⟩)
    (p : MrThinPtr) (dq : DFrac) :
    let pl : MrPlace := { ptr := p.widen none, aligned := true };
    ⊢@{IProp GF} live_fn_spec env TermPost fn
      (fun args => iprop(⌜args = [(.Ptr (p.widen none), stdLayoutRefTy)] ∧
          0 < p.addr ∧ (⟨3⟩ : Align).isAligned p.addr = true ∧
          SpecInt.inBounds (p.addr + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
          IsValidStdAlign 8⌝ ∗
        live_place_pts X86_64 env pl dq (stdLayoutVal arcSz16.bytes 8) stdLayoutTy ∗ live_place_inbounds X86_64 pl ⟨16⟩))
      (fun rv => iprop(⌜rv = stdAlignVal 8⌝ ∗
        live_place_pts X86_64 env pl dq (stdLayoutVal arcSz16.bytes 8) stdLayoutTy ∗ live_place_inbounds X86_64 pl ⟨16⟩)) :=
  BI.entails_trans (arc_layoutAlign_live_fn_spec env hpc TermPost fn hget hargs hret hf0 hf1 hbb0 (p.widen none) dq arcSz16.bytes 8)
    (arcBox_live_fn_spec_wand env TermPost fn _ _ _ _
      (fun _ => by iintro ⟨⟨%ha, %h1, %h2, %h3, %h4⟩, H⟩; isplitr [H]; { ipureintro; exact ⟨ha, rfl, h1, h2, h3, h4⟩ }; iexact H)
      (fun _ => .rfl))

-- Transitive callees and normalized CFG blocks of `allocImplRtMfn`
arc_norm_bb air_b0 := allocImplRtMfn.start
arc_norm_bb air_wSize := callNextBb (bbAt allocImplRtMfn air_b0)
arc_norm_bb air_bLoopEnter := gotoBb (bbAt allocImplRtMfn air_wSize)
arc_norm_bb air_bLoopHead := gotoBb (bbAt allocImplRtMfn air_bLoopEnter)
arc_norm_bb air_bNz := ((switchInfo (bbAt allocImplRtMfn air_bLoopHead)).1.get 16).getD (switchInfo (bbAt allocImplRtMfn air_bLoopHead)).2
arc_norm_bb allocImplRt_bAlloc := ((switchInfo (bbAt allocImplRtMfn air_bNz)).1.get 0).getD (switchInfo (bbAt allocImplRtMfn air_bNz)).2
arc_def_shim_fn allocAllocName allocAllocMfn := callCallee (bbAt allocImplRtMfn allocImplRt_bAlloc)
arc_norm_bb air_wAlloc := callNextBb (bbAt allocImplRtMfn allocImplRt_bAlloc)
arc_norm_bb air_bAfterAlloc := gotoBb (bbAt allocImplRtMfn air_wAlloc)
arc_norm_bb allocImplRt_bJoinZeroed := gotoBb (bbAt allocImplRtMfn air_bAfterAlloc)
arc_def_shim_fn nnNewName nnNewMfn := callCallee (bbAt allocImplRtMfn allocImplRt_bJoinZeroed)
arc_norm_bb air_wNnNew := callNextBb (bbAt allocImplRtMfn allocImplRt_bJoinZeroed)
arc_norm_bb allocImplRt_bAfterNnNew := gotoBb (bbAt allocImplRtMfn air_wNnNew)
arc_def_shim_fn optOkOrName optOkOrMfn := callCallee (bbAt allocImplRtMfn allocImplRt_bAfterNnNew)
arc_norm_bb air_wOkOr := callNextBb (bbAt allocImplRtMfn allocImplRt_bAfterNnNew)
arc_norm_bb allocImplRt_bAfterOkOr := gotoBb (bbAt allocImplRtMfn air_wOkOr)
arc_def_shim_fn resBranchName resBranchMfn := callCallee (bbAt allocImplRtMfn allocImplRt_bAfterOkOr)
arc_norm_bb air_wBranch := callNextBb (bbAt allocImplRtMfn allocImplRt_bAfterOkOr)
arc_norm_bb air_bAfterBranch := gotoBb (bbAt allocImplRtMfn air_wBranch)
arc_norm_bb air_bCont := ((switchInfo (bbAt allocImplRtMfn air_bAfterBranch)).1.get 0).getD (switchInfo (bbAt allocImplRtMfn air_bAfterBranch)).2
arc_norm_bb allocImplRt_bJoinCf := gotoBb (bbAt allocImplRtMfn air_bCont)
arc_def_shim_fn nnCastSliceName nnCastSliceMfn := callCallee (bbAt allocImplRtMfn allocImplRt_bJoinCf)
arc_norm_bb air_wCast := callNextBb (bbAt allocImplRtMfn allocImplRt_bJoinCf)
arc_norm_bb air_bAfterCast := gotoBb (bbAt allocImplRtMfn air_wCast)
arc_norm_bb air_bLoopBodyEnd := gotoBb (bbAt allocImplRtMfn air_bAfterCast)
arc_norm_bb air_bAfterLoop := gotoBb (bbAt allocImplRtMfn air_bLoopBodyEnd)

-- Leaf callees of `allocAllocMfn`, `nnNewMfn`, and `nnCastSliceMfn`
arc_def_shim_fn rustNoAllocShimName rustNoAllocShimMfn := callCallee (bbAt allocAllocMfn allocAllocMfn.start)

arc_def_shim_fn layoutAlignName layoutAlignMfn :=
  let f := allocAllocMfn; let b1 := gotoBb (bbAt f (callNextBb (bbAt f f.start)))
  let b2 := gotoBb (bbAt f (callNextBb (bbAt f b1)))
  callCallee (bbAt f b2)

arc_def_shim_fn rustAllocName rustAllocMfn :=
  let f := allocAllocMfn; let b1 := gotoBb (bbAt f (callNextBb (bbAt f f.start)))
  let b2 := gotoBb (bbAt f (callNextBb (bbAt f b1))); let b3 := gotoBb (bbAt f (callNextBb (bbAt f b2)))
  callCallee (bbAt f b3)

arc_def_shim_fn mutPtrIsNullName mutPtrIsNullMfn := callCallee (bbAt nnNewMfn nnNewMfn.start)

arc_def_shim_fn nnNewUnchkU8Name nnNewUnchkU8Mfn :=
  let f := nnNewMfn; let b10 := callNextBb (bbAt f f.start)
  let b1 := gotoBb (bbAt f b10); let b3 := gotoBb (bbAt f b1)
  let sw := switchInfo (bbAt f b3); let b5 := (sw.1.get 0).getD sw.2
  callCallee (bbAt f b5)

arc_def_shim_fn chkLangUbName chkLangUbMfn := callCallee (bbAt nnNewUnchkU8Mfn nnNewUnchkU8Mfn.start)

arc_def_shim_fn chkLangUbRtName chkLangUbRtMfn := callCallee (bbAt chkLangUbMfn chkLangUbMfn.start)

arc_def_shim_fn mutPtrCastConstName mutPtrCastConstMfn := callCallee (bbAt mutPtrIsNullMfn mutPtrIsNullMfn.start)

arc_def_shim_fn constPtrIsNullName constPtrIsNullMfn :=
  let f := mutPtrIsNullMfn; let b1 := gotoBb (bbAt f (callNextBb (bbAt f f.start)))
  callCallee (bbAt f b1)

arc_def_shim_fn constPtrIsNullRtName constPtrIsNullRtMfn := callCallee (bbAt constPtrIsNullMfn constPtrIsNullMfn.start)

arc_def_shim_fn constPtrAddrName constPtrAddrMfn := callCallee (bbAt constPtrIsNullRtMfn constPtrIsNullRtMfn.start)

arc_def_shim_fn constPtrCastName constPtrCastMfn := callCallee (bbAt constPtrAddrMfn constPtrAddrMfn.start)

arc_def_shim_fn nnSliceFromRawName nnSliceFromRawMfn := callCallee (bbAt nnCastSliceMfn nnCastSliceMfn.start)

arc_def_shim_fn nnSliceFromRaw_apName nnSliceFromRaw_apMfn := callCallee (bbAt nnSliceFromRawMfn nnSliceFromRawMfn.start)

arc_def_shim_fn mutPtrCastSliceName mutPtrCastSliceMfn :=
  let f := nnSliceFromRawMfn; let b1 := gotoBb (bbAt f (callNextBb (bbAt f f.start)))
  callCallee (bbAt f b1)

arc_def_shim_fn nnNewUnchkSliceName nnNewUnchkSliceMfn :=
  let f := nnSliceFromRawMfn; let b1 := gotoBb (bbAt f (callNextBb (bbAt f f.start)))
  let b2 := gotoBb (bbAt f (callNextBb (bbAt f b1)))
  callCallee (bbAt f b2)

arc_def_shim_fn sliceFromRawMutName sliceFromRawMutMfn := callCallee (bbAt mutPtrCastSliceMfn mutPtrCastSliceMfn.start)

arc_def_shim_fn fromRawPartsMutName fromRawPartsMutMfn := callCallee (bbAt sliceFromRawMutMfn sliceFromRawMutMfn.start)

private theorem arc_chkLangUb_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    ⊢@{IProp GF} live_fn_spec env TermPost chkLangUbMfn
        (fun args => iprop(⌜args = []⌝))
        (fun rv => iprop(⌜rv = .Bool false⌝)) := by
  let fRt := chkLangUbRtMfn; let b0_rt := fRt.start
  let b1_rt := gotoBb (bbAt fRt b0_rt); let t1_rt := (slLocs (bbAt fRt b1_rt).statements)[0]?.getD dfltLoc
  let sw_rt := switchInfo (bbAt fRt b1_rt); let b3_rt := (sw_rt.1.get 0).getD dfltBb
  let b2_rt := sw_rt.2; let b4_rt := gotoBb (bbAt fRt b2_rt)
  let b5_rt := gotoBb (bbAt fRt b4_rt)
  obtain ⟨pRt, hpRt, hfrRt, hwfRt, hvszRt⟩ :=
    arc_dom_resolve env hpc hdom chkLangUbRtName fRt (by shim_cbv)
  have hrt_spec : ⊢@{IProp GF} live_fn_spec env TermPost fRt
      (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)) :=
    live_fn_spec_checkLanguageUb_false arc_widePtrWf env TermPost fRt fRt.ret t1_rt
      b0_rt b1_rt b2_rt b3_rt b4_rt b5_rt hwfRt (by shim_cbv) rfl rfl (by dc)
      (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
  let f := chkLangUbMfn; let b0 := f.start
  let b3 := callNextBb (bbAt f b0); let ub0 := callUwBb (bbAt f b0)
  let b1 := gotoBb (bbAt f b3)
  have hwf := (function_wf_of_initOk arcMonoProg_initOk (by shim_cbv : arcMonoProg.functions.get chkLangUbName = some chkLangUbMfn)).1
  iapply (std_live_fn_spec_checkLanguageUb arc_widePtrWf env TermPost f fRt chkLangUbRtName
    b0 b1 b3 ub0 pRt (hpc ▸ hwf) rfl (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpRt hfrRt hwfRt hvszRt (by shim_cbv) (by shim_cbv) (by shim_cbv))
  exact hrt_spec

private theorem arc_nnNewUnchk_thin_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (nm : FnName) (f : Function) (hget : arcMonoProg.functions.get nm = some f)
    (hcallee : callCallee (bbAt f f.start) = chkLangUbName)
    (hargs : f.args = [ln 1]) (hret : f.ret = ln 0)
    (hf0 : f.locals.get (ln 0) = some stdNonNullThinTy)
    (hf1 : f.locals.get (ln 1) = some stdThinRawTy)
    (thin_ptr : MrThinPtr) :
    let b0 := f.start; let bb0 := bbAt f b0
    let t2 := (slLocs bb0.statements)[0]?.getD dfltLoc; let b8 := callNextBb bb0
    let ub0 := callUwBb bb0; let b1 := gotoBb (bbAt f b8)
    let sw := switchInfo (bbAt f b1); let b4 := (sw.1.get 0).getD dfltBb
    let b3 := sw.2; let b7 := gotoBb (bbAt f b4)
    let t6 := (slLocs (bbAt f b7).statements)[0]?.getD dfltLoc
    (compare (ln 2) t2 ≠ .gt ∧ compare (ln 2) t6 ≠ .gt ∧
     ln 0 ≠ t2 ∧ ln 1 ≠ t2 ∧ ln 0 ≠ t6 ∧ ln 1 ≠ t6 ∧
     f.locals.get t2 = some .Bool ∧ f.locals.get t6 = some stdThinRawTy ∧
     f.blocks.get b0 = some ⟨[.Validate (.Local (ln 1)) true, .StorageLive t2],
       .Call (.Constant (.FnPointer chkLangUbName) stdFnPtrTy) f.calling_convention [] (.Local t2) (some b8) ub0, .Regular⟩ ∧
     f.blocks.get b8 = some ⟨[.Validate (.Local t2) false], .Goto b1, .Regular⟩ ∧
     f.blocks.get b1 = some ⟨[], .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local t2))) ⟨[(0, b4)]⟩ b3, .Regular⟩ ∧
     f.blocks.get b4 = some ⟨[], .Goto b7, .Regular⟩ ∧
     f.blocks.get b7 = some ⟨[.StorageDead t2, .StorageLive t6, .Assign (.Local t6) (.Load (.Local (ln 1))),
       .Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute stdNonNullThinTy)) (.Load (.Local t6))), .StorageDead t6], .Return, .Regular⟩ ∧
     f.calling_convention = chkLangUbMfn.calling_convention) →
    ⊢@{IProp GF} live_fn_spec env TermPost f
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), stdThinRawTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) := by
  let _ := hcallee
  intro b0 bb0 t2 b8 ub0 b1 sw b4 b3 b7 t6 hp
  rcases hp with ⟨hg2, hg6, h02, h12, h06, h16, hft2, hft6, hbb0, hbb8, hbb1, hbb4, hbb7, hconv⟩
  obtain ⟨pChk, hpChk, hfrChk, hwfChk, hvszChk⟩ :=
    arc_dom_resolve env hpc hdom chkLangUbName chkLangUbMfn (by shim_cbv)
  have hwf := (function_wf_of_initOk arcMonoProg_initOk hget).1
  iapply (std_live_fn_spec_nonNullNewUnchecked arc_widePtrWf env TermPost f chkLangUbMfn chkLangUbName
    t2 t6 b0 b1 b3 b4 b7 b8 ub0 .None pChk thin_ptr none (Or.inl rfl) rfl
    (hpc ▸ hwf) rfl hargs hret hg2 hg6 h02 h12 h06 h16 hf0 hf1 hft2 hft6
    hbb0 hbb8 hbb1 hbb4 hbb7 hpChk hfrChk hwfChk hvszChk hconv (by shim_cbv) (by shim_cbv))
  exact arc_chkLangUb_live_fn_spec env hpc TermPost hdom

private theorem arc_nnAsMutPtrSlice_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (thin_ptr : MrThinPtr) (cnt : Int) (hcnt : (IntType.usizeTy X86_64).canRepresent cnt = true) :
    ⊢@{IProp GF} live_fn_spec env TermPost nnAsMutPtrSliceMfn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount cnt))), stdNonNullSliceTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) := by
  -- 1. `NonNull::<[u8]>::as_ptr` & `NonNull::<u8>::as_ptr`
  let fApSl := nnAsPtrSliceMfn; let tmp_apSl := (slLocs (bbAt fApSl fApSl.start).statements)[0]?.getD dfltLoc
  obtain ⟨pApSl, hpApSl, hfrApSl, hwfApSl, hvszApSl⟩ :=
    arc_dom_resolve env hpc hdom nnAsPtrSliceName fApSl (by shim_cbv)
  have hapSl_spec := std_live_fn_spec_nonNullAsPtr (GF := GF) arc_widePtrWf env TermPost fApSl
    tmp_apSl fApSl.start .ElementCount thin_ptr (some (.ElementCount cnt))
    (Or.inr rfl) ⟨cnt, rfl, hcnt⟩ hwfApSl rfl (by shim_cbv) (by shim_cbv)
    (by dc) (by dc) (by dc) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
  let fApU8 := nnAsPtrU8Mfn; let tmp_apU8 := (slLocs (bbAt fApU8 fApU8.start).statements)[0]?.getD dfltLoc
  obtain ⟨pApU8, hpApU8, hfrApU8, hwfApU8, hvszApU8⟩ :=
    arc_dom_resolve env hpc hdom nnAsPtrU8Name fApU8 (by shim_cbv)
  have hapU8_spec := std_live_fn_spec_nonNullAsPtr (GF := GF) arc_widePtrWf env TermPost fApU8
    tmp_apU8 fApU8.start .None thin_ptr none
    (Or.inl rfl) rfl hwfApU8 (by arc_fast_rfl) (by shim_cbv) (by shim_cbv)
    (by dc) (by dc) (by dc) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
  -- 2. `NonNull::<[u8]>::cast::<u8>`
  let fCast := nnCastSliceToU8Mfn; let b0_c := fCast.start
  let sl_c := slLocs (bbAt fCast b0_c).statements; let t2_c := sl_c[0]?.getD dfltLoc
  let t3_c := sl_c[1]?.getD dfltLoc; let t4_c := sl_c[2]?.getD dfltLoc
  let t5_c := sl_c[3]?.getD dfltLoc; let b3_c := callNextBb (bbAt fCast b0_c)
  let ub0_c := callUwBb (bbAt fCast b0_c); let b1_c := gotoBb (bbAt fCast b3_c)
  obtain ⟨pCast, hpCast, hfrCast, hwfCast, hvszCast⟩ :=
    arc_dom_resolve env hpc hdom nnCastSliceToU8Name fCast (by shim_cbv)
  ihave #Hcast := std_live_fn_spec_nonNullCast_sliceToThin arc_widePtrWf env TermPost fCast fApSl
    nnAsPtrSliceName t2_c t3_c t4_c t5_c b0_c b1_c b3_c ub0_c pApSl thin_ptr cnt
    hwfCast rfl (by shim_cbv) (by shim_cbv) (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpApSl hfrApSl hwfApSl hvszApSl (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) $$ []
  · exact hapSl_spec
  -- 3. `NonNull::<[u8]>::as_non_null_ptr`
  let fAsNn := nnAsNnPtrSliceMfn; let b0_n := fAsNn.start
  let t2_n := (slLocs (bbAt fAsNn b0_n).statements)[0]?.getD dfltLoc; let b3_n := callNextBb (bbAt fAsNn b0_n)
  let ub0_n := callUwBb (bbAt fAsNn b0_n); let b1_n := gotoBb (bbAt fAsNn b3_n)
  obtain ⟨pAsNn, hpAsNn, hfrAsNn, hwfAsNn, hvszAsNn⟩ :=
    arc_dom_resolve env hpc hdom nnAsNnPtrSliceName fAsNn (by shim_cbv)
  ihave #HasNn := std_live_fn_spec_nonNullAsNonNullPtr arc_widePtrWf env TermPost fAsNn fCast
    nnCastSliceToU8Name t2_n b0_n b1_n b3_n ub0_n pCast thin_ptr cnt
    hwfAsNn rfl (by shim_cbv) (by shim_cbv) (by dc) (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpCast hfrCast hwfCast hvszCast (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) $$ Hcast
  -- 4. `NonNull::<[u8]>::as_mut_ptr`
  let f := nnAsMutPtrSliceMfn; let b0 := f.start
  let sl := slLocs (bbAt f b0).statements; let t2 := sl[0]?.getD dfltLoc
  let t3 := sl[1]?.getD dfltLoc; let b4 := callNextBb (bbAt f b0)
  let ub0 := callUwBb (bbAt f b0); let b1 := gotoBb (bbAt f b4)
  let b5 := callNextBb (bbAt f b1); let ub1 := callUwBb (bbAt f b1)
  let b3 := gotoBb (bbAt f b5)
  have hwf := (function_wf_of_initOk arcMonoProg_initOk (by shim_cbv : arcMonoProg.functions.get nnAsMutPtrSliceName = some nnAsMutPtrSliceMfn)).1
  iapply (std_live_fn_spec_nonNullAsMutPtr_slice arc_widePtrWf env TermPost f fAsNn fApU8
    nnAsNnPtrSliceName nnAsPtrU8Name t2 t3 b0 b1 b3 b4 b5 ub0 ub1 pAsNn pApU8 thin_ptr cnt
    (hpc ▸ hwf) rfl (by shim_cbv) (by shim_cbv) (by dc) (by dc)
    (by dc) (by dc) (by dc) (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpAsNn hfrAsNn hwfAsNn hvszAsNn (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpApU8 hfrApU8 hwfApU8 hvszApU8 (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv))
  isplitr; { iexact HasNn }; iapply hapU8_spec

private theorem live_fn_spec_extract_nonNullSlice_cnt {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (hargs : func.args = [ln 1])
    (hf1 : func.locals.get (ln 1) = some stdNonNullSliceTy)
    (thin_ptr : MrThinPtr) (cnt : Int) (Post : MrValue → IProp GF)
    (hspec : (IntType.usizeTy X86_64).canRepresent cnt = true →
      ⊢@{IProp GF} live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount cnt))), stdNonNullSliceTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ thin_ptr.addr ≠ 0⌝))
        Post) :
    ⊢@{IProp GF} live_fn_spec env TermPost func
      (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount cnt))), stdNonNullSliceTy)] ∧
        SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ thin_ptr.addr ≠ 0⌝))
      Post := by
  unfold live_fn_spec live_fn_wp
  imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
  iintro %hp ⟨%ha_eq, %hinb, %hnz⟩ Hret Hargs Hdst Hcont
  subst ha_eq
  have hlen2 := hp.2.2.2.2.2.2.2.2.2.1
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen2
  irevert Hargs; rw [hargs, live_frame_args_pts]; simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Ha1, Hnil⟩
  iunfold live_frame_arg_pts at Ha1
  icases Ha1 with ⟨%id1, %sz1, %al1, %cty1, %hp1, Htok1, Hp1⟩
  have hcty1 : cty1 = stdNonNullSliceTy := by
    have hf1' := hp1.2.1; rw [hp.2.2.1, hf1] at hf1'; exact (Option.some.inj hf1').symm
  subst hcty1
  icases live_place_pts_extract_val_valid env _ _ _ stdNonNullSliceTy $$ Hp1 with ⟨Hp1, #Hv1⟩
  icases std_nonNullSlice_val_valid_unpack env _ $$ Hv1 with ⟨%tp', %c', %⟨heq_v, _⟩, #Hv_raw⟩
  have hc_eq : c' = cnt := by
    injection heq_v with hp_eq
    rcases Pointer.mk.inj hp_eq with ⟨_, hm_eq⟩
    injection hm_eq with hm_eq'; injection hm_eq' with hc; exact hc.symm
  subst c'
  ihave %hcnt :=
    (show val_valid X86_64 env (.Ptr (tp'.widen (some (.ElementCount cnt)))) (.Ptr (.Raw .ElementCount)) ⊢@{IProp GF}
      ⌜(IntType.usizeTy X86_64).canRepresent cnt = true⌝ from by
      unfold val_valid ptr_valid; iintro ⟨_, %hm, _⟩; ipureintro; exact hm) $$ Hv_raw
  have Hmain := hspec hcnt
  unfold live_fn_spec live_fn_wp at Hmain
  iapply Hmain $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %([p1]) %([(.Ptr (thin_ptr.widen (some (.ElementCount cnt))), stdNonNullSliceTy)]) %callee_ret_ty
    [] [] Hret [Htok1 Hp1 Hnil] Hdst Hcont
  · ipureintro; exact hp
  · ipureintro; exact ⟨rfl, hinb, hnz⟩
  · rw [hargs, live_frame_args_pts]; simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
    isplitl [Htok1 Hp1]
    · iunfold live_frame_arg_pts; iexists id1, sz1, al1, stdNonNullSliceTy
      isplitr; { ipureintro; exact hp1 }; iframe Htok1 Hp1
    · iexact Hnil

private theorem live_fn_spec_extract_arg2_nonNullThin_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (a0 a1 : LocalName) (hargs : func.args = [a0, a1])
    (hf0 : func.locals.get a0 = some stdNonNullThinTy)
    (hf1 : func.locals.get a1 = some u64Ty)
    (ptr : MrThinPtr) (len : Int) (Post : MrValue → IProp GF)
    (hspec : ⊢@{IProp GF} live_fn_spec env TermPost func
      (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdNonNullThinTy), (.Int len, u64Ty)] ∧
        SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
        (IntType.usizeTy X86_64).canRepresent len = true ∧ ptr.addr ≠ 0⌝))
      Post) :
    ⊢@{IProp GF} live_fn_spec env TermPost func
      (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdNonNullThinTy), (.Int len, u64Ty)]⌝))
      Post := by
  unfold live_fn_spec live_fn_wp at hspec ⊢
  imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
  iintro %hp %ha_eq Hret Hargs Hdst Hcont
  subst ha_eq
  have hlen2 := hp.2.2.2.2.2.2.2.2.2.1
  rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp at hlen2
  irevert Hargs; rw [hargs, live_frame_args_pts]; simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Ha0, Ha1, Hnil⟩
  iunfold live_frame_arg_pts at Ha0 Ha1
  icases Ha0 with ⟨%id0, %sz0, %al0, %cty0, %hp0, Htok0, Hp0⟩
  icases Ha1 with ⟨%id1, %sz1, %al1, %cty1, %hp1, Htok1, Hp1⟩
  have hcty0 : cty0 = stdNonNullThinTy := by
    have hf0' := hp0.2.1; rw [hp.2.2.1, hf0] at hf0'; exact (Option.some.inj hf0').symm
  have hcty1 : cty1 = u64Ty := by
    have hf1' := hp1.2.1; rw [hp.2.2.1, hf1] at hf1'; exact (Option.some.inj hf1').symm
  subst cty0 cty1
  icases live_place_pts_extract_val_valid env _ _ _ stdNonNullThinTy $$ Hp0 with ⟨Hp0, #Hv0⟩
  icases live_place_pts_extract_val_valid env _ _ _ u64Ty $$ Hp1 with ⟨Hp1, #Hv1⟩
  icases std_nonNullThin_val_valid_unpack env _ $$ Hv0 with ⟨%tp', %⟨heq_p, hnz'⟩, #Hv_raw⟩
  have htp_eq : tp' = ptr := by
    injection heq_p with hp_eq
    rcases Pointer.mk.inj hp_eq with ⟨ht, _⟩
    cases ptr; cases tp'; injection ht with ha hb; subst ha hb; rfl
  subst tp'
  ihave %hinb :=
    std_rawThin_inBounds env ptr $$ Hv_raw
  ihave %hrep :=
    (show val_valid X86_64 env (.Int len) u64Ty ⊢@{IProp GF}
      ⌜(IntType.usizeTy X86_64).canRepresent len = true⌝ from by
      unfold val_valid; iintro %h; ipureintro; exact h) $$ Hv1
  iapply hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %([p0, p1]) %([(.Ptr (ptr.widen none), stdNonNullThinTy), (.Int len, u64Ty)]) %callee_ret_ty
    [] [] Hret [Htok0 Hp0 Htok1 Hp1 Hnil] Hdst Hcont
  · ipureintro; exact hp
  · ipureintro; exact ⟨rfl, hinb, hrep, hnz'⟩
  · rw [hargs, live_frame_args_pts]; simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
    isplitl [Htok0 Hp0]
    · iunfold live_frame_arg_pts; iexists id0, sz0, al0, stdNonNullThinTy
      isplitr; { ipureintro; exact hp0 }; iframe Htok0 Hp0
    isplitl [Htok1 Hp1]
    · iunfold live_frame_arg_pts; iexists id1, sz1, al1, u64Ty
      isplitr; { ipureintro; exact hp1 }; iframe Htok1 Hp1
    · iexact Hnil

private theorem arc_allocAlloc_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    ⊢@{IProp GF} live_fn_spec env TermPost allocAllocMfn
      (fun args => iprop(⌜args = [(stdLayoutVal arcSz16.bytes 8, stdLayoutTy)]⌝))
      (fun rv => iprop(∃ (aid : AllocId) (ptr : MrThinPtr),
        ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ arcAl8.isAligned ptr.addr = true ∧
          SpecInt.inBounds (ptr.addr + arcSz16.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
          ptr.provenance = some (aid, ())⌝ ∗
        stackSlotTok X86_64 aid .Heap ptr.addr arcSz16 arcAl8 ∗
        live_place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) arcInnerU64Ty)) := by
  obtain ⟨pSh, hpSh, hfrSh, hwfSh, hvszSh⟩ :=
    arc_dom_resolve env hpc hdom rustNoAllocShimName rustNoAllocShimMfn (by shim_cbv)
  obtain ⟨pSz, hpSz, hfrSz, hwfSz, hvszSz⟩ :=
    arc_dom_resolve env hpc hdom layoutSizeName layoutSizeMfn (by shim_cbv)
  obtain ⟨pAl, hpAl, hfrAl, hwfAl, hvszAl⟩ :=
    arc_dom_resolve env hpc hdom layoutAlignName layoutAlignMfn (by shim_cbv)
  obtain ⟨pRa, hpRa, hfrRa, hwfRa, hvszRa⟩ :=
    arc_dom_resolve env hpc hdom rustAllocName rustAllocMfn (by shim_cbv)
  have hsh_spec := std_live_fn_spec_rustNoAllocShim (GF := GF) arc_widePtrWf env TermPost
    rustNoAllocShimMfn rustNoAllocShimMfn.start hwfSh rfl (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
  let b0_ra := rustAllocMfn.start; let u_ra := (slLocs (bbAt rustAllocMfn b0_ra).statements)[0]?.getD dfltLoc
  let b1_ra := callNextBb (bbAt rustAllocMfn b0_ra); let b2_ra := callNextBb (bbAt rustAllocMfn b1_ra)
  have hra_spec := std_live_fn_spec_rustAlloc (GF := GF) arc_widePtrWf env TermPost
    rustAllocMfn u_ra b0_ra b1_ra b2_ra arcInnerU64Ty arcSz16 arcAl8 8
    arc_innerU64_layout (by dc) (by dc) (by dc) rfl (by dc)
    isValidStdAlign_eight (by dc) (by dc)
    hwfRa rfl (by shim_cbv) (by shim_cbv) (by dc) (by dc) (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
  let f := allocAllocMfn; let b0 := f.start
  let t2 := (slLocs (bbAt f b0).statements)[0]?.getD dfltLoc; let w1 := callNextBb (bbAt f b0)
  let uw1 := callUwBb (bbAt f b0); let b1 := gotoBb (bbAt f w1)
  let sl1 := slLocs (bbAt f b1).statements; let t3 := sl1[0]?.getD dfltLoc
  let t4 := sl1[1]?.getD dfltLoc; let val4 := hasValidateLocal (bbAt f b1).statements t4
  let w2 := callNextBb (bbAt f b1); let uw2 := callUwBb (bbAt f b1)
  let b2 := gotoBb (bbAt f w2); let sl2 := slLocs (bbAt f b2).statements
  let t5 := sl2[0]?.getD dfltLoc; let t6 := sl2[1]?.getD dfltLoc
  let val6 := hasValidateLocal (bbAt f b2).statements t6; let w3 := callNextBb (bbAt f b2)
  let uw3 := callUwBb (bbAt f b2); let b3 := gotoBb (bbAt f w3)
  let w4 := callNextBb (bbAt f b3); let uw4 := callUwBb (bbAt f b3)
  let b4 := gotoBb (bbAt f w4)
  have hwf := (function_wf_of_initOk arcMonoProg_initOk (by shim_cbv : arcMonoProg.functions.get allocAllocName = some allocAllocMfn)).1
  change ⊢@{IProp GF} live_fn_spec env TermPost f
    (fun args => iprop(⌜args = [(stdLayoutVal arcSz16.bytes 8, stdLayoutTy)]⌝))
    (fun rv => iprop(∃ (aid : AllocId) (ptr : MrThinPtr),
      ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ arcAl8.isAligned ptr.addr = true ∧
        SpecInt.inBounds (ptr.addr + arcSz16.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
        SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
        ptr.provenance = some (aid, ())⌝ ∗
      stackSlotTok X86_64 aid .Heap ptr.addr arcSz16 arcAl8 ∗
      live_place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) arcInnerU64Ty))
  iapply (std_live_fn_spec_allocAlloc arc_widePtrWf rfl env TermPost f
    rustNoAllocShimMfn layoutSizeMfn layoutAlignMfn rustAllocMfn
    rustNoAllocShimName layoutSizeName layoutAlignName rustAllocName
    pSh pSz pAl pRa t2 t3 t4 t5 t6 b0 w1 b1 w2 b2 w3 b3 w4 b4
    (bbAt f w1).statements (bbAt f w2).statements (bbAt f w3).statements (bbAt f w4).statements
    uw1 uw2 uw3 uw4 val4 val6 arcInnerU64Ty arcSz16 arcAl8 8 isValidStdAlign_eight
    (hpc ▸ hwf) rfl (by shim_cbv) (by shim_cbv)
    (by dc) (by dc) (by dc) (by dc) (by dc)
    (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpSh hfrSh hwfSh hvszSh (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpSz hfrSz hwfSz hvszSz (by shim_cbv) (by shim_cbv) ⟨ln 1, by shim_cbv, by shim_cbv⟩
    hpAl hfrAl hwfAl hvszAl (by shim_cbv) (by shim_cbv) ⟨ln 1, by shim_cbv, by shim_cbv⟩
    hpRa hfrRa hwfRa hvszRa (by shim_cbv) (by shim_cbv) ⟨ln 1, ln 2, by shim_cbv, by shim_cbv, by shim_cbv⟩)
  isplitr; · iapply hsh_spec
  isplitr
  · iintro %p %dq; iapply (arc_layoutSize_thin_live_fn_spec env hpc TermPost p dq)
  isplitr
  · iintro %p %dq
    iapply (arc_layoutAlign_thin_live_fn_spec env hpc TermPost layoutAlignMfn
      ⟨layoutAlignName, by shim_cbv⟩ (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) p dq)
  · iapply hra_spec

private theorem arc_nnNew_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (thin_ptr : MrThinPtr) :
    ⊢@{IProp GF} live_fn_spec env TermPost nnNewMfn
      (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), stdThinRawTy)] ∧
        SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ thin_ptr.addr ≠ 0⌝))
      (fun rv => iprop(⌜rv = .Variant 1 (.Tuple [.Ptr (thin_ptr.widen none)])⌝)) := by
  -- 1. `const_ptr::cast` -> `const_ptr::addr` -> `const_ptr::is_null::runtime` -> `const_ptr::is_null` -> `mut_ptr::is_null`
  let fCpc := constPtrCastMfn; let sl_cpc := slLocs (bbAt fCpc fCpc.start).statements
  let t1_cpc := sl_cpc[0]?.getD dfltLoc; let t2_cpc := sl_cpc[1]?.getD dfltLoc
  let src_cpc := ptrTyOf (arcFnLocTy fCpc (ln 1)); let dst_cpc := ptrTyOf (arcFnLocTy fCpc (ln 0))
  obtain ⟨pCpc, hpCpc, hfrCpc, hwfCpc, hvszCpc⟩ :=
    arc_dom_resolve env hpc hdom constPtrCastName fCpc (by shim_cbv)
  have hcpc_spec := std_live_fn_spec_rawPtrCast (GF := GF) arc_widePtrWf env TermPost fCpc
    t1_cpc t2_cpc fCpc.start (.Raw .None) dst_cpc thin_ptr
    rfl (by shim_cbv) rfl (by shim_cbv)
    (by have hd : dst_cpc = .Raw .None := by { shim_cbv }; rw [hd]; intro _ h; cases h)
    (by dc) hwfCpc rfl (by shim_cbv) (by shim_cbv)
    (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
  let fAddr := constPtrAddrMfn; let sl_ad := slLocs (bbAt fAddr fAddr.start).statements
  let t1_ad := sl_ad[0]?.getD dfltLoc; let t2_ad := sl_ad[1]?.getD dfltLoc
  let b3_ad := callNextBb (bbAt fAddr fAddr.start); let ub0_ad := callUwBb (bbAt fAddr fAddr.start)
  let b1_ad := gotoBb (bbAt fAddr b3_ad)
  obtain ⟨pAd, hpAd, hfrAd, hwfAd, hvszAd⟩ :=
    arc_dom_resolve env hpc hdom constPtrAddrName fAddr (by shim_cbv)
  ihave #Haddr := (show _ ⊢@{IProp GF} live_fn_spec env TermPost fAddr
      (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), stdThinRawTy)] ∧
        SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize X86_64) = true⌝))
      (fun rv => iprop(⌜rv = .Int thin_ptr.addr⌝)) from
    std_live_fn_spec_constPtrAddr arc_widePtrWf rfl env TermPost fAddr fCpc
      constPtrCastName t1_ad t2_ad fAddr.start b1_ad b3_ad ub0_ad (.Raw .None) (.Raw .None) pCpc
      (thin_ptr.widen none) (Or.inl rfl) rfl ⟨arcSz8, rfl⟩
      hwfAd rfl (by shim_cbv) (by shim_cbv) (by dc) (by dc)
      (by dc) (by dc) (by dc) (by dc) (by dc)
      (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
      hpCpc hfrCpc hwfCpc hvszCpc (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)) $$ []
  · istop; exact hcpc_spec
  let fInRt := constPtrIsNullRtMfn; let sl_irt := slLocs (bbAt fInRt fInRt.start).statements
  let t1_irt := sl_irt[0]?.getD dfltLoc; let t2_irt := sl_irt[1]?.getD dfltLoc
  let b3_irt := callNextBb (bbAt fInRt fInRt.start); let ub0_irt := callUwBb (bbAt fInRt fInRt.start)
  let b1_irt := gotoBb (bbAt fInRt b3_irt)
  obtain ⟨pInRt, hpInRt, hfrInRt, hwfInRt, hvszInRt⟩ :=
    arc_dom_resolve env hpc hdom constPtrIsNullRtName fInRt (by shim_cbv)
  ihave #HinRt := std_live_fn_spec_constPtrIsNullRuntime arc_widePtrWf env TermPost fInRt fAddr
    constPtrAddrName t1_irt t2_irt fInRt.start b1_irt b3_irt ub0_irt pAd thin_ptr
    hwfInRt rfl (by shim_cbv) (by shim_cbv) (by dc) (by dc)
    (by dc) (by dc) (by dc) (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpAd hfrAd hwfAd hvszAd (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) $$ Haddr
  let fCIn := constPtrIsNullMfn; let sl_cin := slLocs (bbAt fCIn fCIn.start).statements
  let t2_cin := sl_cin[0]?.getD dfltLoc; let t3_cin := sl_cin[1]?.getD dfltLoc
  let t4_cin := sl_cin[2]?.getD dfltLoc; let t5_cin := sl_cin[3]?.getD dfltLoc
  let b3_cin := callNextBb (bbAt fCIn fCIn.start); let ub0_cin := callUwBb (bbAt fCIn fCIn.start)
  let b1_cin := gotoBb (bbAt fCIn b3_cin)
  obtain ⟨pCIn, hpCIn, hfrCIn, hwfCIn, hvszCIn⟩ :=
    arc_dom_resolve env hpc hdom constPtrIsNullName fCIn (by shim_cbv)
  ihave #Hcin := std_live_fn_spec_constPtrIsNull arc_widePtrWf rfl rfl env TermPost fCIn fInRt
    constPtrIsNullRtName t2_cin t3_cin t4_cin t5_cin fCIn.start b1_cin b3_cin ub0_cin
    (.Raw .None) pInRt thin_ptr rfl rfl hwfCIn rfl (by shim_cbv) (by shim_cbv) (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpInRt hfrInRt hwfInRt hvszInRt (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) $$ HinRt
  let fMcc := mutPtrCastConstMfn; let sl_mcc := slLocs (bbAt fMcc fMcc.start).statements
  let t1_mcc := sl_mcc[0]?.getD dfltLoc; let t2_mcc := sl_mcc[1]?.getD dfltLoc
  let t3_mcc := sl_mcc[2]?.getD dfltLoc
  obtain ⟨pMcc, hpMcc, hfrMcc, hwfMcc, hvszMcc⟩ :=
    arc_dom_resolve env hpc hdom mutPtrCastConstName fMcc (by shim_cbv)
  have hmcc_spec := std_live_fn_spec_mutPtrCastConst (GF := GF) arc_widePtrWf env TermPost fMcc
    t1_mcc t2_mcc t3_mcc fMcc.start (.Raw .None) (.Raw .None) thin_ptr
    rfl rfl rfl rfl (by intro _ h; cases h)
    (by dc) hwfMcc rfl (by shim_cbv) (by shim_cbv)
    (by dc) (by dc) (by dc) (by dc) (by dc)
    (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
  let fMin := mutPtrIsNullMfn; let sl_min := slLocs (bbAt fMin fMin.start).statements
  let t2_min := sl_min[0]?.getD dfltLoc; let t3_min := sl_min[1]?.getD dfltLoc
  let b5_min := callNextBb (bbAt fMin fMin.start); let ub0_min := callUwBb (bbAt fMin fMin.start)
  let b1_min := gotoBb (bbAt fMin b5_min); let b6_min := callNextBb (bbAt fMin b1_min)
  let ub1_min := callUwBb (bbAt fMin b1_min); let b3_min := gotoBb (bbAt fMin b6_min)
  obtain ⟨pMin, hpMin, hfrMin, hwfMin, hvszMin⟩ :=
    arc_dom_resolve env hpc hdom mutPtrIsNullName fMin (by shim_cbv)
  ihave #Hmin := std_live_fn_spec_mutPtrIsNull arc_widePtrWf env TermPost fMin fMcc fCIn
    mutPtrCastConstName constPtrIsNullName t2_min t3_min fMin.start b1_min b3_min b5_min b6_min
    ub0_min ub1_min (.Raw .None) (.Raw .None) (.Raw .None) (.Raw .None) pMcc pCIn thin_ptr
    rfl rfl rfl rfl hwfMin rfl (by shim_cbv) (by shim_cbv)
    (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpMcc hfrMcc hwfMcc hvszMcc (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpCIn hfrCIn hwfCIn hvszCIn (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) $$ [Hcin]
  · isplitr; { iapply hmcc_spec }; iexact Hcin
  -- 2. `NonNull::<u8>::new_unchecked`
  obtain ⟨pNu, hpNu, hfrNu, hwfNu, hvszNu⟩ :=
    arc_dom_resolve env hpc hdom nnNewUnchkU8Name nnNewUnchkU8Mfn (by shim_cbv)
  have hnu_spec := arc_nnNewUnchk_thin_live_fn_spec (GF := GF) env hpc TermPost hdom
    nnNewUnchkU8Name nnNewUnchkU8Mfn (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) thin_ptr
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
     by shim_cbv, by shim_cbv, by shim_cbv, by shim_cbv, by shim_cbv, by shim_cbv, by shim_cbv, by shim_cbv⟩
  -- 3. `NonNull::new` (note `Hmin` gives `decide (thin_ptr.addr = 0)`, rewritten under `thin_ptr.addr ≠ 0` to `false`!)
  let f := nnNewMfn; let b0 := f.start
  let sl0 := slLocs (bbAt f b0).statements; let t1 := sl0[0]?.getD dfltLoc
  let t2 := sl0[1]?.getD dfltLoc; let b10 := callNextBb (bbAt f b0)
  let ub0 := callUwBb (bbAt f b0); let b1 := gotoBb (bbAt f b10)
  let b3 := gotoBb (bbAt f b1); let sw := switchInfo (bbAt f b3)
  let b5 := (sw.1.get 0).getD sw.2; let sl5 := slLocs (bbAt f b5).statements
  let t3 := sl5[0]?.getD dfltLoc; let t4 := sl5[1]?.getD dfltLoc
  let b11 := callNextBb (bbAt f b5); let ub2 := callUwBb (bbAt f b5)
  let b7 := gotoBb (bbAt f b11); let b9 := gotoBb (bbAt f b7)
  let tup_ty : MiniRust.Ty :=
    match (bbAt f b7).statements[1]? with
    | some (MiniRust.Statement.Assign _ (.Variant _ (.Tuple _ tt) _)) => tt
    | _ => MiniRust.unitTy
  have hwf := (function_wf_of_initOk arcMonoProg_initOk (by shim_cbv : arcMonoProg.functions.get nnNewName = some nnNewMfn)).1
  by_cases hnz : thin_ptr.addr = 0
  · subst_vars
    unfold live_fn_spec live_fn_wp; imodintro
    iintro %_ %_ %_ %_ %_ %_ %_ %_ %_ %_ %_ %_ %_ %_ %⟨_, _, hne⟩
    exfalso; exact hne hnz
  · have hdec_f : decide (thin_ptr.addr = 0) = false := decide_eq_false hnz
    iapply (std_live_fn_spec_nonNullNew arc_widePtrWf env TermPost f fMin nnNewUnchkU8Mfn
      mutPtrIsNullName nnNewUnchkU8Name t1 t2 t3 t4 b0 b1 b3 b5 b7 b9 b10 b11 ub0 ub2
      sw.1 sw.2 (.Raw .None) (.Raw .None) tup_ty pMin pNu thin_ptr
      rfl rfl (by shim_cbv) (by shim_cbv) (by shim_cbv) (hpc ▸ hwf) rfl (by shim_cbv) (by shim_cbv)
      (by dc) (by dc) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
      (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
      hpMin hfrMin hwfMin hvszMin (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
      hpNu hfrNu hwfNu hvszNu (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv))
    rw [← hdec_f]
    isplitr; { iexact Hmin }; iapply hnu_spec

private theorem arc_nnCastSlice_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (ptr : MrThinPtr) (len : Int) :
    ⊢@{IProp GF} live_fn_spec env TermPost nnCastSliceMfn
      (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdNonNullThinTy), (.Int len, u64Ty)]⌝))
      (fun rv => iprop(⌜rv = .Ptr (ptr.widen (some (.ElementCount len)))⌝)) := by
  -- 1. `from_raw_parts_mut` -> `slice_from_raw_parts_mut` -> `mut_ptr::cast_slice`
  let fFrp := fromRawPartsMutMfn; let sl_frp := slLocs (bbAt fFrp fFrp.start).statements
  let t3_frp := sl_frp[0]?.getD dfltLoc; let t4_frp := sl_frp[1]?.getD dfltLoc
  obtain ⟨pFrp, hpFrp, hfrFrp, hwfFrp, hvszFrp⟩ :=
    arc_dom_resolve env hpc hdom fromRawPartsMutName fFrp (by shim_cbv)
  have hfrp_spec := live_fn_spec_from_raw_parts_mut (GF := GF) arc_widePtrWf env TermPost fFrp
    (ln 0) (ln 1) (ln 2) t3_frp t4_frp fFrp.start (.Raw .None) ptr len rfl rfl
    hwfFrp (by shim_cbv) (by shim_cbv) rfl
    (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
  let fSfr := sliceFromRawMutMfn; let sl_sfr := slLocs (bbAt fSfr fSfr.start).statements
  let t3_sfr := sl_sfr[0]?.getD dfltLoc; let t4_sfr := sl_sfr[1]?.getD dfltLoc
  let b3_sfr := callNextBb (bbAt fSfr fSfr.start); let b2_sfr := (callUwBb (bbAt fSfr fSfr.start)).getD dfltBb
  let b1_sfr := gotoBb (bbAt fSfr b3_sfr)
  obtain ⟨pSfr, hpSfr, hfrSfr, hwfSfr, hvszSfr⟩ :=
    arc_dom_resolve env hpc hdom sliceFromRawMutName fSfr (by shim_cbv)
  have hsfr_spec := BI.entails_trans hfrp_spec
    (live_fn_spec_slice_from_raw_parts_mut arc_widePtrWf env TermPost fSfr fFrp
      fromRawPartsMutName (ln 0) (ln 1) (ln 2) t3_sfr t4_sfr (ln 1) (ln 2)
      fSfr.start b1_sfr b2_sfr b3_sfr (.Raw .None) ptr len (bbAt fSfr b3_sfr).statements rfl rfl
      hwfSfr (by shim_cbv) (by shim_cbv) rfl
      (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
      (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
      pFrp hpFrp hfrFrp hwfFrp hvszFrp (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv))
  let fMcs := mutPtrCastSliceMfn; let sl_mcs := slLocs (bbAt fMcs fMcs.start).statements
  let t3_mcs := sl_mcs[0]?.getD dfltLoc; let t4_mcs := sl_mcs[1]?.getD dfltLoc
  let b3_mcs := callNextBb (bbAt fMcs fMcs.start); let b2_mcs := (callUwBb (bbAt fMcs fMcs.start)).getD dfltBb
  let b1_mcs := gotoBb (bbAt fMcs b3_mcs)
  obtain ⟨pMcs, hpMcs, hfrMcs, hwfMcs, hvszMcs⟩ :=
    arc_dom_resolve env hpc hdom mutPtrCastSliceName fMcs (by shim_cbv)
  have hmcs_spec := BI.entails_trans hsfr_spec
    (live_fn_spec_slice_from_raw_parts_mut arc_widePtrWf env TermPost fMcs fSfr
      sliceFromRawMutName (ln 0) (ln 1) (ln 2) t3_mcs t4_mcs (ln 1) (ln 2)
      fMcs.start b1_mcs b2_mcs b3_mcs (.Raw .None) ptr len (bbAt fMcs b3_mcs).statements rfl rfl
      hwfMcs (by shim_cbv) (by shim_cbv) rfl
      (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
      (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
      pSfr hpSfr hfrSfr hwfSfr hvszSfr (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv))
  -- 2. `NonNull::<u8>::as_ptr` (via `live_fn_spec_nonNull_as_ptr`) & `NonNull::<[u8]>::new_unchecked`
  let fAp := nnSliceFromRaw_apMfn; let tmp_ap := (slLocs (bbAt fAp fAp.start).statements)[0]?.getD dfltLoc
  obtain ⟨pAp, hpAp, hfrAp, hwfAp, hvszAp⟩ :=
    arc_dom_resolve env hpc hdom nnSliceFromRaw_apName fAp (by shim_cbv)
  have hap_spec := live_fn_spec_nonNull_as_ptr (GF := GF) arc_widePtrWf env TermPost fAp
    (ln 0) (ln 1) tmp_ap fAp.start .None ptr none (Or.inl rfl)
    hwfAp (by shim_cbv) (by shim_cbv) rfl (by dc) (by dc) (by dc) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
  have hap_spec' : ⊢@{IProp GF} live_fn_spec env TermPost fAp
      (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), nonNullTy .None)] ∧
        SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true⌝))
      (fun rv => iprop(⌜rv = .Ptr (ptr.widen none)⌝)) := by
    iapply (arcBox_live_fn_spec_wand env TermPost fAp
      (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), nonNullTy .None)] ∧
        ptrMetaValid X86_64 .None none ∧ SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true⌝))
      _ _ _ (fun _ => by iintro %⟨h1, h2⟩; ipureintro; exact ⟨h1, by simp [ptrMetaValid], h2⟩) (fun _ => .rfl))
    iapply hap_spec
  let fNuSl := nnNewUnchkSliceMfn; let b0_nu := fNuSl.start
  let t2_nu := (slLocs (bbAt fNuSl b0_nu).statements)[0]?.getD dfltLoc
  let b8_nu := callNextBb (bbAt fNuSl b0_nu); let ub0_nu := callUwBb (bbAt fNuSl b0_nu)
  let b1_nu := gotoBb (bbAt fNuSl b8_nu); let sw_nu := switchInfo (bbAt fNuSl b1_nu)
  let b4_nu := (sw_nu.1.get 0).getD dfltBb; let b3_nu := sw_nu.2
  let b7_nu := gotoBb (bbAt fNuSl b4_nu); let t6_nu := (slLocs (bbAt fNuSl b7_nu).statements)[0]?.getD dfltLoc
  obtain ⟨pNuSl, hpNuSl, hfrNuSl, hwfNuSl, hvszNuSl⟩ :=
    arc_dom_resolve env hpc hdom nnNewUnchkSliceName fNuSl (by shim_cbv)
  obtain ⟨pChk, hpChk, hfrChk, hwfChk, hvszChk⟩ :=
    arc_dom_resolve env hpc hdom chkLangUbName chkLangUbMfn (by shim_cbv)
  have hnuSl_spec : ⊢@{IProp GF} live_fn_spec env TermPost fNuSl
      (fun args => iprop(⌜args = [(.Ptr (ptr.widen (some (.ElementCount len))), .Ptr (.Raw .ElementCount))] ∧
        (IntType.usizeTy X86_64).canRepresent len = true ∧
        SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ ptr.addr ≠ 0⌝))
      (fun rv => iprop(⌜rv = .Ptr (ptr.widen (some (.ElementCount len)))⌝)) := by
    by_cases hrep : (IntType.usizeTy X86_64).canRepresent len = true
    · exact BI.entails_trans
        (BI.entails_trans (arc_chkLangUb_live_fn_spec env hpc TermPost hdom)
          (std_live_fn_spec_nonNullNewUnchecked arc_widePtrWf env TermPost fNuSl
            chkLangUbMfn chkLangUbName t2_nu t6_nu b0_nu b1_nu b3_nu b4_nu b7_nu b8_nu ub0_nu
            .ElementCount pChk ptr (some (.ElementCount len)) (Or.inr rfl) ⟨len, rfl, hrep⟩
            hwfNuSl rfl (by shim_cbv) (by shim_cbv) (by dc) (by dc)
            (by dc) (by dc) (by dc) (by dc)
            (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
            hpChk hfrChk hwfChk hvszChk (by shim_cbv) (by shim_cbv) (by shim_cbv)))
        (arcBox_live_fn_spec_wand env TermPost fNuSl _ _ _ _
          (fun _ => by iintro %⟨h1, _, h2, h3⟩; ipureintro; exact ⟨h1, h2, h3⟩) (fun _ => .rfl))
    · unfold live_fn_spec live_fn_wp; imodintro
      iintro %_ %_ %_ %_ %_ %_ %_ %_ %_ %_ %_ %_ %_ %_ %⟨_, hr, _⟩
      exfalso; exact hrep hr
  -- 3. `NonNull::slice_from_raw_parts` -> `NonNull::cast_slice`
  let fSf := nnSliceFromRawMfn; let b0_sf := fSf.start
  let sl0_sf := slLocs (bbAt fSf b0_sf).statements; let t3_sf := sl0_sf[0]?.getD dfltLoc
  let t4_sf := sl0_sf[1]?.getD dfltLoc; let t5_sf := sl0_sf[2]?.getD dfltLoc
  let ba1_sf := callNextBb (bbAt fSf b0_sf); let bu1_sf := (callUwBb (bbAt fSf b0_sf)).getD dfltBb
  let b1_sf := gotoBb (bbAt fSf ba1_sf); let t6_sf := (slLocs (bbAt fSf b1_sf).statements)[0]?.getD dfltLoc
  let ba2_sf := callNextBb (bbAt fSf b1_sf); let bu2_sf := (callUwBb (bbAt fSf b1_sf)).getD dfltBb
  let b2_sf := gotoBb (bbAt fSf ba2_sf); let ba3_sf := callNextBb (bbAt fSf b2_sf)
  let bu3_sf := (callUwBb (bbAt fSf b2_sf)).getD dfltBb; let b3_sf := gotoBb (bbAt fSf ba3_sf)
  obtain ⟨pSf, hpSf, hfrSf, hwfSf, hvszSf⟩ :=
    arc_dom_resolve env hpc hdom nnSliceFromRawName fSf (by shim_cbv)
  have hsf_full : ⊢@{IProp GF} live_fn_spec env TermPost fSf
      (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdNonNullThinTy), (.Int len, u64Ty)] ∧
        SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
        (IntType.usizeTy X86_64).canRepresent len = true ∧ ptr.addr ≠ 0⌝))
      (fun rv => iprop(⌜rv = .Ptr (ptr.widen (some (.ElementCount len)))⌝)) := by
    refine BI.entails_trans ?_
      (live_fn_spec_nonNull_slice_from_raw_parts arc_widePtrWf env TermPost fSf
        fAp fMcs fNuSl nnSliceFromRaw_apName mutPtrCastSliceName nnNewUnchkSliceName
        (ln 0) (ln 1) (ln 2) t3_sf t4_sf t5_sf t6_sf (ln 1) (ln 1) (ln 2) (ln 1)
        b0_sf b1_sf b2_sf b3_sf ba1_sf ba2_sf ba3_sf bu1_sf bu2_sf bu3_sf
        (bbAt fSf ba1_sf).statements (bbAt fSf ba2_sf).statements (bbAt fSf ba3_sf).statements
        ptr len hwfSf (by shim_cbv) (by shim_cbv) rfl
        (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
        (by dc) (by dc) (by dc) (by dc) (by dc)
        (by dc) (by dc) (by dc) (by dc) (by dc)
        (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
        (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
        pAp pMcs pNuSl hpAp hfrAp hwfAp hvszAp (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
        hpMcs hfrMcs hwfMcs hvszMcs (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
        hpNuSl hfrNuSl hwfNuSl hvszNuSl (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv))
    iintro _
    isplitr; · iapply hap_spec'
    isplitr; · (iapply hmcs_spec; itrivial)
    iapply hnuSl_spec
  have hsf_clean := live_fn_spec_extract_arg2_nonNullThin_u64 env TermPost fSf (ln 1) (ln 2)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) ptr len _ hsf_full
  let f := nnCastSliceMfn; let b0 := f.start
  let sl := slLocs (bbAt f b0).statements; let t3 := sl[0]?.getD dfltLoc
  let t4 := sl[1]?.getD dfltLoc; let w1 := callNextBb (bbAt f b0)
  let uw1 := callUwBb (bbAt f b0); let b1 := gotoBb (bbAt f w1)
  have hwf := (function_wf_of_initOk arcMonoProg_initOk (by shim_cbv : arcMonoProg.functions.get nnCastSliceName = some nnCastSliceMfn)).1
  iapply (std_live_fn_spec_nonNullCastSlice arc_widePtrWf env TermPost f fSf nnSliceFromRawName pSf
    t3 t4 b0 w1 b1 (bbAt f w1).statements uw1 ptr len
    (hpc ▸ hwf) rfl (by shim_cbv) (by shim_cbv) (by dc) (by dc)
    (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpSf hfrSf hwfSf hvszSf (by shim_cbv) (by shim_cbv) ⟨ln 1, ln 2, by shim_cbv, by shim_cbv, by shim_cbv⟩)
  iapply hsf_clean

private theorem arc_globalAllocate_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (p_g : Pointer (BasicProvenance Unit)) (dq_g : DFrac) :
    let okPost : MrValue → IProp GF := fun rv => iprop(∃ (aid : AllocId) (ptr : MrThinPtr),
      ⌜rv = .Variant 0 (.Tuple [.Ptr (ptr.widen (some (.ElementCount arcSz16.bytes)))]) ∧
        ptr.addr > 0 ∧ arcAl8.isAligned ptr.addr = true ∧
        SpecInt.inBounds (ptr.addr + arcSz16.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
        SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
        ptr.provenance = some (aid, ())⌝ ∗
      stackSlotTok X86_64 aid .Heap ptr.addr arcSz16 arcAl8 ∗
      live_place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) arcInnerU64Ty);
    ⊢@{IProp GF} live_fn_spec env TermPost globalAllocMfn
        (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (stdLayoutVal arcSz16.bytes 8, stdLayoutTy)] ∧
            p_g.metadata = none⌝ ∗
          live_place_pts X86_64 env { ptr := p_g, aligned := true } dq_g (.Tuple []) MiniRust.unitTy ∗
          live_place_inbounds X86_64 { ptr := p_g, aligned := true } ⟨0⟩))
        (fun rv => iprop(okPost rv ∗
          live_place_pts X86_64 env { ptr := p_g, aligned := true } dq_g (.Tuple []) MiniRust.unitTy ∗
          live_place_inbounds X86_64 { ptr := p_g, aligned := true } ⟨0⟩)) := by
  intro okPost
  -- 1. `Option::ok_or` and `Result::branch`
  obtain ⟨pOk, hpOk, hfrOk, hwfOk, hvszOk⟩ :=
    arc_dom_resolve env hpc hdom optOkOrName optOkOrMfn (by shim_cbv)
  obtain ⟨pBr, hpBr, hfrBr, hwfBr, hvszBr⟩ :=
    arc_dom_resolve env hpc hdom resBranchName resBranchMfn (by shim_cbv)
  have hok_spec : ∀ ptr : MrThinPtr,
      ⊢@{IProp GF} live_fn_spec env TermPost optOkOrMfn
        (fun args => iprop(⌜args = [(.Variant 1 (.Tuple [.Ptr (ptr.widen none)]), stdOptionNonNullTy), (.Tuple [], MiniRust.unitTy)] ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Variant 0 (.Tuple [.Ptr (ptr.widen none)])⌝)) := by
    intro ptr
    let f := optOkOrMfn; let b0 := f.start
    let sl0 := slLocs (bbAt f b0).statements; let t3 := sl0[0]?.getD dfltLoc
    let t7 := sl0[1]?.getD dfltLoc
    let dst_it : IntType := match arcFnLocTy f t3 with | .Int it => it | _ => stdI64IntTy
    let sw0 := switchInfo (bbAt f b0); let b3 := (sw0.1.get (dst_it.bringInBounds 1)).getD sw0.2
    let sl3 := slLocs (bbAt f b3).statements; let t4 := sl3[0]?.getD dfltLoc
    let t5 := sl3[1]?.getD dfltLoc
    let tup_ty : MiniRust.Ty :=
      match (bbAt f b3).statements[6]? with
      | some (MiniRust.Statement.Assign _ (.Variant _ (.Tuple _ tt) _)) => tt
      | _ => MiniRust.unitTy
    let b4 := gotoBb (bbAt f b3); let b5 := gotoBb (bbAt f b4)
    let sw5 := switchInfo (bbAt f b5); let b6 := (sw5.1.get 1).getD sw5.2
    let b8 := gotoBb (bbAt f b6); let b10 := gotoBb (bbAt f b8)
    let b9 := gotoBb (bbAt f b10)
    let dsz : Size := match (Ty.Int dst_it).layout? X86_64 with | some (.Sized s _) => s | _ => arcSz8
    let dal : Align := match (Ty.Int dst_it).layout? X86_64 with | some (.Sized _ a) => a | _ => arcAl8
    exact std_live_fn_spec_optionOkOr_some arc_widePtrWf rfl rfl env TermPost f
      t3 t4 t5 t7 b0 b3 b4 b5 b6 b8 b9 b10 dst_it dsz dal sw0.1 sw0.2 sw5.1 sw5.2 tup_ty ptr
      (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) hwfOk rfl (by shim_cbv) (by shim_cbv) (by dc) (by dc)
      (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
      (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
  have hbr_spec : ∀ ptr : MrThinPtr,
      ⊢@{IProp GF} live_fn_spec env TermPost resBranchMfn
        (fun args => iprop(⌜args = [(.Variant 0 (.Tuple [.Ptr (ptr.widen none)]), stdResultNonNullUnitTy)] ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Variant 0 (.Tuple [.Ptr (ptr.widen none)])⌝)) := by
    intro ptr
    let f := resBranchMfn; let b0 := f.start
    let b1 := gotoBb (bbAt f b0); let t2 := (slLocs (bbAt f b1).statements)[0]?.getD dfltLoc
    let dst_it : IntType := match arcFnLocTy f t2 with | .Int it => it | _ => stdI64IntTy
    let sw1 := switchInfo (bbAt f b1); let b3 := (sw1.1.get (dst_it.bringInBounds 0)).getD sw1.2
    let b5 := gotoBb (bbAt f b3); let sl5 := slLocs (bbAt f b5).statements
    let t3 := sl5[0]?.getD dfltLoc; let t4 := sl5[1]?.getD dfltLoc
    let tup_ty : MiniRust.Ty :=
      match (bbAt f b5).statements[6]? with
      | some (MiniRust.Statement.Assign _ (.Variant _ (.Tuple _ tt) _)) => tt
      | _ => MiniRust.unitTy
    let b6 := gotoBb (bbAt f b5)
    let dsz : Size := match (Ty.Int dst_it).layout? X86_64 with | some (.Sized s _) => s | _ => arcSz8
    let dal : Align := match (Ty.Int dst_it).layout? X86_64 with | some (.Sized _ a) => a | _ => arcAl8
    exact std_live_fn_spec_resultBranch_ok arc_widePtrWf rfl rfl env TermPost f
      t2 t3 t4 b0 b1 b3 b5 b6 dst_it dsz dal sw1.1 sw1.2 tup_ty ptr
      (by shim_cbv) (by shim_cbv) (by shim_cbv) hwfBr rfl (by shim_cbv) (by shim_cbv) (by dc) (by dc)
      (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
      (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
  -- 2. `Global::alloc_impl_runtime`
  obtain ⟨pSz, hpSz, hfrSz, hwfSz, hvszSz⟩ :=
    arc_dom_resolve env hpc hdom layoutSizeName layoutSizeMfn (by shim_cbv)
  obtain ⟨pAlc, hpAlc, hfrAlc, hwfAlc, hvszAlc⟩ :=
    arc_dom_resolve env hpc hdom allocAllocName allocAllocMfn (by shim_cbv)
  obtain ⟨pNn, hpNn, hfrNn, hwfNn, hvszNn⟩ :=
    arc_dom_resolve env hpc hdom nnNewName nnNewMfn (by shim_cbv)
  obtain ⟨pCs, hpCs, hfrCs, hwfCs, hvszCs⟩ :=
    arc_dom_resolve env hpc hdom nnCastSliceName nnCastSliceMfn (by shim_cbv)
  obtain ⟨pRt, hpRt, hfrRt, hwfRt, hvszRt⟩ :=
    arc_dom_resolve env hpc hdom allocImplRtName allocImplRtMfn (by shim_cbv)
  let fRt := allocImplRtMfn; let sl0_rt := slLocs (bbAt fRt air_b0).statements
  let t19_rt := sl0_rt[0]?.getD dfltLoc; let t3_rt := sl0_rt[1]?.getD dfltLoc; let t4_rt := sl0_rt[2]?.getD dfltLoc
  let dst_rt : IntType := match arcFnLocTy fRt t19_rt with | .Int it => it | _ => stdI64IntTy
  let dsz_rt : Size := match (Ty.Int dst_rt).layout? X86_64 with | some (.Sized s _) => s | _ => arcSz8
  let dal_rt : Align := match (Ty.Int dst_rt).layout? X86_64 with | some (.Sized _ a) => a | _ => arcAl8
  let uwSize_rt := callUwBb (bbAt fRt air_b0)
  let swSz_rt := switchInfo (bbAt fRt air_bLoopHead)
  let slNz_rt := slLocs (bbAt fRt air_bNz).statements
  let t8_rt := slNz_rt[0]?.getD dfltLoc; let t9_rt := slNz_rt[1]?.getD dfltLoc; let t10_rt := slNz_rt[2]?.getD dfltLoc
  let swZ_rt := switchInfo (bbAt fRt air_bNz)
  let t12_rt := (slLocs (bbAt fRt allocImplRt_bAlloc).statements)[0]?.getD dfltLoc
  let uwAlloc_rt := callUwBb (bbAt fRt allocImplRt_bAlloc)
  let slJz_rt := slLocs (bbAt fRt allocImplRt_bJoinZeroed).statements
  let t13_rt := slJz_rt[0]?.getD dfltLoc; let t14_rt := slJz_rt[1]?.getD dfltLoc; let t15_rt := slJz_rt[2]?.getD dfltLoc
  let t16_rt := slJz_rt[3]?.getD dfltLoc; let t17_rt := slJz_rt[4]?.getD dfltLoc
  let uwNnNew_rt := callUwBb (bbAt fRt allocImplRt_bJoinZeroed)
  let t18_rt := (slLocs (bbAt fRt allocImplRt_bAfterNnNew).statements)[0]?.getD dfltLoc
  let uwOkOr_rt := callUwBb (bbAt fRt allocImplRt_bAfterNnNew)
  let uwBranch_rt := callUwBb (bbAt fRt allocImplRt_bAfterOkOr)
  let swCf_rt := switchInfo (bbAt fRt air_bAfterBranch)
  let slJcf_rt := slLocs (bbAt fRt allocImplRt_bJoinCf).statements
  let t22_rt := slJcf_rt[0]?.getD dfltLoc; let t23_rt := slJcf_rt[1]?.getD dfltLoc
  let t24_rt := slJcf_rt[2]?.getD dfltLoc; let t25_rt := slJcf_rt[3]?.getD dfltLoc
  let uwCast_rt := callUwBb (bbAt fRt allocImplRt_bJoinCf)
  let tup_res_rt : MiniRust.Ty :=
    match (bbAt fRt air_bAfterCast).statements[2]? with
    | some (MiniRust.Statement.Assign _ (.Variant _ (.Tuple _ tt) _)) => tt
    | _ => MiniRust.unitTy
  ihave #Hrt := std_live_fn_spec_allocImplRuntime arc_widePtrWf rfl rfl env TermPost fRt
    layoutSizeMfn allocAllocMfn nnNewMfn optOkOrMfn resBranchMfn nnCastSliceMfn
    layoutSizeName allocAllocName nnNewName optOkOrName resBranchName nnCastSliceName
    pSz pAlc pNn pOk pBr pCs
    t3_rt t4_rt t8_rt t9_rt t10_rt t12_rt t13_rt t14_rt t15_rt t16_rt t17_rt t18_rt t19_rt t22_rt t23_rt t24_rt t25_rt
    air_b0 air_wSize air_bLoopEnter air_bLoopHead air_bNz allocImplRt_bAlloc air_wAlloc air_bAfterAlloc allocImplRt_bJoinZeroed
    air_wNnNew allocImplRt_bAfterNnNew air_wOkOr allocImplRt_bAfterOkOr air_wBranch air_bAfterBranch air_bCont allocImplRt_bJoinCf
    air_wCast air_bAfterCast air_bLoopBodyEnd air_bAfterLoop
    (bbAt fRt air_wSize).statements (bbAt fRt air_wAlloc).statements (bbAt fRt air_wNnNew).statements
    (bbAt fRt air_wOkOr).statements (bbAt fRt air_wBranch).statements (bbAt fRt air_wCast).statements
    (bbAt fRt air_bAfterLoop).statements
    uwSize_rt uwAlloc_rt uwNnNew_rt uwOkOr_rt uwBranch_rt uwCast_rt
    swSz_rt.1 swZ_rt.1 swCf_rt.1 swSz_rt.2 swZ_rt.2 swCf_rt.2
    dst_rt dsz_rt dal_rt tup_res_rt arcInnerU64Ty arcSz16 arcAl8 8
    (by dc) isValidStdAlign_eight (by shim_cbv) (by shim_cbv) (by sc) (by sc) (by sc)
    hwfRt rfl (by shim_cbv) (by shim_cbv) (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpSz hfrSz hwfSz hvszSz (by shim_cbv) (by shim_cbv) ⟨ln 1, by shim_cbv, by shim_cbv⟩
    hpAlc hfrAlc hwfAlc hvszAlc (by shim_cbv) (by shim_cbv) ⟨ln 1, by shim_cbv, by shim_cbv⟩
    hpNn hfrNn hwfNn hvszNn (by shim_cbv) (by shim_cbv) ⟨ln 1, by shim_cbv, by shim_cbv⟩
    hpOk hfrOk hwfOk hvszOk (by shim_cbv) (by shim_cbv) ⟨ln 1, ln 2, by shim_cbv, by shim_cbv, by shim_cbv⟩
    hpBr hfrBr hwfBr hvszBr (by shim_cbv) (by shim_cbv) ⟨ln 1, by shim_cbv, by shim_cbv⟩
    hpCs hfrCs hwfCs hvszCs (by shim_cbv) (by shim_cbv) ⟨ln 1, ln 2, by shim_cbv, by shim_cbv, by shim_cbv⟩ $$ []
  · isplitr; · (iintro %p %dq; iapply (arc_layoutSize_thin_live_fn_spec env hpc TermPost p dq))
    isplitr; · iapply (arc_allocAlloc_live_fn_spec env hpc TermPost hdom)
    isplitr; · (iintro %ptr; iapply (arc_nnNew_live_fn_spec env hpc TermPost hdom ptr))
    isplitr; · (iintro %ptr; iapply (hok_spec ptr))
    isplitr; · (iintro %ptr; iapply (hbr_spec ptr))
    · iintro %ptr %len; iapply (arc_nnCastSlice_live_fn_spec env hpc TermPost hdom ptr len)
  -- 3. `Global::alloc_impl` -> `Global::allocate`
  obtain ⟨pImpl, hpImpl, hfrImpl, hwfImpl, hvszImpl⟩ :=
    arc_dom_resolve env hpc hdom allocImplName allocImplMfn (by shim_cbv)
  let fImpl := allocImplMfn; let b0_im := fImpl.start
  let sl_im := slLocs (bbAt fImpl b0_im).statements; let t4_im := sl_im[0]?.getD dfltLoc
  let t5_im := sl_im[1]?.getD dfltLoc; let t6_im := sl_im[2]?.getD dfltLoc
  let w1_im := callNextBb (bbAt fImpl b0_im); let uw1_im := callUwBb (bbAt fImpl b0_im)
  let b1_im := gotoBb (bbAt fImpl w1_im)
  let off0_im : Offset := match arcFnLocTy fImpl t4_im with | .Tuple ((o0, _) :: _) _ none => o0 | _ => Size.ZERO
  let off1_im : Offset := match arcFnLocTy fImpl t4_im with | .Tuple (_ :: (o1, _) :: _) _ none => o1 | _ => arcSz16
  let hd_im : TupleHeadLayout := match arcFnLocTy fImpl t4_im with | .Tuple _ h none => h | _ => ⟨⟨24⟩, ⟨3⟩, none⟩
  ihave #Himpl := std_live_fn_spec_allocImpl arc_widePtrWf rfl env TermPost fImpl fRt allocImplRtName pRt
    t4_im t5_im t6_im b0_im w1_im b1_im (bbAt fImpl w1_im).statements uw1_im
    off0_im off1_im hd_im p_g dq_g arcInnerU64Ty arcSz16 arcAl8 8 isValidStdAlign_eight
    (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    hwfImpl rfl (by shim_cbv) (by shim_cbv) (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpRt hfrRt hwfRt hvszRt (by shim_cbv) (by shim_cbv) ⟨ln 1, ln 2, by shim_cbv, by shim_cbv, by shim_cbv⟩ $$ Hrt
  let f := globalAllocMfn; let b0 := f.start
  let sl := slLocs (bbAt f b0).statements; let t3 := sl[0]?.getD dfltLoc
  let t4 := sl[1]?.getD dfltLoc; let w1 := callNextBb (bbAt f b0)
  let uw1 := callUwBb (bbAt f b0); let b1 := gotoBb (bbAt f w1)
  have hwf := (function_wf_of_initOk arcMonoProg_initOk (by shim_cbv : arcMonoProg.functions.get globalAllocName = some globalAllocMfn)).1
  iapply (std_live_fn_spec_globalAllocate arc_widePtrWf env TermPost f fImpl allocImplName pImpl
    t3 t4 b0 w1 b1 (bbAt f w1).statements uw1 p_g dq_g arcInnerU64Ty arcSz16 arcAl8 8
    (hpc ▸ hwf) rfl (by shim_cbv) (by shim_cbv) (by dc) (by dc)
    (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpImpl hfrImpl hwfImpl hvszImpl (by shim_cbv) (by shim_cbv) ⟨ln 1, ln 2, ln 3, by shim_cbv, by shim_cbv, by shim_cbv, by shim_cbv⟩)
  iexact Himpl

arc_norm_bb em_b0 := boxNewUninitMfnFast.start
arc_norm_bb em_b22 := callNextBb (bbAt boxNewUninitMfnFast em_b0)
arc_norm_bb em_b1 := gotoBb (bbAt boxNewUninitMfnFast em_b22)
arc_norm_bb em_b3 := gotoBb (bbAt boxNewUninitMfnFast em_b1)
arc_norm_bb em_b5 := ((switchInfo (bbAt boxNewUninitMfnFast em_b3)).1.get 0).getD dfltBb
arc_norm_bb em_b4 := (switchInfo (bbAt boxNewUninitMfnFast em_b3)).2
arc_norm_bb em_b23 := callNextBb (bbAt boxNewUninitMfnFast em_b5)
arc_norm_bb em_b24 := callNextBb (bbAt boxNewUninitMfnFast em_b23)
arc_norm_bb em_b7 := gotoBb (bbAt boxNewUninitMfnFast em_b24)
arc_norm_bb em_b12 := ((switchInfo (bbAt boxNewUninitMfnFast em_b7)).1.get 0).getD dfltBb
arc_norm_bb em_b13 := ((switchInfo (bbAt boxNewUninitMfnFast em_b7)).1.get 1).getD dfltBb
arc_norm_bb em_b11 := (switchInfo (bbAt boxNewUninitMfnFast em_b7)).2
arc_norm_bb em_b16 := gotoBb (bbAt boxNewUninitMfnFast em_b12)
arc_norm_bb em_b28 := callNextBb (bbAt boxNewUninitMfnFast em_b16)
arc_norm_bb em_b20 := gotoBb (bbAt boxNewUninitMfnFast em_b28)
arc_norm_bb em_b19 := gotoBb (bbAt boxNewUninitMfnFast em_b20)

theorem arc_boxNewInner_live_fn_spec_of_cache {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (inVal : MrValue) :
    arcStaticCacheInv env ⊢@{IProp GF}
      live_fn_spec env TermPost boxNewInnerMfn
        (fun args => iprop(⌜args = [(inVal, arcInnerU64Ty)]⌝))
        (fun ret_val => iprop(∃ (aid : AllocId) (ptr : MrThinPtr),
          ⌜ret_val = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ arcAl8.isAligned ptr.addr = true ∧
            SpecInt.inBounds (ptr.addr + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
            SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
            ptr.provenance = some (aid, ())⌝ ∗
          stackSlotTok X86_64 aid .Heap ptr.addr arcSz16 arcAl8 ∗
          live_place_pts X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) inVal arcInnerU64Ty)) := by
  unfold arcStaticCacheInv
  rw [boxNewInnerMfn_fast_eq]
  iintro ⟨%idLay, %idZst, %idIsize, %idUsize, #Hlock⟩
  ihave #HlayOut := arc_boxNewLayoutOuter_live_fn_spec env hpc TermPost hdom idLay idZst idIsize idUsize $$ Hlock
  ihave #HzstOut := arc_zstConstOuter_live_fn_spec env hpc TermPost hdom idLay idZst idIsize idUsize $$ Hlock
  -- 1. `boxNewUninitMfn` via `std_live_fn_spec_exchangeMalloc`
  obtain ⟨pSz, hpSz, hfrSz, hwfSz, hvszSz⟩ :=
    arc_dom_resolve env hpc hdom layoutSizeName layoutSizeMfn (by shim_cbv)
  obtain ⟨pZc, hpZc, hfrZc, hwfZc, hvszZc⟩ :=
    arc_dom_resolve env hpc hdom zstConstOuterName zstConstOuterMfn (by shim_cbv)
  obtain ⟨pGa, hpGa, hfrGa, hwfGa, hvszGa⟩ :=
    arc_dom_resolve env hpc hdom globalAllocName globalAllocMfn (by shim_cbv)
  obtain ⟨pMp, hpMp, hfrMp, hwfMp, hvszMp⟩ :=
    arc_dom_resolve env hpc hdom nnAsMutPtrSliceName nnAsMutPtrSliceMfn (by shim_cbv)
  let fEm := boxNewUninitMfnFast
  obtain ⟨pEm, hpEm, hfrEm, hwfEm, hvszEm⟩ :=
    arc_dom_resolve env hpc hdom boxNewUninitName fEm (by shim_cbv)
  let sl0_em := slLocs (bbAt fEm em_b0).statements; let t10_em := sl0_em[0]?.getD dfltLoc
  let t15_em := sl0_em[1]?.getD dfltLoc; let t2_em := sl0_em[2]?.getD dfltLoc
  let t3_em := sl0_em[3]?.getD dfltLoc; let t4_em := sl0_em[4]?.getD dfltLoc
  let ub0_em := callUwBb (bbAt fEm em_b0)
  let sl5_em := slLocs (bbAt fEm em_b5).statements
  let t7_em := sl5_em[0]?.getD dfltLoc; let t8_em := sl5_em[1]?.getD dfltLoc
  let t9_em := (slLocs (bbAt fEm em_b23).statements)[0]?.getD dfltLoc
  let b23_pre : List MiniRust.Statement :=
    if hasValidateLocal (bbAt fEm em_b23).statements t15_em then [.Validate (.Local t15_em) false] else []
  let ub1_em := callUwBb (bbAt fEm em_b23)
  let sl16_em := slLocs (bbAt fEm em_b16).statements; let t11_em := sl16_em[0]?.getD dfltLoc
  let t12_em := sl16_em[1]?.getD dfltLoc; let ub2_em := callUwBb (bbAt fEm em_b16)
  ihave #Hem := std_live_fn_spec_exchangeMalloc arc_widePtrWf rfl rfl env TermPost fEm
    layoutSizeMfn zstConstOuterMfn globalAllocMfn nnAsMutPtrSliceMfn
    layoutSizeName zstConstOuterName globalAllocName nnAsMutPtrSliceName arcZstTargetGlobName
    pSz pZc pGa pMp
    t2_em t3_em t4_em t7_em t8_em t9_em t10_em t11_em t12_em t15_em
    em_b0 em_b1 em_b3 em_b4 em_b5 em_b7 em_b11 em_b12 em_b13 em_b16 em_b19 em_b20 em_b22 em_b23 em_b24 em_b28
    ub0_em ub1_em ub2_em b23_pre (bbAt fEm em_b24).statements (bbAt fEm em_b28).statements
    arcInnerU64Ty arcSz16 arcAl8 8 isValidStdAlign_eight (by dc)
    hwfEm (by sc) (by shim_cbv) (by shim_cbv) (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpSz hfrSz hwfSz hvszSz (by shim_cbv) (by shim_cbv) ⟨ln 1, by shim_cbv, by shim_cbv⟩
    hpZc hfrZc hwfZc hvszZc (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpGa hfrGa hwfGa hvszGa (by shim_cbv) (by shim_cbv) ⟨ln 1, ln 2, by shim_cbv, by shim_cbv, by shim_cbv⟩
    hpMp hfrMp hwfMp hvszMp (by shim_cbv) (by shim_cbv) ⟨ln 1, by shim_cbv, by shim_cbv⟩ $$ []
  · isplitr; · (iintro %p %dq; iapply (arc_layoutSize_live_fn_spec env hpc TermPost p dq arcSz16.bytes 8))
    isplitr; · iexact HzstOut
    isplitr; · (iintro %pg %dqg; iapply (arc_globalAllocate_live_fn_spec env hpc TermPost hdom pg dqg))
    · iintro %tp %cnt
      iapply (live_fn_spec_extract_nonNullSlice_cnt env TermPost nnAsMutPtrSliceMfn (by shim_cbv) (by shim_cbv) tp cnt _
        (fun hcnt => arc_nnAsMutPtrSlice_live_fn_spec env hpc TermPost hdom tp cnt hcnt))
  -- 2. `boxNewInnerMfn` via `std_live_fn_spec_boxNew_exchangeMalloc`
  ihave #HlayOut' := (show live_fn_spec env TermPost boxNewLayoutOuterMfn _ _ ⊢@{IProp GF}
      live_fn_spec env TermPost boxNewLayoutOuterMfnFast _ _ from by
    rw [boxNewLayoutOuterMfn_fast_eq]) $$ HlayOut
  obtain ⟨pLay, hpLay, hfrLay, hwfLay, hvszLay⟩ :=
    arc_dom_resolve env hpc hdom boxNewLayoutOuterName boxNewLayoutOuterMfnFast (by shim_cbv)
  let f := boxNewInnerMfnFast; let b0 := f.start
  let sl0 := slLocs (bbAt f b0).statements; let t7 := sl0[0]?.getD dfltLoc
  let t2 := sl0[1]?.getD dfltLoc; let t3 := sl0[2]?.getD dfltLoc
  let t4 := sl0[3]?.getD dfltLoc; let t8 := sl0[4]?.getD dfltLoc
  let b8 := callNextBb (bbAt f b0); let layUb := callUwBb (bbAt f b0)
  let b9 := callNextBb (bbAt f b8); let emUb := callUwBb (bbAt f b8)
  let b1 := gotoBb (bbAt f b9); let sl1 := slLocs (bbAt f b1).statements
  let t5 := sl1[0]?.getD dfltLoc; let t6 := sl1[1]?.getD dfltLoc
  let retagDeref := hasValidateDeref (bbAt f b1).statements
  let retagRet := hasValidateLocal (bbAt f b1).statements (ln 0)
  have hwf := (function_wf_of_initOk arcMonoProg_initOk (by shim_cbv : arcMonoProg.functions.get boxNewInnerName = some f)).1
  ihave #Hbn := std_live_fn_spec_boxNew_exchangeMalloc arc_widePtrWf env TermPost f
    boxNewLayoutOuterMfnFast fEm boxNewLayoutOuterName boxNewUninitName
    t2 t3 t4 t5 t6 t7 t8 (ln 1) b0 b1 b8 b9 layUb emUb
    (bbAt f b8).statements (bbAt f b9).statements
    arcBoxInnerU64Ty arcInnerU64Ty arcBoxInnerPointee retagDeref retagRet
    arcSz16 arcAl8 8 inVal
    arcBoxInnerU64_eq (by shim_cbv) arcBoxInnerPointee_layout arcBoxInnerPointee_inhabited (by dc)
    arc_innerU64_layout arc_innerU64_noSafePtrs
    (hpc ▸ hwf) (by shim_cbv) (by shim_cbv) rfl (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    pLay pEm hpLay hfrLay hwfLay hvszLay (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpEm hfrEm hwfEm hvszEm (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) $$ [HlayOut' Hem]
  · isplitr; { iapply (arc_iprop_eq_entails ?_) $$ HlayOut'; rfl }; iexact Hem
  iapply (arc_iprop_eq_entails ?_) $$ Hbn
  rfl

noncomputable def boxNewInnerSpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (pc : ProgCtx X86_64) (inVal : MrValue) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = [(inVal, arcInnerU64Ty)]⌝ ∗ arcStaticCacheInv pc.env)
  Post := fun _ rv => iprop(∃ (aid : AllocId) (ptr : MrThinPtr),
    ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ arcAl8.isAligned ptr.addr = true ∧
      SpecInt.inBounds (ptr.addr + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
      SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      ptr.provenance = some (aid, ())⌝ ∗
    stackSlotTok X86_64 aid .Heap ptr.addr arcSz16 arcAl8 ∗
    live_place_pts X86_64 pc.env { ptr := ptr.widen none, aligned := true } (.own 1) inVal arcInnerU64Ty)

theorem boxNewInnerMfn_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (inVal : MrValue) :
    ⊢@{IProp GF} live_fn_spec env TermPost boxNewInnerMfn
        (fun args => iprop(⌜args = [(inVal, arcInnerU64Ty)]⌝ ∗ arcStaticCacheInv env))
        (fun ret_val => iprop(∃ (aid : AllocId) (ptr : MrThinPtr),
          ⌜ret_val = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ arcAl8.isAligned ptr.addr = true ∧
            SpecInt.inBounds (ptr.addr + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
            SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
            ptr.provenance = some (aid, ())⌝ ∗
          stackSlotTok X86_64 aid .Heap ptr.addr arcSz16 arcAl8 ∗
          live_place_pts X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) inVal arcInnerU64Ty)) :=
  live_fn_spec_absorb_pers_pre env TermPost boxNewInnerMfn (arcStaticCacheInv env) _ _
    (arc_boxNewInner_live_fn_spec_of_cache env hpc TermPost hdom inVal)

theorem boxNewInnerMfn_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (inVal : MrValue) :
    ⊢@{IProp GF} lfn_spec pc TermPost boxNewInnerMfn (boxNewInnerSpec (GF := GF) pc inVal) :=
  BI.entails_trans (boxNewInnerMfn_live_fn_spec pc.env hpc TermPost hdom inVal)
    (lfn_spec_of_live_fn_spec_entails pc TermPost boxNewInnerMfn (boxNewInnerSpec pc inVal) _ _)

/-! ### 1C. `Box::<ArcInner<u64>>::into_raw` (`boxIntoRawInnerMfn`, `FD[19]`) -/

arc_def_shim_fn mdNewBoxInnerName mdNewBoxInnerMfn :=
  callCallee (bbAt boxIntoRawInnerMfnFast boxIntoRawInnerMfnFast.start)

arc_def_shim_fn mdDerefMutBoxInnerName mdDerefMutBoxInnerMfn :=
  let f := boxIntoRawInnerMfnFast; let b1 := gotoBb (bbAt f (callNextBb (bbAt f f.start)))
  callCallee (bbAt f b1)

noncomputable def boxIntoRawInnerSpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (pc : ProgCtx X86_64) (ptr : MrThinPtr) (ptVal : MrValue) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr (ptr.widen none), arcBoxInnerU64Ty)]⌝ ∗
    live_place_pts X86_64 pc.env (arcInnerU64Layout.innerPlace ptr) (.own 1) ptVal arcInnerU64Ty ∗
    live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16)
  Post := fun _ rv => iprop(
    ⌜rv = .Ptr (ptr.widen none)⌝ ∗
    live_place_pts X86_64 pc.env (arcInnerU64Layout.innerPlace ptr) (.own 1) ptVal arcInnerU64Ty ∗
    live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16)

theorem boxIntoRawInnerMfn_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (ptr : MrThinPtr) (ptVal : MrValue) (haligned : arcAl8.isAligned ptr.addr = true) :
    let ptPlace := arcInnerU64Layout.innerPlace ptr;
    ⊢@{IProp GF} live_fn_spec env TermPost boxIntoRawInnerMfn
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), arcBoxInnerU64Ty)]⌝ ∗
          live_place_pts X86_64 env ptPlace (.own 1) ptVal arcInnerU64Ty ∗
          live_place_inbounds X86_64 ptPlace arcSz16))
        (fun rv => iprop(⌜rv = .Ptr (ptr.widen none)⌝ ∗
          live_place_pts X86_64 env ptPlace (.own 1) ptVal arcInnerU64Ty ∗
          live_place_inbounds X86_64 ptPlace arcSz16)) := by
  intro ptPlace
  rw [boxIntoRawInnerMfn_fast_eq]
  let f := boxIntoRawInnerMfnFast; let b0 := f.start
  let sl0 := slLocs (bbAt f b0).statements; let t8 := sl0[0]?.getD dfltLoc
  let t9 := sl0[1]?.getD dfltLoc; let t2 := sl0[2]?.getD dfltLoc
  let t3 := sl0[3]?.getD dfltLoc; let retagArg := hasValidateLocal (bbAt f b0).statements t3
  let b5 := callNextBb (bbAt f b0); let b4 := (callUwBb (bbAt f b0)).getD dfltBb
  let b1 := gotoBb (bbAt f b5); let sl1 := slLocs (bbAt f b1).statements
  let t4 := sl1[0]?.getD dfltLoc; let t5 := sl1[1]?.getD dfltLoc
  let t6 := sl1[2]?.getD dfltLoc; let t7 := sl1[3]?.getD dfltLoc
  let b6 := callNextBb (bbAt f b1); let b2 := (callUwBb (bbAt f b1)).getD dfltBb
  let b3 := gotoBb (bbAt f b6); let mdTy := arcFnLocTy f t2
  let mdHead : TupleHeadLayout := match mdTy with | .Tuple _ h none => h | _ => ⟨arcSz8, arcAl8, none⟩
  let boxPointee := pointeeOf (arcFnLocTy f t6); let mdPointee := pointeeOf (arcFnLocTy f t7)
  obtain ⟨pMn, hpMn, hfrMn, hwfMn, hvszMn⟩ :=
    arc_dom_resolve env hpc hdom mdNewBoxInnerName mdNewBoxInnerMfn (by shim_cbv)
  obtain ⟨pDm, hpDm, hfrDm, hwfDm, hvszDm⟩ :=
    arc_dom_resolve env hpc hdom mdDerefMutBoxInnerName mdDerefMutBoxInnerMfn (by shim_cbv)
  have hd_box : ∀ tid,
      iprop(live_place_pts X86_64 env ptPlace (.own 1) ptVal arcInnerU64Ty ∗
        live_place_inbounds X86_64 ptPlace arcSz16) ⊢@{IProp GF}
      WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr (ptr.widen none)) arcBoxInnerU64Ty)) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤
        {{ _u, iprop(live_place_pts X86_64 env ptPlace (.own 1) ptVal arcInnerU64Ty ∗
          live_place_inbounds X86_64 ptPlace arcSz16) }} := by
    intro tid; rw [arcBoxInnerU64_eq]
    exact live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env ptPlace (.own 1)
      ptVal arcInnerU64Ty (.Box arcBoxInnerPointee) arcBoxInnerPointee arcSz16 arcAl8 (by arc_fast_rfl)
      (by rw [arcBoxInnerPointee_layout]; rfl) arc_innerU64_layout
  let fMn := mdNewBoxInnerMfn; let tmp_mn := (slLocs (bbAt fMn fMn.start).statements)[0]?.getD dfltLoc
  let retagTmp_mn := hasValidateLocal (bbAt fMn fMn.start).statements tmp_mn
  let retagRet_mn := hasValidateLocal (bbAt fMn fMn.start).statements (ln 0)
  have hmn_spec := std_live_fn_spec_manuallyDropNew (GF := GF) arc_widePtrWf env TermPost fMn
    tmp_mn fMn.start arcBoxInnerU64Ty mdTy mdHead arcSz8 arcAl8 (.Ptr (ptr.widen none))
    iprop(live_place_pts X86_64 env ptPlace (.own 1) ptVal arcInnerU64Ty ∗
      live_place_inbounds X86_64 ptPlace arcSz16)
    retagTmp_mn retagRet_mn (by shim_cbv) hwfMn (by shim_cbv) (by shim_cbv) rfl (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) arc_boxInnerU64_layout (by shim_cbv) (by shim_cbv) hd_box
  let fDm := mdDerefMutBoxInnerMfn; let sl_dm := slLocs (bbAt fDm fDm.start).statements
  let t2_dm := sl_dm[0]?.getD dfltLoc; let t3_dm := sl_dm[1]?.getD dfltLoc
  have hwf_md : mdTy.Wf X86_64 env.prog :=
    (Function.wf_locals_get hwfMn (rfl : fMn.locals.get (ln 0) = some mdTy)).1
  have hdm_spec : ∀ (rp : MrPlace) (Back : MrValue → IProp GF),
      ⊢@{IProp GF} live_fn_spec env TermPost fDm
        (fun args => iprop(⌜args = [(.Ptr rp.ptr, mutRefTy mdPointee)]⌝ ∗
          liveMutRefD X86_64 env mdTy (Target.ptrSize X86_64) rp (.Tuple [.Ptr (ptr.widen none)]) Back))
        (fun rv => iprop(⌜rv = .Ptr rp.ptr⌝ ∗
          liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) rp (.Ptr (ptr.widen none))
            (fun w => liveMutRefD X86_64 env mdTy (Target.ptrSize X86_64) rp (.Tuple [w]) Back))) := by
    intro rp Back
    unfold live_fn_spec live_fn_wp
    imodintro
    iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
      %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
    iintro %hp ⟨%ha_eq, Hh⟩ Hret Hargs Hdst Hcont
    subst ha_eq
    have hlen2 := hp.2.2.2.2.2.2.2.2.2.1
    rcases arg_ptrs with _ | ⟨p0, _ | _⟩ <;> simp at hlen2
    irevert Hargs; rw [show fDm.args = [ln 1] from by shim_cbv, live_frame_args_pts]
    simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
    iintro ⟨Ha0, Hnil⟩
    iunfold live_frame_arg_pts at Ha0
    icases Ha0 with ⟨%id0, %sz0, %al0, %cty0, %hp0, Htok0, Hp0⟩
    icases live_place_pts_extract_val_valid env _ _ _ (mutRefTy mdPointee) $$ Hp0 with ⟨Hp0, #Hv0⟩
    ihave %hrp_pure :=
      (show val_valid X86_64 env (.Ptr rp.ptr) (mutRefTy mdPointee) ⊢@{IProp GF}
        ⌜rp.ptr.metadata = none ∧ arcAl8.isAligned rp.ptr.thin_pointer.addr = true⌝ from by
        unfold mutRefTy val_valid ptr_valid
        have hmd_l : mdPointee.layout = .Sized arcSz8 arcAl8 := by shim_cbv
        simp only [PtrType.metaKind, hmd_l, LayoutStrategy.metaKind, PtrType.safePointee]
        iintro ⟨_, %hm, %sz', %al', %hsz', %hal', _, _, %hal_p, _⟩
        rcases hme : rp.ptr.metadata with _ | _
        · rw [hme] at hal'; cases hal'
          ipureintro; exact ⟨rfl, hal_p⟩
        · rw [hme] at hm; exact False.elim hm) $$ Hv0
    rcases hrp_pure with ⟨hrp_meta, hrp_al⟩
    iunfold liveMutRefD at Hh; iunfold mutRefHandle at Hh
    icases Hh with ⟨⟨Hpts_rp, #Hinb_rp⟩, Hback_rp⟩
    icases live_place_pts_extract_layout env rp (.own 1) (.Tuple [.Ptr (ptr.widen none)]) mdTy $$ Hpts_rp with
      ⟨%_, %_, ⟨_, _, _, %hrp_aligned⟩, Hpts_rp⟩
    have hrp_eq : ({ ptr := rp.ptr, aligned := true } : MrPlace) = rp := by
      cases rp; dsimp only at hrp_aligned ⊢; subst hrp_aligned; rfl
    have Hdm0 := live_fn_spec_manuallyDrop_deref_mut (GF := GF) arc_widePtrWf env TermPost fDm
      (ln 0) (ln 1) t2_dm t3_dm fDm.start mdPointee boxPointee mdTy arcBoxInnerU64Ty mdHead (Target.ptrSize X86_64) arcAl8
      rp.ptr (.Ptr (ptr.widen none)) Back (by shim_cbv) hwfDm (by shim_cbv) (by shim_cbv) rfl (by dc)
      (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) hrp_meta
      (by rw [show mdPointee.layout = .Sized arcSz8 arcAl8 from by shim_cbv, hrp_meta]; rfl)
      (by rw [show boxPointee.layout = .Sized arcSz8 arcAl8 from by shim_cbv, hrp_meta]; rfl)
      (by rw [show mdPointee.layout = .Sized arcSz8 arcAl8 from by shim_cbv, hrp_meta]; rfl)
      (by rw [show boxPointee.layout = .Sized arcSz8 arcAl8 from by shim_cbv, hrp_meta]; rfl)
      (by shim_cbv) arc_boxInnerU64_layout hrp_al (by dc) (by shim_cbv) (by shim_cbv) (by shim_cbv) hwf_md (by shim_cbv)
    dsimp only at Hdm0; rw [hrp_eq] at Hdm0
    unfold live_fn_spec live_fn_wp at Hdm0
    iapply Hdm0 $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
      %callee_fr %ret_ptr %([p0]) %([(.Ptr rp.ptr, mutRefTy mdPointee)]) %callee_ret_ty
      [] [Hpts_rp Hback_rp] Hret [Htok0 Hp0 Hnil] Hdst Hcont
    · ipureintro; exact hp
    · isplitr; · (ipureintro; rfl)
      iunfold liveMutRefD; iunfold mutRefHandle
      ieval (dsimp only [mdTy]) at Hpts_rp; ieval (dsimp only [mdTy]) at Hback_rp; ieval (dsimp only [mdTy])
      iframe Hpts_rp Hinb_rp Hback_rp
    · rw [show fDm.args = [ln 1] from by shim_cbv, live_frame_args_pts]
      simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
      isplitl [Htok0 Hp0]
      · iunfold live_frame_arg_pts; iexists id0, sz0, al0, cty0
        isplitr; { ipureintro; exact hp0 }; iframe Htok0 Hp0
      · iexact Hnil
  have hwf := (function_wf_of_initOk arcMonoProg_initOk (by shim_cbv : arcMonoProg.functions.get boxIntoRawInnerName = some f)).1
  refine BI.entails_trans ?_ (std_live_fn_spec_boxIntoRaw arc_widePtrWf rfl env TermPost f
    fMn fDm mdNewBoxInnerName mdDerefMutBoxInnerName
    t2 t3 t4 t5 t6 t7 t8 t9 (ln 1) (ln 1) b0 b1 b2 b3 b4 b5 b6
    arcBoxInnerU64Ty mdTy arcInnerU64Ty mdHead arcBoxInnerPointee boxPointee mdPointee
    retagArg (bbAt f b5).statements (bbAt f b6).statements (ptr.widen none) ptVal arcSz16 arcAl8
    arcBoxInnerU64_eq (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    rfl (by rw [arcBoxInnerPointee_layout]; rfl) (by rw [arcBoxInnerPointee_layout]; rfl)
    arc_innerU64_layout haligned (by shim_cbv)
    (hpc ▸ hwf) (by shim_cbv) (by shim_cbv) rfl (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    pMn pDm hpMn hfrMn hwfMn hvszMn (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    hpDm hfrDm hwfDm hvszDm (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv))
  iintro _
  isplitr
  · dsimp only [ptPlace, arcInnerU64Layout, ArcInnerLayout.innerPlace] at hmn_spec ⊢
    iapply (show ⊢@{IProp GF} live_fn_spec env TermPost fMn _ _ from hmn_spec)
  iintro %rp %Back; iapply (hdm_spec rp Back)

theorem boxIntoRawInnerMfn_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (ptr : MrThinPtr) (ptVal : MrValue) (haligned : arcAl8.isAligned ptr.addr = true) :
    ⊢@{IProp GF} lfn_spec pc TermPost boxIntoRawInnerMfn
        (boxIntoRawInnerSpec (GF := GF) pc ptr ptVal) :=
  BI.entails_trans (boxIntoRawInnerMfn_live_fn_spec pc.env hpc TermPost hdom ptr ptVal haligned)
    (lfn_spec_of_live_fn_spec_entails pc TermPost boxIntoRawInnerMfn (boxIntoRawInnerSpec pc ptr ptVal) _ _)

/-! ### 1D & 1E. `AtomicUsize::{fetch_add, fetch_sub}` (`fetchAddMfn` `FD[20]`, `fetchSubMfn` `FD[21]`) -/

arc_def_shim_fn atomicAsPtrName atomicAsPtrMfn := callCallee (bbAt fetchAddMfnFast fetchAddMfnFast.start)

arc_def_shim_fn atomicUcGetName atomicUcGetMfn := callCallee (bbAt atomicAsPtrMfn atomicAsPtrMfn.start)

arc_def_shim_fn atomicMutPtrCastName atomicMutPtrCastMfn :=
  let f := atomicAsPtrMfn; let b1 := gotoBb (bbAt f (callNextBb (bbAt f f.start)))
  callCallee (bbAt f b1)

arc_def_shim_fn atomicAddName atomicAddMfn :=
  let f := fetchAddMfnFast; let b1 := gotoBb (bbAt f (callNextBb (bbAt f f.start)))
  callCallee (bbAt f b1)

arc_def_shim_fn atomicXaddName atomicXaddMfn :=
  let f := atomicAddMfn; let b1 := gotoBb (bbAt f f.start)
  let bCase := ((switchInfo (bbAt f b1)).1.get 0).getD dfltBb
  let bCall := match (bbAt f bCase).terminator with | .Goto nb => nb | _ => bCase
  callCallee (bbAt f bCall)

arc_def_shim_fn atomicSubName atomicSubMfn :=
  let f := fetchSubMfnFast; let b1 := gotoBb (bbAt f (callNextBb (bbAt f f.start)))
  callCallee (bbAt f b1)

arc_def_shim_fn atomicXsubName atomicXsubMfn :=
  let f := atomicSubMfn; let b1 := gotoBb (bbAt f f.start)
  let bCase := ((switchInfo (bbAt f b1)).1.get 1).getD dfltBb
  let bCall := match (bbAt f bCase).terminator with | .Goto nb => nb | _ => bCase
  callCallee (bbAt f bCall)

theorem checkAbiCompat_arcOrdering :
    checkAbiCompatibility arcOrderingTy arcOrderingTy = .ret true := by
  rw [checkAbiCompatibility.eq_def]; cbv

private def isAbiThinTargetBool : MiniRust.Ty → Bool
  | .Int _ | .Bool | .Ptr (.Raw .None) => true
  | _ => false

private def checkValidatableThinSpecialArgsBool (func : Function) (valStmts : List MiniRust.Statement) : Bool :=
  valStmts.all fun s =>
    match s with
    | .Validate (.Local l) true =>
      func.args.contains l &&
      match func.locals.get l with
      | some cty => cty.hasNoSafePtrs && isAbiThinTargetBool cty
      | none => false
    | _ => false

private theorem validatableThinSpecialArgs_of_check {func : Function} {valStmts : List MiniRust.Statement}
    (h : checkValidatableThinSpecialArgsBool func valStmts = true) :
    ValidatableThinSpecialArgs func valStmts := by
  intro s hs
  unfold checkValidatableThinSpecialArgsBool at h
  rw [List.all_eq_true] at h
  have hs' := h s hs
  cases s <;> try (cases hs'; done)
  rename_i pe b
  cases pe <;> try (cases hs'; done)
  rename_i l
  cases b <;> try (cases hs'; done)
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hs'
  rcases hs' with ⟨hl, hty⟩
  cases hfl : func.locals.get l with
  | none => rw [hfl] at hty; cases hty
  | some cty =>
    rw [hfl] at hty; simp only [Bool.and_eq_true] at hty
    refine ⟨l, hl, rfl, cty, hfl, hty.1, ?_⟩
    cases cty with
    | Int _ => trivial
    | Bool => trivial
    | Ptr pt =>
      cases pt with
      | Raw mk => cases mk <;> simp [isAbiThinTargetBool] at hty; trivial
      | _ => simp [isAbiThinTargetBool] at hty
    | _ => simp [isAbiThinTargetBool] at hty


noncomputable def fetchAddSpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [ArcLibGS GF]
    (pc : ProgCtx X86_64) (aid : AllocId) (ptr : MrThinPtr)
    (cap : Nat) (γ : GName) (q : Qp) (v : MrValue) (P : MrValue → IProp GF) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr ((arcInnerU64Layout.countPtr ptr).widen none), arcRefShrAtomicUsizeTy),
      (.Int 1, arcUsizeTy), (.Variant 0 (.Tuple []), arcOrderingTy)]⌝ ∗
    arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q v P ∗ arcCredit γ 1)
  Post := fun _ rv => iprop(∃ oldCount : Nat,
    ⌜rv = .Int (Int.ofNat oldCount) ∧ 1 ≤ oldCount ∧ oldCount + 1 ≤ cap ∧
      arcUsizeInt.canRepresent (Int.ofNat oldCount) = true⌝ ∗
    arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q.half v P ∗
    arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q.half v P)

theorem fetchAddMfn_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (aid : AllocId) (ptr : MrThinPtr) (cap : Nat) (γ : GName) (q : Qp)
    (v : MrValue) (P : MrValue → IProp GF) (haligned : arcAl8.isAligned ptr.addr = true) :
    ⊢@{IProp GF} live_fn_spec env TermPost fetchAddMfn
        (fun args => iprop(
          ⌜args = [(.Ptr ((arcInnerU64Layout.countPtr ptr).widen none), arcRefShrAtomicUsizeTy),
            (.Int 1, arcUsizeTy), (.Variant 0 (.Tuple []), arcOrderingTy)]⌝ ∗
          arcHandle arcArcN env ptr arcInnerU64Layout aid cap γ q v P ∗ arcCredit γ 1))
        (fun rv => iprop(∃ oldCount : Nat,
          ⌜rv = .Int (Int.ofNat oldCount) ∧ 1 ≤ oldCount ∧ oldCount + 1 ≤ cap ∧
            arcUsizeInt.canRepresent (Int.ofNat oldCount) = true⌝ ∗
          arcHandle arcArcN env ptr arcInnerU64Layout aid cap γ q.half v P ∗
          arcHandle arcArcN env ptr arcInnerU64Layout aid cap γ q.half v P)) := by
  rw [fetchAddMfn_fast_eq]
  let f := fetchAddMfnFast; let b0 := f.start; let sl0 := slLocs (bbAt f b0).statements
  let t4 := sl0[0]?.getD dfltLoc; let t5 := sl0[1]?.getD dfltLoc
  let b5 := callNextBb (bbAt f b0); let bu1 := (callUwBb (bbAt f b0)).getD dfltBb
  let b1 := gotoBb (bbAt f b5); let sl1 := slLocs (bbAt f b1).statements
  let t6 := sl1[0]?.getD dfltLoc; let t7 := sl1[1]?.getD dfltLoc
  let b6 := callNextBb (bbAt f b1); let bu2 := (callUwBb (bbAt f b1)).getD dfltBb; let b3 := gotoBb (bbAt f b6)
  let fAp := atomicAsPtrMfn; let apB0 := fAp.start; let slAp := slLocs (bbAt fAp apB0).statements
  let apT2 := slAp[0]?.getD dfltLoc; let apT3 := slAp[1]?.getD dfltLoc
  let apB5 := callNextBb (bbAt fAp apB0); let apBu1 := (callUwBb (bbAt fAp apB0)).getD dfltBb
  let apB1 := gotoBb (bbAt fAp apB5)
  let apB6 := callNextBb (bbAt fAp apB1); let apBu2 := (callUwBb (bbAt fAp apB1)).getD dfltBb
  let apB3 := gotoBb (bbAt fAp apB6)
  let fUg := atomicUcGetMfn; let ugB0 := fUg.start; let slUg := slLocs (bbAt fUg ugB0).statements
  let ug2 := slUg[0]?.getD dfltLoc; let ug3 := slUg[1]?.getD dfltLoc; let ug4 := slUg[2]?.getD dfltLoc
  let ug5 := slUg[3]?.getD dfltLoc; let ug6 := slUg[4]?.getD dfltLoc
  let fMc := atomicMutPtrCastMfn; let mcB0 := fMc.start; let slMc := slLocs (bbAt fMc mcB0).statements
  let mc1 := slMc[0]?.getD dfltLoc; let mc2 := slMc[1]?.getD dfltLoc
  let fOp := atomicAddMfn; let opB0 := fOp.start; let opB1 := gotoBb (bbAt fOp opB0)
  let opT4 := (slLocs (bbAt fOp opB1).statements)[0]?.getD dfltLoc
  let opSw := switchInfo (bbAt fOp opB1); let opBCase := (opSw.1.get 0).getD dfltBb
  let opBCall := match (bbAt fOp opBCase).terminator with | .Goto nb => nb | _ => opBCase
  let slOpC := slLocs (bbAt fOp opBCall).statements
  let opTp := slOpC[0]?.getD dfltLoc; let opTv := slOpC[1]?.getD dfltLoc
  let opBAfter := callNextBb (bbAt fOp opBCall); let opBu := callUwBb (bbAt fOp opBCall)
  let opBDead := gotoBb (bbAt fOp opBAfter); let opBRet := gotoBb (bbAt fOp opBDead)
  let fx := atomicXaddMfn; let xB0 := bbAt fx fx.start
  let xValStmts := xB0.statements.filter fun | .Validate _ true => true | _ => false
  let slX := slLocs xB0.statements
  let xCur := slX[0]?.getD dfltLoc; let xPrev := slX[1]?.getD dfltLoc; let xNext := slX[2]?.getD dfltLoc
  let xBb1 := callNextBb xB0; let xB1 := bbAt fx xBb1; let xBb2 := callNextBb xB1; let xB2 := bbAt fx xBb2
  let xSw := switchInfo xB2; let xBb3 := xSw.2; let xBb4 := (xSw.1.get 1).getD dfltBb
  let xB3 := bbAt fx xBb3; let xB4 := bbAt fx xBb4
  let atomFields : List (Offset × MiniRust.Ty) := match arcAtomicUsizeTy with | .Tuple fs _ none => fs | _ => []
  let atomHead : TupleHeadLayout := match arcAtomicUsizeTy with | .Tuple _ h none => h | _ => ⟨arcSz8, arcAl8, none⟩
  let ucTupleTy : MiniRust.Ty := match atomFields[0]? with | some (_, t) => t | none => arcUsizeTy
  let ucPointee := pointeeOf (arcFnLocTy fAp apT3)
  let dsz : Size := match (Ty.Int arcOrderingDiscrTy).layout? X86_64 with | some (.Sized s _) => s | _ => arcSz8
  let dal : Align := match (Ty.Int arcOrderingDiscrTy).layout? X86_64 with | some (.Sized _ a) => a | _ => arcAl8
  obtain ⟨pAp, hpAp, hfrAp, hwfAp, hvszAp⟩ := arc_dom_resolve env hpc hdom atomicAsPtrName fAp (by shim_cbv)
  obtain ⟨pUg, hpUg, hfrUg, hwfUg, hvszUg⟩ := arc_dom_resolve env hpc hdom atomicUcGetName fUg (by shim_cbv)
  obtain ⟨pMc, hpMc, hfrMc, hwfMc, hvszMc⟩ := arc_dom_resolve env hpc hdom atomicMutPtrCastName fMc (by shim_cbv)
  obtain ⟨pOp, hpOp, hfrOp, hwfOp, hvszOp⟩ := arc_dom_resolve env hpc hdom atomicAddName fOp (by shim_cbv)
  obtain ⟨pX, hpX, hfrX, hwfX, hvszX⟩ := arc_dom_resolve env hpc hdom atomicXaddName fx (by shim_cbv)
  have hwf := (function_wf_of_initOk arcMonoProg_initOk (by shim_cbv : arcMonoProg.functions.get fetchAddName = some f)).1
  have hcnt_al : arcAl8.isAligned (arcInnerU64Layout.countPtr ptr).addr = true := by
    dsimp only [arcInnerU64Layout, ArcInnerLayout.countPtr, ArcInnerLayout.countPlace, ArcInnerLayout.innerPlace, placeOffset, ThinPointer.widen]
    have hr : arcInnerCountOff.raw = 0 ∨ arcInnerCountOff.raw = 8 := by shim_cbv
    rcases hr with h0 | h8
    · simpa [Size.bytes, h0] using haligned
    · rw [show arcInnerCountOff.bytes = 8 from by simp [Size.bytes, h8]]
      exact std_align_isAligned_add arcAl8 arcAl8 ptr.addr 8 haligned (by dc) (by dc)
  rw [arcRefShrAtomicUsize_eq, arcOrderingTy_eq]
  exact live_fn_spec_atomicUsize_fetchAdd_arcClone_casLoop arc_widePtrWf arcArcN env TermPost
    f fAp fUg fMc fOp fx atomicAsPtrName atomicUcGetName atomicMutPtrCastName atomicAddName atomicXaddName
    (ln 0) (ln 1) (ln 2) (ln 3) t4 t5 t6 t7
    (ln 0) (ln 1) apT2 apT3 (ln 0) (ln 1) ug2 ug3 ug4 ug5 ug6 (ln 0) (ln 1) mc1 mc2
    (ln 0) (ln 1) (ln 2) (ln 3) opT4 opTp opTv (fx.args[0]?.getD dfltLoc) (fx.args[1]?.getD dfltLoc) xCur xPrev xNext
    b0 b1 b3 b5 b6 bu1 bu2 apB0 apB1 apB3 apB5 apB6 apBu1 apBu2 ugB0 mcB0
    opB0 opB1 opBCase opBCall opBAfter opBDead opBRet opSw.2 xBb1 xBb2 xBb3 xBb4 opBu
    (bbAt f b5).statements (bbAt f b6).statements (bbAt fAp apB5).statements (bbAt fAp apB6).statements
    (bbAt fOp opBAfter).statements xValStmts opSw.1 xSw.1 xB0 xB1 xB2 xB3 xB4
    arcAtomicUsizePointee ucPointee atomFields atomHead ucTupleTy arcSz8 dsz arcAl8 dal arcAl8
    arcOrderingVariants arcOrderingDiscrTy arcOrderingDisc arcOrderingSz arcOrderingAl
    ptr arcInnerU64Layout aid cap γ q v P
    (hpc ▸ hwf) (by sc) (by sc) rfl (by dc) (by dc) (by dc) (by dc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    (by rw [← arcOrderingTy_eq]; exact arc_ordering_noSafePtrs) arcAtomicUsizePointee_layout
    (by sc) (by sc) (by sc) (by dc) (by sc) (by sc) (by dc) (by dc) arcInnerCountFit
    (by rw [← arcOrderingTy_eq]; exact checkAbiCompat_arcOrdering) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    pAp pUg pMc pOp pX hpAp hfrAp hwfAp hvszAp (by sc) (by sc) rfl (by dc) (by dc)
    (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    hpUg hfrUg hwfUg hvszUg (by sc) (by sc) rfl (by sc) (by sc) (by sc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    hpMc hfrMc hwfMc hvszMc (by sc) (by sc) rfl (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    hpOp hfrOp hwfOp hvszOp (by sc) (by sc) rfl (by sc) (by dc) (by dc) (by dc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    (by sc) (by dc) (by dc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    hpX hfrX hwfX hvszX (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    (validatableThinSpecialArgs_of_check (by cbv)) (by dc) (by dc) hcnt_al

theorem fetchAddMfn_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (aid : AllocId) (ptr : MrThinPtr) (cap : Nat) (γ : GName) (q : Qp)
    (v : MrValue) (P : MrValue → IProp GF) (haligned : arcAl8.isAligned ptr.addr = true) :
    ⊢@{IProp GF} lfn_spec pc TermPost fetchAddMfn
        (fetchAddSpec (GF := GF) pc aid ptr cap γ q v P) :=
  BI.entails_trans (fetchAddMfn_live_fn_spec pc.env hpc TermPost hdom aid ptr cap γ q v P haligned)
    (lfn_spec_of_live_fn_spec_entails pc TermPost fetchAddMfn (fetchAddSpec pc aid ptr cap γ q v P) _ _)

noncomputable def fetchSubSpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [ArcLibGS GF]
    (pc : ProgCtx X86_64) (aid : AllocId) (ptr : MrThinPtr)
    (cap : Nat) (γ : GName) (q : Qp) (v : MrValue) (P : MrValue → IProp GF) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr ((arcInnerU64Layout.countPtr ptr).widen none), arcRefShrAtomicUsizeTy),
      (.Int 1, arcUsizeTy), (.Variant 1 (.Tuple []), arcOrderingTy)]⌝ ∗
    arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q v P)
  Post := fun _ rv => iprop(∃ prev : Nat,
    ⌜rv = .Int (Int.ofNat prev) ∧ 1 ≤ prev ∧ prev ≤ cap ∧
      arcUsizeInt.canRepresent (Int.ofNat prev) = true⌝ ∗
    if prev = 1 then
      stackSlotTok X86_64 aid .Heap ptr.addr arcInnerU64Layout.innerSize arcInnerU64Layout.innerAlign ∗
      live_place_pts X86_64 pc.env (arcInnerU64Layout.innerPlace ptr) (.own 1)
        (.Tuple (if arcInnerU64Layout.countIdx = 0 then [.Int 0, v] else [v, .Int 0]))
        arcInnerU64Layout.innerTy ∗
      ▷ P v
    else arcCredit γ 1)

theorem fetchSubMfn_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (aid : AllocId) (ptr : MrThinPtr) (cap : Nat) (γ : GName) (q : Qp)
    (v : MrValue) (P : MrValue → IProp GF) (haligned : arcAl8.isAligned ptr.addr = true) :
    ⊢@{IProp GF} live_fn_spec env TermPost fetchSubMfn
        (fun args => iprop(
          ⌜args = [(.Ptr ((arcInnerU64Layout.countPtr ptr).widen none), arcRefShrAtomicUsizeTy),
            (.Int 1, arcUsizeTy), (.Variant 1 (.Tuple []), arcOrderingTy)]⌝ ∗
          arcHandle arcArcN env ptr arcInnerU64Layout aid cap γ q v P))
        (fun rv => iprop(∃ prev : Nat,
          ⌜rv = .Int (Int.ofNat prev) ∧ 1 ≤ prev ∧ prev ≤ cap ∧
            arcUsizeInt.canRepresent (Int.ofNat prev) = true⌝ ∗
          if prev = 1 then
            stackSlotTok X86_64 aid .Heap ptr.addr arcInnerU64Layout.innerSize arcInnerU64Layout.innerAlign ∗
            live_place_pts X86_64 env (arcInnerU64Layout.innerPlace ptr) (.own 1)
              (.Tuple (if arcInnerU64Layout.countIdx = 0 then [.Int 0, v] else [v, .Int 0]))
              arcInnerU64Layout.innerTy ∗
            ▷ P v
          else arcCredit γ 1)) := by
  rw [fetchSubMfn_fast_eq]
  let f := fetchSubMfnFast; let b0 := f.start; let sl0 := slLocs (bbAt f b0).statements
  let t4 := sl0[0]?.getD dfltLoc; let t5 := sl0[1]?.getD dfltLoc
  let b5 := callNextBb (bbAt f b0); let bu1 := (callUwBb (bbAt f b0)).getD dfltBb
  let b1 := gotoBb (bbAt f b5); let sl1 := slLocs (bbAt f b1).statements
  let t6 := sl1[0]?.getD dfltLoc; let t7 := sl1[1]?.getD dfltLoc
  let b6 := callNextBb (bbAt f b1); let bu2 := (callUwBb (bbAt f b1)).getD dfltBb; let b3 := gotoBb (bbAt f b6)
  let fAp := atomicAsPtrMfn; let apB0 := fAp.start; let slAp := slLocs (bbAt fAp apB0).statements
  let apT2 := slAp[0]?.getD dfltLoc; let apT3 := slAp[1]?.getD dfltLoc
  let apB5 := callNextBb (bbAt fAp apB0); let apBu1 := (callUwBb (bbAt fAp apB0)).getD dfltBb
  let apB1 := gotoBb (bbAt fAp apB5)
  let apB6 := callNextBb (bbAt fAp apB1); let apBu2 := (callUwBb (bbAt fAp apB1)).getD dfltBb
  let apB3 := gotoBb (bbAt fAp apB6)
  let fUg := atomicUcGetMfn; let ugB0 := fUg.start; let slUg := slLocs (bbAt fUg ugB0).statements
  let ug2 := slUg[0]?.getD dfltLoc; let ug3 := slUg[1]?.getD dfltLoc; let ug4 := slUg[2]?.getD dfltLoc
  let ug5 := slUg[3]?.getD dfltLoc; let ug6 := slUg[4]?.getD dfltLoc
  let fMc := atomicMutPtrCastMfn; let mcB0 := fMc.start; let slMc := slLocs (bbAt fMc mcB0).statements
  let mc1 := slMc[0]?.getD dfltLoc; let mc2 := slMc[1]?.getD dfltLoc
  let fOp := atomicSubMfn; let opB0 := fOp.start; let opB1 := gotoBb (bbAt fOp opB0)
  let opT4 := (slLocs (bbAt fOp opB1).statements)[0]?.getD dfltLoc
  let opSw := switchInfo (bbAt fOp opB1); let opBCase := (opSw.1.get 1).getD dfltBb
  let opBCall := match (bbAt fOp opBCase).terminator with | .Goto nb => nb | _ => opBCase
  let slOpC := slLocs (bbAt fOp opBCall).statements
  let opTp := slOpC[0]?.getD dfltLoc; let opTv := slOpC[1]?.getD dfltLoc
  let opBAfter := callNextBb (bbAt fOp opBCall); let opBu := callUwBb (bbAt fOp opBCall)
  let opBDead := gotoBb (bbAt fOp opBAfter); let opBRet := gotoBb (bbAt fOp opBDead)
  let fx := atomicXsubMfn; let xB0 := bbAt fx fx.start
  let xValStmts := xB0.statements.filter fun | .Validate _ true => true | _ => false
  let slX := slLocs xB0.statements
  let xCur := slX[0]?.getD dfltLoc; let xPrev := slX[1]?.getD dfltLoc; let xNext := slX[2]?.getD dfltLoc
  let xBb1 := callNextBb xB0; let xB1 := bbAt fx xBb1; let xBb2 := callNextBb xB1; let xB2 := bbAt fx xBb2
  let xSw := switchInfo xB2; let xBb3 := xSw.2; let xBb4 := (xSw.1.get 1).getD dfltBb
  let xB3 := bbAt fx xBb3; let xB4 := bbAt fx xBb4
  let atomFields : List (Offset × MiniRust.Ty) := match arcAtomicUsizeTy with | .Tuple fs _ none => fs | _ => []
  let atomHead : TupleHeadLayout := match arcAtomicUsizeTy with | .Tuple _ h none => h | _ => ⟨arcSz8, arcAl8, none⟩
  let ucTupleTy : MiniRust.Ty := match atomFields[0]? with | some (_, t) => t | none => arcUsizeTy
  let ucPointee := pointeeOf (arcFnLocTy fAp apT3)
  let dsz : Size := match (Ty.Int arcOrderingDiscrTy).layout? X86_64 with | some (.Sized s _) => s | _ => arcSz8
  let dal : Align := match (Ty.Int arcOrderingDiscrTy).layout? X86_64 with | some (.Sized _ a) => a | _ => arcAl8
  obtain ⟨pAp, hpAp, hfrAp, hwfAp, hvszAp⟩ := arc_dom_resolve env hpc hdom atomicAsPtrName fAp (by shim_cbv)
  obtain ⟨pUg, hpUg, hfrUg, hwfUg, hvszUg⟩ := arc_dom_resolve env hpc hdom atomicUcGetName fUg (by shim_cbv)
  obtain ⟨pMc, hpMc, hfrMc, hwfMc, hvszMc⟩ := arc_dom_resolve env hpc hdom atomicMutPtrCastName fMc (by shim_cbv)
  obtain ⟨pOp, hpOp, hfrOp, hwfOp, hvszOp⟩ := arc_dom_resolve env hpc hdom atomicSubName fOp (by shim_cbv)
  obtain ⟨pX, hpX, hfrX, hwfX, hvszX⟩ := arc_dom_resolve env hpc hdom atomicXsubName fx (by shim_cbv)
  have hwf := (function_wf_of_initOk arcMonoProg_initOk (by shim_cbv : arcMonoProg.functions.get fetchSubName = some f)).1
  have hcnt_al : arcAl8.isAligned (arcInnerU64Layout.countPtr ptr).addr = true := by
    dsimp only [arcInnerU64Layout, ArcInnerLayout.countPtr, ArcInnerLayout.countPlace, ArcInnerLayout.innerPlace, placeOffset, ThinPointer.widen]
    have hr : arcInnerCountOff.raw = 0 ∨ arcInnerCountOff.raw = 8 := by shim_cbv
    rcases hr with h0 | h8
    · simpa [Size.bytes, h0] using haligned
    · rw [show arcInnerCountOff.bytes = 8 from by simp [Size.bytes, h8]]
      exact std_align_isAligned_add arcAl8 arcAl8 ptr.addr 8 haligned (by dc) (by dc)
  rw [arcRefShrAtomicUsize_eq, arcOrderingTy_eq]
  exact live_fn_spec_atomicUsize_fetchSub_arcDrop_casLoop arc_widePtrWf arcArcN env TermPost
    f fAp fUg fMc fOp fx atomicAsPtrName atomicUcGetName atomicMutPtrCastName atomicSubName atomicXsubName
    (ln 0) (ln 1) (ln 2) (ln 3) t4 t5 t6 t7
    (ln 0) (ln 1) apT2 apT3 (ln 0) (ln 1) ug2 ug3 ug4 ug5 ug6 (ln 0) (ln 1) mc1 mc2
    (ln 0) (ln 1) (ln 2) (ln 3) opT4 opTp opTv (fx.args[0]?.getD dfltLoc) (fx.args[1]?.getD dfltLoc) xCur xPrev xNext
    b0 b1 b3 b5 b6 bu1 bu2 apB0 apB1 apB3 apB5 apB6 apBu1 apBu2 ugB0 mcB0
    opB0 opB1 opBCase opBCall opBAfter opBDead opBRet opSw.2 xBb1 xBb2 xBb3 xBb4 opBu
    (bbAt f b5).statements (bbAt f b6).statements (bbAt fAp apB5).statements (bbAt fAp apB6).statements
    (bbAt fOp opBAfter).statements xValStmts opSw.1 xSw.1 xB0 xB1 xB2 xB3 xB4
    arcAtomicUsizePointee ucPointee atomFields atomHead ucTupleTy arcSz8 dsz arcAl8 dal arcAl8
    arcOrderingVariants arcOrderingDiscrTy arcOrderingDisc arcOrderingSz arcOrderingAl
    ptr arcInnerU64Layout aid cap γ q v P
    (hpc ▸ hwf) (by sc) (by sc) rfl (by dc) (by dc) (by dc) (by dc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    (by rw [← arcOrderingTy_eq]; exact arc_ordering_noSafePtrs) arcAtomicUsizePointee_layout
    (by sc) (by sc) (by sc) (by dc) (by sc) (by sc) (by dc) (by dc) arcInnerCountFit
    (by rw [← arcOrderingTy_eq]; exact checkAbiCompat_arcOrdering) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    pAp pUg pMc pOp pX hpAp hfrAp hwfAp hvszAp (by sc) (by sc) rfl (by dc) (by dc)
    (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    hpUg hfrUg hwfUg hvszUg (by sc) (by sc) rfl (by sc) (by sc) (by sc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    hpMc hfrMc hwfMc hvszMc (by sc) (by sc) rfl (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    hpOp hfrOp hwfOp hvszOp (by sc) (by sc) rfl (by sc) (by dc) (by dc) (by dc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    (by sc) (by dc) (by dc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    hpX hfrX hwfX hvszX (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    (validatableThinSpecialArgs_of_check (by cbv)) (by dc) (by dc) hcnt_al

theorem fetchSubMfn_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (aid : AllocId) (ptr : MrThinPtr) (cap : Nat) (γ : GName) (q : Qp)
    (v : MrValue) (P : MrValue → IProp GF) (haligned : arcAl8.isAligned ptr.addr = true) :
    ⊢@{IProp GF} lfn_spec pc TermPost fetchSubMfn
        (fetchSubSpec (GF := GF) pc aid ptr cap γ q v P) :=
  BI.entails_trans (fetchSubMfn_live_fn_spec pc.env hpc TermPost hdom aid ptr cap γ q v P haligned)
    (lfn_spec_of_live_fn_spec_entails pc TermPost fetchSubMfn (fetchSubSpec pc aid ptr cap γ q v P) _ _)

/-! ### 1F. `atomic::fence(Ordering::Acquire)` (`fenceMfn`, `FD[22]`) -/

arc_def_shim_fn atomicFenceName atomicFenceMfn :=
  let f := fenceMfnFast; let b1 := gotoBb (bbAt f f.start)
  let bCase := ((switchInfo (bbAt f b1)).1.get 2).getD dfltBb
  let bCall := match (bbAt f bCase).terminator with | .Goto nb => nb | _ => bCase
  callCallee (bbAt f bCall)

noncomputable def fenceAcquireSpec {GF : BundledGFunctors} : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = [(.Variant 2 (.Tuple []), arcOrderingTy)]⌝)
  Post := fun _ rv => iprop(⌜rv = unitValue⌝)

theorem fenceMfn_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    ⊢@{IProp GF} live_fn_spec env TermPost fenceMfn
        (fun args => iprop(⌜args = [(.Variant 2 (.Tuple []), arcOrderingTy)]⌝))
        (fun rv => iprop(⌜rv = unitValue⌝)) := by
  rw [fenceMfn_fast_eq]
  let f := fenceMfnFast; let b0 := f.start; let b1 := gotoBb (bbAt f b0)
  let t2 := (slLocs (bbAt f b1).statements)[0]?.getD dfltLoc
  let sw := switchInfo (bbAt f b1); let bCase := (sw.1.get 2).getD dfltBb
  let bCall := match (bbAt f bCase).terminator with | .Goto nb => nb | _ => bCase
  let bAfter := callNextBb (bbAt f bCall); let bu := callUwBb (bbAt f bCall)
  let bArmEnd := gotoBb (bbAt f bAfter)
  let bRet := match (bbAt f bArmEnd).terminator with | .Goto nb => nb | _ => bArmEnd
  let fF := atomicFenceMfn; let fBlk0 := bbAt fF fF.start
  let fValStmts := fBlk0.statements.filter fun | .Validate _ true => true | _ => false
  let dsz : Size := match (Ty.Int arcOrderingDiscrTy).layout? X86_64 with | some (.Sized s _) => s | _ => arcSz8
  let dal : Align := match (Ty.Int arcOrderingDiscrTy).layout? X86_64 with | some (.Sized _ a) => a | _ => arcAl8
  obtain ⟨pF, hpF, hfrF, hwfF, hvszF⟩ := arc_dom_resolve env hpc hdom atomicFenceName fF (by shim_cbv)
  have hwf := (function_wf_of_initOk arcMonoProg_initOk (by shim_cbv : arcMonoProg.functions.get fenceName = some f)).1
  rw [arcOrderingTy_eq]
  exact live_fn_spec_fence_acquire arc_widePtrWf env TermPost f fF atomicFenceName
    (ln 0) (ln 1) t2 b0 b1 bCase bCall bAfter bArmEnd bRet sw.2 bu
    (bbAt f bAfter).statements sw.1
    arcOrderingVariants arcOrderingDiscrTy arcOrderingDisc arcOrderingSz dsz arcOrderingAl dal
    (hpc ▸ hwf) (by shim_cbv) (by shim_cbv) rfl (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by rw [← arcOrderingTy_eq]; exact arc_ordering_noSafePtrs)
    (by shim_cbv) (by dc) (by dc)
    (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv)
    pF hpF hfrF hwfF hvszF (by shim_cbv) (by shim_cbv) (by shim_cbv)
    fValStmts fBlk0 (by shim_cbv) (by shim_cbv) (by shim_cbv) (validatableThinSpecialArgs_of_check (by shim_cbv))

theorem fenceMfn_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr) :
    ⊢@{IProp GF} lfn_spec pc TermPost fenceMfn (fenceAcquireSpec (GF := GF)) := by
  iapply (lfn_spec_of_live_fn_spec pc TermPost fenceMfn fenceAcquireSpec
    (fun args => iprop(⌜args = [(.Variant 2 (.Tuple []), arcOrderingTy)]⌝))
    (fun rv => iprop(⌜rv = unitValue⌝)))
  exact fenceMfn_live_fn_spec pc.env hpc TermPost hdom

/-! ### 1G. `Box::<ArcInner<u64>>::from_raw` (`boxFromRawInnerMfn`, `FD[23]`) -/

arc_def_shim_fn boxFromRawInInnerName boxFromRawInInnerMfn :=
  callCallee (bbAt boxFromRawInnerMfnFast boxFromRawInnerMfnFast.start)

arc_def_shim_fn boxRawNewUnchkInnerName boxRawNewUnchkInnerMfn :=
  callCallee (bbAt boxFromRawInInnerMfn boxFromRawInInnerMfn.start)

arc_def_shim_fn nnNewUnchkInnerName nnNewUnchkInnerMfn :=
  callCallee (bbAt boxRawNewUnchkInnerMfn boxRawNewUnchkInnerMfn.start)

noncomputable def boxFromRawInnerSpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (pc : ProgCtx X86_64) (ptr : MrThinPtr) (ptVal : MrValue) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr (ptr.widen none), arcRawPtrTy)] ∧
      SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ ptr.addr ≠ 0⌝ ∗
    live_place_pts X86_64 pc.env (arcInnerU64Layout.innerPlace ptr) (.own 1) ptVal arcInnerU64Ty ∗
    live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16)
  Post := fun _ rv => iprop(
    ⌜rv = .Ptr (ptr.widen none)⌝ ∗
    live_place_pts X86_64 pc.env (arcInnerU64Layout.innerPlace ptr) (.own 1) ptVal arcInnerU64Ty ∗
    live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16)

theorem boxFromRawInnerMfn_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (ptr : MrThinPtr) (ptVal : MrValue)
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hnz : ptr.addr ≠ 0) (haligned : arcAl8.isAligned ptr.addr = true) :
    let ptPlace := arcInnerU64Layout.innerPlace ptr;
    ⊢@{IProp GF} live_fn_spec env TermPost boxFromRawInnerMfn
        (fun args => iprop(
          ⌜args = [(.Ptr (ptr.widen none), arcRawPtrTy)] ∧
            SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ ptr.addr ≠ 0⌝ ∗
          live_place_pts X86_64 env ptPlace (.own 1) ptVal arcInnerU64Ty ∗
          live_place_inbounds X86_64 ptPlace arcSz16))
        (fun rv => iprop(
          ⌜rv = .Ptr (ptr.widen none)⌝ ∗
          live_place_pts X86_64 env ptPlace (.own 1) ptVal arcInnerU64Ty ∗
          live_place_inbounds X86_64 ptPlace arcSz16)) := by
  intro ptPlace
  rw [boxFromRawInnerMfn_fast_eq]
  let D_box : IProp GF := iprop(live_place_pts X86_64 env ptPlace (.own 1) ptVal arcInnerU64Ty ∗
    live_place_inbounds X86_64 ptPlace arcSz16)
  have hd_box : ∀ tid, D_box ⊢@{IProp GF}
      WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr (ptr.widen none)) arcBoxInnerU64Ty)) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤ {{ _u, D_box }} := by
    intro tid; rw [arcBoxInnerU64_eq]
    exact live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env ptPlace (.own 1)
      ptVal arcInnerU64Ty (.Box arcBoxInnerPointee) arcBoxInnerPointee arcSz16 arcAl8 (by arc_fast_rfl)
      (by rw [arcBoxInnerPointee_layout]; rfl) arc_innerU64_layout
  have hvalid : D_box ⊢@{IProp GF} ptr_valid X86_64 env (ptr.widen none) (.Box arcBoxInnerPointee) := by
    iintro _
    unfold ptr_valid
    isplitr; · (ipureintro; exact hinb)
    isplitr; · (ipureintro; trivial)
    dsimp only [PtrType.safePointee]
    iexists arcSz16, arcAl8; ipureintro
    exact ⟨by rw [arcBoxInnerPointee_layout]; rfl, by rw [arcBoxInnerPointee_layout]; rfl,
      by decide, hnz, haligned, arcBoxInnerPointee_inhabited⟩
  -- 1. `NonNull::<ArcInner<u64>>::new_unchecked` -> `BoxRaw::new_unchecked`
  obtain ⟨pNnu, hpNnu, hfrNnu, hwfNnu, hvszNnu⟩ :=
    arc_dom_resolve env hpc hdom nnNewUnchkInnerName nnNewUnchkInnerMfn (by shim_cbv)
  have hnnu_spec := arc_nnNewUnchk_thin_live_fn_spec (GF := GF) env hpc TermPost hdom
    nnNewUnchkInnerName nnNewUnchkInnerMfn (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) (by shim_cbv) ptr
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
     by shim_cbv, by shim_cbv, by shim_cbv, by shim_cbv, by shim_cbv, by shim_cbv, by shim_cbv, by shim_cbv⟩
  let fBnu := boxRawNewUnchkInnerMfn; let b0_bn := fBnu.start; let sl0_bn := slLocs (bbAt fBnu b0_bn).statements
  let t2_bn := sl0_bn[0]?.getD dfltLoc; let t3_bn := sl0_bn[1]?.getD dfltLoc
  let b3_bn := callNextBb (bbAt fBnu b0_bn); let b2_bn := (callUwBb (bbAt fBnu b0_bn)).getD dfltBb
  let b1_bn := gotoBb (bbAt fBnu b3_bn); let t4_bn := (slLocs (bbAt fBnu b1_bn).statements)[0]?.getD dfltLoc
  let boxRawTy := arcFnLocTy fBnu (ln 0); let pdTy := arcFnLocTy fBnu t4_bn
  let hdLay_br : TupleHeadLayout := match boxRawTy with | .Tuple _ h none => h | _ => ⟨arcSz8, arcAl8, none⟩
  let pdHead : TupleHeadLayout := match pdTy with | .Tuple _ h none => h | _ => ⟨arcSz0, arcAl1, none⟩
  let off_br : Offset := match boxRawTy with | .Tuple (_ :: (o1, _) :: _) _ none => o1 | _ => arcSz8
  obtain ⟨pBnu, hpBnu, hfrBnu, hwfBnu, hvszBnu⟩ :=
    arc_dom_resolve env hpc hdom boxRawNewUnchkInnerName fBnu (by shim_cbv)
  have hbnu_spec : ⊢@{IProp GF} live_fn_spec env TermPost fBnu
      (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), .Ptr (.Raw .None))] ∧
        SpecInt.inBounds (ptr.widen none).thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
        (ptr.widen none).thin_pointer.addr ≠ 0⌝))
      (fun rv => iprop(⌜rv = .Tuple [.Ptr (ptr.widen none), .Tuple []]⌝)) :=
    BI.entails_trans hnnu_spec (live_fn_spec_box_new_unchecked arc_widePtrWf env TermPost fBnu nnNewUnchkInnerMfn
      nnNewUnchkInnerName (ln 0) (ln 1) t2_bn t3_bn t4_bn (ln 1) b0_bn b1_bn b2_bn b3_bn
      boxRawTy pdTy hdLay_br pdHead off_br (bbAt fBnu b3_bn).statements ptr
      (by sc) (by sc) (by sc) hwfBnu (by sc) (by sc) rfl (by dc)
      (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
      pNnu hpNnu hfrNnu hwfNnu hvszNnu (by sc) (by sc) (by sc) (by sc))
  let fFri := boxFromRawInInnerMfn; let b0_fi := fFri.start; let sl0_fi := slLocs (bbAt fFri b0_fi).statements
  let t3_fi := sl0_fi[0]?.getD dfltLoc; let t4_fi := sl0_fi[1]?.getD dfltLoc
  let b5_fi := callNextBb (bbAt fFri b0_fi); let b4_fi := (callUwBb (bbAt fFri b0_fi)).getD dfltBb
  let b1_fi := gotoBb (bbAt fFri b5_fi); let sl1_fi := slLocs (bbAt fFri b1_fi).statements
  let t5_fi := sl1_fi[0]?.getD dfltLoc; let ptrTmp_fi := sl1_fi[1]?.getD dfltLoc; let extraTmp_fi := sl1_fi[2]?.getD dfltLoc
  let allocTy := arcFnLocTy fFri (ln 2); let allocHead : TupleHeadLayout := match allocTy with | .Tuple _ h none => h | _ => ⟨arcSz0, arcAl1, none⟩
  obtain ⟨pFri, hpFri, hfrFri, hwfFri, hvszFri⟩ := arc_dom_resolve env hpc hdom boxFromRawInInnerName fFri (by sc)
  have hcompat_br : checkAbiCompatibility boxRawTy boxRawTy = .ret true := by rw [checkAbiCompatibility.eq_def]; cbv
  have hcompat_al : checkAbiCompatibility allocTy allocTy = .ret true := by rw [checkAbiCompatibility.eq_def]; cbv
  have hfri_spec := BI.entails_trans hbnu_spec (live_fn_spec_box_from_raw_in arc_widePtrWf env TermPost fFri fBnu boxRawNewUnchkInnerName
    (ln 0) (ln 1) (ln 2) t3_fi t4_fi t5_fi ptrTmp_fi extraTmp_fi (ln 1) b0_fi b1_fi b4_fi b5_fi
    arcBoxInnerU64Ty boxRawTy pdTy allocTy hdLay_br pdHead off_br arcBoxInnerPointee (bbAt fFri b5_fi).statements (ptr.widen none) (.Tuple []) D_box
    arcBoxInnerU64_eq (by sc) rfl (by sc) (by sc) (by cbv) (by cbv) (by cbv) (by cbv) (by dc) hwfFri (by sc) (by sc) rfl (by dc)
    (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    pBnu hpBnu hfrBnu hwfBnu hvszBnu (by sc) (by sc) (by sc) (by sc) hcompat_br hvalid hd_box)
  let f := boxFromRawInnerMfnFast; let b0 := f.start; let sl0 := slLocs (bbAt f b0).statements
  let t2 := sl0[0]?.getD dfltLoc; let t3 := sl0[1]?.getD dfltLoc
  let b3 := callNextBb (bbAt f b0); let b2 := (callUwBb (bbAt f b0)).getD dfltBb; let b1 := gotoBb (bbAt f b3)
  have hwf := (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get boxFromRawInnerName = some f)).1
  exact BI.entails_trans hfri_spec (std_live_fn_spec_boxFromRaw arc_widePtrWf env TermPost f fFri boxFromRawInInnerName
    (ln 0) (ln 1) t2 t3 (ln 1) (ln 2) b0 b1 b2 b3 arcBoxInnerU64Ty allocTy allocHead arcBoxInnerPointee (bbAt f b3).statements (ptr.widen none) D_box
    arcBoxInnerU64_eq (by sc) (by sc) (by cbv) (hpc ▸ hwf) (by sc) (by sc) rfl (by dc)
    (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    pFri hpFri hfrFri hwfFri hvszFri (by sc) (by sc) (by sc) (by sc) (by sc) hcompat_al hd_box)

theorem boxFromRawInnerMfn_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (ptr : MrThinPtr) (ptVal : MrValue) (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hnz : ptr.addr ≠ 0) (haligned : arcAl8.isAligned ptr.addr = true) :
    ⊢@{IProp GF} lfn_spec pc TermPost boxFromRawInnerMfn (boxFromRawInnerSpec (GF := GF) pc ptr ptVal) :=
  BI.entails_trans (boxFromRawInnerMfn_live_fn_spec pc.env hpc TermPost hdom ptr ptVal hinb hnz haligned)
    (lfn_spec_of_live_fn_spec_entails pc TermPost boxFromRawInnerMfn (boxFromRawInnerSpec pc ptr ptVal) _ _)

/-! ### 1H. `Box<ArcInner<u64>>::DropGlue` (`boxDropGlueInnerMfn`, `FD[48]`) -/

arc_def_shim_fn boxDropInnerName boxDropInnerMfn :=
  let f := boxDropGlueInnerMfnFast; callCallee (bbAt f (gotoBb (bbAt f (gotoBb (bbAt f f.start)))))
arc_def_shim_fn boxedAsPtrInnerName boxedAsPtrInnerMfn := callCallee (bbAt boxDropInnerMfn boxDropInnerMfn.start)
arc_def_shim_fn nnAsPtrInnerName nnAsPtrInnerMfn := callCallee (bbAt boxedAsPtrInnerMfn boxedAsPtrInnerMfn.start)
arc_def_shim_fn layoutForValRawInnerName layoutForValRawInnerMfn :=
  let f := boxDropInnerMfn; callCallee (bbAt f (gotoBb (bbAt f (callNextBb (bbAt f f.start)))))
arc_def_shim_fn sizeOfValRawInnerName sizeOfValRawInnerMfn := callCallee (bbAt layoutForValRawInnerMfn layoutForValRawInnerMfn.start)
arc_def_shim_fn intrSizeOfValInnerName intrSizeOfValInnerMfn := callCallee (bbAt sizeOfValRawInnerMfn sizeOfValRawInnerMfn.start)
arc_def_shim_fn alignOfValRawWrapInnerName alignOfValRawWrapInnerMfn :=
  let f := layoutForValRawInnerMfn; callCallee (bbAt f (gotoBb (bbAt f (callNextBb (bbAt f f.start)))))
arc_def_shim_fn alignOfValRawInnerName alignOfValRawInnerMfn := callCallee (bbAt alignOfValRawWrapInnerMfn alignOfValRawWrapInnerMfn.start)
arc_def_shim_fn intrAlignOfValInnerName intrAlignOfValInnerMfn := callCallee (bbAt alignOfValRawInnerMfn alignOfValRawInnerMfn.start)
arc_def_shim_fn alignNewUnchkName alignNewUnchkMfn :=
  let f := alignOfValRawWrapInnerMfn; callCallee (bbAt f (gotoBb (bbAt f (callNextBb (bbAt f f.start)))))
arc_def_shim_fn fromSizeAlignmentUnchkName fromSizeAlignmentUnchkMfn :=
  let f := layoutForValRawInnerMfn; let b1 := gotoBb (bbAt f (callNextBb (bbAt f f.start))); callCallee (bbAt f (gotoBb (bbAt f (callNextBb (bbAt f b1)))))
arc_def_shim_fn fromSizeAlignmentPrechkName fromSizeAlignmentPrechkMfn :=
  callCallee (bbAt fromSizeAlignmentUnchkMfn (switchInfo (bbAt fromSizeAlignmentUnchkMfn fromSizeAlignmentUnchkMfn.start)).2)
arc_def_shim_fn isSizeAlignmentValidOutName isSizeAlignmentValidOutMfn := callCallee (bbAt fromSizeAlignmentPrechkMfn fromSizeAlignmentPrechkMfn.start)
arc_def_shim_fn maxSizeForAlignOutName maxSizeForAlignOutMfn := callCallee (bbAt isSizeAlignmentValidOutMfn isSizeAlignmentValidOutMfn.start)

arc_norm_bb bd_b0 := boxDropInnerMfn.start
arc_norm_bb bd_w1 := callNextBb (bbAt boxDropInnerMfn bd_b0)
arc_norm_bb bd_bAsPtr := gotoBb (bbAt boxDropInnerMfn bd_w1)
arc_norm_bb bd_w2 := callNextBb (bbAt boxDropInnerMfn bd_bAsPtr)
arc_norm_bb bd_bLay := gotoBb (bbAt boxDropInnerMfn bd_w2)
arc_norm_bb bd_w3 := callNextBb (bbAt boxDropInnerMfn bd_bLay)
arc_norm_bb bd_bSize := gotoBb (bbAt boxDropInnerMfn bd_w3)
arc_norm_bb bd_bLoop := gotoBb (bbAt boxDropInnerMfn bd_bSize)
arc_norm_bb bd_bZst := ((switchInfo (bbAt boxDropInnerMfn bd_bLoop)).1.get 0).getD dfltBb
arc_norm_bb bd_bNz := (switchInfo (bbAt boxDropInnerMfn bd_bLoop)).2
arc_norm_bb boxDrop_bJoin := gotoBb (bbAt boxDropInnerMfn bd_bNz)
arc_def_shim_fn boxedCastInnerName boxedCastInnerMfn := callCallee (bbAt boxDropInnerMfn boxDrop_bJoin)
arc_def_shim_fn nnCastInnerToU8Name nnCastInnerToU8Mfn := callCallee (bbAt boxedCastInnerMfn boxedCastInnerMfn.start)
arc_norm_bb bd_w4 := callNextBb (bbAt boxDropInnerMfn boxDrop_bJoin)
arc_norm_bb bd_bCast := gotoBb (bbAt boxDropInnerMfn bd_w4)
arc_def_shim_fn boxedFromU8Name boxedFromU8Mfn := callCallee (bbAt boxDropInnerMfn bd_bCast)
arc_def_shim_fn boxedAsNnPtrU8Name boxedAsNnPtrU8Mfn := callCallee (bbAt boxedFromU8Mfn boxedFromU8Mfn.start)
arc_norm_bb bd_w5 := callNextBb (bbAt boxDropInnerMfn bd_bCast)
arc_norm_bb bd_bFrom := gotoBb (bbAt boxDropInnerMfn bd_w5)
arc_def_shim_fn globalDeallocName globalDeallocMfn := callCallee (bbAt boxDropInnerMfn bd_bFrom)
arc_norm_bb bd_w6 := callNextBb (bbAt boxDropInnerMfn bd_bFrom)
arc_norm_bb bd_bDealloc := gotoBb (bbAt boxDropInnerMfn bd_w6)
arc_norm_bb bd_bRet := gotoBb (bbAt boxDropInnerMfn bd_bDealloc)

arc_def_shim_fn deallocImplName deallocImplMfn := callCallee (bbAt globalDeallocMfn globalDeallocMfn.start)
arc_def_shim_fn deallocImplRtName deallocImplRtMfn := callCallee (bbAt deallocImplMfn deallocImplMfn.start)
arc_def_shim_fn deallocNonnullName deallocNonnullMfn :=
  let f := deallocImplRtMfn; let bLoopHead := gotoBb (bbAt f (gotoBb (bbAt f (callNextBb (bbAt f f.start)))))
  let sw := switchInfo (bbAt f bLoopHead); callCallee (bbAt f (gotoBb (bbAt f ((sw.1.get 1).getD sw.2))))
arc_def_shim_fn deallocLayoutAlignName deallocLayoutAlignMfn :=
  let f := deallocNonnullMfn; callCallee (bbAt f (gotoBb (bbAt f (callNextBb (bbAt f f.start)))))
arc_def_shim_fn rustDeallocName rustDeallocMfn :=
  let f := deallocNonnullMfn; let b1 := gotoBb (bbAt f (callNextBb (bbAt f f.start))); callCallee (bbAt f (gotoBb (bbAt f (callNextBb (bbAt f b1)))))
arc_norm_bbs fsao_bb fromSizeAlignmentUnchkMfn [0, 1, 6, 3, 5]

private theorem arc_fromSizeAlignmentUnchk_bb6_tail {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (callers : List (StackFrame (BasicMem X86_64))) (caller_fr : StackFrame (BasicMem X86_64))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : MrThinPtr) (up : SpecList MrThinPtr)
    (locs goal_locs : SpecMap LocalName MrThinPtr) (ret_ptr p1 p2 pt3 pt4 pt5 pt6 pt9 : MrThinPtr) (id0 id1 id2 id3 id4 id5 id6 id9 : AllocId)
    (hlive : LiveLocals (ln 3) locs [(ln 6, pt6), (ln 5, pt5), (ln 4, pt4), (ln 9, pt9), (ln 3, pt3), (ln 0, ret_ptr), (ln 1, p1), (ln 2, p2)])
    (hlocs : locs = goal_locs) (hprov0 : ret_ptr.provenance = some (id0, ())) (hprov1 : p1.provenance = some (id1, ()))
    (hprov2 : p2.provenance = some (id2, ())) (hprov3 : pt3.provenance = some (id3, ())) (hprov4 : pt4.provenance = some (id4, ()))
    (hprov5 : pt5.provenance = some (id5, ())) (hprov6 : pt6.provenance = some (id6, ())) (hprov9 : pt9.provenance = some (id9, ())) :
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr arcSz16 arcAl8 -∗ live_place_pts_uninit X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) stdLayoutTy -∗
    stackSlotTok X86_64 id1 .Stack p1.addr arcSz8 arcAl8 -∗ live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } (.own 1) (.Int 16) u64Ty -∗
    stackSlotTok X86_64 id2 .Stack p2.addr arcSz8 arcAl8 -∗ live_place_pts X86_64 env { ptr := p2.widen none, aligned := true } (.own 1) (stdAlignVal 8) stdAlignTy -∗
    stackSlotTok X86_64 id3 .Stack pt3.addr (Size.fromBytesConst 1) Align.ONE -∗ live_place_pts X86_64 env { ptr := pt3.widen none, aligned := true } (.own 1) (.Bool true) .Bool -∗
    stackSlotTok X86_64 id4 .Stack pt4.addr Size.ZERO Align.ONE -∗ live_place_pts X86_64 env { ptr := pt4.widen none, aligned := true } (.own 1) unitValue MiniRust.unitTy -∗
    stackSlotTok X86_64 id5 .Stack pt5.addr arcSz8 arcAl8 -∗ live_place_pts_uninit X86_64 env { ptr := pt5.widen none, aligned := true } (.own 1) u64Ty -∗
    stackSlotTok X86_64 id6 .Stack pt6.addr arcSz8 arcAl8 -∗ live_place_pts_uninit X86_64 env { ptr := pt6.widen none, aligned := true } (.own 1) stdAlignTy -∗
    stackSlotTok X86_64 id9 .Stack pt9.addr (Size.fromBytesConst 1) Align.ONE -∗ live_place_pts X86_64 env { ptr := pt9.widen none, aligned := true } (.own 1) (.Bool true) .Bool -∗
    live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdLayoutTy -∗
    (∀ ret_val caller_th', ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
      ⌜ret_val = stdLayoutVal 16 8⌝ -∗ live_place_pts X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdLayoutTy -∗
      threadWP env TermPost tid caller_th') -∗
    cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++
          [{ func := fromSizeAlignmentUnchkMfn, locals := goal_locs, next_block := { raw := mkName 6 },
             stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr, next_stmt := 0, extra := () }],
        state := .Enabled, unwind_payloads := up } := by
  subst hlocs
  have hwf := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get fromSizeAlignmentUnchkName = some fromSizeAlignmentUnchkMfn)).1
  have hf0 : fromSizeAlignmentUnchkMfn.locals.get (ln 0) = some stdLayoutTy := (by sc); have hf1 : fromSizeAlignmentUnchkMfn.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : fromSizeAlignmentUnchkMfn.locals.get (ln 2) = some stdAlignTy := (by sc); have hf3 : fromSizeAlignmentUnchkMfn.locals.get (ln 3) = some .Bool := rfl
  have hf4 : fromSizeAlignmentUnchkMfn.locals.get (ln 4) = some MiniRust.unitTy := rfl; have hf5 : fromSizeAlignmentUnchkMfn.locals.get (ln 5) = some u64Ty := rfl
  have hf6 : fromSizeAlignmentUnchkMfn.locals.get (ln 6) = some stdAlignTy := (by sc); have hf7 : fromSizeAlignmentUnchkMfn.locals.get (ln 7) = some u64Ty := rfl
  have hf8 : fromSizeAlignmentUnchkMfn.locals.get (ln 8) = some stdAlignTy := (by sc); have hf9 : fromSizeAlignmentUnchkMfn.locals.get (ln 9) = some .Bool := rfl
  have hwf_lay := (Function.wf_locals_get hwf hf0).1; have hwf_u64 := (Function.wf_locals_get hwf hf1).1
  have hwf_al := (Function.wf_locals_get hwf hf2).1; have hwf_u := (Function.wf_locals_get hwf hf4).1
  have hlay_lay : stdLayoutTy.layout? X86_64 = some (.Sized arcSz16 arcAl8) := stdLayoutTy_layout? X86_64
  have hlay_u64 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
  have hlay_al : stdAlignTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := stdAlignTy_layout? X86_64
  have hlay_b : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay_u : MiniRust.unitTy.layout? X86_64 = some (.Sized Size.ZERO Align.ONE) := rfl
  have hsz8 : Target.validSize X86_64 arcSz8 = true := by dc
  have hval_tup : val_valid (GF := GF) X86_64 env (.Int 16) u64Ty ∗ val_valid (GF := GF) X86_64 env (stdAlignVal 8) stdAlignTy ⊢
      val_valid (GF := GF) X86_64 env (stdLayoutVal 16 8) stdLayoutTy := by
    iintro ⟨_, _⟩; iapply (stdLayoutTy_val_valid env (by dc) isValidStdAlign_eight); itrivial
  have hbb6 : fromSizeAlignmentUnchkMfn.blocks.get (cacheBb 6) = some fsao_bb6 := (by sc); have hbb3 : fromSizeAlignmentUnchkMfn.blocks.get (cacheBb 3) = some fsao_bb3 := by sc
  have hbb5 : fromSizeAlignmentUnchkMfn.blocks.get (cacheBb 5) = some fsao_bb5 := (by sc); have hret_f : fromSizeAlignmentUnchkMfn.ret = ln 0 := rfl
  let t3 := ln 3; let t4 := ln 4; let t5 := ln 5; let t6 := ln 6; let t7 := ln 7; let t8 := ln 8; let t9 := ln 9
  have hge7 : compare (ln 3) t7 ≠ .gt := (by dc); have hge8 : compare (ln 3) t8 ≠ .gt := by dc
  have hne09 : ln 0 ≠ t9 := (by dc); have hne39 : t3 ≠ t9 := by dc
  have hne07 : ln 0 ≠ t7 := (by dc); have hne17 : ln 1 ≠ t7 := (by dc); have hne27 : ln 2 ≠ t7 := (by dc); have hne79 : t7 ≠ t9 := by dc
  have hne08 : ln 0 ≠ t8 := (by dc); have hne18 : ln 1 ≠ t8 := (by dc); have hne28 : ln 2 ≠ t8 := (by dc); have hne78 : t7 ≠ t8 := (by dc); have hne89 : t8 ≠ t9 := by dc
  iintro Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Hp4 Htok5 Hun5 Htok6 Hun6 Htok9 Hp9 Hdst Hcont
  std_opt_val_goto arc_widePtrWf hlive hwf_u Hp4 arc_unit_noSafePtrs at hbb6, hf4, (by sc); arc_dsimp_fr
  arc_sd_un_hb hlive Htok6 Hun6 at t6 with hbb3, hf6; arc_dsimp_fr
  arc_sd_un_hb hlive Htok5 Hun5 at t5 with hbb3, hf5; arc_dsimp_fr
  arc_sd_hb hlive Htok4 Hp4 at t4 with hbb3, hf4; arc_dsimp_fr
  std_goto_hb hbb3; arc_dsimp_fr
  arc_sd_hb hlive Htok3 Hp3 at t3 with hbb5, hf3; arc_dsimp_fr
  arc_sl_hl hlive pt7 id7 hprov7 Htok7 Hun7 at t7 with hbb5, hf7, hsz8; arc_dsimp_fr
  std_load_un_hb arc_widePtrWf hlive Hun7 Hp1 Hp7 with hbb5, hf7, hf1, hwf_u64, arc_u64_noSafePtrs; arc_dsimp_fr
  arc_sl_hl hlive pt8 id8 hprov8 Htok8 Hun8 at t8 with hbb5, hf8, hsz8; arc_dsimp_fr
  std_load_un_hb arc_widePtrWf hlive Hun8 Hp2 Hp8 with hbb5, hf8, hf2, hwf_al, stdAlignTy_hasNoSafePtrs; arc_dsimp_fr
  iapply (std_live_wp_assign_tuple2_uninit arc_widePtrWf)
  { exact hbb5 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hf7 }; { exact hlive.get (by live_mem) }; { exact hf8 }; { exact hlive.get (by live_mem) }
  { exact hwf_lay }; { exact hwf_u64 }; { exact hwf_al }; { exact arc_u64_noSafePtrs }; { exact stdAlignTy_hasNoSafePtrs }; { exact hval_tup }
  inext; isplitl [Hun0]; { iapply (arc_iprop_cast _ _ (by sc)) $$ Hun0 }; isplitl [Hp7]; { iexact Hp7 }; isplitl [Hp8]; { iexact Hp8 }; iintro Hp0 Hp7 Hp8; arc_dsimp_fr
  arc_sd_hb hlive Htok8 Hp8 at t8 with hbb5, hf8; arc_dsimp_fr
  arc_sd_hb hlive Htok7 Hp7 at t7 with hbb5, hf7; arc_dsimp_fr
  iapply (std_return_fn_2_with1 arc_widePtrWf (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (tex := t9) (ret_ty := stdLayoutTy) (ty1 := u64Ty) (ty2 := stdAlignTy) (tyex := .Bool)
    (ret_val := .Tuple [.Int 16, stdAlignVal 8]) (v1 := .Int 16) (v2 := stdAlignVal 8) (vex := .Bool true)
    (Post := fun rv => iprop(⌜rv = stdLayoutVal 16 8⌝)))
  { rfl }; { exact hbb5 }; { rfl }; { rfl }; { exact hret_f }; { dc }; { dc }; { exact hne09 }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hf9 }; { exact hprov0 }; { exact hprov1 }; { exact hprov2 }; { exact hprov9 }
  { exact hlay_lay }; { exact hlay_u64 }; { exact hlay_al }; { exact hlay_b }; { exact hwf_lay }; { exact stdLayoutTy_hasNoSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iapply (arc_iprop_cast _ _ (by sc)) $$ Hp0 }; isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }; isplitl [Htok9]; { iexact Htok9 }; isplitl [Hp9]; { iexact Hp9 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }; ipureintro; rfl

private theorem arc_fromSizeAlignmentUnchk_ubTrue {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    live_fn_spec env TermPost fromSizeAlignmentPrechkMfn
        (fun args => iprop(⌜args = [(.Int 16, u64Ty), (stdAlignVal 8, stdAlignTy)]⌝))
        (fun rv => iprop(⌜rv = unitValue⌝)) ⊢@{IProp GF}
      live_fn_spec env TermPost fromSizeAlignmentUnchkMfn
        (fun args => iprop(⌜args = [(.Int 16, u64Ty), (stdAlignVal 8, stdAlignTy)]⌝))
        (fun rv => iprop(⌜rv = stdLayoutVal 16 8⌝)) := by
  obtain ⟨pPc, hpPc, hfrPc, hwfPc, hvszPc⟩ := arc_dom_resolve env hpc hdom fromSizeAlignmentPrechkName fromSizeAlignmentPrechkMfn (by sc)
  have hwf := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get fromSizeAlignmentUnchkName = some fromSizeAlignmentUnchkMfn)).1
  have hf0 : fromSizeAlignmentUnchkMfn.locals.get (ln 0) = some stdLayoutTy := (by sc); have hf1 : fromSizeAlignmentUnchkMfn.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : fromSizeAlignmentUnchkMfn.locals.get (ln 2) = some stdAlignTy := (by sc); have hf3 : fromSizeAlignmentUnchkMfn.locals.get (ln 3) = some .Bool := rfl
  have hf4 : fromSizeAlignmentUnchkMfn.locals.get (ln 4) = some MiniRust.unitTy := rfl; have hf5 : fromSizeAlignmentUnchkMfn.locals.get (ln 5) = some u64Ty := rfl
  have hf6 : fromSizeAlignmentUnchkMfn.locals.get (ln 6) = some stdAlignTy := (by sc); have hf9 : fromSizeAlignmentUnchkMfn.locals.get (ln 9) = some .Bool := rfl
  have hwf_u64 := (Function.wf_locals_get hwf hf1).1; have hwf_al := (Function.wf_locals_get hwf hf2).1; have hwf_b := (Function.wf_locals_get hwf hf3).1
  have hlay_lay : stdLayoutTy.layout? X86_64 = some (.Sized arcSz16 arcAl8) := stdLayoutTy_layout? X86_64
  have hlay_u64 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
  have hlay_al : stdAlignTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := stdAlignTy_layout? X86_64
  have hlay_b : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay_u : MiniRust.unitTy.layout? X86_64 = some (.Sized Size.ZERO Align.ONE) := rfl
  have hsz1 : Target.validSize X86_64 (Size.fromBytesConst 1) = true := (by dc); have hsz0 : Target.validSize X86_64 Size.ZERO = true := by dc
  have hsz8 : Target.validSize X86_64 arcSz8 = true := by dc
  have hbb0 : fromSizeAlignmentUnchkMfn.blocks.get (cacheBb 0) = some fsao_bb0 := (by sc); have hbb1 : fromSizeAlignmentUnchkMfn.blocks.get (cacheBb 1) = some fsao_bb1 := by sc
  have hret_f : fromSizeAlignmentUnchkMfn.ret = ln 0 := rfl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_2 env TermPost fromSizeAlignmentUnchkMfn (ln 3) (ln 1) (ln 2) stdLayoutTy u64Ty stdAlignTy
    arcSz16 arcSz8 arcSz8 arcAl8 arcAl8 arcAl8 _ _
    rfl hf0 hf1 hf2 (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) hlay_lay hlay_u64 hlay_al ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2 fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨⟨#Hpc_fn, %harg⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; dsimp only [fr]; rw [hret_f] at hlive
  let t3 := ln 3; let t4 := ln 4; let t5 := ln 5; let t6 := ln 6; let t9 := ln 9
  have hge3 : compare (ln 3) t3 ≠ .gt := (by dc); have hge9 : compare (ln 3) t9 ≠ .gt := (by dc); have hge4 : compare (ln 3) t4 ≠ .gt := by dc
  have hge5 : compare (ln 3) t5 ≠ .gt := (by dc); have hge6 : compare (ln 3) t6 ≠ .gt := by dc
  have hne03 : ln 0 ≠ t3 := (by dc); have hne13 : ln 1 ≠ t3 := (by dc); have hne23 : ln 2 ≠ t3 := by dc
  have hne09 : ln 0 ≠ t9 := (by dc); have hne19 : ln 1 ≠ t9 := (by dc); have hne29 : ln 2 ≠ t9 := (by dc); have hne39 : t3 ≠ t9 := by dc
  have hne04 : ln 0 ≠ t4 := (by dc); have hne14 : ln 1 ≠ t4 := (by dc); have hne24 : ln 2 ≠ t4 := (by dc); have hne34 : t3 ≠ t4 := (by dc); have hne49 : t4 ≠ t9 := by dc
  have hne05 : ln 0 ≠ t5 := (by dc); have hne15 : ln 1 ≠ t5 := (by dc); have hne25 : ln 2 ≠ t5 := (by dc); have hne35 : t3 ≠ t5 := (by dc); have hne45 : t4 ≠ t5 := (by dc); have hne59 : t5 ≠ t9 := by dc
  have hne06 : ln 0 ≠ t6 := (by dc); have hne16 : ln 1 ≠ t6 := (by dc); have hne26 : ln 2 ≠ t6 := (by dc); have hne36 : t3 ≠ t6 := (by dc); have hne46 : t4 ≠ t6 := (by dc); have hne56 : t5 ≠ t6 := (by dc); have hne69 : t6 ≠ t9 := by dc
  std_val_hb arc_widePtrWf hlive hwf_u64 Hp1 arc_u64_noSafePtrs at hbb0, hf1
  std_val_hb arc_widePtrWf hlive hwf_al Hp2 stdAlignTy_hasNoSafePtrs at hbb0, hf2; arc_dsimp_fr
  arc_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hsz1
  arc_sl_hl hlive pt9 id9 hprov9 Htok9 Hun9 at t9 with hbb0, hf9, hsz1; arc_dsimp_fr
  iapply (std_live_wp_assign_const_bool_uninit arc_widePtrWf)
  { exact hbb0 }; { rfl }; { rfl }; { exact hf9 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hun9]; { iexact Hun9 }; iintro Hp9; arc_dsimp_fr
  std_load_un_hb arc_widePtrWf hlive Hun3 Hp9 Hp3 with hbb0, hf3, hf9, hwf_b, arc_bool_noSafePtrs; arc_dsimp_fr
  iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hp3]; { iexact Hp3 }; isplitr; { itrivial }; iintro Hp3 _; arc_dsimp_fr
  arc_sl_hl hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb1, hf4, hsz0
  arc_sl_hl hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb1, hf5, hsz8; arc_dsimp_fr
  std_load_un_hb arc_widePtrWf hlive Hun5 Hp1 Hp5 with hbb1, hf5, hf1, hwf_u64, arc_u64_noSafePtrs; arc_dsimp_fr
  arc_sl_hl hlive pt6 id6 hprov6 Htok6 Hun6 at t6 with hbb1, hf6, hsz8; arc_dsimp_fr
  std_load_un_hb arc_widePtrWf hlive Hun6 Hp2 Hp6 with hbb1, hf6, hf2, hwf_al, stdAlignTy_hasNoSafePtrs; arc_dsimp_fr
  iapply (std_live_wp_call_2 arc_widePtrWf
    (Pre := fun args => iprop(⌜args = [(.Int 16, u64Ty), (stdAlignVal 8, stdAlignTy)]⌝))
    (Post := fun rv => iprop(⌜rv = unitValue⌝)))
  { exact hbb1 }; { rfl }; { rfl }
  { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hwf_u64 }; { exact arc_u64_noSafePtrs }
  { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hwf_al }; { exact stdAlignTy_hasNoSafePtrs }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hpPc }; { exact hfrPc }; { exact hwfPc }; { exact hvszPc }
  { rfl }; { rfl }; { exact std_abi_self_unit }; { rfl }; { rfl }; { sc }; { exact std_abi_self_u64 }; { exact std_abi_self_align }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hp5]; { iexact Hp5 }; isplitl [Hp6]; { iexact Hp6 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact Hpc_fn }
  iintro %rv4 %hrv4 _ Hp4 Hun5 Hun6; subst hrv4; arc_dsimp_fr
  iapply (arc_fromSizeAlignmentUnchk_bb6_tail env hpc TermPost tid callers caller_fr nb ub caller_ret_ptr up
    _ _ ret_ptr p1 p2 pt3 pt4 pt5 pt6 pt9 id0 id1 id2 id3 id4 id5 id6 id9
    hlive rfl hprov0 hprov1 hprov2 hprov3 hprov4 hprov5 hprov6 hprov9) $$
    Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Hp4 Htok5 Hun5 Htok6 Hun6 Htok9 Hp9 Hdst Hcont

arc_def_shim_fn addOverflowOutName addOverflowOutMfn := callCallee (bbAt maxSizeForAlignOutMfn (cacheBb 7))
arc_def_shim_fn alignAsUsizeOutName alignAsUsizeOutMfn := callCallee (bbAt maxSizeForAlignOutMfn (cacheBb 3))
arc_def_shim_fn alignAsNonZeroOutName alignAsNonZeroOutMfn := callCallee (bbAt alignAsUsizeOutMfn (cacheBb 0))
arc_def_shim_fn nonZeroGetUsizeOutName nonZeroGetUsizeOutMfn :=
  callCallee (bbAt alignAsUsizeOutMfn (gotoBb (bbAt alignAsUsizeOutMfn (callNextBb (bbAt alignAsUsizeOutMfn (cacheBb 0))))))
arc_norm_bb alignAsUsizeOut_w1 := callNextBb (bbAt alignAsUsizeOutMfn alignAsUsizeOutMfn.start)
arc_norm_bb alignAsUsizeOut_b1 := gotoBb (bbAt alignAsUsizeOutMfn alignAsUsizeOut_w1)
arc_norm_bb alignAsUsizeOut_w2 := callNextBb (bbAt alignAsUsizeOutMfn alignAsUsizeOut_b1)
arc_norm_bb alignAsUsizeOut_b2 := gotoBb (bbAt alignAsUsizeOutMfn alignAsUsizeOut_w2)
arc_norm_bbs msao_bb maxSizeForAlignOutMfn [0, 7, 8, 1, 3, 10, 5]

private theorem shims_wpi_evalPlace_local {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64)) (up : SpecList MrThinPtr)
    (loc : LocalName) (ty : MiniRust.Ty) (ptr : MrThinPtr) (hfty : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some ptr) :
    ⊢@{IProp GF} WPi embedLangStep tid (ExceptT.run (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem X86_64)).evalPlaceLang env (.Local loc))) @>
      langH X86_64 (threadWP env TermPost) NoErrPost; ⊤ {{ res, iprop(⌜res = (({ ptr := ptr.widen none, aligned := true }, ty), { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝) }} := by
  iapply (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env loc fr ty ptr (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hloc); itrivial

private theorem shims_assign_unOp_local_uninit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF) (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList MrThinPtr) (blk : BasicBlock) (dst src : LocalName) (op : MiniRust.UnOp) (srcTy dstTy : MiniRust.Ty)
    (srcVal outVal : MrValue) (dst_ptr src_ptr : MrThinPtr) (dq : DFrac)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp op (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some dstTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some srcTy) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : dstTy.Wf X86_64 env.prog) (hwf_src : srcTy.Wf X86_64 env.prog) (hno_src : srcTy.hasNoSafePtrs = true)
    (heval : (env.evalUnOpLang op (srcVal, srcTy)).run = .ret (.ok (outVal, dstTy))) (hvalid : ⊢@{IProp GF} val_valid X86_64 env outVal dstTy) :
    ▷ (live_place_pts_uninit X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dstTy ∗
      live_place_pts X86_64 env { ptr := src_ptr.widen none, aligned := true } dq srcVal srcTy ∗
      (live_place_pts X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) outVal dstTy -∗
        live_place_pts X86_64 env { ptr := src_ptr.widen none, aligned := true } dq srcVal srcTy -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp op (.Load (.Local src))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩; let th : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hpl := shims_wpi_evalPlace_local env TermPost tid callers fr up dst dstTy dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; rw [Thread.evalValueLang.eq_def]; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (th.evalValueLang env (.Load (.Local src))))
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid th env fr src srcTy src_ptr dq srcVal (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hno_src $$ Hsrc
  iapply IrisITree.wpi_wand $$ Hld; iintro %res1 ⟨%hres1, Hsrc'⟩; subst hres1; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (env.evalUnOpLang op (srcVal, srcTy)))
  have hpure : embedLangStep tid (env.evalUnOpLang op (srcVal, srcTy)).run = embedLangStep tid (ExceptT.run (Pure.pure (outVal, dstTy))) := by rw [heval]; rfl
  rw [hpure, embedLangStep_pure]; iapply wpi_pure; rw [embedLangStep_pure]; iapply wpi_pure
  isplitr; { ipureintro; exact ⟨rfl, arc_widePtrWf, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iapply hvalid }
  iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc'

private theorem shims_assign_binOp_locals_uninit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF) (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList MrThinPtr) (blk : BasicBlock) (dst src1 src2 : LocalName) (op : MiniRust.BinOp) (ty1 ty2 dstTy : MiniRust.Ty)
    (v1 v2 outVal : MrValue) (dst_ptr p1 p2 : MrThinPtr) (dq1 dq2 : DFrac)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.BinOp op (.Load (.Local src1)) (.Load (.Local src2)))))
    (hfdst : fr.func.locals.get dst = some dstTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hf1 : fr.func.locals.get src1 = some ty1) (hs1 : fr.locals.get src1 = some p1) (hf2 : fr.func.locals.get src2 = some ty2) (hs2 : fr.locals.get src2 = some p2)
    (hwf_dst : dstTy.Wf X86_64 env.prog) (hwf1 : ty1.Wf X86_64 env.prog) (hwf2 : ty2.Wf X86_64 env.prog)
    (hno1 : ty1.hasNoSafePtrs = true) (hno2 : ty2.hasNoSafePtrs = true)
    (heval : (env.evalBinOpLang op (v1, ty1) (v2, ty2)).run = .ret (.ok (outVal, dstTy))) (hvalid : ⊢@{IProp GF} val_valid X86_64 env outVal dstTy) :
    ▷ (live_place_pts_uninit X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dstTy ∗
      live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } dq1 v1 ty1 ∗
      live_place_pts X86_64 env { ptr := p2.widen none, aligned := true } dq2 v2 ty2 ∗
      (live_place_pts X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) outVal dstTy -∗
        live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } dq1 v1 ty1 -∗
        live_place_pts X86_64 env { ptr := p2.widen none, aligned := true } dq2 v2 ty2 -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.BinOp op (.Load (.Local src1)) (.Load (.Local src2))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, H1, H2, Hk⟩; let th : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hpl := shims_wpi_evalPlace_local env TermPost tid callers fr up dst dstTy dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; rw [Thread.evalValueLang.eq_def]; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (th.evalValueLang env (.Load (.Local src1))))
  ihave Hld1 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid th env fr src1 ty1 p1 dq1 v1 (Thread.curFrame_append_singleton callers fr .Enabled up) hf1 hs1 hwf1 hno1 $$ H1
  iapply IrisITree.wpi_wand $$ Hld1; iintro %res1 ⟨%hres1, H1'⟩; subst hres1; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (th.evalValueLang env (.Load (.Local src2))))
  ihave Hld2 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid th env fr src2 ty2 p2 dq2 v2 (Thread.curFrame_append_singleton callers fr .Enabled up) hf2 hs2 hwf2 hno2 $$ H2
  iapply IrisITree.wpi_wand $$ Hld2; iintro %res2 ⟨%hres2, H2'⟩; subst hres2; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (env.evalBinOpLang op (v1, ty1) (v2, ty2)))
  have hpure : embedLangStep tid (env.evalBinOpLang op (v1, ty1) (v2, ty2)).run = embedLangStep tid (ExceptT.run (Pure.pure (outVal, dstTy))) := by rw [heval]; rfl
  rw [hpure, embedLangStep_pure]; iapply wpi_pure; rw [embedLangStep_pure]; iapply wpi_pure
  isplitr; { ipureintro; exact ⟨rfl, arc_widePtrWf, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iapply hvalid }
  iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' H1' H2'

private theorem shims_evalArgsWP_byValue_load_local {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (loc : LocalName) (rest : SpecList ArgumentExpr) (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList MrThinPtr) (ty : MiniRust.Ty) (ptr : MrThinPtr) (dq : DFrac) (v : MrValue)
    (hfty : fr.func.locals.get loc = some ty) (hget : fr.locals.get loc = some ptr)
    (hwf : ty.Wf X86_64 env.prog) (hno : ty.hasNoSafePtrs = true) (Φ : SpecList (MrValue × MiniRust.Ty) × Thread (BasicMem X86_64) → IProp GF) :
    live_place_pts X86_64 env { ptr := ptr.widen none, aligned := true } dq v ty ∗
      (live_place_pts X86_64 env { ptr := ptr.widen none, aligned := true } dq v ty -∗ val_valid X86_64 env v ty -∗
        evalArgsWP (threadWP env TermPost) tid env rest { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } (fun (vs, th') => Φ ((v, ty) :: vs, th'))) ⊢@{IProp GF}
      evalArgsWP (threadWP env TermPost) tid env (.ByValue (.Load (.Local loc)) :: rest) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } Φ := by
  dsimp only [evalArgsWP]; let th : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  refine iwp_evalArgumentLang_byValue (threadWP env TermPost) NoErrPost tid th env (.Load (.Local loc))
    (fun (vt, th1) => evalArgsWP (threadWP env TermPost) tid env rest th1 (fun (vs, th2) => Φ (vt :: vs, th2))) _ ?_
  iintro ⟨Hp, Hk⟩; icases live_place_pts_extract_val_valid env _ dq v ty $$ Hp with ⟨Hp, #Hv⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid th env fr loc ty ptr dq v (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hget hwf hno $$ Hp
  iapply IrisITree.wpi_wand $$ Hld; iintro %res ⟨%hres, Hp'⟩; subst hres; dsimp only; iapply Hk $$ Hp' Hv

private theorem shims_switch_tupleU64Bool_field1_false {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF) (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList MrThinPtr) (blk : BasicBlock) (s : LocalName) (s_ptr : MrThinPtr) (cases : SpecMap Int BbName) (defaultBb okBb : BbName) (n : Int) (dq : DFrac)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Field (.Local s) 1))) cases defaultBb)
    (hsw0 : (cases.get 0).getD defaultBb = okBb) (hfs : fr.func.locals.get s = some arcTupleU64BoolTy) (hs : fr.locals.get s = some s_ptr)
    (hwf_tup : arcTupleU64BoolTy.Wf X86_64 env.prog) (hal_s : arcAl8.isAligned s_ptr.addr = true)
    (hinb_end : SpecInt.inBounds (s_ptr.addr + 16) .Unsigned (Target.ptrSize X86_64) = true) (hpos_s : 0 < s_ptr.addr) :
    let root : MrPlace := { ptr := s_ptr.widen none, aligned := true };
    ▷ (live_place_pts X86_64 env root dq (.Tuple [.Int n, .Bool false]) arcTupleU64BoolTy ∗ live_place_inbounds X86_64 root arcSz16 ∗
      (live_place_pts X86_64 env root dq (.Tuple [.Int n, .Bool false]) arcTupleU64BoolTy -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [fr.jumpToBlock okBb], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro root; have hwf_b : MiniRust.Ty.Bool.Wf X86_64 env.prog := arc_bool_wf env.prog
  have hinb_8 : SpecInt.inBounds (s_ptr.addr + (⟨8⟩ : Offset).bytes) .Unsigned (Target.ptrSize X86_64) = true :=
    specInt_inBounds_unsigned_le (x := s_ptr.addr + (⟨8⟩ : Offset).bytes) (y := s_ptr.addr + 16)
      (Int.le_trans (Int.le_of_lt hpos_s) (Int.le_add_of_nonneg_right (by decide : (0 : Int) ≤ 8)))
      (Int.add_le_add_left (by decide : (8 : Int) ≤ 16) s_ptr.addr) hinb_end
  have hal_flds : ∀ f ∈ ([({ raw := 0 }, arcU64Ty), ({ raw := 8 }, .Bool)] : List (Offset × MiniRust.Ty)),
      ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) → fal.isAligned (s_ptr.addr + f.1.bytes) = true := by
    intro f hf fsz fal hfl; rcases List.mem_cons.mp hf with rfl | hf
    · cases hfl; change arcAl8.isAligned (s_ptr.addr + 0) = true; simpa using hal_s
    · rcases List.mem_cons.mp hf with rfl | hf
      · cases hfl; simp only [Align.isAligned, Align.ONE, Align.bytes, Align.bytesNat, beq_iff_eq]; exact Int.emod_one _
      · cases hf
  refine cfg_region_wp_switch env TermPost tid exits callers fr up blk
    (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Field (.Local s) 1))) cases defaultBb hblk heq hterm _ ?_
  dsimp only [u8IntTy]; let self : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  refine iwp_evalValue_unOp_cast_transmute_bool_to_u8 (threadWP env TermPost) NoErrPost tid self env (.Load (.Field (.Local s) 1)) _ _ ?_
  apply (iwp_evalValue_load_noSafePtrs_live (threadWP env TermPost) NoErrPost tid); apply (iwp_evalPlace_field (threadWP env TermPost) NoErrPost tid); iintro ⟨Hs, #Hinb, Hk⟩
  ihave Hpl := shims_wpi_evalPlace_local env TermPost tid callers fr up s arcTupleU64BoolTy s_ptr hfs hs
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  icases live_place_pts_to_ptr_inbounds_offset_acc (GF := GF) env root dq (.Tuple [.Int n, .Bool false])
    arcTupleU64BoolTy arcSz16 arcAl8 Size.ZERO ⟨8⟩ rfl (by dc) $$ [Hs] with ⟨%dq_a, Hraw, Halive, Hclose⟩; · iframe Hs Hinb
  have hplace_zero : (placeOffset root Size.ZERO).ptr.thin_pointer = root.ptr.thin_pointer := by simp [placeOffset, Size.ZERO, Size.bytes, root, ThinPointer.widen]
  iexists [({ raw := 0 }, arcU64Ty), ({ raw := 8 }, .Bool)], ⟨arcSz16, arcAl8, none⟩, none, ⟨8⟩, .Bool, (.Sized arcSz16 arcAl8), arcSz16, (.Sized arcSz1 arcAl1), dq_a
  isplitr; { ipureintro; exact ⟨rfl, by dc, by dc, rfl, rfl, rfl, by dc, rfl, by dc, hinb_8⟩ }
  isplitl [Halive]; { rw [← hplace_zero]; iexact Halive }; iintro Halive'
  ihave Hs' := Hclose $$ Hraw [Halive']; { rw [hplace_zero]; iexact Halive' }
  have his_sized : (!(LayoutStrategy.Sized arcSz1 arcAl1).isSized) = false := rfl
  simp only [his_sized, Bool.false_eq_true, ↓reduceIte]; ieval (unfold arcTupleU64BoolTy) at Hs'
  icases live_place_pts_tuple_field_acc_read (GF := GF) env root dq [.Int n, .Bool false]
    [({ raw := 0 }, arcU64Ty), ({ raw := 8 }, .Bool)] ⟨arcSz16, arcAl8, none⟩ 1 ⟨8⟩ .Bool hwf_tup hal_flds rfl $$ Hs' with ⟨%vi, %hvi, Hfld, Hclose_f⟩
  injection hvi with hvi_eq; subst hvi_eq
  have hp8_eq : ({ ptr := { thin_pointer := { addr := s_ptr.addr + (⟨8⟩ : Offset).bytes, provenance := s_ptr.provenance }, metadata := none }, aligned := true } : MrPlace) =
      placeOffset root ⟨8⟩ := by simp [placeOffset, root, ThinPointer.widen]
  dsimp only [ThinPointer.widen]; rw [hp8_eq]; iexists dq, (.Bool false); isplitr; { ipureintro; exact ⟨hwf_b, arc_bool_noSafePtrs⟩ }
  isplitl [Hfld]; { iexact Hfld }; iintro Hfld'; ihave Hs'' := Hclose_f $$ Hfld'
  iexists false; isplitr; { ipureintro; exact ⟨rfl, trivial⟩ }
  iexists 0, { stack := callers ++ [fr.jumpToBlock okBb], state := .Enabled, unwind_payloads := up }
  isplitr; { ipureintro; refine ⟨rfl, ?_, rfl⟩; rw [hsw0]; exact Thread.jumpToBlock_append_singleton callers fr .Enabled up okBb }
  iapply Hk; unfold arcTupleU64BoolTy; iexact Hs''

private def shimsAlign8Bytes : List (AbstractByte (BasicProvenance Unit)) :=
  match u64Ty.encode X86_64 (.Int 8) with | .ret bs => bs | _ => []
private def shimsNonZeroUsize8Val : MrValue := .Tuple [.Tuple [.Int 8]]

private theorem arc_alignAsUsizeOut_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    ⊢@{IProp GF} live_fn_spec env TermPost alignAsUsizeOutMfn
        (fun args => iprop(⌜args = [(stdAlignVal 8, stdAlignTy)]⌝)) (fun rv => iprop(⌜rv = .Int 8⌝)) := by
  obtain ⟨pNz, hpNz, hfrNz, hwfNz, hvszNz⟩ := arc_dom_resolve env hpc hdom alignAsNonZeroOutName alignAsNonZeroOutMfn (by sc)
  obtain ⟨pGt, hpGt, hfrGt, hwfGt, hvszGt⟩ := arc_dom_resolve env hpc hdom nonZeroGetUsizeOutName nonZeroGetUsizeOutMfn (by sc)
  have hgt_spec : ⊢@{IProp GF} live_fn_spec env TermPost nonZeroGetUsizeOutMfn
      (fun args => iprop(⌜args = [(shimsNonZeroUsize8Val, arcNonZeroUsizeTy)]⌝)) (fun rv => iprop(⌜rv = .Int 8⌝)) :=
    live_fn_spec_nonZeroU64_get arc_widePtrWf env TermPost nonZeroGetUsizeOutMfn (ln 0) (ln 1) (ln 2) (cacheBb 0)
      arcNonZeroUsizeTy u64Ty arcSz8 arcAl8 arcAl8 shimsNonZeroUsize8Val 8 shimsAlign8Bytes
      (hasValidateLocal (bbAt nonZeroGetUsizeOutMfn (cacheBb 0)).statements (ln 2))
      hwfGt rfl rfl rfl (by dc) (by dc) (by sc) (by sc) (by sc) (by sc) rfl (by cbv) arc_u64_noSafePtrs
      (by cbv) (by cbv) (by unfold val_valid; ipureintro; dc) (by sc)
  have hanz_spec : ⊢@{IProp GF} live_fn_spec env TermPost alignAsNonZeroOutMfn
      (fun args => iprop(⌜args = [(stdAlignVal 8, stdAlignTy)]⌝)) (fun rv => iprop(⌜rv = shimsNonZeroUsize8Val⌝)) := by
    have hf0 : alignAsNonZeroOutMfn.locals.get (ln 0) = some arcNonZeroUsizeTy := (by sc)
    have hf1 : alignAsNonZeroOutMfn.locals.get (ln 1) = some stdAlignTy := (by sc)
    have hf2 : alignAsNonZeroOutMfn.locals.get (ln 2) = some stdAlignTy := (by sc)
    have hwf0 := (Function.wf_locals_get hwfNz hf0).1; have hwf1 := (Function.wf_locals_get hwfNz hf1).1
    have hlay0 : arcNonZeroUsizeTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := (by sc)
    have hlay1 : stdAlignTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := stdAlignTy_layout? X86_64
    have hno0 : arcNonZeroUsizeTy.hasNoSafePtrs = true := (by cbv); have hsz8 : Target.validSize X86_64 arcSz8 = true := by dc
    have hbb0 : alignAsNonZeroOutMfn.blocks.get (cacheBb 0) = some (bbAt alignAsNonZeroOutMfn (cacheBb 0)) := rfl
    have hret_nz : alignAsNonZeroOutMfn.ret = ln 0 := rfl
    refine std_enter_fn_1 env TermPost alignAsNonZeroOutMfn (ln 2) (ln 1) arcNonZeroUsizeTy stdAlignTy arcSz8 arcSz8 arcAl8 arcAl8 _ _
      rfl hf0 hf1 (by dc) (by dc) (by dc) hlay0 hlay1 ?_
    intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr hlive hprov0 hprov1 _ _ _ _
    iintro ⟨%harg, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
    rcases List.cons.inj harg with ⟨hvt, _⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
    dsimp only [fr]; rw [hret_nz] at hlive; let t2 := ln 2
    have hge2 : compare (ln 2) t2 ≠ .gt := (by dc); have hne01 : ln 0 ≠ ln 1 := by dc
    have hne02 : ln 0 ≠ t2 := (by dc); have hne12 : ln 1 ≠ t2 := by dc
    std_val_hb arc_widePtrWf hlive hwf1 Hp1 stdAlignTy_hasNoSafePtrs at hbb0, hf1
    arc_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hf2, hsz8; arc_dsimp_fr
    std_load_un_hb arc_widePtrWf hlive Hun2 Hp1 Hp2 with hbb0, hf2, hf1, hwf1, stdAlignTy_hasNoSafePtrs; arc_dsimp_fr
    iapply (std_live_wp_assign_transmute_local_core arc_widePtrWf env TermPost tid _ (callers ++ [caller_fr]) _ up
      (bbAt alignAsNonZeroOutMfn (cacheBb 0)) (ln 0) t2 stdAlignTy arcNonZeroUsizeTy ret_ptr pt2 (.own 1)
      (stdAlignVal 8) shimsNonZeroUsize8Val arcAl8 arcAl8 arcSz8 shimsAlign8Bytes
      hbb0 rfl (by sc) hf0 (hlive.get (by live_mem)) hf2 (hlive.get (by live_mem)) hwf0 hwf1 stdAlignTy_hasNoSafePtrs hno0
      (Ty.layout_eq_ret_of_layout? X86_64 stdAlignTy _ hlay1) (Ty.layout_eq_ret_of_layout? X86_64 arcNonZeroUsizeTy _ hlay0)
      (by rw [stdAlignTy_encode_eq_u64 X86_64 isValidStdAlign_eight]; cbv) (by cbv)
      (by
        iintro _
        have hnzEq : arcNonZeroUsizeTy =
            .Tuple [(Size.ZERO, .Tuple [(Size.ZERO, .PatternedPrim u64Ty (.PatternedInt [(0, 1)]))] ⟨arcSz8, arcAl8, none⟩ none)]
              ⟨arcSz8, arcAl8, none⟩ none := by sc
        rw [hnzEq]; unfold shimsNonZeroUsize8Val val_valid tuple_fields_valid
        isplitr; { ipureintro; rfl }
        isplitr
        · unfold val_valid tuple_fields_valid; isplitr; { ipureintro; rfl }
          isplitr; { unfold val_valid; isplitr; { unfold val_valid; ipureintro; dc }; ipureintro; dc }
          unfold tuple_fields_valid; itrivial
        unfold tuple_fields_valid; itrivial))
    inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp2]; { iexact Hp2 }; iintro Hp0 Hp2; arc_dsimp_fr
    std_val_hb arc_widePtrWf hlive hwf0 Hp0 hno0 at hbb0, hf0; arc_dsimp_fr
    arc_sd_hb hlive Htok2 Hp2 at t2 with hbb0, hf2; arc_dsimp_fr
    std_ret1_hb arc_widePtrWf hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with
      hbb0, hret_nz, hf0, hlay0, hwf0, hno0, id1, (stdAlignVal 8), stdAlignTy, hf1, hlay1, hprov1
    ipureintro; rfl
  have hwf := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get alignAsUsizeOutName = some alignAsUsizeOutMfn)).1
  have hf0 : alignAsUsizeOutMfn.locals.get (ln 0) = some u64Ty := rfl; have hf1 : alignAsUsizeOutMfn.locals.get (ln 1) = some stdAlignTy := by sc
  have hf2 : alignAsUsizeOutMfn.locals.get (ln 2) = some arcNonZeroUsizeTy := (by sc); have hf3 : alignAsUsizeOutMfn.locals.get (ln 3) = some stdAlignTy := by sc
  have hwf0 := (Function.wf_locals_get hwf hf0).1; have hwf1 := (Function.wf_locals_get hwf hf1).1; have hwf2 := (Function.wf_locals_get hwf hf2).1
  have hlay0 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
  have hlay1 : stdAlignTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := stdAlignTy_layout? X86_64
  have hlay2 : arcNonZeroUsizeTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := by sc
  have hsz8 : Target.validSize X86_64 arcSz8 = true := (by dc); have hno2 : arcNonZeroUsizeTy.hasNoSafePtrs = true := by cbv
  have habi2 : checkAbiCompatibility arcNonZeroUsizeTy arcNonZeroUsizeTy = .ret true := by rw [checkAbiCompatibility.eq_def]; cbv
  have hbb0 : alignAsUsizeOutMfn.blocks.get alignAsUsizeOutMfn.start = some (bbAt alignAsUsizeOutMfn alignAsUsizeOutMfn.start) := by sc
  have hbbW1 : alignAsUsizeOutMfn.blocks.get alignAsUsizeOut_w1 = some (bbAt alignAsUsizeOutMfn alignAsUsizeOut_w1) := by sc
  have hbb1 : alignAsUsizeOutMfn.blocks.get alignAsUsizeOut_b1 = some (bbAt alignAsUsizeOutMfn alignAsUsizeOut_b1) := by sc
  have hbbW2 : alignAsUsizeOutMfn.blocks.get alignAsUsizeOut_w2 = some (bbAt alignAsUsizeOutMfn alignAsUsizeOut_w2) := by sc
  have hbb2 : alignAsUsizeOutMfn.blocks.get alignAsUsizeOut_b2 = some (bbAt alignAsUsizeOutMfn alignAsUsizeOut_b2) := by sc
  have hret_f : alignAsUsizeOutMfn.ret = ln 0 := rfl
  refine std_enter_fn_1 env TermPost alignAsUsizeOutMfn (ln 2) (ln 1) u64Ty stdAlignTy arcSz8 arcSz8 arcAl8 arcAl8 _ _
    rfl hf0 hf1 (by dc) (by dc) (by dc) hlay0 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨%harg, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases List.cons.inj harg with ⟨hvt, _⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hret_f] at hlive; let t2 := ln 2; let t3 := ln 3
  have hge2 : compare (ln 2) t2 ≠ .gt := (by dc); have hge3 : compare (ln 2) t3 ≠ .gt := by dc
  have hne01 : ln 0 ≠ ln 1 := (by dc); have hne02 : ln 0 ≠ t2 := (by dc); have hne12 : ln 1 ≠ t2 := by dc
  have hne03 : ln 0 ≠ t3 := (by dc); have hne13 : ln 1 ≠ t3 := (by dc); have hne23 : t2 ≠ t3 := by dc
  std_val_hb arc_widePtrWf hlive hwf1 Hp1 stdAlignTy_hasNoSafePtrs at hbb0, hf1
  arc_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hf2, hsz8
  arc_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hsz8; arc_dsimp_fr
  std_load_un_hb arc_widePtrWf hlive Hun3 Hp1 Hp3 with hbb0, hf3, hf1, hwf1, stdAlignTy_hasNoSafePtrs; arc_dsimp_fr
  iapply (std_live_wp_call_1 arc_widePtrWf (Pre := fun args => iprop(⌜args = [(stdAlignVal 8, stdAlignTy)]⌝))
    (Post := fun rv => iprop(⌜rv = shimsNonZeroUsize8Val⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact stdAlignTy_hasNoSafePtrs }
  { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hpNz }; { exact hfrNz }; { exact hwfNz }; { exact hvszNz }
  { rfl }; { sc }; { exact habi2 }; { rfl }; { sc }; { exact std_abi_self_align }
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp3]; { iexact Hp3 }
  isplitr; { ipureintro; rfl }; isplitr; { iapply hanz_spec }
  iintro %rv2 %hrv2 _ Hp2 Hun3; subst hrv2; arc_dsimp_fr
  std_opt_val_goto arc_widePtrWf hlive hwf2 Hp2 hno2 at hbbW1, hf2, (by sc); arc_dsimp_fr
  arc_sd_un_hb hlive Htok3 Hun3 at t3 with hbb1, hf3; arc_dsimp_fr
  iapply (std_live_wp_call_1 arc_widePtrWf (Pre := fun args => iprop(⌜args = [(shimsNonZeroUsize8Val, arcNonZeroUsizeTy)]⌝))
    (Post := fun rv => iprop(⌜rv = .Int 8⌝)))
  { exact hbb1 }; { rfl }; { rfl }; { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact hno2 }
  { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hpGt }; { exact hfrGt }; { exact hwfGt }; { exact hvszGt }
  { rfl }; { rfl }; { exact std_abi_self_u64 }; { rfl }; { sc }; { exact habi2 }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp2]; { iexact Hp2 }
  isplitr; { ipureintro; rfl }; isplitr; { iapply hgt_spec }
  iintro %rv0 %hrv0 _ Hp0 Hun2; subst hrv0; arc_dsimp_fr
  std_opt_val_goto arc_widePtrWf hlive hwf0 Hp0 arc_u64_noSafePtrs at hbbW2, hf0, (by sc); arc_dsimp_fr
  arc_sd_un_hb hlive Htok2 Hun2 at t2 with hbb2, hf2; arc_dsimp_fr
  std_ret1_hb arc_widePtrWf hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with
    hbb2, hret_f, hf0, hlay0, hwf0, arc_u64_noSafePtrs, id1, (stdAlignVal 8), stdAlignTy, hf1, hlay1, hprov1
  ipureintro; rfl

private theorem arc_addOverflowOut_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF) :
    ⊢@{IProp GF} live_fn_spec env TermPost addOverflowOutMfn
        (fun args => iprop(⌜args = [(.Int 9223372036854775807, u64Ty), (.Int 1, u64Ty)]⌝))
        (fun rv => iprop(⌜rv = .Tuple [.Int 9223372036854775808, .Bool false]⌝)) := by
  let f := addOverflowOutMfn
  have hwf := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get addOverflowOutName = some f)).1
  have hf0 : f.locals.get (ln 0) = some arcTupleU64BoolTy := rfl; have hf1 : f.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : f.locals.get (ln 2) = some u64Ty := rfl; have hwf0 := (Function.wf_locals_get hwf hf0).1
  have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hlay0 : arcTupleU64BoolTy.layout? X86_64 = some (.Sized arcSz16 arcAl8) := rfl
  have hlay1 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
  have hbb0 : f.blocks.get (cacheBb 0) = some (bbAt f (cacheBb 0)) := rfl; have hret_f : f.ret = ln 0 := rfl
  refine std_enter_fn_2 env TermPost f (ln 3) (ln 1) (ln 2) arcTupleU64BoolTy u64Ty u64Ty
    arcSz16 arcSz8 arcSz8 arcAl8 arcAl8 arcAl8 _ _
    rfl hf0 hf1 hf2 (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) hlay0 hlay1 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨%harg, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; dsimp only [fr]; rw [hret_f] at hlive
  std_val_hb arc_widePtrWf hlive hwf1 Hp1 arc_u64_noSafePtrs at hbb0, hf1
  std_val_hb arc_widePtrWf hlive hwf1 Hp2 arc_u64_noSafePtrs at hbb0, hf2; arc_dsimp_fr
  iapply (shims_assign_binOp_locals_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up (bbAt f (cacheBb 0))
    (ln 0) (ln 1) (ln 2) (.IntWithOverflow .Add) u64Ty u64Ty arcTupleU64BoolTy
    (.Int 9223372036854775807) (.Int 1) (.Tuple [.Int 9223372036854775808, .Bool false]) ret_ptr p1 p2 (.own 1) (.own 1)
    hbb0 rfl rfl hf0 (hlive.get (by live_mem)) hf1 (hlive.get (by live_mem)) hf2 (hlive.get (by live_mem))
    hwf0 hwf1 hwf1 arc_u64_noSafePtrs arc_u64_noSafePtrs
    (by
      dsimp only [u64Ty, GlobalEnv.evalBinOpLang, Bind.bind, Pure.pure, ExceptT.run, ExceptT.mk,
        ExceptT.bind, ExceptT.pure, ExceptT.bindCont, ExceptT.lift, liftM, monadLift, MonadLift.monadLift,
        Specr.ITree.bind, Specr.ITree.pure, Specr.ITree.liftPanic]
      have hwo : u64IntTy.withOverflow (Memory.T (BasicMem X86_64)) = .ret arcTupleU64BoolTy := by
        change u64IntTy.withOverflow X86_64 = .ret arcTupleU64BoolTy
        have h : u64IntTy.withOverflow? X86_64 = some arcTupleU64BoolTy := rfl
        simp [IntType.withOverflow, h, Option.unwrapM, pure, Specr.ITree.pure]
      have hrep : u64IntTy.canRepresent (9223372036854775807 + 1) = true := by dc
      have hb : u64IntTy.bringInBounds (9223372036854775807 + 1) = 9223372036854775808 := by dc
      rw [hrep, hb, hwo]; rfl)
    (by
      unfold val_valid arcTupleU64BoolTy tuple_fields_valid
      isplitr; { ipureintro; rfl }; isplitr; { unfold val_valid arcU64Ty; ipureintro; dc }
      unfold tuple_fields_valid; isplitr; { unfold val_valid; ipureintro; trivial }; unfold tuple_fields_valid; itrivial))
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hp2]; { iexact Hp2 }; iintro Hp0 Hp1 Hp2; arc_dsimp_fr
  iapply (std_return_fn_2 arc_widePtrWf (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (ret_ty := arcTupleU64BoolTy) (ty1 := u64Ty) (ty2 := u64Ty)
    (ret_val := .Tuple [.Int 9223372036854775808, .Bool false]) (v1 := .Int 9223372036854775807) (v2 := .Int 1))
  { rfl }; { exact hbb0 }; { rfl }; { rfl }; { exact hret_f }; { dc }; { dc }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hprov0 }; { exact hprov1 }; { exact hprov2 }
  { exact hlay0 }; { exact hlay1 }; { exact hlay1 }; { exact hwf0 }; { exact arc_tupleU64Bool_noSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }; isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  ipureintro; rfl

private theorem arc_maxSizeForAlignOut_bb3_tail {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (tid : ThreadId) (callers : List (StackFrame (BasicMem X86_64))) (caller_fr : StackFrame (BasicMem X86_64))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : MrThinPtr) (up : SpecList MrThinPtr)
    (locs goal_locs : SpecMap LocalName MrThinPtr) (ret_ptr p1 pt2 pt4 : MrThinPtr) (id0 id1 id2 id4 : AllocId)
    (hlive : LiveLocals (ln 2) locs [(ln 2, pt2), (ln 4, pt4), (ln 0, ret_ptr), (ln 1, p1)]) (hlocs : locs = goal_locs)
    (hprov0 : ret_ptr.provenance = some (id0, ())) (hprov1 : p1.provenance = some (id1, ()))
    (hprov2 : pt2.provenance = some (id2, ())) (hprov4 : pt4.provenance = some (id4, ())) :
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr arcSz8 arcAl8 -∗ live_place_pts_uninit X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) u64Ty -∗
    stackSlotTok X86_64 id1 .Stack p1.addr arcSz8 arcAl8 -∗ live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } (.own 1) (stdAlignVal 8) stdAlignTy -∗
    stackSlotTok X86_64 id2 .Stack pt2.addr arcSz8 arcAl8 -∗ live_place_pts X86_64 env { ptr := pt2.widen none, aligned := true } (.own 1) (.Int 9223372036854775808) u64Ty -∗
    stackSlotTok X86_64 id4 .Stack pt4.addr arcSz16 arcAl8 -∗ live_place_pts X86_64 env { ptr := pt4.widen none, aligned := true } (.own 1) (.Tuple [.Int 9223372036854775808, .Bool false]) arcTupleU64BoolTy -∗
    live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) u64Ty -∗
    (∀ ret_val caller_th', ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
      (⌜ret_val = .Int 9223372036854775800⌝ ∗ emp) -∗ live_place_pts X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val u64Ty -∗
      threadWP env TermPost tid caller_th') -∗
    cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++
          [{ func := maxSizeForAlignOutMfn, locals := goal_locs, next_block := cacheBb 3,
             stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr, next_stmt := 0 + 1 + 1, extra := () }],
        state := .Enabled, unwind_payloads := up } := by
  subst hlocs
  obtain ⟨pAu, hpAu, hfrAu, hwfAu, hvszAu⟩ := arc_dom_resolve env hpc hdom alignAsUsizeOutName alignAsUsizeOutMfn (by sc)
  have hau_spec := arc_alignAsUsizeOut_live_fn_spec (GF := GF) env hpc TermPost hdom
  have hwf := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get maxSizeForAlignOutName = some maxSizeForAlignOutMfn)).1
  have hf0 : maxSizeForAlignOutMfn.locals.get (ln 0) = some u64Ty := rfl; have hf1 : maxSizeForAlignOutMfn.locals.get (ln 1) = some stdAlignTy := by sc
  have hf2 : maxSizeForAlignOutMfn.locals.get (ln 2) = some u64Ty := rfl; have hf4 : maxSizeForAlignOutMfn.locals.get (ln 4) = some arcTupleU64BoolTy := rfl
  have hf5 : maxSizeForAlignOutMfn.locals.get (ln 5) = some u64Ty := rfl; have hf6 : maxSizeForAlignOutMfn.locals.get (ln 6) = some stdAlignTy := by sc
  have hwf_u64 := (Function.wf_locals_get hwf hf0).1; have hwf_al := (Function.wf_locals_get hwf hf1).1
  have hlay_u64 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl; have hlay_al : stdAlignTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := stdAlignTy_layout? X86_64
  have hlay_tup : arcTupleU64BoolTy.layout? X86_64 = some (.Sized arcSz16 arcAl8) := rfl; have hsz8 : Target.validSize X86_64 arcSz8 = true := by dc
  have hbb3 : maxSizeForAlignOutMfn.blocks.get (cacheBb 3) = some msao_bb3 := (by sc); have hbb10 : maxSizeForAlignOutMfn.blocks.get (cacheBb 10) = some msao_bb10 := by sc
  have hbb5 : maxSizeForAlignOutMfn.blocks.get (cacheBb 5) = some msao_bb5 := by sc
  let t2 := ln 2; let t4 := ln 4; let t5 := ln 5; let t6 := ln 6
  have hge5 : compare (ln 2) t5 ≠ .gt := (by dc); have hge6 : compare (ln 2) t6 ≠ .gt := by dc
  have hne05 : ln 0 ≠ t5 := (by dc); have hne15 : ln 1 ≠ t5 := (by dc); have hne25 : t2 ≠ t5 := (by dc); have hne45 : t4 ≠ t5 := by dc
  have hne06 : ln 0 ≠ t6 := (by dc); have hne16 : ln 1 ≠ t6 := (by dc); have hne26 : t2 ≠ t6 := (by dc); have hne46 : t4 ≠ t6 := (by dc); have hne56 : t5 ≠ t6 := by dc
  iintro Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok4 Hp4 Hdst Hcont
  arc_sl_hl hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb3, hf5, hsz8
  arc_sl_hl hlive pt6 id6 hprov6 Htok6 Hun6 at t6 with hbb3, hf6, hsz8; arc_dsimp_fr
  std_load_un_hb arc_widePtrWf hlive Hun6 Hp1 Hp6 with hbb3, hf6, hf1, hwf_al, stdAlignTy_hasNoSafePtrs; arc_dsimp_fr
  iapply (std_live_wp_call_1 arc_widePtrWf (Pre := fun args => iprop(⌜args = [(stdAlignVal 8, stdAlignTy)]⌝)) (Post := fun rv => iprop(⌜rv = .Int 8⌝)))
  { exact hbb3 }; { rfl }; { rfl }; { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hwf_al }; { exact stdAlignTy_hasNoSafePtrs }
  { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hpAu }; { exact hfrAu }; { exact hwfAu }; { exact hvszAu }
  { rfl }; { rfl }; { exact std_abi_self_u64 }; { rfl }; { sc }; { exact std_abi_self_align }
  inext; isplitl [Hun5]; { iexact Hun5 }; isplitl [Hp6]; { iexact Hp6 }
  isplitr; { ipureintro; rfl }; isplitr; { iapply hau_spec }
  iintro %rv5 %hrv5 _ Hp5 Hun6; subst hrv5; arc_dsimp_fr
  std_goto_hb hbb10; arc_dsimp_fr; arc_sd_un_hb hlive Htok6 Hun6 at t6 with hbb5, hf6; arc_dsimp_fr
  iapply (shims_assign_binOp_locals_uninit (dst := ln 0) (src1 := t2) (src2 := t5) (op := .Int .SubUnchecked)
    (ty1 := u64Ty) (ty2 := u64Ty) (dstTy := u64Ty) (v1 := .Int 9223372036854775808) (v2 := .Int 8) (outVal := .Int 9223372036854775800)
    (dq1 := .own 1) (dq2 := .own 1))
  { exact hbb5 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hf5 }; { exact hlive.get (by live_mem) }
  { exact hwf_u64 }; { exact hwf_u64 }; { exact hwf_u64 }; { exact arc_u64_noSafePtrs }; { exact arc_u64_noSafePtrs }
  { dsimp only [u64Ty, GlobalEnv.evalBinOpLang, Bind.bind, Pure.pure, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.pure, ExceptT.bindCont, ExceptT.lift, liftM, monadLift, MonadLift.monadLift,
      Specr.ITree.bind, Specr.ITree.pure, Specr.ITree.liftPanic]
    have hev : GlobalEnv.evalIntBinOp .SubUnchecked 9223372036854775808 8 u64IntTy = .ret (.ok 9223372036854775800) := by cbv
    have hb : u64IntTy.bringInBounds 9223372036854775800 = 9223372036854775800 := by dc
    rw [hev]; dsimp only [Specr.ITree.bind, ExceptT.bindCont]; rw [hb] }
  { unfold val_valid; ipureintro; dc }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp2]; { iexact Hp2 }; isplitl [Hp5]; { iexact Hp5 }
  iintro Hp0 Hp2 Hp5; arc_dsimp_fr
  arc_sd_hb hlive Htok5 Hp5 at t5 with hbb5, hf5; arc_dsimp_fr
  arc_sd_hb hlive Htok2 Hp2 at t2 with hbb5, hf2; arc_dsimp_fr
  let Post_ms : MrValue → IProp GF := fun rv => iprop(⌜rv = .Int 9223372036854775800⌝ ∗ emp)
  iapply (live_wp_return_fn_live arc_widePtrWf (Post := Post_ms))
  { exact hbb5 }; { rfl }; { rfl }; { rfl }; { exact hf0 }
  { exact hlive.get (by live_mem) }
  { apply hlive.perm_ret [(t4, pt4), (ln 1, p1)]; { live_mem }
    { have hret_m : maxSizeForAlignOutMfn.ret = ln 0 := rfl
      dsimp only [StackFrame.func]; rw [hret_m, std_removeLocal_cons_ne (by dc), std_removeLocal_cons_eq, std_removeLocal_cons_ne (by dc)]; rfl } }
  { exact hprov0 }; { exact hlay_u64 }; { exact hwf_u64 }; { exact arc_u64_noSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitl [Htok4 Hp4 Htok1 Hp1]
  · dsimp only [listSep]
    isplitl [Htok4 Hp4]
    · iapply (live_local_slot_res_of_pts env maxSizeForAlignOutMfn t4 pt4 id4 arcSz16 arcAl8
        (.Tuple [.Int 9223372036854775808, .Bool false]) arcTupleU64BoolTy hf4 hlay_tup hprov4)
      iframe Htok4 Hp4
    isplitl [Htok1 Hp1]
    · iapply (live_local_slot_res_of_pts env maxSizeForAlignOutMfn (ln 1) p1 id1 arcSz8 arcAl8 (stdAlignVal 8) stdAlignTy hf1 hlay_al hprov1)
      iframe Htok1 Hp1
    itrivial
  · dsimp only [Post_ms]; isplitr; { ipureintro; rfl }; itrivial

private theorem arc_maxSizeForAlignOut_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    live_fn_spec env TermPost isizeMaxCacheMfnFast (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Int 9223372036854775807⌝)) ⊢@{IProp GF}
      live_fn_spec env TermPost maxSizeForAlignOutMfn
        (fun args => iprop(⌜args = [(stdAlignVal 8, stdAlignTy)]⌝ ∗ emp))
        (fun rv => iprop(⌜rv = .Int 9223372036854775800⌝ ∗ emp)) := by
  obtain ⟨pIs, hpIs, hfrIs, hwfIs, hvszIs⟩ := arc_dom_resolve env hpc hdom isizeMaxCacheName isizeMaxCacheMfnFast (by sc)
  obtain ⟨pAo, hpAo, hfrAo, hwfAo, hvszAo⟩ := arc_dom_resolve env hpc hdom addOverflowOutName addOverflowOutMfn (by sc)
  obtain ⟨pAu, hpAu, hfrAu, hwfAu, hvszAu⟩ := arc_dom_resolve env hpc hdom alignAsUsizeOutName alignAsUsizeOutMfn (by sc)
  have hao_spec := arc_addOverflowOut_live_fn_spec (GF := GF) env hpc TermPost
  have hau_spec := arc_alignAsUsizeOut_live_fn_spec (GF := GF) env hpc TermPost hdom
  have hwf := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get maxSizeForAlignOutName = some maxSizeForAlignOutMfn)).1
  have hf0 : maxSizeForAlignOutMfn.locals.get (ln 0) = some u64Ty := rfl; have hf1 : maxSizeForAlignOutMfn.locals.get (ln 1) = some stdAlignTy := by sc
  have hf2 : maxSizeForAlignOutMfn.locals.get (ln 2) = some u64Ty := rfl; have hf3 : maxSizeForAlignOutMfn.locals.get (ln 3) = some u64Ty := rfl
  have hf4 : maxSizeForAlignOutMfn.locals.get (ln 4) = some arcTupleU64BoolTy := rfl; have hf7 : maxSizeForAlignOutMfn.locals.get (ln 7) = some stdI64Ty := rfl
  have hwf_u64 := (Function.wf_locals_get hwf hf0).1; have hwf_al := (Function.wf_locals_get hwf hf1).1
  have hwf_tup := (Function.wf_locals_get hwf hf4).1; have hwf_i64 := (Function.wf_locals_get hwf hf7).1
  have hlay_u64 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl; have hlay_al : stdAlignTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := stdAlignTy_layout? X86_64
  have hlay_tup : arcTupleU64BoolTy.layout? X86_64 = some (.Sized arcSz16 arcAl8) := rfl; have hlay_i64 : stdI64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := by dc
  have hsz8 : Target.validSize X86_64 arcSz8 = true := (by dc); have hsz16 : Target.validSize X86_64 arcSz16 = true := by dc
  have habi_i64 : checkAbiCompatibility stdI64Ty stdI64Ty = .ret true := by rw [checkAbiCompatibility.eq_def]; cbv
  have habi_tup : checkAbiCompatibility arcTupleU64BoolTy arcTupleU64BoolTy = .ret true := by rw [checkAbiCompatibility.eq_def]; cbv
  have hbb0 : maxSizeForAlignOutMfn.blocks.get (cacheBb 0) = some msao_bb0 := (by sc); have hbb7 : maxSizeForAlignOutMfn.blocks.get (cacheBb 7) = some msao_bb7 := by sc
  have hbb8 : maxSizeForAlignOutMfn.blocks.get (cacheBb 8) = some msao_bb8 := (by sc); have hbb1 : maxSizeForAlignOutMfn.blocks.get (cacheBb 1) = some msao_bb1 := by sc
  have hbb3 : maxSizeForAlignOutMfn.blocks.get (cacheBb 3) = some msao_bb3 := (by sc); have hret_f : maxSizeForAlignOutMfn.ret = ln 0 := rfl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost maxSizeForAlignOutMfn (ln 2) (ln 1) u64Ty stdAlignTy arcSz8 arcSz8 arcAl8 arcAl8 _ _
    rfl hf0 hf1 (by dc) (by dc) (by dc) hlay_u64 hlay_al ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨#His_fn, %harg, _⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases List.cons.inj harg with ⟨hvt, _⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hret_f] at hlive
  let t2 := ln 2; let t3 := ln 3; let t4 := ln 4; let t5 := ln 5; let t6 := ln 6; let t7 := ln 7
  have hge4 : compare (ln 2) t4 ≠ .gt := (by dc); have hge2 : compare (ln 2) t2 ≠ .gt := by dc
  have hge3 : compare (ln 2) t3 ≠ .gt := (by dc); have hge7 : compare (ln 2) t7 ≠ .gt := by dc
  have hge5 : compare (ln 2) t5 ≠ .gt := (by dc); have hge6 : compare (ln 2) t6 ≠ .gt := (by dc); have hne01 : ln 0 ≠ ln 1 := by dc
  have hne04 : ln 0 ≠ t4 := (by dc); have hne14 : ln 1 ≠ t4 := by dc
  have hne02 : ln 0 ≠ t2 := (by dc); have hne12 : ln 1 ≠ t2 := (by dc); have hne24 : t2 ≠ t4 := by dc
  have hne03 : ln 0 ≠ t3 := (by dc); have hne13 : ln 1 ≠ t3 := (by dc); have hne23 : t2 ≠ t3 := (by dc); have hne34 : t3 ≠ t4 := by dc
  have hne07 : ln 0 ≠ t7 := (by dc); have hne17 : ln 1 ≠ t7 := (by dc); have hne27 : t2 ≠ t7 := (by dc); have hne37 : t3 ≠ t7 := (by dc); have hne47 : t4 ≠ t7 := by dc
  have hne05 : ln 0 ≠ t5 := (by dc); have hne15 : ln 1 ≠ t5 := (by dc); have hne25 : t2 ≠ t5 := (by dc); have hne45 : t4 ≠ t5 := by dc
  have hne06 : ln 0 ≠ t6 := (by dc); have hne16 : ln 1 ≠ t6 := (by dc); have hne26 : t2 ≠ t6 := (by dc); have hne46 : t4 ≠ t6 := (by dc); have hne56 : t5 ≠ t6 := by dc
  std_val_hb arc_widePtrWf hlive hwf_al Hp1 stdAlignTy_hasNoSafePtrs at hbb0, hf1
  arc_sl_hl hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb0, hf4, hsz16
  rename_i addr4 hbounds4
  arc_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hf2, hsz8
  arc_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hsz8
  arc_sl_hl hlive pt7 id7 hprov7 Htok7 Hun7 at t7 with hbb0, hf7, hsz8; arc_dsimp_fr
  iapply (live_wp_call_frame arc_widePtrWf (fnName := isizeMaxCacheName) (fnPtrTy := stdFnPtrTy) (caller_conv := .Rust)
    (arguments := []) (retLoc := t7) (nb := cacheBb 7) (ub := none) (callee_fn := isizeMaxCacheMfnFast) (fnPtr := pIs) (retPtr := pt7)
    (ret_ty := stdI64Ty) (callee_ret_ty := stdI64Ty)
    (Pre := fun args => iprop(⌜args = []⌝)) (Post := fun rv => iprop(⌜rv = .Int 9223372036854775807⌝))
    (Pargs := iprop(emp)) (Qargs := iprop(emp)) (evalArgs := []))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf7 }; { exact hlive.get (by live_mem) }
  { exact hpIs }; { exact hfrIs }; { exact hwfIs }; { exact hvszIs }; { rfl }; { rfl }; { rfl }; { exact habi_i64 }
  { iintro _; iapply evalArgsWP_nil; dsimp only [listSep]; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { itrivial }; isplitr; { ipureintro; rfl }; itrivial }
  { rfl }; { intro _ _ _ hm; simp at hm }
  inext; isplitl [Hun7]; { iexact Hun7 }; isplitr; { itrivial }; isplitr; { iexact His_fn }
  iintro %rv7 _ %hrv7 Hp7; subst hrv7; arc_dsimp_fr
  iapply (shims_assign_unOp_local_uninit (dst := t3) (src := t7) (op := .Cast (.IntToInt u64IntTy))
    (srcTy := stdI64Ty) (dstTy := u64Ty) (srcVal := .Int 9223372036854775807) (outVal := .Int 9223372036854775807) (dq := .own 1))
  { exact hbb7 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hf7 }; { exact hlive.get (by live_mem) }
  { exact hwf_u64 }; { exact hwf_i64 }; { cbv }
  { dsimp only [u64Ty, stdI64Ty, GlobalEnv.evalUnOpLang, GlobalEnv.evalCastOpLang, Bind.bind, Pure.pure,
      ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.pure, ExceptT.bindCont, Specr.ITree.bind, Specr.ITree.pure]
    have hb : u64IntTy.bringInBounds 9223372036854775807 = 9223372036854775807 := by dc
    rw [hb] }
  { unfold val_valid; ipureintro; dc }
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp7]; { iexact Hp7 }; iintro Hp3 Hp7; arc_dsimp_fr
  arc_sd_hb hlive Htok7 Hp7 at t7 with hbb7, hf7; arc_dsimp_fr
  iapply (live_wp_call_frame arc_widePtrWf (fnName := addOverflowOutName) (fnPtrTy := stdFnPtrTy) (caller_conv := .Rust)
    (arguments := [.ByValue (.Load (.Local t3)), .ByValue (.Constant (.Int 1) u64Ty)])
    (retLoc := t4) (nb := cacheBb 8) (ub := some (cacheBb 2)) (callee_fn := addOverflowOutMfn) (fnPtr := pAo) (retPtr := pt4)
    (ret_ty := arcTupleU64BoolTy) (callee_ret_ty := arcTupleU64BoolTy)
    (Pre := fun args => iprop(⌜args = [(.Int 9223372036854775807, u64Ty), (.Int 1, u64Ty)]⌝))
    (Post := fun rv => iprop(⌜rv = .Tuple [.Int 9223372036854775808, .Bool false]⌝))
    (Pargs := live_place_pts X86_64 env { ptr := pt3.widen none, aligned := true } (.own 1) (.Int 9223372036854775807) u64Ty)
    (Qargs := live_place_pts X86_64 env { ptr := pt3.widen none, aligned := true } (.own 1) (.Int 9223372036854775807) u64Ty)
    (evalArgs := [(.Int 9223372036854775807, u64Ty), (.Int 1, u64Ty)]))
  { exact hbb7 }; { rfl }; { rfl }; { exact hf4 }; { exact hlive.get (by live_mem) }
  { exact hpAo }; { exact hfrAo }; { exact hwfAo }; { exact hvszAo }; { rfl }; { rfl }; { rfl }; { exact habi_tup }
  { iintro Hp3'
    iapply (shims_evalArgsWP_byValue_load_local (loc := t3) (ty := u64Ty) (ptr := pt3) (dq := .own 1) (v := .Int 9223372036854775807))
    { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf_u64 }; { exact arc_u64_noSafePtrs }
    isplitl [Hp3']; { iexact Hp3' }; iintro Hp3' #Hv3
    iapply evalArgsWP_byValue_const_int; iapply evalArgsWP_nil; dsimp only [listSep]
    isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
    isplitr; { isplitr; { iexact Hv3 }; isplitr; { iapply (show ⊢@{IProp GF} val_valid X86_64 env (.Int 1) u64Ty from by unfold val_valid; ipureintro; dc) }; itrivial }
    isplitr; { ipureintro; rfl }; iexact Hp3' }
  { rfl }
  { intro loc cval cty hm
    change (loc, cval, cty) ∈ [(ln 1, .Int 9223372036854775807, u64Ty), (ln 2, .Int 1, u64Ty)] at hm
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨u64Ty, rfl, std_abi_self_u64, hwf_u64⟩ }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hp3]; { iexact Hp3 }; isplitr; { iapply hao_spec }
  iintro %rv4 Hp3 %hrv4 Hp4; subst hrv4; arc_dsimp_fr
  std_opt_val_goto arc_widePtrWf hlive hwf_tup Hp4 arc_tupleU64Bool_noSafePtrs at hbb8, hf4, (Or.inr rfl); arc_dsimp_fr
  icases stackSlotTok_to_live_place_inbounds id4 .Stack addr4 arcSz16 arcAl8 $$ Htok4 with ⟨Htok4, #Hinb4⟩
  have hpt4_eq : ({ addr := addr4, provenance := some (id4, ()) } : MrThinPtr) = pt4 := rfl
  iapply (shims_switch_tupleU64Bool_field1_false (s := t4) (s_ptr := pt4) (cases := ⟨[(0, cacheBb 3)]⟩)
    (defaultBb := cacheBb 9) (okBb := cacheBb 3) (n := 9223372036854775808) (dq := .own 1))
  { exact hbb1 }; { rfl }; { rfl }; { rfl }; { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf_tup }
  { exact hbounds4.2.1 }; { exact hbounds4.2.2 }; { exact hbounds4.1 }
  inext; isplitl [Hp4]; { iexact Hp4 }; isplitr; { rw [← hpt4_eq]; iexact Hinb4 }; iintro Hp4; arc_dsimp_fr
  have hinb4_0 : SpecInt.inBounds (pt4.addr + ({ raw := 0 } : Offset).bytes) .Unsigned (Target.ptrSize X86_64) = true := by
    simpa [pt4, Size.bytes, ThinPointer.widen] using live_place_inbounds_of_stack (p := { ptr := pt4.widen none, aligned := true }) hbounds4.1 hbounds4.2.2
  have hal_flds4 : ∀ f ∈ ([({ raw := 0 }, arcU64Ty), ({ raw := 8 }, .Bool)] : List (Offset × MiniRust.Ty)),
      ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) → fal.isAligned (pt4.addr + f.1.bytes) = true := by
    intro f hf fsz fal hfl; rcases List.mem_cons.mp hf with rfl | hf
    · cases hfl; change arcAl8.isAligned (pt4.addr + 0) = true; simpa [pt4] using hbounds4.2.1
    · rcases List.mem_cons.mp hf with rfl | hf
      · cases hfl; simp only [Align.isAligned, Align.ONE, Align.bytes, Align.bytesNat, beq_iff_eq]; exact Int.emod_one _
      · cases hf
  iapply (live_wp_assign_field_load_local_uninit arc_widePtrWf (vals := [.Int 9223372036854775808, .Bool false]) (dq := .own 1))
  { exact hbb3 }; { rfl }; { rfl }; { exact hf2 }; { exact hlive.get (by live_mem) }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf_tup }; { exact hwf_u64 }; { exact arc_u64_noSafePtrs }
  { rfl }; { rfl }; { exact hlay_tup }; { exact hlay_u64 }; { dc }; { dc }; { exact hinb4_0 }; { exact hal_flds4 }
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp4]; { ieval (unfold arcTupleU64BoolTy) at Hp4; iexact Hp4 }; isplitr; { rw [← hpt4_eq]; iexact Hinb4 }
  iintro Hp2 Hp4 _; arc_dsimp_fr
  ihave Hp4 := arc_iprop_cast _ (live_place_pts X86_64 env { ptr := pt4.widen none, aligned := true } (.own 1) (.Tuple [.Int 9223372036854775808, .Bool false]) arcTupleU64BoolTy) $$ Hp4
  arc_sd_hb hlive Htok3 Hp3 at t3 with hbb3, hf3; arc_dsimp_fr
  iapply (arc_maxSizeForAlignOut_bb3_tail env hpc TermPost hdom tid callers caller_fr nb ub caller_ret_ptr up
    _ _ ret_ptr p1 pt2 pt4 id0 id1 id2 id4 hlive rfl hprov0 hprov1 hprov2 hprov4) $$
    Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok4 Hp4 Hdst Hcont

theorem arc_fromSizeAlignmentUnchk_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    arcStaticCacheInv env ⊢@{IProp GF}
      live_fn_spec env TermPost fromSizeAlignmentUnchkMfn
        (fun args => iprop(⌜args = [(.Int 16, u64Ty), (stdAlignVal 8, stdAlignTy)]⌝)) (fun rv => iprop(⌜rv = stdLayoutVal 16 8⌝)) := by
  unfold arcStaticCacheInv; iintro ⟨%idLay, %idZst, %idIsize, %idUsize, #Hinv⟩
  ihave #HisOut0 := arc_isizeMaxOuter_live_fn_spec env hpc TermPost hdom idLay idZst idIsize idUsize $$ Hinv
  ihave #HmsOut := arc_maxSizeForAlignOut_live_fn_spec env hpc TermPost hdom $$ HisOut0
  have hwfSavOut := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get isSizeAlignmentValidOutName = some isSizeAlignmentValidOutMfn)).1
  ihave #HsavOut := arc_isSizeAlignmentValid_gen env hpc TermPost hdom isSizeAlignmentValidOutMfn maxSizeForAlignOutMfn
    maxSizeForAlignOutName stdAlignTy (stdAlignVal 8) iprop(emp) hwfSavOut (by sc) (stdAlignTy_layout? X86_64) stdAlignTy_hasNoSafePtrs std_abi_self_align
    rfl rfl rfl rfl rfl (by sc) rfl rfl (by sc) (by sc) (by sc) (by sc) rfl rfl rfl (by sc) $$ HmsOut
  have hwfPc := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get fromSizeAlignmentPrechkName = some fromSizeAlignmentPrechkMfn)).1
  ihave #Hpc0 := arc_preconditionCheck2_gen env hpc TermPost hdom fromSizeAlignmentPrechkMfn isSizeAlignmentValidOutMfn
    isSizeAlignmentValidOutName stdAlignTy (stdAlignVal 8) iprop(emp) hwfPc (by sc) (stdAlignTy_layout? X86_64)
    stdAlignTy_hasNoSafePtrs std_abi_self_align
    rfl rfl rfl rfl rfl (by sc) rfl rfl (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) rfl rfl rfl rfl (by sc) $$ HsavOut
  ihave #Hpc := arcBox_live_fn_spec_wand env TermPost fromSizeAlignmentPrechkMfn
    (fun args => iprop(⌜args = [(.Int 16, u64Ty), (stdAlignVal 8, stdAlignTy)]⌝ ∗ emp))
    (fun args => iprop(⌜args = [(.Int 16, u64Ty), (stdAlignVal 8, stdAlignTy)]⌝))
    (fun rv => iprop(⌜rv = unitValue⌝ ∗ emp)) (fun rv => iprop(⌜rv = unitValue⌝))
    (fun _ => by iintro %ha; isplitr; { ipureintro; exact ha }; itrivial)
    (fun _ => by iintro ⟨%hrv, _⟩; ipureintro; exact hrv) $$ Hpc0
  iapply (arc_fromSizeAlignmentUnchk_ubTrue env hpc TermPost hdom) $$ Hpc

private theorem arc_layoutForValRawInner_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (ptr : MrThinPtr) :
    arcStaticCacheInv env ⊢@{IProp GF} live_fn_spec env TermPost layoutForValRawInnerMfn
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdThinRawTy)]⌝)) (fun rv => iprop(⌜rv = stdLayoutVal 16 8⌝)) := by
  iintro #Hcache
  obtain ⟨pIsz, hpIsz, hfrIsz, hwfIsz, hvszIsz⟩ := arc_dom_resolve env hpc hdom intrSizeOfValInnerName intrSizeOfValInnerMfn (by sc)
  obtain ⟨pSzr, hpSzr, hfrSzr, hwfSzr, hvszSzr⟩ := arc_dom_resolve env hpc hdom sizeOfValRawInnerName sizeOfValRawInnerMfn (by sc)
  let fIsz := intrSizeOfValInnerMfn; let t2_isz := (slLocs (bbAt fIsz fIsz.start).statements)[0]?.getD dfltLoc
  let b1_isz := callNextBb (bbAt fIsz fIsz.start)
  have hisz_spec := std_live_fn_spec_intrinsicSizeOfVal (GF := GF) arc_widePtrWf rfl env TermPost fIsz
    t2_isz fIsz.start b1_isz arcInnerU64Ty arcSz16 arcAl8 (ptr.widen none)
    hwfIsz rfl (by sc) (by sc) (by dc) (by dc) (by dc) (by sc) (by sc) (by sc) arc_innerU64_layout (by dc) rfl (by sc) (by sc)
  let fSzr := sizeOfValRawInnerMfn; let t2_szr := (slLocs (bbAt fSzr fSzr.start).statements)[0]?.getD dfltLoc
  let b3_szr := callNextBb (bbAt fSzr fSzr.start); let ub0_szr := callUwBb (bbAt fSzr fSzr.start); let b1_szr := gotoBb (bbAt fSzr b3_szr)
  ihave #Hszr := std_live_fn_spec_sizeOrAlignOfValRaw arc_widePtrWf env TermPost fSzr fIsz intrSizeOfValInnerName
    t2_szr fSzr.start b1_szr b3_szr (bbAt fSzr b3_szr).statements ub0_szr pIsz (ptr.widen none) 16
    hwfSzr rfl (by sc) (by sc) (by dc) (by dc) (by dc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    hpIsz hfrIsz hwfIsz hvszIsz (by sc) (by sc) (by sc) (by sc) $$ []
  · iapply (show ⊢@{IProp GF} live_fn_spec env TermPost fIsz _ (fun rv => iprop(⌜rv = .Int 16⌝)) from hisz_spec)
  obtain ⟨pIal, hpIal, hfrIal, hwfIal, hvszIal⟩ := arc_dom_resolve env hpc hdom intrAlignOfValInnerName intrAlignOfValInnerMfn (by sc)
  obtain ⟨pAlr, hpAlr, hfrAlr, hwfAlr, hvszAlr⟩ := arc_dom_resolve env hpc hdom alignOfValRawInnerName alignOfValRawInnerMfn (by sc)
  obtain ⟨pAnu, hpAnu, hfrAnu, hwfAnu, hvszAnu⟩ := arc_dom_resolve env hpc hdom alignNewUnchkName alignNewUnchkMfn (by sc)
  obtain ⟨pAlw, hpAlw, hfrAlw, hwfAlw, hvszAlw⟩ := arc_dom_resolve env hpc hdom alignOfValRawWrapInnerName alignOfValRawWrapInnerMfn (by sc)
  let fIal := intrAlignOfValInnerMfn; let t2_ial := (slLocs (bbAt fIal fIal.start).statements)[0]?.getD dfltLoc; let b1_ial := callNextBb (bbAt fIal fIal.start)
  let assumeOp_ial : MiniRust.UnOp :=
    match (bbAt fIal fIal.start).terminator with | .Intrinsic .Assume [.BinOp _ (.UnOp op _) _] _ _ => op | _ => .ComputeAlign arcInnerU64Ty
  have hial_spec := std_live_fn_spec_intrinsicAlignOfVal (GF := GF) arc_widePtrWf rfl env TermPost fIal
    t2_ial fIal.start b1_ial arcInnerU64Ty arcSz16 arcAl8 (ptr.widen none)
    hwfIal rfl (by sc) (by sc) (by dc) (by dc) (by dc) (by sc) (by sc) (by sc) assumeOp_ial arc_innerU64_layout (by dc) (by dc) rfl (by sc) (by sc) (by sc)
  let fAlr := alignOfValRawInnerMfn; let t2_alr := (slLocs (bbAt fAlr fAlr.start).statements)[0]?.getD dfltLoc
  let b3_alr := callNextBb (bbAt fAlr fAlr.start); let ub0_alr := callUwBb (bbAt fAlr fAlr.start); let b1_alr := gotoBb (bbAt fAlr b3_alr)
  ihave #Halr := std_live_fn_spec_sizeOrAlignOfValRaw arc_widePtrWf env TermPost fAlr fIal intrAlignOfValInnerName
    t2_alr fAlr.start b1_alr b3_alr (bbAt fAlr b3_alr).statements ub0_alr pIal (ptr.widen none) 8
    hwfAlr rfl (by sc) (by sc) (by dc) (by dc) (by dc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    hpIal hfrIal hwfIal hvszIal (by sc) (by sc) (by sc) (by sc) $$ []
  · iapply (show ⊢@{IProp GF} live_fn_spec env TermPost fIal _ (fun rv => iprop(⌜rv = .Int 8⌝)) from hial_spec)
  obtain ⟨pChk, hpChk, hfrChk, hwfChk, hvszChk⟩ := arc_dom_resolve env hpc hdom chkLangUbName chkLangUbMfn (by sc)
  let fAnu := alignNewUnchkMfn; let b0_anu := fAnu.start; let t2_anu := (slLocs (bbAt fAnu b0_anu).statements)[0]?.getD dfltLoc
  let b8_anu := callNextBb (bbAt fAnu b0_anu); let ub0_anu := callUwBb (bbAt fAnu b0_anu); let b1_anu := gotoBb (bbAt fAnu b8_anu)
  let sw_anu := switchInfo (bbAt fAnu b1_anu); let b4_anu := (sw_anu.1.get 0).getD dfltBb; let b3_anu := sw_anu.2
  let b7_anu := gotoBb (bbAt fAnu b4_anu); let t5_anu := (slLocs (bbAt fAnu b7_anu).statements)[0]?.getD dfltLoc
  ihave #Hanu := std_live_fn_spec_alignmentNewUnchecked arc_widePtrWf rfl env TermPost fAnu
    chkLangUbMfn chkLangUbName t2_anu t5_anu b0_anu b1_anu b3_anu b4_anu b7_anu b8_anu ub0_anu
    pChk 8 isValidStdAlign_eight hwfAnu rfl (by sc) (by sc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) hpChk hfrChk hwfChk hvszChk (by sc) (by sc) (by sc) $$ []
  · iapply (arc_chkLangUb_live_fn_spec env hpc TermPost hdom)
  let fAlw := alignOfValRawWrapInnerMfn; let b0_alw := fAlw.start; let sl0_alw := slLocs (bbAt fAlw b0_alw).statements
  let t2_alw := sl0_alw[0]?.getD dfltLoc; let t3_alw := sl0_alw[1]?.getD dfltLoc
  let b3_alw := callNextBb (bbAt fAlw b0_alw); let ub1_alw := callUwBb (bbAt fAlw b0_alw); let b1_alw := gotoBb (bbAt fAlw b3_alw)
  let t4_alw := (slLocs (bbAt fAlw b1_alw).statements)[0]?.getD dfltLoc
  let b4_alw := callNextBb (bbAt fAlw b1_alw); let ub2_alw := callUwBb (bbAt fAlw b1_alw); let b2_alw := gotoBb (bbAt fAlw b4_alw)
  ihave #Halw := std_live_fn_spec_alignmentOfValRaw arc_widePtrWf env TermPost fAlw fAlr fAnu
    alignOfValRawInnerName alignNewUnchkName t2_alw t3_alw t4_alw (ln 1) (ln 1) b0_alw b1_alw b2_alw b3_alw b4_alw ub1_alw ub2_alw
    (bbAt fAlw b3_alw).statements (bbAt fAlw b4_alw).statements pAlr pAnu (ptr.widen none) 8
    hwfAlw rfl (by sc) (by sc) (by dc) (by dc) (by dc) (by dc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    hpAlr hfrAlr hwfAlr hvszAlr (by sc) (by sc) (by sc) (by sc) hpAnu hfrAnu hwfAnu hvszAnu (by sc) (by sc) (by sc) (by sc) $$ [Halr Hanu]
  · iframe Halr Hanu
  obtain ⟨pFsa, hpFsa, hfrFsa, hwfFsa, hvszFsa⟩ := arc_dom_resolve env hpc hdom fromSizeAlignmentUnchkName fromSizeAlignmentUnchkMfn (by sc)
  let f := layoutForValRawInnerMfn; let b0 := f.start; let sl0 := slLocs (bbAt f b0).statements
  let t4 := sl0[0]?.getD dfltLoc; let t5 := sl0[1]?.getD dfltLoc; let t6 := sl0[2]?.getD dfltLoc
  let b7 := callNextBb (bbAt f b0); let ub0 := callUwBb (bbAt f b0); let b1 := gotoBb (bbAt f b7); let sl1 := slLocs (bbAt f b1).statements
  let t7 := sl1[0]?.getD dfltLoc; let t8 := sl1[1]?.getD dfltLoc; let b8 := callNextBb (bbAt f b1); let ub1 := callUwBb (bbAt f b1)
  let b3 := gotoBb (bbAt f b8); let sl3 := slLocs (bbAt f b3).statements
  let t2 := sl3[0]?.getD dfltLoc; let t3 := sl3[1]?.getD dfltLoc; let t9 := sl3[2]?.getD dfltLoc; let t10 := sl3[3]?.getD dfltLoc
  let b9 := callNextBb (bbAt f b3); let ub2 := callUwBb (bbAt f b3); let b5 := gotoBb (bbAt f b9)
  have hwf := (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get layoutForValRawInnerName = some layoutForValRawInnerMfn)).1
  iapply (std_live_fn_spec_layoutForValueRaw arc_widePtrWf rfl env TermPost f fSzr fAlw fromSizeAlignmentUnchkMfn
    sizeOfValRawInnerName alignOfValRawWrapInnerName fromSizeAlignmentUnchkName t2 t3 t4 t5 t6 t7 t8 t9 t10 (ln 1) (ln 1) (ln 1) (ln 2)
    b0 b1 b3 b5 b7 b8 b9 ub0 ub1 ub2 (bbAt f b7).statements (bbAt f b8).statements (bbAt f b9).statements pSzr pAlw pFsa (ptr.widen none) 16 8
    (hpc ▸ hwf) rfl (by sc) (by sc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    hpSzr hfrSzr hwfSzr hvszSzr (by sc) (by sc) (by sc) (by sc) hpAlw hfrAlw hwfAlw hvszAlw (by sc) (by sc) (by sc) (by sc)
    hpFsa hfrFsa hwfFsa hvszFsa (by sc) (by sc) (by sc) (by sc) (by sc))
  isplitr; { iexact Hszr }; isplitr; { iexact Halw }; iapply (arc_fromSizeAlignmentUnchk_live_fn_spec env hpc TermPost hdom) $$ Hcache

arc_norm_bb dir_b0 := deallocImplRtMfn.start
arc_norm_bb dir_wSize := callNextBb (bbAt deallocImplRtMfn dir_b0)
arc_norm_bb dir_bLoopEnter := gotoBb (bbAt deallocImplRtMfn dir_wSize)
arc_norm_bb dir_bLoopHead := gotoBb (bbAt deallocImplRtMfn dir_bLoopEnter)
arc_norm_bb dir_bNz := ((switchInfo (bbAt deallocImplRtMfn dir_bLoopHead)).1.get 1).getD (switchInfo (bbAt deallocImplRtMfn dir_bLoopHead)).2
arc_norm_bb dir_bJoinSw := gotoBb (bbAt deallocImplRtMfn dir_bNz)
arc_norm_bb dir_wDealloc := callNextBb (bbAt deallocImplRtMfn dir_bJoinSw)
arc_norm_bb dir_bAfterCall := gotoBb (bbAt deallocImplRtMfn dir_wDealloc)
arc_norm_bb dir_bAfterLoop := gotoBb (bbAt deallocImplRtMfn dir_bAfterCall)

private theorem arc_globalDeallocate_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (aid : AllocId) (ptr : MrThinPtr) (hprov : ptr.provenance = some (aid, ())) (p_g : Pointer (BasicProvenance Unit)) :
    ⊢@{IProp GF} live_fn_spec env TermPost globalDeallocMfn
        (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (.Ptr (ptr.widen none), stdNonNullThinTy), (stdLayoutVal arcSz16.bytes 8, stdLayoutTy)] ∧ p_g.metadata = none⌝ ∗
          live_place_pts X86_64 env { ptr := p_g, aligned := true } (.own 1) (.Tuple []) MiniRust.unitTy ∗ live_place_inbounds X86_64 { ptr := p_g, aligned := true } ⟨0⟩ ∗
          stackSlotTok X86_64 aid .Heap ptr.addr arcSz16 arcAl8 ∗ live_place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) arcInnerU64Ty))
        (fun rv => iprop(⌜rv = .Tuple []⌝ ∗ live_place_pts X86_64 env { ptr := p_g, aligned := true } (.own 1) (.Tuple []) MiniRust.unitTy ∗ live_place_inbounds X86_64 { ptr := p_g, aligned := true } ⟨0⟩)) := by
  obtain ⟨pSz, hpSz, hfrSz, hwfSz, hvszSz⟩ := arc_dom_resolve env hpc hdom layoutSizeName layoutSizeMfn (by sc)
  obtain ⟨pAl, hpAl, hfrAl, hwfAl, hvszAl⟩ := arc_dom_resolve env hpc hdom deallocLayoutAlignName deallocLayoutAlignMfn (by sc)
  obtain ⟨pRd, hpRd, hfrRd, hwfRd, hvszRd⟩ := arc_dom_resolve env hpc hdom rustDeallocName rustDeallocMfn (by sc)
  obtain ⟨pDn, hpDn, hfrDn, hwfDn, hvszDn⟩ := arc_dom_resolve env hpc hdom deallocNonnullName deallocNonnullMfn (by sc)
  obtain ⟨pRt, hpRt, hfrRt, hwfRt, hvszRt⟩ := arc_dom_resolve env hpc hdom deallocImplRtName deallocImplRtMfn (by sc)
  obtain ⟨pIm, hpIm, hfrIm, hwfIm, hvszIm⟩ := arc_dom_resolve env hpc hdom deallocImplName deallocImplMfn (by sc)
  let fRd := rustDeallocMfn; let b0_rd := fRd.start; let u_rd := (slLocs (bbAt fRd b0_rd).statements)[0]?.getD dfltLoc
  let b1_rd := callNextBb (bbAt fRd b0_rd); let b2_rd := callNextBb (bbAt fRd b1_rd)
  have hrd_spec := std_live_fn_spec_rustDealloc (GF := GF) arc_widePtrWf env TermPost fRd u_rd b0_rd b1_rd b2_rd aid ptr arcInnerU64Ty arcSz16 arcAl8 8
    arc_innerU64_layout (by dc) (by dc) rfl (by dc) isValidStdAlign_eight (by dc) (by dc) hprov
    hwfRd rfl (by sc) (by sc) (by dc) (by dc) (by dc) (by dc) (by dc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
  let fDn := deallocNonnullMfn; let b0_dn := fDn.start; let sl0_dn := slLocs (bbAt fDn b0_dn).statements
  let t3_dn := sl0_dn[0]?.getD dfltLoc; let t4_dn := sl0_dn[1]?.getD dfltLoc; let t5_dn := sl0_dn[2]?.getD dfltLoc
  let val5_dn := hasValidateLocal (bbAt fDn b0_dn).statements t5_dn; let w1_dn := callNextBb (bbAt fDn b0_dn); let uw1_dn := callUwBb (bbAt fDn b0_dn)
  let b1_dn := gotoBb (bbAt fDn w1_dn); let sl1_dn := slLocs (bbAt fDn b1_dn).statements
  let t6_dn := sl1_dn[0]?.getD dfltLoc; let t7_dn := sl1_dn[1]?.getD dfltLoc; let val7_dn := hasValidateLocal (bbAt fDn b1_dn).statements t7_dn
  let w2_dn := callNextBb (bbAt fDn b1_dn); let uw2_dn := callUwBb (bbAt fDn b1_dn); let b2_dn := gotoBb (bbAt fDn w2_dn)
  let w3_dn := callNextBb (bbAt fDn b2_dn); let uw3_dn := callUwBb (bbAt fDn b2_dn); let b3_dn := gotoBb (bbAt fDn w3_dn)
  ihave #Hdn := std_live_fn_spec_deallocNonnull arc_widePtrWf rfl env TermPost fDn
    layoutSizeMfn deallocLayoutAlignMfn fRd layoutSizeName deallocLayoutAlignName rustDeallocName
    pSz pAl pRd t3_dn t4_dn t5_dn t6_dn t7_dn b0_dn w1_dn b1_dn w2_dn b2_dn w3_dn b3_dn
    (bbAt fDn w1_dn).statements (bbAt fDn w2_dn).statements (bbAt fDn w3_dn).statements
    uw1_dn uw2_dn uw3_dn val5_dn val7_dn aid ptr arcInnerU64Ty arcSz16 arcAl8 8 isValidStdAlign_eight
    hwfDn rfl (by sc) (by sc) (by dc) (by dc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    hpSz hfrSz hwfSz hvszSz (by sc) (by sc) ⟨ln 1, by sc, by sc⟩ hpAl hfrAl hwfAl hvszAl (by sc) (by sc) ⟨ln 1, by sc, by sc⟩
    hpRd hfrRd hwfRd hvszRd (by sc) (by sc) ⟨ln 1, ln 2, ln 3, by sc, by sc, by sc, by sc⟩ $$ []
  · isplitr; { iintro %p %dq; iapply (arc_layoutSize_thin_live_fn_spec env hpc TermPost p dq) }
    isplitr; { iintro %p %dq; iapply (arc_layoutAlign_thin_live_fn_spec env hpc TermPost deallocLayoutAlignMfn ⟨deallocLayoutAlignName, by sc⟩ (by sc) (by sc) (by sc) (by sc) (by sc) p dq) }
    iapply hrd_spec
  let fRt := deallocImplRtMfn; let sl0_rt := slLocs (bbAt fRt dir_b0).statements
  let t3_rt := sl0_rt[0]?.getD dfltLoc; let t4_rt := sl0_rt[1]?.getD dfltLoc; let t5_rt := sl0_rt[2]?.getD dfltLoc
  let val5_rt := hasValidateLocal (bbAt fRt dir_b0).statements t5_rt; let uwSize_rt := callUwBb (bbAt fRt dir_b0)
  let sw_rt := switchInfo (bbAt fRt dir_bLoopHead); let slJ_rt := slLocs (bbAt fRt dir_bJoinSw).statements
  let t6_rt := slJ_rt[0]?.getD dfltLoc; let t7_rt := slJ_rt[1]?.getD dfltLoc; let uwDealloc_rt := callUwBb (bbAt fRt dir_bJoinSw)
  ihave #Hrt := std_live_fn_spec_deallocateImplRuntime arc_widePtrWf rfl env TermPost fRt
    layoutSizeMfn fDn layoutSizeName deallocNonnullName pSz pDn t3_rt t4_rt t5_rt t6_rt t7_rt
    dir_b0 dir_wSize dir_bLoopEnter dir_bLoopHead dir_bNz dir_bJoinSw dir_wDealloc dir_bAfterCall dir_bAfterLoop
    (bbAt fRt dir_wSize).statements (bbAt fRt dir_wDealloc).statements (bbAt fRt dir_bAfterLoop).statements
    uwSize_rt uwDealloc_rt sw_rt.1 sw_rt.2 val5_rt aid ptr arcInnerU64Ty arcSz16 arcAl8 8
    (by dc) isValidStdAlign_eight (by sc) hwfRt (by sc) (by sc) (by sc) (by dc) (by dc)
    (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    hpSz hfrSz hwfSz hvszSz (by sc) (by sc) ⟨ln 1, by sc, by sc⟩ hpDn hfrDn hwfDn hvszDn (by sc) (by sc) ⟨ln 1, ln 2, by sc, by sc, by sc⟩ $$ [Hdn]
  · isplitr; { iintro %p %dq; iapply (arc_layoutSize_thin_live_fn_spec env hpc TermPost p dq) }; iexact Hdn
  let fIm := deallocImplMfn; let b0_im := fIm.start; let sl_im := slLocs (bbAt fIm b0_im).statements
  let t4_im := sl_im[0]?.getD dfltLoc; let t5_im := sl_im[1]?.getD dfltLoc; let t6_im := sl_im[2]?.getD dfltLoc
  let w1_im := callNextBb (bbAt fIm b0_im); let uw1_im := callUwBb (bbAt fIm b0_im); let b1_im := gotoBb (bbAt fIm w1_im)
  let off0_im : Offset := match arcFnLocTy fIm t4_im with | .Tuple ((o0, _) :: _) _ none => o0 | _ => Size.ZERO
  let off1_im : Offset := match arcFnLocTy fIm t4_im with | .Tuple (_ :: (o1, _) :: _) _ none => o1 | _ => arcSz8
  let hd_im : TupleHeadLayout := match arcFnLocTy fIm t4_im with | .Tuple _ h none => h | _ => ⟨⟨24⟩, ⟨3⟩, none⟩
  ihave #Him := std_live_fn_spec_deallocateImpl arc_widePtrWf rfl rfl env TermPost fIm fRt deallocImplRtName pRt
    t4_im t5_im t6_im b0_im w1_im b1_im (bbAt fIm w1_im).statements uw1_im off0_im off1_im hd_im p_g (.own 1) aid ptr arcInnerU64Ty arcSz16 arcAl8 8
    (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) hwfIm rfl (by sc) (by sc) (by dc) (by dc)
    (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    hpRt hfrRt hwfRt hvszRt (by sc) (by sc) ⟨ln 1, ln 2, by sc, by sc, by sc⟩ $$ Hrt
  let f := globalDeallocMfn; let b0 := f.start; let sl := slLocs (bbAt f b0).statements
  let t4 := sl[0]?.getD dfltLoc; let t5 := sl[1]?.getD dfltLoc; let t6 := sl[2]?.getD dfltLoc
  let w1 := callNextBb (bbAt f b0); let uw1 := callUwBb (bbAt f b0); let b1 := gotoBb (bbAt f w1)
  have hwf := (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get globalDeallocName = some globalDeallocMfn)).1
  iapply (std_live_fn_spec_globalDeallocate arc_widePtrWf env TermPost f fIm deallocImplName pIm
    t4 t5 t6 b0 w1 b1 (bbAt f w1).statements uw1 p_g (.own 1) aid ptr arcInnerU64Ty arcSz16 arcAl8 8
    (hpc ▸ hwf) rfl (by sc) (by sc) (by dc) (by dc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    hpIm hfrIm hwfIm hvszIm (by sc) (by sc) ⟨ln 1, ln 2, ln 3, by sc, by sc, by sc, by sc⟩)
  iexact Him

arc_norm_ty arcBoxDropArgTy := arcFnLocTy boxDropInnerMfn (ln 1)
private def arcBoxDropPointee : PointeeInfo := pointeeOf arcBoxDropArgTy
arc_norm_bb bdg_b0 := boxDropGlueInnerMfnFast.start
arc_norm_bb bdg_b1 := gotoBb (bbAt boxDropGlueInnerMfnFast bdg_b0)
arc_norm_loc bdg_t6 := (slLocs (bbAt boxDropGlueInnerMfnFast bdg_b1).statements)[0]?.getD dfltLoc
arc_norm_bb bdg_b2 := gotoBb (bbAt boxDropGlueInnerMfnFast bdg_b1)
arc_norm_loc bdg_t7 := (slLocs (bbAt boxDropGlueInnerMfnFast bdg_b2).statements)[0]?.getD dfltLoc
arc_norm_bb bdg_w1 := callNextBb (bbAt boxDropGlueInnerMfnFast bdg_b2)
arc_norm_bb bdg_b4 := gotoBb (bbAt boxDropGlueInnerMfnFast bdg_w1)
arc_norm_bb bdg_bRet := gotoBb (bbAt boxDropGlueInnerMfnFast bdg_b4)

private theorem shims_repack_1arg_raw_to_mutRef {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (callee_fr : StackFrame (BasicMem X86_64))
    (func : Function) (arg_ptrs : SpecList MrThinPtr) (args : SpecList (MrValue × MiniRust.Ty))
    (p_box : Pointer (BasicProvenance Unit))
    (hargs : func.args = [ln 1]) (hff : callee_fr.func = func)
    (hf1 : func.locals.get (ln 1) = some (mutRefTy arcBoxDropPointee))
    (hlen2 : arg_ptrs.length = args.length) (harg_eq : args = [(.Ptr p_box, stdThinRawTy)])
    (hpbox_meta : p_box.metadata = none) (hpbox_nz : p_box.thin_pointer.addr ≠ 0)
    (hpbox_al : arcAl8.isAligned p_box.thin_pointer.addr = true) :
    live_frame_args_pts X86_64 env callee_fr func.args arg_ptrs args ⊢@{IProp GF}
      ∃ (p1 : MrThinPtr), ⌜arg_ptrs = [p1]⌝ ∗
        live_frame_args_pts X86_64 env callee_fr func.args [p1] [(.Ptr p_box, mutRefTy arcBoxDropPointee)] := by
  have hlay_raw : stdThinRawTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := arc_rawPtr_layout
  have hlay_ref : (mutRefTy arcBoxDropPointee).layout? X86_64 = some (.Sized arcSz8 arcAl8) := by dc
  have hcompat_ref : checkAbiCompatibility (mutRefTy arcBoxDropPointee) (mutRefTy arcBoxDropPointee) = .ret true := by rw [checkAbiCompatibility.eq_def]; cbv
  subst harg_eq; rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen2
  rw [hargs]; unfold live_frame_args_pts; dsimp only [List.zip, List.zipWith, listSep]
  iintro ⟨Ha1, _⟩; iunfold live_frame_arg_pts at Ha1
  icases Ha1 with ⟨%id1, %sz1, %al1, %callee_ty, %⟨hloc1, hfty1, _, hprov1, hp1_pos, hp1_al, hlay1, hp1_inb⟩, Htok1, Hp1⟩
  have hct : callee_ty = mutRefTy arcBoxDropPointee := by rw [hff, hf1] at hfty1; cases hfty1; rfl
  have hsz : sz1 = arcSz8 := by rw [hct, hlay_ref] at hlay1; cases hlay1; rfl
  have hal : al1 = arcAl8 := by rw [hct, hlay_ref] at hlay1; cases hlay1; rfl
  have hp1_al' : arcAl8.isAligned p1.addr = true := hal ▸ hp1_al
  have hp1_inb' : SpecInt.inBounds (p1.addr + arcSz8.bytes) .Unsigned (Target.ptrSize X86_64) = true := hsz ▸ hp1_inb
  icases (live_place_pts_extract_val_valid env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_box) stdThinRawTy) $$ Hp1 with ⟨Hp1, #Hv1⟩
  ihave %hpbox_inb := (show val_valid X86_64 env (.Ptr p_box) stdThinRawTy ⊢
      ⌜SpecInt.inBounds p_box.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true⌝ by
    unfold val_valid ptr_valid; iintro ⟨%h, _⟩; ipureintro; exact h) $$ Hv1
  have Hval_ref : ⊢@{IProp GF} val_valid X86_64 env (.Ptr p_box) (mutRefTy arcBoxDropPointee) := by
    unfold mutRefTy val_valid ptr_valid PtrType.metaKind PtrType.safePointee; dsimp only
    have hbdp_l : arcBoxDropPointee.layout = .Sized arcSz8 arcAl8 := by sc
    have hbdp_i : arcBoxDropPointee.inhabited = true := by sc
    rw [hbdp_l]
    isplitr; { ipureintro; exact hpbox_inb }; isplitr; { ipureintro; rw [hpbox_meta]; exact trivial }
    iexists arcSz8, arcAl8; ipureintro; refine ⟨by rw [hpbox_meta]; rfl, by rw [hpbox_meta]; rfl, by dc, hpbox_nz, hpbox_al, hbdp_i⟩
  icases (live_place_pts_decode env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_box) stdThinRawTy) $$ Hp1 with ⟨%bs, %hdec_raw, Hraw, _⟩
  have hdec_ref : OptionT.run (@MiniRust.Ty.decode X86_64 _ (BasicProvenance Unit) instBEqProd (mutRefTy arcBoxDropPointee) bs) = .ret (some (.Ptr p_box)) := by
    unfold mutRefTy; rw [box_decode_ptr_none (.Ref .Mutable arcBoxDropPointee) bs rfl, ← box_decode_ptr_none (.Raw .None) bs rfl]; exact hdec_raw
  ihave Hp1_ref := (live_place_pts_of_decode env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_box) bs (mutRefTy arcBoxDropPointee) hdec_ref) $$ [Hraw] []
  · iapply (live_place_pts_raw_cast_ty env { ptr := p1.widen none, aligned := true } (.own 1) bs stdThinRawTy (mutRefTy arcBoxDropPointee) arcSz8 arcAl8 arcAl8 hlay_raw hlay_ref hp1_al') $$ Hraw
  · iapply Hval_ref
  iexists p1; isplitr; { ipureintro; rfl }
  isplitl [Htok1 Hp1_ref]
  · iunfold live_frame_arg_pts; iexists id1, arcSz8, arcAl8, (mutRefTy arcBoxDropPointee)
    isplitr; { ipureintro; exact ⟨hloc1, by rw [hff]; exact hf1, hcompat_ref, hprov1, hp1_pos, hp1_al', hlay_ref, hp1_inb'⟩ }
    isplitl [Htok1]; { rw [← hsz, ← hal]; iexact Htok1 }; iexact Hp1_ref
  · itrivial

private theorem shims_live_fn_spec_cast_arg1_raw_to_mutRef {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (rawTy : MiniRust.Ty) (hraw : rawTy = stdThinRawTy)
    (p_box : Pointer (BasicProvenance Unit)) (R : IProp GF) (Post : MrValue → IProp GF)
    (hargs : func.args = [ln 1]) (hf1 : func.locals.get (ln 1) = some (mutRefTy arcBoxDropPointee))
    (hpbox_nz : p_box.thin_pointer.addr ≠ 0) (hpbox_al : arcAl8.isAligned p_box.thin_pointer.addr = true) :
    live_fn_spec env TermPost func (fun args => iprop(⌜args = [(.Ptr p_box, mutRefTy arcBoxDropPointee)] ∧ p_box.metadata = none⌝ ∗ R)) Post ⊢@{IProp GF}
      live_fn_spec env TermPost func (fun args => iprop(⌜args = [(.Ptr p_box, rawTy)] ∧ p_box.metadata = none⌝ ∗ R)) Post := by
  subst hraw; unfold live_fn_spec live_fn_wp; iintro #Hspec; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨%⟨harg_eq, hpbox_meta⟩, HR⟩ Hret Hargs Hdst Hcont
  icases (shims_repack_1arg_raw_to_mutRef env callee_fr func arg_ptrs args p_box hargs hp.2.2.1 hf1 hp.2.2.2.2.2.2.2.2.2.1 harg_eq hpbox_meta hpbox_nz hpbox_al) $$ Hargs with ⟨%p1, %harg_ptrs, Hargs_ref⟩
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %([p1]) %([(.Ptr p_box, mutRefTy arcBoxDropPointee)]) %callee_ret_ty [] [HR] Hret Hargs_ref Hdst Hcont
  · ipureintro; rcases hp with ⟨hst, hret_ty, hff, hspa, hnb, hns, hex, hperm, hlen1, _, hsort⟩
    rw [harg_eq] at hlen1; rw [harg_ptrs] at hperm; exact ⟨hst, hret_ty, hff, hspa, hnb, hns, hex, hperm, hlen1, rfl, hsort⟩
  · isplitr; { ipureintro; exact ⟨rfl, hpbox_meta⟩ }; iexact HR

private theorem shims_evalValue_addrOf_deref_raw {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64)) (up : SpecList MrThinPtr)
    (r : LocalName) (r_ptr : MrThinPtr) (p_box : Pointer (BasicProvenance Unit)) (boxVal : MrValue) (Back : MrValue → IProp GF)
    (hfr : fr.func.locals.get r = some (mutRefTy arcBoxDropPointee)) (hr : fr.locals.get r = some r_ptr)
    (hwf_r : (mutRefTy arcBoxDropPointee).Wf X86_64 env.prog) (hmeta : p_box.metadata = none)
    (haligned : arcAl8.isAligned p_box.thin_pointer.addr = true) :
    let th : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    let p_bx : MrPlace := { ptr := p_box, aligned := true }
    live_place_pts X86_64 env { ptr := r_ptr.widen none, aligned := true } (.own 1) (.Ptr p_box) (mutRefTy arcBoxDropPointee) ∗
      liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) p_bx boxVal Back ⊢
      WPi embedLangStep tid (ExceptT.run (th.evalValueLang env (.AddrOf (.Deref (.Load (.Local r)) arcBoxInnerU64Ty) (.Raw .None)))) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤{{ res,
          ⌜res = ((.Ptr p_box, stdThinRawTy), th)⌝ ∗ val_valid X86_64 env (.Ptr p_box) stdThinRawTy ∗
          live_place_pts X86_64 env { ptr := r_ptr.widen none, aligned := true } (.own 1) (.Ptr p_box) (mutRefTy arcBoxDropPointee) ∗
          liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) p_bx boxVal Back }} := by
  intro th p_bx
  have hbdp_l : arcBoxDropPointee.layout = .Sized arcSz8 arcAl8 := by sc
  have hsz_r : env.computeSize arcBoxDropPointee.layout p_box.metadata = .ret arcSz8 := by rw [hbdp_l, hmeta]; rfl
  have hal_r : env.computeAlign arcBoxDropPointee.layout p_box.metadata = .ret arcAl8 := by rw [hbdp_l, hmeta]; rfl
  have hlay_bx : arcBoxInnerU64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := arc_boxInnerU64_layout
  have hty_lay := MiniRust.Ty.layout_eq_ret_of_layout? X86_64 arcBoxInnerU64Ty (.Sized arcSz8 arcAl8) hlay_bx
  apply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid); apply (iwp_evalPlace_deref_safe_live (threadWP env TermPost) NoErrPost tid); iintro ⟨Hr, Hh⟩
  icases (live_place_pts_extract_val_valid env { ptr := r_ptr.widen none, aligned := true } (.own 1) (.Ptr p_box) (mutRefTy arcBoxDropPointee)) $$ Hr with ⟨Hr, #Hv_r⟩
  icases (live_ptr_valid_of_val_valid env (.Ptr p_box) (.Ref .Mutable arcBoxDropPointee)) $$ Hv_r with ⟨%_, %heq_p, #Hpv⟩; cases heq_p
  ihave Hld := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid th env fr r (mutRefTy arcBoxDropPointee)
    r_ptr (.own 1) (.Ptr p_box) iprop(liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) p_bx boxVal Back)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr hwf_r
    (live_checkValueDeref_mutRefHandle (threadWP env TermPost) NoErrPost tid env p_bx boxVal arcBoxInnerU64Ty
      (.Ref .Mutable arcBoxDropPointee) arcBoxDropPointee arcSz8 arcAl8 Back rfl hsz_r hlay_bx) $$ [Hr Hh]; · iframe Hr Hh
  iapply IrisITree.wpi_wand $$ Hld; iintro %res1 ⟨%hres1, Hr', Hh'⟩; subst hres1; dsimp only
  iexists p_box, (.Ref .Mutable arcBoxDropPointee), arcBoxDropPointee, arcAl8, arcSz8, arcBoxDropPointee.layout, arcAl8, (.own 1), boxVal, arcBoxInnerU64Ty, arcAl8
  isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, hal_r, haligned, hsz_r, hty_lay, hal_r, hlay_bx⟩ }
  simp only [haligned]; iunfold liveMutRefD at Hh'; iunfold mutRefHandle at Hh'; icases Hh' with ⟨⟨Hpt, #Hinb⟩, Hback⟩
  isplitl [Hpt]; { iexact Hpt }; isplitr; { iapply (arc_iprop_eq_entails ?_) $$ Hinb; rfl }; iintro Hpt'
  iexists callers, fr, iprop(liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) p_bx boxVal Back)
  isplitr
  · ipureintro; refine ⟨rfl, ?_⟩; iintro HD
    ihave Hns := iwp_checkPtrDerefLang_nonSafe (threadWP env TermPost) NoErrPost tid env p_box (.Raw .None) rfl $$ []; { itrivial }
    iapply IrisITree.wpi_wand $$ Hns; iintro %_ _; iexact HD
  isplitr
  · iunfold ptr_valid at Hpv; icases Hpv with ⟨%hinb0, _⟩; unfold ptr_valid; dsimp only [PtrType.metaKind, PtrType.safePointee]
    ipureintro; refine ⟨hinb0, ?_, trivial⟩; rw [hmeta]; trivial
  isplitl [Hpt' Hback]; { iunfold liveMutRefD; iunfold mutRefHandle; isplitl [Hpt']; { dsimp only [p_bx]; iframe Hpt' Hinb }; iexact Hback }
  iintro ⟨#Hpv_raw, Hh''⟩; isplitr; { itrivial }; isplitr; { iunfold val_valid; iexact Hpv_raw }; iframe Hr' Hh''

noncomputable def boxDropGlueInnerSpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (pc : ProgCtx X86_64) (p_box : MrPlace) (aid : AllocId) (ptr : MrThinPtr) (inVal : MrValue) (Back : MrValue → IProp GF) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr p_box.ptr, arcRawPtrTy)] ∧ p_box.ptr.metadata = none⌝ ∗
    liveMutRefD X86_64 pc.env arcBoxInnerU64Ty (Target.ptrSize X86_64) { ptr := p_box.ptr, aligned := true } (.Ptr (ptr.widen none)) Back ∗
    stackSlotTok X86_64 aid .Heap ptr.addr arcSz16 arcAl8 ∗
    live_place_pts X86_64 pc.env (arcInnerU64Layout.innerPlace ptr) (.own 1) inVal arcInnerU64Ty ∗ arcStaticCacheInv pc.env)
  Post := fun _ rv => iprop(
    ⌜rv = unitValue⌝ ∗ liveMutRefD X86_64 pc.env arcBoxInnerU64Ty (Target.ptrSize X86_64) { ptr := p_box.ptr, aligned := true } (.Ptr (ptr.widen none)) Back)

private theorem arc_boxDropInner_live_fn_spec_of_cache {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (p_box : Pointer (BasicProvenance Unit)) (hpbox_nz : p_box.thin_pointer.addr ≠ 0) (hpbox_al : arcAl8.isAligned p_box.thin_pointer.addr = true)
    (aid : AllocId) (ptr : MrThinPtr) (hprov : ptr.provenance = some (aid, ())) (Back : MrValue → IProp GF) :
    arcStaticCacheInv env ⊢@{IProp GF} live_fn_spec env TermPost boxDropInnerMfn
        (fun args => iprop(⌜args = [(.Ptr p_box, stdThinRawTy)] ∧ p_box.metadata = none⌝ ∗
          liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) { ptr := p_box, aligned := true } (.Ptr (ptr.widen none)) Back ∗
          stackSlotTok X86_64 aid .Heap (ptr.widen none).thin_pointer.addr arcSz16 arcAl8 ∗
          live_place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) arcInnerU64Ty))
        (fun rv => iprop(⌜rv = .Tuple []⌝ ∗
          liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) { ptr := p_box, aligned := true } (.Ptr (ptr.widen none)) Back)) := by
  iintro #Hcache
  obtain ⟨pNap, hpNap, hfrNap, hwfNap, hvszNap⟩ := arc_dom_resolve env hpc hdom nnAsPtrInnerName nnAsPtrInnerMfn (by sc)
  let tmp_nap := (slLocs (bbAt nnAsPtrInnerMfn nnAsPtrInnerMfn.start).statements)[0]?.getD dfltLoc
  have hnap_spec := std_live_fn_spec_nonNullAsPtr (GF := GF) arc_widePtrWf env TermPost nnAsPtrInnerMfn
    tmp_nap nnAsPtrInnerMfn.start .None ptr none (Or.inl rfl) rfl hwfNap rfl (by sc) (by sc) (by dc) (by dc) (by dc) (by sc) (by sc) (by sc) (by sc)
  obtain ⟨pBap, hpBap, hfrBap, hwfBap, hvszBap⟩ := arc_dom_resolve env hpc hdom boxedAsPtrInnerName boxedAsPtrInnerMfn (by sc)
  let fBap := boxedAsPtrInnerMfn; let b0_bp := fBap.start; let t2_bp := (slLocs (bbAt fBap b0_bp).statements)[0]?.getD dfltLoc
  let b3_bp := callNextBb (bbAt fBap b0_bp); let b2_bp := (callUwBb (bbAt fBap b0_bp)).getD dfltBb
  let b1_bp := gotoBb (bbAt fBap b3_bp); let boxRawTy := arcFnLocTy fBap (ln 1)
  let allocTy : MiniRust.Ty := match boxRawTy with | .Tuple (_ :: (_, aty) :: _) _ none => aty | _ => MiniRust.unitTy
  let allocHead : TupleHeadLayout := match allocTy with | .Tuple _ h none => h | _ => ⟨arcSz0, arcAl1, none⟩
  let hdLay : TupleHeadLayout := match boxRawTy with | .Tuple _ h none => h | _ => ⟨arcSz8, arcAl8, none⟩
  let off1 : Offset := match boxRawTy with | .Tuple (_ :: (o1, _) :: _) _ none => o1 | _ => arcSz8
  have hnap_spec' : ⊢@{IProp GF} live_fn_spec env TermPost nnAsPtrInnerMfn
      (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), nonNullTy .None)] ∧ SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ ptr.addr ≠ 0⌝))
      (fun rv => iprop(⌜rv = .Ptr (ptr.widen none)⌝)) := hnap_spec
  ihave #Hbap := live_fn_spec_boxed_as_ptr arc_widePtrWf env TermPost fBap nnAsPtrInnerMfn nnAsPtrInnerName
    (ln 0) (ln 1) t2_bp (ln 1) b0_bp b1_bp b2_bp b3_bp boxRawTy allocTy hdLay off1 (bbAt fBap b3_bp).statements ptr (.Tuple [])
    (by sc) (by sc) (by cbv) hwfBap (by sc) (by sc) rfl (by dc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    pNap hpNap hfrNap hwfNap hvszNap (by sc) (by sc) (by sc) (by sc) $$ []; { iapply hnap_spec' }
  obtain ⟨pNnc, hpNnc, hfrNnc, hwfNnc, hvszNnc⟩ := arc_dom_resolve env hpc hdom nnCastInnerToU8Name nnCastInnerToU8Mfn (by sc)
  let fNnc := nnCastInnerToU8Mfn; let sl_nc := slLocs (bbAt fNnc fNnc.start).statements
  let t2_nc := sl_nc[0]?.getD dfltLoc; let t3_nc := sl_nc[1]?.getD dfltLoc; let t4_nc := sl_nc[2]?.getD dfltLoc; let t5_nc := sl_nc[3]?.getD dfltLoc
  let b3_nc := callNextBb (bbAt fNnc fNnc.start); let ub0_nc := callUwBb (bbAt fNnc fNnc.start); let b1_nc := gotoBb (bbAt fNnc b3_nc)
  have hnnc_spec : ⊢@{IProp GF} live_fn_spec env TermPost fNnc
      (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), nonNullTy .None)] ∧ SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ ptr.addr ≠ 0⌝))
      (fun rv => iprop(⌜rv = .Ptr (ptr.widen none)⌝)) :=
    BI.entails_trans hnap_spec (std_live_fn_spec_nonNullCast arc_widePtrWf env TermPost fNnc nnAsPtrInnerMfn nnAsPtrInnerName
      t2_nc t3_nc t4_nc t5_nc fNnc.start b1_nc b3_nc ub0_nc pNap ptr
      hwfNnc rfl (by sc) (by sc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
      (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) hpNap hfrNap hwfNap hvszNap (by sc) (by sc) (by sc) (by sc))
  obtain ⟨pBc, hpBc, hfrBc, hwfBc, hvszBc⟩ := arc_dom_resolve env hpc hdom boxedCastInnerName boxedCastInnerMfn (by sc)
  let fBc := boxedCastInnerMfn; let b0_bc := fBc.start; let sl0_bc := slLocs (bbAt fBc b0_bc).statements
  let t2_bc := sl0_bc[0]?.getD dfltLoc; let t3_bc := sl0_bc[1]?.getD dfltLoc
  let b3_bc := callNextBb (bbAt fBc b0_bc); let b2_bc := (callUwBb (bbAt fBc b0_bc)).getD dfltBb
  let b1_bc := gotoBb (bbAt fBc b3_bc); let t4_bc := (slLocs (bbAt fBc b1_bc).statements)[0]?.getD dfltLoc
  let u8BoxRawTy := arcFnLocTy fBc (ln 0); let allocTy_u8 := arcFnLocTy fBc t4_bc
  let hdLay_u8 : TupleHeadLayout := match u8BoxRawTy with | .Tuple _ h none => h | _ => ⟨arcSz8, arcAl8, none⟩
  let allocHead_u8 : TupleHeadLayout := match allocTy_u8 with | .Tuple _ h none => h | _ => ⟨arcSz0, arcAl1, none⟩
  let off_u8 : Offset := match u8BoxRawTy with | .Tuple (_ :: (o1, _) :: _) _ none => o1 | _ => arcSz8
  ihave #Hbc := live_fn_spec_boxed_cast arc_widePtrWf env TermPost fBc fNnc nnCastInnerToU8Name
    (ln 0) (ln 1) t2_bc t3_bc t4_bc (ln 1) b0_bc b1_bc b2_bc b3_bc boxRawTy u8BoxRawTy allocTy allocTy_u8 hdLay hdLay_u8 allocHead allocHead_u8 off1 off_u8
    (bbAt fBc b3_bc).statements ptr (by sc) (by sc) (by sc) (by sc) (by cbv) (by cbv) hwfBc (by sc) (by sc) rfl (by dc)
    (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    pNnc hpNnc hfrNnc hwfNnc hvszNnc (by sc) (by sc) (by sc) (by sc) $$ []; { iapply hnnc_spec }
  obtain ⟨pBann, hpBann, hfrBann, hwfBann, hvszBann⟩ := arc_dom_resolve env hpc hdom boxedAsNnPtrU8Name boxedAsNnPtrU8Mfn (by sc)
  have hbann_spec := live_fn_spec_boxed_as_non_null_ptr (GF := GF) arc_widePtrWf env TermPost
    boxedAsNnPtrU8Mfn (ln 0) (ln 1) boxedAsNnPtrU8Mfn.start u8BoxRawTy allocTy_u8 hdLay_u8 off_u8 ptr (.Tuple [])
    (by sc) (by sc) (by cbv) hwfBann (by sc) (by sc) rfl (by dc) (by sc) (by sc) (by sc) (by sc)
  obtain ⟨pBf, hpBf, hfrBf, hwfBf, hvszBf⟩ := arc_dom_resolve env hpc hdom boxedFromU8Name boxedFromU8Mfn (by sc)
  let fBf := boxedFromU8Mfn; let b0_bf := fBf.start; let t2_bf := (slLocs (bbAt fBf b0_bf).statements)[0]?.getD dfltLoc
  let b3_bf := callNextBb (bbAt fBf b0_bf); let b2_bf := (callUwBb (bbAt fBf b0_bf)).getD dfltBb; let b1_bf := gotoBb (bbAt fBf b3_bf)
  have hcompat_u8br : checkAbiCompatibility u8BoxRawTy u8BoxRawTy = .ret true := by rw [checkAbiCompatibility.eq_def]; cbv
  ihave #Hbf := live_fn_spec_boxed_from arc_widePtrWf env TermPost fBf boxedAsNnPtrU8Mfn boxedAsNnPtrU8Name
    (ln 0) (ln 1) t2_bf (ln 1) b0_bf b1_bf b2_bf b3_bf u8BoxRawTy allocTy_u8 hdLay_u8 off_u8 (bbAt fBf b3_bf).statements ptr (.Tuple [])
    (by sc) (by sc) (by cbv) hwfBf (by sc) (by sc) rfl (by dc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
    pBann hpBann hfrBann hwfBann hvszBann (by sc) (by sc) (by sc) (by sc) hcompat_u8br $$ []; { iapply hbann_spec }
  obtain ⟨pFv, hpFv, hfrFv, hwfFv, hvszFv⟩ := arc_dom_resolve env hpc hdom layoutForValRawInnerName layoutForValRawInnerMfn (by sc)
  obtain ⟨pSz, hpSz, hfrSz, hwfSz, hvszSz⟩ := arc_dom_resolve env hpc hdom layoutSizeName layoutSizeMfn (by sc)
  obtain ⟨pDa, hpDa, hfrDa, hwfDa, hvszDa⟩ := arc_dom_resolve env hpc hdom globalDeallocName globalDeallocMfn (by sc)
  have hwfBd := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get boxDropInnerName = some boxDropInnerMfn)).1
  let fBd := boxDropInnerMfn; let sl0_bd := slLocs (bbAt fBd bd_b0).statements
  let t2_bd := sl0_bd[0]?.getD dfltLoc; let t3_bd := sl0_bd[1]?.getD dfltLoc; let t4_bd := sl0_bd[2]?.getD dfltLoc
  let t5_bd := sl0_bd[3]?.getD dfltLoc; let t6_bd := sl0_bd[4]?.getD dfltLoc
  let uw1_bd := callUwBb (bbAt fBd bd_b0); let uw2_bd := callUwBb (bbAt fBd bd_bAsPtr); let slL_bd := slLocs (bbAt fBd bd_bLay).statements
  let t7_bd := slL_bd[0]?.getD dfltLoc; let t8_bd := slL_bd[1]?.getD dfltLoc; let t9_bd := slL_bd[2]?.getD dfltLoc
  let uw3_bd := callUwBb (bbAt fBd bd_bLay); let slJ_bd := slLocs (bbAt fBd boxDrop_bJoin).statements
  let t10_bd := slJ_bd[0]?.getD dfltLoc; let t11_bd := slJ_bd[1]?.getD dfltLoc; let t12_bd := slJ_bd[2]?.getD dfltLoc
  let t13_bd := slJ_bd[3]?.getD dfltLoc; let t14_bd := slJ_bd[4]?.getD dfltLoc
  let uw4_bd := callUwBb (bbAt fBd boxDrop_bJoin); let uw5_bd := callUwBb (bbAt fBd bd_bCast)
  let t15_bd := (slLocs (bbAt fBd bd_bFrom).statements)[0]?.getD dfltLoc
  let retagLay_bd := hasValidateLocal (bbAt fBd bd_bFrom).statements t15_bd; let uw6_bd := callUwBb (bbAt fBd bd_bFrom)
  have hwf_bx : arcBoxInnerU64Ty.Wf X86_64 env.prog := hpc ▸ arc_boxInnerU64_wf
  ihave #Hfv := arc_layoutForValRawInner_live_fn_spec env hpc TermPost hdom ptr $$ Hcache
  ihave #Hbd0 := (show _ ⊢@{IProp GF} live_fn_spec env TermPost fBd
      (fun args => iprop(⌜args = [(.Ptr p_box, mutRefTy arcBoxDropPointee)] ∧ p_box.metadata = none⌝ ∗
        liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) { ptr := p_box, aligned := true } (.Ptr (ptr.widen none)) Back ∗
        stackSlotTok X86_64 aid .Heap (ptr.widen none).thin_pointer.addr arcSz16 arcAl8 ∗
        live_place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) arcInnerU64Ty))
      (fun rv => iprop(⌜rv = .Tuple []⌝ ∗
        liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) { ptr := p_box, aligned := true } (.Ptr (ptr.widen none)) Back)) from
    std_live_fn_spec_boxDrop arc_widePtrWf rfl env TermPost fBd fBap layoutForValRawInnerMfn layoutSizeMfn fBc fBf globalDeallocMfn
      boxedAsPtrInnerName layoutForValRawInnerName layoutSizeName boxedCastInnerName boxedFromU8Name globalDeallocName
      t2_bd t3_bd t4_bd t5_bd t6_bd t7_bd t8_bd t9_bd t10_bd t11_bd t12_bd t13_bd t14_bd t15_bd
      (ln 1) (ln 1) (ln 1) (ln 1) (ln 1) (ln 2) (ln 3)
      bd_b0 bd_w1 bd_bAsPtr bd_w2 bd_bLay bd_w3 bd_bSize bd_bLoop bd_bZst bd_bNz boxDrop_bJoin
      bd_w4 bd_bCast bd_w5 bd_bFrom bd_w6 bd_bDealloc bd_bRet uw1_bd uw2_bd uw3_bd uw4_bd uw5_bd uw6_bd
      (bbAt fBd bd_w1).statements (bbAt fBd bd_w2).statements (bbAt fBd bd_w3).statements
      (bbAt fBd bd_w4).statements (bbAt fBd bd_w5).statements (bbAt fBd bd_w6).statements retagLay_bd
      arcBoxInnerU64Ty arcInnerU64Ty boxRawTy u8BoxRawTy allocTy allocTy_u8 arcBoxInnerPointee arcBoxDropPointee hdLay hdLay_u8 allocHead allocHead_u8 off1 off_u8
      p_box (ptr.widen none) arcSz16 arcAl8 8 aid Back pBap pFv pSz pBc pBf pDa
      arcBoxInnerU64_eq (by sc) (by sc) hwf_bx arcBoxInnerPointee_layout (by dc) isValidStdAlign_eight
      (by sc) (by sc) (by sc) (by dc) (by sc) (by sc) (by cbv) (by cbv) hwfBd (by sc) (by sc) (by sc) (by dc) (by dc)
      (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
      (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
      (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
      hpBap hfrBap hwfBap hvszBap (by sc) (by sc) (by sc) (by sc) hpFv hfrFv hwfFv hvszFv (by sc) (by sc) (by sc) (by sc)
      hpSz hfrSz hwfSz hvszSz (by sc) (by sc) ⟨ln 1, by sc, by sc⟩ hpBc hfrBc hwfBc hvszBc (by sc) (by sc) (by sc) (by sc)
      hpBf hfrBf hwfBf hvszBf (by sc) (by sc) (by sc) (by sc) hpDa hfrDa hwfDa hvszDa (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)) $$ []
  · isplitr; { iapply (arc_iprop_eq_entails ?_) $$ Hbap; rfl }
    isplitr; { iapply (arc_iprop_eq_entails ?_) $$ Hfv; rfl }
    isplitr; { iintro %p_l; iapply (arc_layoutSize_live_fn_spec env hpc TermPost p_l (.own (Qp.half 1)) arcSz16.bytes 8) }
    isplitr; { iapply (arc_iprop_eq_entails ?_) $$ Hbc; rfl }
    isplitr; { iapply (arc_iprop_eq_entails ?_) $$ Hbf; rfl }
    · iintro %pg; ihave Hgd := arc_globalDeallocate_live_fn_spec env hpc TermPost hdom aid ptr hprov pg; iapply (arc_iprop_eq_entails ?_) $$ Hgd; rfl
  iapply (shims_live_fn_spec_cast_arg1_raw_to_mutRef env TermPost fBd stdThinRawTy rfl p_box _ _ (by sc) (by sc) hpbox_nz hpbox_al) $$ Hbd0

theorem arc_boxDropGlueInner_live_fn_spec_of_cache {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (p_box : Pointer (BasicProvenance Unit)) (hpbox_nz : p_box.thin_pointer.addr ≠ 0) (hpbox_al : arcAl8.isAligned p_box.thin_pointer.addr = true)
    (aid : AllocId) (ptr : MrThinPtr) (hprov : ptr.provenance = some (aid, ())) (inVal : MrValue) (Back : MrValue → IProp GF) :
    let hpPlace := arcInnerU64Layout.innerPlace ptr
    let p_bx : MrPlace := { ptr := p_box, aligned := true }
    arcStaticCacheInv env ⊢@{IProp GF} live_fn_spec env TermPost boxDropGlueInnerMfn
        (fun args => iprop(⌜args = [(.Ptr p_box, arcRawPtrTy)] ∧ p_box.metadata = none⌝ ∗
          liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) p_bx (.Ptr (ptr.widen none)) Back ∗
          stackSlotTok X86_64 aid .Heap ptr.addr arcSz16 arcAl8 ∗ live_place_pts X86_64 env hpPlace (.own 1) inVal arcInnerU64Ty))
        (fun rv => iprop(⌜rv = unitValue⌝ ∗ liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) p_bx (.Ptr (ptr.widen none)) Back)) := by
  intro hpPlace p_bx; rw [boxDropGlueInnerMfn_fast_eq]
  obtain ⟨pBd, hpBd, hfrBd, hwfBd, hvszBd⟩ := arc_dom_resolve env hpc hdom boxDropInnerName boxDropInnerMfn (by sc)
  obtain ⟨_, _, _, hwfBap, _⟩ := arc_dom_resolve env hpc hdom boxedAsPtrInnerName boxedAsPtrInnerMfn (by sc)
  let boxRawTy := arcFnLocTy boxedAsPtrInnerMfn (ln 1)
  let allocTy : MiniRust.Ty := match boxRawTy with | .Tuple (_ :: (_, aty) :: _) _ none => aty | _ => MiniRust.unitTy
  let allocHead : TupleHeadLayout := match allocTy with | .Tuple _ h none => h | _ => ⟨arcSz0, arcAl1, none⟩
  let hdLay : TupleHeadLayout := match boxRawTy with | .Tuple _ h none => h | _ => ⟨arcSz8, arcAl8, none⟩
  let off1 : Offset := match boxRawTy with | .Tuple (_ :: (o1, _) :: _) _ none => o1 | _ => arcSz8
  let f := boxDropGlueInnerMfnFast; let fBd := boxDropInnerMfn
  have hwf := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get boxDropGlueInnerName = some f)).1
  have hf0 : f.locals.get (ln 0) = some MiniRust.unitTy := rfl; have hf1 : f.locals.get (ln 1) = some (mutRefTy arcBoxDropPointee) := by sc
  have hf6 : f.locals.get bdg_t6 = some stdThinRawTy := (by sc); have hf7 : f.locals.get bdg_t7 = some MiniRust.unitTy := by sc
  have hwf0 := (Function.wf_locals_get hwf hf0).1; have hwf1 := (Function.wf_locals_get hwf hf1).1; have hwf6 := (Function.wf_locals_get hwf hf6).1
  have hwf_bx : arcBoxInnerU64Ty.Wf X86_64 env.prog := hpc ▸ arc_boxInnerU64_wf
  have hwf_br : boxRawTy.Wf X86_64 env.prog := (Function.wf_locals_get hwfBap (by sc : boxedAsPtrInnerMfn.locals.get (ln 1) = some boxRawTy)).1
  have hwf_nn : (nonNullTy .None).Wf X86_64 env.prog := stdNonNullThinTy_wf_X86_64 env.prog
  have hlay0 : MiniRust.unitTy.layout? X86_64 = some (.Sized Size.ZERO Align.ONE) := rfl
  have hlay1 : (mutRefTy arcBoxDropPointee).layout? X86_64 = some (.Sized arcSz8 arcAl8) := by dc
  have hlay6 : stdThinRawTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := arc_rawPtr_layout
  have hlay_bx : arcBoxInnerU64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := arc_boxInnerU64_layout
  have hsz0 : Target.validSize X86_64 Size.ZERO = true := (by dc); have hsz8 : Target.validSize X86_64 arcSz8 = true := by dc
  have habi_raw_ref : checkAbiCompatibility stdThinRawTy (mutRefTy arcBoxDropPointee) = .ret true := by rw [checkAbiCompatibility.eq_def]; cbv
  have hbb0 : f.blocks.get bdg_b0 = some (bbAt f bdg_b0) := (by sc); have hbb1 : f.blocks.get bdg_b1 = some (bbAt f bdg_b1) := by sc
  have hbb2 : f.blocks.get bdg_b2 = some (bbAt f bdg_b2) := (by sc); have hbbW1 : f.blocks.get bdg_w1 = some (bbAt f bdg_w1) := by sc
  have hbb4 : f.blocks.get bdg_b4 = some (bbAt f bdg_b4) := (by sc); have hbbRet : f.blocks.get bdg_bRet = some (bbAt f bdg_bRet) := by sc
  have hret_f : f.ret = ln 0 := rfl
  refine BI.entails_trans (arc_boxDropInner_live_fn_spec_of_cache env hpc TermPost hdom p_box hpbox_nz hpbox_al aid ptr hprov Back) ?_
  refine BI.entails_trans ?_ (shims_live_fn_spec_cast_arg1_raw_to_mutRef env TermPost f arcRawPtrTy rfl p_box _ _ (by sc) hf1 hpbox_nz hpbox_al)
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost f (ln 2) (ln 1) MiniRust.unitTy (mutRefTy arcBoxDropPointee)
    Size.ZERO arcSz8 Align.ONE arcAl8 _ _ (by sc) hf0 hf1 (by dc) (by dc) (by dc) hlay0 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨#Hbd, %⟨harg, hpbox_meta⟩, Hbox, Htok_heap, Hp_el⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg; rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hret_f] at hlive
  have hbdp_l : arcBoxDropPointee.layout = .Sized arcSz8 arcAl8 := by sc
  have hd_box : liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) p_bx (.Ptr (ptr.widen none)) Back ⊢
      WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr p_box) (mutRefTy arcBoxDropPointee))) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤{{ _u, liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) p_bx (.Ptr (ptr.widen none)) Back }} :=
    live_checkValueDeref_mutRefHandle (threadWP env TermPost) NoErrPost tid env p_bx (.Ptr (ptr.widen none)) arcBoxInnerU64Ty
      (.Ref .Mutable arcBoxDropPointee) arcBoxDropPointee arcSz8 arcAl8 Back rfl (by rw [hbdp_l, hpbox_meta]; rfl) hlay_bx
  iapply (live_wp_validate_local_ptr arc_widePtrWf env TermPost tid (fun _ _ => iprop(False))
    (callers ++ [caller_fr]) _ up _ (ln 1) true (mutRefTy arcBoxDropPointee) p1 (.Ptr p_box)
    (liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) p_bx (.Ptr (ptr.widen none)) Back))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact hd_box }
  inext; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hbox]; { iexact Hbox }; iintro Hp1 Hbox; arc_dsimp_fr
  iunfold liveMutRefD at Hbox; iunfold mutRefHandle at Hbox; icases Hbox with ⟨⟨Hbox_pts, #Hbox_inb⟩, Hbox_back⟩
  icases (live_place_pts_extract_val_valid env p_bx (.own 1) (.Ptr (ptr.widen none)) arcBoxInnerU64Ty) $$ Hbox_pts with ⟨Hbox_pts, #Hv_box⟩
  ihave #Hpv_box := (show val_valid X86_64 env (.Ptr (ptr.widen none)) arcBoxInnerU64Ty ⊢@{IProp GF} ptr_valid X86_64 env (ptr.widen none) (.Box arcBoxInnerPointee) from by
    rw [arcBoxInnerU64_eq]; simp [stdBoxTy, val_valid]) $$ Hv_box
  have hpv_pure : ptr_valid X86_64 env (ptr.widen none) (.Box arcBoxInnerPointee) ⊢@{IProp GF}
      ⌜SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧ ptr.addr ≠ 0 ∧ arcAl8.isAligned ptr.addr = true⌝ := by
    unfold ptr_valid; dsimp only [PtrType.metaKind, PtrType.safePointee]; rw [arcBoxInnerPointee_layout]
    simp [LayoutStrategy.metaKind, GlobalEnv.computeSize, GlobalEnv.computeAlign, ThinPointer.widen]
    iintro ⟨%hinb, _, %sz', %al', %hsz', %hal', _, %hnz', %hal_p, _⟩; cases hsz'; cases hal'; ipureintro; exact ⟨hinb, hnz', hal_p⟩
  icases hpv_pure $$ Hpv_box with %⟨hheap_inb, hheap_nz, hheap_al⟩
  have hval_box : ⊢@{IProp GF} val_valid X86_64 env (.Ptr (ptr.widen none)) arcBoxInnerU64Ty := by
    rw [arcBoxInnerU64_eq]; exact box_ptr_val_valid_box_of_alloc env arcBoxInnerPointee ptr arcSz16 arcAl8
      (by sc) arcBoxInnerPointee_layout arcBoxInnerPointee_inhabited (by dc) hheap_inb hheap_nz hheap_al
  ihave Hbox := (show live_place_pts X86_64 env p_bx (.own 1) (.Ptr (ptr.widen none)) arcBoxInnerU64Ty ∗ live_place_inbounds X86_64 p_bx (Target.ptrSize X86_64) ∗
        (∀ v', (live_place_pts X86_64 env p_bx (.own 1) v' arcBoxInnerU64Ty ∗ live_place_inbounds X86_64 p_bx (Target.ptrSize X86_64)) ={⊤}=∗ Back v') ⊢
      liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) p_bx (.Ptr (ptr.widen none)) Back by
    unfold liveMutRefD mutRefHandle; dsimp only; iintro ⟨Hp, #Hinb, Hb⟩; isplitl [Hp]; { isplitl [Hp]; { iexact Hp }; iexact Hinb }; iexact Hb) $$ [Hbox_pts Hbox_back]
  · iframe Hbox_pts Hbox_inb Hbox_back
  std_goto_hb hbb0; arc_dsimp_fr
  have hge6 : compare (ln 2) bdg_t6 ≠ .gt := (by dc); have hge7 : compare (ln 2) bdg_t7 ≠ .gt := by dc
  have hne01 : ln 0 ≠ ln 1 := (by dc); have hne06 : ln 0 ≠ bdg_t6 := (by dc); have hne16 : ln 1 ≠ bdg_t6 := by dc
  have hne07 : ln 0 ≠ bdg_t7 := (by dc); have hne17 : ln 1 ≠ bdg_t7 := (by dc); have hne67 : bdg_t6 ≠ bdg_t7 := by dc
  arc_sl_hl hlive pt6 id6 hprov6 Htok6 Hun6 at bdg_t6 with hbb1, hf6, hsz8; arc_dsimp_fr
  iapply (box_step_assign_transmute_field0_deref_boxRawAddr_uninit arc_widePtrWf env TermPost tid
    (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ bdg_t6 (ln 1) arcBoxInnerPointee arcBoxDropPointee
    arcBoxInnerU64Ty boxRawTy allocTy hdLay allocHead off1 pt6 p1 p_box ptr (.own 1) Back)
  { exact arcBoxInnerU64_eq }; { sc }
  { dsimp only [boxRawTy, allocTy, allocHead, hdLay, off1]; sc }; { dsimp only [boxRawTy, allocTy, allocHead, hdLay, off1]; sc }
  { dsimp only [boxRawTy, allocTy, allocHead, hdLay, off1]; sc }; { dsimp only [boxRawTy]; sc }; { dc }
  { exact hbb1 }; { rfl }; { rfl }; { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hf1 }; { exact hlive.get (by live_mem) }
  { exact hwf6 }; { exact hwf_br }; { exact hwf_nn }; { exact hwf1 }; { exact hwf_bx }; { exact hpbox_meta }
  { exact hbdp_l }; { sc }; { exact hpbox_al }; { exact hheap_inb }; { exact hheap_nz }; { exact hval_box }
  inext; isplitl [Hun6]; { iexact Hun6 }; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hbox]; { iexact Hbox }; iintro Hp6 Hp1 Hbox; arc_dsimp_fr
  iapply (box_step_placeMention_deref_raw_local env TermPost tid (fun _ _ => iprop(False))
    (callers ++ [caller_fr]) _ up _ bdg_t6 arcInnerU64Ty pt6 (.own 1) (ptr.widen none) arcSz16 arcAl8)
  { exact hbb1 }; { rfl }; { rfl }; { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hwf6 }; { rfl }; { exact arc_innerU64_layout }; { exact hheap_al }
  inext; isplitl [Hp6]; { iexact Hp6 }; iintro Hp6; arc_dsimp_fr; std_goto_hb hbb1; arc_dsimp_fr
  arc_sl_hl hlive pt7 id7 hprov7 Htok7 Hun7 at bdg_t7 with hbb2, hf7, hsz0; arc_dsimp_fr
  have hloc1_b2 := hlive.get (by live_mem : (ln 1, p1) ∈ _)
  ihave Hun_el := live_place_pts_to_uninit env hpPlace (.own 1) inVal arcInnerU64Ty $$ Hp_el
  let PreBd : SpecList (MrValue × MiniRust.Ty) → IProp GF := fun args =>
    iprop(⌜args = [(.Ptr p_box, stdThinRawTy)] ∧ p_box.metadata = none⌝ ∗
      liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) { ptr := p_box, aligned := true } (.Ptr (ptr.widen none)) Back ∗
      stackSlotTok X86_64 aid .Heap (ptr.widen none).thin_pointer.addr arcSz16 arcAl8 ∗
      live_place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) arcInnerU64Ty)
  let PostBd : MrValue → IProp GF := fun rv =>
    iprop(⌜rv = .Tuple []⌝ ∗ liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) { ptr := p_box, aligned := true } (.Ptr (ptr.widen none)) Back)
  iapply (live_wp_call_frame arc_widePtrWf env TermPost tid (fun _ _ => iprop(False))
    (callers ++ [caller_fr]) _ up _ boxDropInnerName stdFnPtrTy .Rust
    [.ByValue (.AddrOf (.Deref (.Load (.Local (ln 1))) arcBoxInnerU64Ty) (.Raw .None))]
    bdg_t7 bdg_w1 (callUwBb (bbAt f bdg_b2)) fBd pBd pt7 MiniRust.unitTy MiniRust.unitTy PreBd PostBd
    hbb2 rfl (by sc) hf7 (hlive.get (by live_mem)) hpBd hfrBd hwfBd hvszBd (by sc) (by sc) rfl std_abi_self_unit
    iprop(live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_box) (mutRefTy arcBoxDropPointee) ∗
      liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) p_bx (.Ptr (ptr.widen none)) Back ∗
      stackSlotTok X86_64 aid .Heap ptr.addr arcSz16 arcAl8 ∗ live_place_pts_uninit X86_64 env hpPlace (.own 1) arcInnerU64Ty)
    (live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_box) (mutRefTy arcBoxDropPointee))
    [(.Ptr p_box, stdThinRawTy)] ?_ (by sc) ?_)
  · dsimp only [evalArgsWP]; apply (iwp_evalArgumentLang_byValue (threadWP env TermPost) NoErrPost tid); iintro ⟨Hp1', Hbox', Htk', Hun'⟩
    ihave Hev := shims_evalValue_addrOf_deref_raw env TermPost tid (callers ++ [caller_fr])
      ⟨f, (fr_locals.insertOnly bdg_t6 pt6).insertOnly bdg_t7 pt7, .BackToCaller (some nb) ub caller_ret_ptr, bdg_b2, 0 + 1, ()⟩
      up (ln 1) p1 p_box (.Ptr (ptr.widen none)) Back hf1 hloc1_b2 hwf1 hpbox_meta hpbox_al $$ [Hp1' Hbox']; · iframe Hp1' Hbox'
    ieval (dsimp only [bdg_b2, pt6, pt7]) at Hev
    iapply IrisITree.wpi_wand $$ Hev; iintro %res ⟨%hres, #Hv_raw, Hp1', Hbox'⟩; subst hres; dsimp only [evalArgsWP, listSep]
    isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { isplitr; { iexact Hv_raw }; itrivial }
    isplitl [Hbox' Htk' Hun']
    · dsimp only [PreBd]; isplitr; { ipureintro; exact ⟨rfl, hpbox_meta⟩ }
      isplitl [Hbox']; { iapply (arc_iprop_eq_entails ?_) $$ Hbox'; rfl }
      isplitl [Htk']; { iapply (arc_iprop_eq_entails ?_) $$ Htk'; rfl }; iapply (arc_iprop_eq_entails ?_) $$ Hun'; rfl
    · iexact Hp1'
  · intro loc cval cty hc; have hargs_bd : fBd.args = [ln 1] := by sc
    rw [hargs_bd] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩; exact ⟨mutRefTy arcBoxDropPointee, by sc, habi_raw_ref, hwf6⟩
  inext; isplitl [Hun7]; { iexact Hun7 }; isplitl [Hp1 Hbox Htok_heap Hun_el]; { iframe Hp1 Hbox Htok_heap Hun_el }; isplitr; { iexact Hbd }
  iintro %rv7 Hp1 ⟨%hrv7, Hbox⟩ Hp7; subst hrv7; arc_dsimp_fr
  arc_sd_hb hlive Htok7 Hp7 at bdg_t7 with hbbW1, hf7; arc_dsimp_fr; std_goto_hb hbbW1; arc_dsimp_fr
  iapply (box_step_placeMention_deref_boxUnit env TermPost tid (fun _ _ => iprop(False))
    (callers ++ [caller_fr]) _ up _ (ln 1) arcBoxDropPointee arcBoxInnerU64Ty p1 p_box (.own 1) (.Ptr (ptr.widen none)) Back)
  { exact hbb4 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact hwf_bx }
  { exact hpbox_meta }; { exact hbdp_l }; { sc }; { exact hlay_bx }; { exact hpbox_al }
  inext; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hbox]; { iexact Hbox }; iintro Hp1 Hbox; arc_dsimp_fr; std_goto_hb hbb4; arc_dsimp_fr
  iapply (std_live_wp_assign_unitTuple_uninit arc_widePtrWf)
  { exact hbbRet }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf0 }
  inext; isplitl [Hun0]; { iexact Hun0 }; iintro Hp0; arc_dsimp_fr
  let Post_dg : MrValue → IProp GF := fun rv => iprop(⌜rv = unitValue⌝ ∗ liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) p_bx (.Ptr (ptr.widen none)) Back)
  iapply (live_wp_return_fn_live arc_widePtrWf (Post := Post_dg))
  { exact hbbRet }; { rfl }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { apply hlive.perm_ret [(bdg_t6, pt6), (ln 1, p1)]; { live_mem }
    { dsimp only; rw [hret_f, std_removeLocal_cons_ne (by dc), std_removeLocal_cons_eq, std_removeLocal_cons_ne (by dc)]; rfl } }
  { exact hprov0 }; { exact hlay0 }; { exact hwf0 }; { exact arc_unit_noSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitl [Htok6 Hp6 Htok1 Hp1]
  · dsimp only [listSep]
    isplitl [Htok6 Hp6]; { iapply (live_local_slot_res_of_pts env f bdg_t6 pt6 id6 arcSz8 arcAl8 (.Ptr (ptr.widen none)) stdThinRawTy hf6 hlay6 hprov6); iframe Htok6 Hp6 }
    isplitl [Htok1 Hp1]; { iapply (live_local_slot_res_of_pts env f (ln 1) p1 id1 arcSz8 arcAl8 (.Ptr p_box) (mutRefTy arcBoxDropPointee) hf1 hlay1 hprov1); iframe Htok1 Hp1 }
    itrivial
  · dsimp only [Post_dg]; isplitr; { ipureintro; rfl }; iexact Hbox

theorem boxDropGlueInnerMfn_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (p_box : Pointer (BasicProvenance Unit)) (hpbox_nz : p_box.thin_pointer.addr ≠ 0) (hpbox_al : arcAl8.isAligned p_box.thin_pointer.addr = true)
    (aid : AllocId) (ptr : MrThinPtr) (hprov : ptr.provenance = some (aid, ())) (inVal : MrValue) (Back : MrValue → IProp GF) :
    let hpPlace := arcInnerU64Layout.innerPlace ptr; let p_bx : MrPlace := { ptr := p_box, aligned := true };
    ⊢@{IProp GF} live_fn_spec env TermPost boxDropGlueInnerMfn
        (fun args => iprop((⌜args = [(.Ptr p_box, arcRawPtrTy)] ∧ p_box.metadata = none⌝ ∗
          liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) p_bx (.Ptr (ptr.widen none)) Back ∗
          stackSlotTok X86_64 aid .Heap ptr.addr arcSz16 arcAl8 ∗ live_place_pts X86_64 env hpPlace (.own 1) inVal arcInnerU64Ty) ∗ arcStaticCacheInv env))
        (fun rv => iprop(⌜rv = unitValue⌝ ∗ liveMutRefD X86_64 env arcBoxInnerU64Ty (Target.ptrSize X86_64) p_bx (.Ptr (ptr.widen none)) Back)) :=
  live_fn_spec_absorb_pers_pre env TermPost boxDropGlueInnerMfn (arcStaticCacheInv env) _ _
    (arc_boxDropGlueInner_live_fn_spec_of_cache env hpc TermPost hdom p_box hpbox_nz hpbox_al aid ptr hprov inVal Back)

theorem boxDropGlueInnerMfn_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (p_box : MrPlace) (hpbox_nz : p_box.ptr.thin_pointer.addr ≠ 0) (hpbox_al : arcAl8.isAligned p_box.ptr.thin_pointer.addr = true)
    (aid : AllocId) (ptr : MrThinPtr) (hprov : ptr.provenance = some (aid, ())) (inVal : MrValue) (Back : MrValue → IProp GF) :
    ⊢@{IProp GF} lfn_spec pc TermPost boxDropGlueInnerMfn (boxDropGlueInnerSpec (GF := GF) pc p_box aid ptr inVal Back) :=
  BI.entails_trans (boxDropGlueInnerMfn_live_fn_spec pc.env hpc TermPost hdom p_box.ptr hpbox_nz hpbox_al aid ptr hprov inVal Back)
    (lfn_spec_of_live_fn_spec_entails pc TermPost boxDropGlueInnerMfn (boxDropGlueInnerSpec pc p_box aid ptr inVal Back) _ _
      (fun _ _ => by unfold boxDropGlueInnerSpec; dsimp only; iintro ⟨H1, H2, H3, H4, H5⟩; isplitl [H1 H2 H3 H4]; { iframe H1 H2 H3 H4 }; iexact H5)
      (fun _ _ => .rfl))

end ArcStdlibInstantiations

end LLBC.Showcases.UnsafeCellAndArcImported
