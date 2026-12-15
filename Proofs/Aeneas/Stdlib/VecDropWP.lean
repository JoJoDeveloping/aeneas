/-
  High-Level `dropGlueFnSpec` / `CrateDropGlueEntry` Bridges for `Vec<T, Global>::drop_glue`
  and Recursive `Node` `drop_glue` (`Aeneas.Stdlib.VecDropWP`, Milestone `M71b`).

  Companion module extracted from `VecPopIndexDropWP.lean` so both modules stay compact and fast:
  - **Section 1 (`VecDropGlueSection`)**: `Vec<T, Global>::drop_glue` (`dropGlueFnSpec_lfn_wp_of_vecDropGlueSpec`,
      `dropGlueFnSpec_of_vecDropGlueSpec`, `vecDropGlue_pureDrop_crate_lfn_wp`, `vecDropGlue_elemLoop_crate_lfn_wp`).
  - **Section 2 (`NodeDropGlueSection`)**: `X86_64` specialization `dropGlueFnSpec_of_vecDropGlueHiRelSpec`,
      `placeInboundsFor_nodeRecHiTyRel`, `dropGlueFnSpec_lfn_wp_of_nodeDropGlueSpec`,
      `dropGlueFnSpec_of_nodeDropGlueSpec`, and `nodeDropGlue_crate_lfn_wp`.
  - **Section 3 (`SanityCanaries`)**: Silent kernel sanity canaries (`private example`).
-/
import Proofs.Aeneas.Stdlib.VecPopIndexDropWPCore
import Proofs.Aeneas.Stdlib.VecDropWPCore
import Proofs.Aeneas.IrisWP.OwnStateSpecs

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.IrisWP _root_.Aeneas.Sym _root_.Aeneas.ITree

section VecDropGlueSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem placeInboundsFor_vecHiTyRelWithSem_wp
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (vecAl : Align)
    (hlay_vec : vecSem.resolvedTy.ty.layout? T = some (_root_.MiniRust.LayoutStrategy.Sized ((Target.ptrSize T).mulNat 3) vecAl))
    (p_v : MrPlace) :
    PlaceInboundsFor (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) p_v ⊢@{IProp GF}
      live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) := by
  have hlay : (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).semInterp.resolvedTy.ty.layout? T =
      some (_root_.MiniRust.LayoutStrategy.Sized ((Target.ptrSize T).mulNat 3) vecAl) := hlay_vec
  exact PlaceInboundsFor_sized_live hlay

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem live_frame_args_pts_congr {env : GlobalEnv (BasicMem T)} {fr : StackFrame (BasicMem T)}
    {locs₁ locs₂ : List LocalName} {ptrs₁ ptrs₂ : List (ThinPointer (BasicProvenance Unit))}
    {args₁ args₂ : SpecList (MrValue × _root_.MiniRust.Ty)}
    (hl : locs₁ = locs₂) (hp : ptrs₁ = ptrs₂) (ha : args₁ = args₂) :
    live_frame_args_pts T env fr locs₁ ptrs₁ args₁ ⊢@{IProp GF}
      live_frame_args_pts T env fr locs₂ ptrs₂ args₂ := by
  subst hl hp ha; exact BI.entails_refl

/-- Lift `vecDropGlueSpec` (at `.Raw .None` and `vecSize := (Target.ptrSize T).mulNat 3`)
    directly into `OwnStateSpecs.dropGlueFnSpec` for `(vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst)`. -/
theorem dropGlueFnSpec_lfn_wp_of_vecDropGlueSpec
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (vecAl : Align)
    (hlay_vec : vecSem.resolvedTy.ty.layout? T = some (_root_.MiniRust.LayoutStrategy.Sized ((Target.ptrSize T).mulNat 3) vecAl))
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_v : MrPlace) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF) :
    (∀ v_vec : LLBCVal,
      lfn_wp pc TermPost func
        (vecDropGlueSpec H_T elemSz elemAl vecSem br hZst (.Raw .None) ((Target.ptrSize T).mulNat 3)
          MSpecs TermPost p_v xs v_vec Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (dropGlueFnSpec pc MSpecs TermPost (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) .None p_v xs Ψ) := by
  unfold lfn_wp live_fn_wp
  iintro Hwp %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold dropGlueFnSpec at Hpre
  icases Hpre with ⟨%v_vec, %⟨ha, hmeta, hal, hnz⟩, Hown, #Hinb, Hpool_u, Hwp_it⟩
  have hmeta' : p_v.ptr.metadata = none := (placeMetaOkFor_none_iff p_v).mp hmeta
  have h_inb_ent :
      PlaceInboundsFor (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) p_v ⊢@{IProp GF}
        live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) :=
    placeInboundsFor_vecHiTyRelWithSem_wp H_T elemSz elemAl vecSem br hZst vecAl hlay_vec p_v
  icases h_inb_ent $$ Hinb with #Hinb'
  have h_drop_ent :
      ITREE_WP[MSpecs γt; TermPost] ((vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).dropItree xs) {{ Ψ }} ⊢@{IProp GF}
        ITREE_WP[MSpecs γt; TermPost] (vecDropItree H_T xs) {{ Ψ }} := by
    rw [show (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).dropItree xs = vecDropItree H_T xs from rfl]
  icases h_drop_ent $$ Hwp_it with Hwp_it
  iapply Hwp $$ %v_vec %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hown Hpool_u Hwp_it Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · iunfold vecDropGlueSpec
      isplitr; · ipureintro; exact ⟨ha, hmeta', hal, hnz⟩
      iframe Hpool_u Hown Hinb' Hwp_it
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold vecDropGlueSpec at Hpost
    icases Hpost with ⟨%hrv, Hpool_u', Hde, _, Hψ⟩
    iapply Hcont $$ %rv %cth [] [Hpool_u' Hde Hψ Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold dropGlueFnSpec; isplitr; · ipureintro; exact hrv
        iframe Hde Hpool_u' Hψ
      · iexact Hpool'

theorem dropGlueFnSpec_of_vecDropGlueSpec
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (vecAl : Align)
    (hlay_vec : vecSem.resolvedTy.ty.layout? T = some (_root_.MiniRust.LayoutStrategy.Sized ((Target.ptrSize T).mulNat 3) vecAl))
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_v : MrPlace) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF) :
    (∀ v_vec : LLBCVal,
      lfn_spec pc TermPost func
        (vecDropGlueSpec H_T elemSz elemAl vecSem br hZst (.Raw .None) ((Target.ptrSize T).mulNat 3)
          MSpecs TermPost p_v xs v_vec Ψ)) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (dropGlueFnSpec pc MSpecs TermPost (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) .None p_v xs Ψ) := by
  unfold lfn_spec
  iintro #Hspec; imodintro
  iapply (dropGlueFnSpec_lfn_wp_of_vecDropGlueSpec H_T elemSz elemAl vecSem br hZst vecAl hlay_vec MSpecs TermPost func p_v xs Ψ)
  iintro %v_vec; iapply Hspec

/-- Pure-drop `[HiPureDrop H_T]` `Vec<T, Global>::drop_glue` `CrateDropGlueEntry` `lfn_wp` bridge
    inside `CrateFnSpecsCharon_loeb`: delegates `rawVecDrop` lookup/proof under `□ ▷ CrateFnSpecsCharon`
    to `hBody` (`vecDropGlue_pureDrop_lfn_spec`) and lifts cleanly into `dropGlueFnSpec`. -/
theorem vecDropGlue_pureDrop_crate_lfn_wp
    {tbl : MonoTables} {krate : Crate} {fnEnv : CrateFnEnv T GF Eff pc krate}
    (H_T : HiTyRel T GF Eff pc) [HiPureDrop H_T]
    (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (vecAl : Align)
    (hlay_vec : vecSem.resolvedTy.ty.layout? T = some (_root_.MiniRust.LayoutStrategy.Sized ((Target.ptrSize T).mulNat 3) vecAl))
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func rawVecDropFn : Function)
    (hRawDrop :
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (p_v : MrPlace) (mv_raw : MrValue) (needsDealloc : Bool)
          (aid : AllocId) (ptr : MrPtr) (allocSz : Size) (bufTy : _root_.MiniRust.Ty),
          lfn_spec pc TermPost rawVecDropFn
            (rawVecDropSpec pc elemSz elemAl (.Raw .None) vecSem.resolvedTy.ty bufTy
              ((Target.ptrSize T).mulNat 3) p_v mv_raw needsDealloc aid ptr allocSz))
    (hBody :
      ∀ (p_v : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal) (Ψ : Unit → IProp GF),
        (∀ (mv_raw : MrValue) (needsDealloc : Bool)
            (aid : AllocId) (ptr : MrPtr) (allocSz : Size) (bufTy : _root_.MiniRust.Ty),
          lfn_spec pc TermPost rawVecDropFn
            (rawVecDropSpec pc elemSz elemAl (.Raw .None) vecSem.resolvedTy.ty bufTy
              ((Target.ptrSize T).mulNat 3) p_v mv_raw needsDealloc aid ptr allocSz)) -∗
        lfn_wp pc TermPost func
          (vecDropGlueSpec H_T elemSz elemAl vecSem br hZst (.Raw .None) ((Target.ptrSize T).mulNat 3)
            MSpecs TermPost p_v xs v_vec Ψ)) :
    ∀ (p_v : MrPlace) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF),
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        lfn_wp pc TermPost func
          (dropGlueFnSpec pc MSpecs TermPost (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) .None p_v xs Ψ) := by
  intro p_v xs Ψ
  iintro #Hspecs
  iapply (dropGlueFnSpec_lfn_wp_of_vecDropGlueSpec H_T elemSz elemAl vecSem br hZst vecAl hlay_vec MSpecs TermPost func p_v xs Ψ)
  iintro %v_vec
  iapply (hBody p_v xs v_vec Ψ)
  iintro %mv_raw %nd %aid %ptr %allocSz %bufTy
  ihave #Hraw := hRawDrop $$ Hspecs
  iapply Hraw

/-- Recursive element-destructor `Vec<T, Global>::drop_glue` `CrateDropGlueEntry` `lfn_wp` bridge
    inside `CrateFnSpecsCharon_loeb`: looks up `e_elem ∈ fnEnv.dropGlues` (`e_elem.H = H_T`) under
    `□ ▷ CrateFnSpecsCharon`, feeds both `▷ lfn_spec` (`dropGlueFnSpec`) and `rawVecDropSpec` into
    `hBody` (`vecDropGlue_elemLoop_lfn_spec`), and lifts cleanly into `dropGlueFnSpec`. -/
theorem vecDropGlue_elemLoop_crate_lfn_wp
    {tbl : MonoTables} {krate : Crate} {fnEnv : CrateFnEnv T GF Eff pc krate}
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (vecAl : Align)
    (hlay_vec : vecSem.resolvedTy.ty.layout? T = some (_root_.MiniRust.LayoutStrategy.Sized ((Target.ptrSize T).mulNat 3) vecAl))
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func elemDropFn rawVecDropFn : Function)
    {e_elem : CrateDropGlueEntry T GF Eff pc} (he_elem : e_elem ∈ fnEnv.dropGlues)
    (hH_elem : e_elem.H = H_T) (hmk_elem : e_elem.metaKind = .None)
    (hfn_elem : pc.env.prog.functions.get e_elem.fnName = some elemDropFn)
    (hRawDrop :
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (p_v : MrPlace) (mv_raw : MrValue) (needsDealloc : Bool)
          (aid : AllocId) (ptr : MrPtr) (allocSz : Size) (bufTy : _root_.MiniRust.Ty),
          lfn_spec pc TermPost rawVecDropFn
            (rawVecDropSpec pc elemSz elemAl (.Raw .None) vecSem.resolvedTy.ty bufTy
              ((Target.ptrSize T).mulNat 3) p_v mv_raw needsDealloc aid ptr allocSz))
    (hBody :
      ∀ (p_v : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal) (Ψ : Unit → IProp GF),
        (∀ p_el x_el Φ_el,
          ▷ lfn_spec pc TermPost elemDropFn (dropGlueFnSpec pc MSpecs TermPost H_T .None p_el x_el Φ_el)) -∗
        (∀ (mv_raw : MrValue) (needsDealloc : Bool)
            (aid : AllocId) (ptr : MrPtr) (allocSz : Size) (bufTy : _root_.MiniRust.Ty),
          lfn_spec pc TermPost rawVecDropFn
            (rawVecDropSpec pc elemSz elemAl (.Raw .None) vecSem.resolvedTy.ty bufTy
              ((Target.ptrSize T).mulNat 3) p_v mv_raw needsDealloc aid ptr allocSz)) -∗
        lfn_wp pc TermPost func
          (vecDropGlueSpec H_T elemSz elemAl vecSem br hZst (.Raw .None) ((Target.ptrSize T).mulNat 3)
            MSpecs TermPost p_v xs v_vec Ψ)) :
    ∀ (p_v : MrPlace) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF),
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        lfn_wp pc TermPost func
          (dropGlueFnSpec pc MSpecs TermPost (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) .None p_v xs Ψ) := by
  intro p_v xs Ψ
  iintro #Hspecs
  iapply (dropGlueFnSpec_lfn_wp_of_vecDropGlueSpec H_T elemSz elemAl vecSem br hZst vecAl hlay_vec MSpecs TermPost func p_v xs Ψ)
  iintro %v_vec
  iapply (hBody p_v xs v_vec Ψ)
  · iintro %p_el %x_el %Φ_el; inext
    have hlook := CrateFnSpecsCharon.lookup_dropGlue pc tbl TermPost MSpecs krate fnEnv
      he_elem p_el (hH_elem ▸ x_el) Φ_el hfn_elem
    rcases e_elem with ⟨_fn_e, H_e, mk_e⟩
    dsimp only at hH_elem hmk_elem hlook
    subst hH_elem; subst hmk_elem
    iapply hlook; iexact Hspecs
  · iintro %mv_raw %nd %aid %ptr %allocSz %bufTy
    ihave #Hraw := hRawDrop $$ Hspecs
    iapply Hraw

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem extract_rawPtr_inbounds_of_frame_args1
    (callee_fr : StackFrame (BasicMem T)) (argLoc : LocalName)
    (arg_ptr : ThinPointer (BasicProvenance Unit)) (p_node : MrPlace) :
    live_frame_args_pts T pc.env callee_fr [argLoc] [arg_ptr]
        [(.Ptr p_node.ptr, .Ptr (.Raw .None))] ⊢@{IProp GF}
      ⌜SpecInt.inBounds p_node.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
      live_frame_args_pts T pc.env callee_fr [argLoc] [arg_ptr]
        [(.Ptr p_node.ptr, .Ptr (.Raw .None))] := by
  unfold live_frame_args_pts
  simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Harg, Hnil⟩
  iunfold live_frame_arg_pts at Harg
  icases Harg with ⟨%id, %sz, %al, %cty, %hp, Htok, Hpts⟩
  icases live_place_pts_extract_val_valid pc.env _ (.own 1) (.Ptr p_node.ptr)
      (.Ptr (.Raw .None)) $$ Hpts with ⟨Hpts', #Hv⟩
  have h_inb :
      val_valid T pc.env (.Ptr p_node.ptr) (.Ptr (.Raw .None)) ⊢@{IProp GF}
        ⌜SpecInt.inBounds p_node.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝ := by
    unfold val_valid ptr_valid PtrType.metaKind PtrType.safePointee
    iintro ⟨%hi, _, _⟩; ipureintro; exact hi
  icases h_inb $$ Hv with %hinb
  isplitr; · ipureintro; exact hinb
  · isplitl [Htok Hpts']
    · iunfold live_frame_arg_pts; iexists id, sz, al, cty
      isplitr; · ipureintro; exact hp
      iframe Htok Hpts'
    · iexact Hnil

end VecDropGlueSection

section NodeDropGlueSection

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}}

private abbrev mrUnitTy : _root_.MiniRust.Ty := _root_.MiniRust.unitTy

/-- `X86_64` specialization lifting `vecDropGlueHiRelSpec` into `dropGlueFnSpec`. -/
theorem dropGlueFnSpec_of_vecDropGlueHiRelSpec
    {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_v : MrPlace) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF) :
    (∀ v_vec : LLBCVal,
      lfn_spec pc TermPost func (vecDropGlueHiRelSpec H_T elemSz elemAl hZst (.Raw .None) MSpecs TermPost p_v xs v_vec Ψ))
      ⊢@{IProp GF}
      lfn_spec pc TermPost func (dropGlueFnSpec pc MSpecs TermPost (vecHiTyRel H_T elemSz elemAl hZst) .None p_v xs Ψ) := by
  have hlay : (vecSemTyInterp_x86_64 (GF := GF) pc).resolvedTy.ty.layout? X86_64 =
      some (_root_.MiniRust.LayoutStrategy.Sized ((Target.ptrSize X86_64).mulNat 3) (Target.ptrAlign X86_64)) :=
    (vecResolvedTy_wf_x86_64 pc).layout_eq
  exact dropGlueFnSpec_of_vecDropGlueSpec H_T elemSz elemAl (vecSemTyInterp_x86_64 pc) (vecSemBridge_x86_64 pc)
    hZst (Target.ptrAlign X86_64) hlay MSpecs TermPost func p_v xs Ψ

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Extract `PlaceInboundsFor (nodeRecHiTyRel (GF := GF) Eff pc) p_node`. -/
theorem placeInboundsFor_nodeRecHiTyRel {pc : ProgCtx X86_64} (p_node : MrPlace) :
    PlaceInboundsFor (nodeRecHiTyRel (GF := GF) Eff pc) p_node =
      iprop(⌜SizedPlaceAddrBounds X86_64 p_node (Size.fromBytesConst 32) ⟨3⟩⌝ ∗
        live_place_inbounds X86_64 p_node (Size.fromBytesConst 32)) := by
  have hlay : (nodeRecHiTyRel (GF := GF) Eff pc).semInterp.resolvedTy.ty.layout? X86_64 =
      some (_root_.MiniRust.LayoutStrategy.Sized (Size.fromBytesConst 32) ⟨3⟩) := rfl
  exact PlaceInboundsFor_sized hlay

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem placeInboundsFor_nodeRecHiTyRel_live {pc : ProgCtx X86_64} (p_node : MrPlace) :
    PlaceInboundsFor (nodeRecHiTyRel (GF := GF) Eff pc) p_node ⊢@{IProp GF}
      live_place_inbounds X86_64 p_node (Size.fromBytesConst 32) := by
  rw [placeInboundsFor_nodeRecHiTyRel]; iintro ⟨_, #H⟩; iexact H

/-- Lift `nodeDropGlueSpec` (`VecHiRel.Node`) into `OwnStateSpecs.dropGlueFnSpec`, given the
    8-byte field-1 `SpecInt.inBounds` witness for `Node.children` and 1-arg `mfn.args`. -/
theorem dropGlueFnSpec_lfn_wp_of_nodeDropGlueSpec {pc : ProgCtx X86_64}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (p_node : MrPlace) (n : Node) (Ψ : Unit → IProp GF)
    (hinb8 : SpecInt.inBounds (p_node.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true) :
    (∀ v_node : LLBCVal,
      lfn_wp pc TermPost func (nodeDropGlueSpec pc (.Raw .None) MSpecs TermPost p_node n v_node Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func (dropGlueFnSpec pc MSpecs TermPost (nodeRecHiTyRel (GF := GF) Eff pc) .None p_node n Ψ) := by
  unfold lfn_wp live_fn_wp
  iintro Hwp %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold dropGlueFnSpec at Hpre
  icases Hpre with ⟨%v_node, %⟨ha, hmeta, hal, hnz⟩, Hown, #Hinb, Hpool_u, Hwp_it⟩
  have hmeta' : p_node.ptr.metadata = none := (placeMetaOkFor_none_iff p_node).mp hmeta
  have h_inb_ent :
      PlaceInboundsFor (nodeRecHiTyRel (GF := GF) Eff pc) p_node ⊢@{IProp GF}
        live_place_inbounds X86_64 p_node (Size.fromBytesConst 32) :=
    placeInboundsFor_nodeRecHiTyRel_live p_node
  icases h_inb_ent $$ Hinb with #Hinb'
  have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
  rw [ha] at hlen_ap
  rcases hargs_fn with ⟨argLoc, hfloc_eq⟩
  rcases arg_ptrs with _ | ⟨arg_ptr, _ | _⟩ <;> simp at hlen_ap
  ihave Hargs := live_frame_args_pts_congr hfloc_eq rfl ha $$ Hargs
  iapply threadWP_fupd
  icases (extract_rawPtr_inbounds_of_frame_args1 callee_fr argLoc arg_ptr p_node) $$ Hargs with
    ⟨%hinb0, Hargs⟩
  have h_nz_pos : 0 < p_node.ptr.thin_pointer.addr := by
    unfold SpecInt.inBounds SpecInt.bringInBounds at hinb0
    rw [show (Target.ptrSize X86_64).isZero = false from rfl,
      show (Target.ptrSize X86_64).raw = 8 from rfl] at hinb0
    simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hinb0
    dsimp only [Address] at hnz hinb0 ⊢
    have hge0 : 0 ≤ p_node.ptr.thin_pointer.addr := by
      rw [hinb0]; exact Int.emod_nonneg _ (by decide)
    have hlt : ∀ {a : Int}, 0 ≤ a → a ≠ 0 → 0 < a := fun h1 h2 => by omega
    exact hlt hge0 hnz
  have h_drop_ent :
      ITREE_WP[MSpecs γt; TermPost] ((nodeRecHiTyRel (GF := GF) Eff pc).dropItree n) {{ Ψ }} ⊢@{IProp GF}
        ITREE_WP[MSpecs γt; TermPost] (nodeDropItree n) {{ Ψ }} := by
    rw [show (nodeRecHiTyRel (GF := GF) Eff pc).dropItree n = nodeDropItree n from rfl]
  icases h_drop_ent $$ Hwp_it with Hwp_it
  imodintro
  ihave Hargs := live_frame_args_pts_congr hfloc_eq.symm rfl ha.symm $$ Hargs
  iapply Hwp $$ %v_node %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %([arg_ptr]) %args %callee_ret_ty [] [Hown Hpool_u Hwp_it Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · iunfold nodeDropGlueSpec
      isplitr; · ipureintro; exact ⟨ha, hmeta', hal, h_nz_pos, hinb8⟩
      iframe Hpool_u Hown Hinb' Hwp_it
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold nodeDropGlueSpec at Hpost
    icases Hpost with ⟨%hrv, Hpool_u', Hde, _, Hψ⟩
    iapply Hcont $$ %rv %cth [] [Hpool_u' Hde Hψ Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold dropGlueFnSpec; isplitr; · ipureintro; exact hrv
        iframe Hde Hpool_u' Hψ
      · iexact Hpool'

theorem dropGlueFnSpec_of_nodeDropGlueSpec {pc : ProgCtx X86_64}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (p_node : MrPlace) (n : Node) (Ψ : Unit → IProp GF)
    (hinb8 : SpecInt.inBounds (p_node.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true) :
    (∀ v_node : LLBCVal,
      lfn_spec pc TermPost func (nodeDropGlueSpec pc (.Raw .None) MSpecs TermPost p_node n v_node Ψ)) ⊢@{IProp GF}
      lfn_spec pc TermPost func (dropGlueFnSpec pc MSpecs TermPost (nodeRecHiTyRel (GF := GF) Eff pc) .None p_node n Ψ) := by
  unfold lfn_spec
  iintro #Hspec; imodintro
  iapply (dropGlueFnSpec_lfn_wp_of_nodeDropGlueSpec MSpecs TermPost func hargs_fn p_node n Ψ hinb8)
  iintro %v_node; iapply Hspec

/-- `CrateDropGlueEntry` soundness bridge for recursive `Node` (`VecHiRel.Node` with `children : Vec<Node>`):
    connects `nodeDropGlue_loeb_lfn_spec` (`VecDropWPCore`) with `OwnStateSpecs.dropGlueFnSpec`,
    discharging `SpecInt.inBounds (p_node.ptr.thin_pointer.addr + 8)` directly from
    `PlaceInboundsFor (nodeRecHiTyRel Eff pc) p_node` under `hAllocNoWrap` (`BasicMem` non-wrapping). -/
theorem nodeDropGlue_crate_lfn_wp {pc : ProgCtx X86_64}
    (hwide : Target.WidePtrWf X86_64)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (bufTyOf : Nat → _root_.MiniRust.Ty)
    (hbufLay : ∀ c : Nat, 0 < c → (bufTyOf c).layout? X86_64 = some (_root_.MiniRust.LayoutStrategy.Sized ⟨c * 32⟩ ⟨3⟩))
    (nodeDropFn vecDropFn dropElemsFn rawVecDropFn : Function)
    (vecDropName dropElemsName rawVecDropName : FnName)
    (vecDropPtr dropElemsPtr rawVecDropPtr : ThinPointer (BasicProvenance Unit))
    (t_ch c_vec c_el c_raw t_u : LocalName)
    (b0 w_vec b_ret vb0 w_el vb1 w_raw vb_ret : BbName)
    (w_vec_stmts w_el_stmts w_raw_stmts : List MiniRust.Statement)
    (uw_vec uw_el uw_raw : Option BbName)
    (hwf : nodeDropFn.Wf X86_64 pc.env.prog)
    (hargs : nodeDropFn.args = [ln 1]) (hret : nodeDropFn.ret = ln 0) (hstart : nodeDropFn.start = b0)
    (ht_ge : compare (ln 2) t_ch ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t_ch].Nodup)
    (hf0 : nodeDropFn.locals.get (ln 0) = some mrUnitTy)
    (hf1 : nodeDropFn.locals.get (ln 1) = some (.Ptr (.Raw .None)))
    (hf_ch : nodeDropFn.locals.get t_ch = some (.Ptr (.Raw .None)))
    (hbb0 : nodeDropFn.blocks.get b0 = some ⟨
      [.StorageLive t_ch,
       .Assign (.Local t_ch) (.AddrOf (.Field (.Deref (.Load (.Local (ln 1))) nodeCanonTy_x86_64) 1) (.Raw .None))],
      .Call (.Constant (.FnPointer vecDropName) (.Ptr .FnPtr)) nodeDropFn.calling_convention
        [.ByValue (.Load (.Local t_ch))] (.Local (ln 0)) (some w_vec) uw_vec, .Regular⟩)
    (hbbWVec : nodeDropFn.blocks.get w_vec = some ⟨w_vec_stmts, .Goto b_ret, .Regular⟩)
    (hwVec : w_vec_stmts = [] ∨ w_vec_stmts = [.Validate (.Local (ln 0)) false])
    (hbbRet : nodeDropFn.blocks.get b_ret = some ⟨[.StorageDead t_ch], .Return, .Regular⟩)
    (hv_ptr : pc.env.fn_ptrs.get vecDropName = some vecDropPtr)
    (hv_from : (pc.env.fnFromPtr (.Ptr (vecDropPtr.widen none))).run = .ret (.ok vecDropFn))
    (hv_wf : Function.Wf X86_64 vecDropFn pc.env.prog) (hv_vsz : vecDropFn.localsValidSize X86_64 = true)
    (hv_conv : nodeDropFn.calling_convention = vecDropFn.calling_convention)
    (hv_ret : vecDropFn.locals.get vecDropFn.ret = some mrUnitTy)
    (hv_args : vecDropFn.args = [c_vec]) (hv_a0 : vecDropFn.locals.get c_vec = some (.Ptr (.Raw .None)))
    (hvwf : vecDropFn.Wf X86_64 pc.env.prog) (hvargs : vecDropFn.args = [ln 1]) (hvret : vecDropFn.ret = ln 0)
    (hvstart : vecDropFn.start = vb0)
    (hvt_ge : compare (ln 2) t_u ≠ .gt)
    (hvt_nodup : [ln 0, ln 1, t_u].Nodup)
    (hvf0 : vecDropFn.locals.get (ln 0) = some mrUnitTy)
    (hvf1 : vecDropFn.locals.get (ln 1) = some (.Ptr (.Raw .None)))
    (hvf_u : vecDropFn.locals.get t_u = some mrUnitTy)
    (hvbb0 : vecDropFn.blocks.get vb0 = some ⟨[.StorageLive t_u],
      .Call (.Constant (.FnPointer dropElemsName) (.Ptr .FnPtr)) vecDropFn.calling_convention
        [.ByValue (.Load (.Local (ln 1)))] (.Local t_u) (some w_el) uw_el, .Regular⟩)
    (hvbbWEl : vecDropFn.blocks.get w_el = some ⟨w_el_stmts, .Goto vb1, .Regular⟩)
    (hvwEl : w_el_stmts = [] ∨ w_el_stmts = [.Validate (.Local t_u) false])
    (hvbb1 : vecDropFn.blocks.get vb1 = some ⟨[],
      .Call (.Constant (.FnPointer rawVecDropName) (.Ptr .FnPtr)) vecDropFn.calling_convention
        [.InPlace (.Local (ln 1))] (.Local (ln 0)) (some w_raw) uw_raw, .Regular⟩)
    (hvbbWRaw : vecDropFn.blocks.get w_raw = some ⟨w_raw_stmts, .Goto vb_ret, .Regular⟩)
    (hvwRaw : w_raw_stmts = [] ∨ w_raw_stmts = [.Validate (.Local (ln 0)) false])
    (hvbbRet : vecDropFn.blocks.get vb_ret = some ⟨[.StorageDead t_u], .Return, .Regular⟩)
    (hel_ptr : pc.env.fn_ptrs.get dropElemsName = some dropElemsPtr)
    (hel_from : (pc.env.fnFromPtr (.Ptr (dropElemsPtr.widen none))).run = .ret (.ok dropElemsFn))
    (hel_wf : Function.Wf X86_64 dropElemsFn pc.env.prog) (hel_vsz : dropElemsFn.localsValidSize X86_64 = true)
    (hel_conv : vecDropFn.calling_convention = dropElemsFn.calling_convention)
    (hel_ret : dropElemsFn.locals.get dropElemsFn.ret = some mrUnitTy)
    (hel_args : dropElemsFn.args = [c_el]) (hel_a0 : dropElemsFn.locals.get c_el = some (.Ptr (.Raw .None)))
    (hr_ptr : pc.env.fn_ptrs.get rawVecDropName = some rawVecDropPtr)
    (hr_from : (pc.env.fnFromPtr (.Ptr (rawVecDropPtr.widen none))).run = .ret (.ok rawVecDropFn))
    (hr_wf : Function.Wf X86_64 rawVecDropFn pc.env.prog) (hr_vsz : rawVecDropFn.localsValidSize X86_64 = true)
    (hr_conv : vecDropFn.calling_convention = rawVecDropFn.calling_convention)
    (hr_ret : rawVecDropFn.locals.get rawVecDropFn.ret = some mrUnitTy)
    (hr_args : rawVecDropFn.args = [c_raw]) (hr_a0 : rawVecDropFn.locals.get c_raw = some (.Ptr (.Raw .None)))
    (hAllocNoWrap :
      ∀ (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align),
        alloc_info (T := X86_64) id kind ba asz aal ⊢@{IProp GF}
          ⌜0 ≤ ba ∧ SpecInt.inBounds (ba + asz.bytes) .Unsigned (Target.ptrSize X86_64) = true⌝) :
    □ (∀ (p_c : MrPlace) (cs : List Node) (mv_v : MrValue) (ptr : MrPtr) (cap len : Int)
        (aid : AllocId) (allocSz : Size) (Φ : Unit → IProp GF),
      (∀ p_el n_el v_el Φ_el,
        lfn_spec pc TermPost nodeDropFn (nodeDropGlueSpec pc (.Raw .None) MSpecs TermPost p_el n_el v_el Φ_el)) -∗
      lfn_spec pc TermPost dropElemsFn
        (nodeChildrenDropElemsSpec pc MSpecs TermPost p_c cs mv_v ptr cap len aid allocSz Φ
          (cap ≠ 0 → VecHeaderPure X86_64 ⟨3⟩ ptr cap len cs.length ∧
            VecAllocPure X86_64 (Size.fromBytesConst 32) ⟨3⟩ ptr cap aid allocSz ∧
            len ≤ cap ∧ 0 < cap ∧ 0 < allocSz.bytesNat))) ∗
    (∀ (p_c : MrPlace) (mv_v : MrValue) (needsDealloc : Bool) (aid : AllocId) (ptr : MrPtr)
        (allocSz : Size) (bufTy : _root_.MiniRust.Ty),
      lfn_spec pc TermPost rawVecDropFn
        (rawVecDropSpec pc (Size.fromBytesConst 32) ⟨3⟩ (.Raw .None)
          (vecSemTyInterp_x86_64 (GF := GF) pc).resolvedTy.ty bufTy (Size.fromBytesConst 24)
          p_c mv_v needsDealloc aid ptr allocSz)) ⊢@{IProp GF}
      ∀ (p_node : MrPlace) (n : Node) (Ψ : Unit → IProp GF),
        lfn_wp pc TermPost nodeDropFn
          (dropGlueFnSpec pc MSpecs TermPost (nodeRecHiTyRel (GF := GF) Eff pc) .None p_node n Ψ) := by
  iintro Hpre %p_node %n %Ψ
  ihave #Hloeb := nodeDropGlue_loeb_lfn_spec hwide MSpecs TermPost bufTyOf hbufLay
    nodeDropFn vecDropFn dropElemsFn rawVecDropFn vecDropName dropElemsName rawVecDropName
    vecDropPtr dropElemsPtr rawVecDropPtr t_ch c_vec c_el c_raw t_u b0 w_vec b_ret vb0 w_el vb1 w_raw vb_ret
    w_vec_stmts w_el_stmts w_raw_stmts uw_vec uw_el uw_raw hwf hargs hret hstart ht_ge ht_nodup
    hf0 hf1 hf_ch hbb0 hbbWVec hwVec hbbRet hv_ptr hv_from hv_wf hv_vsz hv_conv hv_ret hv_args hv_a0
    hvwf hvargs hvret hvstart hvt_ge hvt_nodup hvf0 hvf1 hvf_u hvbb0 hvbbWEl hvwEl hvbb1 hvbbWRaw hvwRaw hvbbRet
    hel_ptr hel_from hel_wf hel_vsz hel_conv hel_ret hel_args hel_a0
    hr_ptr hr_from hr_wf hr_vsz hr_conv hr_ret hr_args hr_a0 $$ Hpre
  unfold lfn_wp live_fn_wp
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hdg, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold dropGlueFnSpec at Hdg
  icases Hdg with ⟨%v_node, %⟨ha, hmeta, hal, hnz⟩, Hown, #Hinb, Hpool_u, Hwp_it⟩
  have h_inb_ent :
      PlaceInboundsFor (nodeRecHiTyRel (GF := GF) Eff pc) p_node ⊢@{IProp GF}
        live_place_inbounds X86_64 p_node (Size.fromBytesConst 32) :=
    placeInboundsFor_nodeRecHiTyRel_live p_node
  icases h_inb_ent $$ Hinb with #Hinb'
  have hinb_ent2 :
      live_place_inbounds (GF := GF) X86_64 p_node (Size.fromBytesConst 32) ⊢@{IProp GF}
        iprop(∃ id kind ba asz aal,
          ⌜p_node.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p_node.ptr.thin_pointer.addr - ba ∧
            (p_node.ptr.thin_pointer.addr - ba) + (Size.fromBytesConst 32).bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := X86_64) id kind ba asz aal) := by
    unfold live_place_inbounds; exact BI.entails_refl
  icases hinb_ent2 $$ Hinb' with ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hge, %hle⟩, #Hinfo⟩
  icases (hAllocNoWrap id kind ba asz aal) $$ Hinfo with ⟨%hba0, %hinb_top⟩
  have hinb8 : SpecInt.inBounds (p_node.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true := by
    have h32 : (Size.fromBytesConst 32).bytes = (32 : Int) := rfl
    rw [h32] at hle
    dsimp only [Address] at hge hle hba0 ⊢
    exact specInt_inBounds_unsigned_le_sg (by omega) (by omega) hinb_top
  ihave Hwp_lift : lfn_wp pc TermPost nodeDropFn
      (dropGlueFnSpec pc MSpecs TermPost (nodeRecHiTyRel (GF := GF) Eff pc) .None p_node n Ψ) $$ []
  · iapply (dropGlueFnSpec_lfn_wp_of_nodeDropGlueSpec (pc := pc) MSpecs TermPost nodeDropFn ⟨ln 1, hargs⟩ p_node n Ψ hinb8)
    iintro %v_n
    ihave H_sp := Hloeb $$ %p_node %n %v_n %Ψ
    iunfold lfn_spec at H_sp
    icases H_sp with #H_wp
    iapply H_wp
  irevert Hwp_lift; unfold lfn_wp live_fn_wp; iintro Hwp_lift
  iapply Hwp_lift $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hown Hpool_u Hwp_it Hpool] Hret Hargs Hdst Hcont
  · ipureintro; exact hp
  · isplitr [Hpool]
    · iunfold dropGlueFnSpec; iexists v_node
      isplitr; · ipureintro; exact ⟨ha, hmeta, hal, hnz⟩
      iframe Hown Hinb Hpool_u Hwp_it
    · iexact Hpool

end NodeDropGlueSection

/-! ## Section 3: Silent Kernel Sanity Canaries (`private example`) -/

section SanityCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (vecAl : Align)
    (hlay_vec : vecSem.resolvedTy.ty.layout? T = some (.Sized ((Target.ptrSize T).mulNat 3) vecAl))
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_v : MrPlace) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF) :
    (∀ v_vec : LLBCVal,
      lfn_spec pc TermPost func
        (vecDropGlueSpec H_T elemSz elemAl vecSem br hZst (.Raw .None) ((Target.ptrSize T).mulNat 3)
          MSpecs TermPost p_v xs v_vec Ψ)) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (dropGlueFnSpec pc MSpecs TermPost (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) .None p_v xs Ψ) :=
  dropGlueFnSpec_of_vecDropGlueSpec H_T elemSz elemAl vecSem br hZst vecAl hlay_vec MSpecs TermPost func p_v xs Ψ

private example {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_v : MrPlace) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF) :
    (∀ v_vec : LLBCVal,
      lfn_spec pc TermPost func (vecDropGlueHiRelSpec H_T elemSz elemAl hZst (.Raw .None) MSpecs TermPost p_v xs v_vec Ψ))
      ⊢@{IProp GF}
      lfn_spec pc TermPost func (dropGlueFnSpec pc MSpecs TermPost (vecHiTyRel H_T elemSz elemAl hZst) .None p_v xs Ψ) :=
  dropGlueFnSpec_of_vecDropGlueHiRelSpec H_T elemSz elemAl hZst MSpecs TermPost func p_v xs Ψ

private example {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (p_node : MrPlace) (n : Node) (Ψ : Unit → IProp GF)
    (hinb8 : SpecInt.inBounds (p_node.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true) :
    (∀ v_node : LLBCVal,
      lfn_spec pc TermPost func (nodeDropGlueSpec pc (.Raw .None) MSpecs TermPost p_node n v_node Ψ)) ⊢@{IProp GF}
      lfn_spec pc TermPost func (dropGlueFnSpec pc MSpecs TermPost (nodeRecHiTyRel (GF := GF) Eff pc) .None p_node n Ψ) :=
  dropGlueFnSpec_of_nodeDropGlueSpec MSpecs TermPost func hargs_fn p_node n Ψ hinb8

end SanityCanaries

end Aeneas.Stdlib
