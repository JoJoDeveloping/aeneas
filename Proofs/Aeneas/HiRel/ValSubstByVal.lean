/-
  Per-Value Generic Substitution over `HiInstCtx` & `SemCtx.empty` (`Aeneas.HiRel.ValSubstByVal`).

  Companion to `Proofs.Aeneas.HiRel.ValSubstByValCore` providing Section 4 (per-value substitution
  for `evalOwnNoAddr`, `evalOwnPlace`, and `evalShrPlace` over `SemCtx.empty`) and Section 5
  (public `HiInstCtx`, `HiSubstCtx`, and `InstCtx` corollaries including `ownValPlace_subst_of_val`,
  `shrValPlace_subst_of_val`, `ownValNoAddr_subst_of_val`, and `concretizes_subst_of_val`).
-/
import Proofs.Aeneas.HiRel.ValSubstByValCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.HiRel

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC _root_.LLBC.Poly

/-! ## Section 4: Per-Value Substitution for `evalOwnNoAddr`, `evalOwnPlace`, & `evalShrPlace` -/

section EvalValSubstByVal

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

private theorem concretizesApp_ptrMetadata_subst
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (v : LLBCVal) (mv : MrValue)
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 = .ok rty)
    (hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 = .ok rTys)
    (hlist2 : TyApp.resolveList? T pc ctx.κ_caller (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs = .ok rTrs)
    (htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) = .ok rTrs)
    {base : PolyTyId}
    (hpty : getPolyTy? pc.bundle id = .ok (.PtrMetadata base)) :
    concretizesApp ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) v mv 64 ⊣⊢@{IProp GF}
      concretizesApp ctx.κ_caller (TyApp.polyWith nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) v mv 64 := by
  rw [concretizesApp_polyWith, concretizesApp_polyWith]
  unfold concretizesPolyApp
  rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty]
  cases rty.ty with
  | PatternedPrim inner _ => cases inner <;> exact bi_rfl
  | _ => exact bi_rfl

private theorem box_layout_prop_iff
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc)
    (innerApp₁ innerApp₂ : TyApp) (sz : Size) (al : Align)
    (hresEq : (TyApp.resolve? T pc ctx.κ_callee innerApp₁ false 64).toOption =
              (TyApp.resolve? T pc ctx.κ_caller innerApp₂ false 64).toOption) :
    (match TyApp.resolve? T pc ctx.κ_callee innerApp₁ false 64 with
     | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
     | .error _ => False) ↔
    (match TyApp.resolve? T pc ctx.κ_caller innerApp₂ false 64 with
     | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
     | .error _ => False) := by
  cases h1 : TyApp.resolve? T pc ctx.κ_callee innerApp₁ false 64 <;>
  cases h2 : TyApp.resolve? T pc ctx.κ_caller innerApp₂ false 64 <;>
  simp [h1, h2, Except.toOption] at hresEq ⊢
  rw [hresEq]

private theorem box_pure_prop_iff
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc)
    (innerApp₁ innerApp₂ : TyApp) (p' : MrPlace) (aid : AllocId) (sz : Size) (al : Align)
    (hresEq : (TyApp.resolve? T pc ctx.κ_callee innerApp₁ false 64).toOption =
              (TyApp.resolve? T pc ctx.κ_caller innerApp₂ false 64).toOption) :
    (p'.ptr.thin_pointer.provenance = some (aid, ()) ∧
      p'.ptr.metadata = none ∧
      p'.aligned = true ∧
      0 < p'.ptr.thin_pointer.addr ∧
      al.isAligned p'.ptr.thin_pointer.addr = true ∧
      (match TyApp.resolve? T pc ctx.κ_callee innerApp₁ false 64 with
       | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
       | .error _ => False)) ↔
    (p'.ptr.thin_pointer.provenance = some (aid, ()) ∧
      p'.ptr.metadata = none ∧
      p'.aligned = true ∧
      0 < p'.ptr.thin_pointer.addr ∧
      al.isAligned p'.ptr.thin_pointer.addr = true ∧
      (match TyApp.resolve? T pc ctx.κ_caller innerApp₂ false 64 with
       | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
       | .error _ => False)) := by
  have hl := box_layout_prop_iff ctx innerApp₁ innerApp₂ sz al hresEq
  exact ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, hl.mp f⟩,
    fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, hl.mpr f⟩⟩

private theorem adt_fields_subst_eq (tySub : List TyApp) (cSub : List Int)
    (trSub : List (TraitArg TyApp)) (assocSub : Nat → Nat → Option TyApp)
    (bundle : PolyBundle) (adt : PolyAdtDecl) (fids tArgs : List PolyTyId)
    (tyApps : List TyApp) (cArgs mConsts' : List Int) (trArgs : List (TraitArg TyApp))
    (trArgs' : List TraitRefId) (rTraits' : List ResolvedTraitRef) (nst : Bool) :
    (fids.map (fun fid => TyApp.poly fid
      (mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
      (buildTraitArgs bundle tyApps cArgs trArgs trArgs' rTraits'))).map
        (TyApp.subst tySub cSub trSub assocSub) =
      fids.map (fun fid => TyApp.poly fid
        (mkAdtSubApps bundle adt tArgs (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) nst) mConsts'
        (buildTraitArgs bundle (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) trArgs' rTraits')) := by
  simp only [List.map_map, Function.comp_def, TyApp.subst_poly, mkAdtSubApps_subst, buildTraitArgs_subst]

private theorem adt_fieldApps_depth_mem
    (bundle : PolyBundle) (rTys : List ResolvedTy) (cArgs : List Int) (rTrs : List ResolvedTraitRef)
    (adt : PolyAdtDecl) (fids tArgs : List PolyTyId)
    (tyApps : List TyApp) (cArgs' : List PolyConst) (trArgs' : List TraitRefId)
    (trArgs : List (TraitArg TyApp)) (mConsts' : List Int) (rTraits' : List ResolvedTraitRef)
    (kCallee kMax : Nat) (vs : List LLBCVal) (nst : Bool)
    (hct : resolveConstsAndTraitsLocal T bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hlen : vs.length = fids.length)
    (hzip : valAliasDepthLeZip bundle (fids.map fun fid => TyApp.poly fid
      (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs) []
      (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs))) kCallee kMax vs = true) :
    ∀ (i : Nat) (hi : i < (fids.map (fun fid => TyApp.poly fid
        (mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
        (buildTraitArgs bundle tyApps cArgs trArgs trArgs' rTraits'))).length)
      (hvi : i < vs.length),
      valAliasDepthLe bundle ((fids.map (fun fid => TyApp.poly fid
        (mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
        (buildTraitArgs bundle tyApps cArgs trArgs trArgs' rTraits')))[i]'hi)
        kCallee kMax (vs[i]'hvi) = true := by
  have hlenZ : (fids.map (fun fid => TyApp.poly fid
      (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs) []
      (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))).length = vs.length := by simp [hlen]
  rw [valAliasDepthLeZip_iff_all bundle _ vs kCallee kMax hlenZ] at hzip
  intro i hi hvi
  have hiF : i < fids.length := by simpa using hi
  have hadtEq := valAliasDepthLe_adt_member_eq bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
    adt (fids[i]'hiF) tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits' kCallee kMax (vs[i]'hvi) true nst hct
  simp only [TyApp.polyWith, ↓reduceIte] at hadtEq
  simp only [List.getElem_map]; rw [hadtEq]
  have hz := hzip i (by simpa using hiF) hvi
  simp only [List.getElem_map] at hz; exact hz

private theorem adt_isBox_ownNoAddr
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc)
    (tArgs : List PolyTyId) (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (v : LLBCVal) (kMax : Nat)
    (hbd : (∀ x ∈ tyApps, x.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) ∧
           (∀ x ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length x = true))
    (hcov : (∀ t ∈ tyApps, t.AssocCovered ctx.trSub ctx.assocSub) ∧
            (∀ tr ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr))
    (hconc : (∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot) ∧
             (∀ tr ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr))
    (hdepth : ∀ inner p' inner_v, tArgs[0]? = some inner → v = .box p' inner_v →
      valAliasDepthLe pc.bundle (.poly inner tyApps cArgs trArgs) kMax kMax inner_v = true)
    (ihPlaceBox : ∀ (t : TyApp) (p' : MrPlace) (inner_v : LLBCVal),
      sizeOf inner_v < sizeOf v →
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub → t.ConcreteAssocsPolyRoot →
      valAliasDepthLe pc.bundle t kMax kMax inner_v = true →
      evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt p' inner_v 64 ⊣⊢@{IProp GF}
        evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt p' inner_v 64) :
    (match tArgs[0]? with
     | some inner =>
       match v with
       | .box p' inner_v =>
         iprop(∃ (aid : AllocId) (sz : Size) (al : Align),
           ⌜p'.ptr.thin_pointer.provenance = some (aid, ()) ∧ p'.ptr.metadata = none ∧ p'.aligned = true ∧
             0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
             (match TyApp.resolve? T pc ctx.κ_callee (.poly inner tyApps cArgs trArgs) false 64 with
              | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
              | .error _ => False)⌝ ∗
           stackSlotTok T aid .Heap p'.ptr.thin_pointer.addr sz al ∗
           evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) (.poly inner tyApps cArgs trArgs) γt p' inner_v 64)
       | _ => iprop(⌜False⌝)
     | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
    (match tArgs[0]? with
     | some inner =>
       match v with
       | .box p' inner_v =>
         iprop(∃ (aid : AllocId) (sz : Size) (al : Align),
           ⌜p'.ptr.thin_pointer.provenance = some (aid, ()) ∧ p'.ptr.metadata = none ∧ p'.aligned = true ∧
             0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
             (match TyApp.resolve? T pc ctx.κ_caller
                 (.poly inner (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                   (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 with
              | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
              | .error _ => False)⌝ ∗
           stackSlotTok T aid .Heap p'.ptr.thin_pointer.addr sz al ∗
           evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
             (.poly inner (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
               (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) γt p' inner_v 64)
       | _ => iprop(⌜False⌝)
     | none => iprop(⌜False⌝)) := by
  cases ht0 : tArgs[0]? with
  | none => exact bi_rfl
  | some inner =>
    cases hv : v with
    | box p' inner_v =>
      dsimp only
      have hbdI : (TyApp.poly inner tyApps cArgs trArgs).inBounds
          ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
        rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd
      have hcovI : (TyApp.poly inner tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub := by
        rw [TyApp.assocCovered_poly]; exact hcov
      have hconcI : (TyApp.poly inner tyApps cArgs trArgs).ConcreteAssocsPolyRoot := by
        rw [TyApp.concreteAssocsPolyRoot_poly]; exact hconc
      have hresI := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
        (.poly inner tyApps cArgs trArgs) false hbdI hcovI
      have ih := ihPlaceBox (.poly inner tyApps cArgs trArgs) p' inner_v
        (by rw [hv]; simp [LLBCVal.box.sizeOf_spec]; omega) hbdI hcovI hconcI (hdepth inner p' inner_v ht0 hv)
      simp only [TyApp.subst_poly] at hresI ih
      refine exists_biEntails fun aid => exists_biEntails fun sz => exists_biEntails fun al => ?_
      refine pure_sep_biEntails (box_pure_prop_iff ctx (.poly inner tyApps cArgs trArgs) _ p' aid sz al hresI) ?_
      exact Iris.BI.sep_congr bi_rfl ih
    | _ => exact bi_rfl

private theorem adt_isBox_ownPlace
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) (rty : ResolvedTy)
    (tArgs : List PolyTyId) (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (kMax : Nat)
    (hbd : (∀ x ∈ tyApps, x.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) ∧
           (∀ x ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length x = true))
    (hcov : (∀ t ∈ tyApps, t.AssocCovered ctx.trSub ctx.assocSub) ∧
            (∀ tr ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr))
    (hconc : (∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot) ∧
             (∀ tr ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr))
    (hdepth : ∀ inner p' inner_v, tArgs[0]? = some inner → v = .box p' inner_v →
      valAliasDepthLe pc.bundle (.poly inner tyApps cArgs trArgs) kMax kMax inner_v = true)
    (ihPlaceBox : ∀ (t : TyApp) (p' : MrPlace) (inner_v : LLBCVal),
      sizeOf inner_v < sizeOf v →
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub → t.ConcreteAssocsPolyRoot →
      valAliasDepthLe pc.bundle t kMax kMax inner_v = true →
      evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt p' inner_v 64 ⊣⊢@{IProp GF}
        evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt p' inner_v 64) :
    (match tArgs[0]? with
     | some inner =>
       match v with
       | .box p' inner_v =>
         iprop(∃ (aid : AllocId) (sz : Size) (al : Align),
           ⌜p'.ptr.thin_pointer.provenance = some (aid, ()) ∧ p'.ptr.metadata = none ∧ p'.aligned = true ∧
             0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
             (match TyApp.resolve? T pc ctx.κ_callee (.poly inner tyApps cArgs trArgs) false 64 with
              | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
              | .error _ => False)⌝ ∗
           live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
           stackSlotTok T aid .Heap p'.ptr.thin_pointer.addr sz al ∗
           evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) (.poly inner tyApps cArgs trArgs) γt p' inner_v 64)
       | _ => iprop(⌜False⌝)
     | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
    (match tArgs[0]? with
     | some inner =>
       match v with
       | .box p' inner_v =>
         iprop(∃ (aid : AllocId) (sz : Size) (al : Align),
           ⌜p'.ptr.thin_pointer.provenance = some (aid, ()) ∧ p'.ptr.metadata = none ∧ p'.aligned = true ∧
             0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
             (match TyApp.resolve? T pc ctx.κ_caller
                 (.poly inner (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                   (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 with
              | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
              | .error _ => False)⌝ ∗
           live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
           stackSlotTok T aid .Heap p'.ptr.thin_pointer.addr sz al ∗
           evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
             (.poly inner (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
               (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) γt p' inner_v 64)
       | _ => iprop(⌜False⌝)
     | none => iprop(⌜False⌝)) := by
  cases ht0 : tArgs[0]? with
  | none => exact bi_rfl
  | some inner =>
    cases hv : v with
    | box p' inner_v =>
      dsimp only
      have hbdI : (TyApp.poly inner tyApps cArgs trArgs).inBounds
          ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
        rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd
      have hcovI : (TyApp.poly inner tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub := by
        rw [TyApp.assocCovered_poly]; exact hcov
      have hconcI : (TyApp.poly inner tyApps cArgs trArgs).ConcreteAssocsPolyRoot := by
        rw [TyApp.concreteAssocsPolyRoot_poly]; exact hconc
      have hresI := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
        (.poly inner tyApps cArgs trArgs) false hbdI hcovI
      have ih := ihPlaceBox (.poly inner tyApps cArgs trArgs) p' inner_v
        (by rw [hv]; simp [LLBCVal.box.sizeOf_spec]; omega) hbdI hcovI hconcI (hdepth inner p' inner_v ht0 hv)
      simp only [TyApp.subst_poly] at hresI ih
      refine exists_biEntails fun aid => exists_biEntails fun sz => exists_biEntails fun al => ?_
      refine pure_sep_biEntails (box_pure_prop_iff ctx (.poly inner tyApps cArgs trArgs) _ p' aid sz al hresI) ?_
      exact Iris.BI.sep_congr bi_rfl (Iris.BI.sep_congr bi_rfl ih)
    | _ => exact bi_rfl

private theorem adt_isBox_shrPlace
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) (rty : ResolvedTy)
    (tArgs : List PolyTyId) (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (kMax : Nat)
    (hbd : (∀ x ∈ tyApps, x.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) ∧
           (∀ x ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length x = true))
    (hcov : (∀ t ∈ tyApps, t.AssocCovered ctx.trSub ctx.assocSub) ∧
            (∀ tr ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr))
    (hconc : (∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot) ∧
             (∀ tr ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr))
    (hdepth : ∀ inner p' inner_v, tArgs[0]? = some inner → v = .box p' inner_v →
      valAliasDepthLe pc.bundle (.poly inner tyApps cArgs trArgs) kMax kMax inner_v = true)
    (ihShrBox : ∀ (t : TyApp) (p' : MrPlace) (inner_v : LLBCVal),
      sizeOf inner_v < sizeOf v →
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub → t.ConcreteAssocsPolyRoot →
      valAliasDepthLe pc.bundle t kMax kMax inner_v = true →
      evalShrPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt q p' inner_v 64 ⊣⊢@{IProp GF}
        evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt q p' inner_v 64) :
    (match tArgs[0]? with
     | some inner =>
       match v with
       | .box p' inner_v =>
         iprop(∃ (aid : AllocId) (sz : Size) (al : Align),
           ⌜p'.ptr.thin_pointer.provenance = some (aid, ()) ∧ p'.ptr.metadata = none ∧ p'.aligned = true ∧
             0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
             (match TyApp.resolve? T pc ctx.κ_callee (.poly inner tyApps cArgs trArgs) false 64 with
              | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
              | .error _ => False)⌝ ∗
           live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
           alloc_info (T := T) aid .Heap p'.ptr.thin_pointer.addr sz al ∗
           (if sz.bytesNat = 0 then alloc_alive (T := T) aid .Heap sz (.own q) else emp) ∗
           evalShrPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) (.poly inner tyApps cArgs trArgs) γt q p' inner_v 64)
       | _ => iprop(⌜False⌝)
     | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
    (match tArgs[0]? with
     | some inner =>
       match v with
       | .box p' inner_v =>
         iprop(∃ (aid : AllocId) (sz : Size) (al : Align),
           ⌜p'.ptr.thin_pointer.provenance = some (aid, ()) ∧ p'.ptr.metadata = none ∧ p'.aligned = true ∧
             0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
             (match TyApp.resolve? T pc ctx.κ_caller
                 (.poly inner (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                   (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 with
              | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
              | .error _ => False)⌝ ∗
           live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
           alloc_info (T := T) aid .Heap p'.ptr.thin_pointer.addr sz al ∗
           (if sz.bytesNat = 0 then alloc_alive (T := T) aid .Heap sz (.own q) else emp) ∗
           evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
             (.poly inner (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
               (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) γt q p' inner_v 64)
       | _ => iprop(⌜False⌝)
     | none => iprop(⌜False⌝)) := by
  cases ht0 : tArgs[0]? with
  | none => exact bi_rfl
  | some inner =>
    cases hv : v with
    | box p' inner_v =>
      dsimp only
      have hbdI : (TyApp.poly inner tyApps cArgs trArgs).inBounds
          ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
        rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd
      have hcovI : (TyApp.poly inner tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub := by
        rw [TyApp.assocCovered_poly]; exact hcov
      have hconcI : (TyApp.poly inner tyApps cArgs trArgs).ConcreteAssocsPolyRoot := by
        rw [TyApp.concreteAssocsPolyRoot_poly]; exact hconc
      have hresI := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
        (.poly inner tyApps cArgs trArgs) false hbdI hcovI
      have ih := ihShrBox (.poly inner tyApps cArgs trArgs) p' inner_v
        (by rw [hv]; simp [LLBCVal.box.sizeOf_spec]; omega) hbdI hcovI hconcI (hdepth inner p' inner_v ht0 hv)
      simp only [TyApp.subst_poly] at hresI ih
      refine exists_biEntails fun aid => exists_biEntails fun sz => exists_biEntails fun al => ?_
      refine pure_sep_biEntails (box_pure_prop_iff ctx (.poly inner tyApps cArgs trArgs) _ p' aid sz al hresI) ?_
      exact Iris.BI.sep_congr bi_rfl (Iris.BI.sep_congr bi_rfl (Iris.BI.sep_congr bi_rfl ih))
    | _ => exact bi_rfl

private theorem evalOwnNoAddrPoly_subst_of_val_adt
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc)
    (aliasFuel kCallee kMax kArg : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
    (hkMax : kMax + kArg ≤ 64)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (v : LLBCVal)
    (hbd : (∀ x ∈ tyApps, x.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) ∧
           (∀ x ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length x = true))
    (hcov : (∀ t ∈ tyApps, t.AssocCovered ctx.trSub ctx.assocSub) ∧
            (∀ tr ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr))
    (hconc : (∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot) ∧
             (∀ tr ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr))
    (hdepth : valAliasDepthLe pc.bundle (.poly id tyApps cArgs trArgs) kCallee kMax v = true)
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 = .ok rty)
    (hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 = .ok rTys)
    (hlist2 : TyApp.resolveList? T pc ctx.κ_caller (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs = .ok rTrs)
    (htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) = .ok rTrs)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    (hpty : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (houter : (fun x : LLBCVal => match x with | .bot => False | .loanMut _ => False | .loanShr _ _ => False | _ => True) v)
    (ihNoAddr : ∀ (af' kC' : Nat), af' < aliasFuel → kC' + kArg ≤ af' → af' ≤ 64 →
      ∀ (t : TyApp),
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub →
      t.ConcreteAssocsPolyRoot →
      valAliasDepthLe pc.bundle t kC' kMax v = true →
      evalOwnNoAddr ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt v af' ⊣⊢@{IProp GF}
        evalOwnNoAddr ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt v af')
    (ihPlaceBox : ∀ (t : TyApp) (p' : MrPlace) (inner_v : LLBCVal),
      sizeOf inner_v < sizeOf v →
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub →
      t.ConcreteAssocsPolyRoot →
      valAliasDepthLe pc.bundle t kMax kMax inner_v = true →
      evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt p' inner_v 64 ⊣⊢@{IProp GF}
        evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt p' inner_v 64)
    (ihNoAddrList : ∀ (ts : List TyApp) (vs' : List LLBCVal),
      sizeOf vs' < sizeOf v →
      (∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) →
      (∀ t ∈ ts, t.AssocCovered ctx.trSub ctx.assocSub) →
      (∀ t ∈ ts, t.ConcreteAssocsPolyRoot) →
      ts.length = vs'.length →
      (∀ (i : Nat) (hi : i < ts.length) (hvi : i < vs'.length),
        valAliasDepthLe pc.bundle (ts[i]'hi) kCallee kMax (vs'[i]'hvi) = true) →
      evalOwnNoAddrList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts γt vs' aliasFuel ⊣⊢@{IProp GF}
        evalOwnNoAddrList ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) γt vs' aliasFuel) :
    evalOwnNoAddrPoly ctx.κ_callee (evalTyAppPreds ctx.κ_callee) nst id tyApps cArgs trArgs γt v aliasFuel ⊣⊢@{IProp GF}
      evalOwnNoAddrPoly ctx.κ_caller (evalTyAppPreds ctx.κ_caller) nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) γt v aliasFuel := by
  unfold evalOwnNoAddrPoly
  rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty]; dsimp only
  split
  · exfalso; rename_i P hsome; cases v <;> dsimp only at houter hsome <;> contradiction
  · cases hadt : findAdt? pc.bundle declId with
  | error _ => exact bi_rfl
  | ok adt =>
    unfold valAliasDepthLe at hdepth
    rw [hpty] at hdepth; dsimp only at hdepth; rw [hadt] at hdepth; dsimp only at hdepth
    cases hct : resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
    | error _ => exact bi_rfl
    | ok pr =>
      rcases pr with ⟨mConsts', rTraits'⟩; dsimp only
      have hsubBd := mkAdtSubApps_inBounds (cArgs := cArgs) pc.bundle adt tArgs hbd.1 hbd.2 nst
      have hsubTrBd := buildTraitArgs_inBounds (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hbd.1 hbd.2
      have hsubCov := mkAdtSubApps_assocCovered (cArgs := cArgs) pc.bundle adt tArgs hcov.1 hcov.2 nst
      have hsubTrCov := buildTraitArgs_assocCovered (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hcov.1 hcov.2
      have hsubConc := mkAdtSubApps_concreteAssocsPolyRoot (cArgs := cArgs) pc.bundle adt tArgs hconc.1 hconc.2 nst
      have hsubTrConc := buildTraitArgs_concreteAssocsPolyRoot (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hconc.1 hconc.2
      have hct' : resolveConstsAndTraitsLocal T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
          .ok (mConsts', rTraits') := hct
      cases hkind : adt.kind with
      | Alias inner =>
        rw [hkind] at hdepth; dsimp only at hdepth
        cases hkC : kCallee with
        | zero => rw [hkC] at hdepth; cases hdepth
        | succ kCallee' =>
          rw [hkC] at hdepth; dsimp only at hdepth
          cases aliasFuel with
          | zero => omega
          | succ af' =>
            dsimp only
            let subBody := TyApp.polyWith nst inner
              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
              mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')
            have hbodyBd : subBody.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
              rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
              exact ⟨hsubBd, hsubTrBd⟩
            have hbodyCov : subBody.AssocCovered ctx.trSub ctx.assocSub := by
              rw [TyApp.assocCovered_polyWith]; exact ⟨hsubCov, hsubTrCov⟩
            have hbodyConc : subBody.ConcreteAssocsPolyRoot := by
              rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact ⟨hsubConc, hsubTrConc⟩
            have hbodyDepth : valAliasDepthLe pc.bundle subBody kCallee' kMax v = true := by
              rw [valAliasDepthLe_adt_member_eq pc.bundle
                { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                adt inner tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                kCallee' kMax v nst nst hct']
              exact hdepth
            have hresInner := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
              ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
              ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc subBody false hbodyBd hbodyCov
            have ih := ihNoAddr af' kCallee' (by omega) (by omega) (by omega)
              subBody hbodyBd hbodyCov hbodyConc hbodyDepth
            simp only [subBody, TyApp.subst_polyWith, mkAdtSubApps_subst, buildTraitArgs_subst]
              at hresInner ih ⊢
            exact guardAliasResolve_biEntails (resolve_ok_iff_of_toOption_eq hresInner) ih
      | Struct fields =>
        rw [hkind] at hdepth; dsimp only at hdepth ⊢
        rw [semCtx_empty_adtEnv]; dsimp only
        by_cases hbox : adt.isBox = true
        · simp only [hbox, ↓reduceIte] at hdepth ⊢
          exact adt_isBox_ownNoAddr ctx tArgs tyApps cArgs trArgs γt v kMax hbd hcov hconc
            (fun inner p' iv ht0 hv => by simpa [ht0, hv] using hdepth) ihPlaceBox
        · have hboxF : adt.isBox = false := Bool.eq_false_iff.mpr hbox
          simp only [hboxF, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
          by_cases hcell : (adt.isUnsafeCell || adt.isUnsafePinned) = true
          · simp only [hcell, ↓reduceIte]; exact bi_rfl
          · have hcellF : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hcell
            simp only [hcellF, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
            cases rty.ty with
            | Tuple _ _ unsized =>
              cases unsized with
              | some _ => exact bi_rfl
              | none =>
                cases hv : v with
                | tuple vs =>
                  dsimp only
                  rw [hv] at hdepth; dsimp only at hdepth
                  refine pure_sep_biEntails_ctx fun hlen => ?_
                  have hlenB : (vs.length == fields.length) = true := beq_iff_eq.mpr hlen
                  simp only [hlenB, ↓reduceIte] at hdepth
                  rw [← adt_fields_subst_eq]
                  exact ihNoAddrList _ vs (by rw [hv]; simp [LLBCVal.tuple.sizeOf_spec])
                    (inBounds_map_poly_val hsubBd hsubTrBd)
                    (assocCovered_map_poly_val hsubCov hsubTrCov)
                    (concreteAssocsPolyRoot_map_poly_val hsubConc hsubTrConc)
                    (by simp [hlen])
                    (adt_fieldApps_depth_mem pc.bundle rTys cArgs rTrs adt fields tArgs tyApps
                      cArgs' trArgs' trArgs mConsts' rTraits' kCallee kMax vs nst hct' hlen hdepth)
                | _ => exact bi_rfl
            | _ => exact bi_rfl
      | Enum variants =>
        rw [hkind] at hdepth; dsimp only at hdepth ⊢
        rw [semCtx_empty_adtEnv]; dsimp only
        by_cases hbox : adt.isBox = true
        · simp only [hbox, ↓reduceIte] at hdepth ⊢
          exact adt_isBox_ownNoAddr ctx tArgs tyApps cArgs trArgs γt v kMax hbd hcov hconc
            (fun inner p' iv ht0 hv => by simpa [ht0, hv] using hdepth) ihPlaceBox
        · have hboxF : adt.isBox = false := Bool.eq_false_iff.mpr hbox
          simp only [hboxF, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
          by_cases hcell : (adt.isUnsafeCell || adt.isUnsafePinned) = true
          · simp only [hcell, ↓reduceIte]; exact bi_rfl
          · have hcellF : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hcell
            simp only [hcellF, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
            cases rty.ty with
            | Enum vmap _ _ _ _ =>
              cases hv : v with
              | variant d vs =>
                dsimp only
                rw [hv] at hdepth; dsimp only at hdepth
                cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
                | none => exact bi_rfl
                | some vf =>
                  rcases vf with ⟨va, vd, vFields⟩
                  cases vmap.get d with
                  | none => exact bi_rfl
                  | some _ =>
                    rw [hvf] at hdepth; dsimp only at hdepth
                    refine pure_sep_biEntails_ctx fun hlen => ?_
                    have hlenB : (vs.length == vFields.length) = true := beq_iff_eq.mpr hlen
                    simp only [hlenB, ↓reduceIte] at hdepth
                    rw [← adt_fields_subst_eq]
                    exact ihNoAddrList _ vs (by rw [hv]; simp [LLBCVal.variant.sizeOf_spec]; omega)
                      (inBounds_map_poly_val hsubBd hsubTrBd)
                      (assocCovered_map_poly_val hsubCov hsubTrCov)
                      (concreteAssocsPolyRoot_map_poly_val hsubConc hsubTrConc)
                      (by simp [hlen])
                      (adt_fieldApps_depth_mem pc.bundle rTys cArgs rTrs adt vFields tArgs tyApps
                        cArgs' trArgs' trArgs mConsts' rTraits' kCallee kMax vs nst hct' hlen hdepth)
              | _ => exact bi_rfl
            | _ => exact bi_rfl
      | Union _ | Opaque =>
        rw [hkind] at hdepth; dsimp only at hdepth ⊢
        rw [semCtx_empty_adtEnv]; dsimp only
        by_cases hbox : adt.isBox = true
        · simp only [hbox, ↓reduceIte] at hdepth ⊢
          exact adt_isBox_ownNoAddr ctx tArgs tyApps cArgs trArgs γt v kMax hbd hcov hconc
            (fun inner p' iv ht0 hv => by simpa [ht0, hv] using hdepth) ihPlaceBox
        · have hboxF : adt.isBox = false := Bool.eq_false_iff.mpr hbox
          simp only [hboxF, Bool.false_eq_true, ↓reduceIte]
          split <;> exact bi_rfl

private theorem evalOwnPlacePoly_subst_of_val_adt
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
    (aliasFuel kCallee kMax : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
    (hkMax : kMax + kArg ≤ 64)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hbd : (∀ x ∈ tyApps, x.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) ∧
           (∀ x ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length x = true))
    (hcov : (∀ t ∈ tyApps, t.AssocCovered ctx.trSub ctx.assocSub) ∧
            (∀ tr ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr))
    (hconc : (∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot) ∧
             (∀ tr ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr))
    (hdepth : valAliasDepthLe pc.bundle (.poly id tyApps cArgs trArgs) kCallee kMax v = true)
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 = .ok rty)
    (hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 = .ok rTys)
    (hlist2 : TyApp.resolveList? T pc ctx.κ_caller (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs = .ok rTrs)
    (htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) = .ok rTrs)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    (hpty : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (houter : (fun x : LLBCVal => match x with | .bot => False | .loanMut _ => False | .loanShr _ _ => False | _ => True) v)
    (ihPlace : ∀ (af' kC' : Nat), af' < aliasFuel → kC' + kArg ≤ af' → af' ≤ 64 →
      ∀ (t : TyApp),
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub →
      t.ConcreteAssocsPolyRoot →
      valAliasDepthLe pc.bundle t kC' kMax v = true →
      evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt p v af' ⊣⊢@{IProp GF}
        evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt p v af')
    (ihPlaceBox : ∀ (t : TyApp) (p' : MrPlace) (inner_v : LLBCVal),
      sizeOf inner_v < sizeOf v →
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub →
      t.ConcreteAssocsPolyRoot →
      valAliasDepthLe pc.bundle t kMax kMax inner_v = true →
      evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt p' inner_v 64 ⊣⊢@{IProp GF}
        evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt p' inner_v 64)
    (ihPlaceFieldList : ∀ (ts : List TyApp) (fs : List (Offset × Ty)) (vs' : List LLBCVal),
      sizeOf vs' < sizeOf v →
      (∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) →
      (∀ t ∈ ts, t.AssocCovered ctx.trSub ctx.assocSub) →
      (∀ t ∈ ts, t.ConcreteAssocsPolyRoot) →
      ts.length = vs'.length →
      (∀ (i : Nat) (hi : i < ts.length) (hvi : i < vs'.length),
        valAliasDepthLe pc.bundle (ts[i]'hi) kCallee kMax (vs'[i]'hvi) = true) →
      evalOwnPlaceFieldList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts p fs γt vs' aliasFuel ⊣⊢@{IProp GF}
        evalOwnPlaceFieldList ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) p fs γt vs' aliasFuel)
    (ihNoAddrList : ∀ (ts : List TyApp) (vs' : List LLBCVal),
      sizeOf vs' < sizeOf v →
      (∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) →
      (∀ t ∈ ts, t.AssocCovered ctx.trSub ctx.assocSub) →
      (∀ t ∈ ts, t.ConcreteAssocsPolyRoot) →
      ts.length = vs'.length →
      (∀ (i : Nat) (hi : i < ts.length) (hvi : i < vs'.length),
        valAliasDepthLe pc.bundle (ts[i]'hi) kCallee kMax (vs'[i]'hvi) = true) →
      evalOwnNoAddrList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts γt vs' aliasFuel ⊣⊢@{IProp GF}
        evalOwnNoAddrList ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) γt vs' aliasFuel) :
    evalOwnPlacePoly ctx.κ_callee (evalTyAppPreds ctx.κ_callee) nst id tyApps cArgs trArgs γt p v aliasFuel ⊣⊢@{IProp GF}
      evalOwnPlacePoly ctx.κ_caller (evalTyAppPreds ctx.κ_caller) nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) γt p v aliasFuel := by
  unfold evalOwnPlacePoly
  rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty]; dsimp only
  split
  · exfalso; rename_i P hsome; cases v <;> dsimp only at houter hsome <;> contradiction
  · cases hadt : findAdt? pc.bundle declId with
  | error _ => exact bi_rfl
  | ok adt =>
    unfold valAliasDepthLe at hdepth
    rw [hpty] at hdepth; dsimp only at hdepth; rw [hadt] at hdepth; dsimp only at hdepth
    cases hct : resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
    | error _ => exact bi_rfl
    | ok pr =>
      rcases pr with ⟨mConsts', rTraits'⟩; dsimp only
      have hsubBd := mkAdtSubApps_inBounds (cArgs := cArgs) pc.bundle adt tArgs hbd.1 hbd.2 nst
      have hsubTrBd := buildTraitArgs_inBounds (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hbd.1 hbd.2
      have hsubCov := mkAdtSubApps_assocCovered (cArgs := cArgs) pc.bundle adt tArgs hcov.1 hcov.2 nst
      have hsubTrCov := buildTraitArgs_assocCovered (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hcov.1 hcov.2
      have hsubConc := mkAdtSubApps_concreteAssocsPolyRoot (cArgs := cArgs) pc.bundle adt tArgs hconc.1 hconc.2 nst
      have hsubTrConc := buildTraitArgs_concreteAssocsPolyRoot (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hconc.1 hconc.2
      have hct' : resolveConstsAndTraitsLocal T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
          .ok (mConsts', rTraits') := hct
      cases hkind : adt.kind with
      | Alias inner =>
        rw [hkind] at hdepth; dsimp only at hdepth
        cases hkC : kCallee with
        | zero => rw [hkC] at hdepth; cases hdepth
        | succ kCallee' =>
          rw [hkC] at hdepth; dsimp only at hdepth
          cases aliasFuel with
          | zero => omega
          | succ af' =>
            dsimp only
            let subBody := TyApp.polyWith nst inner
              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
              mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')
            have hbodyBd : subBody.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
              rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
              exact ⟨hsubBd, hsubTrBd⟩
            have hbodyCov : subBody.AssocCovered ctx.trSub ctx.assocSub := by
              rw [TyApp.assocCovered_polyWith]; exact ⟨hsubCov, hsubTrCov⟩
            have hbodyConc : subBody.ConcreteAssocsPolyRoot := by
              rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact ⟨hsubConc, hsubTrConc⟩
            have hbodyDepth : valAliasDepthLe pc.bundle subBody kCallee' kMax v = true := by
              rw [valAliasDepthLe_adt_member_eq pc.bundle
                { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                adt inner tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                kCallee' kMax v nst nst hct']
              exact hdepth
            have hresInner := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
              ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
              ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc subBody false hbodyBd hbodyCov
            have ih := ihPlace af' kCallee' (by omega) (by omega) (by omega)
              subBody hbodyBd hbodyCov hbodyConc hbodyDepth
            simp only [subBody, TyApp.subst_polyWith, mkAdtSubApps_subst, buildTraitArgs_subst]
              at hresInner ih ⊢
            exact guardAliasResolve_biEntails (resolve_ok_iff_of_toOption_eq hresInner) ih
      | Struct fields =>
        rw [hkind] at hdepth; dsimp only at hdepth ⊢
        rw [semCtx_empty_adtEnv]; dsimp only
        by_cases hbox : adt.isBox = true
        · simp only [hbox, ↓reduceIte] at hdepth ⊢
          exact adt_isBox_ownPlace ctx rty tArgs tyApps cArgs trArgs γt p v kMax hbd hcov hconc
            (fun inner p' iv ht0 hv => by simpa [ht0, hv] using hdepth) ihPlaceBox
        · have hboxF : adt.isBox = false := Bool.eq_false_iff.mpr hbox
          simp only [hboxF, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
          by_cases hcell : (adt.isUnsafeCell || adt.isUnsafePinned) = true
          · simp only [hcell, ↓reduceIte]; exact bi_rfl
          · have hcellF : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hcell
            simp only [hcellF, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
            cases rty.ty with
            | Tuple sizedFields _ unsized =>
              cases unsized with
              | some _ => exact bi_rfl
              | none =>
                cases hv : v with
                | tuple vs =>
                  dsimp only
                  rw [hv] at hdepth; dsimp only at hdepth
                  simp only [List.length_map]
                  by_cases hlen : (vs.length == sizedFields.length && vs.length == fields.length) = true
                  · simp only [hlen, ↓reduceIte]
                    have hlenF : vs.length = fields.length := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hlen).2
                    have hlenFB : (vs.length == fields.length) = true := beq_iff_eq.mpr hlenF
                    simp only [hlenFB, ↓reduceIte] at hdepth
                    have hfMem := adt_fieldApps_depth_mem pc.bundle rTys cArgs rTrs adt fields tArgs tyApps
                      cArgs' trArgs' trArgs mConsts' rTraits' kCallee kMax vs nst hct' hlenF hdepth
                    split
                    · refine exists_biEntails fun aid => exists_biEntails fun off =>
                        Iris.BI.sep_congr bi_rfl (Iris.BI.sep_congr ?_ bi_rfl)
                      rw [← adt_fields_subst_eq]
                      exact ihPlaceFieldList _ sizedFields vs (by rw [hv]; simp [LLBCVal.tuple.sizeOf_spec])
                        (inBounds_map_poly_val hsubBd hsubTrBd)
                        (assocCovered_map_poly_val hsubCov hsubTrCov)
                        (concreteAssocsPolyRoot_map_poly_val hsubConc hsubTrConc) (by simp [hlenF]) hfMem
                    · refine exists_biEntails fun mvs => Iris.BI.sep_congr bi_rfl (Iris.BI.sep_congr bi_rfl (Iris.BI.sep_congr ?_ ?_))
                      · rw [← adt_fields_subst_eq]
                        exact concretizesList_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64
                          _ vs mvs (inBounds_map_poly_val hsubBd hsubTrBd)
                          (assocCovered_map_poly_val hsubCov hsubTrCov)
                          (concreteAssocsPolyRoot_map_poly_val hsubConc hsubTrConc) hfMem
                      · rw [← adt_fields_subst_eq]
                        exact ihNoAddrList _ vs (by rw [hv]; simp [LLBCVal.tuple.sizeOf_spec])
                          (inBounds_map_poly_val hsubBd hsubTrBd)
                          (assocCovered_map_poly_val hsubCov hsubTrCov)
                          (concreteAssocsPolyRoot_map_poly_val hsubConc hsubTrConc) (by simp [hlenF]) hfMem
                  · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact bi_rfl
                | _ => exact bi_rfl
            | _ => exact bi_rfl
      | Enum variants =>
        rw [hkind] at hdepth; dsimp only at hdepth ⊢
        rw [semCtx_empty_adtEnv]; dsimp only
        by_cases hbox : adt.isBox = true
        · simp only [hbox, ↓reduceIte] at hdepth ⊢
          exact adt_isBox_ownPlace ctx rty tArgs tyApps cArgs trArgs γt p v kMax hbd hcov hconc
            (fun inner p' iv ht0 hv => by simpa [ht0, hv] using hdepth) ihPlaceBox
        · have hboxF : adt.isBox = false := Bool.eq_false_iff.mpr hbox
          simp only [hboxF, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
          by_cases hcell : (adt.isUnsafeCell || adt.isUnsafePinned) = true
          · simp only [hcell, ↓reduceIte]; exact bi_rfl
          · have hcellF : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hcell
            simp only [hcellF, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
            cases rty.ty with
            | Enum vmap _ _ _ _ =>
              cases hv : v with
              | variant d vs =>
                dsimp only
                rw [hv] at hdepth; dsimp only at hdepth
                cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
                | none => exact bi_rfl
                | some vf =>
                  rcases vf with ⟨va, vd, vFields⟩
                  cases vmap.get d with
                  | none => exact bi_rfl
                  | some var =>
                    dsimp only
                    cases var.ty with
                    | Tuple vSized _ unsized =>
                      cases unsized with
                      | some _ => exact bi_rfl
                      | none =>
                        rw [hvf] at hdepth; dsimp only at hdepth
                        simp only [List.length_map]
                        by_cases hlen : (vs.length == vSized.length && vs.length == vFields.length) = true
                        · simp only [hlen, ↓reduceIte]
                          have hlenF : vs.length = vFields.length := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hlen).2
                          have hlenFB : (vs.length == vFields.length) = true := beq_iff_eq.mpr hlenF
                          simp only [hlenFB, ↓reduceIte] at hdepth
                          have hfMem := adt_fieldApps_depth_mem pc.bundle rTys cArgs rTrs adt vFields tArgs tyApps
                            cArgs' trArgs' trArgs mConsts' rTraits' kCallee kMax vs nst hct' hlenF hdepth
                          split
                          · refine exists_biEntails fun aid => exists_biEntails fun off =>
                              Iris.BI.sep_congr bi_rfl (Iris.BI.sep_congr ?_ bi_rfl)
                            rw [← adt_fields_subst_eq]
                            exact ihPlaceFieldList _ vSized vs (by rw [hv]; simp [LLBCVal.variant.sizeOf_spec]; omega)
                              (inBounds_map_poly_val hsubBd hsubTrBd)
                              (assocCovered_map_poly_val hsubCov hsubTrCov)
                              (concreteAssocsPolyRoot_map_poly_val hsubConc hsubTrConc) (by simp [hlenF]) hfMem
                          · refine exists_biEntails fun mvs => Iris.BI.sep_congr bi_rfl (Iris.BI.sep_congr bi_rfl (Iris.BI.sep_congr ?_ ?_))
                            · rw [← adt_fields_subst_eq]
                              exact concretizesList_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64
                                _ vs mvs (inBounds_map_poly_val hsubBd hsubTrBd)
                                (assocCovered_map_poly_val hsubCov hsubTrCov)
                                (concreteAssocsPolyRoot_map_poly_val hsubConc hsubTrConc) hfMem
                            · rw [← adt_fields_subst_eq]
                              exact ihNoAddrList _ vs (by rw [hv]; simp [LLBCVal.variant.sizeOf_spec]; omega)
                                (inBounds_map_poly_val hsubBd hsubTrBd)
                                (assocCovered_map_poly_val hsubCov hsubTrCov)
                                (concreteAssocsPolyRoot_map_poly_val hsubConc hsubTrConc) (by simp [hlenF]) hfMem
                        · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact bi_rfl
                    | _ => exact bi_rfl
              | _ => exact bi_rfl
            | _ => exact bi_rfl
      | Union _ | Opaque =>
        rw [hkind] at hdepth; dsimp only at hdepth ⊢
        rw [semCtx_empty_adtEnv]; dsimp only
        by_cases hbox : adt.isBox = true
        · simp only [hbox, ↓reduceIte] at hdepth ⊢
          exact adt_isBox_ownPlace ctx rty tArgs tyApps cArgs trArgs γt p v kMax hbd hcov hconc
            (fun inner p' iv ht0 hv => by simpa [ht0, hv] using hdepth) ihPlaceBox
        · have hboxF : adt.isBox = false := Bool.eq_false_iff.mpr hbox
          simp only [hboxF, Bool.false_eq_true, ↓reduceIte]
          split <;> exact bi_rfl

mutual
  private theorem evalOwnNoAddrPoly_subst_of_val_aux
      {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
      (aliasFuel kCallee kMax : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
      (hkMax : kMax + kArg ≤ 64)
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (v : LLBCVal)
      (hbd : (TyApp.polyWith nst id tyApps cArgs trArgs).inBounds
        ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : (TyApp.polyWith nst id tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub)
      (hconc : (TyApp.polyWith nst id tyApps cArgs trArgs).ConcreteAssocsPolyRoot)
      (hdepth : valAliasDepthLe pc.bundle (TyApp.polyWith nst id tyApps cArgs trArgs) kCallee kMax v = true) :
      evalOwnNoAddrPoly ctx.κ_callee (evalTyAppPreds ctx.κ_callee) nst id tyApps cArgs trArgs γt v aliasFuel ⊣⊢@{IProp GF}
        evalOwnNoAddrPoly ctx.κ_caller (evalTyAppPreds ctx.κ_caller) nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) γt v aliasFuel := by
    rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
    rw [TyApp.assocCovered_polyWith] at hcov
    rw [TyApp.concreteAssocsPolyRoot_polyWith] at hconc
    rw [valAliasDepthLe_polyWith] at hdepth
    have hresEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
      (TyApp.polyWith nst id tyApps cArgs trArgs) false
      (by simpa [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] using hbd)
      (by rw [TyApp.assocCovered_polyWith]; exact hcov)
    have hlistEq := TyApp.resolveList?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
      tyApps true hbd.1 hcov.1
    have htrEq := TyApp.resolveTraitArgs?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub ctx.htrLen ctx.htr trArgs hbd.2
    rw [TyApp.subst_polyWith] at hresEq
    unfold evalOwnNoAddrPoly
    cases hres : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ =>
      cases hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 with
      | error _ => exact bi_rfl
      | ok _ => rw [hres, hres2] at hresEq; simp [Except.toOption] at hresEq
    | ok rty =>
      cases hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 with
      | error _ => rw [hres, hres2] at hresEq; simp [Except.toOption] at hresEq
      | ok rty' =>
        rw [hres, hres2] at hresEq
        simp only [Except.toOption, Option.some.injEq] at hresEq; subst hresEq
        cases hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 with
        | error _ =>
          cases hlist2 : TyApp.resolveList? T pc ctx.κ_caller
              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 with
          | error _ => exact bi_rfl
          | ok _ => rw [hlist, hlist2] at hlistEq; simp [Except.toOption] at hlistEq
        | ok rTys =>
          cases hlist2 : TyApp.resolveList? T pc ctx.κ_caller
              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 with
          | error _ => rw [hlist, hlist2] at hlistEq; simp [Except.toOption] at hlistEq
          | ok rTys' =>
            rw [hlist, hlist2] at hlistEq
            simp only [Except.toOption, Option.some.injEq] at hlistEq; subst hlistEq
            cases htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs with
            | error _ =>
              cases htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) with
              | error _ => exact bi_rfl
              | ok _ => rw [htrs, htrs2] at htrEq; simp [Except.toOption] at htrEq
            | ok rTrs =>
              cases htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) with
              | error _ => rw [htrs, htrs2] at htrEq; simp [Except.toOption] at htrEq
              | ok rTrs' =>
                rw [htrs, htrs2] at htrEq
                simp only [Except.toOption, Option.some.injEq] at htrEq; subst htrEq
                cases hpty : getPolyTy? pc.bundle id with
                | error _ => exact bi_rfl
                | ok pty =>
                  dsimp only
                  split
                  · exact bi_rfl
                  · rename_i hloan
                    have houter : (fun x : LLBCVal => match x with | .bot => False | .loanMut _ => False | .loanShr _ _ => False | _ => True) v := by
                      cases v <;> simp at hloan <;> trivial
                    cases pty with
                    | Int _ _ | Bool | Char | RawByte | Str | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _
                    | Never | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
                      dsimp only; exact bi_rfl
                    | PtrMetadata _ =>
                      exact exists_biEntails fun mv =>
                        concretizesApp_ptrMetadata_subst ctx nst id tyApps cArgs trArgs v mv
                          hres hres2 hlist hlist2 htrs htrs2 hpty
                    | Ref mutbl inner =>
                      cases mutbl with
                      | Immutable => dsimp only; exact bi_rfl
                      | Mutable =>
                        cases hv : v with
                        | borrowMut _ v_in =>
                          dsimp only
                          refine exists_biEntails fun p' => Iris.BI.sep_congr bi_rfl ?_
                          unfold valAliasDepthLe at hdepth; rw [hpty, hv] at hdepth; dsimp only at hdepth
                          have hbdI : (TyApp.poly inner tyApps cArgs trArgs).inBounds
                              ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                            rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd
                          have hcovI : (TyApp.poly inner tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub := by
                            rw [TyApp.assocCovered_poly]; exact hcov
                          have hconcI : (TyApp.poly inner tyApps cArgs trArgs).ConcreteAssocsPolyRoot := by
                            rw [TyApp.concreteAssocsPolyRoot_poly]; exact hconc
                          have _hltv : sizeOf v_in < sizeOf v := by rw [hv]; simp [LLBCVal.borrowMut.sizeOf_spec]; omega
                          have ih := evalOwnPlace_subst_of_val_aux ctx hf 64 kMax kMax hkMax (Nat.le_refl 64) hkMax
                            (.poly inner tyApps cArgs trArgs) γt p' v_in hbdI hcovI hconcI hdepth
                          simpa [TyApp.subst_poly] using ih
                        | _ => dsimp only; exact bi_rfl
                    | Box inner _ =>
                      exact adt_isBox_ownNoAddr ctx [inner] tyApps cArgs trArgs γt v kMax hbd hcov hconc
                        (fun _ p' iv ht0 hv => by
                          simp only [List.getElem?_cons_zero, Option.some.injEq] at ht0; subst ht0
                          unfold valAliasDepthLe at hdepth; rw [hpty, hv] at hdepth; exact hdepth)
                        (fun t' p' iv _htv htBd htCov htConc htDepth =>
                          have _hltv : sizeOf iv < sizeOf v := _htv
                          evalOwnPlace_subst_of_val_aux ctx hf 64 kMax kMax hkMax (Nat.le_refl 64) hkMax
                            t' γt p' iv htBd htCov htConc htDepth)
                    | Array elem _ =>
                      dsimp only
                      cases rty.ty with
                      | Array _ _ =>
                        cases hv : v with
                        | array vs =>
                          dsimp only
                          unfold valAliasDepthLe at hdepth; rw [hpty, hv] at hdepth; dsimp only at hdepth
                          rw [valAliasDepthLeRep_iff_all] at hdepth
                          refine Iris.BI.sep_congr bi_rfl ?_
                          have hrep : (List.replicate vs.length (TyApp.polyWith nst elem tyApps cArgs trArgs)).map
                              (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) =
                              List.replicate vs.length (TyApp.polyWith nst elem
                                (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                                (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) := by
                            simp [List.map_replicate, TyApp.subst_polyWith]
                          rw [← hrep]
                          have _hltv : sizeOf vs < sizeOf v := by rw [hv]; simp [LLBCVal.array.sizeOf_spec]
                          exact evalOwnNoAddrList_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax
                            (List.replicate vs.length (TyApp.polyWith nst elem tyApps cArgs trArgs)) γt vs
                            (fun x hx => by
                              rw [List.mem_replicate] at hx
                              rw [hx.2, TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                            (fun x hx => by
                              rw [List.mem_replicate] at hx; rw [hx.2, TyApp.assocCovered_polyWith]; exact hcov)
                            (fun x hx => by
                              rw [List.mem_replicate] at hx; rw [hx.2, TyApp.concreteAssocsPolyRoot_polyWith]; exact hconc)
                            (by simp)
                            (fun i hi hvi => by
                              simp only [List.getElem_replicate, valAliasDepthLe_polyWith]
                              exact hdepth _ (List.getElem_mem hvi))
                        | _ => exact bi_rfl
                      | _ => exact bi_rfl
                    | Pattern base _ =>
                      dsimp only
                      cases hkC : kCallee with
                      | zero => unfold valAliasDepthLe at hdepth; rw [hpty, hkC] at hdepth; cases hdepth
                      | succ kCallee' =>
                        unfold valAliasDepthLe at hdepth; rw [hpty, hkC] at hdepth; dsimp only at hdepth
                        cases aliasFuel with
                        | zero => omega
                        | succ af' =>
                          have ih := evalOwnNoAddr_subst_of_val_aux ctx hf af' kCallee' kMax
                            (by omega) (by omega) hkMax (TyApp.polyWith nst base tyApps cArgs trArgs) γt v
                            (by rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                            (by rw [TyApp.assocCovered_polyWith]; exact hcov)
                            (by rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact hconc)
                            (by rw [valAliasDepthLe_polyWith]; exact hdepth)
                          simpa [TyApp.subst_polyWith] using ih
                    | TypeVar depth vid =>
                      dsimp only
                      split
                      · rename_i hd
                        split
                        · rename_i a harg
                          have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                            have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                            rw [TyApp.polyWith_sizeOf]; omega
                          rw [valAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty] at hdepth
                          simp only [hd, ↓reduceIte, harg] at hdepth
                          split
                          · rename_i a' harg'
                            rw [List.getElem?_map, harg, Option.map_some, Option.some.injEq] at harg'; subst harg'
                            exact evalOwnNoAddr_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax a γt v
                              (hbd.1 a (List.mem_of_getElem? harg))
                              (hcov.1 a (List.mem_of_getElem? harg))
                              (hconc.1 a (List.mem_of_getElem? harg)) hdepth
                          · rename_i hnone; rw [List.getElem?_map, harg] at hnone; cases hnone
                        · rename_i hnone
                          split
                          · rename_i a' harg'; rw [List.getElem?_map, hnone] at harg'; cases harg'
                          · exact bi_rfl
                      · exact bi_rfl
                    | TraitType trId assocId extraTys extraConsts extraTrs =>
                      dsimp only
                      refine traitTypeApp_subst_biEntails ctx hf aliasFuel kCallee kMax hk haf64
                        nst id tyApps cArgs trArgs v
                        (fun κ a af' => evalOwnNoAddr κ (evalTyAppPreds κ) a γt v af')
                        (fun r => iprop(∃ mv, concretizesResolvedTy T pc r.ty v mv))
                        hbd hcov hconc hdepth hres hlist htrs hpty
                        (fun af' kC' _ hkc haf' t' htBd htCov htConc htDepth =>
                          evalOwnNoAddr_subst_of_val_aux ctx hf af' kC' kMax hkc haf' hkMax t' γt v htBd htCov htConc htDepth)
                        (fun c' r assocTys a af' hc' htr' hfind hlo hhi => by
                          have hspec := hf.htrAssocPreds c' (.concrete r assocTys) assocId hc' htr'
                          simp only [hfind] at hspec
                          exact hspec.1 nst γt v af' hlo hhi)
                        (fun c' r assocTys r_a hc' htr' hfind ha => by
                          have hspec := hf.htrAssocPreds c' (.concrete r assocTys) assocId hc' htr'
                          simp only [hfind] at hspec
                          refine ⟨?_, fun hty => by rw [hty]⟩
                          unfold evalOwnNoAddr
                          exact hspec.1 r_a γt v houter ha)
                    | Adt declId tArgs cArgs' trArgs' =>
                      have hgoal := evalOwnNoAddrPoly_subst_of_val_adt ctx aliasFuel kCallee kMax kArg hk haf64 hkMax
                        nst id tyApps cArgs trArgs γt v hbd hcov hconc hdepth hres hres2 hlist hlist2 htrs htrs2 hpty houter
                        (fun af' kC' _ hkc haf' t' htBd htCov htConc htDepth =>
                          evalOwnNoAddr_subst_of_val_aux ctx hf af' kC' kMax hkc haf' hkMax t' γt v htBd htCov htConc htDepth)
                        (fun t' p' iv hltv htBd htCov htConc htDepth =>
                          evalOwnPlace_subst_of_val_aux ctx hf 64 kMax kMax hkMax (Nat.le_refl 64) hkMax t' γt p' iv
                            htBd htCov htConc htDepth)
                        (fun ts vs' hltv htsBd htsCov htsConc hlen htsDepth =>
                          evalOwnNoAddrList_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax ts γt vs'
                            htsBd htsCov htsConc hlen htsDepth)
                      unfold evalOwnNoAddrPoly at hgoal
                      rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty] at hgoal
                      dsimp only at hgoal
                      split at hgoal
                      · exfalso; rename_i P hsome; cases v <;> dsimp only at houter hsome <;> contradiction
                      · exact hgoal
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; first | exact _hltv | exact hltv)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  private theorem evalOwnNoAddr_subst_of_val_aux
      {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
      (aliasFuel kCallee kMax : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
      (hkMax : kMax + kArg ≤ 64)
      (t : TyApp) (γt : LLBCThreadId) (v : LLBCVal)
      (hbd : t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : t.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : t.ConcreteAssocsPolyRoot)
      (hdepth : valAliasDepthLe pc.bundle t kCallee kMax v = true) :
      evalOwnNoAddr ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt v aliasFuel ⊣⊢@{IProp GF}
        evalOwnNoAddr ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt v aliasFuel := by
    match t with
    | .base i =>
      have hi : i < ctx.κ_callee.tyArgs.length := by simpa [TyApp.inBounds] using hbd
      have hi' : i < ctx.tySub.length := by have := ctx.htyLen; omega
      have h1 : ctx.κ_callee.tyArgs[i]? = some ctx.κ_callee.tyArgs[i] := List.getElem?_eq_getElem hi
      have h2 : ctx.tySub[i]? = some ctx.tySub[i] := List.getElem?_eq_getElem hi'
      rw [TyApp.subst, h2, Option.getD_some]
      conv => lhs; unfold evalOwnNoAddr; rw [h1]; dsimp only
      exact (hf.htyPreds i ctx.κ_callee.tyArgs[i] ctx.tySub[i] aliasFuel (by omega) haf64 h1 h2).ownNoAddr_iff γt v
    | .assoc c a =>
      have hc : c < ctx.κ_callee.traitArgs.length := by simpa [TyApp.inBounds] using hbd
      have hcov' : ctx.assocSub c a ≠ none ∨ (∃ c', ctx.trSub[c]? = some (.clause c')) := by
        simpa [TyApp.assocCovered_assoc] using hcov
      have hspec := hf.hassocPreds c a hc
      unfold TyApp.subst
      cases ha : ctx.assocSub c a with
      | some a' =>
        rw [ha] at hspec; obtain ⟨I, hI, heqv⟩ := hspec; dsimp only
        conv => lhs; unfold evalOwnNoAddr; rw [hI]; dsimp only
        exact (heqv aliasFuel (by omega) haf64).ownNoAddr_iff γt v
      | none =>
        rw [ha] at hspec hcov'
        rcases hcov' with hne | ⟨c', hc'⟩
        · exact absurd rfl hne
        · rw [hc'] at hspec ⊢; dsimp only; unfold evalOwnNoAddr; rw [hspec]; exact bi_rfl
    | .poly id tyApps cArgs trArgs =>
      rw [TyApp.subst_poly, evalOwnNoAddr_poly (aliasFuel := aliasFuel), evalOwnNoAddr_poly (aliasFuel := aliasFuel)]
      exact evalOwnNoAddrPoly_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax
        true id tyApps cArgs trArgs γt v hbd hcov hconc hdepth
    | .polyNoTrees id tyApps cArgs trArgs =>
      rw [TyApp.subst_polyNoTrees, evalOwnNoAddr_polyNoTrees (aliasFuel := aliasFuel), evalOwnNoAddr_polyNoTrees (aliasFuel := aliasFuel)]
      exact evalOwnNoAddrPoly_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax
        false id tyApps cArgs trArgs γt v hbd hcov hconc hdepth
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  private theorem evalOwnNoAddrList_subst_of_val_aux
      {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
      (aliasFuel kCallee kMax : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
      (hkMax : kMax + kArg ≤ 64)
      (ts : List TyApp) (γt : LLBCThreadId) (vs : List LLBCVal)
      (hbd : ∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : ∀ t ∈ ts, t.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : ∀ t ∈ ts, t.ConcreteAssocsPolyRoot)
      (hlen : ts.length = vs.length)
      (hdepth : ∀ (i : Nat) (hi : i < ts.length) (hvi : i < vs.length),
        valAliasDepthLe pc.bundle (ts[i]'hi) kCallee kMax (vs[i]'hvi) = true) :
      evalOwnNoAddrList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts γt vs aliasFuel ⊣⊢@{IProp GF}
        evalOwnNoAddrList ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) γt vs aliasFuel := by
    cases ts with
    | nil => cases vs <;> unfold evalOwnNoAddrList <;> exact bi_rfl
    | cons t ts' =>
      cases hvs : vs with
      | nil => rw [hvs] at hlen; cases hlen
      | cons v vs' =>
        simp only [List.map_cons, evalOwnNoAddrList]
        simp only [List.length_cons, hvs, Nat.succ.injEq] at hlen
        refine Iris.BI.sep_congr ?_ ?_
        · exact evalOwnNoAddr_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax t γt v
            (hbd t (by simp)) (hcov t (by simp)) (hconc t (by simp))
            (by simpa [hvs] using hdepth 0 (Nat.zero_lt_succ _) (by rw [hvs]; exact Nat.zero_lt_succ _))
        · exact evalOwnNoAddrList_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax ts' γt vs'
            (fun y hy => hbd y (List.mem_cons_of_mem _ hy))
            (fun y hy => hcov y (List.mem_cons_of_mem _ hy))
            (fun y hy => hconc y (List.mem_cons_of_mem _ hy))
            hlen (fun i hi hvi => by
              simpa [hvs] using hdepth (i + 1) (Nat.succ_lt_succ hi)
                (by rw [hvs]; exact Nat.succ_lt_succ hvi))
  termination_by (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      (try rw [hvs])
      apply Prod.Lex.left; simp_wf; omega

  private theorem evalOwnPlacePoly_subst_of_val_aux
      {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
      (aliasFuel kCallee kMax : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
      (hkMax : kMax + kArg ≤ 64)
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
      (hbd : (TyApp.polyWith nst id tyApps cArgs trArgs).inBounds
        ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : (TyApp.polyWith nst id tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub)
      (hconc : (TyApp.polyWith nst id tyApps cArgs trArgs).ConcreteAssocsPolyRoot)
      (hdepth : valAliasDepthLe pc.bundle (TyApp.polyWith nst id tyApps cArgs trArgs) kCallee kMax v = true) :
      evalOwnPlacePoly ctx.κ_callee (evalTyAppPreds ctx.κ_callee) nst id tyApps cArgs trArgs γt p v aliasFuel ⊣⊢@{IProp GF}
        evalOwnPlacePoly ctx.κ_caller (evalTyAppPreds ctx.κ_caller) nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) γt p v aliasFuel := by
    rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
    rw [TyApp.assocCovered_polyWith] at hcov
    rw [TyApp.concreteAssocsPolyRoot_polyWith] at hconc
    rw [valAliasDepthLe_polyWith] at hdepth
    have hresEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
      (TyApp.polyWith nst id tyApps cArgs trArgs) false
      (by simpa [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] using hbd)
      (by rw [TyApp.assocCovered_polyWith]; exact hcov)
    have hlistEq := TyApp.resolveList?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
      tyApps true hbd.1 hcov.1
    have htrEq := TyApp.resolveTraitArgs?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub ctx.htrLen ctx.htr trArgs hbd.2
    rw [TyApp.subst_polyWith] at hresEq
    unfold evalOwnPlacePoly
    cases hres : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ =>
      cases hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 with
      | error _ => exact bi_rfl
      | ok _ => rw [hres, hres2] at hresEq; simp [Except.toOption] at hresEq
    | ok rty =>
      cases hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 with
      | error _ => rw [hres, hres2] at hresEq; simp [Except.toOption] at hresEq
      | ok rty' =>
        rw [hres, hres2] at hresEq
        simp only [Except.toOption, Option.some.injEq] at hresEq; subst hresEq
        cases hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 with
        | error _ =>
          cases hlist2 : TyApp.resolveList? T pc ctx.κ_caller
              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 with
          | error _ => exact bi_rfl
          | ok _ => rw [hlist, hlist2] at hlistEq; simp [Except.toOption] at hlistEq
        | ok rTys =>
          cases hlist2 : TyApp.resolveList? T pc ctx.κ_caller
              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 with
          | error _ => rw [hlist, hlist2] at hlistEq; simp [Except.toOption] at hlistEq
          | ok rTys' =>
            rw [hlist, hlist2] at hlistEq
            simp only [Except.toOption, Option.some.injEq] at hlistEq; subst hlistEq
            cases htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs with
            | error _ =>
              cases htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) with
              | error _ => exact bi_rfl
              | ok _ => rw [htrs, htrs2] at htrEq; simp [Except.toOption] at htrEq
            | ok rTrs =>
              cases htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) with
              | error _ => rw [htrs, htrs2] at htrEq; simp [Except.toOption] at htrEq
              | ok rTrs' =>
                rw [htrs, htrs2] at htrEq
                simp only [Except.toOption, Option.some.injEq] at htrEq; subst htrEq
                cases hpty : getPolyTy? pc.bundle id with
                | error _ => exact bi_rfl
                | ok pty =>
                  dsimp only
                  split
                  · exact bi_rfl
                  · rename_i hloan
                    have houter : (fun x : LLBCVal => match x with | .bot => False | .loanMut _ => False | .loanShr _ _ => False | _ => True) v := by
                      cases v <;> simp at hloan <;> trivial
                    cases pty with
                    | Int _ _ | Bool | Char | RawByte | Str | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _
                    | Never | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
                      dsimp only; exact bi_rfl
                    | PtrMetadata _ =>
                      exact exists_biEntails fun mv => Iris.BI.sep_congr bi_rfl
                        (concretizesApp_ptrMetadata_subst ctx nst id tyApps cArgs trArgs v mv
                          hres hres2 hlist hlist2 htrs htrs2 hpty)
                    | Ref mutbl inner =>
                      cases mutbl with
                      | Immutable => dsimp only; exact bi_rfl
                      | Mutable =>
                        cases hv : v with
                        | borrowMut _ v_in =>
                          dsimp only
                          refine exists_biEntails fun p' => Iris.BI.sep_congr bi_rfl (Iris.BI.sep_congr bi_rfl ?_)
                          unfold valAliasDepthLe at hdepth; rw [hpty, hv] at hdepth; dsimp only at hdepth
                          have hbdI : (TyApp.poly inner tyApps cArgs trArgs).inBounds
                              ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                            rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd
                          have hcovI : (TyApp.poly inner tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub := by
                            rw [TyApp.assocCovered_poly]; exact hcov
                          have hconcI : (TyApp.poly inner tyApps cArgs trArgs).ConcreteAssocsPolyRoot := by
                            rw [TyApp.concreteAssocsPolyRoot_poly]; exact hconc
                          have _hltv : sizeOf v_in < sizeOf v := by rw [hv]; simp [LLBCVal.borrowMut.sizeOf_spec]; omega
                          have ih := evalOwnPlace_subst_of_val_aux ctx hf 64 kMax kMax hkMax (Nat.le_refl 64) hkMax
                            (.poly inner tyApps cArgs trArgs) γt p' v_in hbdI hcovI hconcI hdepth
                          simpa [TyApp.subst_poly] using ih
                        | borrowRes _ => dsimp only; exact bi_rfl
                        | _ => dsimp only; exact bi_rfl
                    | Box inner _ =>
                      exact adt_isBox_ownPlace ctx rty [inner] tyApps cArgs trArgs γt p v kMax hbd hcov hconc
                        (fun _ p' iv ht0 hv => by
                          simp only [List.getElem?_cons_zero, Option.some.injEq] at ht0; subst ht0
                          unfold valAliasDepthLe at hdepth; rw [hpty, hv] at hdepth; exact hdepth)
                        (fun t' p' iv _htv htBd htCov htConc htDepth =>
                          have _hltv : sizeOf iv < sizeOf v := _htv
                          evalOwnPlace_subst_of_val_aux ctx hf 64 kMax kMax hkMax (Nat.le_refl 64) hkMax
                            t' γt p' iv htBd htCov htConc htDepth)
                    | Array elem _ =>
                      dsimp only
                      cases rty.ty with
                      | Array mElem mCount =>
                        cases hv : v with
                        | array vs =>
                          dsimp only
                          cases mElem.layout? T with
                          | none => exact bi_rfl
                          | some l =>
                            cases l with
                            | Sized elemSz _ =>
                              dsimp only
                              split
                              · refine exists_biEntails fun aid => exists_biEntails fun off =>
                                  Iris.BI.sep_congr bi_rfl ?_
                                unfold valAliasDepthLe at hdepth; rw [hpty, hv] at hdepth; dsimp only at hdepth
                                rw [valAliasDepthLeRep_iff_all] at hdepth
                                have hbdE : (TyApp.polyWith nst elem tyApps cArgs trArgs).inBounds
                                    ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                                  rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd
                                have hcovE : (TyApp.polyWith nst elem tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub := by
                                  rw [TyApp.assocCovered_polyWith]; exact hcov
                                have hconcE : (TyApp.polyWith nst elem tyApps cArgs trArgs).ConcreteAssocsPolyRoot := by
                                  rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact hconc
                                have _hltv : sizeOf vs < sizeOf v := by rw [hv]; simp [LLBCVal.array.sizeOf_spec]
                                have ih := evalOwnPlaceArrayElems_subst_of_val_aux ctx hf aliasFuel kCallee kMax
                                  hk haf64 hkMax (TyApp.polyWith nst elem tyApps cArgs trArgs) p elemSz 0 γt vs
                                  hbdE hcovE hconcE (fun u hu => by rw [valAliasDepthLe_polyWith]; exact hdepth u hu)
                                simpa [TyApp.subst_polyWith] using ih
                              · exact bi_rfl
                            | _ => exact bi_rfl
                        | _ => exact bi_rfl
                      | _ => exact bi_rfl
                    | Pattern base _ =>
                      dsimp only
                      cases hkC : kCallee with
                      | zero => unfold valAliasDepthLe at hdepth; rw [hpty, hkC] at hdepth; cases hdepth
                      | succ kCallee' =>
                        unfold valAliasDepthLe at hdepth; rw [hpty, hkC] at hdepth; dsimp only at hdepth
                        cases aliasFuel with
                        | zero => omega
                        | succ af' =>
                          dsimp only
                          have hkSucc : kCallee' + 1 + kArg ≤ af' + 1 := by rw [← hkC]; exact hk
                          have hpatDepth : valAliasDepthLe pc.bundle (TyApp.polyWith nst id tyApps cArgs trArgs)
                              (kCallee' + 1) kMax v = true := by
                            rw [valAliasDepthLe_polyWith]
                            unfold valAliasDepthLe; rw [hpty]; exact hdepth
                          have hc := concretizesApp_subst_of_val_aux ctx hf (af' + 1) (kCallee' + 1) kMax
                            hkSucc haf64 (TyApp.polyWith nst id tyApps cArgs trArgs) v
                          have hcApp : ∀ mv, concretizesApp ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) v mv (af' + 1) ⊣⊢@{IProp GF}
                              concretizesApp ctx.κ_caller (TyApp.polyWith nst id
                                (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                                (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) v mv (af' + 1) := fun mv => by
                            have h1 := hc mv
                              (by rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                              (by rw [TyApp.assocCovered_polyWith]; exact hcov)
                              (by rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact hconc)
                              hpatDepth
                            simpa [TyApp.subst_polyWith] using h1
                          have ho := evalOwnNoAddr_subst_of_val_aux ctx hf af' kCallee' kMax (by omega) (by omega) hkMax
                            (TyApp.polyWith nst base tyApps cArgs trArgs) γt v
                            (by rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                            (by rw [TyApp.assocCovered_polyWith]; exact hcov)
                            (by rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact hconc)
                            (by rw [valAliasDepthLe_polyWith]; exact hdepth)
                          rw [TyApp.subst_polyWith] at ho
                          exact exists_biEntails fun mv => Iris.BI.sep_congr bi_rfl (Iris.BI.sep_congr (hcApp mv) ho)
                    | TypeVar depth vid =>
                      dsimp only
                      split
                      · rename_i hd
                        split
                        · rename_i a harg
                          have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                            have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                            rw [TyApp.polyWith_sizeOf]; omega
                          rw [valAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty] at hdepth
                          simp only [hd, ↓reduceIte, harg] at hdepth
                          split
                          · rename_i a' harg'
                            rw [List.getElem?_map, harg, Option.map_some, Option.some.injEq] at harg'; subst harg'
                            exact evalOwnPlace_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax a γt p v
                              (hbd.1 a (List.mem_of_getElem? harg))
                              (hcov.1 a (List.mem_of_getElem? harg))
                              (hconc.1 a (List.mem_of_getElem? harg)) hdepth
                          · rename_i hnone; rw [List.getElem?_map, harg] at hnone; cases hnone
                        · rename_i hnone
                          split
                          · rename_i a' harg'; rw [List.getElem?_map, hnone] at harg'; cases harg'
                          · exact bi_rfl
                      · exact bi_rfl
                    | TraitType trId assocId extraTys extraConsts extraTrs =>
                      dsimp only
                      refine traitTypeApp_subst_biEntails ctx hf aliasFuel kCallee kMax hk haf64
                        nst id tyApps cArgs trArgs v
                        (fun κ a af' => evalOwnPlace κ (evalTyAppPreds κ) a γt p v af')
                        (fun r => iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv r.ty ∗
                          concretizesResolvedTy T pc r.ty v mv))
                        hbd hcov hconc hdepth hres hlist htrs hpty
                        (fun af' kC' _ hkc haf' t' htBd htCov htConc htDepth =>
                          evalOwnPlace_subst_of_val_aux ctx hf af' kC' kMax hkc haf' hkMax t' γt p v htBd htCov htConc htDepth)
                        (fun c' r assocTys a af' hc' htr' hfind hlo hhi => by
                          have hspec := hf.htrAssocPreds c' (.concrete r assocTys) assocId hc' htr'
                          simp only [hfind] at hspec
                          exact hspec.2.1 nst γt p v af' hlo hhi)
                        (fun c' r assocTys r_a hc' htr' hfind ha => by
                          have hspec := hf.htrAssocPreds c' (.concrete r assocTys) assocId hc' htr'
                          simp only [hfind] at hspec
                          refine ⟨?_, fun hty => by rw [hty]⟩
                          unfold evalOwnPlace
                          exact hspec.2.1 r_a γt p v houter ha)
                    | Adt declId tArgs cArgs' trArgs' =>
                      have hgoal := evalOwnPlacePoly_subst_of_val_adt ctx hf aliasFuel kCallee kMax hk haf64 hkMax
                        nst id tyApps cArgs trArgs γt p v hbd hcov hconc hdepth hres hres2 hlist hlist2 htrs htrs2 hpty houter
                        (fun af' kC' _ hkc haf' t' htBd htCov htConc htDepth =>
                          evalOwnPlace_subst_of_val_aux ctx hf af' kC' kMax hkc haf' hkMax t' γt p v htBd htCov htConc htDepth)
                        (fun t' p' iv hltv htBd htCov htConc htDepth =>
                          evalOwnPlace_subst_of_val_aux ctx hf 64 kMax kMax hkMax (Nat.le_refl 64) hkMax t' γt p' iv
                            htBd htCov htConc htDepth)
                        (fun ts fs vs' hltv htsBd htsCov htsConc hlen htsDepth =>
                          evalOwnPlaceFieldList_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax ts p fs γt vs'
                            htsBd htsCov htsConc hlen htsDepth)
                        (fun ts vs' hltv htsBd htsCov htsConc hlen htsDepth =>
                          evalOwnNoAddrList_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax ts γt vs'
                            htsBd htsCov htsConc hlen htsDepth)
                      unfold evalOwnPlacePoly at hgoal
                      rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty] at hgoal
                      dsimp only at hgoal
                      split at hgoal
                      · exfalso; rename_i P hsome; cases v <;> dsimp only at houter hsome <;> contradiction
                      · exact hgoal
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; first | exact _hltv | exact hltv)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  private theorem evalOwnPlace_subst_of_val_aux
      {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
      (aliasFuel kCallee kMax : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
      (hkMax : kMax + kArg ≤ 64)
      (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
      (hbd : t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : t.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : t.ConcreteAssocsPolyRoot)
      (hdepth : valAliasDepthLe pc.bundle t kCallee kMax v = true) :
      evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt p v aliasFuel ⊣⊢@{IProp GF}
        evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt p v aliasFuel := by
    match t with
    | .base i =>
      have hi : i < ctx.κ_callee.tyArgs.length := by simpa [TyApp.inBounds] using hbd
      have hi' : i < ctx.tySub.length := by have := ctx.htyLen; omega
      have h1 : ctx.κ_callee.tyArgs[i]? = some ctx.κ_callee.tyArgs[i] := List.getElem?_eq_getElem hi
      have h2 : ctx.tySub[i]? = some ctx.tySub[i] := List.getElem?_eq_getElem hi'
      rw [TyApp.subst, h2, Option.getD_some]
      conv => lhs; unfold evalOwnPlace; rw [h1]; dsimp only
      exact (hf.htyPreds i ctx.κ_callee.tyArgs[i] ctx.tySub[i] aliasFuel (by omega) haf64 h1 h2).ownPlace_iff γt p v
    | .assoc c a =>
      have hc : c < ctx.κ_callee.traitArgs.length := by simpa [TyApp.inBounds] using hbd
      have hcov' : ctx.assocSub c a ≠ none ∨ (∃ c', ctx.trSub[c]? = some (.clause c')) := by
        simpa [TyApp.assocCovered_assoc] using hcov
      have hspec := hf.hassocPreds c a hc
      unfold TyApp.subst
      cases ha : ctx.assocSub c a with
      | some a' =>
        rw [ha] at hspec; obtain ⟨I, hI, heqv⟩ := hspec; dsimp only
        conv => lhs; unfold evalOwnPlace; rw [hI]; dsimp only
        exact (heqv aliasFuel (by omega) haf64).ownPlace_iff γt p v
      | none =>
        rw [ha] at hspec hcov'
        rcases hcov' with hne | ⟨c', hc'⟩
        · exact absurd rfl hne
        · rw [hc'] at hspec ⊢; dsimp only; unfold evalOwnPlace; rw [hspec]; exact bi_rfl
    | .poly id tyApps cArgs trArgs =>
      rw [TyApp.subst_poly, evalOwnPlace_poly (aliasFuel := aliasFuel), evalOwnPlace_poly (aliasFuel := aliasFuel)]
      exact evalOwnPlacePoly_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax
        true id tyApps cArgs trArgs γt p v hbd hcov hconc hdepth
    | .polyNoTrees id tyApps cArgs trArgs =>
      rw [TyApp.subst_polyNoTrees, evalOwnPlace_polyNoTrees (aliasFuel := aliasFuel), evalOwnPlace_polyNoTrees (aliasFuel := aliasFuel)]
      exact evalOwnPlacePoly_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax
        false id tyApps cArgs trArgs γt p v hbd hcov hconc hdepth
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  private theorem evalOwnPlaceArrayElems_subst_of_val_aux
      {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
      (aliasFuel kCallee kMax : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
      (hkMax : kMax + kArg ≤ 64)
      (elemApp : TyApp) (p : MrPlace) (elemSz : Size) (idx : Nat) (γt : LLBCThreadId) (vs : List LLBCVal)
      (hbd : elemApp.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : elemApp.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : elemApp.ConcreteAssocsPolyRoot)
      (hdepth : ∀ u ∈ vs, valAliasDepthLe pc.bundle elemApp kCallee kMax u = true) :
      evalOwnPlaceArrayElems ctx.κ_callee (evalTyAppPreds ctx.κ_callee) elemApp p elemSz idx γt vs aliasFuel ⊣⊢@{IProp GF}
        evalOwnPlaceArrayElems ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (elemApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) p elemSz idx γt vs aliasFuel := by
    cases hvs : vs with
    | nil => unfold evalOwnPlaceArrayElems; exact bi_rfl
    | cons v vs' =>
      simp only [evalOwnPlaceArrayElems]
      refine Iris.BI.sep_congr ?_ ?_
      · exact evalOwnPlace_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax
          elemApp γt (placeOffset p ⟨idx * elemSz.raw⟩) v hbd hcov hconc
          (hdepth v (by simp [hvs]))
      · exact evalOwnPlaceArrayElems_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax
          elemApp p elemSz (idx + 1) γt vs' hbd hcov hconc
          (fun u hu => hdepth u (by simp [hvs, hu]))
  termination_by (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      (try rw [hvs])
      apply Prod.Lex.left; simp_wf; omega

  private theorem evalOwnPlaceFieldList_subst_of_val_aux
      {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
      (aliasFuel kCallee kMax : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
      (hkMax : kMax + kArg ≤ 64)
      (ts : List TyApp) (p : MrPlace) (fs : List (Offset × Ty)) (γt : LLBCThreadId) (vs : List LLBCVal)
      (hbd : ∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : ∀ t ∈ ts, t.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : ∀ t ∈ ts, t.ConcreteAssocsPolyRoot)
      (hlen : ts.length = vs.length)
      (hdepth : ∀ (i : Nat) (hi : i < ts.length) (hvi : i < vs.length),
        valAliasDepthLe pc.bundle (ts[i]'hi) kCallee kMax (vs[i]'hvi) = true) :
      evalOwnPlaceFieldList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts p fs γt vs aliasFuel ⊣⊢@{IProp GF}
        evalOwnPlaceFieldList ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) p fs γt vs aliasFuel := by
    cases ts with
    | nil => cases fs <;> cases vs <;> unfold evalOwnPlaceFieldList <;> exact bi_rfl
    | cons t ts' =>
      cases fs with
      | nil => unfold evalOwnPlaceFieldList; exact bi_rfl
      | cons f fs' =>
        cases hvs : vs with
        | nil => rw [hvs] at hlen; cases hlen
        | cons v vs' =>
          simp only [List.map_cons, evalOwnPlaceFieldList]
          simp only [List.length_cons, hvs, Nat.succ.injEq] at hlen
          refine Iris.BI.sep_congr ?_ ?_
          · exact evalOwnPlace_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax
              t γt (placeOffset p f.1) v (hbd t (by simp)) (hcov t (by simp)) (hconc t (by simp))
              (by simpa [hvs] using hdepth 0 (Nat.zero_lt_succ _) (by rw [hvs]; exact Nat.zero_lt_succ _))
          · exact evalOwnPlaceFieldList_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax
              ts' p fs' γt vs'
              (fun y hy => hbd y (List.mem_cons_of_mem _ hy))
              (fun y hy => hcov y (List.mem_cons_of_mem _ hy))
              (fun y hy => hconc y (List.mem_cons_of_mem _ hy))
              hlen (fun i hi hvi => by
                simpa [hvs] using hdepth (i + 1) (Nat.succ_lt_succ hi)
                  (by rw [hvs]; exact Nat.succ_lt_succ hvi))
  termination_by (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      (try rw [hvs])
      apply Prod.Lex.left; simp_wf; omega
end

private theorem evalShrPlacePoly_subst_of_val_adt
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc)
    (aliasFuel kCallee kMax kArg : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
    (hkMax : kMax + kArg ≤ 64)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
    (hbd : (∀ x ∈ tyApps, x.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) ∧
           (∀ x ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length x = true))
    (hcov : (∀ t ∈ tyApps, t.AssocCovered ctx.trSub ctx.assocSub) ∧
            (∀ tr ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr))
    (hconc : (∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot) ∧
             (∀ tr ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr))
    (hdepth : valAliasDepthLe pc.bundle (.poly id tyApps cArgs trArgs) kCallee kMax v = true)
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 = .ok rty)
    (hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 = .ok rTys)
    (hlist2 : TyApp.resolveList? T pc ctx.κ_caller (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs = .ok rTrs)
    (htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) = .ok rTrs)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    (hpty : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (ihShr : ∀ (af' kC' : Nat), af' < aliasFuel → kC' + kArg ≤ af' → af' ≤ 64 →
      ∀ (t : TyApp),
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub →
      t.ConcreteAssocsPolyRoot →
      valAliasDepthLe pc.bundle t kC' kMax v = true →
      evalShrPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt q p v af' ⊣⊢@{IProp GF}
        evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt q p v af')
    (ihShrBox : ∀ (t : TyApp) (p' : MrPlace) (inner_v : LLBCVal),
      sizeOf inner_v < sizeOf v →
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub →
      t.ConcreteAssocsPolyRoot →
      valAliasDepthLe pc.bundle t kMax kMax inner_v = true →
      evalShrPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt q p' inner_v 64 ⊣⊢@{IProp GF}
        evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt q p' inner_v 64)
    (ihShrFieldList : ∀ (ts : List TyApp) (fs : List (Offset × Ty)) (vs' : List LLBCVal),
      sizeOf vs' < sizeOf v →
      (∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) →
      (∀ t ∈ ts, t.AssocCovered ctx.trSub ctx.assocSub) →
      (∀ t ∈ ts, t.ConcreteAssocsPolyRoot) →
      ts.length = vs'.length →
      (∀ (i : Nat) (hi : i < ts.length) (hvi : i < vs'.length),
        valAliasDepthLe pc.bundle (ts[i]'hi) kCallee kMax (vs'[i]'hvi) = true) →
      evalShrPlaceFieldList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts q p fs γt vs' aliasFuel ⊣⊢@{IProp GF}
        evalShrPlaceFieldList ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) q p fs γt vs' aliasFuel) :
    evalShrPlacePoly ctx.κ_callee (evalTyAppPreds ctx.κ_callee) nst id tyApps cArgs trArgs γt q p v aliasFuel ⊣⊢@{IProp GF}
      evalShrPlacePoly ctx.κ_caller (evalTyAppPreds ctx.κ_caller) nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) γt q p v aliasFuel := by
  unfold evalShrPlacePoly
  rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty]; dsimp only
  cases hadt : findAdt? pc.bundle declId with
  | error _ => exact bi_rfl
  | ok adt =>
    unfold valAliasDepthLe at hdepth
    rw [hpty] at hdepth; dsimp only at hdepth; rw [hadt] at hdepth; dsimp only at hdepth
    cases hct : resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
    | error _ => exact bi_rfl
    | ok pr =>
      rcases pr with ⟨mConsts', rTraits'⟩; dsimp only
      have hsubBd := mkAdtSubApps_inBounds (cArgs := cArgs) pc.bundle adt tArgs hbd.1 hbd.2 nst
      have hsubTrBd := buildTraitArgs_inBounds (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hbd.1 hbd.2
      have hsubCov := mkAdtSubApps_assocCovered (cArgs := cArgs) pc.bundle adt tArgs hcov.1 hcov.2 nst
      have hsubTrCov := buildTraitArgs_assocCovered (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hcov.1 hcov.2
      have hsubConc := mkAdtSubApps_concreteAssocsPolyRoot (cArgs := cArgs) pc.bundle adt tArgs hconc.1 hconc.2 nst
      have hsubTrConc := buildTraitArgs_concreteAssocsPolyRoot (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hconc.1 hconc.2
      have hct' : resolveConstsAndTraitsLocal T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
          .ok (mConsts', rTraits') := hct
      cases hkind : adt.kind with
      | Alias inner =>
        rw [hkind] at hdepth; dsimp only at hdepth
        cases hkC : kCallee with
        | zero => rw [hkC] at hdepth; cases hdepth
        | succ kCallee' =>
          rw [hkC] at hdepth; dsimp only at hdepth
          cases aliasFuel with
          | zero => omega
          | succ af' =>
            dsimp only
            let subBody := TyApp.polyWith nst inner
              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
              mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')
            have hbodyBd : subBody.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
              rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
              exact ⟨hsubBd, hsubTrBd⟩
            have hbodyCov : subBody.AssocCovered ctx.trSub ctx.assocSub := by
              rw [TyApp.assocCovered_polyWith]; exact ⟨hsubCov, hsubTrCov⟩
            have hbodyConc : subBody.ConcreteAssocsPolyRoot := by
              rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact ⟨hsubConc, hsubTrConc⟩
            have hbodyDepth : valAliasDepthLe pc.bundle subBody kCallee' kMax v = true := by
              rw [valAliasDepthLe_adt_member_eq pc.bundle
                { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                adt inner tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                kCallee' kMax v nst nst hct']
              exact hdepth
            have hresInner := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
              ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
              ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc subBody false hbodyBd hbodyCov
            have ih := ihShr af' kCallee' (by omega) (by omega) (by omega)
              subBody hbodyBd hbodyCov hbodyConc hbodyDepth
            simp only [subBody, TyApp.subst_polyWith, mkAdtSubApps_subst, buildTraitArgs_subst]
              at hresInner ih ⊢
            exact guardAliasResolve_biEntails (resolve_ok_iff_of_toOption_eq hresInner) ih
      | Struct fields =>
        rw [hkind] at hdepth; dsimp only at hdepth ⊢
        rw [semCtx_empty_adtEnv]; dsimp only
        by_cases hbox : adt.isBox = true
        · simp only [hbox, ↓reduceIte] at hdepth ⊢
          exact adt_isBox_shrPlace ctx rty tArgs tyApps cArgs trArgs γt q p v kMax hbd hcov hconc
            (fun inner p' iv ht0 hv => by simpa [ht0, hv] using hdepth) ihShrBox
        · have hboxF : adt.isBox = false := Bool.eq_false_iff.mpr hbox
          simp only [hboxF, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
          by_cases hcell : (adt.isUnsafeCell || adt.isUnsafePinned) = true
          · simp only [hcell, ↓reduceIte]; exact bi_rfl
          · have hcellF : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hcell
            simp only [hcellF, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
            cases rty.ty with
            | Tuple sizedFields _ unsized =>
              cases unsized with
              | some _ => exact bi_rfl
              | none =>
                cases hv : v with
                | tuple vs =>
                  dsimp only
                  rw [hv] at hdepth; dsimp only at hdepth
                  simp only [List.length_map]
                  by_cases hlen : (vs.length == sizedFields.length && vs.length == fields.length) = true
                  · simp only [hlen, ↓reduceIte]
                    have hlenF : vs.length = fields.length := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hlen).2
                    have hlenFB : (vs.length == fields.length) = true := beq_iff_eq.mpr hlenF
                    simp only [hlenFB, ↓reduceIte] at hdepth
                    split
                    · refine exists_biEntails fun aid => exists_biEntails fun off =>
                        Iris.BI.sep_congr bi_rfl (Iris.BI.sep_congr ?_ bi_rfl)
                      rw [← adt_fields_subst_eq]
                      exact ihShrFieldList _ sizedFields vs (by rw [hv]; simp [LLBCVal.tuple.sizeOf_spec])
                        (inBounds_map_poly_val hsubBd hsubTrBd)
                        (assocCovered_map_poly_val hsubCov hsubTrCov)
                        (concreteAssocsPolyRoot_map_poly_val hsubConc hsubTrConc) (by simp [hlenF])
                        (adt_fieldApps_depth_mem pc.bundle rTys cArgs rTrs adt fields tArgs tyApps
                          cArgs' trArgs' trArgs mConsts' rTraits' kCallee kMax vs nst hct' hlenF hdepth)
                    · exact bi_rfl
                  · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact bi_rfl
                | _ => exact bi_rfl
            | _ => exact bi_rfl
      | Enum variants =>
        rw [hkind] at hdepth; dsimp only at hdepth ⊢
        rw [semCtx_empty_adtEnv]; dsimp only
        by_cases hbox : adt.isBox = true
        · simp only [hbox, ↓reduceIte] at hdepth ⊢
          exact adt_isBox_shrPlace ctx rty tArgs tyApps cArgs trArgs γt q p v kMax hbd hcov hconc
            (fun inner p' iv ht0 hv => by simpa [ht0, hv] using hdepth) ihShrBox
        · have hboxF : adt.isBox = false := Bool.eq_false_iff.mpr hbox
          simp only [hboxF, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
          by_cases hcell : (adt.isUnsafeCell || adt.isUnsafePinned) = true
          · simp only [hcell, ↓reduceIte]; exact bi_rfl
          · have hcellF : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hcell
            simp only [hcellF, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
            cases rty.ty with
            | Enum vmap _ _ _ _ =>
              cases hv : v with
              | variant d vs =>
                dsimp only
                rw [hv] at hdepth; dsimp only at hdepth
                cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
                | none => exact bi_rfl
                | some vf =>
                  rcases vf with ⟨va, vd, vFields⟩
                  cases vmap.get d with
                  | none => exact bi_rfl
                  | some var =>
                    dsimp only
                    cases var.ty with
                    | Tuple vSized _ unsized =>
                      cases unsized with
                      | some _ => exact bi_rfl
                      | none =>
                        rw [hvf] at hdepth; dsimp only at hdepth
                        simp only [List.length_map]
                        by_cases hlen : (vs.length == vSized.length && vs.length == vFields.length) = true
                        · simp only [hlen, ↓reduceIte]
                          have hlenF : vs.length = vFields.length := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hlen).2
                          have hlenFB : (vs.length == vFields.length) = true := beq_iff_eq.mpr hlenF
                          simp only [hlenFB, ↓reduceIte] at hdepth
                          split
                          · refine exists_biEntails fun aid => exists_biEntails fun off =>
                              Iris.BI.sep_congr bi_rfl (Iris.BI.sep_congr ?_ bi_rfl)
                            rw [← adt_fields_subst_eq]
                            exact ihShrFieldList _ vSized vs (by rw [hv]; simp [LLBCVal.variant.sizeOf_spec]; omega)
                              (inBounds_map_poly_val hsubBd hsubTrBd)
                              (assocCovered_map_poly_val hsubCov hsubTrCov)
                              (concreteAssocsPolyRoot_map_poly_val hsubConc hsubTrConc) (by simp [hlenF])
                              (adt_fieldApps_depth_mem pc.bundle rTys cArgs rTrs adt vFields tArgs tyApps
                                cArgs' trArgs' trArgs mConsts' rTraits' kCallee kMax vs nst hct' hlenF hdepth)
                          · exact bi_rfl
                        · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact bi_rfl
                    | _ => exact bi_rfl
              | _ => exact bi_rfl
            | _ => exact bi_rfl
      | Union _ | Opaque =>
        rw [hkind] at hdepth; dsimp only at hdepth ⊢
        rw [semCtx_empty_adtEnv]; dsimp only
        by_cases hbox : adt.isBox = true
        · simp only [hbox, ↓reduceIte] at hdepth ⊢
          exact adt_isBox_shrPlace ctx rty tArgs tyApps cArgs trArgs γt q p v kMax hbd hcov hconc
            (fun inner p' iv ht0 hv => by simpa [ht0, hv] using hdepth) ihShrBox
        · have hboxF : adt.isBox = false := Bool.eq_false_iff.mpr hbox
          simp only [hboxF, Bool.false_eq_true, ↓reduceIte]
          split <;> exact bi_rfl

mutual
  private theorem evalShrPlacePoly_subst_of_val_aux
      {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
      (aliasFuel kCallee kMax : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
      (hkMax : kMax + kArg ≤ 64)
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
      (hbd : (TyApp.polyWith nst id tyApps cArgs trArgs).inBounds
        ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : (TyApp.polyWith nst id tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub)
      (hconc : (TyApp.polyWith nst id tyApps cArgs trArgs).ConcreteAssocsPolyRoot)
      (hdepth : valAliasDepthLe pc.bundle (TyApp.polyWith nst id tyApps cArgs trArgs) kCallee kMax v = true) :
      evalShrPlacePoly ctx.κ_callee (evalTyAppPreds ctx.κ_callee) nst id tyApps cArgs trArgs γt q p v aliasFuel ⊣⊢@{IProp GF}
        evalShrPlacePoly ctx.κ_caller (evalTyAppPreds ctx.κ_caller) nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) γt q p v aliasFuel := by
    rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
    rw [TyApp.assocCovered_polyWith] at hcov
    rw [TyApp.concreteAssocsPolyRoot_polyWith] at hconc
    rw [valAliasDepthLe_polyWith] at hdepth
    have hresEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
      (TyApp.polyWith nst id tyApps cArgs trArgs) false
      (by simpa [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] using hbd)
      (by rw [TyApp.assocCovered_polyWith]; exact hcov)
    have hlistEq := TyApp.resolveList?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
      tyApps true hbd.1 hcov.1
    have htrEq := TyApp.resolveTraitArgs?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub ctx.htrLen ctx.htr trArgs hbd.2
    rw [TyApp.subst_polyWith] at hresEq
    unfold evalShrPlacePoly
    cases hres : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ =>
      cases hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 with
      | error _ => exact bi_rfl
      | ok _ => rw [hres, hres2] at hresEq; simp [Except.toOption] at hresEq
    | ok rty =>
      cases hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 with
      | error _ => rw [hres, hres2] at hresEq; simp [Except.toOption] at hresEq
      | ok rty' =>
        rw [hres, hres2] at hresEq
        simp only [Except.toOption, Option.some.injEq] at hresEq; subst hresEq
        cases hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 with
        | error _ =>
          cases hlist2 : TyApp.resolveList? T pc ctx.κ_caller
              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 with
          | error _ => exact bi_rfl
          | ok _ => rw [hlist, hlist2] at hlistEq; simp [Except.toOption] at hlistEq
        | ok rTys =>
          cases hlist2 : TyApp.resolveList? T pc ctx.κ_caller
              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 with
          | error _ => rw [hlist, hlist2] at hlistEq; simp [Except.toOption] at hlistEq
          | ok rTys' =>
            rw [hlist, hlist2] at hlistEq
            simp only [Except.toOption, Option.some.injEq] at hlistEq; subst hlistEq
            cases htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs with
            | error _ =>
              cases htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) with
              | error _ => exact bi_rfl
              | ok _ => rw [htrs, htrs2] at htrEq; simp [Except.toOption] at htrEq
            | ok rTrs =>
              cases htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) with
              | error _ => rw [htrs, htrs2] at htrEq; simp [Except.toOption] at htrEq
              | ok rTrs' =>
                rw [htrs, htrs2] at htrEq
                simp only [Except.toOption, Option.some.injEq] at htrEq; subst htrEq
                cases hpty : getPolyTy? pc.bundle id with
                | error _ => exact bi_rfl
                | ok pty =>
                  dsimp only
                  cases pty with
                  | Int _ _ | Bool | Char | RawByte | Str | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _
                  | Never | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
                    dsimp only; exact bi_rfl
                  | PtrMetadata _ =>
                    exact exists_biEntails fun mv => Iris.BI.sep_congr bi_rfl
                      (concretizesApp_ptrMetadata_subst ctx nst id tyApps cArgs trArgs v mv
                        hres hres2 hlist hlist2 htrs htrs2 hpty)
                  | Ref mutbl inner =>
                    cases mutbl with
                    | Immutable => dsimp only; exact bi_rfl
                    | Mutable =>
                      cases hv : v with
                      | borrowMut _ v_in =>
                        dsimp only
                        refine exists_biEntails fun p' => Iris.BI.sep_congr bi_rfl (Iris.BI.sep_congr bi_rfl ?_)
                        unfold valAliasDepthLe at hdepth; rw [hpty, hv] at hdepth; dsimp only at hdepth
                        have hbdI : (TyApp.poly inner tyApps cArgs trArgs).inBounds
                            ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                          rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd
                        have hcovI : (TyApp.poly inner tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub := by
                          rw [TyApp.assocCovered_poly]; exact hcov
                        have hconcI : (TyApp.poly inner tyApps cArgs trArgs).ConcreteAssocsPolyRoot := by
                          rw [TyApp.concreteAssocsPolyRoot_poly]; exact hconc
                        have _hltv : sizeOf v_in < sizeOf v := by rw [hv]; simp [LLBCVal.borrowMut.sizeOf_spec]; omega
                        have ih := evalShrPlace_subst_of_val_aux ctx hf 64 kMax kMax hkMax (Nat.le_refl 64) hkMax
                          (.poly inner tyApps cArgs trArgs) γt q p' v_in hbdI hcovI hconcI hdepth
                        simpa [TyApp.subst_poly] using ih
                      | borrowRes _ => dsimp only; exact bi_rfl
                      | _ => dsimp only; exact bi_rfl
                  | Box inner _ =>
                    exact adt_isBox_shrPlace ctx rty [inner] tyApps cArgs trArgs γt q p v kMax hbd hcov hconc
                      (fun _ p' iv ht0 hv => by
                        simp only [List.getElem?_cons_zero, Option.some.injEq] at ht0; subst ht0
                        unfold valAliasDepthLe at hdepth; rw [hpty, hv] at hdepth; exact hdepth)
                      (fun t' p' iv _htv htBd htCov htConc htDepth =>
                        have _hltv : sizeOf iv < sizeOf v := _htv
                        evalShrPlace_subst_of_val_aux ctx hf 64 kMax kMax hkMax (Nat.le_refl 64) hkMax
                          t' γt q p' iv htBd htCov htConc htDepth)
                  | Array elem _ =>
                    dsimp only
                    cases rty.ty with
                    | Array mElem mCount =>
                      cases hv : v with
                      | array vs =>
                        dsimp only
                        cases mElem.layout? T with
                        | none => exact bi_rfl
                        | some l =>
                          cases l with
                          | Sized elemSz _ =>
                            dsimp only
                            split
                            · refine exists_biEntails fun aid => exists_biEntails fun off =>
                                Iris.BI.sep_congr bi_rfl ?_
                              unfold valAliasDepthLe at hdepth; rw [hpty, hv] at hdepth; dsimp only at hdepth
                              rw [valAliasDepthLeRep_iff_all] at hdepth
                              have hbdE : (TyApp.polyWith nst elem tyApps cArgs trArgs).inBounds
                                  ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                                rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd
                              have hcovE : (TyApp.polyWith nst elem tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub := by
                                rw [TyApp.assocCovered_polyWith]; exact hcov
                              have hconcE : (TyApp.polyWith nst elem tyApps cArgs trArgs).ConcreteAssocsPolyRoot := by
                                rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact hconc
                              have _hltv : sizeOf vs < sizeOf v := by rw [hv]; simp [LLBCVal.array.sizeOf_spec]
                              have ih := evalShrPlaceArrayElems_subst_of_val_aux ctx hf aliasFuel kCallee kMax
                                hk haf64 hkMax (TyApp.polyWith nst elem tyApps cArgs trArgs) q p elemSz 0 γt vs
                                hbdE hcovE hconcE (fun u hu => by rw [valAliasDepthLe_polyWith]; exact hdepth u hu)
                              simpa [TyApp.subst_polyWith] using ih
                            · exact bi_rfl
                          | _ => exact bi_rfl
                      | _ => exact bi_rfl
                    | _ => exact bi_rfl
                  | Pattern _ _ =>
                    dsimp only
                    cases hkC : kCallee with
                    | zero => unfold valAliasDepthLe at hdepth; rw [hpty, hkC] at hdepth; cases hdepth
                    | succ kCallee' =>
                      unfold valAliasDepthLe at hdepth; rw [hpty, hkC] at hdepth; dsimp only at hdepth
                      cases aliasFuel with
                      | zero => omega
                      | succ af' =>
                        dsimp only
                        have hkSucc : kCallee' + 1 + kArg ≤ af' + 1 := by rw [← hkC]; exact hk
                        have hpatDepth : valAliasDepthLe pc.bundle (TyApp.polyWith nst id tyApps cArgs trArgs)
                            (kCallee' + 1) kMax v = true := by
                          rw [valAliasDepthLe_polyWith]
                          unfold valAliasDepthLe; rw [hpty]; exact hdepth
                        have hc := concretizesApp_subst_of_val_aux ctx hf (af' + 1) (kCallee' + 1) kMax
                          hkSucc haf64 (TyApp.polyWith nst id tyApps cArgs trArgs) v
                        refine exists_biEntails fun mv => Iris.BI.sep_congr bi_rfl ?_
                        have h1 := hc mv
                          (by rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                          (by rw [TyApp.assocCovered_polyWith]; exact hcov)
                          (by rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact hconc)
                          hpatDepth
                        simpa [TyApp.subst_polyWith] using h1
                  | TypeVar depth vid =>
                    dsimp only
                    split
                    · rename_i hd
                      split
                      · rename_i a harg
                        have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                          have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                          rw [TyApp.polyWith_sizeOf]; omega
                        rw [valAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty] at hdepth
                        simp only [hd, ↓reduceIte, harg] at hdepth
                        split
                        · rename_i a' harg'
                          rw [List.getElem?_map, harg, Option.map_some, Option.some.injEq] at harg'; subst harg'
                          exact evalShrPlace_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax a γt q p v
                            (hbd.1 a (List.mem_of_getElem? harg))
                            (hcov.1 a (List.mem_of_getElem? harg))
                            (hconc.1 a (List.mem_of_getElem? harg)) hdepth
                        · rename_i hnone; rw [List.getElem?_map, harg] at hnone; cases hnone
                      · rename_i hnone
                        split
                        · rename_i a' harg'; rw [List.getElem?_map, hnone] at harg'; cases harg'
                        · exact bi_rfl
                    · exact bi_rfl
                  | TraitType trId assocId extraTys extraConsts extraTrs =>
                    dsimp only
                    refine traitTypeApp_subst_biEntails ctx hf aliasFuel kCallee kMax hk haf64
                      nst id tyApps cArgs trArgs v
                      (fun κ a af' => evalShrPlace κ (evalTyAppPreds κ) a γt q p v af')
                      (fun r => iprop(∃ mv, live_place_pts T pc.env p (.own q) mv r.ty ∗
                        concretizesResolvedTy T pc r.ty v mv))
                      hbd hcov hconc hdepth hres hlist htrs hpty
                      (fun af' kC' _ hkc haf' t' htBd htCov htConc htDepth =>
                        evalShrPlace_subst_of_val_aux ctx hf af' kC' kMax hkc haf' hkMax t' γt q p v htBd htCov htConc htDepth)
                      (fun c' r assocTys a af' hc' htr' hfind hlo hhi => by
                        have hspec := hf.htrAssocPreds c' (.concrete r assocTys) assocId hc' htr'
                        simp only [hfind] at hspec
                        exact hspec.2.2 nst γt q p v af' hlo hhi)
                      (fun c' r assocTys r_a hc' htr' hfind ha => by
                        have hspec := hf.htrAssocPreds c' (.concrete r assocTys) assocId hc' htr'
                        simp only [hfind] at hspec
                        refine ⟨?_, fun hty => by rw [hty]⟩
                        unfold evalShrPlace
                        exact hspec.2.2 r_a γt q p v ha)
                  | Adt declId tArgs cArgs' trArgs' =>
                    have hgoal := evalShrPlacePoly_subst_of_val_adt ctx aliasFuel kCallee kMax kArg hk haf64 hkMax
                      nst id tyApps cArgs trArgs γt q p v hbd hcov hconc hdepth hres hres2 hlist hlist2 htrs htrs2 hpty
                      (fun af' kC' _ hkc haf' t' htBd htCov htConc htDepth =>
                        evalShrPlace_subst_of_val_aux ctx hf af' kC' kMax hkc haf' hkMax t' γt q p v htBd htCov htConc htDepth)
                      (fun t' p' iv hltv htBd htCov htConc htDepth =>
                        evalShrPlace_subst_of_val_aux ctx hf 64 kMax kMax hkMax (Nat.le_refl 64) hkMax t' γt q p' iv
                          htBd htCov htConc htDepth)
                      (fun ts fs vs' hltv htsBd htsCov htsConc hlen htsDepth =>
                        evalShrPlaceFieldList_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax ts q p fs γt vs'
                          htsBd htsCov htsConc hlen htsDepth)
                    unfold evalShrPlacePoly at hgoal
                    rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty] at hgoal
                    exact hgoal
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; first | exact _hltv | exact hltv)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  private theorem evalShrPlace_subst_of_val_aux
      {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
      (aliasFuel kCallee kMax : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
      (hkMax : kMax + kArg ≤ 64)
      (t : TyApp) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
      (hbd : t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : t.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : t.ConcreteAssocsPolyRoot)
      (hdepth : valAliasDepthLe pc.bundle t kCallee kMax v = true) :
      evalShrPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt q p v aliasFuel ⊣⊢@{IProp GF}
        evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt q p v aliasFuel := by
    match t with
    | .base i =>
      have hi : i < ctx.κ_callee.tyArgs.length := by simpa [TyApp.inBounds] using hbd
      have hi' : i < ctx.tySub.length := by have := ctx.htyLen; omega
      have h1 : ctx.κ_callee.tyArgs[i]? = some ctx.κ_callee.tyArgs[i] := List.getElem?_eq_getElem hi
      have h2 : ctx.tySub[i]? = some ctx.tySub[i] := List.getElem?_eq_getElem hi'
      rw [TyApp.subst, h2, Option.getD_some]
      conv => lhs; unfold evalShrPlace; rw [h1]; dsimp only
      exact (hf.htyPreds i ctx.κ_callee.tyArgs[i] ctx.tySub[i] aliasFuel (by omega) haf64 h1 h2).shrPlace_iff γt q p v
    | .assoc c a =>
      have hc : c < ctx.κ_callee.traitArgs.length := by simpa [TyApp.inBounds] using hbd
      have hcov' : ctx.assocSub c a ≠ none ∨ (∃ c', ctx.trSub[c]? = some (.clause c')) := by
        simpa [TyApp.assocCovered_assoc] using hcov
      have hspec := hf.hassocPreds c a hc
      unfold TyApp.subst
      cases ha : ctx.assocSub c a with
      | some a' =>
        rw [ha] at hspec; obtain ⟨I, hI, heqv⟩ := hspec; dsimp only
        conv => lhs; unfold evalShrPlace; rw [hI]; dsimp only
        exact (heqv aliasFuel (by omega) haf64).shrPlace_iff γt q p v
      | none =>
        rw [ha] at hspec hcov'
        rcases hcov' with hne | ⟨c', hc'⟩
        · exact absurd rfl hne
        · rw [hc'] at hspec ⊢; dsimp only; unfold evalShrPlace; rw [hspec]; exact bi_rfl
    | .poly id tyApps cArgs trArgs =>
      rw [TyApp.subst_poly, evalShrPlace_poly (aliasFuel := aliasFuel), evalShrPlace_poly (aliasFuel := aliasFuel)]
      exact evalShrPlacePoly_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax
        true id tyApps cArgs trArgs γt q p v hbd hcov hconc hdepth
    | .polyNoTrees id tyApps cArgs trArgs =>
      rw [TyApp.subst_polyNoTrees, evalShrPlace_polyNoTrees (aliasFuel := aliasFuel), evalShrPlace_polyNoTrees (aliasFuel := aliasFuel)]
      exact evalShrPlacePoly_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax
        false id tyApps cArgs trArgs γt q p v hbd hcov hconc hdepth
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  private theorem evalShrPlaceArrayElems_subst_of_val_aux
      {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
      (aliasFuel kCallee kMax : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
      (hkMax : kMax + kArg ≤ 64)
      (elemApp : TyApp) (q : Qp) (p : MrPlace) (elemSz : Size) (idx : Nat) (γt : LLBCThreadId) (vs : List LLBCVal)
      (hbd : elemApp.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : elemApp.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : elemApp.ConcreteAssocsPolyRoot)
      (hdepth : ∀ u ∈ vs, valAliasDepthLe pc.bundle elemApp kCallee kMax u = true) :
      evalShrPlaceArrayElems ctx.κ_callee (evalTyAppPreds ctx.κ_callee) elemApp q p elemSz idx γt vs aliasFuel ⊣⊢@{IProp GF}
        evalShrPlaceArrayElems ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (elemApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) q p elemSz idx γt vs aliasFuel := by
    cases hvs : vs with
    | nil => unfold evalShrPlaceArrayElems; exact bi_rfl
    | cons v vs' =>
      simp only [evalShrPlaceArrayElems]
      refine Iris.BI.sep_congr ?_ ?_
      · exact evalShrPlace_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax
          elemApp γt q (placeOffset p ⟨idx * elemSz.raw⟩) v hbd hcov hconc
          (hdepth v (by simp [hvs]))
      · exact evalShrPlaceArrayElems_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax
          elemApp q p elemSz (idx + 1) γt vs' hbd hcov hconc
          (fun u hu => hdepth u (by simp [hvs, hu]))
  termination_by (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      (try rw [hvs])
      apply Prod.Lex.left; simp_wf; omega

  private theorem evalShrPlaceFieldList_subst_of_val_aux
      {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
      (aliasFuel kCallee kMax : Nat) (hk : kCallee + kArg ≤ aliasFuel) (haf64 : aliasFuel ≤ 64)
      (hkMax : kMax + kArg ≤ 64)
      (ts : List TyApp) (q : Qp) (p : MrPlace) (fs : List (Offset × Ty)) (γt : LLBCThreadId) (vs : List LLBCVal)
      (hbd : ∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : ∀ t ∈ ts, t.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : ∀ t ∈ ts, t.ConcreteAssocsPolyRoot)
      (hlen : ts.length = vs.length)
      (hdepth : ∀ (i : Nat) (hi : i < ts.length) (hvi : i < vs.length),
        valAliasDepthLe pc.bundle (ts[i]'hi) kCallee kMax (vs[i]'hvi) = true) :
      evalShrPlaceFieldList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts q p fs γt vs aliasFuel ⊣⊢@{IProp GF}
        evalShrPlaceFieldList ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) q p fs γt vs aliasFuel := by
    cases ts with
    | nil => cases fs <;> cases vs <;> unfold evalShrPlaceFieldList <;> exact bi_rfl
    | cons t ts' =>
      cases fs with
      | nil => unfold evalShrPlaceFieldList; exact bi_rfl
      | cons f fs' =>
        cases hvs : vs with
        | nil => rw [hvs] at hlen; cases hlen
        | cons v vs' =>
          simp only [List.map_cons, evalShrPlaceFieldList]
          simp only [List.length_cons, hvs, Nat.succ.injEq] at hlen
          refine Iris.BI.sep_congr ?_ ?_
          · exact evalShrPlace_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax
              t γt q (placeOffset p f.1) v (hbd t (by simp)) (hcov t (by simp)) (hconc t (by simp))
              (by simpa [hvs] using hdepth 0 (Nat.zero_lt_succ _) (by rw [hvs]; exact Nat.zero_lt_succ _))
          · exact evalShrPlaceFieldList_subst_of_val_aux ctx hf aliasFuel kCallee kMax hk haf64 hkMax
              ts' q p fs' γt vs'
              (fun y hy => hbd y (List.mem_cons_of_mem _ hy))
              (fun y hy => hcov y (List.mem_cons_of_mem _ hy))
              (fun y hy => hconc y (List.mem_cons_of_mem _ hy))
              hlen (fun i hi hvi => by
                simpa [hvs] using hdepth (i + 1) (Nat.succ_lt_succ hi)
                  (by rw [hvs]; exact Nat.succ_lt_succ hvi))
  termination_by (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      (try rw [hvs])
      apply Prod.Lex.left; simp_wf; omega
end

end EvalValSubstByVal

/-! ## Section 5: Public `HiInstCtx` & `InstCtx` Corollaries (`ownValPlace_subst_of_val`, etc.) -/

section PublicValSubstCorollaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}}

theorem evalTyAppPreds_ownNoAddr_subst_of_val
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
    (kCallee kMax : Nat) (hk : kCallee + kArg ≤ 64) (hkMax : kMax + kArg ≤ 64)
    (t : TyApp) (γt : LLBCThreadId) (v : LLBCVal)
    (hbd : t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
    (hcov : t.AssocCovered ctx.trSub ctx.assocSub)
    (hconc : t.ConcreteAssocsPolyRoot)
    (hdepth : valAliasDepthLe pc.bundle t kCallee kMax v = true) :
    (evalTyAppPreds ctx.κ_callee t).ownNoAddr γt v ⊣⊢@{IProp GF}
      (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)).ownNoAddr γt v := by
  rw [evalTyAppPreds_unfold, evalTyAppPreds_unfold]
  exact evalOwnNoAddr_subst_of_val_aux ctx hf 64 kCallee kMax hk (Nat.le_refl 64) hkMax
    t γt v hbd hcov hconc hdepth

theorem evalTyAppPreds_ownPlace_subst_of_val
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
    (kCallee kMax : Nat) (hk : kCallee + kArg ≤ 64) (hkMax : kMax + kArg ≤ 64)
    (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hbd : t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
    (hcov : t.AssocCovered ctx.trSub ctx.assocSub)
    (hconc : t.ConcreteAssocsPolyRoot)
    (hdepth : valAliasDepthLe pc.bundle t kCallee kMax v = true) :
    (evalTyAppPreds ctx.κ_callee t).ownPlace γt p v ⊣⊢@{IProp GF}
      (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)).ownPlace γt p v := by
  rw [evalTyAppPreds_unfold, evalTyAppPreds_unfold]
  exact evalOwnPlace_subst_of_val_aux ctx hf 64 kCallee kMax hk (Nat.le_refl 64) hkMax
    t γt p v hbd hcov hconc hdepth

theorem evalTyAppPreds_shrPlace_subst_of_val
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
    (kCallee kMax : Nat) (hk : kCallee + kArg ≤ 64) (hkMax : kMax + kArg ≤ 64)
    (t : TyApp) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
    (hbd : t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
    (hcov : t.AssocCovered ctx.trSub ctx.assocSub)
    (hconc : t.ConcreteAssocsPolyRoot)
    (hdepth : valAliasDepthLe pc.bundle t kCallee kMax v = true) :
    (evalTyAppPreds ctx.κ_callee t).shrPlace γt q p v ⊣⊢@{IProp GF}
      (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)).shrPlace γt q p v := by
  rw [evalTyAppPreds_unfold, evalTyAppPreds_unfold]
  exact evalShrPlace_subst_of_val_aux ctx hf 64 kCallee kMax hk (Nat.le_refl 64) hkMax
    t γt q p v hbd hcov hconc hdepth

theorem evalTyAppPreds_concretizes_subst_of_val
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) {kArg : Nat} (hf : ValSubstFuelPreds ctx kArg)
    (kCallee kMax : Nat) (hk : kCallee + kArg ≤ 64)
    (t : TyApp) (v : LLBCVal) (mv : MrValue)
    (hbd : t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
    (hcov : t.AssocCovered ctx.trSub ctx.assocSub)
    (hconc : t.ConcreteAssocsPolyRoot)
    (hdepth : valAliasDepthLe pc.bundle t kCallee kMax v = true) :
    (evalTyAppPreds ctx.κ_callee t).concretizes v mv ⊣⊢@{IProp GF}
      (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)).concretizes v mv := by
  rw [evalTyAppPreds_unfold, evalTyAppPreds_unfold]
  exact concretizesApp_subst_of_val ctx hf kCallee kMax hk t v mv hbd hcov hconc hdepth

/-- Bundled `HiSubstCtx` substitution for `ownValPlace` (`SemCtx.empty`, per-value). -/
theorem ownValPlace_subst_of_hiSubstCtx {pc : ProgCtx T}
    {hκ_caller hκ_callee : HiInstCtx T GF Eff pc} {kArg : Nat}
    (hs : HiSubstCtx T GF Eff pc hκ_caller hκ_callee kArg)
    (kCallee kMax : Nat) (hk : kCallee + kArg ≤ 64) (hkMax : kMax + kArg ≤ 64)
    (pty : PolyTyId) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hdepth : valAliasDepthLe pc.bundle (TyApp.ofPoly hκ_callee.toInstCtx pty) kCallee kMax v = true) :
    ownValPlace hκ_callee.toInstCtx γt p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds hκ_caller.toInstCtx
        (.poly pty hs.tySub hκ_callee.constArgs hs.trSub)).ownPlace γt p v := by
  unfold ownValPlace
  have heq := evalTyAppPreds_ownPlace_subst_of_val hs.toValSubstCtx hs.toValSubstFuelPreds
    kCallee kMax hk hkMax (TyApp.ofPoly hκ_callee.toInstCtx pty) γt p v
    (TyApp.inBounds_ofPoly hκ_callee.toInstCtx pty)
    (TyApp.assocCovered_ofPoly hκ_callee.toInstCtx pty hs.trSub hs.assocSub)
    (TyApp.concreteAssocsPolyRoot_ofPoly hκ_callee.toInstCtx pty) hdepth
  simp only [HiSubstCtx.toValSubstCtx] at heq
  rwa [TyApp.ofPoly_subst hκ_callee.toInstCtx hs.tySub hs.cSub hs.trSub hs.assocSub
    hs.toValSubstCtx.htyLen hs.toValSubstCtx.htrLen pty] at heq

/-- Bundled `HiSubstCtx` substitution for `shrValPlace` (`SemCtx.empty`, per-value). -/
theorem shrValPlace_subst_of_hiSubstCtx {pc : ProgCtx T}
    {hκ_caller hκ_callee : HiInstCtx T GF Eff pc} {kArg : Nat}
    (hs : HiSubstCtx T GF Eff pc hκ_caller hκ_callee kArg)
    (kCallee kMax : Nat) (hk : kCallee + kArg ≤ 64) (hkMax : kMax + kArg ≤ 64)
    (pty : PolyTyId) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
    (hdepth : valAliasDepthLe pc.bundle (TyApp.ofPoly hκ_callee.toInstCtx pty) kCallee kMax v = true) :
    shrValPlace hκ_callee.toInstCtx γt q p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds hκ_caller.toInstCtx
        (.poly pty hs.tySub hκ_callee.constArgs hs.trSub)).shrPlace γt q p v := by
  unfold shrValPlace
  have heq := evalTyAppPreds_shrPlace_subst_of_val hs.toValSubstCtx hs.toValSubstFuelPreds
    kCallee kMax hk hkMax (TyApp.ofPoly hκ_callee.toInstCtx pty) γt q p v
    (TyApp.inBounds_ofPoly hκ_callee.toInstCtx pty)
    (TyApp.assocCovered_ofPoly hκ_callee.toInstCtx pty hs.trSub hs.assocSub)
    (TyApp.concreteAssocsPolyRoot_ofPoly hκ_callee.toInstCtx pty) hdepth
  simp only [HiSubstCtx.toValSubstCtx] at heq
  rwa [TyApp.ofPoly_subst hκ_callee.toInstCtx hs.tySub hs.cSub hs.trSub hs.assocSub
    hs.toValSubstCtx.htyLen hs.toValSubstCtx.htrLen pty] at heq

/-- Bundled `HiSubstCtx` substitution for `ownValNoAddr` (`SemCtx.empty`, per-value). -/
theorem ownValNoAddr_subst_of_hiSubstCtx {pc : ProgCtx T}
    {hκ_caller hκ_callee : HiInstCtx T GF Eff pc} {kArg : Nat}
    (hs : HiSubstCtx T GF Eff pc hκ_caller hκ_callee kArg)
    (kCallee kMax : Nat) (hk : kCallee + kArg ≤ 64) (hkMax : kMax + kArg ≤ 64)
    (pty : PolyTyId) (γt : LLBCThreadId) (v : LLBCVal)
    (hdepth : valAliasDepthLe pc.bundle (TyApp.ofPoly hκ_callee.toInstCtx pty) kCallee kMax v = true) :
    ownValNoAddr hκ_callee.toInstCtx γt pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds hκ_caller.toInstCtx
        (.poly pty hs.tySub hκ_callee.constArgs hs.trSub)).ownNoAddr γt v := by
  unfold ownValNoAddr
  have heq := evalTyAppPreds_ownNoAddr_subst_of_val hs.toValSubstCtx hs.toValSubstFuelPreds
    kCallee kMax hk hkMax (TyApp.ofPoly hκ_callee.toInstCtx pty) γt v
    (TyApp.inBounds_ofPoly hκ_callee.toInstCtx pty)
    (TyApp.assocCovered_ofPoly hκ_callee.toInstCtx pty hs.trSub hs.assocSub)
    (TyApp.concreteAssocsPolyRoot_ofPoly hκ_callee.toInstCtx pty) hdepth
  simp only [HiSubstCtx.toValSubstCtx] at heq
  rwa [TyApp.ofPoly_subst hκ_callee.toInstCtx hs.tySub hs.cSub hs.trSub hs.assocSub
    hs.toValSubstCtx.htyLen hs.toValSubstCtx.htrLen pty] at heq

/-- Bundled `HiSubstCtx` substitution for `concretizesPoly` (`SemCtx.empty`, per-value). -/
theorem concretizes_subst_of_hiSubstCtx {pc : ProgCtx T}
    {hκ_caller hκ_callee : HiInstCtx T GF Eff pc} {kArg : Nat}
    (hs : HiSubstCtx T GF Eff pc hκ_caller hκ_callee kArg)
    (kCallee kMax : Nat) (hk : kCallee + kArg ≤ 64)
    (pty : PolyTyId) (v : LLBCVal) (mv : MrValue)
    (hdepth : valAliasDepthLe pc.bundle (TyApp.ofPoly hκ_callee.toInstCtx pty) kCallee kMax v = true) :
    concretizesPoly hκ_callee.toInstCtx pty v mv ⊣⊢@{IProp GF}
      (evalTyAppPreds hκ_caller.toInstCtx
        (.poly pty hs.tySub hκ_callee.constArgs hs.trSub)).concretizes v mv := by
  conv => rhs; rw [evalTyAppPreds_unfold]; dsimp only
  exact concretizesPoly_subst_of_val hs.toValSubstCtx hs.toValSubstFuelPreds kCallee kMax hk pty v mv hdepth

/-- Trait-free `HiInstCtx.instCallee` substitution for `ownValPlace` (no-alias specialization). -/
theorem HiInstCtx.ownValPlace_subst_of_val_noTraits {pc : ProgCtx T}
    (hκ_caller : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc)) (constArgs' : List Int)
    (tySub : List TyApp) (kArg : Nat) (hk : kArg ≤ 64)
    (hlen : hiTyArgs'.length = tySub.length)
    (hagree : ∀ (i : Nat) (H : HiTyRel T GF Eff pc) (a : TyApp),
      hiTyArgs'[i]? = some H → tySub[i]? = some a → HiTyArgAgree pc hκ_caller kArg H a)
    (kCallee kMax : Nat) (hkC : kCallee + kArg ≤ 64) (hkMax : kMax + kArg ≤ 64)
    (pty : PolyTyId) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hdepth : valAliasDepthLe pc.bundle
      (TyApp.ofPoly (hκ_caller.instCallee hiTyArgs' constArgs' []).toInstCtx pty) kCallee kMax v = true) :
    ownValPlace (hκ_caller.instCallee hiTyArgs' constArgs' []).toInstCtx γt p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds hκ_caller.toInstCtx (.poly pty tySub constArgs' [])).ownPlace γt p v :=
  ownValPlace_subst_of_hiSubstCtx
    (HiSubstCtx.of_agree_noTraits pc hκ_caller hiTyArgs' constArgs' tySub kArg hk hlen hagree)
    kCallee kMax hkC hkMax pty γt p v hdepth

/-- Trait-free `HiInstCtx.instCallee` substitution for `shrValPlace`. -/
theorem HiInstCtx.shrValPlace_subst_of_val_noTraits {pc : ProgCtx T}
    (hκ_caller : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc)) (constArgs' : List Int)
    (tySub : List TyApp) (kArg : Nat) (hk : kArg ≤ 64)
    (hlen : hiTyArgs'.length = tySub.length)
    (hagree : ∀ (i : Nat) (H : HiTyRel T GF Eff pc) (a : TyApp),
      hiTyArgs'[i]? = some H → tySub[i]? = some a → HiTyArgAgree pc hκ_caller kArg H a)
    (kCallee kMax : Nat) (hkC : kCallee + kArg ≤ 64) (hkMax : kMax + kArg ≤ 64)
    (pty : PolyTyId) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
    (hdepth : valAliasDepthLe pc.bundle
      (TyApp.ofPoly (hκ_caller.instCallee hiTyArgs' constArgs' []).toInstCtx pty) kCallee kMax v = true) :
    shrValPlace (hκ_caller.instCallee hiTyArgs' constArgs' []).toInstCtx γt q p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds hκ_caller.toInstCtx (.poly pty tySub constArgs' [])).shrPlace γt q p v :=
  shrValPlace_subst_of_hiSubstCtx
    (HiSubstCtx.of_agree_noTraits pc hκ_caller hiTyArgs' constArgs' tySub kArg hk hlen hagree)
    kCallee kMax hkC hkMax pty γt q p v hdepth

/-- Trait-free `HiInstCtx.instCallee` substitution for `ownValNoAddr`. -/
theorem HiInstCtx.ownValNoAddr_subst_of_val_noTraits {pc : ProgCtx T}
    (hκ_caller : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc)) (constArgs' : List Int)
    (tySub : List TyApp) (kArg : Nat) (hk : kArg ≤ 64)
    (hlen : hiTyArgs'.length = tySub.length)
    (hagree : ∀ (i : Nat) (H : HiTyRel T GF Eff pc) (a : TyApp),
      hiTyArgs'[i]? = some H → tySub[i]? = some a → HiTyArgAgree pc hκ_caller kArg H a)
    (kCallee kMax : Nat) (hkC : kCallee + kArg ≤ 64) (hkMax : kMax + kArg ≤ 64)
    (pty : PolyTyId) (γt : LLBCThreadId) (v : LLBCVal)
    (hdepth : valAliasDepthLe pc.bundle
      (TyApp.ofPoly (hκ_caller.instCallee hiTyArgs' constArgs' []).toInstCtx pty) kCallee kMax v = true) :
    ownValNoAddr (hκ_caller.instCallee hiTyArgs' constArgs' []).toInstCtx γt pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds hκ_caller.toInstCtx (.poly pty tySub constArgs' [])).ownNoAddr γt v :=
  ownValNoAddr_subst_of_hiSubstCtx
    (HiSubstCtx.of_agree_noTraits pc hκ_caller hiTyArgs' constArgs' tySub kArg hk hlen hagree)
    kCallee kMax hkC hkMax pty γt v hdepth

/-- Trait-free `HiInstCtx.instCallee` substitution for `concretizesPoly`. -/
theorem HiInstCtx.concretizes_subst_of_val_noTraits {pc : ProgCtx T}
    (hκ_caller : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc)) (constArgs' : List Int)
    (tySub : List TyApp) (kArg : Nat) (hk : kArg ≤ 64)
    (hlen : hiTyArgs'.length = tySub.length)
    (hagree : ∀ (i : Nat) (H : HiTyRel T GF Eff pc) (a : TyApp),
      hiTyArgs'[i]? = some H → tySub[i]? = some a → HiTyArgAgree pc hκ_caller kArg H a)
    (kCallee kMax : Nat) (hkC : kCallee + kArg ≤ 64)
    (pty : PolyTyId) (v : LLBCVal) (mv : MrValue)
    (hdepth : valAliasDepthLe pc.bundle
      (TyApp.ofPoly (hκ_caller.instCallee hiTyArgs' constArgs' []).toInstCtx pty) kCallee kMax v = true) :
    concretizesPoly (hκ_caller.instCallee hiTyArgs' constArgs' []).toInstCtx pty v mv ⊣⊢@{IProp GF}
      (evalTyAppPreds hκ_caller.toInstCtx (.poly pty tySub constArgs' [])).concretizes v mv :=
  concretizes_subst_of_hiSubstCtx
    (HiSubstCtx.of_agree_noTraits pc hκ_caller hiTyArgs' constArgs' tySub kArg hk hlen hagree)
    kCallee kMax hkC pty v mv hdepth

private theorem ValSubstFuelPreds.of_aliasDepthLe
    {pc : ProgCtx T} (ctx : ValSubstCtx T GF pc) (kArg : Nat) (hkArg : kArg ≤ 64)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      ctx.κ_callee.tyArgs[i]? = some I → ctx.tySub[i]? = some a →
      SemTyPredsEquiv I.preds (evalTyAppPreds ctx.κ_caller a))
    (htyDepth : ∀ a ∈ ctx.tySub,
      TyApp.aliasDepthLe pc.bundle a kArg (fun _ => none) 64 = true)
    (hassocPreds : ∀ (c aid : Nat), c < ctx.κ_callee.traitArgs.length →
      match ctx.assocSub c aid with
      | some a =>
        ∃ I, ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          SemTyPredsEquiv I.preds (evalTyAppPreds ctx.κ_caller a)
      | none =>
        match ctx.trSub[c]? with
        | some (.clause c') =>
          ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            ctx.κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocDepth : ∀ c aid a, c < ctx.κ_callee.traitArgs.length →
      ctx.assocSub c aid = some a →
      TyApp.aliasDepthLe pc.bundle a kArg (fun _ => none) 64 = true)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < ctx.κ_callee.traitArgs.length → ctx.trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (ctx.assocSub c aid = some (.assoc c' aid)) ∨
        (ctx.assocSub c aid = none ∧
          ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            ctx.κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          ctx.assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc ctx.κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc ctx.κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (concretizesApp ctx.κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp ctx.κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc ctx.κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc ctx.κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < ctx.κ_callee.traitArgs.length → ctx.trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnNoAddr ctx.κ_caller (evalTyAppPreds ctx.κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr ctx.κ_caller (evalTyAppPreds ctx.κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc ctx.κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc ctx.κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc ctx.κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True) :
    ValSubstFuelPreds ctx kArg where
  htyPreds i I a af hlo _ hI ha := by
    have hd := htyDepth a (List.mem_of_getElem? ha)
    have heq := evalStepFuel_evalTyAppPreds_eq_of_aliasDepthLe ctx.κ_caller hd af hkArg hlo
    rw [heq]; exact htyPreds i I a hI ha
  hassocPreds c aid hc := by
    have hs := hassocPreds c aid hc
    cases has : ctx.assocSub c aid with
    | none => simp only [has] at hs ⊢; exact hs
    | some a =>
      rw [has] at hs
      obtain ⟨I, hI, heqv⟩ := hs
      refine ⟨I, hI, fun af hlo _ => ?_⟩
      have hd := hassocDepth c aid a hc has
      have heq := evalStepFuel_evalTyAppPreds_eq_of_aliasDepthLe ctx.κ_caller hd af hkArg hlo
      rw [heq]; exact heqv
  htrAssoc := htrAssoc
  htrAssocPreds := htrAssocPreds

/-- Public `InstCtx` (`SemCtx.empty`) per-value substitution for `ownValPlace` (matching
    `LLBC.ownValPlace_subst`, but replacing static `TyApp.evalAliasDepthLe` with value-guided
    `valAliasDepthLe` so transparent `Box`-recursive ADTs like `List<T>` work cleanly). -/
theorem ownValPlace_subst_of_val
    (pc : ProgCtx T) (κ_caller κ_callee : InstCtx T GF pc SemCtx.empty)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (kCallee kMax kArg : Nat) (hk : kCallee + kArg ≤ 64) (hkMax : kMax + kArg ≤ 64)
    (hkArg : kArg ≤ 64)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      SemTyPredsEquiv I.preds (evalTyAppPreds κ_caller a))
    (htyDepth : ∀ a ∈ tySub, TyApp.aliasDepthLe pc.bundle a kArg (fun _ => none) 64 = true)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          SemTyPredsEquiv I.preds (evalTyAppPreds κ_caller a)
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocDepth : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a → TyApp.aliasDepthLe pc.bundle a kArg (fun _ => none) 64 = true)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hdepth : valAliasDepthLe pc.bundle (TyApp.ofPoly κ_callee pty) kCallee kMax v = true) :
    ownValPlace κ_callee γt p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller (.poly pty tySub κ_callee.constArgs trSub)).ownPlace γt p v := by
  let ctx : ValSubstCtx T GF pc :=
    { κ_caller := κ_caller, κ_callee := κ_callee, tySub := tySub, cSub := cSub, trSub := trSub,
      assocSub := assocSub, htyLen := htyLen, hty := hty, htrLen := htrLen, htr := htr, hassoc := hassoc }
  let hf := ValSubstFuelPreds.of_aliasDepthLe ctx kArg hkArg htyPreds htyDepth hassocPreds hassocDepth
    htrAssoc htrAssocPreds
  unfold ownValPlace
  have heq := evalTyAppPreds_ownPlace_subst_of_val ctx hf kCallee kMax hk hkMax
    (TyApp.ofPoly κ_callee pty) γt p v
    (TyApp.inBounds_ofPoly κ_callee pty)
    (TyApp.assocCovered_ofPoly κ_callee pty trSub assocSub)
    (TyApp.concreteAssocsPolyRoot_ofPoly κ_callee pty) hdepth
  rwa [TyApp.ofPoly_subst κ_callee tySub cSub trSub assocSub htyLen htrLen pty] at heq

/-- Public `InstCtx` (`SemCtx.empty`) per-value substitution for `shrValPlace`. -/
theorem shrValPlace_subst_of_val
    (pc : ProgCtx T) (κ_caller κ_callee : InstCtx T GF pc SemCtx.empty)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (kCallee kMax kArg : Nat) (hk : kCallee + kArg ≤ 64) (hkMax : kMax + kArg ≤ 64)
    (hkArg : kArg ≤ 64)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      SemTyPredsEquiv I.preds (evalTyAppPreds κ_caller a))
    (htyDepth : ∀ a ∈ tySub, TyApp.aliasDepthLe pc.bundle a kArg (fun _ => none) 64 = true)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          SemTyPredsEquiv I.preds (evalTyAppPreds κ_caller a)
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocDepth : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a → TyApp.aliasDepthLe pc.bundle a kArg (fun _ => none) 64 = true)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
    (hdepth : valAliasDepthLe pc.bundle (TyApp.ofPoly κ_callee pty) kCallee kMax v = true) :
    shrValPlace κ_callee γt q p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller (.poly pty tySub κ_callee.constArgs trSub)).shrPlace γt q p v := by
  let ctx : ValSubstCtx T GF pc :=
    { κ_caller := κ_caller, κ_callee := κ_callee, tySub := tySub, cSub := cSub, trSub := trSub,
      assocSub := assocSub, htyLen := htyLen, hty := hty, htrLen := htrLen, htr := htr, hassoc := hassoc }
  let hf := ValSubstFuelPreds.of_aliasDepthLe ctx kArg hkArg htyPreds htyDepth hassocPreds hassocDepth
    htrAssoc htrAssocPreds
  unfold shrValPlace
  have heq := evalTyAppPreds_shrPlace_subst_of_val ctx hf kCallee kMax hk hkMax
    (TyApp.ofPoly κ_callee pty) γt q p v
    (TyApp.inBounds_ofPoly κ_callee pty)
    (TyApp.assocCovered_ofPoly κ_callee pty trSub assocSub)
    (TyApp.concreteAssocsPolyRoot_ofPoly κ_callee pty) hdepth
  rwa [TyApp.ofPoly_subst κ_callee tySub cSub trSub assocSub htyLen htrLen pty] at heq

/-- Public `InstCtx` (`SemCtx.empty`) per-value substitution for `ownValNoAddr`. -/
theorem ownValNoAddr_subst_of_val
    (pc : ProgCtx T) (κ_caller κ_callee : InstCtx T GF pc SemCtx.empty)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (kCallee kMax kArg : Nat) (hk : kCallee + kArg ≤ 64) (hkMax : kMax + kArg ≤ 64)
    (hkArg : kArg ≤ 64)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      SemTyPredsEquiv I.preds (evalTyAppPreds κ_caller a))
    (htyDepth : ∀ a ∈ tySub, TyApp.aliasDepthLe pc.bundle a kArg (fun _ => none) 64 = true)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          SemTyPredsEquiv I.preds (evalTyAppPreds κ_caller a)
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocDepth : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a → TyApp.aliasDepthLe pc.bundle a kArg (fun _ => none) 64 = true)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (γt : LLBCThreadId) (v : LLBCVal)
    (hdepth : valAliasDepthLe pc.bundle (TyApp.ofPoly κ_callee pty) kCallee kMax v = true) :
    ownValNoAddr κ_callee γt pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller (.poly pty tySub κ_callee.constArgs trSub)).ownNoAddr γt v := by
  let ctx : ValSubstCtx T GF pc :=
    { κ_caller := κ_caller, κ_callee := κ_callee, tySub := tySub, cSub := cSub, trSub := trSub,
      assocSub := assocSub, htyLen := htyLen, hty := hty, htrLen := htrLen, htr := htr, hassoc := hassoc }
  let hf := ValSubstFuelPreds.of_aliasDepthLe ctx kArg hkArg htyPreds htyDepth hassocPreds hassocDepth
    htrAssoc htrAssocPreds
  unfold ownValNoAddr
  have heq := evalTyAppPreds_ownNoAddr_subst_of_val ctx hf kCallee kMax hk hkMax
    (TyApp.ofPoly κ_callee pty) γt v
    (TyApp.inBounds_ofPoly κ_callee pty)
    (TyApp.assocCovered_ofPoly κ_callee pty trSub assocSub)
    (TyApp.concreteAssocsPolyRoot_ofPoly κ_callee pty) hdepth
  rwa [TyApp.ofPoly_subst κ_callee tySub cSub trSub assocSub htyLen htrLen pty] at heq

/-- Public `InstCtx` (`SemCtx.empty`) per-value substitution for `concretizesPoly`. -/
theorem concretizes_subst_of_val
    (pc : ProgCtx T) (κ_caller κ_callee : InstCtx T GF pc SemCtx.empty)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (kCallee kMax kArg : Nat) (hk : kCallee + kArg ≤ 64) (hkArg : kArg ≤ 64)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      SemTyPredsEquiv I.preds (evalTyAppPreds κ_caller a))
    (htyDepth : ∀ a ∈ tySub, TyApp.aliasDepthLe pc.bundle a kArg (fun _ => none) 64 = true)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          SemTyPredsEquiv I.preds (evalTyAppPreds κ_caller a)
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocDepth : ∀ c aid a, c < κ_callee.traitArgs.length →
      assocSub c aid = some a → TyApp.aliasDepthLe pc.bundle a kArg (fun _ => none) 64 = true)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (v : LLBCVal) (mv : MrValue)
    (hdepth : valAliasDepthLe pc.bundle (TyApp.ofPoly κ_callee pty) kCallee kMax v = true) :
    concretizesPoly κ_callee pty v mv ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller (.poly pty tySub κ_callee.constArgs trSub)).concretizes v mv := by
  let ctx : ValSubstCtx T GF pc :=
    { κ_caller := κ_caller, κ_callee := κ_callee, tySub := tySub, cSub := cSub, trSub := trSub,
      assocSub := assocSub, htyLen := htyLen, hty := hty, htrLen := htrLen, htr := htr, hassoc := hassoc }
  let hf := ValSubstFuelPreds.of_aliasDepthLe ctx kArg hkArg htyPreds htyDepth hassocPreds hassocDepth
    htrAssoc htrAssocPreds
  conv => rhs; rw [evalTyAppPreds_unfold]; dsimp only
  exact concretizesPoly_subst_of_val ctx hf kCallee kMax hk pty v mv hdepth

end PublicValSubstCorollaries

end Aeneas.HiRel

