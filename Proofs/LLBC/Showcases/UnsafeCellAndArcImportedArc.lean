/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Proofs.LLBC.Showcases.UnsafeCellAndArcImportedDefs
import Proofs.LLBC.Showcases.StdBoxWP
import Proofs.LLBC.Showcases.StdCoreAtomicWP

/-!
# Showcase #4 (`UnsafeCellAndArcImported`): `MyArc<u64>` & `arc_client` Structured LLBC AST Proofs

Companion module to `UnsafeCellAndArcImportedDefs.lean` and `UnsafeCellAndArcImported.lean`:
1. Defines `arcInnerU64Layout : ArcInnerLayout X86_64` matching Charon's concrete `ArcInner<u64>`
   layout (size 16, align 8) and bridges `arcInnerU64Ty` (`Atomic(UnsafeCell(Align8(usize)))`) with
   `CellAndArc`'s `ArcInnerLayout` (`usize`).
2. Instantiates `PromotedCache` (`arcStaticCacheInv` & `arcStaticCacheInv_alloc`) and the reusable
   stdlib `live_fn_spec` combinators (`StdCoreAtomicWP`, `StdBoxAllocWP`, `StdBoxWP`, `StdCoreShimsWP`,
   `StdAllocLayoutWP`, `StdAllocLayoutCoreWP`, `StdAllocPtrWP`, `StdAllocPtrExtWP`) on `arcMonoProg`.
3. Verifies **100% on the structured LLBC AST** (`LAstWP` / `AstTactics`, zero raw CFG block-ID stepping):
   - `MyArc<u64>::new(data: u64) -> MyArc<u64>` (`myArcNewU64_lfn_spec`, `FD[8]`)
   - `MyArc<u64>::clone_arc(&self) -> MyArc<u64>` (`myArcCloneU64_lfn_spec`, `FD[9]`)
   - `MyArc<u64>::get_ref(&self) -> &u64` (`myArcGetRefU64_lfn_spec`, `FD[10]`)
   - `MyArc<u64>::drop_arc(self)` (`myArcDropU64_lfn_spec`, `FD[11]`, including `Loop` + `Switch` + `Drop`)
   - `arc_client() -> u64` (`arcClient_lfn_spec`, `FD[1]`, proving `arc_client() == 84`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

local stepindex Nat

namespace LLBC.Showcases.UnsafeCellAndArcImported

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt LLBC.Lib LLBC.Showcases

/-! ## Section 1: Deterministic Stdlib Callee/Global Lookup & `ArcInnerLayout` Bridge -/

noncomputable section ArcStdlibDeclsAndLayout

def arcCacheN : Namespace := libSyncN .@ "arc_promoted_cache"
def arcArcN : Namespace := libSyncN .@ "myarc"

/-- Extract all direct `.FnPointer` callees from `func.blocks` in block-entry order. -/
def fnDirectCallees (func : Function) : List FnName :=
  func.blocks.entries.filterMap fun (_, bb) =>
    match bb.terminator with
    | .Call (.Constant (.FnPointer nm) _) .. => some nm
    | _ => none

-- Direct stdlib callees of `MyArc::{new, clone_arc, drop_arc}<u64>`
def atomicNewKey : MonoKey := (resolveMonoKeyFromCall myArcNewU64Key.env myArcNewPf 17).getD arcDummyKey
def atomicNewName : FnName := ((seqDirectCallees 32 myArcNewU64Mfn)[0]?).get rfl
def atomicNewMfn : Function := (arcMonoProg.functions.get atomicNewName).get rfl

def boxNewInnerKey : MonoKey := (resolveMonoKeyFromCall myArcNewU64Key.env myArcNewPf 18).getD arcDummyKey
def boxNewInnerName : FnName := ((seqDirectCallees 32 myArcNewU64Mfn)[1]?).get rfl
def boxNewInnerMfn : Function := (arcMonoProg.functions.get boxNewInnerName).get rfl

def boxIntoRawInnerKey : MonoKey := (resolveMonoKeyFromCall myArcNewU64Key.env myArcNewPf 19).getD arcDummyKey
def boxIntoRawInnerName : FnName := ((seqDirectCallees 32 myArcNewU64Mfn)[2]?).get rfl
def boxIntoRawInnerMfn : Function := (arcMonoProg.functions.get boxIntoRawInnerName).get rfl

def fetchAddKey : MonoKey := (resolveMonoKeyFromCall myArcCloneU64Key.env myArcClonePf 20).getD arcDummyKey
def fetchAddName : FnName := ((seqDirectCallees 16 myArcCloneU64Mfn)[0]?).get rfl
def fetchAddMfn : Function := (arcMonoProg.functions.get fetchAddName).get rfl

def fetchSubKey : MonoKey := (resolveMonoKeyFromCall myArcDropU64Key.env myArcDropPf 21).getD arcDummyKey
def fetchSubName : FnName := ((seqDirectCallees 32 myArcDropU64Mfn)[0]?).get rfl
def fetchSubMfn : Function := (arcMonoProg.functions.get fetchSubName).get rfl

def fenceKey : MonoKey := (resolveMonoKeyFromCall myArcDropU64Key.env myArcDropPf 22).getD arcDummyKey
def fenceName : FnName := ((seqDirectCallees 32 myArcDropU64Mfn)[1]?).get rfl
def fenceMfn : Function := (arcMonoProg.functions.get fenceName).get rfl

def boxFromRawInnerKey : MonoKey := (resolveMonoKeyFromCall myArcDropU64Key.env myArcDropPf 23).getD arcDummyKey
def boxFromRawInnerName : FnName := ((seqDirectCallees 32 myArcDropU64Mfn)[2]?).get rfl
def boxFromRawInnerMfn : Function := (arcMonoProg.functions.get boxFromRawInnerName).get rfl

/-- Extract the `.Drop` callee `PolyCallee` from `myArcDropPf`. -/
def findDropCalleeInFun (pf : PolyFunction) : Option PolyCallee :=
  pf.blocks.findSome? fun (_, bb) =>
    match bb.terminator with
    | .Drop _ _ callee .. => some callee
    | _ => none

def boxDropGlueInnerKey : MonoKey :=
  (match findDropCalleeInFun myArcDropPf with
   | some callee =>
     match resolveCalleeFull? X86_64 (arcSmallLookupBundle arcBundle) myArcDropU64Key.env callee with
     | .ok (.mono k) => some k
     | _ => none
   | none => none).getD arcDummyKey

def boxDropGlueInnerName : FnName := ((seqDirectCallees 32 myArcDropU64Mfn)[3]?).get rfl
def boxDropGlueInnerMfn : Function := (arcMonoProg.functions.get boxDropGlueInnerName).get rfl

/-- Extract sized fields of `arcInnerU64Ty`. -/
def arcInnerRawFields : List (Offset × MiniRust.Ty) :=
  match arcInnerU64Ty with
  | .Tuple fs _ none => fs
  | _ => []

def arcInnerHeadLay : TupleHeadLayout :=
  match arcInnerU64Ty with
  | .Tuple _ hd none => hd
  | _ => { «end» := arcSz16, align := arcAl8, packed_align := none }

def isArcTupleTy : MiniRust.Ty → Bool
  | .Tuple .. => true
  | _ => false

/-- Field index of `count : AtomicUsize` in `arcInnerU64Ty` (`0` or `1` depending on `rustc` layout). -/
def arcInnerCountIdx : Nat :=
  match arcInnerRawFields.findIdx? (fun f => isArcTupleTy f.2) with
  | some idx => idx
  | none => 0

def arcInnerDataIdx : Nat :=
  if arcInnerCountIdx == 0 then 1 else 0

def arcInnerCountOff : Offset :=
  (arcInnerRawFields[arcInnerCountIdx]?.map Prod.fst).getD Size.ZERO

def arcInnerDataOff : Offset :=
  (arcInnerRawFields[arcInnerDataIdx]?.map Prod.fst).getD arcSz8

def arcInnerLayoutFields : List (Offset × MiniRust.Ty) :=
  arcInnerRawFields.map fun (off, ty) =>
    if isArcTupleTy ty then (off, arcUsizeTy) else (off, ty)

/-- Concrete `CellAndArc.ArcInnerLayout` matching `arcMonoProg`'s `ArcInner<u64>` layout (size 16, align 8). -/
def arcInnerU64Layout : ArcInnerLayout X86_64 where
  sizedFields := arcInnerLayoutFields
  headLay := arcInnerHeadLay
  countIdx := arcInnerCountIdx
  dataIdx := arcInnerDataIdx
  countOff := arcInnerCountOff
  dataOff := arcInnerDataOff
  dataTy := arcU64Ty
  hLen := rfl
  hIdxNe := by decide
  hCountIdx := rfl
  hDataIdx := rfl

theorem arcInnerU64Layout_size : arcInnerU64Layout.innerSize = arcSz16 := rfl
theorem arcInnerU64Layout_align : arcInnerU64Layout.innerAlign = arcAl8 := rfl
theorem arcInnerU64Layout_wf (prog : Program) : arcInnerU64Layout.innerTy.Wf X86_64 prog :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 prog arcInnerU64Layout.innerTy 128 rfl

/-- Atomic wrapper value `.Tuple [.Tuple [.Tuple [.Int n]]]` matching `arcAtomicUsizeTy` (`Atomic<UnsafeCell<Align8<usize>>>`). -/
def arcAtomicUsizeVal (n : Int) : MrValue :=
  .Tuple [.Tuple [.Tuple [.Int n]]]

private theorem arc_live_place_pts_extract_place_meta {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : MrPlace) (dq : DFrac) (mv : MrValue) (ty : MiniRust.Ty) :
    live_place_pts X86_64 env p dq mv ty ⊢@{IProp GF}
      live_place_pts X86_64 env p dq mv ty ∗ ∃ id0 off0, place_meta X86_64 p ty id0 off0 := by
  unfold live_place_pts live_place_pts_raw
  iintro ⟨%bs, %hdec, ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hi, Hsl⟩, Hv⟩
  isplitl [Hsl Hv]
  · iexists bs
    isplitr
    · ipureintro; exact hdec
    isplitl [Hsl]
    · iexists id, kind, ba, asz, aal, off, sz, al
      isplitr
      · ipureintro; exact hp
      iframe Hi Hsl
    · iexact Hv
  · iexists id, off; unfold place_meta; iexists kind, ba, asz, aal, sz, al
    isplitr
    · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
    iexact Hi

/-- Unwrap/wrap 1-field offset-0 padding-free tuple `Tuple [(0, innerTy)] head none` around `live_place_pts`. -/
theorem live_place_pts_tuple1_zero_iff {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : MrPlace) (dq : DFrac)
    (v : MrValue) (innerTy tupTy : MiniRust.Ty) (head : TupleHeadLayout)
    (sz : Size) (al : Align)
    (htup : tupTy = .Tuple [(Size.ZERO, innerTy)] head none)
    (hwf_tup : tupTy.Wf X86_64 env.prog)
    (hlay_in : innerTy.layout? X86_64 = some (.Sized sz al))
    (hlay_tup : tupTy.layout? X86_64 = some (.Sized sz al))
    (haligned : al.isAligned p.ptr.thin_pointer.addr = true)
    (hmeta_none : p.ptr.metadata = none)
    (_hpad : head.headSizeAndAlign.1 = sz) :
    live_place_pts X86_64 env p dq (.Tuple [v]) tupTy ⊣⊢@{IProp GF}
      live_place_pts X86_64 env p dq v innerTy := by
  have haligned_fs : ∀ f ∈ ([(Size.ZERO, innerTy)] : List (Offset × MiniRust.Ty)),
      ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) →
        fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true := by
    intro f hf fsz fal hfl
    simp only [List.mem_singleton] at hf; subst hf
    dsimp only at hfl; rw [hlay_in] at hfl; cases hfl
    simpa [Size.ZERO, Size.bytes] using haligned
  have hoff0 : placeOffset p Size.ZERO = p := by
    rcases p with ⟨⟨tp, md⟩, alg⟩
    dsimp only at hmeta_none
    subst hmeta_none
    cases tp; simp [placeOffset, ThinPointer.widen, Size.ZERO, Size.bytes]
  subst htup
  have htot_sz : head.headSizeAndAlign.1 = sz :=
    (LayoutStrategy.Sized.inj (Option.some.inj hlay_tup)).1
  have hsort1 : sortIntervals [(Size.ZERO, sz)] = [(Size.ZERO, sz)] :=
    List.perm_singleton.mp (sortIntervals_perm [(Size.ZERO, sz)])
  have hgaps_eq : tuplePaddingGaps X86_64 head [(Size.ZERO, innerTy)] =
      [(Size.ZERO, Size.ZERO), (sz, Size.ZERO)] := by
    unfold tuplePaddingGaps tupleFieldIntervals complementGaps
    dsimp only [List.map]
    rw [hlay_in, htot_sz, hsort1]
    dsimp only [complementGapsSorted, Size.ZERO]
    have hsub : sz.raw - (0 + sz.raw) = 0 := by omega
    have hadd : 0 + sz.raw = sz.raw := Nat.zero_add sz.raw
    rw [hsub, hadd]
  isplit
  · iintro Htup
    icases (live_place_pts_tuple_split env p dq [v] [(Size.ZERO, innerTy)] head hwf_tup haligned_fs).mp $$ Htup with
      ⟨%id0, %off0, _Hm, %_, Hfs, _Hpad⟩
    icases BigSepL2.bigSepL2_cons.mp $$ Hfs with ⟨Hf0, _Hnil⟩
    irevert Hf0; dsimp only; rw [hoff0]; iintro Hf0; iexact Hf0
  · iintro Hin
    icases arc_live_place_pts_extract_place_meta env p dq v innerTy $$ Hin with ⟨Hin, %id0, %off0, #Hmeta_in⟩
    have hmeta_tup : place_meta X86_64 p innerTy id0 off0 ⊢@{IProp GF}
        place_meta X86_64 p (.Tuple [(Size.ZERO, innerTy)] head none) id0 off0 := by
      unfold place_meta
      iintro ⟨%k, %ba, %asz, %aal, %fsz, %fal, %hp, #Hinfo⟩
      have hlay_eq := hp.2.2.2.1; rw [hlay_in] at hlay_eq
      obtain ⟨hfsz, hfal⟩ := LayoutStrategy.Sized.inj (Option.some.inj hlay_eq)
      subst hfsz hfal
      iexists k, ba, asz, aal, sz, al
      isplitr
      · ipureintro
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hlay_tup,
          Ty.layout_eq_ret_of_layout? X86_64 _ (.Sized sz al) hlay_tup, hp.2.2.2.2.2⟩
      iexact Hinfo
    ihave #Hmeta_t := hmeta_tup $$ Hmeta_in
    iapply (live_place_pts_tuple_split env p dq [v] [(Size.ZERO, innerTy)] head hwf_tup haligned_fs).mpr
    iexists id0, off0
    isplitr; · iexact Hmeta_t
    isplitr; · ipureintro; rfl
    isplitl [Hin]
    · iapply BigSepL2.bigSepL2_cons.mpr
      isplitl [Hin]; · rw [hoff0]; iexact Hin
      iapply BigSepL2.bigSepL2_nil.mpr; itrivial
    · rw [hgaps_eq]
      iapply BigSepL.bigSepL_cons.mpr
      isplitr
      · iexists []; isplitr; · (ipureintro; rfl)
        iapply (live_slice_pts_nil _ _ _).mpr; itrivial
      · iapply BigSepL.bigSepL_cons.mpr
        isplitr
        · iexists []; isplitr; · (ipureintro; rfl)
          iapply (live_slice_pts_nil _ _ _).mpr; itrivial
        · iapply BigSepL.bigSepL_nil.mpr; itrivial

/-- Bridge between `arcAtomicUsizeTy` (`Atomic<UnsafeCell<Align8<usize>>>`) and `arcUsizeTy`. -/
theorem live_place_pts_atomicUsize_iff {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : MrPlace) (dq : DFrac) (n : Int)
    (hpc : env.prog = arcMonoProg)
    (haligned : arcAl8.isAligned p.ptr.thin_pointer.addr = true)
    (hmeta_none : p.ptr.metadata = none) :
    live_place_pts X86_64 env p dq (arcAtomicUsizeVal n) arcAtomicUsizeTy ⊣⊢@{IProp GF}
      live_place_pts X86_64 env p dq (.Int n) arcUsizeTy := by
  let ucAlignTy : MiniRust.Ty := match arcAtomicUsizeTy with | .Tuple [(_, t)] _ none => t | _ => arcUsizeTy
  let align8Ty : MiniRust.Ty := match ucAlignTy with | .Tuple [(_, t)] _ none => t | _ => arcUsizeTy
  let hdAt : TupleHeadLayout := match arcAtomicUsizeTy with | .Tuple _ h none => h | _ => { «end» := arcSz8, align := arcAl8, packed_align := none }
  let hdUc : TupleHeadLayout := match ucAlignTy with | .Tuple _ h none => h | _ => { «end» := arcSz8, align := arcAl8, packed_align := none }
  let hdAl : TupleHeadLayout := match align8Ty with | .Tuple _ h none => h | _ => { «end» := arcSz8, align := arcAl8, packed_align := none }
  have h1 := live_place_pts_tuple1_zero_iff (GF := GF) env p dq (.Tuple [.Tuple [.Int n]])
    ucAlignTy arcAtomicUsizeTy hdAt arcSz8 arcAl8 rfl (hpc ▸ arc_atomicUsize_wf)
    rfl arc_atomicUsize_layout haligned hmeta_none (by decide)
  have h2 := live_place_pts_tuple1_zero_iff (GF := GF) env p dq (.Tuple [.Int n])
    align8Ty ucAlignTy hdUc arcSz8 arcAl8 rfl (MiniRust.Poly.checkTyWfFuel_sound X86_64 env.prog ucAlignTy 128 rfl)
    rfl rfl haligned hmeta_none (by decide)
  have h3 := live_place_pts_tuple1_zero_iff (GF := GF) env p dq (.Int n)
    arcUsizeTy align8Ty hdAl arcSz8 arcAl8 rfl (MiniRust.Poly.checkTyWfFuel_sound X86_64 env.prog align8Ty 128 rfl)
    (by decide) rfl haligned hmeta_none (by decide)
  exact h1.trans (h2.trans h3)

end ArcStdlibDeclsAndLayout

/-! ## Section 2: `PromotedCache` Invariant (`arcStaticCacheInv`) & `MyArc` Specifications -/

noncomputable section ArcSpecs

/-- Extract `(lockName, flagName, retBufName, zstTarget)` directly by syntactic role from `PromotedCache` fns. -/
private def arcOuterLockGlob (func : Function) : Option GlobalName :=
  func.blocks.entries.findSome? fun (_, bb) =>
    match bb.terminator with
    | .Intrinsic _ [(.Constant (.GlobalPointer gp) _), _, _] .. => some gp.name
    | _ => none

private def arcOuterFlagGlob (func : Function) : Option GlobalName :=
  func.blocks.entries.findSome? fun (_, bb) =>
    match bb.terminator with
    | .Intrinsic _ [(.Constant (.GlobalPointer gp) _)] .. => some gp.name
    | _ => none

private def arcOuterBufGlob (func : Function) : Option GlobalName :=
  func.blocks.entries.findSome? fun (_, bb) =>
    bb.statements.findSome? fun
      | .Assign _ (.Load (.Deref (.Constant (.GlobalPointer gp) _) _)) => some gp.name
      | _ => none

private def arcInnerZstTargetGlob (func : Function) : Option GlobalName :=
  func.blocks.entries.findSome? fun (_, bb) =>
    bb.statements.findSome? fun
      | .Assign _ (.AddrOf (.Deref (.Constant (.GlobalPointer gp) _) _) _) => some gp.name
      | _ => none

def boxNewLayoutOuterName : FnName := ((fnDirectCallees boxNewInnerMfn)[0]?).get rfl
def boxNewLayoutOuterMfn : Function := (arcMonoProg.functions.get boxNewLayoutOuterName).get rfl
def boxNewLayoutInnerName : FnName := ((fnDirectCallees boxNewLayoutOuterMfn)[0]?).get rfl
def boxNewLayoutInnerMfn : Function := (arcMonoProg.functions.get boxNewLayoutInnerName).get rfl

def boxNewUninitName : FnName := ((fnDirectCallees boxNewInnerMfn)[1]?).get rfl
def boxNewUninitMfn : Function := (arcMonoProg.functions.get boxNewUninitName).get rfl

def zstConstOuterName : FnName := ((fnDirectCallees boxNewUninitMfn)[1]?).get rfl
def zstConstOuterMfn : Function := (arcMonoProg.functions.get zstConstOuterName).get rfl
def zstConstInnerName : FnName := ((fnDirectCallees zstConstOuterMfn)[0]?).get rfl
def zstConstInnerMfn : Function := (arcMonoProg.functions.get zstConstInnerName).get rfl

private def findPromotedOuterByRetTy (retTy : MiniRust.Ty) : Option FnName :=
  match arcMonoProg.functions.entries.find? (fun (_, f) =>
      (arcOuterLockGlob f).isSome && (arcOuterFlagGlob f).isSome &&
      (f.locals.get f.ret == some retTy)) with
  | some (nm, _) => some nm
  | none =>
    match arcMonoProg.functions.entries.find? (fun (_, f) =>
        (arcOuterFlagGlob f).isSome && (f.locals.get f.ret == some retTy)) with
    | some (nm, _) => some nm
    | none => none

section ArcKernelNameExtract
open Lean Meta Elab Command

elab "arc_def_kernel_fn_name " id:ident " := " optTerm:term : command =>
  Command.liftTermElabM do
    let optTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``MiniRust.FnName)
    let optE ← Term.elabTerm optTerm (some optTy)
    Term.synthesizeSyntheticMVarsNoPostponing
    let optE ← instantiateMVars optE
    let env ← getEnv
    let w ← match Lean.Kernel.whnf env {} optE with
      | .ok w => pure w
      | .error err => throwError "arc_def_kernel_fn_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    if !w.isAppOfArity ``Option.some 2 then
      throwError "arc_def_kernel_fn_name: `{optTerm}` did not reduce to `some fnName`"
    let fnW ← match Lean.Kernel.whnf env {} (w.getAppArgs[1]!) with
      | .ok fw => pure fw
      | .error err => throwError "arc_def_kernel_fn_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    let nmW ← match Lean.Kernel.whnf env {} fnW.appArg! with
      | .ok nw => pure nw
      | .error err => throwError "arc_def_kernel_fn_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    let natW ← match Lean.Kernel.whnf env {} (mkApp (mkConst ``UInt32.toNat) nmW.appArg!) with
      | .ok nw => pure nw
      | .error err => throwError "arc_def_kernel_fn_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    let .lit (.natVal n) := natW
      | throwError "arc_def_kernel_fn_name: expected Nat literal, got {natW}"
    let valExpr := mkApp (mkConst ``MiniRust.FnName.mk)
      (mkApp (mkConst ``MiniRust.Poly.mkName) (mkNatLit n))
    let fullName := (← getCurrNamespace) ++ id.getId
    addDecl (.defnDecl
      { name := fullName, levelParams := [], type := mkConst ``MiniRust.FnName,
        value := valExpr, hints := .abbrev, safety := .safe })
    modifyEnv (Lean.addNoncomputable · fullName)

elab "arc_def_kernel_glob_name " id:ident " := " optTerm:term : command =>
  Command.liftTermElabM do
    let optTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``MiniRust.GlobalName)
    let optE ← Term.elabTerm optTerm (some optTy)
    Term.synthesizeSyntheticMVarsNoPostponing
    let optE ← instantiateMVars optE
    let env ← getEnv
    let w ← match Lean.Kernel.whnf env {} optE with
      | .ok w => pure w
      | .error err => throwError "arc_def_kernel_glob_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    if !w.isAppOfArity ``Option.some 2 then
      throwError "arc_def_kernel_glob_name: `{optTerm}` did not reduce to `some globName`"
    let glW ← match Lean.Kernel.whnf env {} (w.getAppArgs[1]!) with
      | .ok gw => pure gw
      | .error err => throwError "arc_def_kernel_glob_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    let nmW ← match Lean.Kernel.whnf env {} glW.appArg! with
      | .ok nw => pure nw
      | .error err => throwError "arc_def_kernel_glob_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    let natW ← match Lean.Kernel.whnf env {} (mkApp (mkConst ``UInt32.toNat) nmW.appArg!) with
      | .ok nw => pure nw
      | .error err => throwError "arc_def_kernel_glob_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    let .lit (.natVal n) := natW
      | throwError "arc_def_kernel_glob_name: expected Nat literal, got {natW}"
    let valExpr := mkApp (mkConst ``MiniRust.GlobalName.mk)
      (mkApp (mkConst ``MiniRust.Poly.mkName) (mkNatLit n))
    let fullName := (← getCurrNamespace) ++ id.getId
    addDecl (.defnDecl
      { name := fullName, levelParams := [], type := mkConst ``MiniRust.GlobalName,
        value := valExpr, hints := .abbrev, safety := .safe })
    modifyEnv (Lean.addNoncomputable · fullName)

end ArcKernelNameExtract

arc_def_kernel_fn_name isizeMaxCacheName := findPromotedOuterByRetTy stdI64Ty
def isizeMaxCacheMfn : Function := (arcMonoProg.functions.get isizeMaxCacheName).getD mainMfn
arc_def_kernel_fn_name usizeMaxCacheName := findPromotedOuterByRetTy u64Ty
def usizeMaxCacheMfn : Function := (arcMonoProg.functions.get usizeMaxCacheName).getD mainMfn

def arcLockGlobName : GlobalName := (arcOuterLockGlob boxNewLayoutOuterMfn).get rfl
def arcLayoutFlagGlobName : GlobalName := (arcOuterFlagGlob boxNewLayoutOuterMfn).get rfl
def arcLayoutBufGlobName : GlobalName := (arcOuterBufGlob boxNewLayoutOuterMfn).get rfl

def arcZstFlagGlobName : GlobalName := (arcOuterFlagGlob zstConstOuterMfn).get rfl
def arcZstBufGlobName : GlobalName := (arcOuterBufGlob zstConstOuterMfn).get rfl
def arcZstTargetGlobName : GlobalName := (arcInnerZstTargetGlob zstConstInnerMfn).get rfl

arc_def_kernel_glob_name arcIsizeMaxFlagGlobName := arcOuterFlagGlob isizeMaxCacheMfn
arc_def_kernel_glob_name arcIsizeMaxBufGlobName := arcOuterBufGlob isizeMaxCacheMfn
arc_def_kernel_glob_name arcUsizeMaxFlagGlobName := arcOuterFlagGlob usizeMaxCacheMfn
arc_def_kernel_glob_name arcUsizeMaxBufGlobName := arcOuterBufGlob usizeMaxCacheMfn

/-- Persistent promoted-cache entry for `SizedTypeProperties::LAYOUT::<ArcInner<u64>>` (`size = 16, align = 8`). -/
def arcLayoutCacheEntry {GF : BundledGFunctors} [BasicMemGS X86_64 GF] (alId : AllocId) : PromotedCacheEntry GF where
  flagName := arcLayoutFlagGlobName
  retBufName := arcLayoutBufGlobName
  retTy := stdLayoutTy
  InitRes := alloc_alive (T := X86_64) alId .Global ⟨16⟩ (.own 1)
  P := fun rv => iprop(⌜rv = stdLayoutVal 16 8⌝)
  hP_pers := fun _ => inferInstance

/-- Persistent promoted-cache entry for `box_new_uninit::PromotedConst` (`&Global` ZST constant). -/
def arcZstCacheEntry {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (alId : AllocId) : PromotedCacheEntry GF where
  flagName := arcZstFlagGlobName
  retBufName := arcZstBufGlobName
  retTy := stdGlobalRefTy
  InitRes := iprop(alloc_alive (T := X86_64) alId .Global ⟨8⟩ (.own 1) ∗
    promotedZstConstInitRes env arcZstTargetGlobName)
  P := promotedZstConstPred env arcZstTargetGlobName
  hP_pers := fun _ => inferInstance

/-- Persistent promoted-cache entry for `isize::MAX` (`9223372036854775807 : isize`). -/
def arcIsizeMaxCacheEntry {GF : BundledGFunctors} [BasicMemGS X86_64 GF] (alId : AllocId) : PromotedCacheEntry GF where
  flagName := arcIsizeMaxFlagGlobName
  retBufName := arcIsizeMaxBufGlobName
  retTy := stdI64Ty
  InitRes := alloc_alive (T := X86_64) alId .Global ⟨8⟩ (.own 1)
  P := fun rv => iprop(⌜rv = .Int 9223372036854775807⌝)
  hP_pers := fun _ => inferInstance

/-- Persistent promoted-cache entry for `usize::MAX` (`18446744073709551615 : usize`). -/
def arcUsizeMaxCacheEntry {GF : BundledGFunctors} [BasicMemGS X86_64 GF] (alId : AllocId) : PromotedCacheEntry GF where
  flagName := arcUsizeMaxFlagGlobName
  retBufName := arcUsizeMaxBufGlobName
  retTy := u64Ty
  InitRes := alloc_alive (T := X86_64) alId .Global ⟨8⟩ (.own 1)
  P := fun rv => iprop(⌜rv = .Int 18446744073709551615⌝)
  hP_pers := fun _ => inferInstance

/-- Combined persistent `staticInitLockInv` for `arcMonoProg`'s static promoted-constant caches. -/
def arcStaticCacheInv {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) : IProp GF :=
  iprop(∃ (idLay idZst idIsize idUsize : AllocId),
    staticInitLockInv X86_64 arcCacheN env arcLockGlobName
      [arcLayoutCacheEntry idLay, arcZstCacheEntry env idZst,
       arcIsizeMaxCacheEntry idIsize, arcUsizeMaxCacheEntry idUsize])

instance instPersistentArcStaticCacheInv {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    Persistent (PROP := IProp GF) (arcStaticCacheInv env) := by
  unfold arcStaticCacheInv; infer_instance

private def arcSimpleGlobEq (a b : GlobalName × Global) : Bool :=
  a.1 == b.1 && a.2.bytes == b.2.bytes && a.2.relocations.isEmpty && b.2.relocations.isEmpty && a.2.align == b.2.align

private theorem arcSimpleGlobEq_eq {a b : GlobalName × Global} (h : arcSimpleGlobEq a b = true) : a = b := by
  rcases a with ⟨an, ab, ar, aa⟩; rcases b with ⟨bn, bb, br, ba⟩
  simp only [arcSimpleGlobEq, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl

private theorem arc_listSep_extract_glob {GF : BundledGFunctors}
    (Φ : GlobalName × Global → IProp GF) :
    ∀ (l : List (GlobalName × Global)) (x : GlobalName × Global),
      (l.any (arcSimpleGlobEq · x)) = true →
      listSep Φ l ⊢@{IProp GF} Φ x ∗ listSep Φ (l.filter (!arcSimpleGlobEq · x))
  | [], _, h => by cases h
  | y :: ys, x, h => by
    dsimp only [listSep, List.filter]
    cases hyx : arcSimpleGlobEq y x
    · have hys : (ys.any (arcSimpleGlobEq · x)) = true := by
        simpa [List.any_cons, hyx] using h
      simp only [Bool.not_false]
      iintro ⟨Hy, Hys⟩
      icases arc_listSep_extract_glob Φ ys x hys $$ Hys with ⟨Hx, Hrest⟩
      dsimp only [listSep]; iframe Hx Hy Hrest
    · rw [arcSimpleGlobEq_eq hyx]
      simp only [Bool.not_true]
      iintro ⟨Hx, Hys⟩
      isplitl [Hx]; · iexact Hx
      clear h hyx
      istop
      induction ys with
      | nil => dsimp only [List.filter, listSep]; exact .rfl
      | cons z zs ih =>
        dsimp only [List.filter, listSep]
        cases arcSimpleGlobEq z x
        · simp only [Bool.not_false, listSep]
          iintro ⟨Hz, Hzs⟩
          isplitl [Hz]
          · iexact Hz
          · iapply ih; iexact Hzs
        · simp only [Bool.not_true]
          iintro ⟨_, Hzs⟩
          iapply ih; iexact Hzs

private def arcCacheGlobsCheck : Bool :=
  let gLock : GlobalName × Global :=
    (arcLockGlobName, { bytes := [some 0], relocations := [], align := Align.ONE })
  let gLayFlag : GlobalName × Global :=
    (arcLayoutFlagGlobName, { bytes := [some 0], relocations := [], align := Align.ONE })
  let gLayBuf : GlobalName × Global :=
    (arcLayoutBufGlobName, { bytes := List.replicate (⟨16⟩ : Size).bytes.toNat none, relocations := [], align := ⟨3⟩ })
  let gZstFlag : GlobalName × Global :=
    (arcZstFlagGlobName, { bytes := [some 0], relocations := [], align := Align.ONE })
  let gZstBuf : GlobalName × Global :=
    (arcZstBufGlobName, { bytes := List.replicate (⟨8⟩ : Size).bytes.toNat none, relocations := [], align := ⟨3⟩ })
  let gZstTgt : GlobalName × Global :=
    (arcZstTargetGlobName, { bytes := List.replicate Size.ZERO.bytes.toNat none, relocations := [], align := Align.ONE })
  let gIsizeFlag : GlobalName × Global :=
    (arcIsizeMaxFlagGlobName, { bytes := [some 0], relocations := [], align := Align.ONE })
  let gIsizeBuf : GlobalName × Global :=
    (arcIsizeMaxBufGlobName, { bytes := List.replicate (⟨8⟩ : Size).bytes.toNat none, relocations := [], align := ⟨3⟩ })
  let gUsizeFlag : GlobalName × Global :=
    (arcUsizeMaxFlagGlobName, { bytes := [some 0], relocations := [], align := Align.ONE })
  let gUsizeBuf : GlobalName × Global :=
    (arcUsizeMaxBufGlobName, { bytes := List.replicate (⟨8⟩ : Size).bytes.toNat none, relocations := [], align := ⟨3⟩ })
  let l0 := arcMonoProg.globals.entries
  let l1 := l0.filter (!arcSimpleGlobEq · gLock)
  let l2 := l1.filter (!arcSimpleGlobEq · gLayFlag)
  let l3 := l2.filter (!arcSimpleGlobEq · gLayBuf)
  let l4 := l3.filter (!arcSimpleGlobEq · gZstFlag)
  let l5 := l4.filter (!arcSimpleGlobEq · gZstBuf)
  let l6 := l5.filter (!arcSimpleGlobEq · gZstTgt)
  let l7 := l6.filter (!arcSimpleGlobEq · gIsizeFlag)
  let l8 := l7.filter (!arcSimpleGlobEq · gIsizeBuf)
  let l9 := l8.filter (!arcSimpleGlobEq · gUsizeFlag)
  l0.any (arcSimpleGlobEq · gLock) &&
  l1.any (arcSimpleGlobEq · gLayFlag) &&
  l2.any (arcSimpleGlobEq · gLayBuf) &&
  l3.any (arcSimpleGlobEq · gZstFlag) &&
  l4.any (arcSimpleGlobEq · gZstBuf) &&
  l5.any (arcSimpleGlobEq · gZstTgt) &&
  l6.any (arcSimpleGlobEq · gIsizeFlag) &&
  l7.any (arcSimpleGlobEq · gIsizeBuf) &&
  l8.any (arcSimpleGlobEq · gUsizeFlag) &&
  l9.any (arcSimpleGlobEq · gUsizeBuf)

private theorem arcCacheGlobsCheck_true : arcCacheGlobsCheck = true := by
  arc_kernel_rfl

/-- Allocate `arcStaticCacheInv env` from `arcMonoProg`'s global initializations in `prog_init_resources`. -/
theorem arcStaticCacheInv_alloc {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    listSep (global_init_res X86_64 env) arcMonoProg.globals.entries ⊢@{IProp GF}
      |={⊤}=> arcStaticCacheInv env := by
  let gLock : GlobalName × Global :=
    (arcLockGlobName, { bytes := [some 0], relocations := [], align := Align.ONE })
  let gLayFlag : GlobalName × Global :=
    (arcLayoutFlagGlobName, { bytes := [some 0], relocations := [], align := Align.ONE })
  let gLayBuf : GlobalName × Global :=
    (arcLayoutBufGlobName, { bytes := List.replicate (⟨16⟩ : Size).bytes.toNat none, relocations := [], align := ⟨3⟩ })
  let gZstFlag : GlobalName × Global :=
    (arcZstFlagGlobName, { bytes := [some 0], relocations := [], align := Align.ONE })
  let gZstBuf : GlobalName × Global :=
    (arcZstBufGlobName, { bytes := List.replicate (⟨8⟩ : Size).bytes.toNat none, relocations := [], align := ⟨3⟩ })
  let gZstTgt : GlobalName × Global :=
    (arcZstTargetGlobName, { bytes := List.replicate Size.ZERO.bytes.toNat none, relocations := [], align := Align.ONE })
  let gIsizeFlag : GlobalName × Global :=
    (arcIsizeMaxFlagGlobName, { bytes := [some 0], relocations := [], align := Align.ONE })
  let gIsizeBuf : GlobalName × Global :=
    (arcIsizeMaxBufGlobName, { bytes := List.replicate (⟨8⟩ : Size).bytes.toNat none, relocations := [], align := ⟨3⟩ })
  let gUsizeFlag : GlobalName × Global :=
    (arcUsizeMaxFlagGlobName, { bytes := [some 0], relocations := [], align := Align.ONE })
  let gUsizeBuf : GlobalName × Global :=
    (arcUsizeMaxBufGlobName, { bytes := List.replicate (⟨8⟩ : Size).bytes.toNat none, relocations := [], align := ⟨3⟩ })
  let l0 := arcMonoProg.globals.entries
  let l1 := l0.filter (!arcSimpleGlobEq · gLock)
  let l2 := l1.filter (!arcSimpleGlobEq · gLayFlag)
  let l3 := l2.filter (!arcSimpleGlobEq · gLayBuf)
  let l4 := l3.filter (!arcSimpleGlobEq · gZstFlag)
  let l5 := l4.filter (!arcSimpleGlobEq · gZstBuf)
  let l6 := l5.filter (!arcSimpleGlobEq · gZstTgt)
  let l7 := l6.filter (!arcSimpleGlobEq · gIsizeFlag)
  let l8 := l7.filter (!arcSimpleGlobEq · gIsizeBuf)
  let l9 := l8.filter (!arcSimpleGlobEq · gUsizeFlag)
  have hchk :
      (l0.any (arcSimpleGlobEq · gLock) &&
       l1.any (arcSimpleGlobEq · gLayFlag) &&
       l2.any (arcSimpleGlobEq · gLayBuf) &&
       l3.any (arcSimpleGlobEq · gZstFlag) &&
       l4.any (arcSimpleGlobEq · gZstBuf) &&
       l5.any (arcSimpleGlobEq · gZstTgt) &&
       l6.any (arcSimpleGlobEq · gIsizeFlag) &&
       l7.any (arcSimpleGlobEq · gIsizeBuf) &&
       l8.any (arcSimpleGlobEq · gUsizeFlag) &&
       l9.any (arcSimpleGlobEq · gUsizeBuf)) = true := arcCacheGlobsCheck_true
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  iintro Hglobs
  icases arc_listSep_extract_glob (global_init_res X86_64 env) l0 gLock h0 $$ Hglobs with ⟨Hlock, Hl1⟩
  icases arc_listSep_extract_glob (global_init_res X86_64 env) l1 gLayFlag h1 $$ Hl1 with ⟨HflagL, Hl2⟩
  icases arc_listSep_extract_glob (global_init_res X86_64 env) l2 gLayBuf h2 $$ Hl2 with ⟨HbufL, Hl3⟩
  icases arc_listSep_extract_glob (global_init_res X86_64 env) l3 gZstFlag h3 $$ Hl3 with ⟨HflagZ, Hl4⟩
  icases arc_listSep_extract_glob (global_init_res X86_64 env) l4 gZstBuf h4 $$ Hl4 with ⟨HbufZ, Hl5⟩
  icases arc_listSep_extract_glob (global_init_res X86_64 env) l5 gZstTgt h5 $$ Hl5 with ⟨HbufZT, Hl6⟩
  icases arc_listSep_extract_glob (global_init_res X86_64 env) l6 gIsizeFlag h6 $$ Hl6 with ⟨HflagI, Hl7⟩
  icases arc_listSep_extract_glob (global_init_res X86_64 env) l7 gIsizeBuf h7 $$ Hl7 with ⟨HbufI, Hl8⟩
  icases arc_listSep_extract_glob (global_init_res X86_64 env) l8 gUsizeFlag h8 $$ Hl8 with ⟨HflagU, Hl9⟩
  icases arc_listSep_extract_glob (global_init_res X86_64 env) l9 gUsizeBuf h9 $$ Hl9 with ⟨HbufU, _Hrest⟩
  icases (global_init_res_uninit_place_pts X86_64 env arcLayoutBufGlobName stdLayoutTy ⟨16⟩ ⟨3⟩ rfl) $$ HbufL with
    ⟨%layBufPtr, %idLay, %⟨hgetLB, _, _, _, _, hinbLB⟩, #_, HaliveL, HptsL⟩
  icases (global_init_res_uninit_place_pts X86_64 env arcZstBufGlobName stdGlobalRefTy ⟨8⟩ ⟨3⟩ rfl) $$ HbufZ with
    ⟨%zstBufPtr, %idZst, %⟨hgetZB, _, _, _, _, hinbZB⟩, #_, HaliveZ, HptsZ⟩
  icases (global_init_res_uninit_place_pts X86_64 env arcZstTargetGlobName MiniRust.unitTy Size.ZERO Align.ONE arc_unit_layout) $$ HbufZT with
    ⟨%zstTgtPtr, %idZT, %⟨hgetZT, hprovZT, hposZT, _, _, hinbZT0⟩, #_, _, HptsZT⟩
  icases (global_init_res_uninit_place_pts X86_64 env arcIsizeMaxBufGlobName stdI64Ty ⟨8⟩ ⟨3⟩ (by decide)) $$ HbufI with
    ⟨%isizeBufPtr, %idIsize, %⟨hgetIB, _, _, _, _, hinbIB⟩, #_, HaliveI, HptsI⟩
  icases (global_init_res_uninit_place_pts X86_64 env arcUsizeMaxBufGlobName u64Ty ⟨8⟩ ⟨3⟩ (by decide)) $$ HbufU with
    ⟨%usizeBufPtr, %idUsize, %⟨hgetUB, _, _, _, _, hinbUB⟩, #_, HaliveU, HptsU⟩
  have hinbZT : SpecInt.inBounds zstTgtPtr.addr .Unsigned (Target.ptrSize X86_64) = true := by
    simpa [Size.ZERO, Size.bytes] using hinbZT0
  have hnzZT : zstTgtPtr.addr ≠ 0 := Int.ne_of_gt hposZT
  have hinbPlaceZT : ⊢@{IProp GF} live_place_inbounds X86_64 (cachePlace zstTgtPtr) Size.ZERO := by
    unfold live_place_inbounds; dsimp only [Size.ZERO, Size.bytesNat]; simp only [↓reduceIte]; itrivial
  ihave #HinbZT := hinbPlaceZT
  ihave HptsZT_live := (live_place_pts_uninit_zst env (cachePlace zstTgtPtr) (.own 1)
      MiniRust.unitTy Size.ZERO Align.ONE arc_unit_layout rfl).mpr $$ HptsZT
  let eL := arcLayoutCacheEntry (GF := GF) idLay
  let eZ := arcZstCacheEntry (GF := GF) env idZst
  let eI := arcIsizeMaxCacheEntry (GF := GF) idIsize
  let eU := arcUsizeMaxCacheEntry (GF := GF) idUsize
  imod (staticInitLockInv_alloc_unpacked arcCacheN ⊤ env arcLockGlobName [eL, eZ, eI, eU]) $$
    [Hlock HflagL HptsL HaliveL HflagZ HptsZ HaliveZ HptsZT_live HflagI HptsI HaliveI HflagU HptsU HaliveU] with ⟨#Hinv, _, _⟩
  · isplitl [Hlock]; · iexact Hlock
    iapply (BigSepL.bigSepL_cons (Φ := fun _ e => cacheEntryUnpackedInitBundle X86_64 env e)).2
    isplitl [HflagL HptsL HaliveL]
    · unfold cacheEntryUnpackedInitBundle
      dsimp only [eL, arcLayoutCacheEntry]
      isplitl [HflagL]; · iexact HflagL
      isplitl [HptsL]
      · iexists layBufPtr
        isplitr
        · ipureintro; exact ⟨hgetLB, hinbLB⟩
        · iexact HptsL
      · iexact HaliveL
    · iapply (BigSepL.bigSepL_cons (Φ := fun _ e => cacheEntryUnpackedInitBundle X86_64 env e)).2
      isplitl [HflagZ HptsZ HaliveZ HptsZT_live]
      · unfold cacheEntryUnpackedInitBundle
        dsimp only [eZ, arcZstCacheEntry]
        isplitl [HflagZ]; · iexact HflagZ
        isplitl [HptsZ]
        · iexists zstBufPtr
          isplitr
          · ipureintro; exact ⟨hgetZB, hinbZB⟩
          · iexact HptsZ
        · isplitl [HaliveZ]; · iexact HaliveZ
          unfold promotedZstConstInitRes
          iexists idZT, zstTgtPtr
          isplitr
          · ipureintro; exact ⟨hgetZT, hprovZT, hinbZT, hnzZT⟩
          · iframe HptsZT_live HinbZT
      · iapply (BigSepL.bigSepL_cons (Φ := fun _ e => cacheEntryUnpackedInitBundle X86_64 env e)).2
        isplitl [HflagI HptsI HaliveI]
        · unfold cacheEntryUnpackedInitBundle
          dsimp only [eI, arcIsizeMaxCacheEntry]
          isplitl [HflagI]; · iexact HflagI
          isplitl [HptsI]
          · iexists isizeBufPtr
            isplitr
            · ipureintro; exact ⟨hgetIB, hinbIB⟩
            · iexact HptsI
          · iexact HaliveI
        · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => cacheEntryUnpackedInitBundle X86_64 env e)).2
          unfold cacheEntryUnpackedInitBundle
          dsimp only [eU, arcUsizeMaxCacheEntry]
          isplitl [HflagU]; · iexact HflagU
          isplitl [HptsU]
          · iexists usizeBufPtr
            isplitr
            · ipureintro; exact ⟨hgetUB, hinbUB⟩
            · iexact HptsU
          · iexact HaliveU
  imodintro
  unfold arcStaticCacheInv
  iexists idLay, idZst, idIsize, idUsize
  iexact Hinv

section MyArcFnSpecs

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] [ArcLibGS GF]

/-- Specification for `MyArc<u64>::new(data: u64) -> MyArc<u64>` (`FD[8]`), allocating a heap
    `ArcInner<u64>` with atomic refcount `1`, sharing `arcInv`, and returning initial
    `arcHandle` (`q = 1`) + `arcCredit γ 1` (`cap = 2`). -/
noncomputable def myArcNewU64Spec (pc : ProgCtx X86_64) (data : UInt64) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Int (Int.ofNat data.toNat), arcU64Ty)]⌝ ∗
    arcStaticCacheInv pc.env)
  Post := fun _ rv => iprop(
    ∃ (aid : AllocId) (ptr : MrThinPtr) (γ : GName),
      ⌜rv = .Tuple [.Ptr (ptr.widen none)] ∧
        0 < ptr.addr ∧ arcAl8.isAligned ptr.addr = true ∧
        SpecInt.inBounds (ptr.addr + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
        SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
        ptr.provenance = some (aid, ())⌝ ∗
      arcHandle arcArcN pc.env ptr arcInnerU64Layout aid 2 γ 1
        (.Int (Int.ofNat data.toNat)) (fun _ => iprop(emp)) ∗
      arcCredit γ 1)

/-- Specification for `MyArc<u64>::clone_arc(&self) -> MyArc<u64>` (`FD[9]`), atomically incrementing
    `count` via `fetch_add(1, Ordering::Relaxed)` and splitting `arcHandle` `q → q.half + q.half`. -/
noncomputable def myArcCloneU64Spec (pc : ProgCtx X86_64) (dq : DFrac) (pl : MrPlace)
    (aid : AllocId) (ptr : MrThinPtr) (cap : Nat) (γ : GName) (q : Qp) (data : UInt64) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr pl.ptr, arcRefShrMyArcU64Ty)] ∧
      pl.aligned = true ∧ pl.ptr.metadata = none ∧
      0 < ptr.addr ∧ arcAl8.isAligned ptr.addr = true ∧
      SpecInt.inBounds (ptr.addr + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
      SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      ptr.provenance = some (aid, ())⌝ ∗
    live_place_pts X86_64 pc.env pl dq (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty ∗
    live_place_inbounds X86_64 pl arcSz8 ∗
    arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q
      (.Int (Int.ofNat data.toNat)) (fun _ => iprop(emp)) ∗
    arcCredit γ 1)
  Post := fun _ rv => iprop(
    ⌜rv = .Tuple [.Ptr (ptr.widen none)]⌝ ∗
    live_place_pts X86_64 pc.env pl dq (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty ∗
    live_place_inbounds X86_64 pl arcSz8 ∗
    arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q.half
      (.Int (Int.ofNat data.toNat)) (fun _ => iprop(emp)) ∗
    arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q.half
      (.Int (Int.ofNat data.toNat)) (fun _ => iprop(emp)))

/-- Specification for `MyArc<u64>::get_ref(&self) -> &u64` (`FD[10]`), returning `&(*self.ptr).data`
    lock-free via fractional `live_place_pts` inside `arcHandle`. -/
noncomputable def myArcGetRefU64Spec (pc : ProgCtx X86_64) (dq : DFrac) (pl : MrPlace)
    (aid : AllocId) (ptr : MrThinPtr) (cap : Nat) (γ : GName) (q : Qp) (data : UInt64) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr pl.ptr, arcRefShrMyArcU64Ty)] ∧
      pl.aligned = true ∧ pl.ptr.metadata = none ∧
      0 < ptr.addr ∧ arcAl8.isAligned ptr.addr = true ∧
      SpecInt.inBounds (ptr.addr + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
      SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      ptr.provenance = some (aid, ())⌝ ∗
    live_place_pts X86_64 pc.env pl dq (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty ∗
    live_place_inbounds X86_64 pl arcSz8 ∗
    arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q
      (.Int (Int.ofNat data.toNat)) (fun _ => iprop(emp)))
  Post := fun _ rv => iprop(
    ⌜rv = .Ptr ((arcInnerU64Layout.dataPlace ptr).ptr)⌝ ∗
    live_place_pts X86_64 pc.env pl dq (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty ∗
    live_place_inbounds X86_64 pl arcSz8 ∗
    arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q
      (.Int (Int.ofNat data.toNat)) (fun _ => iprop(emp)))

/-- Specification for `MyArc<u64>::drop_arc(self)` (`FD[11]`), atomically decrementing `count` via
    `fetch_sub(1, Ordering::Release)` and, when `prev == 1`, executing `fence(Ordering::Acquire)` +
    `Box::from_raw(self.ptr)` + `Box<ArcInner<u64>>::DropGlue`. -/
noncomputable def myArcDropU64Spec (pc : ProgCtx X86_64)
    (aid : AllocId) (ptr : MrThinPtr) (cap : Nat) (γ : GName) (q : Qp) (data : UInt64) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Tuple [.Ptr (ptr.widen none)], arcMyArcU64Ty)] ∧
      0 < ptr.addr ∧ arcAl8.isAligned ptr.addr = true ∧
      SpecInt.inBounds (ptr.addr + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
      SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      ptr.provenance = some (aid, ())⌝ ∗
    arcStaticCacheInv pc.env ∗
    arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q
      (.Int (Int.ofNat data.toNat)) (fun _ => iprop(emp)))
  Post := fun _ rv => iprop(⌜rv = unitValue⌝)

/-- Specification for `arc_client() -> u64` (`FD[1]`), proving `arc_client() == 84`. -/
noncomputable def arcClientSpec (pc : ProgCtx X86_64) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = []⌝ ∗ arcStaticCacheInv pc.env)
  Post := fun _ rv => iprop(⌜rv = .Int 84⌝)

end MyArcFnSpecs

end ArcSpecs

/-! ## Section 3: `ArcInner` Tuple Bridge, `arcHandle_extract_data_inbounds`, & `MyArc::get_ref` Proof -/

noncomputable section ArcInnerBridgeAndGetRef

def arcMyArcU64Pointee : PointeeInfo :=
  match arcRefShrMyArcU64Ty with
  | .Ptr (.Ref _ pi) => pi
  | _ => { layout := .Sized arcSz8 arcAl8, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }

theorem arcRefShrMyArcU64_eq :
    arcRefShrMyArcU64Ty = .Ptr (.Ref .Immutable arcMyArcU64Pointee) := rfl

theorem arcMyArcU64Pointee_layout :
    arcMyArcU64Pointee.layout = .Sized arcSz8 arcAl8 := rfl

theorem arcMyArcU64Pointee_inhabited :
    arcMyArcU64Pointee.inhabited = true := rfl

theorem arcInnerCountIdx_eq : arcInnerCountIdx = 0 := rfl
theorem arcInnerDataIdx_eq : arcInnerDataIdx = 1 := rfl
theorem arcInnerDataFit : arcInnerDataOff.raw + arcSz8.raw ≤ arcInnerU64Layout.innerSize.raw := by decide
theorem arcInnerCountFit : arcInnerCountOff.raw + arcSz8.raw ≤ arcInnerU64Layout.innerSize.raw := by decide

/-- Bridge whole-tuple `live_place_pts` between `arcInnerU64Ty` (`[AtomicUsize, u64]`) and
    `arcInnerU64Layout.innerTy` (`[usize, u64]`). -/
theorem live_place_pts_arcInner_iff {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (ptr : MrThinPtr) (dq : DFrac) (cnt : Int) (dataVal : MrValue)
    (haligned : arcAl8.isAligned ptr.addr = true) :
    live_place_pts X86_64 env (arcInnerU64Layout.innerPlace ptr) dq
      (.Tuple [arcAtomicUsizeVal cnt, dataVal]) arcInnerU64Ty ⊣⊢@{IProp GF}
    live_place_pts X86_64 env (arcInnerU64Layout.innerPlace ptr) dq
      (.Tuple [.Int cnt, dataVal]) arcInnerU64Layout.innerTy := by
  have hraw_eq : arcInnerU64Ty =
      .Tuple [(arcInnerCountOff, arcAtomicUsizeTy), (arcInnerDataOff, arcU64Ty)] arcInnerHeadLay none := rfl
  have hlay_eq : arcInnerU64Layout.innerTy =
      .Tuple [(arcInnerCountOff, arcUsizeTy), (arcInnerDataOff, arcU64Ty)] arcInnerHeadLay none := rfl
  have hcnt_al : arcAl8.isAligned (ptr.addr + arcInnerCountOff.bytes) = true := by
    have hoff_div : arcInnerCountOff.bytes = 0 ∨ arcInnerCountOff.bytes = 8 := by
      have h : arcInnerCountOff.raw = 0 ∨ arcInnerCountOff.raw = 8 := by decide
      rcases h with h0 | h8
      · left; simp [Size.bytes, h0]
      · right; simp [Size.bytes, h8]
    rcases hoff_div with h0 | h8
    · simpa [h0] using haligned
    · rw [h8]; exact std_align_isAligned_add arcAl8 arcAl8 ptr.addr 8 haligned (by decide) (by decide)
  have hdata_al : arcAl8.isAligned (ptr.addr + arcInnerDataOff.bytes) = true := by
    have hoff_div : arcInnerDataOff.bytes = 0 ∨ arcInnerDataOff.bytes = 8 := by
      have h : arcInnerDataOff.raw = 0 ∨ arcInnerDataOff.raw = 8 := by decide
      rcases h with h0 | h8
      · left; simp [Size.bytes, h0]
      · right; simp [Size.bytes, h8]
    rcases hoff_div with h0 | h8
    · simpa [h0] using haligned
    · rw [h8]; exact std_align_isAligned_add arcAl8 arcAl8 ptr.addr 8 haligned (by decide) (by decide)
  have hal_raw : ∀ f ∈ ([(arcInnerCountOff, arcAtomicUsizeTy), (arcInnerDataOff, arcU64Ty)] : List (Offset × MiniRust.Ty)),
      ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) →
        fal.isAligned ((arcInnerU64Layout.innerPlace ptr).ptr.thin_pointer.addr + f.1.bytes) = true := by
    intro f hf fsz fal hfl
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
    rcases hf with rfl | rfl
    · rw [arc_atomicUsize_layout] at hfl; cases hfl; exact hcnt_al
    · rw [arc_u64_layout] at hfl; cases hfl; exact hdata_al
  have hal_lay : ∀ f ∈ ([(arcInnerCountOff, arcUsizeTy), (arcInnerDataOff, arcU64Ty)] : List (Offset × MiniRust.Ty)),
      ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) →
        fal.isAligned ((arcInnerU64Layout.innerPlace ptr).ptr.thin_pointer.addr + f.1.bytes) = true := by
    intro f hf fsz fal hfl
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
    rcases hf with rfl | rfl
    · have hu : arcUsizeTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := by decide
      rw [hu] at hfl; cases hfl; exact hcnt_al
    · rw [arc_u64_layout] at hfl; cases hfl; exact hdata_al
  have hpad_eq : tuplePaddingGaps X86_64 arcInnerHeadLay [(arcInnerCountOff, arcAtomicUsizeTy), (arcInnerDataOff, arcU64Ty)] =
      tuplePaddingGaps X86_64 arcInnerHeadLay [(arcInnerCountOff, arcUsizeTy), (arcInnerDataOff, arcU64Ty)] := rfl
  have hmeta_iff : ∀ id0 off0,
      place_meta X86_64 (arcInnerU64Layout.innerPlace ptr)
        (.Tuple [(arcInnerCountOff, arcAtomicUsizeTy), (arcInnerDataOff, arcU64Ty)] arcInnerHeadLay none) id0 off0 ⊣⊢@{IProp GF}
      place_meta X86_64 (arcInnerU64Layout.innerPlace ptr)
        (.Tuple [(arcInnerCountOff, arcUsizeTy), (arcInnerDataOff, arcU64Ty)] arcInnerHeadLay none) id0 off0 := by
    intro id0 off0
    have hl1 : (Ty.Tuple [(arcInnerCountOff, arcAtomicUsizeTy), (arcInnerDataOff, arcU64Ty)] arcInnerHeadLay none).layout? X86_64 =
        some (.Sized arcSz16 arcAl8) := by rw [← hraw_eq]; exact arc_innerU64_layout
    have hl2 : (Ty.Tuple [(arcInnerCountOff, arcUsizeTy), (arcInnerDataOff, arcU64Ty)] arcInnerHeadLay none).layout? X86_64 =
        some (.Sized arcSz16 arcAl8) := by rw [← hlay_eq]; rfl
    unfold place_meta
    isplit
    · iintro ⟨%k, %ba, %asz, %aal, %fsz, %fal, %hp, #Hi⟩
      have hlay1 := hp.2.2.2.1; rw [hl1] at hlay1
      rcases LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm) with ⟨rfl, rfl⟩
      iexists k, ba, asz, aal, arcSz16, arcAl8
      isplitr
      · ipureintro
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hl2,
          Ty.layout_eq_ret_of_layout? X86_64 _ (.Sized arcSz16 arcAl8) hl2, hp.2.2.2.2.2⟩
      iexact Hi
    · iintro ⟨%k, %ba, %asz, %aal, %fsz, %fal, %hp, #Hi⟩
      have hlay2 := hp.2.2.2.1; rw [hl2] at hlay2
      rcases LayoutStrategy.Sized.inj (Option.some.inj hlay2.symm) with ⟨rfl, rfl⟩
      iexists k, ba, asz, aal, arcSz16, arcAl8
      isplitr
      · ipureintro
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hl1,
          Ty.layout_eq_ret_of_layout? X86_64 _ (.Sized arcSz16 arcAl8) hl1, hp.2.2.2.2.2⟩
      iexact Hi
  have hcnt_iff := live_place_pts_atomicUsize_iff (GF := GF) env
    (placeOffset (arcInnerU64Layout.innerPlace ptr) arcInnerCountOff) dq cnt hpc hcnt_al rfl
  have hwf_raw : (Ty.Tuple [(arcInnerCountOff, arcAtomicUsizeTy), (arcInnerDataOff, arcU64Ty)] arcInnerHeadLay none).Wf X86_64 env.prog := by
    rw [← hraw_eq, hpc]; exact arc_innerU64_wf
  have hwf_lay : (Ty.Tuple [(arcInnerCountOff, arcUsizeTy), (arcInnerDataOff, arcU64Ty)] arcInnerHeadLay none).Wf X86_64 env.prog := by
    rw [← hlay_eq]; exact arcInnerU64Layout_wf env.prog
  rw [hraw_eq, hlay_eq]
  isplit
  · iintro H1
    icases (live_place_pts_tuple_split env _ dq _ _ _ hwf_raw hal_raw).mp $$ H1 with
      ⟨%id0, %off0, Hm, %_, Hfs, Hpad⟩
    icases BigSepL2.bigSepL2_cons.mp $$ Hfs with ⟨Hc, Hfs1⟩
    icases BigSepL2.bigSepL2_cons.mp $$ Hfs1 with ⟨Hd, _⟩
    ihave Hc' := hcnt_iff.mp $$ Hc
    ihave Hm' := (hmeta_iff id0 off0).mp $$ Hm
    iapply (live_place_pts_tuple_split env _ dq _ _ _ hwf_lay hal_lay).mpr
    iexists id0, off0
    isplitl [Hm']; · iexact Hm'
    isplitr; · (ipureintro; rfl)
    isplitl [Hc' Hd]
    · iapply BigSepL2.bigSepL2_cons.mpr
      isplitl [Hc']; · iexact Hc'
      iapply BigSepL2.bigSepL2_cons.mpr
      isplitl [Hd]; · iexact Hd
      iapply BigSepL2.bigSepL2_nil.mpr; itrivial
    · rw [← hpad_eq]; iexact Hpad
  · iintro H2
    icases (live_place_pts_tuple_split env _ dq _ _ _ hwf_lay hal_lay).mp $$ H2 with
      ⟨%id0, %off0, Hm, %_, Hfs, Hpad⟩
    icases BigSepL2.bigSepL2_cons.mp $$ Hfs with ⟨Hc, Hfs1⟩
    icases BigSepL2.bigSepL2_cons.mp $$ Hfs1 with ⟨Hd, _⟩
    ihave Hc' := hcnt_iff.mpr $$ Hc
    ihave Hm' := (hmeta_iff id0 off0).mpr $$ Hm
    iapply (live_place_pts_tuple_split env _ dq _ _ _ hwf_raw hal_raw).mpr
    iexists id0, off0
    isplitl [Hm']; · iexact Hm'
    isplitr; · (ipureintro; rfl)
    isplitl [Hc' Hd]
    · iapply BigSepL2.bigSepL2_cons.mpr
      isplitl [Hc']; · iexact Hc'
      iapply BigSepL2.bigSepL2_cons.mpr
      isplitl [Hd]; · iexact Hd
      iapply BigSepL2.bigSepL2_nil.mpr; itrivial
    · rw [hpad_eq]; iexact Hpad

/-- Extract persistent `live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16` from `arcHandle`. -/
theorem arcHandle_extract_inner_inbounds {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [ArcLibGS GF]
    (N : Namespace) (env : GlobalEnv (BasicMem X86_64)) (ptr : MrThinPtr)
    (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue)
    (P : MrValue → IProp GF) :
    arcHandle N env ptr arcInnerU64Layout id cap γ q v P ⊢@{IProp GF}
      |={⊤}=> arcHandle N env ptr arcInnerU64Layout id cap γ q v P ∗
        live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16 := by
  unfold arcHandle arcInv
  iintro ⟨#Hinv_full, Hfrag, #Hval, Hdata⟩
  icases Hinv_full with ⟨%hmeta_inv, #HmaxCap, #Hinv⟩
  imod inv_acc (@CoPset.subseteq_top (↑N)) $$ Hinv with ⟨Hbody, Hclose⟩
  unfold arcInvBody
  icases BI.later_or.mp $$ Hbody with (Hlive | Hzero)
  · have hlat_ex : ∀ {α : Sort _} (Φ : α → IProp GF),
        (▷ ∃ a : α, Φ a) ⊢@{IProp GF} |={⊤ \ ↑N}=> ∃ a : α, ▷ Φ a :=
      fun _ => BI.Entails.trans (BI.Entails.trans BI.later_exists_false fupd_intro) fupd_except0
    imod (hlat_ex _) $$ Hlive with ⟨%n, Hlive1⟩
    imod (hlat_ex _) $$ Hlive1 with ⟨%q_live, Hlive2⟩
    imod (hlat_ex _) $$ Hlive2 with ⟨%q_vault?, Hlive3⟩
    imod (hlat_ex _) $$ Hlive3 with ⟨%v_inv, Hlive4⟩
    icases BI.later_sep.mp $$ Hlive4 with ⟨Hcore_later, HP⟩
    imod Hcore_later with Hcore
    iunfold arcInvLiveCore at Hcore
    icases Hcore with ⟨%hcore_pure, Hauth, HcredN, #HvalInv, Hcnt, Hslot, Hmeta, Hpad, Hvault⟩
    icases stackSlotTok_to_live_place_inbounds (GF := GF) id .Heap ptr.addr
      arcInnerU64Layout.innerSize arcInnerU64Layout.innerAlign $$ Hslot with ⟨Hslot, #Hinb_in⟩
    have hprov_eq : ({ ptr := ({ addr := ptr.addr, provenance := some (id, ()) } : MrThinPtr).widen none, aligned := true } : MrPlace) =
        arcInnerU64Layout.innerPlace ptr := by
      cases ptr; cases hmeta_inv.1; rfl
    have h_in : live_place_inbounds X86_64
        { ptr := ({ addr := ptr.addr, provenance := some (id, ()) } : MrThinPtr).widen none, aligned := true }
        arcInnerU64Layout.innerSize ⊢@{IProp GF}
        live_place_inbounds X86_64 (arcInnerU64Layout.innerPlace ptr) arcSz16 := by
      rw [hprov_eq, arcInnerU64Layout_size]
    ihave #Hinb_inner := h_in $$ Hinb_in
    imod Hclose $$ [Hauth HcredN Hcnt Hslot Hmeta Hpad Hvault HP] with _
    · have hback : iprop(arcInvLiveCore env ptr arcInnerU64Layout id γ n q_live q_vault? v_inv ∗ P v_inv) ⊢@{IProp GF}
          ((∃ n q_live q_vault? v, arcInvLiveCore env ptr arcInnerU64Layout id γ n q_live q_vault? v ∗ P v) ∨ arcAuthZero γ) := by
        iintro H; ileft; iexists n, q_live, q_vault?, v_inv; iexact H
      iapply (BI.later_mono hback); iapply BI.later_sep.mpr; isplitr [HP]
      · iapply BI.later_intro; unfold arcInvLiveCore; isplitr; · (ipureintro; exact hcore_pure)
        iframe Hauth HcredN HvalInv Hcnt Hslot Hmeta Hpad Hvault
      · iexact HP
    imodintro
    isplitr []
    · isplitr [Hfrag Hdata]
      · isplitr
        · ipureintro; exact hmeta_inv
        · iframe HmaxCap Hinv
      · iframe Hfrag Hval Hdata
    · iexact Hinb_inner
  · imod Hzero with Hzero; iexfalso; iapply arcAuthZero_frag_false $$ Hzero Hfrag

/-- Extract persistent `live_place_inbounds X86_64 (arcInnerU64Layout.dataPlace ptr) arcSz8` from `arcHandle`. -/
theorem arcHandle_extract_data_inbounds {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [ArcLibGS GF]
    (N : Namespace) (env : GlobalEnv (BasicMem X86_64)) (ptr : MrThinPtr)
    (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue)
    (P : MrValue → IProp GF) :
    arcHandle N env ptr arcInnerU64Layout id cap γ q v P ⊢@{IProp GF}
      |={⊤}=> arcHandle N env ptr arcInnerU64Layout id cap γ q v P ∗
        live_place_inbounds X86_64 (arcInnerU64Layout.dataPlace ptr) arcSz8 := by
  unfold arcHandle arcInv
  iintro ⟨#Hinv_full, Hfrag, #Hval, Hdata⟩
  icases Hinv_full with ⟨%hmeta_inv, #HmaxCap, #Hinv⟩
  imod inv_acc (@CoPset.subseteq_top (↑N)) $$ Hinv with ⟨Hbody, Hclose⟩
  unfold arcInvBody
  icases BI.later_or.mp $$ Hbody with (Hlive | Hzero)
  · have hlat_ex : ∀ {α : Sort _} (Φ : α → IProp GF),
        (▷ ∃ a : α, Φ a) ⊢@{IProp GF} |={⊤ \ ↑N}=> ∃ a : α, ▷ Φ a :=
      fun _ => BI.Entails.trans (BI.Entails.trans BI.later_exists_false fupd_intro) fupd_except0
    imod (hlat_ex _) $$ Hlive with ⟨%n, Hlive1⟩
    imod (hlat_ex _) $$ Hlive1 with ⟨%q_live, Hlive2⟩
    imod (hlat_ex _) $$ Hlive2 with ⟨%q_vault?, Hlive3⟩
    imod (hlat_ex _) $$ Hlive3 with ⟨%v_inv, Hlive4⟩
    icases BI.later_sep.mp $$ Hlive4 with ⟨Hcore_later, HP⟩
    imod Hcore_later with Hcore
    iunfold arcInvLiveCore at Hcore
    icases Hcore with ⟨%hcore_pure, Hauth, HcredN, #HvalInv, Hcnt, Hslot, Hmeta, Hpad, Hvault⟩
    icases stackSlotTok_to_live_place_inbounds (GF := GF) id .Heap ptr.addr
      arcInnerU64Layout.innerSize arcInnerU64Layout.innerAlign $$ Hslot with ⟨Hslot, #Hinb_in⟩
    have hprov_eq : ({ ptr := ({ addr := ptr.addr, provenance := some (id, ()) } : MrThinPtr).widen none, aligned := true } : MrPlace) =
        arcInnerU64Layout.innerPlace ptr := by
      cases ptr; cases hmeta_inv.1; rfl
    have h_off : live_place_inbounds X86_64
        { ptr := ({ addr := ptr.addr, provenance := some (id, ()) } : MrThinPtr).widen none, aligned := true }
        arcInnerU64Layout.innerSize ⊢@{IProp GF}
        live_place_inbounds X86_64 (arcInnerU64Layout.dataPlace ptr) arcSz8 := by
      rw [hprov_eq]
      exact live_place_inbounds_offset (T := X86_64) (GF := GF)
        (arcInnerU64Layout.innerPlace ptr) arcInnerU64Layout.innerSize arcInnerDataOff arcSz8 arcInnerDataFit
    ihave #Hinb_data := h_off $$ Hinb_in
    imod Hclose $$ [Hauth HcredN Hcnt Hslot Hmeta Hpad Hvault HP] with _
    · have hback : iprop(arcInvLiveCore env ptr arcInnerU64Layout id γ n q_live q_vault? v_inv ∗ P v_inv) ⊢@{IProp GF}
          ((∃ n q_live q_vault? v, arcInvLiveCore env ptr arcInnerU64Layout id γ n q_live q_vault? v ∗ P v) ∨ arcAuthZero γ) := by
        iintro H; ileft; iexists n, q_live, q_vault?, v_inv; iexact H
      iapply (BI.later_mono hback); iapply BI.later_sep.mpr; isplitr [HP]
      · iapply BI.later_intro; unfold arcInvLiveCore; isplitr; · (ipureintro; exact hcore_pure)
        iframe Hauth HcredN HvalInv Hcnt Hslot Hmeta Hpad Hvault
      · iexact HP
    imodintro
    isplitr []
    · isplitr [Hfrag Hdata]
      · isplitr
        · ipureintro; exact hmeta_inv
        · iframe HmaxCap Hinv
      · iframe Hfrag Hval Hdata
    · iexact Hinb_data
  · imod Hzero with Hzero; iexfalso; iapply arcAuthZero_frag_false $$ Hzero Hfrag

/-! ### Shared Region-Parametric Lowering Inversions & `InstCtx` Builders -/

def semTyInterp_u64_arc {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) : SemTyInterp X86_64 GF pc :=
  semTyInterp_int pc arcU64Int arcAl8 (by decide) (by decide)

def myCellU64Env : MonoEnv :=
  { tyArgs := [intResolvedTy arcU64Int arcAl8]
    constArgs := []
    traitArgs := [.Builtin 0 [] false, .Impl 1 [] [] [], .NoopDestruct] }

def myArcU64Env : MonoEnv :=
  { tyArgs := [intResolvedTy arcU64Int arcAl8]
    constArgs := []
    traitArgs := [.Builtin 0 [] false, .NoopDestruct] }

def mkMyCellU64InstCtx {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) : InstCtx X86_64 GF pc SemCtx.empty :=
  { tyArgs := [semTyInterp_u64_arc pc]
    constArgs := []
    traitArgs := [
      TraitClauseSpec.ofRef (.Builtin 0 [] false)
        (by unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]; intro _ h; cases h)
        (by unfold TraitRefAllTy; intro _ h; cases h),
      TraitClauseSpec.ofRef (.Impl 1 [] [] [])
        (by unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩)
        (by unfold TraitRefAllTy; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩),
      TraitClauseSpec.noopDestruct
    ] }

def mkMyArcU64InstCtx {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) : InstCtx X86_64 GF pc SemCtx.empty :=
  { tyArgs := [semTyInterp_u64_arc pc]
    constArgs := []
    traitArgs := [
      TraitClauseSpec.ofRef (.Builtin 0 [] false)
        (by unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]; intro _ h; cases h)
        (by unfold TraitRefAllTy; intro _ h; cases h),
      TraitClauseSpec.noopDestruct
    ] }

def checkAllMatchingPolyTysResolveAllowPo (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (env : MonoEnv) (allowPo : Bool) (ty : MiniRust.LLBC.Ty) (expectedTy : MiniRust.Ty) : Bool :=
  ((List.range bundle.polyTypes.size).filter (checkTyLowers krate 8 bundle ty)).all fun pt =>
    match (if allowPo then (resolvePoly? X86_64 bundle env pt true).map (·.ty)
           else resolvePolyTy? X86_64 bundle env pt) with
    | .ok t => t == expectedTy
    | .error _ => false

theorem resolvePolyTyAllowPo_of_tyLowers_check {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {env : MonoEnv} {allowPo : Bool} {ty : MiniRust.LLBC.Ty} {expectedTy : MiniRust.Ty} {pt : PolyTyId}
    (hchk : checkAllMatchingPolyTysResolveAllowPo krate bundle env allowPo ty expectedTy = true)
    (hlow : TyLowers krate 8 bundle ty pt) :
    (if allowPo then (resolvePoly? X86_64 bundle env pt true).map (·.ty)
     else resolvePolyTy? X86_64 bundle env pt) = .ok expectedTy := by
  unfold checkAllMatchingPolyTysResolveAllowPo at hchk
  rw [List.all_eq_true] at hchk
  have hlt : pt < bundle.polyTypes.size := by
    cases Nat.lt_or_ge pt bundle.polyTypes.size with
    | inl h => exact h
    | inr hge =>
      have hnone : bundle.polyTypes[pt]? = none := Array.getElem?_eq_none hge
      dsimp only [TyLowers, checkTyLowers] at hlow
      rw [checkTyLowersAux.eq_def] at hlow
      simp [hnone] at hlow
  have hmem : pt ∈ (List.range bundle.polyTypes.size).filter (checkTyLowers krate 8 bundle ty) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hlow⟩
  exact except_ty_eq_ok_of_match (hchk pt hmem)

theorem arc_rvalueLowers_use {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {op : MiniRust.LLBC.Operand} {b : Bool} {dty : MiniRust.LLBC.Ty} {mR : PolyValueExpr}
    (hrl : RvalueLowers krate 8 bundle (.Use op b) dty mR) :
    OperandLowers krate 8 bundle op mR := hrl

def isBoxAdtDecl (krate : MiniRust.LLBC.Crate) (tid : Nat) : Bool :=
  ((getTypeDecl? krate tid).map isBoxTypeDecl).getD false

def isSpecialSingleFieldTy (krate : MiniRust.LLBC.Crate) (ty : MiniRust.LLBC.Ty) : Bool :=
  Bool.or (isNonNullTy krate ty) (Bool.or (isLoweredBoxTy krate ty) (isDynMetadataTy krate ty))

def isUnsizedOrWideMetadataTy (krate : MiniRust.LLBC.Crate) (ty : MiniRust.LLBC.Ty) : Bool :=
  (vtablePointeeTraitId? krate ty).isSome

def checkSharedRefPolyTy (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (pointeeTy : MiniRust.LLBC.Ty) (pt_d : PolyTyId) : Bool :=
  match bundle.polyTypes[pt_d]? with
  | some (.Ref .Immutable pt_p) => checkTyLowers krate 8 bundle pointeeTy pt_p
  | _ => false

def checkAllMatchingSharedRefPolyTysResolve (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (env : MonoEnv) (pointeeTy : MiniRust.LLBC.Ty) (expectedTy : MiniRust.Ty) : Bool :=
  ((List.range bundle.polyTypes.size).filter (checkSharedRefPolyTy krate bundle pointeeTy)).all fun pt =>
    match resolvePolyTy? X86_64 bundle env pt with
    | .ok t => t == expectedTy
    | .error _ => false

theorem resolvePolyTy_of_sharedRefLowers_check {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {env : MonoEnv} {pointeeTy : MiniRust.LLBC.Ty} {expectedTy : MiniRust.Ty} {pt : PolyTyId}
    (hchk : checkAllMatchingSharedRefPolyTysResolve krate bundle env pointeeTy expectedTy = true)
    (href : checkSharedRefPolyTy krate bundle pointeeTy pt = true) :
    resolvePolyTy? X86_64 bundle env pt = .ok expectedTy := by
  unfold checkAllMatchingSharedRefPolyTysResolve at hchk
  rw [List.all_eq_true] at hchk
  have hlt : pt < bundle.polyTypes.size := by
    cases Nat.lt_or_ge pt bundle.polyTypes.size with
    | inl h => exact h
    | inr hge =>
      unfold checkSharedRefPolyTy at href
      simp [Array.getElem?_eq_none hge] at href
  have hmem : pt ∈ (List.range bundle.polyTypes.size).filter (checkSharedRefPolyTy krate bundle pointeeTy) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hlt, href⟩
  exact except_ty_eq_ok_of_match (hchk pt hmem)

theorem arc_placeLowersAux_derefLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {n : Nat} {sty ty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr} {fuel : Nat}
    (hpl : checkPlaceLowersAux krate 8 bundle
      { kind := .Projection { kind := .Local n, ty := sty } .Deref, ty := ty } mp (fuel + 2) = true) :
    ∃ pt, mp = .Deref (.Load (.Local n)) pt ∧ TyLowers krate 8 bundle ty pt := by
  rw [checkPlaceLowersAux.eq_def] at hpl
  cases mp with
  | Deref mOp pt =>
    cases mOp with
    | Load mSrc =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hpl
      rw [arc_placeLowersAux_local hpl.1]
      exact ⟨pt, rfl, hpl.2⟩
    | _ => simp at hpl
  | _ => simp at hpl

theorem arc_placeLowers_derefLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {n : Nat} {sty ty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr}
    (hpl : PlaceLowers krate 8 bundle
      { kind := .Projection { kind := .Local n, ty := sty } .Deref, ty := ty } mp) :
    ∃ pt, mp = .Deref (.Load (.Local n)) pt ∧ TyLowers krate 8 bundle ty pt :=
  arc_placeLowersAux_derefLocal hpl

theorem arc_opLowers_copyDerefLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {n : Nat} {sty ty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr}
    (hnone_d : packedSubsliceInfoAny? krate
      { kind := .Projection { kind := .Local n, ty := sty } .Deref, ty := ty } = none)
    (hop : OperandLowers krate 8 bundle
      (.Copy { kind := .Projection { kind := .Local n, ty := sty } .Deref, ty := ty }) mOp) :
    ∃ pt, mOp = .Load (.Deref (.Load (.Local n)) pt) ∧ TyLowers krate 8 bundle ty pt := by
  dsimp only [OperandLowers, checkOperandLowers] at hop
  rw [checkOperandLowersAux.eq_def] at hop
  dsimp only at hop; rw [hnone_d] at hop; dsimp only at hop
  cases mOp with
  | Load mp =>
    obtain ⟨pt, rfl, hty⟩ := arc_placeLowersAux_derefLocal hop
    exact ⟨pt, rfl, hty⟩
  | _ => cases hop

theorem arc_placeLowersAux_fieldNone {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {base : MiniRust.LLBC.Place} {idx : Nat} {ty : MiniRust.LLBC.Ty}
    {mp : PolyPlaceExpr} {fuel : Nat}
    (hspec : isSpecialSingleFieldTy krate base.ty = false)
    (hpl : checkPlaceLowersAux krate 8 bundle
      { kind := .Projection base (.Field none idx), ty := ty } mp (fuel + 1) = true) :
    ∃ sub, mp = .Field sub idx ∧ checkPlaceLowersAux krate 8 bundle base sub fuel = true := by
  rw [checkPlaceLowersAux.eq_def] at hpl
  rcases base with ⟨bkind, bty⟩
  dsimp only at hpl hspec
  unfold isSpecialSingleFieldTy at hspec
  have hnn : isNonNullTy krate bty = false := by
    cases h : isNonNullTy krate bty <;> simp [Bool.or, h] at hspec ⊢
  have hbd : (Bool.or (isLoweredBoxTy krate bty) (isDynMetadataTy krate bty)) = false := by
    rw [hnn] at hspec; simpa [Bool.or] using hspec
  rcases bkind with _ | _ | ⟨_, _ | _ | _ | _ | _ | _⟩
  all_goals
    dsimp only at hpl
    simp only [Bool.false_eq_true, ↓reduceIte] at hpl
    rcases idx with _ | _ | k
    · rw [hnn] at hpl
      change (if false = true then _ else if (Bool.or (isLoweredBoxTy krate bty) (isDynMetadataTy krate bty)) = true then _ else _) = true at hpl
      rw [hbd] at hpl; simp only [Bool.false_eq_true, ↓reduceIte] at hpl
      cases mp with
      | Field sub i =>
        rcases i with _ | _
        · exact ⟨sub, rfl, hpl⟩
        · cases hpl
      | _ => cases hpl
    · change (if (Bool.or (isLoweredBoxTy krate bty) (isDynMetadataTy krate bty)) = true then _ else _) = true at hpl
      rw [hbd] at hpl; simp only [Bool.false_eq_true, ↓reduceIte] at hpl
      cases mp with
      | Field sub i =>
        rcases i with _ | _ | _
        · cases hpl
        · exact ⟨sub, rfl, hpl⟩
        · cases hpl
      | _ => cases hpl
    · cases mp with
      | Field sub i =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hpl
        exact ⟨sub, congrArg (PolyPlaceExpr.Field sub) hpl.1.symm, hpl.2⟩
      | _ => cases hpl

theorem arc_placeLowers_fieldAdtDerefLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {n idx : Nat} {rty sty ty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr}
    (hspec : isSpecialSingleFieldTy krate sty = false)
    (hpl : PlaceLowers krate 8 bundle
      { kind := .Projection
          { kind := .Projection { kind := .Local n, ty := rty } .Deref, ty := sty }
          (.Field none idx),
        ty := ty } mp) :
    ∃ pt, mp = .Field (.Deref (.Load (.Local n)) pt) idx ∧ TyLowers krate 8 bundle sty pt := by
  obtain ⟨sub, rfl, hsub⟩ := arc_placeLowersAux_fieldNone hspec hpl
  obtain ⟨pt, rfl, hty⟩ := arc_placeLowersAux_derefLocal hsub
  exact ⟨pt, rfl, hty⟩

theorem arc_opLowers_copyFieldAdtDerefLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {n idx : Nat} {rty sty ty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr}
    (hspec : isSpecialSingleFieldTy krate sty = false)
    (hnone : packedSubsliceInfoAny? krate
      { kind := .Projection
          { kind := .Projection { kind := .Local n, ty := rty } .Deref, ty := sty }
          (.Field none idx),
        ty := ty } = none)
    (hop : OperandLowers krate 8 bundle
      (.Copy { kind := .Projection
                 { kind := .Projection { kind := .Local n, ty := rty } .Deref, ty := sty }
                 (.Field none idx),
               ty := ty }) mOp) :
    ∃ pt, mOp = .Load (.Field (.Deref (.Load (.Local n)) pt) idx) ∧ TyLowers krate 8 bundle sty pt := by
  dsimp only [OperandLowers, checkOperandLowers] at hop
  rw [checkOperandLowersAux.eq_def] at hop
  dsimp only at hop; rw [hnone] at hop; dsimp only at hop
  cases mOp with
  | Load mp =>
    obtain ⟨ sub, rfl, hsub ⟩ := arc_placeLowersAux_fieldNone hspec hop
    obtain ⟨ pt, rfl, hty ⟩ := arc_placeLowersAux_derefLocal hsub
    exact ⟨ pt, rfl, hty ⟩
  | _ => cases hop

theorem arc_rvalueLowers_adt1 {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ref : MiniRust.LLBC.TypeDeclRef} {op0 : MiniRust.LLBC.Operand}
    {dty : MiniRust.LLBC.Ty} {mR : PolyValueExpr}
    (hnn : isNonNullRef krate ref = false)
    (hbox : (isLoweredBoxTy krate dty || isDynMetadataTy krate dty) = false)
    (hrl : RvalueLowers krate 8 bundle (.Aggregate (.Adt ref none none) [op0]) dty mR) :
    ∃ mop0 pt, mR = .Tuple [mop0] pt ∧
      OperandLowers krate 8 bundle op0 mop0 ∧
      TyLowers krate 8 bundle dty pt := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  cases mR with
  | Tuple elems pt =>
    dsimp only at hrl; rw [hnn, hbox] at hrl
    simp only [Bool.false_eq_true, ↓reduceIte] at hrl
    rcases elems with _ | ⟨mop0, _ | _⟩ <;> simp [checkOperandListLowers] at hrl
    exact ⟨mop0, pt, rfl, hrl.2, hrl.1⟩
  | _ => rw [hnn, hbox] at hrl; simp at hrl

theorem arc_rvalueLowers_unitTuple {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ref : MiniRust.LLBC.TypeDeclRef} {dty : MiniRust.LLBC.Ty} {mR : PolyValueExpr}
    (hnn : isNonNullRef krate ref = false)
    (hbox : (isLoweredBoxTy krate dty || isDynMetadataTy krate dty) = false)
    (hrl : RvalueLowers krate 8 bundle (.Aggregate (.Adt ref none none) []) dty mR) :
    ∃ pt, mR = .Tuple [] pt ∧ TyLowers krate 8 bundle dty pt := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  cases mR with
  | Tuple elems pt =>
    dsimp only at hrl; rw [hnn, hbox] at hrl
    simp only [Bool.false_eq_true, ↓reduceIte] at hrl
    cases elems <;> simp [checkOperandListLowers] at hrl
    exact ⟨pt, rfl, hrl⟩
  | _ => rw [hnn, hbox] at hrl; simp at hrl

theorem arc_rvalueLowers_refFieldAdtDerefLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {n idx : Nat} {rty sty fty dty : MiniRust.LLBC.Ty} {mR : PolyValueExpr}
    (hspec : isSpecialSingleFieldTy krate sty = false)
    (hrl : RvalueLowers krate 8 bundle
      (.Ref { kind := .Projection
                { kind := .Projection { kind := .Local n, ty := rty } .Deref, ty := sty }
                (.Field none idx),
              ty := fty } .Shared) dty mR) :
    ∃ pt_s pt_d, mR = .AddrOf (.Field (.Deref (.Load (.Local n)) pt_s) idx) pt_d ∧
      TyLowers krate 8 bundle sty pt_s ∧
      checkSharedRefPolyTy krate bundle fty pt_d = true := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  cases mR with
  | AddrOf mp pt_d =>
    dsimp only at hrl; simp only [Bool.and_eq_true] at hrl
    obtain ⟨pt_s, rfl, hty_s⟩ := arc_placeLowers_fieldAdtDerefLocal hspec hrl.1
    refine ⟨pt_s, pt_d, rfl, hty_s, ?_⟩
    unfold checkSharedRefPolyTy
    cases hget : bundle.polyTypes[pt_d]? with
    | none => rw [hget] at hrl; cases hrl.2
    | some pdef =>
      rw [hget] at hrl
      cases pdef with
      | Ref m pt_p =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hrl
        rcases hrl.2 with ⟨rfl, hlow⟩
        exact hlow
      | _ => cases hrl.2
  | _ => dsimp only at hrl; cases hrl

theorem arc_rvalueLowers_refDerefLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {n : Nat} {rty sty dty : MiniRust.LLBC.Ty} {mR : PolyValueExpr}
    (hrl : RvalueLowers krate 8 bundle
      (.Ref { kind := .Projection { kind := .Local n, ty := rty } .Deref, ty := sty } .Shared) dty mR) :
    ∃ pt_s pt_d, mR = .AddrOf (.Deref (.Load (.Local n)) pt_s) pt_d ∧
      TyLowers krate 8 bundle sty pt_s ∧
      checkSharedRefPolyTy krate bundle sty pt_d = true := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  cases mR with
  | AddrOf mp pt_d =>
    dsimp only at hrl; simp only [Bool.and_eq_true] at hrl
    obtain ⟨pt_s, rfl, hty_s⟩ := arc_placeLowers_derefLocal hrl.1
    refine ⟨pt_s, pt_d, rfl, hty_s, ?_⟩
    unfold checkSharedRefPolyTy
    cases hget : bundle.polyTypes[pt_d]? with
    | none => rw [hget] at hrl; cases hrl.2
    | some pdef =>
      rw [hget] at hrl
      cases pdef with
      | Ref m pt_p =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hrl
        rcases hrl.2 with ⟨rfl, hlow⟩
        exact hlow
      | _ => cases hrl.2
  | _ => dsimp only at hrl; cases hrl

theorem arc_rvalueLowers_refLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {n : Nat} {sty dty : MiniRust.LLBC.Ty} {mR : PolyValueExpr}
    (hrl : RvalueLowers krate 8 bundle
      (.Ref { kind := .Local n, ty := sty } .Shared) dty mR) :
    ∃ pt_d, mR = .AddrOf (.Local n) pt_d ∧
      checkSharedRefPolyTy krate bundle sty pt_d = true := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  cases mR with
  | AddrOf mp pt_d =>
    dsimp only at hrl; simp only [Bool.and_eq_true] at hrl
    rw [arc_placeLowers_local hrl.1]
    refine ⟨pt_d, rfl, ?_⟩
    unfold checkSharedRefPolyTy
    cases hget : bundle.polyTypes[pt_d]? with
    | none => rw [hget] at hrl; cases hrl.2
    | some pdef =>
      rw [hget] at hrl
      cases pdef with
      | Ref m pt_p =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hrl
        rcases hrl.2 with ⟨rfl, hlow⟩
        exact hlow
      | _ => cases hrl.2
  | _ => dsimp only at hrl; cases hrl

theorem arc_inBounds_u64_of_plus_pos {addr k : Int} (hk : 0 ≤ k)
    (h : SpecInt.inBounds (addr + k) .Unsigned (Target.ptrSize X86_64) = true)
    (hpos : 0 < addr) :
    SpecInt.inBounds addr .Unsigned (Target.ptrSize X86_64) = true := by
  have h1 := (specInt_inBounds_unsigned_iff (by decide : (Target.ptrSize X86_64).raw > 0)).mp h
  apply (specInt_inBounds_unsigned_iff (by decide : (Target.ptrSize X86_64).raw > 0)).mpr
  omega

private theorem arc_live_frame_args_pts_1 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {a₁ : LocalName} {arg_locs : List LocalName}
    (hargs : arg_locs = [a₁])
    (env : GlobalEnv (BasicMem X86_64)) (frame : StackFrame (BasicMem X86_64))
    (p₁ : ThinPointer (BasicProvenance Unit)) (v₁ : MrValue) (ty₁ : MiniRust.Ty) :
    live_frame_args_pts X86_64 env frame arg_locs [p₁] [(v₁, ty₁)] ⊢@{IProp GF}
      live_frame_arg_pts X86_64 env frame (a₁, p₁, (v₁, ty₁)) := by
  subst hargs
  dsimp only [live_frame_args_pts]
  simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨H₁, _⟩
  iexact H₁

private theorem arc_live_place_pts_ptr_inBounds {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : MrPlace) (dq : DFrac)
    (pl : MrPlace) (ty : MiniRust.Ty) (ptr_ty : PtrType)
    (hty : ty = .Ptr ptr_ty) :
    live_place_pts X86_64 env p dq (.Ptr pl.ptr) ty ⊢@{IProp GF}
      ⌜SpecInt.inBounds pl.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
      live_place_pts X86_64 env p dq (.Ptr pl.ptr) ty := by
  subst hty
  unfold live_place_pts
  iintro ⟨%bs, %hdec, Hraw, Hv⟩
  ihave ⟨Hv1, Hv2⟩ := val_valid_dup X86_64 env (.Ptr pl.ptr) (.Ptr ptr_ty) $$ Hv
  iunfold val_valid at Hv1
  iunfold ptr_valid at Hv1
  icases Hv1 with ⟨%hinb, _⟩
  isplitr; · ipureintro; exact hinb
  iexists bs; isplitr; · ipureintro; exact hdec
  iframe Hraw Hv2

/-- 1-step constructor head pre-filter for `TyLowers`, skipping ~99.9% of `bundle.polyTypes`
    before calling `checkTyLowers`. -/
def polyTyHeadFilter (ty : MiniRust.LLBC.Ty) (d : PolyTyDef) : Bool :=
  match ty, d with
  | .Adt ref, .Adt did _ _ _ => ref.id == did
  | .Adt _, .Box .. | .Adt _, .Pattern .. | .Adt _, .DynMetadata _ | .Adt _, .Slice _ => true
  | .Adt _, _ => false
  | .Scalar (.Integer _), .Int _ => true
  | .Scalar (.Integer _), _ => false
  | .Scalar .Bool, .Bool => true
  | .Scalar .Bool, _ => false
  | .TypeVar v, .TypeVar d0 i0 => v.depth == d0 && v.id == i0
  | .TypeVar _, _ => false
  | .Ref _ _ _, .Ref _ _ | .Ref _ _ _, .VTablePtr _ => true
  | .Ref _ _ _, _ => false
  | .RawPtr _ _, .RawPtr _ | .RawPtr _ _, .VTablePtr _ => true
  | .RawPtr _ _, _ => false
  | _, _ => true

theorem polyTyHeadFilter_of_tyLowers {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ty : MiniRust.LLBC.Ty} {pt : PolyTyId} {d : PolyTyDef}
    (hlow : TyLowers krate 8 bundle ty pt)
    (hget : bundle.polyTypes[pt]? = some d) :
    polyTyHeadFilter ty d = true := by
  dsimp only [TyLowers, checkTyLowers] at hlow
  rw [checkTyLowersAux.eq_def] at hlow
  dsimp only at hlow
  rw [hget] at hlow
  cases ty with
  | Scalar s =>
    cases s with
    | Integer _ => cases d <;> simp [polyTyHeadFilter] at hlow ⊢
    | Bool => cases d <;> simp [polyTyHeadFilter] at hlow ⊢
    | Char | Float _ => rfl
  | TypeVar v =>
    cases d <;> simp [polyTyHeadFilter] at hlow ⊢
    exact hlow
  | Ref _ _ _ =>
    cases d <;> simp [polyTyHeadFilter] at hlow ⊢
  | RawPtr _ _ =>
    cases d <;> simp [polyTyHeadFilter] at hlow ⊢
  | Adt ref =>
    cases d <;> dsimp only [polyTyHeadFilter] at hlow ⊢
    case Adt did _ _ _ =>
      revert hlow
      repeat (first
        | (intro h; cases h)
        | (intro h; simp only [Bool.and_eq_true] at h; exact h.1.1.1)
        | split)
    all_goals
      try trivial
      revert hlow
      repeat (first | (intro h; cases h) | split)
  | _ => rfl

def polyTypesScanLoop (P : Nat → PolyTyDef → Bool) : Nat → List PolyTyDef → Bool
  | _, [] => true
  | idx, d :: rest => P idx d && polyTypesScanLoop P (idx + 1) rest

private theorem polyTypesScanLoop_at {P : Nat → PolyTyDef → Bool} :
    ∀ (ds : List PolyTyDef) (base i : Nat) (d : PolyTyDef),
      polyTypesScanLoop P base ds = true →
      ds[i]? = some d →
      P (base + i) d = true
  | [], _, _, _, _, hget => by simp at hget
  | _ :: _, base, 0, d, hloop, hget => by
    simp only [polyTypesScanLoop, Bool.and_eq_true] at hloop
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget; simpa using hloop.1
  | _ :: rest, base, i + 1, d, hloop, hget => by
    simp only [polyTypesScanLoop, Bool.and_eq_true] at hloop
    simp only [List.getElem?_cons_succ] at hget
    have ih := polyTypesScanLoop_at rest (base + 1) i d hloop.2 hget
    rwa [show base + 1 + i = base + (i + 1) by omega] at ih

/-- `O(N)` single-pass pre-filtered version of `checkAllMatchingPolyTysResolve`. -/
def checkAllMatchingPolyTysResolveFast (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (env : MonoEnv) (ty : MiniRust.LLBC.Ty) (expectedTy : MiniRust.Ty) : Bool :=
  polyTypesScanLoop (fun idx d =>
    if polyTyHeadFilter ty d then
      if checkTyLowers krate 8 bundle ty idx then
        match resolvePolyTy? X86_64 bundle env idx with
        | .ok t => t == expectedTy
        | .error _ => false
      else true
    else true) 0 bundle.polyTypes.toList

theorem resolvePolyTy_of_tyLowers_fast {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {env : MonoEnv} {ty : MiniRust.LLBC.Ty} {expectedTy : MiniRust.Ty} {pt : PolyTyId}
    (hchk : checkAllMatchingPolyTysResolveFast krate bundle env ty expectedTy = true)
    (hlow : TyLowers krate 8 bundle ty pt) :
    resolvePolyTy? X86_64 bundle env pt = .ok expectedTy := by
  cases hget : bundle.polyTypes[pt]? with
  | none =>
    have hlow' := hlow; dsimp only [TyLowers, checkTyLowers] at hlow'
    rw [checkTyLowersAux.eq_def] at hlow'; simp [hget] at hlow'
  | some d =>
    have hgetL : bundle.polyTypes.toList[pt]? = some d := by rw [Array.getElem?_toList]; exact hget
    have hp := polyTypesScanLoop_at bundle.polyTypes.toList 0 pt d hchk hgetL
    rw [Nat.zero_add] at hp
    rw [polyTyHeadFilter_of_tyLowers hlow hget, show checkTyLowers krate 8 bundle ty pt = true from hlow] at hp
    simp only [↓reduceIte] at hp
    exact except_ty_eq_ok_of_match hp

/-- `O(N)` single-pass pre-filtered version of `checkAllMatchingPolyTysResolveAllowPo`. -/
def checkAllMatchingPolyTysResolveAllowPoFast (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (env : MonoEnv) (allowPo : Bool) (ty : MiniRust.LLBC.Ty) (expectedTy : MiniRust.Ty) : Bool :=
  polyTypesScanLoop (fun idx d =>
    if polyTyHeadFilter ty d then
      if checkTyLowers krate 8 bundle ty idx then
        match (if allowPo then (resolvePoly? X86_64 bundle env idx true).map (·.ty)
               else resolvePolyTy? X86_64 bundle env idx) with
        | .ok t => t == expectedTy
        | .error _ => false
      else true
    else true) 0 bundle.polyTypes.toList

theorem resolvePolyTyAllowPo_of_tyLowers_fast {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {env : MonoEnv} {allowPo : Bool} {ty : MiniRust.LLBC.Ty} {expectedTy : MiniRust.Ty} {pt : PolyTyId}
    (hchk : checkAllMatchingPolyTysResolveAllowPoFast krate bundle env allowPo ty expectedTy = true)
    (hlow : TyLowers krate 8 bundle ty pt) :
    (if allowPo then (resolvePoly? X86_64 bundle env pt true).map (·.ty)
     else resolvePolyTy? X86_64 bundle env pt) = .ok expectedTy := by
  cases hget : bundle.polyTypes[pt]? with
  | none =>
    have hlow' := hlow; dsimp only [TyLowers, checkTyLowers] at hlow'
    rw [checkTyLowersAux.eq_def] at hlow'; simp [hget] at hlow'
  | some d =>
    have hgetL : bundle.polyTypes.toList[pt]? = some d := by rw [Array.getElem?_toList]; exact hget
    have hp := polyTypesScanLoop_at bundle.polyTypes.toList 0 pt d hchk hgetL
    rw [Nat.zero_add] at hp
    rw [polyTyHeadFilter_of_tyLowers hlow hget, show checkTyLowers krate 8 bundle ty pt = true from hlow] at hp
    simp only [↓reduceIte] at hp
    exact except_ty_eq_ok_of_match hp

theorem resolvePolyTyTrue_of_tyLowers_fast {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {env : MonoEnv} {ty : MiniRust.LLBC.Ty} {expectedTy : MiniRust.Ty} {pt : PolyTyId}
    (hchk : checkAllMatchingPolyTysResolveAllowPoFast krate bundle env true ty expectedTy = true)
    (hlow : TyLowers krate 8 bundle ty pt) :
    (resolvePoly? X86_64 bundle env pt true).map (·.ty) = .ok expectedTy := by
  simpa using resolvePolyTyAllowPo_of_tyLowers_fast hchk hlow

/-- `O(N)` single-pass version of `checkAllMatchingSharedRefPolyTysResolve`. -/
def checkAllMatchingSharedRefPolyTysResolveFast (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (env : MonoEnv) (pointeeTy : MiniRust.LLBC.Ty) (expectedTy : MiniRust.Ty) : Bool :=
  polyTypesScanLoop (fun idx d =>
    match d with
    | .Ref .Immutable pt_p =>
      if checkTyLowers krate 8 bundle pointeeTy pt_p then
        match resolvePolyTy? X86_64 bundle env idx with
        | .ok t => t == expectedTy
        | .error _ => false
      else true
    | _ => true) 0 bundle.polyTypes.toList

theorem resolvePolyTy_of_sharedRefLowers_fast {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {env : MonoEnv} {pointeeTy : MiniRust.LLBC.Ty} {expectedTy : MiniRust.Ty} {pt : PolyTyId}
    (hchk : checkAllMatchingSharedRefPolyTysResolveFast krate bundle env pointeeTy expectedTy = true)
    (href : checkSharedRefPolyTy krate bundle pointeeTy pt = true) :
    resolvePolyTy? X86_64 bundle env pt = .ok expectedTy := by
  unfold checkSharedRefPolyTy at href
  cases hget : bundle.polyTypes[pt]? with
  | none => rw [hget] at href; cases href
  | some d =>
    rw [hget] at href
    cases d with
    | Ref m pt_p =>
      cases m with
      | Mutable => cases href
      | Immutable =>
        dsimp only at href
        have hgetL : bundle.polyTypes.toList[pt]? = some (.Ref .Immutable pt_p) := by
          rw [Array.getElem?_toList]; exact hget
        have hp := polyTypesScanLoop_at bundle.polyTypes.toList 0 pt (.Ref .Immutable pt_p) hchk hgetL
        rw [Nat.zero_add] at hp
        dsimp only at hp
        rw [href] at hp
        simp only [↓reduceIte] at hp
        exact except_ty_eq_ok_of_match hp
    | _ => cases href

section ArcDefSb
open Lean Meta Elab Command

elab "arc_def_sb " sbId:ident hsbId:ident " := " fd:term : command =>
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
          if let .lit (.natVal k) := w.appArg! then
            return mkNatLit (k + 1)
          return w
        if w.isAppOfArity ``Int.ofNat 1 then
          let inner ← normCtor fuel' w.appArg!
          return mkApp (mkConst ``Int.ofNat) inner
        if w.isAppOfArity ``Int.negSucc 1 then
          let inner ← normCtor fuel' w.appArg!
          return mkApp (mkConst ``Int.negSucc) inner
        if w.isAppOfArity ``String.mk 1 then
          if let .lit (.strVal s) := e then
            return mkStrLit s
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
    let optSb ← normCtor 2048 bodyOpt
    if !optSb.isAppOfArity ``Option.some 2 then
      throwError "arc_def_sb: `{fd}.body` did not reduce to `some sb`"
    let sbExpr := optSb.getAppArgs[1]!
    let currNs ← getCurrNamespace
    let sbFullName := currNs ++ sbId.getId
    let hsbFullName := currNs ++ hsbId.getId
    addDecl (.defnDecl
      { name := sbFullName, levelParams := [], type := mkConst ``MiniRust.LLBC.StructuredBody,
        value := sbExpr, hints := .abbrev, safety := .safe })
    let optSbTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``MiniRust.LLBC.StructuredBody)
    let someSbConst := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``MiniRust.LLBC.StructuredBody) (mkConst sbFullName)
    addDecl (.thmDecl
      { name := hsbFullName, levelParams := [],
        type := mkApp3 (mkConst ``Eq [Level.one]) optSbTy bodyOpt someSbConst,
        value := mkApp2 (mkConst ``Eq.refl [Level.one]) optSbTy someSbConst })

end ArcDefSb

arc_def_sb myArcGetRefSb myArcGetRefFd_body := myArcGetRefFd

@[reducible] private def arcSbAssignCopyPlace (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) : MiniRust.LLBC.Place :=
  match sb.body.statements[idx]? with
  | some (.Assign _ (.Use (.Copy pl) _)) => pl
  | _ => { kind := .Local 0, ty := .Never }

@[reducible] private def arcSbAssignRefPointeeTy (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) : MiniRust.LLBC.Ty :=
  match sb.body.statements[idx]? with
  | some (.Assign _ (.Ref pl _)) => pl.ty
  | _ => .Never

@[reducible] private def arcSbAssignDerefBaseTy (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) : MiniRust.LLBC.Ty :=
  match sb.body.statements[idx]? with
  | some (.Assign _ (.Use (.Copy { kind := .Projection base _, .. }) _)) => base.ty
  | some (.Assign _ (.Ref { kind := .Projection base _, .. } _)) => base.ty
  | _ => .Never

private theorem myArcGetRef_lowered :
    AstFunLowered arcCrate 8 arcProgBundle myArcGetRefFd myArcGetRefPf := by
  arc_prove_lowered

private theorem myArcGetRef_inst :
    AstFunInst X86_64 arcProgBundle arcMonoProg arcProgTbl myArcGetRefPf myArcU64Env myArcGetRefU64Mfn := by
  arc_prove_inst

private theorem myArcGetRef_notSpec_3 :
    isSpecialSingleFieldTy arcCrate (arcSbAssignDerefBaseTy myArcGetRefSb 3) = false := by
  arc_kernel_rfl

private theorem myArcGetRef_res_3 :
    checkAllMatchingPolyTysResolveFast arcCrate arcProgBundle myArcU64Env
      (arcSbAssignDerefBaseTy myArcGetRefSb 3) arcMyArcU64Ty = true := by
  arc_kernel_cbv

private theorem myArcGetRef_notSpec_4 :
    isSpecialSingleFieldTy arcCrate (arcSbAssignDerefBaseTy myArcGetRefSb 4) = false := by
  arc_kernel_rfl

private theorem myArcGetRef_res_4_in :
    checkAllMatchingPolyTysResolveAllowPoFast arcCrate arcProgBundle myArcU64Env true
      (arcSbAssignDerefBaseTy myArcGetRefSb 4) arcInnerU64Ty = true := by
  arc_kernel_cbv

private theorem myArcGetRef_res_4_ru :
    checkAllMatchingSharedRefPolyTysResolveFast arcCrate arcProgBundle myArcU64Env
      (arcSbAssignRefPointeeTy myArcGetRefSb 4) arcRefShrU64Ty = true := by
  arc_kernel_cbv

private theorem myArcGetRef_res_5_u64 :
    checkAllMatchingPolyTysResolveAllowPoFast arcCrate arcProgBundle myArcU64Env true
      (arcSbAssignRefPointeeTy myArcGetRefSb 5) arcU64Ty = true := by
  arc_kernel_cbv

private theorem myArcGetRef_res_5_ru :
    checkAllMatchingSharedRefPolyTysResolveFast arcCrate arcProgBundle myArcU64Env
      (arcSbAssignRefPointeeTy myArcGetRefSb 5) arcRefShrU64Ty = true := by
  arc_kernel_cbv

private theorem myArcGetRefGen_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (TermPost : TerminationInfo → IProp GF)
    (krate0 : MiniRust.LLBC.Crate)
    (fd0 : MiniRust.LLBC.FunDecl) (pf0 : PolyFunction) (mfn0 : Function)
    (hsb0 : fd0.body = some myArcGetRefSb)
    (hlower0 : AstFunLowered krate0 8 arcProgBundle fd0 pf0)
    (hinst0 : AstFunInst X86_64 arcProgBundle arcMonoProg arcProgTbl pf0 myArcU64Env mfn0)
    (hmfn_args : mfn0.args = [⟨mkName 1⟩])
    (hmfn_ret : mfn0.ret = ⟨mkName 0⟩)
    (hmfn_l0 : mfn0.locals.get ⟨mkName 0⟩ = some arcRefShrU64Ty)
    (hmfn_l1 : mfn0.locals.get ⟨mkName 1⟩ = some arcRefShrMyArcU64Ty)
    (hmfn_l2 : mfn0.locals.get ⟨mkName 2⟩ = some arcRefShrU64Ty)
    (hmfn_l3 : mfn0.locals.get ⟨mkName 3⟩ = some arcRawPtrTy)
    (hnotSpec3 : isSpecialSingleFieldTy krate0 (arcSbAssignDerefBaseTy myArcGetRefSb 3) = false)
    (hnone3 : packedSubsliceInfoAny? krate0 (arcSbAssignCopyPlace myArcGetRefSb 3) = none)
    (hres3 : checkAllMatchingPolyTysResolveFast krate0 arcProgBundle myArcU64Env
      (arcSbAssignDerefBaseTy myArcGetRefSb 3) arcMyArcU64Ty = true)
    (hnotSpec4 : isSpecialSingleFieldTy krate0 (arcSbAssignDerefBaseTy myArcGetRefSb 4) = false)
    (hres4_in : checkAllMatchingPolyTysResolveAllowPoFast krate0 arcProgBundle myArcU64Env true
      (arcSbAssignDerefBaseTy myArcGetRefSb 4) arcInnerU64Ty = true)
    (hres4_ru : checkAllMatchingSharedRefPolyTysResolveFast krate0 arcProgBundle myArcU64Env
      (arcSbAssignRefPointeeTy myArcGetRefSb 4) arcRefShrU64Ty = true)
    (hres5_u64 : checkAllMatchingPolyTysResolveAllowPoFast krate0 arcProgBundle myArcU64Env true
      (arcSbAssignRefPointeeTy myArcGetRefSb 5) arcU64Ty = true)
    (hres5_ru : checkAllMatchingSharedRefPolyTysResolveFast krate0 arcProgBundle myArcU64Env
      (arcSbAssignRefPointeeTy myArcGetRefSb 5) arcRefShrU64Ty = true)
    (dq : DFrac) (pl : MrPlace) (aid : AllocId) (ptr : MrThinPtr)
    (cap : Nat) (γ : GName) (q : Qp) (data : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost mfn0
        (myArcGetRefU64Spec (GF := GF) pc dq pl aid ptr cap γ q data) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩; dsimp only at hpc hbdl
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩; dsimp only at hpc
  subst hpc hbdl
  let pc0 : ProgCtx X86_64 :=
    { bundle := arcProgBundle
      env := { prog := arcMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs, vtable_ptrs := v_ptrs, stdout := out, stderr := err }
      oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := mkMyArcU64InstCtx pc0
  let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty :=
    AstFunCtx.mk κ arcProgTbl krate0 8 fd0 myArcGetRefSb pf0 mfn0
      arc_widePtrWf hsb0 hlower0 hinst0
  change ⊢@{IProp GF} lfn_spec pc0 TermPost ctx.mfn
    (myArcGetRefU64Spec (GF := GF) pc0 dq pl aid ptr cap γ q data)
  apply (lfn_spec_of_AstFun ctx)
  refine lfn_wp_of_AstFun ctx TermPost (myArcGetRefU64Spec pc0 dq pl aid ptr cap γ q data) ?_
  intro ci ret_ptr arg_ptrs args hlen_ap _
  dsimp only [myArcGetRefU64Spec]
  iintro ⟨%⟨ha_eq, hpl_al, hpl_meta, hptr_pos, hptr_al8, hptr_inb16, hptr_inb0, _⟩, Hpl, #Hinb_pl, Hhandle⟩
  subst ha_eq
  have harg_cnt : ctx.sb.argCount = 1 := rfl
  rw [harg_cnt] at hlen_ap
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩
  · simp at hlen_ap
  · let D_entry : IProp GF := iprop(live_place_pts X86_64 pc0.env pl dq (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty ∗
      live_place_inbounds X86_64 pl arcSz8 ∗
      arcHandle arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q (.Int (Int.ofNat data.toNat)) (fun _ => iprop(emp)))
    have hd_entry : D_entry ⊢@{IProp GF}
        WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr pl.ptr) arcRefShrMyArcU64Ty).run) @>
          langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤ {{ fun () => D_entry }} := by
      iintro ⟨Hpl, #Hinb, Hh⟩
      rw [arcRefShrMyArcU64_eq]
      ihave Hw := live_checkValueDeref_ptr_sized (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env
        pl dq (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty (.Ref .Immutable arcMyArcU64Pointee)
        arcMyArcU64Pointee arcSz8 arcAl8 rfl (by rw [arcMyArcU64Pointee_layout, hpl_meta]; rfl) arc_myArcU64_layout $$ [Hpl]
      · iframe Hpl Hinb
      iapply wpi_wand $$ Hw; iintro %_ ⟨Hpl, _⟩; dsimp only [D_entry]; iframe Hpl Hinb Hh
    iexists D_entry
    isplitr
    · ipureintro
      rw [show ctx.mfn.args = [⟨mkName 1⟩] from hmfn_args]
      exact ⟨arcRefShrMyArcU64Ty, hmfn_l1, arc_refShrMyArcU64_wf, rfl, Or.inr hd_entry, trivial⟩
    isplitl [Hpl Hhandle]; · dsimp only [D_entry]; iframe Hpl Hinb_pl Hhandle
    iintro %fr0 %st0 %⟨hst0, hfn0, _, _, hperm0, hsort0, _⟩ Hret Hargs Htok ⟨Hpl, _, Hhandle⟩
    have hret_ty_eq : ci.callee_ret_ty = arcRefShrU64Ty := by
      have h := ci.hret_ty
      change mfn0.locals.get mfn0.ret = some ci.callee_ret_ty at h
      rw [hmfn_ret, hmfn_l0] at h
      exact (Option.some.inj h).symm
    irevert Hret; rw [hret_ty_eq]; iintro Hret; iunfold live_frame_ret_pts at Hret
    icases Hret with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    have hlay_ru : arcRefShrU64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := by decide
    rw [hlay_ru] at hlay0; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm) with ⟨rfl, rfl⟩
    rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0 hloc0; subst hprov0
    irevert Hun0; rw [arc_stackPlace_widen_eq]; iintro Hun0
    icases stackSlotTok_extract_info id0 .Stack ba0 arcSz8 arcAl8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
    ihave Ha₁ := arc_live_frame_args_pts_1 (show ctx.mfn.args = [⟨mkName 1⟩] from hmfn_args) pc0.env fr0 p1 (.Ptr pl.ptr) arcRefShrMyArcU64Ty $$ Hargs
    iunfold live_frame_arg_pts at Ha₁
    icases Ha₁ with ⟨%id1, %sz1, %al1, %cty1, %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    have hcty1 : cty1 = arcRefShrMyArcU64Ty := by
      rw [hfn0, show ctx.mfn.locals.get ⟨mkName 1⟩ = some arcRefShrMyArcU64Ty from hmfn_l1] at hfty1
      exact (Option.some.inj hfty1).symm
    subst hcty1; rw [arc_refShrMyArcU64_layout] at hlay1
    rcases LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm) with ⟨rfl, rfl⟩
    rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1 hloc1; subst hprov1
    irevert Hp1; rw [arc_stackPlace_widen_eq]; iintro Hp1
    icases stackSlotTok_extract_info id1 .Stack ba1 arcSz8 arcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
    have hlocs0 : MainLocals fr0.locals
        [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] := by
      rw [show ctx.mfn.ret = ⟨mkName 0⟩ from hmfn_ret, show ctx.mfn.args = [⟨mkName 1⟩] from hmfn_args] at hperm0
      exact MainLocals.of_perm_sorted hsort0 hperm0
    -- Extract persistent `live_place_inbounds` for `innerPlace` + `dataPlace` + fractional `live_place_pts` (`arc_deref_read`)!
    iapply last_fupd
    imod (arcHandle_extract_inner_inbounds arcArcN pc0.env ptr aid cap γ q (.Int (Int.ofNat data.toNat))
      (fun _ => iprop(emp))) $$ Hhandle with ⟨Hhandle, #Hinb_in⟩
    imod (arcHandle_extract_data_inbounds arcArcN pc0.env ptr aid cap γ q (.Int (Int.ofNat data.toNat))
      (fun _ => iprop(emp))) $$ Hhandle with ⟨Hhandle, #Hinb_data⟩
    imodintro
    icases arc_deref_read arcArcN pc0.env ptr arcInnerU64Layout aid cap γ q (.Int (Int.ofNat data.toNat))
      (fun _ => iprop(emp)) $$ Hhandle with ⟨Hdata, Hrestore⟩
    let dPlace : MrPlace := placeOffset { ptr := ptr.widen none, aligned := true } arcInnerDataOff
    have hdPlace_eq : arcInnerU64Layout.dataPlace ptr = dPlace := rfl
    have hdTy_eq : arcInnerU64Layout.dataTy = arcU64Ty := rfl
    irevert Hdata Hrestore Hinb_data; rw [hdPlace_eq, hdTy_eq]; iintro Hdata Hrestore #Hinb_data
    ast_unfold_body
    -- [0] StorageLive 0
    iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) rfl); iintro %st1 %hst1
    have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
      rw [hst1]; exact hst0
    -- [1] StorageLive 3 (`arcRawPtrTy`)
    iapply (arc_step_sl 3 arcRawPtrTy arcSz8 arcAl8 fr0 hst1_th hfn0 hlocs0 rfl hmfn_l3
      arc_rawPtr_layout (arc_rawPtr_wf _) rfl)
    iintro %id3 %ba3 %fr3 %st2 %⟨_, _, _, hfn3, hlocs3, hst2⟩ Htok3 Hun3 #Hinfo3
    -- [2] StorageLive 2 (`arcRefShrU64Ty`)
    iapply (arc_step_sl 2 arcRefShrU64Ty arcSz8 arcAl8 fr3 hst2 hfn3 hlocs3 rfl hmfn_l2
      hlay_ru arc_refShrU64_wf rfl)
    iintro %id2 %ba2 %fr2 %st3 %⟨_, _, _, hfn2, hlocs2, hst3⟩ Htok2 Hun2 #Hinfo2
    -- [3] _3 := Copy((*_1).0) (`retag = false`)
    icases live_place_pts_extract_layout pc0.env pl dq (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty $$ Hpl with
      ⟨%_, %al_pl0, ⟨%hlay_pl0, _, %hal_pl8, _⟩, Hpl⟩
    rw [arc_myArcU64_layout] at hlay_pl0; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay_pl0.symm) with ⟨_, rfl⟩
    icases arc_live_place_pts_ptr_inBounds pc0.env (stackPlace id1 ba1) (.own 1) pl arcRefShrMyArcU64Ty _ arcRefShrMyArcU64_eq $$ Hp1 with
      ⟨%hpl_inb0, Hp1⟩
    have hoff0_pl : placeOffset pl Size.ZERO = pl := by
      rcases pl with ⟨⟨tp, md⟩, alg⟩; dsimp only at hpl_meta; subst hpl_meta
      cases tp; simp [placeOffset, ThinPointer.widen, Size.ZERO, Size.bytes]
    let maHead : TupleHeadLayout := match arcMyArcU64Ty with | .Tuple _ hd none => hd | _ => { «end» := arcSz8, align := arcAl8, packed_align := none }
    have hma_eq : arcMyArcU64Ty = .Tuple [(Size.ZERO, arcRawPtrTy)] maHead none := rfl
    ihave Hpl_raw_pts := (live_place_pts_tuple1_zero_iff pc0.env pl dq (.Ptr (ptr.widen none))
      arcRawPtrTy arcMyArcU64Ty maHead arcSz8 arcAl8 hma_eq arc_myArcU64_wf arc_rawPtr_layout arc_myArcU64_layout
      hal_pl8 hpl_meta (by decide)).mp $$ Hpl
    last_assign_uninit
    iintro %mD3 %mR3 %mmD3 %mmR3 %⟨hpl3, hrl3, hpi3, hvi3⟩
    rw [arc_placeLowers_local hpl3] at hpi3; rw [arc_placeInst_local hpi3]
    dsimp only [arcSbAssignDerefBaseTy, arcSbAssignCopyPlace, myArcGetRefSb, List.getElem?_cons_succ, List.getElem?_cons_zero] at hnotSpec3 hnone3 hres3
    obtain ⟨pt_ma, hmR3, hty_ma⟩ := arc_opLowers_copyFieldAdtDerefLocal hnotSpec3 hnone3 (arc_rvalueLowers_use hrl3)
    subst hmR3
    have hr_ma : resolvePolyTy? X86_64 arcProgBundle myArcU64Env pt_ma = .ok arcMyArcU64Ty :=
      resolvePolyTy_of_tyLowers_fast hres3 hty_ma
    have hmmR3 : mmR3 = .Load (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) arcMyArcU64Ty) 0) := by
      cases hvi3 with
      | load _ mp hpi =>
        cases hpi with
        | field _ _ mRoot hpiR =>
          cases hpiR with
          | deref _ _ mOp mTy hviO hrT =>
            change resolvePolyTy? X86_64 arcProgBundle myArcU64Env pt_ma = .ok mTy at hrT
            rw [hr_ma] at hrT; have hmTy := (Except.ok.inj hrT).symm; subst hmTy
            rw [arc_valueInst_loadLocal hviO]; rfl
    subst hmmR3
    have hcur3 : st3.th.curFrame = .ret fr2 := by rw [hst3]; exact Thread.curFrame_append_singleton ..
    ihave #Hlp3_3 := arc_localPlace_of_allocInfo fr2 3 id3 ba3 arcRawPtrTy arcSz8 arcAl8 (by rw [hfn2]; exact hmfn_l3) (hlocs2.get (by simp)) $$ Hinfo3
    ihave #Hlp1_3 := arc_localPlace_of_allocInfo fr2 1 id1 ba1 arcRefShrMyArcU64Ty arcSz8 arcAl8 (by rw [hfn2]; exact hmfn_l1) (hlocs2.get (by simp)) $$ Hinfo1
    ihave Hpl3_3 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st3.th fr2 3 id3 ba3 arcRawPtrTy arcSz8 arcAl8 hcur3 $$ Hlp3_3
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
      [Hun3 Hp1 Hpl_raw_pts Hun2 Hun0 Htok0 Htok1 Htok2 Htok3 Htok Hdata Hrestore] Hpl3_3
    iintro %pd3 %tyd3 ⟨%hpd3, %htyd3⟩; subst hpd3 htyd3
    have Hld_f0 : iprop(
        localPlace X86_64 fr2 1 id1 ba1 arcRefShrMyArcU64Ty arcSz8 arcAl8 ∗
        live_place_inbounds X86_64 pl arcSz8 ∗
        live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Ptr pl.ptr) arcRefShrMyArcU64Ty ∗
        live_place_pts X86_64 pc0.env pl dq (.Ptr (ptr.widen none)) arcRawPtrTy) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st3.th
          (.Load (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) arcMyArcU64Ty) 0))
          (fun vr tyr => iprop(⌜vr = .Ptr (ptr.widen none) ∧ tyr = arcRawPtrTy⌝ ∗
            live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Ptr pl.ptr) arcRefShrMyArcU64Ty ∗
            live_place_pts X86_64 pc0.env pl dq (.Ptr (ptr.widen none)) arcRawPtrTy)) := by
      refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st3.th _ _ _ ?_
      refine lplace_field_sized ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st3.th _ 0 _ _ ?_
      refine lplace_deref_ref_live_pts ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st3.th _ arcMyArcU64Ty _ _ ?_
      iintro ⟨#Hlp1, #Hinb, Hp1, Hpl_r⟩
      have hd_ma : iprop(live_place_pts X86_64 pc0.env pl dq (.Ptr (ptr.widen none)) arcRawPtrTy ∗ live_place_inbounds X86_64 pl arcSz8) ⊢@{IProp GF}
          WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr pl.ptr) arcRefShrMyArcU64Ty).run) @>
            langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤
            {{ fun () => iprop(live_place_pts X86_64 pc0.env pl dq (.Ptr (ptr.widen none)) arcRawPtrTy ∗ live_place_inbounds X86_64 pl arcSz8) }} := by
        rw [arcRefShrMyArcU64_eq]
        exact live_checkValueDeref_ptr_sized (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env pl dq (.Ptr (ptr.widen none)) arcRawPtrTy
          (.Ref .Immutable arcMyArcU64Pointee) arcMyArcU64Pointee arcSz8 arcAl8 rfl
          (by rw [arcMyArcU64Pointee_layout, hpl_meta]; rfl) arc_rawPtr_layout
      ihave Hld1 := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st3.th fr2 1 id1 ba1
        arcRefShrMyArcU64Ty arcSz8 arcAl8 (.own 1) (.Ptr pl.ptr) _ hcur3 arc_refShrMyArcU64_wf hd_ma $$ Hlp1 Hp1 [Hpl_r]
      · iframe Hpl_r Hinb
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hld1
      iintro %v1 %t1 ⟨⟨%hv1, %ht1⟩, Hp1, Hpl_r, _⟩; subst hv1 ht1
      iexists (.Ref .Immutable arcMyArcU64Pointee), arcMyArcU64Pointee, pl, dq, (.Ptr (ptr.widen none)), arcRawPtrTy,
        arcSz8, arcAl8, (.Sized arcSz8 arcAl8), arcAl8
      isplitr
      · ipureintro
        refine ⟨rfl, arcRefShrMyArcU64_eq, rfl,
          by rw [arcMyArcU64Pointee_layout, hpl_meta]; rfl,
          by rw [arcMyArcU64Pointee_layout, hpl_meta]; rfl,
          arc_rawPtr_layout,
          Ty.layout_eq_ret_of_layout? X86_64 arcMyArcU64Ty (.Sized arcSz8 arcAl8) arc_myArcU64_layout,
          by rw [hpl_meta]; rfl, hal_pl8⟩
      isplitl [Hpl_r]; · iexact Hpl_r
      isplitr; · iexact Hinb
      iintro Hpl_r
      iexists [(Size.ZERO, arcRawPtrTy)], maHead, none, Size.ZERO, arcRawPtrTy,
        (.Sized arcSz8 arcAl8), arcSz8, arcSz8, arcAl8, (.own 1)
      isplitr
      · ipureintro
        refine ⟨hma_eq, by decide, by decide, rfl,
          Ty.layout_eq_ret_of_layout? X86_64 arcMyArcU64Ty (.Sized arcSz8 arcAl8) arc_myArcU64_layout,
          by rw [hpl_meta]; rfl, by change (0 : Nat) ≤ 8; decide,
          Ty.layout_eq_ret_of_layout? X86_64 arcRawPtrTy (.Sized arcSz8 arcAl8) arc_rawPtr_layout,
          by decide, by simpa [Size.ZERO, Size.bytes] using hpl_inb0⟩
      isplitr; · (unfold ptr_inbounds_alive; simp [Size.ZERO, Size.bytes]; itrivial)
      iintro _; rw [hoff0_pl]
      iexists dq, (.Ptr (ptr.widen none))
      isplitr; · (ipureintro; exact ⟨arc_rawPtr_wf _, arc_rawPtr_noSafePtrs⟩)
      isplitl [Hpl_r]; · iexact Hpl_r
      iintro Hpl_r; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
      iframe Hp1 Hpl_r
    ihave Hldf := Hld_f0 $$ [Hp1 Hpl_raw_pts]; · iframe Hlp1_3 Hinb_pl Hp1 Hpl_raw_pts
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
      [Hun3 Hun2 Hun0 Htok0 Htok1 Htok2 Htok3 Htok Hdata Hrestore] Hldf
    iintro %vr3 %tyr3 ⟨⟨%hvr3, %htyr3⟩, Hp1, Hpl_raw_pts⟩; subst hvr3 htyr3
    isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_rawPtr_wf _⟩)
    isplitl [Hun3]; · (dsimp only [stackPlace]; iexact Hun3)
    isplitr
    · unfold arcRawPtrTy val_valid ptr_valid
      dsimp only [PtrType.safePointee, PtrType.metaKind, ThinPointer.widen]
      isplitr; · (ipureintro; exact hptr_inb0)
      isplitr; · (ipureintro; trivial)
      itrivial
    -- `_3` has `retag = false` (`Use(..., false)`)!
    simp only [rvalueNeedsRetag, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    iintro Hp3 %st4 %hsr4
    ihave Hpl := (live_place_pts_tuple1_zero_iff pc0.env pl dq (.Ptr (ptr.widen none))
      arcRawPtrTy arcMyArcU64Ty maHead arcSz8 arcAl8 hma_eq arc_myArcU64_wf arc_rawPtr_layout arc_myArcU64_layout
      hal_pl8 hpl_meta (by decide)).mpr $$ Hpl_raw_pts
    obtain ⟨fr4, hst4, hfn4, hloc4⟩ := arc_sameRuntime_frame hsr4 hst3
    have hlocs4 : MainLocals fr4.locals _ := hloc4 ▸ hlocs2
    -- [4] _2 := &((*_3).1) (`arcInnerU64Layout.dataPlace ptr`)
    last_assign_uninit
    iintro %mD2 %mR2 %mmD2 %mmR2 %⟨hpl2, hrl2, hpi2, hvi2⟩
    rw [arc_placeLowers_local hpl2] at hpi2; rw [arc_placeInst_local hpi2]
    dsimp only [arcSbAssignDerefBaseTy, arcSbAssignRefPointeeTy, myArcGetRefSb, List.getElem?_cons_succ, List.getElem?_cons_zero] at hnotSpec4 hres4_in hres4_ru
    obtain ⟨pt_in, pt_ru, hmR2, hty_in, hty_ru⟩ := arc_rvalueLowers_refFieldAdtDerefLocal hnotSpec4 hrl2
    subst hmR2
    have hr_in := resolvePolyTyTrue_of_tyLowers_fast hres4_in hty_in
    have hr_ru := resolvePolyTy_of_sharedRefLowers_fast hres4_ru hty_ru
    have hmmR2 : mmR2 = .AddrOf (.Field (.Deref (.Load (.Local ⟨mkName 3⟩)) arcInnerU64Ty) 1)
        (.Ref .Immutable arcU64Pointee) := by
      cases hvi2 with
      | addrOf _ _ mTarget pt hpiT hrP =>
        change resolvePolyTy? X86_64 arcProgBundle myArcU64Env pt_ru = .ok (.Ptr pt) at hrP
        rw [hr_ru] at hrP; have hpt := MiniRust.Ty.Ptr.inj (Except.ok.inj hrP).symm; subst hpt
        cases hpiT with
        | field _ _ mRoot hpiR =>
          cases hpiR with
          | deref _ _ mOp mTy hviO hrS =>
            change (resolvePoly? X86_64 arcProgBundle myArcU64Env pt_in true).map (·.ty) = .ok mTy at hrS
            rw [hr_in] at hrS; have hmTy := (Except.ok.inj hrS).symm; subst hmTy
            rw [arc_valueInst_loadLocal hviO]; rfl
    subst hmmR2
    have hcur4 : st4.th.curFrame = .ret fr4 := by rw [hst4]; exact Thread.curFrame_append_singleton ..
    ihave #Hlp2_4 := arc_localPlace_of_allocInfo fr4 2 id2 ba2 arcRefShrU64Ty arcSz8 arcAl8 (by rw [hfn4, hfn2]; exact hmfn_l2) (hlocs4.get (by simp)) $$ Hinfo2
    ihave #Hlp3_4 := arc_localPlace_of_allocInfo fr4 3 id3 ba3 arcRawPtrTy arcSz8 arcAl8 (by rw [hfn4, hfn2]; exact hmfn_l3) (hlocs4.get (by simp)) $$ Hinfo3
    ihave Hpl2_4 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st4.th fr4 2 id2 ba2 arcRefShrU64Ty arcSz8 arcAl8 hcur4 $$ Hlp2_4
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
      [Hun2 Hp3 Hp1 Hpl Hun0 Htok0 Htok1 Htok2 Htok3 Htok Hdata Hrestore] Hpl2_4
    iintro %pd2 %tyd2 ⟨%hpd2, %htyd2⟩; subst hpd2 htyd2
    let pa : Int := ptr.addr
    have hptr_pos_int : 0 < pa := hptr_pos
    have hdPlace_inb8 : SpecInt.inBounds (dPlace.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true := by
      have h1 : 0 ≤ pa + 16 ∧ pa + 16 < (2 : Int) ^ ((Target.ptrSize X86_64).raw * 8) :=
        (specInt_inBounds_unsigned_iff (by decide : (Target.ptrSize X86_64).raw > 0)).mp hptr_inb16
      apply (specInt_inBounds_unsigned_iff (by decide : (Target.ptrSize X86_64).raw > 0)).mpr
      dsimp only [dPlace, placeOffset, ThinPointer.widen, Size.bytes]
      have hr : arcInnerDataOff.raw = 0 ∨ arcInnerDataOff.raw = 8 := by decide
      rcases hr with h0 | h8
      · rw [h0]; change 0 ≤ pa + 0 + 8 ∧ pa + 0 + 8 < (2 : Int) ^ ((Target.ptrSize X86_64).raw * 8); omega
      · rw [h8]; change 0 ≤ pa + 8 + 8 ∧ pa + 8 + 8 < (2 : Int) ^ ((Target.ptrSize X86_64).raw * 8); omega
    have hdPlace_pos : 0 < dPlace.ptr.thin_pointer.addr := by
      dsimp only [dPlace, placeOffset, ThinPointer.widen, Size.bytes]
      have hr : arcInnerDataOff.raw = 0 ∨ arcInnerDataOff.raw = 8 := by decide
      rcases hr with h0 | h8
      · rw [h0]; change 0 < pa + 0; omega
      · rw [h8]; change 0 < pa + 8; omega
    have hdPlace_inb0 : SpecInt.inBounds dPlace.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true :=
      arc_inBounds_u64_of_plus_pos (by decide) hdPlace_inb8 hdPlace_pos
    have hdPlace_nz : dPlace.ptr.thin_pointer.addr ≠ 0 := Int.ne_of_gt hdPlace_pos
    have hdPlace_al8 : arcAl8.isAligned dPlace.ptr.thin_pointer.addr = true := by
      dsimp only [dPlace, placeOffset, ThinPointer.widen]
      have hr : arcInnerDataOff.raw = 0 ∨ arcInnerDataOff.raw = 8 := by decide
      rcases hr with h0 | h8
      · simpa [Size.bytes, h0] using hptr_al8
      · simp only [Size.bytes, h8]
        exact std_align_isAligned_add arcAl8 arcAl8 ptr.addr 8 hptr_al8 (by decide) (by decide)
    have hd_u64 : iprop(live_place_pts X86_64 pc0.env dPlace (.own q) (.Int (Int.ofNat data.toNat)) arcU64Ty ∗
        live_place_inbounds X86_64 dPlace arcSz8) ⊢@{IProp GF}
        WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr dPlace.ptr) arcRefShrU64Ty).run) @>
          langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤
          {{ fun () => iprop(live_place_pts X86_64 pc0.env dPlace (.own q) (.Int (Int.ofNat data.toNat)) arcU64Ty ∗
            live_place_inbounds X86_64 dPlace arcSz8) }} :=
      live_checkValueDeref_ptr_sized (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env dPlace (.own q)
        (.Int (Int.ofNat data.toNat)) arcU64Ty (.Ref .Immutable arcU64Pointee) arcU64Pointee arcSz8 arcAl8
        rfl rfl arc_u64_layout
    have hinb_in_unfold : live_place_inbounds (T := X86_64) (GF := GF) (arcInnerU64Layout.innerPlace ptr) arcSz16 ⊢
        ∃ id_i k_i ba_i sz_i al_i,
          ⌜ptr.provenance = some (id_i, ()) ∧ 0 ≤ ptr.addr - ba_i ∧ ptr.addr - ba_i + arcSz16.bytes ≤ sz_i.bytes⌝ ∗
          alloc_info (T := X86_64) id_i k_i ba_i sz_i al_i := by
      unfold live_place_inbounds ArcInnerLayout.innerPlace ThinPointer.widen
      simp only [(by decide : ¬ (arcSz16.bytesNat = 0)), ↓reduceIte]
      exact .rfl
    icases hinb_in_unfold $$ Hinb_in with ⟨%id_i, %k_i, %ba_i, %sz_i, %al_i, %⟨hpi1, hpi2, _⟩, #Hi_i⟩
    have Haddr2 : iprop(
        localPlace X86_64 fr4 3 id3 ba3 arcRawPtrTy arcSz8 arcAl8 ∗
        alloc_info (T := X86_64) id_i k_i ba_i sz_i al_i ∗
        live_place_inbounds X86_64 dPlace arcSz8 ∗
        live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy ∗
        live_place_pts X86_64 pc0.env dPlace (.own q) (.Int (Int.ofNat data.toNat)) arcU64Ty) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st4.th
          (.AddrOf (.Field (.Deref (.Load (.Local ⟨mkName 3⟩)) arcInnerU64Ty) 1) (.Ref .Immutable arcU64Pointee))
          (fun vr tyr => iprop(⌜vr = .Ptr dPlace.ptr ∧ tyr = arcRefShrU64Ty⌝ ∗
            live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy ∗
            live_place_pts X86_64 pc0.env dPlace (.own q) (.Int (Int.ofNat data.toNat)) arcU64Ty)) := by
      refine lval_addrOf_safe ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st4.th _
        (.Ref .Immutable arcU64Pointee) arcU64Pointee rfl _ _ ?_
      refine lplace_field_sized ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st4.th _ 1 _ _ ?_
      refine lplace_deref_raw ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st4.th _ arcInnerU64Ty _ _ ?_
      iintro ⟨#Hlp3, #Hi_i, #Hinb_d, Hp3, Hdata⟩
      ihave Hld3 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
        st4.th fr4 3 id3 ba3 arcRawPtrTy arcSz8 arcAl8 (.own 1) (.Ptr (ptr.widen none)) hcur4 (arc_rawPtr_wf _) arc_rawPtr_noSafePtrs $$ Hlp3 Hp3
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hdata] Hld3
      iintro %v3 %t3 ⟨⟨%hv3, %ht3⟩, Hp3⟩; subst hv3 ht3
      iexists (ptr.widen none), (.Raw .None), (.Sized arcSz16 arcAl8), arcAl8
      isplitr
      · ipureintro
        exact ⟨rfl, rfl, rfl, Ty.layout_eq_ret_of_layout? X86_64 arcInnerU64Ty (.Sized arcSz16 arcAl8) arc_innerU64_layout, rfl⟩
      simp only [ThinPointer.widen, hptr_al8]
      have hraw_eq : arcInnerU64Ty =
          .Tuple [(arcInnerCountOff, arcAtomicUsizeTy), (arcInnerDataOff, arcU64Ty)] arcInnerHeadLay none := rfl
      icases ptr_inbounds_alive_of_live_place_pts_sized pc0.env dPlace (.own q) (.Int (Int.ofNat data.toNat))
        arcU64Ty arcSz8 arcAl8 arc_u64_layout $$ [Hdata] with ⟨%dq_al, Hpi_d, Hclose_d⟩
      · iframe Hdata Hinb_d
      have hpi_off_and_back : iprop(alloc_info (T := X86_64) id_i k_i ba_i sz_i al_i ∗
            ptr_inbounds_alive X86_64 dPlace.ptr.thin_pointer arcSz8.bytes dq_al) ⊢@{IProp GF}
          ptr_inbounds_alive X86_64 ptr arcInnerDataOff.bytes dq_al ∗
          (ptr_inbounds_alive X86_64 ptr arcInnerDataOff.bytes dq_al -∗
            ptr_inbounds_alive X86_64 dPlace.ptr.thin_pointer arcSz8.bytes dq_al) := by
        by_cases hz : arcInnerDataOff.bytes = 0
        · iintro ⟨_, Hpi⟩
          isplitr [Hpi]; · (unfold ptr_inbounds_alive; simp [hz]; itrivial)
          iintro _; iexact Hpi
        · have h8_raw : arcInnerDataOff.raw = 8 := by
            have hr : arcInnerDataOff.raw = 0 ∨ arcInnerDataOff.raw = 8 := by decide
            rcases hr with h0 | h8
            · exfalso; exact hz (by simp [Size.bytes, h0])
            · exact h8
          have h8 : arcInnerDataOff.bytes = 8 := by simp [Size.bytes, h8_raw]
          have hd_addr : dPlace.ptr.thin_pointer = { addr := ptr.addr + 8, provenance := ptr.provenance } := by
            dsimp only [dPlace, placeOffset, ThinPointer.widen, Size.bytes]
            rw [h8_raw]; rfl
          rw [hd_addr, show arcSz8.bytes = 8 from rfl, h8]
          unfold ptr_inbounds_alive
          simp only [(by decide : ¬ ((8 : Int) = 0)), (by decide : (8 : Int) > 0), ↓reduceIte]
          iintro ⟨#Hi_i, %id_a, %k_a, %ba_a, %sz_a, %al_a, %⟨hp1, hp2, hp3⟩, #Hi_a, Hal_a⟩
          have hid_ia : id_i = id_a := Prod.mk.inj (Option.some.inj (hpi1.symm.trans hp1)) |>.1
          ihave %hag_i := alloc_info_agree $$ Hi_a [Hi_i]
          · rw [hid_ia]; iexact Hi_i
          rcases hag_i with ⟨_, hba_eq, _, _⟩
          have hp2' : 0 ≤ ptr.addr - ba_a := hba_eq ▸ hpi2
          have hp3' : ptr.addr - ba_a + ↑(Int.natAbs 8) ≤ sz_a.bytes := by
            let baa : Int := ba_a
            let sza : Int := sz_a.bytes
            have hp3_int : pa + 8 - baa + 8 ≤ sza := hp3
            change pa - baa + 8 ≤ sza
            omega
          isplitl [Hal_a]
          · iexists id_a, k_a, ba_a, sz_a, al_a
            isplitr; · (ipureintro; exact ⟨hp1, hp2', hp3'⟩)
            iframe Hi_a Hal_a
          · iintro ⟨%id_b, %k_b, %ba_b, %sz_b, %al_b, %⟨hq1, _, _⟩, #Hi_b, Hal_b⟩
            have hid_eq : id_b = id_a := Prod.mk.inj (Option.some.inj (hq1.symm.trans hp1)) |>.1
            subst hid_eq
            ihave %hag := alloc_info_agree $$ Hi_a Hi_b
            rcases hag with ⟨rfl, rfl, rfl, rfl⟩
            iexists id_b, k_a, ba_a, sz_a, al_a
            isplitr; · (ipureintro; exact ⟨hp1, hp2, hp3⟩)
            iframe Hi_a Hal_b
      icases hpi_off_and_back $$ [Hpi_d] with ⟨Hpi_off, Hback_d⟩
      · iframe Hi_i Hpi_d
      iexists [(arcInnerCountOff, arcAtomicUsizeTy), (arcInnerDataOff, arcU64Ty)], arcInnerHeadLay, none,
        arcInnerDataOff, arcU64Ty, (.Sized arcSz16 arcAl8), arcSz16, arcSz8, arcAl8, dq_al
      isplitr
      · ipureintro
        have hoff_inb_s : SpecInt.inBounds arcInnerDataOff.bytes .Signed (Target.ptrSize X86_64) = true := by decide
        refine ⟨hraw_eq, by decide, by decide, rfl,
          Ty.layout_eq_ret_of_layout? X86_64 arcInnerU64Ty (.Sized arcSz16 arcAl8) arc_innerU64_layout,
          rfl, by decide,
          Ty.layout_eq_ret_of_layout? X86_64 arcU64Ty (.Sized arcSz8 arcAl8) arc_u64_layout,
          hoff_inb_s, hdPlace_inb0⟩
      isplitl [Hpi_off]; · iexact Hpi_off
      iintro Hpi_off'
      ihave Hpi_d := Hback_d $$ Hpi_off'
      iexists arcSz8, arcAl8, dq_al
      isplitr
      · ipureintro
        have hne_stk : st4.th.stack ≠ [] := by rw [hst4]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        exact ⟨hne_stk, hdPlace_inb0, trivial, rfl, rfl, by decide, hdPlace_nz, hdPlace_al8, rfl⟩
      isplitl [Hpi_d]; · (dsimp only [dPlace, ThinPointer.widen]; iexact Hpi_d)
      iintro Hpi_d'
      ihave Hdata := Hclose_d $$ [Hpi_d']
      · dsimp only [dPlace, ThinPointer.widen]; iexact Hpi_d'
      isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
      iframe Hp3 Hdata
    ihave Ha2 := Haddr2 $$ [Hp3 Hdata]; · iframe Hlp3_4 Hi_i Hinb_data Hp3 Hdata
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
      [Hun2 Hp1 Hpl Hun0 Htok0 Htok1 Htok2 Htok3 Htok Hrestore] Ha2
    iintro %vr2 %tyr2 ⟨⟨%hvr2, %htyr2⟩, Hp3, Hdata⟩; subst hvr2 htyr2
    isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_refShrU64_wf⟩)
    isplitl [Hun2]; · (dsimp only [stackPlace]; iexact Hun2)
    have Hvv_d : ⊢@{IProp GF} val_valid X86_64 pc0.env (.Ptr dPlace.ptr) arcRefShrU64Ty := by
      unfold arcRefShrU64Ty val_valid ptr_valid
      isplitr; · (ipureintro; exact hdPlace_inb0)
      isplitr; · (ipureintro; trivial)
      dsimp only [PtrType.safePointee]
      iexists arcSz8, arcAl8; ipureintro
      exact ⟨rfl, rfl, by decide, hdPlace_nz, hdPlace_al8, rfl⟩
    isplitr; · iapply Hvv_d
    -- `rvalueNeedsRetag (.Ref ..) = false` (`_2 := &((*_3).1)`)
    simp only [rvalueNeedsRetag, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    iintro Hp2 %st5 %hsr5
    obtain ⟨fr5, hst5, hfn5, hloc5⟩ := arc_sameRuntime_frame hsr5 hst4
    have hlocs5 : MainLocals fr5.locals _ := hloc5 ▸ hlocs4
    -- [5] _0 := &(*_2)
    last_assign_uninit
    iintro %mD0 %mR0 %mmD0 %mmR0 %⟨hpl0, hrl0, hpi0, hvi0⟩
    rw [arc_placeLowers_local hpl0] at hpi0; rw [arc_placeInst_local hpi0]
    dsimp only [arcSbAssignRefPointeeTy, myArcGetRefSb, List.getElem?_cons_succ, List.getElem?_cons_zero] at hres5_u64 hres5_ru
    obtain ⟨pt_s0, pt_d0, hmR0, hty_s0, hty_d0⟩ := arc_rvalueLowers_refDerefLocal hrl0
    subst hmR0
    have hr_s0 := resolvePolyTyTrue_of_tyLowers_fast hres5_u64 hty_s0
    have hr_d0 := resolvePolyTy_of_sharedRefLowers_fast hres5_ru hty_d0
    have hmmR0 : mmR0 = .AddrOf (.Deref (.Load (.Local ⟨mkName 2⟩)) arcU64Ty) (.Ref .Immutable arcU64Pointee) := by
      cases hvi0 with
      | addrOf _ _ mTarget pt hpiT hrP =>
        change resolvePolyTy? X86_64 arcProgBundle myArcU64Env pt_d0 = .ok (.Ptr pt) at hrP
        rw [hr_d0] at hrP; have hpt := MiniRust.Ty.Ptr.inj (Except.ok.inj hrP).symm; subst hpt
        cases hpiT with
        | deref _ _ mOp mTy hviO hrS =>
          change (resolvePoly? X86_64 arcProgBundle myArcU64Env pt_s0 true).map (·.ty) = .ok mTy at hrS
          rw [hr_s0] at hrS; have hmTy := (Except.ok.inj hrS).symm; subst hmTy
          rw [arc_valueInst_loadLocal hviO]
    subst hmmR0
    have hcur5 : st5.th.curFrame = .ret fr5 := by rw [hst5]; exact Thread.curFrame_append_singleton ..
    ihave #Hlp0_5 := arc_localPlace_of_allocInfo fr5 0 id0 ba0 arcRefShrU64Ty arcSz8 arcAl8 (by rw [hfn5, hfn4, hfn2]; exact hmfn_l0) (hlocs5.get (by simp)) $$ Hinfo0
    ihave #Hlp2_5 := arc_localPlace_of_allocInfo fr5 2 id2 ba2 arcRefShrU64Ty arcSz8 arcAl8 (by rw [hfn5, hfn4, hfn2]; exact hmfn_l2) (hlocs5.get (by simp)) $$ Hinfo2
    ihave Hpl0_5 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st5.th fr5 0 id0 ba0 arcRefShrU64Ty arcSz8 arcAl8 hcur5 $$ Hlp0_5
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
      [Hun0 Hp2 Hp3 Hp1 Hpl Htok0 Htok1 Htok2 Htok3 Htok Hdata Hrestore] Hpl0_5
    iintro %pd0 %tyd0 ⟨%hpd0, %htyd0⟩; subst hpd0 htyd0
    have Haddr0 : iprop(
        localPlace X86_64 fr5 2 id2 ba2 arcRefShrU64Ty arcSz8 arcAl8 ∗
        live_place_inbounds X86_64 dPlace arcSz8 ∗
        live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Ptr dPlace.ptr) arcRefShrU64Ty ∗
        live_place_pts X86_64 pc0.env dPlace (.own q) (.Int (Int.ofNat data.toNat)) arcU64Ty) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st5.th
          (.AddrOf (.Deref (.Load (.Local ⟨mkName 2⟩)) arcU64Ty) (.Ref .Immutable arcU64Pointee))
          (fun vr tyr => iprop(⌜vr = .Ptr dPlace.ptr ∧ tyr = arcRefShrU64Ty⌝ ∗
            live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Ptr dPlace.ptr) arcRefShrU64Ty ∗
            live_place_pts X86_64 pc0.env dPlace (.own q) (.Int (Int.ofNat data.toNat)) arcU64Ty)) := by
      refine lval_addrOf_safe ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st5.th _
        (.Ref .Immutable arcU64Pointee) arcU64Pointee rfl _ _ ?_
      refine lplace_deref_ref_live_pts ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st5.th _ arcU64Ty _ _ ?_
      iintro ⟨#Hlp2, #Hinb_d, Hp2, Hdata⟩
      ihave Hld2 := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st5.th fr5 2 id2 ba2
        arcRefShrU64Ty arcSz8 arcAl8 (.own 1) (.Ptr dPlace.ptr) _ hcur5 arc_refShrU64_wf hd_u64 $$ Hlp2 [Hp2] [Hdata]
      · dsimp only [stackPlace]; iexact Hp2
      · iframe Hdata Hinb_d
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hld2
      iintro %v2 %t2 ⟨⟨%hv2, %ht2⟩, Hp2, Hdata, _⟩; subst hv2 ht2
      iexists (.Ref .Immutable arcU64Pointee), arcU64Pointee, dPlace, (.own q), (.Int (Int.ofNat data.toNat)), arcU64Ty,
        arcSz8, arcAl8, (.Sized arcSz8 arcAl8), arcAl8
      isplitr
      · ipureintro
        exact ⟨rfl, rfl, rfl, rfl, rfl, arc_u64_layout,
          Ty.layout_eq_ret_of_layout? X86_64 arcU64Ty (.Sized arcSz8 arcAl8) arc_u64_layout, rfl, hdPlace_al8⟩
      isplitl [Hdata]; · iexact Hdata
      isplitr; · iexact Hinb_d
      iintro Hdata
      icases ptr_inbounds_alive_of_live_place_pts_sized pc0.env dPlace (.own q) (.Int (Int.ofNat data.toNat))
        arcU64Ty arcSz8 arcAl8 arc_u64_layout $$ [Hdata] with ⟨%dq_al, Hpi_d, Hclose_d⟩
      · iframe Hdata Hinb_d
      iexists arcSz8, arcAl8, dq_al
      isplitr
      · ipureintro
        have hne_stk : st5.th.stack ≠ [] := by rw [hst5]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        exact ⟨hne_stk, hdPlace_inb0, trivial, rfl, rfl, by decide, hdPlace_nz, hdPlace_al8, rfl⟩
      isplitl [Hpi_d]; · (dsimp only [dPlace, ThinPointer.widen]; iexact Hpi_d)
      iintro Hpi_d'
      ihave Hdata := Hclose_d $$ [Hpi_d']
      · dsimp only [dPlace, ThinPointer.widen]; iexact Hpi_d'
      isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
      iframe Hp2 Hdata
    ihave Ha0 := Haddr0 $$ [Hp2 Hdata]; · (dsimp only [stackPlace]; iframe Hlp2_5 Hinb_data Hp2 Hdata)
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
      [Hun0 Hp3 Hp1 Hpl Htok0 Htok1 Htok2 Htok3 Htok Hrestore] Ha0
    iintro %vr0 %tyr0 ⟨⟨%hvr0, %htyr0⟩, Hp2, Hdata⟩; subst hvr0 htyr0
    isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_refShrU64_wf⟩)
    isplitl [Hun0]; · (dsimp only [stackPlace]; iexact Hun0)
    isplitr; · iapply Hvv_d
    -- `rvalueNeedsRetag (.Ref ..) = false` (`_0 := &(*_2)`)
    simp only [rvalueNeedsRetag, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    iintro Hp0 %st6 %hsr6
    obtain ⟨fr6, hst6, hfn6, hloc6⟩ := arc_sameRuntime_frame hsr6 hst5
    have hlocs6 : MainLocals fr6.locals _ := hloc6 ▸ hlocs5
    -- [6] StorageDead 2 (`live`)
    iapply (arc_step_sd_live 2 arcRefShrU64Ty arcSz8 arcAl8 fr6 hst6 (hfn6.trans (hfn5.trans (hfn4.trans hfn2))) hlocs6
      rfl hmfn_l2 hlay_ru arc_refShrU64_wf id2 ba2 (.Ptr dPlace.ptr) (by simp))
    isplitl [Htok2]; · iexact Htok2
    isplitl [Hp2]; · (dsimp only [stackPlace]; iexact Hp2)
    iintro %fr7 %st7 %⟨_, hlocs7, hst7⟩
    -- [7] Return (`last_return_general` validating `&u64` against `Hdata ∗ Hinb_data` and restoring `arcHandle`!)
    have hperm7 : List.Perm fr7.locals.entries
        ((ctx.mfn.ret, ⟨ba0, some (id0, ())⟩) ::
          [(⟨mkName 3⟩, ⟨ba3, some (id3, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)]) := by
      rw [show ctx.mfn.ret = ⟨mkName 0⟩ from hmfn_ret]
      have hp := hlocs7.perm
      dsimp only [arcRemoveLocal, arcLocalEq] at hp
      exact hp.trans (List.Perm.swap _ _ _)
    iapply (last_return_general CoPset.subseteq_refl fr7
      (by rw [hst7]; simp)
      ⟨ba0, some (id0, ())⟩ (.Ptr dPlace.ptr) id0 arcSz8 arcAl8
      [(⟨mkName 3⟩, ⟨ba3, some (id3, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)]
      iprop(live_place_pts X86_64 pc0.env dPlace (.own q) (.Int (Int.ofNat data.toNat)) arcU64Ty ∗
        live_place_inbounds X86_64 dPlace arcSz8)
      hperm7 rfl (by rw [hret_ty_eq]; exact hlay_ru) (by rw [hret_ty_eq]; exact arc_refShrU64_wf)
      (by rw [hret_ty_eq]; exact hd_u64))
    isplitl [Hdata]; · (iframe Hdata Hinb_data)
    isplitl [Htok0]; · iexact Htok0
    isplitl [Hp0]; · (dsimp only [stackPlace]; rw [hret_ty_eq]; iexact Hp0)
    isplitl [Htok3 Hp3 Htok1 Hp1]
    · dsimp only [listSep]
      isplitl [Htok3 Hp3]
      · iunfold live_local_slot_res; iexists id3, arcSz8, arcAl8, arcRawPtrTy
        isplitr; · (ipureintro; exact ⟨hmfn_l3, arc_rawPtr_layout, rfl⟩)
        isplitl [Htok3]; · iexact Htok3
        iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Ptr (ptr.widen none)) arcRawPtrTy)
        dsimp only [stackPlace]; iexact Hp3
      isplitl [Htok1 Hp1]
      · iunfold live_local_slot_res; iexists id1, arcSz8, arcAl8, arcRefShrMyArcU64Ty
        isplitr; · (ipureintro; exact ⟨hmfn_l1, arc_refShrMyArcU64_layout, rfl⟩)
        isplitl [Htok1]; · iexact Htok1
        iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Ptr pl.ptr) arcRefShrMyArcU64Ty)
        dsimp only [stackPlace]; iexact Hp1
      · itrivial
    isplitl [Htok]; · iexact Htok
    iintro ⟨Hdata, _⟩
    ihave Hhandle := Hrestore $$ Hdata
    isplitr; · (ipureintro; rfl)
    iframe Hpl Hinb_pl Hhandle
  · simp at hlen_ap

/-- Structured LLBC AST verification (`LAstWP` / `AstTactics`) of `MyArc<u64>::get_ref(&self) -> &u64` (`FD[10]`),
    projecting `&(*self.ptr).data` lock-free via `CellAndArc.arc_deref_read`. -/
theorem myArcGetRefU64_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (TermPost : TerminationInfo → IProp GF)
    (dq : DFrac) (pl : MrPlace) (aid : AllocId) (ptr : MrThinPtr)
    (cap : Nat) (γ : GName) (q : Qp) (data : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost myArcGetRefU64Mfn
        (myArcGetRefU64Spec (GF := GF) pc dq pl aid ptr cap γ q data) :=
  myArcGetRefGen_lfn_spec pc hpc hbdl TermPost arcCrate myArcGetRefFd myArcGetRefPf myArcGetRefU64Mfn
    myArcGetRefFd_body myArcGetRef_lowered myArcGetRef_inst
    rfl rfl rfl rfl rfl rfl
    myArcGetRef_notSpec_3 rfl myArcGetRef_res_3
    myArcGetRef_notSpec_4 myArcGetRef_res_4_in myArcGetRef_res_4_ru
    myArcGetRef_res_5_u64 myArcGetRef_res_5_ru
    dq pl aid ptr cap γ q data

theorem arc_opLowers_moveTupleFieldLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {n idx : Nat} {sty ty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr}
    (hspec : isSpecialSingleFieldTy krate sty = false)
    (hnone : packedSubsliceInfoAny? krate
      { kind := .Projection { kind := .Local n, ty := sty } (.Field none idx), ty := ty } = none)
    (hop : OperandLowers krate 8 bundle
      (.Move { kind := .Projection { kind := .Local n, ty := sty } (.Field none idx), ty := ty }) mOp) :
    mOp = .Load (.Field (.Local n) idx) := by
  dsimp only [OperandLowers, checkOperandLowers] at hop
  rw [checkOperandLowersAux.eq_def] at hop
  dsimp only at hop; rw [hnone] at hop; dsimp only at hop
  cases mOp with
  | Load mp =>
    obtain ⟨sub, rfl, hsub⟩ := arc_placeLowersAux_fieldNone hspec hop
    rw [arc_placeLowersAux_local hsub]
  | _ => cases hop

private theorem arc_u64_abiCompat : checkAbiCompatibility arcU64Ty arcU64Ty = .ret true := by cbv

private theorem arc_tupleU64Bool_abiCompat :
    checkAbiCompatibility arcTupleU64BoolTy arcTupleU64BoolTy = .ret true := by cbv

/-- Reusable 3-statement step for Charon's checked `u64` addition (`add_with_overflow` + `Assert(!ov)` + `_dst := _ov.0`). -/
theorem arc_step_checkedAddU64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {ovLoc aLoc bLoc dstLoc : Nat} {ovTy aTy bTy bBoolTy f0Ty dstTy : MiniRust.LLBC.Ty}
    {fp : MiniRust.LLBC.FnPtr} {onUnw1 onUnw2 : MiniRust.LLBC.Block}
    {onFailUb withRetag : Bool} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {va vb : UInt64} (hnoov : va.toNat + vb.toNat < 2 ^ 64)
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular fp,
               args := [.Copy { kind := .Local aLoc, ty := aTy }, .Copy { kind := .Local bLoc, ty := bTy }] }
         { kind := .Local ovLoc, ty := ovTy } onUnw1 ::
       .Assert { cond := .Move { kind := .Projection { kind := .Local ovLoc, ty := ovTy } (.Field none 1), ty := bBoolTy },
                 expected := false, onFailureIsUb := onFailUb } onUnw2 ::
       .Assign { kind := .Local dstLoc, ty := dstTy }
         (.Use (.Move { kind := .Projection { kind := .Local ovLoc, ty := ovTy } (.Field none 0), ty := f0Ty }) withRetag) ::
       rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8) (htbl : ctx.tbl = arcProgTbl)
    (hspec_ov : isSpecialSingleFieldTy arcCrate ovTy = false)
    (hnot_packed : placePackedMinAlignAny? arcCrate { kind := .Local ovLoc, ty := ovTy } = none)
    (hnone_f1 : packedSubsliceInfoAny? arcCrate
      { kind := .Projection { kind := .Local ovLoc, ty := ovTy } (.Field none 1), ty := bBoolTy } = none)
    (hnone_f0 : packedSubsliceInfoAny? arcCrate
      { kind := .Projection { kind := .Local ovLoc, ty := ovTy } (.Field none 0), ty := f0Ty } = none)
    (hno_retag_dst : (withRetag && !tyDefinitelyNoRetag arcCrate dstTy) = false)
    (hdir : RegularDirectCall ctx fp)
    (hno_c : checkCallRegularAbi arcCrate fp .C = false)
    (hcallee : checkAllMatchingFnPtrsInstTo arcCrate arcProgBundle arcProgTbl ctx.κ.monoEnv fp addOverflowU64Name = true)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hmfn_ov : ctx.mfn.locals.get ⟨mkName ovLoc⟩ = some arcTupleU64BoolTy)
    (hmfn_a : ctx.mfn.locals.get ⟨mkName aLoc⟩ = some arcU64Ty)
    (hmfn_b : ctx.mfn.locals.get ⟨mkName bLoc⟩ = some arcU64Ty)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dstLoc⟩ = some arcU64Ty)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn_fr : fr.func = ctx.mfn)
    (id_ov : AllocId) (ba_ov : Address) (hget_ov : fr.locals.get ⟨mkName ovLoc⟩ = some ⟨ba_ov, some (id_ov, ())⟩)
    (hpos_ov : 0 < ba_ov) (hal_ov : arcAl8.isAligned ba_ov = true)
    (hinb_ov16 : SpecInt.inBounds (ba_ov + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (id_a : AllocId) (ba_a : Address) (hget_a : fr.locals.get ⟨mkName aLoc⟩ = some ⟨ba_a, some (id_a, ())⟩)
    (id_b : AllocId) (ba_b : Address) (hget_b : fr.locals.get ⟨mkName bLoc⟩ = some ⟨ba_b, some (id_b, ())⟩)
    (id_d : AllocId) (ba_d : Address) (hget_d : fr.locals.get ⟨mkName dstLoc⟩ = some ⟨ba_d, some (id_d, ())⟩) :
    alloc_info (T := X86_64) id_ov .Stack ba_ov arcSz16 arcAl8 -∗
    alloc_info (T := X86_64) id_a .Stack ba_a arcSz8 arcAl8 -∗
    alloc_info (T := X86_64) id_b .Stack ba_b arcSz8 arcAl8 -∗
    alloc_info (T := X86_64) id_d .Stack ba_d arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_ov ba_ov) (.own 1) arcTupleU64BoolTy -∗
    live_place_pts X86_64 pc.env (stackPlace id_a ba_a) (.own 1) (.Int (Int.ofNat va.toNat)) arcU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_b ba_b) (.own 1) (.Int (Int.ofNat vb.toNat)) arcU64Ty -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcU64Ty -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_ov ba_ov) (.own 1)
        (.Tuple [.Int (Int.ofNat (va.toNat + vb.toNat)), .Bool false]) arcTupleU64BoolTy -∗
      live_place_pts X86_64 pc.env (stackPlace id_a ba_a) (.own 1) (.Int (Int.ofNat va.toNat)) arcU64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_b ba_b) (.own 1) (.Int (Int.ofNat vb.toNat)) arcU64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Int (Int.ofNat (va.toNat + vb.toNat))) arcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hinfo_ov #Hinfo_a #Hinfo_b #Hinfo_d Hun_ov Hp_a Hp_b Hun_d Hcont
  have hadd_get : pc.env.prog.functions.get addOverflowU64Name = some addOverflowU64Mfn := by rw [hpc]; rfl
  have hadd_wf_vsz := function_wf_of_initOk arcMonoProg_initOk (rfl : arcMonoProg.functions.get addOverflowU64Name = some addOverflowU64Mfn)
  let afterCallStmts : List MiniRust.LLBC.Statement :=
    .Assert { cond := .Move { kind := .Projection { kind := .Local ovLoc, ty := ovTy } (.Field none 1), ty := bBoolTy },
              expected := false, onFailureIsUb := onFailUb } onUnw2 ::
    .Assign { kind := .Local dstLoc, ty := dstTy }
      (.Use (.Move { kind := .Projection { kind := .Local ovLoc, ty := ovTy } (.Field none 0), ty := f0Ty }) withRetag) ::
    rest
  let K_call : IProp GF := iprop(
    live_place_pts X86_64 pc.env (stackPlace id_ov ba_ov) (.own 1)
        (.Tuple [.Int (Int.ofNat (va.toNat + vb.toNat)), .Bool false]) arcTupleU64BoolTy -∗
      live_place_pts X86_64 pc.env (stackPlace id_a ba_a) (.own 1) (.Int (Int.ofNat va.toNat)) arcU64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_b ba_b) (.own 1) (.Int (Int.ofNat vb.toNat)) arcU64Ty -∗
      ∀ st1 : AstState X86_64 ctx ci afterCallStmts,
        ⌜Thread.SameRuntime st.th st1.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask afterCallStmts post st1)
  let P_call : IProp GF := iprop(
    alloc_info (T := X86_64) id_a .Stack ba_a arcSz8 arcAl8 ∗
    alloc_info (T := X86_64) id_b .Stack ba_b arcSz8 arcAl8 ∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_ov ba_ov) (.own 1) arcTupleU64BoolTy ∗
    live_place_pts X86_64 pc.env (stackPlace id_a ba_a) (.own 1) (.Int (Int.ofNat va.toNat)) arcU64Ty ∗
    live_place_pts X86_64 pc.env (stackPlace id_b ba_b) (.own 1) (.Int (Int.ofNat vb.toNat)) arcU64Ty ∗
    K_call)
  -- 1. Call _ov := add_with_overflow<u64>(Copy _a, Copy _b)
  iapply (last_call_lfn_local_uninit (lid := ovLoc) rfl (hk ▸ hnot_packed)
    arcTupleU64BoolTy ⟨ba_ov, some (id_ov, ())⟩ hmfn_ov (arc_tupleU64Bool_wf _) arc_tupleU64Bool_noSafePtrs
    ⟨fr, by rw [hst]; simp, hget_ov⟩
    fp rfl hdir
    (fun callee fnName hfp hci => by
      rw [hk, hp, hbdl] at hfp; rw [hbdl, hpc, htbl] at hci
      rw [calleeInst_of_fnPtrLowers_check hcallee hfp hci]
      exact hfn_dom addOverflowU64Name addOverflowU64Mfn hadd_get)
    (addOverflowSpec va vb) P_call)
  · iintro ⟨#Hinfo_a', #Hinfo_b', Hun_ov, Hp_a, Hp_b, Hk⟩ %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
    rw [hk, hp, hbdl] at hfp hcargs; rw [hbdl, hpc, htbl] at hci hargs_i
    have hfn_eq : fnName = addOverflowU64Name := calleeInst_of_fnPtrLowers_check hcallee hfp hci
    subst hfn_eq; rw [hadd_get] at hfn_p; injection hfn_p with hcf; subst hcf
    have hcc_eq : cc = .Rust := by
      cases cc with | Rust => rfl | C => exfalso; rw [hk, hno_c] at habi; cases habi
    subst hcc_eq
    rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
    rcases hcargs with ⟨hca1, hca2⟩
    cases ca1 with
    | InPlace _ => exfalso; dsimp only [checkCallArgLowers] at hca1; cases hca1
    | ByValue pv1 =>
      cases ca2 with
      | InPlace _ => exfalso; dsimp only [checkCallArgLowers] at hca2; cases hca2
      | ByValue pv2 =>
        dsimp only [checkCallArgLowers] at hca1 hca2
        rw [arc_opLowers_copyLocal hca1, arc_opLowers_copyLocal hca2] at hargs_i
        cases hargs_i with
        | cons ha1 hrest =>
          cases hrest with
          | cons ha2 hnil =>
            cases hnil with
            | nil =>
              cases ha1 with
              | byValue _ mv1 hvi1 =>
                cases ha2 with
                | byValue _ mv2 hvi2 =>
                  rw [arc_valueInst_loadLocal hvi1, arc_valueInst_loadLocal hvi2]
                  isplitr; · iapply (addOverflowU64Mfn_lfn_spec pc hpc TermPost va vb)
                  isplitl [Hun_ov]; · (dsimp only [stackPlace]; iexact Hun_ov)
                  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
                  ihave #Hlp_a := arc_localPlace_of_allocInfo fr aLoc id_a ba_a arcU64Ty arcSz8 arcAl8 (by rw [hfn_fr]; exact hmfn_a) hget_a $$ Hinfo_a'
                  ihave #Hlp_b := arc_localPlace_of_allocInfo fr bLoc id_b ba_b arcU64Ty arcSz8 arcAl8 (by rw [hfn_fr]; exact hmfn_b) hget_b $$ Hinfo_b'
                  ihave Hla := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
                    st.th fr aLoc id_a ba_a arcU64Ty arcSz8 arcAl8 (.own 1) (.Int (Int.ofNat va.toNat)) hcur (arc_u64_wf _) arc_u64_noSafePtrs $$ Hlp_a Hp_a
                  ihave Hlb := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
                    st.th fr bLoc id_b ba_b arcU64Ty arcSz8 arcAl8 (.own 1) (.Int (Int.ofNat vb.toNat)) hcur (arc_u64_wf _) arc_u64_noSafePtrs $$ Hlp_b Hp_b
                  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ _ _
                    iprop(LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
                        (.Load (.Local ⟨mkName aLoc⟩))
                        (fun v1 t1 => iprop(⌜v1 = .Int (Int.ofNat va.toNat) ∧ t1 = arcU64Ty⌝ ∗
                          live_place_pts X86_64 pc.env (stackPlace id_a ba_a) (.own 1) (.Int (Int.ofNat va.toNat)) arcU64Ty)) ∗
                      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
                        (.Load (.Local ⟨mkName bLoc⟩))
                        (fun v2 t2 => iprop(⌜v2 = .Int (Int.ofNat vb.toNat) ∧ t2 = arcU64Ty⌝ ∗
                          live_place_pts X86_64 pc.env (stackPlace id_b ba_b) (.own 1) (.Int (Int.ofNat vb.toNat)) arcU64Ty)) ∗ K_call) ?_)
                  · iintro ⟨Hla, Hlb, Hk⟩
                    iapply larg_byValue
                    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hlb Hk] Hla
                    iintro %v1 %t1 ⟨⟨%hv1, %ht1⟩, Hp_a⟩; subst hv1 ht1
                    iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ _ _
                      iprop(LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
                          (.Load (.Local ⟨mkName bLoc⟩))
                          (fun v2 t2 => iprop(⌜v2 = .Int (Int.ofNat vb.toNat) ∧ t2 = arcU64Ty⌝ ∗
                            live_place_pts X86_64 pc.env (stackPlace id_b ba_b) (.own 1) (.Int (Int.ofNat vb.toNat)) arcU64Ty)) ∗
                        live_place_pts X86_64 pc.env (stackPlace id_a ba_a) (.own 1) (.Int (Int.ofNat va.toNat)) arcU64Ty ∗ K_call) ?_)
                    · iintro ⟨Hlb, Hp_a, Hk⟩
                      iapply larg_byValue
                      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp_a Hk] Hlb
                      iintro %v2 %t2 ⟨⟨%hv2, %ht2⟩, Hp_b⟩; subst hv2 ht2
                      ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; { itrivial }
                      iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$ [Hp_a Hp_b Hk] Hnil
                      iintro %vs %hvs; subst hvs
                      isplitr
                      · ipureintro
                        refine ⟨hpc ▸ hadd_wf_vsz.1, hadd_wf_vsz.2, rfl, rfl, arc_tupleU64Bool_abiCompat, rfl, ?_⟩
                        intro loc cval cty hmem_a
                        change (loc, cval, cty) ∈ [(⟨mkName 1⟩, .Int (Int.ofNat va.toNat), arcU64Ty), (⟨mkName 2⟩, .Int (Int.ofNat vb.toNat), arcU64Ty)] at hmem_a
                        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hmem_a
                        rcases hmem_a with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨arcU64Ty, rfl, arc_u64_abiCompat, arc_u64_wf _⟩
                      isplitr; · (dsimp only [listSep]; isplitr; { iapply arc_u64_val_valid }; isplitr; { iapply arc_u64_val_valid }; itrivial)
                      isplitr; · (iunfold addOverflowSpec; ipureintro; rfl)
                      iintro %rv Hpost Hp_ov %st1 %hsr1
                      iunfold addOverflowSpec at Hpost; icases Hpost with %hrv
                      have hraw_eq : Int.ofNat va.toNat + Int.ofNat vb.toNat = Int.ofNat (va.toNat + vb.toNat) := by
                        simp only [Int.ofNat_eq_natCast, Int.natCast_add]
                      rw [hraw_eq, arc_u64_bringInBounds_of_lt hnoov, arc_u64_canRepresent_of_lt hnoov] at hrv
                      subst hrv
                      irevert Hp_ov; simp only [Bool.not_true]; rw [arc_stackPlace_widen_eq]; iintro Hp_ov
                      iunfold K_call at Hk
                      iapply Hk $$ Hp_ov Hp_a Hp_b %st1 []; ipureintro; exact hsr1
                    · iframe Hlb Hp_a Hk
                  · iframe Hla Hlb Hk
  · inext
    dsimp only [P_call]
    isplitr; { iexact Hinfo_a }
    isplitr; { iexact Hinfo_b }
    isplitl [Hun_ov]; { iexact Hun_ov }
    isplitl [Hp_a]; { iexact Hp_a }
    isplitl [Hp_b]; { iexact Hp_b }
    iintro Hp_ov Hp_a Hp_b %st1 %hsr1
    obtain ⟨fr1, hst1, hfn1, hloc1⟩ := arc_sameRuntime_frame hsr1 hst
    -- Split `Hp_ov` into field 0 (`u64` at offset `0`) and field 1 (`bool` at offset `8`)
    have hal_tup : ∀ f ∈ ([({ raw := 0 }, arcU64Ty), ({ raw := 8 }, .Bool)] : List (Offset × MiniRust.Ty)),
        ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) →
          fal.isAligned ((stackPlace id_ov ba_ov).ptr.thin_pointer.addr + f.1.bytes) = true := by
      intro f hf fsz fal hfl
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
      rcases hf with rfl | rfl
      · rw [arc_u64_layout] at hfl; cases hfl
        dsimp only [stackPlace, ThinPointer.widen]
        simpa [Size.bytes] using hal_ov
      · rw [arc_bool_layout] at hfl; cases hfl
        dsimp only [arcAl1, Align.isAligned, Align.bytes]
        have h1 : Int.ofNat ({ log2 := 0 } : Align).bytesNat = 1 := rfl
        rw [h1]
        show ((_ : Int) % 1 == 0) = true
        rw [Int.emod_one]; rfl
    iunfold arcTupleU64BoolTy at Hp_ov
    icases (live_place_pts_tuple_split pc.env (stackPlace id_ov ba_ov) (.own 1)
      [.Int (Int.ofNat (va.toNat + vb.toNat)), .Bool false]
      [({ raw := 0 }, arcU64Ty), ({ raw := 8 }, .Bool)]
      { «end» := arcSz16, align := arcAl8, packed_align := none }
      (arc_tupleU64Bool_wf _) hal_tup).mp $$ Hp_ov with ⟨%id_ov2, %off_ov2, Hmeta_ov, %_, Hfs_ov, Hpad_ov⟩
    icases BigSepL2.bigSepL2_cons.mp $$ Hfs_ov with ⟨Hp_f0, Hfs_ov1⟩
    icases BigSepL2.bigSepL2_cons.mp $$ Hfs_ov1 with ⟨Hp_f1, _Hnil⟩
    have hoff0_ov : placeOffset (stackPlace id_ov ba_ov) { raw := 0 } = stackPlace id_ov ba_ov := by
      simp [placeOffset, stackPlace, ThinPointer.widen, Size.bytes]
    irevert Hp_f0; rw [hoff0_ov]; iintro Hp_f0
    have hinb_ov_all : alloc_info (T := X86_64) id_ov .Stack ba_ov arcSz16 arcAl8 ⊢@{IProp GF}
        live_place_inbounds X86_64 (stackPlace id_ov ba_ov) arcSz16 := by
      iintro #Hinfo
      unfold live_place_inbounds
      simp only [(by decide : ¬ (arcSz16.bytesNat = 0)), ↓reduceIte]
      iexists id_ov, .Stack, ba_ov, arcSz16, arcAl8
      isplitr
      · ipureintro
        have hp1 : 0 ≤ (stackPlace id_ov ba_ov).ptr.thin_pointer.addr - ba_ov := by
          dsimp only [stackPlace, ThinPointer.widen]; rw [Int.sub_self]; decide
        have hp2 : (stackPlace id_ov ba_ov).ptr.thin_pointer.addr - ba_ov + arcSz16.bytes ≤ arcSz16.bytes := by
          dsimp only [stackPlace, ThinPointer.widen]; rw [Int.sub_self, Int.zero_add]; exact Int.le_refl _
        exact ⟨rfl, hp1, hp2⟩
      · iexact Hinfo
    ihave #Hinb_ov16 := hinb_ov_all $$ Hinfo_ov
    ihave #Hinb_ov8 := live_place_inbounds_offset (T := X86_64) (GF := GF)
      (stackPlace id_ov ba_ov) arcSz16 Size.ZERO arcSz8 (by decide) $$ Hinb_ov16
    have hinb_ov8_ent : live_place_inbounds (GF := GF) X86_64 (placeOffset (stackPlace id_ov ba_ov) Size.ZERO) arcSz8 ⊢
        live_place_inbounds (GF := GF) X86_64 (stackPlace id_ov ba_ov) arcSz8 := by
      rw [show placeOffset (stackPlace id_ov ba_ov) Size.ZERO = stackPlace id_ov ba_ov from hoff0_ov]
    ihave #Hinb_ov8_zero := hinb_ov8_ent $$ Hinb_ov8
    have hinb_ov8_u : SpecInt.inBounds (ba_ov + 8) .Unsigned (Target.ptrSize X86_64) = true := by
      have h1 := (specInt_inBounds_unsigned_iff (by decide : (Target.ptrSize X86_64).raw > 0)).mp hinb_ov16
      apply (specInt_inBounds_unsigned_iff (by decide : (Target.ptrSize X86_64).raw > 0)).mpr
      have hpos_int : (0 : Int) < ba_ov := hpos_ov
      dsimp only [Address] at h1 ⊢
      omega
    have hinb_ov0_u : SpecInt.inBounds ba_ov .Unsigned (Target.ptrSize X86_64) = true :=
      arc_inBounds_u64_of_plus_pos (by decide) hinb_ov16 hpos_ov
    -- 2. Assert(Move(_ov.1) == false)
    last_assert
    iintro %mCond %mmCond %⟨hcond_l, hcond_i⟩
    rw [hk, hp, hbdl] at hcond_l; rw [hbdl, hpc, htbl] at hcond_i
    rw [arc_opLowers_moveTupleFieldLocal hspec_ov hnone_f1 hcond_l] at hcond_i
    have hmmCond : mmCond = .Load (.Field (.Local ⟨mkName ovLoc⟩) 1) := by
      cases hcond_i with
      | load _ mp hpi =>
        cases hpi with
        | field _ _ mRoot hpiR => rw [arc_placeInst_local hpiR]; rfl
    subst hmmCond
    have hcur1 : st1.th.curFrame = .ret fr1 := by rw [hst1]; exact Thread.curFrame_append_singleton ..
    ihave #Hlp_ov1 := arc_localPlace_of_allocInfo fr1 ovLoc id_ov ba_ov arcTupleU64BoolTy arcSz16 arcAl8
      (by rw [hfn1, hfn_fr]; exact hmfn_ov) (by rw [hloc1]; exact hget_ov) $$ Hinfo_ov
    ihave Hpl_ov1 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st1.th fr1 ovLoc id_ov ba_ov
      arcTupleU64BoolTy arcSz16 arcAl8 hcur1 $$ Hlp_ov1
    have Hld_f1 : iprop(
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st1.th
          (.Local ⟨mkName ovLoc⟩) (fun p ty => iprop(⌜p = stackPlace id_ov ba_ov ∧ ty = arcTupleU64BoolTy⌝)) ∗
        live_place_inbounds X86_64 (stackPlace id_ov ba_ov) arcSz8 ∗
        live_place_pts X86_64 pc.env (stackPlace id_ov ba_ov) (.own 1) (.Int (Int.ofNat (va.toNat + vb.toNat))) arcU64Ty ∗
        live_place_pts X86_64 pc.env (placeOffset (stackPlace id_ov ba_ov) { raw := 8 }) (.own 1) (.Bool false) .Bool) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st1.th
          (.Load (.Field (.Local ⟨mkName ovLoc⟩) 1))
          (fun vr tyr => iprop(⌜vr = .Bool false ∧ tyr = .Bool⌝ ∗
            live_place_pts X86_64 pc.env (stackPlace id_ov ba_ov) (.own 1) (.Int (Int.ofNat (va.toNat + vb.toNat))) arcU64Ty ∗
            live_place_pts X86_64 pc.env (placeOffset (stackPlace id_ov ba_ov) { raw := 8 }) (.own 1) (.Bool false) .Bool)) := by
      refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st1.th _ _ _ ?_
      refine lplace_field_sized ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st1.th _ 1 _ _ ?_
      iintro ⟨Hpl_ov, #Hinb8, Hp_f0, Hp_f1⟩
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp_f0 Hp_f1] Hpl_ov
      iintro %pov %tov ⟨%hpov, %htov⟩; subst hpov htov
      icases ptr_inbounds_alive_of_live_place_pts_sized pc.env (stackPlace id_ov ba_ov) (.own 1)
        (.Int (Int.ofNat (va.toNat + vb.toNat))) arcU64Ty arcSz8 arcAl8 arc_u64_layout $$ [Hp_f0] with ⟨%dq_f0, Hpi8, Hclose_f0⟩
      · iframe Hp_f0 Hinb8
      irevert Hpi8 Hclose_f0; dsimp only [arcSz8, Size.fromBytesConst]; iintro Hpi8 Hclose_f0
      iexists [({ raw := 0 }, arcU64Ty), ({ raw := 8 }, .Bool)],
        { «end» := arcSz16, align := arcAl8, packed_align := none }, none,
        ({ raw := 8 } : Offset), .Bool, (.Sized arcSz16 arcAl8), arcSz16, arcSz1, arcAl1, dq_f0
      isplitr
      · ipureintro
        exact ⟨rfl, by decide, by decide, rfl,
          Ty.layout_eq_ret_of_layout? X86_64 arcTupleU64BoolTy (.Sized arcSz16 arcAl8) arc_tupleU64Bool_layout,
          rfl, by change (8 : Nat) ≤ 16; decide,
          Ty.layout_eq_ret_of_layout? X86_64 .Bool (.Sized arcSz1 arcAl1) arc_bool_layout,
          by decide, hinb_ov8_u⟩
      isplitl [Hpi8]; { iexact Hpi8 }
      iintro Hpi8'
      ihave Hp_f0 := Hclose_f0 $$ Hpi8'
      iexists (.own 1), (.Bool false)
      isplitr; { ipureintro; exact ⟨arc_bool_wf _, arc_bool_noSafePtrs⟩ }
      isplitl [Hp_f1]; { iexact Hp_f1 }
      iintro Hp_f1; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iframe Hp_f0 Hp_f1
    ihave Hlf1 := Hld_f1 $$ [Hpl_ov1 Hp_f0 Hp_f1]; { iframe Hpl_ov1 Hinb_ov8_zero Hp_f0 Hp_f1 }
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [Hmeta_ov Hpad_ov Hp_a Hp_b Hun_d Hcont] Hlf1
    iintro %vb1 %tb1 ⟨⟨%hvb1, %htb1⟩, Hp_f0, Hp_f1⟩; subst hvb1 htb1
    iexists false; isplitr; { ipureintro; exact ⟨rfl, rfl, rfl⟩ }
    iintro %st2 %hsr2
    obtain ⟨fr2, hst2, hfn2, hloc2⟩ := arc_sameRuntime_frame (hsr1.trans hsr2) hst
    -- 3. _dst := Move(_ov.0)
    last_assign_uninit
    iintro %mDd %mRd %mmDd %mmRd %⟨hpld, hrld, hpid, hvid⟩
    rw [hk, hp, hbdl] at hpld hrld; rw [hbdl, hpc, htbl] at hpid hvid
    rw [arc_placeLowers_local hpld] at hpid; rw [arc_placeInst_local hpid]
    rw [arc_opLowers_moveTupleFieldLocal hspec_ov hnone_f0 (arc_rvalueLowers_use hrld)] at hvid
    have hmmRd : mmRd = .Load (.Field (.Local ⟨mkName ovLoc⟩) 0) := by
      cases hvid with
      | load _ mp hpi =>
        cases hpi with
        | field _ _ mRoot hpiR => rw [arc_placeInst_local hpiR]; rfl
    subst hmmRd
    have hcur2 : st2.th.curFrame = .ret fr2 := by rw [hst2]; exact Thread.curFrame_append_singleton ..
    ihave #Hlp_d2 := arc_localPlace_of_allocInfo fr2 dstLoc id_d ba_d arcU64Ty arcSz8 arcAl8
      (by rw [hfn2, hfn_fr]; exact hmfn_dst) (by rw [hloc2]; exact hget_d) $$ Hinfo_d
    ihave #Hlp_ov2 := arc_localPlace_of_allocInfo fr2 ovLoc id_ov ba_ov arcTupleU64BoolTy arcSz16 arcAl8
      (by rw [hfn2, hfn_fr]; exact hmfn_ov) (by rw [hloc2]; exact hget_ov) $$ Hinfo_ov
    ihave Hpl_d2 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st2.th fr2 dstLoc id_d ba_d
      arcU64Ty arcSz8 arcAl8 hcur2 $$ Hlp_d2
    ihave Hpl_ov2 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st2.th fr2 ovLoc id_ov ba_ov
      arcTupleU64BoolTy arcSz16 arcAl8 hcur2 $$ Hlp_ov2
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [Hun_d Hp_f0 Hp_f1 Hmeta_ov Hpad_ov Hp_a Hp_b Hpl_ov2 Hcont] Hpl_d2
    iintro %pdd %tydd ⟨%hpdd, %htydd⟩; subst hpdd htydd
    have Hld_f0 : iprop(
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st2.th
          (.Local ⟨mkName ovLoc⟩) (fun p ty => iprop(⌜p = stackPlace id_ov ba_ov ∧ ty = arcTupleU64BoolTy⌝)) ∗
        live_place_pts X86_64 pc.env (stackPlace id_ov ba_ov) (.own 1) (.Int (Int.ofNat (va.toNat + vb.toNat))) arcU64Ty) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st2.th
          (.Load (.Field (.Local ⟨mkName ovLoc⟩) 0))
          (fun vr tyr => iprop(⌜vr = .Int (Int.ofNat (va.toNat + vb.toNat)) ∧ tyr = arcU64Ty⌝ ∗
            live_place_pts X86_64 pc.env (stackPlace id_ov ba_ov) (.own 1) (.Int (Int.ofNat (va.toNat + vb.toNat))) arcU64Ty)) := by
      refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st2.th _ _ _ ?_
      refine lplace_field_sized ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st2.th _ 0 _ _ ?_
      iintro ⟨Hpl_ov, Hp_f0⟩
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp_f0] Hpl_ov
      iintro %pov %tov ⟨%hpov, %htov⟩; subst hpov htov
      iexists [({ raw := 0 }, arcU64Ty), ({ raw := 8 }, .Bool)],
        { «end» := arcSz16, align := arcAl8, packed_align := none }, none,
        ({ raw := 0 } : Offset), arcU64Ty, (.Sized arcSz16 arcAl8), arcSz16, arcSz8, arcAl8, (.own 1)
      isplitr
      · ipureintro
        exact ⟨rfl, by decide, by decide, rfl,
          Ty.layout_eq_ret_of_layout? X86_64 arcTupleU64BoolTy (.Sized arcSz16 arcAl8) arc_tupleU64Bool_layout,
          rfl, by change (0 : Nat) ≤ 16; decide,
          Ty.layout_eq_ret_of_layout? X86_64 arcU64Ty (.Sized arcSz8 arcAl8) arc_u64_layout,
          by decide, by simpa [stackPlace, ThinPointer.widen, Size.bytes] using hinb_ov0_u⟩
      isplitr; { unfold ptr_inbounds_alive; simp [Size.bytes]; itrivial }
      iintro _; rw [hoff0_ov]
      iexists (.own 1), (.Int (Int.ofNat (va.toNat + vb.toNat)))
      isplitr; { ipureintro; exact ⟨arc_u64_wf _, arc_u64_noSafePtrs⟩ }
      isplitl [Hp_f0]; { iexact Hp_f0 }
      iintro Hp_f0; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iexact Hp_f0
    ihave Hlf0 := Hld_f0 $$ [Hpl_ov2 Hp_f0]; { iframe Hpl_ov2 Hp_f0 }
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [Hun_d Hp_f1 Hmeta_ov Hpad_ov Hp_a Hp_b Hcont] Hlf0
    iintro %vrd %tyrd ⟨⟨%hvrd, %htyrd⟩, Hp_f0⟩; subst hvrd htyrd
    isplitr; { ipureintro; exact ⟨rfl, arc_widePtrWf, arc_u64_wf _⟩ }
    isplitl [Hun_d]; { dsimp only [stackPlace]; iexact Hun_d }
    isplitr; { unfold val_valid arcU64Ty; ipureintro; exact arc_u64_canRepresent_of_lt hnoov }
    rw [hk, show rvalueNeedsRetag (.Use (.Move { kind := .Projection { kind := .Local ovLoc, ty := ovTy } (.Field none 0), ty := f0Ty }) withRetag) = withRetag from rfl,
      hno_retag_dst]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Hp_d %st3 %hsr3
    -- Re-fold `Hp_ov`
    ihave Hp_ov := (live_place_pts_tuple_split pc.env (stackPlace id_ov ba_ov) (.own 1)
      [.Int (Int.ofNat (va.toNat + vb.toNat)), .Bool false]
      [({ raw := 0 }, arcU64Ty), ({ raw := 8 }, .Bool)]
      { «end» := arcSz16, align := arcAl8, packed_align := none }
      (arc_tupleU64Bool_wf _) hal_tup).mpr $$ [Hmeta_ov Hp_f0 Hp_f1 Hpad_ov]
    · iexists id_ov2, off_ov2
      isplitl [Hmeta_ov]; { iexact Hmeta_ov }
      isplitr; { ipureintro; rfl }
      isplitl [Hp_f0 Hp_f1]
      · iapply BigSepL2.bigSepL2_cons.mpr; isplitl [Hp_f0]; { rw [hoff0_ov]; iexact Hp_f0 }
        iapply BigSepL2.bigSepL2_cons.mpr; isplitl [Hp_f1]; { iexact Hp_f1 }
        iapply BigSepL2.bigSepL2_nil.mpr; itrivial
      · iexact Hpad_ov
    have htup_ov_eq : MiniRust.Ty.Tuple [({ raw := 0 }, arcU64Ty), ({ raw := 8 }, .Bool)]
        { «end» := arcSz16, align := arcAl8, packed_align := none } none = arcTupleU64BoolTy := rfl
    irevert Hp_ov; rw [htup_ov_eq]; iintro Hp_ov
    irevert Hp_d; dsimp only [stackPlace]; iintro Hp_d
    iapply Hcont $$ Hp_ov Hp_a Hp_b Hp_d %st3 []
    ipureintro; exact (hsr1.trans hsr2).trans hsr3

end ArcInnerBridgeAndGetRef


end LLBC.Showcases.UnsafeCellAndArcImported
