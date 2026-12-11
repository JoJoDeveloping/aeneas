/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MiniRust Contributors
-/

import Proofs.LLBC.Showcases.GenericsAndContainersDefs

/-!
# Showcase #3 Companion: `Box<u64>` Stdlib/DropGlue Shims & `box_add` (`containers.llbc`)

Verifies:
1. **`PromotedCache` Static Cache Invariant (`gcStaticCacheInv` & `gcStaticCacheInv_alloc`) and
   `containersMainTbl`**:
   - Resolves `Box::<u64>::new` (`boxNewU64RealName = ⟨mkName 7⟩`, `boxNewU64RealMfn`) in
     `containersMonoProg` and exports `containersMainTbl` extending `containersTbl` with `boxNewU64Key`.
   - Allocates `gcStaticCacheInv env` from `containersMonoProg.globals.entries`.
2. **Concrete `containersMonoProg` Stdlib / DropGlue Shims for `Box<u64>`**:
   - `boxNewU64Spec`, `boxNewU64RealMfn_live_fn_spec`, and `boxNewU64RealMfn_lfn_spec`
     (`Box::<u64>::new`).
   - `boxDropGlueU64Spec`, `boxDropGlueU64Mfn_live_fn_spec`, and `boxDropGlueU64Mfn_lfn_spec`
     (`Box<u64>` drop glue).
3. **User Rust Function `box_add(a: Box<u64>, b: Box<u64>) -> u64` (`fun[3]`)**:
   - `boxAddSpec` and `boxAdd_lfn_spec`, verified **100% on the structured LLBC AST** via `LAstWP`
     (`gc_let_ctx`, `last_enter`, `last_assign_boxDerefTransmute'`, `intWithOverflowMfn_lfn_spec`,
     `last_assert'`, `last_drop_precise_call_live` with `boxDropGlueU64Mfn_live_fn_spec`, and
     `last_return_entry`).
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

theorem gc_get_eq_some_getD {α : Type} {o : Option α} {d : α}
    (h : o.isSome = true) : o = some (o.getD d) := by
  cases hb : o with
  | none => rw [hb] at h; cases h
  | some _ => rfl

def gcOptBbEq2 (o : Option BasicBlock) (bb : BasicBlock) : Bool :=
  match o with
  | some b => b.statements == bb.statements && b.terminator == bb.terminator && b.kind == bb.kind
  | none => false

theorem gcOptBbEq2_sound {o : Option BasicBlock} {bb : BasicBlock}
    (h : gcOptBbEq2 o bb = true) : o = some bb := by
  cases o with
  | none => cases h
  | some b =>
    rcases b with ⟨ss, tm, kd⟩; rcases bb with ⟨ss', tm', kd'⟩
    simp only [gcOptBbEq2, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, h.1.2, h.2]

theorem gc_ne_of_beq_false {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a == b) = false) : a ≠ b :=
  fun hab => Bool.false_ne_true (h.symm.trans (beq_iff_eq.mpr hab))

theorem gc_all_compare_ne_gt {xs : List LocalName}
    (h : (xs.all (fun t => compare (ln 2) t != .gt)) = true) :
    ∀ t ∈ xs, compare (ln 2) t ≠ .gt := by
  intro t ht
  exact gc_ne_of_beq_false (by simpa [bne] using List.all_eq_true.mp h t ht)

def gcNodupBool {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && gcNodupBool xs

theorem gc_nodup_of_bool {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, gcNodupBool xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [gcNodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, gc_nodup_of_bool h.2⟩
    have hany : (xs.any (· == x)) = true := List.any_eq_true.mpr ⟨x, hmem, beq_self_eq_true x⟩
    exact Bool.false_ne_true (h.1.symm.trans hany)

macro "gc_fast" : tactic =>
  `(tactic| first
    | (gc_kernel_cbv; done)
    | exact gcOptBbEq2_sound (by gc_kernel_cbv)
    | exact gc_get_eq_some_getD (by gc_kernel_cbv)
    | exact beq_iff_eq.mp (by gc_kernel_cbv)
    | exact Or.inl (beq_iff_eq.mp (by gc_kernel_cbv))
    | exact Or.inr (beq_iff_eq.mp (by gc_kernel_cbv))
    | exact gc_ne_of_beq_false (by gc_kernel_cbv)
    | exact gc_all_compare_ne_gt (by gc_kernel_cbv)
    | exact gc_nodup_of_bool (by gc_kernel_cbv)
    | decide +kernel)

/-! ## Section 1: `containersMainTbl` & `PromotedCache` Invariant (`gcStaticCacheInv`) -/

section BoxCacheAndTables

/-- Concrete `FnName` of `Box::<u64>::new` (`fun[16]`) in `containersMonoProg`. -/
def boxNewU64RealName : FnName := ⟨mkName 7⟩

/-- Concrete `Function` of `Box::<u64>::new` (`fun[16]`) in `containersMonoProg`. -/
noncomputable def boxNewU64RealMfn : Function :=
  (containersMonoProg.functions.get boxNewU64RealName).getD mainMfn

theorem boxNewU64RealName_fnOfKey_full :
    (buildMonoTablesForBundleProg X86_64 (containersSmallLookupBundle containersBundle)
      containersMonoProg).fnOfKey boxNewU64Key = some boxNewU64RealName :=
  beq_iff_eq.mp (by gc_kernel_cbv)

/-- `MonoTables` for `containers::main`, extending `containersTbl` with `boxNewU64Key ↦ boxNewU64RealName`. -/
noncomputable def containersMainTbl : MonoTables :=
  { containersTbl with
    fnOfKey := fun k => if k == boxNewU64Key then some boxNewU64RealName else containersTbl.fnOfKey k }

@[simp] theorem containersMainTbl_fnOfKey_boxNew :
    containersMainTbl.fnOfKey boxNewU64Key = some boxNewU64RealName := by
  simp [containersMainTbl]

def gcCacheN : Namespace := libSyncN .@ "gc_promoted_cache"

/-- Extract all direct `.FnPointer` callees from `func.blocks` in block-entry order. -/
private def gcFnDirectCallees (func : Function) : List FnName :=
  func.blocks.entries.filterMap fun (_, bb) =>
    match bb.terminator with
    | .Call (.Constant (.FnPointer nm) _) .. => some nm
    | _ => none

/-- Extract `(lockName, flagName, retBufName)` directly by syntactic role from a `PromotedCache` outer fn. -/
private def gcOuterLockGlob (func : Function) : Option GlobalName :=
  func.blocks.entries.findSome? fun (_, bb) =>
    match bb.terminator with
    | .Intrinsic _ [(.Constant (.GlobalPointer gp) _), _, _] .. => some gp.name
    | _ => none

private def gcOuterFlagGlob (func : Function) : Option GlobalName :=
  func.blocks.entries.findSome? fun (_, bb) =>
    match bb.terminator with
    | .Intrinsic _ [(.Constant (.GlobalPointer gp) _)] .. => some gp.name
    | _ => none

private def gcOuterBufGlob (func : Function) : Option GlobalName :=
  func.blocks.entries.findSome? fun (_, bb) =>
    bb.statements.findSome? fun
      | .Assign _ (.Load (.Deref (.Constant (.GlobalPointer gp) _) _)) => some gp.name
      | _ => none

private def gcInnerZstTargetGlob (func : Function) : Option GlobalName :=
  func.blocks.entries.findSome? fun (_, bb) =>
    bb.statements.findSome? fun
      | .Assign _ (.AddrOf (.Deref (.Constant (.GlobalPointer gp) _) _) _) => some gp.name
      | _ => none

private noncomputable def boxNewLayoutOuterName : FnName :=
  ((gcFnDirectCallees boxNewU64RealMfn)[0]?).getD mainName
private noncomputable def boxNewLayoutOuterMfn : Function :=
  (containersMonoProg.functions.get boxNewLayoutOuterName).getD mainMfn
private noncomputable def boxNewLayoutInnerName : FnName :=
  ((gcFnDirectCallees boxNewLayoutOuterMfn)[0]?).getD mainName
private noncomputable def boxNewLayoutInnerMfn : Function :=
  (containersMonoProg.functions.get boxNewLayoutInnerName).getD mainMfn

private noncomputable def boxNewUninitName : FnName :=
  ((gcFnDirectCallees boxNewU64RealMfn)[1]?).getD mainName
private noncomputable def boxNewUninitMfn : Function :=
  (containersMonoProg.functions.get boxNewUninitName).getD mainMfn

private noncomputable def zstConstOuterName : FnName :=
  ((gcFnDirectCallees boxNewUninitMfn)[1]?).getD mainName
private noncomputable def zstConstOuterMfn : Function :=
  (containersMonoProg.functions.get zstConstOuterName).getD mainMfn
private noncomputable def zstConstInnerName : FnName :=
  ((gcFnDirectCallees zstConstOuterMfn)[0]?).getD mainName
private noncomputable def zstConstInnerMfn : Function :=
  (containersMonoProg.functions.get zstConstInnerName).getD mainMfn

noncomputable def gcLockGlobName : GlobalName :=
  (gcOuterLockGlob boxNewLayoutOuterMfn).getD ⟨mkName 0⟩
noncomputable def gcLayoutFlagGlobName : GlobalName :=
  (gcOuterFlagGlob boxNewLayoutOuterMfn).getD ⟨mkName 0⟩
noncomputable def gcLayoutBufGlobName : GlobalName :=
  (gcOuterBufGlob boxNewLayoutOuterMfn).getD ⟨mkName 0⟩

noncomputable def gcZstFlagGlobName : GlobalName :=
  (gcOuterFlagGlob zstConstOuterMfn).getD ⟨mkName 0⟩
noncomputable def gcZstBufGlobName : GlobalName :=
  (gcOuterBufGlob zstConstOuterMfn).getD ⟨mkName 0⟩
noncomputable def gcZstTargetGlobName : GlobalName :=
  (gcInnerZstTargetGlob zstConstInnerMfn).getD ⟨mkName 0⟩

noncomputable def gcIsizeMaxFlagGlobName : GlobalName := ⟨mkName 568⟩
noncomputable def gcIsizeMaxBufGlobName : GlobalName := ⟨mkName 567⟩
noncomputable def gcUsizeMaxFlagGlobName : GlobalName := ⟨mkName 570⟩
noncomputable def gcUsizeMaxBufGlobName : GlobalName := ⟨mkName 569⟩

/-- Persistent promoted-cache entry for `SizedTypeProperties::LAYOUT::<u64>` (`size = 8, align = 8`). -/
noncomputable def gcLayoutCacheEntry {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (alId : AllocId) : PromotedCacheEntry GF where
  flagName := gcLayoutFlagGlobName
  retBufName := gcLayoutBufGlobName
  retTy := stdLayoutTy
  InitRes := alloc_alive (T := X86_64) alId .Global ⟨16⟩ (.own 1)
  P := fun rv => iprop(⌜rv = stdLayoutVal 8 8⌝)
  hP_pers := fun _ => inferInstance

/-- Persistent promoted-cache entry for `box_new_uninit::PromotedConst` (`&Global` ZST constant). -/
noncomputable def gcZstCacheEntry {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (alId : AllocId) : PromotedCacheEntry GF where
  flagName := gcZstFlagGlobName
  retBufName := gcZstBufGlobName
  retTy := stdGlobalRefTy
  InitRes := iprop(alloc_alive (T := X86_64) alId .Global ⟨8⟩ (.own 1) ∗
    promotedZstConstInitRes env gcZstTargetGlobName)
  P := promotedZstConstPred env gcZstTargetGlobName
  hP_pers := fun _ => inferInstance

/-- Persistent promoted-cache entry for `isize::MAX` (`9223372036854775807 : isize`). -/
noncomputable def gcIsizeMaxCacheEntry {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (alId : AllocId) : PromotedCacheEntry GF where
  flagName := gcIsizeMaxFlagGlobName
  retBufName := gcIsizeMaxBufGlobName
  retTy := stdI64Ty
  InitRes := alloc_alive (T := X86_64) alId .Global ⟨8⟩ (.own 1)
  P := fun rv => iprop(⌜rv = .Int 9223372036854775807⌝)
  hP_pers := fun _ => inferInstance

/-- Persistent promoted-cache entry for `usize::MAX` (`18446744073709551615 : usize`). -/
noncomputable def gcUsizeMaxCacheEntry {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (alId : AllocId) : PromotedCacheEntry GF where
  flagName := gcUsizeMaxFlagGlobName
  retBufName := gcUsizeMaxBufGlobName
  retTy := u64Ty
  InitRes := alloc_alive (T := X86_64) alId .Global ⟨8⟩ (.own 1)
  P := fun rv => iprop(⌜rv = .Int 18446744073709551615⌝)
  hP_pers := fun _ => inferInstance

/-- Combined persistent `staticInitLockInv` for `containersMonoProg`'s static promoted-constant caches. -/
noncomputable def gcStaticCacheInv {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) : IProp GF :=
  iprop(∃ (idLay idZst idIsize idUsize : AllocId),
    staticInitLockInv X86_64 gcCacheN env gcLockGlobName
      [gcLayoutCacheEntry idLay, gcZstCacheEntry env idZst,
       gcIsizeMaxCacheEntry idIsize, gcUsizeMaxCacheEntry idUsize])

instance instPersistentGcStaticCacheInv {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    Persistent (PROP := IProp GF) (gcStaticCacheInv env) := by
  unfold gcStaticCacheInv; infer_instance

private def gcSimpleGlobEq (a b : GlobalName × Global) : Bool :=
  a.1 == b.1 && a.2.bytes == b.2.bytes && a.2.relocations.isEmpty && b.2.relocations.isEmpty && a.2.align == b.2.align

private theorem gcSimpleGlobEq_eq {a b : GlobalName × Global} (h : gcSimpleGlobEq a b = true) : a = b := by
  rcases a with ⟨an, ab, ar, aa⟩; rcases b with ⟨bn, bb, br, ba⟩
  simp only [gcSimpleGlobEq, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl

private theorem gc_listSep_extract_glob {GF : BundledGFunctors}
    (Φ : GlobalName × Global → IProp GF) :
    ∀ (l : List (GlobalName × Global)) (x : GlobalName × Global),
      (l.any (gcSimpleGlobEq · x)) = true →
      listSep Φ l ⊢@{IProp GF} Φ x ∗ listSep Φ (l.filter (!gcSimpleGlobEq · x))
  | [], _, h => by cases h
  | y :: ys, x, h => by
    dsimp only [listSep, List.filter]
    cases hyx : gcSimpleGlobEq y x
    · have hys : (ys.any (gcSimpleGlobEq · x)) = true := by
        simpa [List.any_cons, hyx] using h
      simp only [Bool.not_false]
      iintro ⟨Hy, Hys⟩
      icases gc_listSep_extract_glob Φ ys x hys $$ Hys with ⟨Hx, Hrest⟩
      dsimp only [listSep]; iframe Hx Hy Hrest
    · rw [gcSimpleGlobEq_eq hyx]
      simp only [Bool.not_true]
      iintro ⟨Hx, Hys⟩
      isplitl [Hx]; · iexact Hx
      clear h hyx
      istop
      induction ys with
      | nil => dsimp only [List.filter, listSep]; exact .rfl
      | cons z zs ih =>
        dsimp only [List.filter, listSep]
        cases gcSimpleGlobEq z x
        · simp only [Bool.not_false, listSep]
          iintro ⟨Hz, Hzs⟩
          isplitl [Hz]
          · iexact Hz
          · iapply ih; iexact Hzs
        · simp only [Bool.not_true]
          iintro ⟨_, Hzs⟩
          iapply ih; iexact Hzs

/-- Allocate `gcStaticCacheInv env` from `containersMonoProg`'s global initializations in `prog_init_resources`. -/
theorem gcStaticCacheInv_alloc {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    listSep (global_init_res X86_64 env) containersMonoProg.globals.entries ⊢@{IProp GF}
      |={⊤}=> gcStaticCacheInv env := by
  let gLock : GlobalName × Global :=
    (gcLockGlobName, { bytes := [some 0], relocations := [], align := Align.ONE })
  let gLayFlag : GlobalName × Global :=
    (gcLayoutFlagGlobName, { bytes := [some 0], relocations := [], align := Align.ONE })
  let gLayBuf : GlobalName × Global :=
    (gcLayoutBufGlobName, { bytes := List.replicate (⟨16⟩ : Size).bytes.toNat none, relocations := [], align := ⟨3⟩ })
  let gZstFlag : GlobalName × Global :=
    (gcZstFlagGlobName, { bytes := [some 0], relocations := [], align := Align.ONE })
  let gZstBuf : GlobalName × Global :=
    (gcZstBufGlobName, { bytes := List.replicate (⟨8⟩ : Size).bytes.toNat none, relocations := [], align := ⟨3⟩ })
  let gZstTgt : GlobalName × Global :=
    (gcZstTargetGlobName, { bytes := List.replicate Size.ZERO.bytes.toNat none, relocations := [], align := Align.ONE })
  let gIsizeFlag : GlobalName × Global :=
    (gcIsizeMaxFlagGlobName, { bytes := [some 0], relocations := [], align := Align.ONE })
  let gIsizeBuf : GlobalName × Global :=
    (gcIsizeMaxBufGlobName, { bytes := List.replicate (⟨8⟩ : Size).bytes.toNat none, relocations := [], align := ⟨3⟩ })
  let gUsizeFlag : GlobalName × Global :=
    (gcUsizeMaxFlagGlobName, { bytes := [some 0], relocations := [], align := Align.ONE })
  let gUsizeBuf : GlobalName × Global :=
    (gcUsizeMaxBufGlobName, { bytes := List.replicate (⟨8⟩ : Size).bytes.toNat none, relocations := [], align := ⟨3⟩ })
  let l0 := containersMonoProg.globals.entries
  let l1 := l0.filter (!gcSimpleGlobEq · gLock)
  let l2 := l1.filter (!gcSimpleGlobEq · gLayFlag)
  let l3 := l2.filter (!gcSimpleGlobEq · gLayBuf)
  let l4 := l3.filter (!gcSimpleGlobEq · gZstFlag)
  let l5 := l4.filter (!gcSimpleGlobEq · gZstBuf)
  let l6 := l5.filter (!gcSimpleGlobEq · gZstTgt)
  let l7 := l6.filter (!gcSimpleGlobEq · gIsizeFlag)
  let l8 := l7.filter (!gcSimpleGlobEq · gIsizeBuf)
  let l9 := l8.filter (!gcSimpleGlobEq · gUsizeFlag)
  iintro Hglobs
  icases gc_listSep_extract_glob (global_init_res X86_64 env) l0 gLock (by decide +kernel) $$ Hglobs with ⟨Hlock, Hl1⟩
  icases gc_listSep_extract_glob (global_init_res X86_64 env) l1 gLayFlag (by decide +kernel) $$ Hl1 with ⟨HflagL, Hl2⟩
  icases gc_listSep_extract_glob (global_init_res X86_64 env) l2 gLayBuf (by decide +kernel) $$ Hl2 with ⟨HbufL, Hl3⟩
  icases gc_listSep_extract_glob (global_init_res X86_64 env) l3 gZstFlag (by decide +kernel) $$ Hl3 with ⟨HflagZ, Hl4⟩
  icases gc_listSep_extract_glob (global_init_res X86_64 env) l4 gZstBuf (by decide +kernel) $$ Hl4 with ⟨HbufZ, Hl5⟩
  icases gc_listSep_extract_glob (global_init_res X86_64 env) l5 gZstTgt (by decide +kernel) $$ Hl5 with ⟨HbufZT, Hl6⟩
  icases gc_listSep_extract_glob (global_init_res X86_64 env) l6 gIsizeFlag (by decide +kernel) $$ Hl6 with ⟨HflagI, Hl7⟩
  icases gc_listSep_extract_glob (global_init_res X86_64 env) l7 gIsizeBuf (by decide +kernel) $$ Hl7 with ⟨HbufI, Hl8⟩
  icases gc_listSep_extract_glob (global_init_res X86_64 env) l8 gUsizeFlag (by decide +kernel) $$ Hl8 with ⟨HflagU, Hl9⟩
  icases gc_listSep_extract_glob (global_init_res X86_64 env) l9 gUsizeBuf (by decide +kernel) $$ Hl9 with ⟨HbufU, _⟩
  icases (global_init_res_uninit_place_pts X86_64 env gcLayoutBufGlobName stdLayoutTy ⟨16⟩ ⟨3⟩ rfl) $$ HbufL with
    ⟨%layBufPtr, %idLay, %⟨hgetLB, _, _, _, _, hinbLB⟩, #_, HaliveL, HptsL⟩
  icases (global_init_res_uninit_place_pts X86_64 env gcZstBufGlobName stdGlobalRefTy ⟨8⟩ ⟨3⟩ rfl) $$ HbufZ with
    ⟨%zstBufPtr, %idZst, %⟨hgetZB, _, _, _, _, hinbZB⟩, #_, HaliveZ, HptsZ⟩
  icases (global_init_res_uninit_place_pts X86_64 env gcZstTargetGlobName MiniRust.unitTy Size.ZERO Align.ONE gc_unit_layout) $$ HbufZT with
    ⟨%zstTgtPtr, %idZT, %⟨hgetZT, hprovZT, hposZT, _, _, hinbZT⟩, #_, _, HptsZT⟩
  icases (global_init_res_uninit_place_pts X86_64 env gcIsizeMaxBufGlobName stdI64Ty ⟨8⟩ ⟨3⟩ (by decide)) $$ HbufI with
    ⟨%isizeBufPtr, %idIsize, %⟨hgetIB, _, _, _, _, hinbIB⟩, #_, HaliveI, HptsI⟩
  icases (global_init_res_uninit_place_pts X86_64 env gcUsizeMaxBufGlobName u64Ty ⟨8⟩ ⟨3⟩ (by decide)) $$ HbufU with
    ⟨%usizeBufPtr, %idUsize, %⟨hgetUB, _, _, _, _, hinbUB⟩, #_, HaliveU, HptsU⟩
  have hnzZT : zstTgtPtr.addr ≠ 0 := Int.ne_of_gt hposZT
  have hinbPlaceZT : ⊢@{IProp GF} live_place_inbounds X86_64 (cachePlace zstTgtPtr) Size.ZERO := by
    unfold live_place_inbounds; dsimp only [Size.ZERO, Size.bytesNat]; simp only [↓reduceIte]; itrivial
  ihave #HinbZT := hinbPlaceZT
  ihave HptsZT_live := (live_place_pts_uninit_zst env (cachePlace zstTgtPtr) (.own 1)
      MiniRust.unitTy Size.ZERO Align.ONE gc_unit_layout rfl).mpr $$ HptsZT
  let eL := gcLayoutCacheEntry (GF := GF) idLay
  let eZ := gcZstCacheEntry (GF := GF) env idZst
  let eI := gcIsizeMaxCacheEntry (GF := GF) idIsize
  let eU := gcUsizeMaxCacheEntry (GF := GF) idUsize
  imod (staticInitLockInv_alloc_unpacked gcCacheN ⊤ env gcLockGlobName [eL, eZ, eI, eU]) $$
    [Hlock HflagL HptsL HaliveL HflagZ HptsZ HaliveZ HptsZT_live HflagI HptsI HaliveI HflagU HptsU HaliveU] with ⟨#Hinv, _, _⟩
  · isplitl [Hlock]; · iexact Hlock
    iapply (BigSepL.bigSepL_cons (Φ := fun _ e => cacheEntryUnpackedInitBundle X86_64 env e)).2
    isplitl [HflagL HptsL HaliveL]
    · unfold cacheEntryUnpackedInitBundle
      dsimp only [eL, gcLayoutCacheEntry]
      isplitl [HflagL]; · iexact HflagL
      isplitl [HptsL]
      · iexists layBufPtr
        isplitr; · (ipureintro; exact ⟨hgetLB, hinbLB⟩)
        iexact HptsL
      · iexact HaliveL
    · iapply (BigSepL.bigSepL_cons (Φ := fun _ e => cacheEntryUnpackedInitBundle X86_64 env e)).2
      isplitl [HflagZ HptsZ HaliveZ HptsZT_live]
      · unfold cacheEntryUnpackedInitBundle
        dsimp only [eZ, gcZstCacheEntry]
        isplitl [HflagZ]; · iexact HflagZ
        isplitl [HptsZ]
        · iexists zstBufPtr
          isplitr; · (ipureintro; exact ⟨hgetZB, hinbZB⟩)
          iexact HptsZ
        · isplitl [HaliveZ]; · iexact HaliveZ
          unfold promotedZstConstInitRes
          iexists idZT, zstTgtPtr
          isplitr; · (ipureintro; exact ⟨hgetZT, hprovZT, hinbZT, hnzZT⟩)
          iframe HptsZT_live HinbZT
      · iapply (BigSepL.bigSepL_cons (Φ := fun _ e => cacheEntryUnpackedInitBundle X86_64 env e)).2
        isplitl [HflagI HptsI HaliveI]
        · unfold cacheEntryUnpackedInitBundle
          dsimp only [eI, gcIsizeMaxCacheEntry]
          isplitl [HflagI]; · iexact HflagI
          isplitl [HptsI]
          · iexists isizeBufPtr
            isplitr; · (ipureintro; exact ⟨hgetIB, hinbIB⟩)
            iexact HptsI
          · iexact HaliveI
        · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => cacheEntryUnpackedInitBundle X86_64 env e)).2
          unfold cacheEntryUnpackedInitBundle
          dsimp only [eU, gcUsizeMaxCacheEntry]
          isplitl [HflagU]; · iexact HflagU
          isplitl [HptsU]
          · iexists usizeBufPtr
            isplitr; · (ipureintro; exact ⟨hgetUB, hinbUB⟩)
            iexact HptsU
          · iexact HaliveU
  imodintro
  unfold gcStaticCacheInv
  iexists idLay, idZst, idIsize, idUsize
  iexact Hinv

end BoxCacheAndTables

/-! ## Section 2: Concrete `containersMonoProg` Stdlib / DropGlue Shims for `Box<u64>` -/

noncomputable section BoxStdlibShims

private def dfltLoc : LocalName := ⟨mkName 0⟩
private def dfltBb : BbName := ⟨mkName 0⟩
private def dfltBlk : BasicBlock := { statements := [], terminator := .Unreachable, kind := .Regular }

def bbAt (f : Function) (b : BbName) : BasicBlock :=
  (f.blocks.get b).getD dfltBlk

/-- O(k) flat lookup into `containersMonoProg.functions.entries` avoiding `SpecMap.get` & `List.length`. -/
private def gcNthFn : List (FnName × Function) → Nat → Function
  | [], _ => mainMfn
  | (_, f) :: _, 0 => f
  | _ :: xs, k + 1 => gcNthFn xs k

private def fnByIdx (k : Nat) : Function :=
  gcNthFn containersMonoProg.functions.entries k

section GcCacheFnCmd
open Lean Meta Elab Command

/-- Extract `fnByIdx k` via `Kernel.whnf` as a standalone `Function` definition (with zero reference to
    `containersMonoProg`), and register a C++ kernel-checked `Eq.refl` theorem
    `containersMonoProg.functions.get ⟨mkName k⟩ = some fnDef`. -/
elab "gc_cache_fn " fnId:ident getId:ident " := " kStx:num : command =>
  Command.liftTermElabM do
    let rawExpr ← Term.elabTerm (← `(fnByIdx $kStx)) (some (mkConst ``MiniRust.Function))
    let lhs ← Term.elabTerm (← `(containersMonoProg.functions.get ⟨mkName $kStx⟩))
      (some (mkApp (mkConst ``Option [Level.zero]) (mkConst ``MiniRust.Function)))
    Term.synthesizeSyntheticMVarsNoPostponing
    let rawExpr ← instantiateMVars rawExpr
    let lhs ← instantiateMVars lhs
    let env ← getEnv
    let shouldRecurseCtor (n : Lean.Name) : Bool :=
      Bool.or (n == ``Option.some)
        (Bool.or (n == ``List.cons)
          (Bool.or (n == ``Prod.mk)
            (Bool.or ((`MiniRust).isPrefixOf n)
              (Bool.or (n == ``Specr.SpecMap.mk)
                (Bool.or (n == ``Specr.Size.mk)
                  (n == ``Specr.Align.mk))))))
    let rec normCtor (fuel : Nat) (e : Expr) : MetaM Expr := do
      match fuel with
      | 0 => return e
      | fuel' + 1 =>
        if Bool.or e.isLit (Bool.or e.isSort e.isBVar) then return e
        let w ← match Lean.Kernel.whnf env {} e with
          | .ok w => pure w
          | .error err => throwError "gc_cache_fn: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
        if Bool.or w.isLit w.isSort then return w
        if w.isAppOfArity ``Specr.Name.mk 1 then
          let natE := mkApp (mkConst ``UInt32.toNat) w.appArg!
          if let .ok (.lit (.natVal n)) := Lean.Kernel.whnf env {} natE then
            return mkApp (mkConst ``MiniRust.Poly.mkName) (mkNatLit n)
          return w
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
    let fnExpr ← normCtor 256 rawExpr
    let currNs ← getCurrNamespace
    let fnFull := currNs ++ fnId.getId
    let getFull := currNs ++ getId.getId
    addDecl (.defnDecl {
      name := fnFull
      levelParams := []
      type := mkConst ``MiniRust.Function
      value := fnExpr
      hints := .abbrev
      safety := .safe
    })
    modifyEnv (Lean.addNoncomputable · fnFull)
    let fnConst := mkConst fnFull
    let optFnTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``MiniRust.Function)
    let someFn := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``MiniRust.Function) fnConst
    let eqTy := mkApp3 (mkConst ``Eq [Level.one]) optFnTy lhs someFn
    let eqPf := mkApp2 (mkConst ``Eq.refl [Level.one]) optFnTy someFn
    addDecl (.thmDecl {
      name := getFull
      levelParams := []
      type := eqTy
      value := eqPf
    })

end GcCacheFnCmd

def slLocs (ss : List MiniRust.Statement) : List LocalName :=
  ss.filterMap fun
    | .StorageLive l => some l
    | _ => none

def callNextBb (bb : BasicBlock) : BbName :=
  match bb.terminator with
  | .Call _ _ _ _ (some nb) _ => nb
  | .Intrinsic _ _ _ (some nb) => nb
  | .Goto nb => nb
  | _ => dfltBb

def callUwBb (bb : BasicBlock) : Option BbName :=
  match bb.terminator with
  | .Call _ _ _ _ _ ub => ub
  | _ => none

def gotoBb (bb : BasicBlock) : BbName :=
  match bb.terminator with
  | .Goto nb => nb
  | _ => dfltBb

def switchInfo (bb : BasicBlock) : SpecMap Int BbName × BbName :=
  match bb.terminator with
  | .Switch _ cases fb => (cases, fb)
  | _ => (SpecMap.empty, dfltBb)

def gcFnLocTy (f : Function) (l : LocalName) : MiniRust.Ty :=
  (f.locals.get l).getD MiniRust.unitTy

def ptrTyOf (t : MiniRust.Ty) : PtrType :=
  match t with
  | .Ptr pt => pt
  | _ => .Raw .None

def pointeeOf (t : MiniRust.Ty) : PointeeInfo :=
  match t with
  | .Ptr (.Box pi) | .Ptr (.Ref _ pi) => pi
  | _ => unitPointee

def hasValidateLocal (ss : List MiniRust.Statement) (l : LocalName) : Bool :=
  ss.any fun
    | .Validate (.Local l') false => l' == l
    | _ => false

def hasValidateDeref (ss : List MiniRust.Statement) : Bool :=
  ss.any fun
    | .Validate (.Deref _ _) false => true
    | _ => false

theorem gc_boxU64_wf (prog : Program) : gcBoxU64Ty.Wf X86_64 prog := by
  unfold Ty.Wf gcBoxU64Ty gcU64Pointee; cbv

theorem gc_rawPtr_wf (prog : Program) : stdThinRawTy.Wf X86_64 prog := by
  unfold Ty.Wf stdThinRawTy; cbv

theorem gc_rawPtr_layout : stdThinRawTy.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by
  decide

theorem gc_rawPtr_noSafePtrs : stdThinRawTy.hasNoSafePtrs = true := by
  cbv

theorem gc_dom_resolve
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (nm : FnName) (fn : Function) (hget : containersMonoProg.functions.get nm = some fn) :
    ∃ fnPtr : MrThinPtr,
      env.fn_ptrs.get nm = some fnPtr ∧
      (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok fn) ∧
      Function.Wf X86_64 fn env.prog ∧
      fn.localsValidSize X86_64 = true := by
  have hget' : env.prog.functions.get nm = some fn := hpc ▸ hget
  obtain ⟨fnPtr, hp⟩ := hdom nm fn hget'
  have hwf := function_wf_of_initOk containersMonoProg_initOk hget
  exact ⟨fnPtr, hp.1, fnFromPtr_of_fn_ptrs_dom_basicMem env nm fn fnPtr hget' hp.1 hp.2,
    hpc ▸ hwf.1, hwf.2⟩

gc_cache_fn gcFn7 gcFn7_get := 7
gc_cache_fn gcFn8 gcFn8_get := 8
gc_cache_fn gcFn18 gcFn18_get := 18
gc_cache_fn gcFn20 gcFn20_get := 20
gc_cache_fn gcFn23 gcFn23_get := 23
gc_cache_fn gcFn24 gcFn24_get := 24
gc_cache_fn gcFn25 gcFn25_get := 25
gc_cache_fn gcFn30 gcFn30_get := 30
gc_cache_fn gcFn31 gcFn31_get := 31
gc_cache_fn gcFn32 gcFn32_get := 32
gc_cache_fn gcFn33 gcFn33_get := 33
gc_cache_fn gcFn35 gcFn35_get := 35
gc_cache_fn gcFn37 gcFn37_get := 37
gc_cache_fn gcFn38 gcFn38_get := 38
gc_cache_fn gcFn39 gcFn39_get := 39
gc_cache_fn gcFn40 gcFn40_get := 40
gc_cache_fn gcFn41 gcFn41_get := 41
gc_cache_fn gcFn42 gcFn42_get := 42
gc_cache_fn gcFn45 gcFn45_get := 45
gc_cache_fn gcFn46 gcFn46_get := 46
gc_cache_fn gcFn47 gcFn47_get := 47
gc_cache_fn gcFn48 gcFn48_get := 48
gc_cache_fn gcFn49 gcFn49_get := 49
gc_cache_fn gcFn50 gcFn50_get := 50
gc_cache_fn gcFn51 gcFn51_get := 51
gc_cache_fn gcFn52 gcFn52_get := 52
gc_cache_fn gcFn55 gcFn55_get := 55
gc_cache_fn gcFn56 gcFn56_get := 56
gc_cache_fn gcFn57 gcFn57_get := 57
gc_cache_fn gcFn58 gcFn58_get := 58
gc_cache_fn gcFn59 gcFn59_get := 59
gc_cache_fn gcFn60 gcFn60_get := 60
gc_cache_fn gcFn61 gcFn61_get := 61
gc_cache_fn gcFn62 gcFn62_get := 62
gc_cache_fn gcFn63 gcFn63_get := 63
gc_cache_fn gcFn67 gcFn67_get := 67
gc_cache_fn gcFn68 gcFn68_get := 68
gc_cache_fn gcFn69 gcFn69_get := 69
gc_cache_fn gcFn70 gcFn70_get := 70
gc_cache_fn gcFn71 gcFn71_get := 71
gc_cache_fn gcFn73 gcFn73_get := 73
gc_cache_fn gcFn74 gcFn74_get := 74
gc_cache_fn gcFn75 gcFn75_get := 75
gc_cache_fn gcFn76 gcFn76_get := 76
gc_cache_fn gcFn77 gcFn77_get := 77
gc_cache_fn gcFn78 gcFn78_get := 78
gc_cache_fn gcFn79 gcFn79_get := 79
gc_cache_fn gcFn80 gcFn80_get := 80
gc_cache_fn gcFn81 gcFn81_get := 81
gc_cache_fn gcFn84 gcFn84_get := 84
gc_cache_fn gcFn85 gcFn85_get := 85
gc_cache_fn gcFn87 gcFn87_get := 87
gc_cache_fn gcFn88 gcFn88_get := 88
gc_cache_fn gcFn89 gcFn89_get := 89
gc_cache_fn gcFn90 gcFn90_get := 90
gc_cache_fn gcFn92 gcFn92_get := 92
gc_cache_fn gcFn93 gcFn93_get := 93
gc_cache_fn gcFn94 gcFn94_get := 94
gc_cache_fn gcFn96 gcFn96_get := 96
gc_cache_fn gcFn99 gcFn99_get := 99
gc_cache_fn gcFn100 gcFn100_get := 100
gc_cache_fn gcFn101 gcFn101_get := 101
gc_cache_fn gcFn102 gcFn102_get := 102
gc_cache_fn gcFn105 gcFn105_get := 105
gc_cache_fn gcFn106 gcFn106_get := 106
gc_cache_fn gcFn107 gcFn107_get := 107
gc_cache_fn gcFn108 gcFn108_get := 108
gc_cache_fn gcFn110 gcFn110_get := 110
gc_cache_fn gcFn112 gcFn112_get := 112
gc_cache_fn gcFn115 gcFn115_get := 115
gc_cache_fn gcFn116 gcFn116_get := 116
gc_cache_fn gcFn117 gcFn117_get := 117
gc_cache_fn gcFn119 gcFn119_get := 119
gc_cache_fn gcFn120 gcFn120_get := 120
gc_cache_fn gcFn121 gcFn121_get := 121
gc_cache_fn gcFn123 gcFn123_get := 123
gc_cache_fn gcFn124 gcFn124_get := 124
gc_cache_fn gcFn127 gcFn127_get := 127
gc_cache_fn gcFn130 gcFn130_get := 130
gc_cache_fn gcFn131 gcFn131_get := 131
gc_cache_fn gcFn132 gcFn132_get := 132
gc_cache_fn gcFn133 gcFn133_get := 133
gc_cache_fn gcFn134 gcFn134_get := 134
gc_cache_fn gcFn135 gcFn135_get := 135
gc_cache_fn gcFn136 gcFn136_get := 136
gc_cache_fn gcFn141 gcFn141_get := 141

theorem gcLockGlobName_eq : gcLockGlobName = ⟨mkName 561⟩ :=
  beq_iff_eq.mp (by decide +kernel)
theorem gcLayoutFlagGlobName_eq : gcLayoutFlagGlobName = ⟨mkName 563⟩ :=
  beq_iff_eq.mp (by decide +kernel)
theorem gcLayoutBufGlobName_eq : gcLayoutBufGlobName = ⟨mkName 562⟩ :=
  beq_iff_eq.mp (by decide +kernel)
theorem gcZstFlagGlobName_eq : gcZstFlagGlobName = ⟨mkName 565⟩ :=
  beq_iff_eq.mp (by decide +kernel)
theorem gcZstBufGlobName_eq : gcZstBufGlobName = ⟨mkName 564⟩ :=
  beq_iff_eq.mp (by decide +kernel)
theorem gcZstTargetGlobName_eq : gcZstTargetGlobName = ⟨mkName 566⟩ :=
  beq_iff_eq.mp (by decide +kernel)

theorem gcBox_boxNewReal_eq : boxNewU64RealMfn = gcFn7 := by
  unfold boxNewU64RealMfn boxNewU64RealName
  rw [gcFn7_get]; rfl

theorem gcBox_boxDropGlueName_eq : boxDropGlueU64Name = ⟨mkName 25⟩ :=
  beq_iff_eq.mp (by gc_kernel_cbv)

theorem gcBox_boxDropGlue_eq : boxDropGlueU64Mfn = gcFn25 := by
  unfold boxDropGlueU64Mfn
  rw [gcBox_boxDropGlueName_eq, gcFn25_get]; rfl

theorem gcBox_boxAddName_eq : boxAddName = ⟨mkName 8⟩ :=
  beq_iff_eq.mp (by gc_kernel_cbv)

theorem gcBox_boxAdd_eq : boxAddMfn = gcFn8 := by
  unfold boxAddMfn
  rw [gcBox_boxAddName_eq, gcFn8_get]; rfl

theorem gcBox_addOverflowName_eq : addOverflowU64Name = ⟨mkName 18⟩ :=
  beq_iff_eq.mp (by gc_kernel_cbv)

theorem gcBox_addOverflow_eq : addOverflowU64Mfn = gcFn18 := by
  unfold addOverflowU64Mfn
  rw [gcBox_addOverflowName_eq, gcFn18_get]; rfl

theorem gc_stdLayoutTy_wf : stdLayoutTy.Wf X86_64 containersMonoProg :=
  (Function.wf_locals_get
    (function_wf_of_initOk containersMonoProg_initOk gcFn23_get).1
    (rfl : gcFn23.locals.get (ln 0) = some stdLayoutTy)).1

theorem gc_stdGlobalRefTy_wf : stdGlobalRefTy.Wf X86_64 containersMonoProg :=
  (Function.wf_locals_get
    (function_wf_of_initOk containersMonoProg_initOk gcFn32_get).1
    (rfl : gcFn32.locals.get (ln 0) = some stdGlobalRefTy)).1

theorem gc_live_fn_spec_absorb_pers_pre {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Δ : IProp GF) [Persistent Δ]
    (Pre : SpecList (MrValue × MiniRust.Ty) → IProp GF) (Post : MrValue → IProp GF)
    (h : Δ ⊢@{IProp GF} live_fn_spec env TermPost func Pre Post) :
    ⊢@{IProp GF} live_fn_spec env TermPost func (fun args => iprop(Pre args ∗ Δ)) Post := by
  unfold live_fn_spec live_fn_wp
  imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
  iintro %hside ⟨Hpre, #HΔ⟩ Hret Hargs Hdst Hcont
  ihave #Hspec := h $$ HΔ
  iunfold live_fn_spec at Hspec
  iunfold live_fn_wp at Hspec
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre Hret Hargs Hdst Hcont
  ipureintro; exact hside

theorem gcBox_lfn_spec_of_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LFnSpec GF)
    (P : SpecList (MrValue × MiniRust.Ty) → IProp GF) (Q : MrValue → IProp GF)
    (hpre : ∀ γt args, spec.Pre γt args = P args) (hpost : ∀ γt rv, spec.Post γt rv = Q rv) :
    live_fn_spec pc.env TermPost func P Q ⊢@{IProp GF} lfn_spec pc TermPost func spec := by
  unfold live_fn_spec lfn_spec lfn_wp live_fn_wp
  iintro #Hspec; imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre] Hret Hargs Hdst [Hpool Hcont]
  · ipureintro; exact hp
  · rw [← hpre γt args]; iexact Hpre
  · iintro %rv %cth %hjmp Hpost Hpts
    iapply Hcont $$ %rv %cth [] [Hpost Hpool] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost]
      · rw [hpost γt rv]; iexact Hpost
      · iexact Hpool

macro "gc_side" : tactic =>
  `(tactic| first | rfl | exact Or.inl rfl | exact Or.inr rfl | decide | decide +kernel)

theorem gcBox_boxU64_eq : gcBoxU64Ty = stdBoxTy gcU64Pointee := rfl
theorem gcBox_u64Pointee_layout : gcU64Pointee.layout = .Sized gcSz8 gcAl8 := rfl
theorem gcBox_u64Pointee_inhabited : gcU64Pointee.inhabited = true := rfl

theorem gcBox_u64_abiCompat : checkAbiCompatibility gcU64Ty gcU64Ty = .ret true := by
  rw [checkAbiCompatibility.eq_def]; cbv

theorem gcBox_tupleU64Bool_abiCompat :
    checkAbiCompatibility gcTupleU64BoolTy gcTupleU64BoolTy = .ret true := by
  rw [checkAbiCompatibility.eq_def]; cbv

theorem gcBox_rawPtr_abiCompat : checkAbiCompatibility stdThinRawTy stdThinRawTy = .ret true := by
  rw [checkAbiCompatibility.eq_def]; cbv

/-! ### 2A. `PromotedCache`, `Layout`, `check_language_ub`, & `NonNull` Leaf Callees -/

theorem gcBox_zstConstInner_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName zstGlobName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (pointee : PointeeInfo) (rawTy : MiniRust.Ty)
    (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName)
    (hlay_pt : pointee.layout = .Sized Size.ZERO Align.ONE) (hinh_pt : pointee.inhabited = true)
    (hraw : rawTy = cacheRawPtrTy) (hretTy : entry.retTy = .Ptr (.Ref .Immutable pointee))
    (hInitRes_ent : entry.InitRes ⊢@{IProp GF} promotedZstConstInitRes env zstGlobName)
    (hP : entry.P = promotedZstConstPred env zstGlobName)
    (hwf : PromotedCacheInnerWf func entry.flagName entry.retBufName entry.retTy retLocal flagTmpLoc unitTmpLoc
      entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hmem : entry ∈ caches) (hret_wf : entry.retTy.Wf X86_64 env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf X86_64 env.prog) (hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog)
    (hLocalsValid : func.localsValidSize X86_64 = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize X86_64))
    (hbb_inner : func.blocks.get innerStartBb = some ⟨
      [.Assign (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) MiniRust.unitTy) (.Tuple [] MiniRust.unitTy),
       .Assign (.Local retLocal) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) MiniRust.unitTy) (.Ref .Immutable pointee))],
      .Goto storeRetBb, .Regular⟩) :
    staticInitLockInv X86_64 N env lockName caches ⊢@{IProp GF}
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok X86_64 env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗ ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env entry fPub)) := by
  iintro #Hinv
  iapply (live_fn_spec_promotedCacheInner_fresh_noExtra containers_widePtrWf env TermPost N func lockName caches entry
    retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
    hwf hmem hret_wf hu8_wf hunit_wf hLocalsValid hmax1)
  isplitr; · iexact Hinv
  isplitr; · (rw [hretTy, hP]; iapply (promotedZstConst_cacheCheckDerefProp env TermPost zstGlobName pointee hlay_pt))
  unfold livePromotedCacheInnerBody; imodintro
  iintro %tid %callers %caller_fr %fr_in %nb %ub %caller_ret_ptr %ret_ptr %up %rid %rsz %ral %exits
    ⟨%hff, %hfspa, %hfbb, %hfstmt, %hfex, %hflocs, %hrprov, %_, %_, %hrlay⟩ #_ HinitRes _ Hret_pts Hk
  ihave HinitRes' := hInitRes_ent $$ HinitRes
  ieval (unfold promotedZstConstInitRes) at HinitRes'
  icases HinitRes' with ⟨%_, %zstPtr, %⟨hgetZ, _, hinbZ, hnzZ⟩, Hzuninit, #Hzinb⟩
  ieval (unfold live_frame_ret_pts) at Hret_pts
  icases Hret_pts with ⟨%rid', %rsz', %ral', %⟨_, hrprov', _, _, hrlay', _⟩, Hrtok, Hrlive_uninit⟩
  let blk0 : BasicBlock := ⟨
    [.Assign (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) MiniRust.unitTy) (.Tuple [] MiniRust.unitTy),
     .Assign (.Local retLocal) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) MiniRust.unitTy) (.Ref .Immutable pointee))],
    .Goto storeRetBb, .Regular⟩
  have hblk0 : fr_in.func.blocks.get fr_in.next_block = some blk0 := by rw [hff, hfbb]; exact hbb_inner
  have hne0 : (fr_in.next_stmt == blk0.statements.len) = false := by rw [hfstmt]; rfl
  have hst0 : blk0.statements.indexAtM fr_in.next_stmt =
      .ret (.Assign (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) MiniRust.unitTy) (.Tuple [] MiniRust.unitTy)) := by
    rw [hfstmt]; rfl
  rw [show (callers ++ [caller_fr, fr_in] : SpecList (StackFrame (BasicMem X86_64))) = (callers ++ [caller_fr]) ++ [fr_in] by simp]
  iapply (live_wp_assign_zst_global_unit containers_widePtrWf env TermPost tid exits (callers ++ [caller_fr]) fr_in up blk0
    zstGlobName rawTy zstPtr hblk0 hne0 hst0 hraw hgetZ hinbZ hunit_wf)
  inext; isplitl [Hzuninit]; · iexact Hzuninit
  iintro Hzpts
  ihave #Hzpts_disc := (live_place_pts_zst_change_dfrac env (cachePlace zstPtr) (.own 1) .discard unitValue MiniRust.unitTy Align.ONE gc_unit_layout).mp $$ Hzpts
  let fr1 : StackFrame (BasicMem X86_64) := { fr_in with next_stmt := fr_in.next_stmt + 1 }
  have hne1 : (fr1.next_stmt == blk0.statements.len) = false := by change (fr_in.next_stmt + 1 == 2) = false; rw [hfstmt]; rfl
  have hst1 : blk0.statements.indexAtM fr1.next_stmt =
      .ret (.Assign (.Local retLocal) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) MiniRust.unitTy) (.Ref .Immutable pointee))) := by
    change blk0.statements.indexAtM (fr_in.next_stmt + 1) = _; rw [hfstmt]; rfl
  have hfty_ret : fr1.func.locals.get retLocal = some (.Ptr (.Ref .Immutable pointee)) := by
    change fr_in.func.locals.get retLocal = _; rw [hff, ← hretTy]; exact hwf.hloc_ret
  have hloc_ret : fr1.locals.get retLocal = some ret_ptr := by
    change fr_in.locals.get retLocal = _; rw [hflocs]; simp [SpecMap.get, Std.ReflOrd.compare_self]
  have hwf_ref : (Ty.Ptr (.Ref .Immutable pointee)).Wf X86_64 env.prog := by rw [← hretTy]; exact hret_wf
  ihave Hrlive_uninit' := (show live_place_pts_uninit X86_64 env (cachePlace ret_ptr) (.own 1) entry.retTy ⊢@{IProp GF}
      live_place_pts_uninit X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable pointee)) from by
    rw [hretTy]) $$ Hrlive_uninit
  iapply (live_wp_assign_addrOf_zst_global_shr_uninit containers_widePtrWf env TermPost tid exits (callers ++ [caller_fr]) fr1 up blk0
    retLocal zstGlobName rawTy pointee ret_ptr zstPtr hblk0 hne1 hst1 hfty_ret hloc_ret hraw hgetZ hinbZ hnzZ hlay_pt hinh_pt hwf_ref)
  inext
  isplitl [Hrlive_uninit']; · iexact Hrlive_uninit'
  isplitr; · iexact Hzpts_disc
  isplitr; · iexact Hzinb
  iintro Hret_pts1
  let fr2 : StackFrame (BasicMem X86_64) := { fr1 with next_stmt := fr1.next_stmt + 1 }
  have heq2 : (fr2.next_stmt == blk0.statements.len) = true := by change (fr_in.next_stmt + 1 + 1 == 2) = true; rw [hfstmt]; rfl
  iapply (cfg_region_wp_goto env TermPost tid exits (callers ++ [caller_fr]) fr2 up blk0 storeRetBb hblk0 heq2 rfl)
  inext
  let fr_sr : StackFrame (BasicMem X86_64) := fr2.jumpToBlock storeRetBb
  have hrid_eq : rid' = rid := by rw [hrprov] at hrprov'; cases hrprov'; rfl
  have hsz_eq : rsz' = rsz := by rw [hrlay] at hrlay'; cases hrlay'; rfl
  have hal_eq : ral' = ral := by rw [hrlay] at hrlay'; cases hrlay'; rfl
  subst hrid_eq hsz_eq hal_eq
  have hplace_eq : ({ ptr := ret_ptr.widen none, aligned := true } : MrPlace) = cachePlace ret_ptr := rfl
  ihave Hret_pts2 := (show live_place_pts X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Ptr (zstPtr.widen none)) (.Ptr (.Ref .Immutable pointee)) ⊢@{IProp GF}
      live_place_pts X86_64 env (cachePlace ret_ptr) (.own 1) (.Ptr (zstPtr.widen none)) entry.retTy from by
    rw [hplace_eq, ← hretTy]) $$ Hret_pts1
  iapply (cfg_region_wp_exit env TermPost tid exits storeRetBb { stack := (callers ++ [caller_fr]) ++ [fr_sr], state := .Enabled, unwind_payloads := up })
  isplitr; · (ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) fr_sr .Enabled up)
  rw [show ((callers ++ [caller_fr]) ++ [fr_sr] : SpecList (StackFrame (BasicMem X86_64))) = callers ++ [caller_fr, fr_sr] by simp]
  iapply Hk $$ %fr_sr %(.Ptr (zstPtr.widen none))
  isplitr; · (ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩)
  isplitl [Hrtok]; · iexact Hrtok
  isplitl [Hret_pts2]; · iexact Hret_pts2
  isplitr
  · rw [hP]; unfold promotedZstConstPred
    iexists zstPtr
    isplitr; · (ipureintro; exact ⟨rfl, hgetZ, hinbZ, hnzZ⟩)
    isplitr; · iexact Hzpts_disc
    iexact Hzinb
  · itrivial

-- `Layout::size` (`gcFn31`) and `Layout::alignment` (`gcFn85`)
theorem gcBox_layoutSize_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (p_ptr : Pointer (BasicProvenance Unit)) (dq : DFrac) (sz al : Int) :
    let p : MrPlace := { ptr := p_ptr, aligned := true };
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn31
        (fun args => iprop(⌜args = [(.Ptr p_ptr, stdLayoutRefTy)] ∧ p_ptr.metadata = none ∧
            0 < p_ptr.thin_pointer.addr ∧ (⟨3⟩ : Align).isAligned p_ptr.thin_pointer.addr = true ∧
            SpecInt.inBounds (p_ptr.thin_pointer.addr + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
            IsValidStdAlign al⌝ ∗
          live_place_pts X86_64 env p dq (stdLayoutVal sz al) stdLayoutTy ∗ live_place_inbounds X86_64 p ⟨16⟩))
        (fun rv => iprop(⌜rv = .Int sz⌝ ∗
          live_place_pts X86_64 env p dq (stdLayoutVal sz al) stdLayoutTy ∗ live_place_inbounds X86_64 p ⟨16⟩)) := by
  have hwf := (function_wf_of_initOk containersMonoProg_initOk gcFn31_get).1
  exact std_live_fn_spec_layoutSize containers_widePtrWf rfl env TermPost gcFn31 gcFn31.start
    p_ptr dq sz al rfl rfl rfl (hpc ▸ hwf) (hpc ▸ gc_stdLayoutTy_wf) rfl rfl rfl

theorem gcBox_layoutAlign_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (p_ptr : Pointer (BasicProvenance Unit)) (dq : DFrac) (sz al : Int) :
    let p : MrPlace := { ptr := p_ptr, aligned := true };
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn85
        (fun args => iprop(⌜args = [(.Ptr p_ptr, stdLayoutRefTy)] ∧ p_ptr.metadata = none ∧
            0 < p_ptr.thin_pointer.addr ∧ (⟨3⟩ : Align).isAligned p_ptr.thin_pointer.addr = true ∧
            SpecInt.inBounds (p_ptr.thin_pointer.addr + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
            IsValidStdAlign al⌝ ∗
          live_place_pts X86_64 env p dq (stdLayoutVal sz al) stdLayoutTy ∗ live_place_inbounds X86_64 p ⟨16⟩))
        (fun rv => iprop(⌜rv = stdAlignVal al⌝ ∗
          live_place_pts X86_64 env p dq (stdLayoutVal sz al) stdLayoutTy ∗ live_place_inbounds X86_64 p ⟨16⟩)) := by
  have hwf := (function_wf_of_initOk containersMonoProg_initOk gcFn85_get).1
  exact std_live_fn_spec_layoutAlignment containers_widePtrWf rfl env TermPost gcFn85 gcFn85.start
    p_ptr dq sz al rfl rfl rfl (hpc ▸ hwf) (hpc ▸ gc_stdLayoutTy_wf) rfl rfl rfl

-- Generic pure/local arithmetic assignment & call helpers for `ub_checks = true` stdlib shims

private theorem wpi_evalPlace_local_pure {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (loc : LocalName) (ty : MiniRust.Ty) (ptr : MrThinPtr)
    (hfty : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some ptr) :
    ⊢@{IProp GF} WPi embedLangStep tid (ExceptT.run (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem X86_64)).evalPlaceLang env (.Local loc))) @>
      langH X86_64 (threadWP env TermPost) NoErrPost; ⊤ {{ res, iprop(⌜res = (({ ptr := ptr.widen none, aligned := true }, ty), { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝) }} := by
  iapply (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env loc fr ty ptr
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hloc)
  itrivial

theorem gcBox_mapStateM_cons {m : Type → Type} [Monad m] {S A B : Type}
    (a : A) (rest : SpecList A) (s : S) (f : A → S → m (B × S)) :
    SpecList.mapStateM (a :: rest) s f = (do
      let (b, s1) ← f a s
      let (bs, s2) ← SpecList.mapStateM rest s1 f
      pure (b :: bs, s2)) := rfl

theorem gcBox_live_fn_spec_wand {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre1 Pre2 : SpecList (MrValue × MiniRust.Ty) → IProp GF)
    (Post1 Post2 : MrValue → IProp GF)
    (hpre : ∀ args, Pre2 args ⊢@{IProp GF} Pre1 args)
    (hpost : ∀ rv, Post1 rv ⊢@{IProp GF} Post2 rv) :
    live_fn_spec env TermPost func Pre1 Post1 ⊢@{IProp GF}
      live_fn_spec env TermPost func Pre2 Post2 := by
  unfold live_fn_spec live_fn_wp
  iintro #Hspec; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre2 Hret Hargs Hdst Hcont
  ihave Hpre1 := hpre args $$ Hpre2
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre1 Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · iintro %rv %cth %hjmp Hpost1 Hpts
    ihave Hpost2 := hpost rv $$ Hpost1
    iapply Hcont $$ %rv %cth [] Hpost2 Hpts
    ipureintro; exact hjmp

theorem gcBox_assign_pure_uninit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst : LocalName) (ve : ValueExpr) (dstTy : MiniRust.Ty) (outVal : MrValue) (dst_ptr : MrThinPtr)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) ve))
    (hfdst : fr.func.locals.get dst = some dstTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hwf_dst : dstTy.Wf X86_64 env.prog)
    (heval : ∀ th : Thread (BasicMem X86_64), (th.evalValueLang env ve).run = .ret (.ok ((outVal, dstTy), th)))
    (hvalid : ⊢@{IProp GF} val_valid X86_64 env outVal dstTy) :
    ▷ (live_place_pts_uninit X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dstTy ∗
      (live_place_pts X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) outVal dstTy -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) ve _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hk⟩
  let th : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst dstTy dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  have hpure : embedLangStep tid (th.evalValueLang env ve).run =
      embedLangStep tid (ExceptT.run (Pure.pure ((outVal, dstTy), th))) := by
    rw [heval th]; rfl
  rw [hpure, embedLangStep_pure]; iapply wpi_pure
  isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, hwf_dst⟩)
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iapply hvalid
  iintro Hdst'; iexists callers, fr; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
  iapply Hk $$ Hdst'

theorem gcBox_assign_unOp_local_uninit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (op : MiniRust.UnOp) (srcTy dstTy : MiniRust.Ty)
    (srcVal outVal : MrValue) (dst_ptr src_ptr : MrThinPtr) (dq : DFrac)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp op (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some dstTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some srcTy) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : dstTy.Wf X86_64 env.prog) (hwf_src : srcTy.Wf X86_64 env.prog)
    (hno_src : srcTy.hasNoSafePtrs = true)
    (heval : (env.evalUnOpLang op (srcVal, srcTy)).run = .ret (.ok (outVal, dstTy)))
    (hvalid : ⊢@{IProp GF} val_valid X86_64 env outVal dstTy) :
    ▷ (live_place_pts_uninit X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dstTy ∗
      live_place_pts X86_64 env { ptr := src_ptr.widen none, aligned := true } dq srcVal srcTy ∗
      (live_place_pts X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) outVal dstTy -∗
        live_place_pts X86_64 env { ptr := src_ptr.widen none, aligned := true } dq srcVal srcTy -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp op (.Load (.Local src))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩
  let th : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst dstTy dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  rw [Thread.evalValueLang.eq_def]; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (th.evalValueLang env (.Load (.Local src))))
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid th env fr src srcTy src_ptr dq srcVal
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hno_src $$ Hsrc
  iapply IrisITree.wpi_wand $$ Hld; iintro %res1 ⟨%hres1, Hsrc'⟩; subst hres1; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (env.evalUnOpLang op (srcVal, srcTy)))
  have hpure : embedLangStep tid (env.evalUnOpLang op (srcVal, srcTy)).run =
      embedLangStep tid (ExceptT.run (Pure.pure (outVal, dstTy))) := by
    rw [heval]; rfl
  rw [hpure, embedLangStep_pure]; iapply wpi_pure
  rw [embedLangStep_pure]; iapply wpi_pure
  isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, hwf_dst⟩)
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iapply hvalid
  iintro Hdst'; iexists callers, fr; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
  iapply Hk $$ Hdst' Hsrc'

theorem gcBox_assign_binOp_local_const_uninit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (op : MiniRust.BinOp) (c : Int) (cTy srcTy dstTy : MiniRust.Ty)
    (srcVal outVal : MrValue) (dst_ptr src_ptr : MrThinPtr) (dq : DFrac)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.BinOp op (.Load (.Local src)) (.Constant (.Int c) cTy))))
    (hfdst : fr.func.locals.get dst = some dstTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some srcTy) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : dstTy.Wf X86_64 env.prog) (hwf_src : srcTy.Wf X86_64 env.prog)
    (hno_src : srcTy.hasNoSafePtrs = true)
    (heval : (env.evalBinOpLang op (srcVal, srcTy) (.Int c, cTy)).run = .ret (.ok (outVal, dstTy)))
    (hvalid : ⊢@{IProp GF} val_valid X86_64 env outVal dstTy) :
    ▷ (live_place_pts_uninit X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dstTy ∗
      live_place_pts X86_64 env { ptr := src_ptr.widen none, aligned := true } dq srcVal srcTy ∗
      (live_place_pts X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) outVal dstTy -∗
        live_place_pts X86_64 env { ptr := src_ptr.widen none, aligned := true } dq srcVal srcTy -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst)
    (.BinOp op (.Load (.Local src)) (.Constant (.Int c) cTy)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩
  let th : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst dstTy dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  rw [Thread.evalValueLang.eq_def]; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (th.evalValueLang env (.Load (.Local src))))
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid th env fr src srcTy src_ptr dq srcVal
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hno_src $$ Hsrc
  iapply IrisITree.wpi_wand $$ Hld; iintro %res1 ⟨%hres1, Hsrc'⟩; subst hres1; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (th.evalValueLang env (.Constant (.Int c) cTy)))
  have hci := iwp_evalValue_constant_int (GF := GF) (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env c cTy
  iapply IrisITree.wpi_wand; · (iapply hci; itrivial)
  iintro %res2 %hres2; subst hres2; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (env.evalBinOpLang op (srcVal, srcTy) (.Int c, cTy)))
  have hpure : embedLangStep tid (env.evalBinOpLang op (srcVal, srcTy) (.Int c, cTy)).run =
      embedLangStep tid (ExceptT.run (Pure.pure (outVal, dstTy))) := by
    rw [heval]; rfl
  rw [hpure, embedLangStep_pure]; iapply wpi_pure
  rw [embedLangStep_pure]; iapply wpi_pure
  isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, hwf_dst⟩)
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iapply hvalid
  iintro Hdst'; iexists callers, fr; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
  iapply Hk $$ Hdst' Hsrc'

theorem gcBox_assign_binOp_locals_uninit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src1 src2 : LocalName) (op : MiniRust.BinOp) (ty1 ty2 dstTy : MiniRust.Ty)
    (v1 v2 outVal : MrValue) (dst_ptr p1 p2 : MrThinPtr) (dq1 dq2 : DFrac)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.BinOp op (.Load (.Local src1)) (.Load (.Local src2)))))
    (hfdst : fr.func.locals.get dst = some dstTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hf1 : fr.func.locals.get src1 = some ty1) (hs1 : fr.locals.get src1 = some p1)
    (hf2 : fr.func.locals.get src2 = some ty2) (hs2 : fr.locals.get src2 = some p2)
    (hwf_dst : dstTy.Wf X86_64 env.prog) (hwf1 : ty1.Wf X86_64 env.prog) (hwf2 : ty2.Wf X86_64 env.prog)
    (hno1 : ty1.hasNoSafePtrs = true) (hno2 : ty2.hasNoSafePtrs = true)
    (heval : (env.evalBinOpLang op (v1, ty1) (v2, ty2)).run = .ret (.ok (outVal, dstTy)))
    (hvalid : ⊢@{IProp GF} val_valid X86_64 env outVal dstTy) :
    ▷ (live_place_pts_uninit X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dstTy ∗
      live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } dq1 v1 ty1 ∗
      live_place_pts X86_64 env { ptr := p2.widen none, aligned := true } dq2 v2 ty2 ∗
      (live_place_pts X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) outVal dstTy -∗
        live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } dq1 v1 ty1 -∗
        live_place_pts X86_64 env { ptr := p2.widen none, aligned := true } dq2 v2 ty2 -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst)
    (.BinOp op (.Load (.Local src1)) (.Load (.Local src2))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, H1, H2, Hk⟩
  let th : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst dstTy dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  rw [Thread.evalValueLang.eq_def]; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (th.evalValueLang env (.Load (.Local src1))))
  ihave Hld1 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid th env fr src1 ty1 p1 dq1 v1
    (Thread.curFrame_append_singleton callers fr .Enabled up) hf1 hs1 hwf1 hno1 $$ H1
  iapply IrisITree.wpi_wand $$ Hld1; iintro %res1 ⟨%hres1, H1'⟩; subst hres1; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (th.evalValueLang env (.Load (.Local src2))))
  ihave Hld2 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid th env fr src2 ty2 p2 dq2 v2
    (Thread.curFrame_append_singleton callers fr .Enabled up) hf2 hs2 hwf2 hno2 $$ H2
  iapply IrisITree.wpi_wand $$ Hld2; iintro %res2 ⟨%hres2, H2'⟩; subst hres2; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (env.evalBinOpLang op (v1, ty1) (v2, ty2)))
  have hpure : embedLangStep tid (env.evalBinOpLang op (v1, ty1) (v2, ty2)).run =
      embedLangStep tid (ExceptT.run (Pure.pure (outVal, dstTy))) := by
    rw [heval]; rfl
  rw [hpure, embedLangStep_pure]; iapply wpi_pure
  rw [embedLangStep_pure]; iapply wpi_pure
  isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, hwf_dst⟩)
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iapply hvalid
  iintro Hdst'; iexists callers, fr; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
  iapply Hk $$ Hdst' H1' H2'

theorem gcBox_call_2_byValLocal_constInt {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF) (callers : SpecList (StackFrame (BasicMem X86_64)))
    (caller_fr : StackFrame (BasicMem X86_64)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : MiniRust.Ty) (conv : CallingConvention)
    (arg1Loc retLoc : LocalName) (c2 : Int) (it2 : IntType) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr arg1Ptr retPtr : MrThinPtr) (arg1_ty cal_arg1_ty cal_arg2_ty ret_ty : MiniRust.Ty)
    (arg1Cal arg2Cal : LocalName) (arg1Val : MrValue)
    (Pre : SpecList (MrValue × MiniRust.Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv
      [.ByValue (.Load (.Local arg1Loc)), .ByValue (.Constant (.Int c2) (.Int it2))] (.Local retLoc) (some nb) ub)
    (hfty_1 : caller_fr.func.locals.get arg1Loc = some arg1_ty) (hget_1 : caller_fr.locals.get arg1Loc = some arg1Ptr)
    (hwf_1 : arg1_ty.Wf X86_64 env.prog) (hno_1 : arg1_ty.hasNoSafePtrs = true)
    (hwf_2 : (MiniRust.Ty.Int it2).Wf X86_64 env.prog) (hrep_2 : it2.canRepresent c2 = true)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf X86_64 callee env.prog) (hvsz : Function.localsValidSize X86_64 callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [arg1Cal, arg2Cal])
    (hcal_1 : callee.locals.get arg1Cal = some cal_arg1_ty) (hcompat_1 : checkAbiCompatibility arg1_ty cal_arg1_ty = .ret true)
    (hcal_2 : callee.locals.get arg2Cal = some cal_arg2_ty) (hcompat_2 : checkAbiCompatibility (.Int it2) cal_arg2_ty = .ret true) :
    ▷ (live_place_pts_uninit X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts X86_64 env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗
        Pre [(arg1Val, arg1_ty), (.Int c2, .Int it2)] ∗
        live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid X86_64 env ret_val ret_ty -∗
          live_place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts X86_64 env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Ha1, Hpre, Hfn, Hk⟩
  let Q : IProp GF := live_place_pts X86_64 env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty
  iapply (live_wp_call_frame containers_widePtrWf env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.ByValue (.Load (.Local arg1Loc)), .ByValue (.Constant (.Int c2) (.Int it2))]
    retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts X86_64 env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗
      Pre [(arg1Val, arg1_ty), (.Int c2, .Int it2)])
    Q [(arg1Val, arg1_ty), (.Int c2, .Int it2)] ?_ (by rw [hargs]; rfl) ?_)
  · conv => rhs; rw [evalArgsWP.eq_def]
    apply (iwp_evalArgumentLang_byValue (threadWP env TermPost) NoErrPost tid)
    iintro ⟨Ha1, Hp⟩
    ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      env caller_fr arg1Loc arg1_ty arg1Ptr (.own 1) arg1Val
      (Thread.curFrame_append_singleton callers caller_fr .Enabled up) hfty_1 hget_1 hwf_1 hno_1 $$ Ha1
    iapply IrisITree.wpi_wand $$ Hld; iintro %res ⟨%hres, Ha1'⟩; subst hres; dsimp only
    icases live_place_pts_extract_val_valid env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty $$ Ha1' with ⟨Ha1'', #Hv1⟩
    iapply evalArgsWP_byValue_const_int
    iapply evalArgsWP_nil
    dsimp only [listSep]
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    isplitr; · (isplitr; { iexact Hv1 }; isplitr; { iclear Hv1; unfold val_valid; ipureintro; exact hrep_2 }; itrivial)
    isplitl [Hp]; · iexact Hp
    iexact Ha1''
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨cal_arg1_ty, hcal_1, hcompat_1, hwf_1⟩
    · exact ⟨cal_arg2_ty, hcal_2, hcompat_2, hwf_2⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Ha1 Hpre]; · iframe Ha1 Hpre
    isplitl [Hfn]; · iexact Hfn
    iintro %rv Ha1' Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Ha1'

theorem gcBox_call_2_constInts {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF) (callers : SpecList (StackFrame (BasicMem X86_64)))
    (caller_fr : StackFrame (BasicMem X86_64)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : MiniRust.Ty) (conv : CallingConvention)
    (c1 c2 : Int) (it1 it2 : IntType) (retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr retPtr : MrThinPtr) (cal_arg1_ty cal_arg2_ty ret_ty : MiniRust.Ty) (arg1Cal arg2Cal : LocalName)
    (Pre : SpecList (MrValue × MiniRust.Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv
      [.ByValue (.Constant (.Int c1) (.Int it1)), .ByValue (.Constant (.Int c2) (.Int it2))] (.Local retLoc) (some nb) ub)
    (hwf_1 : (MiniRust.Ty.Int it1).Wf X86_64 env.prog) (hrep_1 : it1.canRepresent c1 = true)
    (hwf_2 : (MiniRust.Ty.Int it2).Wf X86_64 env.prog) (hrep_2 : it2.canRepresent c2 = true)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf X86_64 callee env.prog) (hvsz : Function.localsValidSize X86_64 callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [arg1Cal, arg2Cal])
    (hcal_1 : callee.locals.get arg1Cal = some cal_arg1_ty) (hcompat_1 : checkAbiCompatibility (.Int it1) cal_arg1_ty = .ret true)
    (hcal_2 : callee.locals.get arg2Cal = some cal_arg2_ty) (hcompat_2 : checkAbiCompatibility (.Int it2) cal_arg2_ty = .ret true) :
    ▷ (live_place_pts_uninit X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        Pre [(.Int c1, .Int it1), (.Int c2, .Int it2)] ∗
        live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid X86_64 env ret_val ret_ty -∗
          live_place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Hpre, Hfn, Hk⟩
  iapply (live_wp_call_frame containers_widePtrWf env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.ByValue (.Constant (.Int c1) (.Int it1)), .ByValue (.Constant (.Int c2) (.Int it2))]
    retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    (Pre [(.Int c1, .Int it1), (.Int c2, .Int it2)]) iprop(emp)
    [(.Int c1, .Int it1), (.Int c2, .Int it2)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro Hp
    iapply evalArgsWP_byValue_const_int
    iapply evalArgsWP_byValue_const_int
    iapply evalArgsWP_nil
    dsimp only [listSep]
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    isplitr; · (isplitr; { unfold val_valid; ipureintro; exact hrep_1 }; isplitr; { unfold val_valid; ipureintro; exact hrep_2 }; itrivial)
    isplitl [Hp]; · iexact Hp
    itrivial
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨cal_arg1_ty, hcal_1, hcompat_1, hwf_1⟩
    · exact ⟨cal_arg2_ty, hcal_2, hcompat_2, hwf_2⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Hpre]; · iexact Hpre
    isplitl [Hfn]; · iexact Hfn
    iintro %rv _ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr

-- 1-flag publish `PromotedCache` outer wrapper passing `otherCaches` tokens into `innerFn`
theorem gcBox_promotedCacheOuter_withOthers {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches otherCaches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (innerFnName : FnName) (innerFn : Function)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName])
    (hperm : caches.Perm ([entry] ++ otherCaches))
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : entry.retTy.Wf X86_64 env.prog) (hu8_wf : (MiniRust.Ty.Int cacheU8IntTy).Wf X86_64 env.prog)
    (hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog) (hLocalsValid : func.localsValidSize X86_64 = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize X86_64)) (hNoSafe : entry.retTy.hasNoSafePtrs = true)
    (innerFnPtr : MrThinPtr) (hInnerPtr : env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf X86_64 innerFn env.prog) (hInnerLocalsValid : innerFn.localsValidSize X86_64 = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy)
    (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (hInnerArgs : innerFn.args = []) :
    let OtherToks : IProp GF :=
      iprop([∗list] e ∈ otherCaches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f)
    staticInitLockInv X86_64 N env lockName caches ∗
      live_fn_spec env TermPost innerFn
        (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok X86_64 env entry 0 ∗ OtherToks))
        (fun ret_val => iprop(entry.P ret_val ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env entry fPub) ∗ OtherToks)) ⊢@{IProp GF}
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P := by
  intro OtherToks
  have hmem : entry ∈ caches := hperm.mem_iff.mpr (List.mem_cons_self ..)
  iintro ⟨#Hinv, #HinnerSpec⟩
  iapply (live_fn_spec_promotedCacheOuter_noSafePtrs containers_widePtrWf env TermPost N func lockName
    caches [entry] otherCaches entry retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb
    hwf (List.mem_cons_self ..) hperm hret_wf hu8_wf hunit_wf hLocalsValid hmax1 hNoSafe)
  isplitr; · iexact Hinv
  unfold livePromotedCacheOuterPrePost; imodintro
  iintro %tid %exits %callers %caller_fr %fr %nb %ub %caller_ret_ptr %ret_ptr %flagTmpPtr %up
    %⟨hff, hfspa, hfbb, hfstmt, hfex, hflocs⟩ #Hinv' HL_tok Hbundle Hfuninit Hret_pts Hpost
  ihave Hinv_u := Hinv'; ieval (unfold staticInitLockInv) at Hinv_u
  icases Hinv_u with ⟨%_, %⟨_, _, hentriesPtr⟩, _⟩
  obtain ⟨⟨flagPtr, hgetF, hinbF⟩, _⟩ := hentriesPtr entry hmem
  have hperm_cons : caches.Perm (entry :: otherCaches) := hperm
  ihave Hbun_perm := (cacheBundle_perm (fun e =>
    iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f)) hperm_cons).1 $$ Hbundle
  icases (BigSepL.bigSepL_cons (Φ := fun _ e =>
    iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).1 $$ Hbun_perm with
    ⟨⟨%fInit, %hfInit, Htok⟩, Hother⟩
  let bb6Blk : BasicBlock := ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩
  let bb7Blk : BasicBlock := ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩
  let bb8Blk : BasicBlock := ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩
  have hblk6 : fr.func.blocks.get fr.next_block = some bb6Blk := by rw [hff, hfbb]; exact hbb6
  have heq6 : (fr.next_stmt == bb6Blk.statements.len) = true := by rw [hfstmt]; rfl
  rw [show (callers ++ [caller_fr, fr] : SpecList (StackFrame (BasicMem X86_64))) = (callers ++ [caller_fr]) ++ [fr] by simp]
  let th6 : Thread (BasicMem X86_64) := { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up }
  have hfty6 : fr.func.locals.get flagTmpLoc = some (.Int cacheU8IntTy) := by rw [hff]; exact hwf.hloc_flag
  have hloc6 : fr.locals.get flagTmpLoc = some flagTmpPtr := by rw [hflocs]; exact IrisExt.specMap_get_insertOnly_self _ _ _
  have hcur6 : th6.curFrame = .ret fr := Thread.curFrame_append_singleton _ _ _ _
  have hinb0 : SpecInt.inBounds (flagPtr.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
    simpa [Size.bytes, Size.ZERO] using hinbF
  have hptr0 : ({ addr := flagPtr.addr + Size.ZERO.bytes, provenance := flagPtr.provenance } : MrThinPtr) = flagPtr := by
    rcases flagPtr with ⟨a, p⟩; simp [Size.bytes, Size.ZERO]
  let InnerSpec : IProp GF :=
    live_fn_spec env TermPost innerFn
      (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok X86_64 env entry 0 ∗ OtherToks))
      (fun ret_val => iprop(entry.P ret_val ∗
        (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env entry fPub) ∗ OtherToks))
  let P6 : IProp GF := iprop(
    staticInitLockInv X86_64 N env lockName caches ∗
    InnerSpec ∗
    staticInitLockTok X86_64 env lockName ∗
    cacheEntryLockTok X86_64 env entry fInit ∗
    OtherToks ∗
    place_pts_uninit X86_64 env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
    live_frame_ret_pts X86_64 env fr ret_ptr entry.retTy ∗
    (∀ fr',
      ⌜fr'.func = func ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        fr'.next_block = postStartBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
        fr'.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ ∗
      staticInitLockTok X86_64 env lockName ∗
      ([∗list] e ∈ [entry], cacheEntryReadyToPublish X86_64 env e) ∗
      OtherToks ∗
      place_pts_uninit X86_64 env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
      live_frame_ret_pts X86_64 env fr' ret_ptr entry.retTy -∗
      exits postStartBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up }))
  iapply (cfg_region_wp_intrinsic env TermPost tid exits (callers ++ [caller_fr]) fr up bb6Blk
    .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (cacheBb 7) hblk6 heq6 rfl P6)
  · iintro HP6
    iapply (iwp_evalTerminator_intrinsic containers_widePtrWf (threadWP env TermPost) TermPost tid th6 env
      .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (cacheBb 7) _ P6) $$ HP6
    iintro ⟨#Hinv6, #Hinner6, HL_tok6, Htok6, Hother6, Hfuninit6, Hret_pts6, Hpost6⟩
    ihave Hpl6 := wpi_evalPlace_local_pure env TermPost tid (callers ++ [caller_fr]) fr up flagTmpLoc (.Int cacheU8IntTy) flagTmpPtr hfty6 hloc6
    iapply IrisITree.wpi_wand $$ Hpl6; iintro %res_p %hres_p; subst hres_p; dsimp only
    rw [gcBox_mapStateM_cons]
    iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (th6.evalValueLang env (cachePtrExpr entry.flagName)))
    have hgp := iwp_evalValue_constant_globalPointer (GF := GF) (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th6 env
      { name := entry.flagName, offset := Size.ZERO } cacheRawPtrTy flagPtr hgetF hinb0
    rw [hptr0] at hgp
    iapply IrisITree.wpi_wand; · (iapply hgp; itrivial)
    iintro %r1 %hr1; subst hr1; dsimp only
    simp only [SpecList.mapStateM, pure_bind, embedLangStep_pure]; iapply wpi_pure; dsimp only
    ihave Hld := staticInitLock_atomicLoad_flag_locked (threadWP env TermPost) NoErrPost tid th6 env
      N lockName caches entry flagPtr fInit hmem hmax1 hgetF $$ [Htok6]
    · iframe Hinv6 Htok6
    iapply IrisITree.wpi_wand $$ Hld
    iintro %r2 ⟨%hr2, Htok6'⟩; subst hr2; dsimp only
    iexists { th6 with stack := (callers ++ [caller_fr]) ++ [fr.jumpToBlock (cacheBb 7)] }
    isplitr; · (ipureintro; exact ⟨hu8_wf, Thread.jumpToBlock_append_singleton _ _ _ _ _⟩)
    isplitr; · (unfold val_valid; ipureintro; rcases hfInit with rfl | rfl | rfl <;> decide)
    isplitl [Hfuninit6]; · iexact Hfuninit6
    iintro Hfpts7
    isplitr; · (ipureintro; rfl)
    let fr7 : StackFrame (BasicMem X86_64) := fr.jumpToBlock (cacheBb 7)
    have hblk7 : fr7.func.blocks.get fr7.next_block = some bb7Blk := by
      change fr.func.blocks.get (cacheBb 7) = _; rw [hff]; exact hbb7
    let P7 : IProp GF := iprop(
      InnerSpec ∗
      place_pts X86_64 env (cachePlace flagTmpPtr) (.own 1) (.Int fInit) (.Int cacheU8IntTy) ∗
      staticInitLockTok X86_64 env lockName ∗ cacheEntryLockTok X86_64 env entry fInit ∗ OtherToks ∗
      live_frame_ret_pts X86_64 env fr ret_ptr entry.retTy ∗
      (∀ fr',
        ⌜fr'.func = func ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
          fr'.next_block = postStartBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
          fr'.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ ∗
        staticInitLockTok X86_64 env lockName ∗
        ([∗list] e ∈ [entry], cacheEntryReadyToPublish X86_64 env e) ∗
        OtherToks ∗
        place_pts_uninit X86_64 env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
        live_frame_ret_pts X86_64 env fr' ret_ptr entry.retTy -∗
        exits postStartBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up }))
    iapply (cfg_region_wp_switch env TermPost tid exits (callers ++ [caller_fr]) fr7 up bb7Blk
      (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb hblk7 rfl rfl P7)
    · iintro ⟨#Hinner7, Hfpts7, HL_tok7, Htok7, Hother7, Hret_pts7, Hpost7⟩
      ihave Hldf := iwp_evalValue_load_local_noSafePtrs (threadWP env TermPost) NoErrPost tid
        { stack := (callers ++ [caller_fr]) ++ [fr7], state := .Enabled, unwind_payloads := up } env
        fr7 flagTmpLoc (.Int cacheU8IntTy) flagTmpPtr (.own 1) (.Int fInit)
        (Thread.curFrame_append_singleton _ _ _ _) hfty6 hloc6 hu8_wf (by cbv) $$ Hfpts7
      iapply IrisITree.wpi_wand $$ Hldf
      iintro %res_f ⟨%hres_f, Hfpts7'⟩; subst hres_f
      iexists fInit, { stack := (callers ++ [caller_fr]) ++ [fr7.jumpToBlock (((SpecMap.empty.insert 0 (cacheBb 8)).2.get fInit).getD postStartBb)], state := .Enabled, unwind_payloads := up }
      isplitr; · (ipureintro; exact ⟨rfl, Thread.jumpToBlock_append_singleton _ _ _ _ _, rfl⟩)
      ihave Hfuninit7 := place_pts_to_uninit X86_64 env (cachePlace flagTmpPtr) (.own 1) (.Int fInit) (.Int cacheU8IntTy) $$ Hfpts7'
      rcases hfInit with rfl | hf12
      · rw [show ((SpecMap.empty.insert (0 : Int) (cacheBb 8)).2.get 0).getD postStartBb = cacheBb 8 by cbv]
        let fr8 : StackFrame (BasicMem X86_64) := fr7.jumpToBlock (cacheBb 8)
        have hblk8 : fr8.func.blocks.get fr8.next_block = some bb8Blk := by
          change fr.func.blocks.get (cacheBb 8) = _; rw [hff]; exact hbb8
        have hfty_ret8 : fr8.func.locals.get retLocal = some entry.retTy := by
          change fr.func.locals.get retLocal = _; rw [hff]; exact hwf.hloc_ret
        have hloc_ret8 : fr8.locals.get retLocal = some ret_ptr := by
          change fr.locals.get retLocal = _
          rw [hflocs, IrisExt.specMap_get_insertOnly_ne _ hwf.hdist_rf.symm]
          simp [SpecMap.get, Std.ReflOrd.compare_self]
        iunfold live_frame_ret_pts at Hret_pts7
        icases Hret_pts7 with ⟨%rid, %rsz, %ral, %⟨_, hrprov, hrpos, hral, hrlay, hrinb⟩, Hrtok, Hrlive_uninit⟩
        iapply (live_wp_call_frame containers_widePtrWf env TermPost tid exits (callers ++ [caller_fr]) fr8 up bb8Blk
          innerFnName (.Ptr .FnPtr) func.calling_convention [] retLocal postStartBb none innerFn innerFnPtr ret_ptr
          entry.retTy entry.retTy
          (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok X86_64 env entry 0 ∗ OtherToks))
          (fun ret_val => iprop(entry.P ret_val ∗ (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env entry fPub) ∗ OtherToks))
          hblk8 rfl rfl hfty_ret8 hloc_ret8 hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet rfl hAbi
          iprop(cacheEntryLockTok X86_64 env entry 0 ∗ OtherToks) iprop(emp) []
          (by iintro ⟨Ht, Ho⟩; iapply evalArgsWP_nil; dsimp only [listSep]; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { itrivial }; isplitl [Ht Ho]; { isplitr; { ipureintro; rfl }; iframe Ht Ho }; itrivial)
          (by rw [hInnerArgs]; rfl)
          (by intro loc _ _ hm; rw [hInnerArgs] at hm; simp at hm))
        inext
        isplitl [Hrlive_uninit]; · iexact Hrlive_uninit
        isplitl [Htok7 Hother7]; · iframe Htok7 Hother7
        isplitr; · iexact Hinner7
        iintro %ret_val _ ⟨#_, ⟨%fPub, %hfPub, Htok_after⟩, Hother_after⟩ Hret_val_live
        ihave Hrlive_uninit_after := live_place_pts_to_uninit env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_val entry.retTy $$ Hret_val_live
        let fr_post : StackFrame (BasicMem X86_64) := fr8.jumpToBlock postStartBb
        iapply (cfg_region_wp_exit env TermPost tid exits postStartBb
          { stack := (callers ++ [caller_fr]) ++ [fr_post], state := .Enabled, unwind_payloads := up })
        isplitr; · (ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) fr_post .Enabled up)
        rw [show ((callers ++ [caller_fr]) ++ [fr_post] : SpecList (StackFrame (BasicMem X86_64))) = callers ++ [caller_fr, fr_post] by simp]
        iapply Hpost7 $$ %fr_post
        isplitr; · (ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩)
        isplitl [HL_tok7]; · iexact HL_tok7
        isplitl [Htok_after]
        · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => cacheEntryReadyToPublish X86_64 env e)).2
          unfold cacheEntryReadyToPublish; ileft; iexists fPub; isplitr; · (ipureintro; exact hfPub)
          iexact Htok_after
        isplitl [Hother_after]; · iexact Hother_after
        isplitl [Hfuninit7]; · iexact Hfuninit7
        unfold live_frame_ret_pts; iexists rid, rsz, ral
        have hloc_in_ret : fr_post.locals.get fr_post.func.ret = some ret_ptr := by
          change fr.locals.get fr.func.ret = some ret_ptr
          rw [hff, hwf.hret]; exact hloc_ret8
        isplitr; · (ipureintro; exact ⟨hloc_in_ret, hrprov, hrpos, hral, hrlay, hrinb⟩)
        iframe Hrtok Hrlive_uninit_after
      · have hsw712 : ((SpecMap.empty.insert (0 : Int) (cacheBb 8)).2.get fInit).getD postStartBb = postStartBb := by
          rcases hf12 with rfl | rfl <;> cbv
        rw [hsw712]
        let fr_post : StackFrame (BasicMem X86_64) := fr7.jumpToBlock postStartBb
        iapply (cfg_region_wp_exit env TermPost tid exits postStartBb
          { stack := (callers ++ [caller_fr]) ++ [fr_post], state := .Enabled, unwind_payloads := up })
        isplitr; · (ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) fr_post .Enabled up)
        rw [show ((callers ++ [caller_fr]) ++ [fr_post] : SpecList (StackFrame (BasicMem X86_64))) = callers ++ [caller_fr, fr_post] by simp]
        iapply Hpost7 $$ %fr_post
        isplitr; · (ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩)
        isplitl [HL_tok7]; · iexact HL_tok7
        isplitl [Htok7]
        · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => cacheEntryReadyToPublish X86_64 env e)).2
          unfold cacheEntryReadyToPublish; ileft; iexists fInit; isplitr; · (ipureintro; exact hf12)
          iexact Htok7
        isplitl [Hother7]; · iexact Hother7
        isplitl [Hfuninit7]; · iexact Hfuninit7
        iunfold live_frame_ret_pts at Hret_pts7
        unfold live_frame_ret_pts
        dsimp only [fr_post, fr7, StackFrame.jumpToBlock]
        iexact Hret_pts7
    · inext; dsimp only [P7]; iframe Hinner6 Hfpts7 HL_tok6 Htok6' Hother6 Hret_pts6 Hpost6
  · inext; dsimp only [P6]; iframe Hinv' HinnerSpec HL_tok Htok Hother Hfuninit Hret_pts Hpost

theorem gcBox_cfg_region_wp_intrinsic_local {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (intrinsic : IntrinsicOp) (arguments : SpecList ValueExpr)
    (tmpLoc : LocalName) (tmpPtr : MrThinPtr) (tmpTy : MiniRust.Ty) (nb : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic intrinsic arguments (.Local tmpLoc) (some nb))
    (hfty : fr.func.locals.get tmpLoc = some tmpTy) (hloc : fr.locals.get tmpLoc = some tmpPtr)
    (htmp_wf : tmpTy.Wf X86_64 env.prog)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      WPi (embedLangStep tid
        (SpecList.mapStateM arguments
          ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem X86_64))
          fun arg th => th.evalValueLang env arg).run) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤
        {{ fun (evalArgs, th2) =>
          WPi (embedLangStep tid (th2.evalIntrinsicLang env intrinsic evalArgs tmpTy).run) @>
            langH X86_64 (threadWP env TermPost) NoErrPost; ⊤
            {{ fun (v, th3) =>
              iprop(⌜th3 = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }⌝ ∗
                val_valid X86_64 env v tmpTy ∗
                place_pts_uninit X86_64 env (cachePlace tmpPtr) (.own 1) tmpTy ∗
                (place_pts X86_64 env (cachePlace tmpPtr) (.own 1) v tmpTy -∗
                  cfg_region_wp env TermPost tid exits
                    { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) }} }}) :
    ▷ P ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iapply (cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk intrinsic arguments (.Local tmpLoc) nb hblk heq hterm P)
  iintro HP
  iapply (iwp_evalTerminator_intrinsic containers_widePtrWf (threadWP env TermPost) TermPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env intrinsic arguments (.Local tmpLoc) nb _ P) $$ HP
  iintro HP
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up tmpLoc tmpTy tmpPtr hfty hloc
  iapply IrisITree.wpi_wand $$ Hpl
  iintro %rp %hrp; subst hrp; dsimp only
  ihave Hargs := hstep $$ HP
  iapply IrisITree.wpi_wand $$ Hargs
  iintro %ea; rcases ea with ⟨evalArgs, th2⟩; iintro Hintr
  iapply IrisITree.wpi_wand $$ Hintr
  iintro %res; rcases res with ⟨v, th3⟩
  iintro ⟨%hth3, Hvv, Hun, Hk⟩; subst hth3
  iexists { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }
  isplitr; · (ipureintro; exact ⟨htmp_wf, Thread.jumpToBlock_append_singleton _ _ _ _ _⟩)
  isplitl [Hvv]; · iexact Hvv
  isplitl [Hun]; · iexact Hun
  iintro Hpts
  isplitr; · (ipureintro; rfl)
  iapply Hk $$ Hpts

-- `zstConstOuterMfn` (`gcFn32` -> `gcFn40`)
private theorem gcBox_zstConstOuter_core {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (eL eI eU : PromotedCacheEntry GF) (idZst : AllocId)
    (lockG flagG bufG tgtG : GlobalName)
    (hL : lockG = ⟨mkName 561⟩) (hF : flagG = ⟨mkName 565⟩)
    (hB : bufG = ⟨mkName 564⟩) (hT : tgtG = ⟨mkName 566⟩) :
    let eZ : PromotedCacheEntry GF :=
      { flagName := flagG
        retBufName := bufG
        retTy := stdGlobalRefTy
        InitRes := iprop(alloc_alive (T := X86_64) idZst .Global ⟨8⟩ (.own 1) ∗ promotedZstConstInitRes env tgtG)
        P := promotedZstConstPred env tgtG
        hP_pers := fun _ => inferInstance }
    staticInitLockInv X86_64 gcCacheN env lockG [eL, eZ, eI, eU] ⊢@{IProp GF}
      live_fn_spec env TermPost gcFn32 (fun args => iprop(⌜args = []⌝)) (promotedZstConstPred env tgtG) := by
  subst hL hF hB hT
  intro eZ
  change staticInitLockInv X86_64 gcCacheN env ⟨mkName 561⟩ [eL, eZ, eI, eU] ⊢@{IProp GF}
    live_fn_spec env TermPost gcFn32 (fun args => iprop(⌜args = []⌝)) eZ.P
  obtain ⟨pIn, hpIn, hfrIn, hwfIn, hvszIn⟩ :=
    gc_dom_resolve env hpc hdom ⟨mkName 40⟩ gcFn40 gcFn40_get
  have hwfOut := function_wf_of_initOk containersMonoProg_initOk gcFn32_get
  have hu8_wf : (MiniRust.Ty.Int cacheU8IntTy).Wf X86_64 env.prog := by
    unfold MiniRust.Ty.Wf cacheU8IntTy MiniRust.Ty.checkWf IntType.checkWf; rfl
  have hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog := hpc ▸ gc_unit_wf _
  have hret_wf : eZ.retTy.Wf X86_64 env.prog := hpc ▸ gc_stdGlobalRefTy_wf
  have hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize X86_64) := by decide
  have hmemZ : eZ ∈ [eL, eZ, eI, eU] := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hwfZ_in : PromotedCacheInnerWf gcFn40 ⟨mkName 565⟩ ⟨mkName 564⟩ stdGlobalRefTy
      (ln 0) (ln 2) (ln 3) (cacheBb 1) (cacheBb 2) (cacheBb 3) (cacheBb 4) (cacheBb 5) (cacheBb 6) (cacheBb 0) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, gc_ne_of_beq_false rfl, gc_ne_of_beq_false rfl, gc_ne_of_beq_false rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hwfZ_out : PromotedCacheOuterWf gcFn32 ⟨mkName 561⟩ ⟨mkName 565⟩ ⟨mkName 564⟩ stdGlobalRefTy
      (ln 0) (ln 1) (ln 2) (cacheBb 6) (cacheBb 9) (cacheBb 10) [⟨mkName 565⟩] :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, gc_ne_of_beq_false rfl, gc_ne_of_beq_false rfl, gc_ne_of_beq_false rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, ⟨cacheBb 10, rfl, .nil _ rfl⟩, rfl⟩
  have hAbiZ : checkAbiCompatibility eZ.retTy eZ.retTy = .ret true := by
    dsimp only [eZ, stdGlobalRefTy, shrRefTy]; rw [checkAbiCompatibility.eq_def]; cbv
  iintro #Hinv
  ihave #Hin := gcBox_zstConstInner_live_fn_spec env TermPost gcCacheN gcFn40 ⟨mkName 561⟩ ⟨mkName 566⟩
    [eL, eZ, eI, eU] eZ unitPointee cacheRawPtrTy (ln 0) (ln 2) (ln 3)
    (cacheBb 1) (cacheBb 2) (cacheBb 3) (cacheBb 4) (cacheBb 5) (cacheBb 6) (cacheBb 0)
    rfl rfl rfl rfl (by dsimp only [eZ]; iintro ⟨_, H⟩; iexact H) rfl
    hwfZ_in hmemZ hret_wf hu8_wf hunit_wf hvszIn hmax1 rfl $$ Hinv
  iapply (live_fn_spec_promotedZstConst_outer containers_widePtrWf env TermPost gcCacheN gcFn32
    ⟨mkName 561⟩ ⟨mkName 566⟩ [eL, eZ, eI, eU] eZ unitPointee ⟨mkName 40⟩ gcFn40
    (ln 0) (ln 1) (ln 2) (cacheBb 9) (cacheBb 10) rfl rfl rfl hwfZ_out hmemZ
    rfl rfl rfl hret_wf hu8_wf hunit_wf hwfOut.2 hmax1
    pIn hpIn hfrIn hwfIn hvszIn rfl rfl hAbiZ rfl)
  isplitr; · iexact Hinv
  iexact Hin

theorem gcBox_zstConstOuter_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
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
      live_fn_spec env TermPost gcFn32
        (fun args => iprop(⌜args = []⌝))
        (promotedZstConstPred env gcZstTargetGlobName) :=
  gcBox_zstConstOuter_core env hpc TermPost hdom
    (gcLayoutCacheEntry idLay) (gcIsizeMaxCacheEntry idIsize) (gcUsizeMaxCacheEntry idUsize) idZst
    gcLockGlobName gcZstFlagGlobName gcZstBufGlobName gcZstTargetGlobName
    gcLockGlobName_eq gcZstFlagGlobName_eq gcZstBufGlobName_eq gcZstTargetGlobName_eq

-- `usize::MAX` inner (`gcFn132`)
theorem gcBox_usizeMaxInner_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (idLay idZst idIsize idUsize : AllocId) (Extra : IProp GF := emp) :
    let eL := gcLayoutCacheEntry (GF := GF) idLay
    let eZ := gcZstCacheEntry (GF := GF) env idZst
    let eI := gcIsizeMaxCacheEntry (GF := GF) idIsize
    let eU := gcUsizeMaxCacheEntry (GF := GF) idUsize
    staticInitLockInv X86_64 gcCacheN env gcLockGlobName [eL, eZ, eI, eU] ⊢@{IProp GF}
      live_fn_spec env TermPost gcFn132
        (fun args => iprop(⌜args = []⌝ ∗
          (∃ fIn : Int, ⌜fIn = 0 ∨ fIn = 1 ∨ fIn = 2⌝ ∗ cacheEntryLockTok X86_64 env eU fIn) ∗ Extra))
        (fun ret_val => iprop(⌜ret_val = .Int 18446744073709551615⌝ ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eU fPub) ∗ Extra)) := by
  intro eL eZ eI eU
  have hwf132 := function_wf_of_initOk containersMonoProg_initOk gcFn132_get
  have hu8_wf : (MiniRust.Ty.Int cacheU8IntTy).Wf X86_64 env.prog := by
    unfold MiniRust.Ty.Wf cacheU8IntTy MiniRust.Ty.checkWf IntType.checkWf; rfl
  have hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog := hpc ▸ gc_unit_wf _
  have hret_wf : eU.retTy.Wf X86_64 env.prog := hpc ▸ gc_u64_wf _
  have hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize X86_64) := by decide
  have hmemU : eU ∈ [eL, eZ, eI, eU] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
  have hwfU : PromotedCacheInnerWf gcFn132 eU.flagName eU.retBufName eU.retTy
      (ln 0) (ln 1) (ln 2) (cacheBb 1) (cacheBb 2) (cacheBb 3) (cacheBb 4) (cacheBb 5) (cacheBb 6) (cacheBb 0) := by
    dsimp only [eU, gcUsizeMaxCacheEntry]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change _ ⊢@{IProp GF} live_fn_spec env TermPost gcFn132 _ (fun ret_val => iprop(eU.P ret_val ∗
    (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eU fPub) ∗ Extra))
  iintro #Hinv
  iapply (live_fn_spec_promotedCacheInner containers_widePtrWf env TermPost gcCacheN gcFn132
    gcLockGlobName [eL, eZ, eI, eU] eU (ln 0) (ln 1) (ln 2)
    (cacheBb 1) (cacheBb 2) (cacheBb 3) (cacheBb 4) (cacheBb 5) (cacheBb 6) (cacheBb 0)
    hwfU hmemU hret_wf hu8_wf hunit_wf hwf132.2 hmax1 Extra)
  isplitr; · iexact Hinv
  isplitr; · iapply (cacheCheckDerefProp_of_noSafePtrs env TermPost eU.retTy eU.P (by dsimp only [eU, gcUsizeMaxCacheEntry]; exact gc_u64_noSafePtrs))
  unfold livePromotedCacheInnerBody; imodintro
  iintro %tid %callers %caller_fr %fr_in %nb %ub %caller_ret_ptr %ret_ptr %up %rid %rsz %ral %exits
    %⟨hff, hfspa, hfbb, hfstmt, hfex, hflocs, hrprov, _, _, hrlay⟩ #_ _ Hextra Hret_pts Hk
  iunfold live_frame_ret_pts at Hret_pts
  icases Hret_pts with ⟨%rid', %rsz', %ral', %⟨_, hrprov', _, _, hrlay', _⟩, Hrtok, Hrlive_uninit⟩
  have hrid_eq : rid' = rid := by rw [hrprov] at hrprov'; cases hrprov'; rfl
  have hsz_eq : rsz' = rsz := by rw [hrlay] at hrlay'; cases hrlay'; rfl
  have hal_eq : ral' = ral := by rw [hrlay] at hrlay'; cases hrlay'; rfl
  subst hrid_eq hsz_eq hal_eq
  let blk0 := bbAt gcFn132 (cacheBb 0)
  have hblk0 : fr_in.func.blocks.get fr_in.next_block = some blk0 := by rw [hff, hfbb]; rfl
  have hne0 : (fr_in.next_stmt == blk0.statements.len) = false := by rw [hfstmt]; rfl
  have hst0 : blk0.statements.indexAtM fr_in.next_stmt =
      .ret (.Assign (.Local (ln 0)) (.UnOp (.Int .BitNot) (.Constant (.Int 0) u64Ty))) := by rw [hfstmt]; rfl
  have hfty0 : fr_in.func.locals.get (ln 0) = some u64Ty := by rw [hff]; rfl
  have hloc0 : fr_in.locals.get (ln 0) = some ret_ptr := by rw [hflocs]; rfl
  rw [show (callers ++ [caller_fr, fr_in] : SpecList (StackFrame (BasicMem X86_64))) = (callers ++ [caller_fr]) ++ [fr_in] by simp]
  iapply (gcBox_assign_pure_uninit env TermPost tid exits (callers ++ [caller_fr]) fr_in up blk0
    (ln 0) (.UnOp (.Int .BitNot) (.Constant (.Int 0) u64Ty)) u64Ty (.Int 18446744073709551615) ret_ptr
    hblk0 hne0 hst0 hfty0 hloc0 (by dsimp only [eU, gcUsizeMaxCacheEntry] at hret_wf; exact hret_wf)
    (fun th => by
      rw [Thread.evalValueLang.eq_def]; dsimp only
      rw [Thread.evalValueLang.eq_def]
      dsimp only [GlobalEnv.evalConstant, GlobalEnv.evalUnOpLang, Bind.bind, Pure.pure,
        ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.pure, ExceptT.bindCont, ExceptT.lift,
        liftM, monadLift, MonadLift.monadLift, Specr.ITree.bind, Specr.ITree.pure, Specr.ITree.liftPanic]
      have hev : GlobalEnv.evalIntUnOp .BitNot 0 u64IntTy = .ret (.ok 18446744073709551615) := by cbv
      rw [hev]; dsimp only [Specr.ITree.bind, ExceptT.bindCont]
      have hchk : env.checkValue (.Int 18446744073709551615) (.Int u64IntTy) = .ret (.ok ()) := by
        rw [GlobalEnv.checkValue.eq_def]; dsimp only
        have hrep : u64IntTy.canRepresent 18446744073709551615 = true := by decide
        rw [hrep]; rfl
      rw [hchk]; rfl)
    (by unfold val_valid; ipureintro; decide))
  inext; isplitl [Hrlive_uninit]; · (dsimp only [eU, gcUsizeMaxCacheEntry]; iexact Hrlive_uninit)
  iintro Hret_live
  let fr1 : StackFrame (BasicMem X86_64) := { fr_in with next_stmt := fr_in.next_stmt + 1 }
  have heq1 : (fr1.next_stmt == blk0.statements.len) = true := by change (fr_in.next_stmt + 1 == 1) = true; rw [hfstmt]; rfl
  iapply (cfg_region_wp_goto env TermPost tid exits (callers ++ [caller_fr]) fr1 up blk0 (cacheBb 4) hblk0 heq1 rfl)
  inext
  let fr_sr : StackFrame (BasicMem X86_64) := fr1.jumpToBlock (cacheBb 4)
  iapply (cfg_region_wp_exit env TermPost tid exits (cacheBb 4)
    { stack := (callers ++ [caller_fr]) ++ [fr_sr], state := .Enabled, unwind_payloads := up })
  isplitr; · (ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) fr_sr .Enabled up)
  rw [show ((callers ++ [caller_fr]) ++ [fr_sr] : SpecList (StackFrame (BasicMem X86_64))) = callers ++ [caller_fr, fr_sr] by simp]
  iapply Hk $$ %fr_sr %(.Int 18446744073709551615)
  isplitr; · (ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩)
  isplitl [Hrtok]; · iexact Hrtok
  isplitl [Hret_live]; · (dsimp only [eU, gcUsizeMaxCacheEntry, cachePlace]; iexact Hret_live)
  isplitr; · (dsimp only [eU, gcUsizeMaxCacheEntry]; ipureintro; rfl)
  iexact Hextra

-- Cached fast-path branch (`fIn ∈ {1, 2}`, `b6 -> b10`) for `gcFn119` (`isize::MAX` inner)
@[reducible] private def gcLiveLocalsMap {b : LocalName} {m : SpecMap LocalName MrThinPtr}
    {l : List (LocalName × MrThinPtr)} (_ : LiveLocals b m l) : SpecMap LocalName MrThinPtr := m

private theorem gcBox_isizeMaxInner_cached_branch {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (callers : List (StackFrame (BasicMem X86_64))) (caller_fr : StackFrame (BasicMem X86_64))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : MrThinPtr)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (fr_locals : SpecMap LocalName MrThinPtr) (ret_ptr pt5 : MrThinPtr) (id0 id5 : AllocId)
    (idIsize : AllocId) (fIn : Int) (hf12 : fIn = 1 ∨ fIn = 2)
    (TokU Extra : IProp GF)
    (hwf_i64 : stdI64Ty.Wf X86_64 env.prog)
    (hu8_wf : (MiniRust.Ty.Int cacheU8IntTy).Wf X86_64 env.prog)
    (hlive : LiveLocals (ln 1) (fr_locals.insertOnly (ln 5) pt5) [((ln 5), pt5), (gcFn119.ret, ret_ptr)])
    (hprov0 : ret_ptr.provenance = some (id0, ()))
    (hprov5 : pt5.provenance = some (id5, ())) :
    let eI := gcIsizeMaxCacheEntry (GF := GF) idIsize
    let Post119 : MrValue → IProp GF := fun ret_val => iprop(⌜ret_val = .Int 9223372036854775807⌝ ∗
      (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eI fPub) ∗ TokU ∗ Extra)
    live_place_pts X86_64 env (cachePlace pt5) (.own 1) (.Int fIn) (.Int cacheU8IntTy) -∗
    stackSlotTok X86_64 id5 .Stack pt5.addr (Size.fromBytesConst 1) Align.ONE -∗
    cacheEntryLockTok X86_64 env eI fIn -∗
    TokU -∗ Extra -∗
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty -∗
    live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty -∗
    (∀ ret_val caller_th',
      ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
      Post119 ret_val -∗
      live_place_pts X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdI64Ty -∗
      threadWP env TermPost tid caller_th') -∗
    cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++
          [{ func := gcFn119, locals := fr_locals.insertOnly (ln 5) pt5,
             stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
             next_block := cacheBb 6, next_stmt := 0, extra := () }],
        state := .Enabled, unwind_payloads := up } := by
  intro eI Post119
  have hf0 : gcFn119.locals.get (ln 0) = some stdI64Ty := rfl
  have hf5 : gcFn119.locals.get (ln 5) = some (.Int cacheU8IntTy) := rfl
  have hlay_i64 : stdI64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
  have hlay_u8 : (MiniRust.Ty.Int cacheU8IntTy).layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := by decide
  have hbb6 : gcFn119.blocks.get (cacheBb 6) = some (bbAt gcFn119 (cacheBb 6)) := rfl
  have hbb10 : gcFn119.blocks.get (cacheBb 10) = some (bbAt gcFn119 (cacheBb 10)) := rfl
  have hge5 : compare (ln 1) (ln 5) ≠ .gt := by decide
  have hne05 : ln 0 ≠ ln 5 := by decide
  let t5 := ln 5
  iintro Hp5 Htok5 HtokI HtokU Hextra Htok0 Hun0 Hdst Hcont
  have hsw12 : (((switchInfo (bbAt gcFn119 (cacheBb 6))).1.get fIn).getD (cacheBb 10)) = cacheBb 10 := by
    rcases hf12 with rfl | rfl <;> decide
  iapply (std_live_wp_switch_int (d := fIn) (fallback := cacheBb 10) (target := cacheBb 10))
  { exact hbb6 }; { rfl }; { rfl }; { exact hsw12 }; { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hu8_wf }
  inext; isplitl [Hp5]; { iexact Hp5 }; iintro Hp5; dsimp only [StackFrame.jumpToBlock]
  std_sd_hb hlive Htok5 Hp5 at t5 with hbb10, hf5
  icases (cacheEntryLockTok_published_witness env eI fIn hf12) $$ HtokI with
    ⟨HtokI_c, %retBufPtr_c, %v_c, %⟨hgetB_c, hinbB_c⟩, #Hro_c, _, #HP_c⟩
  ihave %hvc_eq :=
    (show eI.P v_c ⊢@{IProp GF} ⌜v_c = .Int 9223372036854775807⌝ from by dsimp only [eI, gcIsizeMaxCacheEntry]; exact .rfl) $$ HP_c
  subst hvc_eq
  iunfold global_ro_pts at Hro_c
  icases Hro_c with ⟨%_, #Hro_pts⟩
  ieval (dsimp only [eI, gcIsizeMaxCacheEntry]) at Hro_pts
  icases place_pts_decode (GF := GF) X86_64 env (cachePlace retBufPtr_c) .discard (.Int 9223372036854775807) stdI64Ty $$ Hro_pts with
    ⟨%_, %_, Hraw_b, #_⟩
  iunfold place_pts_raw at Hraw_b
  icases Hraw_b with ⟨%_, %_, %_, %_, %_, %_, %sz_b, %al_b, %⟨_, _, _, hblopt, _, hal_b, _⟩, #_, _⟩
  have hal_eq_b : al_b = gcAl8 := (LayoutStrategy.Sized.inj (Option.some.inj (hblopt.symm.trans hlay_i64))).2
  subst hal_eq_b
  have hplace_bc : ({ ptr := retBufPtr_c.widen none, aligned := gcAl8.isAligned (retBufPtr_c.widen none).thin_pointer.addr } : MrPlace) = cachePlace retBufPtr_c := by
    simp only [cachePlace, ThinPointer.widen] at hal_b ⊢; simp [hal_b]
  have hinbBc0 : SpecInt.inBounds (retBufPtr_c.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
    simpa [Size.bytes, Size.ZERO] using hinbB_c
  have hptrBc0 : ({ addr := retBufPtr_c.addr + Size.ZERO.bytes, provenance := retBufPtr_c.provenance } : MrThinPtr) = retBufPtr_c := by
    rcases retBufPtr_c with ⟨a, p⟩; simp [Size.bytes, Size.ZERO]
  have hloc0_10 := hlive.get (by live_mem : (ln 0, ret_ptr) ∈ _)
  let Kcaller : IProp GF := iprop(∀ ret_val caller_th',
    ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
    Post119 ret_val -∗
    live_place_pts X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdI64Ty -∗
    threadWP env TermPost tid caller_th')
  let P10 : IProp GF := iprop(
    place_pts X86_64 env (cachePlace retBufPtr_c) .discard (.Int 9223372036854775807) stdI64Ty ∗
    live_place_pts_uninit X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty ∗
    cacheEntryLockTok X86_64 env eI fIn ∗ TokU ∗ Extra ∗
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr gcSz8 gcAl8 ∗
    live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty ∗
    Kcaller)
  iapply (live_wp_assign_place_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up (bbAt gcFn119 (cacheBb 10))
    (.Local (ln 0)) (.Load (.Deref (cachePtrExpr eI.retBufName) stdI64Ty)) P10 hbb10 rfl rfl)
  · iintro HP10
    iapply (wpi_apply_frame_emp P10
      (wpi_evalPlace_local_pure env TermPost tid (callers ++ [caller_fr]) _ up (ln 0) stdI64Ty ret_ptr hf0 hloc0_10)) $$ HP10
    intro ((rp0, rt0), th10_a)
    iintro ⟨%hrp0, Hro_pts10, Hun0, HtokI_c, HtokU, Hextra, Htok0, Hdst, Hcont⟩
    rcases Prod.mk.inj hrp0 with ⟨hrp0_pt, rfl⟩
    rcases Prod.mk.inj hrp0_pt with ⟨rfl, rfl⟩; dsimp only
    iapply (iwp_evalValue_load_noSafePtrs (threadWP env TermPost) NoErrPost tid _ env (.Deref (cachePtrExpr eI.retBufName) stdI64Ty) _ P10)
    · iintro ⟨Hro_pts10, Hun0, HtokI_c, HtokU, Hextra, Htok0, Hdst, Hcont⟩
      iapply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env (cachePtrExpr eI.retBufName) stdI64Ty _ P10)
      · iintro ⟨Hro_pts10, Hun0, HtokI_c, HtokU, Hextra, Htok0, Hdst, Hcont⟩
        iapply IrisITree.wpi_wand
        · iapply (iwp_evalValue_constant_globalPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env
            { name := eI.retBufName, offset := Size.ZERO } cacheRawPtrTy retBufPtr_c hgetB_c hinbBc0)
          itrivial
        iintro %rbc %hrbc; rw [hptrBc0] at hrbc; subst hrbc; dsimp only
        iexists retBufPtr_c.widen none, .Raw .None, (.Sized gcSz8 gcAl8), gcAl8
        isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl, Ty.layout_eq_ret_of_layout? X86_64 stdI64Ty _ hlay_i64, rfl⟩)
        rw [hplace_bc]
        iexists .discard, (.Int 9223372036854775807)
        isplitr; · (ipureintro; exact ⟨hwf_i64, by cbv⟩)
        isplitl [Hro_pts10]; · iexact Hro_pts10
        iintro _
        isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, hwf_i64⟩)
        isplitl [Hun0]; · iexact Hun0
        isplitr; · (unfold val_valid; ipureintro; decide)
        iintro Hp0
        iexists (callers ++ [caller_fr]),
          { func := gcFn119, locals := gcLiveLocalsMap hlive,
            stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
            next_block := cacheBb 10, next_stmt := 0 + 1, extra := () }
        isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
        iapply (live_wp_return_fn_live containers_widePtrWf (Post := Post119))
        { exact hbb10 }; { rfl }; { rfl }; { rfl }; { exact hf0 }
        { exact hlive.get (by live_mem) }
        { apply hlive.perm_ret []; { live_mem }; { rw [std_removeLocal_cons_eq, std_removeLocal_nil] } }
        { exact hprov0 }; { exact hlay_i64 }; { exact hwf_i64 }; { cbv }
        isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
        isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
        isplitr [HtokI_c HtokU Hextra]; { dsimp only [listSep]; itrivial }
        dsimp only [Post119]; isplitr; { ipureintro; rfl }
        isplitl [HtokI_c]; { iexists fIn; isplitr; { ipureintro; exact hf12 }; iexact HtokI_c }
        iframe HtokU Hextra
      · dsimp only [P10]; iframe Hro_pts10 Hun0 HtokI_c HtokU Hextra Htok0 Hdst Hcont
    · dsimp only [P10]; iframe Hro_pts10 Hun0 HtokI_c HtokU Hextra Htok0 Hdst Hcont
  · inext; dsimp only [P10]; iframe Hro_pts Hun0 HtokI_c HtokU Hextra Htok0 Hdst Hcont

-- Store + atomic-publish tail (`b8 -> b9`) for `gcFn119` (`isize::MAX` inner, `fIn = 0` branch)
private theorem gcBox_isizeMaxInner_publish_tail {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (callers : List (StackFrame (BasicMem X86_64))) (caller_fr : StackFrame (BasicMem X86_64))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : MrThinPtr)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (locs_b8 : SpecMap LocalName MrThinPtr) (ret_ptr pt2 pt3 flagPtrI retBufPtrI : MrThinPtr)
    (id0 id2 id3 idLay idZst idIsize idUsize : AllocId)
    (fU_pub : Int) (hfU_pub : fU_pub = 1 ∨ fU_pub = 2)
    (Extra : IProp GF)
    (hwf_i64 : stdI64Ty.Wf X86_64 env.prog)
    (hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog)
    (hlive : LiveLocals (ln 1) locs_b8 [((ln 3), pt3), ((ln 2), pt2), (gcFn119.ret, ret_ptr)])
    (hprov0 : ret_ptr.provenance = some (id0, ()))
    (hprov2 : pt2.provenance = some (id2, ()))
    (hprov3 : pt3.provenance = some (id3, ()))
    (hgetFI : env.global_ptrs.get (gcIsizeMaxCacheEntry (GF := GF) idIsize).flagName = some flagPtrI)
    (hinbFI : SpecInt.inBounds flagPtrI.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hgetBI : env.global_ptrs.get (gcIsizeMaxCacheEntry (GF := GF) idIsize).retBufName = some retBufPtrI)
    (hinbBI : SpecInt.inBounds retBufPtrI.addr .Unsigned (Target.ptrSize X86_64) = true) :
    let eL := gcLayoutCacheEntry (GF := GF) idLay
    let eZ := gcZstCacheEntry (GF := GF) env idZst
    let eI := gcIsizeMaxCacheEntry (GF := GF) idIsize
    let eU := gcUsizeMaxCacheEntry (GF := GF) idUsize
    let TokU : IProp GF :=
      iprop(∃ fU : Int, ⌜fU = 0 ∨ fU = 1 ∨ fU = 2⌝ ∗ cacheEntryLockTok X86_64 env eU fU)
    let u32Ty : MiniRust.Ty := .Int ⟨.Unsigned, Size.fromBytesConst 4⟩
    let Post119 : MrValue → IProp GF := fun ret_val => iprop(⌜ret_val = .Int 9223372036854775807⌝ ∗
      (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eI fPub) ∗ TokU ∗ Extra)
    staticInitLockInv X86_64 gcCacheN env gcLockGlobName [eL, eZ, eI, eU] -∗
    place_pts_uninit X86_64 env (cachePlace retBufPtrI) (.own 1) eI.retTy -∗
    live_place_pts X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Int 9223372036854775807) stdI64Ty -∗
    cacheEntryFlagHalfTok X86_64 env eI 0 -∗
    cacheEntryLockTok X86_64 env eU fU_pub -∗
    Extra -∗
    stackSlotTok X86_64 id2 .Stack pt2.addr ⟨4⟩ ⟨2⟩ -∗
    live_place_pts X86_64 env { ptr := pt2.widen none, aligned := true } (.own 1) (.Int 1) u32Ty -∗
    stackSlotTok X86_64 id3 .Stack pt3.addr (Size.fromBytesConst 1) Align.ONE -∗
    live_place_pts X86_64 env { ptr := pt3.widen none, aligned := true } (.own 1) (.Bool true) .Bool -∗
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty -∗
    (∀ ret_val caller_th',
      ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
      Post119 ret_val -∗
      live_place_pts X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdI64Ty -∗
      threadWP env TermPost tid caller_th') -∗
    cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++
          [{ func := gcFn119, locals := locs_b8,
             stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
             next_block := { raw := mkName 8 }, next_stmt := 0, extra := () }],
        state := .Enabled, unwind_payloads := up } := by
  intro eL eZ eI eU TokU u32Ty Post119
  let t2 := ln 2; let t3 := ln 3; let t6 := ln 6
  have hf0 : gcFn119.locals.get (ln 0) = some stdI64Ty := rfl
  have hf2 : gcFn119.locals.get (ln 2) = some u32Ty := rfl
  have hf3 : gcFn119.locals.get (ln 3) = some .Bool := rfl
  have hf6 : gcFn119.locals.get (ln 6) = some MiniRust.unitTy := rfl
  have hlay_i64 : stdI64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
  have hlay_u32 : u32Ty.layout? X86_64 = some (.Sized ⟨4⟩ ⟨2⟩) := by decide
  have hlay_unit : MiniRust.unitTy.layout? X86_64 = some (.Sized Size.ZERO Align.ONE) := rfl
  have hsz_unit : Target.validSize X86_64 Size.ZERO = true := by decide
  have hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize X86_64) := by decide
  have hmemI : eI ∈ [eL, eZ, eI, eU] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hbb8 : gcFn119.blocks.get (cacheBb 8) = some (bbAt gcFn119 (cacheBb 8)) := rfl
  have hbb9 : gcFn119.blocks.get (cacheBb 9) = some (bbAt gcFn119 (cacheBb 9)) := rfl
  have hge6 : compare (ln 1) t6 ≠ .gt := by decide
  have hne06 : ln 0 ≠ t6 := gc_ne_of_beq_false rfl
  have hne26 : t2 ≠ t6 := gc_ne_of_beq_false rfl
  have hne36 : t3 ≠ t6 := gc_ne_of_beq_false rfl
  have hinbFI0 : SpecInt.inBounds (flagPtrI.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
    simpa [Size.bytes, Size.ZERO] using hinbFI
  have hptrFI0 : ({ addr := flagPtrI.addr + Size.ZERO.bytes, provenance := flagPtrI.provenance } : MrThinPtr) = flagPtrI := by
    rcases flagPtrI with ⟨a, p⟩; simp [Size.bytes, Size.ZERO]
  have hinbBI0 : SpecInt.inBounds (retBufPtrI.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
    simpa [Size.bytes, Size.ZERO] using hinbBI
  have hptrBI0 : ({ addr := retBufPtrI.addr + Size.ZERO.bytes, provenance := retBufPtrI.provenance } : MrThinPtr) = retBufPtrI := by
    rcases retBufPtrI with ⟨a, p⟩; simp [Size.bytes, Size.ZERO]
  have hloc0_b8 : locs_b8.get (ln 0) = some ret_ptr := hlive.get (by live_mem)
  iintro #Hinv5 HbufI_uninit Hp0 HfhI HtokU' Hextra Htok2 Hp2 Htok3 Hp3 Htok0 Hdst Hcont
  let Kcaller : IProp GF := iprop(∀ ret_val caller_th',
    ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
    Post119 ret_val -∗
    live_place_pts X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdI64Ty -∗
    threadWP env TermPost tid caller_th')
  let P8_st : IProp GF := iprop(
    staticInitLockInv X86_64 gcCacheN env gcLockGlobName [eL, eZ, eI, eU] ∗
    place_pts_uninit X86_64 env (cachePlace retBufPtrI) (.own 1) stdI64Ty ∗
    live_place_pts X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Int 9223372036854775807) stdI64Ty ∗
    cacheEntryFlagHalfTok X86_64 env eI 0 ∗
    cacheEntryLockTok X86_64 env eU fU_pub ∗ Extra ∗
    stackSlotTok X86_64 id2 .Stack pt2.addr ⟨4⟩ ⟨2⟩ ∗
    live_place_pts X86_64 env { ptr := pt2.widen none, aligned := true } (.own 1) (.Int 1) u32Ty ∗
    stackSlotTok X86_64 id3 .Stack pt3.addr (Size.fromBytesConst 1) Align.ONE ∗
    live_place_pts X86_64 env { ptr := pt3.widen none, aligned := true } (.own 1) (.Bool true) .Bool ∗
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr gcSz8 gcAl8 ∗
    live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty ∗
    Kcaller)
  iapply (cfg_region_wp_stmt_wp env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up (bbAt gcFn119 (cacheBb 8))
    (.Assign (.Deref (cachePtrExpr eI.retBufName) stdI64Ty) (.Load (.Local (ln 0)))) hbb8 rfl rfl)
  inext
  iapply (iwp_evalStatement_assign (threadWP env TermPost) NoErrPost tid _ env _ _ _ _ .rfl)
  iapply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env (cachePtrExpr eI.retBufName) stdI64Ty _ P8_st)
  · iintro ⟨#Hinv5, Hbuf_u, Hp0, HfhI, HtokU', Hextra, Htok2, Hp2, Htok3, Hp3, Htok0, Hdst, Hcont⟩
    iapply IrisITree.wpi_wand
    · iapply (iwp_evalValue_constant_globalPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env
        { name := eI.retBufName, offset := Size.ZERO } cacheRawPtrTy retBufPtrI hgetBI hinbBI0)
      itrivial
    iintro %rb %hrb; rw [hptrBI0] at hrb; subst hrb; dsimp only
    iunfold place_pts_uninit at Hbuf_u
    icases Hbuf_u with ⟨%bs_b, Hraw_b⟩
    iunfold place_pts_raw at Hraw_b
    icases Hraw_b with ⟨%bid, %bkind, %bba, %bsz, %bal, %boff, %sz_b, %al_b,
      %⟨hbpa, hbprov, hboff, hblopt, hlay_b, hal_b, hblen⟩, #Hbinfo, Hbsl⟩
    iexists retBufPtrI.widen none, .Raw .None, (.Sized sz_b al_b), al_b
    isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl, hlay_b, rfl⟩)
    have hplace_b : ({ ptr := retBufPtrI.widen none, aligned := al_b.isAligned (retBufPtrI.widen none).thin_pointer.addr } : MrPlace) = cachePlace retBufPtrI := by
      simp only [cachePlace, ThinPointer.widen] at hal_b ⊢; simp [hal_b]
    rw [hplace_b]
    ihave Hld0 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
      { stack := (callers ++ [caller_fr]) ++
          [{ func := gcFn119, locals := locs_b8,
             stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
             next_block := { raw := mkName 8 }, next_stmt := 0, extra := () }],
        state := .Enabled, unwind_payloads := up }
      env
      { func := gcFn119, locals := locs_b8,
        stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
        next_block := { raw := mkName 8 }, next_stmt := 0, extra := () }
      (ln 0) stdI64Ty ret_ptr (.own 1) (.Int 9223372036854775807)
      (Thread.curFrame_append_singleton (callers ++ [caller_fr]) _ .Enabled up) hf0 hloc0_b8 hwf_i64 (by cbv) $$ Hp0
    iapply IrisITree.wpi_wand $$ Hld0
    iintro %rv0 ⟨%hrv0, Hp0⟩; subst hrv0; dsimp only
    isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, hwf_i64⟩)
    isplitl [Hbsl]
    · unfold place_pts_uninit; iexists bs_b; unfold place_pts_raw
      iexists bid, bkind, bba, bsz, bal, boff, sz_b, al_b
      isplitr; · (ipureintro; exact ⟨hbpa, hbprov, hboff, hblopt, hlay_b, hal_b, hblen⟩)
      iframe Hbinfo Hbsl
    isplitr; · (unfold val_valid; ipureintro; decide)
    iintro Hbuf_pl
    iexists (callers ++ [caller_fr]),
      { func := gcFn119, locals := locs_b8,
        stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
        next_block := { raw := mkName 8 }, next_stmt := 0, extra := () }
    isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
    dsimp only
    std_sl_hl hlive pt6 id6 hprov6 Htok6 Hun6 at t6 with hbb8, hf6, hsz_unit
    icases live_place_pts_uninit_acc_write env (cachePlace pt6) (.own 1) MiniRust.unitTy $$ Hun6 with ⟨Hun6_pl, Hclose6⟩
    ihave Hclose6_l := BI.and_elim_l $$ Hclose6
    let P8 : IProp GF := iprop(
      staticInitLockInv X86_64 gcCacheN env gcLockGlobName [eL, eZ, eI, eU] ∗
      cacheEntryFlagHalfTok X86_64 env eI 0 ∗
      place_pts X86_64 env (cachePlace retBufPtrI) (.own 1) (.Int 9223372036854775807) stdI64Ty ∗
      place_pts_uninit X86_64 env (cachePlace pt6) (.own 1) MiniRust.unitTy ∗
      (∀ v', place_pts X86_64 env (cachePlace pt6) (.own 1) v' MiniRust.unitTy -∗
        live_place_pts X86_64 env (cachePlace pt6) (.own 1) v' MiniRust.unitTy) ∗
      stackSlotTok X86_64 id6 .Stack pt6.addr Size.ZERO Align.ONE ∗
      cacheEntryLockTok X86_64 env eU fU_pub ∗ Extra ∗
      stackSlotTok X86_64 id2 .Stack pt2.addr ⟨4⟩ ⟨2⟩ ∗
      live_place_pts X86_64 env { ptr := pt2.widen none, aligned := true } (.own 1) (.Int 1) u32Ty ∗
      stackSlotTok X86_64 id3 .Stack pt3.addr (Size.fromBytesConst 1) Align.ONE ∗
      live_place_pts X86_64 env { ptr := pt3.widen none, aligned := true } (.own 1) (.Bool true) .Bool ∗
      stackSlotTok X86_64 id0 .Stack ret_ptr.addr gcSz8 gcAl8 ∗
      live_place_pts X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Int 9223372036854775807) stdI64Ty ∗
      live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty ∗
      Kcaller)
    iapply (gcBox_cfg_region_wp_intrinsic_local env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up
      (bbAt gcFn119 (cacheBb 8)) .AtomicStore [cachePtrExpr eI.flagName, cacheConstU8 1] t6 pt6 MiniRust.unitTy (cacheBb 9)
      hbb8 rfl rfl hf6 (hlive.get (by live_mem)) hunit_wf P8)
    · iintro ⟨#Hinv8, HfhI, Hbuf_pl, Hun6_pl, Hclose6_l, Htok6, HtokU', Hextra, Htok2, Hp2, Htok3, Hp3, Htok0, Hp0, Hdst, Hcont⟩
      rw [gcBox_mapStateM_cons]
      iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ _)
      iapply IrisITree.wpi_wand
      · iapply (iwp_evalValue_constant_globalPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env
          { name := eI.flagName, offset := Size.ZERO } cacheRawPtrTy flagPtrI hgetFI hinbFI0)
        itrivial
      iintro %rf1 %hrf1; rw [hptrFI0] at hrf1; subst hrf1; dsimp only
      rw [gcBox_mapStateM_cons]; simp only [bind_assoc]
      iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ _)
      iapply IrisITree.wpi_wand
      · iapply (iwp_evalValue_constant_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env 1 (.Int cacheU8IntTy))
        itrivial
      iintro %rf2 %hrf2; subst hrf2; dsimp only
      simp only [SpecList.mapStateM, pure_bind, embedLangStep_pure]; iapply wpi_pure; dsimp only
      ihave Hst1 := staticInitLock_store_flag_1 (threadWP env TermPost) NoErrPost tid _ env
        gcCacheN gcLockGlobName [eL, eZ, eI, eU] eI flagPtrI retBufPtrI (.Int 9223372036854775807) hmemI hmax1 hgetFI hgetBI $$ [HfhI Hbuf_pl]
      · isplitr; { iexact Hinv8 }; isplitl [HfhI]; { iexact HfhI }; dsimp only [eI, gcIsizeMaxCacheEntry]; isplitl [Hbuf_pl]; { iexact Hbuf_pl }; ipureintro; rfl
      iapply IrisITree.wpi_wand $$ Hst1
      iintro %rst ⟨%hrst, HtokI_1⟩; subst hrst; dsimp only
      isplitr; · (ipureintro; rfl)
      isplitr; · (iapply val_valid_unit; itrivial)
      isplitl [Hun6_pl]; · iexact Hun6_pl
      iintro Hpts6_pl
      dsimp only [StackFrame.jumpToBlock]
      ihave Hp6 := Hclose6_l $$ %unitValue Hpts6_pl
      std_sd_hb hlive Htok6 Hp6 at t6 with hbb9, hf6
      iapply (live_wp_return_fn_live containers_widePtrWf (Post := Post119))
      { exact hbb9 }; { rfl }; { rfl }; { rfl }; { exact hf0 }
      { exact hlive.get (by live_mem) }
      { apply hlive.perm_ret [(t3, pt3), (t2, pt2)]; { live_mem }
        { rw [std_removeLocal_cons_ne (by dsimp only; decide), std_removeLocal_cons_ne (by dsimp only; decide), std_removeLocal_cons_eq, std_removeLocal_nil] } }
      { exact hprov0 }; { exact hlay_i64 }; { exact hwf_i64 }; { cbv }
      isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
      isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
      isplitl [Htok2 Hp2 Htok3 Hp3]
      · dsimp only [listSep]
        isplitl [Htok3 Hp3]
        · iapply (live_local_slot_res_of_pts env gcFn119 t3 pt3 id3 (Size.fromBytesConst 1) Align.ONE (.Bool true) .Bool hf3 rfl hprov3)
          iframe Htok3 Hp3
        isplitl [Htok2 Hp2]
        · iapply (live_local_slot_res_of_pts env gcFn119 t2 pt2 id2 ⟨4⟩ ⟨2⟩ (.Int 1) u32Ty hf2 hlay_u32 hprov2)
          iframe Htok2 Hp2
        itrivial
      · dsimp only [Post119]; isplitr; { ipureintro; rfl }
        isplitl [HtokI_1]; { iexists 1; isplitr; { ipureintro; exact Or.inl rfl }; iexact HtokI_1 }
        isplitl [HtokU']
        · iexists fU_pub; isplitr; { ipureintro; rcases hfU_pub with rfl | rfl; { exact Or.inr (Or.inl rfl) }; { exact Or.inr (Or.inr rfl) } }
          iexact HtokU'
        iexact Hextra
    · inext; dsimp only [P8]
      isplitr; { iexact Hinv5 }
      iframe HfhI Hbuf_pl Hun6_pl Hclose6_l Htok6 HtokU' Hextra Htok2 Hp2 Htok3 Hp3 Htok0 Hp0 Hdst Hcont
  · ieval (dsimp only [eI, gcIsizeMaxCacheEntry]) at HbufI_uninit
    dsimp only [P8_st]
    isplitr; { iexact Hinv5 }
    iframe HbufI_uninit Hp0 HfhI HtokU' Hextra Htok2 Hp2 Htok3 Hp3 Htok0 Hdst Hcont

-- `isize::MAX` inner (`gcFn119`, keeping `ln 2 : u32` and `ln 3 : Bool` live until `b9`'s `.Return`)
theorem gcBox_isizeMaxInner_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (idLay idZst idIsize idUsize : AllocId) (Extra : IProp GF := emp) :
    let eL := gcLayoutCacheEntry (GF := GF) idLay
    let eZ := gcZstCacheEntry (GF := GF) env idZst
    let eI := gcIsizeMaxCacheEntry (GF := GF) idIsize
    let eU := gcUsizeMaxCacheEntry (GF := GF) idUsize
    let TokU : IProp GF :=
      iprop(∃ fU : Int, ⌜fU = 0 ∨ fU = 1 ∨ fU = 2⌝ ∗ cacheEntryLockTok X86_64 env eU fU)
    staticInitLockInv X86_64 gcCacheN env gcLockGlobName [eL, eZ, eI, eU] ⊢@{IProp GF}
      live_fn_spec env TermPost gcFn119
        (fun args => iprop(⌜args = []⌝ ∗
          (∃ fIn : Int, ⌜fIn = 0 ∨ fIn = 1 ∨ fIn = 2⌝ ∗ cacheEntryLockTok X86_64 env eI fIn) ∗
          TokU ∗ Extra))
        (fun ret_val => iprop(⌜ret_val = .Int 9223372036854775807⌝ ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eI fPub) ∗
          TokU ∗ Extra)) := by
  intro eL eZ eI eU TokU
  obtain ⟨p132, hp132, hfr132, hwf132, hvsz132⟩ :=
    gc_dom_resolve env hpc hdom ⟨mkName 132⟩ gcFn132 gcFn132_get
  have hwf119 := (function_wf_of_initOk containersMonoProg_initOk gcFn119_get).1
  have hwf_fn : gcFn119.Wf X86_64 env.prog := hpc ▸ hwf119
  let u32IntTy : IntType := ⟨.Unsigned, Size.fromBytesConst 4⟩
  let u32Ty : MiniRust.Ty := .Int u32IntTy
  have hf0 : gcFn119.locals.get (ln 0) = some stdI64Ty := rfl
  have hf1 : gcFn119.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : gcFn119.locals.get (ln 2) = some u32Ty := rfl
  have hf3 : gcFn119.locals.get (ln 3) = some .Bool := rfl
  have hf4 : gcFn119.locals.get (ln 4) = some u64Ty := rfl
  have hf5 : gcFn119.locals.get (ln 5) = some (.Int cacheU8IntTy) := rfl
  have hf6 : gcFn119.locals.get (ln 6) = some MiniRust.unitTy := rfl
  have hwf_i64 : stdI64Ty.Wf X86_64 env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_u64 : u64Ty.Wf X86_64 env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_u32 : u32Ty.Wf X86_64 env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hwf_b : MiniRust.Ty.Bool.Wf X86_64 env.prog := (Function.wf_locals_get hwf_fn hf3).1
  have hu8_wf : (MiniRust.Ty.Int cacheU8IntTy).Wf X86_64 env.prog := (Function.wf_locals_get hwf_fn hf5).1
  have hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog := (Function.wf_locals_get hwf_fn hf6).1
  have hlay_i64 : stdI64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
  have hlay_u64 : u64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
  have hlay_u32 : u32Ty.layout? X86_64 = some (.Sized ⟨4⟩ ⟨2⟩) := by decide
  have hlay_b : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay_u8 : (MiniRust.Ty.Int cacheU8IntTy).layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := by decide
  have hlay_unit : MiniRust.unitTy.layout? X86_64 = some (.Sized Size.ZERO Align.ONE) := rfl
  have hsz_u8 : Target.validSize X86_64 (Size.fromBytesConst 1) = true := by decide
  have hsz_u32 : Target.validSize X86_64 ⟨4⟩ = true := by decide
  have hsz_u64 : Target.validSize X86_64 gcSz8 = true := by decide
  have hsz_b : Target.validSize X86_64 gcSz1 = true := by decide
  have hsz_unit : Target.validSize X86_64 Size.ZERO = true := by decide
  have hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize X86_64) := by decide
  have hmemI : eI ∈ [eL, eZ, eI, eU] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  let t1 := ln 1; let t2 := ln 2; let t3 := ln 3; let t4 := ln 4; let t5 := ln 5; let t6 := ln 6
  have hbb5 : gcFn119.blocks.get (cacheBb 5) = some (bbAt gcFn119 (cacheBb 5)) := rfl
  have hbb6 : gcFn119.blocks.get (cacheBb 6) = some (bbAt gcFn119 (cacheBb 6)) := rfl
  have hbb7 : gcFn119.blocks.get (cacheBb 7) = some (bbAt gcFn119 (cacheBb 7)) := rfl
  have hbb0 : gcFn119.blocks.get (cacheBb 0) = some (bbAt gcFn119 (cacheBb 0)) := rfl
  have hbb1 : gcFn119.blocks.get (cacheBb 1) = some (bbAt gcFn119 (cacheBb 1)) := rfl
  have hbb4 : gcFn119.blocks.get (cacheBb 4) = some (bbAt gcFn119 (cacheBb 4)) := rfl
  have hbb8 : gcFn119.blocks.get (cacheBb 8) = some (bbAt gcFn119 (cacheBb 8)) := rfl
  have hbb9 : gcFn119.blocks.get (cacheBb 9) = some (bbAt gcFn119 (cacheBb 9)) := rfl
  have hbb10 : gcFn119.blocks.get (cacheBb 10) = some (bbAt gcFn119 (cacheBb 10)) := rfl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_0 env TermPost gcFn119 (ln 1) stdI64Ty gcSz8 gcAl8 _ _ rfl hf0 (by decide) hlay_i64 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr id0 fr hlive hprov0
  iintro ⟨⟨#Hinv, %hargs_nil, ⟨%fIn, %hfIn, HtokI⟩, HtokU, Hextra⟩, Htok0, Hun0, Hdst, Hcont⟩
  ihave #Hu132 := gcBox_usizeMaxInner_live_fn_spec env hpc TermPost idLay idZst idIsize idUsize emp $$ Hinv
  ihave Hinv_u := Hinv; ieval (unfold staticInitLockInv) at Hinv_u
  icases Hinv_u with ⟨%_, %⟨_, _, hentriesPtr⟩, _⟩
  obtain ⟨⟨flagPtrI, hgetFI, hinbFI⟩, _⟩ := hentriesPtr eI hmemI
  have hinbFI0 : SpecInt.inBounds (flagPtrI.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
    simpa [Size.bytes, Size.ZERO] using hinbFI
  have hptrFI0 : ({ addr := flagPtrI.addr + Size.ZERO.bytes, provenance := flagPtrI.provenance } : MrThinPtr) = flagPtrI := by
    rcases flagPtrI with ⟨a, p⟩; simp [Size.bytes, Size.ZERO]
  dsimp only [fr]
  have hge5 : compare (ln 1) t5 ≠ .gt := by decide
  have hne05 : ln 0 ≠ t5 := by decide
  std_sl_hl hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb5, hf5, hsz_u8
  icases live_place_pts_uninit_acc_write env (cachePlace pt5) (.own 1) (.Int cacheU8IntTy) $$ Hun5 with ⟨Hun5_pl, Hclose5⟩
  let Post119 : MrValue → IProp GF := fun ret_val => iprop(⌜ret_val = .Int 9223372036854775807⌝ ∗
    (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eI fPub) ∗ TokU ∗ Extra)
  let Kcaller : IProp GF := iprop(∀ ret_val caller_th',
    ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
    Post119 ret_val -∗
    live_place_pts X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdI64Ty -∗
    threadWP env TermPost tid caller_th')
  let Spec132 : IProp GF :=
    live_fn_spec env TermPost gcFn132
      (fun args => iprop(⌜args = []⌝ ∗ TokU ∗ emp))
      (fun ret_val => iprop(⌜ret_val = .Int 18446744073709551615⌝ ∗
        (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eU fPub) ∗ emp))
  let P5 : IProp GF := iprop(
    staticInitLockInv X86_64 gcCacheN env gcLockGlobName [eL, eZ, eI, eU] ∗
    Spec132 ∗
    cacheEntryLockTok X86_64 env eI fIn ∗ TokU ∗ Extra ∗
    place_pts_uninit X86_64 env (cachePlace pt5) (.own 1) (.Int cacheU8IntTy) ∗
    (∀ v', place_pts X86_64 env (cachePlace pt5) (.own 1) v' (.Int cacheU8IntTy) -∗
      live_place_pts X86_64 env (cachePlace pt5) (.own 1) v' (.Int cacheU8IntTy)) ∗
    stackSlotTok X86_64 id5 .Stack pt5.addr (Size.fromBytesConst 1) Align.ONE ∗
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr gcSz8 gcAl8 ∗
    live_place_pts_uninit X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty ∗
    live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty ∗
    Kcaller)
  iapply (gcBox_cfg_region_wp_intrinsic_local env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up
    (bbAt gcFn119 (cacheBb 5)) .AtomicLoad [cachePtrExpr eI.flagName] t5 pt5 (.Int cacheU8IntTy) (cacheBb 6)
    hbb5 rfl rfl hf5 (hlive.get (by live_mem)) hu8_wf P5)
  · iintro ⟨#Hinv5, #Hu132_5, HtokI, HtokU, Hextra, Hun5_pl, Hclose5_l, Htok5, Htok0, Hun0, Hdst, Hcont⟩
    rw [gcBox_mapStateM_cons]
    iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ _)
    iapply IrisITree.wpi_wand
    · iapply (iwp_evalValue_constant_globalPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env
        { name := eI.flagName, offset := Size.ZERO } cacheRawPtrTy flagPtrI hgetFI hinbFI0)
      itrivial
    iintro %r1 %hr1; rw [hptrFI0] at hr1; subst hr1; dsimp only
    simp only [SpecList.mapStateM, pure_bind, embedLangStep_pure]; iapply wpi_pure; dsimp only
    ihave Hld := staticInitLock_atomicLoad_flag_locked (threadWP env TermPost) NoErrPost tid _ env
      gcCacheN gcLockGlobName [eL, eZ, eI, eU] eI flagPtrI fIn hmemI hmax1 hgetFI $$ [HtokI]
    · isplitr; { iexact Hinv5 }; iexact HtokI
    iapply IrisITree.wpi_wand $$ Hld
    iintro %r2 ⟨%hr2, HtokI⟩; subst hr2; dsimp only
    isplitr; · (ipureintro; rfl)
    isplitr; · (unfold val_valid; ipureintro; rcases hfIn with rfl | rfl | rfl <;> decide)
    isplitl [Hun5_pl]; · iexact Hun5_pl
    iintro Hpts5_pl
    dsimp only [StackFrame.jumpToBlock]
    ihave Hp5 := Hclose5_l $$ %(.Int fIn) Hpts5_pl
    rcases hfIn with rfl | hf12
    · -- `fIn = 0`: `b6 -> b7 -> b0 -> b1 -> b4 -> b8 -> b9`
      iapply (std_live_wp_switch_int (d := 0) (fallback := cacheBb 10) (target := cacheBb 7))
      { exact hbb6 }; { rfl }; { rfl }; { decide }; { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hu8_wf }
      inext; isplitl [Hp5]; { iexact Hp5 }; iintro Hp5; dsimp only [StackFrame.jumpToBlock]
      std_sd_hb hlive Htok5 Hp5 at t5 with hbb7, hf5
      std_goto_hb hbb7; dsimp only [StackFrame.jumpToBlock]
      icases (cacheEntryLockTok_0_checkout env eI) $$ HtokI with
        ⟨HfhI, %retBufPtrI, %⟨hgetBI, hinbBI⟩, HbufI_uninit, _⟩
      have hge2 : compare (ln 1) t2 ≠ .gt := by decide
      have hge3 : compare (ln 1) t3 ≠ .gt := by decide
      have hge1 : compare (ln 1) t1 ≠ .gt := by decide
      have hge4 : compare (ln 1) t4 ≠ .gt := by decide
      have hge6 : compare (ln 1) t6 ≠ .gt := by decide
      have hne02 : ln 0 ≠ t2 := gc_ne_of_beq_false rfl
      have hne03 : ln 0 ≠ t3 := gc_ne_of_beq_false rfl
      have hne23 : t2 ≠ t3 := gc_ne_of_beq_false rfl
      have hne01 : ln 0 ≠ t1 := gc_ne_of_beq_false rfl
      have hne12 : t1 ≠ t2 := gc_ne_of_beq_false rfl
      have hne13 : t1 ≠ t3 := gc_ne_of_beq_false rfl
      have hne04 : ln 0 ≠ t4 := gc_ne_of_beq_false rfl
      have hne14 : t1 ≠ t4 := gc_ne_of_beq_false rfl
      have hne24 : t2 ≠ t4 := gc_ne_of_beq_false rfl
      have hne34 : t3 ≠ t4 := gc_ne_of_beq_false rfl
      have hne06 : ln 0 ≠ t6 := gc_ne_of_beq_false rfl
      have hne26 : t2 ≠ t6 := gc_ne_of_beq_false rfl
      have hne36 : t3 ≠ t6 := gc_ne_of_beq_false rfl
      std_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hf2, hsz_u32
      std_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hsz_b
      std_sl_hl hlive pt1 id1 hprov1 Htok1 Hun1 at t1 with hbb0, hf1, hsz_u64
      let i32Ty : MiniRust.Ty := .Int ⟨.Signed, Size.fromBytesConst 4⟩
      have hno_u32 : u32Ty.hasNoSafePtrs = true := by cbv
      iapply (gcBox_assign_pure_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up (bbAt gcFn119 (cacheBb 0))
        t2 (.UnOp (.Cast (.IntToInt u32IntTy)) (.Constant (.Int 1) i32Ty)) u32Ty (.Int 1) pt2
        hbb0 rfl rfl hf2 (hlive.get (by live_mem)) hwf_u32
        (fun th => by
          rw [Thread.evalValueLang.eq_def]; dsimp only
          rw [Thread.evalValueLang.eq_def]
          dsimp only [GlobalEnv.evalConstant, GlobalEnv.evalUnOpLang, GlobalEnv.evalCastOpLang,
            Bind.bind, Pure.pure, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.pure, ExceptT.bindCont,
            liftM, monadLift, MonadLift.monadLift, Specr.ITree.bind, Specr.ITree.pure, Specr.ITree.liftPanic]
          have hb1 : u32IntTy.bringInBounds 1 = 1 := by decide
          rw [hb1])
        (by unfold val_valid; ipureintro; decide))
      inext; isplitl [Hun2]; { iexact Hun2 }; iintro Hp2
      iapply (gcBox_assign_binOp_local_const_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up (bbAt gcFn119 (cacheBb 0))
        t3 t2 (.Rel .Lt) 64 u32Ty u32Ty .Bool (.Int 1) (.Bool true) pt3 pt2 (.own 1)
        hbb0 rfl rfl hf3 (hlive.get (by live_mem)) hf2 (hlive.get (by live_mem)) hwf_b hwf_u32 hno_u32
        (by
          dsimp only [u32Ty, GlobalEnv.evalBinOpLang, Bind.bind, Pure.pure, ExceptT.run, ExceptT.mk,
            ExceptT.bind, ExceptT.pure, ExceptT.bindCont, Specr.ITree.bind, Specr.ITree.pure]
          rfl)
        (by unfold val_valid; ipureintro; trivial))
      inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp2]; { iexact Hp2 }; iintro Hp3 Hp2
      iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
      { exact hbb0 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
      inext; isplitl [Hp3]; { iexact Hp3 }; isplitr; { itrivial }; iintro Hp3 _; dsimp only [StackFrame.jumpToBlock]
      std_sl_hl hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb1, hf4, hsz_u64
      iapply (live_wp_call_frame containers_widePtrWf env TermPost tid _ (callers ++ [caller_fr]) _ up
        (bbAt gcFn119 (cacheBb 1)) ⟨mkName 132⟩ stdFnPtrTy .Rust [] t4 (cacheBb 4) none
        gcFn132 p132 pt4 u64Ty u64Ty
        (fun args => iprop(⌜args = []⌝ ∗ TokU ∗ emp))
        (fun ret_val => iprop(⌜ret_val = .Int 18446744073709551615⌝ ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eU fPub) ∗ emp))
        hbb1 rfl rfl hf4 (hlive.get (by live_mem)) hp132 hfr132 hwf132 hvsz132 rfl rfl rfl std_abi_self_u64
        TokU iprop(emp) []
        (by iintro Ht; iapply evalArgsWP_nil; dsimp only [listSep]; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { itrivial }; isplitl [Ht]; { isplitr; { ipureintro; rfl }; isplitl [Ht]; { iexact Ht }; itrivial }; itrivial)
        rfl (by intro _ _ _ hm; simp at hm))
      inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [HtokU]; { iexact HtokU }; isplitr; { iexact Hu132_5 }
      iintro %rv4 _ ⟨%hrv4, ⟨%fU_pub, %hfU_pub, HtokU'⟩, _⟩ Hp4; subst hrv4; dsimp only [StackFrame.jumpToBlock]
      iapply (gcBox_assign_binOp_local_const_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up (bbAt gcFn119 (cacheBb 4))
        t1 t4 (.Int .Shr) 1 i32Ty u64Ty u64Ty (.Int 18446744073709551615) (.Int 9223372036854775807) pt1 pt4 (.own 1)
        hbb4 rfl rfl hf1 (hlive.get (by live_mem)) hf4 (hlive.get (by live_mem)) hwf_u64 hwf_u64 gc_u64_noSafePtrs
        (by
          dsimp only [u64Ty, i32Ty, GlobalEnv.evalBinOpLang, Bind.bind, Pure.pure, ExceptT.run, ExceptT.mk,
            ExceptT.bind, ExceptT.pure, ExceptT.bindCont, liftM, monadLift, MonadLift.monadLift,
            Specr.ITree.bind, Specr.ITree.pure, Specr.ITree.liftPanic]
          have hev : GlobalEnv.evalIntBinOp .Shr 18446744073709551615 1 u64IntTy = .ret (.ok 9223372036854775807) := by cbv
          have hb : u64IntTy.bringInBounds 9223372036854775807 = 9223372036854775807 := by decide
          rw [hev]; dsimp only [Specr.ITree.bind, ExceptT.bindCont]
          rw [hb])
        (by unfold val_valid; ipureintro; decide))
      inext; isplitl [Hun1]; { iexact Hun1 }; isplitl [Hp4]; { iexact Hp4 }; iintro Hp1 Hp4
      std_sd_hb hlive Htok4 Hp4 at t4 with hbb4, hf4
      iapply (gcBox_assign_unOp_local_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up (bbAt gcFn119 (cacheBb 4))
        (ln 0) t1 (.Cast (.IntToInt stdI64IntTy)) u64Ty stdI64Ty (.Int 9223372036854775807) (.Int 9223372036854775807) ret_ptr pt1 (.own 1)
        hbb4 rfl rfl hf0 (hlive.get (by live_mem)) hf1 (hlive.get (by live_mem)) hwf_i64 hwf_u64 gc_u64_noSafePtrs
        (by
          dsimp only [u64Ty, stdI64Ty, GlobalEnv.evalUnOpLang, GlobalEnv.evalCastOpLang, Bind.bind, Pure.pure,
            ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.pure, ExceptT.bindCont, Specr.ITree.bind, Specr.ITree.pure]
          have hb : stdI64IntTy.bringInBounds 9223372036854775807 = 9223372036854775807 := by decide
          rw [hb])
        (by unfold val_valid; ipureintro; decide))
      inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp1]; { iexact Hp1 }; iintro Hp0 Hp1
      std_sd_hb hlive Htok1 Hp1 at t1 with hbb4, hf1
      std_goto_hb hbb4; dsimp only [StackFrame.jumpToBlock]
      -- `b8 -> b9`: store `Load (ln 0)` into `*buf567`, `SL 6`, `AtomicStore [flag568, 1] 6 (some 9)`
      iapply (gcBox_isizeMaxInner_publish_tail env TermPost tid callers caller_fr nb ub caller_ret_ptr up
        _ ret_ptr pt2 pt3 flagPtrI retBufPtrI id0 id2 id3 idLay idZst idIsize idUsize fU_pub hfU_pub
        Extra hwf_i64 hunit_wf hlive hprov0 hprov2 hprov3 hgetFI hinbFI hgetBI hinbBI) $$
        Hinv5 HbufI_uninit Hp0 HfhI HtokU' Hextra Htok2 Hp2 Htok3 Hp3 Htok0 Hdst Hcont
    · -- `fIn ∈ {1, 2}`: cached fast path `b6 -> b10`
      iapply (gcBox_isizeMaxInner_cached_branch env TermPost tid callers caller_fr nb ub caller_ret_ptr up
        fr_locals ret_ptr pt5 id0 id5 idIsize fIn hf12 TokU Extra hwf_i64 hu8_wf hlive hprov0 hprov5) $$
        Hp5 Htok5 HtokI HtokU Hextra Htok0 Hun0 Hdst Hcont
  · inext; dsimp only [P5]
    ihave Hclose5_l := BI.and_elim_l $$ Hclose5
    isplitr; { iexact Hinv }
    isplitr; { iexact Hu132 }
    iframe HtokI HtokU Hextra Hun5_pl Hclose5_l Htok5 Htok0 Hun0 Hdst Hcont

-- `isize::MAX` outer (`gcFn127` -> `gcFn119`)
theorem gcBox_isizeMaxOuter_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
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
      live_fn_spec env TermPost gcFn127
        (fun args => iprop(⌜args = []⌝))
        (fun rv => iprop(⌜rv = .Int 9223372036854775807⌝)) := by
  intro eL eZ eI eU
  obtain ⟨p119, hp119, hfr119, hwf119, hvsz119⟩ :=
    gc_dom_resolve env hpc hdom ⟨mkName 119⟩ gcFn119 gcFn119_get
  have hwf127 := function_wf_of_initOk containersMonoProg_initOk gcFn127_get
  have hu8_wf : (MiniRust.Ty.Int cacheU8IntTy).Wf X86_64 env.prog := by
    unfold MiniRust.Ty.Wf cacheU8IntTy MiniRust.Ty.checkWf IntType.checkWf; rfl
  have hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog := hpc ▸ gc_unit_wf _
  have hret_wf : eI.retTy.Wf X86_64 env.prog := (Function.wf_locals_get (hpc ▸ hwf127.1) (rfl : gcFn127.locals.get (ln 0) = some stdI64Ty)).1
  have hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize X86_64) := by decide
  have hwfI_out0 : PromotedCacheOuterWf gcFn127 ⟨mkName 561⟩ ⟨mkName 568⟩ ⟨mkName 567⟩ stdI64Ty
      (ln 0) (ln 1) (ln 2) (cacheBb 6) (cacheBb 9) (cacheBb 10) [⟨mkName 568⟩] :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨cacheBb 10, rfl, .nil _ rfl⟩, rfl⟩
  have hwfI_out : PromotedCacheOuterWf gcFn127 gcLockGlobName eI.flagName eI.retBufName eI.retTy
      (ln 0) (ln 1) (ln 2) (cacheBb 6) (cacheBb 9) (cacheBb 10) [eI.flagName] := by
    dsimp only [eI, gcIsizeMaxCacheEntry]; rw [gcLockGlobName_eq]; exact hwfI_out0
  have hAbiI : checkAbiCompatibility eI.retTy eI.retTy = .ret true := by
    dsimp only [eI, gcIsizeMaxCacheEntry]; rw [checkAbiCompatibility.eq_def]; cbv
  have hpermI : ([eL, eZ, eI, eU] : List (PromotedCacheEntry GF)).Perm ([eI] ++ [eL, eZ, eU]) := by
    change [eL, eZ, eI, eU].Perm [eI, eL, eZ, eU]
    exact (List.Perm.cons eL (List.Perm.swap eI eZ [eU])).trans (List.Perm.swap eI eL [eZ, eU])
  let OtherLZ : IProp GF := iprop(
    (∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env eL f) ∗
    (∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env eZ f))
  change _ ⊢@{IProp GF} live_fn_spec env TermPost gcFn127 (fun args => iprop(⌜args = []⌝)) eI.P
  iintro #Hinv
  ihave #Hin119 := gcBox_isizeMaxInner_live_fn_spec env hpc TermPost hdom idLay idZst idIsize idUsize OtherLZ $$ Hinv
  iapply (gcBox_promotedCacheOuter_withOthers env TermPost gcCacheN gcFn127 gcLockGlobName
    [eL, eZ, eI, eU] [eL, eZ, eU] eI ⟨mkName 119⟩ gcFn119 (ln 0) (ln 1) (ln 2)
    (cacheBb 9) (cacheBb 10) hwfI_out hpermI rfl rfl rfl hret_wf hu8_wf hunit_wf hwf127.2 hmax1
    (by dsimp only [eI, gcIsizeMaxCacheEntry]; cbv)
    p119 hp119 hfr119 hwf119 hvsz119 rfl rfl hAbiI rfl)
  isplitr; · iexact Hinv
  iapply (gcBox_live_fn_spec_wand env TermPost gcFn119 _ _ _ _ ?_ ?_) $$ Hin119
  · intro args; iintro ⟨%ha, HtokI0, Hothers⟩
    icases (BigSepL.bigSepL_cons (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).1 $$ Hothers with ⟨HL, Hothers⟩
    icases (BigSepL.bigSepL_cons (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).1 $$ Hothers with ⟨HZ, Hothers⟩
    icases (BigSepL.bigSepL_singleton (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).1 $$ Hothers with HU
    isplitr; · (ipureintro; exact ha)
    isplitl [HtokI0]; · (iexists 0; isplitr; { ipureintro; exact Or.inl rfl }; iexact HtokI0)
    isplitl [HU]; · iexact HU
    dsimp only [OtherLZ]; iframe HL HZ
  · intro rv; iintro ⟨%hrv, HpubI, HU, ⟨HL, HZ⟩⟩
    isplitr; · (dsimp only [eI, gcIsizeMaxCacheEntry]; ipureintro; exact hrv)
    isplitl [HpubI]; · iexact HpubI
    iapply (BigSepL.bigSepL_cons (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).2
    isplitl [HL]; · iexact HL
    iapply (BigSepL.bigSepL_cons (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).2
    isplitl [HZ]; · iexact HZ
    iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).2
    iexact HU

/-! ### 2B. `Layout` Precondition Chain (`sz = 8, al = 8`) & `SizedTypeProperties::LAYOUT::<u64>` -/

theorem gc_validAlign8 : IsValidStdAlign 8 := ⟨3, by decide, rfl⟩

def gcU32IntTy : IntType := ⟨.Unsigned, Size.fromBytesConst 4⟩
def gcU32Ty : MiniRust.Ty := .Int gcU32IntTy
def gcNonZeroUsizeTy : MiniRust.Ty := gcFnLocTy gcFn42 (ln 0)
def gcOptAlignTy : MiniRust.Ty := gcFnLocTy gcFn80 (ln 0)

theorem gcBox_opt_validate_noSafe {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (retag : Bool) (pre post : SpecList MiniRust.Statement) (term : MiniRust.Terminator) (kind : MiniRust.BbKind)
    (loc : LocalName) (ty : MiniRust.Ty) (p : MrThinPtr) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some ⟨pre ++ (if retag then [.Validate (.Local loc) false] else []) ++ post, term, kind⟩)
    (hn : fr.next_stmt = pre.length) (hfloc : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some p)
    (hwf : ty.Wf X86_64 env.prog) (hno : ty.hasNoSafePtrs = true) :
    (live_place_pts X86_64 env { ptr := p.widen none, aligned := true } (.own 1) v ty ∗
      (live_place_pts X86_64 env { ptr := p.widen none, aligned := true } (.own 1) v ty -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := pre.length + (if retag then 1 else 0) }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hp, Hk⟩; cases retag
  · have hfr : ({ fr with next_stmt := pre.length + if false = true then 1 else 0 } : StackFrame (BasicMem X86_64)) = fr := by
      cases fr; dsimp at hn ⊢; rw [hn]; rfl
    rw [hfr]; iapply Hk $$ Hp
  · simp only [ite_true] at hblk ⊢
    have hne : (fr.next_stmt == SpecList.len (pre ++ [MiniRust.Statement.Validate (PlaceExpr.Local loc) false] ++ post)) = false := by
      rw [hn]; simp [SpecList.len]; omega
    have hidx : SpecList.indexAtM (pre ++ [MiniRust.Statement.Validate (PlaceExpr.Local loc) false] ++ post) fr.next_stmt =
        ITree.ret (MiniRust.Statement.Validate (PlaceExpr.Local loc) false) := by
      rw [hn, List.append_assoc]; simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl
    iapply (live_wp_validate_local_noSafePtrs containers_widePtrWf env TermPost tid exits callers fr up _ loc false ty p v hblk hne hidx hfloc hloc hwf hno)
    inext; isplitl [Hp]; { iexact Hp }; iintro Hp; rw [← hn]; iapply Hk $$ Hp

private theorem gcBox_chkUbRuntime_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (hfn : func = gcFn110) (hwf : func.Wf X86_64 env.prog) :
    ⊢@{IProp GF} live_fn_spec env TermPost func
        (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)) := by
  subst hfn
  refine std_enter_fn_0 env TermPost _ (ln 1) .Bool ⟨1⟩ ⟨0⟩ _ _ rfl rfl rfl rfl ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr id0 fr hlive hprov0
  iintro ⟨_, Htok0, Hun0, Hdst, Hcont⟩
  have hwf_b := std_fn_local_ty_wf hwf (loc := ln 0) rfl
  have hsz1 := ty_wf_layout_sized_validSize X86_64 env.prog .Bool ⟨1⟩ ⟨0⟩ hwf_b rfl
  live_goto; std_storage_live hlive ptr1 id1 hprov1 Htok1 Hun1 at (ln 1) with hsz1
  iapply (std_live_wp_assign_const_bool_uninit containers_widePtrWf)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hlive.get (by live_mem)
  · exact hwf_b
  inext; isplitl [Hun1]; · iexact Hun1
  iintro Hp1
  iapply (std_live_wp_switch_bool_transmute env TermPost tid _ _ _ _ _ (ln 1) _ _ _ (.own 1) true
    (R := iprop(stackSlotTok X86_64 id0 .Stack ret_ptr.addr ⟨1⟩ ⟨0⟩ ∗
      live_place_pts_uninit X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) .Bool ∗
      stackSlotTok X86_64 id1 .Stack ptr1.addr (Size.fromBytesConst 1) Align.ONE ∗
      live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) .Bool ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        ⌜ret_val = .Bool false⌝ -∗ live_place_pts X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val .Bool -∗ threadWP env TermPost tid caller_th')))
    rfl rfl rfl rfl (hlive.get (by live_mem)) hwf_b)
  inext; isplitl [Hp1]; · iexact Hp1
  isplitl [Htok0 Hun0 Htok1 Hdst Hcont]; · iframe Htok0 Hun0 Htok1 Hdst Hcont
  iintro Hp1 ⟨Htok0, Hun0, Htok1, Hdst, Hcont⟩; dsimp only [StackFrame.jumpToBlock]; live_goto
  iapply (std_live_wp_assign_const_bool_uninit containers_widePtrWf)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hlive.get (by live_mem)
  · exact hwf_b
  inext; isplitl [Hun0]; · iexact Hun0
  iintro Hpts0; live_goto; live_storage_dead hlive Htok1 Hp1 at (ln 1)
  live_return_fn containers_widePtrWf hlive Htok0 Hpts0 Hdst Hcont
  · simp only [listSep]; isplitr; · iempintro
    ipureintro; trivial

private theorem gcBox_checkLanguageUb_pair {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (func rtFn : Function) (rtName : FnName) (rtPtr : MrThinPtr)
    (hrt_spec : ⊢@{IProp GF} live_fn_spec env TermPost rtFn (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)))
    (hwf : func.Wf X86_64 env.prog) (hstart : func.start = cacheBb 0)
    (hargs : func.args = []) (hret : func.ret = ln 0) (hf0 : func.locals.get (ln 0) = some .Bool)
    (hbb0 : func.blocks.get (cacheBb 0) = some ⟨[], .Call (.Constant (.FnPointer rtName) stdFnPtrTy)
      func.calling_convention [] (.Local (ln 0)) (some (cacheBb 3)) (some (cacheBb 2)), .Regular⟩)
    (hbb3 : func.blocks.get (cacheBb 3) = some ⟨[.Validate (.Local (ln 0)) false], .Goto (cacheBb 1), .Regular⟩)
    (hbb1 : func.blocks.get (cacheBb 1) = some ⟨[], .Return, .Regular⟩)
    (hp : env.fn_ptrs.get rtName = some rtPtr)
    (hfr : (env.fnFromPtr (.Ptr (rtPtr.widen none))).run = .ret (.ok rtFn))
    (hrwf : rtFn.Wf X86_64 env.prog) (hrvsz : rtFn.localsValidSize X86_64 = true)
    (hconv : func.calling_convention = rtFn.calling_convention)
    (hrret : rtFn.locals.get rtFn.ret = some .Bool) (hrargs : rtFn.args = []) :
    ⊢@{IProp GF} live_fn_spec env TermPost func
        (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)) := by
  iapply (std_live_fn_spec_checkLanguageUb containers_widePtrWf env TermPost func rtFn rtName
    (cacheBb 0) (cacheBb 1) (cacheBb 3) (some (cacheBb 2)) rtPtr hwf hstart hargs hret hf0
    hbb0 hbb3 hbb1 hp hfr hrwf hrvsz hconv hrret hrargs)
  iapply hrt_spec

theorem gcBox_chkUb94_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn94
        (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)) := by
  obtain ⟨p, hp, hfr, hrwf, hrvsz⟩ := gc_dom_resolve env hpc hdom ⟨mkName 110⟩ gcFn110 gcFn110_get
  have hwf := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn94_get).1
  exact gcBox_checkLanguageUb_pair env TermPost gcFn94 gcFn110 ⟨mkName 110⟩ p
    (gcBox_chkUbRuntime_live_fn_spec env TermPost gcFn110 rfl hrwf)
    hwf rfl rfl rfl rfl rfl rfl rfl hp hfr hrwf hrvsz rfl rfl rfl

theorem gcBox_chkUb117_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn117
        (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)) := by
  obtain ⟨p, hp, hfr, hrwf, hrvsz⟩ := gc_dom_resolve env hpc hdom ⟨mkName 131⟩ gcFn131 gcFn131_get
  have hwf := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn117_get).1
  exact gcBox_checkLanguageUb_pair env TermPost gcFn117 gcFn131 ⟨mkName 131⟩ p
    (gcBox_chkUbRuntime_live_fn_spec env TermPost gcFn131 rfl hrwf)
    hwf rfl rfl rfl rfl rfl rfl rfl hp hfr hrwf hrvsz rfl rfl rfl

theorem gcBox_alignNewUnchecked77_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn77
        (fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝)) (fun rv => iprop(⌜rv = stdAlignVal 8⌝)) := by
  obtain ⟨p, hp, hfr, hrwf, hrvsz⟩ := gc_dom_resolve env hpc hdom ⟨mkName 94⟩ gcFn94 gcFn94_get
  have hwf := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn77_get).1
  iapply (std_live_fn_spec_alignmentNewUnchecked containers_widePtrWf rfl env TermPost gcFn77 gcFn94
    ⟨mkName 94⟩ (ln 2) (ln 5) (cacheBb 0) (cacheBb 1) (cacheBb 3) (cacheBb 4) (cacheBb 7) (cacheBb 8)
    (some (cacheBb 2)) p 8 gc_validAlign8 hwf rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hp hfr hrwf hrvsz rfl rfl rfl)
  iapply (gcBox_chkUb94_live_fn_spec env hpc TermPost hdom)

theorem gcBox_alignNewUnchecked101_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn101
        (fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝)) (fun rv => iprop(⌜rv = stdAlignVal 8⌝)) := by
  obtain ⟨p, hp, hfr, hrwf, hrvsz⟩ := gc_dom_resolve env hpc hdom ⟨mkName 117⟩ gcFn117 gcFn117_get
  have hwf := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn101_get).1
  iapply (std_live_fn_spec_alignmentNewUnchecked containers_widePtrWf rfl env TermPost gcFn101 gcFn117
    ⟨mkName 117⟩ (ln 2) (ln 5) (cacheBb 0) (cacheBb 1) (cacheBb 3) (cacheBb 4) (cacheBb 7) (cacheBb 8)
    (some (cacheBb 2)) p 8 gc_validAlign8 hwf rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hp hfr hrwf hrvsz rfl rfl rfl)
  iapply (gcBox_chkUb117_live_fn_spec env hpc TermPost hdom)

theorem gcBox_countOnes130_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn130
        (fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝)) (fun rv => iprop(⌜rv = .Int 1⌝)) := by
  have hwf := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn130_get).1
  have hf0 : gcFn130.locals.get (ln 0) = some gcU32Ty := rfl
  have hf1 : gcFn130.locals.get (ln 1) = some u64Ty := rfl
  have hwf0 := (Function.wf_locals_get hwf hf0).1
  have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hlay0 : gcU32Ty.layout? X86_64 = some (.Sized ⟨4⟩ ⟨2⟩) := by decide
  have hlay1 : u64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
  have hbb0 : gcFn130.blocks.get (cacheBb 0) = some (bbAt gcFn130 (cacheBb 0)) := rfl
  refine std_enter_fn_1 env TermPost gcFn130 (ln 2) (ln 1) gcU32Ty u64Ty ⟨4⟩ gcSz8 ⟨2⟩ gcAl8 _ _
    rfl hf0 hf1 (by decide) (by decide) (by decide) hlay0 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨%harg, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases List.cons.inj harg with ⟨hvt, _⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  dsimp only [fr]
  std_val_hb containers_widePtrWf hlive hwf1 Hp1 gc_u64_noSafePtrs at hbb0, hf1
  iapply (gcBox_assign_unOp_local_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up (bbAt gcFn130 (cacheBb 0))
    (ln 0) (ln 1) (.Int .CountOnes) u64Ty gcU32Ty (.Int 8) (.Int 1) ret_ptr p1 (.own 1)
    hbb0 rfl rfl hf0 (hlive.get (by live_mem)) hf1 (hlive.get (by live_mem)) hwf0 hwf1 gc_u64_noSafePtrs
    (by
      dsimp only [u64Ty, gcU32Ty, gcU32IntTy, GlobalEnv.evalUnOpLang, Bind.bind, Pure.pure,
        ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.pure, ExceptT.bindCont, ExceptT.lift,
        liftM, monadLift, MonadLift.monadLift, Specr.ITree.bind, Specr.ITree.pure, Specr.ITree.liftPanic]
      have hev : GlobalEnv.evalIntUnOp .CountOnes 8 u64IntTy = .ret (.ok 1) := by cbv
      rw [hev]; dsimp only [Specr.ITree.bind, ExceptT.bindCont]
      have hchk : env.checkValue (.Int 1) (.Int ⟨.Unsigned, Size.fromBytesConst 4⟩) = .ret (.ok ()) := by
        rw [GlobalEnv.checkValue.eq_def]; dsimp only
        have hrep : (⟨.Unsigned, Size.fromBytesConst 4⟩ : IntType).canRepresent 1 = true := by decide
        rw [hrep]; rfl
      rw [hchk]; rfl)
    (by unfold val_valid gcU32Ty; ipureintro; decide))
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp1]; { iexact Hp1 }; iintro Hp0 Hp1
  have hret130 : gcFn130.ret = ln 0 := rfl
  have hne01 : ln 0 ≠ ln 1 := by decide
  rw [hret130] at hlive
  std_ret1_hb containers_widePtrWf hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with
    hbb0, hret130, hf0, hlay0, hwf0, (by cbv), id1, (.Int 8), u64Ty, hf1, hlay1, hprov1
  ipureintro; rfl

theorem gcBox_isPowerOfTwo100_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn100
        (fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝)) (fun rv => iprop(⌜rv = .Bool true⌝)) := by
  obtain ⟨p130, hp130, hfr130, hwf130, hvsz130⟩ := gc_dom_resolve env hpc hdom ⟨mkName 130⟩ gcFn130 gcFn130_get
  obtain ⟨p116, hp116, hfr116, hwf116, hvsz116⟩ := gc_dom_resolve env hpc hdom ⟨mkName 116⟩ gcFn116 gcFn116_get
  have hwf := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn100_get).1
  have habi_u32 : checkAbiCompatibility gcU32Ty gcU32Ty = .ret true := by rw [checkAbiCompatibility.eq_def]; cbv
  ihave #Hs116 := live_fn_spec_1arg_call_wrap containers_widePtrWf env TermPost gcFn116 gcFn130 ⟨mkName 130⟩
    (ln 0) (ln 1) (ln 2) (ln 1) (cacheBb 0) (cacheBb 1) (cacheBb 2) (cacheBb 3)
    u64Ty gcU32Ty u64Ty gcSz8 ⟨4⟩ gcAl8 ⟨2⟩ (.Int 8) (.Int 1) []
    (fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝)) (fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝))
    (fun rv => iprop(⌜rv = .Int 1⌝))
    hwf116 rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) gc_u64_noSafePtrs (by cbv) rfl rfl (Or.inl rfl) rfl
    p130 hp130 hfr130 hwf130 hvsz130 rfl rfl rfl rfl habi_u32 std_abi_self_u64
    (fun _ => by iintro %h; subst h; isplitr <;> (ipureintro; rfl)) (fun _ => .rfl) $$ []
  · iapply (gcBox_countOnes130_live_fn_spec env hpc TermPost)
  have hf0 : gcFn100.locals.get (ln 0) = some .Bool := rfl
  have hf1 : gcFn100.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : gcFn100.locals.get (ln 2) = some gcU32Ty := rfl
  have hf3 : gcFn100.locals.get (ln 3) = some u64Ty := rfl
  have hwf0 := (Function.wf_locals_get hwf hf0).1
  have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hwf2 := (Function.wf_locals_get hwf hf2).1
  have hlay0 : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay1 : u64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
  have hlay2 : gcU32Ty.layout? X86_64 = some (.Sized ⟨4⟩ ⟨2⟩) := by decide
  have hsz2 : Target.validSize X86_64 ⟨4⟩ = true := by decide
  have hsz3 : Target.validSize X86_64 gcSz8 = true := by decide
  have hbb0 : gcFn100.blocks.get (cacheBb 0) = some (bbAt gcFn100 (cacheBb 0)) := rfl
  have hbb3 : gcFn100.blocks.get (cacheBb 3) = some (bbAt gcFn100 (cacheBb 3)) := rfl
  have hbb1 : gcFn100.blocks.get (cacheBb 1) = some (bbAt gcFn100 (cacheBb 1)) := rfl
  have hret100 : gcFn100.ret = ln 0 := rfl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost gcFn100 (ln 2) (ln 1) .Bool u64Ty (Size.fromBytesConst 1) gcSz8 Align.ONE gcAl8 _ _
    rfl hf0 hf1 (by decide) (by decide) (by decide) hlay0 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨#Hs116, %harg⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases List.cons.inj harg with ⟨hvt, _⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hret100] at hlive
  let t2 := ln 2; let t3 := ln 3
  have hge2 : compare (ln 2) t2 ≠ .gt := by decide
  have hge3 : compare (ln 2) t3 ≠ .gt := by decide
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne02 : ln 0 ≠ t2 := by decide
  have hne12 : ln 1 ≠ t2 := by decide
  have hne03 : ln 0 ≠ t3 := by decide
  have hne13 : ln 1 ≠ t3 := by decide
  have hne23 : t2 ≠ t3 := by decide
  std_val_hb containers_widePtrWf hlive hwf1 Hp1 gc_u64_noSafePtrs at hbb0, hf1
  std_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hf2, hsz2
  std_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hsz3
  std_load_un_hb containers_widePtrWf hlive Hun3 Hp1 Hp3 with hbb0, hf3, hf1, hwf1, gc_u64_noSafePtrs
  iapply (std_live_wp_call_1 containers_widePtrWf (Pre := fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝))
    (Post := fun rv => iprop(⌜rv = .Int 1⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact gc_u64_noSafePtrs }
  { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hp116 }; { exact hfr116 }; { exact hwf116 }; { exact hvsz116 }
  { rfl }; { rfl }; { exact habi_u32 }; { rfl }; { rfl }; { exact std_abi_self_u64 }
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp3]; { iexact Hp3 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact Hs116 }
  iintro %rv2 %hrv2 _ Hp2 Hun3; subst hrv2; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb3
  std_sd_un_hb hlive Htok3 Hun3 at t3 with hbb1, hf3
  iapply (gcBox_assign_binOp_local_const_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up (bbAt gcFn100 (cacheBb 1))
    (ln 0) t2 (.Rel .Eq) 1 gcU32Ty gcU32Ty .Bool (.Int 1) (.Bool true) ret_ptr pt2 (.own 1)
    hbb1 rfl rfl hf0 (hlive.get (by live_mem)) hf2 (hlive.get (by live_mem)) hwf0 hwf2 (by cbv)
    (by
      dsimp only [gcU32Ty, GlobalEnv.evalBinOpLang, Bind.bind, Pure.pure, ExceptT.run, ExceptT.mk,
        ExceptT.bind, ExceptT.pure, ExceptT.bindCont, Specr.ITree.bind, Specr.ITree.pure]
      rfl)
    (by unfold val_valid; ipureintro; trivial))
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp2]; { iexact Hp2 }; iintro Hp0 Hp2
  std_sd_hb hlive Htok2 Hp2 at t2 with hbb1, hf2
  std_ret1_hb containers_widePtrWf hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with
    hbb1, hret100, hf0, hlay0, hwf0, gc_bool_noSafePtrs, id1, (.Int 8), u64Ty, hf1, hlay1, hprov1
  ipureintro; rfl

def gcSomeAlignTupTy : MiniRust.Ty := .Tuple [(Size.ZERO, stdAlignTy)] ⟨gcSz8, gcAl8, none⟩ none
def gcOptAlignVariants : SpecMap Int MiniRust.Variant :=
  ⟨[(0, { ty := .Tuple [] ⟨gcSz8, gcAl8, none⟩ none, tagger := ⟨[(Size.ZERO, (u64IntTy, 0))]⟩ }),
    (1, { ty := gcSomeAlignTupTy, tagger := ⟨[]⟩ })]⟩
def gcOptAlignDiscr : MiniRust.Discriminator :=
  match gcOptAlignTy with
  | .Enum _ _ disc _ _ => disc
  | _ => .Known 0

theorem gcOptAlignTy_eq :
    gcOptAlignTy = .Enum gcOptAlignVariants ⟨.Signed, gcSz8⟩ gcOptAlignDiscr gcSz8 gcAl8 := rfl

theorem gcBox_alignNew80_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn80
        (fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝))
        (fun rv => iprop(⌜rv = .Variant 1 (.Tuple [stdAlignVal 8])⌝)) := by
  obtain ⟨p100, hp100, hfr100, hwf100, hvsz100⟩ := gc_dom_resolve env hpc hdom ⟨mkName 100⟩ gcFn100 gcFn100_get
  obtain ⟨p101, hp101, hfr101, hwf101, hvsz101⟩ := gc_dom_resolve env hpc hdom ⟨mkName 101⟩ gcFn101 gcFn101_get
  have hwf := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn80_get).1
  ihave #Hs100 := gcBox_isPowerOfTwo100_live_fn_spec env hpc TermPost hdom
  ihave #Hs101 := gcBox_alignNewUnchecked101_live_fn_spec env hpc TermPost hdom
  have hf0 : gcFn80.locals.get (ln 0) = some gcOptAlignTy := rfl
  have hf1 : gcFn80.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : gcFn80.locals.get (ln 2) = some .Bool := rfl
  have hf3 : gcFn80.locals.get (ln 3) = some u64Ty := rfl
  have hf4 : gcFn80.locals.get (ln 4) = some stdAlignTy := rfl
  have hf5 : gcFn80.locals.get (ln 5) = some u64Ty := rfl
  have hwf0 := (Function.wf_locals_get hwf hf0).1
  have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hwf2 := (Function.wf_locals_get hwf hf2).1
  have hwf4 := (Function.wf_locals_get hwf hf4).1
  have hlay0 : gcOptAlignTy.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
  have hlay1 : u64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
  have hlay2 : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay4 : stdAlignTy.layout? X86_64 = some (.Sized gcSz8 gcAl8) := stdAlignTy_layout? X86_64
  have hsz2 : Target.validSize X86_64 (Size.fromBytesConst 1) = true := by decide
  have hsz8 : Target.validSize X86_64 gcSz8 = true := by decide
  have hno0 : gcOptAlignTy.hasNoSafePtrs = true := by cbv
  have hbb0 : gcFn80.blocks.get (cacheBb 0) = some (bbAt gcFn80 (cacheBb 0)) := rfl
  have hbb10 : gcFn80.blocks.get (cacheBb 10) = some (bbAt gcFn80 (cacheBb 10)) := rfl
  have hbb1 : gcFn80.blocks.get (cacheBb 1) = some (bbAt gcFn80 (cacheBb 1)) := rfl
  have hbb3 : gcFn80.blocks.get (cacheBb 3) = some (bbAt gcFn80 (cacheBb 3)) := rfl
  have hbb4 : gcFn80.blocks.get (cacheBb 4) = some (bbAt gcFn80 (cacheBb 4)) := rfl
  have hbb6 : gcFn80.blocks.get (cacheBb 6) = some (bbAt gcFn80 (cacheBb 6)) := rfl
  have hbb11 : gcFn80.blocks.get (cacheBb 11) = some (bbAt gcFn80 (cacheBb 11)) := rfl
  have hbb8 : gcFn80.blocks.get (cacheBb 8) = some (bbAt gcFn80 (cacheBb 8)) := rfl
  have hbb7 : gcFn80.blocks.get (cacheBb 7) = some (bbAt gcFn80 (cacheBb 7)) := rfl
  have hret80 : gcFn80.ret = ln 0 := rfl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost gcFn80 (ln 2) (ln 1) gcOptAlignTy u64Ty gcSz8 gcSz8 gcAl8 gcAl8 _ _
    rfl hf0 hf1 (by decide) (by decide) (by decide) hlay0 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨⟨#Hs100, #Hs101⟩, %harg⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases List.cons.inj harg with ⟨hvt, _⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hret80] at hlive
  let t2 := ln 2; let t3 := ln 3; let t4 := ln 4; let t5 := ln 5
  have hge2 : compare (ln 2) t2 ≠ .gt := by decide
  have hge3 : compare (ln 2) t3 ≠ .gt := by decide
  have hge4 : compare (ln 2) t4 ≠ .gt := by decide
  have hge5 : compare (ln 2) t5 ≠ .gt := by decide
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne02 : ln 0 ≠ t2 := by decide
  have hne12 : ln 1 ≠ t2 := by decide
  have hne03 : ln 0 ≠ t3 := by decide
  have hne13 : ln 1 ≠ t3 := by decide
  have hne23 : t2 ≠ t3 := by decide
  have hne04 : ln 0 ≠ t4 := by decide
  have hne14 : ln 1 ≠ t4 := by decide
  have hne24 : t2 ≠ t4 := by decide
  have hne05 : ln 0 ≠ t5 := by decide
  have hne15 : ln 1 ≠ t5 := by decide
  have hne25 : t2 ≠ t5 := by decide
  have hne45 : t4 ≠ t5 := by decide
  std_val_hb containers_widePtrWf hlive hwf1 Hp1 gc_u64_noSafePtrs at hbb0, hf1
  std_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hf2, hsz2
  std_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun3 Hp1 Hp3 with hbb0, hf3, hf1, hwf1, gc_u64_noSafePtrs
  iapply (std_live_wp_call_1 containers_widePtrWf (Pre := fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝))
    (Post := fun rv => iprop(⌜rv = .Bool true⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact gc_u64_noSafePtrs }
  { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hp100 }; { exact hfr100 }; { exact hwf100 }; { exact hvsz100 }
  { rfl }; { rfl }; { exact std_abi_self_bool }; { rfl }; { rfl }; { exact std_abi_self_u64 }
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp3]; { iexact Hp3 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact Hs100 }
  iintro %rv2 %hrv2 _ Hp2 Hun3; subst hrv2; dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto containers_widePtrWf hlive hwf2 Hp2 gc_bool_noSafePtrs at hbb10, hf2, (by gc_side)
  std_goto_hb hbb1
  iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
  { exact hbb3 }; { rfl }; { rfl }; { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hwf2 }
  inext; isplitl [Hp2]; { iexact Hp2 }; isplitr; { itrivial }; iintro Hp2 _; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb4
  std_sd_un_hb hlive Htok3 Hun3 at t3 with hbb6, hf3
  std_sl_hl hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb6, hf4, hsz8
  std_sl_hl hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb6, hf5, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun5 Hp1 Hp5 with hbb6, hf5, hf1, hwf1, gc_u64_noSafePtrs
  iapply (std_live_wp_call_1 containers_widePtrWf (Pre := fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝))
    (Post := fun rv => iprop(⌜rv = stdAlignVal 8⌝)))
  { exact hbb6 }; { rfl }; { rfl }; { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact gc_u64_noSafePtrs }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hp101 }; { exact hfr101 }; { exact hwf101 }; { exact hvsz101 }
  { rfl }; { rfl }; { exact std_abi_self_align }; { rfl }; { rfl }; { exact std_abi_self_u64 }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hp5]; { iexact Hp5 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact Hs101 }
  iintro %rv4 %hrv4 _ Hp4 Hun5; subst hrv4; dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto containers_widePtrWf hlive hwf4 Hp4 stdAlignTy_hasNoSafePtrs at hbb11, hf4, (by gc_side)
  std_sd_un_hb hlive Htok5 Hun5 at t5 with hbb8, hf5
  iapply (std_live_wp_assign_variant_tuple1_uninit containers_widePtrWf (enum_ty := gcOptAlignTy) (tup_ty := gcSomeAlignTupTy) (f_ty := stdAlignTy) (v := stdAlignVal 8))
  { exact hbb8 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf0 }; { exact hwf4 }; { exact stdAlignTy_hasNoSafePtrs }
  { rw [gcOptAlignTy_eq]
    have htup : val_valid X86_64 env (stdAlignVal 8) stdAlignTy ⊢@{IProp GF}
        val_valid X86_64 env (.Tuple [stdAlignVal 8]) gcSomeAlignTupTy := by
      unfold gcSomeAlignTupTy; conv => rhs; unfold val_valid tuple_fields_valid
      iintro Hv4; isplitr; { ipureintro; rfl }; isplitl [Hv4]; { iexact Hv4 }; unfold tuple_fields_valid; itrivial
    conv => rhs; unfold val_valid
    exact htup }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp4]; { iexact Hp4 }; iintro Hp0 Hp4
  iapply (gcBox_opt_validate_noSafe env TermPost tid _ (callers ++ [caller_fr]) _ up
    (hasValidateLocal (bbAt gcFn80 (cacheBb 8)).statements (ln 0))
    [.StorageDead t5, .Assign (.Local (ln 0)) (.Variant 1 (.Tuple [.Load (.Local t4)] gcSomeAlignTupTy) gcOptAlignTy)]
    [.StorageDead t4] (.Goto (cacheBb 7)) .Regular (ln 0) gcOptAlignTy ret_ptr (.Variant 1 (.Tuple [stdAlignVal 8]))
    rfl rfl hf0 (hlive.get (by live_mem)) hwf0 hno0)
  isplitl [Hp0]; { iexact Hp0 }; iintro Hp0; dsimp only
  std_sd_hb hlive Htok4 Hp4 at t4 with hbb8, hf4
  std_goto_hb hbb8
  std_sd_hb hlive Htok2 Hp2 at t2 with hbb7, hf2
  std_ret1_hb containers_widePtrWf hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with
    hbb7, hret80, hf0, hlay0, hwf0, hno0, id1, (.Int 8), u64Ty, hf1, hlay1, hprov1
  ipureintro; rfl

def gcEightBytes : List (AbstractByte (BasicProvenance Unit)) :=
  [.Init 8 none, .Init 0 none, .Init 0 none, .Init 0 none,
   .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none]

def gcNonZeroUsizeVal8 : MrValue := .Tuple [.Tuple [.Int 8]]

theorem gcBox_alignAsNonZero133_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn133
        (fun args => iprop(⌜args = [(stdAlignVal 8, stdAlignTy)]⌝))
        (fun rv => iprop(⌜rv = gcNonZeroUsizeVal8⌝)) := by
  have hwf := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn133_get).1
  have hf0 : gcFn133.locals.get (ln 0) = some gcNonZeroUsizeTy := rfl
  have hf1 : gcFn133.locals.get (ln 1) = some stdAlignTy := rfl
  have hf2 : gcFn133.locals.get (ln 2) = some stdAlignTy := rfl
  have hwf0 := (Function.wf_locals_get hwf hf0).1
  have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hlay0 : gcNonZeroUsizeTy.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
  have hlay1 : stdAlignTy.layout? X86_64 = some (.Sized gcSz8 gcAl8) := stdAlignTy_layout? X86_64
  have hno0 : gcNonZeroUsizeTy.hasNoSafePtrs = true := by cbv
  have hsz8 : Target.validSize X86_64 gcSz8 = true := by decide
  have hbb0 : gcFn133.blocks.get (cacheBb 0) = some (bbAt gcFn133 (cacheBb 0)) := rfl
  have hret133 : gcFn133.ret = ln 0 := rfl
  refine std_enter_fn_1 env TermPost gcFn133 (ln 2) (ln 1) gcNonZeroUsizeTy stdAlignTy gcSz8 gcSz8 gcAl8 gcAl8 _ _
    rfl hf0 hf1 (by decide) (by decide) (by decide) hlay0 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨%harg, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases List.cons.inj harg with ⟨hvt, _⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hret133] at hlive
  let t2 := ln 2
  have hge2 : compare (ln 2) t2 ≠ .gt := by decide
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne02 : ln 0 ≠ t2 := by decide
  have hne12 : ln 1 ≠ t2 := by decide
  std_val_hb containers_widePtrWf hlive hwf1 Hp1 stdAlignTy_hasNoSafePtrs at hbb0, hf1
  std_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hf2, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun2 Hp1 Hp2 with hbb0, hf2, hf1, hwf1, stdAlignTy_hasNoSafePtrs
  iapply (std_live_wp_assign_transmute_local_core containers_widePtrWf env TermPost tid _ (callers ++ [caller_fr]) _ up (bbAt gcFn133 (cacheBb 0))
    (ln 0) t2 stdAlignTy gcNonZeroUsizeTy ret_ptr pt2 (.own 1) (stdAlignVal 8) gcNonZeroUsizeVal8 gcAl8 gcAl8 gcSz8 gcEightBytes
    hbb0 rfl rfl hf0 (hlive.get (by live_mem)) hf2 (hlive.get (by live_mem)) hwf0 hwf1 stdAlignTy_hasNoSafePtrs hno0
    rfl (by cbv) (by rw [stdAlignTy_encode_eq_u64 X86_64 gc_validAlign8]; cbv) (by cbv)
    (by
      iintro _
      have hnzEq : gcNonZeroUsizeTy =
          .Tuple [(Size.ZERO, .Tuple [(Size.ZERO, .PatternedPrim u64Ty (.PatternedInt [(0, 1)]))] ⟨gcSz8, gcAl8, none⟩ none)]
            ⟨gcSz8, gcAl8, none⟩ none := rfl
      rw [hnzEq]; unfold gcNonZeroUsizeVal8 val_valid tuple_fields_valid
      isplitr; { ipureintro; rfl }
      isplitr
      · unfold val_valid tuple_fields_valid; isplitr; { ipureintro; rfl }
        isplitr
        · unfold val_valid; isplitr; { unfold val_valid; ipureintro; decide }; ipureintro; decide
        unfold tuple_fields_valid; itrivial
      unfold tuple_fields_valid; itrivial))
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp2]; { iexact Hp2 }; iintro Hp0 Hp2
  std_val_hb containers_widePtrWf hlive hwf0 Hp0 hno0 at hbb0, hf0
  std_sd_hb hlive Htok2 Hp2 at t2 with hbb0, hf2
  std_ret1_hb containers_widePtrWf hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with
    hbb0, hret133, hf0, hlay0, hwf0, hno0, id1, (stdAlignVal 8), stdAlignTy, hf1, hlay1, hprov1
  ipureintro; rfl

theorem gcBox_nonZeroGet134_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn134
        (fun args => iprop(⌜args = [(gcNonZeroUsizeVal8, gcNonZeroUsizeTy)]⌝))
        (fun rv => iprop(⌜rv = .Int 8⌝)) :=
  live_fn_spec_nonZeroU64_get containers_widePtrWf env TermPost gcFn134 (ln 0) (ln 1) (ln 2) (cacheBb 0)
    gcNonZeroUsizeTy u64Ty gcSz8 gcAl8 gcAl8 gcNonZeroUsizeVal8 8 gcEightBytes true
    (hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn134_get).1)
    rfl rfl rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by cbv) gc_u64_noSafePtrs
    (by cbv) (by cbv) (by unfold val_valid; ipureintro; decide) rfl

theorem gcBox_alignAsUsize8_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (func asNzFn getFn : Function) (asNzName getName : FnName) (pNz pGet : MrThinPtr)
    (hNzSpec : ⊢@{IProp GF} live_fn_spec env TermPost asNzFn
      (fun args => iprop(⌜args = [(stdAlignVal 8, stdAlignTy)]⌝)) (fun rv => iprop(⌜rv = gcNonZeroUsizeVal8⌝)))
    (hGetSpec : ⊢@{IProp GF} live_fn_spec env TermPost getFn
      (fun args => iprop(⌜args = [(gcNonZeroUsizeVal8, gcNonZeroUsizeTy)]⌝)) (fun rv => iprop(⌜rv = .Int 8⌝)))
    (hwf : func.Wf X86_64 env.prog) (hstart : func.start = cacheBb 0) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (hf0 : func.locals.get (ln 0) = some u64Ty) (hf1 : func.locals.get (ln 1) = some stdAlignTy)
    (hf2 : func.locals.get (ln 2) = some gcNonZeroUsizeTy) (hf3 : func.locals.get (ln 3) = some stdAlignTy)
    (hbb0 : func.blocks.get (cacheBb 0) = some ⟨[.Validate (.Local (ln 1)) true, .StorageLive (ln 2), .StorageLive (ln 3), .Assign (.Local (ln 3)) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer asNzName) stdFnPtrTy) func.calling_convention [.InPlace (.Local (ln 3))] (.Local (ln 2)) (some (cacheBb 5)) (some (cacheBb 2)), .Regular⟩)
    (hbb5 : func.blocks.get (cacheBb 5) = some ⟨[.Validate (.Local (ln 2)) false], .Goto (cacheBb 1), .Regular⟩)
    (hbb1 : func.blocks.get (cacheBb 1) = some ⟨[.StorageDead (ln 3)],
      .Call (.Constant (.FnPointer getName) stdFnPtrTy) func.calling_convention [.InPlace (.Local (ln 2))] (.Local (ln 0)) (some (cacheBb 6)) (some (cacheBb 4)), .Regular⟩)
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Goto (cacheBb 3), .Regular⟩)
    (hbb3 : func.blocks.get (cacheBb 3) = some ⟨[.StorageDead (ln 2)], .Return, .Regular⟩)
    (hpNz : env.fn_ptrs.get asNzName = some pNz) (hfrNz : (env.fnFromPtr (.Ptr (pNz.widen none))).run = .ret (.ok asNzFn))
    (hwfNz : asNzFn.Wf X86_64 env.prog) (hvszNz : asNzFn.localsValidSize X86_64 = true) (hcNz : func.calling_convention = asNzFn.calling_convention)
    (hrNz : asNzFn.locals.get asNzFn.ret = some gcNonZeroUsizeTy) (haNz : asNzFn.args = [ln 1]) (ha1Nz : asNzFn.locals.get (ln 1) = some stdAlignTy)
    (hpGet : env.fn_ptrs.get getName = some pGet) (hfrGet : (env.fnFromPtr (.Ptr (pGet.widen none))).run = .ret (.ok getFn))
    (hwfGet : getFn.Wf X86_64 env.prog) (hvszGet : getFn.localsValidSize X86_64 = true) (hcGet : func.calling_convention = getFn.calling_convention)
    (hrGet : getFn.locals.get getFn.ret = some u64Ty) (haGet : getFn.args = [ln 1]) (ha1Get : getFn.locals.get (ln 1) = some gcNonZeroUsizeTy) :
    ⊢@{IProp GF} live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(stdAlignVal 8, stdAlignTy)]⌝))
        (fun rv => iprop(⌜rv = .Int 8⌝)) := by
  have hwf0 := (Function.wf_locals_get hwf hf0).1
  have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hwf2 := (Function.wf_locals_get hwf hf2).1
  have hlay0 : u64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
  have hlay1 : stdAlignTy.layout? X86_64 = some (.Sized gcSz8 gcAl8) := stdAlignTy_layout? X86_64
  have hlay2 : gcNonZeroUsizeTy.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
  have hsz8 : Target.validSize X86_64 gcSz8 = true := by decide
  have hno2 : gcNonZeroUsizeTy.hasNoSafePtrs = true := by cbv
  have habi2 : checkAbiCompatibility gcNonZeroUsizeTy gcNonZeroUsizeTy = .ret true := by cbv
  ihave #HsNz := hNzSpec
  ihave #HsGet := hGetSpec
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) u64Ty stdAlignTy gcSz8 gcSz8 gcAl8 gcAl8 _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide) hlay0 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨⟨#HsNz, #HsGet⟩, %harg⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases List.cons.inj harg with ⟨hvt, _⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some u64Ty := by rw [hret]; exact hf0
  let t2 := ln 2; let t3 := ln 3
  have hge2 : compare (ln 2) t2 ≠ .gt := by decide
  have hge3 : compare (ln 2) t3 ≠ .gt := by decide
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne02 : ln 0 ≠ t2 := by decide
  have hne12 : ln 1 ≠ t2 := by decide
  have hne03 : ln 0 ≠ t3 := by decide
  have hne13 : ln 1 ≠ t3 := by decide
  have hne23 : t2 ≠ t3 := by decide
  std_val_hb containers_widePtrWf hlive hwf1 Hp1 stdAlignTy_hasNoSafePtrs at hbb0, hf1
  std_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hf2, hsz8
  std_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun3 Hp1 Hp3 with hbb0, hf3, hf1, hwf1, stdAlignTy_hasNoSafePtrs
  iapply (std_live_wp_call_1 containers_widePtrWf (Pre := fun args => iprop(⌜args = [(stdAlignVal 8, stdAlignTy)]⌝))
    (Post := fun rv => iprop(⌜rv = gcNonZeroUsizeVal8⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact stdAlignTy_hasNoSafePtrs }
  { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hpNz }; { exact hfrNz }; { exact hwfNz }; { exact hvszNz }
  { exact hcNz }; { exact hrNz }; { exact habi2 }; { exact haNz }; { exact ha1Nz }; { exact std_abi_self_align }
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp3]; { iexact Hp3 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact HsNz }
  iintro %rv2 %hrv2 _ Hp2 Hun3; subst hrv2; dsimp only [StackFrame.jumpToBlock]
  std_val_hb containers_widePtrWf hlive hwf2 Hp2 hno2 at hbb5, hf2
  std_goto_hb hbb5; dsimp only [StackFrame.jumpToBlock]
  std_sd_un_hb hlive Htok3 Hun3 at t3 with hbb1, hf3
  iapply (std_live_wp_call_1 containers_widePtrWf (Pre := fun args => iprop(⌜args = [(gcNonZeroUsizeVal8, gcNonZeroUsizeTy)]⌝))
    (Post := fun rv => iprop(⌜rv = .Int 8⌝)))
  { exact hbb1 }; { rfl }; { rfl }; { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact hno2 }
  { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hpGet }; { exact hfrGet }; { exact hwfGet }; { exact hvszGet }
  { exact hcGet }; { exact hrGet }; { exact std_abi_self_u64 }; { exact haGet }; { exact ha1Get }; { exact habi2 }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp2]; { iexact Hp2 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact HsGet }
  iintro %rv0 %hrv0 _ Hp0 Hun2; subst hrv0; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb6
  std_sd_un_hb hlive Htok2 Hun2 at t2 with hbb3, hf2
  std_ret1_hb containers_widePtrWf hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with
    hbb3, hret, hrl0, hlay0, hwf0, gc_u64_noSafePtrs, id1, (stdAlignVal 8), stdAlignTy, hf1, hlay1, hprov1
  ipureintro; rfl

theorem gc_u64_canRep_of_bounds {x : Int} (h0 : 0 ≤ x) (h1 : x < 18446744073709551616) :
    u64IntTy.canRepresent x = true := by
  rw [u64_canRepresent_iff]; refine ⟨h0, ?_⟩
  have h264 : (2 ^ 64 : Int) = 18446744073709551616 := by decide
  omega

theorem gc_u64_bringInBounds_of_bounds {x : Int} (h0 : 0 ≤ x) (h1 : x < 18446744073709551616) :
    u64IntTy.bringInBounds x = x := by
  change x % Int.ofNat (2 ^ (8 * 8)) = x
  have h264 : Int.ofNat (2 ^ (8 * 8)) = 18446744073709551616 := by decide
  rw [h264]; exact Int.emod_eq_of_lt h0 h1

theorem gcBox_addOverflow120_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF) :
    ⊢@{IProp GF} live_fn_spec env TermPost gcFn120
        (fun args => iprop(⌜args = [(.Int 9223372036854775807, u64Ty), (.Int 1, u64Ty)]⌝))
        (fun rv => iprop(⌜rv = .Tuple [.Int 9223372036854775808, .Bool false]⌝)) := by
  have hwf := hpc ▸ (function_wf_of_initOk containersMonoProg_initOk gcFn120_get).1
  have hf0 : gcFn120.locals.get (ln 0) = some gcTupleU64BoolTy := rfl
  have hf1 : gcFn120.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : gcFn120.locals.get (ln 2) = some u64Ty := rfl
  have hwf0 := (Function.wf_locals_get hwf hf0).1
  have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hlay0 : gcTupleU64BoolTy.layout? X86_64 = some (.Sized gcSz16 gcAl8) := by decide
  have hlay1 : u64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
  have hno0 : gcTupleU64BoolTy.hasNoSafePtrs = true := by cbv
  have hbb0 : gcFn120.blocks.get (cacheBb 0) = some (bbAt gcFn120 (cacheBb 0)) := rfl
  refine std_enter_fn_2 env TermPost gcFn120 (ln 3) (ln 1) (ln 2) gcTupleU64BoolTy u64Ty u64Ty
    gcSz16 gcSz8 gcSz8 gcAl8 gcAl8 gcAl8 _ _
    rfl hf0 hf1 hf2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hlay0 hlay1 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨%harg, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, hv2, hty2⟩; subst v2 ty2
  dsimp only [fr]
  have hret120 : gcFn120.ret = ln 0 := rfl
  rw [hret120] at hlive
  std_val_hb containers_widePtrWf hlive hwf1 Hp1 gc_u64_noSafePtrs at hbb0, hf1
  std_val_hb containers_widePtrWf hlive hwf1 Hp2 gc_u64_noSafePtrs at hbb0, hf2
  iapply (gcBox_assign_binOp_locals_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up (bbAt gcFn120 (cacheBb 0))
    (ln 0) (ln 1) (ln 2) (.IntWithOverflow .Add) u64Ty u64Ty gcTupleU64BoolTy
    (.Int 9223372036854775807) (.Int 1) (.Tuple [.Int 9223372036854775808, .Bool false]) ret_ptr p1 p2 (.own 1) (.own 1)
    hbb0 rfl rfl hf0 (hlive.get (by live_mem)) hf1 (hlive.get (by live_mem)) hf2 (hlive.get (by live_mem))
    hwf0 hwf1 hwf1 gc_u64_noSafePtrs gc_u64_noSafePtrs
    (by
      rw [GlobalEnv.evalBinOpLang.eq_def]
      dsimp only [u64Ty, gcTupleU64BoolTy, gcU64Ty, gcU64Int, gcSz16, gcAl8,
        Bind.bind, Pure.pure, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.pure, ExceptT.bindCont, Specr.ITree.bind, Specr.ITree.pure]
      have hb : u64IntTy.bringInBounds (9223372036854775807 + 1) = 9223372036854775808 :=
        (gc_u64_bringInBounds_of_bounds (by omega) (by omega)).trans (by omega)
      have hc : (u64IntTy.canRepresent (9223372036854775807 + 1)) = true :=
        gc_u64_canRep_of_bounds (by omega) (by omega)
      rw [hb, hc]; rfl)
    (by
      unfold gcTupleU64BoolTy val_valid tuple_fields_valid
      isplitr; { ipureintro; rfl }
      isplitr; { unfold val_valid gcU64Ty; ipureintro; exact gc_u64_canRep_of_bounds (by omega) (by omega) }
      unfold tuple_fields_valid; isplitr; { unfold val_valid; ipureintro; trivial }
      unfold tuple_fields_valid; itrivial))
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hp2]; { iexact Hp2 }
  iintro Hp0 Hp1 Hp2
  iapply (std_return_fn_2 containers_widePtrWf env TermPost tid _ callers caller_fr _ up _ nb ub caller_ret_ptr
    (ln 3) (ln 0) (ln 1) (ln 2) ret_ptr p1 p2 gcTupleU64BoolTy u64Ty u64Ty
    (.Tuple [.Int 9223372036854775808, .Bool false]) (.Int 9223372036854775807) (.Int 1)
    id0 id1 id2 gcSz16 gcSz8 gcSz8 gcAl8 gcAl8 gcAl8 _
    rfl hbb0 rfl rfl hret120 (by decide) (by decide) hlive hf0 hf1 hf2 hprov0 hprov1 hprov2 hlay0 hlay1 hlay1 hwf0 hno0)
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  ipureintro; rfl

theorem gcBox_call_0 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF) (callers : SpecList (StackFrame (BasicMem X86_64)))
    (caller_fr : StackFrame (BasicMem X86_64)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : MiniRust.Ty) (conv : CallingConvention) (retLoc : LocalName)
    (nb : BbName) (ub : Option BbName) (callee : Function) (fnPtr retPtr : MrThinPtr)
    (ret_ty : MiniRust.Ty) (Pre : SpecList (MrValue × MiniRust.Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [] (.Local retLoc) (some nb) ub)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf X86_64 callee env.prog) (hvsz : Function.localsValidSize X86_64 callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true) (hargs_nil : callee.args = []) :
    ▷ (live_place_pts_uninit X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        Pre [] ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid X86_64 env ret_val ret_ty -∗
          live_place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Hpre, Hfn, Hk⟩
  iapply (live_wp_call_frame containers_widePtrWf env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post hbb hlen hterm hfty_ret hget_ret
    hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat (Pre []) emp [] ?_ (by rw [hargs_nil]; rfl) ?_)
  · iintro Hpre; iapply evalArgsWP_nil; dsimp only [listSep]
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    isplitr; · itrivial
    isplitl [Hpre]; · iexact Hpre
    itrivial
  · intro loc _ _ hc; rw [hargs_nil] at hc; simp at hc
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Hpre]; · iexact Hpre
    isplitl [Hfn]; · iexact Hfn
    iintro %rv _ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr

theorem gcBox_return_fn_1_with1 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (caller_fr fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : MrThinPtr)
    (bound r a1 tex : LocalName) (ret_ptr p1 pex : MrThinPtr)
    (ret_ty ty1 tyex : MiniRust.Ty) (ret_val v1 vex : MrValue)
    (ret_id id1 idex : AllocId) (ret_sz sz1 szex : Size) (ret_al al1 alex : Align)
    (Post : MrValue → IProp GF)
    (hpop : fr.stack_pop_action = StackPopAction.BackToCaller (some nb) ub caller_ret_ptr)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Return)
    (hr_eq : fr.func.ret = r) (hne01 : r ≠ a1) (hne0ex : r ≠ tex)
    (hlive : LiveLocals bound fr.locals [(tex, pex), (r, ret_ptr), (a1, p1)])
    (hret : fr.func.locals.get r = some ret_ty) (hf1 : fr.func.locals.get a1 = some ty1) (hfex : fr.func.locals.get tex = some tyex)
    (hprov0 : ret_ptr.provenance = some (ret_id, ())) (hprov1 : p1.provenance = some (id1, ())) (hprovex : pex.provenance = some (idex, ()))
    (hlay0 : ret_ty.layout? X86_64 = some (.Sized ret_sz ret_al)) (hlay1 : ty1.layout? X86_64 = some (.Sized sz1 al1)) (hlayex : tyex.layout? X86_64 = some (.Sized szex alex))
    (hwf0 : ret_ty.Wf X86_64 env.prog) (hno0 : ret_ty.hasNoSafePtrs = true) :
    stackSlotTok X86_64 ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
    live_place_pts X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty ∗
    stackSlotTok X86_64 id1 .Stack p1.addr sz1 al1 ∗
    live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
    stackSlotTok X86_64 idex .Stack pex.addr szex alex ∗
    live_place_pts X86_64 env { ptr := pex.widen none, aligned := true } (.own 1) vex tyex ∗
    live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
    (∀ ret_val caller_th',
      ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
      Post ret_val -∗
      live_place_pts X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
      threadWP env TermPost tid caller_th') ∗
    Post ret_val ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [caller_fr] ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hloc0 : fr.locals.get r = some ret_ptr := hlive.get (by live_mem)
  have hperm := hlive.perm_ret (ret := r) (ptr := ret_ptr) [(tex, pex), (a1, p1)]
    (by simp) (by rw [std_removeLocal_cons_ne hne0ex.symm, std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil])
  rw [← hr_eq] at hloc0 hret hperm
  iintro ⟨Htok0, Hp0, Htok1, Hp1, Htokex, Hpex, Hdst, Hcont, Hpost⟩
  iapply (live_wp_return_fn_live containers_widePtrWf env TermPost tid exits caller_fr fr callers up blk nb ub
    caller_ret_ptr ret_ptr ret_ty ret_val ret_id ret_sz ret_al [(tex, pex), (a1, p1)] Post
    hblk heq hterm hpop hret hloc0 hperm hprov0 hlay0 hwf0 hno0)
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitr [Hpost]
  · dsimp only [listSep]
    isplitl [Htokex Hpex]
    · iapply (live_local_slot_res_of_pts env fr.func tex pex idex szex alex vex tyex hfex hlayex hprovex)
      isplitl [Htokex]; { iexact Htokex }; iexact Hpex
    isplitr []
    · iapply (live_local_slot_res_of_pts env fr.func a1 p1 id1 sz1 al1 v1 ty1 hf1 hlay1 hprov1)
      isplitl [Htok1]; { iexact Htok1 }; iexact Hp1
    · ipureintro; trivial
  iexact Hpost

theorem gcBox_switch_tupleField1_bool_false {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF) (callers : SpecList (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (s : LocalName) (s_ptr : MrThinPtr) (bFalse bTrue : BbName) (v0 : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Field (.Local s) 1))) ⟨[(0, bFalse)]⟩ bTrue)
    (hfs : fr.func.locals.get s = some gcTupleU64BoolTy) (hs : fr.locals.get s = some s_ptr)
    (hwf_tup : gcTupleU64BoolTy.Wf X86_64 env.prog) (hwf_b : MiniRust.Ty.Bool.Wf X86_64 env.prog)
    (hal_s : gcAl8.isAligned s_ptr.addr = true)
    (hinb_addr : SpecInt.inBounds (s_ptr.addr + 8) .Unsigned (Target.ptrSize X86_64) = true) :
    let root : MrPlace := { ptr := s_ptr.widen none, aligned := true }
    ▷ (live_place_pts X86_64 env root (.own 1) (.Tuple [v0, .Bool false]) gcTupleU64BoolTy ∗
        live_place_inbounds X86_64 root gcSz16 ∗
        (live_place_pts X86_64 env root (.own 1) (.Tuple [v0, .Bool false]) gcTupleU64BoolTy -∗
          cfg_region_wp env TermPost tid exits { stack := callers ++ [fr.jumpToBlock bFalse], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro root
  refine cfg_region_wp_switch env TermPost tid exits callers fr up blk
    (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Field (.Local s) 1))) ⟨[(0, bFalse)]⟩ bTrue hblk heq hterm _ ?_
  apply (iwp_evalValue_unOp_cast_transmute_bool_to_u8 (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalValue_load_noSafePtrs_live (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_field (threadWP env TermPost) NoErrPost tid)
  iintro ⟨Hs, #Hinb, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up s gcTupleU64BoolTy s_ptr hfs hs
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  have hlay_tot : gcTupleU64BoolTy.layout? X86_64 = some (.Sized gcSz16 gcAl8) := by decide
  have hacc := live_place_pts_to_ptr_inbounds_offset_acc (GF := GF) env root (.own 1) (.Tuple [v0, .Bool false])
    gcTupleU64BoolTy gcSz16 gcAl8 Size.ZERO gcSz8 hlay_tot (by decide)
  rw [show (placeOffset root Size.ZERO).ptr.thin_pointer = root.ptr.thin_pointer by simp [placeOffset, Size.ZERO, Size.bytes, ThinPointer.widen]] at hacc
  icases hacc $$ [Hs] with ⟨%dq_a, Hraw, Halive, Hclose_off⟩; · iframe Hs Hinb
  iexists [({ raw := 0 }, gcU64Ty), ({ raw := 8 }, .Bool)], { «end» := gcSz16, align := gcAl8, packed_align := none }, none,
    gcSz8, .Bool, (.Sized gcSz16 gcAl8), gcSz16, (.Sized gcSz1 gcAl1), dq_a
  isplitr
  · ipureintro; refine ⟨rfl, by decide, by decide, rfl, Ty.layout_eq_ret_of_layout? X86_64 _ _ hlay_tot, rfl, by decide, rfl, by decide, hinb_addr⟩
  isplitl [Halive]; · iexact Halive
  iintro Halive'
  simp only [show (!(LayoutStrategy.Sized gcSz1 gcAl1).isSized) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  ihave Hs' := Hclose_off $$ Hraw Halive'
  have haligned : ∀ f ∈ ([({ raw := 0 }, gcU64Ty), ({ raw := 8 }, MiniRust.Ty.Bool)] : List (Offset × MiniRust.Ty)),
      ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) → fal.isAligned (s_ptr.addr + f.1.bytes) = true := by
    rintro ⟨o, ft⟩ hmem fsz fal hfl; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hl : gcU64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
      rw [hl] at hfl; cases hfl; simpa [Size.bytes] using hal_s
    · have hl : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized gcSz1 gcAl1) := rfl
      rw [hl] at hfl; cases hfl; unfold Align.isAligned gcAl1 Align.bytes Align.bytesNat; simp only [beq_iff_eq]; exact Int.emod_one _
  iunfold gcTupleU64BoolTy at Hs'
  icases (live_place_pts_tuple_field_acc_read (GF := GF) env root (.own 1) [v0, .Bool false]
    [({ raw := 0 }, gcU64Ty), ({ raw := 8 }, .Bool)] { «end» := gcSz16, align := gcAl8, packed_align := none }
    1 gcSz8 .Bool hwf_tup haligned rfl) $$ Hs' with ⟨%vi, %hvi, Hfld, Hclose_fld⟩
  cases hvi
  have hpoff : ({ ptr := ThinPointer.widen { addr := (s_ptr.widen none).thin_pointer.addr + gcSz8.bytes, provenance := (s_ptr.widen none).thin_pointer.provenance } none, aligned := true } : MrPlace) = placeOffset root gcSz8 := by
    simp [placeOffset, root, ThinPointer.widen]
  rw [hpoff]
  iexists (.own 1), (.Bool false); isplitr; · (ipureintro; exact ⟨hwf_b, gc_bool_noSafePtrs⟩)
  isplitl [Hfld]; · iexact Hfld
  iintro Hfld'; ihave Hs'' := Hclose_fld $$ Hfld'
  iexists false; isplitr; · (ipureintro; exact ⟨rfl, trivial⟩)
  iexists 0, { stack := callers ++ [fr.jumpToBlock bFalse], state := .Enabled, unwind_payloads := up }
  isplitr; · (ipureintro; exact ⟨rfl, Thread.jumpToBlock_append_singleton callers fr .Enabled up bFalse, rfl⟩)
  iapply Hk; unfold gcTupleU64BoolTy; iexact Hs''

macro "gc_sl" hlive:ident ptr:ident id:ident hprov:ident Htok:ident Hun:ident "at" loc:term "with" hb:term "," hl:term "," hlay:term "," hsz:term : tactic => `(tactic| (
  iapply (live_wp_storageLive_fresh (loc := $loc))
  { exact $hb }; { rfl }; { rfl }; { exact $hl }; { exact $hlay }
  { exact ($hlive).get_none (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption) | decide)) }
  { exact $hsz }
  inext; iintro %$id %addr %_ $Htok:ident $Hun:ident
  let $ptr:ident : MrThinPtr := { addr := addr, provenance := some ($id, ()) }
  have $hprov : ($ptr).provenance = some ($id, ()) := rfl
  have $hlive := (($hlive).insert_fresh (loc := $loc) $ptr (by first | assumption | decide)
    (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption) | decide))).2
  try dsimp only))

macro "gc_sd" hlive:ident Htok:ident Hpts:ident "at" loc:term "with" hb:term "," hl:term "," hlay:term "," hprov:term : tactic => `(tactic| (
  obtain ⟨locals', hrem_sd, hlive_raw_sd⟩ := ($hlive).remove (loc := $loc) (by first | assumption | decide) (by live_mem)
  repeat first
    | rw [std_removeLocal_nil] at hlive_raw_sd
    | rw [std_removeLocal_cons_eq] at hlive_raw_sd
    | rw [std_removeLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption) | decide)] at hlive_raw_sd
  have $hlive := hlive_raw_sd
  iapply (live_wp_storageDead (loc := $loc) (locals' := locals'))
  { exact $hb }; { rfl }; { rfl }; { exact $hl }; { exact $hlay }; { exact hrem_sd }; { exact $hprov }
  inext; isplitl [$Htok]; { iexact $Htok }; isplitl [$Hpts]; { iexact $Hpts }; try dsimp only))

macro "gc_sd_un" hlive:ident Htok:ident Hun:ident "at" loc:term "with" hb:term "," hl:term "," hlay:term "," hprov:term : tactic => `(tactic| (
  obtain ⟨locals', hrem_sd, hlive_raw_sd⟩ := ($hlive).remove (loc := $loc) (by first | assumption | decide) (by live_mem)
  repeat first
    | rw [std_removeLocal_nil] at hlive_raw_sd
    | rw [std_removeLocal_cons_eq] at hlive_raw_sd
    | rw [std_removeLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption) | decide)] at hlive_raw_sd
  have $hlive := hlive_raw_sd
  iapply (live_wp_storageDead_uninit (loc := $loc) (locals' := locals'))
  { exact $hb }; { rfl }; { rfl }; { exact $hl }; { exact $hlay }; { exact hrem_sd }; { exact $hprov }
  inext; isplitl [$Htok]; { iexact $Htok }; isplitl [$Hun]; { iexact $Hun }; try dsimp only))

theorem gcBox_maxSizeForAlign8_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (func isizeFn addOvFn asUsizeFn : Function) (isizeName addOvName asUsizeName : FnName)
    (pI pAdd pAs : MrThinPtr) (ExtraPre ExtraPost : IProp GF)
    (hAddSpec : ⊢@{IProp GF} live_fn_spec env TermPost addOvFn
      (fun args => iprop(⌜args = [(.Int 9223372036854775807, u64Ty), (.Int 1, u64Ty)]⌝))
      (fun rv => iprop(⌜rv = .Tuple [.Int 9223372036854775808, .Bool false]⌝)))
    (hAsSpec : ⊢@{IProp GF} live_fn_spec env TermPost asUsizeFn
      (fun args => iprop(⌜args = [(stdAlignVal 8, stdAlignTy)]⌝)) (fun rv => iprop(⌜rv = .Int 8⌝)))
    (hwf : func.Wf X86_64 env.prog) (hstart : func.start = cacheBb 0) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (hf0 : func.locals.get (ln 0) = some u64Ty) (hf1 : func.locals.get (ln 1) = some stdAlignTy)
    (hf2 : func.locals.get (ln 2) = some u64Ty) (hf3 : func.locals.get (ln 3) = some u64Ty)
    (hf4 : func.locals.get (ln 4) = some gcTupleU64BoolTy) (hf5 : func.locals.get (ln 5) = some u64Ty)
    (hf6 : func.locals.get (ln 6) = some stdAlignTy) (hf7 : func.locals.get (ln 7) = some stdI64Ty)
    (hbb0 : func.blocks.get (cacheBb 0) = some ⟨[.Validate (.Local (ln 1)) true, .StorageLive (ln 4), .StorageLive (ln 2), .StorageLive (ln 3), .StorageLive (ln 7)],
      .Call (.Constant (.FnPointer isizeName) stdFnPtrTy) func.calling_convention [] (.Local (ln 7)) (some (cacheBb 7)) none, .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[.Assign (.Local (ln 3)) (.UnOp (.Cast (.IntToInt u64IntTy)) (.Load (.Local (ln 7)))), .StorageDead (ln 7)],
      .Call (.Constant (.FnPointer addOvName) stdFnPtrTy) func.calling_convention
        [.ByValue (.Load (.Local (ln 3))), .ByValue (.Constant (.Int 1) u64Ty)] (.Local (ln 4)) (some (cacheBb 8)) (some (cacheBb 2)), .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[.Validate (.Local (ln 4)) false], .Goto (cacheBb 1), .Regular⟩)
    (hbb1 : func.blocks.get (cacheBb 1) = some ⟨[],
      .Switch (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Field (.Local (ln 4)) 1))) ⟨[(0, cacheBb 3)]⟩ (cacheBb 9), .Regular⟩)
    (hbb3 : func.blocks.get (cacheBb 3) = some ⟨[.Assign (.Local (ln 2)) (.Load (.Field (.Local (ln 4)) 0)), .StorageDead (ln 3), .StorageLive (ln 5), .StorageLive (ln 6), .Assign (.Local (ln 6)) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer asUsizeName) stdFnPtrTy) func.calling_convention [.InPlace (.Local (ln 6))] (.Local (ln 5)) (some (cacheBb 10)) (some (cacheBb 6)), .Regular⟩)
    (hbb10 : func.blocks.get (cacheBb 10) = some ⟨[], .Goto (cacheBb 5), .Regular⟩)
    (hbb5 : func.blocks.get (cacheBb 5) = some ⟨[.StorageDead (ln 6), .Assign (.Local (ln 0)) (.BinOp (.Int .SubUnchecked) (.Load (.Local (ln 2))) (.Load (.Local (ln 5)))), .StorageDead (ln 5), .StorageDead (ln 2)], .Return, .Regular⟩)
    (hpI : env.fn_ptrs.get isizeName = some pI) (hfrI : (env.fnFromPtr (.Ptr (pI.widen none))).run = .ret (.ok isizeFn))
    (hwfI : isizeFn.Wf X86_64 env.prog) (hvszI : isizeFn.localsValidSize X86_64 = true) (hcI : func.calling_convention = isizeFn.calling_convention)
    (hrI : isizeFn.locals.get isizeFn.ret = some stdI64Ty) (haI : isizeFn.args = [])
    (hpAdd : env.fn_ptrs.get addOvName = some pAdd) (hfrAdd : (env.fnFromPtr (.Ptr (pAdd.widen none))).run = .ret (.ok addOvFn))
    (hwfAdd : addOvFn.Wf X86_64 env.prog) (hvszAdd : addOvFn.localsValidSize X86_64 = true) (hcAdd : func.calling_convention = addOvFn.calling_convention)
    (hrAdd : addOvFn.locals.get addOvFn.ret = some gcTupleU64BoolTy) (haAdd : addOvFn.args = [ln 1, ln 2])
    (ha1Add : addOvFn.locals.get (ln 1) = some u64Ty) (ha2Add : addOvFn.locals.get (ln 2) = some u64Ty)
    (hpAs : env.fn_ptrs.get asUsizeName = some pAs) (hfrAs : (env.fnFromPtr (.Ptr (pAs.widen none))).run = .ret (.ok asUsizeFn))
    (hwfAs : asUsizeFn.Wf X86_64 env.prog) (hvszAs : asUsizeFn.localsValidSize X86_64 = true) (hcAs : func.calling_convention = asUsizeFn.calling_convention)
    (hrAs : asUsizeFn.locals.get asUsizeFn.ret = some u64Ty) (haAs : asUsizeFn.args = [ln 1]) (ha1As : asUsizeFn.locals.get (ln 1) = some stdAlignTy) :
    live_fn_spec env TermPost isizeFn
      (fun args => iprop(⌜args = []⌝ ∗ ExtraPre)) (fun rv => iprop(⌜rv = .Int 9223372036854775807⌝ ∗ ExtraPost)) ⊢@{IProp GF}
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(stdAlignVal 8, stdAlignTy)]⌝ ∗ ExtraPre))
        (fun rv => iprop(⌜rv = .Int 9223372036854775800⌝ ∗ ExtraPost)) := by
  have hwf0 := (Function.wf_locals_get hwf hf0).1; have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hwf4 := (Function.wf_locals_get hwf hf4).1; have hwf7 := (Function.wf_locals_get hwf hf7).1
  have hwf_b : MiniRust.Ty.Bool.Wf X86_64 env.prog := by unfold MiniRust.Ty.Wf MiniRust.Ty.checkWf; rfl
  have hlay0 : u64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
  have hlay1 : stdAlignTy.layout? X86_64 = some (.Sized gcSz8 gcAl8) := stdAlignTy_layout? X86_64
  have hlay4 : gcTupleU64BoolTy.layout? X86_64 = some (.Sized gcSz16 gcAl8) := by decide
  have hlay7 : stdI64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
  have ⟨hsz8, hsz16⟩ : Target.validSize X86_64 gcSz8 = true ∧ Target.validSize X86_64 gcSz16 = true := by decide
  have hno4 : gcTupleU64BoolTy.hasNoSafePtrs = true := by cbv
  have habi_i64 : checkAbiCompatibility stdI64Ty stdI64Ty = .ret true := by rw [checkAbiCompatibility.eq_def]; cbv
  have habi_tup : checkAbiCompatibility gcTupleU64BoolTy gcTupleU64BoolTy = .ret true := by cbv
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) u64Ty stdAlignTy gcSz8 gcSz8 gcAl8 gcAl8 _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide) hlay0 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨#HsI, ⟨%harg, Hextra⟩⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  ihave #HsAdd := hAddSpec; ihave #HsAs := hAsSpec
  rcases List.cons.inj harg with ⟨hvt, _⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  let t2 := ln 2; let t3 := ln 3; let t4 := ln 4; let t5 := ln 5; let t6 := ln 6; let t7 := ln 7
  have ⟨hge4, hge2, hge3, hge5, hge6, hge7⟩ :
    compare (ln 2) t4 ≠ .gt ∧ compare (ln 2) t2 ≠ .gt ∧ compare (ln 2) t3 ≠ .gt ∧
    compare (ln 2) t5 ≠ .gt ∧ compare (ln 2) t6 ≠ .gt ∧ compare (ln 2) t7 ≠ .gt := by decide
  have ⟨hne01, hne04, hne14, hne02, hne12, hne42⟩ :
    ln 0 ≠ ln 1 ∧ ln 0 ≠ t4 ∧ ln 1 ≠ t4 ∧ ln 0 ≠ t2 ∧ ln 1 ≠ t2 ∧ t4 ≠ t2 := by decide
  have ⟨hne03, hne13, hne43, hne23, hne07, hne17, hne47, hne27, hne37⟩ :
    ln 0 ≠ t3 ∧ ln 1 ≠ t3 ∧ t4 ≠ t3 ∧ t2 ≠ t3 ∧ ln 0 ≠ t7 ∧ ln 1 ≠ t7 ∧ t4 ≠ t7 ∧ t2 ≠ t7 ∧ t3 ≠ t7 := by decide
  have ⟨hne05, hne15, hne45, hne25, hne06, hne16, hne46, hne26, hne56⟩ :
    ln 0 ≠ t5 ∧ ln 1 ≠ t5 ∧ t4 ≠ t5 ∧ t2 ≠ t5 ∧ ln 0 ≠ t6 ∧ ln 1 ≠ t6 ∧ t4 ≠ t6 ∧ t2 ≠ t6 ∧ t5 ≠ t6 := by decide
  std_val_hb containers_widePtrWf hlive hwf1 Hp1 stdAlignTy_hasNoSafePtrs at hbb0, hf1
  iapply (live_wp_storageLive_fresh (loc := t4))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf4 }; { exact hlay4 }
  { exact hlive.get_none (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by assumption)) }
  { exact hsz16 }
  inext; iintro %id4 %addr4 %⟨hpos4, hal4, hinb4⟩ Htok4 Hun4
  let pt4 : MrThinPtr := { addr := addr4, provenance := some (id4, ()) }
  have hprov4 : pt4.provenance = some (id4, ()) := rfl
  have hlive := (hlive.insert_fresh (loc := t4) pt4 hge4
    (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by assumption))).2
  dsimp only
  gc_sl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hf2, hlay0, hsz8
  gc_sl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hlay0, hsz8
  gc_sl hlive pt7 id7 hprov7 Htok7 Hun7 at t7 with hbb0, hf7, hlay7, hsz8
  iapply (gcBox_call_0 (Pre := fun args => iprop(⌜args = []⌝ ∗ ExtraPre))
    (Post := fun rv => iprop(⌜rv = .Int 9223372036854775807⌝ ∗ ExtraPost)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf7 }; { exact hlive.get (by live_mem) }
  { exact hpI }; { exact hfrI }; { exact hwfI }; { exact hvszI }; { exact hcI }; { exact hrI }; { exact habi_i64 }; { exact haI }
  inext; isplitl [Hun7]; { iexact Hun7 }; isplitl [Hextra]; { isplitr; { ipureintro; rfl }; iexact Hextra }; isplitr; { iexact HsI }
  iintro %rv7 ⟨%hrv7, Hextra⟩ _ Hp7; subst hrv7; dsimp only [StackFrame.jumpToBlock]
  iapply (gcBox_assign_unOp_local_uninit (dq := .own 1) (srcVal := .Int 9223372036854775807) (outVal := .Int 9223372036854775807))
  { exact hbb7 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hf7 }; { exact hlive.get (by live_mem) }
  { exact hwf0 }; { exact hwf7 }; { cbv }
  { dsimp only [stdI64Ty, GlobalEnv.evalUnOpLang, GlobalEnv.evalCastOpLang, Bind.bind, Pure.pure, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.pure, ExceptT.bindCont, Specr.ITree.bind, Specr.ITree.pure]
    have hb : u64IntTy.bringInBounds 9223372036854775807 = 9223372036854775807 :=
      gc_u64_bringInBounds_of_bounds (by omega) (by omega)
    rw [hb] }
  { unfold val_valid; ipureintro; exact gc_u64_canRep_of_bounds (by omega) (by omega) }
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp7]; { iexact Hp7 }; iintro Hp3 Hp7
  gc_sd hlive Htok7 Hp7 at t7 with hbb7, hf7, hlay7, hprov7
  iapply (gcBox_call_2_byValLocal_constInt (arg1Val := .Int 9223372036854775807)
    (Pre := fun args => iprop(⌜args = [(.Int 9223372036854775807, u64Ty), (.Int 1, u64Ty)]⌝))
    (Post := fun rv => iprop(⌜rv = .Tuple [.Int 9223372036854775808, .Bool false]⌝)))
  { exact hbb7 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf0 }; { exact gc_u64_noSafePtrs }
  { exact hwf0 }; { exact gc_u64_canRep_of_bounds (by omega) (by omega) }; { exact hf4 }; { exact hlive.get (by live_mem) }
  { exact hpAdd }; { exact hfrAdd }; { exact hwfAdd }; { exact hvszAdd }; { exact hcAdd }; { exact hrAdd }; { exact habi_tup }
  { exact haAdd }; { exact ha1Add }; { exact std_abi_self_u64 }; { exact ha2Add }; { exact std_abi_self_u64 }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hp3]; { iexact Hp3 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact HsAdd }
  iintro %rv4 %hrv4 _ Hp4 Hp3; subst hrv4; dsimp only [StackFrame.jumpToBlock]
  std_val_hb containers_widePtrWf hlive hwf4 Hp4 hno4 at hbb8, hf4
  std_goto_hb hbb8; dsimp only [StackFrame.jumpToBlock]
  icases (stackSlotTok_to_live_place_inbounds id4 .Stack addr4 gcSz16 gcAl8) $$ Htok4 with ⟨Htok4, #Hinb4⟩
  have hinb4' : SpecInt.inBounds (addr4 + 16) .Unsigned (Target.ptrSize X86_64) = true := hinb4
  have hinb4_8 : SpecInt.inBounds (pt4.addr + 8) .Unsigned (Target.ptrSize X86_64) = true :=
    specInt_inBounds_unsigned_le (by dsimp only [pt4]; omega) (by dsimp only [pt4]; omega) hinb4'
  have hinb4_0 : SpecInt.inBounds (pt4.addr + 0) .Unsigned (Target.ptrSize X86_64) = true :=
    specInt_inBounds_unsigned_le (by dsimp only [pt4]; omega) (by dsimp only [pt4]; omega) hinb4'
  iapply (gcBox_switch_tupleField1_bool_false (v0 := .Int 9223372036854775808))
  { exact hbb1 }; { rfl }; { rfl }; { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf4 }; { exact hwf_b }; { exact hal4 }; { exact hinb4_8 }
  inext; isplitl [Hp4]; { iexact Hp4 }; isplitr; { iexact Hinb4 }; iintro Hp4; dsimp only [StackFrame.jumpToBlock]
  have haligned4 : ∀ f ∈ ([({ raw := 0 }, gcU64Ty), ({ raw := 8 }, MiniRust.Ty.Bool)] : List (Offset × MiniRust.Ty)),
      ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) → fal.isAligned (pt4.addr + f.1.bytes) = true := by
    rintro ⟨o, ft⟩ hmem fsz fal hfl; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hl : gcU64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by decide
      rw [hl] at hfl; cases hfl; simpa [Size.bytes] using hal4
    · have hl : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized gcSz1 gcAl1) := rfl
      rw [hl] at hfl; cases hfl; unfold Align.isAligned gcAl1 Align.bytes Align.bytesNat; simp only [beq_iff_eq]; exact Int.emod_one _
  iapply (live_wp_assign_field_load_local_uninit containers_widePtrWf (dq := .own 1)
    (vals := [.Int 9223372036854775808, .Bool false]) (v_f := .Int 9223372036854775808))
  { exact hbb3 }; { rfl }; { rfl }; { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hf4 }; { exact hlive.get (by live_mem) }
  { exact hwf4 }; { exact hwf0 }; { exact gc_u64_noSafePtrs }; { rfl }; { rfl }; { exact hlay4 }; { exact hlay0 }
  { decide }; { decide }; { exact hinb4_0 }; { exact haligned4 }
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp4]; { iunfold gcTupleU64BoolTy at Hp4; iexact Hp4 }; isplitr; { iexact Hinb4 }; iintro Hp2 Hp4 _
  gc_sd hlive Htok3 Hp3 at t3 with hbb3, hf3, hlay0, hprov3
  gc_sl hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb3, hf5, hlay0, hsz8
  gc_sl hlive pt6 id6 hprov6 Htok6 Hun6 at t6 with hbb3, hf6, hlay1, hsz8
  std_load_un_hb containers_widePtrWf hlive Hun6 Hp1 Hp6 with hbb3, hf6, hf1, hwf1, stdAlignTy_hasNoSafePtrs
  iapply (std_live_wp_call_1 containers_widePtrWf (Pre := fun args => iprop(⌜args = [(stdAlignVal 8, stdAlignTy)]⌝))
    (Post := fun rv => iprop(⌜rv = .Int 8⌝)))
  { exact hbb3 }; { rfl }; { rfl }; { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact stdAlignTy_hasNoSafePtrs }
  { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hpAs }; { exact hfrAs }; { exact hwfAs }; { exact hvszAs }
  { exact hcAs }; { exact hrAs }; { exact std_abi_self_u64 }; { exact haAs }; { exact ha1As }; { exact std_abi_self_align }
  inext; isplitl [Hun5]; { iexact Hun5 }; isplitl [Hp6]; { iexact Hp6 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact HsAs }
  iintro %rv5 %hrv5 _ Hp5 Hun6; subst hrv5; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb10; dsimp only [StackFrame.jumpToBlock]
  gc_sd_un hlive Htok6 Hun6 at t6 with hbb5, hf6, hlay1, hprov6
  iapply (gcBox_assign_binOp_locals_uninit (dq1 := .own 1) (dq2 := .own 1)
    (v1 := .Int 9223372036854775808) (v2 := .Int 8) (outVal := .Int 9223372036854775800))
  { exact hbb5 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hf5 }; { exact hlive.get (by live_mem) }
  { exact hwf0 }; { exact hwf0 }; { exact hwf0 }; { exact gc_u64_noSafePtrs }; { exact gc_u64_noSafePtrs }
  { have hev : GlobalEnv.evalIntBinOp .SubUnchecked 9223372036854775808 8 u64IntTy = .ret (.ok (9223372036854775808 - 8)) := by
      rw [GlobalEnv.evalIntBinOp.eq_def]
      have hrep : u64IntTy.canRepresent (9223372036854775808 - 8) = true := gc_u64_canRep_of_bounds (by omega) (by omega)
      simp only [hrep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    rw [GlobalEnv.evalBinOpLang.eq_def]; dsimp only [u64Ty]
    rw [hev]
    change ITree.ret (Except.ok (Value.Int (u64IntTy.bringInBounds (9223372036854775808 - 8)), Ty.Int u64IntTy)) = _
    rw [(gc_u64_bringInBounds_of_bounds (by omega) (by omega)).trans (show 9223372036854775808 - 8 = 9223372036854775800 by omega)] }
  { unfold val_valid; ipureintro; exact gc_u64_canRep_of_bounds (by omega) (by omega) }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp2]; { iexact Hp2 }; isplitl [Hp5]; { iexact Hp5 }; iintro Hp0 Hp2 Hp5
  gc_sd hlive Htok5 Hp5 at t5 with hbb5, hf5, hlay0, hprov5
  gc_sd hlive Htok2 Hp2 at t2 with hbb5, hf2, hlay0, hprov2
  iapply (gcBox_return_fn_1_with1 (callers := callers) (caller_fr := caller_fr)
    (bound := ln 2) (r := ln 0) (a1 := ln 1) (tex := t4)
    (ret_ty := u64Ty) (ty1 := stdAlignTy) (tyex := gcTupleU64BoolTy)
    (ret_val := .Int 9223372036854775800) (v1 := stdAlignVal 8) (vex := .Tuple [.Int 9223372036854775808, .Bool false]))
  { rfl }; { exact hbb5 }; { rfl }; { rfl }; { exact hret }; { exact hne01 }; { exact hne04 }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf4 }
  { exact hprov0 }; { exact hprov1 }; { exact hprov4 }
  { exact hlay0 }; { exact hlay1 }; { exact hlay4 }; { exact hwf0 }; { exact gc_u64_noSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok4]; { iexact Htok4 }; isplitl [Hp4]; { unfold gcTupleU64BoolTy; iexact Hp4 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitr; { ipureintro; rfl }; iexact Hextra


end BoxStdlibShims
end LLBC.Showcases.GenericsAndContainers
