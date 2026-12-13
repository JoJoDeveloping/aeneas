/-
  Crate-Parametric 4-Cache `PromotedCache4` & `HiSync` Lazy-Global Vault Infrastructure
  (`Aeneas.Stdlib.PromotedCache4`).

  Wave-2D module (`M40`) packaging the crate-parametric promoted-constant and lazy-static
  cache layer over `LLBC.IrisExt.PromotedCacheInv` / `PromotedCacheWP`, consumed by
  Wave-3 `IrisWP/StaticGlobals.lean` (`M46`) and Wave-4 `BoxOpsWP.lean` / `Vec*WP.lean`
  (`M67`, `M69..M71`):

  - **Section 1**: Global initialization extraction (`matchRequiredGlobals`,
      `listSep_extract_requiredGlobals`) and general `N`-entry `PromotedEntryHi`
      (`promotedCacheNInv`, `promotedCacheN_alloc`, `promotedCacheN_alloc_unpacked`).
  - **Section 2**: Crate-parametric 4-entry `PromotedCache4Cfg` for Charon `0.1.340`/`0.1.341`
      `ub_checks = true` stdlib promoted constants (`LAYOUT`, `ZST` / align-dangling check,
      `isize::MAX` bound, `usize::MAX` bound) under `STATIC_INIT_LOCK`, with
      `promotedCache4Inv` (`Persistent`) and `promotedCache4_alloc` (`|={⊤}=>`).
  - **Section 3**: Ready-to-compose `lfn_spec` / `live_fn_spec` wrappers over
      `PromotedCacheWP` (threading `NaPool γt F` via `Extra`) and specialized `PromotedCache4`
      combinators (`LAYOUT` outer/inner, `ZST` outer/inner, `isize::MAX`, `usize::MAX`).
  - **Section 4**: `HiSync` vault integration (`§5.2.5`) via `HiSync.shrHiPlace_split_timeless`:
      `lazyHiSyncPayload`, 0-later fractional extraction `lazyHiSyncPayload_mint_shrHiPlace`,
      allocation `lazyHiSyncPayload_alloc`, and `globalDerefVault` for `cacheCheckDerefProp`.
  - **Section 5**: Ready-to-compose WP access rules over `PromotedCacheWP` for lazy
      initializer calls (`promotedCache_lazyHiSync_outer_lfn_spec`,
      `promotedCache_lazyHiSync_inner_lfn_spec`, `promotedCache_lazyHiSync_atomicLoad_unlocked`,
      `promotedCache_lazyCopy_outer_lfn_spec`).
  - **Section 6**: Structural sanity checks (zero `sorry` / `admit` / `bv_decide`).
-/
import Proofs.Aeneas.HiRel.HiTyRelLaws
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.LLBC.IrisExt.PromotedCacheWP
import Proofs.LLBC.Showcases.StdBoxAllocWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.ITree

/-! ## Section 1: Global Extraction & General `N`-Entry `PromotedEntryHi` -/

section GlobalExtractionAndNEntries

/-- Decidable syntactic equality on relocation-free `(GlobalName × Global)` pairs used to
    extract `PromotedCache` and lazy-static entries from `prog.globals.entries`. -/
def globEntryEq (a b : GlobalName × Global) : Bool :=
  a.1 == b.1 && a.2.bytes == b.2.bytes &&
    a.2.relocations.isEmpty && b.2.relocations.isEmpty && a.2.align == b.2.align

theorem globEntryEq_eq {a b : GlobalName × Global} (h : globEntryEq a b = true) : a = b := by
  rcases a with ⟨an, ab, ar, aa⟩
  rcases b with ⟨bn, bb, br, ba⟩
  simp only [globEntryEq, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

theorem globEntryEq_refl_of_noReloc {a : GlobalName × Global}
    (hrel : a.2.relocations = []) : globEntryEq a a = true := by
  rcases a with ⟨an, ab, ar, aa⟩
  dsimp only at hrel
  subst hrel
  simp [globEntryEq]

/-- Decidable check that every required global entry in `reqs` appears distinctly in `entries`. -/
def matchRequiredGlobals (entries reqs : List (GlobalName × Global)) : Bool :=
  match reqs with
  | [] => true
  | r :: rs =>
      entries.any (globEntryEq · r) &&
        matchRequiredGlobals (entries.filter (!globEntryEq · r)) rs

/-- Remaining global entries after removing `reqs` in `matchRequiredGlobals` order. -/
def remainingGlobals (entries reqs : List (GlobalName × Global)) : List (GlobalName × Global) :=
  match reqs with
  | [] => entries
  | r :: rs => remainingGlobals (entries.filter (!globEntryEq · r)) rs

/-- Extract a single matching global entry `x` from `listSep Φ l`, returning the filtered tail. -/
theorem listSep_extract_glob {GF : BundledGFunctors}
    (Φ : GlobalName × Global → IProp GF) :
    ∀ (l : List (GlobalName × Global)) (x : GlobalName × Global),
      (l.any (globEntryEq · x)) = true →
      listSep Φ l ⊢@{IProp GF} Φ x ∗ listSep Φ (l.filter (!globEntryEq · x))
  | [], _, h => by cases h
  | y :: ys, x, h => by
    dsimp only [listSep, List.filter]
    cases hyx : globEntryEq y x
    · have hys : (ys.any (globEntryEq · x)) = true := by
        simpa [List.any_cons, hyx] using h
      simp only [Bool.not_false]
      iintro ⟨Hy, Hys⟩
      icases listSep_extract_glob Φ ys x hys $$ Hys with ⟨Hx, Hrest⟩
      dsimp only [listSep]
      isplitl [Hx]; · iexact Hx
      isplitl [Hy]; · iexact Hy
      iexact Hrest
    · rw [globEntryEq_eq hyx]
      simp only [Bool.not_true]
      iintro ⟨Hx, Hys⟩
      isplitl [Hx]; · iexact Hx
      clear h hyx
      istop
      induction ys with
      | nil => dsimp only [List.filter, listSep]; exact .rfl
      | cons z zs ih =>
        dsimp only [List.filter, listSep]
        cases globEntryEq z x
        · simp only [Bool.not_false, listSep]
          iintro ⟨Hz, Hzs⟩
          isplitl [Hz]; · iexact Hz
          iapply ih; iexact Hzs
        · simp only [Bool.not_true]
          iintro ⟨_, Hzs⟩
          iapply ih; iexact Hzs

/-- Extract an arbitrary list `reqs` of global initializers from `listSep Φ entries`,
    preserving `listSep Φ (remainingGlobals entries reqs)` for downstream global allocation. -/
theorem listSep_extract_requiredGlobals {GF : BundledGFunctors}
    (Φ : GlobalName × Global → IProp GF) :
    ∀ (entries reqs : List (GlobalName × Global)),
      matchRequiredGlobals entries reqs = true →
      listSep Φ entries ⊢@{IProp GF}
        listSep Φ reqs ∗ listSep Φ (remainingGlobals entries reqs)
  | entries, [], _ => by
    dsimp only [listSep, remainingGlobals]
    iintro H
    isplitr; · itrivial
    iexact H
  | entries, r :: rs, hmatch => by
    simp only [matchRequiredGlobals, Bool.and_eq_true] at hmatch
    rcases hmatch with ⟨hany, hrest⟩
    dsimp only [listSep, remainingGlobals]
    iintro Hentries
    icases listSep_extract_glob Φ entries r hany $$ Hentries with ⟨Hr, Hfilt⟩
    icases listSep_extract_requiredGlobals Φ (entries.filter (!globEntryEq · r)) rs hrest $$ Hfilt with
      ⟨Hrs, Hrem⟩
    isplitl [Hr Hrs]
    · isplitl [Hr]; · iexact Hr
      iexact Hrs
    · iexact Hrem

/-- Equivalence between `listSep` and `[∗list]` on any `List α`. -/
theorem listSep_iff_bigSepL {α : Type} {GF : BundledGFunctors}
    (Φ : α → IProp GF) :
    ∀ (xs : List α), listSep Φ xs ⊣⊢@{IProp GF} ([∗list] x ∈ xs, Φ x)
  | [] => by
    dsimp only [listSep]
    exact (BigSepL.bigSepL_nil (PROP := IProp GF)).symm
  | x :: xs => by
    dsimp only [listSep]
    have ih := listSep_iff_bigSepL Φ xs
    refine .trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).symm
    isplit
    · iintro ⟨Hx, Hxs⟩
      isplitl [Hx]; · iexact Hx
      iapply ih.mp; iexact Hxs
    · iintro ⟨Hx, Hxs⟩
      isplitl [Hx]; · iexact Hx
      iapply ih.mpr; iexact Hxs

/-- Canonical MiniRust `Global` descriptor for a `u8` zero-initialized cache flag or lock. -/
@[reducible] def cacheZeroFlagGlobal : Global :=
  { bytes := [some 0], relocations := [], align := Align.ONE }

/-- Canonical MiniRust `Global` descriptor for an uninitialized cache return buffer of size
    `sz` and alignment `al`. -/
@[reducible] def cacheUninitBufGlobal (sz : Size) (al : Align) : Global :=
  { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }

/-- Crate-parametric descriptor for a single promoted-constant or lazy-static entry
    protected by `STATIC_INIT_LOCK`. Packages the `PromotedCacheEntry GF` fields together
    with its sized return layout `(retSize, retAlign, hlay)` so arbitrary `N`-entry bundles
    can be allocated uniformly from `global_init_res`. -/
structure PromotedEntryHi (T : Type) [Target T] (GF : BundledGFunctors) where
  flagName   : GlobalName
  retBufName : GlobalName
  retTy      : Ty
  retSize    : Size
  retAlign   : Align
  hlay       : retTy.layout? T = some (.Sized retSize retAlign)
  InitRes    : IProp GF
  P          : MrValue → IProp GF
  hP_pers    : ∀ v, Persistent (P v)

namespace PromotedEntryHi

variable {T : Type} [Target T] {GF : BundledGFunctors}

/-- Lower a `PromotedEntryHi` to `LLBC.IrisExt.PromotedCacheEntry GF`. -/
@[reducible] def toCacheEntry (e : PromotedEntryHi T GF) : PromotedCacheEntry GF where
  flagName   := e.flagName
  retBufName := e.retBufName
  retTy      := e.retTy
  InitRes    := e.InitRes
  P          := e.P
  hP_pers    := e.hP_pers

@[simp] theorem toCacheEntry_flagName (e : PromotedEntryHi T GF) :
    e.toCacheEntry.flagName = e.flagName := rfl

@[simp] theorem toCacheEntry_retBufName (e : PromotedEntryHi T GF) :
    e.toCacheEntry.retBufName = e.retBufName := rfl

@[simp] theorem toCacheEntry_retTy (e : PromotedEntryHi T GF) :
    e.toCacheEntry.retTy = e.retTy := rfl

@[simp] theorem toCacheEntry_InitRes (e : PromotedEntryHi T GF) :
    e.toCacheEntry.InitRes = e.InitRes := rfl

@[simp] theorem toCacheEntry_P (e : PromotedEntryHi T GF) :
    e.toCacheEntry.P = e.P := rfl

instance instPersistentP (e : PromotedEntryHi T GF) (v : MrValue) :
    Persistent (PROP := IProp GF) (e.P v) :=
  e.hP_pers v

/-- Required `(flagName, cacheZeroFlagGlobal)` and `(retBufName, cacheUninitBufGlobal ...)`
    entries for allocating `e`. -/
@[reducible] def requiredGlobals (e : PromotedEntryHi T GF) : List (GlobalName × Global) :=
  [(e.flagName, cacheZeroFlagGlobal), (e.retBufName, cacheUninitBufGlobal e.retSize e.retAlign)]

end PromotedEntryHi

/-- Multi-entry concurrent once-init invariant `promotedCacheNInv` over `entries : List (PromotedEntryHi T GF)`. -/
def promotedCacheNInv (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [BasicMemGS T GF] [InvGS_gen hlc GF]
    (N : Namespace) (env : GlobalEnv (BasicMem T))
    (lockName : GlobalName) (entries : List (PromotedEntryHi T GF)) : IProp GF :=
  staticInitLockInv T N env lockName (entries.map (·.toCacheEntry))

instance instPersistentPromotedCacheNInv (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [BasicMemGS T GF] [InvGS_gen hlc GF]
    (N : Namespace) (env : GlobalEnv (BasicMem T))
    (lockName : GlobalName) (entries : List (PromotedEntryHi T GF)) :
    Persistent (PROP := IProp GF) (promotedCacheNInv T N env lockName entries) := by
  unfold promotedCacheNInv; infer_instance

theorem promotedEntryHi_mem_cacheEntries {T : Type} [Target T] {GF : BundledGFunctors}
    {e : PromotedEntryHi T GF} {entries : List (PromotedEntryHi T GF)} (hmem : e ∈ entries) :
    e.toCacheEntry ∈ entries.map (·.toCacheEntry) :=
  List.mem_map_of_mem hmem

/-- Required `global_init_res` entries for a list of `PromotedEntryHi`s under `lockName`. -/
def promotedCacheNRequiredGlobals {T : Type} [Target T] {GF : BundledGFunctors}
    (lockName : GlobalName) (entries : List (PromotedEntryHi T GF)) : List (GlobalName × Global) :=
  (lockName, cacheZeroFlagGlobal) :: entries.flatMap (·.requiredGlobals)

private theorem listSep_append_pc4 {α : Type} {GF : BundledGFunctors} (Φ : α → IProp GF) :
    ∀ xs ys : List α, listSep Φ (xs ++ ys) ⊣⊢@{IProp GF} listSep Φ xs ∗ listSep Φ ys
  | [], ys => by dsimp only [List.nil_append, listSep]; exact BI.emp_sep.symm
  | x :: xs, ys => by
    dsimp only [List.cons_append, listSep]
    have ih := listSep_append_pc4 Φ xs ys
    isplit
    · iintro ⟨Hx, Hrest⟩
      icases ih.mp $$ Hrest with ⟨Hxs, Hys⟩
      isplitl [Hx Hxs]
      · isplitl [Hx]; · iexact Hx
        iexact Hxs
      · iexact Hys
    · iintro ⟨⟨Hx, Hxs⟩, Hys⟩
      isplitl [Hx]; · iexact Hx
      iapply ih.mpr
      isplitl [Hxs]; · iexact Hxs
      iexact Hys

/-- Convert per-entry `(flag_res ∗ buf_res ∗ InitRes)` into `cacheEntryInitBundle`. -/
theorem promotedEntryHi_to_cacheEntryInitBundle {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (e : PromotedEntryHi T GF) :
    listSep (global_init_res (GF := GF) T env) e.requiredGlobals ∗ e.InitRes ⊢@{IProp GF}
      cacheEntryInitBundle T env e.toCacheEntry := by
  unfold PromotedEntryHi.requiredGlobals cacheEntryInitBundle
  change iprop((global_init_res T env (e.flagName, cacheZeroFlagGlobal) ∗
      (global_init_res T env (e.retBufName, cacheUninitBufGlobal e.retSize e.retAlign) ∗ emp)) ∗
      e.InitRes) ⊢@{IProp GF} _
  iintro ⟨⟨Hflag, Hbuf, _⟩, Hinit⟩
  iexists e.retSize, e.retAlign
  isplitr; · ipureintro; exact e.hlay
  isplitl [Hflag]; · iexact Hflag
  isplitl [Hbuf]; · iexact Hbuf
  iexact Hinit

private theorem listSep_flatMap_promotedEntries {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) :
    ∀ (entries : List (PromotedEntryHi T GF)),
      listSep (global_init_res (GF := GF) T env) (entries.flatMap (·.requiredGlobals)) ∗
        ([∗list] e ∈ entries, e.InitRes) ⊢@{IProp GF}
        ([∗list] c ∈ entries.map (·.toCacheEntry), cacheEntryInitBundle T env c)
  | [] => by
    rw [List.flatMap_nil, List.map_nil]
    iintro _
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | e :: es => by
    rw [List.flatMap_cons, List.map_cons]
    iintro ⟨Hglobs, Hinits⟩
    icases (listSep_append_pc4 (global_init_res (GF := GF) T env) e.requiredGlobals
        (es.flatMap (·.requiredGlobals))).mp $$ Hglobs with ⟨He_globs, Hes_globs⟩
    icases (BigSepL.bigSepL_cons (Φ := fun _ (x : PromotedEntryHi T GF) => x.InitRes)).1 $$ Hinits with
      ⟨He_init, Hes_init⟩
    iapply (BigSepL.bigSepL_cons (Φ := fun _ c => cacheEntryInitBundle T env c)).2
    isplitl [He_globs He_init]
    · iapply (promotedEntryHi_to_cacheEntryInitBundle env e)
      isplitl [He_globs]; · iexact He_globs
      iexact He_init
    · iapply (listSep_flatMap_promotedEntries env es)
      isplitl [Hes_globs]; · iexact Hes_globs
      iexact Hes_init

/-- Allocate `promotedCacheNInv T N env lockName entries` from explicit `global_init_res` entries
    and `[∗list] e ∈ entries, e.InitRes` at mask `E`, returning `cacheGlobalAllocRes` for `lockName`
    and every `e ∈ entries`. -/
theorem promotedCacheN_alloc_exact {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    (N : Namespace) (E : CoPset) (env : GlobalEnv (BasicMem T))
    (lockName : GlobalName) (entries : List (PromotedEntryHi T GF)) :
    listSep (global_init_res (GF := GF) T env) (promotedCacheNRequiredGlobals lockName entries) ∗
      ([∗list] e ∈ entries, e.InitRes)
      ⊢ |={E}=>
        promotedCacheNInv T N env lockName entries ∗
        cacheGlobalAllocRes T env lockName ⟨1⟩ Align.ONE ∗
        ([∗list] e ∈ entries, cacheEntryAllocRes T env e.toCacheEntry) := by
  change iprop((global_init_res T env (lockName, cacheZeroFlagGlobal) ∗
      listSep (global_init_res T env) (entries.flatMap (·.requiredGlobals))) ∗
      ([∗list] e ∈ entries, e.InitRes)) ⊢ _
  iintro ⟨⟨Hlock, Hflat⟩, Hinits⟩
  ihave Hbundles := listSep_flatMap_promotedEntries env entries $$ [Hflat Hinits]
  · isplitl [Hflat]; · iexact Hflat
    iexact Hinits
  imod (staticInitLockInv_alloc N E env lockName (entries.map (·.toCacheEntry))) $$
      [Hlock Hbundles] with ⟨#Hinv, HallocL, Hallocs⟩
  · isplitl [Hlock]; · iexact Hlock
    iexact Hbundles
  imodintro
  isplitr; · unfold promotedCacheNInv; iexact Hinv
  isplitl [HallocL]; · iexact HallocL
  rw [← BigSepL.bigSepL_map (f := PromotedEntryHi.toCacheEntry) (l := entries)]
  iexact Hallocs

/-- Allocate `promotedCacheNInv T N env lockName entries` directly from `prog.globals.entries`
    (when `matchRequiredGlobals globals (promotedCacheNRequiredGlobals lockName entries) = true`),
    preserving `listSep (global_init_res T env) (remainingGlobals ...)` at mask `⊤`. -/
theorem promotedCacheN_alloc {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    (N : Namespace) (E : CoPset) (env : GlobalEnv (BasicMem T))
    (globals : List (GlobalName × Global))
    (lockName : GlobalName) (entries : List (PromotedEntryHi T GF))
    (hmatch : matchRequiredGlobals globals (promotedCacheNRequiredGlobals lockName entries) = true) :
    listSep (global_init_res T env) globals ∗
      ([∗list] e ∈ entries, e.InitRes)
      ⊢ |={E}=>
        promotedCacheNInv T N env lockName entries ∗
        cacheGlobalAllocRes T env lockName ⟨1⟩ Align.ONE ∗
        ([∗list] e ∈ entries, cacheEntryAllocRes T env e.toCacheEntry) ∗
        listSep (global_init_res T env)
          (remainingGlobals globals (promotedCacheNRequiredGlobals lockName entries)) := by
  iintro ⟨Hglobs, Hinits⟩
  icases (listSep_extract_requiredGlobals (global_init_res T env) globals
      (promotedCacheNRequiredGlobals lockName entries) hmatch) $$ Hglobs with ⟨Hreq, Hrem⟩
  imod (promotedCacheN_alloc_exact N E env lockName entries) $$ [Hreq Hinits] with ⟨#Hinv, HallocL, Hallocs⟩
  · isplitl [Hreq]; · iexact Hreq
    iexact Hinits
  imodintro
  isplitr; · iexact Hinv
  isplitl [HallocL]; · iexact HallocL
  isplitl [Hallocs]; · iexact Hallocs
  iexact Hrem

/-- Unpacked variant of `promotedCacheN_alloc_exact` for lazy-static entries that already unpacked
    their `retBuf` `global_init_res` via `global_init_res_uninit_place_pts` (retaining `alloc_alive`
    in `InitRes`). -/
theorem promotedCacheN_alloc_unpacked {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    (N : Namespace) (E : CoPset) (env : GlobalEnv (BasicMem T))
    (lockName : GlobalName) (caches : List (PromotedCacheEntry GF)) :
    global_init_res T env (lockName, cacheZeroFlagGlobal) ∗
      ([∗list] e ∈ caches, cacheEntryUnpackedInitBundle T env e)
      ⊢ |={E}=>
        staticInitLockInv T N env lockName caches ∗
        cacheGlobalAllocRes T env lockName ⟨1⟩ Align.ONE ∗
        ([∗list] e ∈ caches, cacheGlobalAllocRes T env e.flagName ⟨1⟩ Align.ONE) :=
  staticInitLockInv_alloc_unpacked N E env lockName caches

end GlobalExtractionAndNEntries

/-! ## Section 2: Crate-Parametric 4-Cache Configuration (`PromotedCache4Cfg`) -/

section PromotedCache4Configuration

/-- Canonical `usize::MAX` on 64-bit targets (`2^64 - 1`). -/
def stdUsizeMax : Int := 18446744073709551615

/-- Configuration for a `SizedTypeProperties::LAYOUT::<Elem>` promoted constant. -/
structure PromotedLayoutEntryCfg where
  flagName   : GlobalName
  retBufName : GlobalName
  elemSize   : Int
  elemAlign  : Int
  deriving DecidableEq, Repr

/-- Configuration for a `box_new_uninit::PromotedConst` `&Global` ZST promoted constant. -/
structure PromotedZstEntryCfg where
  flagName   : GlobalName
  retBufName : GlobalName
  targetName : GlobalName
  pointee    : PointeeInfo := unitPointee
  hlay_pt    : pointee.layout = .Sized Size.ZERO Align.ONE := by rfl
  hinh_pt    : pointee.inhabited = true := by rfl

/-- Configuration for an `isize::MAX` promoted constant. -/
structure PromotedIsizeMaxEntryCfg where
  flagName   : GlobalName
  retBufName : GlobalName
  deriving DecidableEq, Repr

/-- Configuration for a `usize::MAX` promoted constant. -/
structure PromotedUsizeMaxEntryCfg where
  flagName   : GlobalName
  retBufName : GlobalName
  deriving DecidableEq, Repr

/-- Crate-parametric 4-entry promoted-cache configuration for Charon `0.1.340`/`0.1.341`
    `ub_checks = true` stdlib promoted constants (`LAYOUT`, `ZST` / align-dangling check,
    `isize::MAX` bound, `usize::MAX` bound) sharing a singleton `STATIC_INIT_LOCK`. -/
structure PromotedCache4Cfg where
  lockName : GlobalName
  layout   : PromotedLayoutEntryCfg
  zst      : PromotedZstEntryCfg
  isizeMax : PromotedIsizeMaxEntryCfg
  usizeMax : PromotedUsizeMaxEntryCfg

/-- Target layout alignment for `u64` / `i64`: `min ⟨3⟩ (Target.intMaxAlign T)`. -/
def int64TargetAlign (T : Type) [Target T] : Align :=
  min ⟨3⟩ (Target.intMaxAlign T)

theorem stdI64Ty_layout?_target (T : Type) [Target T] :
    stdI64Ty.layout? T = some (.Sized ⟨8⟩ (int64TargetAlign T)) := by
  have hal : Align.fromBytes (Size.fromBytesConst 8).bytes = some ⟨3⟩ := by decide
  unfold stdI64Ty stdI64IntTy Ty.layout? IntType.align? int64TargetAlign
  simp [hal]; rfl

theorem u64Ty_layout?_target (T : Type) [Target T] :
    u64Ty.layout? T = some (.Sized ⟨8⟩ (int64TargetAlign T)) := by
  have hal : Align.fromBytes (Size.fromBytesConst 8).bytes = some ⟨3⟩ := by decide
  unfold u64Ty u64IntTy Ty.layout? IntType.align? int64TargetAlign
  simp [hal]; rfl

theorem zstRefTy_layout?_target (T : Type) [Target T] (pointee : PointeeInfo)
    (hlay_pt : pointee.layout = .Sized Size.ZERO Align.ONE) :
    (Ty.Ptr (.Ref .Immutable pointee)).layout? T =
      some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
  have hmk : (PtrType.Ref .Immutable pointee).metaKind = .None := by
    simp [PtrType.metaKind, hlay_pt, LayoutStrategy.metaKind]
  unfold Ty.layout?
  simp [hmk]

theorem unitTy_layout?_pc4 (T : Type) [Target T] :
    unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := rfl

namespace PromotedCache4Cfg

section Entries

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF]

/-- Promoted `PromotedEntryHi` for `SizedTypeProperties::LAYOUT::<Elem>`. -/
@[reducible] def layoutEntryHi (cfg : PromotedCache4Cfg) : PromotedEntryHi T GF where
  flagName   := cfg.layout.flagName
  retBufName := cfg.layout.retBufName
  retTy      := stdLayoutTy
  retSize    := ⟨16⟩
  retAlign   := ⟨3⟩
  hlay       := stdLayoutTy_layout? T
  InitRes    := iprop(emp)
  P          := fun rv => iprop(⌜rv = stdLayoutVal cfg.layout.elemSize cfg.layout.elemAlign⌝)
  hP_pers    := fun _ => inferInstance

/-- Promoted `PromotedEntryHi` for `box_new_uninit::PromotedConst` (`&Global` ZST). -/
@[reducible] def zstEntryHi (cfg : PromotedCache4Cfg) (env : GlobalEnv (BasicMem T)) : PromotedEntryHi T GF where
  flagName   := cfg.zst.flagName
  retBufName := cfg.zst.retBufName
  retTy      := .Ptr (.Ref .Immutable cfg.zst.pointee)
  retSize    := Target.ptrSize T
  retAlign   := Target.ptrAlign T
  hlay       := zstRefTy_layout?_target T cfg.zst.pointee cfg.zst.hlay_pt
  InitRes    := promotedZstConstInitRes env cfg.zst.targetName
  P          := promotedZstConstPred env cfg.zst.targetName
  hP_pers    := fun _ => inferInstance

/-- Promoted `PromotedEntryHi` for `isize::MAX` (`9223372036854775807 : isize`). -/
@[reducible] def isizeMaxEntryHi (cfg : PromotedCache4Cfg) : PromotedEntryHi T GF where
  flagName   := cfg.isizeMax.flagName
  retBufName := cfg.isizeMax.retBufName
  retTy      := stdI64Ty
  retSize    := ⟨8⟩
  retAlign   := int64TargetAlign T
  hlay       := stdI64Ty_layout?_target T
  InitRes    := iprop(emp)
  P          := fun rv => iprop(⌜rv = .Int stdIsizeMax⌝)
  hP_pers    := fun _ => inferInstance

/-- Promoted `PromotedEntryHi` for `usize::MAX` (`18446744073709551615 : usize`). -/
@[reducible] def usizeMaxEntryHi (cfg : PromotedCache4Cfg) : PromotedEntryHi T GF where
  flagName   := cfg.usizeMax.flagName
  retBufName := cfg.usizeMax.retBufName
  retTy      := u64Ty
  retSize    := ⟨8⟩
  retAlign   := int64TargetAlign T
  hlay       := u64Ty_layout?_target T
  InitRes    := iprop(emp)
  P          := fun rv => iprop(⌜rv = .Int stdUsizeMax⌝)
  hP_pers    := fun _ => inferInstance

/-- The 4 `PromotedEntryHi` entries `[LAYOUT, ZST, isize::MAX, usize::MAX]`. -/
@[reducible] def toEntries (cfg : PromotedCache4Cfg) (env : GlobalEnv (BasicMem T)) :
    List (PromotedEntryHi T GF) :=
  [cfg.layoutEntryHi, cfg.zstEntryHi env, cfg.isizeMaxEntryHi, cfg.usizeMaxEntryHi]

/-- The 4 `PromotedCacheEntry GF` entries `[LAYOUT, ZST, isize::MAX, usize::MAX]`. -/
@[reducible] def toCacheEntries (cfg : PromotedCache4Cfg) (env : GlobalEnv (BasicMem T)) :
    List (PromotedCacheEntry GF) :=
  (cfg.toEntries env).map (·.toCacheEntry)

theorem layoutEntryHi_mem (cfg : PromotedCache4Cfg) (env : GlobalEnv (BasicMem T)) :
    (cfg.layoutEntryHi (T := T) (GF := GF)).toCacheEntry ∈ cfg.toCacheEntries env :=
  List.mem_cons_self ..

theorem zstEntryHi_mem (cfg : PromotedCache4Cfg) (env : GlobalEnv (BasicMem T)) :
    (cfg.zstEntryHi (T := T) (GF := GF) env).toCacheEntry ∈ cfg.toCacheEntries env :=
  List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem isizeMaxEntryHi_mem (cfg : PromotedCache4Cfg) (env : GlobalEnv (BasicMem T)) :
    (cfg.isizeMaxEntryHi (T := T) (GF := GF)).toCacheEntry ∈ cfg.toCacheEntries env :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem usizeMaxEntryHi_mem (cfg : PromotedCache4Cfg) (env : GlobalEnv (BasicMem T)) :
    (cfg.usizeMaxEntryHi (T := T) (GF := GF)).toCacheEntry ∈ cfg.toCacheEntries env :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))

end Entries

/-- All 10 global initialization records required to allocate `cfg` (`STATIC_INIT_LOCK`,
    4 flags, 4 return buffers, and `cfg.zst.targetName`). -/
def requiredGlobals (T : Type) [Target T] (cfg : PromotedCache4Cfg) :
    List (GlobalName × Global) :=
  [ (cfg.lockName, cacheZeroFlagGlobal)
  , (cfg.layout.flagName, cacheZeroFlagGlobal)
  , (cfg.layout.retBufName, cacheUninitBufGlobal ⟨16⟩ ⟨3⟩)
  , (cfg.zst.flagName, cacheZeroFlagGlobal)
  , (cfg.zst.retBufName, cacheUninitBufGlobal (Target.ptrSize T) (Target.ptrAlign T))
  , (cfg.zst.targetName, cacheUninitBufGlobal Size.ZERO Align.ONE)
  , (cfg.isizeMax.flagName, cacheZeroFlagGlobal)
  , (cfg.isizeMax.retBufName, cacheUninitBufGlobal ⟨8⟩ (int64TargetAlign T))
  , (cfg.usizeMax.flagName, cacheZeroFlagGlobal)
  , (cfg.usizeMax.retBufName, cacheUninitBufGlobal ⟨8⟩ (int64TargetAlign T)) ]

end PromotedCache4Cfg

/-- Persistent `staticInitLockInv` for the 4 stdlib promoted constants in `cfg`. -/
def promotedCache4Inv (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [BasicMemGS T GF] [InvGS_gen hlc GF]
    (N : Namespace) (env : GlobalEnv (BasicMem T)) (cfg : PromotedCache4Cfg) : IProp GF :=
  staticInitLockInv T N env cfg.lockName (cfg.toCacheEntries env)

instance instPersistentPromotedCache4Inv (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [BasicMemGS T GF] [InvGS_gen hlc GF]
    (N : Namespace) (env : GlobalEnv (BasicMem T)) (cfg : PromotedCache4Cfg) :
    Persistent (PROP := IProp GF) (promotedCache4Inv T N env cfg) := by
  unfold promotedCache4Inv; infer_instance

private theorem zstTarget_global_init_to_initRes {T : Type} [Target T] {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (zstTargetName : GlobalName) :
    global_init_res T env (zstTargetName, cacheUninitBufGlobal Size.ZERO Align.ONE) ⊢@{IProp GF}
      promotedZstConstInitRes env zstTargetName := by
  unfold cacheUninitBufGlobal
  iintro Hinit
  icases (global_init_res_uninit_place_pts T env zstTargetName unitTy Size.ZERO Align.ONE
      (unitTy_layout?_pc4 T)) $$ Hinit with
    ⟨%zstPtr, %zstId, %⟨hgetZ, hprovZ, hposZ, _, _, hinbZ⟩, #_, _, HptsZ⟩
  have hnzZ : zstPtr.addr ≠ 0 := Int.ne_of_gt hposZ
  have hptsZ_live : place_pts_uninit T env (cachePlace zstPtr) (.own 1) unitTy ⊢@{IProp GF}
      live_place_pts_uninit T env (cachePlace zstPtr) (.own 1) unitTy :=
    (live_place_pts_uninit_zst env (cachePlace zstPtr) (.own 1) unitTy Size.ZERO Align.ONE
      (unitTy_layout?_pc4 T) rfl).mpr
  have hinbPlaceZ : ⊢@{IProp GF} live_place_inbounds T (cachePlace zstPtr) Size.ZERO := by
    unfold live_place_inbounds; dsimp only [Size.ZERO, Size.bytesNat]; simp only [↓reduceIte]; itrivial
  ihave #HinbZ := hinbPlaceZ
  unfold promotedZstConstInitRes
  iexists zstId, zstPtr
  isplitr; · ipureintro; exact ⟨hgetZ, hprovZ, hinbZ, hnzZ⟩
  isplitl [HptsZ]
  · iapply hptsZ_live; iexact HptsZ
  · iexact HinbZ

/-- Allocate `promotedCache4Inv T N env cfg` together with an arbitrary list of extra
    `PromotedEntryHi` entries (such as user lazy statics) under the same `STATIC_INIT_LOCK`,
    from the 10 stdlib `global_init_res` entries + extra entry resources. -/
theorem promotedCache4_extend_alloc_exact {T : Type} [Target T] {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (N : Namespace) (E : CoPset) (env : GlobalEnv (BasicMem T))
    (cfg : PromotedCache4Cfg) (extraEntries : List (PromotedEntryHi T GF)) :
    listSep (global_init_res T env) (cfg.requiredGlobals T) ∗
      listSep (global_init_res T env) (extraEntries.flatMap (·.requiredGlobals)) ∗
      ([∗list] e ∈ extraEntries, e.InitRes)
      ⊢ |={E}=>
        promotedCacheNInv T N env cfg.lockName (cfg.toEntries env ++ extraEntries) ∗
        cacheGlobalAllocRes T env cfg.lockName ⟨1⟩ Align.ONE := by
  dsimp only [PromotedCache4Cfg.requiredGlobals, listSep]
  iintro ⟨⟨Hlock, HlayF, HlayB, HzstF, HzstB, HzstT, HimiF, HimiB, HumiF, HumiB, _⟩, HextraGlobs, HextraInits⟩
  ihave HzstInit := zstTarget_global_init_to_initRes env cfg.zst.targetName $$ HzstT
  have hentries :
      listSep (global_init_res T env)
        (promotedCacheNRequiredGlobals cfg.lockName (cfg.toEntries env ++ extraEntries)) ∗
        ([∗list] e ∈ (cfg.toEntries env ++ extraEntries), e.InitRes) ⊢@{IProp GF}
        |={E}=>
          promotedCacheNInv T N env cfg.lockName (cfg.toEntries env ++ extraEntries) ∗
          cacheGlobalAllocRes T env cfg.lockName ⟨1⟩ Align.ONE ∗
          ([∗list] e ∈ (cfg.toEntries env ++ extraEntries), cacheEntryAllocRes T env e.toCacheEntry) :=
    promotedCacheN_alloc_exact N E env cfg.lockName (cfg.toEntries env ++ extraEntries)
  imod hentries $$ [Hlock HlayF HlayB HzstF HzstB HzstInit HimiF HimiB HumiF HumiB HextraGlobs HextraInits]
    with ⟨#Hinv, HallocL, _⟩
  · have hflat :
        listSep (global_init_res (GF := GF) T env)
          (promotedCacheNRequiredGlobals cfg.lockName (cfg.toEntries env ++ extraEntries)) ⊣⊢@{IProp GF}
          (global_init_res (GF := GF) T env (cfg.lockName, cacheZeroFlagGlobal) ∗
           global_init_res (GF := GF) T env (cfg.layout.flagName, cacheZeroFlagGlobal) ∗
           global_init_res (GF := GF) T env (cfg.layout.retBufName, cacheUninitBufGlobal ⟨16⟩ ⟨3⟩) ∗
           global_init_res (GF := GF) T env (cfg.zst.flagName, cacheZeroFlagGlobal) ∗
           global_init_res (GF := GF) T env (cfg.zst.retBufName, cacheUninitBufGlobal (Target.ptrSize T) (Target.ptrAlign T)) ∗
           global_init_res (GF := GF) T env (cfg.isizeMax.flagName, cacheZeroFlagGlobal) ∗
           global_init_res (GF := GF) T env (cfg.isizeMax.retBufName, cacheUninitBufGlobal ⟨8⟩ (int64TargetAlign T)) ∗
           global_init_res (GF := GF) T env (cfg.usizeMax.flagName, cacheZeroFlagGlobal) ∗
           global_init_res (GF := GF) T env (cfg.usizeMax.retBufName, cacheUninitBufGlobal ⟨8⟩ (int64TargetAlign T)) ∗
           listSep (global_init_res (GF := GF) T env) (extraEntries.flatMap (·.requiredGlobals))) := by
      unfold promotedCacheNRequiredGlobals
      simp only [PromotedCache4Cfg.toEntries, PromotedCache4Cfg.layoutEntryHi,
        PromotedCache4Cfg.zstEntryHi, PromotedCache4Cfg.isizeMaxEntryHi,
        PromotedCache4Cfg.usizeMaxEntryHi, PromotedEntryHi.requiredGlobals,
        List.cons_append, List.nil_append, List.flatMap_cons]
      dsimp only [listSep]
      exact .rfl
    isplitl [Hlock HlayF HlayB HzstF HzstB HimiF HimiB HumiF HumiB HextraGlobs]
    · iapply hflat.mpr
      isplitl [Hlock]; · iexact Hlock
      isplitl [HlayF]; · iexact HlayF
      isplitl [HlayB]; · iexact HlayB
      isplitl [HzstF]; · iexact HzstF
      isplitl [HzstB]; · iexact HzstB
      isplitl [HimiF]; · iexact HimiF
      isplitl [HimiB]; · iexact HimiB
      isplitl [HumiF]; · iexact HumiF
      isplitl [HumiB]; · iexact HumiB
      iexact HextraGlobs
    · iapply (BigSepL.bigSepL_append (Φ := fun _ (e : PromotedEntryHi T GF) => e.InitRes)).2
      isplitl [HzstInit]
      · dsimp only [PromotedCache4Cfg.toEntries, PromotedCache4Cfg.layoutEntryHi,
          PromotedCache4Cfg.zstEntryHi, PromotedCache4Cfg.isizeMaxEntryHi,
          PromotedCache4Cfg.usizeMaxEntryHi]
        iapply (BigSepL.bigSepL_cons (Φ := fun _ (e : PromotedEntryHi T GF) => e.InitRes)).2
        isplitr; · itrivial
        iapply (BigSepL.bigSepL_cons (Φ := fun _ (e : PromotedEntryHi T GF) => e.InitRes)).2
        isplitl [HzstInit]; · iexact HzstInit
        iapply (BigSepL.bigSepL_cons (Φ := fun _ (e : PromotedEntryHi T GF) => e.InitRes)).2
        isplitr; · itrivial
        iapply (BigSepL.bigSepL_singleton (Φ := fun _ (e : PromotedEntryHi T GF) => e.InitRes)).2
        itrivial
      · iexact HextraInits
  imodintro
  isplitr; · iexact Hinv
  iexact HallocL

/-- Allocate `promotedCache4Inv T N env cfg` from explicit `cfg.requiredGlobals T` at mask `E`. -/
theorem promotedCache4_alloc_exact {T : Type} [Target T] {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (N : Namespace) (E : CoPset) (env : GlobalEnv (BasicMem T))
    (cfg : PromotedCache4Cfg) :
    listSep (global_init_res (GF := GF) T env) (cfg.requiredGlobals T)
      ⊢ |={E}=>
        promotedCache4Inv T N env cfg ∗
        cacheGlobalAllocRes T env cfg.lockName ⟨1⟩ Align.ONE := by
  iintro Hreq
  have h := promotedCache4_extend_alloc_exact (GF := GF) N E env cfg []
  imod h $$ [Hreq] with ⟨#Hinv, Halloc⟩
  · isplitl [Hreq]; · iexact Hreq
    isplitr
    · rw [List.flatMap_nil]; dsimp only [listSep]; itrivial
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  imodintro
  have hinv_eq :
      promotedCacheNInv T N env cfg.lockName (cfg.toEntries env ++ []) ⊢@{IProp GF}
        promotedCache4Inv T N env cfg := by
    unfold promotedCacheNInv promotedCache4Inv PromotedCache4Cfg.toCacheEntries
    rw [List.append_nil]
  isplitr; · iapply hinv_eq; iexact Hinv
  iexact Halloc

/-- Primary crate-parametric startup allocation theorem: extracts all 10 `PromotedCache4Cfg`
    globals from `globals` (typically `prog.globals.entries`) when `matchRequiredGlobals`
    succeeds, allocates `promotedCache4Inv T N env cfg` in `|={⊤}=>`, and returns the
    remaining `global_init_res` entries for downstream literal/lazy globals! -/
theorem promotedCache4_alloc {T : Type} [Target T] {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (N : Namespace) (env : GlobalEnv (BasicMem T))
    (globals : List (GlobalName × Global)) (cfg : PromotedCache4Cfg)
    (hmatch : matchRequiredGlobals globals (cfg.requiredGlobals T) = true) :
    listSep (global_init_res (GF := GF) T env) globals
      ⊢ |={⊤}=>
        promotedCache4Inv T N env cfg ∗
        listSep (global_init_res (GF := GF) T env) (remainingGlobals globals (cfg.requiredGlobals T)) := by
  iintro Hglobs
  icases (listSep_extract_requiredGlobals (global_init_res T env) globals (cfg.requiredGlobals T) hmatch)
      $$ Hglobs with ⟨Hreq, Hrem⟩
  imod (promotedCache4_alloc_exact N ⊤ env cfg) $$ Hreq with ⟨#Hinv, _⟩
  imodintro
  isplitr; · unfold promotedCache4Inv PromotedCache4Cfg.toCacheEntries; iexact Hinv
  iexact Hrem

/-- Forgetting-remaining specialization of `promotedCache4_alloc` (for crates with no extra globals). -/
theorem promotedCache4_alloc_only {T : Type} [Target T] {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (N : Namespace) (env : GlobalEnv (BasicMem T))
    (globals : List (GlobalName × Global)) (cfg : PromotedCache4Cfg)
    (hmatch : matchRequiredGlobals globals (cfg.requiredGlobals T) = true) :
    listSep (global_init_res (GF := GF) T env) globals ⊢ |={⊤}=> promotedCache4Inv T N env cfg := by
  iintro Hglobs
  imod (promotedCache4_alloc N env globals cfg hmatch) $$ Hglobs with ⟨#Hinv, _⟩
  imodintro; iexact Hinv

end PromotedCache4Configuration

/-! ## Section 3: Ready-to-Compose `lfn_spec` / `live_fn_spec` Wrappers over `PromotedCacheWP` -/

section PromotedCacheLfnSpecs

/-- Lift any `live_fn_spec` directly into `lfn_spec` by framing `NaPool γt F` across the call. -/
theorem lfn_spec_of_live_fn_spec {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (spec : LFnSpec GF) (γt_fixed : LLBCThreadId)
    (hpre : ∀ γt args, spec.Pre γt args ⊢@{IProp GF} spec.Pre γt_fixed args)
    (hpost : ∀ γt rv, spec.Post γt_fixed rv ⊢@{IProp GF} spec.Post γt rv) :
    live_fn_spec pc.env TermPost func (spec.Pre γt_fixed) (spec.Post γt_fixed) ⊢@{IProp GF}
      lfn_spec pc TermPost func spec := by
  unfold live_fn_spec lfn_spec lfn_wp live_fn_wp
  iintro #Hspec
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  ihave Hpre' := hpre γt args $$ Hpre
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre' Hret Hargs Hdst [Hpool Hcont]
  · ipureintro; exact hp
  · iintro %rv %cth %hjmp Hpost Hpts
    ihave Hpost' := hpost γt rv $$ Hpost
    iapply Hcont $$ %rv %cth [] [Hpost' Hpool] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost']; · iexact Hpost'
      iexact Hpool

/-- Lift any `live_fn_spec` parameterized by an arbitrary `Extra : IProp GF` into `lfn_spec`
    by instantiating `Extra := NaPool γt F`. -/
theorem lfn_spec_of_live_fn_spec_extra {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF → IProp GF)
    (Post : MrValue → IProp GF → IProp GF)
    (spec : LFnSpec GF)
    (hpre : ∀ γt F args, iprop(spec.Pre γt args ∗ NaPool γt F) ⊢@{IProp GF} Pre args (NaPool γt F))
    (hpost : ∀ γt F rv, Post rv (NaPool γt F) ⊢@{IProp GF} iprop(spec.Post γt rv ∗ NaPool γt F)) :
    iprop(∀ Extra : IProp GF,
      live_fn_spec pc.env TermPost func (fun args => Pre args Extra) (fun rv => Post rv Extra))
      ⊢@{IProp GF} lfn_spec pc TermPost func spec := by
  iintro #Hgen
  unfold lfn_spec lfn_wp live_fn_wp
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  ihave #Hspec := Hgen $$ %(NaPool γt F)
  iunfold live_fn_spec at Hspec
  iunfold live_fn_wp at Hspec
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre Hret Hargs Hdst Hcont
  ihave Hpre' := hpre γt F args $$ Hpre
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre' Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · iintro %rv %cth %hjmp Hpost Hpts
    ihave Hpost' := hpost γt F rv $$ Hpost
    iapply Hcont $$ %rv %cth [] Hpost' Hpts
    ipureintro; exact hjmp

private theorem lfn_wp_box_to_live_fn_spec {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LFnSpec GF) (γt : LLBCThreadId) (F : CoPset) :
    iprop(□ lfn_wp pc TermPost func spec) ⊢@{IProp GF}
      live_fn_spec pc.env TermPost func
        (fun args => iprop(spec.Pre γt args ∗ NaPool γt F))
        (fun ret_val => iprop(spec.Post γt ret_val ∗ NaPool γt F)) :=
  lfn_spec_to_live_fn_spec pc TermPost func spec γt F

/-- Lift `live_fn_spec_promotedCacheOuter_noDeps_extra` directly to `lfn_spec`
    (threading `NaPool γt F` cleanly into `innerFn` on the slow path). -/
theorem lfn_spec_promotedCacheOuter_noDeps {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (innerFnName : FnName) (innerFn : Function)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName])
    (hmem : entry ∈ caches)
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : entry.retTy.Wf T pc.env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog)
    (hunit_wf : unitTy.Wf T pc.env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : pc.env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (pc.env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn pc.env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy)
    (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (hInnerArgs : innerFn.args = []) :
    staticInitLockInv T N pc.env lockName caches ∗
      cacheCheckDerefProp T pc.env TermPost entry.retTy entry.P ∗
      lfn_spec pc TermPost innerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env entry 0)
          Post := fun _ ret_val => iprop(entry.P ret_val ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env entry fPub) } ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun _ ret_val => entry.P ret_val } := by
  iintro ⟨#Hinv, #Hderef, #Hinner⟩
  unfold lfn_spec lfn_wp live_fn_wp
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  ihave #Houter_live := live_fn_spec_promotedCacheOuter_noDeps_extra hwide pc.env TermPost N func lockName
    caches entry innerFnName innerFn retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf hmem hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs
    (NaPool γt F) $$ []
  · isplitr; · iexact Hinv
    isplitr; · iexact Hderef
    unfold live_fn_spec live_fn_wp
    imodintro
    iintro %t %cs %cfr %nb' %ub' %crp %st' %up' %cfr2 %rp %aps %args %crty %hp ⟨%ha, Htok, Hpool⟩ Hret Hargs Hdst Hcont
    iapply Hinner $$ %γt %F %t %cs %cfr %nb' %ub' %crp %st' %up' %cfr2 %rp %aps %args %crty
      [] [Htok Hpool] Hret Hargs Hdst [Hcont]
    · ipureintro; exact hp
    · isplitl [Htok]
      · isplitr; · ipureintro; exact ha
        iexact Htok
      · iexact Hpool
    · iintro %rv %cth %hj ⟨⟨HP, Hpub⟩, Hpool'⟩ Hpts
      iapply Hcont $$ %rv %cth [] [HP Hpub Hpool'] Hpts
      · ipureintro; exact hj
      · isplitl [HP]; · iexact HP
        isplitl [Hpub]; · iexact Hpub
        iexact Hpool'
  iunfold live_fn_spec at Houter_live
  iunfold live_fn_wp at Houter_live
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨%ha, Hpool⟩ Hret Hargs Hdst Hcont
  iapply Houter_live $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpool] Hret Hargs Hdst Hcont
  · ipureintro; exact hp
  · isplitr; · ipureintro; exact ha
    iexact Hpool

/-- `noSafePtrs` convenience specialization of `lfn_spec_promotedCacheOuter_noDeps`. -/
theorem lfn_spec_promotedCacheOuter_noDeps_noSafePtrs {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (innerFnName : FnName) (innerFn : Function)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName])
    (hmem : entry ∈ caches)
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : entry.retTy.Wf T pc.env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog)
    (hunit_wf : unitTy.Wf T pc.env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) (hNoSafe : entry.retTy.hasNoSafePtrs = true)
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : pc.env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (pc.env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn pc.env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy)
    (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (hInnerArgs : innerFn.args = []) :
    staticInitLockInv T N pc.env lockName caches ∗
      lfn_spec pc TermPost innerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env entry 0)
          Post := fun _ ret_val => iprop(entry.P ret_val ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env entry fPub) } ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun _ ret_val => entry.P ret_val } := by
  iintro ⟨#Hinv, #Hinner⟩
  iapply (lfn_spec_promotedCacheOuter_noDeps hwide pc TermPost N func lockName caches entry
    innerFnName innerFn retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf hmem hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs)
  isplitr; · iexact Hinv
  isplitr; · iapply cacheCheckDerefProp_of_noSafePtrs _ _ _ _ hNoSafe
  iexact Hinner

/-- Lift `live_fn_spec_promotedCacheInner_fresh` into `lfn_spec` for a body parameterized
    by `Extra := NaPool γt F` (allowing `H.hi_share` or safe/unsafe calls inside the initializer). -/
theorem lfn_spec_promotedCacheInner_fresh {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName)
    (hwf : PromotedCacheInnerWf func entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hmem : entry ∈ caches) (hret_wf : entry.retTy.Wf T pc.env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog) (hunit_wf : unitTy.Wf T pc.env.prog)
    (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    staticInitLockInv T N pc.env lockName caches ∗
      cacheCheckDerefProp T pc.env TermPost entry.retTy entry.P ∗
      (∀ (γt : LLBCThreadId) (F : CoPset),
        livePromotedCacheInnerBody T pc.env TermPost N func lockName caches entry retLocal innerStartBb storeRetBb (NaPool γt F)) ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env entry 0)
          Post := fun _ ret_val => iprop(entry.P ret_val ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env entry fPub) } := by
  iintro ⟨#Hinv, #Hderef, #Hbodies⟩
  unfold lfn_spec lfn_wp live_fn_wp
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  ihave #Hbody := Hbodies $$ %γt %F
  ihave #Hlive := live_fn_spec_promotedCacheInner_fresh hwide pc.env TermPost N func lockName caches entry
    retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
    hwf hmem hret_wf hu8_wf hunit_wf hLocalsValid hmax1 (NaPool γt F) $$ []
  · isplitr; · iexact Hinv
    isplitr; · iexact Hderef
    iexact Hbody
  iunfold live_fn_spec at Hlive
  iunfold live_fn_wp at Hlive
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%ha, Htok⟩, Hpool⟩ Hret Hargs Hdst Hcont
  iapply Hlive $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Htok Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr; · ipureintro; exact ha
    isplitl [Htok]; · iexact Htok
    iexact Hpool
  · iintro %rv %cth %hj ⟨HP, Hpub, Hpool'⟩ Hpts
    iapply Hcont $$ %rv %cth [] [HP Hpub Hpool'] Hpts
    · ipureintro; exact hj
    · isplitl [HP Hpub]
      · isplitl [HP]; · iexact HP
        iexact Hpub
      · iexact Hpool'

/-! ### `PromotedCache4` Stdlib Combinators (`LAYOUT`, `ZST`, `isize::MAX`, `usize::MAX`) -/

/-- `PromotedCache4` outer `SizedTypeProperties::LAYOUT::<Elem>` `live_fn_spec`. -/
theorem promotedCache4_layout_outer_live_fn_spec {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (cfg : PromotedCache4Cfg)
    (func innerFn : Function) (innerFnName : FnName)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func cfg.lockName cfg.layout.flagName cfg.layout.retBufName stdLayoutTy
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [cfg.layout.flagName])
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr cfg.layout.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : stdLayoutTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some stdLayoutTy)
    (hAbi : checkAbiCompatibility stdLayoutTy stdLayoutTy = .ret true) (hInnerArgs : innerFn.args = []) :
    promotedCache4Inv T N env cfg ∗
      live_fn_spec env TermPost innerFn
        (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env (cfg.layoutEntryHi (T := T)).toCacheEntry 0))
        (fun ret_val => iprop(⌜ret_val = stdLayoutVal cfg.layout.elemSize cfg.layout.elemAlign⌝ ∗
          ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env (cfg.layoutEntryHi (T := T)).toCacheEntry fPub)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = []⌝))
        (fun ret_val => iprop(⌜ret_val = stdLayoutVal cfg.layout.elemSize cfg.layout.elemAlign⌝)) :=
  live_fn_spec_sizedTypePropertiesLayout_outer hwide env TermPost N func cfg.lockName
    (cfg.toCacheEntries env) (cfg.layoutEntryHi (T := T)).toCacheEntry innerFnName innerFn
    retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf (cfg.layoutEntryHi_mem env) hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    stdLayoutTy_hasNoSafePtrs innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid
    hInnerConv hInnerRet hAbi hInnerArgs

/-- `PromotedCache4` outer `SizedTypeProperties::LAYOUT::<Elem>` `lfn_spec`. -/
theorem promotedCache4_layout_outer_lfn_spec {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (cfg : PromotedCache4Cfg)
    (func innerFn : Function) (innerFnName : FnName)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func cfg.lockName cfg.layout.flagName cfg.layout.retBufName stdLayoutTy
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [cfg.layout.flagName])
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr cfg.layout.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : stdLayoutTy.Wf T pc.env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog)
    (hunit_wf : unitTy.Wf T pc.env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : pc.env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (pc.env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn pc.env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some stdLayoutTy)
    (hAbi : checkAbiCompatibility stdLayoutTy stdLayoutTy = .ret true) (hInnerArgs : innerFn.args = []) :
    promotedCache4Inv T N pc.env cfg ∗
      lfn_spec pc TermPost innerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env (cfg.layoutEntryHi (T := T)).toCacheEntry 0)
          Post := fun _ ret_val => iprop(⌜ret_val = stdLayoutVal cfg.layout.elemSize cfg.layout.elemAlign⌝ ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env (cfg.layoutEntryHi (T := T)).toCacheEntry fPub) } ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun _ ret_val => iprop(⌜ret_val = stdLayoutVal cfg.layout.elemSize cfg.layout.elemAlign⌝) } :=
  lfn_spec_promotedCacheOuter_noDeps_noSafePtrs hwide pc TermPost N func cfg.lockName
    (cfg.toCacheEntries pc.env) (cfg.layoutEntryHi (T := T)).toCacheEntry innerFnName innerFn
    retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf (cfg.layoutEntryHi_mem pc.env) hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    stdLayoutTy_hasNoSafePtrs innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid
    hInnerConv hInnerRet hAbi hInnerArgs

/-- `PromotedCache4` inner `SizedTypeProperties::LAYOUT::<Elem>` `live_fn_spec`. -/
theorem promotedCache4_layout_inner_live_fn_spec {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (cfg : PromotedCache4Cfg)
    (func fromSizeAlignFn : Function) (fromSizeAlignFnName : FnName)
    (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb afterCallBb postCallBb : BbName)
    (uwBb : Option BbName)
    (hwf : PromotedCacheInnerWf func cfg.layout.flagName cfg.layout.retBufName stdLayoutTy
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hret_wf : stdLayoutTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog)
    (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hbb_inner : func.blocks.get innerStartBb = some ⟨[], .Call (.Constant (.FnPointer fromSizeAlignFnName) (.Ptr .FnPtr)) func.calling_convention
      [.ByValue (.Constant (.Int cfg.layout.elemSize) (.Int (IntType.usizeTy T))),
       .ByValue (.Constant (.Int cfg.layout.elemAlign) (.Int (IntType.usizeTy T)))] (.Local retLocal) (some afterCallBb) uwBb, .Regular⟩)
    (hbb_after : func.blocks.get afterCallBb = some ⟨[.Validate (.Local retLocal) false], .Goto postCallBb, .Regular⟩)
    (hbb_post : func.blocks.get postCallBb = some ⟨[], .Goto storeRetBb, .Regular⟩)
    (hsz_rep : (IntType.usizeTy T).canRepresent cfg.layout.elemSize = true)
    (hal_rep : (IntType.usizeTy T).canRepresent cfg.layout.elemAlign = true)
    (hwf_usize : (Ty.Int (IntType.usizeTy T)).Wf T env.prog)
    (fsaPtr : ThinPointer (BasicProvenance Unit)) (hFsaPtr : env.fn_ptrs.get fromSizeAlignFnName = some fsaPtr)
    (hFsaFrom : (env.fnFromPtr (.Ptr (fsaPtr.widen none))).run = .ret (.ok fromSizeAlignFn))
    (hFsaWf : Function.Wf T fromSizeAlignFn env.prog) (hFsaLocalsValid : fromSizeAlignFn.localsValidSize T = true)
    (hFsaConv : func.calling_convention = fromSizeAlignFn.calling_convention)
    (hFsaRet : fromSizeAlignFn.locals.get fromSizeAlignFn.ret = some stdLayoutTy)
    (hAbi : checkAbiCompatibility stdLayoutTy stdLayoutTy = .ret true)
    (a0 a1 : LocalName) (hFsaArgs : fromSizeAlignFn.args = [a0, a1])
    (hFsaA0 : fromSizeAlignFn.locals.get a0 = some (.Int (IntType.usizeTy T)))
    (hFsaA1 : fromSizeAlignFn.locals.get a1 = some (.Int (IntType.usizeTy T))) :
    promotedCache4Inv T N env cfg ∗
      live_fn_spec env TermPost fromSizeAlignFn
        (fun args => iprop(⌜args = [(.Int cfg.layout.elemSize, .Int (IntType.usizeTy T)),
          (.Int cfg.layout.elemAlign, .Int (IntType.usizeTy T))]⌝))
        (fun rv => iprop(⌜rv = stdLayoutVal cfg.layout.elemSize cfg.layout.elemAlign⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env (cfg.layoutEntryHi (T := T)).toCacheEntry 0))
        (fun ret_val => iprop(⌜ret_val = stdLayoutVal cfg.layout.elemSize cfg.layout.elemAlign⌝ ∗
          ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env (cfg.layoutEntryHi (T := T)).toCacheEntry fPub)) :=
  live_fn_spec_sizedTypePropertiesLayout_inner hwide env TermPost N func cfg.lockName
    (cfg.toCacheEntries env) (cfg.layoutEntryHi (T := T)).toCacheEntry retLocal flagTmpLoc unitTmpLoc
    entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb afterCallBb postCallBb uwBb
    fromSizeAlignFnName fromSizeAlignFn cfg.layout.elemSize cfg.layout.elemAlign
    hwf (cfg.layoutEntryHi_mem env) hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    stdLayoutTy_hasNoSafePtrs (by iintro _; itrivial) hbb_inner hbb_after hbb_post
    hsz_rep hal_rep hwf_usize fsaPtr hFsaPtr hFsaFrom hFsaWf hFsaLocalsValid hFsaConv hFsaRet hAbi
    a0 a1 hFsaArgs hFsaA0 hFsaA1

/-- `PromotedCache4` inner `SizedTypeProperties::LAYOUT::<Elem>` `lfn_spec`. -/
theorem promotedCache4_layout_inner_lfn_spec {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (cfg : PromotedCache4Cfg)
    (func fromSizeAlignFn : Function) (fromSizeAlignFnName : FnName)
    (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb afterCallBb postCallBb : BbName)
    (uwBb : Option BbName)
    (hwf : PromotedCacheInnerWf func cfg.layout.flagName cfg.layout.retBufName stdLayoutTy
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hret_wf : stdLayoutTy.Wf T pc.env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog)
    (hunit_wf : unitTy.Wf T pc.env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hbb_inner : func.blocks.get innerStartBb = some ⟨[], .Call (.Constant (.FnPointer fromSizeAlignFnName) (.Ptr .FnPtr)) func.calling_convention
      [.ByValue (.Constant (.Int cfg.layout.elemSize) (.Int (IntType.usizeTy T))),
       .ByValue (.Constant (.Int cfg.layout.elemAlign) (.Int (IntType.usizeTy T)))] (.Local retLocal) (some afterCallBb) uwBb, .Regular⟩)
    (hbb_after : func.blocks.get afterCallBb = some ⟨[.Validate (.Local retLocal) false], .Goto postCallBb, .Regular⟩)
    (hbb_post : func.blocks.get postCallBb = some ⟨[], .Goto storeRetBb, .Regular⟩)
    (hsz_rep : (IntType.usizeTy T).canRepresent cfg.layout.elemSize = true)
    (hal_rep : (IntType.usizeTy T).canRepresent cfg.layout.elemAlign = true)
    (hwf_usize : (Ty.Int (IntType.usizeTy T)).Wf T pc.env.prog)
    (fsaPtr : ThinPointer (BasicProvenance Unit)) (hFsaPtr : pc.env.fn_ptrs.get fromSizeAlignFnName = some fsaPtr)
    (hFsaFrom : (pc.env.fnFromPtr (.Ptr (fsaPtr.widen none))).run = .ret (.ok fromSizeAlignFn))
    (hFsaWf : Function.Wf T fromSizeAlignFn pc.env.prog) (hFsaLocalsValid : fromSizeAlignFn.localsValidSize T = true)
    (hFsaConv : func.calling_convention = fromSizeAlignFn.calling_convention)
    (hFsaRet : fromSizeAlignFn.locals.get fromSizeAlignFn.ret = some stdLayoutTy)
    (hAbi : checkAbiCompatibility stdLayoutTy stdLayoutTy = .ret true)
    (a0 a1 : LocalName) (hFsaArgs : fromSizeAlignFn.args = [a0, a1])
    (hFsaA0 : fromSizeAlignFn.locals.get a0 = some (.Int (IntType.usizeTy T)))
    (hFsaA1 : fromSizeAlignFn.locals.get a1 = some (.Int (IntType.usizeTy T))) :
    promotedCache4Inv T N pc.env cfg ∗
      live_fn_spec pc.env TermPost fromSizeAlignFn
        (fun args => iprop(⌜args = [(.Int cfg.layout.elemSize, .Int (IntType.usizeTy T)),
          (.Int cfg.layout.elemAlign, .Int (IntType.usizeTy T))]⌝))
        (fun rv => iprop(⌜rv = stdLayoutVal cfg.layout.elemSize cfg.layout.elemAlign⌝)) ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env (cfg.layoutEntryHi (T := T)).toCacheEntry 0)
          Post := fun _ ret_val => iprop(⌜ret_val = stdLayoutVal cfg.layout.elemSize cfg.layout.elemAlign⌝ ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env (cfg.layoutEntryHi (T := T)).toCacheEntry fPub) } := by
  iintro Hpre
  iapply (lfn_spec_of_live_fn_spec pc TermPost func _ ⟨0⟩ (fun _ _ => .rfl) (fun _ _ => .rfl))
  iapply (promotedCache4_layout_inner_live_fn_spec hwide pc.env TermPost N cfg
    func fromSizeAlignFn fromSizeAlignFnName retLocal flagTmpLoc unitTmpLoc
    entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb afterCallBb postCallBb uwBb
    hwf hret_wf hu8_wf hunit_wf hLocalsValid hmax1 hbb_inner hbb_after hbb_post
    hsz_rep hal_rep hwf_usize fsaPtr hFsaPtr hFsaFrom hFsaWf hFsaLocalsValid hFsaConv hFsaRet hAbi
    a0 a1 hFsaArgs hFsaA0 hFsaA1)
  iexact Hpre

/-- `PromotedCache4` outer `box_new_uninit::PromotedConst` `&Global` `live_fn_spec`. -/
theorem promotedCache4_zst_outer_live_fn_spec {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (cfg : PromotedCache4Cfg)
    (func innerFn : Function) (innerFnName : FnName)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func cfg.lockName cfg.zst.flagName cfg.zst.retBufName (.Ptr (.Ref .Immutable cfg.zst.pointee))
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [cfg.zst.flagName])
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr cfg.zst.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : (Ty.Ptr (.Ref .Immutable cfg.zst.pointee)).Wf T env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hLocalsValid : func.localsValidSize T = true) (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention)
    (hInnerRet : innerFn.locals.get innerFn.ret = some (.Ptr (.Ref .Immutable cfg.zst.pointee)))
    (hAbi : checkAbiCompatibility (.Ptr (.Ref .Immutable cfg.zst.pointee)) (.Ptr (.Ref .Immutable cfg.zst.pointee)) = .ret true)
    (hInnerArgs : innerFn.args = []) :
    promotedCache4Inv T N env cfg ∗
      live_fn_spec env TermPost innerFn
        (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env (cfg.zstEntryHi (T := T) env).toCacheEntry 0))
        (fun ret_val => iprop(promotedZstConstPred env cfg.zst.targetName ret_val ∗
          ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env (cfg.zstEntryHi (T := T) env).toCacheEntry fPub)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = []⌝))
        (promotedZstConstPred env cfg.zst.targetName) :=
  live_fn_spec_promotedZstConst_outer hwide env TermPost N func cfg.lockName cfg.zst.targetName
    (cfg.toCacheEntries env) (cfg.zstEntryHi (T := T) env).toCacheEntry cfg.zst.pointee innerFnName innerFn
    retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb cfg.zst.hlay_pt rfl rfl
    hwf (cfg.zstEntryHi_mem env) hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs

/-- `PromotedCache4` outer `box_new_uninit::PromotedConst` `&Global` `lfn_spec`. -/
theorem promotedCache4_zst_outer_lfn_spec {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (cfg : PromotedCache4Cfg)
    (func innerFn : Function) (innerFnName : FnName)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func cfg.lockName cfg.zst.flagName cfg.zst.retBufName (.Ptr (.Ref .Immutable cfg.zst.pointee))
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [cfg.zst.flagName])
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr cfg.zst.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : (Ty.Ptr (.Ref .Immutable cfg.zst.pointee)).Wf T pc.env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog) (hunit_wf : unitTy.Wf T pc.env.prog)
    (hLocalsValid : func.localsValidSize T = true) (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : pc.env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (pc.env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn pc.env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention)
    (hInnerRet : innerFn.locals.get innerFn.ret = some (.Ptr (.Ref .Immutable cfg.zst.pointee)))
    (hAbi : checkAbiCompatibility (.Ptr (.Ref .Immutable cfg.zst.pointee)) (.Ptr (.Ref .Immutable cfg.zst.pointee)) = .ret true)
    (hInnerArgs : innerFn.args = []) :
    promotedCache4Inv T N pc.env cfg ∗
      lfn_spec pc TermPost innerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env (cfg.zstEntryHi (T := T) pc.env).toCacheEntry 0)
          Post := fun _ ret_val => iprop(promotedZstConstPred pc.env cfg.zst.targetName ret_val ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env (cfg.zstEntryHi (T := T) pc.env).toCacheEntry fPub) } ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun _ ret_val => promotedZstConstPred pc.env cfg.zst.targetName ret_val } := by
  iintro ⟨#Hinv, #Hinner⟩
  iapply (lfn_spec_promotedCacheOuter_noDeps hwide pc TermPost N func cfg.lockName
    (cfg.toCacheEntries pc.env) (cfg.zstEntryHi (T := T) pc.env).toCacheEntry innerFnName innerFn
    retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf (cfg.zstEntryHi_mem pc.env) hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs)
  isplitr; · unfold promotedCache4Inv PromotedCache4Cfg.toCacheEntries; iexact Hinv
  isplitr; · iapply promotedZstConst_cacheCheckDerefProp _ _ _ _ cfg.zst.hlay_pt
  iexact Hinner

/-- `PromotedCache4` inner `box_new_uninit::PromotedConst` `&Global` `live_fn_spec`. -/
theorem promotedCache4_zst_inner_live_fn_spec {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (cfg : PromotedCache4Cfg) (func : Function)
    (rawTy : Ty) (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName)
    (hraw : rawTy = cacheRawPtrTy)
    (hwf : PromotedCacheInnerWf func cfg.zst.flagName cfg.zst.retBufName (.Ptr (.Ref .Immutable cfg.zst.pointee))
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hret_wf : (Ty.Ptr (.Ref .Immutable cfg.zst.pointee)).Wf T env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hLocalsValid : func.localsValidSize T = true) (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hbb_inner : func.blocks.get innerStartBb = some ⟨
      [.Assign (.Deref (.Constant (.GlobalPointer { name := cfg.zst.targetName, offset := Size.ZERO }) rawTy) unitTy) (.Tuple [] unitTy),
       .Assign (.Local retLocal) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := cfg.zst.targetName, offset := Size.ZERO }) rawTy) unitTy) (.Ref .Immutable cfg.zst.pointee))],
      .Goto storeRetBb, .Regular⟩) :
    promotedCache4Inv T N env cfg ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env (cfg.zstEntryHi (T := T) env).toCacheEntry 0))
        (fun ret_val => iprop(promotedZstConstPred env cfg.zst.targetName ret_val ∗
          ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env (cfg.zstEntryHi (T := T) env).toCacheEntry fPub)) :=
  live_fn_spec_promotedZstConst_inner hwide env TermPost N func cfg.lockName cfg.zst.targetName
    (cfg.toCacheEntries env) (cfg.zstEntryHi (T := T) env).toCacheEntry cfg.zst.pointee rawTy
    retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
    cfg.zst.hlay_pt cfg.zst.hinh_pt hraw rfl rfl rfl hwf (cfg.zstEntryHi_mem env)
    hret_wf hu8_wf hunit_wf hLocalsValid hmax1 hbb_inner

/-- `PromotedCache4` inner `box_new_uninit::PromotedConst` `&Global` `lfn_spec`. -/
theorem promotedCache4_zst_inner_lfn_spec {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (cfg : PromotedCache4Cfg) (func : Function)
    (rawTy : Ty) (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName)
    (hraw : rawTy = cacheRawPtrTy)
    (hwf : PromotedCacheInnerWf func cfg.zst.flagName cfg.zst.retBufName (.Ptr (.Ref .Immutable cfg.zst.pointee))
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hret_wf : (Ty.Ptr (.Ref .Immutable cfg.zst.pointee)).Wf T pc.env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog) (hunit_wf : unitTy.Wf T pc.env.prog)
    (hLocalsValid : func.localsValidSize T = true) (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hbb_inner : func.blocks.get innerStartBb = some ⟨
      [.Assign (.Deref (.Constant (.GlobalPointer { name := cfg.zst.targetName, offset := Size.ZERO }) rawTy) unitTy) (.Tuple [] unitTy),
       .Assign (.Local retLocal) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := cfg.zst.targetName, offset := Size.ZERO }) rawTy) unitTy) (.Ref .Immutable cfg.zst.pointee))],
      .Goto storeRetBb, .Regular⟩) :
    promotedCache4Inv T N pc.env cfg ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env (cfg.zstEntryHi (T := T) pc.env).toCacheEntry 0)
          Post := fun _ ret_val => iprop(promotedZstConstPred pc.env cfg.zst.targetName ret_val ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env (cfg.zstEntryHi (T := T) pc.env).toCacheEntry fPub) } := by
  iintro Hpre
  iapply (lfn_spec_of_live_fn_spec pc TermPost func _ ⟨0⟩ (fun _ _ => .rfl) (fun _ _ => .rfl))
  iapply (promotedCache4_zst_inner_live_fn_spec hwide pc.env TermPost N cfg func rawTy
    retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
    hraw hwf hret_wf hu8_wf hunit_wf hLocalsValid hmax1 hbb_inner)
  iexact Hpre

/-- `PromotedCache4` outer `isize::MAX` `lfn_spec` wrapper. -/
theorem promotedCache4_isizeMax_outer_lfn_spec {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (cfg : PromotedCache4Cfg)
    (func innerFn : Function) (innerFnName : FnName)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func cfg.lockName cfg.isizeMax.flagName cfg.isizeMax.retBufName stdI64Ty
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [cfg.isizeMax.flagName])
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr cfg.isizeMax.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : stdI64Ty.Wf T pc.env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog)
    (hunit_wf : unitTy.Wf T pc.env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : pc.env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (pc.env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn pc.env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some stdI64Ty)
    (hAbi : checkAbiCompatibility stdI64Ty stdI64Ty = .ret true) (hInnerArgs : innerFn.args = []) :
    promotedCache4Inv T N pc.env cfg ∗
      lfn_spec pc TermPost innerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env (cfg.isizeMaxEntryHi (T := T)).toCacheEntry 0)
          Post := fun _ ret_val => iprop(⌜ret_val = .Int stdIsizeMax⌝ ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env (cfg.isizeMaxEntryHi (T := T)).toCacheEntry fPub) } ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun _ ret_val => iprop(⌜ret_val = .Int stdIsizeMax⌝) } :=
  lfn_spec_promotedCacheOuter_noDeps_noSafePtrs hwide pc TermPost N func cfg.lockName
    (cfg.toCacheEntries pc.env) (cfg.isizeMaxEntryHi (T := T)).toCacheEntry innerFnName innerFn
    retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf (cfg.isizeMaxEntryHi_mem pc.env) hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    (by simp [Ty.hasNoSafePtrs]) innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid
    hInnerConv hInnerRet hAbi hInnerArgs

/-- `PromotedCache4` outer `usize::MAX` `lfn_spec` wrapper. -/
theorem promotedCache4_usizeMax_outer_lfn_spec {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (cfg : PromotedCache4Cfg)
    (func innerFn : Function) (innerFnName : FnName)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func cfg.lockName cfg.usizeMax.flagName cfg.usizeMax.retBufName u64Ty
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [cfg.usizeMax.flagName])
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr cfg.usizeMax.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : u64Ty.Wf T pc.env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog)
    (hunit_wf : unitTy.Wf T pc.env.prog) (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : pc.env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (pc.env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn pc.env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some u64Ty)
    (hAbi : checkAbiCompatibility u64Ty u64Ty = .ret true) (hInnerArgs : innerFn.args = []) :
    promotedCache4Inv T N pc.env cfg ∗
      lfn_spec pc TermPost innerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env (cfg.usizeMaxEntryHi (T := T)).toCacheEntry 0)
          Post := fun _ ret_val => iprop(⌜ret_val = .Int stdUsizeMax⌝ ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env (cfg.usizeMaxEntryHi (T := T)).toCacheEntry fPub) } ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun _ ret_val => iprop(⌜ret_val = .Int stdUsizeMax⌝) } :=
  lfn_spec_promotedCacheOuter_noDeps_noSafePtrs hwide pc TermPost N func cfg.lockName
    (cfg.toCacheEntries pc.env) (cfg.usizeMaxEntryHi (T := T)).toCacheEntry innerFnName innerFn
    retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf (cfg.usizeMaxEntryHi_mem pc.env) hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    (by simp [Ty.hasNoSafePtrs]) innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid
    hInnerConv hInnerRet hAbi hInnerArgs

end PromotedCacheLfnSpecs

/-! ## Section 4: `HiSync` Vault Integration for Lazy Promoted Constants & Lazy Statics (§5.2.5) -/

section LazyHiSyncVault

/-- Default Iris invariant namespace for `HiSync` lazy-global `Hcore` fractional vaults. -/
def lazyHiVaultN : Namespace := libSyncN .@ "lazy_hi_vault"

theorem lazyHiVaultN_sub_libSyncN : (↑lazyHiVaultN : CoPset) ⊆ (↑libSyncN : CoPset) :=
  nclose_subseteq _ _

theorem lazyHiVaultN_sub_syncN : (↑lazyHiVaultN : CoPset) ⊆ (↑syncN : CoPset) :=
  CoPset.subseteq_trans lazyHiVaultN_sub_libSyncN libSyncN_sub_syncN

theorem inv_coPset_sub_top_pc4 (N : Namespace) : (↑N : CoPset) ⊆ (⊤ : CoPset) := by
  intro _ _; exact CoPset.mem_full

section VaultSplit

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private noncomputable def lazyHiSyncSplitData
    (H : HiTyRel T GF Eff pc) [hs : HiSync H]
    (p_ret : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    { sp : IProp GF × (Qp → IProp GF) //
      Persistent (PROP := IProp GF) sp.1 ∧
      Fractional (PROP := IProp GF) sp.2 ∧
      (∀ q, Timeless (PROP := IProp GF) (sp.2 q)) ∧
      (∀ γt q, H.shrHiPlace γt q p_ret a w u ⊣⊢@{IProp GF} sp.1 ∗ sp.2 q) } :=
  ⟨(Classical.choose (hs.shrHiPlace_split_timeless p_ret a w u),
    Classical.choose (Classical.choose_spec (hs.shrHiPlace_split_timeless p_ret a w u))),
    Classical.choose_spec (Classical.choose_spec (hs.shrHiPlace_split_timeless p_ret a w u))⟩

/-- Persistent spine `Hspine` extracted from `HiSync.shrHiPlace_split_timeless`. -/
noncomputable def lazyHiSyncSpine
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (p_ret : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) : IProp GF :=
  (lazyHiSyncSplitData H p_ret a w u).1.1

/-- Fractional `Timeless` core `Hcore : Qp → IProp GF` extracted from `HiSync.shrHiPlace_split_timeless`. -/
noncomputable def lazyHiSyncCore
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (p_ret : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) : Qp → IProp GF :=
  (lazyHiSyncSplitData H p_ret a w u).1.2

instance instPersistentLazyHiSyncSpine
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (p_ret : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    Persistent (PROP := IProp GF) (lazyHiSyncSpine H p_ret a w u) :=
  (lazyHiSyncSplitData H p_ret a w u).2.1

instance instFractionalLazyHiSyncCore
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (p_ret : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (lazyHiSyncCore H p_ret a w u) :=
  (lazyHiSyncSplitData H p_ret a w u).2.2.1

instance instTimelessLazyHiSyncCore
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (p_ret : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) (q : Qp) :
    Timeless (PROP := IProp GF) (lazyHiSyncCore H p_ret a w u q) :=
  (lazyHiSyncSplitData H p_ret a w u).2.2.2.1 q

theorem lazyHiSync_shrHiPlace_iff
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (p_ret : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal)
    (γt : LLBCThreadId) (q : Qp) :
    H.shrHiPlace γt q p_ret a w u ⊣⊢@{IProp GF}
      lazyHiSyncSpine H p_ret a w u ∗ lazyHiSyncCore H p_ret a w u q :=
  (lazyHiSyncSplitData H p_ret a w u).2.2.2.2 γt q

/-- `HiSync`-backed lazy-global payload predicate (§5.2.5), storing the persistent spine
    `#Hspine` alongside an Iris invariant-protected fractional `Timeless` `Hcore` vault
    `inv N (∃ q_rem : Qp, Hcore q_rem)`.
    Because both `lazyHiSyncSpine` and `inv N ...` are `Persistent`, `lazyHiSyncPayload` is
    `Persistent` and drops straight into `PromotedCacheEntry.P`. -/
noncomputable def lazyHiSyncPayload
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (p_ret : MrPlace) (a : H.HiTy)
    (N : Namespace := lazyHiVaultN) : IProp GF :=
  iprop(∃ (w : H.ShrWit) (u : LLBCVal),
    lazyHiSyncSpine H p_ret a w u ∗
    inv N (∃ q_rem : Qp, lazyHiSyncCore H p_ret a w u q_rem))

instance instPersistentLazyHiSyncPayload
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (p_ret : MrPlace) (a : H.HiTy) (N : Namespace) :
    Persistent (PROP := IProp GF) (lazyHiSyncPayload H p_ret a N) := by
  unfold lazyHiSyncPayload; infer_instance

/-- Allocate a `lazyHiSyncPayload` vault at mask `E` directly from an existing fractional
    `H.shrHiPlace γt₀ q₀ p_ret a w u` (with **no `▷`** because `inv_alloc` runs at allocation!). -/
theorem lazyHiSyncPayload_of_shrHiPlace
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (p_ret : MrPlace) (a : H.HiTy) (N : Namespace := lazyHiVaultN)
    (E : CoPset := ⊤) (γt₀ : LLBCThreadId) (q₀ : Qp) (w : H.ShrWit) (u : LLBCVal) :
    H.shrHiPlace γt₀ q₀ p_ret a w u ⊢@{IProp GF}
      |={E}=> lazyHiSyncPayload H p_ret a N := by
  iintro Hshr
  icases (lazyHiSync_shrHiPlace_iff H p_ret a w u γt₀ q₀).mp $$ Hshr with ⟨#Hspine, Hcore⟩
  imod (inv_alloc N E (iprop(∃ q_rem : Qp, lazyHiSyncCore H p_ret a w u q_rem)))
    $$ [Hcore] with #Hinv
  · imodintro
    iexists q₀
    iexact Hcore
  imodintro
  unfold lazyHiSyncPayload
  iexists w, u
  isplitr; · iexact Hspine
  iexact Hinv

/-- Share owned `H.ownHiPlace γt₀ p_ret a v ∗ NaPool γt₀ F` via `H.hi_share` and immediately
    allocate the `lazyHiSyncPayload` vault at mask `E` (`↑syncN ⊆ E`). -/
theorem lazyHiSyncPayload_alloc
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (p_ret : MrPlace) (a : H.HiTy) (N : Namespace := lazyHiVaultN)
    (E : CoPset := ⊤) (F : CoPset := ↑unsyncN)
    (γt₀ : LLBCThreadId) (v : LLBCVal) (hsub : ↑syncN ⊆ E) :
    H.ownHiPlace γt₀ p_ret a v ∗ NaPool γt₀ F ⊢@{IProp GF}
      |={E}=> lazyHiSyncPayload H p_ret a N ∗ NaPool γt₀ F := by
  iintro ⟨Hown, Hpool⟩
  imod (H.hi_share_hiPlace γt₀ p_ret a v E F hsub) $$ [Hown Hpool] with ⟨%w, %u, _, Hshr, Hpool'⟩
  · isplitl [Hown]; · iexact Hown
    iexact Hpool
  imod (lazyHiSyncPayload_of_shrHiPlace H p_ret a N E γt₀ 1 w u) $$ Hshr with #Hpay
  imodintro
  isplitr; · iexact Hpay
  iexact Hpool'

/-- Specialization of `lazyHiSyncPayload_alloc` at mask `⊤`. -/
theorem lazyHiSyncPayload_alloc_top
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (p_ret : MrPlace) (a : H.HiTy) (N : Namespace := lazyHiVaultN)
    (F : CoPset := ↑unsyncN) (γt₀ : LLBCThreadId) (v : LLBCVal) :
    H.ownHiPlace γt₀ p_ret a v ∗ NaPool γt₀ F ⊢@{IProp GF}
      |={⊤}=> lazyHiSyncPayload H p_ret a N ∗ NaPool γt₀ F :=
  lazyHiSyncPayload_alloc H p_ret a N ⊤ F γt₀ v CoPset.subseteq_top

/-- **0-Later Fractional Extraction View-Shift (mask-general)**:
    Opens `inv N (∃ q_rem : Qp, Hcore q_rem)` at any mask `E` with `↑N ⊆ E`, strips `▷` in
    **0 steps** using `Timeless (Hcore q_rem)`, halves `q_rem ↦ q_rem.half + q_rem.half`, closes
    the invariant, and recombines `#Hspine ∗ Hcore q_rem.half` into `H.shrHiPlace γt q_rem.half p_ret a w u`
    for **any** thread `γt`! -/
theorem lazyHiSyncPayload_mint_shrHiPlace_mask
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (p_ret : MrPlace) (a : H.HiTy) (N : Namespace) (E : CoPset)
    (γt : LLBCThreadId) (hsub : ↑N ⊆ E) :
    lazyHiSyncPayload H p_ret a N ⊢@{IProp GF}
      |={E}=> ∃ (q : Qp) (w : H.ShrWit) (u : LLBCVal), H.shrHiPlace γt q p_ret a w u := by
  unfold lazyHiSyncPayload
  iintro ⟨%w, %u, #Hspine, #Hinv⟩
  letI : Inhabited Qp := ⟨1⟩
  imod (inv_acc (E := E) (N := N) hsub) $$ Hinv with ⟨Hlater, Hclose⟩
  icases BI.later_exists.mpr $$ Hlater with ⟨%q_rem, >Hcore⟩
  have hhalf : q_rem = q_rem.half + q_rem.half := (Qp.half_add_half q_rem).symm
  have hsplit : lazyHiSyncCore H p_ret a w u q_rem ⊢@{IProp GF}
      lazyHiSyncCore H p_ret a w u q_rem.half ∗ lazyHiSyncCore H p_ret a w u q_rem.half := by
    conv => lhs; rw [hhalf]
    exact ((instFractionalLazyHiSyncCore H p_ret a w u).fractional q_rem.half q_rem.half).1
  icases hsplit $$ Hcore with ⟨Hc1, Hc2⟩
  imod Hclose $$ [Hc1]
  · imodintro
    iexists q_rem.half
    iexact Hc1
  imodintro
  iexists q_rem.half, w, u
  iapply (lazyHiSync_shrHiPlace_iff H p_ret a w u γt q_rem.half).mpr
  isplitr; · iexact Hspine
  iexact Hc2

/-- **0-Later Fractional Extraction View-Shift at `⊤`**:
    Once initialized, any thread `γt` extracts `∃ q w u, H.shrHiPlace γt q p_ret a w u` in `|={⊤}=>`
    by opening the `Timeless` `Hcore` vault and halving `q_rem`! -/
theorem lazyHiSyncPayload_mint_shrHiPlace
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (p_ret : MrPlace) (a : H.HiTy) (N : Namespace := lazyHiVaultN)
    (γt : LLBCThreadId) :
    lazyHiSyncPayload H p_ret a N ⊢@{IProp GF}
      |={⊤}=> ∃ (q : Qp) (w : H.ShrWit) (u : LLBCVal), H.shrHiPlace γt q p_ret a w u :=
  lazyHiSyncPayload_mint_shrHiPlace_mask H p_ret a N ⊤ γt (inv_coPset_sub_top_pc4 N)

/-- Mint `(ℓ ↦addr p_ret) ∗ H.shrHiPlace γt q p_ret a w u` in `|={⊤}=>` from `lazyHiSyncPayload`
    and a persistent loan address token `ℓ ↦addr p_ret`. -/
theorem lazyHiSyncPayload_mint_with_loanAddr
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (p_ret : MrPlace) (a : H.HiTy) (N : Namespace := lazyHiVaultN)
    (γt : LLBCThreadId) (ℓ : Loan) :
    (ℓ ↦addr p_ret) ∗ lazyHiSyncPayload H p_ret a N ⊢@{IProp GF}
      |={⊤}=> ∃ (q : Qp) (w : H.ShrWit) (u : LLBCVal),
        (ℓ ↦addr p_ret) ∗ H.shrHiPlace γt q p_ret a w u := by
  iintro ⟨#Haddr, #Hpay⟩
  imod (lazyHiSyncPayload_mint_shrHiPlace H p_ret a N γt) $$ Hpay with ⟨%q, %w, %u, Hshr⟩
  imodintro
  iexists q, w, u
  isplitr; · iexact Haddr
  iexact Hshr

/-- Persistent payload predicate for lazy/promoted `&'static T` reference initializers returning
    `.Ptr p_target.ptr` and storing `lazyHiSyncPayload H p_target a N`. -/
noncomputable def lazyRefPromotedPred
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (p_target : MrPlace) (a : H.HiTy) (N : Namespace := lazyHiVaultN)
    (retVal : MrValue) : IProp GF :=
  iprop(⌜retVal = .Ptr p_target.ptr⌝ ∗ lazyHiSyncPayload H p_target a N)

instance instPersistentLazyRefPromotedPred
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (p_target : MrPlace) (a : H.HiTy) (N : Namespace) (retVal : MrValue) :
    Persistent (PROP := IProp GF) (lazyRefPromotedPred H p_target a N retVal) := by
  unfold lazyRefPromotedPred; infer_instance

/-- Persistent payload predicate for `[HiCopy H] [HiSend H]` lazy/promoted constants returned
    by value, transporting `H.hiOwnVal γt₀ a retVal` to any calling thread `γt`. -/
def lazyCopyPromotedPred
    (H : HiTyRel T GF Eff pc) [HiCopy H] [HiSend H]
    (γt₀ : LLBCThreadId) (a : H.HiTy) (retVal : MrValue) : IProp GF :=
  H.hiOwnVal γt₀ a retVal

instance instPersistentLazyCopyPromotedPred
    (H : HiTyRel T GF Eff pc) [HiCopy H] [HiSend H]
    (γt₀ : LLBCThreadId) (a : H.HiTy) (retVal : MrValue) :
    Persistent (PROP := IProp GF) (lazyCopyPromotedPred H γt₀ a retVal) := by
  unfold lazyCopyPromotedPred; infer_instance

theorem lazyCopyPromotedPred_to_thread
    (H : HiTyRel T GF Eff pc) [HiCopy H] [HiSend H]
    (γt₀ γt : LLBCThreadId) (a : H.HiTy) (retVal : MrValue) :
    lazyCopyPromotedPred H γt₀ a retVal ⊢@{IProp GF} H.hiOwnVal γt a retVal :=
  send_hiOwnVal γt₀ γt a retVal

/-! ### Global Dereferenceability Vault (`globalDerefVault` & `cacheCheckDerefProp`) -/

/-- Persistent global dereferenceability vault protecting fractional `Timeless`
    `alloc_alive id .Global asz (.own q)` together with `live_place_inbounds T (cachePlace ptr) sz`,
    so `cacheCheckDerefProp` for `&'static T` promoted/lazy references holds in 0 steps! -/
def globalDerefVault (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (aid : AllocId)
    (ba : Address) (sz asz : Size) (_al aal : Align)
    (N : Namespace := lazyHiVaultN .@ "deref") : IProp GF :=
  iprop(⌜ptr.provenance = some (aid, ())⌝ ∗
    alloc_info (T := T) aid .Global ba asz aal ∗
    live_place_inbounds T (cachePlace ptr) sz ∗
    inv N (∃ q_al : Qp, alloc_alive (T := T) aid .Global asz (.own q_al)))

instance instPersistentGlobalDerefVault (T : Type) [Target T] {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (aid : AllocId)
    (ba : Address) (sz asz : Size) (al aal : Align) (N : Namespace) :
    Persistent (PROP := IProp GF) (globalDerefVault T ptr aid ba sz asz al aal N) := by
  unfold globalDerefVault; infer_instance

/-- Allocate a `globalDerefVault` at mask `E` from `alloc_info`, `live_place_inbounds`, and
    fractional `alloc_alive aid .Global asz (.own q₀)`. -/
theorem globalDerefVault_alloc (T : Type) [Target T] {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (aid : AllocId)
    (ba : Address) (sz asz : Size) (al aal : Align)
    (q₀ : Qp) (N : Namespace := lazyHiVaultN .@ "deref") (E : CoPset := ⊤)
    (hprov : ptr.provenance = some (aid, ())) :
    alloc_info (T := T) aid .Global ba asz aal ∗
      live_place_inbounds T (cachePlace ptr) sz ∗
      alloc_alive (T := T) aid .Global asz (.own q₀)
      ⊢@{IProp GF} |={E}=> globalDerefVault T ptr aid ba sz asz al aal N := by
  iintro ⟨#Hinfo, #Hinb, Hal⟩
  imod (inv_alloc N E (iprop(∃ q_al : Qp, alloc_alive (T := T) aid .Global asz (.own q_al))))
    $$ [Hal] with #Hinv
  · imodintro; iexists q₀; iexact Hal
  imodintro
  unfold globalDerefVault
  isplitr; · ipureintro; exact hprov
  isplitr; · iexact Hinfo
  isplitr; · iexact Hinb
  iexact Hinv

/-- Mint a fractional `ptr_inbounds_alive T ptr sz.bytes (.own q)` in `|={E}=>` (`↑N ⊆ E`)
    by opening `globalDerefVault`, halving `q_al`, and closing. -/
theorem globalDerefVault_mint_ptr_inbounds_alive (T : Type) [Target T] {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (aid : AllocId)
    (ba : Address) (sz asz : Size) (al aal : Align)
    (N : Namespace) (E : CoPset) (hsub : ↑N ⊆ E) :
    globalDerefVault T ptr aid ba sz asz al aal N ⊢@{IProp GF}
      |={E}=> ∃ q : Qp, ptr_inbounds_alive T ptr sz.bytes (.own q) := by
  unfold globalDerefVault
  iintro ⟨%hprov, #Hinfo, #Hinb, #Hinv⟩
  by_cases hz : sz.bytesNat = 0
  · have hzb : sz.bytes = 0 := by
      cases sz with | mk r => simp [Size.bytesNat] at hz; simp [Size.bytes, hz]
    imodintro
    iexists 1
    unfold ptr_inbounds_alive
    simp only [hzb, ↓reduceIte]
    itrivial
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    have hne : sz.bytes ≠ 0 := by
      intro h; apply hz; cases sz with | mk r => simpa [Size.bytes, Size.bytesNat] using h
    have hgt : sz.bytes > 0 := by
      cases sz with | mk r => simp [Size.bytesNat] at hpos; simpa [Size.bytes] using hpos
    have hinb_eq : live_place_inbounds (T := T) (GF := GF) (cachePlace ptr) sz =
        iprop(∃ id' kind' ba' asz' aal',
          ⌜(cachePlace ptr).ptr.thin_pointer.provenance = some (id', ()) ∧
            0 ≤ (cachePlace ptr).ptr.thin_pointer.addr - ba' ∧
            ((cachePlace ptr).ptr.thin_pointer.addr - ba') + sz.bytes ≤ asz'.bytes⌝ ∗
          alloc_info (T := T) id' kind' ba' asz' aal') := by
      unfold live_place_inbounds; simp only [hz, ↓reduceIte]
    have hinb_ent : live_place_inbounds (T := T) (GF := GF) (cachePlace ptr) sz ⊢
        iprop(∃ id' kind' ba' asz' aal',
          ⌜(cachePlace ptr).ptr.thin_pointer.provenance = some (id', ()) ∧
            0 ≤ (cachePlace ptr).ptr.thin_pointer.addr - ba' ∧
            ((cachePlace ptr).ptr.thin_pointer.addr - ba') + sz.bytes ≤ asz'.bytes⌝ ∗
          alloc_info (T := T) id' kind' ba' asz' aal') := by
      rw [hinb_eq]
    icases hinb_ent $$ Hinb with ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', %hge, %hle⟩, #Hi'⟩
    have hid : id' = aid := by
      have hp' : (cachePlace ptr).ptr.thin_pointer.provenance = some (aid, ()) := by
        simpa [cachePlace, ThinPointer.widen] using hprov
      rw [hp'] at hprov'; cases hprov'; rfl
    subst id'
    ihave %heq := alloc_info_agree (T := T) aid k' .Global ba' ba asz' asz aal' aal $$ Hi' Hinfo
    obtain ⟨hk_eq, hba_eq, hasz_eq, haal_eq⟩ := heq
    subst k' ba' asz' aal'
    letI : Inhabited Qp := ⟨1⟩
    imod (inv_acc (E := E) (N := N) hsub) $$ Hinv with ⟨Hlater, Hclose⟩
    icases BI.later_exists.mpr $$ Hlater with ⟨%q_al, >Hal⟩
    have hhalf : q_al = q_al.half + q_al.half := (Qp.half_add_half q_al).symm
    have hsplit : alloc_alive (T := T) aid .Global asz (.own q_al) ⊢@{IProp GF}
        alloc_alive (T := T) aid .Global asz (.own q_al.half) ∗
        alloc_alive (T := T) aid .Global asz (.own q_al.half) := by
      conv => lhs; rw [hhalf]
      exact (alloc_alive_split aid .Global asz q_al.half q_al.half).mp
    icases hsplit $$ Hal with ⟨Ha1, Ha2⟩
    imod Hclose $$ [Ha1]
    · imodintro; iexists q_al.half; iexact Ha1
    imodintro
    iexists q_al.half
    unfold ptr_inbounds_alive
    simp only [hne, hgt, ↓reduceIte]
    iexists aid, .Global, ba, asz, aal
    have hnat : (sz.bytes.natAbs : Int) = sz.bytes := by simp [Size.bytes]
    isplitr
    · ipureintro
      refine ⟨hprov, by simpa [cachePlace, ThinPointer.widen] using hge, ?_⟩
      rw [hnat]
      simpa [cachePlace, ThinPointer.widen] using hle
    isplitr; · iexact Hinfo
    iexact Ha2

/-- Discharge `cacheCheckDerefProp` for `&T` (`Ty.Ptr (.Ref .Immutable pointee)`) from a
    `globalDerefVault` witness! -/
theorem cacheCheckDerefProp_of_globalDerefVault (T : Type) [Target T] {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (pointee : PointeeInfo) (ptr : ThinPointer (BasicProvenance Unit))
    (aid : AllocId) (ba : Address) (sz asz : Size) (al aal : Align)
    (N : Namespace) (P : MrValue → IProp GF)
    (hsz_pt : pointee.layout = .Sized sz al)
    (hP : ∀ v, P v ⊢@{IProp GF} iprop(⌜v = .Ptr (ptr.widen none)⌝ ∗ globalDerefVault T ptr aid ba sz asz al aal N)) :
    ⊢@{IProp GF} cacheCheckDerefProp T env TermPost (.Ptr (.Ref .Immutable pointee)) P := by
  unfold cacheCheckDerefProp
  imodintro
  iintro %tid' %v' ⟨_, HP⟩
  icases hP v' $$ HP with ⟨%hv, #Hvault⟩
  subst hv
  iapply fupd_wpi
  imod (globalDerefVault_mint_ptr_inbounds_alive T ptr aid ba sz asz al aal N ⊤
      (inv_coPset_sub_top_pc4 N)) $$ Hvault with ⟨%q, Hpi⟩
  imodintro
  have hsz_comp : env.computeSize pointee.layout (ptr.widen none).metadata = .ret sz := by
    unfold GlobalEnv.computeSize; rw [hsz_pt]; rfl
  have hsp : (PtrType.Ref .Immutable pointee).safePointee = some pointee := rfl
  ihave Hwp := iwp_checkValueDerefLang_ptr (threadWP env TermPost) _root_.MiniRust.Iris.NoErrPost tid' (Ms := ⊤)
    env (ptr.widen none) (.Ref .Immutable pointee)
    (ptr_inbounds_alive T ptr sz.bytes (.own q)) (fun () => iprop(ptr_inbounds_alive T ptr sz.bytes (.own q)))
    (iwp_checkPtrDerefLang_inbounds_alive (threadWP env TermPost) _root_.MiniRust.Iris.NoErrPost tid'
      env (ptr.widen none) (.Ref .Immutable pointee) pointee sz (.own q) hsp hsz_comp) $$ Hpi
  iapply IrisITree.wpi_wand $$ Hwp
  iintro %u _; cases u; itrivial

end VaultSplit

end LazyHiSyncVault

/-! ## Section 5: Ready-to-Compose Lazy-Initializer WP Access Rules (`PromotedCacheWP` + `HiSync`) -/

section LazyInitializerWPRules

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Persistent `PromotedCacheEntry GF` for a `HiSync`-backed lazy `&'static T` reference
    pointing to `p_target` (`retTy = .Ptr (.Ref .Immutable pointee)`).
    - `InitRes` carries exclusive ownership of `p_target` (`extraInit` + uninitialized `p_target`)
      plus any extra initialization resources needed by the lazy initializer.
    - `P retVal` stores `lazyRefPromotedPred H p_target a N_vault retVal` (i.e. `⌜retVal = .Ptr p_target.ptr⌝ ∗
      lazyHiSyncPayload H p_target a N_vault`). -/
@[reducible] noncomputable def lazyHiSyncCacheEntry
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (flagName retBufName : GlobalName) (pointee : PointeeInfo)
    (p_target : MrPlace) (a : H.HiTy) (InitRes : IProp GF)
    (N_vault : Namespace := lazyHiVaultN) : PromotedCacheEntry GF where
  flagName   := flagName
  retBufName := retBufName
  retTy      := .Ptr (.Ref .Immutable pointee)
  InitRes    := InitRes
  P          := lazyRefPromotedPred H p_target a N_vault
  hP_pers    := fun _ => inferInstance

/-- `PromotedEntryHi` counterpart to `lazyHiSyncCacheEntry` for `promotedCacheN_alloc`. -/
@[reducible] noncomputable def lazyHiSyncEntryHi
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (flagName retBufName : GlobalName) (pointee : PointeeInfo)
    (hlay_pt : pointee.layout.metaKind = .None)
    (p_target : MrPlace) (a : H.HiTy) (InitRes : IProp GF)
    (N_vault : Namespace := lazyHiVaultN) : PromotedEntryHi T GF where
  flagName   := flagName
  retBufName := retBufName
  retTy      := .Ptr (.Ref .Immutable pointee)
  retSize    := Target.ptrSize T
  retAlign   := Target.ptrAlign T
  hlay       := by unfold Ty.layout?; simp [PtrType.metaKind, hlay_pt]
  InitRes    := InitRes
  P          := lazyRefPromotedPred H p_target a N_vault
  hP_pers    := fun _ => inferInstance

/-- Persistent `PromotedCacheEntry GF` for a `[HiCopy H] [HiSend H]` lazy/promoted constant
    returned by value (`retTy = H.semInterp.resolvedTy.ty`). -/
@[reducible] def lazyCopyCacheEntry
    (H : HiTyRel T GF Eff pc) [HiCopy H] [HiSend H]
    (flagName retBufName : GlobalName)
    (γt₀ : LLBCThreadId) (a : H.HiTy) (InitRes : IProp GF) : PromotedCacheEntry GF where
  flagName   := flagName
  retBufName := retBufName
  retTy      := H.semInterp.resolvedTy.ty
  InitRes    := InitRes
  P          := lazyCopyPromotedPred H γt₀ a
  hP_pers    := fun _ => inferInstance

/-- `PromotedEntryHi` counterpart to `lazyCopyCacheEntry` for `promotedCacheN_alloc`. -/
@[reducible] def lazyCopyEntryHi
    (H : HiTyRel T GF Eff pc) [HiCopy H] [HiSend H]
    (flagName retBufName : GlobalName) (retSize : Size) (retAlign : Align)
    (hlay : H.semInterp.resolvedTy.ty.layout? T = some (.Sized retSize retAlign))
    (γt₀ : LLBCThreadId) (a : H.HiTy) (InitRes : IProp GF) : PromotedEntryHi T GF where
  flagName   := flagName
  retBufName := retBufName
  retTy      := H.semInterp.resolvedTy.ty
  retSize    := retSize
  retAlign   := retAlign
  hlay       := hlay
  InitRes    := InitRes
  P          := lazyCopyPromotedPred H γt₀ a
  hP_pers    := fun _ => inferInstance

/-- Ready-to-compose outer `lfn_spec` for a `HiSync`-backed lazy `&'static T` promoted constant
    or lazy static (`retVal = .Ptr p_target.ptr`, yielding `lazyHiSyncPayload H p_target a N_vault`). -/
theorem promotedCache_lazyHiSync_outer_lfn_spec (hwide : Target.WidePtrWf T)
    (TermPost : TerminationInfo → IProp GF)
    (N_lock N_vault : Namespace) (func innerFn : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF))
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (flagName retBufName : GlobalName) (pointee : PointeeInfo)
    (p_target : MrPlace) (a : H.HiTy) (InitRes : IProp GF)
    (innerFnName : FnName) (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName flagName retBufName (.Ptr (.Ref .Immutable pointee))
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [flagName])
    (hmem : lazyHiSyncCacheEntry H flagName retBufName pointee p_target a InitRes N_vault ∈ caches)
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : (Ty.Ptr (.Ref .Immutable pointee)).Wf T pc.env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog) (hunit_wf : unitTy.Wf T pc.env.prog)
    (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit))
    (hInnerPtr : pc.env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (pc.env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn pc.env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention)
    (hInnerRet : innerFn.locals.get innerFn.ret = some (.Ptr (.Ref .Immutable pointee)))
    (hAbi : checkAbiCompatibility (.Ptr (.Ref .Immutable pointee)) (.Ptr (.Ref .Immutable pointee)) = .ret true)
    (hInnerArgs : innerFn.args = []) :
    let entry := lazyHiSyncCacheEntry H flagName retBufName pointee p_target a InitRes N_vault
    staticInitLockInv T N_lock pc.env lockName caches ∗
      cacheCheckDerefProp T pc.env TermPost (.Ptr (.Ref .Immutable pointee))
        (lazyRefPromotedPred H p_target a N_vault) ∗
      lfn_spec pc TermPost innerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env entry 0)
          Post := fun _ ret_val => iprop(lazyRefPromotedPred H p_target a N_vault ret_val ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env entry fPub) } ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun _ ret_val => lazyRefPromotedPred H p_target a N_vault ret_val } :=
  lfn_spec_promotedCacheOuter_noDeps hwide pc TermPost N_lock func lockName caches
    (lazyHiSyncCacheEntry H flagName retBufName pointee p_target a InitRes N_vault)
    innerFnName innerFn retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf hmem hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs

/-- Ready-to-compose inner `lfn_spec` for a `HiSync`-backed lazy `&'static T` initializer:
    the inner body (`Hbody`) initializes `p_target` to `H.ownHiPlace γt p_target a v` (using
    `NaPool γt F` with `↑syncN ⊆ F`, or `NaPool γt ⊤`) and writes `.Ptr p_target.ptr` to `ret_ptr`;
    this combinator automatically runs `lazyHiSyncPayload_alloc` to pack `#Hspine` + `Hcore` vault
    into `lazyHiSyncPayload H p_target a N_vault` and closes `lfn_spec` for `innerFn`! -/
theorem promotedCache_lazyHiSync_inner_lfn_spec (hwide : Target.WidePtrWf T)
    (TermPost : TerminationInfo → IProp GF)
    (N_lock N_vault : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF))
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (flagName retBufName : GlobalName) (pointee : PointeeInfo)
    (p_target : MrPlace) (a : H.HiTy) (InitRes : IProp GF)
    (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName)
    (hwf : PromotedCacheInnerWf func flagName retBufName (.Ptr (.Ref .Immutable pointee))
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hmem : lazyHiSyncCacheEntry H flagName retBufName pointee p_target a InitRes N_vault ∈ caches)
    (hret_wf : (Ty.Ptr (.Ref .Immutable pointee)).Wf T pc.env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog) (hunit_wf : unitTy.Wf T pc.env.prog)
    (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (Hbody : ∀ (γt : LLBCThreadId) (F : CoPset),
      ⊢@{IProp GF} □ ∀ (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
        (caller_fr fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
        (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
        (up : SpecList (ThinPointer (BasicProvenance Unit)))
        (rid : AllocId) (rsz : Size) (ral : Align)
        (exits : BbName → Thread (BasicMem T) → IProp GF),
        ⌜fr.func = func ∧ fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
          fr.next_block = innerStartBb ∧ fr.next_stmt = 0 ∧ fr.extra = () ∧
          fr.locals = ⟨[(retLocal, ret_ptr)]⟩ ∧ ret_ptr.provenance = some (rid, ()) ∧
          0 < ret_ptr.addr ∧ ral.isAligned ret_ptr.addr = true ∧
          (Ty.Ptr (.Ref .Immutable pointee)).layout? T = some (.Sized rsz ral)⌝ -∗
        staticInitLockInv T N_lock pc.env lockName caches -∗ InitRes -∗ NaPool γt F -∗
        live_frame_ret_pts T pc.env fr ret_ptr (.Ptr (.Ref .Immutable pointee)) -∗
        (∀ (fr' : StackFrame (BasicMem T)) (v : LLBCVal),
          ⌜fr'.func = func ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
            fr'.next_block = storeRetBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
            fr'.locals = ⟨[(retLocal, ret_ptr)]⟩⌝ ∗
          stackSlotTok T rid .Stack ret_ptr.addr rsz ral ∗
          live_place_pts T pc.env (cachePlace ret_ptr) (.own 1) (.Ptr p_target.ptr) (.Ptr (.Ref .Immutable pointee)) ∗
          H.ownHiPlace γt p_target a v ∗ NaPool γt F -∗
          exits storeRetBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up }) -∗
        cfg_region_wp pc.env TermPost tid exits
          { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up }) :
    let entry := lazyHiSyncCacheEntry H flagName retBufName pointee p_target a InitRes N_vault
    staticInitLockInv T N_lock pc.env lockName caches ∗
      cacheCheckDerefProp T pc.env TermPost (.Ptr (.Ref .Immutable pointee))
        (lazyRefPromotedPred H p_target a N_vault) ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env entry 0)
          Post := fun _ ret_val => iprop(lazyRefPromotedPred H p_target a N_vault ret_val ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env entry fPub) } := by
  intro entry
  iintro ⟨#Hinv, #Hderef⟩
  iapply (lfn_spec_promotedCacheInner_fresh hwide pc TermPost N_lock func lockName caches entry
    retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
    hwf hmem hret_wf hu8_wf hunit_wf hLocalsValid hmax1)
  isplitr; · iexact Hinv
  isplitr; · iexact Hderef
  iintro %γt %F
  unfold livePromotedCacheInnerBody
  ihave #Hb := Hbody γt F
  imodintro
  iintro %tid %callers %caller_fr %fr %nb %ub %crp %rp %up %rid %rsz %ral %exits %hp #Hinv' Hinit Hpool Hret Hk
  iapply (cfg_region_wp_fupd_exits pc.env TermPost tid exits)
  iapply Hb $$ %tid %callers %caller_fr %fr %nb %ub %crp %rp %up %rid %rsz %ral
    %(fun bb th' => iprop(|={⊤}=> exits bb th'))
    [] [Hinv'] [Hinit] [Hpool] [Hret] [Hk]
  · ipureintro; exact hp
  · iexact Hinv'
  · iexact Hinit
  · iexact Hpool
  · iexact Hret
  · iintro %fr' %v ⟨%hp', Htok, Hpts, Hown, Hpool'⟩
    imod (lazyHiSyncPayload_alloc H p_target a N_vault ⊤ F γt v CoPset.subseteq_top)
      $$ [Hown Hpool'] with ⟨#Hpay, Hpool''⟩
    · isplitl [Hown]; · iexact Hown
      iexact Hpool'
    imodintro
    iapply Hk
    isplitr; · ipureintro; exact hp'
    isplitl [Htok]; · iexact Htok
    isplitl [Hpts]; · iexact Hpts
    isplitr
    · dsimp only [entry, lazyHiSyncCacheEntry, lazyRefPromotedPred]
      isplitr; · ipureintro; rfl
      iexact Hpay
    · iexact Hpool''

/-- Fast-path lock-free `AtomicLoad` WP rule for a `HiSync`-backed lazy entry `e ∈ caches`.
    When `flag = 2`, extracts `▷ ⌜v = .Ptr p_target.ptr⌝ ∗ ▷ lazyHiSyncPayload H p_target a N_vault`
    alongside `global_ro_pts` and `val_valid`. -/
theorem promotedCache_lazyHiSync_atomicLoad_unlocked
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T))
    (N_lock N_vault : Namespace) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF))
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (flagName retBufName : GlobalName) (pointee : PointeeInfo)
    (p_target : MrPlace) (a : H.HiTy) (InitRes : IProp GF)
    (flagPtr : ThinPointer (BasicProvenance Unit))
    (hmem : lazyHiSyncCacheEntry H flagName retBufName pointee p_target a InitRes N_vault ∈ caches)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : pc.env.global_ptrs.get flagName = some flagPtr) :
    staticInitLockInv T N_lock pc.env lockName caches ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang pc.env .AtomicLoad
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy)] (.Int cacheU8IntTy)).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ∃ f : Int,
          ⌜res = (.Int f, self) ∧ (f = 0 ∨ f = 1 ∨ f = 2)⌝ ∗
          (⌜f = 2⌝ -∗
            ∃ retBufPtr v,
              ⌜pc.env.global_ptrs.get retBufName = some retBufPtr ∧
                SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
              global_ro_pts T pc.env retBufName (cachePlace retBufPtr) v
                (.Ptr (.Ref .Immutable pointee)) ∗
              val_valid T pc.env v (.Ptr (.Ref .Immutable pointee)) ∗
              ▷ ⌜v = .Ptr p_target.ptr⌝ ∗
              ▷ lazyHiSyncPayload H p_target a N_vault) }} := by
  iintro #Hinv
  ihave Hld := staticInitLock_atomicLoad_flag_unlocked SpawnOblig TermPost tid self pc.env
    N_lock lockName caches (lazyHiSyncCacheEntry H flagName retBufName pointee p_target a InitRes N_vault)
    flagPtr hmem hmax1 hgetF $$ Hinv
  iapply wpi_wand $$ Hld
  iintro %res ⟨%f, %hf, Hpub⟩
  iexists f
  isplitr; · ipureintro; exact hf
  iintro %hf2
  icases Hpub $$ [] with ⟨%retBufPtr, %v, %hbuf, #Hro, #Hv, HP⟩
  · ipureintro; exact hf2
  have hpeq : ▷ lazyRefPromotedPred H p_target a N_vault v ⊢@{IProp GF}
      ▷ ⌜v = .Ptr p_target.ptr⌝ ∗ ▷ lazyHiSyncPayload H p_target a N_vault := by
    unfold lazyRefPromotedPred; exact later_sep.1
  icases hpeq $$ HP with ⟨Hveq, #Hpay⟩
  iexists retBufPtr, v
  isplitr; · ipureintro; exact hbuf
  isplitr; · iexact Hro
  isplitr; · iexact Hv
  isplitl [Hveq]; · iexact Hveq
  iexact Hpay

/-- Compose a lazy `&'static T` `PromotedCacheOuter` call with `lazyHiSyncPayload_mint_shrHiPlace`:
    wrapping the outer `lfn_spec` postcondition so any thread `γt` can immediately mint
    `∃ q w u, H.shrHiPlace γt q p_target a w u` in `|={⊤}=>` (in 0 steps!) upon return. -/
theorem promotedCache_lazyHiSync_outer_mint_shrHiPlace (hwide : Target.WidePtrWf T)
    (TermPost : TerminationInfo → IProp GF)
    (N_lock N_vault : Namespace) (func innerFn : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF))
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (flagName retBufName : GlobalName) (pointee : PointeeInfo)
    (p_target : MrPlace) (a : H.HiTy) (InitRes : IProp GF)
    (innerFnName : FnName) (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName flagName retBufName (.Ptr (.Ref .Immutable pointee))
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [flagName])
    (hmem : lazyHiSyncCacheEntry H flagName retBufName pointee p_target a InitRes N_vault ∈ caches)
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : (Ty.Ptr (.Ref .Immutable pointee)).Wf T pc.env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog) (hunit_wf : unitTy.Wf T pc.env.prog)
    (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit))
    (hInnerPtr : pc.env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (pc.env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn pc.env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention)
    (hInnerRet : innerFn.locals.get innerFn.ret = some (.Ptr (.Ref .Immutable pointee)))
    (hAbi : checkAbiCompatibility (.Ptr (.Ref .Immutable pointee)) (.Ptr (.Ref .Immutable pointee)) = .ret true)
    (hInnerArgs : innerFn.args = []) :
    let entry := lazyHiSyncCacheEntry H flagName retBufName pointee p_target a InitRes N_vault
    staticInitLockInv T N_lock pc.env lockName caches ∗
      cacheCheckDerefProp T pc.env TermPost (.Ptr (.Ref .Immutable pointee))
        (lazyRefPromotedPred H p_target a N_vault) ∗
      lfn_spec pc TermPost innerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env entry 0)
          Post := fun _ ret_val => iprop(lazyRefPromotedPred H p_target a N_vault ret_val ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env entry fPub) } ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun γt ret_val =>
            iprop(⌜ret_val = .Ptr p_target.ptr⌝ ∗
              |={⊤}=> ∃ (q : Qp) (w : H.ShrWit) (u : LLBCVal), H.shrHiPlace γt q p_target a w u) } := by
  intro entry
  iintro Hpre
  ihave #Houter := promotedCache_lazyHiSync_outer_lfn_spec hwide TermPost N_lock N_vault
    func innerFn lockName caches H flagName retBufName pointee p_target a InitRes
    innerFnName retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf hmem hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs $$ Hpre
  have hmono :
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun _ ret_val => lazyRefPromotedPred H p_target a N_vault ret_val } ⊢@{IProp GF}
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun γt ret_val =>
            iprop(⌜ret_val = .Ptr p_target.ptr⌝ ∗
              |={⊤}=> ∃ (q : Qp) (w : H.ShrWit) (u : LLBCVal), H.shrHiPlace γt q p_target a w u) } := by
    refine lfn_spec_mono pc TermPost func _ _ (fun _ _ => .rfl) fun γt rv => ?_
    unfold lazyRefPromotedPred
    iintro ⟨%hrv, #Hpay⟩
    isplitr; · ipureintro; exact hrv
    iapply (lazyHiSyncPayload_mint_shrHiPlace H p_target a N_vault γt)
    iexact Hpay
  iapply hmono
  iexact Houter

/-- Ready-to-compose outer `lfn_spec` for a `[HiCopy H] [HiSend H]` lazy/promoted constant
    returned by value, transporting `H.hiOwnVal γt₀ a ret_val` to the caller's thread `γt`! -/
theorem promotedCache_lazyCopy_outer_lfn_spec (hwide : Target.WidePtrWf T)
    (TermPost : TerminationInfo → IProp GF)
    (N_lock : Namespace) (func innerFn : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF))
    (H : HiTyRel T GF Eff pc) [HiCopy H] [HiSend H]
    (flagName retBufName : GlobalName) (γt₀ : LLBCThreadId) (a : H.HiTy) (InitRes : IProp GF)
    (innerFnName : FnName) (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName flagName retBufName H.semInterp.resolvedTy.ty
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [flagName])
    (hmem : lazyCopyCacheEntry H flagName retBufName γt₀ a InitRes ∈ caches)
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : H.semInterp.resolvedTy.ty.Wf T pc.env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog) (hunit_wf : unitTy.Wf T pc.env.prog)
    (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hNoSafe : H.semInterp.resolvedTy.ty.hasNoSafePtrs = true)
    (innerFnPtr : ThinPointer (BasicProvenance Unit))
    (hInnerPtr : pc.env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (pc.env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn pc.env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention)
    (hInnerRet : innerFn.locals.get innerFn.ret = some H.semInterp.resolvedTy.ty)
    (hAbi : checkAbiCompatibility H.semInterp.resolvedTy.ty H.semInterp.resolvedTy.ty = .ret true)
    (hInnerArgs : innerFn.args = []) :
    let entry := lazyCopyCacheEntry H flagName retBufName γt₀ a InitRes
    staticInitLockInv T N_lock pc.env lockName caches ∗
      lfn_spec pc TermPost innerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env entry 0)
          Post := fun _ ret_val => iprop(lazyCopyPromotedPred H γt₀ a ret_val ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env entry fPub) } ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun γt ret_val => H.hiOwnVal γt a ret_val } := by
  intro entry
  iintro Hpre
  ihave #Houter := lfn_spec_promotedCacheOuter_noDeps_noSafePtrs hwide pc TermPost N_lock
    func lockName caches entry innerFnName innerFn retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf hmem hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1 hNoSafe
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs $$ Hpre
  have hmono :
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun _ ret_val => lazyCopyPromotedPred H γt₀ a ret_val } ⊢@{IProp GF}
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun γt ret_val => H.hiOwnVal γt a ret_val } :=
    lfn_spec_mono pc TermPost func _ _ (fun _ _ => .rfl) fun γt rv =>
      lazyCopyPromotedPred_to_thread H γt₀ γt a rv
  iapply hmono
  iexact Houter

end LazyInitializerWPRules

/-! ## Section 6: Structural Sanity Checks -/

section SanityChecks

example (cfg : PromotedCache4Cfg) :
    (cfg.requiredGlobals X86_64).length = 10 := rfl

example {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (N : Namespace) (env : GlobalEnv (BasicMem X86_64)) (cfg : PromotedCache4Cfg) :
    Persistent (PROP := IProp GF) (promotedCache4Inv X86_64 N env cfg) :=
  inferInstance

example {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H : HiTyRel T GF Eff pc) [HiSync H]
    (p_ret : MrPlace) (a : H.HiTy) (N : Namespace) :
    Persistent (PROP := IProp GF) (lazyHiSyncPayload H p_ret a N) :=
  inferInstance

end SanityChecks

end Aeneas.Stdlib
