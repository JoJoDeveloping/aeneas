/-
  Wave-3A `'static` Global Environment (`Aeneas.IrisWP.StaticGlobals`).

  Implements `M46`: the unified `'static` global registry and invariant (`StaticGlobalEnv T GF Eff pc`)
  for both compile-time byte-literal globals (`g.bytes = some bs`, including unsized `[u8]`/`str`
  globals with pointer metadata `meta?` and relocation-bearing globals `g.relocations ≠ []`) and
  lazy-initializer statics / promoted constants (`g.initFun? = some fid`), together with optional
  crate-level `PromotedCache4Cfg` (`LAYOUT`, `ZST`, `isize::MAX`, `usize::MAX`) for stdlib `Box`/`Vec` shims.

  Design summary (§5.2.5):
  - `'static` region abstractions are out of scope; globals mint read-only shared loans tracked
    in `SymState.staticLoans : Std.ExtTreeMap LLBC.Loan SymTy compare`.
  - **Literal `HiSync` statics**: allocated at startup (`|={⊤}=>`) before any machine step via
    `H.hi_share_hiPlace` + `lazyHiSyncPayload_alloc` (`PromotedCache4.lean`), factoring
    `H.shrHiPlace` into `#Hspine` + `inv vaultN (∃ q_rem, Hcore q_rem)` (`Timeless`).
    Any thread `γt` accesses a literal static in **0 steps** (`|={⊤}=>` with **0 `▷` laters**) via
    `StaticGlobalEnv.access_literal`. Unsized `[u8]`/`str` literal globals carry
    `meta? := some (.ElementCount (Int.ofNat N))` so `place := { ptr := ptr.widen meta?, aligned := true }`
    matches `SlicePlacePure` (`[P1-1]`). Startup extraction uses `matchStaticGlobals` (`staticGlobEntryEq`)
    to preserve `g.relocations` (`[P1-2]`).
  - **Lazy initializer statics / promoted constants**: backed by `promotedCacheNInv` +
    `lazyHiSyncEntryHi` (`PromotedCache4.lean`), accessed via `StaticGlobalEnv.access_lazy`
    (wrapping `promotedCache_lazyHiSync_outer_mint_shrHiPlace`) and `StaticGlobalEnv.access_lazy_atomicLoad`.
  - **`PromotedCache4Cfg`**: shares the crate `STATIC_INIT_LOCK` inside `StaticGlobalEnv.inv`
    (`promotedCache4_extend_alloc_exact` / `promotedCache4Inv`).

  Sections:
  1. Namespaces (`⊆ syncN`), Relocation-Preserving `matchStaticGlobals`, & Low-Level Helpers
  2. `StaticGlobalEntry` & `StaticGlobalEnv` Definitions, Lookups, & Persistent `inv`
  3. Startup Allocation (`alloc_literals`, `alloc_literals_and_prom4`, `alloc_all`) & `decode` Helpers
  4. 0-Step Literal Global Access (`access_literal`, `eval_literal_place`)
  5. Lazy Global & `PromotedCache4` Access Bridges (`access_lazy`, `access_lazy_inner`, `prom4_*`)
  6. `SymState.staticLoans` Coherence (`StaticLoansWf`)
  7. Structural Sanity Checks
-/
import Proofs.Aeneas.Stdlib.PromotedCache4
import Proofs.Aeneas.Sym.Syntax

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.ITree _root_.Aeneas.Stdlib _root_.Aeneas.Sym

/-! ## Section 1: Namespaces & Low-Level Helpers -/

section NamespacesAndHelpers

/-- Root Iris invariant namespace for `'static` global vaults and `STATIC_INIT_LOCK` (under `libSyncN ⊆ syncN`). -/
def staticN : Namespace := libSyncN .@ "static"

/-- Default Iris invariant namespace for the crate's `STATIC_INIT_LOCK` in `StaticGlobalEnv`. -/
def staticLockN : Namespace := staticN .@ "lock"

/-- Per-global Iris invariant namespace for a literal static global's `Timeless` `Hcore` vault. -/
def staticLitN (gid : MiniRust.LLBC.GlobalDeclId) : Namespace := (staticN .@ "lit") .@ gid

/-- Per-global Iris invariant namespace for a lazy static global's `Timeless` `Hcore` vault. -/
def staticLazyN (gid : MiniRust.LLBC.GlobalDeclId) : Namespace := (staticN .@ "lazy") .@ gid

/-- Default Iris invariant namespace for standalone `PromotedCache4Cfg`. -/
def staticProm4N : Namespace := staticN .@ "prom4"

private theorem coPset_disjoint_mono_left {E₁ E₂ E₃ : CoPset}
    (hsub : E₁ ⊆ E₂) (hdisj : E₂ ## E₃) : E₁ ## E₃ :=
  LawfulSet.disjoint_subset_left hsub hdisj

private theorem coPset_disjoint_mono_both {E₁ E₂ E₃ E₄ : CoPset}
    (h1 : E₁ ⊆ E₂) (h2 : E₃ ⊆ E₄) (hdisj : E₂ ## E₄) : E₁ ## E₃ :=
  LawfulSet.disjoint_subset_right h2 (LawfulSet.disjoint_subset_left h1 hdisj)

theorem staticN_sub_libSyncN : (↑staticN : CoPset) ⊆ (↑libSyncN : CoPset) :=
  nclose_subseteq _ _

theorem staticN_sub_syncN : (↑staticN : CoPset) ⊆ (↑syncN : CoPset) :=
  CoPset.subseteq_trans staticN_sub_libSyncN libSyncN_sub_syncN

theorem staticN_disj_unsyncN : staticN ## unsyncN :=
  coPset_disjoint_mono_left staticN_sub_libSyncN libSyncN_disj_unsyncN

theorem staticLockN_sub_staticN : (↑staticLockN : CoPset) ⊆ (↑staticN : CoPset) :=
  nclose_subseteq _ _

theorem staticLitN_sub_staticN (gid : MiniRust.LLBC.GlobalDeclId) :
    (↑(staticLitN gid) : CoPset) ⊆ (↑staticN : CoPset) :=
  CoPset.subseteq_trans (nclose_subseteq (staticN .@ "lit") gid) (nclose_subseteq staticN "lit")

theorem staticLazyN_sub_staticN (gid : MiniRust.LLBC.GlobalDeclId) :
    (↑(staticLazyN gid) : CoPset) ⊆ (↑staticN : CoPset) :=
  CoPset.subseteq_trans (nclose_subseteq (staticN .@ "lazy") gid) (nclose_subseteq staticN "lazy")

theorem staticProm4N_sub_staticN : (↑staticProm4N : CoPset) ⊆ (↑staticN : CoPset) :=
  nclose_subseteq _ _

theorem staticLockN_sub_syncN : (↑staticLockN : CoPset) ⊆ (↑syncN : CoPset) :=
  CoPset.subseteq_trans staticLockN_sub_staticN staticN_sub_syncN

theorem staticLitN_sub_syncN (gid : MiniRust.LLBC.GlobalDeclId) :
    (↑(staticLitN gid) : CoPset) ⊆ (↑syncN : CoPset) :=
  CoPset.subseteq_trans (staticLitN_sub_staticN gid) staticN_sub_syncN

theorem staticLazyN_sub_syncN (gid : MiniRust.LLBC.GlobalDeclId) :
    (↑(staticLazyN gid) : CoPset) ⊆ (↑syncN : CoPset) :=
  CoPset.subseteq_trans (staticLazyN_sub_staticN gid) staticN_sub_syncN

theorem staticProm4N_sub_syncN : (↑staticProm4N : CoPset) ⊆ (↑syncN : CoPset) :=
  CoPset.subseteq_trans staticProm4N_sub_staticN staticN_sub_syncN

theorem staticLitN_disj_of_ne {gid₁ gid₂ : MiniRust.LLBC.GlobalDeclId} (hne : gid₁ ≠ gid₂) :
    staticLitN gid₁ ## staticLitN gid₂ :=
  ndot_ne_disjoint (staticN .@ "lit") hne

theorem staticLazyN_disj_of_ne {gid₁ gid₂ : MiniRust.LLBC.GlobalDeclId} (hne : gid₁ ≠ gid₂) :
    staticLazyN gid₁ ## staticLazyN gid₂ :=
  ndot_ne_disjoint (staticN .@ "lazy") hne

theorem staticLitN_disj_staticLockN (gid : MiniRust.LLBC.GlobalDeclId) :
    staticLitN gid ## staticLockN := by
  have h1 : (staticN .@ "lit") ## staticLockN := ndot_ne_disjoint staticN (by decide)
  exact coPset_disjoint_mono_left (nclose_subseteq (staticN .@ "lit") gid) h1

theorem staticLazyN_disj_staticLockN (gid : MiniRust.LLBC.GlobalDeclId) :
    staticLazyN gid ## staticLockN := by
  have h1 : (staticN .@ "lazy") ## staticLockN := ndot_ne_disjoint staticN (by decide)
  exact coPset_disjoint_mono_left (nclose_subseteq (staticN .@ "lazy") gid) h1

theorem staticLitN_disj_staticLazyN (gid₁ gid₂ : MiniRust.LLBC.GlobalDeclId) :
    staticLitN gid₁ ## staticLazyN gid₂ := by
  have h1 : (staticN .@ "lit") ## (staticN .@ "lazy") := ndot_ne_disjoint staticN (by decide)
  exact coPset_disjoint_mono_both (nclose_subseteq (staticN .@ "lit") gid₁)
    (nclose_subseteq (staticN .@ "lazy") gid₂) h1

theorem staticN_disj_lazyHiVaultN : staticN ## lazyHiVaultN :=
  ndot_ne_disjoint libSyncN (by decide)

theorem staticLitN_disj_lazyHiVaultN (gid : MiniRust.LLBC.GlobalDeclId) :
    staticLitN gid ## lazyHiVaultN :=
  coPset_disjoint_mono_left (staticLitN_sub_staticN gid) staticN_disj_lazyHiVaultN

theorem staticLazyN_disj_lazyHiVaultN (gid : MiniRust.LLBC.GlobalDeclId) :
    staticLazyN gid ## lazyHiVaultN :=
  coPset_disjoint_mono_left (staticLazyN_sub_staticN gid) staticN_disj_lazyHiVaultN

theorem staticLockN_disj_lazyHiVaultN : staticLockN ## lazyHiVaultN :=
  coPset_disjoint_mono_left staticLockN_sub_staticN staticN_disj_lazyHiVaultN

theorem staticLitN_disj_unsyncN (gid : MiniRust.LLBC.GlobalDeclId) :
    staticLitN gid ## unsyncN :=
  coPset_disjoint_mono_left (staticLitN_sub_staticN gid) staticN_disj_unsyncN

theorem staticLazyN_disj_unsyncN (gid : MiniRust.LLBC.GlobalDeclId) :
    staticLazyN gid ## unsyncN :=
  coPset_disjoint_mono_left (staticLazyN_sub_staticN gid) staticN_disj_unsyncN

theorem staticLockN_disj_unsyncN : staticLockN ## unsyncN :=
  coPset_disjoint_mono_left staticLockN_sub_staticN staticN_disj_unsyncN

theorem inv_coPset_sub_top_sg (N : Namespace) : (↑N : CoPset) ⊆ (⊤ : CoPset) := by
  intro _ _; exact CoPset.mem_full

private instance : LawfulBEq Relocation where
  rfl {x} := by rcases x with ⟨n, o⟩; change (n == n && o == o) = true; simp
  eq_of_beq {x y} h := by
    rcases x with ⟨n1, o1⟩; rcases y with ⟨n2, o2⟩
    change (n1 == n2 && o1 == o2) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]

/-- Decidable syntactic equality on `(GlobalName × Global)` pairs preserving relocations
    (`static REF_X: &'static u32 = &X`, `static S: &'static str = "hi"`, `[P1-2]`). -/
def staticGlobEntryEq (a b : GlobalName × Global) : Bool :=
  a.1 == b.1 && a.2.bytes == b.2.bytes &&
    a.2.relocations == b.2.relocations && a.2.align == b.2.align

theorem staticGlobEntryEq_eq {a b : GlobalName × Global}
    (h : staticGlobEntryEq a b = true) : a = b := by
  rcases a with ⟨an, ab, ar, aa⟩
  rcases b with ⟨bn, bb, br, ba⟩
  simp only [staticGlobEntryEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  rfl

theorem staticGlobEntryEq_refl (a : GlobalName × Global) : staticGlobEntryEq a a = true := by
  rcases a with ⟨an, ab, ar, aa⟩
  simp [staticGlobEntryEq]

theorem staticGlobEntryEq_of_globEntryEq {a b : GlobalName × Global}
    (h : globEntryEq a b = true) : staticGlobEntryEq a b = true := by
  rw [globEntryEq_eq h]
  exact staticGlobEntryEq_refl b

theorem staticGlobEntryEq_eq_globEntryEq_of_noReloc (a b : GlobalName × Global)
    (hrel : b.2.relocations = []) : staticGlobEntryEq a b = globEntryEq a b := by
  cases h : globEntryEq a b with
  | true => exact staticGlobEntryEq_of_globEntryEq h
  | false =>
    cases hs : staticGlobEntryEq a b with
    | false => rfl
    | true =>
      have heq := staticGlobEntryEq_eq hs
      rw [heq] at h
      rw [globEntryEq_refl_of_noReloc hrel] at h
      cases h

/-- Decidable check that every required global entry in `reqs` (including relocation-bearing
    static globals) appears distinctly in `entries` (`[P1-2]`). -/
def matchStaticGlobals (entries reqs : List (GlobalName × Global)) : Bool :=
  match reqs with
  | [] => true
  | r :: rs =>
      entries.any (staticGlobEntryEq · r) &&
        matchStaticGlobals (entries.filter (!staticGlobEntryEq · r)) rs

/-- Remaining global entries after removing `reqs` in `matchStaticGlobals` order (`[P1-2]`). -/
def remainingStaticGlobals (entries reqs : List (GlobalName × Global)) :
    List (GlobalName × Global) :=
  match reqs with
  | [] => entries
  | r :: rs => remainingStaticGlobals (entries.filter (!staticGlobEntryEq · r)) rs

theorem matchStaticGlobals_append (entries reqs₁ reqs₂ : List (GlobalName × Global)) :
    matchStaticGlobals entries (reqs₁ ++ reqs₂) =
      (matchStaticGlobals entries reqs₁ &&
        matchStaticGlobals (remainingStaticGlobals entries reqs₁) reqs₂) := by
  induction reqs₁ generalizing entries with
  | nil => simp [matchStaticGlobals, remainingStaticGlobals]
  | cons r rs ih =>
    simp only [List.cons_append, matchStaticGlobals, remainingStaticGlobals, Bool.and_assoc]
    rw [ih]

theorem matchStaticGlobals_eq_matchRequiredGlobals_of_noReloc
    (entries reqs : List (GlobalName × Global))
    (hrel : ∀ r ∈ reqs, r.2.relocations = []) :
    matchStaticGlobals entries reqs = matchRequiredGlobals entries reqs := by
  induction reqs generalizing entries with
  | nil => rfl
  | cons r rs ih =>
    have hr : r.2.relocations = [] := hrel r (.head _)
    have hfun : (fun x => staticGlobEntryEq x r) = (fun x => globEntryEq x r) := by
      funext x; exact staticGlobEntryEq_eq_globEntryEq_of_noReloc x r hr
    have hfunNot : (fun x => !staticGlobEntryEq x r) = (fun x => !globEntryEq x r) := by
      funext x; simp [staticGlobEntryEq_eq_globEntryEq_of_noReloc x r hr]
    simp only [matchStaticGlobals, matchRequiredGlobals, hfun, hfunNot]
    rw [ih (entries.filter (!globEntryEq · r)) (fun r' hr' => hrel r' (.tail _ hr'))]

theorem remainingStaticGlobals_eq_remainingGlobals_of_noReloc
    (entries reqs : List (GlobalName × Global))
    (hrel : ∀ r ∈ reqs, r.2.relocations = []) :
    remainingStaticGlobals entries reqs = remainingGlobals entries reqs := by
  induction reqs generalizing entries with
  | nil => rfl
  | cons r rs ih =>
    have hr : r.2.relocations = [] := hrel r (.head _)
    have hfunNot : (fun x => !staticGlobEntryEq x r) = (fun x => !globEntryEq x r) := by
      funext x; simp [staticGlobEntryEq_eq_globEntryEq_of_noReloc x r hr]
    simp only [remainingStaticGlobals, remainingGlobals, hfunNot]
    exact ih (entries.filter (!globEntryEq · r)) (fun r' hr' => hrel r' (.tail _ hr'))

private theorem matchRequiredGlobals_noReloc :
    ∀ (entries reqs : List (GlobalName × Global)),
      matchRequiredGlobals entries reqs = true →
      ∀ r ∈ reqs, r.2.relocations = []
  | _, [], _, _, hr => by cases hr
  | entries, r :: rs, h, r', hr' => by
    simp only [matchRequiredGlobals, Bool.and_eq_true, List.any_eq_true] at h
    rcases h with ⟨⟨y, _, hy⟩, hrest⟩
    rcases List.mem_cons.mp hr' with rfl | hr''
    · have heq := globEntryEq_eq hy
      subst heq
      simp only [globEntryEq, Bool.and_eq_true, List.isEmpty_iff] at hy
      exact hy.1.1.2
    · exact matchRequiredGlobals_noReloc (entries.filter (!globEntryEq · r)) rs hrest r' hr''

theorem matchStaticGlobals_of_matchRequiredGlobals
    (entries reqs : List (GlobalName × Global))
    (h : matchRequiredGlobals entries reqs = true) :
    matchStaticGlobals entries reqs = true := by
  rw [matchStaticGlobals_eq_matchRequiredGlobals_of_noReloc entries reqs
    (matchRequiredGlobals_noReloc entries reqs h)]
  exact h

/-- Extract a single matching global entry `x` from `listSep Φ l` using `staticGlobEntryEq`. -/
theorem listSep_extract_staticGlob {GF : BundledGFunctors}
    (Φ : GlobalName × Global → IProp GF) :
    ∀ (l : List (GlobalName × Global)) (x : GlobalName × Global),
      (l.any (staticGlobEntryEq · x)) = true →
      listSep Φ l ⊢@{IProp GF} Φ x ∗ listSep Φ (l.filter (!staticGlobEntryEq · x))
  | [], _, h => by cases h
  | y :: ys, x, h => by
    dsimp only [listSep, List.filter]
    cases hyx : staticGlobEntryEq y x
    · have hys : (ys.any (staticGlobEntryEq · x)) = true := by
        simpa [List.any_cons, hyx] using h
      simp only [Bool.not_false]
      iintro ⟨Hy, Hys⟩
      icases listSep_extract_staticGlob Φ ys x hys $$ Hys with ⟨Hx, Hrest⟩
      dsimp only [listSep]
      isplitl [Hx]; · iexact Hx
      isplitl [Hy]; · iexact Hy
      iexact Hrest
    · rw [staticGlobEntryEq_eq hyx]
      simp only [Bool.not_true]
      iintro ⟨Hx, Hys⟩
      isplitl [Hx]; · iexact Hx
      clear h hyx
      istop
      induction ys with
      | nil => dsimp only [List.filter, listSep]; exact .rfl
      | cons z zs ih =>
        dsimp only [List.filter, listSep]
        cases staticGlobEntryEq z x
        · simp only [Bool.not_false, listSep]
          iintro ⟨Hz, Hzs⟩
          isplitl [Hz]; · iexact Hz
          iapply ih; iexact Hzs
        · simp only [Bool.not_true]
          iintro ⟨_, Hzs⟩
          iapply ih; iexact Hzs

/-- Extract an arbitrary list `reqs` of global initializers (including relocation-bearing
    static globals) from `listSep Φ entries`, preserving `listSep Φ (remainingStaticGlobals entries reqs)`. -/
theorem listSep_extract_requiredStaticGlobals {GF : BundledGFunctors}
    (Φ : GlobalName × Global → IProp GF) :
    ∀ (entries reqs : List (GlobalName × Global)),
      matchStaticGlobals entries reqs = true →
      listSep Φ entries ⊢@{IProp GF}
        listSep Φ reqs ∗ listSep Φ (remainingStaticGlobals entries reqs)
  | entries, [], _ => by
    dsimp only [listSep, remainingStaticGlobals]
    iintro H
    isplitr; · itrivial
    iexact H
  | entries, r :: rs, hmatch => by
    simp only [matchStaticGlobals, Bool.and_eq_true] at hmatch
    rcases hmatch with ⟨hany, hrest⟩
    dsimp only [listSep, remainingStaticGlobals]
    iintro Hentries
    icases listSep_extract_staticGlob Φ entries r hany $$ Hentries with ⟨Hr, Hfilt⟩
    icases listSep_extract_requiredStaticGlobals Φ (entries.filter (!staticGlobEntryEq · r)) rs hrest $$
        Hfilt with ⟨Hrs, Hrem⟩
    isplitl [Hr Hrs]
    · isplitl [Hr]; · iexact Hr
      iexact Hrs
    · iexact Hrem

private theorem specInt_inBounds_pos_raw_sg {x : Int} {signed : Signedness} {sz : Size}
    (h : SpecInt.inBounds x signed sz = true) : 0 < sz.raw := by
  unfold SpecInt.inBounds at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Size.isZero, beq_eq_false_iff_ne, ne_eq] at h
  exact Nat.pos_of_ne_zero h.1

private theorem specInt_inBounds_unsigned_iff_sg {x : Int} {sz : Size} (hpos : 0 < sz.raw) :
    SpecInt.inBounds x .Unsigned sz = true ↔
      0 ≤ x ∧ x < Int.ofNat (2 ^ (sz.raw * 8)) := by
  have hnz : sz.isZero = false := by
    simp only [Size.isZero, beq_eq_false_iff_ne, ne_eq]; omega
  have hmpos : (0 : Int) < Int.ofNat (2 ^ (sz.raw * 8)) :=
    Int.natCast_pos.mpr (Nat.two_pow_pos _)
  unfold SpecInt.inBounds SpecInt.bringInBounds
  simp only [hnz, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_iff_eq]
  constructor
  · intro h; rw [h]; exact ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x hmpos⟩
  · intro ⟨hge, hlt⟩; exact (Int.emod_eq_of_lt hge hlt).symm

theorem specInt_inBounds_unsigned_le_sg {x y : Int} {sz : Size}
    (h0 : 0 ≤ x) (hle : x ≤ y) (hy : SpecInt.inBounds y .Unsigned sz = true) :
    SpecInt.inBounds x .Unsigned sz = true := by
  have hpos : 0 < sz.raw := specInt_inBounds_pos_raw_sg hy
  obtain ⟨_, hlt⟩ := (specInt_inBounds_unsigned_iff_sg hpos).mp hy
  exact (specInt_inBounds_unsigned_iff_sg hpos).mpr ⟨h0, by omega⟩

private theorem initGlobalBytes_forIn_length_sg (T : Type) [Target T]
    (global_ptrs : SpecMap GlobalName (ThinPointer (BasicProvenance Unit)))
    (rels : List (Offset × Relocation))
    (init_bs bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (hloop : (forIn (m := PanicM) rels init_bs fun (p : Offset × Relocation) bytes => do
        let base ← global_ptrs.indexAtM p.2.name
        let ptr := base.wrappingOffset T p.2.offset.bytes
        let encoded_ptr ← encodePtr T ptr
        let bytes ← SpecList.writeSubsliceAtIndexM bytes p.1.bytes encoded_ptr
        Pure.pure (ForInStep.yield bytes)) = .ret bs) :
    bs.length = init_bs.length := by
  induction rels generalizing init_bs with
  | nil => cases hloop; rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, relocation⟩
    simp only [List.forIn_cons, bind_assoc] at hloop
    cases hb : global_ptrs.indexAtM relocation.name with
    | vis e k =>
      change ITree.bind (global_ptrs.indexAtM relocation.name) _ = _ at hloop
      rw [hb] at hloop; cases hloop
    | ret base =>
      change ITree.bind (global_ptrs.indexAtM relocation.name) _ = _ at hloop
      rw [hb] at hloop
      simp only [ITree.bind, Pure.pure, ITree.pure] at hloop
      cases he : encodePtr T (base.wrappingOffset T relocation.offset.bytes) with
      | vis e k =>
        change ITree.bind (encodePtr T _) _ = _ at hloop
        rw [he] at hloop; cases hloop
      | ret enc =>
        change ITree.bind (encodePtr T _) _ = _ at hloop
        rw [he] at hloop
        simp only [ITree.bind] at hloop
        cases hw : SpecList.writeSubsliceAtIndexM init_bs i.bytes enc with
        | vis e k =>
          change ITree.bind (SpecList.writeSubsliceAtIndexM init_bs i.bytes enc) _ = _ at hloop
          rw [hw] at hloop; cases hloop
        | ret next_bs =>
          change ITree.bind (SpecList.writeSubsliceAtIndexM init_bs i.bytes enc) _ = _ at hloop
          rw [hw] at hloop
          simp only [ITree.bind] at hloop
          have hlen1 := (_root_.MiniRust.writeSubsliceAtIndexM_spec init_bs enc next_bs i.bytes hw).2.2.2
          exact (ih next_bs hloop).trans hlen1

/-- Exact byte-length preservation for `initGlobalBytes`. -/
theorem initGlobalBytes_length_sg (T : Type) [Target T]
    (global_ptrs : SpecMap GlobalName (ThinPointer (BasicProvenance Unit)))
    (g : Global) (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (hinit : initGlobalBytes T global_ptrs g = .ret bs) :
    bs.length = g.bytes.length := by
  unfold initGlobalBytes at hinit
  change ITree.bind (forIn (m := PanicM) g.relocations (g.bytes.map fun b => match b with
      | some x => AbstractByte.Init x none
      | none => AbstractByte.Uninit) _) _ = _ at hinit
  cases hf : forIn (m := PanicM) g.relocations (g.bytes.map fun b => match b with
      | some x => AbstractByte.Init x none
      | none => AbstractByte.Uninit)
      (fun (p : Offset × Relocation) bytes => do
        let base ← global_ptrs.indexAtM p.2.name
        let ptr := base.wrappingOffset T p.2.offset.bytes
        let encoded_ptr ← encodePtr T ptr
        let bytes ← SpecList.writeSubsliceAtIndexM bytes p.1.bytes encoded_ptr
        Pure.pure (ForInStep.yield bytes)) with
  | vis e k => rw [hf] at hinit; cases hinit
  | ret bs' =>
    rw [hf] at hinit
    simp only [ITree.bind, Pure.pure, ITree.pure, ITree.ret.injEq] at hinit
    subst hinit
    exact (initGlobalBytes_forIn_length_sg T global_ptrs g.relocations _ bs' hf).trans (by simp)

/-- Unpack `global_init_res T pc.env (gName, g)` into `live_place_pts_raw T pc.env (cachePlace ptr) (.own 1) bs ty`
    when `ty.layout? T = some (.Sized sz al)` with `sz.bytesNat = g.bytes.length` and `al ≤ g.align`
    (preserving `alloc_alive id .Global sz (.own 1)` when `sz.bytesNat = 0`). -/
theorem global_init_res_to_live_place_pts_raw {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (env : GlobalEnv (BasicMem T))
    (gName : GlobalName) (g : Global) (ty : Ty) (sz : Size) (al : Align)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hsz : sz.bytesNat = g.bytes.length)
    (hal : al ≤ g.align) :
    global_init_res T env (gName, g) ⊢@{IProp GF}
      ∃ (ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId) (bs : SpecList _root_.LLBC.ByteVal),
        ⌜env.global_ptrs.get gName = some ptr ∧
          ptr.provenance = some (id, ()) ∧
          0 < ptr.addr ∧
          g.align.isAligned ptr.addr = true ∧
          al.isAligned ptr.addr = true ∧
          SpecInt.inBounds (ptr.addr + g.bytes.length) .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
          initGlobalBytes T env.global_ptrs g = .ret bs ∧
          bs.length = sz.bytesNat⌝ ∗
        alloc_info (T := T) id .Global ptr.addr sz g.align ∗
        live_place_pts_raw T env (cachePlace ptr) (.own 1) bs ty ∗
        (if sz.bytesNat = 0 then alloc_alive (T := T) id .Global sz (.own 1) else emp) := by
  unfold global_init_res
  iintro ⟨%ptr, %id, %bs, ⟨%hget, %hprov, %hpos, %hal_g, %hinb_end, %hinit⟩, #Hinfo, Halive, Hsl⟩
  have hlen : bs.length = g.bytes.length := initGlobalBytes_length_sg T env.global_ptrs g bs hinit
  have hlen_sz : bs.length = sz.bytesNat := hlen.trans hsz.symm
  have hsz_eq : (⟨g.bytes.length⟩ : Size) = sz := by
    cases sz with | mk r => simp only [Size.bytesNat] at hsz; rw [← hsz]
  have hal_ty : al.isAligned ptr.addr = true := Align.isAligned_of_le hal hal_g
  have hinb0 : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true :=
    specInt_inBounds_unsigned_le_sg (Int.le_of_lt hpos) (by omega) hinb_end
  have hlay_ret : ty.layout T = .ret (.Sized sz al) :=
    Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay
  have hp : (cachePlace ptr).aligned = true ∧
      (cachePlace ptr).ptr.thin_pointer.provenance = some (id, ()) ∧
      Size.ZERO.bytes = (cachePlace ptr).ptr.thin_pointer.addr - ptr.addr ∧
      ty.layout? T = some (.Sized sz al) ∧
      ty.layout T = .ret (.Sized sz al) ∧
      al.isAligned (cachePlace ptr).ptr.thin_pointer.addr = true ∧
      bs.length = sz.bytesNat := by
    refine ⟨rfl, ?_, ?_, hlay, hlay_ret, ?_, hlen_sz⟩
    · simpa [ThinPointer.widen] using hprov
    · simp [ThinPointer.widen, Size.ZERO, Size.bytes]
    · simpa [ThinPointer.widen] using hal_ty
  rw [hsz_eq]
  iexists ptr, id, bs
  isplitr
  · ipureintro; exact ⟨hget, hprov, hpos, hal_g, hal_ty, hinb_end, hinb0, hinit, hlen_sz⟩
  isplitr; · iexact Hinfo
  by_cases hz : sz.bytesNat = 0
  · have hbs : bs = [] := List.length_eq_zero_iff.mp (hlen_sz.trans hz)
    subst hbs
    isplitl []
    · unfold live_place_pts_raw
      iexists id, .Global, ptr.addr, sz, g.align, Size.ZERO, sz, al
      isplitr; · ipureintro; exact hp
      isplitr; · iexact Hinfo
      iapply (live_slice_pts_nil id Size.ZERO (.own 1)).mpr; itrivial
    · simp only [hz, ↓reduceIte]; iexact Halive
  · have hpos_sz : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    have hzero : alloc_slice_pts (T := T) (GF := GF) id Size.ZERO (.own 1) bs =
        alloc_slice_pts (T := T) (GF := GF) id ⟨0⟩ (.own 1) bs := by
      simp [Size.ZERO]
    ihave ⟨_, Hlive⟩ := (live_slice_pts_of_whole_alloc id .Global ptr.addr sz g.align (.own 1) bs
      hlen_sz hpos_sz).mp $$ [Halive Hsl]
    · isplitr; · iexact Hinfo
      isplitl [Halive]; · iexact Halive
      rw [hzero]; iexact Hsl
    isplitl [Hlive]
    · unfold live_place_pts_raw
      iexists id, .Global, ptr.addr, sz, g.align, Size.ZERO, sz, al
      isplitr; · ipureintro; exact hp
      isplitr; · iexact Hinfo
      iexact Hlive
    · simp only [hz, ↓reduceIte]; itrivial

end NamespacesAndHelpers

/-! ## Section 1b: Static Place-Inbounds & LoanPlaceBounds Predicates -/

section StaticPlaceBounds

/-- Pure non-wrapping, aligned, non-null address bounds for a sized place `p` of layout `(sz, al)`
    (matching `OwnStateSpecs.SizedPlaceAddrBounds`). -/
def StaticSizedPlaceAddrBounds (T : Type) [Target T] (p : MrPlace) (sz : Size) (al : Align) : Prop :=
  0 < p.ptr.thin_pointer.addr ∧
  al.isAligned p.ptr.thin_pointer.addr = true ∧
  SpecInt.inBounds (p.ptr.thin_pointer.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true

/-- Pure slice pointer and total-byte-size bounds (matching `OwnStateSpecs.SlicePlaceAddrBounds`). -/
def StaticSlicePlaceAddrBounds (T : Type) [Target T] (p : MrPlace) (elemSz : Size) (len : Nat) : Prop :=
  0 < p.ptr.thin_pointer.addr ∧
  SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
  SpecInt.inBounds (elemSz.bytes * Int.ofNat len) .Signed (Target.ptrSize T) = true ∧
  SpecInt.inBounds (p.ptr.thin_pointer.addr + elemSz.bytes * Int.ofNat len) .Unsigned (Target.ptrSize T) = true

/-- Persistent allocation-bounds witness for a slice place `p` (matching `OwnStateSpecs.SlicePlaceInbounds`). -/
noncomputable def StaticSlicePlaceInbounds (T : Type) [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (p : MrPlace) (elemSz : Size) : IProp GF :=
  match p.ptr.metadata with
  | some (.ElementCount cnt) =>
    iprop(⌜0 ≤ cnt ∧ StaticSlicePlaceAddrBounds T p elemSz cnt.toNat⌝ ∗
      live_place_inbounds T p ⟨cnt.toNat * elemSz.raw⟩)
  | _ => iprop(⌜False⌝)

instance instPersistentStaticSlicePlaceInbounds {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (p : MrPlace) (elemSz : Size) :
    Persistent (PROP := IProp GF) (StaticSlicePlaceInbounds T p elemSz) := by
  unfold StaticSlicePlaceInbounds
  cases p.ptr.metadata with
  | none => infer_instance
  | some md => cases md <;> infer_instance

/-- Persistent allocation-bounds witness for `p` at a raw MiniRust type `ty`
    (matching `OwnStateSpecs.PlaceInboundsForTy`). -/
noncomputable def StaticPlaceInboundsForTy (T : Type) [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (ty : Ty) (p : MrPlace) : IProp GF :=
  match ty.layout? T with
  | some (.Sized sz al) =>
    iprop(⌜StaticSizedPlaceAddrBounds T p sz al⌝ ∗ live_place_inbounds T p sz)
  | some (.Slice elemSz elemAl) =>
    iprop(⌜elemAl.isAligned p.ptr.thin_pointer.addr = true⌝ ∗ StaticSlicePlaceInbounds T p elemSz)
  | some (.TraitObject _) | some (.Tuple _ _) | none => iprop(emp)

instance instPersistentStaticPlaceInboundsForTy {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (ty : Ty) (p : MrPlace) :
    Persistent (PROP := IProp GF) (StaticPlaceInboundsForTy T ty p) := by
  unfold StaticPlaceInboundsForTy
  cases ty.layout? T with
  | none => infer_instance
  | some lay => cases lay <;> infer_instance

/-- Persistent allocation-bounds witness for `p` at `H`'s resolved MiniRust type
    (matching `OwnStateSpecs.PlaceInboundsFor`). -/
noncomputable def StaticPlaceInboundsFor {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H : HiTyRel T GF Eff pc) (p : MrPlace) : IProp GF :=
  StaticPlaceInboundsForTy T H.semInterp.resolvedTy.ty p

instance instPersistentStaticPlaceInboundsFor {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H : HiTyRel T GF Eff pc) (p : MrPlace) :
    Persistent (PROP := IProp GF) (StaticPlaceInboundsFor H p) := by
  unfold StaticPlaceInboundsFor; infer_instance

/-- Persistent place-bounds & alignment invariant mapping `loanTy? ℓ_phys = some ty_mr` and
    `(ℓ_phys ↦addr p)` to `⌜p.aligned = true⌝ ∗ StaticPlaceInboundsForTy T ty_mr p`
    (matching `OwnStateLedgerCore.LoanPlaceBounds`). -/
noncomputable def StaticLoanPlaceBounds (T : Type) [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] [LLBCBaseGS GF] (loanTy? : LLBC.Loan → Option Ty) : IProp GF :=
  iprop(□ ∀ (ℓ_phys : LLBC.Loan) (ty_mr : Ty) (p : MrPlace),
    ⌜loanTy? ℓ_phys = some ty_mr⌝ -∗
    (ℓ_phys ↦addr p) -∗
    (⌜p.aligned = true⌝ ∗ StaticPlaceInboundsForTy T ty_mr p))

instance instPersistentStaticLoanPlaceBounds {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] [LLBCBaseGS GF] (loanTy? : LLBC.Loan → Option Ty) :
    Persistent (PROP := IProp GF) (StaticLoanPlaceBounds T loanTy?) := by
  unfold StaticLoanPlaceBounds; infer_instance

end StaticPlaceBounds

/-! ## Section 2: `StaticGlobalEntry` & `StaticGlobalEnv` -/

section StaticGlobalEnvDefs

/-- Storage & initialization mode for a `'static` global registered in `StaticGlobalEnv`:
    - `literal`: compile-time initialized global (`g.bytes = some bs`), backed directly by
      `lazyHiSyncPayload` allocated at startup (`|={⊤}=>`, 0 `▷` laters).
    - `lazy`: lazy initializer global or promoted constant (`g.initFun? = some fid`), backed by
      `promotedCacheNInv` + `lazyHiSyncEntryHi`. -/
inductive StaticGlobalBacking (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) where
  | literal (gName : GlobalName) (vaultN : Namespace := staticN .@ "lit")
  | lazy
      (flagName   : GlobalName)
      (retBufName : GlobalName)
      (pointee    : PointeeInfo)
      (hlay_pt    : pointee.layout.metaKind = .None)
      (InitRes    : IProp GF)
      (vaultN     : Namespace := staticN .@ "lazy")

/-- Registered `'static` global entry in `StaticGlobalEnv`.
    `'static` region abstractions are out of scope: globals mint persistent read-only shared
    loans (`staticLoan ↦addr place`) paired with `[HiSync H]` fractional shared place ownership.
    Thin sized globals have `meta? = none`; unsized `[u8]`/`str` string-literal globals carry
    `meta? = some (.ElementCount (Int.ofNat N))` (`[P1-1]`). -/
structure StaticGlobalEntry (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 1 where
  gid        : MiniRust.LLBC.GlobalDeclId
  symTy      : Aeneas.Sym.SymTy
  H          : HiTyRel T GF Eff pc
  [hiSync    : HiSync H]
  hiVal      : H.HiTy
  place      : MrPlace
  staticLoan : LLBC.Loan
  backing    : StaticGlobalBacking T GF Eff pc
  meta?      : Option (PointerMeta (BasicProvenance Unit)) := none

attribute [instance] StaticGlobalEntry.hiSync

namespace StaticGlobalEntry

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

def isLiteral (e : StaticGlobalEntry T GF Eff pc) : Bool :=
  match e.backing with
  | .literal _ _ => true
  | .lazy _ _ _ _ _ _ => false

def isLazy (e : StaticGlobalEntry T GF Eff pc) : Bool :=
  !e.isLiteral

def gName? (e : StaticGlobalEntry T GF Eff pc) : Option GlobalName :=
  match e.backing with
  | .literal gName _ => some gName
  | .lazy _ _ _ _ _ _ => none

def vaultN (e : StaticGlobalEntry T GF Eff pc) : Namespace :=
  match e.backing with
  | .literal _ vN => vN
  | .lazy _ _ _ _ _ vN => vN

/-- Convert a `.lazy` global entry into a `PromotedEntryHi` for `promotedCacheNInv`. -/
@[reducible] noncomputable def toPromotedEntryHi? (e : StaticGlobalEntry T GF Eff pc) :
    Option (PromotedEntryHi T GF) :=
  match e.backing with
  | .literal _ _ => none
  | .lazy flagName retBufName pointee hlay_pt InitRes vaultN =>
      some (lazyHiSyncEntryHi e.H flagName retBufName pointee hlay_pt e.place e.hiVal InitRes vaultN)

/-- Convert a `.lazy` global entry into a `PromotedCacheEntry GF` for `staticInitLockInv`. -/
@[reducible] noncomputable def toCacheEntry? (e : StaticGlobalEntry T GF Eff pc) :
    Option (PromotedCacheEntry GF) :=
  match e.backing with
  | .literal _ _ => none
  | .lazy flagName retBufName pointee _ InitRes vaultN =>
      some (lazyHiSyncCacheEntry e.H flagName retBufName pointee e.place e.hiVal InitRes vaultN)

theorem toPromotedEntryHi?_map_toCacheEntry {e : StaticGlobalEntry T GF Eff pc} :
    e.toPromotedEntryHi?.map (·.toCacheEntry) = e.toCacheEntry? := by
  unfold toPromotedEntryHi? toCacheEntry?
  cases e.backing <;> rfl

/-- Persistent per-entry Iris invariant stored inside `StaticGlobalEnv.inv`.
    - For `.literal`: persistent `staticLoan ↦addr place`, global pointer validity facts
      (`e.place.ptr.metadata = e.meta?`), `StaticPlaceInboundsFor e.H e.place`, and the allocated
      `lazyHiSyncPayload` vault (zero `▷` laters on access).
    - For `.lazy`: persistent `staticLoan ↦addr place`, `⌜e.place.aligned = true⌝`, and
      `StaticPlaceInboundsFor e.H e.place` (its `lazyHiSyncPayload` is published into
      `promotedCacheNInv` upon first initialization). -/
noncomputable def entryInv (e : StaticGlobalEntry T GF Eff pc) : IProp GF :=
  match e.backing with
  | .literal gName vaultN =>
      iprop((e.staticLoan ↦addr e.place) ∗
        ⌜pc.env.global_ptrs.get gName = some e.place.ptr.thin_pointer ∧
          e.place.ptr.metadata = e.meta? ∧
          e.place.aligned = true ∧
          SpecInt.inBounds e.place.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
        StaticPlaceInboundsFor e.H e.place ∗
        lazyHiSyncPayload e.H e.place e.hiVal vaultN)
  | .lazy _ _ _ _ _ _ =>
      iprop((e.staticLoan ↦addr e.place) ∗ ⌜e.place.aligned = true⌝ ∗
        StaticPlaceInboundsFor e.H e.place)

instance instPersistentEntryInv (e : StaticGlobalEntry T GF Eff pc) :
    Persistent (PROP := IProp GF) e.entryInv := by
  unfold entryInv
  cases e.backing <;> infer_instance

end StaticGlobalEntry

/-- Wave-3A `'static` Global Environment contract (`M46`) unifying literal statics, lazy
    statics / promoted constants, and optional crate `PromotedCache4Cfg` stdlib constants
    under one persistent `StaticGlobalEnv.inv`. -/
structure StaticGlobalEnv (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 1 where
  entries   : List (StaticGlobalEntry T GF Eff pc)
  lockN     : Namespace := staticLockN
  lockName? : Option GlobalName := none
  prom4Cfg? : Option PromotedCache4Cfg := none
  hLockCfg  : ∀ cfg, prom4Cfg? = some cfg → lockName? = some cfg.lockName := by
    intro _ h; cases h

namespace StaticGlobalEnv

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Empty `StaticGlobalEnv` (for crates with no registered globals or promoted caches). -/
def empty : StaticGlobalEnv T GF Eff pc where
  entries   := []
  lockN     := staticLockN
  lockName? := none
  prom4Cfg? := none
  hLockCfg  := by intro _ h; cases h

instance : Inhabited (StaticGlobalEnv T GF Eff pc) := ⟨empty⟩

/-- `PromotedEntryHi` list contributed by `sglob.prom4Cfg?` (`LAYOUT`, `ZST`, `isize::MAX`, `usize::MAX`). -/
@[reducible] def prom4Entries (sglob : StaticGlobalEnv T GF Eff pc) : List (PromotedEntryHi T GF) :=
  match sglob.prom4Cfg? with
  | some cfg => cfg.toEntries pc.env
  | none => []

/-- `PromotedEntryHi` list contributed by `.lazy` entries in `sglob.entries`. -/
@[reducible] noncomputable def lazyEntries (sglob : StaticGlobalEnv T GF Eff pc) :
    List (PromotedEntryHi T GF) :=
  sglob.entries.filterMap (·.toPromotedEntryHi?)

/-- Combined `PromotedEntryHi` list protected by `sglob.lockName?`. -/
@[reducible] noncomputable def allPromEntries (sglob : StaticGlobalEnv T GF Eff pc) :
    List (PromotedEntryHi T GF) :=
  sglob.prom4Entries ++ sglob.lazyEntries

/-- Combined `PromotedCacheEntry GF` list protected by `sglob.lockName?`. -/
@[reducible] noncomputable def allCacheEntries (sglob : StaticGlobalEnv T GF Eff pc) :
    List (PromotedCacheEntry GF) :=
  sglob.allPromEntries.map (·.toCacheEntry)

/-- Persistent Iris invariant for the `STATIC_INIT_LOCK` cache bundle (when `lockName? = some ln`). -/
noncomputable def cacheInv (sglob : StaticGlobalEnv T GF Eff pc) : IProp GF :=
  match sglob.lockName? with
  | none => iprop(emp)
  | some lockName => promotedCacheNInv T sglob.lockN pc.env lockName sglob.allPromEntries

instance instPersistentCacheInv (sglob : StaticGlobalEnv T GF Eff pc) :
    Persistent (PROP := IProp GF) sglob.cacheInv := by
  unfold cacheInv
  cases sglob.lockName? <;> infer_instance

/-- Master persistent Iris invariant for `StaticGlobalEnv`, bundling all literal vaults,
    all `staticLoan ↦addr place` tokens, and `promotedCacheNInv` for lazy statics / `PromotedCache4Cfg`. -/
noncomputable def inv (sglob : StaticGlobalEnv T GF Eff pc) : IProp GF :=
  iprop(([∗list] e ∈ sglob.entries, e.entryInv) ∗ sglob.cacheInv)

instance instPersistentInv (sglob : StaticGlobalEnv T GF Eff pc) :
    Persistent (PROP := IProp GF) sglob.inv := by
  unfold inv
  haveI : Persistent (PROP := IProp GF) ([∗list] e ∈ sglob.entries, e.entryInv) :=
    BigSepL.bigSepL_persistent (fun _ => inferInstance)
  infer_instance

theorem inv_empty : ⊢@{IProp GF} (empty (T := T) (GF := GF) (Eff := Eff) (pc := pc)).inv := by
  unfold inv empty cacheInv
  iintro
  isplitr
  · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  · itrivial

/-- Look up a registered global entry by `MiniRust.LLBC.GlobalDeclId`. -/
def lookup? (sglob : StaticGlobalEnv T GF Eff pc) (gid : MiniRust.LLBC.GlobalDeclId) :
    Option (StaticGlobalEntry T GF Eff pc) :=
  sglob.entries.find? (·.gid == gid)

/-- Look up a registered global entry by canonical `staticLoan : LLBC.Loan`. -/
def lookupByLoan? (sglob : StaticGlobalEnv T GF Eff pc) (ℓ : LLBC.Loan) :
    Option (StaticGlobalEntry T GF Eff pc) :=
  sglob.entries.find? (·.staticLoan == ℓ)

def containsGid (sglob : StaticGlobalEnv T GF Eff pc) (gid : MiniRust.LLBC.GlobalDeclId) : Bool :=
  (sglob.lookup? gid).isSome

def containsLoan (sglob : StaticGlobalEnv T GF Eff pc) (ℓ : LLBC.Loan) : Bool :=
  (sglob.lookupByLoan? ℓ).isSome

def GidsNodup (sglob : StaticGlobalEnv T GF Eff pc) : Prop :=
  (sglob.entries.map (·.gid)).Nodup

def LoansNodup (sglob : StaticGlobalEnv T GF Eff pc) : Prop :=
  (sglob.entries.map (·.staticLoan)).Nodup

theorem lookup?_some_mem {sglob : StaticGlobalEnv T GF Eff pc}
    {gid : MiniRust.LLBC.GlobalDeclId} {e : StaticGlobalEntry T GF Eff pc}
    (h : sglob.lookup? gid = some e) : e ∈ sglob.entries :=
  List.mem_of_find?_eq_some h

theorem lookup?_some_gid {sglob : StaticGlobalEnv T GF Eff pc}
    {gid : MiniRust.LLBC.GlobalDeclId} {e : StaticGlobalEntry T GF Eff pc}
    (h : sglob.lookup? gid = some e) : e.gid = gid := by
  unfold lookup? at h
  exact beq_iff_eq.mp (List.find?_some (p := fun (x : StaticGlobalEntry T GF Eff pc) => x.gid == gid) h)

theorem lookupByLoan?_some_mem {sglob : StaticGlobalEnv T GF Eff pc}
    {ℓ : LLBC.Loan} {e : StaticGlobalEntry T GF Eff pc}
    (h : sglob.lookupByLoan? ℓ = some e) : e ∈ sglob.entries :=
  List.mem_of_find?_eq_some h

theorem lookupByLoan?_some_loan {sglob : StaticGlobalEnv T GF Eff pc}
    {ℓ : LLBC.Loan} {e : StaticGlobalEntry T GF Eff pc}
    (h : sglob.lookupByLoan? ℓ = some e) : e.staticLoan = ℓ := by
  unfold lookupByLoan? at h
  exact beq_iff_eq.mp (List.find?_some (p := fun (x : StaticGlobalEntry T GF Eff pc) => x.staticLoan == ℓ) h)

private theorem find?_eq_some_of_mem_nodup {α : Type 1} {κ : Type} [BEq κ] [LawfulBEq κ]
    (key : α → κ) :
    ∀ {xs : List α} {x : α}, x ∈ xs → (xs.map key).Nodup → xs.find? (fun y => key y == key x) = some x
  | [], _, hmem, _ => by cases hmem
  | y :: ys, x, hmem, hnodup => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    simp only [List.find?]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp
    · have hne : key y ≠ key x := fun heq => hnodup.1 ⟨x, hmem', heq.symm⟩
      have hbf : (key y == key x) = false := beq_false_of_ne hne
      simp only [hbf]
      exact find?_eq_some_of_mem_nodup key hmem' hnodup.2

theorem lookup?_of_mem_nodup {sglob : StaticGlobalEnv T GF Eff pc}
    (hnodup : sglob.GidsNodup) {e : StaticGlobalEntry T GF Eff pc} (hmem : e ∈ sglob.entries) :
    sglob.lookup? e.gid = some e := by
  unfold lookup?
  exact find?_eq_some_of_mem_nodup (fun (y : StaticGlobalEntry T GF Eff pc) => y.gid) hmem hnodup

theorem lookupByLoan?_of_mem_nodup {sglob : StaticGlobalEnv T GF Eff pc}
    (hnodup : sglob.LoansNodup) {e : StaticGlobalEntry T GF Eff pc} (hmem : e ∈ sglob.entries) :
    sglob.lookupByLoan? e.staticLoan = some e := by
  unfold lookupByLoan?
  exact find?_eq_some_of_mem_nodup (fun (y : StaticGlobalEntry T GF Eff pc) => y.staticLoan) hmem hnodup

/-- Extract `e.entryInv` for any `e ∈ sglob.entries` from `sglob.inv`. -/
theorem entryInv_of_inv (sglob : StaticGlobalEnv T GF Eff pc)
    {e : StaticGlobalEntry T GF Eff pc} (hmem : e ∈ sglob.entries) :
    sglob.inv ⊢@{IProp GF} e.entryInv := by
  unfold inv
  iintro ⟨Hall, _⟩
  iapply (BigSepL.bigSepL_mem (Φ := StaticGlobalEntry.entryInv) hmem) $$ Hall

/-- Extract persistent `e.staticLoan ↦addr e.place` for any registered global `e ∈ sglob.entries`. -/
theorem loanAddr_of_inv (sglob : StaticGlobalEnv T GF Eff pc)
    {e : StaticGlobalEntry T GF Eff pc} (hmem : e ∈ sglob.entries) :
    sglob.inv ⊢@{IProp GF} e.staticLoan ↦addr e.place := by
  iintro #Hinv
  ihave #He := sglob.entryInv_of_inv hmem $$ Hinv
  have h1 : e.entryInv ⊢@{IProp GF} e.staticLoan ↦addr e.place := by
    unfold StaticGlobalEntry.entryInv
    cases e.backing with
    | literal _ _ =>
      iintro ⟨#Haddr, _⟩; iexact Haddr
    | lazy _ _ _ _ _ _ =>
      iintro ⟨#Haddr, _⟩; iexact Haddr
  iapply h1 $$ He

/-- Extract `(e.staticLoan ↦addr e.place) ∗ ⌜e.place.aligned = true⌝ ∗ StaticPlaceInboundsFor e.H e.place`
    for any registered global `e ∈ sglob.entries` (`[P1-SG-1]`, both `.literal` and `.lazy`). -/
theorem entryBounds_of_inv (sglob : StaticGlobalEnv T GF Eff pc)
    {e : StaticGlobalEntry T GF Eff pc} (hmem : e ∈ sglob.entries) :
    sglob.inv ⊢@{IProp GF}
      (e.staticLoan ↦addr e.place) ∗ ⌜e.place.aligned = true⌝ ∗
        StaticPlaceInboundsFor e.H e.place := by
  iintro #Hinv
  ihave #He := sglob.entryInv_of_inv hmem $$ Hinv
  have h1 : e.entryInv ⊢@{IProp GF}
      (e.staticLoan ↦addr e.place) ∗ ⌜e.place.aligned = true⌝ ∗
        StaticPlaceInboundsFor e.H e.place := by
    unfold StaticGlobalEntry.entryInv
    cases e.backing with
    | literal _ _ =>
      iintro ⟨#Haddr, %⟨_, _, hal, _⟩, #Hinb, _⟩
      isplitr; · iexact Haddr
      isplitr; · ipureintro; exact hal
      iexact Hinb
    | lazy _ _ _ _ _ _ =>
      iintro ⟨#Haddr, %hal, #Hinb⟩
      isplitr; · iexact Haddr
      isplitr; · ipureintro; exact hal
      iexact Hinb
  iapply h1 $$ He

/-- Derive `StaticLoanPlaceBounds` for all registered globals `sglob.lookupByLoan?` from `sglob.inv`. -/
theorem loanPlaceBounds (sglob : StaticGlobalEnv T GF Eff pc) :
    sglob.inv ⊢@{IProp GF}
      StaticLoanPlaceBounds T (fun ℓ => (sglob.lookupByLoan? ℓ).map (·.H.semInterp.resolvedTy.ty)) := by
  iintro #Hinv
  unfold StaticLoanPlaceBounds
  imodintro; iintro %ℓ %ty %p %hget #Haddr
  rw [Option.map_eq_some_iff] at hget
  rcases hget with ⟨e, hlook, rfl⟩
  have hmem := sglob.lookupByLoan?_some_mem hlook
  have hloan := sglob.lookupByLoan?_some_loan hlook
  subst hloan
  icases sglob.entryBounds_of_inv hmem $$ Hinv with ⟨#Haddr0, %hal, #Hinb⟩
  ihave %hp := loanAddrTok_agree_wand $$ Haddr Haddr0
  subst hp
  isplitr; · ipureintro; exact hal
  iunfold StaticPlaceInboundsFor at Hinb
  iexact Hinb

/-- Extract `sglob.cacheInv` from `sglob.inv`. -/
theorem cacheInv_of_inv (sglob : StaticGlobalEnv T GF Eff pc) :
    sglob.inv ⊢@{IProp GF} sglob.cacheInv := by
  unfold inv
  iintro ⟨_, #Hc⟩
  iexact Hc

/-- Extract `staticInitLockInv T sglob.lockN pc.env lockName sglob.allCacheEntries` from `sglob.inv`. -/
theorem staticInitLockInv_of_inv (sglob : StaticGlobalEnv T GF Eff pc)
    {lockName : GlobalName} (hlock : sglob.lockName? = some lockName) :
    sglob.inv ⊢@{IProp GF} staticInitLockInv T sglob.lockN pc.env lockName sglob.allCacheEntries := by
  have hce : sglob.cacheInv = staticInitLockInv T sglob.lockN pc.env lockName sglob.allCacheEntries := by
    unfold cacheInv
    rw [hlock]
    rfl
  rw [← hce]
  exact sglob.cacheInv_of_inv

/-- Membership in `sglob.allCacheEntries` for any `.lazy` entry `e ∈ sglob.entries`. -/
theorem mem_allCacheEntries_of_lazy (sglob : StaticGlobalEnv T GF Eff pc)
    {e : StaticGlobalEntry T GF Eff pc}
    {flagName retBufName : GlobalName} {pointee : PointeeInfo}
    {hlay_pt : pointee.layout.metaKind = .None} {InitRes : IProp GF} {vaultN : Namespace}
    (hmem : e ∈ sglob.entries)
    (hbak : e.backing = .lazy flagName retBufName pointee hlay_pt InitRes vaultN) :
    lazyHiSyncCacheEntry e.H flagName retBufName pointee e.place e.hiVal InitRes vaultN ∈
      sglob.allCacheEntries := by
  have hpe : lazyHiSyncEntryHi e.H flagName retBufName pointee hlay_pt e.place e.hiVal InitRes vaultN ∈
      sglob.lazyEntries := by
    refine List.mem_filterMap.mpr ⟨e, hmem, ?_⟩
    simp [StaticGlobalEntry.toPromotedEntryHi?, hbak]
  have hall : lazyHiSyncEntryHi e.H flagName retBufName pointee hlay_pt e.place e.hiVal InitRes vaultN ∈
      sglob.allPromEntries :=
    List.mem_append_right sglob.prom4Entries hpe
  exact List.mem_map_of_mem hall

end StaticGlobalEnv

end StaticGlobalEnvDefs

/-! ## Section 3: Startup Allocation (`alloc_literals`, `alloc_literals_and_prom4`, `alloc_all`) -/

section StartupAllocation

/-- Pre-allocation specification for a compile-time literal static global (`g.bytes = some bs`),
    pairing its LLBC declaration ID, `SymTy`, `[HiSync H]`, high-level value `hiVal`, MiniRust
    `(gName, g)` global record, optional pointer metadata `meta?` (`none` for thin sized globals,
    `some (.ElementCount (Int.ofNat N))` for `[u8]`/`str` string-literal globals, `[P1-1]`),
    and a startup initialization proof turning `global_init_res` into
    `H.ownHiPlace γt₀ { ptr := ptr.widen meta?, aligned := true } hiVal v`. -/
structure LiteralGlobalInitSpec (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (γt₀ : LLBCThreadId) (F : CoPset) : Type 1 where
  gid     : MiniRust.LLBC.GlobalDeclId
  symTy   : Aeneas.Sym.SymTy
  H       : HiTyRel T GF Eff pc
  [hiSync : HiSync H]
  hiVal   : H.HiTy
  gName   : GlobalName
  g       : Global
  vaultN  : Namespace := staticLitN gid
  meta?   : Option (PointerMeta (BasicProvenance Unit)) := none
  initOwn :
    global_init_res T pc.env (gName, g) ∗ NaPool γt₀ F ⊢@{IProp GF}
      |={⊤}=> ∃ (ptr : ThinPointer (BasicProvenance Unit)) (v : LLBCVal),
        ⌜pc.env.global_ptrs.get gName = some ptr ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
        StaticPlaceInboundsFor H { ptr := ptr.widen meta?, aligned := true } ∗
        H.ownHiPlace γt₀ { ptr := ptr.widen meta?, aligned := true } hiVal v ∗ NaPool γt₀ F

attribute [instance] LiteralGlobalInitSpec.hiSync

namespace LiteralGlobalInitSpec

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {γt₀ : LLBCThreadId} {F : CoPset}

@[reducible] def requiredGlobal (s : LiteralGlobalInitSpec T GF Eff pc γt₀ F) :
    GlobalName × Global :=
  (s.gName, s.g)

/-- Predicate asserting that an allocated `StaticGlobalEntry` realizes `s`. -/
def matchesEntry (s : LiteralGlobalInitSpec T GF Eff pc γt₀ F)
    (e : StaticGlobalEntry T GF Eff pc) : Prop :=
  e.gid = s.gid ∧ e.symTy = s.symTy ∧ e.H = s.H ∧ HEq e.hiVal s.hiVal ∧
    e.backing = .literal s.gName s.vaultN ∧ e.meta? = s.meta?

/-- Construct a `LiteralGlobalInitSpec` automatically for any sized `[HiSync H]` global whose
    relocated bytes `bs` decode to a `mv : MrValue` satisfying `val_valid` and `H.hiOwnVal`. -/
def ofDecode
    (gid : MiniRust.LLBC.GlobalDeclId) (symTy : Aeneas.Sym.SymTy)
    (H : HiTyRel T GF Eff pc) [HiSync H] (hiVal : H.HiTy)
    (gName : GlobalName) (g : Global)
    (sz : Size) (al : Align)
    (hlay_pt : H.semInterp.resolvedTy.pointee.layout = .Sized sz al)
    (hlay : H.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al))
    (hsz : sz.bytesNat = g.bytes.length) (hal : al ≤ g.align)
    (hdec : ∀ bs, initGlobalBytes T pc.env.global_ptrs g = .ret bs →
      ∃ mv, OptionT.run (H.semInterp.resolvedTy.ty.decode T bs) = .ret (some mv) ∧
        (⊢@{IProp GF} val_valid T pc.env mv H.semInterp.resolvedTy.ty ∗ H.hiOwnVal γt₀ hiVal mv))
    (vaultN : Namespace := staticLitN gid) :
    LiteralGlobalInitSpec T GF Eff pc γt₀ F where
  gid     := gid
  symTy   := symTy
  H       := H
  hiVal   := hiVal
  gName   := gName
  g       := g
  vaultN  := vaultN
  meta?   := none
  initOwn := by
    iintro ⟨Hinit, Hpool⟩
    icases global_init_res_to_live_place_pts_raw pc.env gName g
        H.semInterp.resolvedTy.ty sz al hlay hsz hal $$ Hinit with
      ⟨%ptr, %id, %bs, %⟨hget, hprov, hpos, _, hal_ty, hinb_end, hinb0, hinitBs, _⟩, #Hinfo, Hraw, _⟩
    obtain ⟨mv, hdecMv, hvalidOwn⟩ := hdec bs hinitBs
    ihave ⟨#Hval, HhiOwn⟩ := hvalidOwn
    ihave Hpts := live_place_pts_of_decode pc.env (cachePlace ptr) (.own 1) mv bs
        H.semInterp.resolvedTy.ty hdecMv $$ Hraw Hval
    have hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true := by
      rw [hlay_pt]; rfl
    imod (hi_store_val_hiPlace_top H γt₀ (cachePlace ptr) hiVal mv hsized) $$
      [Hpts HhiOwn] with ⟨%v, Hown⟩
    · isplitl [Hpts]; · iexact Hpts
      iexact HhiOwn
    have hsz_b : sz.bytes = (g.bytes.length : Int) := by
      change (sz.raw : Int) = (g.bytes.length : Int)
      exact congrArg Int.ofNat hsz
    have hinb_sz : SpecInt.inBounds ((cachePlace ptr).ptr.thin_pointer.addr + sz.bytes)
        .Unsigned (Target.ptrSize T) = true := by
      simpa [cachePlace, ThinPointer.widen, hsz_b] using hinb_end
    have hhal : al.isAligned (cachePlace ptr).ptr.thin_pointer.addr = true := by
      simpa [cachePlace, ThinPointer.widen] using hal_ty
    have hpos_p : 0 < (cachePlace ptr).ptr.thin_pointer.addr := by
      simpa [cachePlace, ThinPointer.widen] using hpos
    have hp_eq : (⟨⟨⟨ptr.addr, some (id, ())⟩, .none⟩, true⟩ : MrPlace) = cachePlace ptr := by
      cases ptr with | mk addr prov =>
      dsimp only at hprov; subst hprov; rfl
    ihave #Hlive_inb := (live_place_inbounds_of_whole_alloc (GF := GF) id .Global ptr.addr sz g.align) $$ Hinfo
    imodintro
    iexists ptr, v
    isplitr; · ipureintro; exact ⟨hget, hinb0⟩
    isplitr
    · unfold StaticPlaceInboundsFor StaticPlaceInboundsForTy
      rw [hlay]
      isplitr; · ipureintro; exact ⟨hpos_p, hhal, hinb_sz⟩
      dsimp only [cachePlace] at hp_eq; rw [← hp_eq]; iexact Hlive_inb
    isplitl [Hown]; · iexact Hown
    iexact Hpool

end LiteralGlobalInitSpec

/-- Inductive specification matching a list of `LiteralGlobalInitSpec`s with allocated
    `StaticGlobalEntry`s (`Prop`-valued, universe-safe across `Type 1`). -/
inductive AllLiteralSpecsMatch {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {γt₀ : LLBCThreadId} {F : CoPset} :
    List (LiteralGlobalInitSpec T GF Eff pc γt₀ F) →
    List (StaticGlobalEntry T GF Eff pc) → Prop where
  | nil : AllLiteralSpecsMatch [] []
  | cons {s ss e es} :
      s.matchesEntry e →
      AllLiteralSpecsMatch ss es →
      AllLiteralSpecsMatch (s :: ss) (e :: es)

/-- Pre-allocation specification for a lazy-initialized static or promoted constant
    (`g.initFun? = some fid`), pairing its target-buffer unpacking proof (producing `(place, InitRes)`)
    with its `STATIC_INIT_LOCK` flag and return buffer names. -/
structure LazyGlobalInitSpec (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 1 where
  gid           : MiniRust.LLBC.GlobalDeclId
  symTy         : Aeneas.Sym.SymTy
  H             : HiTyRel T GF Eff pc
  [hiSync       : HiSync H]
  hiVal         : H.HiTy
  flagName      : GlobalName
  retBufName    : GlobalName
  pointee       : PointeeInfo
  hlay_pt       : pointee.layout.metaKind = .None
  vaultN        : Namespace := staticLazyN gid
  targetGlobals : List (GlobalName × Global) := []
  unpackTarget  :
    listSep (global_init_res T pc.env) targetGlobals ⊢@{IProp GF}
      |={⊤}=> ∃ (place : MrPlace) (InitRes : MrPlace → IProp GF),
        ⌜place.aligned = true⌝ ∗ StaticPlaceInboundsFor H place ∗ InitRes place

attribute [instance] LazyGlobalInitSpec.hiSync

namespace LazyGlobalInitSpec

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Cache `(flag, retBuf)` globals required in `prog.globals.entries` for `s`. -/
@[reducible] def cacheRequiredGlobals (s : LazyGlobalInitSpec T GF Eff pc) :
    List (GlobalName × Global) :=
  [(s.flagName, cacheZeroFlagGlobal),
   (s.retBufName, cacheUninitBufGlobal (Target.ptrSize T) (Target.ptrAlign T))]

/-- All `prog.globals.entries` records required by `s` (target buffer + flag + retBuf). -/
@[reducible] def requiredGlobals (s : LazyGlobalInitSpec T GF Eff pc) :
    List (GlobalName × Global) :=
  s.targetGlobals ++ s.cacheRequiredGlobals

/-- Predicate asserting that an allocated `StaticGlobalEntry` realizes lazy spec `s`. -/
def matchesEntry (s : LazyGlobalInitSpec T GF Eff pc)
    (e : StaticGlobalEntry T GF Eff pc) : Prop :=
  ∃ InitRes,
    e.gid = s.gid ∧ e.symTy = s.symTy ∧ e.H = s.H ∧ HEq e.hiVal s.hiVal ∧
    e.backing = .lazy s.flagName s.retBufName s.pointee s.hlay_pt InitRes s.vaultN

end LazyGlobalInitSpec

inductive AllLazySpecsMatch {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} :
    List (LazyGlobalInitSpec T GF Eff pc) →
    List (StaticGlobalEntry T GF Eff pc) → Prop where
  | nil : AllLazySpecsMatch [] []
  | cons {s ss e es} :
      s.matchesEntry e →
      AllLazySpecsMatch ss es →
      AllLazySpecsMatch (s :: ss) (e :: es)

section AllocProofs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [LLBCBaseGS GF] in
private theorem listSep_append_sg {α : Type} (Φ : α → IProp GF) :
    ∀ xs ys : List α, listSep Φ (xs ++ ys) ⊣⊢@{IProp GF} listSep Φ xs ∗ listSep Φ ys
  | [], ys => by dsimp only [List.nil_append, listSep]; exact BI.emp_sep.symm
  | x :: xs, ys => by
    dsimp only [List.cons_append, listSep]
    have ih := listSep_append_sg Φ xs ys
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

/-- Allocate a single literal global entry, minting a fresh `staticLoan ∉ usedLoans` and
    `lazyHiSyncPayload` in `|={⊤}=>` (zero `▷` laters), widening `ptr` with `s.meta?`. -/
private theorem alloc_single_literal_aux {γt₀ : LLBCThreadId} {F : CoPset}
    (s : LiteralGlobalInitSpec T GF Eff pc γt₀ F) (usedLoans : List LLBC.Loan) :
    global_init_res T pc.env s.requiredGlobal ∗ NaPool γt₀ F ⊢@{IProp GF}
      |={⊤}=> ∃ (e : StaticGlobalEntry T GF Eff pc),
        ⌜s.matchesEntry e ∧ e.staticLoan ∉ usedLoans⌝ ∗
        e.entryInv ∗ NaPool γt₀ F := by
  let mkPlace (ptr : ThinPointer (BasicProvenance Unit)) : MrPlace :=
    { ptr := ptr.widen s.meta?, aligned := true }
  iintro ⟨Hinit, Hpool⟩
  imod s.initOwn $$ [Hinit Hpool] with ⟨%ptr, %v, %⟨hget, hinb⟩, #Hinb_p, Hown, Hpool'⟩
  · isplitl [Hinit]; · iexact Hinit
    iexact Hpool
  imod (lazyHiSyncPayload_alloc s.H (mkPlace ptr) s.hiVal s.vaultN ⊤ F γt₀ v
      CoPset.subseteq_top) $$ [Hown Hpool'] with ⟨#Hpay, Hpool''⟩
  · isplitl [Hown]; · iexact Hown
    iexact Hpool'
  imod (loanAddrTok_alloc_cofinite (GF := GF) usedLoans (mkPlace ptr)) with ⟨%ℓ, %hnot, #Haddr⟩
  imodintro
  let e : StaticGlobalEntry T GF Eff pc :=
    { gid := s.gid, symTy := s.symTy, H := s.H, hiVal := s.hiVal,
      place := mkPlace ptr, staticLoan := ℓ, backing := .literal s.gName s.vaultN,
      meta? := s.meta? }
  iexists e
  isplitr
  · ipureintro
    refine ⟨⟨rfl, rfl, rfl, HEq.rfl, rfl, rfl⟩, hnot⟩
  isplitr
  · unfold StaticGlobalEntry.entryInv
    dsimp only [e, mkPlace]
    isplitr; · iexact Haddr
    isplitr; · ipureintro; exact ⟨hget, rfl, rfl, hinb⟩
    isplitr; · iexact Hinb_p
    iexact Hpay
  · iexact Hpool''

private theorem alloc_literal_entries_exact {γt₀ : LLBCThreadId} {F : CoPset} :
    ∀ (specs : List (LiteralGlobalInitSpec T GF Eff pc γt₀ F)) (usedLoans : List LLBC.Loan),
      listSep (global_init_res T pc.env) (specs.map (·.requiredGlobal)) ∗ NaPool γt₀ F ⊢@{IProp GF}
        |={⊤}=> ∃ (entries : List (StaticGlobalEntry T GF Eff pc)),
          ⌜AllLiteralSpecsMatch specs entries ∧
            entries.map (·.isLiteral) = List.replicate specs.length true ∧
            entries.filterMap (·.toPromotedEntryHi?) = [] ∧
            (entries.map (·.staticLoan)).Nodup ∧
            (∀ ℓ ∈ entries.map (·.staticLoan), ℓ ∉ usedLoans)⌝ ∗
          ([∗list] e ∈ entries, e.entryInv) ∗
          NaPool γt₀ F
  | [], _ => by
    iintro ⟨_, Hpool⟩
    imodintro
    iexists []
    isplitr
    · ipureintro; exact ⟨.nil, rfl, rfl, List.nodup_nil, fun _ h => by cases h⟩
    isplitr
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · iexact Hpool
  | s :: ss, usedLoans => by
    rw [List.map_cons]
    dsimp only [listSep]
    iintro ⟨⟨Hs, Hss⟩, Hpool⟩
    imod (alloc_single_literal_aux s usedLoans) $$ [Hs Hpool] with ⟨%e, %⟨hmat, hnot⟩, #He, Hpool'⟩
    · isplitl [Hs]; · iexact Hs
      iexact Hpool
    imod (alloc_literal_entries_exact ss (e.staticLoan :: usedLoans)) $$ [Hss Hpool'] with
      ⟨%es, %⟨hmats, hlits, hfilt, hnodup, hfresh⟩, #Hes, Hpool''⟩
    · isplitl [Hss]; · iexact Hss
      iexact Hpool'
    imodintro
    iexists (e :: es)
    have hnot_es : e.staticLoan ∉ es.map (·.staticLoan) := fun hmem =>
      hfresh e.staticLoan hmem (List.mem_cons_self ..)
    have hfresh' : ∀ ℓ ∈ (e :: es).map (·.staticLoan), ℓ ∉ usedLoans := by
      intro ℓ hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hnot
      · exact fun h => hfresh ℓ hmem' (List.mem_cons_of_mem _ h)
    have hfilt_e : e.toPromotedEntryHi? = none := by
      rcases hmat with ⟨_, _, _, _, hbak, _⟩
      simp [StaticGlobalEntry.toPromotedEntryHi?, hbak]
    have hlit_e : e.isLiteral = true := by
      rcases hmat with ⟨_, _, _, _, hbak, _⟩
      simp [StaticGlobalEntry.isLiteral, hbak]
    isplitr
    · ipureintro
      refine ⟨.cons hmat hmats, ?_, ?_, List.nodup_cons.mpr ⟨hnot_es, hnodup⟩, hfresh'⟩
      · simp [hlit_e, hlits, List.replicate_succ]
      · simp [hfilt_e, hfilt]
    isplitr
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr; · iexact He
      iexact Hes
    · iexact Hpool''

/-- **Primary Literal Startup Allocation Theorem (`StaticGlobalEnv.alloc_literals`)**:
    Extracts all literal globals `specs` (including relocation-bearing and `[u8]`/`str` globals)
    from `globals` via `matchStaticGlobals`, runs each `initOwn` + `H.hi_share_hiPlace` +
    `lazyHiSyncPayload_alloc` + `loanAddrTok_alloc_cofinite` in `|={⊤}=>` (zero `▷` laters),
    and returns `sglob : StaticGlobalEnv`, `sglob.inv`, `NaPool γt₀ F`, and `remainingStaticGlobals`. -/
theorem StaticGlobalEnv.alloc_literals {γt₀ : LLBCThreadId} {F : CoPset}
    (globals : List (GlobalName × Global))
    (specs : List (LiteralGlobalInitSpec T GF Eff pc γt₀ F))
    (hmatch : matchStaticGlobals globals (specs.map (·.requiredGlobal)) = true) :
    listSep (global_init_res T pc.env) globals ∗ NaPool γt₀ F ⊢@{IProp GF}
      |={⊤}=> ∃ (sglob : StaticGlobalEnv T GF Eff pc),
        ⌜AllLiteralSpecsMatch specs sglob.entries ∧
          sglob.LoansNodup ∧
          sglob.lockName? = none ∧
          sglob.prom4Cfg? = none⌝ ∗
        sglob.inv ∗
        NaPool γt₀ F ∗
        listSep (global_init_res T pc.env)
          (remainingStaticGlobals globals (specs.map (·.requiredGlobal))) := by
  iintro ⟨Hglobs, Hpool⟩
  icases (listSep_extract_requiredStaticGlobals (global_init_res T pc.env) globals
      (specs.map (·.requiredGlobal)) hmatch) $$ Hglobs with ⟨Hreq, Hrem⟩
  imod (alloc_literal_entries_exact specs []) $$ [Hreq Hpool] with
    ⟨%entries, %⟨hmats, _, hfilt, hnodup, _⟩, #HentriesInv, Hpool'⟩
  · isplitl [Hreq]; · iexact Hreq
    iexact Hpool
  imodintro
  let sglob : StaticGlobalEnv T GF Eff pc :=
    { entries := entries, lockN := staticLockN, lockName? := none, prom4Cfg? := none,
      hLockCfg := by intro _ h; cases h }
  iexists sglob
  isplitr
  · ipureintro; exact ⟨hmats, hnodup, rfl, rfl⟩
  isplitr
  · unfold StaticGlobalEnv.inv StaticGlobalEnv.cacheInv
    isplitr; · iexact HentriesInv
    itrivial
  isplitl [Hpool']; · iexact Hpool'
  iexact Hrem

private theorem alloc_lazy_entries_exact :
    ∀ (specs : List (LazyGlobalInitSpec T GF Eff pc)) (usedLoans : List LLBC.Loan),
      listSep (global_init_res T pc.env) (specs.flatMap (·.requiredGlobals)) ⊢@{IProp GF}
        |={⊤}=> ∃ (entries : List (StaticGlobalEntry T GF Eff pc)),
          ⌜AllLazySpecsMatch specs entries ∧
            (entries.map (·.staticLoan)).Nodup ∧
            (∀ ℓ ∈ entries.map (·.staticLoan), ℓ ∉ usedLoans)⌝ ∗
          ([∗list] e ∈ entries, e.entryInv) ∗
          listSep (global_init_res T pc.env)
            ((entries.filterMap (·.toPromotedEntryHi?)).flatMap (·.requiredGlobals)) ∗
          ([∗list] pe ∈ entries.filterMap (·.toPromotedEntryHi?), pe.InitRes)
  | [], _ => by
    iintro _
    imodintro
    iexists []
    isplitr
    · ipureintro; exact ⟨.nil, List.nodup_nil, fun _ h => by cases h⟩
    isplitr
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    isplitr
    · rw [List.filterMap_nil, List.flatMap_nil]; dsimp only [listSep]; itrivial
    · rw [List.filterMap_nil]
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | s :: ss, usedLoans => by
    rw [List.flatMap_cons]
    iintro Hglobs
    icases (listSep_append_sg (global_init_res T pc.env) s.requiredGlobals
        (ss.flatMap (·.requiredGlobals))).mp $$ Hglobs with ⟨Hs, Hss⟩
    iunfold LazyGlobalInitSpec.requiredGlobals at Hs
    icases (listSep_append_sg (global_init_res T pc.env) s.targetGlobals s.cacheRequiredGlobals).mp $$
        Hs with ⟨Htgt, Hcache⟩
    imod s.unpackTarget $$ Htgt with ⟨%place, %InitResOf, %hal_p, #Hinb_p, HinitRes⟩
    let InitRes := InitResOf place
    imod (loanAddrTok_alloc_cofinite (GF := GF) usedLoans place) with ⟨%ℓ, %hnot, #Haddr⟩
    let e : StaticGlobalEntry T GF Eff pc :=
      { gid := s.gid, symTy := s.symTy, H := s.H, hiVal := s.hiVal,
        place := place, staticLoan := ℓ,
        backing := .lazy s.flagName s.retBufName s.pointee s.hlay_pt InitRes s.vaultN }
    imod (alloc_lazy_entries_exact ss (ℓ :: usedLoans)) $$ Hss with
      ⟨%es, %⟨hmats, hnodup, hfresh⟩, #HesInv, HrestCache, HrestInits⟩
    imodintro
    iexists (e :: es)
    have hmat_s : s.matchesEntry e := ⟨InitRes, rfl, rfl, rfl, HEq.rfl, rfl⟩
    have hnot_es : ℓ ∉ es.map (·.staticLoan) := fun hmem =>
      hfresh ℓ hmem (List.mem_cons_self ..)
    have hfresh' : ∀ ℓ' ∈ (e :: es).map (·.staticLoan), ℓ' ∉ usedLoans := by
      intro ℓ' hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hnot
      · exact fun h => hfresh ℓ' hmem' (List.mem_cons_of_mem _ h)
    have hpe : e.toPromotedEntryHi? =
        some (lazyHiSyncEntryHi s.H s.flagName s.retBufName s.pointee s.hlay_pt place s.hiVal InitRes s.vaultN) := rfl
    have hpe_req :
        (lazyHiSyncEntryHi s.H s.flagName s.retBufName s.pointee s.hlay_pt place s.hiVal InitRes s.vaultN).requiredGlobals =
          s.cacheRequiredGlobals := rfl
    isplitr
    · ipureintro; exact ⟨.cons hmat_s hmats, List.nodup_cons.mpr ⟨hnot_es, hnodup⟩, hfresh'⟩
    isplitr
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr
      · unfold StaticGlobalEntry.entryInv; dsimp only [e]
        isplitr; · iexact Haddr
        isplitr; · ipureintro; exact hal_p
        iexact Hinb_p
      · iexact HesInv
    rw [List.filterMap_cons, hpe]
    dsimp only
    rw [List.flatMap_cons, hpe_req]
    isplitl [Hcache HrestCache]
    · iapply (listSep_append_sg (global_init_res T pc.env) s.cacheRequiredGlobals _).mpr
      isplitl [Hcache]; · iexact Hcache
      iexact HrestCache
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [HinitRes]; · iexact HinitRes
      iexact HrestInits

/-- Required `global_init_res` entries for full startup allocation (`alloc_all`). -/
@[reducible] def StaticGlobalEnv.allRequiredGlobals {γt₀ : LLBCThreadId} {F : CoPset}
    (litSpecs : List (LiteralGlobalInitSpec T GF Eff pc γt₀ F))
    (lazySpecs : List (LazyGlobalInitSpec T GF Eff pc))
    (lockName? : Option GlobalName)
    (prom4Cfg? : Option PromotedCache4Cfg) : List (GlobalName × Global) :=
  let litGlobs := litSpecs.map (·.requiredGlobal)
  let lazyGlobs := lazySpecs.flatMap (·.requiredGlobals)
  match prom4Cfg?, lockName? with
  | some cfg, _ => litGlobs ++ cfg.requiredGlobals T ++ lazyGlobs
  | none, some lockName => litGlobs ++ [(lockName, cacheZeroFlagGlobal)] ++ lazyGlobs
  | none, none => litGlobs

/-- **Full Unified Crate Startup Allocation (`StaticGlobalEnv.alloc_all`)**:
    Allocates literal globals (including relocation-bearing & unsized slice globals via
    `matchStaticGlobals`), lazy-initializer globals, and optional crate `PromotedCache4Cfg`
    (sharing `STATIC_INIT_LOCK`) in a single `|={⊤}=>` view-shift from `listSep (global_init_res T pc.env) globals`. -/
theorem StaticGlobalEnv.alloc_all {γt₀ : LLBCThreadId} {F : CoPset}
    (globals : List (GlobalName × Global))
    (litSpecs : List (LiteralGlobalInitSpec T GF Eff pc γt₀ F))
    (lazySpecs : List (LazyGlobalInitSpec T GF Eff pc))
    (lockN : Namespace := staticLockN)
    (lockName? : Option GlobalName := none)
    (prom4Cfg? : Option PromotedCache4Cfg := none)
    (hLockCfg : ∀ cfg, prom4Cfg? = some cfg → lockName? = some cfg.lockName)
    (hlazyLock : lazySpecs ≠ [] → lockName?.isSome = true)
    (hmatch : matchStaticGlobals globals
      (StaticGlobalEnv.allRequiredGlobals litSpecs lazySpecs lockName? prom4Cfg?) = true) :
    listSep (global_init_res T pc.env) globals ∗ NaPool γt₀ F ⊢@{IProp GF}
      |={⊤}=> ∃ (sglob : StaticGlobalEnv T GF Eff pc),
        ⌜AllLiteralSpecsMatch litSpecs (sglob.entries.take litSpecs.length) ∧
          AllLazySpecsMatch lazySpecs (sglob.entries.drop litSpecs.length) ∧
          sglob.LoansNodup ∧
          sglob.lockN = lockN ∧
          sglob.lockName? = lockName? ∧
          sglob.prom4Cfg? = prom4Cfg?⌝ ∗
        sglob.inv ∗
        NaPool γt₀ F ∗
        listSep (global_init_res T pc.env)
          (remainingStaticGlobals globals
            (StaticGlobalEnv.allRequiredGlobals litSpecs lazySpecs lockName? prom4Cfg?)) := by
  have hlit_len : ∀ (ss : List (LiteralGlobalInitSpec T GF Eff pc γt₀ F))
      (es : List (StaticGlobalEntry T GF Eff pc)),
      AllLiteralSpecsMatch ss es → es.length = ss.length := by
    intro ss es h
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  cases hprom : prom4Cfg? with
  | some cfg =>
    have hln : lockName? = some cfg.lockName := hLockCfg cfg hprom
    subst hln
    rw [hprom] at hmatch
    have hreq_eq : StaticGlobalEnv.allRequiredGlobals litSpecs lazySpecs (some cfg.lockName) (some cfg) =
        litSpecs.map (·.requiredGlobal) ++ (cfg.requiredGlobals T ++ lazySpecs.flatMap (·.requiredGlobals)) := by
      simp [StaticGlobalEnv.allRequiredGlobals, List.append_assoc]
    iintro ⟨Hglobs, Hpool⟩
    icases (listSep_extract_requiredStaticGlobals (global_init_res T pc.env) globals
        (StaticGlobalEnv.allRequiredGlobals litSpecs lazySpecs (some cfg.lockName) (some cfg)) hmatch) $$
        Hglobs with ⟨Hreq, Hrem⟩
    rw [hreq_eq]
    icases (listSep_append_sg (global_init_res T pc.env) (litSpecs.map (·.requiredGlobal)) _).mp $$
        Hreq with ⟨Hlit, Hrest⟩
    icases (listSep_append_sg (global_init_res T pc.env) (cfg.requiredGlobals T) _).mp $$
        Hrest with ⟨Hprom4, Hlazy⟩
    imod (alloc_literal_entries_exact litSpecs []) $$ [Hlit Hpool] with
      ⟨%litEntries, %⟨hlitMats, _, hlitFilt, hlitNodup, _⟩, #HlitInv, Hpool'⟩
    · isplitl [Hlit]; · iexact Hlit
      iexact Hpool
    imod (alloc_lazy_entries_exact lazySpecs (litEntries.map (·.staticLoan))) $$ Hlazy with
      ⟨%lazyEntries, %⟨hlazyMats, hlazyNodup, hlazyFresh⟩, #HlazyInv, HlazyCacheGlobs, HlazyInits⟩
    imod (promotedCache4_extend_alloc_exact lockN ⊤ pc.env cfg
        (lazyEntries.filterMap (·.toPromotedEntryHi?))) $$
        [Hprom4 HlazyCacheGlobs HlazyInits] with ⟨#HcacheInv, _⟩
    · isplitl [Hprom4]; · iexact Hprom4
      isplitl [HlazyCacheGlobs]; · iexact HlazyCacheGlobs
      iexact HlazyInits
    imodintro
    have hlen_lit : litEntries.length = litSpecs.length := hlit_len litSpecs litEntries hlitMats
    have hnodup_all : ((litEntries ++ lazyEntries).map (·.staticLoan)).Nodup := by
      rw [List.map_append, List.nodup_append]
      refine ⟨hlitNodup, hlazyNodup, fun a h1 b h2 heq => hlazyFresh b h2 (heq ▸ h1)⟩
    let sglob : StaticGlobalEnv T GF Eff pc :=
      { entries := litEntries ++ lazyEntries, lockN := lockN, lockName? := some cfg.lockName,
        prom4Cfg? := some cfg, hLockCfg := by intro cfg' hc; cases hc; rfl }
    iexists sglob
    isplitr
    · ipureintro
      refine ⟨?_, ?_, hnodup_all, rfl, rfl, rfl⟩
      · simpa [sglob, List.take_left' hlen_lit] using hlitMats
      · simpa [sglob, List.drop_left' hlen_lit] using hlazyMats
    isplitr
    · unfold StaticGlobalEnv.inv StaticGlobalEnv.cacheInv
      isplitr
      · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
        isplitr; · iexact HlitInv
        iexact HlazyInv
      · have hfilt_all : sglob.allPromEntries =
            cfg.toEntries pc.env ++ lazyEntries.filterMap (·.toPromotedEntryHi?) := by
          simp [sglob, StaticGlobalEnv.allPromEntries, StaticGlobalEnv.prom4Entries,
            StaticGlobalEnv.lazyEntries, List.filterMap_append, hlitFilt]
        rw [hfilt_all]
        iexact HcacheInv
    isplitl [Hpool']; · iexact Hpool'
    rw [← hreq_eq]
    iexact Hrem
  | none =>
    cases hln : lockName? with
    | none =>
      have hlazy_nil : lazySpecs = [] := by
        cases lazySpecs with
        | nil => rfl
        | cons _ _ =>
          have hs := hlazyLock (by simp)
          simp [hln] at hs
      subst hlazy_nil
      rw [hprom, hln] at hmatch
      have hreq_eq : StaticGlobalEnv.allRequiredGlobals litSpecs [] none none =
          litSpecs.map (·.requiredGlobal) := rfl
      iintro ⟨Hglobs, Hpool⟩
      icases (listSep_extract_requiredStaticGlobals (global_init_res T pc.env) globals
          (StaticGlobalEnv.allRequiredGlobals litSpecs [] none none) hmatch) $$
          Hglobs with ⟨Hreq, Hrem⟩
      rw [hreq_eq]
      imod (alloc_literal_entries_exact litSpecs []) $$ [Hreq Hpool] with
        ⟨%litEntries, %⟨hlitMats, _, _, hlitNodup, _⟩, #HlitInv, Hpool'⟩
      · isplitl [Hreq]; · iexact Hreq
        iexact Hpool
      imodintro
      have hlen_lit : litEntries.length = litSpecs.length := hlit_len litSpecs litEntries hlitMats
      let sglob : StaticGlobalEnv T GF Eff pc :=
        { entries := litEntries, lockN := lockN, lockName? := none, prom4Cfg? := none,
          hLockCfg := by intro _ hc; cases hc }
      iexists sglob
      isplitr
      · ipureintro
        refine ⟨?_, ?_, hlitNodup, rfl, rfl, rfl⟩
        · simpa [sglob, List.take_of_length_le (Nat.le_of_eq hlen_lit)] using hlitMats
        · have hdrop : litEntries.drop litSpecs.length = [] :=
            List.drop_eq_nil_iff.mpr (Nat.le_of_eq hlen_lit)
          simpa [sglob, hdrop] using AllLazySpecsMatch.nil
      isplitr
      · unfold StaticGlobalEnv.inv StaticGlobalEnv.cacheInv
        isplitr; · iexact HlitInv
        itrivial
      isplitl [Hpool']; · iexact Hpool'
      rw [← hreq_eq]
      iexact Hrem
    | some lockName =>
      rw [hprom, hln] at hmatch
      have hreq_eq : StaticGlobalEnv.allRequiredGlobals litSpecs lazySpecs (some lockName) none =
          litSpecs.map (·.requiredGlobal) ++ ([(lockName, cacheZeroFlagGlobal)] ++ lazySpecs.flatMap (·.requiredGlobals)) := by
        simp [StaticGlobalEnv.allRequiredGlobals, List.append_assoc]
      iintro ⟨Hglobs, Hpool⟩
      icases (listSep_extract_requiredStaticGlobals (global_init_res T pc.env) globals
          (StaticGlobalEnv.allRequiredGlobals litSpecs lazySpecs (some lockName) none) hmatch) $$
          Hglobs with ⟨Hreq, Hrem⟩
      rw [hreq_eq]
      icases (listSep_append_sg (global_init_res T pc.env) (litSpecs.map (·.requiredGlobal)) _).mp $$
          Hreq with ⟨Hlit, Hrest⟩
      icases (listSep_append_sg (global_init_res T pc.env) [(lockName, cacheZeroFlagGlobal)] _).mp $$
          Hrest with ⟨Hlock, Hlazy⟩
      imod (alloc_literal_entries_exact litSpecs []) $$ [Hlit Hpool] with
        ⟨%litEntries, %⟨hlitMats, _, hlitFilt, hlitNodup, _⟩, #HlitInv, Hpool'⟩
      · isplitl [Hlit]; · iexact Hlit
        iexact Hpool
      imod (alloc_lazy_entries_exact lazySpecs (litEntries.map (·.staticLoan))) $$ Hlazy with
        ⟨%lazyEntries, %⟨hlazyMats, hlazyNodup, hlazyFresh⟩, #HlazyInv, HlazyCacheGlobs, HlazyInits⟩
      imod (promotedCacheN_alloc_exact lockN ⊤ pc.env lockName
          (lazyEntries.filterMap (·.toPromotedEntryHi?))) $$
          [Hlock HlazyCacheGlobs HlazyInits] with ⟨#HcacheInv, _, _⟩
      · unfold promotedCacheNRequiredGlobals
        dsimp only [listSep]
        icases Hlock with ⟨Hlock1, _⟩
        isplitl [Hlock1 HlazyCacheGlobs]
        · isplitl [Hlock1]; · iexact Hlock1
          iexact HlazyCacheGlobs
        · iexact HlazyInits
      imodintro
      have hlen_lit : litEntries.length = litSpecs.length := hlit_len litSpecs litEntries hlitMats
      have hnodup_all : ((litEntries ++ lazyEntries).map (·.staticLoan)).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hlitNodup, hlazyNodup, fun a h1 b h2 heq => hlazyFresh b h2 (heq ▸ h1)⟩
      let sglob : StaticGlobalEnv T GF Eff pc :=
        { entries := litEntries ++ lazyEntries, lockN := lockN, lockName? := some lockName,
          prom4Cfg? := none, hLockCfg := by intro _ hc; cases hc }
      iexists sglob
      isplitr
      · ipureintro
        refine ⟨?_, ?_, hnodup_all, rfl, rfl, rfl⟩
        · simpa [sglob, List.take_left' hlen_lit] using hlitMats
        · simpa [sglob, List.drop_left' hlen_lit] using hlazyMats
      isplitr
      · unfold StaticGlobalEnv.inv StaticGlobalEnv.cacheInv
        isplitr
        · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
          isplitr; · iexact HlitInv
          iexact HlazyInv
        · have hfilt_all : sglob.allPromEntries = lazyEntries.filterMap (·.toPromotedEntryHi?) := by
            simp [sglob, StaticGlobalEnv.allPromEntries, StaticGlobalEnv.prom4Entries,
              StaticGlobalEnv.lazyEntries, List.filterMap_append, hlitFilt]
          rw [hfilt_all]
          iexact HcacheInv
      isplitl [Hpool']; · iexact Hpool'
      rw [← hreq_eq]
      iexact Hrem

/-- Startup allocation for literal globals together with stdlib `PromotedCache4Cfg` (`LAYOUT`, `ZST`,
    `isize::MAX`, `usize::MAX`), using `matchStaticGlobals` so relocation-bearing literals are supported. -/
theorem StaticGlobalEnv.alloc_literals_and_prom4 {γt₀ : LLBCThreadId} {F : CoPset}
    (globals : List (GlobalName × Global))
    (litSpecs : List (LiteralGlobalInitSpec T GF Eff pc γt₀ F))
    (cfg : PromotedCache4Cfg) (lockN : Namespace := staticLockN)
    (hmatch : matchStaticGlobals globals
      (litSpecs.map (·.requiredGlobal) ++ cfg.requiredGlobals T) = true) :
    listSep (global_init_res T pc.env) globals ∗ NaPool γt₀ F ⊢@{IProp GF}
      |={⊤}=> ∃ (sglob : StaticGlobalEnv T GF Eff pc),
        ⌜AllLiteralSpecsMatch litSpecs sglob.entries ∧
          sglob.LoansNodup ∧
          sglob.lockN = lockN ∧
          sglob.lockName? = some cfg.lockName ∧
          sglob.prom4Cfg? = some cfg⌝ ∗
        sglob.inv ∗
        NaPool γt₀ F ∗
        listSep (global_init_res T pc.env)
          (remainingStaticGlobals globals (litSpecs.map (·.requiredGlobal) ++ cfg.requiredGlobals T)) := by
  have hreq_eq :
      StaticGlobalEnv.allRequiredGlobals litSpecs [] (some cfg.lockName) (some cfg) =
        litSpecs.map (·.requiredGlobal) ++ cfg.requiredGlobals T := by
    simp [StaticGlobalEnv.allRequiredGlobals]
  have hmatch' :
      matchStaticGlobals globals
        (StaticGlobalEnv.allRequiredGlobals litSpecs [] (some cfg.lockName) (some cfg)) = true := by
    rw [hreq_eq]; exact hmatch
  iintro H
  imod (StaticGlobalEnv.alloc_all globals litSpecs [] lockN (some cfg.lockName) (some cfg)
      (fun cfg' hc => by cases hc; rfl) (fun hne => absurd rfl hne) hmatch') $$ H with
    ⟨%sglob, %⟨hlit, hlazy, hnodup, hlnN, hln, hprom⟩, #Hinv, Hpool, Hrem⟩
  have hdrop_nil : sglob.entries.drop litSpecs.length = [] := by
    generalize sglob.entries.drop litSpecs.length = rest at hlazy
    cases hlazy; rfl
  have htake : sglob.entries.take litSpecs.length = sglob.entries :=
    List.take_of_length_le (List.drop_eq_nil_iff.mp hdrop_nil)
  rw [htake] at hlit
  imodintro
  iexists sglob
  isplitr; · ipureintro; exact ⟨hlit, hnodup, hlnN, hln, hprom⟩
  isplitr; · iexact Hinv
  isplitl [Hpool]; · iexact Hpool
  rw [hreq_eq]
  iexact Hrem

/-- Split-matching variant of `StaticGlobalEnv.alloc_literals_and_prom4` using `matchStaticGlobals`
    on `litSpecs` and `PromotedCache4.matchRequiredGlobals` on `cfg.requiredGlobals T` (`[P1-2]`). -/
theorem StaticGlobalEnv.alloc_literals_and_prom4_split {γt₀ : LLBCThreadId} {F : CoPset}
    (globals : List (GlobalName × Global))
    (litSpecs : List (LiteralGlobalInitSpec T GF Eff pc γt₀ F))
    (cfg : PromotedCache4Cfg) (lockN : Namespace := staticLockN)
    (hmatch_lit : matchStaticGlobals globals (litSpecs.map (·.requiredGlobal)) = true)
    (hmatch_prom4 : matchRequiredGlobals
      (remainingStaticGlobals globals (litSpecs.map (·.requiredGlobal)))
      (cfg.requiredGlobals T) = true) :
    listSep (global_init_res T pc.env) globals ∗ NaPool γt₀ F ⊢@{IProp GF}
      |={⊤}=> ∃ (sglob : StaticGlobalEnv T GF Eff pc),
        ⌜AllLiteralSpecsMatch litSpecs sglob.entries ∧
          sglob.LoansNodup ∧
          sglob.lockN = lockN ∧
          sglob.lockName? = some cfg.lockName ∧
          sglob.prom4Cfg? = some cfg⌝ ∗
        sglob.inv ∗
        NaPool γt₀ F ∗
        listSep (global_init_res T pc.env)
          (remainingGlobals
            (remainingStaticGlobals globals (litSpecs.map (·.requiredGlobal)))
            (cfg.requiredGlobals T)) := by
  have hprom_rel : ∀ r ∈ cfg.requiredGlobals T, r.2.relocations = [] := by
    intro r hr
    simp only [PromotedCache4Cfg.requiredGlobals, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hmatch_all : matchStaticGlobals globals
      (litSpecs.map (·.requiredGlobal) ++ cfg.requiredGlobals T) = true := by
    rw [matchStaticGlobals_append, Bool.and_eq_true]
    exact ⟨hmatch_lit, (matchStaticGlobals_eq_matchRequiredGlobals_of_noReloc _ _ hprom_rel).trans hmatch_prom4⟩
  have hrem_eq : remainingStaticGlobals globals (litSpecs.map (·.requiredGlobal) ++ cfg.requiredGlobals T) =
      remainingGlobals (remainingStaticGlobals globals (litSpecs.map (·.requiredGlobal)))
        (cfg.requiredGlobals T) := by
    have happ : ∀ (xs r1 r2 : List (GlobalName × Global)),
        remainingStaticGlobals xs (r1 ++ r2) =
          remainingStaticGlobals (remainingStaticGlobals xs r1) r2 := by
      intro xs r1 r2
      induction r1 generalizing xs with
      | nil => rfl
      | cons r rs ih => exact ih _
    rw [happ, remainingStaticGlobals_eq_remainingGlobals_of_noReloc _ _ hprom_rel]
  rw [← hrem_eq]
  exact StaticGlobalEnv.alloc_literals_and_prom4 globals litSpecs cfg lockN hmatch_all

end AllocProofs

end StartupAllocation

/-! ## Section 4: 0-Step Literal Global Access & Place Evaluation -/

section LiteralAccess

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Extract the persistent loan address, global pointer validity facts, and `lazyHiSyncPayload`
    for a registered `.literal` global `e ∈ sglob.entries`. -/
theorem StaticGlobalEnv.literal_facts_of_inv (sglob : StaticGlobalEnv T GF Eff pc)
    {e : StaticGlobalEntry T GF Eff pc} {gName : GlobalName} {vaultN : Namespace}
    (hmem : e ∈ sglob.entries) (hbak : e.backing = .literal gName vaultN) :
    sglob.inv ⊢@{IProp GF}
      (e.staticLoan ↦addr e.place) ∗
      ⌜pc.env.global_ptrs.get gName = some e.place.ptr.thin_pointer ∧
        e.place.ptr.metadata = e.meta? ∧
        e.place.aligned = true ∧
        SpecInt.inBounds e.place.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
      lazyHiSyncPayload e.H e.place e.hiVal vaultN := by
  iintro #Hinv
  ihave #He := sglob.entryInv_of_inv hmem $$ Hinv
  have h1 : e.entryInv ⊢@{IProp GF}
      (e.staticLoan ↦addr e.place) ∗
      ⌜pc.env.global_ptrs.get gName = some e.place.ptr.thin_pointer ∧
        e.place.ptr.metadata = e.meta? ∧
        e.place.aligned = true ∧
        SpecInt.inBounds e.place.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
      lazyHiSyncPayload e.H e.place e.hiVal vaultN := by
    unfold StaticGlobalEntry.entryInv
    rw [hbak]
    iintro ⟨#Haddr, %hfacts, _, #Hpay⟩
    isplitr; · iexact Haddr
    isplitr; · ipureintro; exact hfacts
    iexact Hpay
  iapply h1 $$ He

/-- **0-Step Literal Global Access View-Shift (mask-general)**:
    From `sglob.inv`, any thread `γt` mints `(e.staticLoan ↦addr e.place) ∗ e.H.shrHiPlace γt q e.place e.hiVal w u`
    in `|={E}=>` (`↑vaultN ⊆ E`) with **0 `▷` laters**, ready for `OwnVal`/`OwnState` `hiLoanShrTok`! -/
theorem StaticGlobalEnv.access_literal_mask (sglob : StaticGlobalEnv T GF Eff pc)
    {e : StaticGlobalEntry T GF Eff pc} {gName : GlobalName} {vaultN : Namespace}
    (hmem : e ∈ sglob.entries) (hbak : e.backing = .literal gName vaultN)
    (E : CoPset) (hsub : ↑vaultN ⊆ E) (γt : LLBCThreadId) :
    sglob.inv ⊢@{IProp GF}
      |={E}=> ∃ (q : Qp) (w : e.H.ShrWit) (u : LLBCVal),
        (e.staticLoan ↦addr e.place) ∗ e.H.shrHiPlace γt q e.place e.hiVal w u := by
  iintro #Hinv
  icases sglob.literal_facts_of_inv hmem hbak $$ Hinv with ⟨#Haddr, _, #Hpay⟩
  imod (lazyHiSyncPayload_mint_shrHiPlace_mask e.H e.place e.hiVal vaultN E γt hsub) $$
      Hpay with ⟨%q, %w, %u, Hshr⟩
  imodintro
  iexists q, w, u
  isplitr; · iexact Haddr
  iexact Hshr

/-- **0-Step Literal Global Access View-Shift under `↑syncN ⊆ E` (`StaticGlobalEnv.access_literal_syncN`)**
    for any vault namespace `vaultN` placed under `syncN` (e.g. `staticLitN e.gid`). -/
theorem StaticGlobalEnv.access_literal_syncN (sglob : StaticGlobalEnv T GF Eff pc)
    {e : StaticGlobalEntry T GF Eff pc} {gName : GlobalName} {vaultN : Namespace}
    (hmem : e ∈ sglob.entries) (hbak : e.backing = .literal gName vaultN)
    (E : CoPset) (hvault : ↑vaultN ⊆ (↑syncN : CoPset)) (hsub : ↑syncN ⊆ E) (γt : LLBCThreadId) :
    sglob.inv ⊢@{IProp GF}
      |={E}=> ∃ (q : Qp) (w : e.H.ShrWit) (u : LLBCVal),
        (e.staticLoan ↦addr e.place) ∗ e.H.shrHiPlace γt q e.place e.hiVal w u :=
  sglob.access_literal_mask hmem hbak E (CoPset.subseteq_trans hvault hsub) γt

/-- **0-Step Literal Global Access View-Shift at `⊤` (`StaticGlobalEnv.access_literal`)**:
    From `sglob.inv`, any thread `γt` mints `(e.staticLoan ↦addr e.place) ∗ e.H.shrHiPlace γt q e.place e.hiVal w u`
    in `|={⊤}=>` with **0 `▷` laters**. -/
theorem StaticGlobalEnv.access_literal (sglob : StaticGlobalEnv T GF Eff pc)
    {e : StaticGlobalEntry T GF Eff pc} {gName : GlobalName} {vaultN : Namespace}
    (hmem : e ∈ sglob.entries) (hbak : e.backing = .literal gName vaultN)
    (γt : LLBCThreadId) :
    sglob.inv ⊢@{IProp GF}
      |={⊤}=> ∃ (q : Qp) (w : e.H.ShrWit) (u : LLBCVal),
        (e.staticLoan ↦addr e.place) ∗ e.H.shrHiPlace γt q e.place e.hiVal w u :=
  sglob.access_literal_mask hmem hbak ⊤ (inv_coPset_sub_top_sg vaultN) γt

/-- `lookup?`-indexed variant of `StaticGlobalEnv.access_literal`. -/
theorem StaticGlobalEnv.access_literal_lookup (sglob : StaticGlobalEnv T GF Eff pc)
    {gid : MiniRust.LLBC.GlobalDeclId} {e : StaticGlobalEntry T GF Eff pc}
    {gName : GlobalName} {vaultN : Namespace}
    (hlook : sglob.lookup? gid = some e) (hbak : e.backing = .literal gName vaultN)
    (γt : LLBCThreadId) :
    sglob.inv ⊢@{IProp GF}
      |={⊤}=> ∃ (q : Qp) (w : e.H.ShrWit) (u : LLBCVal),
        (e.staticLoan ↦addr e.place) ∗ e.H.shrHiPlace γt q e.place e.hiVal w u :=
  sglob.access_literal (sglob.lookup?_some_mem hlook) hbak γt

/-- Evaluate a thin literal global place `.Deref (.Constant (.GlobalPointer { name := gName, offset := 0 }) _)`
    to `e.place` inside `LPlaceWP` using `sglob.inv` (`lplace_global` bridge). -/
theorem StaticGlobalEnv.eval_literal_place (sglob : StaticGlobalEnv T GF Eff pc)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    {e : StaticGlobalEntry T GF Eff pc} {gName : GlobalName} {vaultN : Namespace}
    (hmem : e ∈ sglob.entries) (hbak : e.backing = .literal gName vaultN)
    (hmeta_none : e.meta? = none)
    (gty : Ty) (tyLay : LayoutStrategy) (tyAlign : Align)
    (hlay : gty.layout T = .ret tyLay)
    (hal : pc.env.computeAlign tyLay none = .ret tyAlign)
    (haligned : tyAlign.isAligned e.place.ptr.thin_pointer.addr = true) :
    sglob.inv ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F F self
        (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO })
          (.Ptr (.Raw gty.metaKind))) gty)
        (fun p mty => iprop(⌜p = e.place ∧ mty = gty⌝)) := by
  iintro #Hinv
  icases sglob.literal_facts_of_inv hmem hbak $$ Hinv with
    ⟨_, %⟨hptr, hmeta, hplaceAl, hinb⟩, _⟩
  rw [hmeta_none] at hmeta
  have hplace_eq :
      ({ ptr := e.place.ptr.thin_pointer.widen none,
         aligned := tyAlign.isAligned e.place.ptr.thin_pointer.addr } : MrPlace) = e.place := by
    cases hpeq : e.place with
    | mk p b =>
      cases p with
      | mk tp md =>
        rw [hpeq] at hmeta hplaceAl haligned
        dsimp only at hmeta hplaceAl haligned
        subst hmeta hplaceAl
        simp [ThinPointer.widen, haligned]
  ihave Hwp := lplace_global κ γt γf SpawnOblig TermPost tid (E := E) (F := F)
    self gName gty e.place.ptr.thin_pointer tyLay tyAlign hptr hinb hlay hal $$ []
  · itrivial
  iapply (LPlaceWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] Hwp
  iintro %p %mty ⟨%hp, %hmty⟩
  ipureintro
  exact ⟨hp.trans hplace_eq, hmty⟩

end LiteralAccess

/-! ## Section 5: Lazy Global & `PromotedCache4` Access Bridges -/

section LazyAndPromotedCache4Access

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- **Lazy Global WP Access Bridge (`StaticGlobalEnv.access_lazy`)**:
    Wraps `promotedCache_lazyHiSync_outer_mint_shrHiPlace` (`PromotedCache4.lean`) over `sglob.inv`,
    returning `.Ptr e.place.ptr` alongside `|={⊤}=> ∃ q w u, (e.staticLoan ↦addr e.place) ∗ e.H.shrHiPlace γt q e.place e.hiVal w u`
    (with 0 `▷` laters once initialized). -/
theorem StaticGlobalEnv.access_lazy (sglob : StaticGlobalEnv T GF Eff pc)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (TermPost : TerminationInfo → IProp GF)
    {lockName : GlobalName} (hlock : sglob.lockName? = some lockName)
    {e : StaticGlobalEntry T GF Eff pc}
    {flagName retBufName : GlobalName} {pointee : PointeeInfo}
    {hlay_pt : pointee.layout.metaKind = .None} {InitRes : IProp GF} {vaultN : Namespace}
    (hmem : e ∈ sglob.entries)
    (hbak : e.backing = .lazy flagName retBufName pointee hlay_pt InitRes vaultN)
    (func innerFn : Function) (innerFnName : FnName)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName flagName retBufName (.Ptr (.Ref .Immutable pointee))
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [flagName])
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
    let entry := lazyHiSyncCacheEntry e.H flagName retBufName pointee e.place e.hiVal InitRes vaultN
    sglob.inv ∗
      cacheCheckDerefProp T pc.env TermPost (.Ptr (.Ref .Immutable pointee))
        (lazyRefPromotedPred e.H e.place e.hiVal vaultN) ∗
      lfn_spec pc TermPost innerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env entry 0)
          Post := fun _ ret_val => iprop(lazyRefPromotedPred e.H e.place e.hiVal vaultN ret_val ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env entry fPub) } ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun γt ret_val =>
            iprop(⌜ret_val = .Ptr e.place.ptr⌝ ∗
              |={⊤}=> ∃ (q : Qp) (w : e.H.ShrWit) (u : LLBCVal),
                (e.staticLoan ↦addr e.place) ∗ e.H.shrHiPlace γt q e.place e.hiVal w u) } := by
  intro entry
  iintro ⟨#Hinv, #Hderef, #Hinner⟩
  ihave #HlockInv := sglob.staticInitLockInv_of_inv hlock $$ Hinv
  ihave #Haddr := sglob.loanAddr_of_inv hmem $$ Hinv
  have hmem_c : entry ∈ sglob.allCacheEntries := sglob.mem_allCacheEntries_of_lazy hmem hbak
  ihave #Houter := promotedCache_lazyHiSync_outer_mint_shrHiPlace hwide TermPost sglob.lockN vaultN
    func innerFn lockName sglob.allCacheEntries e.H flagName retBufName pointee e.place e.hiVal
    InitRes innerFnName retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf hmem_c hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs $$
    [HlockInv Hderef Hinner]
  · isplitr; · iexact HlockInv
    isplitr; · iexact Hderef
    iexact Hinner
  have hmono :
      (e.staticLoan ↦addr e.place) -∗
        lfn_spec pc TermPost func
          { Pre := fun _ args => iprop(⌜args = []⌝)
            Post := fun γt ret_val =>
              iprop(⌜ret_val = .Ptr e.place.ptr⌝ ∗
                |={⊤}=> ∃ (q : Qp) (w : e.H.ShrWit) (u : LLBCVal), e.H.shrHiPlace γt q e.place e.hiVal w u) } -∗
        lfn_spec pc TermPost func
          { Pre := fun _ args => iprop(⌜args = []⌝)
            Post := fun γt ret_val =>
              iprop(⌜ret_val = .Ptr e.place.ptr⌝ ∗
                |={⊤}=> ∃ (q : Qp) (w : e.H.ShrWit) (u : LLBCVal),
                  (e.staticLoan ↦addr e.place) ∗ e.H.shrHiPlace γt q e.place e.hiVal w u) } := by
    iintro #Haddr' #Hs
    unfold lfn_spec lfn_wp live_fn_wp
    imodintro
    iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre Hret Hargs Hdst Hcont
    iapply Hs $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
      %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre Hret Hargs Hdst [Hcont]
    · ipureintro; exact hp
    · iintro %rv %cth %hj ⟨⟨%hrv, Hmint⟩, Hpool⟩ Hpts
      iapply Hcont $$ %rv %cth [] [Hmint Hpool] Hpts
      · ipureintro; exact hj
      · isplitl [Hmint]
        · isplitr; · ipureintro; exact hrv
          imod Hmint with ⟨%q, %w, %u, Hshr⟩
          imodintro
          iexists q, w, u
          isplitr; · iexact Haddr'
          iexact Hshr
        · iexact Hpool
  iapply hmono $$ Haddr Houter

/-- Inner initializer `lfn_spec` bridge for a `.lazy` global in `sglob.entries`, wrapping
    `promotedCache_lazyHiSync_inner_lfn_spec`. -/
theorem StaticGlobalEnv.access_lazy_inner (sglob : StaticGlobalEnv T GF Eff pc)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (TermPost : TerminationInfo → IProp GF)
    {lockName : GlobalName} (hlock : sglob.lockName? = some lockName)
    {e : StaticGlobalEntry T GF Eff pc}
    {flagName retBufName : GlobalName} {pointee : PointeeInfo}
    {hlay_pt : pointee.layout.metaKind = .None} {InitRes : IProp GF} {vaultN : Namespace}
    (hmem : e ∈ sglob.entries)
    (hbak : e.backing = .lazy flagName retBufName pointee hlay_pt InitRes vaultN)
    (func : Function) (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName)
    (hwf : PromotedCacheInnerWf func flagName retBufName (.Ptr (.Ref .Immutable pointee))
      retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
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
        staticInitLockInv T sglob.lockN pc.env lockName sglob.allCacheEntries -∗ InitRes -∗ NaPool γt F -∗
        live_frame_ret_pts T pc.env fr ret_ptr (.Ptr (.Ref .Immutable pointee)) -∗
        (∀ (fr' : StackFrame (BasicMem T)) (v : LLBCVal),
          ⌜fr'.func = func ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
            fr'.next_block = storeRetBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
            fr'.locals = ⟨[(retLocal, ret_ptr)]⟩⌝ ∗
          stackSlotTok T rid .Stack ret_ptr.addr rsz ral ∗
          live_place_pts T pc.env (cachePlace ret_ptr) (.own 1) (.Ptr e.place.ptr)
            (.Ptr (.Ref .Immutable pointee)) ∗
          e.H.ownHiPlace γt e.place e.hiVal v ∗ NaPool γt F -∗
          exits storeRetBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up }) -∗
        cfg_region_wp pc.env TermPost tid exits
          { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up }) :
    let entry := lazyHiSyncCacheEntry e.H flagName retBufName pointee e.place e.hiVal InitRes vaultN
    sglob.inv ∗
      cacheCheckDerefProp T pc.env TermPost (.Ptr (.Ref .Immutable pointee))
        (lazyRefPromotedPred e.H e.place e.hiVal vaultN) ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env entry 0)
          Post := fun _ ret_val => iprop(lazyRefPromotedPred e.H e.place e.hiVal vaultN ret_val ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env entry fPub) } := by
  intro entry
  iintro ⟨#Hinv, #Hderef⟩
  ihave #HlockInv := sglob.staticInitLockInv_of_inv hlock $$ Hinv
  have hmem_c : entry ∈ sglob.allCacheEntries := sglob.mem_allCacheEntries_of_lazy hmem hbak
  iapply (promotedCache_lazyHiSync_inner_lfn_spec hwide TermPost sglob.lockN vaultN func lockName
    sglob.allCacheEntries e.H flagName retBufName pointee e.place e.hiVal InitRes
    retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
    hwf hmem_c hret_wf hu8_wf hunit_wf hLocalsValid hmax1 Hbody)
  isplitr; · iexact HlockInv
  iexact Hderef

/-- Fast-path lock-free `AtomicLoad` WP bridge for a `.lazy` global in `sglob.entries`. -/
theorem StaticGlobalEnv.access_lazy_atomicLoad (sglob : StaticGlobalEnv T GF Eff pc)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T))
    {lockName : GlobalName} (hlock : sglob.lockName? = some lockName)
    {e : StaticGlobalEntry T GF Eff pc}
    {flagName retBufName : GlobalName} {pointee : PointeeInfo}
    {hlay_pt : pointee.layout.metaKind = .None} {InitRes : IProp GF} {vaultN : Namespace}
    (hmem : e ∈ sglob.entries)
    (hbak : e.backing = .lazy flagName retBufName pointee hlay_pt InitRes vaultN)
    (flagPtr : ThinPointer (BasicProvenance Unit))
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : pc.env.global_ptrs.get flagName = some flagPtr) :
    sglob.inv ⊢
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
              ▷ ⌜v = .Ptr e.place.ptr⌝ ∗
              ▷ lazyHiSyncPayload e.H e.place e.hiVal vaultN) }} := by
  iintro #Hinv
  ihave #HlockInv := sglob.staticInitLockInv_of_inv hlock $$ Hinv
  have hmem_c := sglob.mem_allCacheEntries_of_lazy hmem hbak
  iapply (promotedCache_lazyHiSync_atomicLoad_unlocked SpawnOblig TermPost tid self sglob.lockN vaultN
    lockName sglob.allCacheEntries e.H flagName retBufName pointee e.place e.hiVal InitRes
    flagPtr hmem_c hmax1 hgetF)
  iexact HlockInv

/-! ### `PromotedCache4Cfg` Integration on `StaticGlobalEnv` -/

/-- When `sglob.prom4Cfg? = some cfg` and there are no extra lazy statics (`sglob.lazyEntries = []`),
    `sglob.inv` directly entails `promotedCache4Inv T sglob.lockN pc.env cfg`. -/
theorem StaticGlobalEnv.promotedCache4Inv_of_inv (sglob : StaticGlobalEnv T GF Eff pc)
    {cfg : PromotedCache4Cfg} (hcfg : sglob.prom4Cfg? = some cfg)
    (hnoLazy : sglob.lazyEntries = []) :
    sglob.inv ⊢@{IProp GF} promotedCache4Inv T sglob.lockN pc.env cfg := by
  iintro #Hinv
  have hln := sglob.hLockCfg cfg hcfg
  ihave #HlockInv := sglob.staticInitLockInv_of_inv hln $$ Hinv
  have heq : sglob.allCacheEntries = cfg.toCacheEntries pc.env := by
    simp [StaticGlobalEnv.allCacheEntries, StaticGlobalEnv.allPromEntries,
      StaticGlobalEnv.prom4Entries, hcfg, hnoLazy, PromotedCache4Cfg.toCacheEntries]
  unfold promotedCache4Inv
  rw [← heq]
  iexact HlockInv

theorem StaticGlobalEnv.mem_allCacheEntries_layout (sglob : StaticGlobalEnv T GF Eff pc)
    {cfg : PromotedCache4Cfg} (hcfg : sglob.prom4Cfg? = some cfg) :
    (cfg.layoutEntryHi (T := T) (GF := GF)).toCacheEntry ∈ sglob.allCacheEntries := by
  have h1 : (cfg.layoutEntryHi (T := T) (GF := GF)).toCacheEntry ∈
      sglob.prom4Entries.map (·.toCacheEntry) := by
    simp [StaticGlobalEnv.prom4Entries, hcfg]
  simpa [StaticGlobalEnv.allCacheEntries, StaticGlobalEnv.allPromEntries, List.map_append] using
    List.mem_append_left (sglob.lazyEntries.map (·.toCacheEntry)) h1

theorem StaticGlobalEnv.mem_allCacheEntries_zst (sglob : StaticGlobalEnv T GF Eff pc)
    {cfg : PromotedCache4Cfg} (hcfg : sglob.prom4Cfg? = some cfg) :
    (cfg.zstEntryHi (T := T) (GF := GF) pc.env).toCacheEntry ∈ sglob.allCacheEntries := by
  have h1 : (cfg.zstEntryHi (T := T) (GF := GF) pc.env).toCacheEntry ∈
      sglob.prom4Entries.map (·.toCacheEntry) := by
    simp [StaticGlobalEnv.prom4Entries, hcfg]
  simpa [StaticGlobalEnv.allCacheEntries, StaticGlobalEnv.allPromEntries, List.map_append] using
    List.mem_append_left (sglob.lazyEntries.map (·.toCacheEntry)) h1

theorem StaticGlobalEnv.mem_allCacheEntries_isizeMax (sglob : StaticGlobalEnv T GF Eff pc)
    {cfg : PromotedCache4Cfg} (hcfg : sglob.prom4Cfg? = some cfg) :
    (cfg.isizeMaxEntryHi (T := T) (GF := GF)).toCacheEntry ∈ sglob.allCacheEntries := by
  have h1 : (cfg.isizeMaxEntryHi (T := T) (GF := GF)).toCacheEntry ∈
      sglob.prom4Entries.map (·.toCacheEntry) := by
    simp [StaticGlobalEnv.prom4Entries, hcfg]
  simpa [StaticGlobalEnv.allCacheEntries, StaticGlobalEnv.allPromEntries, List.map_append] using
    List.mem_append_left (sglob.lazyEntries.map (·.toCacheEntry)) h1

theorem StaticGlobalEnv.mem_allCacheEntries_usizeMax (sglob : StaticGlobalEnv T GF Eff pc)
    {cfg : PromotedCache4Cfg} (hcfg : sglob.prom4Cfg? = some cfg) :
    (cfg.usizeMaxEntryHi (T := T) (GF := GF)).toCacheEntry ∈ sglob.allCacheEntries := by
  have h1 : (cfg.usizeMaxEntryHi (T := T) (GF := GF)).toCacheEntry ∈
      sglob.prom4Entries.map (·.toCacheEntry) := by
    simp [StaticGlobalEnv.prom4Entries, hcfg]
  simpa [StaticGlobalEnv.allCacheEntries, StaticGlobalEnv.allPromEntries, List.map_append] using
    List.mem_append_left (sglob.lazyEntries.map (·.toCacheEntry)) h1

/-- `PromotedCache4` outer `LAYOUT` `lfn_spec` directly from `sglob.inv` (even alongside user lazy statics). -/
theorem StaticGlobalEnv.prom4_layout_outer_lfn_spec (sglob : StaticGlobalEnv T GF Eff pc)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (TermPost : TerminationInfo → IProp GF)
    {cfg : PromotedCache4Cfg} (hcfg : sglob.prom4Cfg? = some cfg)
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
    sglob.inv ∗
      lfn_spec pc TermPost innerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env (cfg.layoutEntryHi (T := T)).toCacheEntry 0)
          Post := fun _ ret_val => iprop(⌜ret_val = stdLayoutVal cfg.layout.elemSize cfg.layout.elemAlign⌝ ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env (cfg.layoutEntryHi (T := T)).toCacheEntry fPub) } ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun _ ret_val => iprop(⌜ret_val = stdLayoutVal cfg.layout.elemSize cfg.layout.elemAlign⌝) } := by
  iintro ⟨#Hinv, #Hinner⟩
  ihave #HlockInv := sglob.staticInitLockInv_of_inv (sglob.hLockCfg cfg hcfg) $$ Hinv
  iapply (lfn_spec_promotedCacheOuter_noDeps_noSafePtrs hwide pc TermPost sglob.lockN func cfg.lockName
    sglob.allCacheEntries (cfg.layoutEntryHi (T := T)).toCacheEntry innerFnName innerFn
    retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf (sglob.mem_allCacheEntries_layout hcfg) hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    stdLayoutTy_hasNoSafePtrs innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid
    hInnerConv hInnerRet hAbi hInnerArgs)
  isplitr; · iexact HlockInv
  iexact Hinner

/-- `PromotedCache4` outer `ZST` `&Global` `lfn_spec` directly from `sglob.inv`. -/
theorem StaticGlobalEnv.prom4_zst_outer_lfn_spec (sglob : StaticGlobalEnv T GF Eff pc)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (TermPost : TerminationInfo → IProp GF)
    {cfg : PromotedCache4Cfg} (hcfg : sglob.prom4Cfg? = some cfg)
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
    sglob.inv ∗
      lfn_spec pc TermPost innerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env (cfg.zstEntryHi (T := T) pc.env).toCacheEntry 0)
          Post := fun _ ret_val => iprop(promotedZstConstPred pc.env cfg.zst.targetName ret_val ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env (cfg.zstEntryHi (T := T) pc.env).toCacheEntry fPub) } ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun _ ret_val => promotedZstConstPred pc.env cfg.zst.targetName ret_val } := by
  iintro ⟨#Hinv, #Hinner⟩
  ihave #HlockInv := sglob.staticInitLockInv_of_inv (sglob.hLockCfg cfg hcfg) $$ Hinv
  iapply (lfn_spec_promotedCacheOuter_noDeps hwide pc TermPost sglob.lockN func cfg.lockName
    sglob.allCacheEntries (cfg.zstEntryHi (T := T) pc.env).toCacheEntry innerFnName innerFn
    retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf (sglob.mem_allCacheEntries_zst hcfg) hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs)
  isplitr; · iexact HlockInv
  isplitr; · iapply promotedZstConst_cacheCheckDerefProp _ _ _ _ cfg.zst.hlay_pt
  iexact Hinner

/-- `PromotedCache4` outer `isize::MAX` `lfn_spec` directly from `sglob.inv`. -/
theorem StaticGlobalEnv.prom4_isizeMax_outer_lfn_spec (sglob : StaticGlobalEnv T GF Eff pc)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (TermPost : TerminationInfo → IProp GF)
    {cfg : PromotedCache4Cfg} (hcfg : sglob.prom4Cfg? = some cfg)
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
    sglob.inv ∗
      lfn_spec pc TermPost innerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env (cfg.isizeMaxEntryHi (T := T)).toCacheEntry 0)
          Post := fun _ ret_val => iprop(⌜ret_val = .Int stdIsizeMax⌝ ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env (cfg.isizeMaxEntryHi (T := T)).toCacheEntry fPub) } ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun _ ret_val => iprop(⌜ret_val = .Int stdIsizeMax⌝) } := by
  iintro ⟨#Hinv, #Hinner⟩
  ihave #HlockInv := sglob.staticInitLockInv_of_inv (sglob.hLockCfg cfg hcfg) $$ Hinv
  iapply (lfn_spec_promotedCacheOuter_noDeps_noSafePtrs hwide pc TermPost sglob.lockN func cfg.lockName
    sglob.allCacheEntries (cfg.isizeMaxEntryHi (T := T)).toCacheEntry innerFnName innerFn
    retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf (sglob.mem_allCacheEntries_isizeMax hcfg) hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    (by simp [Ty.hasNoSafePtrs]) innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid
    hInnerConv hInnerRet hAbi hInnerArgs)
  isplitr; · iexact HlockInv
  iexact Hinner

/-- `PromotedCache4` outer `usize::MAX` `lfn_spec` directly from `sglob.inv`. -/
theorem StaticGlobalEnv.prom4_usizeMax_outer_lfn_spec (sglob : StaticGlobalEnv T GF Eff pc)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (TermPost : TerminationInfo → IProp GF)
    {cfg : PromotedCache4Cfg} (hcfg : sglob.prom4Cfg? = some cfg)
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
    sglob.inv ∗
      lfn_spec pc TermPost innerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env (cfg.usizeMaxEntryHi (T := T)).toCacheEntry 0)
          Post := fun _ ret_val => iprop(⌜ret_val = .Int stdUsizeMax⌝ ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env (cfg.usizeMaxEntryHi (T := T)).toCacheEntry fPub) } ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun _ ret_val => iprop(⌜ret_val = .Int stdUsizeMax⌝) } := by
  iintro ⟨#Hinv, #Hinner⟩
  ihave #HlockInv := sglob.staticInitLockInv_of_inv (sglob.hLockCfg cfg hcfg) $$ Hinv
  iapply (lfn_spec_promotedCacheOuter_noDeps_noSafePtrs hwide pc TermPost sglob.lockN func cfg.lockName
    sglob.allCacheEntries (cfg.usizeMaxEntryHi (T := T)).toCacheEntry innerFnName innerFn
    retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf (sglob.mem_allCacheEntries_usizeMax hcfg) hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1
    (by simp [Ty.hasNoSafePtrs]) innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid
    hInnerConv hInnerRet hAbi hInnerArgs)
  isplitr; · iexact HlockInv
  iexact Hinner

end LazyAndPromotedCache4Access

/-! ## Section 6: `SymState.staticLoans` Coherence -/

section StaticLoansCoherence

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- A static loan `ℓ : LLBC.Loan` with symbolic type `symTy` is backed by a registered
    `StaticGlobalEntry` in `sglob.entries`. -/
def StaticGlobalEnv.StaticLoanEntryMatches (sglob : StaticGlobalEnv T GF Eff pc)
    (ℓ : LLBC.Loan) (symTy : Aeneas.Sym.SymTy) : Prop :=
  ∃ e ∈ sglob.entries, e.staticLoan = ℓ ∧ e.symTy = symTy

/-- Coherence invariant connecting `SymState.staticLoans : Std.ExtTreeMap LLBC.Loan SymTy compare`
    to `StaticGlobalEnv` (`sglob`). -/
def StaticGlobalEnv.StaticLoansWf (sglob : StaticGlobalEnv T GF Eff pc)
    (staticLoans : Std.ExtTreeMap LLBC.Loan Aeneas.Sym.SymTy compare) : Prop :=
  ∀ ℓ symTy, staticLoans[ℓ]? = some symTy → sglob.StaticLoanEntryMatches ℓ symTy

theorem StaticGlobalEnv.StaticLoansWf_empty (sglob : StaticGlobalEnv T GF Eff pc) :
    sglob.StaticLoansWf (∅ : Std.ExtTreeMap LLBC.Loan Aeneas.Sym.SymTy compare) := by
  intro ℓ symTy h
  rw [Std.ExtTreeMap.getElem?_empty] at h
  cases h

theorem StaticGlobalEnv.StaticLoansWf_insert (sglob : StaticGlobalEnv T GF Eff pc)
    {staticLoans : Std.ExtTreeMap LLBC.Loan Aeneas.Sym.SymTy compare}
    {ℓ : LLBC.Loan} {symTy : Aeneas.Sym.SymTy}
    (hwf : sglob.StaticLoansWf staticLoans)
    (hmat : sglob.StaticLoanEntryMatches ℓ symTy) :
    sglob.StaticLoansWf (staticLoans.insert ℓ symTy) := by
  intro ℓ' symTy' hget
  rw [Std.ExtTreeMap.getElem?_insert] at hget
  split at hget
  · rename_i hcmp
    have heq : ℓ = ℓ' := Std.LawfulEqOrd.eq_of_compare hcmp
    cases hget
    subst heq
    exact hmat
  · exact hwf ℓ' symTy' hget

theorem StaticGlobalEnv.StaticLoansWf_setStaticLoan (sglob : StaticGlobalEnv T GF Eff pc)
    {Ω : SymState} {ℓ : LLBC.Loan} {symTy : Aeneas.Sym.SymTy}
    (hwf : sglob.StaticLoansWf Ω.staticLoans)
    (hmat : sglob.StaticLoanEntryMatches ℓ symTy) :
    sglob.StaticLoansWf (Ω.setStaticLoan ℓ symTy).staticLoans :=
  sglob.StaticLoansWf_insert hwf hmat

theorem StaticGlobalEnv.StaticLoanEntryMatches_of_lookupByLoan
    {sglob : StaticGlobalEnv T GF Eff pc} {ℓ : LLBC.Loan} {e : StaticGlobalEntry T GF Eff pc}
    (h : sglob.lookupByLoan? ℓ = some e) :
    sglob.StaticLoanEntryMatches ℓ e.symTy :=
  ⟨e, sglob.lookupByLoan?_some_mem h, sglob.lookupByLoan?_some_loan h, rfl⟩

end StaticLoansCoherence

/-! ## Section 7: Structural Sanity Checks -/

section SanityChecks

example {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (sglob : StaticGlobalEnv T GF Eff pc) :
    Persistent (PROP := IProp GF) sglob.inv :=
  inferInstance

example {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (e : StaticGlobalEntry T GF Eff pc) :
    Persistent (PROP := IProp GF) e.entryInv :=
  inferInstance

example {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} :
    ⊢@{IProp GF} (StaticGlobalEnv.empty (T := T) (GF := GF) (Eff := Eff) (pc := pc)).inv :=
  StaticGlobalEnv.inv_empty

example (gid : MiniRust.LLBC.GlobalDeclId) :
    (↑(staticLitN gid) : CoPset) ⊆ (↑syncN : CoPset) :=
  staticLitN_sub_syncN gid

example (gid : MiniRust.LLBC.GlobalDeclId) :
    (↑(staticLazyN gid) : CoPset) ⊆ (↑syncN : CoPset) :=
  staticLazyN_sub_syncN gid

example : staticN ## lazyHiVaultN :=
  staticN_disj_lazyHiVaultN

end SanityChecks

end Aeneas.IrisWP
