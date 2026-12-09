/-
  LLBC Value-Level Copy & Shared-Copy Extraction (`LLBC/ValCopy.lean`).

  Wave 3B companion module proving semantic `Copy` duplication (`IsCopyApp`, `IsCopyPoly`)
  and shared-place copy extraction (`IsShrCopyApp`, `IsShrCopyPoly`), closure-based `CopyNode` /
  `CopyApp` / `CopyPoly` derivations, zero-boilerplate primitive & `&T` corollaries, and
  persistence for `concretizesPoly`.
-/
import Proofs.LLBC.Reorg

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC.IrisExt

/-! ## Section 1: `IsCopyPred` / Value-Level Duplication Helpers (`Copy` & Deep-Freeze) -/

section CopyPredicates

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Semantic `Copy` property on a base/associated `SemTyInterp`: `ownNoAddr` can be duplicated. -/
def IsCopyInterp (I : SemTyInterp T GF pc) : Prop :=
  ∀ (γt : LLBCThreadId) (v : LLBCVal),
    I.ownNoAddr γt v ⊢@{IProp GF} I.ownNoAddr γt v ∗ I.ownNoAddr γt v

/-- Outermost non-loan, non-`.bot` guard for `LLBCVal`: matches exactly when `evalOwnNoAddr`
    skips its `outerLoanNoAddr?` branch. -/
def LLBCVal.isNonLoanNonBot : LLBCVal → Prop
  | .bot | .loanMut _ | .loanShr _ _ => False
  | _ => True

/-- Shared-place copy extraction on a `SemTyInterp`: unpacks `live_place_pts (.own q)`,
    a closing wand back to `I.shrPlace`, `I.concretizes`, `I.ownNoAddr`, and `isNonLoanNonBot`. -/
def IsShrCopyInterp (pc : ProgCtx T) (I : SemTyInterp T GF pc) : Prop :=
  ∀ (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v_sh : LLBCVal),
    I.shrPlace γt q p v_sh ⊢@{IProp GF}
      ∃ mv, ⌜v_sh.isNonLoanNonBot⌝ ∗
        live_place_pts T pc.env p (.own q) mv I.resolvedTy.ty ∗
        (live_place_pts T pc.env p (.own q) mv I.resolvedTy.ty -∗ I.shrPlace γt q p v_sh) ∗
        I.concretizes v_sh mv ∗
        I.ownNoAddr γt v_sh

/-- Semantic `Copy` property at `TyApp`: `(evalTyAppPreds κ t).ownNoAddr` is duplicable. -/
def IsCopyApp (κ : InstCtx T GF pc sem) (t : TyApp) : Prop :=
  ∀ (γt : LLBCThreadId) (v : LLBCVal),
    (evalTyAppPreds κ t).ownNoAddr γt v ⊢@{IProp GF}
      (evalTyAppPreds κ t).ownNoAddr γt v ∗ (evalTyAppPreds κ t).ownNoAddr γt v

/-- Polymorphic type ID wrapper for `IsCopyApp`. -/
def IsCopyPoly (κ : InstCtx T GF pc sem) (pty : PolyTyId) : Prop :=
  IsCopyApp κ (TyApp.ofPoly κ pty)

/-- Shared-copy extraction at `TyApp`: `(evalTyAppPreds κ t).shrPlace γt q p v_sh` projects
    a read-only `live_place_pts T pc.env p (.own q) mv rty.ty` with closing wand,
    `concretizesApp κ t v_sh mv 64`, and `(evalTyAppPreds κ t).ownNoAddr γt v_sh`. -/
def IsShrCopyApp (κ : InstCtx T GF pc sem) (t : TyApp) (rty : ResolvedTy) : Prop :=
  ∀ (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v_sh : LLBCVal),
    (evalTyAppPreds κ t).shrPlace γt q p v_sh ⊢@{IProp GF}
      ∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
        (live_place_pts T pc.env p (.own q) mv rty.ty -∗
          (evalTyAppPreds κ t).shrPlace γt q p v_sh) ∗
        concretizesApp κ t v_sh mv 64 ∗
        (evalTyAppPreds κ t).ownNoAddr γt v_sh

/-- Polymorphic type ID wrapper for `IsShrCopyApp`. -/
def IsShrCopyPoly (κ : InstCtx T GF pc sem) (pty : PolyTyId) (rty : ResolvedTy) : Prop :=
  IsShrCopyApp κ (TyApp.ofPoly κ pty) rty

/-- Single-node syntactic `Copy` condition for polymorphic applications `TyApp.polyWith nst ...`:
    forbids `&mut T`, `Box`, `UnsafeCell`/`UnsafePinned`, custom `sem.adtEnv` ADTs, and
    non-primitive `.Pattern` bases. -/
def CopyPolyNode (κ : InstCtx T GF pc sem) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp)) : Prop :=
  ∀ rty, TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty →
    match getPolyTy? pc.bundle id with
    | .ok (.Ref .Mutable _) => False
    | .ok (.Box _ _) => False
    | .ok (.Pattern base _) =>
      ∃ bpty, getPolyTy? pc.bundle base = .ok bpty ∧
        match bpty with
        | .Int _ | .Bool | .Char | .RawByte | .FnDef | .FnPtr
        | .RawPtr _ | .DynMetadata _ | .VTablePtr _ => True
        | _ => False
    | .ok (.Adt declId _ _ _) =>
      ∀ adt, findAdt? pc.bundle declId = .ok adt →
        sem.adtEnv declId = none ∧ adt.isBox = false ∧ (adt.isUnsafeCell || adt.isUnsafePinned) = false
    | _ => True

/-- Single-node syntactic `Copy` condition on `t : TyApp`: forbids `&mut T`, `Box`,
    `UnsafeCell`/`UnsafePinned`, custom `sem.adtEnv` ADTs, and non-primitive `.Pattern` bases,
    while requiring `IsCopyInterp` / `IsShrCopyInterp` on `.base` and `.assoc` parameters. -/
def CopyNode (κ : InstCtx T GF pc sem) : TyApp → Prop
  | .base i =>
    ∀ I, κ.tyArgs[i]? = some I → IsCopyInterp I ∧ IsShrCopyInterp pc I
  | .assoc c a =>
    ∀ I, κ.traitArgs[c]?.bind (·.assocSem a) = some I → IsCopyInterp I ∧ IsShrCopyInterp pc I
  | .poly id tyApps cArgs trArgs => CopyPolyNode κ true id tyApps cArgs trArgs
  | .polyNoTrees id tyApps cArgs trArgs => CopyPolyNode κ false id tyApps cArgs trArgs

theorem CopyNode.polyWith {κ : InstCtx T GF pc sem} (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp)) :
    CopyNode κ (TyApp.polyWith nst id tyApps cArgs trArgs) =
      CopyPolyNode κ nst id tyApps cArgs trArgs := by
  cases nst <;> rfl

/-- Closure-based syntactic `Copy` predicate: every `TyApp` reachable via `TyAppStep κ`
    from `t` satisfies `CopyNode κ`. -/
def CopyApp (κ : InstCtx T GF pc sem) (t : TyApp) : Prop :=
  ∀ t', TyAppReachable κ t t' → CopyNode κ t'

theorem CopyApp.here {κ : InstCtx T GF pc sem} {t : TyApp} (h : CopyApp κ t) :
    CopyNode κ t :=
  h t (.refl t)

theorem CopyApp.step {κ : InstCtx T GF pc sem} {t t' : TyApp}
    (h : CopyApp κ t) (hs : TyAppStep κ t t') : CopyApp κ t' :=
  fun _ hr => h _ (.head hs hr)

theorem CopyApp.of_closed_set (κ : InstCtx T GF pc sem) (S : TyApp → Prop)
    (hnode : ∀ t, S t → CopyNode κ t)
    (hstep : ∀ t t', S t → TyAppStep κ t t' → S t') :
    ∀ t, S t → CopyApp κ t := by
  intro t ht t' hr
  induction hr with
  | refl t => exact hnode t ht
  | head hs _ ih => exact ih (hstep _ _ ht hs)

private theorem tyAppStep_ne_base_vc {κ : InstCtx T GF pc sem} {i : Nat} {t₁ t₂ : TyApp}
    (hs : TyAppStep κ t₁ t₂) : t₁ ≠ .base i := by
  intro heq
  cases hs <;> simp only [TyApp.polyWith] at heq <;> split at heq <;> cases heq

private theorem tyAppStep_ne_assoc_vc {κ : InstCtx T GF pc sem} {c a : Nat} {t₁ t₂ : TyApp}
    (hs : TyAppStep κ t₁ t₂) : t₁ ≠ .assoc c a := by
  intro heq
  cases hs <;> simp only [TyApp.polyWith] at heq <;> split at heq <;> cases heq

/-- `CopyApp` holds for a type variable `.base i` when the instantiation supplies `IsCopyInterp`
    and `IsShrCopyInterp`. -/
theorem CopyApp.base (κ : InstCtx T GF pc sem) (i : Nat)
    (h : ∀ I, κ.tyArgs[i]? = some I → IsCopyInterp I ∧ IsShrCopyInterp pc I) :
    CopyApp κ (.base i) := by
  intro t' hr
  cases hr with
  | refl _ => exact h
  | head hs _ => exact absurd rfl (tyAppStep_ne_base_vc hs)

/-- `CopyApp` holds for an associated type `.assoc c a` when the instantiation supplies
    `IsCopyInterp` and `IsShrCopyInterp`. -/
theorem CopyApp.assoc (κ : InstCtx T GF pc sem) (c a : Nat)
    (h : ∀ I, κ.traitArgs[c]?.bind (·.assocSem a) = some I → IsCopyInterp I ∧ IsShrCopyInterp pc I) :
    CopyApp κ (.assoc c a) := by
  intro t' hr
  cases hr with
  | refl _ => exact h
  | head hs _ => exact absurd rfl (tyAppStep_ne_assoc_vc hs)

/-- Polymorphic type ID wrapper for `CopyApp`. -/
def CopyPoly (κ : InstCtx T GF pc sem) (pty : PolyTyId) : Prop :=
  CopyApp κ (TyApp.ofPoly κ pty)

end CopyPredicates

/-! ### Enum `dq`-Fractional Split & Recombine Helpers (for `IsShrCopyApp` on Aligned Enums) -/

section EnumDqHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bigSepL_map_eq_ev {α β : Type _} (xs : List α) (f : α → β) (F : β → IProp GF) :
    ([∗list] y ∈ xs.map f, F y) = ([∗list] x ∈ xs, F (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, ih]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bigSepL_append_ev {α : Type _} (xs ys : List α) (F : α → IProp GF) :
    ([∗list] x ∈ xs ++ ys, F x) ⊣⊢@{IProp GF} ([∗list] x ∈ xs, F x) ∗ [∗list] x ∈ ys, F x := by
  induction xs with
  | nil =>
    simp only [List.nil_append]; rw [BigSepL.bigSepL_nil.to_eq]
    isplit
    · iintro H; isplitr; · itrivial
      · iexact H
    · iintro ⟨_, H⟩; iexact H
  | cons x xs ih =>
    simp only [List.cons_append]; rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
    isplit
    · iintro ⟨H0, Hrest⟩
      icases ih.mp $$ Hrest with ⟨H1, H2⟩
      isplitl [H0 H1]; · iframe H0 H1
      · iexact H2
    · iintro ⟨⟨H0, H1⟩, H2⟩
      isplitl [H0]; · iexact H0
      · iapply ih.mpr; iframe H1 H2

omit [LLBCBaseGS GF] in
private theorem place_meta_unpack_info_ev (p : MrPlace) (ty : Ty) (id : AllocId) (off : Offset) :
    place_meta T p ty id off ⊢@{IProp GF}
      (∃ kind ba asz aal, ⌜p.ptr.thin_pointer.provenance = some (id, ())⌝ ∗
        alloc_info (T := T) id kind ba asz aal) ∗ place_meta T p ty id off := by
  unfold place_meta
  iintro ⟨%kind, %ba, %asz, %aal, %sz, %al, %hp, #Hi⟩
  isplitr
  · iexists kind, ba, asz, aal
    isplitr; · ipureintro; exact hp.2.1
    iexact Hi
  · iexists kind, ba, asz, aal, sz, al
    isplitr; · ipureintro; exact hp
    iexact Hi

omit [LLBCBaseGS GF] in
private theorem live_place_pts_raw_iff_slice_ev
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : List ByteVal) (ty : Ty) (sz : Size) (al : Align)
    (hlay : ty.layout? T = some (.Sized sz al)) :
    live_place_pts_raw T env p dq bs ty ⊣⊢@{IProp GF}
      iprop(∃ id off, place_meta T p ty id off ∗
        ⌜bs.length = sz.bytesNat⌝ ∗
        live_slice_pts (T := T) id off dq bs) := by
  unfold live_place_pts_raw live_slice_pts place_meta
  rw [hlay]
  isplit
  · iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hi, Hs⟩
    have hsz : sz' = sz := by cases hp.2.2.2.1; rfl
    have hal : al' = al := by cases hp.2.2.2.1; rfl
    subst hsz hal
    iexists id, off
    isplitr
    · iexists kind, ba, asz, aal, sz', al'
      isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
      iexact Hi
    · isplitr; · ipureintro; exact hp.2.2.2.2.2.2
      iexact Hs
  · iintro ⟨%id, %off, ⟨%kind, %ba, %asz, %aal, %sz', %al', %hp, #Hi⟩, %hlen, Hs⟩
    iexists id, kind, ba, asz, aal, off, sz', al'
    have hsz : sz' = sz := by cases hp.2.2.2.1; rfl
    isplitr
    · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hsz ▸ hlen⟩
    iframe Hi Hs

omit [Target T] [LLBCBaseGS GF] in
private theorem live_slice_pts_extract_hasz_ev
    (id : AllocId) (off : Offset) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    {bs : List ByteVal} (hne : bs.length > 0) :
    alloc_info (T := T) id kind ba asz aal ∗ live_slice_pts (T := T) id off dq bs ⊢@{IProp GF}
      ⌜asz.bytesNat > 0⌝ := by
  cases bs with
  | nil => simp at hne
  | cons b bs' =>
    unfold live_slice_pts live_byte_pts
    rw [BigSepL.bigSepL_cons.to_eq]
    iintro ⟨#Hi, ⟨%kind', %ba', %asz', %aal', %hpos, #Hi', _, _⟩, _⟩
    ihave %heq := alloc_info_agree id kind kind' ba ba' asz asz' aal aal' $$ Hi Hi'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    ipureintro; exact hpos

omit [Target T] [LLBCBaseGS GF] in
private theorem bigSepL_live_slice_pts_extract_hasz_ev
    {α : Type _} (xs : List α) (f_off : α → Offset) (f_bs : α → List ByteVal)
    (id : AllocId) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hsum : (xs.map (fun x => (f_bs x).length)).sum > 0) :
    alloc_info (T := T) id kind ba asz aal ∗
      ([∗list] x ∈ xs, live_slice_pts (T := T) id (f_off x) dq (f_bs x)) ⊢@{IProp GF}
      ⌜asz.bytesNat > 0⌝ := by
  induction xs with
  | nil => simp at hsum
  | cons x xs' ih =>
    rw [BigSepL.bigSepL_cons.to_eq]
    simp only [List.map_cons, List.sum_cons] at hsum
    by_cases hx : (f_bs x).length > 0
    · iintro ⟨#Hi, Hx, _⟩
      iapply (live_slice_pts_extract_hasz_ev id (f_off x) dq kind ba asz aal hx)
      iframe Hi Hx
    · have hxs : (xs'.map (fun x => (f_bs x).length)).sum > 0 := by omega
      iintro ⟨#Hi, _, Hxs⟩
      iapply (ih hxs)
      iframe Hi Hxs

omit [Target T] [LLBCBaseGS GF] in
private theorem bigSepL_live_slice_pts_nil_ev
    {α : Type _} (xs : List α) (f_off : α → Offset) (f_bs : α → List ByteVal)
    (id : AllocId) (dq : DFrac)
    (hnil : ∀ x ∈ xs, f_bs x = []) :
    ([∗list] x ∈ xs, live_slice_pts (T := T) id (f_off x) dq (f_bs x)) ⊣⊢@{IProp GF} iprop(emp) := by
  induction xs with
  | nil => rw [BigSepL.bigSepL_nil.to_eq]; exact BIBase.BiEntails.rfl
  | cons x xs' ih =>
    rw [BigSepL.bigSepL_cons.to_eq, hnil x (by simp), (live_slice_pts_nil (T := T) (GF := GF) id (f_off x) dq).to_eq]
    have hih := ih (fun y hy => hnil y (by simp [hy]))
    rw [hih.to_eq]
    isplit
    · iintro ⟨_, _⟩; itrivial
    · iintro _; isplitr <;> itrivial

omit [LLBCBaseGS GF] in
private theorem bigSepL_live_slice_pts_iff_raw_and_alive_ev
    {α : Type _} (xs : List α) (f_off : α → Offset) (f_bs : α → List ByteVal)
    (id : AllocId) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hasz : asz.bytesNat > 0) :
    alloc_info (T := T) id kind ba asz aal ∗
      ([∗list] x ∈ xs, live_slice_pts (T := T) id (f_off x) dq (f_bs x)) ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] x ∈ xs, alloc_slice_pts id (f_off x) dq (f_bs x)) ∗
        alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          ((xs.map (fun x => (f_bs x).length)).sum) := by
  induction xs with
  | nil =>
    rw [BigSepL.bigSepL_nil.to_eq, BigSepL.bigSepL_nil.to_eq]
    simp only [List.map_nil, List.sum_nil]
    rw [(alloc_alive_nat_zero (T := T) (GF := GF) id kind asz dq (qp_nat_inv asz.bytesNat hasz)).to_eq]
    isplit
    · iintro ⟨#Hi, _⟩; isplitr; · iexact Hi
      isplitr <;> itrivial
    · iintro ⟨#Hi, _, _⟩; isplitr; · iexact Hi
      itrivial
  | cons x xs' ih =>
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
    simp only [List.map_cons, List.sum_cons]
    have hadd : (alloc_alive_nat (GF := GF) T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
        ((f_bs x).length + (xs'.map (fun x => (f_bs x).length)).sum)) ⊣⊢
        (alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) (f_bs x).length ∗
         alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
           (xs'.map (fun x => (f_bs x).length)).sum) := by
      have hsum := alloc_alive_nat_sum (T := T) (GF := GF) id kind asz dq (qp_nat_inv asz.bytesNat hasz)
        [(f_bs x).length, (xs'.map (fun x => (f_bs x).length)).sum]
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
      rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_nil.to_eq] at hsum
      isplit
      · iintro Ha; ihave H := hsum.mp $$ Ha; icases H with ⟨H1, H2, _⟩; iframe H1 H2
      · iintro ⟨H1, H2⟩; iapply hsum.mpr; iframe H1 H2
    have hx := live_slice_pts_iff_raw_and_alive_nat (T := T) (GF := GF) id (f_off x) dq kind ba asz aal hasz (f_bs x)
    isplit
    · iintro ⟨#Hi, Hx, Hxs⟩
      icases hx.mp $$ [Hi Hx] with ⟨_, Hrx, Hax⟩
      · iframe Hi Hx
      icases ih.mp $$ [Hi Hxs] with ⟨_, Hrxs, Haxs⟩
      · iframe Hi Hxs
      isplitr; · iexact Hi
      iframe Hrx Hrxs
      iapply hadd.mpr; iframe Hax Haxs
    · iintro ⟨#Hi, ⟨Hrx, Hrxs⟩, Ha⟩
      icases hadd.mp $$ Ha with ⟨Hax, Haxs⟩
      icases hx.mpr $$ [Hi Hrx Hax] with ⟨_, Hx⟩
      · iframe Hi Hrx Hax
      icases ih.mpr $$ [Hi Hrxs Haxs] with ⟨_, Hxs⟩
      · iframe Hi Hrxs Haxs
      iframe Hi Hx Hxs

omit [LLBCBaseGS GF] in
private theorem live_slice_pts_split_intervals_ev
    (id : AllocId) (off : Offset) (dq : DFrac) (totalSize : Size)
    (ivs : List (Offset × Size)) (bs : List ByteVal)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hb : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw)
    (hpw : List.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) ivs)
    (hlen : bs.length = totalSize.raw) :
    alloc_info (T := T) id kind ba asz aal ∗ live_slice_pts (T := T) id off dq bs ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] iv ∈ ivs,
          live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ∗
        ([∗list] g ∈ complementGaps totalSize ivs,
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) := by
  have hsplit := alloc_slice_pts_split_intervals (T := T) (GF := GF) id off dq totalSize ivs bs hb hpw hlen
  have hiv_len : (ivs.map (fun iv => (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat).length)).sum =
      (ivs.map (fun iv => iv.2.bytesNat)).sum := by
    congr 1; apply List.map_congr_left
    intro iv hiv; exact subsliceBytes_length bs iv.1.bytesNat iv.2.bytesNat (hlen ▸ hb iv hiv)
  have hg_len : ((complementGaps totalSize ivs).map (fun g => (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length)).sum =
      ((complementGaps totalSize ivs).map (fun g => g.2.bytesNat)).sum := by
    congr 1; apply List.map_congr_left
    intro g hg
    have hgb := (complementGaps_mem_bounded totalSize ivs hb hpw g hg).1
    exact subsliceBytes_length bs g.1.bytesNat g.2.bytesNat (hlen ▸ hgb)
  have hsum := complementGaps_sum totalSize ivs hb hpw
  by_cases hzero : totalSize.bytesNat = 0
  · have hlen0 : bs.length = 0 := by simpa [Size.bytesNat] using hlen.trans hzero
    have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero hlen0
    have hiv0 : ∀ iv ∈ ivs, subsliceBytes ([] : List ByteVal) iv.1.bytesNat iv.2.bytesNat = [] := by
      intro iv hiv
      apply List.eq_nil_of_length_eq_zero
      have h1 := subsliceBytes_length ([] : List ByteVal) iv.1.bytesNat iv.2.bytesNat (by
        have := hb iv hiv; simp only [Size.bytesNat] at hzero ⊢; simp; omega)
      have h2 := hb iv hiv
      simp only [Size.bytesNat] at hzero h1 ⊢; omega
    have hg0 : ∀ g ∈ complementGaps totalSize ivs, subsliceBytes ([] : List ByteVal) g.1.bytesNat g.2.bytesNat = [] := by
      intro g hg
      apply List.eq_nil_of_length_eq_zero
      have hgb := (complementGaps_mem_bounded totalSize ivs hb hpw g hg).1
      have h1 := subsliceBytes_length ([] : List ByteVal) g.1.bytesNat g.2.bytesNat (by
        simp only [Size.bytesNat] at hzero ⊢; simp; omega)
      simp only [Size.bytesNat] at hzero h1 ⊢; omega
    subst hbs0
    rw [(live_slice_pts_nil (T := T) (GF := GF) id off dq).to_eq]
    rw [(bigSepL_live_slice_pts_nil_ev (T := T) (GF := GF) ivs (fun iv => ⟨off.bytesNat + iv.1.bytesNat⟩)
      (fun iv => subsliceBytes ([] : List ByteVal) iv.1.bytesNat iv.2.bytesNat) id dq hiv0).to_eq]
    rw [(bigSepL_live_slice_pts_nil_ev (T := T) (GF := GF) (complementGaps totalSize ivs) (fun g => ⟨off.bytesNat + g.1.bytesNat⟩)
      (fun g => subsliceBytes ([] : List ByteVal) g.1.bytesNat g.2.bytesNat) id dq hg0).to_eq]
    isplit
    · iintro ⟨#Hi, _⟩; isplitr; · iexact Hi
      isplitr <;> itrivial
    · iintro ⟨#Hi, _, _⟩; isplitr; · iexact Hi
      itrivial
  · have hpos : totalSize.bytesNat > 0 := by omega
    by_cases hasz : asz.bytesNat > 0
    · have hall := live_slice_pts_iff_raw_and_alive_nat (T := T) (GF := GF) id off dq kind ba asz aal hasz bs
      have hivs := bigSepL_live_slice_pts_iff_raw_and_alive_ev (T := T) (GF := GF) ivs
        (fun iv => ⟨off.bytesNat + iv.1.bytesNat⟩)
        (fun iv => subsliceBytes bs iv.1.bytesNat iv.2.bytesNat) id dq kind ba asz aal hasz
      have hgs := bigSepL_live_slice_pts_iff_raw_and_alive_ev (T := T) (GF := GF) (complementGaps totalSize ivs)
        (fun g => ⟨off.bytesNat + g.1.bytesNat⟩)
        (fun g => subsliceBytes bs g.1.bytesNat g.2.bytesNat) id dq kind ba asz aal hasz
      have hadd : alloc_alive_nat (GF := GF) T id kind asz dq (qp_nat_inv asz.bytesNat hasz) bs.length ⊣⊢
          alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
            (ivs.map (fun iv => (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat).length)).sum ∗
          alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
            ((complementGaps totalSize ivs).map (fun g => (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length)).sum := by
        rw [hiv_len, hg_len, hlen]
        change alloc_alive_nat (GF := GF) T id kind asz dq (qp_nat_inv asz.bytesNat hasz) totalSize.bytesNat ⊣⊢ _
        rw [← hsum]
        have hs := alloc_alive_nat_sum (T := T) (GF := GF) id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          [(ivs.map (fun iv => iv.2.bytesNat)).sum,
           ((complementGaps totalSize ivs).map (fun g => g.2.bytesNat)).sum]
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hs
        rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_nil.to_eq] at hs
        isplit
        · iintro Ha; icases hs.mp $$ Ha with ⟨H1, H2, _⟩; iframe H1 H2
        · iintro ⟨H1, H2⟩; iapply hs.mpr; iframe H1 H2
      isplit
      · iintro ⟨#Hi, Hs⟩
        icases hall.mp $$ [Hi Hs] with ⟨_, Hr, Ha⟩; · iframe Hi Hs
        icases hsplit.mp $$ Hr with ⟨Hrivs, Hrgs⟩
        icases hadd.mp $$ Ha with ⟨Haivs, Hags⟩
        icases hivs.mpr $$ [Hi Hrivs Haivs] with ⟨_, Hivs'⟩; · iframe Hi Hrivs Haivs
        icases hgs.mpr $$ [Hi Hrgs Hags] with ⟨_, Hgs'⟩; · iframe Hi Hrgs Hags
        iframe Hi Hivs' Hgs'
      · iintro ⟨#Hi, Hivs, Hgs⟩
        icases hivs.mp $$ [Hi Hivs] with ⟨_, Hrivs, Haivs⟩; · iframe Hi Hivs
        icases hgs.mp $$ [Hi Hgs] with ⟨_, Hrgs, Hags⟩; · iframe Hi Hgs
        icases hall.mpr $$ [Hi Hrivs Hrgs Haivs Hags] with ⟨_, Hs⟩
        · iframe Hi
          isplitl [Hrivs Hrgs]
          · iapply hsplit.mpr; iframe Hrivs Hrgs
          · iapply hadd.mpr; iframe Haivs Hags
        iframe Hi Hs
    · isplit
      · iintro ⟨#Hi, Hs⟩
        ihave %hcontra := (live_slice_pts_extract_hasz_ev id off dq kind ba asz aal (by
          rw [hlen]; simpa [Size.bytesNat] using hpos)) $$ [Hi Hs]
        · iframe Hi Hs
        exact False.elim (hasz hcontra)
      · iintro ⟨#Hi, Hivs, Hgs⟩
        by_cases h1 : (ivs.map (fun iv => (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat).length)).sum > 0
        · ihave %hcontra := (bigSepL_live_slice_pts_extract_hasz_ev ivs
            (fun iv => ⟨off.bytesNat + iv.1.bytesNat⟩)
            (fun iv => subsliceBytes bs iv.1.bytesNat iv.2.bytesNat) id dq kind ba asz aal h1) $$ [Hi Hivs]
          · iframe Hi Hivs
          exact False.elim (hasz hcontra)
        · have h2 : ((complementGaps totalSize ivs).map
              (fun g => (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length)).sum > 0 := by
            rw [hg_len, hiv_len] at *; omega
          ihave %hcontra := (bigSepL_live_slice_pts_extract_hasz_ev (complementGaps totalSize ivs)
            (fun g => ⟨off.bytesNat + g.1.bytesNat⟩)
            (fun g => subsliceBytes bs g.1.bytesNat g.2.bytesNat) id dq kind ba asz aal h2) $$ [Hi Hgs]
          · iframe Hi Hgs
          exact False.elim (hasz hcontra)

omit [LLBCBaseGS GF] in
private theorem live_slice_pts_recombine_intervals_ev
    (id : AllocId) (off : Offset) (dq : DFrac) (totalSize : Size)
    (ivs : List (Offset × Size)) (f_iv f_g : Offset × Size → List ByteVal)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hb : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw)
    (hpw : List.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) ivs)
    (hl_iv : ∀ iv ∈ ivs, (f_iv iv).length = iv.2.raw)
    (hl_g : ∀ g ∈ complementGaps totalSize ivs, (f_g g).length = g.2.raw) :
    alloc_info (T := T) id kind ba asz aal ∗
      ([∗list] iv ∈ ivs, live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_iv iv)) ∗
      ([∗list] g ∈ complementGaps totalSize ivs, live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq (f_g g)) ⊢@{IProp GF}
      ∃ bs : List ByteVal,
        ⌜bs.length = totalSize.raw ∧
          (∀ iv ∈ ivs, subsliceBytes bs iv.1.bytesNat iv.2.bytesNat = f_iv iv) ∧
          (∀ g ∈ complementGaps totalSize ivs, subsliceBytes bs g.1.bytesNat g.2.bytesNat = f_g g)⌝ ∗
        live_slice_pts (T := T) id off dq bs := by
  have hrec := alloc_slice_pts_recombine_intervals (T := T) (GF := GF) id off dq totalSize ivs f_iv f_g hb hpw hl_iv hl_g
  have hiv_len : (ivs.map (fun iv => (f_iv iv).length)).sum = (ivs.map (fun iv => iv.2.bytesNat)).sum := by
    congr 1; apply List.map_congr_left; intro iv hiv; exact hl_iv iv hiv
  have hg_len : ((complementGaps totalSize ivs).map (fun g => (f_g g).length)).sum =
      ((complementGaps totalSize ivs).map (fun g => g.2.bytesNat)).sum := by
    congr 1; apply List.map_congr_left; intro g hg; exact hl_g g hg
  have hsum := complementGaps_sum totalSize ivs hb hpw
  by_cases hzero : totalSize.bytesNat = 0
  · iintro ⟨#Hi, _, _⟩
    iexists []
    isplitr
    · ipureintro
      refine ⟨by simpa [Size.bytesNat] using hzero.symm, ?_, ?_⟩
      · intro iv hiv
        have hlen1 : (f_iv iv).length = 0 := by have hA := hl_iv iv hiv; have hB := hb iv hiv; simp only [Size.bytesNat] at hzero hA ⊢; omega
        have h1 : iv.2.bytesNat = 0 := by have hB := hb iv hiv; simp only [Size.bytesNat] at hzero ⊢; omega
        rw [List.eq_nil_of_length_eq_zero hlen1, h1]; simp [subsliceBytes]
      · intro g hg
        have hgb := (complementGaps_mem_bounded totalSize ivs hb hpw g hg).1
        have hlen1 : (f_g g).length = 0 := by have hA := hl_g g hg; simp only [Size.bytesNat] at hzero hA ⊢; omega
        have h1 : g.2.bytesNat = 0 := by simp only [Size.bytesNat] at hzero ⊢; omega
        rw [List.eq_nil_of_length_eq_zero hlen1, h1]; simp [subsliceBytes]
    · rw [(live_slice_pts_nil (T := T) (GF := GF) id off dq).to_eq]; itrivial
  · have hpos : totalSize.bytesNat > 0 := by omega
    by_cases hasz : asz.bytesNat > 0
    · have hivs := bigSepL_live_slice_pts_iff_raw_and_alive_ev (T := T) (GF := GF) ivs
        (fun iv => ⟨off.bytesNat + iv.1.bytesNat⟩) f_iv id dq kind ba asz aal hasz
      have hgs := bigSepL_live_slice_pts_iff_raw_and_alive_ev (T := T) (GF := GF) (complementGaps totalSize ivs)
        (fun g => ⟨off.bytesNat + g.1.bytesNat⟩) f_g id dq kind ba asz aal hasz
      iintro ⟨#Hi, Hivs, Hgs⟩
      icases hivs.mp $$ [Hi Hivs] with ⟨_, Hrivs, Haivs⟩; · iframe Hi Hivs
      icases hgs.mp $$ [Hi Hgs] with ⟨_, Hrgs, Hags⟩; · iframe Hi Hgs
      icases hrec $$ [Hrivs Hrgs] with ⟨%bs, %hbs, Hraw⟩; · iframe Hrivs Hrgs
      iexists bs
      isplitr; · ipureintro; exact hbs
      have hall := live_slice_pts_iff_raw_and_alive_nat (T := T) (GF := GF) id off dq kind ba asz aal hasz bs
      have hadd : alloc_alive_nat (GF := GF) T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          (ivs.map (fun iv => (f_iv iv).length)).sum ∗
          alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          ((complementGaps totalSize ivs).map (fun g => (f_g g).length)).sum ⊢
          alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) bs.length := by
        rw [hiv_len, hg_len, hbs.1]
        change _ ⊢ alloc_alive_nat (GF := GF) T id kind asz dq (qp_nat_inv asz.bytesNat hasz) totalSize.bytesNat
        rw [← hsum]
        have hs := alloc_alive_nat_sum (T := T) (GF := GF) id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          [(ivs.map (fun iv => iv.2.bytesNat)).sum,
           ((complementGaps totalSize ivs).map (fun g => g.2.bytesNat)).sum]
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hs
        rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_nil.to_eq] at hs
        iintro ⟨H1, H2⟩; iapply hs.mpr; iframe H1 H2
      icases hall.mpr $$ [Hi Hraw Haivs Hags] with ⟨_, Hs⟩
      · iframe Hi Hraw; iapply hadd; iframe Haivs Hags
      iexact Hs
    · iintro ⟨#Hi, Hivs, Hgs⟩
      by_cases h1 : (ivs.map (fun iv => (f_iv iv).length)).sum > 0
      · ihave %hcontra := (bigSepL_live_slice_pts_extract_hasz_ev ivs
          (fun iv => ⟨off.bytesNat + iv.1.bytesNat⟩) f_iv id dq kind ba asz aal h1) $$ [Hi Hivs]
        · iframe Hi Hivs
        exact False.elim (hasz hcontra)
      · have h2 : ((complementGaps totalSize ivs).map (fun g => (f_g g).length)).sum > 0 := by
          rw [hg_len]; rw [hiv_len] at h1; omega
        ihave %hcontra := (bigSepL_live_slice_pts_extract_hasz_ev (complementGaps totalSize ivs)
          (fun g => ⟨off.bytesNat + g.1.bytesNat⟩) f_g id dq kind ba asz aal h2) $$ [Hi Hgs]
        · iframe Hi Hgs
        exact False.elim (hasz hcontra)

omit [Target T] [LLBCBaseGS GF] in
private theorem bigSepL_intervals_exists_to_fun_ev
    (ivs : List (Offset × Size))
    (P : Offset × Size → List ByteVal → Prop)
    (F : Offset × Size → List ByteVal → IProp GF)
    (hpw : List.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) ivs)
    (hlen : ∀ iv bs, P iv bs → bs.length = iv.2.raw) :
    ([∗list] iv ∈ ivs, ∃ bs : List ByteVal, ⌜P iv bs⌝ ∗ F iv bs) ⊢@{IProp GF}
      ∃ f : Offset × Size → List ByteVal,
        ⌜∀ iv ∈ ivs, P iv (f iv)⌝ ∗ [∗list] iv ∈ ivs, F iv (f iv) := by
  classical
  induction ivs with
  | nil =>
    rw [BigSepL.bigSepL_nil.to_eq]
    iintro _; iexists (fun _ => [])
    isplitr; · ipureintro; intro _ h; cases h
    rw [BigSepL.bigSepL_nil.to_eq]; itrivial
  | cons iv ivs' ih =>
    rw [BigSepL.bigSepL_cons.to_eq]
    simp only [List.pairwise_cons] at hpw
    iintro ⟨⟨%bs0, %hp0, H0⟩, Hrest⟩
    icases (ih hpw.2) $$ Hrest with ⟨%f', %hf', Hlist'⟩
    let f : Offset × Size → List ByteVal := fun z => if z = iv then bs0 else f' z
    have hagree : ∀ y ∈ ivs', f y = f' y := by
      intro y hy; dsimp only [f]; split
      · rename_i heq; subst heq
        have hdisj := hpw.1 y hy
        have hzero : y.2.raw = 0 := by omega
        exact (List.eq_nil_of_length_eq_zero (by rw [hlen y bs0 hp0, hzero])).trans
          (List.eq_nil_of_length_eq_zero (by rw [hlen y (f' y) (hf' y hy), hzero])).symm
      · rfl
    iexists f
    isplitr
    · ipureintro; intro x hx; cases hx with
      | head _ => dsimp only [f]; simp [hp0]
      | tail _ hmem => rw [hagree x hmem]; exact hf' x hmem
    · rw [BigSepL.bigSepL_cons.to_eq]
      isplitl [H0]; · dsimp only [f]; simp; iexact H0
      · have heqList : ∀ xs : List (Offset × Size), (∀ y ∈ xs, f y = f' y) →
            ([∗list] x ∈ xs, F x (f x)) = ([∗list] x ∈ xs, F x (f' x)) := by
          intro xs hxs; induction xs with
          | nil => rfl
          | cons y ys ihys =>
            rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
              hxs y (by simp), ihys (fun z hz => hxs z (by simp [hz]))]
        rw [heqList ivs' hagree]; iexact Hlist'

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tagBytesCheck_of_bytesSatisfyKey_ev
    (e : Offset × IntType × Int)
    (bs : List ByteVal)
    (hbound : e.1.raw + e.2.1.size.raw ≤ bs.length)
    (hbsk : BytesSatisfyKey T bs (e.1, e.2.1.size) (toUnsignedIvs e.2.1 [(e.2.2, e.2.2 + 1)])) :
    tagBytesCheck T e (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat) := by
  unfold tagBytesCheck; unfold BytesSatisfyKey at hbsk; dsimp only at hbsk
  rcases hbsk with ⟨_, _, sub, u, hsub, hdec, hmem⟩
  have h1 : Size.bytes e.1 = Int.ofNat e.1.bytesNat := rfl
  have h2 : e.2.1.size.bytes = Int.ofNat e.2.1.size.bytesNat := rfl
  rw [h1, h2, subsliceWithLengthM_eq_subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat hbound] at hsub
  cases hsub
  exact ⟨subsliceBytes_length bs e.1.bytesNat e.2.1.size.bytesNat hbound, fun _ => ⟨u, hdec, hmem⟩⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bytesSatisfyKey_of_tagBytesCheck_ev
    (e : Offset × IntType × Int)
    (bs : List ByteVal)
    (hbound : e.1.raw + e.2.1.size.raw ≤ bs.length)
    (htag : tagBytesCheck T e (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat))
    (hpos : 0 < e.2.1.size.raw) :
    BytesSatisfyKey T bs (e.1, e.2.1.size) (toUnsignedIvs e.2.1 [(e.2.2, e.2.2 + 1)]) := by
  unfold tagBytesCheck at htag; unfold BytesSatisfyKey; dsimp only
  have h1 : Size.bytes e.1 = Int.ofNat e.1.bytesNat := rfl
  have h2 : e.2.1.size.bytes = Int.ofNat e.2.1.size.bytesNat := rfl
  refine ⟨hpos, hbound, subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat, ?_⟩
  rcases htag.2 hpos with ⟨u, hdec, hmem⟩
  exact ⟨u, by rw [h1, h2, subsliceWithLengthM_eq_subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat hbound], hdec, hmem⟩

omit [LLBCBaseGS GF] in
private theorem bigSepL2_tuple_fields_of_live_slice_pts_dq
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (pty : Ty)
    (id : AllocId) (off : Offset) (dq : DFrac)
    (vSized : List (Offset × Ty)) (mvs : List MrValue) (bs : List ByteVal)
    (hlay_fields : ∀ f ∈ vSized, ∃ fsz fal, Ty.layout? T f.2 = some (.Sized fsz fal))
    (halign : tupleFieldsAligned T p vSized = true)
    (hbounds : ∀ f ∈ vSized, ∀ fsz fal, Ty.layout? T f.2 = some (.Sized fsz fal) → f.1.raw + fsz.raw ≤ bs.length)
    (hdec : ∀ i (hi : i < vSized.length) (hm : i < mvs.length),
      ∀ fsz fal, Ty.layout? T (vSized[i]'hi).2 = some (.Sized fsz fal) →
      OptionT.run (Ty.decode T (vSized[i]'hi).2 (subsliceBytes bs (vSized[i]'hi).1.bytesNat fsz.bytesNat)) =
        ITree.ret (some (mvs[i]'hm)))
    (hlen : mvs.length = vSized.length) :
    place_meta T p pty id off ∗
      ([∗list] f;mv ∈ vSized;mvs, val_valid T env mv f.2) ∗
      ([∗list] iv ∈ tupleFieldIntervals T vSized,
        live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ⊢@{IProp GF}
      [∗list] f;mv ∈ vSized;mvs,
        live_place_pts T env (placeOffset p f.1) dq mv f.2 := by
  induction vSized generalizing mvs with
  | nil =>
    cases mvs with
    | nil =>
      iintro _; iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
    | cons _ _ => simp at hlen
  | cons f fs ih =>
    cases mvs with
    | nil => simp at hlen
    | cons mv mvs' =>
      rcases hlay_fields f (by simp) with ⟨fsz, fal, hlayf⟩
      have halign_all := tupleFieldsAligned_implies p (f :: fs) halign
      have hf_align := halign_all f (by simp) fsz fal hlayf
      have hfs_align : tupleFieldsAligned T p fs = true := by
        unfold tupleFieldsAligned at halign ⊢; simp only [List.all_cons, Bool.and_eq_true] at halign; exact halign.2
      have htf : tupleFieldIntervals T (f :: fs) = (f.1, fsz) :: tupleFieldIntervals T fs := by
        simp [tupleFieldIntervals, hlayf]
      rw [htf, BigSepL.bigSepL_cons.to_eq, BigSepL2.bigSepL2_cons.to_eq, BigSepL2.bigSepL2_cons.to_eq]
      have hshift : place_meta (GF := GF) T p pty id off ⊢
          place_meta T (placeOffset p f.1) f.2 id ⟨off.bytesNat + f.1.bytesNat⟩ :=
        place_meta_shift T p pty f.2 id off f.1 fsz fal hlayf hf_align
      have hsub_len0 : (subsliceBytes bs f.1.bytesNat fsz.bytesNat).length = fsz.bytesNat :=
        subsliceBytes_length bs f.1.bytesNat fsz.bytesNat (hbounds f (by simp) fsz fal hlayf)
      have hdec0 := hdec 0 (by simp) (by simp) fsz fal hlayf
      have hih := ih mvs'
        (fun g hg => hlay_fields g (by simp [hg])) hfs_align
        (fun g hg => hbounds g (by simp [hg]))
        (fun i hi hm => hdec (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hm))
        (by simpa using hlen)
      iintro ⟨#Hm, ⟨Hv, Hvs⟩, Hsl0, Hsls⟩
      ihave Hmf := hshift $$ Hm
      ihave Hraw0 := (live_place_pts_raw_iff_slice_ev (GF := GF) env (placeOffset p f.1) dq
        (subsliceBytes bs f.1.bytesNat fsz.bytesNat) f.2 fsz fal hlayf).mpr $$ [Hmf Hsl0]
      · iexists id, ⟨off.bytesNat + f.1.bytesNat⟩
        isplitr; · iexact Hmf
        isplitr; · ipureintro; exact hsub_len0
        · iexact Hsl0
      isplitl [Hraw0 Hv]
      · iapply (live_place_pts_of_decode (GF := GF) env (placeOffset p f.1) dq mv
          (subsliceBytes bs f.1.bytesNat fsz.bytesNat) f.2 hdec0) $$ Hraw0 Hv
      · iapply hih; iframe Hm Hvs Hsls

omit [LLBCBaseGS GF] in
private theorem bigSepL2_tuple_fields_to_live_slice_pts_dq
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (pty : Ty)
    (id : AllocId) (off : Offset) (dq : DFrac)
    (vSized : List (Offset × Ty)) (mvs : List MrValue)
    (hlay_fields : ∀ f ∈ vSized, ∃ fsz fal, Ty.layout? T f.2 = some (.Sized fsz fal))
    (halign : tupleFieldsAligned T p vSized = true)
    (hpw : List.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw)
      (tupleFieldIntervals T vSized))
    (hlen : mvs.length = vSized.length) :
    place_meta T p pty id off ∗
      ([∗list] f;mv ∈ vSized;mvs,
        live_place_pts T env (placeOffset p f.1) dq mv f.2) ⊢@{IProp GF}
      ∃ f_iv : Offset × Size → List ByteVal,
        ⌜(∀ i (hi : i < vSized.length) (hm : i < mvs.length),
            ∀ fsz fal, Ty.layout? T (vSized[i]'hi).2 = some (.Sized fsz fal) →
              (f_iv ((vSized[i]'hi).1, fsz)).length = fsz.bytesNat ∧
              OptionT.run (Ty.decode T (vSized[i]'hi).2 (f_iv ((vSized[i]'hi).1, fsz))) =
                ITree.ret (some (mvs[i]'hm))) ∧
          (∀ iv ∈ tupleFieldIntervals T vSized, (f_iv iv).length = iv.2.raw)⌝ ∗
        ([∗list] f;mv ∈ vSized;mvs, val_valid T env mv f.2) ∗
        ([∗list] iv ∈ tupleFieldIntervals T vSized,
          live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_iv iv)) := by
  classical
  induction vSized generalizing mvs with
  | nil =>
    cases mvs with
    | nil =>
      rw [BigSepL2.bigSepL2_nil.to_eq]; simp only [tupleFieldIntervals, List.map_nil]
      iintro _; iexists (fun _ => [])
      isplitr; · ipureintro; refine ⟨fun _ hi => by simp at hi, fun _ hiv => by cases hiv⟩
      · rw [BigSepL2.bigSepL2_nil.to_eq, BigSepL.bigSepL_nil.to_eq]; isplitr <;> itrivial
    | cons _ _ => simp at hlen
  | cons f fs ih =>
    cases mvs with
    | nil => simp at hlen
    | cons mv mvs' =>
      rcases hlay_fields f (by simp) with ⟨fsz, fal, hlayf⟩
      have halign_all := tupleFieldsAligned_implies p (f :: fs) halign
      have hf_align := halign_all f (by simp) fsz fal hlayf
      have hfs_align : tupleFieldsAligned T p fs = true := by
        unfold tupleFieldsAligned at halign ⊢; simp only [List.all_cons, Bool.and_eq_true] at halign; exact halign.2
      have htf : tupleFieldIntervals T (f :: fs) = (f.1, fsz) :: tupleFieldIntervals T fs := by
        simp [tupleFieldIntervals, hlayf]
      rw [htf] at hpw ⊢; simp only [List.pairwise_cons] at hpw
      rw [BigSepL2.bigSepL2_cons.to_eq]
      have hshift : place_meta (GF := GF) T p pty id off ⊢
          place_meta T (placeOffset p f.1) f.2 id ⟨off.bytesNat + f.1.bytesNat⟩ :=
        place_meta_shift T p pty f.2 id off f.1 fsz fal hlayf hf_align
      have hih := ih mvs' (fun g hg => hlay_fields g (by simp [hg])) hfs_align hpw.2 (by simpa using hlen)
      iintro ⟨#Hm, Hpf, Hpfs⟩
      icases (live_place_pts_decode env (placeOffset p f.1) dq mv f.2) $$ Hpf with ⟨%bs0, %hdec0, Hraw, #Hvf⟩
      icases (live_place_pts_raw_iff_slice_ev (GF := GF) env (placeOffset p f.1) dq bs0 f.2 fsz fal hlayf).mp $$
        Hraw with ⟨%id0, %off0, #Hm0, %hlen0, Hs0⟩
      ihave Hmf := hshift $$ Hm
      ihave %heq_meta := (place_meta_agree T (placeOffset p f.1) f.2 id id0 ⟨off.bytesNat + f.1.bytesNat⟩ off0) $$ Hmf Hm0
      obtain ⟨rfl, rfl⟩ := heq_meta
      icases hih $$ [Hm Hpfs] with ⟨%f', %hf', Hv_rest, Hlist'⟩; · iframe Hm Hpfs
      let f_new : Offset × Size → List ByteVal := fun z => if z = (f.1, fsz) then bs0 else f' z
      have hagree : ∀ y ∈ tupleFieldIntervals T fs, f_new y = f' y := by
        intro y hy; dsimp only [f_new]; split
        · rename_i heq
          have hdisj := hpw.1 y hy
          rcases Prod.ext_iff.mp heq with ⟨he1, he2⟩
          have he1' : y.1.raw = f.1.raw := congrArg Size.raw he1
          have he2' : y.2.raw = fsz.raw := congrArg Size.raw he2
          have hzero : y.2.raw = 0 := by rw [he1', he2'] at hdisj; omega
          have hlen_bs0 : bs0.length = 0 := by
            have h0 : bs0.length = fsz.bytesNat := hlen0
            simp only [Size.bytesNat] at h0 he2'; omega
          have hlen_f' : (f' y).length = 0 := by have h1 := hf'.2 y hy; omega
          exact (List.eq_nil_of_length_eq_zero hlen_bs0).trans
            (List.eq_nil_of_length_eq_zero hlen_f').symm
        · rfl
      iexists f_new
      isplitr
      · ipureintro; refine ⟨?_, ?_⟩
        · intro i hi hm fsz' fal' hlay'
          cases i with
          | zero =>
            dsimp only [List.getElem_cons_zero] at hlay' ⊢; rw [hlayf] at hlay'; cases hlay'
            dsimp only [f_new]; simp only [↓reduceIte]; exact ⟨hlen0, hdec0⟩
          | succ j =>
            dsimp only [List.getElem_cons_succ] at hlay' ⊢
            have hj : j < fs.length := Nat.lt_of_succ_lt_succ hi
            have hm' : j < mvs'.length := Nat.lt_of_succ_lt_succ hm
            have hiv_mem : ((fs[j]'hj).1, fsz') ∈ tupleFieldIntervals T fs := by
              unfold tupleFieldIntervals; rw [List.mem_map]; exact ⟨fs[j]'hj, List.getElem_mem hj, by simp [hlay']⟩
            rw [hagree _ hiv_mem]; exact hf'.1 j hj hm' fsz' fal' hlay'
        · intro iv hiv; cases hiv with
          | head _ => dsimp only [f_new]; simp only [↓reduceIte]; simpa [Size.bytesNat] using hlen0
          | tail _ hmem => rw [hagree iv hmem]; exact hf'.2 iv hmem
      · rw [BigSepL2.bigSepL2_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
        isplitl [Hv_rest]
        · isplitl []; · iexact Hvf
          · iexact Hv_rest
        · isplitl [Hs0]
          · dsimp only [f_new]; simp only [↓reduceIte]; iexact Hs0
          · have heqList : ∀ xs : List (Offset × Size), (∀ y ∈ xs, f_new y = f' y) →
                ([∗list] iv ∈ xs, live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_new iv)) =
                ([∗list] iv ∈ xs, live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f' iv)) := by
              intro xs hxs; induction xs with
              | nil => rfl
              | cons y ys ihys =>
                rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
                  hxs y (by simp), ihys (fun z hz => hxs z (by simp [hz]))]
            rw [heqList _ hagree]; iexact Hlist'

omit [LLBCBaseGS GF] in
private theorem bigSepL_tagger_entries_to_fun_dq
    (entries : List (Offset × IntType × Int)) (id : AllocId) (off : Offset) (dq : DFrac)
    (hpw : List.Pairwise (fun a b => rangeDisjoint a.1 a.2.1.size b.1 b.2.1.size = true) entries)
    (hpos : ∀ e ∈ entries, 0 < e.2.1.size.raw) :
    ([∗list] e ∈ entries,
      ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
        live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ dq tagBs) ⊢@{IProp GF}
      ∃ f_tag : Offset × Size → List ByteVal,
        ⌜(∀ e ∈ entries, tagBytesCheck T e (f_tag (e.1, e.2.1.size))) ∧
          (∀ iv ∈ entries.map (fun e => (e.1, e.2.1.size)), (f_tag iv).length = iv.2.raw)⌝ ∗
        ([∗list] iv ∈ entries.map (fun e => (e.1, e.2.1.size)),
          live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_tag iv)) := by
  classical
  induction entries with
  | nil =>
    rw [BigSepL.bigSepL_nil.to_eq, List.map_nil]
    iintro _; iexists (fun _ => [])
    isplitr; · ipureintro; constructor <;> intro _ h <;> cases h
    rw [BigSepL.bigSepL_nil.to_eq]; itrivial
  | cons e es ih =>
    rw [BigSepL.bigSepL_cons.to_eq, List.map_cons]
    simp only [List.pairwise_cons] at hpw
    iintro ⟨⟨%bs0, %ht0, Hs0⟩, Hrest⟩
    icases (ih hpw.2 (fun y hy => hpos y (by simp [hy]))) $$ Hrest with ⟨%f', %hf', Hlist'⟩
    let f_new : Offset × Size → List ByteVal := fun z => if z = (e.1, e.2.1.size) then bs0 else f' z
    have hdisj : ∀ y ∈ es, (y.1, y.2.1.size) ≠ (e.1, e.2.1.size) := by
      intro y hy heq
      have hrd := hpw.1 y hy
      have he1 : y.1 = e.1 := (Prod.ext_iff.mp heq).1
      have he2 : y.2.1.size = e.2.1.size := (Prod.ext_iff.mp heq).2
      have hpe := hpos e (by simp)
      unfold rangeDisjoint at hrd; rw [he1, he2] at hrd
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hrd; omega
    have hagree : ∀ z ∈ es.map (fun e => (e.1, e.2.1.size)), f_new z = f' z := by
      intro z hz; simp only [List.mem_map] at hz; rcases hz with ⟨y, hy, rfl⟩
      dsimp only [f_new]; simp [hdisj y hy]
    have hagree_e : ∀ y ∈ es, f_new (y.1, y.2.1.size) = f' (y.1, y.2.1.size) := by
      intro y hy; exact hagree (y.1, y.2.1.size) (List.mem_map.mpr ⟨y, hy, rfl⟩)
    iexists f_new
    isplitr
    · ipureintro; constructor
      · intro x hx; cases hx with
        | head _ => dsimp only [f_new]; simp [ht0]
        | tail _ hm => rw [hagree_e x hm]; exact hf'.1 x hm
      · intro iv hiv; cases hiv with
        | head _ => dsimp only [f_new]; simp only [↓reduceIte]; exact ht0.1
        | tail _ hm => rw [hagree iv hm]; exact hf'.2 iv hm
    · rw [BigSepL.bigSepL_cons.to_eq]
      isplitl [Hs0]; · dsimp only [f_new]; simp only [↓reduceIte]; iexact Hs0
      · have heqList : ∀ xs : List (Offset × Size), (∀ z ∈ xs, f_new z = f' z) →
            ([∗list] iv ∈ xs, live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_new iv)) =
            ([∗list] iv ∈ xs, live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f' iv)) := by
          intro xs hxs; induction xs with
          | nil => rfl
          | cons y ys ihys =>
            rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
              hxs y (by simp), ihys (fun z hz => hxs z (by simp [hz]))]
        rw [heqList _ hagree]; iexact Hlist'

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem pairwise_append_of_disjoint_ev
    {α : Type _} {R : α → α → Prop} {xs ys : List α}
    (hxs : List.Pairwise R xs) (hys : List.Pairwise R ys)
    (hcross : ∀ a ∈ xs, ∀ b ∈ ys, R a b) :
    List.Pairwise R (xs ++ ys) := by
  induction xs with
  | nil => simpa using hys
  | cons x xs' ih =>
    simp only [List.cons_append, List.pairwise_cons] at hxs ⊢
    refine ⟨fun z hz => ?_, ih hxs.2 (fun a ha b hb => hcross a (by simp [ha]) b hb)⟩
    simp only [List.mem_append] at hz
    rcases hz with hz | hz
    · exact hxs.1 z hz
    · exact hcross x (by simp) z hz

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem bytes_eq_of_intervals_and_gaps_ev
    (totalSize : Size) (ivs : List (Offset × Size)) (bs1 bs2 : List ByteVal)
    (hlen1 : bs1.length = totalSize.raw) (hlen2 : bs2.length = totalSize.raw)
    (hb : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw)
    (hpw : List.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) ivs)
    (hiv : ∀ iv ∈ ivs, subsliceBytes bs1 iv.1.bytesNat iv.2.bytesNat = subsliceBytes bs2 iv.1.bytesNat iv.2.bytesNat)
    (hgap : ∀ g ∈ complementGaps totalSize ivs,
      subsliceBytes bs1 g.1.bytesNat g.2.bytesNat = subsliceBytes bs2 g.1.bytesNat g.2.bytesNat) :
    bs1 = bs2 := by
  apply List.ext_getElem
  · rw [hlen1, hlen2]
  · intro idx h1 h2
    have hidx_lt : idx < totalSize.raw := by omega
    rcases complementGaps_cover totalSize ivs hb hpw idx hidx_lt with
      ⟨iv, hiv_m, hlo, hhi⟩ | ⟨g, hg_m, hlo, hhi⟩
    · have hiv_b := hb iv hiv_m
      have heq := hiv iv hiv_m
      have hk1 : idx - iv.1.raw < (subsliceBytes bs1 iv.1.bytesNat iv.2.bytesNat).length := by
        rw [subsliceBytes_length bs1 _ _ (by rw [hlen1]; exact hiv_b)]; simp [Size.bytesNat]; omega
      have hk2 : idx - iv.1.raw < (subsliceBytes bs2 iv.1.bytesNat iv.2.bytesNat).length := by
        rw [subsliceBytes_length bs2 _ _ (by rw [hlen2]; exact hiv_b)]; simp [Size.bytesNat]; omega
      have g1 := subsliceBytes_getElem bs1 iv.1.bytesNat iv.2.bytesNat (idx - iv.1.raw) hk1
      have g2 := subsliceBytes_getElem bs2 iv.1.bytesNat iv.2.bytesNat (idx - iv.1.raw) hk2
      have hadd : iv.1.bytesNat + (idx - iv.1.raw) = idx := by simp [Size.bytesNat]; omega
      simp only [hadd] at g1 g2
      have g1' : (subsliceBytes bs1 iv.1.bytesNat iv.2.bytesNat)[idx - iv.1.raw]? = some bs1[idx] :=
        List.getElem?_eq_some_iff.mpr ⟨hk1, g1⟩
      have g2' : (subsliceBytes bs2 iv.1.bytesNat iv.2.bytesNat)[idx - iv.1.raw]? = some bs2[idx] :=
        List.getElem?_eq_some_iff.mpr ⟨hk2, g2⟩
      rw [heq] at g1'; exact Option.some.inj (g1'.symm.trans g2')
    · have hg_b := (complementGaps_mem_bounded totalSize ivs hb hpw g hg_m).1
      have heq := hgap g hg_m
      have hk1 : idx - g.1.raw < (subsliceBytes bs1 g.1.bytesNat g.2.bytesNat).length := by
        rw [subsliceBytes_length bs1 _ _ (by rw [hlen1]; exact hg_b)]; simp [Size.bytesNat]; omega
      have hk2 : idx - g.1.raw < (subsliceBytes bs2 g.1.bytesNat g.2.bytesNat).length := by
        rw [subsliceBytes_length bs2 _ _ (by rw [hlen2]; exact hg_b)]; simp [Size.bytesNat]; omega
      have g1 := subsliceBytes_getElem bs1 g.1.bytesNat g.2.bytesNat (idx - g.1.raw) hk1
      have g2 := subsliceBytes_getElem bs2 g.1.bytesNat g.2.bytesNat (idx - g.1.raw) hk2
      have hadd : g.1.bytesNat + (idx - g.1.raw) = idx := by simp [Size.bytesNat]; omega
      simp only [hadd] at g1 g2
      have g1' : (subsliceBytes bs1 g.1.bytesNat g.2.bytesNat)[idx - g.1.raw]? = some bs1[idx] :=
        List.getElem?_eq_some_iff.mpr ⟨hk1, g1⟩
      have g2' : (subsliceBytes bs2 g.1.bytesNat g.2.bytesNat)[idx - g.1.raw]? = some bs2[idx] :=
        List.getElem?_eq_some_iff.mpr ⟨hk2, g2⟩
      rw [heq] at g1'; exact Option.some.inj (g1'.symm.trans g2')

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem tuple_fields_valid_iff_bigSepL2_ev
    (env : GlobalEnv (BasicMem T)) (fields : List (Offset × Ty)) (mvs : List MrValue)
    (hlen : mvs.length = fields.length) :
    tuple_fields_valid (GF := GF) T env mvs fields ⊣⊢@{IProp GF}
      [∗list] f;mv ∈ fields;mvs, val_valid T env mv f.2 := by
  induction fields generalizing mvs with
  | nil =>
    cases mvs with
    | nil =>
      unfold tuple_fields_valid; isplit
      · iintro _; rw [BigSepL2.bigSepL2_nil.to_eq]; itrivial
      · iintro _; itrivial
    | cons _ _ => simp at hlen
  | cons f fs ih =>
    cases mvs with
    | nil => simp at hlen
    | cons mv mvs' =>
      unfold tuple_fields_valid
      have hih := ih mvs' (by simpa using hlen)
      isplit
      · iintro ⟨Hv, Hvs⟩; rw [BigSepL2.bigSepL2_cons.to_eq]
        isplitl [Hv]; · iexact Hv
        · iapply hih.mp; iexact Hvs
      · iintro H; icases BigSepL2.bigSepL2_cons.mp $$ H with ⟨Hv, Hvs⟩
        isplitl [Hv]; · iexact Hv
        · iapply hih.mpr; iexact Hvs

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem val_valid_tuple_iff_ev
    (env : GlobalEnv (BasicMem T)) (mvs : List MrValue)
    (fields : List (Offset × Ty)) (head : TupleHeadLayout) :
    val_valid (GF := GF) T env (.Tuple mvs) (.Tuple fields head none) ⊣⊢@{IProp GF}
      ⌜mvs.length = fields.length⌝ ∗
        [∗list] f;mv ∈ fields;mvs, val_valid T env mv f.2 := by
  conv => lhs; unfold val_valid
  isplit
  · iintro ⟨%hlen, Hfs⟩
    have hlen' : mvs.length = fields.length := Int.ofNat.inj (by simpa [SpecList.len] using hlen)
    isplitr; · ipureintro; exact hlen'
    · iapply (tuple_fields_valid_iff_bigSepL2_ev env fields mvs hlen').mp; iexact Hfs
  · iintro ⟨%hlen, Hfs⟩
    isplitr; · ipureintro; simpa [SpecList.len] using congrArg Int.ofNat hlen
    · iapply (tuple_fields_valid_iff_bigSepL2_ev env fields mvs hlen).mpr; iexact Hfs

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem val_valid_enum_iff_ev
    (env : GlobalEnv (BasicMem T)) (d : Int) (data : MrValue)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (hget : vmap.get d = some var) :
    val_valid (GF := GF) T env (.Variant d data) (.Enum vmap dt disc size align) ⊣⊢@{IProp GF}
      val_valid T env data var.ty := by
  rcases var with ⟨vty, tagger⟩
  conv => lhs; unfold val_valid
  dsimp only
  cases hvar_eq : vmap.get d with
  | none => rw [hget] at hvar_eq; cases hvar_eq
  | some var' =>
    rw [hget] at hvar_eq; cases hvar_eq
    exact BIBase.BiEntails.rfl (PROP := IProp GF)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tuple_wf_intervals_props_ev
    (prog : Program) (vSized : List (Offset × Ty)) (vHead : TupleHeadLayout)
    (size : Size) (al : Align)
    (hwf : Ty.Wf T prog (.Tuple vSized vHead none))
    (hlay : Ty.layout? T (.Tuple vSized vHead none) = some (.Sized size al)) :
    vHead.headSizeAndAlign.1 = size ∧
      (∀ f ∈ vSized, ∃ fsz fal, Ty.layout? T f.2 = some (.Sized fsz fal) ∧
        f.1.raw + fsz.raw ≤ size.raw) ∧
      (∀ iv ∈ tupleFieldIntervals T vSized, iv.1.raw + iv.2.raw ≤ size.raw) ∧
      List.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw)
        (tupleFieldIntervals T vSized) := by
  have hhead_sz : vHead.headSizeAndAlign.1 = size := by
    unfold Ty.layout? at hlay
    cases h : vHead.headSizeAndAlign with
    | mk hsz hal => simp only [h] at hlay; cases hlay; rfl
  have hhead_end_le : vHead.«end».raw ≤ size.raw := by
    rw [← hhead_sz]; unfold TupleHeadLayout.headSizeAndAlign; exact Size.le_alignTo vHead.«end» vHead.align
  obtain ⟨hf_raw, hpw_raw⟩ := Ty.wf_tuple_none T prog vSized vHead hwf
  have hfields : ∀ f ∈ vSized, ∃ fsz fal, Ty.layout? T f.2 = some (.Sized fsz fal) ∧
      f.1.raw + fsz.raw ≤ size.raw := by
    intro f hf; rcases (hf_raw f hf).2 with ⟨fsz, fal, hlayf, hle⟩
    exact ⟨fsz, fal, hlayf, Nat.le_trans hle hhead_end_le⟩
  have hivs_bound : ∀ iv ∈ tupleFieldIntervals T vSized, iv.1.raw + iv.2.raw ≤ size.raw := by
    intro iv hiv; unfold tupleFieldIntervals at hiv; rw [List.mem_map] at hiv
    rcases hiv with ⟨f, hf, rfl⟩; rcases hfields f hf with ⟨fsz, fal, hlayf, hle⟩
    simp only [hlayf]; exact hle
  have hpw : List.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw)
      (tupleFieldIntervals T vSized) := by
    unfold tupleFieldIntervals; rw [List.pairwise_map]
    refine hpw_raw.imp ?_; intro a b ⟨_, _, _, _, hlaya, hlayb, hdisj⟩
    simp only [hlaya, hlayb]; exact hdisj
  exact ⟨hhead_sz, hfields, hivs_bound, hpw⟩

omit [LLBCBaseGS GF] in
theorem live_place_pts_enum_fields_split_dq
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (d : Int) (mvs : List MrValue)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (vSized : List (Offset × Ty)) (vHead : TupleHeadLayout)
    (hwf : Ty.Wf T env.prog (.Enum vmap dt disc size align))
    (hget : vmap.get d = some var)
    (hvar : var.ty = .Tuple vSized vHead none)
    (hdisj : intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true)
    (halign : tupleFieldsAligned T p vSized = true) :
    live_place_pts (GF := GF) T env p dq (.Variant d (.Tuple mvs)) (.Enum vmap dt disc size align) ⊣⊢@{IProp GF}
      iprop(∃ id off, place_meta T p (.Enum vmap dt disc size align) id off ∗
        ⌜mvs.length = vSized.length⌝ ∗
        ([∗list] f;mv ∈ vSized;mvs,
          live_place_pts T env (placeOffset p f.1) dq mv f.2) ∗
        ([∗list] e ∈ var.tagger.entries,
          ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ dq tagBs) ∗
        ([∗list] g ∈ complementGaps size (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq padBs)) := by
  obtain ⟨hvar_wf, ⟨var_al, hvar_lay, _⟩, _, htag_pw_rd, htag_props, htag_iv_bounds, htag_iv_pw⟩ :=
    enum_variant_wf_props T env.prog vmap dt disc size align hwf d var hget
  rw [hvar] at hvar_wf hvar_lay
  obtain ⟨hhead_sz, hfields_props, hfields_bounds, hfields_pw⟩ :=
    tuple_wf_intervals_props_ev env.prog vSized vHead size var_al hvar_wf hvar_lay
  have hlay_fields : ∀ f ∈ vSized, ∃ fsz fal, Ty.layout? T f.2 = some (.Sized fsz fal) :=
    fun f hf => let ⟨fsz, fal, hlf, _⟩ := hfields_props f hf; ⟨fsz, fal, hlf⟩
  have hdisj_all := intervalsDisjoint_to_forall (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) hdisj
  let ivs := tupleFieldIntervals T vSized ++ taggerIntervals var.tagger
  have hivs_bound : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ size.raw := by
    intro iv hiv; simp only [ivs, List.mem_append] at hiv
    rcases hiv with h1 | h2
    · exact hfields_bounds iv h1
    · exact htag_iv_bounds iv h2
  have hivs_pw : List.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) ivs :=
    pairwise_append_of_disjoint_ev hfields_pw htag_iv_pw hdisj_all
  have hivs_all_pw := complementGaps_pairwise size ivs hivs_bound hivs_pw
  have hpw_gaps_tag := complementGaps_pairwise size (taggerIntervals var.tagger) htag_iv_bounds htag_iv_pw
  isplit
  · iintro H
    icases (live_place_pts_enum_to_raw_tagger env p dq d (.Tuple mvs) vmap dt disc size align var hwf hget) $$ H with
      ⟨%id, %off, %bs, %var_al', %hinfo, #Hm, #Hv_var, Htag, Hgaps, _⟩
    rcases hinfo with ⟨_, _, hblen_nat, _, hvar_dec, hbsk⟩
    have hblen : bs.length = size.raw := by simpa [Size.bytesNat] using hblen_nat
    rw [hvar] at hvar_dec
    obtain ⟨_, mvs', hmvs_eq, hdec_fields⟩ := (Ty.decode_tuple_iff vSized vHead bs (.Tuple mvs)).mp hvar_dec
    cases hmvs_eq
    obtain ⟨hlen_mvs, hdec_each⟩ := (Ty.decodeTupleFields_iff bs vSized mvs hlay_fields).mp hdec_fields
    have hdec_i : ∀ i (hi : i < vSized.length) (hm : i < mvs.length),
        ∀ fsz fal, Ty.layout? T (vSized[i]'hi).2 = some (.Sized fsz fal) →
        OptionT.run (Ty.decode T (vSized[i]'hi).2
          (subsliceBytes bs (vSized[i]'hi).1.bytesNat fsz.bytesNat)) = ITree.ret (some (mvs[i]'hm)) := by
      intro i hi hm fsz fal hlayi
      rcases hdec_each i hi with ⟨fsz', fal', sub, hlay', hsub, hdi⟩
      rw [hlayi] at hlay'; cases hlay'
      obtain ⟨fsz'', fal'', hlayf'', hfit⟩ := hfields_props _ (List.getElem_mem hi)
      rw [hlayi] at hlayf''; cases hlayf''; rw [← hblen] at hfit
      have hsub_eq := subsliceWithLengthM_eq_subsliceBytes bs (vSized[i]'hi).1.bytesNat fsz.bytesNat hfit
      change SpecList.subsliceWithLengthM bs (vSized[i]'hi).1.bytes fsz.bytes = _ at hsub_eq
      rw [hsub_eq] at hsub; cases hsub; exact hdi
    have htag_len : ∀ iv ∈ taggerIntervals var.tagger, (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat).length = iv.2.raw :=
      fun iv hiv => subsliceBytes_length bs iv.1.bytesNat iv.2.bytesNat (hblen ▸ htag_iv_bounds iv hiv)
    have hgap_tag_len : ∀ g ∈ complementGaps size (taggerIntervals var.tagger),
        (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length = g.2.raw := by
      intro g hg
      have hgb := (complementGaps_mem_bounded size (taggerIntervals var.tagger) htag_iv_bounds htag_iv_pw g hg).1
      exact subsliceBytes_length bs g.1.bytesNat g.2.bytesNat (hblen ▸ hgb)
    icases place_meta_unpack_info_ev p (.Enum vmap dt disc size align) id off $$ Hm with
      ⟨⟨%kind, %ba, %asz, %aal, _, #Hi⟩, _⟩
    have htag_map_eq : ([∗list] iv ∈ taggerIntervals var.tagger,
        live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) =
        ([∗list] e ∈ var.tagger.entries,
          live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + e.1.bytesNat⟩ dq
            (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)) :=
      bigSepL_map_eq_ev var.tagger.entries (fun e => (e.1, e.2.1.size)) _
    have hrec_tag := live_slice_pts_recombine_intervals_ev (T := T) (GF := GF) id off dq size
      (taggerIntervals var.tagger)
      (fun iv => subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)
      (fun g => subsliceBytes bs g.1.bytesNat g.2.bytesNat)
      kind ba asz aal htag_iv_bounds htag_iv_pw htag_len hgap_tag_len
    icases hrec_tag $$ [Hi Htag Hgaps] with ⟨%bs', %hbs', Hbs'⟩
    · isplitr; · iexact Hi
      isplitl [Htag]; · rw [htag_map_eq]; iexact Htag
      · iexact Hgaps
    have hbs_eq : bs' = bs :=
      bytes_eq_of_intervals_and_gaps_ev size (taggerIntervals var.tagger) bs' bs
        hbs'.1 hblen htag_iv_bounds htag_iv_pw hbs'.2.1 hbs'.2.2
    have hbs_pts_eq : live_slice_pts (GF := GF) (T := T) id off dq bs' =
        live_slice_pts (GF := GF) (T := T) id off dq bs := by rw [hbs_eq]
    have hsplit_all := live_slice_pts_split_intervals_ev (T := T) (GF := GF) id off dq size ivs bs
      kind ba asz aal hivs_bound hivs_pw hblen
    icases hsplit_all.mp $$ [Hi Hbs'] with ⟨_, Hivs_sl, Hgaps_all⟩
    · isplitl [Hi]; · iexact Hi
      · rw [← hbs_pts_eq]; iexact Hbs'
    icases (bigSepL_append_ev (GF := GF) (tupleFieldIntervals T vSized) (taggerIntervals var.tagger)
      (fun iv => live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
        (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat))).mp $$ [Hivs_sl] with ⟨Hfields_sl, Htag_sl⟩
    · have hivs_def : ([∗list] iv ∈ ivs,
          live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) =
          ([∗list] iv ∈ tupleFieldIntervals T vSized ++ taggerIntervals var.tagger,
          live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) := rfl
      rw [← hivs_def]; iexact Hivs_sl
    have hv_var_eq : val_valid (GF := GF) T env (.Tuple mvs) var.ty =
        val_valid T env (.Tuple mvs) (.Tuple vSized vHead none) := by rw [hvar]
    icases (val_valid_tuple_iff_ev env mvs vSized vHead).mp $$ [Hv_var] with ⟨_, Hv_sep2⟩
    · rw [← hv_var_eq]; iexact Hv_var
    have hbounds_f : ∀ f ∈ vSized, ∀ fsz fal, Ty.layout? T f.2 = some (.Sized fsz fal) →
        f.1.raw + fsz.raw ≤ bs.length := by
      intro f hf fsz fal hlayf
      rcases hfields_props f hf with ⟨fsz', fal', hlayf', hle⟩
      rw [hlayf] at hlayf'; cases hlayf'; omega
    ihave Hfields := (bigSepL2_tuple_fields_of_live_slice_pts_dq env p (.Enum vmap dt disc size align)
      id off dq vSized mvs bs hlay_fields halign hbounds_f hdec_i hlen_mvs) $$ [Hm Hv_sep2 Hfields_sl]
    · isplitr; · iexact Hm
      isplitl [Hv_sep2]; · iexact Hv_sep2
      · iexact Hfields_sl
    have htag_wrap : ∀ es : List (Offset × IntType × Int),
        (∀ e ∈ es, 0 < e.2.1.size.raw ∧ e.1.raw + e.2.1.size.raw ≤ size.raw) →
        (∀ e ∈ es, 0 < e.2.1.size.raw →
          BytesSatisfyKey T bs (e.1, e.2.1.size) (toUnsignedIvs e.2.1 [(e.2.2, e.2.2 + 1)])) →
        ([∗list] iv ∈ es.map (fun e => (e.1, e.2.1.size)),
          live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ⊢@{IProp GF}
        [∗list] e ∈ es, ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ dq tagBs := by
      intro es hes_p hes_b
      induction es with
      | nil => simp only [List.map_nil]; rw [BigSepL.bigSepL_nil.to_eq, BigSepL.bigSepL_nil.to_eq]
      | cons e es' ihes =>
        simp only [List.map_cons]; rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
        have he_p := hes_p e (by simp)
        have he_b := hes_b e (by simp) he_p.1
        have htc := tagBytesCheck_of_bytesSatisfyKey_ev e bs (by omega) he_b
        iintro ⟨H0, Hrest⟩
        isplitl [H0]
        · iexists (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)
          isplitr; · ipureintro; exact htc
          · iexact H0
        · iapply (ihes (fun y hy => hes_p y (by simp [hy])) (fun y hy => hes_b y (by simp [hy]))); iexact Hrest
    have hgap_wrap : ∀ gs : List (Offset × Size),
        (∀ g ∈ gs, g.1.raw + g.2.raw ≤ size.raw) →
        ([∗list] g ∈ gs,
          live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) ⊢@{IProp GF}
        [∗list] g ∈ gs, ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq padBs := by
      intro gs hgs_b
      induction gs with
      | nil => rw [BigSepL.bigSepL_nil.to_eq, BigSepL.bigSepL_nil.to_eq]
      | cons g gs' ihgs =>
        rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
        have hsub_len : (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length = g.2.bytesNat :=
          subsliceBytes_length bs g.1.bytesNat g.2.bytesNat (hblen ▸ hgs_b g (by simp))
        iintro ⟨H0, Hrest⟩
        isplitl [H0]
        · iexists (subsliceBytes bs g.1.bytesNat g.2.bytesNat)
          isplitr; · ipureintro; exact hsub_len
          · iexact H0
        · iapply (ihgs (fun y hy => hgs_b y (by simp [hy]))); iexact Hrest
    iexists id, off
    isplitr; · iexact Hm
    isplitr; · ipureintro; exact hlen_mvs
    isplitl [Hfields]; · iexact Hfields
    isplitl [Htag_sl]
    · iapply (htag_wrap var.tagger.entries (fun e he => let ⟨h1, _, h3⟩ := htag_props e he; ⟨h1, h3⟩) hbsk)
      have htag_def : ([∗list] iv ∈ taggerIntervals var.tagger,
          live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) =
          ([∗list] iv ∈ var.tagger.entries.map (fun e => (e.1, e.2.1.size)),
          live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) := rfl
      rw [← htag_def]; iexact Htag_sl
    · iapply (hgap_wrap (complementGaps size ivs)
        (fun g hg => (complementGaps_mem_bounded size ivs hivs_bound hivs_pw g hg).1))
      iexact Hgaps_all
  · iintro ⟨%id, %off, #Hm, %hlen, Hfields, Htag, Hgaps⟩
    icases place_meta_unpack_info_ev p (.Enum vmap dt disc size align) id off $$ Hm with
      ⟨⟨%kind, %ba, %asz, %aal, _, #Hi⟩, _⟩
    icases (bigSepL2_tuple_fields_to_live_slice_pts_dq env p (.Enum vmap dt disc size align)
      id off dq vSized mvs hlay_fields halign hfields_pw hlen) $$ [Hm Hfields] with
      ⟨%f_fields, %hf_fields, #Hv_sep2, Hfields_sl⟩
    · isplitr; · iexact Hm
      · iexact Hfields
    icases (bigSepL_tagger_entries_to_fun_dq var.tagger.entries id off dq htag_pw_rd
      (fun e he => (htag_props e he).1)) $$ Htag with ⟨%f_tag, %hf_tag, Htag_sl⟩
    icases (bigSepL_intervals_exists_to_fun_ev (complementGaps size ivs)
      (fun g bs => bs.length = g.2.bytesNat)
      (fun g bs => live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq bs)
      (hivs_all_pw.imp fun h => Or.inl h) (fun _ _ hp => hp)) $$ Hgaps with ⟨%f_gap, %hf_gap, Hgaps_sl⟩
    let f_iv : Offset × Size → List ByteVal := fun iv =>
      if iv ∈ tupleFieldIntervals T vSized then f_fields iv else f_tag iv
    have hf_iv_fields : ∀ iv ∈ tupleFieldIntervals T vSized, f_iv iv = f_fields iv := by
      intro iv hiv; dsimp only [f_iv]; simp [hiv]
    have hf_iv_tag : ∀ iv ∈ taggerIntervals var.tagger, f_iv iv = f_tag iv := by
      intro iv hiv; dsimp only [f_iv]; split
      · rename_i hmem
        have hdisj := hdisj_all iv hmem iv hiv
        simp only [taggerIntervals, List.mem_map] at hiv
        rcases hiv with ⟨e, he, heq⟩
        have hpos := (htag_props e he).1
        have hsz_eq : iv.2 = e.2.1.size := by rw [← heq]
        rw [hsz_eq] at hdisj; omega
      · rfl
    have hlen_iv : ∀ iv ∈ ivs, (f_iv iv).length = iv.2.raw := by
      intro iv hiv; simp only [ivs, List.mem_append] at hiv
      rcases hiv with h1 | h2
      · rw [hf_iv_fields iv h1]; exact hf_fields.2 iv h1
      · rw [hf_iv_tag iv h2]; exact hf_tag.2 iv h2
    have heq_f : ∀ xs : List (Offset × Size), (∀ iv ∈ xs, f_iv iv = f_fields iv) →
        ([∗list] iv ∈ xs, live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_fields iv)) =
        ([∗list] iv ∈ xs, live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_iv iv)) := by
      intro xs hxs; induction xs with
      | nil => rfl
      | cons y ys ihys =>
        rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
          hxs y (by simp), ihys (fun z hz => hxs z (by simp [hz]))]
    have heq_t : ∀ xs : List (Offset × Size), (∀ iv ∈ xs, f_iv iv = f_tag iv) →
        ([∗list] iv ∈ xs, live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_tag iv)) =
        ([∗list] iv ∈ xs, live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_iv iv)) := by
      intro xs hxs; induction xs with
      | nil => rfl
      | cons y ys ihys =>
        rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
          hxs y (by simp), ihys (fun z hz => hxs z (by simp [hz]))]
    have hrec_all := live_slice_pts_recombine_intervals_ev (T := T) (GF := GF) id off dq size ivs f_iv f_gap
      kind ba asz aal hivs_bound hivs_pw hlen_iv (fun g hg => hf_gap g hg)
    icases hrec_all $$ [Hi Hfields_sl Htag_sl Hgaps_sl] with ⟨%bs, %hbs, Hbs⟩
    · isplitr; · iexact Hi
      isplitr [Hgaps_sl]
      · rw [show ivs = tupleFieldIntervals T vSized ++ taggerIntervals var.tagger from rfl,
          (bigSepL_append_ev (GF := GF) (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) _).to_eq]
        isplitl [Hfields_sl]
        · rw [← heq_f (tupleFieldIntervals T vSized) hf_iv_fields]; iexact Hfields_sl
        · rw [← heq_t (taggerIntervals var.tagger) hf_iv_tag]
          have htag_sl_eq : ([∗list] iv ∈ taggerIntervals var.tagger,
              live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_tag iv)) =
              ([∗list] iv ∈ var.tagger.entries.map (fun e => (e.1, e.2.1.size)),
              live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_tag iv)) := rfl
          rw [htag_sl_eq]; iexact Htag_sl
      · iexact Hgaps_sl
    have hvar_dec_bs : OptionT.run (var.ty.decode T bs) = ITree.ret (some (.Tuple mvs)) := by
      rw [hvar]
      apply (Ty.decode_tuple_iff vSized vHead bs (.Tuple mvs)).mpr
      refine ⟨by rw [hhead_sz]; exact hbs.1, mvs, rfl, ?_⟩
      apply (Ty.decodeTupleFields_iff bs vSized mvs hlay_fields).mpr
      refine ⟨hlen, fun i hi => ?_⟩
      rcases hlay_fields (vSized[i]'hi) (List.getElem_mem hi) with ⟨fsz, fal, hlayi⟩
      have hm : i < mvs.length := hlen.symm ▸ hi
      have hprop := hf_fields.1 i hi hm fsz fal hlayi
      have hiv_mem : ((vSized[i]'hi).1, fsz) ∈ tupleFieldIntervals T vSized := by
        unfold tupleFieldIntervals; rw [List.mem_map]; exact ⟨vSized[i]'hi, List.getElem_mem hi, by simp [hlayi]⟩
      have hsub_eq_f := hbs.2.1 _ (List.mem_append_left _ hiv_mem)
      rw [hf_iv_fields _ hiv_mem] at hsub_eq_f
      obtain ⟨fsz', fal', hlayf', hfit⟩ := hfields_props _ (List.getElem_mem hi)
      rw [hlayi] at hlayf'; cases hlayf'; rw [← hbs.1] at hfit
      have hsub_m := subsliceWithLengthM_eq_subsliceBytes bs (vSized[i]'hi).1.bytesNat fsz.bytesNat hfit
      change SpecList.subsliceWithLengthM bs (vSized[i]'hi).1.bytes fsz.bytes = _ at hsub_m
      rw [hsub_eq_f] at hsub_m
      exact ⟨fsz, fal, f_fields ((vSized[i]'hi).1, fsz), hlayi, hsub_m, hprop.2⟩
    ihave Hv_var := (val_valid_tuple_iff_ev env mvs vSized vHead).mpr $$ [Hv_sep2]
    · isplitr; · ipureintro; exact hlen
      · iexact Hv_sep2
    have hv_var_eq : val_valid (GF := GF) T env (.Tuple mvs) var.ty =
        val_valid T env (.Tuple mvs) (.Tuple vSized vHead none) := by rw [hvar]
    icases (val_valid_imp_ValueValid T env (.Tuple mvs) var.ty) $$ [Hv_var] with ⟨%hvv_var, #Hv_var'⟩
    · rw [hv_var_eq]; iexact Hv_var
    have htag_bsk : ∀ e ∈ var.tagger.entries, 0 < e.2.1.size.raw →
        BytesSatisfyKey T bs (e.1, e.2.1.size) (toUnsignedIvs e.2.1 [(e.2.2, e.2.2 + 1)]) := by
      intro e he hpos
      have hiv_mem : (e.1, e.2.1.size) ∈ taggerIntervals var.tagger := by
        unfold taggerIntervals; rw [List.mem_map]; exact ⟨e, he, rfl⟩
      have hsub_eq_t := hbs.2.1 _ (List.mem_append_right _ hiv_mem)
      rw [hf_iv_tag _ hiv_mem] at hsub_eq_t
      have htc := hf_tag.1 e he; rw [← hsub_eq_t] at htc
      have hfit : e.1.raw + e.2.1.size.raw ≤ bs.length := by rw [hbs.1]; exact (htag_props e he).2.2
      exact bytesSatisfyKey_of_tagBytesCheck_ev e bs hfit htc hpos
    have hdec_enum : OptionT.run ((Ty.Enum vmap dt disc size align).decode T bs) =
        ITree.ret (some (.Variant d (.Tuple mvs))) :=
      Ty.decode_enum_of_tagger_bytes env.prog vmap dt disc size align d var (.Tuple mvs) bs
        hwf hget hvv_var hbs.1 hvar_dec_bs htag_bsk
    have hlay_enum : Ty.layout? T (.Enum vmap dt disc size align) = some (.Sized size align) := rfl
    ihave Hraw_enum := (live_place_pts_raw_iff_slice_ev (GF := GF) env p dq bs
      (.Enum vmap dt disc size align) size align hlay_enum).mpr $$ [Hm Hbs]
    · iexists id, off; isplitr; · iexact Hm
      isplitr; · ipureintro; exact hbs.1
      · iexact Hbs
    ihave Hv_enum := (val_valid_enum_iff_ev env d (.Tuple mvs) vmap dt disc size align var hget).mpr $$ Hv_var'
    iapply (live_place_pts_of_decode (GF := GF) env p dq (.Variant d (.Tuple mvs)) bs
      (.Enum vmap dt disc size align) hdec_enum) $$ Hraw_enum Hv_enum

end EnumDqHelpers

/-! ### `CopyApp.isCopyApp` & `CopyApp.isShrCopyApp` (Structural & Primitive `Copy` Extraction) -/

section CopyProofs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem except_bind_ok_ev {ε α β : Type _} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

private theorem evalOwnNoAddr_copy_list
    (κ : InstCtx T GF pc sem)
    (ts : List TyApp) (γt : LLBCThreadId) (vs : List LLBCVal) (af : Nat)
    (hrec : ∀ t ∈ ts, ∀ v ∈ vs,
      evalOwnNoAddr κ (evalTyAppPreds κ) t γt v af ⊢@{IProp GF}
        evalOwnNoAddr κ (evalTyAppPreds κ) t γt v af ∗
        evalOwnNoAddr κ (evalTyAppPreds κ) t γt v af) :
    evalOwnNoAddrList κ (evalTyAppPreds κ) ts γt vs af ⊢@{IProp GF}
      evalOwnNoAddrList κ (evalTyAppPreds κ) ts γt vs af ∗
      evalOwnNoAddrList κ (evalTyAppPreds κ) ts γt vs af := by
  induction ts generalizing vs with
  | nil =>
    cases vs <;> unfold evalOwnNoAddrList
    · iintro _; isplitr <;> itrivial
    · iintro %hf; cases hf
  | cons t ts ih =>
    cases vs with
    | nil => unfold evalOwnNoAddrList; iintro %hf; cases hf
    | cons v vs =>
      unfold evalOwnNoAddrList
      have ht := hrec t (by simp) v (by simp)
      have hts := ih vs (fun t' ht' v' hv' => hrec t' (by simp [ht']) v' (by simp [hv']))
      iintro ⟨Ht, Hts⟩
      icases ht $$ Ht with ⟨Ht1, Ht2⟩
      icases hts $$ Hts with ⟨Hts1, Hts2⟩
      isplitl [Ht1 Hts1]
      · iframe Ht1 Hts1
      · iframe Ht2 Hts2

private theorem evalOwnNoAddr_copy_poly
    (κ : InstCtx T GF pc sem)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (v : LLBCVal) (af : Nat)
    (hCopy : CopyApp κ (TyApp.polyWith nst id tyApps cArgs trArgs))
    (hRec : ∀ (t' : TyApp) (v' : LLBCVal) (af' : Nat),
      (sizeOf v' < sizeOf v ∨ (v' = v ∧ af' < af) ∨
        (v' = v ∧ af' = af ∧ sizeOf t' < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs))) →
      CopyApp κ t' →
      evalOwnNoAddr κ (evalTyAppPreds κ) t' γt v' af' ⊢@{IProp GF}
        evalOwnNoAddr κ (evalTyAppPreds κ) t' γt v' af' ∗
        evalOwnNoAddr κ (evalTyAppPreds κ) t' γt v' af') :
    evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v af ⊢@{IProp GF}
      evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v af ∗
      evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v af := by
  rw [evalOwnNoAddr_polyWith (aliasFuel := af)]
  unfold evalOwnNoAddrPoly
  cases hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
  | error _ => iintro %hf; cases hf
  | ok rty =>
    cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
    | error _ => iintro %hf; cases hf
    | ok rTys =>
      cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
      | error _ => iintro %hf; cases hf
      | ok rTrs =>
        cases hgp : getPolyTy? pc.bundle id with
        | error _ => iintro %hf; cases hf
        | ok pty =>
          dsimp only
          split
          · rename_i P heq_ol
            split at heq_ol
            · cases heq_ol; iintro %hf; cases hf
            · cases heq_ol; iintro %hf; cases hf
            · cases heq_ol; iintro %hf; cases hf
            · cases heq_ol
          · try dsimp only
            cases pty with
            | Int _ | Bool | Char | RawByte | FnDef | FnPtr | RawPtr _ | DynMetadata _
            | VTablePtr _ | Never | PtrMetadata _
            | Slice _ | DynTrait _ _ _ _ _ | Unsupported _ =>
              dsimp only; iintro #H; isplitr <;> iexact H
            | Ref mutbl _ =>
              cases mutbl with
              | Immutable => dsimp only; iintro #H; isplitr <;> iexact H
              | Mutable =>
                exfalso; have hn := hCopy.here; rw [CopyNode.polyWith] at hn
                have hn' := hn rty hres; rw [hgp] at hn'; exact hn'
            | Box _ _ =>
              exfalso; have hn := hCopy.here; rw [CopyNode.polyWith] at hn
              have hn' := hn rty hres; rw [hgp] at hn'; exact hn'
            | Array elem _ =>
              cases hr : rty.ty with
              | Array _ mCount =>
                cases hv' : v with
                | array vs =>
                  dsimp only
                  have hlist := evalOwnNoAddr_copy_list κ
                    (List.replicate vs.length (TyApp.polyWith nst elem tyApps cArgs trArgs)) γt vs af
                    (fun ft hft w hw => by
                      rw [List.mem_replicate] at hft
                      rcases hft with ⟨_, rfl⟩
                      have _hlt : sizeOf w < sizeOf v := by
                        rw [hv']; have hm := List.sizeOf_lt_of_mem hw
                        simp only [LLBCVal.array.sizeOf_spec]; omega
                      exact hRec (TyApp.polyWith nst elem tyApps cArgs trArgs) w af
                        (Or.inl _hlt) (hCopy.step (.array hgp)))
                  iintro ⟨%hlen, Hlist⟩
                  icases hlist $$ Hlist with ⟨H1, H2⟩
                  isplitl [H1]
                  · isplitr; · ipureintro; exact hlen
                    · iexact H1
                  · isplitr; · ipureintro; exact hlen
                    · iexact H2
                | _ => dsimp only; iintro %hf; cases hf
              | _ => dsimp only; iintro %hf; cases hf
            | Pattern base _ =>
              cases af with
              | zero => dsimp only; iintro %hf; cases hf
              | succ af' =>
                dsimp only
                exact hRec (TyApp.polyWith nst base tyApps cArgs trArgs) v af'
                  (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_self af'⟩)) (hCopy.step (.pattern hgp))
            | TypeVar depth vid =>
              by_cases hd : depth = 0
              · subst hd; simp only [beq_self_eq_true, ↓reduceIte]
                cases harg : tyApps[vid]? with
                | none => dsimp only; iintro %hf; cases hf
                | some a =>
                  have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                    have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                    rw [TyApp.polyWith_sizeOf]; omega
                  dsimp only
                  exact hRec a v af (Or.inr (Or.inr ⟨rfl, rfl, _hlt⟩)) (hCopy.step (.typeVar hgp harg))
              · simp only [beq_iff_eq, hd, ↓reduceIte]; iintro %hf; cases hf
            | TraitType trId assocId extraTys extraConsts extraTrs =>
              cases af with
              | zero => dsimp only; iintro %hf; cases hf
              | succ af' =>
                dsimp only
                cases hTT : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                    trId assocId extraTys extraConsts extraTrs nst with
                | none =>
                  dsimp only
                  by_cases hps : isPureScalarTy rty.ty = true
                  · simp only [hps, ↓reduceIte]
                    iintro #H; isplitr <;> iexact H
                  · simp only [Bool.eq_false_iff.mpr hps, Bool.false_eq_true, ↓reduceIte]
                    iintro %hf; cases hf
                | some a =>
                  dsimp only
                  have hih := hRec a v af' (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_self af'⟩))
                    (hCopy.step (.traitType hgp hrl htrs hTT))
                  iintro ⟨%ha, Ha⟩
                  icases hih $$ Ha with ⟨H1, H2⟩
                  isplitl [H1]
                  · isplitr; · ipureintro; exact ha
                    · iexact H1
                  · isplitr; · ipureintro; exact ha
                    · iexact H2
            | Adt declId tArgs cArgs' trArgs' =>
              dsimp only
              cases hadt : findAdt? pc.bundle declId with
              | error _ => dsimp only; iintro %hf; cases hf
              | ok adt =>
                cases hct : resolveConstsAndTraitsLocal T pc.bundle
                    { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
                | error _ => dsimp only; iintro %hf; cases hf
                | ok cr =>
                  rcases cr with ⟨mConsts', rTraits'⟩
                  dsimp only
                  let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
                  let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
                  cases hkind : adt.kind with
                  | Alias inner =>
                    dsimp only
                    cases af with
                    | zero => dsimp only; iintro %hf; cases hf
                    | succ af' =>
                      dsimp only
                      exact hRec (TyApp.polyWith nst inner subApps mConsts' subTrArgs) v af'
                        (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_self af'⟩))
                        (hCopy.step (.adtAlias hgp hrl htrs hadt hct hkind))
                  | Opaque =>
                    have hna := hCopy.here; rw [CopyNode.polyWith] at hna
                    have hna' := hna rty hres; rw [hgp] at hna'
                    obtain ⟨hsem, hbox_f, huc_f⟩ := hna' adt hadt
                    dsimp only; rw [hsem]
                    simp only [hbox_f, huc_f, Bool.false_eq_true, ↓reduceIte]
                    iintro %hf; cases hf
                  | Union _ =>
                    have hna := hCopy.here; rw [CopyNode.polyWith] at hna
                    have hna' := hna rty hres; rw [hgp] at hna'
                    obtain ⟨hsem, hbox_f, huc_f⟩ := hna' adt hadt
                    dsimp only; rw [hsem]
                    simp only [hbox_f, huc_f, Bool.false_eq_true, ↓reduceIte]
                    iintro #H; isplitr <;> iexact H
                  | Struct fields =>
                    have hna := hCopy.here; rw [CopyNode.polyWith] at hna
                    have hna' := hna rty hres; rw [hgp] at hna'
                    obtain ⟨hsem, hbox_f, huc_f⟩ := hna' adt hadt
                    dsimp only; rw [hsem]
                    simp only [hbox_f, huc_f, Bool.false_eq_true, ↓reduceIte]
                    cases hr : rty.ty with
                    | Tuple _ _ unsized =>
                      cases unsized with
                      | some _ => dsimp only; iintro %hf; cases hf
                      | none =>
                        cases hv' : v with
                        | tuple vs =>
                          dsimp only
                          have hlist := evalOwnNoAddr_copy_list κ
                            (fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)) γt vs af
                            (fun ft hft w hw => by
                              simp only [List.mem_map] at hft
                              rcases hft with ⟨fid, hfid, rfl⟩
                              have _hlt : sizeOf w < sizeOf v := by
                                rw [hv']; have hm := List.sizeOf_lt_of_mem hw
                                simp only [LLBCVal.tuple.sizeOf_spec]; omega
                              exact hRec (.poly fid subApps mConsts' subTrArgs) w af
                                (Or.inl _hlt)
                                (hCopy.step (.adtStruct hgp hrl htrs hadt hct hsem hbox_f huc_f hkind hfid)))
                          iintro ⟨%hlen, Hlist⟩
                          icases hlist $$ Hlist with ⟨H1, H2⟩
                          isplitl [H1]
                          · isplitr; · ipureintro; exact hlen
                            · iexact H1
                          · isplitr; · ipureintro; exact hlen
                            · iexact H2
                        | _ => dsimp only; iintro %hf; cases hf
                    | _ => dsimp only; iintro %hf; cases hf
                  | Enum variants =>
                    have hna := hCopy.here; rw [CopyNode.polyWith] at hna
                    have hna' := hna rty hres; rw [hgp] at hna'
                    obtain ⟨hsem, hbox_f, huc_f⟩ := hna' adt hadt
                    dsimp only; rw [hsem]
                    simp only [hbox_f, huc_f, Bool.false_eq_true, ↓reduceIte]
                    cases hr : rty.ty with
                    | Enum vmap _ _ _ _ =>
                      cases hv' : v with
                      | variant d vs =>
                        dsimp only
                        cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
                        | none => dsimp only; iintro %hf; cases hf
                        | some vd =>
                          rcases vd with ⟨vn, vd', vFields⟩
                          cases hvm : vmap.get d with
                          | none => dsimp only; iintro %hf; cases hf
                          | some _ =>
                            dsimp only
                            have hmem_var := List.mem_of_find?_eq_some hvf
                            have hlist := evalOwnNoAddr_copy_list κ
                              (vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)) γt vs af
                              (fun ft hft w hw => by
                                simp only [List.mem_map] at hft
                                rcases hft with ⟨fid, hfid, rfl⟩
                                have _hlt : sizeOf w < sizeOf v := by
                                  rw [hv']; have hm := List.sizeOf_lt_of_mem hw
                                  simp only [LLBCVal.variant.sizeOf_spec]; omega
                                exact hRec (.poly fid subApps mConsts' subTrArgs) w af
                                  (Or.inl _hlt)
                                  (hCopy.step (.adtEnum hgp hrl htrs hadt hct hsem hbox_f huc_f hkind hmem_var hfid)))
                            iintro ⟨%hlen, Hlist⟩
                            icases hlist $$ Hlist with ⟨H1, H2⟩
                            isplitl [H1]
                            · isplitr; · ipureintro; exact hlen
                              · iexact H1
                            · isplitr; · ipureintro; exact hlen
                              · iexact H2
                      | _ => dsimp only; iintro %hf; cases hf
                    | _ => dsimp only; iintro %hf; cases hf

private theorem evalOwnNoAddr_copy_rec
    (κ : InstCtx T GF pc sem) :
    ∀ (t : TyApp) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
      CopyApp κ t →
      evalOwnNoAddr κ (evalTyAppPreds κ) t γt v af ⊢@{IProp GF}
        evalOwnNoAddr κ (evalTyAppPreds κ) t γt v af ∗
        evalOwnNoAddr κ (evalTyAppPreds κ) t γt v af
  | .base i, γt, v, af, hCopy => by
    unfold evalOwnNoAddr
    cases hi : κ.tyArgs[i]? with
    | none => iintro %hf; cases hf
    | some I => exact (hCopy.here I hi).1 γt v
  | .assoc c a, γt, v, af, hCopy => by
    unfold evalOwnNoAddr
    cases hc : κ.traitArgs[c]?.bind (·.assocSem a) with
    | none => iintro %hf; cases hf
    | some I => exact (hCopy.here I hc).1 γt v
  | .poly id tyApps cArgs trArgs, γt, v, af, hCopy =>
    evalOwnNoAddr_copy_poly κ true id tyApps cArgs trArgs γt v af hCopy
      (fun t' v' af' _hlt hC => evalOwnNoAddr_copy_rec κ t' γt v' af' hC)
  | .polyNoTrees id tyApps cArgs trArgs, γt, v, af, hCopy =>
    evalOwnNoAddr_copy_poly κ false id tyApps cArgs trArgs γt v af hCopy
      (fun t' v' af' _hlt hC => evalOwnNoAddr_copy_rec κ t' γt v' af' hC)
  termination_by t _ v af _ => (sizeOf v, af, sizeOf t)
  decreasing_by
    all_goals
      rcases _hlt with h1 | ⟨rfl, h2⟩ | ⟨rfl, rfl, h3⟩
      · exact Prod.Lex.left _ _ h1
      · exact Prod.Lex.right _ (Prod.Lex.left _ _ h2)
      · exact Prod.Lex.right _ (Prod.Lex.right _ h3)

/-- Every `CopyApp κ t` satisfies `IsCopyApp κ t`. -/
theorem CopyApp.isCopyApp (κ : InstCtx T GF pc sem) {t : TyApp} (hCopy : CopyApp κ t) :
    IsCopyApp κ t := by
  intro γt v
  rw [evalTyAppPreds_ownNoAddr]
  exact evalOwnNoAddr_copy_rec κ t γt v 64 hCopy

/-- Every `CopyPoly κ pty` satisfies `IsCopyPoly κ pty`. -/
theorem CopyPoly.isCopyPoly (κ : InstCtx T GF pc sem) {pty : PolyTyId} (hCopy : CopyPoly κ pty) :
    IsCopyPoly κ pty :=
  hCopy.isCopyApp κ

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem except_ite_throw_ok_ev {α : Type _} {c : Bool} {msg : String}
    {k : Except String α} {v : α}
    (h : (if c = true then do let _ ← (throw msg : Except String Unit); k else k) = .ok v) : k = .ok v := by
  cases hc : c
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; exact h
  · simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

private theorem forIn_zipIdx_resolvePoly_strip_err_ev
    {env : MonoEnv} (adt : PolyAdtDecl) (allowPo needSelfTrees needNiche : Bool)
    (errHandler : String → List ResolvedTy → Except String (ForInStep (List ResolvedTy)))
    (herr : ∀ e acc, ∃ e', errHandler e acc = .error e') :
    ∀ (xs : List (PolyTyId × Nat)) (acc res : List ResolvedTy),
      (forIn xs acc fun (t, idx) acc =>
        match MiniRust.Poly.resolvePoly? T pc.bundle env t
            (allowPo || !adtUsesTypeVarByValue pc.bundle adt idx) 63
            (needSelfTrees && pc.bundle.hasPointeeOnly &&
              adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) needNiche with
        | .ok r => (Pure.pure r : Except String ResolvedTy) >>= fun v =>
            Pure.pure (ForInStep.yield (acc ++ [v]))
        | .error err => errHandler err acc) = Except.ok res →
      (forIn xs acc fun (t, idx) acc => do
        let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
          (allowPo || !adtUsesTypeVarByValue pc.bundle adt idx) 63
          (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) needNiche
        return ForInStep.yield (acc ++ [rArg])) = Except.ok res
  | [], acc, res, hfor => by
    simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hfor ⊢
    exact hfor
  | (t, idx) :: xs, acc, res, hfor => by
    simp only [List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hfor ⊢
    cases hr : MiniRust.Poly.resolvePoly? T pc.bundle env t
        (allowPo || !adtUsesTypeVarByValue pc.bundle adt idx) 63
        (needSelfTrees && pc.bundle.hasPointeeOnly &&
          adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) needNiche with
    | error err =>
      simp only [hr] at hfor
      obtain ⟨e', he'⟩ := herr err acc
      simp only [he'] at hfor
      cases hfor
    | ok r1 =>
      simp only [hr] at hfor ⊢
      exact forIn_zipIdx_resolvePoly_strip_err_ev adt allowPo needSelfTrees needNiche errHandler herr xs (acc ++ [r1]) res hfor

private theorem resolveList?_zip_mem_resolve?_ev (κ : InstCtx T GF pc sem) :
    ∀ (ts : List TyApp) (rs : List ResolvedTy) (allowPo : Bool) (fuel : Nat),
      TyApp.resolveList? T pc κ ts allowPo fuel = .ok rs →
      ∀ a r, (a, r) ∈ ts.zip rs → TyApp.resolve? T pc κ a allowPo fuel = .ok r
  | [], [], _, _, _, _, _, h => by simp at h
  | [], _ :: _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, _, h => by simp at h
  | t :: ts, r :: rs, allowPo, fuel, h, a, ra, hm => by
    unfold TyApp.resolveList? at h
    obtain ⟨r', hr', hrest⟩ := except_bind_ok_ev h
    obtain ⟨rs', hrs', hret⟩ := except_bind_ok_ev hrest
    simp only [Pure.pure, Except.pure, Except.ok.injEq, List.cons.injEq] at hret
    rcases hret with ⟨hr_eq, hrs_eq⟩
    subst hr_eq; rw [hrs_eq] at hrs'
    simp only [List.zip_cons_cons, List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm; exact hr'
    · exact resolveList?_zip_mem_resolve?_ev κ ts rs allowPo fuel hrs' a ra hm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem mem_zip_of_getElem?_ev {α β : Type _} (xs : List α) (ys : List β) (i : Nat)
    (a : α) (b : β) (ha : xs[i]? = some a) (hb : ys[i]? = some b) : (a, b) ∈ xs.zip ys := by
  rw [List.getElem?_eq_some_iff] at ha hb
  rcases ha with ⟨hia, rfl⟩; rcases hb with ⟨hib, rfl⟩
  have hlt : i < (xs.zip ys).length := by simp only [List.length_zip]; omega
  simpa [List.getElem_zip] using List.getElem_mem hlt

private theorem forIn_zipIdx_to_resolveList_ev
    (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc sem)
    {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (adt : PolyAdtDecl) (needSelfTrees : Bool) :
    ∀ (xs : List PolyTyId) (off : Nat) (acc res : List ResolvedTy),
      (forIn (xs.zipIdx off) acc fun (t, idx) acc => do
        let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } t
          (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
          (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
        return ForInStep.yield (acc ++ [rArg])) = .ok res →
      ∃ ys, res = acc ++ ys ∧
        TyApp.resolveList? T pc κ ((xs.zipIdx off).map (fun (tid, idx) =>
          let nst := needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)
          TyApp.polyWith nst tid tyApps cArgs trArgs)) true 64 = .ok ys
  | [], _off, acc, res, hfor => by
    simp only [List.zipIdx] at hfor
    have : acc = res := by simpa [Pure.pure, Except.pure] using hfor
    exact ⟨[], by simp [this], rfl⟩
  | t :: xs, off, acc, res, hfor => by
    simp only [List.zipIdx_cons, List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hfor
    cases hr1 : MiniRust.Poly.resolvePoly? T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } t
        (false || !adtUsesTypeVarByValue pc.bundle adt off) 63
        (needSelfTrees && pc.bundle.hasPointeeOnly &&
          adtUsesTypeVarByValue pc.bundle adt off (includeZeroArray := true)) true with
    | error _ => simp only [hr1] at hfor; contradiction
    | ok r1 =>
      simp only [hr1] at hfor
      have hr1_po := resolvePoly?_allowPo_mono_gen 63
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } t
        (false || !adtUsesTypeVarByValue pc.bundle adt off)
        (needSelfTrees && pc.bundle.hasPointeeOnly &&
          adtUsesTypeVarByValue pc.bundle adt off (includeZeroArray := true)) true r1 hr1
      have hr1_64 := hFuel.up63 hr1_po
      have hhead : TyApp.resolve? T pc κ
          (TyApp.polyWith (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt off (includeZeroArray := true))
            t tyApps cArgs trArgs) true 64 = .ok r1 := by
        rw [TyApp.resolve?_polyWith pc κ _ t tyApps cArgs trArgs true 64, hlist]
        dsimp only [bind, Except.bind]; rw [htrs]; exact hr1_64
      obtain ⟨ys, hres, htail⟩ :=
        forIn_zipIdx_to_resolveList_ev hFuel κ hlist htrs adt needSelfTrees xs (off + 1) (acc ++ [r1]) res hfor
      refine ⟨r1 :: ys, ?_, ?_⟩
      · simp [hres, List.append_assoc]
      · simp only [List.zipIdx_cons, List.map_cons, TyApp.resolveList?, bind, Except.bind, Pure.pure, Except.pure]
        rw [hhead, htail]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem forIn_resolveTraitRef_length_ev
    (env : MonoEnv) :
    ∀ (trArgs : List TraitRefId) (acc res : List ResolvedTraitRef),
      (forIn trArgs acc fun tr acc => do
        return ForInStep.yield (acc ++ [← resolveTraitRef? T pc.bundle env tr 63])) = .ok res →
      res.length = acc.length + trArgs.length
  | [], acc, res, hfor => by
    simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hfor
    subst hfor; simp
  | tr :: trs, acc, res, hfor => by
    simp only [List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hfor
    cases hr : resolveTraitRef? T pc.bundle env tr 63 with
    | error _ => simp only [hr] at hfor; contradiction
    | ok r =>
      simp only [hr] at hfor
      have ih := forIn_resolveTraitRef_length_ev env trs (acc ++ [r]) res hfor
      simp only [List.length_append, List.length_singleton] at ih
      simp only [List.length_cons]; omega

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem resolveConstsAndTraitsLocal_length_ev
    {env : MonoEnv} {cArgs : List PolyConst} {trArgs : List TraitRefId}
    {mConsts : List Int} {rTraits : List ResolvedTraitRef}
    (h : resolveConstsAndTraitsLocal T pc.bundle env cArgs trArgs 63 = .ok (mConsts, rTraits)) :
    rTraits.length = trArgs.length := by
  unfold resolveConstsAndTraitsLocal resolveConstsAndTraits at h
  obtain ⟨_, _, hrest⟩ := except_bind_ok_ev h
  obtain ⟨rt, hfor, hret⟩ := except_bind_ok_ev hrest
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
  rw [← hret.2]
  have hlen := forIn_resolveTraitRef_length_ev env trArgs [] rt hfor
  simpa using hlen

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem resolvePoly?_adt_entry_ev
    {env : MonoEnv} (henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) env)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId}
    {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl} {rty : ResolvedTy}
    (needSelfTrees : Bool)
    (hget : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle env id false 64 needSelfTrees true = .ok rty) :
    ∃ (rTys63 : List ResolvedTy) (mConsts63 : List Int) (rTraits63 : List ResolvedTraitRef)
      (entry : OracleEntry) (spec : AdtReprSpec),
      (forIn tArgs.zipIdx ([] : List ResolvedTy) fun (t, idx) acc => do
        let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
          (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
          (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
        return ForInStep.yield (acc ++ [rArg])) = .ok rTys63 ∧
      (∀ r ∈ rTys63, r.isCycleStub = false) ∧
      resolveConstsAndTraitsLocal T pc.bundle env cArgs' trArgs' 63 = .ok (mConsts63, rTraits63) ∧
      entry ∈ pc.bundle.oracle.entries ∧
      entry.matchesKeyDestructCompat declId (rTys63.map (·.ty)) mConsts63 (rTys63.map (·.pointee))
        rTraits63 (rTys63.map (·.isPointeeOnly))
        (normNicheTrees (rTys63.map (·.nicheTree)))
        (normDynAssocs (rTys63.map (·.dynAssocs)))
        (normDynAssocArgKeysList (rTys63.map (·.dynAssocArgKeys)))
        (rTys63.map (·.dynAssocValKeys)) (rTys63.map (·.nominalKey))
        (normRawMarkers (rTys63.map ResolvedTy.rawMarkersOpt)) = true ∧
      entry.declId = declId ∧ entry.pointeeOnly = false ∧ entry.pointeeInfo = some rty.pointee ∧
      entry.monoTy = rty.ty ∧
      buildEntrySpec? T pc.bundle entry = .ok (spec,
        { ty := rty.ty, pointee := rty.pointee,
          rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }) ∧
      AdtHasRepr T pc.env.prog spec
        { ty := rty.ty, pointee := rty.pointee,
          rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }
        pc.bundle.cEnumMinBytes := by
  unfold MiniRust.Poly.resolvePoly? at hpoly
  rw [hget] at hpoly; dsimp only [bind, Except.bind] at hpoly
  obtain ⟨adt', hadt', hrest1⟩ := except_bind_ok_ev hpoly
  have hadtEq : adt' = adt := by rw [hadt] at hadt'; exact (Except.ok.inj hadt').symm
  cases hadtEq
  obtain ⟨rTys63, hforT, hrest2⟩ := except_bind_ok_ev hrest1
  obtain ⟨mConsts63, hmC, hrest3⟩ := except_bind_ok_ev hrest2
  obtain ⟨rTraits63, hforTr, hrest4⟩ := except_bind_ok_ev hrest3
  have hforT' : (forIn tArgs.zipIdx ([] : List ResolvedTy) fun (t, idx) acc => do
      let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
        (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
        (needSelfTrees && pc.bundle.hasPointeeOnly &&
          adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
      return ForInStep.yield (acc ++ [rArg])) = .ok rTys63 := by
    refine forIn_zipIdx_resolvePoly_strip_err_ev adt false needSelfTrees true _ ?_ tArgs.zipIdx [] rTys63 hforT
    intro e _acc
    by_cases hst : e.startsWith "LayoutOracle missing entry"
    · simp only [hst, ↓reduceIte]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨e, rfl⟩
    · simp only [hst, Bool.false_eq_true, ↓reduceIte]
      exact ⟨e, rfl⟩
  have hrTys_nc : ∀ r ∈ rTys63, r.isCycleStub = false := by
    have hgen : ∀ (xs : List (PolyTyId × Nat)) (acc res : List ResolvedTy),
        (∀ r ∈ acc, r.isCycleStub = false) →
        (forIn xs acc fun (t, idx) acc => do
          let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
            (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
            (needSelfTrees && pc.bundle.hasPointeeOnly &&
              adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
          return ForInStep.yield (acc ++ [rArg])) = .ok res →
        ∀ r ∈ res, r.isCycleStub = false := by
      intro xs; induction xs with
      | nil =>
        intro acc res hacc hf
        simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hf
        subst hf; exact hacc
      | cons p xs ih =>
        rcases p with ⟨t, idx⟩
        intro acc res hacc hf
        simp only [List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hf
        cases hr1 : MiniRust.Poly.resolvePoly? T pc.bundle env t
            (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
            (needSelfTrees && pc.bundle.hasPointeeOnly &&
              adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true with
        | error err => simp only [hr1] at hf; cases hf
        | ok r1 =>
          simp only [hr1] at hf
          refine ih (acc ++ [r1]) res (fun x hx => ?_) hf
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hacc x hx
          · exact LLBC.Poly.resolvePoly?_isCycleStub_false pc.noCycleStubs henv_nc hr1
    exact hgen tArgs.zipIdx [] rTys63 (fun _ h => by cases h) hforT'
  have hct : resolveConstsAndTraitsLocal T pc.bundle env cArgs' trArgs' 63 = .ok (mConsts63, rTraits63) := by
    unfold resolveConstsAndTraitsLocal resolveConstsAndTraits
    simp only [bind, Except.bind, Pure.pure, Except.pure] at hmC hforTr ⊢; rw [hmC]; dsimp only; rw [hforTr]
  have hOracleOk : ∃ entry,
      pc.bundle.oracle.lookup? declId (rTys63.map (·.ty)) mConsts63
          (rTys63.map (·.pointee)) rTraits63 (rTys63.map (·.isPointeeOnly))
          (normNicheTrees (rTys63.map (·.nicheTree)))
          (normDynAssocs (rTys63.map (·.dynAssocs)))
          (normDynAssocArgKeysList (rTys63.map (·.dynAssocArgKeys)))
          (rTys63.map (·.dynAssocValKeys)) (rTys63.map (·.nominalKey))
          (normRawMarkers (rTys63.map ResolvedTy.rawMarkersOpt)) = some entry ∧
        entry.pointeeOnly = false ∧ entry.pointeeInfo = some rty.pointee ∧ entry.monoTy = rty.ty := by
    cases hk : adt.kind with
    | Alias inner => exact absurd hk (hnotAlias inner)
    | Struct _ | Union _ | Enum _ | Opaque =>
      rw [hk] at hrest4; dsimp only at hrest4
      cases hlook : pc.bundle.oracle.lookup? declId (rTys63.map (·.ty)) mConsts63
          (rTys63.map (·.pointee)) rTraits63 (rTys63.map (·.isPointeeOnly))
          (normNicheTrees (rTys63.map (·.nicheTree)))
          (normDynAssocs (rTys63.map (·.dynAssocs)))
          (normDynAssocArgKeysList (rTys63.map (·.dynAssocArgKeys)))
          (rTys63.map (·.dynAssocValKeys)) (rTys63.map (·.nominalKey))
          (normRawMarkers (rTys63.map ResolvedTy.rawMarkersOpt)) with
      | none =>
        rw [hlook] at hrest4; dsimp only at hrest4
        by_cases h_unp : ((adt.unpinRule == .Unknown) || (adt.unsafeUnpinRule == .Unknown)) = true
        · simp [h_unp, throw, throwThe, MonadExceptOf.throw] at hrest4
        · simp only [h_unp] at hrest4
          obtain ⟨_, _, hrest5⟩ := except_bind_ok_ev hrest4
          split at hrest5
          · cases hrest5
          · split at hrest5 <;> simp [throw, throwThe, MonadExceptOf.throw] at hrest5
      | some entry =>
        rw [hlook] at hrest4; dsimp only at hrest4
        cases hpo : entry.pointeeOnly with
        | true => simp [hpo, throw, throwThe, MonadExceptOf.throw] at hrest4
        | false =>
          simp only [hpo, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrest4
          cases hpi : entry.pointeeInfo with
          | none => simp [hpi, throw, throwThe, MonadExceptOf.throw] at hrest4
          | some pi =>
            simp only [hpi, Pure.pure, Except.pure] at hrest4
            split at hrest4
            · simp only [Except.ok.injEq] at hrest4
              exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
            · split at hrest4
              · split at hrest4
                · cases h5 : rTys63.head? <;> simp only [h5, Except.ok.injEq] at hrest4 <;>
                    exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
                · first
                  | (simp only [Except.ok.injEq] at hrest4
                     exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩)
                  | (obtain ⟨_, _, h5⟩ := except_bind_ok_ev hrest4
                     simp only [Except.ok.injEq] at h5
                     exact ⟨entry, rfl, hpo, by rw [← h5]; exact hpi, by rw [← h5]⟩)
              · simp only [Except.ok.injEq] at hrest4
                exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
  rcases hOracleOk with ⟨entry, hlook, hpo, hpiEq, htyEq⟩
  obtain ⟨hmem, hcompat⟩ := LLBC.Poly.oracle_lookup?_mem hlook
  obtain ⟨spec, r0, hspec, hrepr⟩ := pc.oracleValid.2 entry hmem
  have hr0 :
      r0 = { ty := entry.monoTy, pointee := rty.pointee, rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? } := by
    unfold buildEntrySpec? at hspec
    cases hf : pc.bundle.adts.find? (·.id == entry.declId) with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hspec
    | some a =>
      rw [hf, hpiEq] at hspec; dsimp only [bind, Except.bind] at hspec
      cases hbox : a.isBox
      · simp only [hbox, Bool.false_eq_true, ↓reduceIte] at hspec
        replace hspec := except_ite_throw_ok_ev hspec
        replace hspec := except_ite_throw_ok_ev hspec
        replace hspec := except_ite_throw_ok_ev hspec
        simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hspec
        obtain ⟨_, _, hrest⟩ := except_bind_ok_ev hspec
        cases hk : a.kind <;> rw [hk] at hrest <;> dsimp only at hrest <;>
          first
          | (obtain ⟨_, _, hret⟩ := except_bind_ok_ev hrest
             replace hret := except_ite_throw_ok_ev hret
             simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret; exact hret.2.symm)
          | (simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrest; exact hrest.2.symm)
      · simp only [hbox, ↓reduceIte, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hspec
        split at hspec
        · cases hspec; rfl
        · cases hspec
  subst hr0
  have hdeclId : entry.declId = declId := by
    unfold OracleEntry.matchesKeyDestructCompat at hcompat
    simp only [Bool.and_eq_true, beq_iff_eq] at hcompat; exact hcompat.1.1.1.1.1.1.1.1.1.1.1
  exact ⟨rTys63, mConsts63, rTraits63, entry, spec, hforT', hrTys_nc, hct, hmem, hcompat,
    hdeclId, hpo, hpiEq, htyEq, by simpa [htyEq] using hspec, by simpa [htyEq] using hrepr⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem resolvePoly?_struct_fields_ev
    {env : MonoEnv} (henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) env)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId}
    {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl}
    {fields : List PolyTyId} {rty : ResolvedTy}
    (needSelfTrees : Bool)
    (hget : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotBox : adt.isBox = false) (hkind : adt.kind = .Struct fields)
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle env id false 64 needSelfTrees true = .ok rty) :
    ∃ (rTys63 entryTys : List ResolvedTy) (mConsts63 : List Int) (rTraits63 entryTraits : List ResolvedTraitRef)
      (rFields : List ResolvedTy) (sizedFields : List (Offset × Ty))
      (head : TupleHeadLayout) (unsizedField : Option Ty),
      (forIn tArgs.zipIdx ([] : List ResolvedTy) fun (t, idx) acc => do
        let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
          (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
          (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
        return ForInStep.yield (acc ++ [rArg])) = .ok rTys63 ∧
      resolveConstsAndTraitsLocal T pc.bundle env cArgs' trArgs' 63 = .ok (mConsts63, rTraits63) ∧
      fields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle
        { tyArgs := entryTys, constArgs := mConsts63, traitArgs := entryTraits }) = .ok rFields ∧
      (∀ fid ∈ fields, ∀ r₁ r₂,
        MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := entryTys, constArgs := mConsts63, traitArgs := entryTraits } fid false 64 = .ok r₁ →
        MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys63, constArgs := mConsts63, traitArgs := rTraits63 } fid false 64 = .ok r₂ →
        r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee) ∧
      rty.ty = .Tuple sizedFields head unsizedField ∧
      (unsizedField = none →
        sizedFields.length = rFields.length ∧
        ∀ i (hi : i < rFields.length) (hs : i < sizedFields.length),
          (sizedFields[i]'hs).2 = (rFields[i]'hi).ty) := by
  have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun _ hk => by rw [hkind] at hk; cases hk
  obtain ⟨rTys63, mConsts63, rTraits63, entry, spec, hforT, hrTys_nc, hct, hmem, hcompat,
    hdeclId, hpo, hpiEq, _, hspec, hrepr⟩ := resolvePoly?_adt_entry_ev henv_nc needSelfTrees hget hadt hnotAlias hpoly
  have hfind : pc.bundle.adts.find? (·.id == entry.declId) = some adt := by
    have hadt' : findAdt? pc.bundle entry.declId = .ok adt := by rw [hdeclId]; exact hadt
    unfold findAdt? at hadt'
    cases hf : pc.bundle.adts.find? (·.id == entry.declId) with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hadt'
    | some _ => simp only [hf, Pure.pure, Except.pure, Except.ok.injEq] at hadt'; cases hadt'; rfl
  have hspec' := hspec; unfold buildEntrySpec? at hspec'; rw [hfind, hpiEq] at hspec'
  dsimp only [bind, Except.bind] at hspec'
  simp only [hnotBox, Bool.false_eq_true, ↓reduceIte] at hspec'
  replace hspec' := except_ite_throw_ok_ev hspec'
  replace hspec' := except_ite_throw_ok_ev hspec'
  replace hspec' := except_ite_throw_ok_ev hspec'
  simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hspec'
  obtain ⟨entryEnv, hbuild, hrest⟩ := except_bind_ok_ev hspec'
  rw [hkind] at hrest; dsimp only at hrest
  obtain ⟨rFields, hmap, hret⟩ := except_bind_ok_ev hrest
  replace hret := except_ite_throw_ok_ev hret
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
  obtain ⟨htrArgsLen, hEntries⟩ := pc.oracleExact declId adt hadt
  have htrArgsLen' : trArgs'.length = adt.numTraitClauses :=
    htrArgsLen tArgs cArgs' trArgs' (LLBC.Poly.getPolyTy?_mem_polyTypes hget)
  have hrTraitsLen : rTraits63.length = adt.numTraitClauses := by
    rw [resolveConstsAndTraitsLocal_length_ev hct, htrArgsLen']
  obtain ⟨hptsLen, hpoLen, _, htrNL, _, _, hcongr⟩ := hEntries entry hmem hdeclId
  have henvEq := LLBC.Poly.buildEntryEnv?_of_matchesKeyDestructCompat hcompat hptsLen hpoLen htrNL hbuild
  subst entryEnv; rw [← hret.1] at hrepr
  obtain ⟨sizedFields, head, unsizedField, hinv⟩ := LLBC.Poly.AdtHasRepr.inv_struct hrepr
  refine ⟨rTys63, _, mConsts63, rTraits63, entry.resolvedTraitArgs, rFields, sizedFields, head, unsizedField,
    hforT, hct, hmap, ?_, hinv.1, fun hu => ⟨(hinv.2.2.2.2.1 hu).1, (hinv.2.2.2.2.1 hu).2⟩⟩
  intro fid hfid r₁ r₂ hr₁ hr₂
  exact hcongr rTys63 mConsts63 rTraits63 hrTraitsLen hrTys_nc hcompat fid r₁ r₂
    (by rw [hkind]; exact hfid) hr₁ hr₂

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem resolvePoly?_enum_fields_ev
    {env : MonoEnv} (henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) env)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId}
    {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl}
    {variants : List (String × Int × List PolyTyId)} {rty : ResolvedTy}
    (needSelfTrees : Bool)
    (hget : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotBox : adt.isBox = false) (hkind : adt.kind = .Enum variants)
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle env id false 64 needSelfTrees true = .ok rty) :
    ∃ (rTys63 entryTys : List ResolvedTy) (mConsts63 : List Int) (rTraits63 entryTraits : List ResolvedTraitRef)
      (rVariants : List (Int × List ResolvedTy)) (vmap : SpecMap Int Variant)
      (discTy : IntType) (disc : Discriminator) (size : Size) (align : Align),
      (forIn tArgs.zipIdx ([] : List ResolvedTy) fun (t, idx) acc => do
        let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
          (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
          (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
        return ForInStep.yield (acc ++ [rArg])) = .ok rTys63 ∧
      resolveConstsAndTraitsLocal T pc.bundle env cArgs' trArgs' 63 = .ok (mConsts63, rTraits63) ∧
      variants.mapM (fun (_, disc, fs) => do
        let rFs ← fs.mapM (MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := entryTys, constArgs := mConsts63, traitArgs := entryTraits })
        pure (disc, rFs)) = .ok rVariants ∧
      (∀ vn vd fs, (vn, vd, fs) ∈ variants → ∀ fid ∈ fs, ∀ r₁ r₂,
        MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := entryTys, constArgs := mConsts63, traitArgs := entryTraits } fid false 64 = .ok r₁ →
        MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys63, constArgs := mConsts63, traitArgs := rTraits63 } fid false 64 = .ok r₂ →
        r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee) ∧
      rty.ty = .Enum vmap discTy disc size align ∧
      (∀ d rFs, (d, rFs) ∈ rVariants →
        ∃ var vSized vHead,
          vmap.get d = some var ∧ var.ty = .Tuple vSized vHead none ∧
          vSized.length = rFs.length ∧
          ∀ i (hi : i < rFs.length) (hs : i < vSized.length), (vSized[i]'hs).2 = (rFs[i]'hi).ty) := by
  have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun _ hk => by rw [hkind] at hk; cases hk
  obtain ⟨rTys63, mConsts63, rTraits63, entry, spec, hforT, hrTys_nc, hct, hmem, hcompat,
    hdeclId, hpo, hpiEq, _, hspec, hrepr⟩ := resolvePoly?_adt_entry_ev henv_nc needSelfTrees hget hadt hnotAlias hpoly
  have hfind : pc.bundle.adts.find? (·.id == entry.declId) = some adt := by
    have hadt' : findAdt? pc.bundle entry.declId = .ok adt := by rw [hdeclId]; exact hadt
    unfold findAdt? at hadt'
    cases hf : pc.bundle.adts.find? (·.id == entry.declId) with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hadt'
    | some _ => simp only [hf, Pure.pure, Except.pure, Except.ok.injEq] at hadt'; cases hadt'; rfl
  have hspec' := hspec; unfold buildEntrySpec? at hspec'; rw [hfind, hpiEq] at hspec'
  dsimp only [bind, Except.bind] at hspec'
  simp only [hnotBox, Bool.false_eq_true, ↓reduceIte] at hspec'
  replace hspec' := except_ite_throw_ok_ev hspec'
  replace hspec' := except_ite_throw_ok_ev hspec'
  replace hspec' := except_ite_throw_ok_ev hspec'
  simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hspec'
  obtain ⟨entryEnv, hbuild, hrest⟩ := except_bind_ok_ev hspec'
  rw [hkind] at hrest; dsimp only at hrest
  obtain ⟨rVariants, hmap, hret⟩ := except_bind_ok_ev hrest
  replace hret := except_ite_throw_ok_ev hret
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
  obtain ⟨htrArgsLen, hEntries⟩ := pc.oracleExact declId adt hadt
  have htrArgsLen' : trArgs'.length = adt.numTraitClauses :=
    htrArgsLen tArgs cArgs' trArgs' (LLBC.Poly.getPolyTy?_mem_polyTypes hget)
  have hrTraitsLen : rTraits63.length = adt.numTraitClauses := by
    rw [resolveConstsAndTraitsLocal_length_ev hct, htrArgsLen']
  obtain ⟨hptsLen, hpoLen, _, htrNL, _, _, hcongr⟩ := hEntries entry hmem hdeclId
  have henvEq := LLBC.Poly.buildEntryEnv?_of_matchesKeyDestructCompat hcompat hptsLen hpoLen htrNL hbuild
  subst entryEnv; rw [← hret.1] at hrepr
  obtain ⟨vmap, discTy, disc, size, align, hinv⟩ := LLBC.Poly.AdtHasRepr.inv_enum hrepr
  refine ⟨rTys63, _, mConsts63, rTraits63, entry.resolvedTraitArgs, rVariants, vmap, discTy, disc, size, align,
    hforT, hct, hmap, ?_, hinv.1, fun d rFs hd => ?_⟩
  · intro vn vd fs hmem_v fid hfid r₁ r₂ hr₁ hr₂
    exact hcongr rTys63 mConsts63 rTraits63 hrTraitsLen hrTys_nc hcompat fid r₁ r₂
      (by rw [hkind]; exact ⟨vn, vd, fs, hmem_v, hfid⟩) hr₁ hr₂
  · rcases hinv.2.2.2.2.2.2.1 d rFs hd with ⟨var, vSized, vHead, h1, h2, _, _, h5, h6, _⟩
    exact ⟨var, vSized, vHead, h1, h2, h5, h6⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem mapM_rel_of_pointwise_ev {α β ε : Type _} {R : β → β → Prop}
    {f g : α → Except ε β} :
    ∀ {xs : List α} {rs₁ rs₂ : List β},
      xs.mapM f = .ok rs₁ →
      xs.mapM g = .ok rs₂ →
      (∀ x ∈ xs, ∀ a b, f x = .ok a → g x = .ok b → R a b) →
      rs₁.length = rs₂.length ∧ ∀ (i : Nat) (h1 : i < rs₁.length) (h2 : i < rs₂.length),
        R (rs₁[i]'h1) (rs₂[i]'h2)
  | [], rs₁, rs₂, h1, h2, _ => by
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h1 h2
    subst h1; subst h2
    exact ⟨rfl, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | x :: xs, rs₁, rs₂, h1, h2, hagree => by
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at h1 h2
    obtain ⟨a, ha, hrest1⟩ := except_bind_ok_ev h1
    obtain ⟨b, hb, hrest2⟩ := except_bind_ok_ev h2
    obtain ⟨rs1', has, hret1⟩ := except_bind_ok_ev hrest1
    obtain ⟨rs2', hbs, hret2⟩ := except_bind_ok_ev hrest2
    simp only [Except.ok.injEq] at hret1 hret2
    subst hret1; subst hret2
    have hab : R a b := hagree x (by simp) a b ha hb
    have hrest := mapM_rel_of_pointwise_ev (R := R) has hbs (fun y hy => hagree y (by simp [hy]))
    refine ⟨by simp [hrest.1], fun i h1' h2' => ?_⟩
    cases i with
    | zero => exact hab
    | succ j => exact hrest.2 j (Nat.lt_of_succ_lt_succ h1') (Nat.lt_of_succ_lt_succ h2')

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem exists_getElem_error_of_mapM_error_ev {α β ε : Type _}
    {g : α → Except ε β} :
    ∀ {xs : List α} {e : ε},
      xs.mapM g = .error e →
      ∃ (i : Nat) (hi : i < xs.length) (e' : ε), g (xs[i]'hi) = .error e'
  | [], e, h => by
    simp [List.mapM_nil, Pure.pure, Except.pure] at h
  | x :: xs, e, h => by
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at h
    cases hx : g x with
    | error e' => exact ⟨0, by simp, e', by simpa using hx⟩
    | ok b =>
      simp only [hx] at h
      cases hxs : xs.mapM g with
      | ok bs => simp [hxs] at h
      | error e' =>
        obtain ⟨j, hj, e'', hgj⟩ := exists_getElem_error_of_mapM_error_ev hxs
        exact ⟨j + 1, Nat.succ_lt_succ hj, e'', by simpa using hgj⟩

private theorem evalShrPlace_poly_error_ev
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat) {e : String}
    (herr : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .error e) :
    evalShrPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v af ⊢@{IProp GF} iprop(⌜False⌝) := by
  rw [evalShrPlace_polyWith (aliasFuel := af)]; unfold evalShrPlacePoly
  rw [herr]

private theorem evalShrPlaceFieldList_poly_error_ev
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (af : Nat) :
    ∀ (fieldApps : List TyApp) (q : Qp) (p : MrPlace) (sizedFields : List (Offset × Ty))
      (γt : LLBCThreadId) (vs : List LLBCVal) (i : Nat) (hi : i < fieldApps.length)
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {e : String},
      vs.length = fieldApps.length →
      sizedFields.length = fieldApps.length →
      fieldApps[i]'hi = .poly id tyApps cArgs trArgs →
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .error e →
      evalShrPlaceFieldList κ Φ fieldApps q p sizedFields γt vs af ⊢@{IProp GF} iprop(⌜False⌝)
  | [], _, _, _, _, _, _, hi, _, _, _, _, _, _, _, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, _, _, [], _, _, _, _, _, _, _, _, _, _, hsf, _, _ => by simp at hsf
  | _ :: _, _, _, _ :: _, _, [], _, _, _, _, _, _, _, hvs, _, _, _ => by simp at hvs
  | t :: ts, q, p, sf :: sfs, γt, v :: vs, 0, _, id, tyApps, cArgs, trArgs, e, _, _, hfa, herr => by
    simp only [List.getElem_cons_zero] at hfa
    subst hfa
    unfold evalShrPlaceFieldList
    iintro ⟨Ht, _⟩
    have hstep := evalShrPlace_poly_error_ev κ Φ (nst := true) γt q (placeOffset p sf.1) v af herr
    simp only [TyApp.polyWith, ↓reduceIte] at hstep
    iapply hstep
    iexact Ht
  | _ :: ts, q, p, _ :: sfs, γt, _ :: vs, j + 1, hi, id, tyApps, cArgs, trArgs, e, hvs, hsf, hfa, herr => by
    simp only [List.getElem_cons_succ] at hfa
    unfold evalShrPlaceFieldList
    iintro ⟨_, Hrest⟩
    iapply (evalShrPlaceFieldList_poly_error_ev κ Φ af ts q p sfs γt vs j (Nat.lt_of_succ_lt_succ hi)
      (by simpa using hvs) (by simpa using hsf) hfa herr)
    iexact Hrest

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem mapM_resolvePoly_getElem_ev (env : MonoEnv) :
    ∀ (fids : List PolyTyId) (rs : List ResolvedTy),
      fids.mapM (MiniRust.Poly.resolvePoly? T pc.bundle env) = .ok rs →
      rs.length = fids.length ∧
      ∀ (i : Nat) (hi1 : i < fids.length) (hi2 : i < rs.length),
        MiniRust.Poly.resolvePoly? T pc.bundle env (fids[i]'hi1) false 64 = .ok (rs[i]'hi2)
  | [], rs, h => by
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨rfl, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | fid :: fids', rs, h => by
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at h
    cases hr0 : MiniRust.Poly.resolvePoly? T pc.bundle env fid false 64 with
    | error _ => simp [hr0] at h
    | ok r0 =>
      simp only [hr0] at h
      cases hrs : fids'.mapM (MiniRust.Poly.resolvePoly? T pc.bundle env) with
      | error _ => simp [hrs] at h
      | ok rs' =>
        simp only [hrs, Except.ok.injEq] at h; subst h
        have ih := mapM_resolvePoly_getElem_ev env fids' rs' hrs
        refine ⟨by simp [ih.1], fun i hi1 hi2 => ?_⟩
        cases i with
        | zero => exact hr0
        | succ j => exact ih.2 j (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem enum_variants_find_mapM_ev
    (env : MonoEnv) (d : Int) (vn : String) (vd : Int) (vFields : List PolyTyId) :
    ∀ (variants : List (String × Int × List PolyTyId)) (rVariants : List (Int × List ResolvedTy)),
      variants.find? (fun (_, d', _) => d' == d) = some (vn, vd, vFields) →
      variants.mapM (fun (_, disc, fs) => do
        let rFs ← fs.mapM (MiniRust.Poly.resolvePoly? T pc.bundle env)
        Pure.pure (disc, rFs)) = .ok rVariants →
      ∃ rFs, (d, rFs) ∈ rVariants ∧ vFields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle env) = .ok rFs
  | [], _, hf, _ => by simp at hf
  | (n, disc, fs) :: vs, rVariants, hf, hm => by
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at hm
    obtain ⟨⟨disc', rFs⟩, hpair, hrest0⟩ := except_bind_ok_ev hm
    obtain ⟨rFs', hfs, hpeq⟩ := except_bind_ok_ev hpair
    simp only [Except.ok.injEq, Prod.mk.injEq] at hpeq
    rcases hpeq with ⟨h1, h2⟩; subst h1 h2
    obtain ⟨rest, hrest, hret⟩ := except_bind_ok_ev hrest0
    simp only [Except.ok.injEq] at hret; subst hret
    simp only [List.find?] at hf
    by_cases hd : (disc == d) = true
    · simp only [hd, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl⟩ := hf
      have hdisc : disc = d := beq_iff_eq.mp hd
      subst hdisc; exact ⟨rFs', by simp, hfs⟩
    · have hdf : (disc == d) = false := by cases h : (disc == d) <;> simp_all
      simp only [hdf] at hf
      obtain ⟨rFs', hmem, hmap⟩ := enum_variants_find_mapM_ev env d vn vd vFields vs rest hf hrest
      exact ⟨rFs', List.mem_cons_of_mem _ hmem, hmap⟩

private theorem evalShrPlaceArrayElems_shrCopy
    (κ : InstCtx T GF pc sem)
    (elemApp : TyApp) (mElem : Ty) (q : Qp) (p : MrPlace) (elemSz : Size)
    (γt : LLBCThreadId) (af : Nat) :
    ∀ (idx : Nat) (vs : List LLBCVal),
      (∀ (j : Nat) (w : LLBCVal), w ∈ vs →
        evalShrPlace κ (evalTyAppPreds κ) elemApp γt q
          (placeOffset p ⟨(idx + j) * elemSz.raw⟩) w af ⊢@{IProp GF}
          ∃ mv, live_place_pts T pc.env (placeOffset p ⟨(idx + j) * elemSz.raw⟩) (.own q) mv mElem ∗
            (live_place_pts T pc.env (placeOffset p ⟨(idx + j) * elemSz.raw⟩) (.own q) mv mElem -∗
              evalShrPlace κ (evalTyAppPreds κ) elemApp γt q
                (placeOffset p ⟨(idx + j) * elemSz.raw⟩) w af) ∗
            concretizesApp κ elemApp w mv af ∗
            evalOwnNoAddr κ (evalTyAppPreds κ) elemApp γt w af) →
      evalShrPlaceArrayElems κ (evalTyAppPreds κ) elemApp q p elemSz idx γt vs af ⊢@{IProp GF}
        ∃ mvs : List MrValue,
          ⌜mvs.length = vs.length⌝ ∗
          ([∗list] j ↦ mv ∈ mvs,
            live_place_pts T pc.env (placeOffset p ⟨(idx + j) * elemSz.raw⟩) (.own q) mv mElem) ∗
          (([∗list] j ↦ mv ∈ mvs,
            live_place_pts T pc.env (placeOffset p ⟨(idx + j) * elemSz.raw⟩) (.own q) mv mElem) -∗
            evalShrPlaceArrayElems κ (evalTyAppPreds κ) elemApp q p elemSz idx γt vs af) ∗
          concretizesList κ af (List.replicate vs.length elemApp) vs mvs ∗
          evalOwnNoAddrList κ (evalTyAppPreds κ) (List.replicate vs.length elemApp) γt vs af
  | _, [], _ => by
    dsimp only [List.length_nil, List.replicate_zero]
    unfold evalShrPlaceArrayElems concretizesList evalOwnNoAddrList
    iintro _; iexists []
    isplitr; · ipureintro; rfl
    isplitr; · rw [BigSepL.bigSepL_nil.to_eq]; itrivial
    isplitr; · iintro _; itrivial
    isplitr <;> itrivial
  | idx, w :: ws, hrec => by
    have hw :
        evalShrPlace κ (evalTyAppPreds κ) elemApp γt q (placeOffset p ⟨idx * elemSz.raw⟩) w af ⊢@{IProp GF}
          ∃ mv, live_place_pts T pc.env (placeOffset p ⟨idx * elemSz.raw⟩) (.own q) mv mElem ∗
            (live_place_pts T pc.env (placeOffset p ⟨idx * elemSz.raw⟩) (.own q) mv mElem -∗
              evalShrPlace κ (evalTyAppPreds κ) elemApp γt q (placeOffset p ⟨idx * elemSz.raw⟩) w af) ∗
            concretizesApp κ elemApp w mv af ∗
            evalOwnNoAddr κ (evalTyAppPreds κ) elemApp γt w af := by
      simpa only [Nat.add_zero] using hrec 0 w (by simp)
    have hws := evalShrPlaceArrayElems_shrCopy κ elemApp mElem q p elemSz γt af (idx + 1) ws
      (fun j u hu => by
        have h := hrec (j + 1) u (List.mem_cons_of_mem _ hu)
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h)
    unfold evalShrPlaceArrayElems
    iintro ⟨Hw, Hws⟩
    icases hw $$ Hw with ⟨%mv0, Hpts0, Hw0, Hc0, Hna0⟩
    icases hws $$ Hws with ⟨%mvs, %hlen, Hptss, Hws_w, Hcs, Hnas⟩
    iexists (mv0 :: mvs)
    isplitr; · ipureintro; simp [hlen]
    isplitl [Hpts0 Hptss]
    · rw [BigSepL.bigSepL_cons.to_eq]
      isplitl [Hpts0]; · iexact Hpts0
      · have heq : ([∗list] j ↦ mv ∈ mvs,
            live_place_pts (GF := GF) T pc.env (placeOffset p ⟨(idx + (j + 1)) * elemSz.raw⟩) (.own q) mv mElem) =
            ([∗list] j ↦ mv ∈ mvs,
            live_place_pts (GF := GF) T pc.env (placeOffset p ⟨(idx + 1 + j) * elemSz.raw⟩) (.own q) mv mElem) := by
          apply BigSepL.bigSepL_eq; intro k x _; simp only [Nat.add_assoc, Nat.add_comm k 1]
        rw [heq]; iexact Hptss
    isplitl [Hw0 Hws_w]
    · iintro Hpts_all
      icases BigSepL.bigSepL_cons.mp $$ Hpts_all with ⟨Hp0, Hps⟩
      isplitl [Hp0 Hw0]
      · iapply Hw0 $$ Hp0
      · iapply Hws_w
        have heq : ([∗list] j ↦ mv ∈ mvs,
            live_place_pts (GF := GF) T pc.env (placeOffset p ⟨(idx + 1 + j) * elemSz.raw⟩) (.own q) mv mElem) =
            ([∗list] j ↦ mv ∈ mvs,
            live_place_pts (GF := GF) T pc.env (placeOffset p ⟨(idx + (j + 1)) * elemSz.raw⟩) (.own q) mv mElem) := by
          apply BigSepL.bigSepL_eq; intro k x _; simp only [Nat.add_assoc, Nat.add_comm 1 k]
        rw [heq]; iexact Hps
    isplitl [Hc0 Hcs]
    · have hc_eq : concretizesList κ af (List.replicate (w :: ws).length elemApp) (w :: ws) (mv0 :: mvs) =
          iprop(concretizesApp κ elemApp w mv0 af ∗
            concretizesList κ af (List.replicate ws.length elemApp) ws mvs) := by
        conv => lhs; simp only [List.length_cons, List.replicate_succ]; unfold concretizesList
      rw [hc_eq]; iframe Hc0 Hcs
    · have hna_eq : evalOwnNoAddrList κ (evalTyAppPreds κ) (List.replicate (w :: ws).length elemApp) γt (w :: ws) af =
          iprop(evalOwnNoAddr κ (evalTyAppPreds κ) elemApp γt w af ∗
            evalOwnNoAddrList κ (evalTyAppPreds κ) (List.replicate ws.length elemApp) γt ws af) := by
        conv => lhs; simp only [List.length_cons, List.replicate_succ]; unfold evalOwnNoAddrList
      rw [hna_eq]; iframe Hna0 Hnas

private theorem evalShrPlaceFieldList_shrCopy
    (κ : InstCtx T GF pc sem)
    (q : Qp) (p : MrPlace) (γt : LLBCThreadId) (af : Nat) :
    ∀ (ts : List TyApp) (fs : List (Offset × Ty)) (vs : List LLBCVal),
      ts.length = vs.length → fs.length = vs.length →
      (∀ (i : Nat) (ht : i < ts.length) (hf : i < fs.length) (hv : i < vs.length),
        evalShrPlace κ (evalTyAppPreds κ) (ts[i]'ht) γt q
          (placeOffset p (fs[i]'hf).1) (vs[i]'hv) af ⊢@{IProp GF}
          ∃ mv, live_place_pts T pc.env (placeOffset p (fs[i]'hf).1) (.own q) mv (fs[i]'hf).2 ∗
            (live_place_pts T pc.env (placeOffset p (fs[i]'hf).1) (.own q) mv (fs[i]'hf).2 -∗
              evalShrPlace κ (evalTyAppPreds κ) (ts[i]'ht) γt q
                (placeOffset p (fs[i]'hf).1) (vs[i]'hv) af) ∗
            concretizesApp κ (ts[i]'ht) (vs[i]'hv) mv af ∗
            evalOwnNoAddr κ (evalTyAppPreds κ) (ts[i]'ht) γt (vs[i]'hv) af) →
      evalShrPlaceFieldList κ (evalTyAppPreds κ) ts q p fs γt vs af ⊢@{IProp GF}
        ∃ mvs : List MrValue,
          ⌜mvs.length = vs.length⌝ ∗
          ([∗list] f;mv ∈ fs;mvs,
            live_place_pts T pc.env (placeOffset p f.1) (.own q) mv f.2) ∗
          (([∗list] f;mv ∈ fs;mvs,
            live_place_pts T pc.env (placeOffset p f.1) (.own q) mv f.2) -∗
            evalShrPlaceFieldList κ (evalTyAppPreds κ) ts q p fs γt vs af) ∗
          concretizesList κ af ts vs mvs ∗
          evalOwnNoAddrList κ (evalTyAppPreds κ) ts γt vs af
  | [], [], [], _, _, _ => by
    unfold evalShrPlaceFieldList concretizesList evalOwnNoAddrList
    iintro _; iexists []
    isplitr; · ipureintro; rfl
    isplitr; · rw [BigSepL2.bigSepL2_nil.to_eq]; itrivial
    isplitr; · iintro _; itrivial
    isplitr <;> itrivial
  | t :: ts, f :: fs, w :: ws, h1, h2, hrec => by
    have hw :
        evalShrPlace κ (evalTyAppPreds κ) t γt q (placeOffset p f.1) w af ⊢@{IProp GF}
          ∃ mv, live_place_pts T pc.env (placeOffset p f.1) (.own q) mv f.2 ∗
            (live_place_pts T pc.env (placeOffset p f.1) (.own q) mv f.2 -∗
              evalShrPlace κ (evalTyAppPreds κ) t γt q (placeOffset p f.1) w af) ∗
            concretizesApp κ t w mv af ∗
            evalOwnNoAddr κ (evalTyAppPreds κ) t γt w af := by
      have hw0 := hrec 0 (by simp) (by simp) (by simp)
      simp only [List.getElem_cons_zero] at hw0; exact hw0
    have hws := evalShrPlaceFieldList_shrCopy κ q p γt af ts fs ws (by simpa using h1) (by simpa using h2)
      (fun i ht hf hv => hrec (i + 1) (Nat.succ_lt_succ ht) (Nat.succ_lt_succ hf) (Nat.succ_lt_succ hv))
    unfold evalShrPlaceFieldList
    iintro ⟨Hw, Hws⟩
    icases hw $$ Hw with ⟨%mv0, Hpts0, Hw0, Hc0, Hna0⟩
    icases hws $$ Hws with ⟨%mvs, %hlen, Hptss, Hws_w, Hcs, Hnas⟩
    iexists (mv0 :: mvs)
    isplitr; · ipureintro; simp [hlen]
    isplitl [Hpts0 Hptss]
    · rw [BigSepL2.bigSepL2_cons.to_eq]; iframe Hpts0 Hptss
    isplitl [Hw0 Hws_w]
    · iintro Hpts_all
      icases BigSepL2.bigSepL2_cons.mp $$ Hpts_all with ⟨Hp0, Hps⟩
      isplitl [Hp0 Hw0]; · iapply Hw0 $$ Hp0
      · iapply Hws_w $$ Hps
    isplitl [Hc0 Hcs]
    · have hc_eq : concretizesList κ af (t :: ts) (w :: ws) (mv0 :: mvs) =
          iprop(concretizesApp κ t w mv0 af ∗ concretizesList κ af ts ws mvs) := by
        conv => lhs; unfold concretizesList
      rw [hc_eq]; iframe Hc0 Hcs
    · have hna_eq : evalOwnNoAddrList κ (evalTyAppPreds κ) (t :: ts) γt (w :: ws) af =
          iprop(evalOwnNoAddr κ (evalTyAppPreds κ) t γt w af ∗ evalOwnNoAddrList κ (evalTyAppPreds κ) ts γt ws af) := by
        conv => lhs; unfold evalOwnNoAddrList
      rw [hna_eq]; iframe Hna0 Hnas
  | [], [], _ :: _, h1, _, _ => by simp at h1
  | [], _ :: _, _ :: _, h1, _, _ => by simp at h1
  | _ :: _, [], [], h1, _, _ => by simp at h1
  | _ :: _, _ :: _, [], h1, _, _ => by simp at h1
  | [], _ :: _, [], _, h2, _ => by simp at h2
  | _ :: _, [], _ :: _, _, h2, _ => by simp at h2

private theorem evalShrPlace_shrCopy_array
    (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {elem : PolyTyId} {count : PolyConst}
    (htr : (∀ t ∈ tyApps, TyApp.TraitRefsWf T pc.env.prog t) ∧
      ∀ tr ∈ trArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog tr)
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Array elem count))
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false 64 nst true = .ok rty)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v_sh : LLBCVal) (af : Nat)
    (hElemStep : ∀ (rElem : ResolvedTy) (elemSz : Size) (vs : List LLBCVal) (j : Nat) (w : LLBCVal),
      v_sh = .array vs → w ∈ vs →
      TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst elem tyApps cArgs trArgs) →
      TyApp.resolve? T pc κ (TyApp.polyWith nst elem tyApps cArgs trArgs) false 64 = .ok rElem →
      evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst elem tyApps cArgs trArgs) γt q
        (placeOffset p ⟨(0 + j) * elemSz.raw⟩) w af ⊢@{IProp GF}
        ∃ mv, ⌜w.isNonLoanNonBot⌝ ∗
          live_place_pts T pc.env (placeOffset p ⟨(0 + j) * elemSz.raw⟩) (.own q) mv rElem.ty ∗
          (live_place_pts T pc.env (placeOffset p ⟨(0 + j) * elemSz.raw⟩) (.own q) mv rElem.ty -∗
            evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst elem tyApps cArgs trArgs) γt q
              (placeOffset p ⟨(0 + j) * elemSz.raw⟩) w af) ∗
          concretizesApp κ (TyApp.polyWith nst elem tyApps cArgs trArgs) w mv af ∗
          evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst elem tyApps cArgs trArgs) γt w af) :
    evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af ⊢@{IProp GF}
      ∃ mv, ⌜v_sh.isNonLoanNonBot⌝ ∗
        live_place_pts T pc.env p (.own q) mv rty.ty ∗
        (live_place_pts T pc.env p (.own q) mv rty.ty -∗
          evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af) ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv af ∗
        evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v_sh af := by
  have htr_self : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst id tyApps cArgs trArgs) := by
    rw [TyApp.traitRefsWf_polyWith]; exact htr
  have hpoly' := hpoly
  unfold MiniRust.Poly.resolvePoly? at hpoly'
  obtain ⟨pty', hgp', hrest⟩ := except_bind_ok_ev hpoly'
  rw [hgp] at hgp'; cases hgp'; clear hpoly'
  dsimp only at hrest
  obtain ⟨mCount, _, hrest1⟩ := except_bind_ok_ev hrest
  by_cases hneg : mCount < 0
  · simp [hneg, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hrest1
  · simp only [hneg, ↓reduceIte] at hrest1
    obtain ⟨rElem, helem63, hrest2⟩ := except_bind_ok_ev hrest1
    cases hlay_arr : (rElem.ty.Array mCount).layout? T with
    | none => rw [hlay_arr] at hrest2; simp [throw, throwThe, MonadExceptOf.throw] at hrest2
    | some lay_arr =>
      rw [hlay_arr] at hrest2
      cases lay_arr with
      | Sized arrSz _ =>
        replace hrest2 := except_ite_throw_ok_ev hrest2
        cases hlay_el : rElem.pointee.layout with
        | Sized _ _ =>
          rw [hlay_el] at hrest2
          cases huc_el : rElem.pointee.unsafe_cells with
          | Sized _ =>
            rw [huc_el] at hrest2
            simp only [Pure.pure, Except.pure, Except.ok.injEq] at hrest2
            have hr_ty : rty.ty = rElem.ty.Array mCount := by
              have h := congrArg ResolvedTy.ty hrest2; exact h.symm
            have htr_elem : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst elem tyApps cArgs trArgs) := by
              rw [TyApp.traitRefsWf_polyWith]; exact htr
            have hwf_arr : Ty.Wf T pc.env.prog (rElem.ty.Array mCount) := by
              rw [← hr_ty]; exact (TyApp.resolve?_wf pc κ htr_self hres).1
            rw [evalShrPlace_polyWith (aliasFuel := af)]; unfold evalShrPlacePoly
            rw [hres, hrl, htrs, hgp]; dsimp only; rw [hr_ty]
            cases hv_arr : v_sh with
            | array vs =>
              dsimp only
              cases hpl : rElem.ty.layout? T with
              | none => dsimp only; iintro %hf; cases hf
              | some lay =>
                cases lay with
                | Sized elemSz elemAl =>
                  dsimp only
                  by_cases hlen : (vs.length == mCount.toNat) = true
                  · simp only [hlen, ↓reduceIte]
                    have hlen_nat : vs.length = mCount.toNat := beq_iff_eq.mp hlen
                    have hrec_e := evalShrPlaceArrayElems_shrCopy κ (TyApp.polyWith nst elem tyApps cArgs trArgs)
                      rElem.ty q p elemSz γt af 0 vs
                      (fun j w hw => by
                        have hm_pos : 0 < mCount.toNat := by
                          rw [← hlen_nat]; exact List.length_pos_of_mem hw
                        have hm_nz : (mCount == 0) = false := by
                          rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp at hm_pos
                        have helem_res : TyApp.resolve? T pc κ
                            (TyApp.polyWith nst elem tyApps cArgs trArgs) false 64 = .ok rElem := by
                          have helem' := helem63
                          simp only [hm_nz, Bool.or_false] at helem'
                          rw [TyApp.resolve?_polyWith pc κ nst elem tyApps cArgs trArgs false 64, hrl]
                          dsimp only [bind, Except.bind]; rw [htrs]; exact hFuel.up63 helem'
                        have hstep := hElemStep rElem elemSz vs j w hv_arr hw htr_elem helem_res
                        iintro H; icases hstep $$ H with ⟨%mv, _, Hp, Hw, Hc, Hna⟩
                        iexists mv; iframe Hp Hw Hc Hna)
                    iintro ⟨%id, %off, #Hm, Helems⟩
                    icases hrec_e $$ Helems with ⟨%mvs, %hmvs, Hpts_e, Hw_e, Hcs, Hnas⟩
                    have hmvs_cnt : mvs.length = mCount.toNat := hmvs.trans hlen_nat
                    have hsplit := live_place_pts_array_split (GF := GF) pc.env p (.own q) mvs rElem.ty mCount elemSz elemAl hwf_arr hpl
                    ihave Hpts := hsplit.mpr $$ [Hm Hpts_e]
                    · iexists id, off; isplitr; · iexact Hm
                      isplitr; · ipureintro; exact hmvs_cnt
                      · have heq : ([∗list] i ↦ mv ∈ mvs,
                            live_place_pts (GF := GF) T pc.env (placeOffset p ⟨i * elemSz.raw⟩) (.own q) mv rElem.ty) =
                            ([∗list] j ↦ mv ∈ mvs,
                            live_place_pts (GF := GF) T pc.env (placeOffset p ⟨(0 + j) * elemSz.raw⟩) (.own q) mv rElem.ty) := by
                          apply BigSepL.bigSepL_eq; intro k x _; simp
                        rw [heq]; iexact Hpts_e
                    iexists (.Tuple mvs); isplitr; · ipureintro; trivial
                    isplitl [Hpts]; · iexact Hpts
                    isplitl [Hw_e]
                    · iintro Hpts'
                      icases hsplit.mp $$ Hpts' with ⟨%id', %off', #Hm', _, Hpts_e'⟩
                      iexists id', off'; isplitr; · iexact Hm'
                      · iapply Hw_e
                        have heq : ([∗list] j ↦ mv ∈ mvs,
                            live_place_pts (GF := GF) T pc.env (placeOffset p ⟨(0 + j) * elemSz.raw⟩) (.own q) mv rElem.ty) =
                            ([∗list] i ↦ mv ∈ mvs,
                            live_place_pts (GF := GF) T pc.env (placeOffset p ⟨i * elemSz.raw⟩) (.own q) mv rElem.ty) := by
                          apply BigSepL.bigSepL_eq; intro k x _; simp
                        rw [heq]; iexact Hpts_e'
                    isplitl [Hcs]
                    · rw [concretizesApp_polyWith (aliasFuel := af)]; unfold concretizesPolyApp
                      rw [hres, hrl, htrs, hgp]; dsimp only; rw [hr_ty]; dsimp only
                      isplitr; · ipureintro; exact ⟨hlen_nat, hmvs⟩
                      · iexact Hcs
                    · rw [evalOwnNoAddr_polyWith (aliasFuel := af)]; unfold evalOwnNoAddrPoly
                      rw [hres, hrl, htrs, hgp]; dsimp only; rw [hr_ty]; dsimp only
                      isplitr; · ipureintro; exact hlen_nat
                      · iexact Hnas
                  · have hlenf : (vs.length == mCount.toNat) = false := by cases h : (vs.length == mCount.toNat) <;> simp_all
                    simp only [hlenf, Bool.false_eq_true, ↓reduceIte]
                    iintro %hf; cases hf
                | _ => dsimp only; iintro %hf; cases hf
            | _ => dsimp only; iintro %hf; cases hf
          | _ => rw [huc_el] at hrest2; simp [throw, throwThe, MonadExceptOf.throw] at hrest2
        | _ => rw [hlay_el] at hrest2; simp [throw, throwThe, MonadExceptOf.throw] at hrest2
      | _ => simp [throw, throwThe, MonadExceptOf.throw] at hrest2

private theorem evalShrPlace_shrCopy_struct
    (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (htr : (∀ t ∈ tyApps, TyApp.TraitRefsWf T pc.env.prog t) ∧
      ∀ tr ∈ trArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog tr)
    (hnc : (∀ t ∈ tyApps, TyAppNoCycleStubs t) ∧
      ∀ tr ∈ trArgs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg tr)
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false 64 nst true = .ok rty)
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hkind : adt.kind = .Struct fields)
    (hsem : sem.adtEnv declId = none) (hbox_f : adt.isBox = false)
    (huc_f : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v_sh : LLBCVal) (af : Nat)
    (hFieldStep : ∀ (vs : List LLBCVal) (sizedFields : List (Offset × Ty))
        (i : Nat) (hi_f : i < fields.length) (hf : i < sizedFields.length) (hv : i < vs.length)
        (rFi : ResolvedTy),
      v_sh = .tuple vs →
      let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
      let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
      let fi := TyApp.poly (fields[i]'hi_f) subApps mConsts' subTrArgs
      TyApp.TraitRefsWf T pc.env.prog fi →
      TyAppNoCycleStubs fi →
      TyApp.resolve? T pc κ fi false 64 = .ok rFi →
      fields[i]'hi_f ∈ fields →
      evalShrPlace κ (evalTyAppPreds κ) fi γt q (placeOffset p (sizedFields[i]'hf).1) (vs[i]'hv) af ⊢@{IProp GF}
        ∃ mv, ⌜(vs[i]'hv).isNonLoanNonBot⌝ ∗
          live_place_pts T pc.env (placeOffset p (sizedFields[i]'hf).1) (.own q) mv rFi.ty ∗
          (live_place_pts T pc.env (placeOffset p (sizedFields[i]'hf).1) (.own q) mv rFi.ty -∗
            evalShrPlace κ (evalTyAppPreds κ) fi γt q (placeOffset p (sizedFields[i]'hf).1) (vs[i]'hv) af) ∗
          concretizesApp κ fi (vs[i]'hv) mv af ∗
          evalOwnNoAddr κ (evalTyAppPreds κ) fi γt (vs[i]'hv) af) :
    evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af ⊢@{IProp GF}
      ∃ mv, ⌜v_sh.isNonLoanNonBot⌝ ∗
        live_place_pts T pc.env p (.own q) mv rty.ty ∗
        (live_place_pts T pc.env p (.own q) mv rty.ty -∗
          evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af) ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv af ∗
        evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v_sh af := by
  have htr_self : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst id tyApps cArgs trArgs) := by
    rw [TyApp.traitRefsWf_polyWith]; exact htr
  have hrTys_wf := TyApp.resolveList?_wf pc κ htr.1 hrl
  have hrTrs_wf := TyApp.resolveTraitArgs?_wf pc κ htr.2 htrs
  have hrTys_nc := TyApp.resolveList?_isCycleStub_false κ hnc.1 hrl
  have hrTrs_nc := TyApp.resolveTraitArgs?_noCycleStubs κ hnc.2 htrs
  let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
  let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
  have htr_sub : ∀ s ∈ subApps, TyApp.TraitRefsWf T pc.env.prog s :=
    mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htr.1 htr.2 nst
  have hnc_sub : ∀ s ∈ subApps, TyAppNoCycleStubs s :=
    mkAdtSubApps_noCycleStubs pc.bundle adt tArgs hnc.1 hnc.2 nst
  have htr_rt : ∀ tr ∈ rTraits', ResolvedTraitRefWf T pc.env.prog tr :=
    resolveConstsAndTraitsLocal_traitsWf
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } ⟨hrTys_wf, hrTrs_wf⟩
      cArgs' trArgs' mConsts' rTraits' hct
  have hnc_rt : ∀ tr ∈ rTraits', LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) tr :=
    resolveConstsAndTraitsLocal_traitsNoCycleStubs ⟨hrTys_nc, hrTrs_nc⟩ hct
  have htr_subTrs : ∀ ta ∈ subTrArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog ta :=
    buildTraitArgs_traitRefsWf htr.1 htr.2 htr_rt
  have hnc_subTrs : ∀ ta ∈ subTrArgs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg ta :=
    buildTraitArgs_noCycleStubs hnc.1 hnc.2 hnc_rt
  have hsubTrs : TyApp.resolveTraitArgs? T pc κ subTrArgs = .ok rTraits' :=
    resolveTraitArgs?_buildTraitArgs κ htrs hct
  rw [evalShrPlace_polyWith (aliasFuel := af)]; unfold evalShrPlacePoly
  rw [hres, hrl, htrs, hgp]; dsimp only; rw [hadt, hct]; dsimp only; rw [hkind, hsem]
  simp only [hbox_f, huc_f, Bool.false_eq_true, ↓reduceIte]
  let fieldApps := fields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
  cases hr : rty.ty with
  | Tuple sizedFields head unsized =>
    cases unsized with
    | some _ => dsimp only; iintro %hf; cases hf
    | none =>
      cases hv_tup : v_sh with
      | tuple vs =>
        dsimp only
        by_cases hlen : (vs.length == sizedFields.length && vs.length == fieldApps.length) = true
        · simp only [fieldApps, subApps, subTrArgs] at hlen
          simp only [hlen, ↓reduceIte]
          by_cases halign : tupleFieldsAligned T p sizedFields = true
          · simp only [halign, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq, List.length_map] at hlen
            obtain ⟨rTys63, entryTys, mConsts63, rTraits63, entryTraits, rFields, sizedFields', head', unsized',
                hforT, hct63, hmap_rF, hcongr, hty_eq, hsf_info⟩ :=
              resolvePoly?_struct_fields_ev ⟨hrTys_nc, hrTrs_nc⟩ nst hgp hadt hbox_f hkind hpoly
            rw [hct] at hct63; cases hct63
            rw [hr, Ty.Tuple.injEq] at hty_eq
            rcases hty_eq with ⟨hsf_eq, hhd_eq, huf_eq⟩
            subst hsf_eq; subst hhd_eq; subst huf_eq
            obtain ⟨hlen_sf_rf, hfield_tys⟩ := hsf_info rfl
            obtain ⟨rSub, hsubEq, hsubList⟩ :=
              forIn_zipIdx_to_resolveList_ev hFuel κ hrl htrs adt nst tArgs 0 [] rTys63 hforT
            simp only [List.nil_append] at hsubEq; subst hsubEq
            change TyApp.resolveList? T pc κ subApps true 64 = .ok rTys63 at hsubList
            cases hmap_adt : fields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle
                { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) with
            | ok rFields' =>
              have ⟨hlen_rf, hrel_rf⟩ :=
                mapM_rel_of_pointwise_ev (R := fun a b => a.ty = b.ty ∧ a.pointee = b.pointee)
                  hmap_adt hmap_rF
                  (fun fid hfid a b ha hb =>
                    let h := hcongr fid hfid b a hb ha; ⟨h.1.symm, h.2.symm⟩)
              have hm_res := mapM_resolvePoly_getElem_ev
                { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' } fields rFields' hmap_adt
              have hrec_f := evalShrPlaceFieldList_shrCopy κ q p γt af fieldApps sizedFields vs
                (by simpa [fieldApps] using hlen.2.symm) hlen.1.symm
                (fun i ht hf hv => by
                  have hi_f : i < fields.length := by simpa [fieldApps] using ht
                  have hi_r : i < rFields'.length := by omega
                  have hi_r0 : i < rFields.length := by omega
                  have hfa_i : fieldApps[i]'ht = .poly (fields[i]'hi_f) subApps mConsts' subTrArgs := by
                    simp [fieldApps]
                  have hfid_mem : fields[i]'hi_f ∈ fields := List.getElem_mem hi_f
                  have hres_fi : TyApp.resolve? T pc κ (fieldApps[i]'ht) false 64 = .ok (rFields'[i]'hi_r) := by
                    rw [hfa_i]; unfold TyApp.resolve?; rw [hsubList]; dsimp only [bind, Except.bind]
                    rw [hsubTrs]; exact hm_res.2 i hi_f hi_r
                  have htr_fi : TyApp.TraitRefsWf T pc.env.prog (fieldApps[i]'ht) := by
                    rw [hfa_i, TyApp.traitRefsWf_poly]; exact ⟨htr_sub, htr_subTrs⟩
                  have hnc_fi : TyAppNoCycleStubs (fieldApps[i]'ht) := by
                    rw [hfa_i, tyAppNoCycleStubs_poly]; exact ⟨hnc_sub, hnc_subTrs⟩
                  have hres_fi' : TyApp.resolve? T pc κ (.poly (fields[i]'hi_f) subApps mConsts' subTrArgs) false 64 =
                      .ok (rFields'[i]'hi_r) := by rw [← hfa_i]; exact hres_fi
                  have htr_fi' : TyApp.TraitRefsWf T pc.env.prog (.poly (fields[i]'hi_f) subApps mConsts' subTrArgs) := by
                    rw [← hfa_i]; exact htr_fi
                  have hnc_fi' : TyAppNoCycleStubs (.poly (fields[i]'hi_f) subApps mConsts' subTrArgs) := by
                    rw [← hfa_i]; exact hnc_fi
                  have hstep := hFieldStep vs sizedFields i hi_f hf hv (rFields'[i]'hi_r)
                    hv_tup htr_fi' hnc_fi' hres_fi' hfid_mem
                  have hfi_ty : (sizedFields[i]'hf).2 = (rFields'[i]'hi_r).ty :=
                    (hfield_tys i hi_r0 hf).trans (hrel_rf i hi_r hi_r0).1.symm
                  rw [hfa_i, hfi_ty]
                  iintro H; icases hstep $$ H with ⟨%mv, _, Hp, Hw, Hc, Hna⟩
                  iexists mv; iframe Hp Hw Hc Hna)
              have hwf_tup : Ty.Wf T pc.env.prog (.Tuple sizedFields head none) := by
                rw [← hr]; exact (TyApp.resolve?_wf pc κ htr_self hres).1
              have halign_all := tupleFieldsAligned_implies p sizedFields halign
              have hsplit := live_place_pts_tuple_split (GF := GF) pc.env p (.own q)
              iintro ⟨%id, %off, #Hm, Hfs, Hgaps⟩
              icases hrec_f $$ Hfs with ⟨%mvs, %hmvs, Hpts_f, Hw_f, Hcs, Hnas⟩
              have hmvs_sf : mvs.length = sizedFields.length := hmvs.trans hlen.1
              have hsp := hsplit mvs sizedFields head hwf_tup halign_all
              ihave Hpts := hsp.mpr $$ [Hm Hpts_f Hgaps]
              · iexists id, off; isplitr; · iexact Hm
                isplitr; · ipureintro; exact hmvs_sf
                · iframe Hpts_f Hgaps
              icases live_place_pts_extract_valid pc.env p (.own q) (.Tuple mvs) (.Tuple sizedFields head none) $$
                  Hpts with ⟨Hpts, #Hval⟩
              iexists (.Tuple mvs); isplitr; · ipureintro; trivial
              isplitl [Hpts]; · iexact Hpts
              isplitl [Hw_f]
              · iintro Hpts'
                icases hsp.mp $$ Hpts' with ⟨%id', %off', #Hm', _, Hpts_f', Hgaps'⟩
                iexists id', off'; isplitr; · iexact Hm'
                isplitl [Hpts_f' Hw_f]; · iapply Hw_f $$ Hpts_f'
                · iexact Hgaps'
              have hct' : resolveConstsAndTraits T pc.bundle
                  { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
                  .ok (mConsts', rTraits') := hct
              isplitl [Hcs]
              · rw [concretizesApp_polyWith (aliasFuel := af)]; unfold concretizesPolyApp
                rw [hres, hrl, htrs, hgp]; dsimp only
                rw [hadt, hct']; dsimp only; rw [hkind, hsem]
                simp only [hbox_f, huc_f, Bool.false_eq_true, ↓reduceIte, hr]
                isplitr; · ipureintro; exact ⟨hlen.2, hmvs.trans hlen.2⟩
                isplitl [Hcs]; · iexact Hcs
                · iexact Hval
              · rw [evalOwnNoAddr_polyWith (aliasFuel := af)]; unfold evalOwnNoAddrPoly
                rw [hres, hrl, htrs, hgp]; dsimp only
                rw [hadt, hct]; dsimp only; rw [hkind, hsem]
                simp only [hbox_f, huc_f, Bool.false_eq_true, ↓reduceIte, hr]
                isplitr; · ipureintro; exact hlen.2
                · iexact Hnas
            | error err =>
              obtain ⟨i, hi_f, err', herr_i⟩ := exists_getElem_error_of_mapM_error_ev hmap_adt
              have hi_fa : i < fieldApps.length := by simpa [fieldApps] using hi_f
              have hfa_i : fieldApps[i]'hi_fa = .poly (fields[i]'hi_f) subApps mConsts' subTrArgs := by
                simp [fieldApps]
              have hres_err : TyApp.resolve? T pc κ
                  (.poly (fields[i]'hi_f) subApps mConsts' subTrArgs) false 64 = .error err' := by
                unfold TyApp.resolve?; rw [hsubList]; dsimp only [bind, Except.bind]
                rw [hsubTrs]; exact herr_i
              have hfl_err := evalShrPlaceFieldList_poly_error_ev κ (evalTyAppPreds κ) af
                fieldApps q p sizedFields γt vs i hi_fa
                (by simpa [fieldApps] using hlen.2)
                (by simpa [fieldApps] using hlen.1.symm.trans hlen.2)
                hfa_i hres_err
              iintro ⟨%id, %off, _, Hfs, _⟩
              ihave %hf := hfl_err $$ Hfs
              cases hf
          · have halignf : tupleFieldsAligned T p sizedFields = false := by
              cases h : tupleFieldsAligned T p sizedFields <;> simp_all
            simp only [halignf, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
        · have hlenf : (vs.length == sizedFields.length && vs.length == fieldApps.length) = false := by
            cases h : (vs.length == sizedFields.length && vs.length == fieldApps.length) <;> simp_all
          simp only [fieldApps, subApps, subTrArgs] at hlenf
          simp only [hlenf, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
      | _ => dsimp only; iintro %hf; cases hf
  | _ => dsimp only; iintro %hf; cases hf

private theorem evalShrPlace_shrCopy_enum
    (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (htr : (∀ t ∈ tyApps, TyApp.TraitRefsWf T pc.env.prog t) ∧
      ∀ tr ∈ trArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog tr)
    (hnc : (∀ t ∈ tyApps, TyAppNoCycleStubs t) ∧
      ∀ tr ∈ trArgs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg tr)
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false 64 nst true = .ok rty)
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hkind : adt.kind = .Enum variants)
    (hsem : sem.adtEnv declId = none) (hbox_f : adt.isBox = false)
    (huc_f : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v_sh : LLBCVal) (af : Nat)
    (hEnumStep : ∀ (d : Int) (vs : List LLBCVal) (vname : String) (vd' : Int) (vFields : List PolyTyId)
        (vSized : List (Offset × Ty))
        (i : Nat) (hi_f : i < vFields.length) (hf : i < vSized.length) (hv : i < vs.length)
        (rFi : ResolvedTy),
      v_sh = .variant d vs →
      variants.find? (fun (_, vd, _) => vd == d) = some (vname, vd', vFields) →
      let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
      let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
      let fi := TyApp.poly (vFields[i]'hi_f) subApps mConsts' subTrArgs
      TyApp.TraitRefsWf T pc.env.prog fi →
      TyAppNoCycleStubs fi →
      TyApp.resolve? T pc κ fi false 64 = .ok rFi →
      vFields[i]'hi_f ∈ vFields →
      evalShrPlace κ (evalTyAppPreds κ) fi γt q (placeOffset p (vSized[i]'hf).1) (vs[i]'hv) af ⊢@{IProp GF}
        ∃ mv, ⌜(vs[i]'hv).isNonLoanNonBot⌝ ∗
          live_place_pts T pc.env (placeOffset p (vSized[i]'hf).1) (.own q) mv rFi.ty ∗
          (live_place_pts T pc.env (placeOffset p (vSized[i]'hf).1) (.own q) mv rFi.ty -∗
            evalShrPlace κ (evalTyAppPreds κ) fi γt q (placeOffset p (vSized[i]'hf).1) (vs[i]'hv) af) ∗
          concretizesApp κ fi (vs[i]'hv) mv af ∗
          evalOwnNoAddr κ (evalTyAppPreds κ) fi γt (vs[i]'hv) af) :
    evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af ⊢@{IProp GF}
      ∃ mv, ⌜v_sh.isNonLoanNonBot⌝ ∗
        live_place_pts T pc.env p (.own q) mv rty.ty ∗
        (live_place_pts T pc.env p (.own q) mv rty.ty -∗
          evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af) ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv af ∗
        evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v_sh af := by
  have htr_self : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst id tyApps cArgs trArgs) := by
    rw [TyApp.traitRefsWf_polyWith]; exact htr
  have hrTys_wf := TyApp.resolveList?_wf pc κ htr.1 hrl
  have hrTrs_wf := TyApp.resolveTraitArgs?_wf pc κ htr.2 htrs
  have hrTys_nc := TyApp.resolveList?_isCycleStub_false κ hnc.1 hrl
  have hrTrs_nc := TyApp.resolveTraitArgs?_noCycleStubs κ hnc.2 htrs
  let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
  let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
  have htr_sub : ∀ s ∈ subApps, TyApp.TraitRefsWf T pc.env.prog s :=
    mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htr.1 htr.2 nst
  have hnc_sub : ∀ s ∈ subApps, TyAppNoCycleStubs s :=
    mkAdtSubApps_noCycleStubs pc.bundle adt tArgs hnc.1 hnc.2 nst
  have htr_rt : ∀ tr ∈ rTraits', ResolvedTraitRefWf T pc.env.prog tr :=
    resolveConstsAndTraitsLocal_traitsWf
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } ⟨hrTys_wf, hrTrs_wf⟩
      cArgs' trArgs' mConsts' rTraits' hct
  have hnc_rt : ∀ tr ∈ rTraits', LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) tr :=
    resolveConstsAndTraitsLocal_traitsNoCycleStubs ⟨hrTys_nc, hrTrs_nc⟩ hct
  have htr_subTrs : ∀ ta ∈ subTrArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog ta :=
    buildTraitArgs_traitRefsWf htr.1 htr.2 htr_rt
  have hnc_subTrs : ∀ ta ∈ subTrArgs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg ta :=
    buildTraitArgs_noCycleStubs hnc.1 hnc.2 hnc_rt
  have hsubTrs : TyApp.resolveTraitArgs? T pc κ subTrArgs = .ok rTraits' :=
    resolveTraitArgs?_buildTraitArgs κ htrs hct
  rw [evalShrPlace_polyWith (aliasFuel := af)]; unfold evalShrPlacePoly
  rw [hres, hrl, htrs, hgp]; dsimp only; rw [hadt, hct]; dsimp only; rw [hkind, hsem]
  simp only [hbox_f, huc_f, Bool.false_eq_true, ↓reduceIte]
  cases hr : rty.ty with
  | Enum vmap dt disc size align =>
    cases hv_en : v_sh with
    | variant d vs =>
      dsimp only
      cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
      | none => dsimp only; iintro %hf; cases hf
      | some vd =>
        rcases vd with ⟨vname, vd', vFields⟩
        cases hvm : vmap.get d with
        | none => dsimp only; iintro %hf; cases hf
        | some var =>
          dsimp only
          let vFieldApps := vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
          cases hvty : var.ty with
          | Tuple vSized vHead unsized =>
            cases unsized with
            | some _ => dsimp only; iintro %hf; cases hf
            | none =>
              dsimp only
              by_cases hlen : (vs.length == vSized.length && vs.length == vFieldApps.length) = true
              · simp only [vFieldApps, subApps, subTrArgs] at hlen
                simp only [hlen, ↓reduceIte]
                by_cases hok : (intervalsDisjoint (tupleFieldIntervals T vSized)
                    (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized) = true
                · simp only [hok, ↓reduceIte]
                  simp only [Bool.and_eq_true, beq_iff_eq, List.length_map] at hlen hok
                  obtain ⟨rTys63, entryTys, mConsts63, rTraits63, entryTraits, rVariants, vmap', dt', disc', size', align',
                      hforT, hct63, hmap_rV, hcongr, hty_eq, hen_info⟩ :=
                    resolvePoly?_enum_fields_ev ⟨hrTys_nc, hrTrs_nc⟩ nst hgp hadt hbox_f hkind hpoly
                  rw [hct] at hct63; cases hct63
                  rw [hr, Ty.Enum.injEq] at hty_eq
                  rcases hty_eq with ⟨hvmap_eq, hdt_eq, hdisc_eq, hsz_eq, hal_eq⟩
                  subst hvmap_eq; subst hdt_eq; subst hdisc_eq; subst hsz_eq; subst hal_eq
                  obtain ⟨rFs, hrFs_mem, hmap_vF⟩ :=
                    enum_variants_find_mapM_ev { tyArgs := entryTys, constArgs := mConsts', traitArgs := entryTraits }
                      d vname vd' vFields variants rVariants hvf hmap_rV
                  obtain ⟨var', vSized', vHead', hvm', hvty', hlen_vs_rf, hfield_tys⟩ :=
                    hen_info d rFs hrFs_mem
                  rw [hvm] at hvm'; cases hvm'
                  rw [hvty, Ty.Tuple.injEq] at hvty'
                  rcases hvty' with ⟨hvs_eq, _, _⟩; subst hvs_eq
                  obtain ⟨rSub, hsubEq, hsubList⟩ :=
                    forIn_zipIdx_to_resolveList_ev hFuel κ hrl htrs adt nst tArgs 0 [] rTys63 hforT
                  simp only [List.nil_append] at hsubEq; subst hsubEq
                  change TyApp.resolveList? T pc κ subApps true 64 = .ok rTys63 at hsubList
                  cases hmap_adt : vFields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle
                      { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) with
                  | ok rFs' =>
                    have hvf_mem : (vname, vd', vFields) ∈ variants := List.mem_of_find?_eq_some hvf
                    have ⟨hlen_rf, hrel_rf⟩ :=
                      mapM_rel_of_pointwise_ev (R := fun a b => a.ty = b.ty ∧ a.pointee = b.pointee)
                        hmap_adt hmap_vF
                        (fun fid hfid a b ha hb =>
                          let h := hcongr vname vd' vFields hvf_mem fid hfid b a hb ha; ⟨h.1.symm, h.2.symm⟩)
                    have hm_res := mapM_resolvePoly_getElem_ev
                      { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' } vFields rFs' hmap_adt
                    have hrec_f := evalShrPlaceFieldList_shrCopy κ q p γt af vFieldApps vSized vs
                      (by simpa [vFieldApps] using hlen.2.symm) hlen.1.symm
                      (fun i ht hf hv => by
                        have hi_f : i < vFields.length := by simpa [vFieldApps] using ht
                        have hi_r : i < rFs'.length := by omega
                        have hi_r0 : i < rFs.length := by omega
                        have hfa_i : vFieldApps[i]'ht = .poly (vFields[i]'hi_f) subApps mConsts' subTrArgs := by
                          simp [vFieldApps]
                        have hfid_mem : vFields[i]'hi_f ∈ vFields := List.getElem_mem hi_f
                        have hres_fi : TyApp.resolve? T pc κ (vFieldApps[i]'ht) false 64 = .ok (rFs'[i]'hi_r) := by
                          rw [hfa_i]; unfold TyApp.resolve?; rw [hsubList]; dsimp only [bind, Except.bind]
                          rw [hsubTrs]; exact hm_res.2 i hi_f hi_r
                        have htr_fi : TyApp.TraitRefsWf T pc.env.prog (vFieldApps[i]'ht) := by
                          rw [hfa_i, TyApp.traitRefsWf_poly]; exact ⟨htr_sub, htr_subTrs⟩
                        have hnc_fi : TyAppNoCycleStubs (vFieldApps[i]'ht) := by
                          rw [hfa_i, tyAppNoCycleStubs_poly]; exact ⟨hnc_sub, hnc_subTrs⟩
                        have hres_fi' : TyApp.resolve? T pc κ (.poly (vFields[i]'hi_f) subApps mConsts' subTrArgs) false 64 =
                            .ok (rFs'[i]'hi_r) := by rw [← hfa_i]; exact hres_fi
                        have htr_fi' : TyApp.TraitRefsWf T pc.env.prog (.poly (vFields[i]'hi_f) subApps mConsts' subTrArgs) := by
                          rw [← hfa_i]; exact htr_fi
                        have hnc_fi' : TyAppNoCycleStubs (.poly (vFields[i]'hi_f) subApps mConsts' subTrArgs) := by
                          rw [← hfa_i]; exact hnc_fi
                        have hstep := hEnumStep d vs vname vd' vFields vSized
                          i hi_f hf hv (rFs'[i]'hi_r) hv_en hvf htr_fi' hnc_fi' hres_fi' hfid_mem
                        have hfi_ty : (vSized[i]'hf).2 = (rFs'[i]'hi_r).ty :=
                          (hfield_tys i hi_r0 hf).trans (hrel_rf i hi_r hi_r0).1.symm
                        rw [hfa_i, hfi_ty]
                        iintro H; icases hstep $$ H with ⟨%mv, _, Hp, Hw, Hc, Hna⟩
                        iexists mv; iframe Hp Hw Hc Hna)
                    have hwf_en : Ty.Wf T pc.env.prog (.Enum vmap dt disc size align) := by
                      rw [← hr]; exact (TyApp.resolve?_wf pc κ htr_self hres).1
                    have hsplit := live_place_pts_enum_fields_split_dq (GF := GF) pc.env p (.own q)
                    iintro ⟨%id, %off, #Hm, Hfs, Htags, Hgaps⟩
                    icases hrec_f $$ Hfs with ⟨%mvs, %hmvs, Hpts_f, Hw_f, Hcs, Hnas⟩
                    have hmvs_vs : mvs.length = vSized.length := hmvs.trans hlen.1
                    have hsp := hsplit d mvs vmap dt disc size align var vSized vHead
                      hwf_en hvm hvty hok.1 hok.2
                    ihave Hpts := hsp.mpr $$ [Hm Hpts_f Htags Hgaps]
                    · iexists id, off; isplitr; · iexact Hm
                      isplitr; · ipureintro; exact hmvs_vs
                      · iframe Hpts_f Htags Hgaps
                    icases live_place_pts_extract_valid pc.env p (.own q) (.Variant d (.Tuple mvs))
                        (.Enum vmap dt disc size align) $$ Hpts with ⟨Hpts, #Hval⟩
                    iexists (.Variant d (.Tuple mvs)); isplitr; · ipureintro; trivial
                    isplitl [Hpts]; · iexact Hpts
                    isplitl [Hw_f]
                    · iintro Hpts'
                      icases hsp.mp $$ Hpts' with ⟨%id', %off', #Hm', _, Hpts_f', Htags', Hgaps'⟩
                      iexists id', off'; isplitr; · iexact Hm'
                      isplitl [Hpts_f' Hw_f]; · iapply Hw_f $$ Hpts_f'
                      · iframe Htags' Hgaps'
                    have hct' : resolveConstsAndTraits T pc.bundle
                        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
                        .ok (mConsts', rTraits') := hct
                    isplitl [Hcs]
                    · rw [concretizesApp_polyWith (aliasFuel := af)]; unfold concretizesPolyApp
                      rw [hres, hrl, htrs, hgp]; dsimp only
                      rw [hadt, hct']; dsimp only; rw [hkind, hsem]
                      simp only [hbox_f, huc_f, Bool.false_eq_true, ↓reduceIte, hr, hvf, hvm, beq_self_eq_true]
                      isplitr; · ipureintro; exact ⟨hlen.2, hmvs.trans hlen.2⟩
                      isplitl [Hcs]; · iexact Hcs
                      · iexact Hval
                    · rw [evalOwnNoAddr_polyWith (aliasFuel := af)]; unfold evalOwnNoAddrPoly
                      rw [hres, hrl, htrs, hgp]; dsimp only
                      rw [hadt, hct]; dsimp only; rw [hkind, hsem]
                      simp only [hbox_f, huc_f, Bool.false_eq_true, ↓reduceIte, hr, hvf, hvm]
                      isplitr; · ipureintro; exact hlen.2
                      · iexact Hnas
                  | error err =>
                    obtain ⟨i, hi_f, err', herr_i⟩ := exists_getElem_error_of_mapM_error_ev hmap_adt
                    have hi_fa : i < vFieldApps.length := by simpa [vFieldApps] using hi_f
                    have hfa_i : vFieldApps[i]'hi_fa = .poly (vFields[i]'hi_f) subApps mConsts' subTrArgs := by
                      simp [vFieldApps]
                    have hres_err : TyApp.resolve? T pc κ
                        (.poly (vFields[i]'hi_f) subApps mConsts' subTrArgs) false 64 = .error err' := by
                      unfold TyApp.resolve?; rw [hsubList]; dsimp only [bind, Except.bind]
                      rw [hsubTrs]; exact herr_i
                    have hfl_err := evalShrPlaceFieldList_poly_error_ev κ (evalTyAppPreds κ) af
                      vFieldApps q p vSized γt vs i hi_fa
                      (by simpa [vFieldApps] using hlen.2)
                      (by simpa [vFieldApps] using hlen.1.symm.trans hlen.2)
                      hfa_i hres_err
                    iintro ⟨%id, %off, _, Hfs, _⟩
                    ihave %hf := hfl_err $$ Hfs
                    cases hf
                · have hokf : (intervalsDisjoint (tupleFieldIntervals T vSized)
                      (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized) = false := by
                    cases h : (intervalsDisjoint (tupleFieldIntervals T vSized)
                      (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized) <;> simp_all
                  simp only [hokf, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
              · have hlenf : (vs.length == vSized.length && vs.length == vFieldApps.length) = false := by
                  cases h : (vs.length == vSized.length && vs.length == vFieldApps.length) <;> simp_all
                simp only [vFieldApps, subApps, subTrArgs] at hlenf
                simp only [hlenf, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
          | _ => dsimp only; iintro %hf; cases hf
    | _ => dsimp only; iintro %hf; cases hf
  | _ => dsimp only; iintro %hf; cases hf

private theorem evalShrPlace_shrCopy_pattern
    (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {base : PolyTyId} {pat : Option PrimPattern}
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Pattern base pat))
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false 64 nst true = .ok rty)
    (hCopy : CopyApp κ (TyApp.polyWith nst id tyApps cArgs trArgs))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v_sh : LLBCVal) (af : Nat) :
    evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af ⊢@{IProp GF}
      ∃ mv, ⌜v_sh.isNonLoanNonBot⌝ ∗
        live_place_pts T pc.env p (.own q) mv rty.ty ∗
        (live_place_pts T pc.env p (.own q) mv rty.ty -∗
          evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af) ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv af ∗
        evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v_sh af := by
  have hpoly' := hpoly
  unfold MiniRust.Poly.resolvePoly? at hpoly'
  rw [hgp] at hpoly'; simp only [bind, Except.bind] at hpoly'
  obtain ⟨rBase, hbase63, _⟩ := except_bind_ok_ev hpoly'
  have hbase_res : TyApp.resolve? T pc κ (TyApp.polyWith nst base tyApps cArgs trArgs) false 64 = .ok rBase := by
    rw [TyApp.resolve?_polyWith pc κ nst base tyApps cArgs trArgs false 64, hrl]
    dsimp only [bind, Except.bind]; rw [htrs]; exact hFuel.up63 hbase63
  have hn := hCopy.here; rw [CopyNode.polyWith] at hn
  have hn' := hn rty hres; rw [hgp] at hn'
  rcases hn' with ⟨bpty, hgp_base, hprim⟩
  cases af with
  | zero =>
    rw [evalShrPlace_polyWith (aliasFuel := 0)]; unfold evalShrPlacePoly
    rw [hres, hrl, htrs, hgp]; dsimp only; iintro %hf; cases hf
  | succ af' =>
    rw [evalShrPlace_polyWith (aliasFuel := af' + 1)]; unfold evalShrPlacePoly
    rw [hres, hrl, htrs, hgp]; dsimp only
    iintro ⟨%mv, Hpts, #Hc⟩
    have hcon_unf : concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv (af' + 1) =
        iprop(concretizesApp κ (TyApp.polyWith nst base tyApps cArgs trArgs) v_sh mv af' ∗
          val_valid T pc.env mv rty.ty) := by
      conv => lhs; rw [concretizesApp_polyWith (aliasFuel := af' + 1)]; unfold concretizesPolyApp; rw [hres, hrl, htrs, hgp]
    have hona_from_concr : concretizesApp κ (TyApp.polyWith nst base tyApps cArgs trArgs) v_sh mv af' ⊢@{IProp GF}
        evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst base tyApps cArgs trArgs) γt v_sh af' := by
      have h := concretizesApp_to_evalOwnNoAddr_of_primBase (nst := nst) (tyApps := tyApps) (cArgs := cArgs) (trArgs := trArgs)
        κ (evalTyAppPreds κ) hprim hgp_base γt v_sh mv af'
      iintro Hcb; icases h $$ Hcb with ⟨_, Hna⟩; iexact Hna
    have hcon_step : concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv (af' + 1) ⊢@{IProp GF}
        concretizesApp κ (TyApp.polyWith nst base tyApps cArgs trArgs) v_sh mv af' := by
      rw [hcon_unf]; iintro ⟨Hb, _⟩; iexact Hb
    ihave Hcb := hcon_step $$ Hc
    ihave Hna_base := hona_from_concr $$ Hcb
    have hona_eq : ∀ v', v'.isNonLoanNonBot →
        evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v' (af' + 1) =
        evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst base tyApps cArgs trArgs) γt v' af' := by
      intro v' hv'
      conv => lhs; rw [evalOwnNoAddr_polyWith (aliasFuel := af' + 1)]; unfold evalOwnNoAddrPoly; rw [hres, hrl, htrs, hgp]
      cases v' <;> first | (exfalso; exact hv') | rfl
    by_cases hnnb : v_sh.isNonLoanNonBot
    · iexists mv; isplitr; · ipureintro; exact hnnb
      isplitl [Hpts]; · iexact Hpts
      isplitr; · iintro Hpts'; iexists mv; iframe Hpts' Hc
      isplitr; · iexact Hc
      · rw [hona_eq v_sh hnnb]; iexact Hna_base
    · iexfalso
      have Hbot : ∀ v', ¬ v'.isNonLoanNonBot →
          evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst base tyApps cArgs trArgs) γt v' af' ⊢@{IProp GF} iprop(⌜False⌝) := by
        intro v' hv'
        rw [evalOwnNoAddr_polyWith (aliasFuel := af')]; unfold evalOwnNoAddrPoly; rw [hbase_res, hrl, htrs, hgp_base]
        cases v' <;> first | exact .rfl | (exfalso; apply hv'; trivial)
      iapply (Hbot v_sh hnnb); iexact Hna_base

private theorem evalShrPlace_shrCopy_typeVar
    (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {depth vid : Nat}
    (htr : ∀ t ∈ tyApps, TyApp.TraitRefsWf T pc.env.prog t)
    (hnc : ∀ t ∈ tyApps, TyAppNoCycleStubs t)
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.TypeVar depth vid))
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false 64 nst true = .ok rty)
    (hCopy : CopyApp κ (TyApp.polyWith nst id tyApps cArgs trArgs))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v_sh : LLBCVal) (af : Nat)
    (hRec : ∀ (a : TyApp) (r0' : ResolvedTy),
      tyApps[vid]? = some a →
      TyApp.TraitRefsWf T pc.env.prog a →
      TyAppNoCycleStubs a →
      TyApp.resolve? T pc κ a false 64 = .ok r0' →
      CopyApp κ a →
      evalShrPlace κ (evalTyAppPreds κ) a γt q p v_sh af ⊢@{IProp GF}
        ∃ mv, ⌜v_sh.isNonLoanNonBot⌝ ∗
          live_place_pts T pc.env p (.own q) mv r0'.ty ∗
          (live_place_pts T pc.env p (.own q) mv r0'.ty -∗
            evalShrPlace κ (evalTyAppPreds κ) a γt q p v_sh af) ∗
          concretizesApp κ a v_sh mv af ∗
          evalOwnNoAddr κ (evalTyAppPreds κ) a γt v_sh af) :
    evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af ⊢@{IProp GF}
      ∃ mv, ⌜v_sh.isNonLoanNonBot⌝ ∗
        live_place_pts T pc.env p (.own q) mv rty.ty ∗
        (live_place_pts T pc.env p (.own q) mv rty.ty -∗
          evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af) ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv af ∗
        evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v_sh af := by
  have hpoly' := hpoly
  unfold MiniRust.Poly.resolvePoly? at hpoly'
  rw [hgp] at hpoly'; simp only [bind, Except.bind] at hpoly'
  by_cases hd : depth = 0
  · subst hd
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hpoly'
    cases harg : tyApps[vid]? with
    | none =>
      have hlen_r : rTys.length = tyApps.length := TyApp.resolveList?_length pc κ hrl
      have hrn : rTys[vid]? = none := List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp harg; omega)
      rw [hrn] at hpoly'; simp [throw, throwThe, MonadExceptOf.throw] at hpoly'
    | some a =>
      cases hgetR : rTys[vid]? with
      | none => rw [hgetR] at hpoly'; simp [throw, throwThe, MonadExceptOf.throw] at hpoly'
      | some r0 =>
        rw [hgetR] at hpoly'; dsimp only at hpoly'
        split at hpoly'
        · simp [throw, throwThe, MonadExceptOf.throw] at hpoly'
        · rename_i hnotpo
          simp only [Bool.not_eq_true] at hnotpo
          simp only [Pure.pure, Except.pure, Except.ok.injEq] at hpoly'
          have hty_r0 : r0.ty = rty.ty := by rw [← hpoly']
          have hatrue := resolveList?_zip_mem_resolve?_ev κ tyApps rTys true 64 hrl a r0
            (mem_zip_of_getElem?_ev tyApps rTys vid a r0 harg hgetR)
          have hshr_eq : evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af =
              evalShrPlace κ (evalTyAppPreds κ) a γt q p v_sh af := by
            let rhs : IProp GF := evalShrPlace κ (evalTyAppPreds κ) a γt q p v_sh af
            change evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af = rhs
            rw [evalShrPlace_polyWith (aliasFuel := af)]; unfold evalShrPlacePoly
            simp only [hres, hrl, htrs, hgp, beq_self_eq_true, ↓reduceIte]
            split
            · rename_i a' ha'; rw [harg] at ha'; cases ha'; rfl
            · rename_i hn; rw [harg] at hn; cases hn
          cases ha_err : TyApp.resolve? T pc κ a false 64 with
          | error _ =>
            rw [hshr_eq]
            cases a with
            | base j =>
              unfold TyApp.resolve? at hatrue ha_err
              cases hj : κ.tyArgs[j]? with
              | none => unfold evalShrPlace; rw [hj]; iintro %hf; cases hf
              | some J =>
                rw [hj] at hatrue ha_err
                simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                  Pure.pure, Except.pure, Except.ok.injEq] at hatrue
                subst hatrue
                simp only [hnotpo, Bool.false_eq_true, ↓reduceIte] at ha_err
                cases ha_err
            | assoc c aid =>
              unfold TyApp.resolve? at hatrue ha_err
              cases hc : κ.traitArgs[c]?.bind (·.assocSem aid) with
              | none => unfold evalShrPlace; rw [hc]; iintro %hf; cases hf
              | some J =>
                rw [hc] at hatrue ha_err
                simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                  Pure.pure, Except.pure, Except.ok.injEq] at hatrue
                subst hatrue
                simp only [hnotpo, Bool.false_eq_true, ↓reduceIte] at ha_err
                cases ha_err
            | poly _ _ _ _ =>
              rw [evalShrPlace_poly (aliasFuel := af)]; unfold evalShrPlacePoly
              simp only [TyApp.polyWith, ↓reduceIte, ha_err]; iintro %hf; cases hf
            | polyNoTrees _ _ _ _ =>
              rw [evalShrPlace_polyNoTrees (aliasFuel := af)]; unfold evalShrPlacePoly
              simp only [TyApp.polyWith, Bool.false_eq_true, ↓reduceIte, ha_err]; iintro %hf; cases hf
          | ok r0' =>
            have hr_eq : r0' = r0 := by
              have ht := TyApp.resolve?_allowPo_mono pc κ ha_err
              rw [hatrue] at ht; exact (Except.ok.inj ht).symm
            have hty_r0' : r0'.ty = rty.ty := by rw [hr_eq, hty_r0]
            have htr_a := htr a (List.mem_of_getElem? harg)
            have hnc_a := hnc a (List.mem_of_getElem? harg)
            have hih := hRec a r0' harg htr_a hnc_a ha_err (hCopy.step (.typeVar hgp harg))
            have hcon_eq : ∀ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv af =
                concretizesApp κ a v_sh mv af := by
              intro mv
              let rhs : IProp GF := concretizesApp κ a v_sh mv af
              change concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv af = rhs
              rw [concretizesApp_polyWith (aliasFuel := af)]; unfold concretizesPolyApp
              simp only [hres, hrl, htrs, hgp, beq_self_eq_true, ↓reduceIte]
              split
              · rename_i a' ha'; rw [harg] at ha'; cases ha'; rfl
              · rename_i hn; rw [harg] at hn; cases hn
            rw [hshr_eq]
            iintro H
            icases hih $$ H with ⟨%mv, %hnnb, Hpts, Hw, Hc, Hna⟩
            have hona_eq : evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v_sh af =
                evalOwnNoAddr κ (evalTyAppPreds κ) a γt v_sh af := by
              have hv_no : (match v_sh with
                  | .bot | .loanMut _ | .loanShr _ _ => some (iprop(False) : IProp GF) | _ => none) = none := by
                cases v_sh <;> first | rfl | (simp [LLBCVal.isNonLoanNonBot] at hnnb)
              let rhs : IProp GF := evalOwnNoAddr κ (evalTyAppPreds κ) a γt v_sh af
              change evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v_sh af = rhs
              rw [evalOwnNoAddr_polyWith (aliasFuel := af)]; unfold evalOwnNoAddrPoly; rw [hres, hrl, htrs, hgp]; dsimp only
              change (match (match v_sh with
                  | .bot | .loanMut _ | .loanShr _ _ => some (iprop(False) : IProp GF) | _ => none) with
                | some P => P | none => _) = rhs
              rw [hv_no]; simp only [beq_self_eq_true, ↓reduceIte]
              split
              · rename_i a' ha'; rw [harg] at ha'; cases ha'; rfl
              · rename_i hn; rw [harg] at hn; cases hn
            rw [hty_r0']
            iexists mv; isplitr; · ipureintro; exact hnnb
            isplitl [Hpts]; · iexact Hpts
            isplitl [Hw]; · iexact Hw
            isplitl [Hc]; · rw [hcon_eq mv]; iexact Hc
            · rw [hona_eq]; iexact Hna
  · have hne : (depth == 0) = false := by simp [hd]
    rw [evalShrPlace_polyWith (aliasFuel := af)]; unfold evalShrPlacePoly
    rw [hres, hrl, htrs, hgp]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
    iintro %hf; cases hf

private theorem evalShrPlace_shrCopy_traitType
    (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    (htr : (∀ t ∈ tyApps, TyApp.TraitRefsWf T pc.env.prog t) ∧
      ∀ tr ∈ trArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog tr)
    (hnc : (∀ t ∈ tyApps, TyAppNoCycleStubs t) ∧
      ∀ tr ∈ trArgs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg tr)
    (hrTys_wf : ∀ r ∈ rTys, ResolvedTyWf T pc.env.prog r)
    (hrTrs_wf : ∀ r ∈ rTrs, ResolvedTraitRefWf T pc.env.prog r)
    (hrTys_nc : ∀ r ∈ rTys, r.isCycleStub = false)
    (hrTrs_nc : ∀ r ∈ rTrs, LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) r)
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs))
    (hCopy : CopyApp κ (TyApp.polyWith nst id tyApps cArgs trArgs))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v_sh : LLBCVal) (af : Nat)
    (hRec : ∀ (af' : Nat) (a : TyApp) (r_a : ResolvedTy), af' < af →
      resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
        trId assocId extraTys extraConsts extraTrs nst = some a →
      TyApp.TraitRefsWf T pc.env.prog a →
      TyAppNoCycleStubs a →
      TyApp.resolve? T pc κ a false 64 = .ok r_a →
      CopyApp κ a →
      evalShrPlace κ (evalTyAppPreds κ) a γt q p v_sh af' ⊢@{IProp GF}
        ∃ mv, ⌜v_sh.isNonLoanNonBot⌝ ∗
          live_place_pts T pc.env p (.own q) mv r_a.ty ∗
          (live_place_pts T pc.env p (.own q) mv r_a.ty -∗
            evalShrPlace κ (evalTyAppPreds κ) a γt q p v_sh af') ∗
          concretizesApp κ a v_sh mv af' ∗
          evalOwnNoAddr κ (evalTyAppPreds κ) a γt v_sh af') :
    evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af ⊢@{IProp GF}
      ∃ mv, ⌜v_sh.isNonLoanNonBot⌝ ∗
        live_place_pts T pc.env p (.own q) mv rty.ty ∗
        (live_place_pts T pc.env p (.own q) mv rty.ty -∗
          evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af) ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv af ∗
        evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v_sh af := by
  cases af with
  | zero =>
    rw [evalShrPlace_polyWith (aliasFuel := 0)]; unfold evalShrPlacePoly
    rw [hres, hrl, htrs, hgp]; dsimp only; iintro %hf; cases hf
  | succ af' =>
    have hlt_af : af' < af' + 1 := Nat.lt_succ_self af'
    cases hTT : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
        trId assocId extraTys extraConsts extraTrs nst with
    | none =>
      rw [evalShrPlace_polyWith (aliasFuel := af' + 1)]; unfold evalShrPlacePoly
      rw [hres, hrl, htrs, hgp]; dsimp only; rw [hTT]
      by_cases hps : isPureScalarTy rty.ty = true
      · simp only [hps, ↓reduceIte]
        iintro ⟨%mv, Hpts, #Hc⟩
        have hcon_eq : concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv (af' + 1) =
            concretizesResolvedTy T pc rty.ty v_sh mv := by
          rw [concretizesApp_polyWith (aliasFuel := af' + 1)]; unfold concretizesPolyApp
          rw [hres, hrl, htrs, hgp]; dsimp only; rw [hTT]; simp [hps]
        have hona_of_nnb : v_sh.isNonLoanNonBot →
            evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v_sh (af' + 1) =
            iprop(∃ mv, concretizesResolvedTy T pc rty.ty v_sh mv) := by
          intro hnnb
          rw [evalOwnNoAddr_polyWith (aliasFuel := af' + 1)]; unfold evalOwnNoAddrPoly; rw [hres, hrl, htrs, hgp]
          cases v_sh <;> simp [hTT, hps] at *
          all_goals exact False.elim hnnb
        by_cases hnnb : v_sh.isNonLoanNonBot
        · iexists mv; isplitr; · ipureintro; exact hnnb
          isplitl [Hpts]; · iexact Hpts
          isplitr
          · iintro Hpts'; iexists mv; iframe Hpts' Hc
          isplitr; · rw [hcon_eq]; iexact Hc
          · rw [hona_of_nnb hnnb]; iexists mv; iexact Hc
        · iexfalso
          have Hbot : ∀ v', ¬ v'.isNonLoanNonBot →
              concretizesResolvedTy T pc rty.ty v' mv ⊢@{IProp GF} iprop(⌜False⌝) := by
            intro v' hv'
            cases v' with
            | bot | loanMut _ | loanShr _ _ =>
              cases hr : rty.ty with
              | Int _ => unfold concretizesResolvedTy; iintro ⟨%_, %h, _⟩; cases h
              | Bool => unfold concretizesResolvedTy; iintro ⟨%_, %h, _⟩; cases h
              | Ptr pt =>
                cases pt with
                | FnPtr | VTablePtr _ =>
                  unfold concretizesResolvedTy; iintro ⟨%_, ⟨%h, _⟩, _⟩; cases h
                | _ => simp [isPureScalarTy, hr] at hps
              | PatternedPrim innerTy pat =>
                cases hr_in : innerTy with
                | Ptr pt =>
                  cases pt with
                  | Raw rk =>
                    cases rk with
                    | None =>
                      cases pat with
                      | PatternedPtrNonNull =>
                        unfold concretizesResolvedTy
                        have hneq : (Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull == IntType.charType) = false := by
                          simp [BEq.beq, Ty.beq, IntType.charType]
                        simp only [hneq, Bool.false_eq_true, ↓reduceIte]
                        unfold concretizesResolvedTy
                        iintro ⟨⟨%_, ⟨%h, _⟩, _⟩, _⟩; cases h
                      | _ => simp [isPureScalarTy, hr, hr_in] at hps
                    | _ => simp [isPureScalarTy, hr, hr_in] at hps
                  | _ => simp [isPureScalarTy, hr, hr_in] at hps
                | _ => simp [isPureScalarTy, hr, hr_in] at hps
              | Tuple sfs _ uf =>
                cases uf with
                | some _ => unfold concretizesResolvedTy; exact .rfl
                | none =>
                  cases sfs with
                  | nil =>
                    unfold concretizesResolvedTy
                    simp only [List.isEmpty_nil, ↓reduceIte]
                    iintro ⟨%h, _⟩; rcases h with h | h <;> cases h
                  | cons _ _ =>
                    unfold concretizesResolvedTy
                    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                    iintro ⟨%_, %_, ⟨%h, _⟩, _⟩; cases h
              | _ => simp [isPureScalarTy, hr] at hps
            | _ => exfalso; apply hv'; trivial
          iapply (Hbot v_sh hnnb); iexact Hc
      · have hpsf : isPureScalarTy rty.ty = false := Bool.eq_false_iff.mpr hps
        simp only [hpsf, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
    | some a =>
      have htr_a := resolveTraitTypeApp?_traitRefsWf pc hrTys_wf hrTrs_wf htr.1 htr.2 hTT
      have hnc_a := resolveTraitTypeApp?_noCycleStubs pc hrTys_nc hrTrs_nc hnc.1 hnc.2 hTT
      rw [evalShrPlace_polyWith (aliasFuel := af' + 1)]; unfold evalShrPlacePoly
      rw [hres, hrl, htrs, hgp]; dsimp only; rw [hTT]
      iintro ⟨%ha, Hshr_a⟩
      obtain ⟨r_a, ha_res, ha_ty, ha_po⟩ := ha
      have hih := hRec af' a r_a hlt_af hTT htr_a hnc_a ha_res (hCopy.step (.traitType hgp hrl htrs hTT))
      icases hih $$ Hshr_a with ⟨%mv, %hnnb, Hpts, Hw, Hc, Hna⟩
      have hcon_eq : concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv (af' + 1) =
          iprop(⌜∃ r_a, TyApp.resolve? T pc κ a false 64 = .ok r_a ∧ r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee⌝ ∗
            concretizesApp κ a v_sh mv af') := by
        conv => lhs; rw [concretizesApp_polyWith (aliasFuel := af' + 1)]; unfold concretizesPolyApp; rw [hres, hrl, htrs, hgp]; dsimp only; rw [hTT]
      have hona_eq : evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v_sh (af' + 1) =
          iprop(⌜∃ r_a, TyApp.resolve? T pc κ a false 64 = .ok r_a ∧ r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee⌝ ∗
            evalOwnNoAddr κ (evalTyAppPreds κ) a γt v_sh af') := by
        have hv_no : (match v_sh with
            | .bot | .loanMut _ | .loanShr _ _ => some (iprop(False) : IProp GF) | _ => none) = none := by
          cases v_sh <;> first | rfl | (simp [LLBCVal.isNonLoanNonBot] at hnnb)
        conv => lhs; rw [evalOwnNoAddr_polyWith (aliasFuel := af' + 1)]; unfold evalOwnNoAddrPoly; rw [hres, hrl, htrs, hgp]; dsimp only
        change (match (match v_sh with
            | .bot | .loanMut _ | .loanShr _ _ => some (iprop(False) : IProp GF) | _ => none) with
          | some P => P | none => _) = _
        rw [hv_no]; dsimp only; rw [hTT]
      rw [ha_ty]
      iexists mv; isplitr; · ipureintro; exact hnnb
      isplitl [Hpts]; · iexact Hpts
      isplitl [Hw]
      · iintro Hpts'; isplitr
        · ipureintro; exact ⟨r_a, ha_res, ha_ty, ha_po⟩
        · iapply Hw $$ Hpts'
      isplitl [Hc]
      · rw [hcon_eq]; isplitr
        · ipureintro; exact ⟨r_a, ha_res, ha_ty, ha_po⟩
        · iexact Hc
      · rw [hona_eq]; isplitr
        · ipureintro; exact ⟨r_a, ha_res, ha_ty, ha_po⟩
        · iexact Hna

private theorem evalShrPlace_shrCopy_adtAlias
    (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {inner : PolyTyId}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (htr : (∀ t ∈ tyApps, TyApp.TraitRefsWf T pc.env.prog t) ∧
      ∀ tr ∈ trArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog tr)
    (hnc : (∀ t ∈ tyApps, TyAppNoCycleStubs t) ∧
      ∀ tr ∈ trArgs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg tr)
    (hrTys_wf : ∀ r ∈ rTys, ResolvedTyWf T pc.env.prog r)
    (hrTrs_wf : ∀ r ∈ rTrs, ResolvedTraitRefWf T pc.env.prog r)
    (hrTys_nc : ∀ r ∈ rTys, r.isCycleStub = false)
    (hrTrs_nc : ∀ r ∈ rTrs, LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) r)
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false 64 nst true = .ok rty)
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hkind : adt.kind = .Alias inner)
    (hCopy : CopyApp κ (TyApp.polyWith nst id tyApps cArgs trArgs))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v_sh : LLBCVal) (af : Nat)
    (hRec : ∀ (af' : Nat), af' < af →
      let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
      let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
      let innerApp := TyApp.polyWith nst inner subApps mConsts' subTrArgs
      TyApp.TraitRefsWf T pc.env.prog innerApp →
      TyAppNoCycleStubs innerApp →
      TyApp.resolve? T pc κ innerApp false 64 = .ok rty →
      CopyApp κ innerApp →
      evalShrPlace κ (evalTyAppPreds κ) innerApp γt q p v_sh af' ⊢@{IProp GF}
        ∃ mv, ⌜v_sh.isNonLoanNonBot⌝ ∗
          live_place_pts T pc.env p (.own q) mv rty.ty ∗
          (live_place_pts T pc.env p (.own q) mv rty.ty -∗
            evalShrPlace κ (evalTyAppPreds κ) innerApp γt q p v_sh af') ∗
          concretizesApp κ innerApp v_sh mv af' ∗
          evalOwnNoAddr κ (evalTyAppPreds κ) innerApp γt v_sh af') :
    evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af ⊢@{IProp GF}
      ∃ mv, ⌜v_sh.isNonLoanNonBot⌝ ∗
        live_place_pts T pc.env p (.own q) mv rty.ty ∗
        (live_place_pts T pc.env p (.own q) mv rty.ty -∗
          evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af) ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv af ∗
        evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v_sh af := by
  let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
  let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
  have htr_sub : ∀ s ∈ subApps, TyApp.TraitRefsWf T pc.env.prog s :=
    mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htr.1 htr.2 nst
  have hnc_sub : ∀ s ∈ subApps, TyAppNoCycleStubs s :=
    mkAdtSubApps_noCycleStubs pc.bundle adt tArgs hnc.1 hnc.2 nst
  have htr_rt : ∀ tr ∈ rTraits', ResolvedTraitRefWf T pc.env.prog tr :=
    resolveConstsAndTraitsLocal_traitsWf
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } ⟨hrTys_wf, hrTrs_wf⟩
      cArgs' trArgs' mConsts' rTraits' hct
  have hnc_rt : ∀ tr ∈ rTraits', LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) tr :=
    resolveConstsAndTraitsLocal_traitsNoCycleStubs ⟨hrTys_nc, hrTrs_nc⟩ hct
  have htr_subTrs : ∀ ta ∈ subTrArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog ta :=
    buildTraitArgs_traitRefsWf htr.1 htr.2 htr_rt
  have hnc_subTrs : ∀ ta ∈ subTrArgs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg ta :=
    buildTraitArgs_noCycleStubs hnc.1 hnc.2 hnc_rt
  have hsubTrs : TyApp.resolveTraitArgs? T pc κ subTrArgs = .ok rTraits' :=
    resolveTraitArgs?_buildTraitArgs κ htrs hct
  cases af with
  | zero =>
    rw [evalShrPlace_polyWith (aliasFuel := 0)]; unfold evalShrPlacePoly
    rw [hres, hrl, htrs, hgp]; dsimp only; rw [hadt, hct]; dsimp only; rw [hkind]
    iintro %hf; cases hf
  | succ af' =>
    have hlt_af : af' < af' + 1 := Nat.lt_succ_self af'
    have hpoly' := hpoly
    unfold MiniRust.Poly.resolvePoly? at hpoly'
    rw [hgp] at hpoly'; simp only [bind, Except.bind] at hpoly'
    obtain ⟨adt'', hadt'', hrest1⟩ := except_bind_ok_ev hpoly'
    have hadtEq : adt'' = adt := by rw [hadt] at hadt''; exact (Except.ok.inj hadt'').symm
    cases hadtEq
    obtain ⟨rTys63, hforT, hrest2⟩ := except_bind_ok_ev hrest1
    obtain ⟨mConsts63, hmC, hrest3⟩ := except_bind_ok_ev hrest2
    obtain ⟨rTraits63, hforTr, hrest4⟩ := except_bind_ok_ev hrest3
    rw [hkind] at hrest4; dsimp only at hrest4
    have hforT' : (forIn tArgs.zipIdx ([] : List ResolvedTy) fun (t, idx) acc => do
        let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } t
          (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
          (nst && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
        return ForInStep.yield (acc ++ [rArg])) = .ok rTys63 := by
      refine forIn_zipIdx_resolvePoly_strip_err_ev adt false nst true _ ?_ tArgs.zipIdx [] rTys63 hforT
      intro e _acc
      by_cases hst : e.startsWith "LayoutOracle missing entry"
      · simp only [hst, ↓reduceIte]
        split
        · exact ⟨_, rfl⟩
        · exact ⟨e, rfl⟩
      · simp only [hst, Bool.false_eq_true, ↓reduceIte]
        exact ⟨e, rfl⟩
    have hct63 : resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts63, rTraits63) := by
      unfold resolveConstsAndTraitsLocal resolveConstsAndTraits
      simp only [bind, Except.bind, Pure.pure, Except.pure] at hmC hforTr ⊢; rw [hmC]; dsimp only; rw [hforTr]
    rw [hct] at hct63; cases hct63
    obtain ⟨rSub, hsubEq, hsubList⟩ :=
      forIn_zipIdx_to_resolveList_ev hFuel κ hrl htrs adt nst tArgs 0 [] rTys63 hforT'
    simp only [List.nil_append] at hsubEq; subst hsubEq
    change TyApp.resolveList? T pc κ subApps true 64 = .ok rTys63 at hsubList
    have hinner_res : TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty := by
      rw [TyApp.resolve?_polyWith pc κ nst inner subApps mConsts' subTrArgs false 64, hsubList]
      dsimp only [bind, Except.bind]; rw [hsubTrs]; exact hFuel.up63 hrest4
    have htr_inner : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst inner subApps mConsts' subTrArgs) := by
      rw [TyApp.traitRefsWf_polyWith]; exact ⟨htr_sub, htr_subTrs⟩
    have hnc_inner : TyAppNoCycleStubs (TyApp.polyWith nst inner subApps mConsts' subTrArgs) := by
      rw [tyAppNoCycleStubs_polyWith]; exact ⟨hnc_sub, hnc_subTrs⟩
    have hih := hRec af' hlt_af htr_inner hnc_inner hinner_res (hCopy.step (.adtAlias hgp hrl htrs hadt hct hkind))
    have hct' : resolveConstsAndTraits T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') := hct
    have hshr_eq : evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh (af' + 1) =
        evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt q p v_sh af' := by
      conv => lhs; rw [evalShrPlace_polyWith (aliasFuel := af' + 1)]; unfold evalShrPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only; rw [hadt, hct]; dsimp only; rw [hkind]
    have hcon_eq : ∀ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv (af' + 1) =
        iprop(⌜TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty⌝ ∗
          concretizesApp κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) v_sh mv af') := by
      intro mv; conv => lhs; rw [concretizesApp_polyWith (aliasFuel := af' + 1)]; unfold concretizesPolyApp; rw [hres, hrl, htrs, hgp]; dsimp only; rw [hadt, hct']; dsimp only; rw [hkind]
    rw [hshr_eq]
    iintro H
    icases hih $$ H with ⟨%mv, %hnnb, Hpts, Hw, Hc, Hna⟩
    have hona_eq : evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v_sh (af' + 1) =
        evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt v_sh af' := by
      have hv_no : (match v_sh with
          | .bot | .loanMut _ | .loanShr _ _ => some (iprop(False) : IProp GF) | _ => none) = none := by
        cases v_sh <;> first | rfl | (simp [LLBCVal.isNonLoanNonBot] at hnnb)
      conv => lhs; rw [evalOwnNoAddr_polyWith (aliasFuel := af' + 1)]; unfold evalOwnNoAddrPoly; rw [hres, hrl, htrs, hgp]; dsimp only
      change (match (match v_sh with
          | .bot | .loanMut _ | .loanShr _ _ => some (iprop(False) : IProp GF) | _ => none) with
        | some P => P | none => _) = _
      rw [hv_no]; dsimp only; rw [hadt, hct]; dsimp only; rw [hkind]
    iexists mv; isplitr; · ipureintro; exact hnnb
    isplitl [Hpts]; · iexact Hpts
    isplitl [Hw]; · iexact Hw
    isplitl [Hc]
    · rw [hcon_eq mv]; isplitr; · ipureintro; exact hinner_res
      · iexact Hc
    · rw [hona_eq]; iexact Hna

private theorem evalShrPlace_shrCopy_poly
    (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (rty : ResolvedTy) (v_sh : LLBCVal) (af : Nat)
    (htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst id tyApps cArgs trArgs))
    (hnc : TyAppNoCycleStubs (TyApp.polyWith nst id tyApps cArgs trArgs))
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hCopy : CopyApp κ (TyApp.polyWith nst id tyApps cArgs trArgs))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (hRec : ∀ (t' : TyApp) (rty' : ResolvedTy) (v' : LLBCVal) (af' : Nat),
      (sizeOf v' < sizeOf v_sh ∨ (v' = v_sh ∧ af' < af) ∨
        (v' = v_sh ∧ af' = af ∧ sizeOf t' < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs))) →
      TyApp.TraitRefsWf T pc.env.prog t' →
      TyAppNoCycleStubs t' →
      TyApp.resolve? T pc κ t' false 64 = .ok rty' →
      CopyApp κ t' →
      ∀ (γt' : LLBCThreadId) (q' : Qp) (p' : MrPlace),
        evalShrPlace κ (evalTyAppPreds κ) t' γt' q' p' v' af' ⊢@{IProp GF}
          ∃ mv, ⌜v'.isNonLoanNonBot⌝ ∗
            live_place_pts T pc.env p' (.own q') mv rty'.ty ∗
            (live_place_pts T pc.env p' (.own q') mv rty'.ty -∗
              evalShrPlace κ (evalTyAppPreds κ) t' γt' q' p' v' af') ∗
            concretizesApp κ t' v' mv af' ∗
            evalOwnNoAddr κ (evalTyAppPreds κ) t' γt' v' af') :
    evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af ⊢@{IProp GF}
      ∃ mv, ⌜v_sh.isNonLoanNonBot⌝ ∗
        live_place_pts T pc.env p (.own q) mv rty.ty ∗
        (live_place_pts T pc.env p (.own q) mv rty.ty -∗
          evalShrPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt q p v_sh af) ∗
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv af ∗
        evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v_sh af := by
  have hres' := hres
  rw [TyApp.resolve?_polyWith pc κ nst id tyApps cArgs trArgs false 64] at hres'
  obtain ⟨rTys, hrl, hrest0⟩ := except_bind_ok_ev hres'
  obtain ⟨rTrs, htrs, hpoly⟩ := except_bind_ok_ev hrest0
  have hpoly' := hpoly
  unfold MiniRust.Poly.resolvePoly? at hpoly'
  obtain ⟨pty, hgp, _⟩ := except_bind_ok_ev hpoly'
  clear hres' hrest0 hpoly'
  have htr_self : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst id tyApps cArgs trArgs) := htr
  rw [TyApp.traitRefsWf_polyWith] at htr
  rw [tyAppNoCycleStubs_polyWith] at hnc
  have hrTys_wf := TyApp.resolveList?_wf pc κ htr.1 hrl
  have hrTrs_wf := TyApp.resolveTraitArgs?_wf pc κ htr.2 htrs
  have hrTys_nc := TyApp.resolveList?_isCycleStub_false κ hnc.1 hrl
  have hrTrs_nc := TyApp.resolveTraitArgs?_noCycleStubs κ hnc.2 htrs
  cases pty with
  | Int it =>
    simp only [evalShrPlace_polyWith (aliasFuel := af), concretizesApp_polyWith (aliasFuel := af), evalOwnNoAddr_polyWith (aliasFuel := af)]
    unfold evalShrPlacePoly concretizesPolyApp evalOwnNoAddrPoly
    rw [hres, hrl, htrs, hgp]; dsimp only
    iintro ⟨%n, ⟨%hv_eq, %hn⟩, Hpts⟩
    subst hv_eq; dsimp only
    iexists (.Int n); isplitr; · ipureintro; trivial
    isplitl [Hpts]; · iexact Hpts
    isplitr
    · iintro Hpts'; iexists n; isplitr; · ipureintro; exact ⟨rfl, hn⟩
      · iexact Hpts'
    isplitr
    · iexists n; ipureintro; exact ⟨rfl, rfl, hn⟩
    · iexists n; ipureintro; exact ⟨rfl, hn⟩
  | Bool =>
    simp only [evalShrPlace_polyWith (aliasFuel := af), concretizesApp_polyWith (aliasFuel := af), evalOwnNoAddr_polyWith (aliasFuel := af)]
    unfold evalShrPlacePoly concretizesPolyApp evalOwnNoAddrPoly
    rw [hres, hrl, htrs, hgp]; dsimp only
    iintro ⟨%b, %hb, Hpts⟩
    subst hb; dsimp only
    iexists (.Bool b); isplitr; · ipureintro; trivial
    isplitl [Hpts]; · iexact Hpts
    isplitr
    · iintro Hpts'; iexists b; isplitr; · ipureintro; rfl
      · iexact Hpts'
    isplitr
    · iexists b; ipureintro; exact ⟨rfl, rfl⟩
    · iexists b; ipureintro; rfl
  | Char =>
    simp only [evalShrPlace_polyWith (aliasFuel := af), concretizesApp_polyWith (aliasFuel := af), evalOwnNoAddr_polyWith (aliasFuel := af)]
    unfold evalShrPlacePoly concretizesPolyApp evalOwnNoAddrPoly
    rw [hres, hrl, htrs, hgp]; dsimp only
    iintro ⟨%c, ⟨%hv_eq, %hc⟩, Hpts⟩
    subst hv_eq; dsimp only
    iexists (.Int (Int.ofNat c.toNat)); isplitr; · ipureintro; trivial
    isplitl [Hpts]; · iexact Hpts
    isplitr
    · iintro Hpts'; iexists c; isplitr; · ipureintro; exact ⟨rfl, hc⟩
      · iexact Hpts'
    isplitr
    · iexists c; ipureintro; exact ⟨rfl, rfl, hc⟩
    · iexists c; ipureintro; exact ⟨rfl, hc⟩
  | RawByte =>
    simp only [evalShrPlace_polyWith (aliasFuel := af), concretizesApp_polyWith (aliasFuel := af), evalOwnNoAddr_polyWith (aliasFuel := af)]
    unfold evalShrPlacePoly concretizesPolyApp evalOwnNoAddrPoly
    rw [hres, hrl, htrs, hgp]; dsimp only
    iintro ⟨%b, %hb, Hpts⟩
    subst hb; dsimp only
    iexists (.Union [[b]]); isplitr; · ipureintro; trivial
    isplitl [Hpts]; · iexact Hpts
    isplitr
    · iintro Hpts'; iexists b; isplitr; · ipureintro; rfl
      · iexact Hpts'
    isplitr
    · iexists b; ipureintro; exact ⟨rfl, rfl⟩
    · iexists b; ipureintro; rfl
  | FnDef =>
    simp only [evalShrPlace_polyWith (aliasFuel := af), concretizesApp_polyWith (aliasFuel := af), evalOwnNoAddr_polyWith (aliasFuel := af)]
    unfold evalShrPlacePoly concretizesPolyApp evalOwnNoAddrPoly
    rw [hres, hrl, htrs, hgp]; dsimp only
    iintro ⟨%hv, Hpts⟩
    subst hv; dsimp only
    iexists (.Tuple []); isplitr; · ipureintro; trivial
    isplitl [Hpts]; · iexact Hpts
    isplitr
    · iintro Hpts'; isplitr; · ipureintro; rfl
      · iexact Hpts'
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    · ipureintro; rfl
  | FnPtr =>
    simp only [evalShrPlace_polyWith (aliasFuel := af), concretizesApp_polyWith (aliasFuel := af), evalOwnNoAddr_polyWith (aliasFuel := af)]
    unfold evalShrPlacePoly concretizesPolyApp evalOwnNoAddrPoly
    rw [hres, hrl, htrs, hgp]; dsimp only
    iintro ⟨%ptr, %hp, Hpts⟩
    subst hp; dsimp only
    icases live_place_pts_extract_valid pc.env p (.own q) (.Ptr (ptr.widen none)) rty.ty $$ Hpts with
      ⟨Hpts, #Hval⟩
    iexists (.Ptr (ptr.widen none)); isplitr; · ipureintro; trivial
    isplitl [Hpts]; · iexact Hpts
    isplitr
    · iintro Hpts'; iexists ptr; isplitr; · ipureintro; rfl
      · iexact Hpts'
    isplitr
    · iexists ptr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      · iexact Hval
    · iexists ptr; isplitr; · ipureintro; rfl
      · iexact Hval
  | RawPtr _ | DynMetadata _ | VTablePtr _ =>
    simp only [evalShrPlace_polyWith (aliasFuel := af), concretizesApp_polyWith (aliasFuel := af), evalOwnNoAddr_polyWith (aliasFuel := af)]
    unfold evalShrPlacePoly concretizesPolyApp evalOwnNoAddrPoly
    rw [hres, hrl, htrs, hgp]; dsimp only
    iintro ⟨%ptr, %hp, Hpts⟩
    subst hp; dsimp only
    icases live_place_pts_extract_valid pc.env p (.own q) (.Ptr ptr) rty.ty $$ Hpts with
      ⟨Hpts, #Hval⟩
    iexists (.Ptr ptr); isplitr; · ipureintro; trivial
    isplitl [Hpts]; · iexact Hpts
    isplitr
    · iintro Hpts'; iexists ptr; isplitr; · ipureintro; rfl
      · iexact Hpts'
    isplitr
    · iexists ptr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      · iexact Hval
    · iexists ptr; isplitr; · ipureintro; rfl
      · iexact Hval
  | Never | Slice _ | DynTrait _ _ _ _ _ | Unsupported _ =>
    rw [evalShrPlace_polyWith (aliasFuel := af)]; unfold evalShrPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
    iintro %hf; cases hf
  | PtrMetadata _ =>
    rw [evalShrPlace_polyWith (aliasFuel := af)]; unfold evalShrPlacePoly
    rw [hres, hrl, htrs, hgp]; dsimp only
    iintro ⟨%mv, Hpts, #Hc⟩
    have hcon_eq : concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv 64 =
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv af := by
      rw [concretizesApp_polyWith (aliasFuel := 64), concretizesApp_polyWith (aliasFuel := af)]
      unfold concretizesPolyApp; rw [hres, hrl, htrs, hgp]
    have hona_of_nnb : v_sh.isNonLoanNonBot →
        evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt v_sh af =
        iprop(∃ mv, concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv 64) := by
      intro hnnb; rw [evalOwnNoAddr_polyWith (aliasFuel := af)]; unfold evalOwnNoAddrPoly; rw [hres, hrl, htrs, hgp]
      cases v_sh <;> first | rfl | (simp [LLBCVal.isNonLoanNonBot] at hnnb)
    have Hbot : ∀ v', ¬ v'.isNonLoanNonBot →
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v' mv 64 ⊢@{IProp GF} iprop(⌜False⌝) := by
      intro v' hv'; rw [concretizesApp_polyWith]; unfold concretizesPolyApp; rw [hres, hrl, htrs, hgp]; dsimp only
      cases v' with
      | bot | loanMut _ | loanShr _ _ =>
        cases rty.ty with
        | Tuple _ _ _ => iintro ⟨%h, _⟩; cases h
        | Int _ => iintro ⟨%_, ⟨%h, _⟩⟩; cases h
        | Ptr _ => iintro ⟨%_, ⟨%h, _⟩, _⟩; cases h
        | PatternedPrim innerTy _ =>
          cases innerTy with
          | Ptr _ => iintro ⟨%_, ⟨%h, _⟩, _⟩; cases h
          | _ => exact .rfl
        | _ => exact .rfl
      | _ => exfalso; apply hv'; trivial
    by_cases hnnb : v_sh.isNonLoanNonBot
    · iexists mv
      isplitr; · ipureintro; exact hnnb
      isplitl [Hpts]; · iexact Hpts
      isplitr
      · iintro Hpts'; iexists mv; iframe Hpts' Hc
      isplitr
      · rw [← hcon_eq]; iexact Hc
      · rw [hona_of_nnb hnnb]; iexists mv; iexact Hc
    · iexfalso; iapply (Hbot v_sh hnnb); iexact Hc
  | Ref mutbl _ =>
    cases mutbl with
    | Mutable =>
      exfalso; have hn := hCopy.here; rw [CopyNode.polyWith] at hn
      have hn' := hn rty hres; rw [hgp] at hn'; exact hn'
    | Immutable =>
      simp only [evalShrPlace_polyWith (aliasFuel := af), concretizesApp_polyWith (aliasFuel := af), evalOwnNoAddr_polyWith (aliasFuel := af)]
      unfold evalShrPlacePoly concretizesPolyApp evalOwnNoAddrPoly
      rw [hres, hrl, htrs, hgp]; dsimp only
      iintro ⟨%ℓ, %p', %hv, Hpts, #Haddr⟩
      subst hv; dsimp only
      icases live_place_pts_extract_valid pc.env p (.own q) (.Ptr p'.ptr) rty.ty $$ Hpts with
        ⟨Hpts, #Hval⟩
      iexists (.Ptr p'.ptr); isplitr; · ipureintro; trivial
      isplitl [Hpts]; · iexact Hpts
      isplitr
      · iintro Hpts'; iexists ℓ, p'; isplitr; · ipureintro; rfl
        · iframe Hpts' Haddr
      isplitr
      · iexists ℓ, p'; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
        · iframe Haddr Hval
      · iexists ℓ; ipureintro; rfl
  | Box _ _ =>
    exfalso; have hn := hCopy.here; rw [CopyNode.polyWith] at hn
    have hn' := hn rty hres; rw [hgp] at hn'; exact hn'
  | Array elem count =>
    exact evalShrPlace_shrCopy_array hFuel κ htr hres hrl htrs hgp hpoly γt q p v_sh af
      (fun rElem elemSz vs j w hv_arr hw htr_elem helem_res => by
        have _hlt : sizeOf w < sizeOf v_sh := by
          rw [hv_arr]; have hm := List.sizeOf_lt_of_mem hw
          simp only [LLBCVal.array.sizeOf_spec]; omega
        have hnc_elem : TyAppNoCycleStubs (TyApp.polyWith nst elem tyApps cArgs trArgs) := by
          rw [tyAppNoCycleStubs_polyWith]; exact hnc
        exact hRec (TyApp.polyWith nst elem tyApps cArgs trArgs) rElem w af (Or.inl _hlt)
          htr_elem hnc_elem helem_res (hCopy.step (.array hgp)) γt q (placeOffset p ⟨(0 + j) * elemSz.raw⟩))
  | Pattern base pat =>
    exact evalShrPlace_shrCopy_pattern hFuel κ hres hrl htrs hgp hpoly hCopy γt q p v_sh af
  | TypeVar depth vid =>
    exact evalShrPlace_shrCopy_typeVar κ htr.1 hnc.1 hres hrl htrs hgp hpoly hCopy γt q p v_sh af
      (fun a r0' harg htr_a hnc_a ha_err hCopy_a => by
        have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
          have hm := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
          rw [TyApp.polyWith_sizeOf]; omega
        exact hRec a r0' v_sh af (Or.inr (Or.inr ⟨rfl, rfl, _hlt⟩)) htr_a hnc_a ha_err hCopy_a γt q p)
  | TraitType trId assocId extraTys extraConsts extraTrs =>
    exact evalShrPlace_shrCopy_traitType κ htr hnc hrTys_wf hrTrs_wf hrTys_nc hrTrs_nc
      hres hrl htrs hgp hCopy γt q p v_sh af
      (fun af' a r_a hlt_af _ htr_a hnc_a ha hCopy_a =>
        hRec a r_a v_sh af' (Or.inr (Or.inl ⟨rfl, hlt_af⟩)) htr_a hnc_a ha hCopy_a γt q p)
  | Adt declId tArgs cArgs' trArgs' =>
    cases hadt : findAdt? pc.bundle declId with
    | error _ =>
      rw [evalShrPlace_polyWith (aliasFuel := af)]; unfold evalShrPlacePoly
      rw [hres, hrl, htrs, hgp]; dsimp only; rw [hadt]; iintro %hf; cases hf
    | ok adt =>
      cases hct : resolveConstsAndTraitsLocal T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
      | error _ =>
        rw [evalShrPlace_polyWith (aliasFuel := af)]; unfold evalShrPlacePoly
        rw [hres, hrl, htrs, hgp]; dsimp only; rw [hadt, hct]; iintro %hf; cases hf
      | ok cr =>
        rcases cr with ⟨mConsts', rTraits'⟩
        let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
        let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
        have htr_sub : ∀ s ∈ subApps, TyApp.TraitRefsWf T pc.env.prog s :=
          mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htr.1 htr.2 nst
        have hnc_sub : ∀ s ∈ subApps, TyAppNoCycleStubs s :=
          mkAdtSubApps_noCycleStubs pc.bundle adt tArgs hnc.1 hnc.2 nst
        have htr_rt : ∀ tr ∈ rTraits', ResolvedTraitRefWf T pc.env.prog tr :=
          resolveConstsAndTraitsLocal_traitsWf
            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } ⟨hrTys_wf, hrTrs_wf⟩
            cArgs' trArgs' mConsts' rTraits' hct
        have hnc_rt : ∀ tr ∈ rTraits', LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) tr :=
          resolveConstsAndTraitsLocal_traitsNoCycleStubs ⟨hrTys_nc, hrTrs_nc⟩ hct
        have htr_subTrs : ∀ ta ∈ subTrArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog ta :=
          buildTraitArgs_traitRefsWf htr.1 htr.2 htr_rt
        have hnc_subTrs : ∀ ta ∈ subTrArgs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg ta :=
          buildTraitArgs_noCycleStubs hnc.1 hnc.2 hnc_rt
        have hsubTrs : TyApp.resolveTraitArgs? T pc κ subTrArgs = .ok rTraits' :=
          resolveTraitArgs?_buildTraitArgs κ htrs hct
        cases hkind : adt.kind with
        | Alias inner =>
          exact evalShrPlace_shrCopy_adtAlias hFuel κ htr hnc hrTys_wf hrTrs_wf hrTys_nc hrTrs_nc
            hres hrl htrs hgp hpoly hadt hct hkind hCopy γt q p v_sh af
            (fun af' hlt_af htr_inner hnc_inner hinner_res hCopy_inner =>
              hRec (TyApp.polyWith nst inner subApps mConsts' subTrArgs) rty v_sh af'
                (Or.inr (Or.inl ⟨rfl, hlt_af⟩)) htr_inner hnc_inner hinner_res hCopy_inner γt q p)
        | Opaque =>
          have hna := hCopy.here; rw [CopyNode.polyWith] at hna
          have hna' := hna rty hres; rw [hgp] at hna'
          obtain ⟨hsem, hbox_f, huc_f⟩ := hna' adt hadt
          rw [evalShrPlace_polyWith (aliasFuel := af)]; unfold evalShrPlacePoly
          rw [hres, hrl, htrs, hgp]; dsimp only; rw [hadt, hct]; dsimp only; rw [hkind, hsem]
          simp only [hbox_f, huc_f, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
        | Union _ =>
          have hna := hCopy.here; rw [CopyNode.polyWith] at hna
          have hna' := hna rty hres; rw [hgp] at hna'
          obtain ⟨hsem, hbox_f, huc_f⟩ := hna' adt hadt
          have hct' : resolveConstsAndTraits T pc.bundle
              { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
              .ok (mConsts', rTraits') := hct
          rw [evalShrPlace_polyWith (aliasFuel := af)]
          unfold evalShrPlacePoly
          rw [hres, hrl, htrs, hgp]; dsimp only; rw [hadt, hct]; dsimp only; rw [hkind, hsem]
          simp only [hbox_f, huc_f, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨%cs, %hv, Hpts⟩
          subst hv
          icases live_place_pts_extract_valid pc.env p (.own q) (.Union cs) rty.ty $$ Hpts with
            ⟨Hpts, #Hval⟩
          iexists (.Union cs); isplitr; · ipureintro; trivial
          isplitl [Hpts]; · iexact Hpts
          isplitr
          · iintro Hpts'; iexists cs; isplitr; · ipureintro; rfl
            · iexact Hpts'
          isplitr
          · rw [concretizesApp_polyWith (aliasFuel := af)]; unfold concretizesPolyApp
            rw [hres, hrl, htrs, hgp]; dsimp only
            rw [hadt, hct']; dsimp only; rw [hkind, hsem]
            simp only [hbox_f, huc_f, Bool.false_eq_true, ↓reduceIte]
            iexists cs; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
            · iexact Hval
          · rw [evalOwnNoAddr_polyWith (aliasFuel := af)]; unfold evalOwnNoAddrPoly
            rw [hres, hrl, htrs, hgp]; dsimp only
            rw [hadt, hct]; dsimp only; rw [hkind, hsem]
            simp only [hbox_f, huc_f, Bool.false_eq_true, ↓reduceIte]
            iexists cs; ipureintro; rfl
        | Struct fields =>
          have hna := hCopy.here; rw [CopyNode.polyWith] at hna
          have hna' := hna rty hres; rw [hgp] at hna'
          obtain ⟨hsem, hbox_f, huc_f⟩ := hna' adt hadt
          exact evalShrPlace_shrCopy_struct hFuel κ htr hnc hres hrl htrs hgp hpoly hadt hct
            hkind hsem hbox_f huc_f γt q p v_sh af
            (fun vs sizedFields i hi_f hf hv rFi hv_tup htr_fi hnc_fi hres_fi hfid_mem => by
              have _hlt : sizeOf (vs[i]'hv) < sizeOf v_sh := by
                rw [hv_tup]; have hm := List.sizeOf_lt_of_mem (List.getElem_mem hv)
                simp only [LLBCVal.tuple.sizeOf_spec]; omega
              exact hRec (.poly (fields[i]'hi_f) subApps mConsts' subTrArgs) rFi
                (vs[i]'hv) af (Or.inl _hlt) htr_fi hnc_fi hres_fi
                (hCopy.step (.adtStruct hgp hrl htrs hadt hct hsem hbox_f huc_f hkind hfid_mem))
                γt q (placeOffset p (sizedFields[i]'hf).1))
        | Enum variants =>
          have hna := hCopy.here; rw [CopyNode.polyWith] at hna
          have hna' := hna rty hres; rw [hgp] at hna'
          obtain ⟨hsem, hbox_f, huc_f⟩ := hna' adt hadt
          exact evalShrPlace_shrCopy_enum hFuel κ htr hnc hres hrl htrs hgp hpoly hadt hct
            hkind hsem hbox_f huc_f γt q p v_sh af
            (fun d vs vname vd' vFields vSized i hi_f hf hv rFi
                hv_en hvf htr_fi hnc_fi hres_fi hfid_mem => by
              have _hlt : sizeOf (vs[i]'hv) < sizeOf v_sh := by
                rw [hv_en]; have hm := List.sizeOf_lt_of_mem (List.getElem_mem hv)
                simp only [LLBCVal.variant.sizeOf_spec]; omega
              have hmem_var := List.mem_of_find?_eq_some hvf
              exact hRec (.poly (vFields[i]'hi_f) subApps mConsts' subTrArgs) rFi
                (vs[i]'hv) af (Or.inl _hlt) htr_fi hnc_fi hres_fi
                (hCopy.step (.adtEnum hgp hrl htrs hadt hct hsem hbox_f huc_f hkind hmem_var hfid_mem))
                γt q (placeOffset p (vSized[i]'hf).1))

private theorem evalShrPlace_shrCopy_rec
    (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem) :
    ∀ (t : TyApp) (rty : ResolvedTy) (v_sh : LLBCVal) (af : Nat),
      TyApp.TraitRefsWf T pc.env.prog t →
      TyAppNoCycleStubs t →
      TyApp.resolve? T pc κ t false 64 = .ok rty →
      CopyApp κ t →
      ∀ (γt : LLBCThreadId) (q : Qp) (p : MrPlace),
        evalShrPlace κ (evalTyAppPreds κ) t γt q p v_sh af ⊢@{IProp GF}
          ∃ mv, ⌜v_sh.isNonLoanNonBot⌝ ∗
            live_place_pts T pc.env p (.own q) mv rty.ty ∗
            (live_place_pts T pc.env p (.own q) mv rty.ty -∗
              evalShrPlace κ (evalTyAppPreds κ) t γt q p v_sh af) ∗
            concretizesApp κ t v_sh mv af ∗
            evalOwnNoAddr κ (evalTyAppPreds κ) t γt v_sh af
  | .base i, rty, v_sh, af, _, _, hres, hCopy, γt, q, p => by
    unfold TyApp.resolve? at hres
    cases hi : κ.tyArgs[i]? with
    | none => rw [hi] at hres; simp [throw, throwThe, MonadExceptOf.throw] at hres
    | some I =>
      rw [hi] at hres; dsimp only at hres
      split at hres
      · simp [throw, throwThe, MonadExceptOf.throw] at hres
      · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hres; subst hres
        unfold evalShrPlace concretizesApp evalOwnNoAddr; rw [hi]
        exact (hCopy.here I hi).2 γt q p v_sh
  | .assoc c a, rty, v_sh, af, _, _, hres, hCopy, γt, q, p => by
    unfold TyApp.resolve? at hres
    cases hc : κ.traitArgs[c]?.bind (·.assocSem a) with
    | none => rw [hc] at hres; simp [throw, throwThe, MonadExceptOf.throw] at hres
    | some I =>
      rw [hc] at hres; dsimp only at hres
      split at hres
      · simp [throw, throwThe, MonadExceptOf.throw] at hres
      · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hres; subst hres
        unfold evalShrPlace concretizesApp evalOwnNoAddr; rw [hc]
        exact (hCopy.here I hc).2 γt q p v_sh
  | .poly id tyApps cArgs trArgs, rty, v_sh, af, htr, hnc, hres, hCopy, γt, q, p =>
    evalShrPlace_shrCopy_poly hFuel κ true id tyApps cArgs trArgs rty v_sh af htr hnc hres hCopy γt q p
      (fun t' rty' v' af' _hlt htr' hnc' hres' hC γt' q' p' =>
        evalShrPlace_shrCopy_rec hFuel κ t' rty' v' af' htr' hnc' hres' hC γt' q' p')
  | .polyNoTrees id tyApps cArgs trArgs, rty, v_sh, af, htr, hnc, hres, hCopy, γt, q, p =>
    evalShrPlace_shrCopy_poly hFuel κ false id tyApps cArgs trArgs rty v_sh af htr hnc hres hCopy γt q p
      (fun t' rty' v' af' _hlt htr' hnc' hres' hC γt' q' p' =>
        evalShrPlace_shrCopy_rec hFuel κ t' rty' v' af' htr' hnc' hres' hC γt' q' p')
  termination_by t _ v_sh af _ _ _ _ _ _ _ => (sizeOf v_sh, af, sizeOf t)
  decreasing_by
    all_goals
      rcases _hlt with h1 | ⟨rfl, h2⟩ | ⟨rfl, rfl, h3⟩
      · exact Prod.Lex.left _ _ h1
      · exact Prod.Lex.right _ (Prod.Lex.left _ _ h2)
      · exact Prod.Lex.right _ (Prod.Lex.right _ h3)

/-- Every `CopyApp κ t` satisfies shared-copy extraction including `⌜v_sh.isNonLoanNonBot⌝`. -/
theorem CopyApp.isShrCopyApp_nonLoanNonBot (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem) {t : TyApp} {rty : ResolvedTy}
    (htr : TyApp.TraitRefsWf T pc.env.prog t)
    (hnc : TyAppNoCycleStubs t)
    (hres : TyApp.resolve? T pc κ t false 64 = .ok rty)
    (hCopy : CopyApp κ t) :
    ∀ (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v_sh : LLBCVal),
      (evalTyAppPreds κ t).shrPlace γt q p v_sh ⊢@{IProp GF}
        ∃ mv, ⌜v_sh.isNonLoanNonBot⌝ ∗
          live_place_pts T pc.env p (.own q) mv rty.ty ∗
          (live_place_pts T pc.env p (.own q) mv rty.ty -∗
            (evalTyAppPreds κ t).shrPlace γt q p v_sh) ∗
          concretizesApp κ t v_sh mv 64 ∗
          (evalTyAppPreds κ t).ownNoAddr γt v_sh := by
  intro γt q p v_sh
  rw [evalTyAppPreds_shrPlace, evalTyAppPreds_ownNoAddr]
  exact evalShrPlace_shrCopy_rec hFuel κ t rty v_sh 64 htr hnc hres hCopy γt q p

/-- Every `CopyApp κ t` satisfies `IsShrCopyApp κ t rty` (given `BundleFuelStable`,
    `TyApp.TraitRefsWf`, and `TyAppNoCycleStubs` for `t`). -/
theorem CopyApp.isShrCopyApp (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem) {t : TyApp} {rty : ResolvedTy}
    (htr : TyApp.TraitRefsWf T pc.env.prog t)
    (hnc : TyAppNoCycleStubs t)
    (hres : TyApp.resolve? T pc κ t false 64 = .ok rty)
    (hCopy : CopyApp κ t) :
    IsShrCopyApp κ t rty := by
  intro γt q p v_sh
  iintro H
  icases hCopy.isShrCopyApp_nonLoanNonBot hFuel κ htr hnc hres γt q p v_sh $$ H with
    ⟨%mv, _, Hpts, Hw, Hc, Hna⟩
  iexists mv; iframe Hpts Hw Hc Hna

/-- Every `CopyPoly κ pty` satisfies `IsShrCopyPoly κ pty rty` (given `BundleFuelStable`). -/
theorem CopyPoly.isShrCopyPoly (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem) {pty : PolyTyId} {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hCopy : CopyPoly κ pty) :
    IsShrCopyPoly κ pty rty :=
  hCopy.isShrCopyApp hFuel κ (TyApp.traitRefsWf_ofPoly κ pty)
    (tyAppNoCycleStubs_ofPoly κ pty)
    (by rw [TyApp.resolve?_ofPoly pc κ pty]; exact hres)

/-- Bridge from `CopyApp κ t` to `IsCopyInterp` on `evalTyAppSem` (for generic `T: Copy`
    call-site instantiation). -/
theorem CopyApp.isCopyInterp_evalTyAppSem
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem)
    {t : TyApp} {rty : ResolvedTy}
    (htr : TyApp.TraitRefsWf T pc.env.prog t)
    (hnc : TyAppNoCycleStubs t)
    (hres : TyApp.resolve? T pc κ t false 64 = .ok rty)
    (hShareable : ShareableApp κ t)
    (hCopy : CopyApp κ t) :
    IsCopyInterp (evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ htr hnc hres hShareable) :=
  hCopy.isCopyApp κ

/-- Bridge from `CopyApp κ t` to `IsShrCopyInterp` on `evalTyAppSem` (for generic `T: Copy`
    call-site instantiation). -/
theorem CopyApp.isShrCopyInterp_evalTyAppSem
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem)
    {t : TyApp} {rty : ResolvedTy}
    (htr : TyApp.TraitRefsWf T pc.env.prog t)
    (hnc : TyAppNoCycleStubs t)
    (hres : TyApp.resolve? T pc κ t false 64 = .ok rty)
    (hShareable : ShareableApp κ t)
    (hCopy : CopyApp κ t) :
    IsShrCopyInterp pc (evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ htr hnc hres hShareable) := by
  intro γt q p v_sh
  simpa [evalTyAppSem_resolvedTy, evalTyAppSem_concretizes, evalTyAppSem_ownNoAddr,
    evalTyAppSem_shrPlace] using
    hCopy.isShrCopyApp_nonLoanNonBot hFuel κ htr hnc hres γt q p v_sh

/-- Bridge from `CopyPoly κ pty` to `IsCopyInterp` on `evalPolyTySem`. -/
theorem CopyPoly.isCopyInterp_evalPolyTySem
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem)
    {pty : PolyTyId} {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hShareable : ShareablePoly κ pty)
    (hCopy : CopyPoly κ pty) :
    IsCopyInterp (evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ hres hShareable) :=
  CopyApp.isCopyInterp_evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ
    (TyApp.traitRefsWf_ofPoly κ pty)
    (tyAppNoCycleStubs_ofPoly κ pty)
    ((TyApp.resolve?_ofPoly pc κ pty false 64).trans hres)
    hShareable hCopy

/-- Bridge from `CopyPoly κ pty` to `IsShrCopyInterp` on `evalPolyTySem`. -/
theorem CopyPoly.isShrCopyInterp_evalPolyTySem
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem)
    {pty : PolyTyId} {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hShareable : ShareablePoly κ pty)
    (hCopy : CopyPoly κ pty) :
    IsShrCopyInterp pc (evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ hres hShareable) :=
  CopyApp.isShrCopyInterp_evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ
    (TyApp.traitRefsWf_ofPoly κ pty)
    (tyAppNoCycleStubs_ofPoly κ pty)
    ((TyApp.resolve?_ofPoly pc κ pty false 64).trans hres)
    hShareable hCopy

/-! #### Zero-Boilerplate Primitive & Shared-Reference `IsCopyApp` / `IsShrCopyApp` Corollaries -/

/-- Syntactic predicate recognizing primitive & `&T` `Copy` types (`isCopyApp_prim`,
    `isShrCopyApp_prim`). -/
def isCopyPrimDef : PolyTyDef → Prop
  | .Int _ | .Bool | .Char | .RawByte | .FnDef | .FnPtr | .RawPtr _ | .DynMetadata _
  | .VTablePtr _ | .Never | .PtrMetadata _ | .Ref .Immutable _ => True
  | _ => False

/-- Direct `IsCopyApp` for primitive, `&T`, `Never`, and `PtrMetadata` types (`polyWith nst`)
    without requiring `BundleFuelStable` or `CopyApp`. -/
theorem isCopyApp_prim_polyWith (κ : InstCtx T GF pc sem) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {pty : PolyTyDef}
    (hgp : getPolyTy? pc.bundle id = .ok pty)
    (hprim : isCopyPrimDef pty) :
    IsCopyApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) := by
  intro γt v
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_polyWith]; unfold evalOwnNoAddrPoly
  cases TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 <;>
    try (iintro %hf; cases hf)
  cases TyApp.resolveList? T pc κ tyApps true 64 <;> try (iintro %hf; cases hf)
  cases TyApp.resolveTraitArgs? T pc κ trArgs <;> try (iintro %hf; cases hf)
  rw [hgp]; dsimp only
  split
  · rename_i P heq_ol
    split at heq_ol <;> cases heq_ol <;> (iintro %hf; cases hf)
  · try dsimp only
    cases pty with
    | Int _ | Bool | Char | RawByte | FnDef | FnPtr | RawPtr _ | DynMetadata _
    | VTablePtr _ | Never | PtrMetadata _ =>
      dsimp only; iintro #H; isplitr <;> iexact H
    | Ref mutbl _ =>
      cases mutbl with
      | Mutable => contradiction
      | Immutable => dsimp only; iintro #H; isplitr <;> iexact H
    | _ => contradiction

/-- Direct `IsCopyApp` for primitive, `&T`, `Never`, and `PtrMetadata` types without
    requiring `BundleFuelStable` or `CopyApp`. -/
theorem isCopyApp_prim (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {pty : PolyTyDef}
    (hgp : getPolyTy? pc.bundle id = .ok pty)
    (hprim : isCopyPrimDef pty) :
    IsCopyApp κ (.poly id tyApps cArgs trArgs) :=
  isCopyApp_prim_polyWith κ true hgp hprim

/-- Direct `IsShrCopyApp` for primitive `&T`, `Int`, `Bool`, `Char`, `RawByte`, `FnDef`, `FnPtr`,
    `RawPtr`, `DynMetadata`, `VTablePtr`, `Never`, and `PtrMetadata` (`polyWith nst`) without
    `BundleFuelStable`. -/
theorem isShrCopyApp_prim_polyWith (κ : InstCtx T GF pc sem) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {pty : PolyTyDef}
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok pty)
    (hprim : isCopyPrimDef pty) :
    IsShrCopyApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) rty := by
  intro γt q p v_sh
  rw [evalTyAppPreds_shrPlace, evalTyAppPreds_ownNoAddr]
  cases pty with
  | Int it =>
    simp only [evalShrPlace_polyWith, concretizesApp_polyWith, evalOwnNoAddr_polyWith]
    unfold evalShrPlacePoly concretizesPolyApp evalOwnNoAddrPoly
    rw [hres, hrl, htrs, hgp]; dsimp only
    iintro ⟨%n, ⟨%hv_eq, %hn⟩, Hpts⟩
    subst hv_eq; dsimp only
    iexists (.Int n); isplitl [Hpts]; · iexact Hpts
    isplitr
    · iintro Hpts'; iexists n; isplitr; · ipureintro; exact ⟨rfl, hn⟩
      · iexact Hpts'
    isplitr
    · iexists n; ipureintro; exact ⟨rfl, rfl, hn⟩
    · iexists n; ipureintro; exact ⟨rfl, hn⟩
  | Bool =>
    simp only [evalShrPlace_polyWith, concretizesApp_polyWith, evalOwnNoAddr_polyWith]
    unfold evalShrPlacePoly concretizesPolyApp evalOwnNoAddrPoly
    rw [hres, hrl, htrs, hgp]; dsimp only
    iintro ⟨%b, %hb, Hpts⟩
    subst hb; dsimp only
    iexists (.Bool b); isplitl [Hpts]; · iexact Hpts
    isplitr
    · iintro Hpts'; iexists b; isplitr; · ipureintro; rfl
      · iexact Hpts'
    isplitr
    · iexists b; ipureintro; exact ⟨rfl, rfl⟩
    · iexists b; ipureintro; rfl
  | Char =>
    simp only [evalShrPlace_polyWith, concretizesApp_polyWith, evalOwnNoAddr_polyWith]
    unfold evalShrPlacePoly concretizesPolyApp evalOwnNoAddrPoly
    rw [hres, hrl, htrs, hgp]; dsimp only
    iintro ⟨%c, ⟨%hv_eq, %hc⟩, Hpts⟩
    subst hv_eq; dsimp only
    iexists (.Int (Int.ofNat c.toNat)); isplitl [Hpts]; · iexact Hpts
    isplitr
    · iintro Hpts'; iexists c; isplitr; · ipureintro; exact ⟨rfl, hc⟩
      · iexact Hpts'
    isplitr
    · iexists c; ipureintro; exact ⟨rfl, rfl, hc⟩
    · iexists c; ipureintro; exact ⟨rfl, hc⟩
  | RawByte =>
    simp only [evalShrPlace_polyWith, concretizesApp_polyWith, evalOwnNoAddr_polyWith]
    unfold evalShrPlacePoly concretizesPolyApp evalOwnNoAddrPoly
    rw [hres, hrl, htrs, hgp]; dsimp only
    iintro ⟨%b, %hb, Hpts⟩
    subst hb; dsimp only
    iexists (.Union [[b]]); isplitl [Hpts]; · iexact Hpts
    isplitr
    · iintro Hpts'; iexists b; isplitr; · ipureintro; rfl
      · iexact Hpts'
    isplitr
    · iexists b; ipureintro; exact ⟨rfl, rfl⟩
    · iexists b; ipureintro; rfl
  | FnDef =>
    simp only [evalShrPlace_polyWith, concretizesApp_polyWith, evalOwnNoAddr_polyWith]
    unfold evalShrPlacePoly concretizesPolyApp evalOwnNoAddrPoly
    rw [hres, hrl, htrs, hgp]; dsimp only
    iintro ⟨%hv, Hpts⟩
    subst hv; dsimp only
    iexists (.Tuple []); isplitl [Hpts]; · iexact Hpts
    isplitr
    · iintro Hpts'; isplitr; · ipureintro; rfl
      · iexact Hpts'
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    · ipureintro; rfl
  | FnPtr =>
    simp only [evalShrPlace_polyWith, concretizesApp_polyWith, evalOwnNoAddr_polyWith]
    unfold evalShrPlacePoly concretizesPolyApp evalOwnNoAddrPoly
    rw [hres, hrl, htrs, hgp]; dsimp only
    iintro ⟨%ptr, %hp, Hpts⟩
    subst hp; dsimp only
    icases live_place_pts_extract_valid pc.env p (.own q) (.Ptr (ptr.widen none)) rty.ty $$ Hpts with ⟨Hpts, #Hval⟩
    iexists (.Ptr (ptr.widen none)); isplitl [Hpts]; · iexact Hpts
    isplitr
    · iintro Hpts'; iexists ptr; isplitr; · ipureintro; rfl
      · iexact Hpts'
    isplitr
    · iexists ptr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      · iexact Hval
    · iexists ptr; isplitr; · ipureintro; rfl
      · iexact Hval
  | RawPtr _ | DynMetadata _ | VTablePtr _ =>
    simp only [evalShrPlace_polyWith, concretizesApp_polyWith, evalOwnNoAddr_polyWith]
    unfold evalShrPlacePoly concretizesPolyApp evalOwnNoAddrPoly
    rw [hres, hrl, htrs, hgp]; dsimp only
    iintro ⟨%ptr, %hp, Hpts⟩
    subst hp; dsimp only
    icases live_place_pts_extract_valid pc.env p (.own q) (.Ptr ptr) rty.ty $$ Hpts with ⟨Hpts, #Hval⟩
    iexists (.Ptr ptr); isplitl [Hpts]; · iexact Hpts
    isplitr
    · iintro Hpts'; iexists ptr; isplitr; · ipureintro; rfl
      · iexact Hpts'
    isplitr
    · iexists ptr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      · iexact Hval
    · iexists ptr; isplitr; · ipureintro; rfl
      · iexact Hval
  | Never =>
    rw [evalShrPlace_polyWith]; unfold evalShrPlacePoly
    rw [hres, hrl, htrs, hgp]; dsimp only; iintro %hf; cases hf
  | PtrMetadata _ =>
    rw [evalShrPlace_polyWith]; unfold evalShrPlacePoly
    rw [hres, hrl, htrs, hgp]; dsimp only
    iintro ⟨%mv, Hpts, #Hc⟩
    have Hbot : ∀ v', (match v' with | .bot | .loanMut _ | .loanShr _ _ => True | _ => False) →
        concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v' mv 64 ⊢@{IProp GF} iprop(⌜False⌝) := by
      intro v' hv'; rw [concretizesApp_polyWith]; unfold concretizesPolyApp
      rw [hres, hrl, htrs, hgp]; dsimp only
      cases rty.ty with
      | Tuple _ _ _ => iintro ⟨%h, _⟩; rw [h] at hv'; cases hv'
      | Int _ => iintro ⟨%_, ⟨%h, _⟩⟩; rw [h] at hv'; cases hv'
      | Ptr _ => iintro ⟨%_, ⟨%h, _⟩, _⟩; rw [h] at hv'; cases hv'
      | PatternedPrim innerTy _ =>
        cases innerTy with
        | Ptr _ => iintro ⟨%_, ⟨%h, _⟩, _⟩; rw [h] at hv'; cases hv'
        | _ => exact .rfl
      | _ => exact .rfl
    cases v_sh with
    | bot => iexfalso; iapply (Hbot .bot trivial); iexact Hc
    | loanMut ℓ => iexfalso; iapply (Hbot (.loanMut ℓ) trivial); iexact Hc
    | loanShr ℓ sh => iexfalso; iapply (Hbot (.loanShr ℓ sh) trivial); iexact Hc
    | _ =>
      iexists mv; isplitl [Hpts]; · iexact Hpts
      isplitr
      · iintro Hpts'; iexists mv; iframe Hpts' Hc
      isplitr; · iexact Hc
      · rw [evalOwnNoAddr_polyWith]; unfold evalOwnNoAddrPoly
        rw [hres, hrl, htrs, hgp]; iexists mv; iexact Hc
  | Ref mutbl _ =>
    cases mutbl with
    | Mutable => cases hprim
    | Immutable =>
      simp only [evalShrPlace_polyWith, concretizesApp_polyWith, evalOwnNoAddr_polyWith]
      unfold evalShrPlacePoly concretizesPolyApp evalOwnNoAddrPoly
      rw [hres, hrl, htrs, hgp]; dsimp only
      iintro ⟨%ℓ, %p', %hv, Hpts, #Haddr⟩
      subst hv; dsimp only
      icases live_place_pts_extract_valid pc.env p (.own q) (.Ptr p'.ptr) rty.ty $$ Hpts with ⟨Hpts, #Hval⟩
      iexists (.Ptr p'.ptr); isplitl [Hpts]; · iexact Hpts
      isplitr
      · iintro Hpts'; iexists ℓ, p'; isplitr; · ipureintro; rfl
        · iframe Hpts' Haddr
      isplitr
      · iexists ℓ, p'; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
        · iframe Haddr Hval
      · iexists ℓ; ipureintro; rfl
  | _ => cases hprim

/-- Direct `IsShrCopyApp` for primitive `&T`, `Int`, `Bool`, `Char`, `RawByte`, `FnDef`, `FnPtr`,
    `RawPtr`, `DynMetadata`, `VTablePtr`, `Never`, and `PtrMetadata` without `BundleFuelStable`. -/
theorem isShrCopyApp_prim (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {pty : PolyTyDef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok pty)
    (hprim : isCopyPrimDef pty) :
    IsShrCopyApp κ (.poly id tyApps cArgs trArgs) rty :=
  isShrCopyApp_prim_polyWith κ true hres hrl htrs hgp hprim

end CopyProofs


instance instPersistentConcretizesPoly {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (pty : PolyTyId) (v : LLBCVal) (mv : MrValue) :
    Persistent (PROP := IProp GF) (concretizesPoly κ pty v mv) := by
  unfold concretizesPoly; infer_instance

end LLBC
