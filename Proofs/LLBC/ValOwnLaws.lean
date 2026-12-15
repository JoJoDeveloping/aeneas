import Proofs.LLBC.ValOwnFix

/-!
# Structural Laws & Ownership-Bridge Helpers (`LLBC/ValOwnLaws.lean`)

Companion module to `LLBC/ValOwnFix.lean` providing:
1. **Section 1**: Fractional shared ownership (`evalTyAppPreds_shrPlace_fractional`,
   `shrValPlace_fractional`, and `Fractional` / `AsFractional` instances).
2. **Section 2**: `SemAdtEntryOwnValWf`, `SemCtxOwnValWf`, and list/array/tuple/enum
   place-to-value splitting helpers consumed by `LLBC/ValOwnPlaceIff.lean` (while
   0-step `InstCtx` substitution lives in `LLBC/ValOwnSubst.lean`).
-/

namespace LLBC

local stepindex Nat

open Iris Iris.BI Iris.ProofMode Specr MiniRust MiniRust.Poly MiniRust.Iris

/-! ## Section 1: Fractional Shared Ownership (`shrValPlace_fractional`) -/

section ShrPlaceFractional

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

omit [LLBCBaseGS GF] in
private theorem fractional_false :
    Fractional (PROP := IProp GF) (fun _ => iprop(⌜False⌝)) := by
  constructor
  intro _ _
  isplit
  · iintro %h; cases h
  · iintro ⟨%h, _⟩; ipureintro; exact h

omit [LLBCBaseGS GF] in
private theorem fractional_later {Φ : Qp → IProp GF} (h : Fractional Φ) :
    Fractional (PROP := IProp GF) (fun q => iprop(▷ Φ q)) := by
  constructor
  intro q₁ q₂
  exact (later_congr (h.fractional q₁ q₂)).trans later_sep

omit [LLBCBaseGS GF] in
private theorem fractional_persistent_sep_live_place_pts_exists
    (p : MrPlace) (ty : Ty) (P : MrValue → IProp GF)
    [∀ mv, Persistent (PROP := IProp GF) (P mv)] :
    Fractional (PROP := IProp GF)
      (fun q => iprop(∃ mv : MrValue, live_place_pts T pc.env p (.own q) mv ty ∗ P mv)) := by
  constructor
  intro q₁ q₂
  isplit
  · iintro ⟨%mv, Hpts, #HP⟩
    ihave ⟨H1, H2⟩ := (live_place_pts_split_iff pc.env p q₁ q₂ mv ty).mp $$ Hpts
    isplitl [H1]
    · iexists mv; iframe H1; iexact HP
    · iexists mv; iframe H2; iexact HP
  · iintro ⟨⟨%mv₁, H1, #HP1⟩, ⟨%mv₂, H2, _⟩⟩
    ihave %heq := live_place_pts_agree pc.env p (.own q₁) (.own q₂) mv₁ mv₂ ty $$ H1 H2
    subst heq
    iexists mv₁
    isplitl [H1 H2]
    · iapply (live_place_pts_split_iff pc.env p q₁ q₂ mv₁ ty).mpr
      iframe H1 H2
    · iexact HP1

omit [Target T] [LLBCBaseGS GF] in
private theorem fractional_gap_slices
    (id : AllocId) (off : Offset) :
    ∀ (gs : List (Offset × Size)),
      Fractional (PROP := IProp GF) (fun q =>
        [∗list] g ∈ gs,
          iprop(∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q) padBs))
  | [] => by
    constructor; intro _ _
    isplit <;> iintro _
    · isplitl [] <;> (iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | g :: gs => by
    have ih := fractional_gap_slices id off gs
    constructor
    intro q₁ q₂
    isplit
    · iintro H
      icases BigSepL.bigSepL_cons.mp $$ H with ⟨⟨%padBs, %hlen, Hsl⟩, Hrest⟩
      icases (live_slice_pts_split id ⟨off.bytesNat + g.1.bytesNat⟩ q₁ q₂ padBs).mp $$ Hsl with
        ⟨Hs1, Hs2⟩
      icases (ih.fractional q₁ q₂).mp $$ Hrest with ⟨Hr1, Hr2⟩
      isplitl [Hs1 Hr1]
      · iapply BigSepL.bigSepL_cons.mpr
        isplitl [Hs1]; · iexists padBs; isplitr; · { ipureintro; exact hlen }; iexact Hs1
        · iexact Hr1
      · iapply BigSepL.bigSepL_cons.mpr
        isplitl [Hs2]; · iexists padBs; isplitr; · { ipureintro; exact hlen }; iexact Hs2
        · iexact Hr2
    · iintro ⟨H1, H2⟩
      icases BigSepL.bigSepL_cons.mp $$ H1 with ⟨⟨%pad1, %hlen1, Hs1⟩, Hr1⟩
      icases BigSepL.bigSepL_cons.mp $$ H2 with ⟨⟨%pad2, %hlen2, Hs2⟩, Hr2⟩
      ihave %heq := live_slice_pts_agree id ⟨off.bytesNat + g.1.bytesNat⟩
        (.own q₁) (.own q₂) pad1 pad2 (hlen1.trans hlen2.symm) $$ Hs1 Hs2
      subst heq
      iapply BigSepL.bigSepL_cons.mpr
      isplitl [Hs1 Hs2]
      · iexists pad1
        isplitr; · { ipureintro; exact hlen1 }
        iapply (live_slice_pts_split id ⟨off.bytesNat + g.1.bytesNat⟩ q₁ q₂ pad1).mpr
        iframe Hs1 Hs2
      · iapply (ih.fractional q₁ q₂).mpr
        iframe Hr1 Hr2

omit [LLBCBaseGS GF] in
private theorem fractional_tagger_slices
    (id : AllocId) (off : Offset) :
    ∀ (es : List (Offset × (IntType × Int))),
      Fractional (PROP := IProp GF) (fun q =>
        [∗list] e ∈ es,
          iprop(∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own q) tagBs))
  | [] => by
    constructor; intro _ _
    isplit <;> iintro _
    · isplitl [] <;> (iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | e :: es => by
    have ih := fractional_tagger_slices id off es
    constructor
    intro q₁ q₂
    isplit
    · iintro H
      icases BigSepL.bigSepL_cons.mp $$ H with ⟨⟨%tagBs, %hchk, Hsl⟩, Hrest⟩
      icases (live_slice_pts_split id ⟨off.bytesNat + e.1.bytesNat⟩ q₁ q₂ tagBs).mp $$ Hsl with
        ⟨Hs1, Hs2⟩
      icases (ih.fractional q₁ q₂).mp $$ Hrest with ⟨Hr1, Hr2⟩
      isplitl [Hs1 Hr1]
      · iapply BigSepL.bigSepL_cons.mpr
        isplitl [Hs1]; · iexists tagBs; isplitr; · { ipureintro; exact hchk }; iexact Hs1
        · iexact Hr1
      · iapply BigSepL.bigSepL_cons.mpr
        isplitl [Hs2]; · iexists tagBs; isplitr; · { ipureintro; exact hchk }; iexact Hs2
        · iexact Hr2
    · iintro ⟨H1, H2⟩
      icases BigSepL.bigSepL_cons.mp $$ H1 with ⟨⟨%tag1, %hchk1, Hs1⟩, Hr1⟩
      icases BigSepL.bigSepL_cons.mp $$ H2 with ⟨⟨%tag2, %hchk2, Hs2⟩, Hr2⟩
      ihave %heq := live_slice_pts_agree id ⟨off.bytesNat + e.1.bytesNat⟩
        (.own q₁) (.own q₂) tag1 tag2 (hchk1.1.trans hchk2.1.symm) $$ Hs1 Hs2
      subst heq
      iapply BigSepL.bigSepL_cons.mpr
      isplitl [Hs1 Hs2]
      · iexists tag1
        isplitr; · { ipureintro; exact hchk1 }
        iapply (live_slice_pts_split id ⟨off.bytesNat + e.1.bytesNat⟩ q₁ q₂ tag1).mpr
        iframe Hs1 Hs2
      · iapply (ih.fractional q₁ q₂).mpr
        iframe Hr1 Hr2

private theorem fractional_evalShrPlaceArrayElems
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (elemApp : TyApp) (p : MrPlace) (elemSz : Size) (γt : LLBCThreadId)
    {aliasFuel : Nat} :
    ∀ (idx : Nat) (vs : List LLBCVal),
      (∀ w ∈ vs, ∀ i : Nat,
        Fractional (PROP := IProp GF)
          (fun q => evalShrPlace κ Φ elemApp γt q (placeOffset p ⟨i * elemSz.raw⟩) w aliasFuel)) →
      Fractional (PROP := IProp GF)
        (fun q => evalShrPlaceArrayElems κ Φ elemApp q p elemSz idx γt vs aliasFuel)
  | _, [], _ => by
    constructor; intro _ _; unfold evalShrPlaceArrayElems
    isplit <;> iintro _
    · isplitl [] <;> itrivial
    · itrivial
  | idx, w :: ws, hrec => by
    have hfw := hrec w (by simp) idx
    have hfws := fractional_evalShrPlaceArrayElems κ Φ elemApp p elemSz γt (idx + 1) ws
      (fun u hu i => hrec u (List.mem_cons_of_mem _ hu) i)
    constructor; intro q₁ q₂
    conv => lhs; unfold evalShrPlaceArrayElems
    conv => rhs; arg 1; unfold evalShrPlaceArrayElems
    conv => rhs; arg 2; unfold evalShrPlaceArrayElems
    isplit
    · iintro ⟨Hw, Hws⟩
      icases (hfw.fractional q₁ q₂).mp $$ Hw with ⟨Hw1, Hw2⟩
      icases (hfws.fractional q₁ q₂).mp $$ Hws with ⟨Hws1, Hws2⟩
      isplitl [Hw1 Hws1]
      · iframe Hw1 Hws1
      · iframe Hw2 Hws2
    · iintro ⟨⟨Hw1, Hws1⟩, ⟨Hw2, Hws2⟩⟩
      isplitl [Hw1 Hw2]
      · iapply (hfw.fractional q₁ q₂).mpr; iframe Hw1 Hw2
      · iapply (hfws.fractional q₁ q₂).mpr; iframe Hws1 Hws2

private theorem fractional_evalShrPlaceFieldList
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (p : MrPlace) (γt : LLBCThreadId) {aliasFuel : Nat} :
    ∀ (ts : List TyApp) (fs : List (Offset × Ty)) (vs : List LLBCVal),
      (∀ t ∈ ts, ∀ (f : Offset × Ty) (w : LLBCVal), w ∈ vs →
        Fractional (PROP := IProp GF)
          (fun q => evalShrPlace κ Φ t γt q (placeOffset p f.1) w aliasFuel)) →
      Fractional (PROP := IProp GF)
        (fun q => evalShrPlaceFieldList κ Φ ts q p fs γt vs aliasFuel)
  | [], [], [], _ => by
    constructor; intro _ _; unfold evalShrPlaceFieldList
    isplit <;> iintro _
    · isplitl [] <;> itrivial
    · itrivial
  | t :: ts, f :: fs, w :: ws, hrec => by
    have hfw := hrec t (by simp) f w (by simp)
    have hfws := fractional_evalShrPlaceFieldList κ Φ p γt ts fs ws
      (fun t' ht' f' w' hw' => hrec t' (List.mem_cons_of_mem _ ht') f' w' (List.mem_cons_of_mem _ hw'))
    constructor; intro q₁ q₂
    conv => lhs; unfold evalShrPlaceFieldList
    conv => rhs; arg 1; unfold evalShrPlaceFieldList
    conv => rhs; arg 2; unfold evalShrPlaceFieldList
    isplit
    · iintro ⟨Hw, Hws⟩
      icases (hfw.fractional q₁ q₂).mp $$ Hw with ⟨Hw1, Hw2⟩
      icases (hfws.fractional q₁ q₂).mp $$ Hws with ⟨Hws1, Hws2⟩
      isplitl [Hw1 Hws1]
      · iframe Hw1 Hws1
      · iframe Hw2 Hws2
    · iintro ⟨⟨Hw1, Hws1⟩, ⟨Hw2, Hws2⟩⟩
      isplitl [Hw1 Hw2]
      · iapply (hfw.fractional q₁ q₂).mpr; iframe Hw1 Hw2
      · iapply (hfws.fractional q₁ q₂).mpr; iframe Hws1 Hws2
  | [], _ :: _, _, _ => by unfold evalShrPlaceFieldList; exact fractional_false
  | _ :: _, [], _, _ => by unfold evalShrPlaceFieldList; exact fractional_false
  | [], [], _ :: _, _ => by unfold evalShrPlaceFieldList; exact fractional_false
  | _ :: _, _ :: _, [], _ => by unfold evalShrPlaceFieldList; exact fractional_false

theorem match_adtKind_nonAlias {α : Type _} (k : PolyAdtKind)
    (A : PolyTyId → α) (B : α) :
    (∀ inner, k ≠ .Alias inner) →
    (match k with | .Alias inner => A inner | _ => B) = B := by
  intro hne
  cases k with
  | Alias inner => exact False.elim (hne inner rfl)
  | Struct _ | Enum _ | Union _ | Opaque => rfl

private theorem fractional_box_shrPlace
    (κ : InstCtx T GF pc sem)
    (Φ : TyApp → SemTyPreds GF)
    (innerApp : TyApp) (γt : LLBCThreadId) (p p' : MrPlace) (inner_v : LLBCVal) (rtyTy : Ty)
    (hinner : Fractional (PROP := IProp GF) (fun q => evalShrPlace κ Φ innerApp γt q p' inner_v 64)) :
    Fractional (PROP := IProp GF) (fun q =>
      iprop(∃ (id : AllocId) (sz : Size) (al : Align),
        ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
          p'.ptr.metadata = none ∧
          p'.aligned = true ∧
          0 < p'.ptr.thin_pointer.addr ∧
          al.isAligned p'.ptr.thin_pointer.addr = true ∧
          (match TyApp.resolve? T pc κ innerApp false 64 with
           | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
           | .error _ => False)⌝ ∗
        live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rtyTy ∗
        alloc_info (T := T) id .Heap p'.ptr.thin_pointer.addr sz al ∗
        (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own q) else emp) ∗
        evalShrPlace κ Φ innerApp γt q p' inner_v 64)) := by
  constructor; intro q₁ q₂; isplit
  · iintro ⟨%id, %sz, %al, %hp, Hpts, #Hinfo, Hal, Hin⟩
    ihave ⟨Hp1, Hp2⟩ := (live_place_pts_split_iff pc.env p q₁ q₂ (.Ptr p'.ptr) rtyTy).mp $$ Hpts
    have hal_split : (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own (q₁ + q₂)) else emp) ⊢@{IProp GF}
        (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own q₁) else emp) ∗
        (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own q₂) else emp) := by
      split
      · exact (alloc_alive_split id .Heap sz q₁ q₂).mp
      · iintro _; isplitl [] <;> itrivial
    ihave ⟨Ha1, Ha2⟩ := hal_split $$ Hal
    icases (hinner.fractional q₁ q₂).mp $$ Hin with ⟨Hi1, Hi2⟩
    isplitl [Hp1 Ha1 Hi1]
    · iexists id, sz, al; isplitr; · { ipureintro; exact hp }
      iframe Hp1 Hinfo Ha1 Hi1
    · iexists id, sz, al; isplitr; · { ipureintro; exact hp }
      iframe Hp2 Hinfo Ha2 Hi2
  · iintro ⟨⟨%id₁, %sz₁, %al₁, %hp1, Hp1, #Hi1, Ha1, Hin1⟩,
            ⟨%id₂, %sz₂, %al₂, %hp2, Hp2, _, Ha2, Hin2⟩⟩
    have hid : id₁ = id₂ := by
      have h1 := hp1.1; have h2 := hp2.1; rw [h1] at h2; cases h2; rfl
    subst hid
    have hszal : sz₁ = sz₂ ∧ al₁ = al₂ := by
      have h1 := hp1.2.2.2.2.2
      have h2 := hp2.2.2.2.2.2
      cases hresI : TyApp.resolve? T pc κ innerApp false 64 with
      | error _ => rw [hresI] at h1; cases h1
      | ok irty =>
        rw [hresI] at h1 h2; dsimp only at h1 h2
        rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩
    rcases hszal with ⟨rfl, rfl⟩
    iexists id₁, sz₁, al₁
    isplitr; · { ipureintro; exact hp1 }
    isplitl [Hp1 Hp2]
    · iapply (live_place_pts_split_iff pc.env p q₁ q₂ (.Ptr p'.ptr) rtyTy).mpr
      iframe Hp1 Hp2
    isplitr; · iexact Hi1
    isplitl [Ha1 Ha2]
    · split
      · iapply (alloc_alive_split id₁ .Heap sz₁ q₁ q₂).mpr; iframe Ha1 Ha2
      · itrivial
    · iapply (hinner.fractional q₁ q₂).mpr
      iframe Hin1 Hin2

mutual
  private theorem evalShrPlacePoly_fractional
      (hSemWf : SemCtxPredsWf sem)
      (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF)
      (hΦ : ∀ t γt p v, Fractional (PROP := IProp GF) (fun q => (Φ t).shrPlace γt q p v))
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp))
      (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) :
      Fractional (PROP := IProp GF)
        (fun q => evalShrPlacePoly κ Φ nst id tyApps cArgs trArgs γt q p v aliasFuel) := by
    unfold evalShrPlacePoly
    cases TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ => dsimp only; exact fractional_false
    | ok rty =>
      cases TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => dsimp only; exact fractional_false
      | ok rTys =>
        cases TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => dsimp only; exact fractional_false
        | ok rTrs =>
          cases getPolyTy? pc.bundle id with
          | error _ => dsimp only; exact fractional_false
          | ok pty =>
            dsimp only
            cases pty with
          | Int it _ =>
            constructor; intro q₁ q₂; isplit
            · iintro ⟨%n, %hp, Hpts⟩
              ihave ⟨H1, H2⟩ := (live_place_pts_split_iff pc.env p q₁ q₂ (.Int n) rty.ty).mp $$ Hpts
              isplitl [H1]
              · iexists n; isplitr; · { ipureintro; exact hp }; iexact H1
              · iexists n; isplitr; · { ipureintro; exact hp }; iexact H2
            · iintro ⟨⟨%n₁, %hp1, H1⟩, ⟨%n₂, %hp2, H2⟩⟩
              have hn : n₁ = n₂ := by
                have h1 : v = .int n₁ := hp1.1; have h2 : v = .int n₂ := hp2.1
                rw [h1] at h2; cases h2; rfl
              subst hn
              iexists n₁; isplitr; · { ipureintro; exact hp1 }
              iapply (live_place_pts_split_iff pc.env p q₁ q₂ (.Int n₁) rty.ty).mpr
              iframe H1 H2
          | Bool =>
            constructor; intro q₁ q₂; isplit
            · iintro ⟨%b, %hp, Hpts⟩
              ihave ⟨H1, H2⟩ := (live_place_pts_split_iff pc.env p q₁ q₂ (.Bool b) rty.ty).mp $$ Hpts
              isplitl [H1]
              · iexists b; isplitr; · { ipureintro; exact hp }; iexact H1
              · iexists b; isplitr; · { ipureintro; exact hp }; iexact H2
            · iintro ⟨⟨%b₁, %hp1, H1⟩, ⟨%b₂, %hp2, H2⟩⟩
              have hb : b₁ = b₂ := by
                have h1 : v = .bool b₁ := hp1; have h2 : v = .bool b₂ := hp2
                rw [h1] at h2; cases h2; rfl
              subst hb
              iexists b₁; isplitr; · { ipureintro; exact hp1 }
              iapply (live_place_pts_split_iff pc.env p q₁ q₂ (.Bool b₁) rty.ty).mpr
              iframe H1 H2
          | Char =>
            constructor; intro q₁ q₂; isplit
            · iintro ⟨%c, %hp, Hpts⟩
              ihave ⟨H1, H2⟩ := (live_place_pts_split_iff pc.env p q₁ q₂
                (.Int (Int.ofNat c.toNat)) rty.ty).mp $$ Hpts
              isplitl [H1]
              · iexists c; isplitr; · { ipureintro; exact hp }; iexact H1
              · iexists c; isplitr; · { ipureintro; exact hp }; iexact H2
            · iintro ⟨⟨%c₁, %hp1, H1⟩, ⟨%c₂, %hp2, H2⟩⟩
              have hc : c₁ = c₂ := by
                have h1 : v = .char c₁ := hp1.1; have h2 : v = .char c₂ := hp2.1
                rw [h1] at h2; cases h2; rfl
              subst hc
              iexists c₁; isplitr; · { ipureintro; exact hp1 }
              iapply (live_place_pts_split_iff pc.env p q₁ q₂
                (.Int (Int.ofNat c₁.toNat)) rty.ty).mpr
              iframe H1 H2
          | RawByte =>
            constructor; intro q₁ q₂; isplit
            · iintro ⟨%b, %hp, Hpts⟩
              ihave ⟨H1, H2⟩ := (live_place_pts_split_iff pc.env p q₁ q₂
                (.Union [[b]]) rty.ty).mp $$ Hpts
              isplitl [H1]
              · iexists b; isplitr; · { ipureintro; exact hp }; iexact H1
              · iexists b; isplitr; · { ipureintro; exact hp }; iexact H2
            · iintro ⟨⟨%b₁, %hp1, H1⟩, ⟨%b₂, %hp2, H2⟩⟩
              have hb : b₁ = b₂ := by
                have h1 : v = .rawByte b₁ := hp1; have h2 : v = .rawByte b₂ := hp2
                rw [h1] at h2; cases h2; rfl
              subst hb
              iexists b₁; isplitr; · { ipureintro; exact hp1 }
              iapply (live_place_pts_split_iff pc.env p q₁ q₂ (.Union [[b₁]]) rty.ty).mpr
              iframe H1 H2
          | FnDef _ =>
            constructor; intro q₁ q₂; isplit
            · iintro ⟨%hp, Hpts⟩
              ihave ⟨H1, H2⟩ := (live_place_pts_split_iff pc.env p q₁ q₂ (.Tuple []) rty.ty).mp $$ Hpts
              isplitl [H1]
              · isplitr; · { ipureintro; exact hp }; iexact H1
              · isplitr; · { ipureintro; exact hp }; iexact H2
            · iintro ⟨⟨%hp1, H1⟩, ⟨_, H2⟩⟩
              isplitr; · { ipureintro; exact hp1 }
              iapply (live_place_pts_split_iff pc.env p q₁ q₂ (.Tuple []) rty.ty).mpr
              iframe H1 H2
          | FnPtr _ _ _ _ =>
            constructor; intro q₁ q₂; isplit
            · iintro ⟨%ptr, %hp, Hpts⟩
              ihave ⟨H1, H2⟩ := (live_place_pts_split_iff pc.env p q₁ q₂
                (.Ptr (ptr.widen none)) rty.ty).mp $$ Hpts
              isplitl [H1]
              · iexists ptr; isplitr; · { ipureintro; exact hp }; iexact H1
              · iexists ptr; isplitr; · { ipureintro; exact hp }; iexact H2
            · iintro ⟨⟨%ptr₁, %hp1, H1⟩, ⟨%ptr₂, %hp2, H2⟩⟩
              have hptr : ptr₁ = ptr₂ := by
                have h1 : v = .fnPtr ptr₁ := hp1; have h2 : v = .fnPtr ptr₂ := hp2
                rw [h1] at h2; cases h2; rfl
              subst hptr
              iexists ptr₁; isplitr; · { ipureintro; exact hp1 }
              iapply (live_place_pts_split_iff pc.env p q₁ q₂
                (.Ptr (ptr₁.widen none)) rty.ty).mpr
              iframe H1 H2
          | RawPtr _ _ | DynMetadata _ | VTablePtr _ =>
            constructor; intro q₁ q₂; isplit
            · iintro ⟨%ptr, %hp, Hpts⟩
              ihave ⟨H1, H2⟩ := (live_place_pts_split_iff pc.env p q₁ q₂
                (.Ptr ptr) rty.ty).mp $$ Hpts
              isplitl [H1]
              · iexists ptr; isplitr; · { ipureintro; exact hp }; iexact H1
              · iexists ptr; isplitr; · { ipureintro; exact hp }; iexact H2
            · iintro ⟨⟨%ptr₁, %hp1, H1⟩, ⟨%ptr₂, %hp2, H2⟩⟩
              have hptr : ptr₁ = ptr₂ := by
                have h1 : v = .rawPtr ptr₁ := hp1; have h2 : v = .rawPtr ptr₂ := hp2
                rw [h1] at h2; cases h2; rfl
              subst hptr
              iexists ptr₁; isplitr; · { ipureintro; exact hp1 }
              iapply (live_place_pts_split_iff pc.env p q₁ q₂ (.Ptr ptr₁) rty.ty).mpr
              iframe H1 H2
          | Never | Slice _ | Str | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
            exact fractional_false
          | PtrMetadata _ =>
            exact fractional_persistent_sep_live_place_pts_exists p rty.ty
              (fun mv => concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv 64)
          | TraitType trId assocId extraTys extraConsts extraTrs =>
            cases aliasFuel with
            | zero => exact fractional_false
            | succ af' =>
              dsimp only
              cases resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                      trId assocId extraTys extraConsts extraTrs nst with
              | some a =>
                have hrec := evalShrPlace_rec_fractional hSemWf κ Φ hΦ a γt p v af'
                constructor; intro q₁ q₂; isplit
                · iintro ⟨%hp, H⟩
                  icases (hrec.fractional q₁ q₂).mp $$ H with ⟨H1, H2⟩
                  isplitl [H1]
                  · isplitr; · { ipureintro; exact hp }; iexact H1
                  · isplitr; · { ipureintro; exact hp }; iexact H2
                · iintro ⟨⟨%hp, H1⟩, ⟨_, H2⟩⟩
                  isplitr; · { ipureintro; exact hp }
                  iapply (hrec.fractional q₁ q₂).mpr; iframe H1 H2
              | none =>
                by_cases hpure : isPureScalarTy rty.ty
                · simp only [hpure, ↓reduceIte]
                  exact fractional_persistent_sep_live_place_pts_exists p rty.ty
                    (fun mv => concretizesResolvedTy T pc rty.ty v mv)
                · simp only [hpure, Bool.false_eq_true, ↓reduceIte]
                  exact fractional_false
          | Pattern _ _ =>
            cases aliasFuel with
            | zero => exact fractional_false
            | succ af' =>
              exact fractional_persistent_sep_live_place_pts_exists p rty.ty
                (fun mv => concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv (af' + 1))
          | Ref mutbl inner =>
            cases mutbl with
            | Mutable =>
              cases v with
              | borrowMut ℓ v_in =>
                dsimp only
                constructor; intro q₁ q₂; isplit
                · iintro ⟨%p', Hpts, #Htok, Hin⟩
                  ihave ⟨Hp1, Hp2⟩ := (live_place_pts_split_iff pc.env p q₁ q₂
                    (.Ptr p'.ptr) rty.ty).mp $$ Hpts
                  have hfr := evalShrPlace_rec_fractional hSemWf κ Φ hΦ
                    (.poly inner tyApps cArgs trArgs) γt p' v_in 64
                  ihave ⟨Hi1, Hi2⟩ := (hfr.fractional q₁ q₂).mp $$ Hin
                  isplitl [Hp1 Hi1]
                  · iexists p'; iframe Hp1 Hi1; iexact Htok
                  · iexists p'; iframe Hp2 Hi2; iexact Htok
                · iintro ⟨⟨%p'₁, Hp1, #Ht1, Hi1⟩, ⟨%p'₂, Hp2, #Ht2, Hi2⟩⟩
                  ihave %heq := loanAddrTok_agree_wand $$ Ht1 Ht2
                  subst heq
                  iexists p'₁
                  isplitl [Hp1 Hp2]
                  · iapply (live_place_pts_split_iff pc.env p q₁ q₂ (.Ptr p'₁.ptr) rty.ty).mpr
                    iframe Hp1 Hp2
                  isplitr; · iexact Ht1
                  · have hfr := evalShrPlace_rec_fractional hSemWf κ Φ hΦ
                      (.poly inner tyApps cArgs trArgs) γt p'₁ v_in 64
                    iapply (hfr.fractional q₁ q₂).mpr
                    iframe Hi1 Hi2
              | borrowRes ℓ =>
                dsimp only
                constructor; intro q₁ q₂; isplit
                · iintro ⟨%p', Hpts, #Htok⟩
                  ihave ⟨Hp1, Hp2⟩ := (live_place_pts_split_iff pc.env p q₁ q₂
                    (.Ptr p'.ptr) rty.ty).mp $$ Hpts
                  isplitl [Hp1]
                  · iexists p'; iframe Hp1; iexact Htok
                  · iexists p'; iframe Hp2; iexact Htok
                · iintro ⟨⟨%p'₁, Hp1, #Ht1⟩, ⟨%p'₂, Hp2, #Ht2⟩⟩
                  ihave %heq := loanAddrTok_agree_wand $$ Ht1 Ht2
                  subst heq
                  iexists p'₁
                  isplitl [Hp1 Hp2]
                  · iapply (live_place_pts_split_iff pc.env p q₁ q₂ (.Ptr p'₁.ptr) rty.ty).mpr
                    iframe Hp1 Hp2
                  · iexact Ht1
              | _ => exact fractional_false
            | Immutable =>
              constructor; intro q₁ q₂; isplit
              · iintro ⟨%ℓ, %p', %hv, Hpts, #Htok⟩
                ihave ⟨Hp1, Hp2⟩ := (live_place_pts_split_iff pc.env p q₁ q₂
                  (.Ptr p'.ptr) rty.ty).mp $$ Hpts
                isplitl [Hp1]
                · iexists ℓ, p'; isplitr; · { ipureintro; exact hv }
                  iframe Hp1; iexact Htok
                · iexists ℓ, p'; isplitr; · { ipureintro; exact hv }
                  iframe Hp2; iexact Htok
              · iintro ⟨⟨%ℓ₁, %p'₁, %hv1, Hp1, #Ht1⟩, ⟨%ℓ₂, %p'₂, %hv2, Hp2, #Ht2⟩⟩
                have hℓ : ℓ₁ = ℓ₂ := by
                  rw [hv1] at hv2; cases hv2; rfl
                subst hℓ
                ihave %hp := loanAddrTok_agree_wand $$ Ht1 Ht2
                subst hp
                iexists ℓ₁, p'₁
                isplitr; · { ipureintro; exact hv1 }
                isplitl [Hp1 Hp2]
                · iapply (live_place_pts_split_iff pc.env p q₁ q₂ (.Ptr p'₁.ptr) rty.ty).mpr
                  iframe Hp1 Hp2
                · iexact Ht1
          | Box inner _ =>
            let innerApp := TyApp.poly inner tyApps cArgs trArgs
            cases v with
            | box p' inner_v =>
              dsimp only
              have hinner := evalShrPlace_rec_fractional hSemWf κ Φ hΦ innerApp γt p' inner_v 64
              exact fractional_box_shrPlace κ Φ innerApp γt p p' inner_v rty.ty hinner
            | _ => dsimp only; exact fractional_false
          | Array elem _ =>
            cases rty.ty with
            | Array mElem mCount =>
              cases v with
              | array vs =>
                dsimp only
                cases mElem.layout? T with
                | none => dsimp only; exact fractional_false
                | some lay =>
                  cases lay with
                  | Sized elemSz _ =>
                    dsimp only
                    by_cases hlen : (vs.length == mCount.toNat)
                    · simp only [hlen, ↓reduceIte]
                      have hfrac_elems : Fractional (PROP := IProp GF) (fun q =>
                          evalShrPlaceArrayElems κ Φ
                            (TyApp.polyWith nst elem tyApps cArgs trArgs) q p elemSz 0 γt vs aliasFuel) := by
                        refine fractional_evalShrPlaceArrayElems κ Φ
                          (TyApp.polyWith nst elem tyApps cArgs trArgs) p elemSz γt 0 vs ?_
                        intro w hw i
                        have _hlt := List.sizeOf_lt_of_mem hw
                        exact evalShrPlace_rec_fractional hSemWf κ Φ hΦ
                          (TyApp.polyWith nst elem tyApps cArgs trArgs)
                          γt (placeOffset p ⟨i * elemSz.raw⟩) w aliasFuel
                      constructor; intro q₁ q₂; isplit
                      · iintro ⟨%id, %off, #Hm, Helems⟩
                        icases (hfrac_elems.fractional q₁ q₂).mp $$ Helems with ⟨He1, He2⟩
                        isplitl [He1]
                        · iexists id, off; isplitr; · { iexact Hm }; iexact He1
                        · iexists id, off; isplitr; · { iexact Hm }; iexact He2
                      · iintro ⟨⟨%id₁, %off₁, #Hm1, He1⟩, ⟨%id₂, %off₂, #Hm2, He2⟩⟩
                        ihave %heq := place_meta_agree T p (.Array mElem mCount) id₁ id₂ off₁ off₂ $$ Hm1 Hm2
                        obtain ⟨rfl, rfl⟩ := heq
                        iexists id₁, off₁
                        isplitr; · iexact Hm1
                        · iapply (hfrac_elems.fractional q₁ q₂).mpr; iframe He1 He2
                    · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact fractional_false
                  | _ => dsimp only; exact fractional_false
              | _ => dsimp only; exact fractional_false
            | _ => dsimp only; exact fractional_false
          | TypeVar depth vid =>
            by_cases hd : depth == 0
            · simp only [hd, ↓reduceIte]
              cases harg : tyApps[vid]? with
              | none => exact fractional_false
              | some a =>
                have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                  have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                  rw [TyApp.polyWith_sizeOf]; omega
                exact evalShrPlace_rec_fractional hSemWf κ Φ hΦ a γt p v aliasFuel
            · simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact fractional_false
          | Adt declId tArgs cArgs' trArgs' =>
            dsimp only
            cases findAdt? pc.bundle declId with
            | error _ => dsimp only; exact fractional_false
            | ok adt =>
              cases resolveConstsAndTraitsLocal T pc.bundle
                  { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
              | error _ => dsimp only; exact fractional_false
              | ok pr =>
                rcases pr with ⟨mConsts', rTraits'⟩
                dsimp only
                let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
                let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
                by_cases hAlias : ∃ inner, adt.kind = .Alias inner
                · rcases hAlias with ⟨inner, hkind⟩
                  simp only [hkind]
                  cases aliasFuel with
                  | zero => dsimp only; exact fractional_false
                  | succ af' =>
                    by_cases hmid : TyApp.resolve? T pc κ
                        (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty
                    · dsimp only
                      conv => arg 1; ext q; rw [guardAliasResolve_true hmid]
                      exact evalShrPlace_rec_fractional hSemWf κ Φ hΦ
                        (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt p v af'
                    · dsimp only
                      conv => arg 1; ext q; rw [guardAliasResolve_false hmid]
                      exact fractional_false
                · have hna : ∀ inner, adt.kind ≠ .Alias inner := fun inner h => hAlias ⟨inner, h⟩
                  conv => arg 1; ext q; tactic => exact match_adtKind_nonAlias adt.kind _ _ hna
                  cases hsem : sem.adtEnv declId with
                  | some entry =>
                    cases TyApp.resolveList? T pc κ subApps true 64 with
                    | error _ => dsimp only; exact fractional_false
                    | ok rSub =>
                      have hEntryWf := hSemWf declId entry hsem
                      let argPreds := (subApps.zip rSub).map fun (a, r) =>
                        (r, if entry.isContractive then { Φ a with concretizes := concretizesApp κ a }
                            else { (Φ a).later with concretizes := concretizesApp κ a })
                      refine hEntryWf.mkPreds_shrPlace_fractional argPreds mConsts' rty ?_ γt p v
                      intro arg harg γt' p' v'
                      simp only [argPreds, List.mem_map] at harg
                      rcases harg with ⟨⟨a, r⟩, _, rfl⟩
                      cases entry.isContractive
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        exact fractional_later (hΦ a γt' p' v')
                      · simp only [↓reduceIte]
                        exact hΦ a γt' p' v'
                  | none =>
                    by_cases hbox : adt.isBox
                    · simp only [hbox, ↓reduceIte]
                      cases tArgs[0]? with
                      | none => dsimp only; exact fractional_false
                      | some inner =>
                        let innerApp := TyApp.poly inner tyApps cArgs trArgs
                        cases v with
                        | box p' inner_v =>
                          dsimp only
                          have hinner := evalShrPlace_rec_fractional hSemWf κ Φ hΦ innerApp γt p' inner_v 64
                          exact fractional_box_shrPlace κ Φ innerApp γt p p' inner_v rty.ty hinner
                        | _ => dsimp only; exact fractional_false
                    · simp only [hbox, Bool.false_eq_true, ↓reduceIte]
                      by_cases huc : (adt.isUnsafeCell || adt.isUnsafePinned)
                      · simp only [huc, ↓reduceIte]
                        cases v with
                        | unsafeCellShr cid γ_sh =>
                          cases rty.ty.layout? T with
                          | none => dsimp only; exact fractional_false
                          | some lay =>
                            cases lay with
                            | Sized sz _ =>
                              dsimp only
                              constructor; intro q₁ q₂; isplit
                              · iintro ⟨%id, %off, %kind, %ba, %asz, %aal, %hpos, #Hm, #Hinfo, Hal, #Hinv, Hown⟩
                                icases (Fractional.fractional (Φ := fun q => CancelableInvariant.own (GF := GF) γ_sh q) q₁ q₂).mp $$ Hown with
                                  ⟨Ho1, Ho2⟩
                                have hal_split : (if h : asz.bytesNat > 0 then
                                      alloc_alive_nat T id kind asz (.own (q₁ + q₂)) (qp_nat_inv asz.bytesNat h) sz.bytesNat
                                    else emp) ⊢@{IProp GF}
                                    (if h : asz.bytesNat > 0 then
                                      alloc_alive_nat T id kind asz (.own q₁) (qp_nat_inv asz.bytesNat h) sz.bytesNat
                                    else emp) ∗
                                    (if h : asz.bytesNat > 0 then
                                      alloc_alive_nat T id kind asz (.own q₂) (qp_nat_inv asz.bytesNat h) sz.bytesNat
                                    else emp) := by
                                  split
                                  · rename_i hasz
                                    by_cases hsz : sz.bytesNat > 0
                                    · simp only [(alloc_alive_nat_pos id kind asz _ _ sz.bytesNat hsz).to_eq]
                                      rw [scaleDFrac_own_add]
                                      exact (alloc_alive_op_iff id kind asz _ _).mp
                                    · have hsz0 : sz.bytesNat = 0 := by omega
                                      simp only [hsz0, (alloc_alive_nat_zero id kind asz _ _).to_eq]
                                      iintro _; isplitl [] <;> itrivial
                                  · iintro _; isplitl [] <;> itrivial
                                ihave ⟨Ha1, Ha2⟩ := hal_split $$ Hal
                                isplitl [Ha1 Ho1]
                                · iexists id, off, kind, ba, asz, aal
                                  isplitr; · { ipureintro; exact hpos }
                                  iframe Hm Hinfo Ha1 Hinv Ho1
                                · iexists id, off, kind, ba, asz, aal
                                  isplitr; · { ipureintro; exact hpos }
                                  iframe Hm Hinfo Ha2 Hinv Ho2
                              · iintro ⟨⟨%id₁, %off₁, %k₁, %ba₁, %asz₁, %aal₁, %hpos, #Hm1, #Hi1, Ha1, #Hinv1, Ho1⟩,
                                        ⟨%id₂, %off₂, %k₂, %ba₂, %asz₂, %aal₂, _, #Hm2, #Hi2, Ha2, _, Ho2⟩⟩
                                ihave %hmEq := place_meta_agree T p rty.ty id₁ id₂ off₁ off₂ $$ Hm1 Hm2
                                obtain ⟨rfl, rfl⟩ := hmEq
                                ihave %hiEq := alloc_info_agree (T := T) id₁ k₁ k₂ ba₁ ba₂ asz₁ asz₂ aal₁ aal₂ $$ Hi1 Hi2
                                obtain ⟨rfl, rfl, rfl, rfl⟩ := hiEq
                                iexists id₁, off₁, k₁, ba₁, asz₁, aal₁
                                isplitr; · { ipureintro; exact hpos }
                                isplitr; · iexact Hm1
                                isplitr; · iexact Hi1
                                isplitl [Ha1 Ha2]
                                · split
                                  · rename_i hasz
                                    by_cases hsz : sz.bytesNat > 0
                                    · simp only [(alloc_alive_nat_pos id₁ k₁ asz₁ _ _ sz.bytesNat hsz).to_eq]
                                      rw [scaleDFrac_own_add]
                                      iapply (alloc_alive_op_iff id₁ k₁ asz₁ _ _).mpr
                                      iframe Ha1 Ha2
                                    · have hsz0 : sz.bytesNat = 0 := by omega
                                      simp only [hsz0, (alloc_alive_nat_zero id₁ k₁ asz₁ _ _).to_eq]; itrivial
                                  · itrivial
                                isplitr; · iexact Hinv1
                                · iapply (Fractional.fractional (Φ := fun q => CancelableInvariant.own (GF := GF) γ_sh q) q₁ q₂).mpr
                                  iframe Ho1 Ho2
                            | _ => dsimp only; exact fractional_false
                        | _ => dsimp only; exact fractional_false
                      · simp only [huc, Bool.false_eq_true, ↓reduceIte]
                        cases hkind2 : adt.kind with
                        | Opaque => dsimp only; exact fractional_false
                        | Alias inner => exact False.elim (hna inner hkind2)
                        | Struct fields =>
                          cases rty.ty with
                          | Tuple sizedFields head tail =>
                            cases tail with
                            | some _ => dsimp only; exact fractional_false
                            | none =>
                              cases v with
                              | tuple vs =>
                                dsimp only
                                let fieldApps := fields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
                                by_cases hlen : (vs.length == sizedFields.length && vs.length == fieldApps.length)
                                · simp only [fieldApps, subApps, subTrArgs] at hlen
                                  simp only [hlen, ↓reduceIte]
                                  by_cases hal : tupleFieldsAligned T p sizedFields
                                  · simp only [hal, ↓reduceIte]
                                    have hfrac_fields : Fractional (PROP := IProp GF) (fun q =>
                                        evalShrPlaceFieldList κ Φ fieldApps q p sizedFields γt vs aliasFuel) := by
                                      refine fractional_evalShrPlaceFieldList κ Φ p γt fieldApps sizedFields vs ?_
                                      intro ft _ f w hw
                                      have _hlt := List.sizeOf_lt_of_mem hw
                                      exact evalShrPlace_rec_fractional hSemWf κ Φ hΦ ft γt (placeOffset p f.1) w aliasFuel
                                    constructor; intro q₁ q₂; isplit
                                    · iintro ⟨%id, %off, #Hm, Hfs, Hgaps⟩
                                      icases (hfrac_fields.fractional q₁ q₂).mp $$ Hfs with ⟨Hf1, Hf2⟩
                                      icases ((fractional_gap_slices id off (tuplePaddingGaps T head sizedFields)).fractional q₁ q₂).mp $$ Hgaps with ⟨Hg1, Hg2⟩
                                      isplitl [Hf1 Hg1]
                                      · iexists id, off; isplitr; · { iexact Hm }; iframe Hf1 Hg1
                                      · iexists id, off; isplitr; · { iexact Hm }; iframe Hf2 Hg2
                                    · iintro ⟨⟨%id₁, %off₁, #Hm1, Hf1, Hg1⟩, ⟨%id₂, %off₂, #Hm2, Hf2, Hg2⟩⟩
                                      ihave %heq := place_meta_agree T p (.Tuple sizedFields head none)
                                        id₁ id₂ off₁ off₂ $$ Hm1 Hm2
                                      obtain ⟨rfl, rfl⟩ := heq
                                      iexists id₁, off₁
                                      isplitr; · iexact Hm1
                                      isplitl [Hf1 Hf2]
                                      · iapply (hfrac_fields.fractional q₁ q₂).mpr; iframe Hf1 Hf2
                                      · iapply ((fractional_gap_slices id₁ off₁ (tuplePaddingGaps T head sizedFields)).fractional q₁ q₂).mpr
                                        iframe Hg1 Hg2
                                  · simp only [hal, Bool.false_eq_true, ↓reduceIte]
                                    exact fractional_false
                                · simp only [fieldApps, subApps, subTrArgs] at hlen
                                  simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact fractional_false
                              | _ => dsimp only; exact fractional_false
                          | _ => dsimp only; exact fractional_false
                        | Enum variants =>
                          cases rty.ty with
                          | Enum vmap dt disc size align =>
                            cases v with
                            | variant d vs =>
                              dsimp only
                              cases variants.find? (fun (_, vd, _) => vd == d) with
                              | none => dsimp only; exact fractional_false
                              | some vd =>
                                rcases vd with ⟨_, _, vFields⟩
                                cases vmap.get d with
                                | none => dsimp only; exact fractional_false
                                | some var =>
                                  dsimp only
                                  cases var.ty with
                                  | Tuple vSized vHead tail =>
                                    cases tail with
                                    | some _ => dsimp only; exact fractional_false
                                    | none =>
                                      dsimp only
                                      let vFieldApps := vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
                                      by_cases hlen : (vs.length == vSized.length && vs.length == vFieldApps.length)
                                      · simp only [vFieldApps, subApps, subTrArgs] at hlen
                                        simp only [hlen, ↓reduceIte]
                                        by_cases hok : (intervalsDisjoint (tupleFieldIntervals T vSized)
                                            (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized)
                                        · simp only [hok, ↓reduceIte]
                                          have hfrac_fields : Fractional (PROP := IProp GF) (fun q =>
                                              evalShrPlaceFieldList κ Φ vFieldApps q p vSized γt vs aliasFuel) := by
                                            refine fractional_evalShrPlaceFieldList κ Φ p γt vFieldApps vSized vs ?_
                                            intro ft _ f w hw
                                            have _hlt := List.sizeOf_lt_of_mem hw
                                            exact evalShrPlace_rec_fractional hSemWf κ Φ hΦ ft γt (placeOffset p f.1) w aliasFuel
                                          constructor; intro q₁ q₂; isplit
                                          · iintro ⟨%id, %off, #Hm, Hfs, Htags, Hgaps⟩
                                            icases (hfrac_fields.fractional q₁ q₂).mp $$ Hfs with ⟨Hf1, Hf2⟩
                                            icases ((fractional_tagger_slices id off var.tagger.entries).fractional q₁ q₂).mp $$ Htags with ⟨Ht1, Ht2⟩
                                            icases ((fractional_gap_slices id off (complementGaps size (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger))).fractional q₁ q₂).mp $$ Hgaps with ⟨Hg1, Hg2⟩
                                            isplitl [Hf1 Ht1 Hg1]
                                            · iexists id, off; isplitr; · { iexact Hm }; iframe Hf1 Ht1 Hg1
                                            · iexists id, off; isplitr; · { iexact Hm }; iframe Hf2 Ht2 Hg2
                                          · iintro ⟨⟨%id₁, %off₁, #Hm1, Hf1, Ht1, Hg1⟩,
                                                    ⟨%id₂, %off₂, #Hm2, Hf2, Ht2, Hg2⟩⟩
                                            ihave %heq := place_meta_agree T p (.Enum vmap dt disc size align)
                                              id₁ id₂ off₁ off₂ $$ Hm1 Hm2
                                            obtain ⟨rfl, rfl⟩ := heq
                                            iexists id₁, off₁
                                            isplitr; · iexact Hm1
                                            isplitl [Hf1 Hf2]
                                            · iapply (hfrac_fields.fractional q₁ q₂).mpr; iframe Hf1 Hf2
                                            isplitl [Ht1 Ht2]
                                            · iapply ((fractional_tagger_slices id₁ off₁ var.tagger.entries).fractional q₁ q₂).mpr
                                              iframe Ht1 Ht2
                                            · iapply ((fractional_gap_slices id₁ off₁ (complementGaps size (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger))).fractional q₁ q₂).mpr
                                              iframe Hg1 Hg2
                                        · simp only [hok, Bool.false_eq_true, ↓reduceIte]
                                          exact fractional_false
                                      · simp only [vFieldApps, subApps, subTrArgs] at hlen
                                        simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact fractional_false
                                  | _ => dsimp only; exact fractional_false
                            | _ => dsimp only; exact fractional_false
                          | _ => dsimp only; exact fractional_false
                        | Union _ =>
                          constructor; intro q₁ q₂; isplit
                          · iintro ⟨%cs, %hv, Hpts⟩
                            ihave ⟨Hp1, Hp2⟩ := (live_place_pts_split_iff pc.env p q₁ q₂
                              (.Union cs) rty.ty).mp $$ Hpts
                            isplitl [Hp1]
                            · iexists cs; isplitr; · { ipureintro; exact hv }; iexact Hp1
                            · iexists cs; isplitr; · { ipureintro; exact hv }; iexact Hp2
                          · iintro ⟨⟨%cs₁, %hv1, Hp1⟩, ⟨%cs₂, %hv2, Hp2⟩⟩
                            have hcs : cs₁ = cs₂ := by
                              have h1 : v = .union cs₁ := hv1; have h2 : v = .union cs₂ := hv2
                              rw [h1] at h2; cases h2; rfl
                            subst hcs
                            iexists cs₁; isplitr; · { ipureintro; exact hv1 }
                            iapply (live_place_pts_split_iff pc.env p q₁ q₂ (.Union cs₁) rty.ty).mpr
                            iframe Hp1 Hp2
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; first
          | assumption
          | (simp only [LLBCVal.borrowMut.sizeOf_spec]; omega)
          | (simp only [LLBCVal.box.sizeOf_spec]; omega)
          | (simp only [LLBCVal.array.sizeOf_spec]; omega)
          | (simp only [LLBCVal.tuple.sizeOf_spec]; omega)
          | (simp only [LLBCVal.variant.sizeOf_spec]; omega))
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  private theorem evalShrPlace_rec_fractional
      (hSemWf : SemCtxPredsWf sem)
      (κ : InstCtx T GF pc sem)
      (Φ : TyApp → SemTyPreds GF)
      (hΦ : ∀ t γt p v, Fractional (PROP := IProp GF) (fun q => (Φ t).shrPlace γt q p v))
      (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) :
      Fractional (PROP := IProp GF) (fun q => evalShrPlace κ Φ t γt q p v aliasFuel) := by
    cases t with
    | base i =>
      unfold evalShrPlace
      cases κ.tyArgs[i]? with
      | none => exact fractional_false
      | some I => exact I.shrPlace_fractional γt p v
    | assoc c a =>
      unfold evalShrPlace
      cases κ.traitArgs[c]?.bind (·.assocSem a) with
      | none => exact fractional_false
      | some I => exact I.shrPlace_fractional γt p v
    | poly id tyApps cArgs trArgs =>
      unfold evalShrPlace
      exact evalShrPlacePoly_fractional hSemWf κ Φ hΦ true id tyApps cArgs trArgs γt p v aliasFuel
    | polyNoTrees id tyApps cArgs trArgs =>
      unfold evalShrPlace
      exact evalShrPlacePoly_fractional hSemWf κ Φ hΦ false id tyApps cArgs trArgs γt p v aliasFuel
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega
end

omit [LLBCBaseGS GF] in
private theorem limitPreserving_fractional_evalTyAppPreds :
    LimitPreserving (fun (Φ : TyApp → SemTyPreds GF) =>
      ∀ (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
        Fractional (PROP := IProp GF) (fun q => (Φ t).shrPlace γt q p v)) := by
  refine LimitPreserving.ext (P := fun (Φ : TyApp → SemTyPreds GF) =>
    ∀ (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (q₁ q₂ : Qp),
      ((Φ t).shrPlace γt (q₁ + q₂) p v ⊢@{IProp GF}
        (Φ t).shrPlace γt q₁ p v ∗ (Φ t).shrPlace γt q₂ p v) ∧
      ((Φ t).shrPlace γt q₁ p v ∗ (Φ t).shrPlace γt q₂ p v ⊢@{IProp GF}
        (Φ t).shrPlace γt (q₁ + q₂) p v)) ?_ ?_
  · intro Φ
    constructor
    · intro h t γt p v
      exact ⟨fun q₁ q₂ => ⟨(h t γt p v q₁ q₂).1, (h t γt p v q₁ q₂).2⟩⟩
    · intro h t γt p v q₁ q₂
      exact ⟨(h t γt p v).fractional q₁ q₂ |>.mp, (h t γt p v).fractional q₁ q₂ |>.mpr⟩
  · refine LimitPreserving.forall _ fun t =>
      LimitPreserving.forall _ fun γt =>
      LimitPreserving.forall _ fun p =>
      LimitPreserving.forall _ fun v =>
      LimitPreserving.forall _ fun q₁ =>
      LimitPreserving.forall _ fun q₂ => ?_
    have hne : ∀ q : Qp, OFE.NonExpansive (fun (Φ : TyApp → SemTyPreds GF) =>
        (Φ t).shrPlace γt q p v) := fun q => ⟨fun _ _ _ h => (SemTyPreds.dist_iff.mp (h t)).2.2.2 γt q p v⟩
    have hne_sep : OFE.NonExpansive (fun (Φ : TyApp → SemTyPreds GF) =>
        iprop((Φ t).shrPlace γt q₁ p v ∗ (Φ t).shrPlace γt q₂ p v)) :=
      ⟨fun _ _ _ h => sep_ne.ne ((hne q₁).ne h) ((hne q₂).ne h)⟩
    haveI := hne (q₁ + q₂)
    haveI := hne_sep
    exact LimitPreserving.and
      (BI.LimitPreserving.entails _ _)
      (BI.LimitPreserving.entails _ _)

theorem evalTyAppPreds_shrPlace_fractional
    (hSemWf : SemCtxPredsWf sem)
    (κ : InstCtx T GF pc sem)
    (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => (evalTyAppPreds κ t).shrPlace γt q p v) := by
  have hall : ∀ (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
      Fractional (PROP := IProp GF) (fun q => (evalTyAppPreds κ t).shrPlace γt q p v) := by
    refine OFE.ContractiveHom.fixpoint_ind (Function.toContractiveHom (evalStep κ))
      (fun Φ => ∀ t γt p v, Fractional (PROP := IProp GF) (fun q => (Φ t).shrPlace γt q p v))
      (fun _ => default)
      (fun _ _ _ _ => fractional_false)
      (fun Φ hΦ t γt p v => evalShrPlace_rec_fractional hSemWf κ Φ hΦ t γt p v 64)
      limitPreserving_fractional_evalTyAppPreds
  exact hall t γt p v

theorem shrValPlace_fractional
    (hSemWf : SemCtxPredsWf sem)
    (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (p : MrPlace) (pty : PolyTyId) (v : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => shrValPlace κ γt q p pty v) :=
  evalTyAppPreds_shrPlace_fractional hSemWf κ (TyApp.ofPoly κ pty) γt p v

/-- Typeclass wrapper for `SemCtxPredsWf sem` enabling automatic `Fractional` and `AsFractional`
    synthesis for `(evalTyAppPreds κ t).shrPlace` and `shrValPlace`. -/
class HasSemCtxPredsWf {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (sem : SemCtx T GF pc) : Prop where
  wf : SemCtxPredsWf sem

instance instHasSemCtxPredsWf_empty :
    HasSemCtxPredsWf (SemCtx.empty (T := T) (GF := GF) (pc := pc)) :=
  ⟨SemCtxPredsWf.empty⟩

instance instFractionalEvalTyAppShrPlace
    [hSemWf : HasSemCtxPredsWf sem] (κ : InstCtx T GF pc sem)
    (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => (evalTyAppPreds κ t).shrPlace γt q p v) :=
  evalTyAppPreds_shrPlace_fractional hSemWf.wf κ t γt p v

instance instFractionalShrValPlace
    [hSemWf : HasSemCtxPredsWf sem] (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (p : MrPlace) (pty : PolyTyId) (v : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => shrValPlace κ γt q p pty v) :=
  shrValPlace_fractional hSemWf.wf κ γt p pty v

instance instAsFractionalEvalTyAppShrPlace {ioΦ ioq}
    [hSemWf : HasSemCtxPredsWf sem] (κ : InstCtx T GF pc sem)
    (t : TyApp) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    AsFractional (PROP := IProp GF) ((evalTyAppPreds κ t).shrPlace γt q p v) ioΦ
      (fun r => (evalTyAppPreds κ t).shrPlace γt r p v) ioq q where
  as_fractional := BIBase.BiEntails.rfl
  as_fractional_fractional := evalTyAppPreds_shrPlace_fractional hSemWf.wf κ t γt p v

instance instAsFractionalShrValPlace {ioΦ ioq}
    [hSemWf : HasSemCtxPredsWf sem] (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (pty : PolyTyId) (v : LLBCVal) :
    AsFractional (PROP := IProp GF) (shrValPlace κ γt q p pty v) ioΦ
      (fun r => shrValPlace κ γt r p pty v) ioq q where
  as_fractional := BIBase.BiEntails.rfl
  as_fractional_fractional := shrValPlace_fractional hSemWf.wf κ γt p pty v

end ShrPlaceFractional

/-! ## Section 2: Place-to-Value Ownership Bridge (`ownValPlace_iff_ownVal`) -/

section OwnPlaceIffOwnVal

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Semantic ADT entry well-formedness for the place-to-value ownership bridge,
    handling both `isContractive = true` and `isContractive = false` entries by
    quantifying over unlatered type-argument predicates `args` while calling
    `e.mkPreds` with `effArgs := args.map fun (r, P) => (r, if e.isContractive then P else P.later)`.
    Note: `isContractive = false` entries in `SemCtxOwnValWf` are restricted to
    non-`Freeze` `.adt`-inhabited types (e.g., `MyCell`, `Mutex`, `RefCell`) whose
    `mkPreds` guard on `rty.pointee.freeze = false` (returning `⌜False⌝` when
    `rty.pointee.freeze = true` or `v.hasNoOuterAdt = true`), discharging
    `nonContractive_opaque`. Use `SemAdtEntryOwnValWf.of_nonContractive` for such
    entries so `mkPreds_ownPlace_iff_ownVal` is derived automatically. -/
structure SemAdtEntryOwnValWf (e : SemAdtEntry T GF pc) : Prop where
  mkPreds_ownPlace_iff_ownVal :
    ∀ (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy),
      (∀ arg ∈ args,
        (∀ v' mv', Persistent (arg.2.concretizes v' mv')) ∧
        (∀ γt p v,
          arg.1.pointee.layout.isSized = true →
          v.hasOuterLoan = false → v.hasNoBot = true → v.hasNoOuterUnsafeCell = true →
          (arg.1.pointee.freeze = true ∨ v.hasNoOuterAdt = true) →
          arg.2.ownPlace γt p v ⊣⊢@{IProp GF}
            iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv arg.1.ty ∗
              arg.2.concretizes v mv ∗ arg.2.ownNoAddr γt v))) →
      let effArgs := args.map fun (r, P) => (r, if e.isContractive then P else P.later)
      ∀ γt p v,
        rty.pointee.layout.isSized = true →
        v.hasOuterLoan = false → v.hasNoBot = true → v.hasNoOuterUnsafeCell = true →
        (rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) →
        (e.mkPreds effArgs cs rty).ownPlace γt p v ⊣⊢@{IProp GF}
          iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
            □ e.concretizes (args.map fun a => (a.1, a.2.concretizes)) cs rty v mv ∗
            val_valid T pc.env mv rty.ty ∗
            (e.mkPreds effArgs cs rty).ownNoAddr γt v)
  nonContractive_opaque :
    e.isContractive = false →
    ∀ (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy),
      let effArgs := args.map fun (r, P) => (r, P.later)
      ∀ γt p v,
        rty.pointee.layout.isSized = true →
        v.hasOuterLoan = false → v.hasNoBot = true → v.hasNoOuterUnsafeCell = true →
        (rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) →
        ((e.mkPreds effArgs cs rty).ownPlace γt p v ⊣⊢@{IProp GF} iprop(⌜False⌝)) ∧
        ((e.mkPreds effArgs cs rty).ownNoAddr γt v ⊣⊢@{IProp GF} iprop(⌜False⌝))

/-- All semantic ADT entries in `sem.adtEnv` satisfy `SemAdtEntryOwnValWf`. -/
def SemCtxOwnValWf (sem : SemCtx T GF pc) : Prop :=
  ∀ (declId : Nat) (e : SemAdtEntry T GF pc),
    sem.adtEnv declId = some e → SemAdtEntryOwnValWf e

theorem SemCtxOwnValWf.empty :
    SemCtxOwnValWf (SemCtx.empty (T := T) (GF := GF) (pc := pc)) := by
  intro _ _ h
  simp [SemCtx.empty] at h

theorem SemAdtEntryOwnValWf.of_contractive (e : SemAdtEntry T GF pc)
    (hwf : SemAdtEntryPredsWf e) (hc : e.isContractive = true) :
    SemAdtEntryOwnValWf e where
  mkPreds_ownPlace_iff_ownVal args cs rty hargs γt p v hsized hno hbot huc hadt := by
    have heff : (args.map fun (r, P) => (r, if e.isContractive then P else P.later)) = args := by
      simp [hc]
    rw [heff]
    exact hwf.mkPreds_ownPlace_iff_ownVal args cs rty hargs γt p v hsized hno hbot huc hadt
  nonContractive_opaque hnc := by simp [hc] at hnc

theorem SemAdtEntryOwnValWf.of_nonContractive (e : SemAdtEntry T GF pc)
    (hnc : e.isContractive = false)
    (hopaque :
      ∀ (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy),
        let effArgs := args.map fun (r, P) => (r, P.later)
        ∀ γt p v,
          rty.pointee.layout.isSized = true →
          v.hasOuterLoan = false → v.hasNoBot = true → v.hasNoOuterUnsafeCell = true →
          (rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) →
          ((e.mkPreds effArgs cs rty).ownPlace γt p v ⊣⊢@{IProp GF} iprop(⌜False⌝)) ∧
          ((e.mkPreds effArgs cs rty).ownNoAddr γt v ⊣⊢@{IProp GF} iprop(⌜False⌝))) :
    SemAdtEntryOwnValWf e where
  mkPreds_ownPlace_iff_ownVal args cs rty _ γt p v hsized hno hbot huc hadt := by
    have heff : (args.map fun (r, P) => (r, if e.isContractive then P else P.later)) =
        args.map fun (r, P) => (r, P.later) := by
      simp [hnc]
    rw [heff]
    obtain ⟨hpl, hna⟩ := hopaque args cs rty γt p v hsized hno hbot huc hadt
    isplit
    · iintro H; ihave %hf := hpl.mp $$ H; cases hf
    · iintro ⟨%mv, _, _, _, Hna⟩; ihave %hf := hna.mp $$ Hna; cases hf
  nonContractive_opaque _ := hopaque

theorem SemCtxOwnValWf.of_contractive (sem : SemCtx T GF pc)
    (hwf : SemCtxPredsWf sem)
    (hc : ∀ declId e, sem.adtEnv declId = some e → e.isContractive = true) :
    SemCtxOwnValWf sem := fun declId e hsem =>
  SemAdtEntryOwnValWf.of_contractive e (hwf declId e hsem) (hc declId e hsem)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem hasOuterLoan_mem_of_list {vs : List LLBCVal} {w : LLBCVal} (hw : w ∈ vs) :
    ((vs.any (·.hasOuterLoan)) = false → w.hasOuterLoan = false) := by
  intro h
  induction vs with
  | nil => cases hw
  | cons x xs ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    cases hw with
    | head _ => exact h.1
    | tail _ hmem => exact ih hmem h.2

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem hasNoBot_mem_of_list {vs : List LLBCVal} {w : LLBCVal} (hw : w ∈ vs) :
    ((vs.all (·.hasNoBot)) = true → w.hasNoBot = true) := by
  intro h
  induction vs with
  | nil => cases hw
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases hw with
    | head _ => exact h.1
    | tail _ hmem => exact ih hmem h.2

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem hasNoOuterUnsafeCell_mem_of_list {vs : List LLBCVal} {w : LLBCVal} (hw : w ∈ vs) :
    ((vs.all (·.hasNoOuterUnsafeCell)) = true → w.hasNoOuterUnsafeCell = true) := by
  intro h
  induction vs with
  | nil => cases hw
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases hw with
    | head _ => exact h.1
    | tail _ hmem => exact ih hmem h.2

theorem evalOwnPlaceFieldList_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (fieldApps : List TyApp) (p : MrPlace) (sizedFields : List (Offset × Ty))
    (γt : LLBCThreadId) (vs : List LLBCVal) {aliasFuel : Nat}
    (hstep : ∀ (i : Nat) (hi1 : i < fieldApps.length) (hi2 : i < sizedFields.length) (hi3 : i < vs.length),
      evalOwnPlace κ Φ (fieldApps[i]'hi1) γt (placeOffset p (sizedFields[i]'hi2).1) (vs[i]'hi3) aliasFuel ⊣⊢@{IProp GF}
        iprop(∃ mv, live_place_pts T pc.env (placeOffset p (sizedFields[i]'hi2).1) (.own 1) mv (sizedFields[i]'hi2).2 ∗
          concretizesApp κ (fieldApps[i]'hi1) (vs[i]'hi3) mv aliasFuel ∗
          evalOwnNoAddr κ Φ (fieldApps[i]'hi1) γt (vs[i]'hi3) aliasFuel)) :
    evalOwnPlaceFieldList κ Φ fieldApps p sizedFields γt vs aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
        ([∗list] f;mv ∈ sizedFields;mvs,
          live_place_pts T pc.env (placeOffset p f.1) (.own 1) mv f.2) ∗
        concretizesList κ aliasFuel fieldApps vs mvs ∗
        evalOwnNoAddrList κ Φ fieldApps γt vs aliasFuel) := by
  induction fieldApps generalizing sizedFields vs with
  | nil =>
    cases sizedFields with
    | nil =>
      cases vs with
      | nil =>
        unfold evalOwnPlaceFieldList evalOwnNoAddrList concretizesList
        isplit
        · iintro _
          iexists []
          isplitr; · { ipureintro; rfl }
          rw [BigSepL2.bigSepL2_nil.to_eq]
          isplitr; · itrivial
          isplitr; · itrivial
          itrivial
        · iintro ⟨%mvs, %hmvs, _, _, _⟩
          itrivial
      | cons _ _ =>
        unfold evalOwnPlaceFieldList evalOwnNoAddrList
        isplit
        · iintro %h; cases h
        · iintro ⟨%mvs, _, _, _, %h⟩; cases h
    | cons _ _ =>
      unfold evalOwnPlaceFieldList
      isplit
      · iintro %h; cases h
      · cases vs with
        | nil =>
          iintro ⟨%mvs, %hmvs, Hpts, _, _⟩
          ihave %hlen := BigSepL2.bigSepL2_length $$ Hpts
          simp only [List.length_nil] at hmvs
          simp only [List.length_cons] at hlen
          omega
        | cons _ _ =>
          unfold evalOwnNoAddrList
          iintro ⟨%mvs, %hmvs, Hpts, Hc, %h⟩; cases h
  | cons ft fts ih =>
    cases sizedFields with
    | nil =>
      unfold evalOwnPlaceFieldList
      isplit
      · iintro %h; cases h
      · cases vs with
        | nil =>
          unfold evalOwnNoAddrList
          iintro ⟨%mvs, %hmvs, Hpts, Hc, %h⟩; cases h
        | cons _ _ =>
          iintro ⟨%mvs, %hmvs, Hpts, _, _⟩
          ihave %hlen := BigSepL2.bigSepL2_length $$ Hpts
          simp only [List.length_nil] at hlen
          simp only [List.length_cons] at hmvs
          omega
    | cons f fs =>
      cases vs with
      | nil =>
        unfold evalOwnPlaceFieldList evalOwnNoAddrList
        isplit
        · iintro %h; cases h
        · iintro ⟨%mvs, _, _, _, %h⟩; cases h
      | cons w ws =>
        unfold evalOwnPlaceFieldList evalOwnNoAddrList concretizesList
        have hfw := hstep 0 (by simp) (by simp) (by simp)
        simp only [List.getElem_cons_zero] at hfw
        have hih := ih fs ws (fun i hi1 hi2 hi3 =>
          hstep (i + 1) (by simp [hi1]) (by simp [hi2]) (by simp [hi3]))
        isplit
        · iintro ⟨Hf, Hfs⟩
          ihave Hf' := hfw.mp $$ Hf
          icases Hf' with ⟨%mv, Hpts, Hc, Hna⟩
          ihave Hfs' := hih.mp $$ Hfs
          icases Hfs' with ⟨%mvs, %hmvs, Hptss, Hcs, Hnas⟩
          iexists mv :: mvs
          isplitr; · { ipureintro; simp [hmvs] }
          dsimp only
          rw [BigSepL2.bigSepL2_cons.to_eq]
          isplitl [Hpts Hptss]
          · iframe Hpts Hptss
          isplitl [Hc Hcs]
          · iframe Hc Hcs
          · iframe Hna Hnas
        · iintro ⟨%mvs, %hmvs, Hptss, Hcs, Hna, Hnas⟩
          cases mvs with
          | nil => simp at hmvs
          | cons mv mvs' =>
            ihave Hptss2 := BigSepL2.bigSepL2_cons.mp $$ Hptss
            icases Hptss2 with ⟨Hpts, Hptss'⟩
            icases Hcs with ⟨Hc, Hcs⟩
            isplitl [Hpts Hc Hna]
            · iapply hfw.mpr; iexists mv; iframe Hpts Hc Hna
            · iapply hih.mpr; iexists mvs'; isplitr; · { ipureintro; simpa using hmvs }
              iframe Hptss' Hcs Hnas

theorem evalOwnPlaceArrayElems_iff_ownVal
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (elemApp : TyApp) (elem : Ty) (p : MrPlace) (elemSz : Size)
    (idx : Nat) (γt : LLBCThreadId) (vs : List LLBCVal) {aliasFuel : Nat}
    (hstep : ∀ k w, w ∈ vs →
      evalOwnPlace κ Φ elemApp γt (placeOffset p ⟨k * elemSz.raw⟩) w aliasFuel ⊣⊢@{IProp GF}
        iprop(∃ mv, live_place_pts T pc.env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) mv elem ∗
          concretizesApp κ elemApp w mv aliasFuel ∗
          evalOwnNoAddr κ Φ elemApp γt w aliasFuel)) :
    evalOwnPlaceArrayElems κ Φ elemApp p elemSz idx γt vs aliasFuel ⊣⊢@{IProp GF}
      iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
        ([∗list] i ↦ mv ∈ mvs,
          live_place_pts T pc.env (placeOffset p ⟨(idx + i) * elemSz.raw⟩) (.own 1) mv elem) ∗
        concretizesList κ aliasFuel (List.replicate vs.length elemApp) vs mvs ∗
        evalOwnNoAddrList κ Φ (List.replicate vs.length elemApp) γt vs aliasFuel) := by
  induction vs generalizing idx with
  | nil =>
    simp only [List.length_nil, List.replicate_zero]
    unfold evalOwnPlaceArrayElems concretizesList evalOwnNoAddrList
    isplit
    · iintro _
      iexists []
      isplitr; · { ipureintro; rfl }
      rw [BigSepL.bigSepL_nil.to_eq]
      isplitr; · itrivial
      isplitr; · itrivial
      itrivial
    · iintro ⟨%mvs, %hmvs, _, _, _⟩
      itrivial
  | cons w ws ih =>
    simp only [List.length_cons, List.replicate_succ]
    unfold evalOwnPlaceArrayElems evalOwnNoAddrList concretizesList
    have h0 := hstep idx w (by simp)
    have hih := ih (idx + 1) (fun k w' hw' => hstep k w' (by simp [hw']))
    isplit
    · iintro ⟨Hw, Hws⟩
      ihave Hw' := h0.mp $$ Hw
      icases Hw' with ⟨%mv, Hpts, Hc, Hna⟩
      ihave Hws' := hih.mp $$ Hws
      icases Hws' with ⟨%mvs, %hmvs, Hptss, Hcs, Hnas⟩
      iexists mv :: mvs
      isplitr; · { ipureintro; simp [hmvs] }
      dsimp only
      rw [BigSepL.bigSepL_cons.to_eq]
      simp only [Nat.add_zero]
      have hcomm : (fun i mv' =>
          live_place_pts (GF := GF) T pc.env (placeOffset p ⟨(idx + (i + 1)) * elemSz.raw⟩) (.own 1) mv' elem) =
          (fun i mv' =>
          live_place_pts (GF := GF) T pc.env (placeOffset p ⟨(idx + 1 + i) * elemSz.raw⟩) (.own 1) mv' elem) := by
        funext i mv'; rw [show idx + (i + 1) = idx + 1 + i by omega]
      rw [hcomm]
      isplitl [Hpts Hptss]
      · iframe Hpts Hptss
      isplitl [Hc Hcs]
      · iframe Hc Hcs
      · iframe Hna Hnas
    · iintro ⟨%mvs, %hmvs, Hptss, Hcs, Hna, Hnas⟩
      cases mvs with
      | nil => simp at hmvs
      | cons mv mvs' =>
        ihave Hptss2 := BigSepL.bigSepL_cons.mp $$ Hptss
        icases Hptss2 with ⟨Hpts, Hptss'⟩
        icases Hcs with ⟨Hc, Hcs'⟩
        have hcomm : (fun i mv' =>
            live_place_pts (GF := GF) T pc.env (placeOffset p ⟨(idx + (i + 1)) * elemSz.raw⟩) (.own 1) mv' elem) =
            (fun i mv' =>
            live_place_pts (GF := GF) T pc.env (placeOffset p ⟨(idx + 1 + i) * elemSz.raw⟩) (.own 1) mv' elem) := by
          funext i mv'; rw [show idx + (i + 1) = idx + 1 + i by omega]
        isplitl [Hpts Hc Hna]
        · simp only [Nat.add_zero]
          iapply h0.mpr; iexists mv; iframe Hpts Hc Hna
        · iapply hih.mpr; iexists mvs'; isplitr; · { ipureintro; simpa using hmvs }
          isplitl [Hptss']
          · rw [← hcomm]; iexact Hptss'
          · iframe Hcs' Hnas

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem tupleFieldsAligned_implies
    (p : MrPlace) (fields : List (Offset × Ty))
    (hal : tupleFieldsAligned T p fields = true) :
    ∀ (f : Offset × Ty), f ∈ fields →
      ∀ (fsz : Size) (fal : Align),
        Ty.layout? T f.2 = some (.Sized fsz fal) →
        fal.isAligned (p.ptr.thin_pointer.addr + Size.bytes f.1) = true := by
  unfold tupleFieldsAligned at hal
  intro f hf fsz fal hlay
  induction fields with
  | nil => cases hf
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hal
    cases hf with
    | head _ =>
      have h1 := hal.1
      rw [hlay] at h1
      simpa using h1
    | tail _ hmem =>
      exact ih hal.2 hmem

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem intervalsDisjoint_to_forall
    (xs ys : List (Offset × Size))
    (hdisj : intervalsDisjoint xs ys = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw := by
  unfold intervalsDisjoint at hdisj
  intro a ha b hb
  induction xs with
  | nil => cases ha
  | cons x xs' ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hdisj
    cases ha with
    | head _ =>
      have hx := hdisj.1
      clear ih hdisj
      induction ys with
      | nil => cases hb
      | cons y ys' ihy =>
        simp only [List.all_cons, Bool.and_eq_true] at hx
        cases hb with
        | head _ =>
          have hxy := hx.1
          simp only [decide_eq_true_eq] at hxy
          exact hxy
        | tail _ hb' => exact ihy hb' hx.2
    | tail _ ha' =>
      exact ih hdisj.2 ha'

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem pairwise_append_of_disjoint
    {α : Type _} {R : α → α → Prop}
    {xs ys : List α}
    (hxs : List.Pairwise R xs) (hys : List.Pairwise R ys)
    (hcross : ∀ a ∈ xs, ∀ b ∈ ys, R a b) :
    List.Pairwise R (xs ++ ys) := by
  induction xs with
  | nil => simpa using hys
  | cons x xs' ih =>
    simp only [List.cons_append, List.pairwise_cons] at hxs ⊢
    refine ⟨?_, ih hxs.2 (fun a ha b hb => hcross a (by simp [ha]) b hb)⟩
    intro z hz
    simp only [List.mem_append] at hz
    rcases hz with hz | hz
    · exact hxs.1 z hz
    · exact hcross x (by simp) z hz

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tagBytesCheck_of_bytesSatisfyKey
    (e : Offset × IntType × Int)
    (bs : List ByteVal)
    (hbound : e.1.raw + e.2.1.size.raw ≤ bs.length)
    (hbsk : BytesSatisfyKey T bs (e.1, e.2.1.size) (toUnsignedIvs e.2.1 [(e.2.2, e.2.2 + 1)])) :
    tagBytesCheck T e (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat) := by
  unfold tagBytesCheck
  unfold BytesSatisfyKey at hbsk
  dsimp only at hbsk
  rcases hbsk with ⟨_, _, sub, u, hsub, hdec, hmem⟩
  have h1 : Size.bytes e.1 = Int.ofNat e.1.bytesNat := rfl
  have h2 : e.2.1.size.bytes = Int.ofNat e.2.1.size.bytesNat := rfl
  rw [h1, h2, subsliceWithLengthM_eq_subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat hbound] at hsub
  cases hsub
  refine ⟨subsliceBytes_length bs e.1.bytesNat e.2.1.size.bytesNat hbound, fun _ => ⟨u, hdec, hmem⟩⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bytesSatisfyKey_of_tagBytesCheck
    (e : Offset × IntType × Int)
    (bs : List ByteVal)
    (hbound : e.1.raw + e.2.1.size.raw ≤ bs.length)
    (htag : tagBytesCheck T e (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat))
    (hpos : 0 < e.2.1.size.raw) :
    BytesSatisfyKey T bs (e.1, e.2.1.size) (toUnsignedIvs e.2.1 [(e.2.2, e.2.2 + 1)]) := by
  unfold tagBytesCheck at htag
  unfold BytesSatisfyKey
  dsimp only
  have h1 : Size.bytes e.1 = Int.ofNat e.1.bytesNat := rfl
  have h2 : e.2.1.size.bytes = Int.ofNat e.2.1.size.bytesNat := rfl
  refine ⟨hpos, hbound, subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat, ?_⟩
  rcases htag.2 hpos with ⟨u, hdec, hmem⟩
  refine ⟨u, ?_, hdec, hmem⟩
  rw [h1, h2, subsliceWithLengthM_eq_subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat hbound]

omit [LLBCBaseGS GF] in
private theorem live_place_pts_raw_iff_slice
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
      isplitr; · { ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩ }
      iexact Hi
    · isplitr; · { ipureintro; exact hp.2.2.2.2.2.2 }
      iexact Hs
  · iintro ⟨%id, %off, ⟨%kind, %ba, %asz, %aal, %sz', %al', %hp, #Hi⟩, %hlen, Hs⟩
    iexists id, kind, ba, asz, aal, off, sz', al'
    have hsz : sz' = sz := by cases hp.2.2.2.1; rfl
    isplitr
    · ipureintro
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hsz ▸ hlen⟩
    iframe Hi Hs

omit [Target T] [LLBCBaseGS GF] in
private theorem live_slice_pts_extract_hasz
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
private theorem bigSepL_live_slice_pts_extract_hasz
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
      iapply (live_slice_pts_extract_hasz id (f_off x) dq kind ba asz aal hx)
      iframe Hi Hx
    · have hxs : (xs'.map (fun x => (f_bs x).length)).sum > 0 := by omega
      iintro ⟨#Hi, _, Hxs⟩
      iapply (ih hxs)
      iframe Hi Hxs

omit [Target T] [LLBCBaseGS GF] in
private theorem bigSepL_live_slice_pts_nil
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
private theorem bigSepL_live_slice_pts_iff_raw_and_alive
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
      ihave H1 := hx.mp $$ [Hi Hx]; · iframe Hi Hx
      icases H1 with ⟨_, Hrx, Hax⟩
      ihave H2 := ih.mp $$ [Hi Hxs]; · iframe Hi Hxs
      icases H2 with ⟨_, Hrxs, Haxs⟩
      isplitr; · iexact Hi
      iframe Hrx Hrxs
      iapply hadd.mpr; iframe Hax Haxs
    · iintro ⟨#Hi, ⟨Hrx, Hrxs⟩, Ha⟩
      ihave Ha2 := hadd.mp $$ Ha
      icases Ha2 with ⟨Hax, Haxs⟩
      ihave H1 := hx.mpr $$ [Hi Hrx Hax]; · iframe Hi Hrx Hax
      icases H1 with ⟨_, Hx⟩
      ihave H2 := ih.mpr $$ [Hi Hrxs Haxs]; · iframe Hi Hrxs Haxs
      icases H2 with ⟨_, Hxs⟩
      iframe Hi Hx Hxs

omit [LLBCBaseGS GF] in
private theorem live_slice_pts_split_intervals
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
    rw [(bigSepL_live_slice_pts_nil (T := T) (GF := GF) ivs (fun iv => ⟨off.bytesNat + iv.1.bytesNat⟩)
      (fun iv => subsliceBytes ([] : List ByteVal) iv.1.bytesNat iv.2.bytesNat) id dq hiv0).to_eq]
    rw [(bigSepL_live_slice_pts_nil (T := T) (GF := GF) (complementGaps totalSize ivs) (fun g => ⟨off.bytesNat + g.1.bytesNat⟩)
      (fun g => subsliceBytes ([] : List ByteVal) g.1.bytesNat g.2.bytesNat) id dq hg0).to_eq]
    isplit
    · iintro ⟨#Hi, _⟩; isplitr; · iexact Hi
      isplitr <;> itrivial
    · iintro ⟨#Hi, _, _⟩; isplitr; · iexact Hi
      itrivial
  · have hpos : totalSize.bytesNat > 0 := by omega
    by_cases hasz : asz.bytesNat > 0
    · have hall := live_slice_pts_iff_raw_and_alive_nat (T := T) (GF := GF) id off dq kind ba asz aal hasz bs
      have hivs := bigSepL_live_slice_pts_iff_raw_and_alive (T := T) (GF := GF) ivs
        (fun iv => ⟨off.bytesNat + iv.1.bytesNat⟩)
        (fun iv => subsliceBytes bs iv.1.bytesNat iv.2.bytesNat) id dq kind ba asz aal hasz
      have hgs := bigSepL_live_slice_pts_iff_raw_and_alive (T := T) (GF := GF) (complementGaps totalSize ivs)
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
        · iintro H; ihave H2 := hs.mp $$ H; icases H2 with ⟨H1, H2, _⟩; iframe H1 H2
        · iintro ⟨H1, H2⟩; iapply hs.mpr; iframe H1 H2
      isplit
      · iintro ⟨#Hi, Hs⟩
        ihave H1 := hall.mp $$ [Hi Hs]; · iframe Hi Hs
        icases H1 with ⟨_, Hr, Ha⟩
        ihave H2 := hsplit.mp $$ Hr; icases H2 with ⟨Hrivs, Hrgs⟩
        ihave H3 := hadd.mp $$ Ha; icases H3 with ⟨Haivs, Hags⟩
        ihave Hivs := hivs.mpr $$ [Hi Hrivs Haivs]; · iframe Hi Hrivs Haivs
        icases Hivs with ⟨_, Hivs'⟩
        ihave Hgs := hgs.mpr $$ [Hi Hrgs Hags]; · iframe Hi Hrgs Hags
        icases Hgs with ⟨_, Hgs'⟩
        iframe Hi Hivs' Hgs'
      · iintro ⟨#Hi, Hivs, Hgs⟩
        ihave H1 := hivs.mp $$ [Hi Hivs]; · iframe Hi Hivs
        icases H1 with ⟨_, Hrivs, Haivs⟩
        ihave H2 := hgs.mp $$ [Hi Hgs]; · iframe Hi Hgs
        icases H2 with ⟨_, Hrgs, Hags⟩
        ihave H3 := hall.mpr $$ [Hi Hrivs Hrgs Haivs Hags]
        · iframe Hi
          isplitl [Hrivs Hrgs]
          · iapply hsplit.mpr; iframe Hrivs Hrgs
          · iapply hadd.mpr; iframe Haivs Hags
        icases H3 with ⟨_, Hs⟩
        iframe Hi Hs
    · isplit
      · iintro ⟨#Hi, Hs⟩
        ihave %hcontra := (live_slice_pts_extract_hasz id off dq kind ba asz aal (by
          rw [hlen]; simpa [Size.bytesNat] using hpos)) $$ [Hi Hs]
        · iframe Hi Hs
        exact False.elim (hasz hcontra)
      · iintro ⟨#Hi, Hivs, Hgs⟩
        by_cases h1 : (ivs.map (fun iv => (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat).length)).sum > 0
        · ihave %hcontra := (bigSepL_live_slice_pts_extract_hasz ivs
            (fun iv => ⟨off.bytesNat + iv.1.bytesNat⟩)
            (fun iv => subsliceBytes bs iv.1.bytesNat iv.2.bytesNat) id dq kind ba asz aal h1) $$ [Hi Hivs]
          · iframe Hi Hivs
          exact False.elim (hasz hcontra)
        · have h2 : ((complementGaps totalSize ivs).map
              (fun g => (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length)).sum > 0 := by
            rw [hg_len]; rw [hiv_len] at h1; omega
          ihave %hcontra := (bigSepL_live_slice_pts_extract_hasz (complementGaps totalSize ivs)
            (fun g => ⟨off.bytesNat + g.1.bytesNat⟩)
            (fun g => subsliceBytes bs g.1.bytesNat g.2.bytesNat) id dq kind ba asz aal h2) $$ [Hi Hgs]
          · iframe Hi Hgs
          exact False.elim (hasz hcontra)

omit [LLBCBaseGS GF] in
private theorem live_slice_pts_recombine_intervals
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
    congr 1; apply List.map_congr_left
    intro iv hiv; exact hl_iv iv hiv
  have hg_len : ((complementGaps totalSize ivs).map (fun g => (f_g g).length)).sum =
      ((complementGaps totalSize ivs).map (fun g => g.2.bytesNat)).sum := by
    congr 1; apply List.map_congr_left
    intro g hg; exact hl_g g hg
  have hsum := complementGaps_sum totalSize ivs hb hpw
  by_cases hzero : totalSize.bytesNat = 0
  · iintro ⟨#Hi, _, _⟩
    iexists []
    isplitr
    · ipureintro
      have hlen0 : ([] : List ByteVal).length = totalSize.raw := by
        simpa [Size.bytesNat] using hzero.symm
      refine ⟨hlen0, ?_, ?_⟩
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
    · have hivs := bigSepL_live_slice_pts_iff_raw_and_alive (T := T) (GF := GF) ivs
        (fun iv => ⟨off.bytesNat + iv.1.bytesNat⟩) f_iv id dq kind ba asz aal hasz
      have hgs := bigSepL_live_slice_pts_iff_raw_and_alive (T := T) (GF := GF) (complementGaps totalSize ivs)
        (fun g => ⟨off.bytesNat + g.1.bytesNat⟩) f_g id dq kind ba asz aal hasz
      iintro ⟨#Hi, Hivs, Hgs⟩
      ihave H1 := hivs.mp $$ [Hi Hivs]; · iframe Hi Hivs
      icases H1 with ⟨_, Hrivs, Haivs⟩
      ihave H2 := hgs.mp $$ [Hi Hgs]; · iframe Hi Hgs
      icases H2 with ⟨_, Hrgs, Hags⟩
      ihave Hbs := hrec $$ [Hrivs Hrgs]; · iframe Hrivs Hrgs
      icases Hbs with ⟨%bs, %hbs, Hraw⟩
      iexists bs
      isplitr; · { ipureintro; exact hbs }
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
      ihave Hfin := hall.mpr $$ [Hi Hraw Haivs Hags]
      · iframe Hi Hraw; iapply hadd; iframe Haivs Hags
      icases Hfin with ⟨_, Hs⟩
      iexact Hs
    · iintro ⟨#Hi, Hivs, Hgs⟩
      by_cases h1 : (ivs.map (fun iv => (f_iv iv).length)).sum > 0
      · ihave %hcontra := (bigSepL_live_slice_pts_extract_hasz ivs
          (fun iv => ⟨off.bytesNat + iv.1.bytesNat⟩) f_iv id dq kind ba asz aal h1) $$ [Hi Hivs]
        · iframe Hi Hivs
        exact False.elim (hasz hcontra)
      · have h2 : ((complementGaps totalSize ivs).map (fun g => (f_g g).length)).sum > 0 := by
          rw [hg_len]; rw [hiv_len] at h1; omega
        ihave %hcontra := (bigSepL_live_slice_pts_extract_hasz (complementGaps totalSize ivs)
          (fun g => ⟨off.bytesNat + g.1.bytesNat⟩) f_g id dq kind ba asz aal h2) $$ [Hi Hgs]
        · iframe Hi Hgs
        exact False.elim (hasz hcontra)

omit [Target T] [LLBCBaseGS GF] in
private theorem bigSepL_intervals_exists_to_fun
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
    iintro _
    iexists (fun _ => [])
    isplitr; · { ipureintro; intro _ h; cases h }
    rw [BigSepL.bigSepL_nil.to_eq]; itrivial
  | cons iv ivs' ih =>
    rw [BigSepL.bigSepL_cons.to_eq]
    simp only [List.pairwise_cons] at hpw
    iintro ⟨⟨%bs0, %hp0, H0⟩, Hrest⟩
    ihave Hih := (ih hpw.2) $$ Hrest
    icases Hih with ⟨%f', %hf', Hlist'⟩
    let f : Offset × Size → List ByteVal := fun z => if z = iv then bs0 else f' z
    have hagree : ∀ y ∈ ivs', f y = f' y := by
      intro y hy
      dsimp only [f]
      split
      · rename_i heq
        subst heq
        have hdisj := hpw.1 y hy
        have hzero : y.2.raw = 0 := by omega
        have h1 : bs0 = [] := List.eq_nil_of_length_eq_zero (by rw [hlen y bs0 hp0, hzero])
        have h2 : f' y = [] := List.eq_nil_of_length_eq_zero (by rw [hlen y (f' y) (hf' y hy), hzero])
        exact h1.trans h2.symm
      · rfl
    iexists f
    isplitr
    · ipureintro
      intro x hx
      cases hx with
      | head _ => dsimp only [f]; simp [hp0]
      | tail _ hmem => rw [hagree x hmem]; exact hf' x hmem
    · rw [BigSepL.bigSepL_cons.to_eq]
      isplitl [H0]
      · dsimp only [f]; simp; iexact H0
      · have heqList : ∀ xs : List (Offset × Size), (∀ y ∈ xs, f y = f' y) →
            ([∗list] x ∈ xs, F x (f x)) = ([∗list] x ∈ xs, F x (f' x)) := by
          intro xs hxs
          induction xs with
          | nil => rfl
          | cons y ys ihys =>
            rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
              hxs y (by simp), ihys (fun z hz => hxs z (by simp [hz]))]
        rw [heqList ivs' hagree]; iexact Hlist'

omit [LLBCBaseGS GF] in
private theorem tuple_fields_valid_iff_bigSepL2
    (env : GlobalEnv (BasicMem T)) (fields : List (Offset × Ty)) (mvs : List MrValue)
    (hlen : mvs.length = fields.length) :
    tuple_fields_valid (GF := GF) T env mvs fields ⊣⊢@{IProp GF}
      [∗list] f;mv ∈ fields;mvs, val_valid T env mv f.2 := by
  induction fields generalizing mvs with
  | nil =>
    cases mvs with
    | nil =>
      unfold tuple_fields_valid
      isplit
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
      · iintro ⟨Hv, Hvs⟩
        rw [BigSepL2.bigSepL2_cons.to_eq]
        isplitl [Hv]; · iexact Hv
        · iapply hih.mp; iexact Hvs
      · iintro H
        ihave H2 := BigSepL2.bigSepL2_cons.mp $$ H
        icases H2 with ⟨Hv, Hvs⟩
        isplitl [Hv]; · iexact Hv
        · iapply hih.mpr; iexact Hvs

omit [LLBCBaseGS GF] in
private theorem val_valid_tuple_iff
    (env : GlobalEnv (BasicMem T)) (mvs : List MrValue)
    (fields : List (Offset × Ty)) (head : TupleHeadLayout) :
    val_valid (GF := GF) T env (.Tuple mvs) (.Tuple fields head none) ⊣⊢@{IProp GF}
      ⌜mvs.length = fields.length⌝ ∗
        [∗list] f;mv ∈ fields;mvs, val_valid T env mv f.2 := by
  conv => lhs; unfold val_valid
  isplit
  · iintro ⟨%hlen, H⟩
    have hlen' : mvs.length = fields.length := Int.ofNat.inj (by simpa [SpecList.len] using hlen)
    isplitr; · { ipureintro; exact hlen' }
    iapply (tuple_fields_valid_iff_bigSepL2 env fields mvs hlen').mp
    iexact H
  · iintro ⟨%hlen, H⟩
    isplitr; · { ipureintro; simpa [SpecList.len] using congrArg Int.ofNat hlen }
    iapply (tuple_fields_valid_iff_bigSepL2 env fields mvs hlen).mpr
    iexact H

omit [LLBCBaseGS GF] in
private theorem val_valid_enum_iff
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

omit [LLBCBaseGS GF] in
private theorem bigSepL2_tuple_fields_of_live_slice_pts
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (pty : Ty)
    (id : AllocId) (off : Offset)
    (vSized : List (Offset × Ty)) (mvs : List MrValue) (bs : List ByteVal)
    (hlay_fields : ∀ f ∈ vSized, ∃ fsz fal, Ty.layout? T f.2 = some (.Sized fsz fal))
    (halign : tupleFieldsAligned T p vSized = true)
    (hbounds : ∀ f ∈ vSized, ∀ fsz fal, Ty.layout? T f.2 = some (.Sized fsz fal) →
      f.1.raw + fsz.raw ≤ bs.length)
    (hdec : ∀ i (hi : i < vSized.length) (hm : i < mvs.length),
      ∀ fsz fal, Ty.layout? T (vSized[i]'hi).2 = some (.Sized fsz fal) →
      OptionT.run (Ty.decode T (vSized[i]'hi).2
        (subsliceBytes bs (vSized[i]'hi).1.bytesNat fsz.bytesNat)) = ITree.ret (some (mvs[i]'hm)))
    (hlen : mvs.length = vSized.length) :
    place_meta T p pty id off ∗
      ([∗list] f;mv ∈ vSized;mvs, val_valid T env mv f.2) ∗
      ([∗list] iv ∈ tupleFieldIntervals T vSized,
        live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1)
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ⊢@{IProp GF}
      [∗list] f;mv ∈ vSized;mvs,
        live_place_pts T env (placeOffset p f.1) (.own 1) mv f.2 := by
  induction vSized generalizing mvs with
  | nil =>
    cases mvs with
    | nil =>
      iintro _
      iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr
      itrivial
    | cons _ _ => simp at hlen
  | cons f fs ih =>
    cases mvs with
    | nil => simp at hlen
    | cons mv mvs' =>
      rcases hlay_fields f (by simp) with ⟨fsz, fal, hlayf⟩
      have halign_all := tupleFieldsAligned_implies p (f :: fs) halign
      have hf_align := halign_all f (by simp) fsz fal hlayf
      have hfs_align : tupleFieldsAligned T p fs = true := by
        unfold tupleFieldsAligned at halign ⊢
        simp only [List.all_cons, Bool.and_eq_true] at halign
        exact halign.2
      have hsub_len : (subsliceBytes bs f.1.bytesNat fsz.bytesNat).length = fsz.bytesNat :=
        subsliceBytes_length bs f.1.bytesNat fsz.bytesNat (hbounds f (by simp) fsz fal hlayf)
      have hdec0 := hdec 0 (by simp) (by simp) fsz fal hlayf
      have hshift : place_meta (GF := GF) T p pty id off ⊢
          place_meta T (placeOffset p f.1) f.2 id ⟨off.bytesNat + f.1.bytesNat⟩ :=
        place_meta_shift T p pty f.2 id off f.1 fsz fal hlayf hf_align
      have htf : tupleFieldIntervals T (f :: fs) = (f.1, fsz) :: tupleFieldIntervals T fs := by
        simp [tupleFieldIntervals, hlayf]
      rw [htf, BigSepL.bigSepL_cons.to_eq, BigSepL2.bigSepL2_cons.to_eq, BigSepL2.bigSepL2_cons.to_eq]
      iintro ⟨#Hm, ⟨#Hvf, Hvfs⟩, Hsf, Hsfs⟩
      ihave Hmf := hshift $$ Hm
      have hraw := (live_place_pts_raw_iff_slice (GF := GF) env (placeOffset p f.1) (.own 1)
        (subsliceBytes bs f.1.bytesNat fsz.bytesNat) f.2 fsz fal hlayf).mpr
      have hih := ih mvs'
        (fun g hg => hlay_fields g (by simp [hg]))
        hfs_align
        (fun g hg => hbounds g (by simp [hg]))
        (fun i hi hm => hdec (i + 1) (by simp [hi]) (by simp [hm]))
        (by simpa using hlen)
      ihave Hraw_f := hraw $$ [Hmf Hsf]
      · iexists id, ⟨off.bytesNat + f.1.bytesNat⟩
        isplitr; · iexact Hmf
        isplitr; · { ipureintro; exact hsub_len }
        iexact Hsf
      ihave Hres_f := (live_place_pts_of_decode (GF := GF) env (placeOffset p f.1) (.own 1) mv
        (subsliceBytes bs f.1.bytesNat fsz.bytesNat) f.2 hdec0) $$ Hraw_f Hvf
      isplitl [Hres_f]
      · iexact Hres_f
      · iapply hih
        isplitr; · iexact Hm
        isplitl [Hvfs]; · iexact Hvfs
        · iexact Hsfs

omit [LLBCBaseGS GF] in
private theorem bigSepL2_tuple_fields_to_live_slice_pts
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (pty : Ty)
    (id : AllocId) (off : Offset)
    (vSized : List (Offset × Ty)) (mvs : List MrValue)
    (hlay_fields : ∀ f ∈ vSized, ∃ fsz fal, Ty.layout? T f.2 = some (.Sized fsz fal))
    (halign : tupleFieldsAligned T p vSized = true)
    (hpw : List.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw)
      (tupleFieldIntervals T vSized))
    (hlen : mvs.length = vSized.length) :
    place_meta T p pty id off ∗
      ([∗list] f;mv ∈ vSized;mvs,
        live_place_pts T env (placeOffset p f.1) (.own 1) mv f.2) ⊢@{IProp GF}
      ∃ f_iv : Offset × Size → List ByteVal,
        ⌜(∀ i (hi : i < vSized.length) (hm : i < mvs.length),
            ∀ fsz fal, Ty.layout? T (vSized[i]'hi).2 = some (.Sized fsz fal) →
              (f_iv ((vSized[i]'hi).1, fsz)).length = fsz.bytesNat ∧
              OptionT.run (Ty.decode T (vSized[i]'hi).2 (f_iv ((vSized[i]'hi).1, fsz))) =
                ITree.ret (some (mvs[i]'hm))) ∧
          (∀ iv ∈ tupleFieldIntervals T vSized, (f_iv iv).length = iv.2.raw)⌝ ∗
        ([∗list] f;mv ∈ vSized;mvs, val_valid T env mv f.2) ∗
        ([∗list] iv ∈ tupleFieldIntervals T vSized,
          live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f_iv iv)) := by
  classical
  induction vSized generalizing mvs with
  | nil =>
    cases mvs with
    | nil =>
      rw [BigSepL2.bigSepL2_nil.to_eq]
      simp only [tupleFieldIntervals, List.map_nil]
      iintro _
      iexists (fun _ => [])
      isplitr
      · ipureintro; refine ⟨fun _ hi => by simp at hi, fun _ hiv => by cases hiv⟩
      · rw [BigSepL2.bigSepL2_nil.to_eq, BigSepL.bigSepL_nil.to_eq]
        isplitr <;> itrivial
    | cons _ _ => simp at hlen
  | cons f fs ih =>
    cases mvs with
    | nil => simp at hlen
    | cons mv mvs' =>
      rcases hlay_fields f (by simp) with ⟨fsz, fal, hlayf⟩
      have halign_all := tupleFieldsAligned_implies p (f :: fs) halign
      have hf_align := halign_all f (by simp) fsz fal hlayf
      have hfs_align : tupleFieldsAligned T p fs = true := by
        unfold tupleFieldsAligned at halign ⊢
        simp only [List.all_cons, Bool.and_eq_true] at halign
        exact halign.2
      have htf : tupleFieldIntervals T (f :: fs) = (f.1, fsz) :: tupleFieldIntervals T fs := by
        simp [tupleFieldIntervals, hlayf]
      rw [htf] at hpw ⊢
      simp only [List.pairwise_cons] at hpw
      rw [BigSepL2.bigSepL2_cons.to_eq]
      have hshift : place_meta (GF := GF) T p pty id off ⊢
          place_meta T (placeOffset p f.1) f.2 id ⟨off.bytesNat + f.1.bytesNat⟩ :=
        place_meta_shift T p pty f.2 id off f.1 fsz fal hlayf hf_align
      have hih := ih mvs'
        (fun g hg => hlay_fields g (by simp [hg]))
        hfs_align
        hpw.2
        (by simpa using hlen)
      iintro ⟨#Hm, Hpf, Hpfs⟩
      ihave Hdec := (live_place_pts_decode env (placeOffset p f.1) (.own 1) mv f.2) $$ Hpf
      icases Hdec with ⟨%bs0, %hdec0, Hraw, #Hvf⟩
      ihave Hsl := (live_place_pts_raw_iff_slice (GF := GF) env (placeOffset p f.1) (.own 1) bs0 f.2 fsz fal hlayf).mp $$ Hraw
      icases Hsl with ⟨%id0, %off0, #Hm0, %hlen0, Hs0⟩
      ihave Hmf := hshift $$ Hm
      ihave %heq_meta := (place_meta_agree T (placeOffset p f.1) f.2 id id0 ⟨off.bytesNat + f.1.bytesNat⟩ off0) $$ Hmf Hm0
      obtain ⟨rfl, rfl⟩ := heq_meta
      ihave Hrest := hih $$ [Hm Hpfs]; · iframe Hm Hpfs
      icases Hrest with ⟨%f', %hf', Hv_rest, Hlist'⟩
      let f_new : Offset × Size → List ByteVal := fun z => if z = (f.1, fsz) then bs0 else f' z
      have hagree : ∀ y ∈ tupleFieldIntervals T fs, f_new y = f' y := by
        intro y hy
        dsimp only [f_new]
        split
        · rename_i heq
          have hdisj := hpw.1 y hy
          rcases Prod.ext_iff.mp heq with ⟨he1, he2⟩
          have he1' : y.1.raw = f.1.raw := congrArg Size.raw he1
          have he2' : y.2.raw = fsz.raw := congrArg Size.raw he2
          have hzero : y.2.raw = 0 := by rw [he1', he2'] at hdisj; omega
          have hlen_f' : (f' y).length = y.2.raw := hf'.2 y hy
          have hlen_bs0 : bs0.length = y.2.raw := by rw [he2']; simpa [Size.bytesNat] using hlen0
          exact (List.eq_nil_of_length_eq_zero (by omega)).trans
            (List.eq_nil_of_length_eq_zero (by omega)).symm
        · rfl
      iexists f_new
      isplitr
      · ipureintro
        refine ⟨?_, ?_⟩
        · intro i hi hm fsz' fal' hlay'
          cases i with
          | zero =>
            dsimp only [List.getElem_cons_zero] at hlay' ⊢
            rw [hlayf] at hlay'; cases hlay'
            dsimp only [f_new]; simp only [↓reduceIte]
            exact ⟨hlen0, hdec0⟩
          | succ j =>
            dsimp only [List.getElem_cons_succ] at hlay' ⊢
            have hj : j < fs.length := Nat.lt_of_succ_lt_succ hi
            have hm' : j < mvs'.length := Nat.lt_of_succ_lt_succ hm
            have hiv_mem : ((fs[j]'hj).1, fsz') ∈ tupleFieldIntervals T fs := by
              unfold tupleFieldIntervals
              rw [List.mem_map]
              exact ⟨fs[j]'hj, List.getElem_mem hj, by simp [hlay']⟩
            rw [hagree _ hiv_mem]
            exact hf'.1 j hj hm' fsz' fal' hlay'
        · intro iv hiv
          cases hiv with
          | head _ => dsimp only [f_new]; simp only [↓reduceIte]; simpa [Size.bytesNat] using hlen0
          | tail _ hmem =>
            have hmem' : iv ∈ tupleFieldIntervals T fs := hmem
            rw [hagree iv hmem']; exact hf'.2 iv hmem'
      · rw [BigSepL2.bigSepL2_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
        isplitl [Hv_rest]
        · isplitl []; · iexact Hvf
          · iexact Hv_rest
        · isplitl [Hs0]
          · dsimp only [f_new]; simp only [↓reduceIte]; iexact Hs0
          · have heqList : ∀ xs : List (Offset × Size), (∀ y ∈ xs, f_new y = f' y) →
                ([∗list] iv ∈ xs, live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f_new iv)) =
                ([∗list] iv ∈ xs, live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f' iv)) := by
              intro xs hxs
              induction xs with
              | nil => rfl
              | cons y ys ihys =>
                rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
                  hxs y (by simp), ihys (fun z hz => hxs z (by simp [hz]))]
            rw [heqList _ hagree]; iexact Hlist'

omit [LLBCBaseGS GF] in
private theorem bigSepL_tagger_entries_to_fun
    (entries : List (Offset × IntType × Int)) (id : AllocId) (off : Offset)
    (hpw : List.Pairwise (fun a b => rangeDisjoint a.1 a.2.1.size b.1 b.2.1.size = true) entries)
    (hpos : ∀ e ∈ entries, 0 < e.2.1.size.raw) :
    ([∗list] e ∈ entries,
      ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
        live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs) ⊢@{IProp GF}
      ∃ f_tag : Offset × Size → List ByteVal,
        ⌜(∀ e ∈ entries, tagBytesCheck T e (f_tag (e.1, e.2.1.size))) ∧
          (∀ iv ∈ entries.map (fun e => (e.1, e.2.1.size)), (f_tag iv).length = iv.2.raw)⌝ ∗
        ([∗list] iv ∈ entries.map (fun e => (e.1, e.2.1.size)),
          live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f_tag iv)) := by
  classical
  induction entries with
  | nil =>
    rw [BigSepL.bigSepL_nil.to_eq, List.map_nil]
    iintro _
    iexists (fun _ => [])
    isplitr; · { ipureintro; constructor <;> intro _ h <;> cases h }
    rw [BigSepL.bigSepL_nil.to_eq]; itrivial
  | cons e es ih =>
    rw [BigSepL.bigSepL_cons.to_eq, List.map_cons]
    simp only [List.pairwise_cons] at hpw
    iintro ⟨⟨%bs0, %ht0, Hs0⟩, Hrest⟩
    ihave Hih := (ih hpw.2 (fun y hy => hpos y (by simp [hy]))) $$ Hrest
    icases Hih with ⟨%f', %hf', Hlist'⟩
    let f_new : Offset × Size → List ByteVal := fun z => if z = (e.1, e.2.1.size) then bs0 else f' z
    have hdisj : ∀ y ∈ es, (y.1, y.2.1.size) ≠ (e.1, e.2.1.size) := by
      intro y hy heq
      have hrd := hpw.1 y hy
      have he1 : y.1 = e.1 := (Prod.ext_iff.mp heq).1
      have he2 : y.2.1.size = e.2.1.size := (Prod.ext_iff.mp heq).2
      have hpe := hpos e (by simp)
      unfold rangeDisjoint at hrd
      rw [he1, he2] at hrd
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hrd
      omega
    have hagree : ∀ y ∈ es, f_new (y.1, y.2.1.size) = f' (y.1, y.2.1.size) := by
      intro y hy; dsimp only [f_new]; simp [hdisj y hy]
    have hagree_iv : ∀ iv ∈ es.map (fun e => (e.1, e.2.1.size)), f_new iv = f' iv := by
      intro iv hiv; rw [List.mem_map] at hiv; rcases hiv with ⟨y, hy, rfl⟩; exact hagree y hy
    iexists f_new
    isplitr
    · ipureintro
      refine ⟨?_, ?_⟩
      · intro y hy
        cases hy with
        | head _ => dsimp only [f_new]; simp [ht0]
        | tail _ hmem => rw [hagree y hmem]; exact hf'.1 y hmem
      · intro iv hiv
        cases hiv with
        | head _ =>
          dsimp only [f_new]; simp only [↓reduceIte]
          unfold tagBytesCheck at ht0
          simpa [Size.bytesNat] using ht0.1
        | tail _ hmem =>
          have hiv' : iv ∈ es.map (fun e => (e.1, e.2.1.size)) := hmem
          rw [hagree_iv iv hiv']; exact hf'.2 iv hiv'
    · rw [BigSepL.bigSepL_cons.to_eq]
      isplitl [Hs0]
      · dsimp only [f_new]; simp only [↓reduceIte]; iexact Hs0
      · have heqList : ∀ xs : List (Offset × Size), (∀ y ∈ xs, f_new y = f' y) →
            ([∗list] iv ∈ xs, live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f_new iv)) =
            ([∗list] iv ∈ xs, live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f' iv)) := by
          intro xs hxs
          induction xs with
          | nil => rfl
          | cons y ys ihys =>
            rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
              hxs y (by simp), ihys (fun z hz => hxs z (by simp [hz]))]
        rw [heqList _ hagree_iv]; iexact Hlist'

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tuple_wf_intervals_props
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
    | mk hsz hal =>
      simp only [h] at hlay
      cases hlay
      rfl
  have hhead_end_le : vHead.«end».raw ≤ size.raw := by
    rw [← hhead_sz]
    unfold TupleHeadLayout.headSizeAndAlign
    exact Size.le_alignTo vHead.«end» vHead.align
  obtain ⟨hf_raw, hpw_raw⟩ := Ty.wf_tuple_none T prog vSized vHead hwf
  have hfields : ∀ f ∈ vSized, ∃ fsz fal, Ty.layout? T f.2 = some (.Sized fsz fal) ∧
      f.1.raw + fsz.raw ≤ size.raw := by
    intro f hf
    rcases (hf_raw f hf).2 with ⟨fsz, fal, hlayf, hle⟩
    exact ⟨fsz, fal, hlayf, Nat.le_trans hle hhead_end_le⟩
  have hivs_bound : ∀ iv ∈ tupleFieldIntervals T vSized, iv.1.raw + iv.2.raw ≤ size.raw := by
    intro iv hiv
    unfold tupleFieldIntervals at hiv
    rw [List.mem_map] at hiv
    rcases hiv with ⟨f, hf, rfl⟩
    rcases hfields f hf with ⟨fsz, fal, hlayf, hle⟩
    simp only [hlayf]; exact hle
  have hpw : List.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw)
      (tupleFieldIntervals T vSized) := by
    unfold tupleFieldIntervals
    rw [List.pairwise_map]
    refine hpw_raw.imp ?_
    intro a b ⟨sza, ala, szb, alb, hlaya, hlayb, hdisj⟩
    simp only [hlaya, hlayb]
    exact hdisj
  exact ⟨hhead_sz, hfields, hivs_bound, hpw⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem bigSepL_append {α : Type _} (xs ys : List α) (F : α → IProp GF) :
    ([∗list] x ∈ xs ++ ys, F x) ⊣⊢@{IProp GF} ([∗list] x ∈ xs, F x) ∗ [∗list] x ∈ ys, F x := by
  induction xs with
  | nil =>
    simp only [List.nil_append]
    rw [BigSepL.bigSepL_nil.to_eq]
    isplit
    · iintro H; isplitr; · itrivial
      · iexact H
    · iintro ⟨_, H⟩; iexact H
  | cons x xs' ih =>
    simp only [List.cons_append]
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
    isplit
    · iintro ⟨H0, Hrest⟩
      ihave H2 := ih.mp $$ Hrest
      icases H2 with ⟨H1, H2⟩
      isplitl [H0 H1]; · iframe H0 H1
      · iexact H2
    · iintro ⟨⟨H0, H1⟩, H2⟩
      isplitl [H0]; · iexact H0
      · iapply ih.mpr; iframe H1 H2

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem bigSepL_map_eq {α β : Type _} (xs : List α) (f : α → β) (F : β → IProp GF) :
    ([∗list] y ∈ xs.map f, F y) = ([∗list] x ∈ xs, F (f x)) := by
  induction xs with
  | nil => simp only [List.map_nil]; rfl
  | cons x xs' ih =>
    simp only [List.map_cons]
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, ih]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
private theorem bytes_eq_of_intervals_and_gaps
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
      rw [heq] at g1'
      exact Option.some.inj (g1'.symm.trans g2')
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
      rw [heq] at g1'
      exact Option.some.inj (g1'.symm.trans g2')

omit [LLBCBaseGS GF] in
theorem live_place_pts_enum_fields_split
    (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (d : Int) (mvs : List MrValue)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (vSized : List (Offset × Ty)) (vHead : TupleHeadLayout)
    (hwf : Ty.Wf T env.prog (.Enum vmap dt disc size align))
    (hget : vmap.get d = some var)
    (hvar : var.ty = .Tuple vSized vHead none)
    (hdisj : intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true)
    (halign : tupleFieldsAligned T p vSized = true) :
    live_place_pts (GF := GF) T env p (.own 1) (.Variant d (.Tuple mvs)) (.Enum vmap dt disc size align) ⊣⊢@{IProp GF}
      iprop(∃ id off, place_meta T p (.Enum vmap dt disc size align) id off ∗
        ⌜mvs.length = vSized.length⌝ ∗
        ([∗list] f;mv ∈ vSized;mvs,
          live_place_pts T env (placeOffset p f.1) (.own 1) mv f.2) ∗
        ([∗list] e ∈ var.tagger.entries,
          ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs) ∗
        ([∗list] g ∈ complementGaps size (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs)) := by
  obtain ⟨hvar_wf, ⟨var_al, hvar_lay, _⟩, _, htag_pw_rd, htag_props, htag_iv_bounds, htag_iv_pw⟩ :=
    enum_variant_wf_props T env.prog vmap dt disc size align hwf d var hget
  rw [hvar] at hvar_wf hvar_lay
  obtain ⟨hhead_sz, hfields_props, hfields_bounds, hfields_pw⟩ :=
    tuple_wf_intervals_props env.prog vSized vHead size var_al hvar_wf hvar_lay
  have hlay_fields : ∀ f ∈ vSized, ∃ fsz fal, Ty.layout? T f.2 = some (.Sized fsz fal) :=
    fun f hf => let ⟨fsz, fal, hlf, _⟩ := hfields_props f hf; ⟨fsz, fal, hlf⟩
  have hdisj_all := intervalsDisjoint_to_forall (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) hdisj
  let ivs := tupleFieldIntervals T vSized ++ taggerIntervals var.tagger
  have hivs_bound : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ size.raw := by
    intro iv hiv
    simp only [ivs, List.mem_append] at hiv
    rcases hiv with h1 | h2
    · exact hfields_bounds iv h1
    · exact htag_iv_bounds iv h2
  have hivs_pw : List.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) ivs :=
    pairwise_append_of_disjoint hfields_pw htag_iv_pw hdisj_all
  have hivs_all_pw := complementGaps_pairwise size ivs hivs_bound hivs_pw
  isplit
  · iintro H
    ihave Hraw := (live_place_pts_enum_to_raw_tagger env p (.own 1) d (.Tuple mvs) vmap dt disc size align var hwf hget) $$ H
    icases Hraw with ⟨%id, %off, %bs, %var_al', %hinfo, #Hm, #Hv_var, Htag, Hgaps, _⟩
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
      rw [hlayi] at hlayf''; cases hlayf''
      rw [← hblen] at hfit
      have hsub_eq := subsliceWithLengthM_eq_subsliceBytes bs (vSized[i]'hi).1.bytesNat fsz.bytesNat hfit
      change SpecList.subsliceWithLengthM bs (vSized[i]'hi).1.bytes fsz.bytes = _ at hsub_eq
      rw [hsub_eq] at hsub
      cases hsub
      exact hdi
    have htag_len : ∀ iv ∈ taggerIntervals var.tagger, (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat).length = iv.2.raw := by
      intro iv hiv
      exact subsliceBytes_length bs iv.1.bytesNat iv.2.bytesNat (hblen ▸ htag_iv_bounds iv hiv)
    have hgap_tag_len : ∀ g ∈ complementGaps size (taggerIntervals var.tagger),
        (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length = g.2.raw := by
      intro g hg
      have hgb := (complementGaps_mem_bounded size (taggerIntervals var.tagger) htag_iv_bounds htag_iv_pw g hg).1
      exact subsliceBytes_length bs g.1.bytesNat g.2.bytesNat (hblen ▸ hgb)
    have hm_copy : place_meta (GF := GF) T p (.Enum vmap dt disc size align) id off ⊢
        ∃ kind ba asz aal, alloc_info (T := T) id kind ba asz aal := by
      unfold place_meta
      iintro ⟨%kind, %ba, %asz, %aal, %esz, %eal, _, #Hi⟩
      iexists kind, ba, asz, aal; iexact Hi
    ihave Halloc := hm_copy $$ Hm
    icases Halloc with ⟨%kind, %ba, %asz, %aal, #Hi⟩
    have htag_map_eq : ([∗list] iv ∈ taggerIntervals var.tagger,
        live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1)
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) =
        ([∗list] e ∈ var.tagger.entries,
          live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1)
            (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)) :=
      bigSepL_map_eq var.tagger.entries (fun e => (e.1, e.2.1.size)) _
    have hrec_tag := live_slice_pts_recombine_intervals (T := T) (GF := GF) id off (.own 1) size
      (taggerIntervals var.tagger)
      (fun iv => subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)
      (fun g => subsliceBytes bs g.1.bytesNat g.2.bytesNat)
      kind ba asz aal htag_iv_bounds htag_iv_pw htag_len hgap_tag_len
    ihave Hbs_ex := hrec_tag $$ [Hi Htag Hgaps]
    · isplitr; · iexact Hi
      isplitl [Htag]; · rw [htag_map_eq]; iexact Htag
      · iexact Hgaps
    icases Hbs_ex with ⟨%bs', %hbs', Hbs'⟩
    have hbs_eq : bs' = bs :=
      bytes_eq_of_intervals_and_gaps size (taggerIntervals var.tagger) bs' bs
        hbs'.1 hblen htag_iv_bounds htag_iv_pw hbs'.2.1 hbs'.2.2
    have hbs_pts_eq : live_slice_pts (GF := GF) (T := T) id off (.own 1) bs' =
        live_slice_pts (GF := GF) (T := T) id off (.own 1) bs := by rw [hbs_eq]
    have hsplit_all := live_slice_pts_split_intervals (T := T) (GF := GF) id off (.own 1) size ivs bs
      kind ba asz aal hivs_bound hivs_pw hblen
    ihave Hall := hsplit_all.mp $$ [Hi Hbs']
    · isplitl [Hi]; · iexact Hi
      · rw [← hbs_pts_eq]; iexact Hbs'
    icases Hall with ⟨_, Hivs_sl, Hgaps_all⟩
    ihave Hivs_split := (bigSepL_append (GF := GF) (tupleFieldIntervals T vSized) (taggerIntervals var.tagger)
      (fun iv => live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1)
        (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat))).mp $$ [Hivs_sl]
    · have hivs_def : ([∗list] iv ∈ ivs,
          live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1)
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) =
          ([∗list] iv ∈ tupleFieldIntervals T vSized ++ taggerIntervals var.tagger,
          live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1)
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) := rfl
      rw [← hivs_def]; iexact Hivs_sl
    icases Hivs_split with ⟨Hfields_sl, Htag_sl⟩
    have hv_var_eq : val_valid (GF := GF) T env (.Tuple mvs) var.ty =
        val_valid T env (.Tuple mvs) (.Tuple vSized vHead none) := by rw [hvar]
    ihave Hv_sep2 := (val_valid_tuple_iff env mvs vSized vHead).mp $$ [Hv_var]
    · rw [← hv_var_eq]; iexact Hv_var
    icases Hv_sep2 with ⟨_, Hv_sep2⟩
    have hbounds_f : ∀ f ∈ vSized, ∀ fsz fal, Ty.layout? T f.2 = some (.Sized fsz fal) →
        f.1.raw + fsz.raw ≤ bs.length := by
      intro f hf fsz fal hlayf
      rcases hfields_props f hf with ⟨fsz', fal', hlayf', hle⟩
      rw [hlayf] at hlayf'; cases hlayf'
      omega
    ihave Hfields := (bigSepL2_tuple_fields_of_live_slice_pts env p (.Enum vmap dt disc size align)
      id off vSized mvs bs hlay_fields halign hbounds_f hdec_i hlen_mvs) $$ [Hm Hv_sep2 Hfields_sl]
    · isplitr; · iexact Hm
      isplitl [Hv_sep2]; · iexact Hv_sep2
      · iexact Hfields_sl
    have htag_wrap : ∀ es : List (Offset × IntType × Int),
        (∀ e ∈ es, 0 < e.2.1.size.raw ∧ e.1.raw + e.2.1.size.raw ≤ size.raw) →
        (∀ e ∈ es, 0 < e.2.1.size.raw →
          BytesSatisfyKey T bs (e.1, e.2.1.size) (toUnsignedIvs e.2.1 [(e.2.2, e.2.2 + 1)])) →
        ([∗list] iv ∈ es.map (fun e => (e.1, e.2.1.size)),
          live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1)
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ⊢@{IProp GF}
        [∗list] e ∈ es, ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs := by
      intro es hes_p hes_b
      induction es with
      | nil =>
        simp only [List.map_nil]; rw [BigSepL.bigSepL_nil.to_eq, BigSepL.bigSepL_nil.to_eq]
      | cons e es' ihes =>
        simp only [List.map_cons]; rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
        have he_p := hes_p e (by simp)
        have he_b := hes_b e (by simp) he_p.1
        have htc := tagBytesCheck_of_bytesSatisfyKey e bs (by omega) he_b
        iintro ⟨H0, Hrest⟩
        isplitl [H0]
        · iexists (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)
          isplitr; · { ipureintro; exact htc }
          · iexact H0
        · iapply (ihes (fun y hy => hes_p y (by simp [hy])) (fun y hy => hes_b y (by simp [hy])))
          iexact Hrest
    have hgap_wrap : ∀ gs : List (Offset × Size),
        (∀ g ∈ gs, g.1.raw + g.2.raw ≤ size.raw) →
        ([∗list] g ∈ gs,
          live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1)
            (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) ⊢@{IProp GF}
        [∗list] g ∈ gs, ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs := by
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
          isplitr; · { ipureintro; exact hsub_len }
          · iexact H0
        · iapply (ihgs (fun y hy => hgs_b y (by simp [hy])))
          iexact Hrest
    iexists id, off
    isplitr; · iexact Hm
    isplitr; · { ipureintro; exact hlen_mvs }
    isplitl [Hfields]; · iexact Hfields
    isplitl [Htag_sl]
    · iapply (htag_wrap var.tagger.entries (fun e he => let ⟨h1, _, h3⟩ := htag_props e he; ⟨h1, h3⟩) hbsk)
      have htag_def : ([∗list] iv ∈ taggerIntervals var.tagger,
          live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1)
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) =
          ([∗list] iv ∈ var.tagger.entries.map (fun e => (e.1, e.2.1.size)),
          live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1)
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) := rfl
      rw [← htag_def]; iexact Htag_sl
    · iapply (hgap_wrap (complementGaps size ivs)
        (fun g hg => (complementGaps_mem_bounded size ivs hivs_bound hivs_pw g hg).1))
      iexact Hgaps_all
  · iintro ⟨%id, %off, #Hm, %hlen, Hfields, Htag, Hgaps⟩
    have hm_info : place_meta (GF := GF) T p (.Enum vmap dt disc size align) id off ⊢
        ∃ kind ba asz aal, alloc_info (T := T) id kind ba asz aal := by
      unfold place_meta
      iintro ⟨%kind, %ba, %asz, %aal, %esz, %eal, _, #Hi⟩
      iexists kind, ba, asz, aal; iexact Hi
    ihave Halloc := hm_info $$ Hm
    icases Halloc with ⟨%kind, %ba, %asz, %aal, #Hi⟩
    ihave Hf_res := (bigSepL2_tuple_fields_to_live_slice_pts env p (.Enum vmap dt disc size align)
      id off vSized mvs hlay_fields halign hfields_pw hlen) $$ [Hm Hfields]
    · isplitr; · iexact Hm
      · iexact Hfields
    icases Hf_res with ⟨%f_fields, %hf_fields, #Hv_sep2, Hfields_sl⟩
    ihave Htag_res := (bigSepL_tagger_entries_to_fun var.tagger.entries id off htag_pw_rd
      (fun e he => (htag_props e he).1)) $$ Htag
    icases Htag_res with ⟨%f_tag, %hf_tag, Htag_sl⟩
    ihave Hgap_res := (bigSepL_intervals_exists_to_fun (complementGaps size ivs)
      (fun g bs => bs.length = g.2.bytesNat)
      (fun g bs => live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) bs)
      (hivs_all_pw.imp fun h => Or.inl h)
      (fun g bs hp => hp)) $$ Hgaps
    icases Hgap_res with ⟨%f_gap, %hf_gap, Hgaps_sl⟩
    let f_iv : Offset × Size → List ByteVal := fun iv =>
      if iv ∈ tupleFieldIntervals T vSized then f_fields iv else f_tag iv
    have hf_iv_fields : ∀ iv ∈ tupleFieldIntervals T vSized, f_iv iv = f_fields iv := by
      intro iv hiv; dsimp only [f_iv]; simp [hiv]
    have hf_iv_tag : ∀ iv ∈ taggerIntervals var.tagger, f_iv iv = f_tag iv := by
      intro iv hiv
      dsimp only [f_iv]
      split
      · rename_i hmem
        have hdisj := hdisj_all iv hmem iv hiv
        simp only [taggerIntervals, List.mem_map] at hiv
        rcases hiv with ⟨e, he, heq⟩
        have hpos := (htag_props e he).1
        have hsz_eq : iv.2 = e.2.1.size := by rw [← heq]
        rw [hsz_eq] at hdisj
        omega
      · rfl
    have hlen_iv : ∀ iv ∈ ivs, (f_iv iv).length = iv.2.raw := by
      intro iv hiv
      simp only [ivs, List.mem_append] at hiv
      rcases hiv with h1 | h2
      · rw [hf_iv_fields iv h1]; exact hf_fields.2 iv h1
      · rw [hf_iv_tag iv h2]; exact hf_tag.2 iv h2
    have heq_f : ∀ xs : List (Offset × Size), (∀ iv ∈ xs, f_iv iv = f_fields iv) →
        ([∗list] iv ∈ xs, live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f_fields iv)) =
        ([∗list] iv ∈ xs, live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f_iv iv)) := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons y ys ihys =>
        rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
          hxs y (by simp), ihys (fun z hz => hxs z (by simp [hz]))]
    have heq_t : ∀ xs : List (Offset × Size), (∀ iv ∈ xs, f_iv iv = f_tag iv) →
        ([∗list] iv ∈ xs, live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f_tag iv)) =
        ([∗list] iv ∈ xs, live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f_iv iv)) := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons y ys ihys =>
        rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
          hxs y (by simp), ihys (fun z hz => hxs z (by simp [hz]))]
    have hrec_all := live_slice_pts_recombine_intervals (T := T) (GF := GF) id off (.own 1) size ivs f_iv f_gap
      kind ba asz aal hivs_bound hivs_pw hlen_iv (fun g hg => hf_gap g hg)
    ihave Hbs_res := hrec_all $$ [Hi Hfields_sl Htag_sl Hgaps_sl]
    · isplitr; · iexact Hi
      isplitr [Hgaps_sl]
      · rw [show ivs = tupleFieldIntervals T vSized ++ taggerIntervals var.tagger from rfl,
          (bigSepL_append (GF := GF) (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) _).to_eq]
        isplitl [Hfields_sl]
        · rw [← heq_f (tupleFieldIntervals T vSized) hf_iv_fields]; iexact Hfields_sl
        · rw [← heq_t (taggerIntervals var.tagger) hf_iv_tag]
          have htag_sl_eq : ([∗list] iv ∈ taggerIntervals var.tagger,
              live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f_tag iv)) =
              ([∗list] iv ∈ var.tagger.entries.map (fun e => (e.1, e.2.1.size)),
              live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f_tag iv)) := rfl
          rw [htag_sl_eq]; iexact Htag_sl
      · iexact Hgaps_sl
    icases Hbs_res with ⟨%bs, %hbs, Hbs⟩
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
        unfold tupleFieldIntervals; rw [List.mem_map]
        exact ⟨vSized[i]'hi, List.getElem_mem hi, by simp [hlayi]⟩
      have hsub_eq_f := hbs.2.1 _ (List.mem_append_left _ hiv_mem)
      rw [hf_iv_fields _ hiv_mem] at hsub_eq_f
      obtain ⟨fsz', fal', hlayf', hfit⟩ := hfields_props _ (List.getElem_mem hi)
      rw [hlayi] at hlayf'; cases hlayf'
      rw [← hbs.1] at hfit
      have hsub_m := subsliceWithLengthM_eq_subsliceBytes bs (vSized[i]'hi).1.bytesNat fsz.bytesNat hfit
      change SpecList.subsliceWithLengthM bs (vSized[i]'hi).1.bytes fsz.bytes = _ at hsub_m
      rw [hsub_eq_f] at hsub_m
      exact ⟨fsz, fal, f_fields ((vSized[i]'hi).1, fsz), hlayi, hsub_m, hprop.2⟩
    ihave Hv_var := (val_valid_tuple_iff env mvs vSized vHead).mpr $$ [Hv_sep2]
    · isplitr; · { ipureintro; exact hlen }
      · iexact Hv_sep2
    have hv_var_eq : val_valid (GF := GF) T env (.Tuple mvs) var.ty =
        val_valid T env (.Tuple mvs) (.Tuple vSized vHead none) := by rw [hvar]
    ihave Hvv := (val_valid_imp_ValueValid T env (.Tuple mvs) var.ty) $$ [Hv_var]
    · rw [hv_var_eq]; iexact Hv_var
    icases Hvv with ⟨%hvv_var, #Hv_var'⟩
    have htag_bsk : ∀ e ∈ var.tagger.entries, 0 < e.2.1.size.raw →
        BytesSatisfyKey T bs (e.1, e.2.1.size) (toUnsignedIvs e.2.1 [(e.2.2, e.2.2 + 1)]) := by
      intro e he hpos
      have hiv_mem : (e.1, e.2.1.size) ∈ taggerIntervals var.tagger := by
        unfold taggerIntervals; rw [List.mem_map]; exact ⟨e, he, rfl⟩
      have hsub_eq_t := hbs.2.1 _ (List.mem_append_right _ hiv_mem)
      rw [hf_iv_tag _ hiv_mem] at hsub_eq_t
      have htc := hf_tag.1 e he
      rw [← hsub_eq_t] at htc
      have hfit : e.1.raw + e.2.1.size.raw ≤ bs.length := by rw [hbs.1]; exact (htag_props e he).2.2
      exact bytesSatisfyKey_of_tagBytesCheck e bs hfit htc hpos
    have hdec_enum : OptionT.run ((Ty.Enum vmap dt disc size align).decode T bs) =
        ITree.ret (some (.Variant d (.Tuple mvs))) :=
      Ty.decode_enum_of_tagger_bytes env.prog vmap dt disc size align d var (.Tuple mvs) bs
        hwf hget hvv_var hbs.1 hvar_dec_bs htag_bsk
    have hlay_enum : Ty.layout? T (.Enum vmap dt disc size align) = some (.Sized size align) := rfl
    ihave Hraw_enum := (live_place_pts_raw_iff_slice (GF := GF) env p (.own 1) bs
      (.Enum vmap dt disc size align) size align hlay_enum).mpr $$ [Hm Hbs]
    · iexists id, off
      isplitr; · iexact Hm
      isplitr; · { ipureintro; exact hbs.1 }
      · iexact Hbs
    ihave Hv_enum := (val_valid_enum_iff env d (.Tuple mvs) vmap dt disc size align var hget).mpr $$ Hv_var'
    iapply (live_place_pts_of_decode (GF := GF) env p (.own 1) (.Variant d (.Tuple mvs)) bs
      (.Enum vmap dt disc size align) hdec_enum) $$ Hraw_enum Hv_enum

omit [LLBCBaseGS GF] in
theorem live_place_pts_extract_valid
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (mv : MrValue) (ty : Ty) :
    live_place_pts (GF := GF) T env p dq mv ty ⊢@{IProp GF}
      live_place_pts T env p dq mv ty ∗ val_valid T env mv ty := by
  iintro H
  ihave Hdec := (live_place_pts_decode env p dq mv ty) $$ H
  icases Hdec with ⟨%bs, %hdec, Hraw, #Hv⟩
  ihave Hpts := (live_place_pts_of_decode env p dq mv bs ty hdec) $$ Hraw Hv
  iframe Hpts Hv

end OwnPlaceIffOwnVal

end LLBC
