/-
  Wand-Based Lifetime / Region Abstractions & Slice-Splitting Algebra (`LLBC/RegionAbs.lean`).

  Implements (100% independent of `MiniRust/Poly/`):
  - Section 1: Wand-Based Lifetime / Region Abstractions (`RegionAbs`, `RegionAbsE`,
      `RegionAbsPure`, `MutBorrowAbs`, `ShrBorrowAbs`, `mutRefHandle`, `mutRefHandlePure`,
      `optMutRefHandle` — polymorphic over `{Loc V : Type}` — and ergonomic combinators for
      `acc`, `choose`, `swap`, loop reborrows, lens projections, and `Option<&mut T>` branch joining).
  - Section 2: Split Shared Borrow / Restoration Wand Combinators (`shrTokenSplit`,
      `shrTokenSplit_qp`, two-predicate `shrSubborrowHandle`, `shrSubborrowHandle_end_combine`,
      `shrSubborrowHandle_combine_ends`, `shrSubborrowHandle_split_project`,
      `shrSubborrowHandle_reborrow`, `shrSubborrowHandle_nest`, `shrSubborrowHandle_nest_split`).
  - Section 3: DST Slice-Splitting Algebra (`slice_split_at`, `getHole_slice_take`,
      `getHole_slice_drop`, `setHole_slice_take`, `setHole_slice_drop`,
      `live_typed_slice_pts_split_at_mut`, `live_typed_slice_pts_split_at_mut_back`, and
      `live_typed_slice_pts_split_at_mut_handle` for `split_at_mut`).
-/
import Proofs.LLBC.GhostState
import Proofs.LLBC.Holes
import Proofs.LLBC.LivePlaceDst

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris

/-! ## Section 1: Wand-Based Lifetime / Region Abstractions (`RegionAbs`, `MutBorrowAbs`, `ShrBorrowAbs`) -/

section RegionAbsCore

variable {GF : BundledGFunctors}

/-- Pure (ghost-update-free) wand-based region abstraction: ending the region with `Out`
    immediately restores `In`. -/
def RegionAbsPure (Out : IProp GF) (In : IProp GF) : IProp GF :=
  iprop(Out -∗ In)

/-- Mask-polymorphic wand-based region abstraction: ending the region with `Out` restores `In`
    via a fancy update at mask `E`. -/
def RegionAbsE [BIFUpdate (IProp GF)] (E : CoPset) (Out : IProp GF) (In : IProp GF) : IProp GF :=
  iprop(Out -∗ |={E}=> In)

/-- Top-mask wand-based region abstraction: ending the region with `Out` restores `In`
    via `|={⊤}=>`. -/
def RegionAbs [BIFUpdate (IProp GF)] (Out : IProp GF) (In : IProp GF) : IProp GF :=
  iprop(Out -∗ |={⊤}=> In)

/-- Shared-borrow region abstraction: pairs current shared knowledge `Q` with a restoration
    wand returning `Back` at mask `⊤`. -/
def ShrBorrowAbs [BIFUpdate (IProp GF)] (Q : IProp GF) (Back : IProp GF) : IProp GF :=
  iprop(Q ∗ RegionAbs Q Back)

/-! ### Pure Region Abstraction Combinators (`RegionAbsPure`) -/

theorem regionAbsPure_refl (P : IProp GF) :
    ⊢@{IProp GF} RegionAbsPure P P := by
  unfold RegionAbsPure
  iintro H; iexact H

theorem regionAbsPure_trans {A B C : IProp GF} :
    ⊢@{IProp GF} RegionAbsPure A B -∗ RegionAbsPure B C -∗ RegionAbsPure A C := by
  unfold RegionAbsPure
  iintro Hab Hbc Ha
  iapply Hbc; iapply Hab; iexact Ha

theorem regionAbsPure_frame {A B F : IProp GF} :
    ⊢@{IProp GF} RegionAbsPure A B -∗ RegionAbsPure iprop(A ∗ F) iprop(B ∗ F) := by
  unfold RegionAbsPure
  iintro Hab ⟨Ha, Hf⟩
  isplitl [Hab Ha]
  · iapply Hab; iexact Ha
  · iexact Hf

theorem regionAbsPure_sep {A₁ A₂ B₁ B₂ : IProp GF} :
    ⊢@{IProp GF} RegionAbsPure A₁ B₁ -∗ RegionAbsPure A₂ B₂ -∗
      RegionAbsPure iprop(A₁ ∗ A₂) iprop(B₁ ∗ B₂) := by
  unfold RegionAbsPure
  iintro H1 H2 ⟨Ha1, Ha2⟩
  isplitl [H1 Ha1]
  · iapply H1; iexact Ha1
  · iapply H2; iexact Ha2

theorem regionAbsPure_wand {A A' B B' : IProp GF} :
    ⊢@{IProp GF} (A' -∗ A) -∗ (B -∗ B') -∗ RegionAbsPure A B -∗ RegionAbsPure A' B' := by
  unfold RegionAbsPure
  iintro Haa Hbb Hab Ha'
  iapply Hbb; iapply Hab; iapply Haa; iexact Ha'

theorem regionAbsPure_end {Out In : IProp GF} :
    ⊢@{IProp GF} RegionAbsPure Out In -∗ Out -∗ In := by
  unfold RegionAbsPure
  iintro H Ho
  iapply H; iexact Ho

/-! ### Mask-Polymorphic & Top-Mask Region Abstraction Combinators (`RegionAbsE`, `RegionAbs`) -/

section FupdRegionAbs

variable [BIFUpdate (IProp GF)]

theorem regionAbs_eq_top (Out In : IProp GF) :
    RegionAbs Out In = RegionAbsE (⊤ : CoPset) Out In := rfl

theorem regionAbsPure_to_regionAbsE (E : CoPset) {Out In : IProp GF} :
    ⊢@{IProp GF} RegionAbsPure Out In -∗ RegionAbsE E Out In := by
  unfold RegionAbsPure RegionAbsE
  iintro H Ho
  imodintro
  iapply H; iexact Ho

theorem regionAbsPure_to_regionAbs {Out In : IProp GF} :
    ⊢@{IProp GF} RegionAbsPure Out In -∗ RegionAbs Out In :=
  regionAbsPure_to_regionAbsE (⊤ : CoPset)

theorem regionAbsE_mask_mono {E₁ E₂ : CoPset} (hsub : E₁ ⊆ E₂) {Out In : IProp GF} :
    ⊢@{IProp GF} RegionAbsE E₁ Out In -∗ RegionAbsE E₂ Out In := by
  unfold RegionAbsE
  iintro H Ho
  iapply (fupd_mask_mono hsub)
  iapply H; iexact Ho

theorem regionAbsE_refl (E : CoPset) (P : IProp GF) :
    ⊢@{IProp GF} RegionAbsE E P P := by
  unfold RegionAbsE
  iintro H; imodintro; iexact H

theorem regionAbs_refl (P : IProp GF) :
    ⊢@{IProp GF} RegionAbs P P :=
  regionAbsE_refl (⊤ : CoPset) P

theorem regionAbsE_trans (E : CoPset) {A B C : IProp GF} :
    ⊢@{IProp GF} RegionAbsE E A B -∗ RegionAbsE E B C -∗ RegionAbsE E A C := by
  unfold RegionAbsE
  iintro Hab Hbc Ha
  imod Hab $$ Ha with Hb
  iapply Hbc; iexact Hb

theorem regionAbs_trans {A B C : IProp GF} :
    ⊢@{IProp GF} RegionAbs A B -∗ RegionAbs B C -∗ RegionAbs A C :=
  regionAbsE_trans (⊤ : CoPset)

theorem regionAbsE_frame (E : CoPset) {A B F : IProp GF} :
    ⊢@{IProp GF} RegionAbsE E A B -∗ RegionAbsE E iprop(A ∗ F) iprop(B ∗ F) := by
  unfold RegionAbsE
  iintro Hab ⟨Ha, Hf⟩
  imod Hab $$ Ha with Hb
  imodintro
  iframe Hb Hf

theorem regionAbs_frame {A B F : IProp GF} :
    ⊢@{IProp GF} RegionAbs A B -∗ RegionAbs iprop(A ∗ F) iprop(B ∗ F) :=
  regionAbsE_frame (⊤ : CoPset)

theorem regionAbsE_sep (E : CoPset) {A₁ A₂ B₁ B₂ : IProp GF} :
    ⊢@{IProp GF} RegionAbsE E A₁ B₁ -∗ RegionAbsE E A₂ B₂ -∗
      RegionAbsE E iprop(A₁ ∗ A₂) iprop(B₁ ∗ B₂) := by
  unfold RegionAbsE
  iintro H1 H2 ⟨Ha1, Ha2⟩
  imod H1 $$ Ha1 with Hb1
  imod H2 $$ Ha2 with Hb2
  imodintro
  iframe Hb1 Hb2

theorem regionAbs_sep {A₁ A₂ B₁ B₂ : IProp GF} :
    ⊢@{IProp GF} RegionAbs A₁ B₁ -∗ RegionAbs A₂ B₂ -∗
      RegionAbs iprop(A₁ ∗ A₂) iprop(B₁ ∗ B₂) :=
  regionAbsE_sep (⊤ : CoPset)

theorem regionAbsE_wand (E : CoPset) {A A' B B' : IProp GF} :
    ⊢@{IProp GF} (A' -∗ A) -∗ (B -∗ B') -∗ RegionAbsE E A B -∗ RegionAbsE E A' B' := by
  unfold RegionAbsE
  iintro Haa Hbb Hab Ha'
  ihave Ha := Haa $$ Ha'
  imod Hab $$ Ha with Hb
  imodintro
  iapply Hbb; iexact Hb

theorem regionAbs_wand {A A' B B' : IProp GF} :
    ⊢@{IProp GF} (A' -∗ A) -∗ (B -∗ B') -∗ RegionAbs A B -∗ RegionAbs A' B' :=
  regionAbsE_wand (⊤ : CoPset)

theorem regionAbsE_end (E : CoPset) {Out In : IProp GF} :
    ⊢@{IProp GF} RegionAbsE E Out In -∗ Out ={E}=∗ In := by
  unfold RegionAbsE
  iintro H Ho
  iapply H; iexact Ho

theorem regionAbs_end {Out In : IProp GF} :
    ⊢@{IProp GF} RegionAbs Out In -∗ Out ={⊤}=∗ In :=
  regionAbsE_end (⊤ : CoPset)

theorem shrBorrowAbs_end {Q Back : IProp GF} :
    ⊢@{IProp GF} ShrBorrowAbs Q Back ={⊤}=∗ Back := by
  unfold ShrBorrowAbs
  iintro ⟨Hq, Hwand⟩
  iapply regionAbs_end $$ Hwand Hq

end FupdRegionAbs

end RegionAbsCore

/-! ### Value-Tracking Mutable Borrow (`mutRefHandle`, `MutBorrowAbs`, `optMutRefHandle`) -/

section MutBorrowHandle

variable {GF : BundledGFunctors}

/-- Pure value-tracking mutable borrow handle: holds current resource `P loc v₀` and a pure
    backward restoration wand `∀ v', P loc v' -∗ Back v'`.
    Polymorphic over `{Loc V : Type}` so it works uniformly on `MrPlace`/`MrValue`,
    `LLBCVal`, `List MrValue` (slices), and abstract logical models (`Nat`, `Int`, `α × β`). -/
def mutRefHandlePure {Loc V : Type} (P : Loc → V → IProp GF)
    (loc : Loc) (v₀ : V) (Back : V → IProp GF) : IProp GF :=
  iprop(P loc v₀ ∗ (∀ v', P loc v' -∗ Back v'))

theorem mutRefHandlePure_acc {Loc V : Type} (P : Loc → V → IProp GF)
    (loc : Loc) (v₀ : V) (Back : V → IProp GF) :
    ⊢@{IProp GF}
      mutRefHandlePure P loc v₀ Back -∗
      P loc v₀ ∗ (∀ v', P loc v' -∗ mutRefHandlePure P loc v' Back) := by
  unfold mutRefHandlePure
  iintro ⟨Hp, Hback⟩
  isplitl [Hp]; · iexact Hp
  iintro %v' Hp'
  iframe Hp' Hback

theorem mutRefHandlePure_end {Loc V : Type} (P : Loc → V → IProp GF)
    (loc : Loc) (v_final : V) (Back : V → IProp GF) :
    ⊢@{IProp GF} mutRefHandlePure P loc v_final Back -∗ Back v_final := by
  unfold mutRefHandlePure
  iintro ⟨Hp, Hback⟩
  iapply Hback $$ %v_final Hp

section WithFupd

variable [BIFUpdate (IProp GF)]

/-- Value-tracking mutable borrow handle with fancy-update backward restoration at mask `⊤`,
    mirroring Aeneas backward functions (`wp_choose`, `wp_swap`, `option_mut_loop`).
    Polymorphic over `{Loc V : Type}`. -/
def mutRefHandle {Loc V : Type} (P : Loc → V → IProp GF)
    (loc : Loc) (v₀ : V) (Back : V → IProp GF) : IProp GF :=
  iprop(P loc v₀ ∗ (∀ v', P loc v' -∗ |={⊤}=> Back v'))

/-- Alias for `mutRefHandle` highlighting its role as a mutable-borrow region abstraction. -/
abbrev MutBorrowAbs {Loc V : Type} (P : Loc → V → IProp GF)
    (loc : Loc) (v₀ : V) (Back : V → IProp GF) : IProp GF :=
  mutRefHandle P loc v₀ Back

theorem mutRefHandlePure_to_mutRefHandle {Loc V : Type} (P : Loc → V → IProp GF)
    (loc : Loc) (v₀ : V) (Back : V → IProp GF) :
    ⊢@{IProp GF} mutRefHandlePure P loc v₀ Back -∗ mutRefHandle P loc v₀ Back := by
  unfold mutRefHandlePure mutRefHandle
  iintro ⟨Hp, Hback⟩
  isplitl [Hp]; · iexact Hp
  iintro %v' Hp'
  imodintro
  iapply Hback $$ %v' Hp'

theorem mutRefHandle_of_pts {Loc V : Type} (P : Loc → V → IProp GF)
    (loc : Loc) (v₀ : V) :
    ⊢@{IProp GF} P loc v₀ -∗ mutRefHandle P loc v₀ (P loc) := by
  unfold mutRefHandle
  iintro Hp
  isplitl [Hp]; · iexact Hp
  iintro %v' Hp'
  imodintro; iexact Hp'

/-- Borrow read/write accessor: opens `mutRefHandle P loc v₀ Back` to expose `P loc v₀` together
    with a closing wand re-packaging `mutRefHandle P loc v' Back` at any updated value `v'`. -/
theorem mutRefHandle_acc {Loc V : Type} (P : Loc → V → IProp GF)
    (loc : Loc) (v₀ : V) (Back : V → IProp GF) :
    ⊢@{IProp GF}
      mutRefHandle P loc v₀ Back -∗
      P loc v₀ ∗ (∀ v', P loc v' -∗ mutRefHandle P loc v' Back) := by
  unfold mutRefHandle
  iintro ⟨Hp, Hback⟩
  isplitl [Hp]; · iexact Hp
  iintro %v' Hp'
  iframe Hp' Hback

theorem mutRefHandle_to_regionAbs {Loc V : Type} (P : Loc → V → IProp GF)
    (loc : Loc) (v₀ : V) (Back : V → IProp GF) :
    ⊢@{IProp GF}
      mutRefHandle P loc v₀ Back -∗
      P loc v₀ ∗ (∀ v', RegionAbs (P loc v') (Back v')) := by
  unfold mutRefHandle RegionAbs
  iintro H; iexact H

/-- Mutate `*loc` from `v₀` to `v₁` via a frame-preserving update while preserving the exact
    backward wand `Back`. -/
theorem mutRefHandle_update {Loc V : Type} (P : Loc → V → IProp GF)
    (loc : Loc) (v₀ v₁ : V) (Back : V → IProp GF) :
    ⊢@{IProp GF}
      mutRefHandle P loc v₀ Back -∗
      (P loc v₀ -∗ |={⊤}=> P loc v₁) ={⊤}=∗
      mutRefHandle P loc v₁ Back := by
  unfold mutRefHandle
  iintro ⟨Hp, Hback⟩ Hupd
  imod Hupd $$ Hp with Hp1
  imodintro
  isplitl [Hp1]; · iexact Hp1
  iexact Hback

/-- Mutate `*loc` from `v₀` to `v₁` via a pure wand while preserving `Back`. -/
theorem mutRefHandle_update_pure {Loc V : Type} (P : Loc → V → IProp GF)
    (loc : Loc) (v₀ v₁ : V) (Back : V → IProp GF) :
    ⊢@{IProp GF}
      mutRefHandle P loc v₀ Back -∗
      (P loc v₀ -∗ P loc v₁) -∗
      mutRefHandle P loc v₁ Back := by
  unfold mutRefHandle
  iintro ⟨Hp, Hback⟩ Hupd
  isplitl [Hp Hupd]
  · iapply Hupd; iexact Hp
  · iexact Hback

/-- Map/weaken the backward postcondition of a `mutRefHandle` via `regionAbs_trans`. -/
theorem mutRefHandle_map_back {Loc V : Type} (P : Loc → V → IProp GF)
    (loc : Loc) (v₀ : V) (Back₁ Back₂ : V → IProp GF) :
    ⊢@{IProp GF}
      (∀ v', RegionAbs (Back₁ v') (Back₂ v')) -∗
      mutRefHandle P loc v₀ Back₁ -∗
      mutRefHandle P loc v₀ Back₂ := by
  unfold mutRefHandle RegionAbs
  iintro Hmap ⟨Hp, Hback⟩
  isplitl [Hp]; · iexact Hp
  iintro %v' Hp'
  imod Hback $$ %v' Hp' with Hb1
  iapply Hmap $$ %v' Hb1

/-- Reborrow `&mut *loc` at the same location, yielding a nested handle whose ending restores the
    outer `mutRefHandle` (supporting `LoopReborrow` and `mut_reborrow_loop`). -/
theorem mutRefHandle_reborrow {Loc V : Type} (P : Loc → V → IProp GF)
    (loc : Loc) (v₀ : V) (Back : V → IProp GF) :
    ⊢@{IProp GF}
      mutRefHandle P loc v₀ Back -∗
      mutRefHandle P loc v₀ (fun v' => mutRefHandle P loc v' Back) := by
  unfold mutRefHandle
  iintro ⟨Hp, Hback⟩
  isplitl [Hp]; · iexact Hp
  iintro %v' Hp'
  imodintro
  isplitl [Hp']; · iexact Hp'
  iexact Hback

/-- General projection/sub-borrow reborrow via a focus lens into `P' loc' w₀`, allowing distinct
    location/value types `{Loc₁ V₁ Loc₂ V₂ : Type}` and composing backward wands. -/
theorem mutRefHandle_reborrow_lens {Loc₁ V₁ Loc₂ V₂ : Type}
    (P : Loc₁ → V₁ → IProp GF) (P' : Loc₂ → V₂ → IProp GF)
    (loc : Loc₁) (loc' : Loc₂) (v₀ : V₁) (w₀ : V₂) (upd : V₂ → V₁)
    (Back : V₁ → IProp GF) :
    ⊢@{IProp GF}
      mutRefHandle P loc v₀ Back -∗
      (P loc v₀ -∗ |={⊤}=> P' loc' w₀ ∗ (∀ w', P' loc' w' -∗ |={⊤}=> P loc (upd w'))) ={⊤}=∗
      mutRefHandle P' loc' w₀ (fun w' => Back (upd w')) := by
  unfold mutRefHandle
  iintro ⟨Hp, Hback⟩ Hlens
  imod Hlens $$ Hp with ⟨Hp', Hclose⟩
  imodintro
  isplitl [Hp']; · iexact Hp'
  iintro %w' Hp''
  imod Hclose $$ %w' Hp'' with Hp_upd
  iapply Hback $$ %(upd w') Hp_upd

/-- End a `mutRefHandle` at final value `v_final`, obtaining `Back v_final`. -/
theorem mutRefHandle_end {Loc V : Type} (P : Loc → V → IProp GF)
    (loc : Loc) (v_final : V) (Back : V → IProp GF) :
    ⊢@{IProp GF} mutRefHandle P loc v_final Back ={⊤}=∗ Back v_final := by
  unfold mutRefHandle
  iintro ⟨Hp, Hback⟩
  iapply Hback $$ %v_final Hp

/-- Choice combinator for `choose<'a>(b, x: &'a mut T, y: &'a mut T) -> &'a mut T`:
    selects one active mutable borrow handle while keeping the unchosen `mutRefHandle` packaged
    inside its backward restoration. -/
theorem mutRefHandle_choose {Loc V : Type} (P : Loc → V → IProp GF)
    (b : Bool) (px py : Loc) (vx vy : V)
    (BackX BackY : V → IProp GF) :
    ⊢@{IProp GF}
      mutRefHandle P px vx BackX -∗
      mutRefHandle P py vy BackY -∗
      mutRefHandle P (if b then px else py) (if b then vx else vy)
        (fun v' =>
          if b then iprop(BackX v' ∗ mutRefHandle P py vy BackY)
          else iprop(BackY v' ∗ mutRefHandle P px vx BackX)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Hx Hy
    iunfold mutRefHandle at Hy
    icases Hy with ⟨Hpy, Hby⟩
    unfold mutRefHandle
    isplitl [Hpy]; · iexact Hpy
    iintro %v' Hpy'
    imod Hby $$ %v' Hpy' with HbackY
    imodintro
    dsimp only
    iframe HbackY Hx
  · simp only [↓reduceIte]
    iintro Hx Hy
    iunfold mutRefHandle at Hx
    icases Hx with ⟨Hpx, Hbx⟩
    unfold mutRefHandle
    isplitl [Hpx]; · iexact Hpx
    iintro %v' Hpx'
    imod Hbx $$ %v' Hpx' with HbackX
    imodintro
    dsimp only
    iframe HbackX Hy

/-- Symmetric `choose<'a>` combinator restoring BOTH backward postconditions
    `BackX (if b then v' else vx) ∗ BackY (if b then vy else v')` directly. -/
theorem mutRefHandle_choose_pair {Loc V : Type} (P : Loc → V → IProp GF)
    (b : Bool) (px py : Loc) (vx vy : V)
    (BackX BackY : V → IProp GF) :
    ⊢@{IProp GF}
      mutRefHandle P px vx BackX -∗
      mutRefHandle P py vy BackY -∗
      mutRefHandle P (if b then px else py) (if b then vx else vy)
        (fun v' => iprop(BackX (if b then v' else vx) ∗ BackY (if b then vy else v'))) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold mutRefHandle
    iintro ⟨Hpx, Hbx⟩ ⟨Hpy, Hby⟩
    isplitl [Hpy]; · iexact Hpy
    iintro %v' Hpy'
    imod Hbx $$ %vx Hpx with HbackX
    imod Hby $$ %v' Hpy' with HbackY
    imodintro
    dsimp only
    iframe HbackX HbackY
  · simp only [↓reduceIte]
    unfold mutRefHandle
    iintro ⟨Hpx, Hbx⟩ ⟨Hpy, Hby⟩
    isplitl [Hpx]; · iexact Hpx
    iintro %v' Hpx'
    imod Hbx $$ %v' Hpx' with HbackX
    imod Hby $$ %vy Hpy with HbackY
    imodintro
    dsimp only
    iframe HbackX HbackY

/-- Swap two disjoint `mutRefHandle`s (`swap<'a, 'b>(x, y) -> (y, x)`) while keeping their two
    independent backward wands cleanly separated. -/
theorem mutRefHandle_swap_pair {Loc V : Type} (P : Loc → V → IProp GF)
    (px py : Loc) (vx vy : V)
    (BackX BackY : V → IProp GF) :
    ⊢@{IProp GF}
      mutRefHandle P px vx BackX -∗
      mutRefHandle P py vy BackY -∗
      mutRefHandle P py vy BackY ∗ mutRefHandle P px vx BackX := by
  iintro Hx Hy
  iframe Hy Hx

/-- Value-level `mem::swap(&mut x, &mut y)` combinator: given a physical swap update of the two
    locations, swaps the stored values while keeping both independent backward wands intact. -/
theorem mutRefHandle_swap_values {Loc V : Type} (P : Loc → V → IProp GF)
    (px py : Loc) (vx vy : V)
    (BackX BackY : V → IProp GF) :
    ⊢@{IProp GF}
      mutRefHandle P px vx BackX -∗
      mutRefHandle P py vy BackY -∗
      (P px vx ∗ P py vy -∗ |={⊤}=> P px vy ∗ P py vx) ={⊤}=∗
      mutRefHandle P px vy BackX ∗ mutRefHandle P py vx BackY := by
  unfold mutRefHandle
  iintro ⟨Hpx, Hbx⟩ ⟨Hpy, Hby⟩ Hswap
  imod Hswap $$ [Hpx Hpy] with ⟨Hpx', Hpy'⟩
  · iframe Hpx Hpy
  imodintro
  isplitl [Hpx' Hbx]
  · iframe Hpx' Hbx
  · iframe Hpy' Hby

/-- End a pair of `mutRefHandle`s simultaneously. -/
theorem mutRefHandle_pair_end {Loc V : Type} (P : Loc → V → IProp GF)
    (px py : Loc) (vx' vy' : V)
    (BackX BackY : V → IProp GF) :
    ⊢@{IProp GF}
      mutRefHandle P px vx' BackX -∗
      mutRefHandle P py vy' BackY ={⊤}=∗
      BackX vx' ∗ BackY vy' := by
  iintro Hx Hy
  imod mutRefHandle_end P px vx' BackX $$ Hx with Hbx
  imod mutRefHandle_end P py vy' BackY $$ Hy with Hby
  imodintro
  iframe Hbx Hby

/-- Handle for `Option<&'a mut T>`: either `none` (immediately restorable to `Back none`) or
    `some (loc, v₀)` (a live `mutRefHandle` restoring `Back (some v')`).
    Polymorphic over `{Loc V : Type}`. -/
def optMutRefHandle {Loc V : Type} (P : Loc → V → IProp GF)
    (opt : Option (Loc × V)) (Back : Option V → IProp GF) : IProp GF :=
  match opt with
  | none => iprop(|={⊤}=> Back none)
  | some (loc, v₀) => mutRefHandle P loc v₀ (fun v' => Back (some v'))

theorem optMutRefHandle_none {Loc V : Type} (P : Loc → V → IProp GF)
    (Back : Option V → IProp GF) :
    ⊢@{IProp GF} (|={⊤}=> Back none) -∗ optMutRefHandle P none Back := by
  unfold optMutRefHandle; iintro H; iexact H

theorem optMutRefHandle_some {Loc V : Type} (P : Loc → V → IProp GF)
    (loc : Loc) (v₀ : V) (Back : Option V → IProp GF) :
    ⊢@{IProp GF}
      mutRefHandle P loc v₀ (fun v' => Back (some v')) -∗
      optMutRefHandle P (some (loc, v₀)) Back := by
  unfold optMutRefHandle; iintro H; iexact H

theorem optMutRefHandle_end_none {Loc V : Type} (P : Loc → V → IProp GF)
    (Back : Option V → IProp GF) :
    ⊢@{IProp GF} optMutRefHandle P none Back ={⊤}=∗ Back none := by
  unfold optMutRefHandle; iintro H; iexact H

theorem optMutRefHandle_end_some {Loc V : Type} (P : Loc → V → IProp GF)
    (loc : Loc) (v_final : V) (Back : Option V → IProp GF) :
    ⊢@{IProp GF} optMutRefHandle P (some (loc, v_final)) Back ={⊤}=∗ Back (some v_final) := by
  unfold optMutRefHandle
  exact mutRefHandle_end P loc v_final (fun v' => Back (some v'))

/-- Close an `optMutRefHandle` uniformly on both `none` and `some (loc, v_final)`. -/
theorem optMutRefHandle_end {Loc V : Type} (P : Loc → V → IProp GF)
    (opt : Option (Loc × V)) (Back : Option V → IProp GF) :
    ⊢@{IProp GF} optMutRefHandle P opt Back ={⊤}=∗ Back (opt.map Prod.snd) := by
  cases opt with
  | none => exact optMutRefHandle_end_none P Back
  | some pv => exact optMutRefHandle_end_some P pv.1 pv.2 Back

/-- Join `none` and `some handle` branches into a single `optMutRefHandle` (for `OptionMutLoop`). -/
theorem mutRefHandle_option_join {Loc V : Type} (P : Loc → V → IProp GF)
    (b : Bool) (loc : Loc) (v₀ : V) (Back : Option V → IProp GF) :
    ⊢@{IProp GF}
      (if b then mutRefHandle P loc v₀ (fun v' => Back (some v')) else iprop(|={⊤}=> Back none)) -∗
      optMutRefHandle P (if b then some (loc, v₀) else none) Back := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, optMutRefHandle]; iintro H; iexact H
  · simp only [↓reduceIte, optMutRefHandle]; iintro H; iexact H

/-- Join two arbitrary `optMutRefHandle`s across a boolean branch. -/
theorem optMutRefHandle_join_if {Loc V : Type} (P : Loc → V → IProp GF)
    (b : Bool) (o₁ o₂ : Option (Loc × V)) (Back : Option V → IProp GF) :
    ⊢@{IProp GF}
      (if b then optMutRefHandle P o₁ Back else optMutRefHandle P o₂ Back) -∗
      optMutRefHandle P (if b then o₁ else o₂) Back := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> iintro H <;> iexact H

/-- Weaken the backward postcondition of an `optMutRefHandle`. -/
theorem optMutRefHandle_map_back {Loc V : Type} (P : Loc → V → IProp GF)
    (opt : Option (Loc × V)) (Back₁ Back₂ : Option V → IProp GF) :
    ⊢@{IProp GF}
      (∀ ov, RegionAbs (Back₁ ov) (Back₂ ov)) -∗
      optMutRefHandle P opt Back₁ -∗
      optMutRefHandle P opt Back₂ := by
  cases opt with
  | none =>
    unfold optMutRefHandle RegionAbs
    iintro Hmap H1
    imod H1 with Hb1
    iapply Hmap $$ %none Hb1
  | some pv =>
    unfold optMutRefHandle
    iintro Hmap H1
    iapply (mutRefHandle_map_back P pv.1 pv.2 (fun v' => Back₁ (some v')) (fun v' => Back₂ (some v'))) $$ [Hmap] H1
    iintro %v'; iapply Hmap $$ %(some v')

end WithFupd

end MutBorrowHandle

/-! ## Section 2: Split Shared Borrow / Restoration Wand Combinators (`ShrBorrowSplit`) -/

section ShrBorrowSplit

variable {GF : BundledGFunctors}

/-- Split a fractional shared borrow token `Tok (q₁ + q₂)` into `Tok q₁` and a restoration
    wand `Tok q₁ -∗ Tok (q₁ + q₂)` for arbitrary fractions `q₁ q₂ : Qp`. -/
theorem shrTokenSplit_qp (Tok : Qp → IProp GF) [Fractional (PROP := IProp GF) Tok]
    (q₁ q₂ : Qp) :
    Tok (q₁ + q₂) ⊢@{IProp GF} Tok q₁ ∗ (Tok q₁ -∗ Tok (q₁ + q₂)) := by
  iintro Htok
  icases (Fractional.fractional (Φ := Tok) q₁ q₂).mp $$ Htok with ⟨H1, H2⟩
  isplitl [H1]; · iexact H1
  iintro H1'
  iapply (Fractional.fractional (Φ := Tok) q₁ q₂).mpr
  iframe H1' H2

/-- Split a fractional shared borrow token `Tok q` into a sub-borrow half `Tok q.half` and a
    restoration wand `Tok q.half -∗ Tok q`. -/
theorem shrTokenSplit (Tok : Qp → IProp GF) [Fractional (PROP := IProp GF) Tok] (q : Qp) :
    Tok q ⊢@{IProp GF} Tok q.half ∗ (Tok q.half -∗ Tok q) := by
  conv => lhs; rw [← Qp.half_add_half q]
  conv => rhs; rhs; rhs; rw [← Qp.half_add_half q]
  exact shrTokenSplit_qp Tok q.half q.half

/-- Split a fractional shared borrow token `Tok q` into two symmetric halves `Tok q.half ∗ Tok q.half`
    for concurrent shared readers. -/
theorem shrTokenSplit_halves (Tok : Qp → IProp GF) [Fractional (PROP := IProp GF) Tok] (q : Qp) :
    Tok q ⊣⊢@{IProp GF} Tok q.half ∗ Tok q.half := by
  conv => lhs; rw [← Qp.half_add_half q]
  exact Fractional.fractional (Φ := Tok) q.half q.half

/-- Two-predicate shared sub-borrow handle carrying a readable sub-borrow token `TokSub q`
    together with its restoration wand back into the parent shared token `TokParent q`. -/
def shrSubborrowHandle (TokSub TokParent : Qp → IProp GF) (q : Qp) : IProp GF :=
  iprop(TokSub q ∗ (TokSub q -∗ TokParent q))

/-- Reflexive shared sub-borrow handle for the same token predicate `Tok`. -/
theorem shrSubborrowHandle_refl (Tok : Qp → IProp GF) (q : Qp) :
    Tok q ⊢@{IProp GF} shrSubborrowHandle Tok Tok q := by
  unfold shrSubborrowHandle
  iintro Htok
  isplitl [Htok]; · iexact Htok
  iintro Htok'; iexact Htok'

/-- Construct a `shrSubborrowHandle TokSub TokParent q` from a parent token `TokParent q`
    and a projection lens `TokParent q -∗ TokSub q ∗ (TokSub q -∗ TokParent q)`. -/
theorem shrSubborrowHandle_mk (TokSub TokParent : Qp → IProp GF) (q : Qp) :
    ⊢@{IProp GF}
      (TokParent q -∗ TokSub q ∗ (TokSub q -∗ TokParent q)) -∗
      TokParent q -∗
      shrSubborrowHandle TokSub TokParent q := by
  unfold shrSubborrowHandle
  iintro Hproj Hp
  iapply Hproj $$ Hp

/-- Read-access a shared sub-borrow handle, exposing `TokSub q` with a closing wand back to
    `shrSubborrowHandle TokSub TokParent q`. -/
theorem shrSubborrowHandle_access (TokSub TokParent : Qp → IProp GF) (q : Qp) :
    shrSubborrowHandle TokSub TokParent q ⊢@{IProp GF}
      TokSub q ∗ (TokSub q -∗ shrSubborrowHandle TokSub TokParent q) := by
  unfold shrSubborrowHandle
  iintro ⟨Hsub, Hwand⟩
  isplitl [Hsub]; · iexact Hsub
  iintro Hsub'
  iframe Hsub' Hwand

/-- End a shared sub-borrow handle, restoring `TokParent q`. -/
theorem shrSubborrowHandle_end (TokSub TokParent : Qp → IProp GF) (q : Qp) :
    shrSubborrowHandle TokSub TokParent q ⊢@{IProp GF} TokParent q := by
  unfold shrSubborrowHandle
  iintro ⟨Hsub, Hwand⟩
  iapply Hwand $$ Hsub

/-- End a shared sub-borrow `shrSubborrowHandle TokSub TokParent q₂` and recombine its restored
    `TokParent q₂` with the parent's retained `TokParent q₁` at arbitrary fractions `q₁ q₂ : Qp`. -/
theorem shrSubborrowHandle_end_combine (TokSub TokParent : Qp → IProp GF)
    [Fractional (PROP := IProp GF) TokParent] (q₁ q₂ : Qp) :
    ⊢@{IProp GF}
      TokParent q₁ -∗
      shrSubborrowHandle TokSub TokParent q₂ -∗
      TokParent (q₁ + q₂) := by
  iintro Hparent Hsub
  ihave Hp2 := shrSubborrowHandle_end TokSub TokParent q₂ $$ Hsub
  iapply (Fractional.fractional (Φ := TokParent) q₁ q₂).mpr
  iframe Hparent Hp2

/-- End two concurrent shared sub-borrow handles at arbitrary fractions `q₁ q₂ : Qp` and recombine
    both into `TokParent (q₁ + q₂)`. -/
theorem shrSubborrowHandle_combine_ends (TokSub₁ TokSub₂ TokParent : Qp → IProp GF)
    [Fractional (PROP := IProp GF) TokParent] (q₁ q₂ : Qp) :
    ⊢@{IProp GF}
      shrSubborrowHandle TokSub₁ TokParent q₁ -∗
      shrSubborrowHandle TokSub₂ TokParent q₂ -∗
      TokParent (q₁ + q₂) := by
  iintro H1 H2
  ihave Hp1 := shrSubborrowHandle_end TokSub₁ TokParent q₁ $$ H1
  iapply shrSubborrowHandle_end_combine TokSub₂ TokParent q₁ q₂ $$ Hp1 H2

/-- Concurrent split-and-project: split a parent `TokParent (q₁ + q₂)` into two concurrent
    readable sub-handles `shrSubborrowHandle TokSub₁ TokParent q₁ ∗ shrSubborrowHandle TokSub₂ TokParent q₂`. -/
theorem shrSubborrowHandle_split_project (TokSub₁ TokSub₂ TokParent : Qp → IProp GF)
    [Fractional (PROP := IProp GF) TokParent] (q₁ q₂ : Qp) :
    ⊢@{IProp GF}
      (TokParent q₁ -∗ TokSub₁ q₁ ∗ (TokSub₁ q₁ -∗ TokParent q₁)) -∗
      (TokParent q₂ -∗ TokSub₂ q₂ ∗ (TokSub₂ q₂ -∗ TokParent q₂)) -∗
      TokParent (q₁ + q₂) -∗
      shrSubborrowHandle TokSub₁ TokParent q₁ ∗ shrSubborrowHandle TokSub₂ TokParent q₂ := by
  iintro Hproj1 Hproj2 Hp
  icases (Fractional.fractional (Φ := TokParent) q₁ q₂).mp $$ Hp with ⟨Hp1, Hp2⟩
  isplitl [Hproj1 Hp1]
  · iapply shrSubborrowHandle_mk TokSub₁ TokParent q₁ $$ Hproj1 Hp1
  · iapply shrSubborrowHandle_mk TokSub₂ TokParent q₂ $$ Hproj2 Hp2

/-- Uniform-projection variant of `shrSubborrowHandle_split_project` using a single persistent
    polymorphic projection wand `□ (∀ r, TokParent r -∗ TokSub r ∗ (TokSub r -∗ TokParent r))`. -/
theorem shrSubborrowHandle_split_project_uniform (TokSub TokParent : Qp → IProp GF)
    [Fractional (PROP := IProp GF) TokParent] (q₁ q₂ : Qp) :
    ⊢@{IProp GF}
      □ (∀ r, TokParent r -∗ TokSub r ∗ (TokSub r -∗ TokParent r)) -∗
      TokParent (q₁ + q₂) -∗
      shrSubborrowHandle TokSub TokParent q₁ ∗ shrSubborrowHandle TokSub TokParent q₂ := by
  iintro #Hproj Hp
  icases (Fractional.fractional (Φ := TokParent) q₁ q₂).mp $$ Hp with ⟨Hp1, Hp2⟩
  ihave Hproj1 := Hproj $$ %q₁
  ihave Hproj2 := Hproj $$ %q₂
  isplitl [Hproj1 Hp1]
  · iapply shrSubborrowHandle_mk TokSub TokParent q₁ $$ Hproj1 Hp1
  · iapply shrSubborrowHandle_mk TokSub TokParent q₂ $$ Hproj2 Hp2

/-- Compose nested shared sub-borrow restoration wands (`Tok2 → Tok1 → Tok0`), collapsing two
    levels into a single `shrSubborrowHandle Tok2 Tok0 q`. -/
theorem shrSubborrowHandle_nest (Tok2 Tok1 Tok0 : Qp → IProp GF) (q : Qp) :
    ⊢@{IProp GF}
      shrSubborrowHandle Tok2 Tok1 q -∗
      (Tok1 q -∗ Tok0 q) -∗
      shrSubborrowHandle Tok2 Tok0 q := by
  unfold shrSubborrowHandle
  iintro ⟨Hq2, H21⟩ H10
  isplitl [Hq2]; · iexact Hq2
  iintro Hq2'
  iapply H10; iapply H21; iexact Hq2'

/-- Concurrent reborrow of a shared sub-borrow handle: splits `Tok1 (q₁ + q₂)` into a retained
    readable token `Tok1 q₁` and a deeper projected sub-handle `shrSubborrowHandle Tok2 Tok1 q₂`,
    preserving the outer restoration wand `Tok1 (q₁ + q₂) -∗ Tok0 (q₁ + q₂)`. -/
theorem shrSubborrowHandle_reborrow (Tok2 Tok1 Tok0 : Qp → IProp GF)
    [Fractional (PROP := IProp GF) Tok1] (q₁ q₂ : Qp) :
    ⊢@{IProp GF}
      (Tok1 q₂ -∗ Tok2 q₂ ∗ (Tok2 q₂ -∗ Tok1 q₂)) -∗
      shrSubborrowHandle Tok1 Tok0 (q₁ + q₂) -∗
      Tok1 q₁ ∗ shrSubborrowHandle Tok2 Tok1 q₂ ∗ (Tok1 (q₁ + q₂) -∗ Tok0 (q₁ + q₂)) := by
  unfold shrSubborrowHandle
  iintro Hproj ⟨H1, H10⟩
  icases (Fractional.fractional (Φ := Tok1) q₁ q₂).mp $$ H1 with ⟨H1a, H1b⟩
  isplitl [H1a]; · iexact H1a
  isplitl [Hproj H1b]
  · iapply Hproj $$ H1b
  · iexact H10

/-- Recombine a concurrently reborrowed shared sub-borrow back into `Tok0 (q₁ + q₂)`. -/
theorem shrSubborrowHandle_reborrow_end (Tok2 Tok1 Tok0 : Qp → IProp GF)
    [Fractional (PROP := IProp GF) Tok1] (q₁ q₂ : Qp) :
    ⊢@{IProp GF}
      Tok1 q₁ -∗
      shrSubborrowHandle Tok2 Tok1 q₂ -∗
      (Tok1 (q₁ + q₂) -∗ Tok0 (q₁ + q₂)) -∗
      Tok0 (q₁ + q₂) := by
  iintro H1a H2 H10
  ihave H1 := shrSubborrowHandle_end_combine Tok2 Tok1 q₁ q₂ $$ H1a H2
  iapply H10 $$ H1

/-- Nested concurrent split across three levels (`Tok0 → Tok1 → Tok2`), keeping readable tokens
    exposed concurrently at EVERY level (`Tok0 q₀`, `Tok1 q₁`, and `shrSubborrowHandle Tok2 Tok1 q₂`)
    together with the outer restoration wand. -/
theorem shrSubborrowHandle_nest_split (Tok2 Tok1 Tok0 : Qp → IProp GF)
    [Fractional (PROP := IProp GF) Tok0]
    [Fractional (PROP := IProp GF) Tok1] (q₀ q₁ q₂ : Qp) :
    ⊢@{IProp GF}
      (Tok0 (q₁ + q₂) -∗ Tok1 (q₁ + q₂) ∗ (Tok1 (q₁ + q₂) -∗ Tok0 (q₁ + q₂))) -∗
      (Tok1 q₂ -∗ Tok2 q₂ ∗ (Tok2 q₂ -∗ Tok1 q₂)) -∗
      Tok0 (q₀ + (q₁ + q₂)) -∗
      Tok0 q₀ ∗ Tok1 q₁ ∗ shrSubborrowHandle Tok2 Tok1 q₂ ∗
        (Tok1 (q₁ + q₂) -∗ Tok0 (q₁ + q₂)) := by
  iintro Hproj01 Hproj12 H0
  icases (Fractional.fractional (Φ := Tok0) q₀ (q₁ + q₂)).mp $$ H0 with ⟨H0a, H0b⟩
  isplitl [H0a]; · iexact H0a
  ihave Hsub10 := shrSubborrowHandle_mk Tok1 Tok0 (q₁ + q₂) $$ Hproj01 H0b
  iapply shrSubborrowHandle_reborrow Tok2 Tok1 Tok0 q₁ q₂ $$ Hproj12 Hsub10

/-- End a three-level nested concurrent split, restoring `Tok0 (q₀ + (q₁ + q₂))`. -/
theorem shrSubborrowHandle_nest_split_end (Tok2 Tok1 Tok0 : Qp → IProp GF)
    [Fractional (PROP := IProp GF) Tok0]
    [Fractional (PROP := IProp GF) Tok1] (q₀ q₁ q₂ : Qp) :
    ⊢@{IProp GF}
      Tok0 q₀ -∗
      Tok1 q₁ -∗
      shrSubborrowHandle Tok2 Tok1 q₂ -∗
      (Tok1 (q₁ + q₂) -∗ Tok0 (q₁ + q₂)) -∗
      Tok0 (q₀ + (q₁ + q₂)) := by
  iintro H0a H1a H2 H10
  ihave H0b := shrSubborrowHandle_reborrow_end Tok2 Tok1 Tok0 q₁ q₂ $$ H1a H2 H10
  iapply (Fractional.fractional (Φ := Tok0) q₀ (q₁ + q₂)).mpr
  iframe H0a H0b

end ShrBorrowSplit

/-! ## Section 3: Slice Splitting Algebra (`split_at_mut` over `LLBCVal.slice` + `live_typed_slice_pts`) -/

section PureSliceSplit

/-- Pure slice split identity at boundary `k ≤ vs.length`. -/
theorem slice_split_at (vs : List LLBCVal) (k : Nat) (hk : k ≤ vs.length) :
    vs.take k ++ vs.drop k = vs ∧
      (vs.take k).length = k ∧
      (vs.drop k).length = vs.length - k :=
  ⟨List.take_append_drop k vs, List.length_take_of_le hk, List.length_drop⟩

theorem slice_split_at_val (vs : List LLBCVal) (k : Nat) :
    LLBCVal.slice (vs.take k ++ vs.drop k) = LLBCVal.slice vs := by
  rw [List.take_append_drop]

theorem getHole_slice_take (vs : List LLBCVal) (k i : Nat) (rest : ValHole) (hi : i < k) :
    getHole (.slice (vs.take k)) (.index i :: rest) =
      getHole (.slice vs) (.index i :: rest) := by
  simp only [getHole, listGet?, List.getElem?_take_of_lt hi]

theorem getHole_slice_drop (vs : List LLBCVal) (k i : Nat) (rest : ValHole) :
    getHole (.slice (vs.drop k)) (.index i :: rest) =
      getHole (.slice vs) (.index (k + i) :: rest) := by
  simp only [getHole, listGet?, List.getElem?_drop]

theorem setHole_slice_take (vs pre' : List LLBCVal) (k i : Nat) (rest : ValHole) (u : LLBCVal)
    (hi : i < k)
    (hset : setHole (.slice (vs.take k)) (.index i :: rest) u = some (.slice pre')) :
    setHole (.slice vs) (.index i :: rest) u = some (.slice (pre' ++ vs.drop k)) ∧
      pre'.length = (vs.take k).length := by
  simp only [setHole, listGet?, List.getElem?_take_of_lt hi] at hset ⊢
  cases hget : vs[i]? with
  | none => simp [hget] at hset
  | some ei =>
    simp only [hget] at hset ⊢
    cases hs : setHole ei rest u with
    | none => simp [hs] at hset
    | some ei' =>
      simp only [hs, Option.map_eq_some_iff] at hset
      rcases hset with ⟨es', hes', heq⟩
      injection heq with heq_es
      subst heq_es
      rw [listSet?_eq_some_iff] at hes'
      rcases hes' with ⟨hlt_take, rfl⟩
      have hlt_vs : i < vs.length := by
        have := List.length_take_le' k vs
        omega
      have hset_vs : listSet? vs i ei' = some (vs.set i ei') := by
        rw [listSet?_eq_some_iff]; exact ⟨hlt_vs, rfl⟩
      have htake_set : (vs.take k).set i ei' = (vs.set i ei').take k := by
        rw [List.take_set]
      have hdrop_set : (vs.set i ei').drop k = vs.drop k := by
        rw [List.drop_set_of_lt hi]
      refine ⟨?_, by simp⟩
      simp only [hset_vs, Option.map_some, Option.some.injEq]
      congr 1
      rw [htake_set, ← hdrop_set, List.take_append_drop]

theorem setHole_slice_drop (vs suf' : List LLBCVal) (k i : Nat) (rest : ValHole) (u : LLBCVal)
    (hk : k ≤ vs.length)
    (hset : setHole (.slice (vs.drop k)) (.index i :: rest) u = some (.slice suf')) :
    setHole (.slice vs) (.index (k + i) :: rest) u = some (.slice (vs.take k ++ suf')) ∧
      suf'.length = (vs.drop k).length := by
  simp only [setHole, listGet?, List.getElem?_drop] at hset ⊢
  cases hget : vs[k + i]? with
  | none => simp [hget] at hset
  | some ei =>
    simp only [hget] at hset ⊢
    cases hs : setHole ei rest u with
    | none => simp [hs] at hset
    | some ei' =>
      simp only [hs, Option.map_eq_some_iff] at hset
      rcases hset with ⟨es', hes', heq⟩
      injection heq with heq_es
      subst heq_es
      rw [listSet?_eq_some_iff] at hes'
      rcases hes' with ⟨hlt_drop, rfl⟩
      simp only [List.length_drop] at hlt_drop
      have hlt_vs : k + i < vs.length := by omega
      have hset_vs : listSet? vs (k + i) ei' = some (vs.set (k + i) ei') := by
        rw [listSet?_eq_some_iff]; exact ⟨hlt_vs, rfl⟩
      have htake_set : (vs.set (k + i) ei').take k = vs.take k := by
        rw [List.take_set_of_le (Nat.le_add_right k i)]
      have hdrop_set : (vs.drop k).set i ei' = (vs.set (k + i) ei').drop k := by
        rw [List.drop_set]
        have hnot : ¬ (k + i < k) := by omega
        simp [hnot, Nat.add_sub_cancel_left]
      have hlen_suf : ((vs.drop k).set i ei').length = (vs.drop k).length := by simp
      refine ⟨?_, hlen_suf⟩
      simp only [hset_vs, Option.map_some, Option.some.injEq]
      congr 1
      rw [← htake_set, hdrop_set, List.take_append_drop]

end PureSliceSplit

section LiveSliceSplitAtMut

variable {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]

private theorem live_typed_slice_pts_sliceOffset_length
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (off : Offset) (n : Nat)
    (dq : DFrac) (vs : List MrValue) (elem : Ty) :
    live_typed_slice_pts T env (sliceOffset p off (Int.ofNat n)) dq vs elem ⊢@{IProp GF}
      ⌜vs.length = n⌝ ∗
        live_typed_slice_pts T env (sliceOffset p off (Int.ofNat n)) dq vs elem := by
  unfold live_typed_slice_pts
  iintro ⟨%bs, %elemSz, %elemAl, ⟨%hmeta, %helay, %hdec⟩, Hraw, Hval⟩
  have hlen : vs.length = n := by
    simp only [sliceOffset, ThinPointer.widen, Option.some.injEq] at hmeta
    have hec : Int.ofNat vs.length = Int.ofNat n := by
      cases hmeta; rfl
    exact Int.ofNat.inj hec
  isplitr; · ipureintro; exact hlen
  iexists bs, elemSz, elemAl
  isplitr; · ipureintro; exact ⟨hmeta, helay, hdec⟩
  iframe Hraw Hval

/-- Split `live_typed_slice_pts T env p (.own 1) vals elem` at any `0 ≤ k ≤ vals.length` into
    two disjoint mutable slice handles (`prefix` of length `k` at `p`, and `suffix` of length
    `vals.length - k` at offset `k * elemSz`) together with a `RegionAbsPure` restoration wand
    recombining them back into `live_typed_slice_pts T env p (.own 1) (vals₁ ++ vals₂) elem`
    after independent mutations (deriving `vals₁.length = k` and `vals₂.length = vals.length - k`
    automatically from the `sliceOffset` slice metadata). -/
theorem live_typed_slice_pts_split_at_mut (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (vals : List MrValue) (elem : Ty) (elemSz : Size) (elemAl : Align) (k : Nat)
    (hwf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : k ≤ vals.length) :
    live_typed_slice_pts T env p (.own 1) vals elem ⊢@{IProp GF}
      live_typed_slice_pts T env (sliceOffset p Size.ZERO (Int.ofNat k)) (.own 1) (vals.take k) elem ∗
      live_typed_slice_pts T env
        (sliceOffset p ⟨k * elemSz.raw⟩ (Int.ofNat (vals.length - k))) (.own 1) (vals.drop k) elem ∗
      (∀ (vals₁ vals₂ : List MrValue),
        RegionAbsPure
          iprop(live_typed_slice_pts T env (sliceOffset p Size.ZERO (Int.ofNat k)) (.own 1) vals₁ elem ∗
                live_typed_slice_pts T env
                  (sliceOffset p ⟨k * elemSz.raw⟩ (Int.ofNat (vals.length - k))) (.own 1) vals₂ elem)
          (live_typed_slice_pts T env p (.own 1) (vals₁ ++ vals₂) elem)) := by
  have hsplit := live_typed_slice_pts_split_prefix (GF := GF) env p (.own 1) vals elem elemSz elemAl k hwf helay hk
  iintro Hs
  icases hsplit.mp $$ Hs with ⟨%aid, %off, #Hm, Hpre, Hsuf⟩
  isplitl [Hpre]; · iexact Hpre
  isplitl [Hsuf]; · iexact Hsuf
  unfold RegionAbsPure
  iintro %vals₁ %vals₂ ⟨Hpre', Hsuf'⟩
  icases live_typed_slice_pts_sliceOffset_length env p Size.ZERO k (.own 1) vals₁ elem $$ Hpre' with
    ⟨%hlen1, Hpre''⟩
  icases live_typed_slice_pts_sliceOffset_length env p ⟨k * elemSz.raw⟩ (vals.length - k)
      (.own 1) vals₂ elem $$ Hsuf' with
    ⟨%hlen2, Hsuf''⟩
  have hlen_app : (vals₁ ++ vals₂).length = vals.length := by
    simp [List.length_append, hlen1, hlen2]; omega
  have hk_app : k ≤ (vals₁ ++ vals₂).length := by omega
  have htake_app : (vals₁ ++ vals₂).take k = vals₁ := by
    rw [List.take_append_of_le_length (by omega), hlen1.symm, List.take_length]
  have hdrop_app : (vals₁ ++ vals₂).drop k = vals₂ := by
    rw [List.drop_append_of_le_length (by omega), hlen1.symm, List.drop_length, List.nil_append]
  have hsplit' := live_typed_slice_pts_split_prefix (GF := GF) env p (.own 1) (vals₁ ++ vals₂)
    elem elemSz elemAl k hwf helay hk_app
  iapply hsplit'.mpr
  iexists aid, off
  isplitr
  · rw [hlen_app]; iexact Hm
  isplitl [Hpre'']
  · rw [htake_app]; iexact Hpre''
  · rw [hlen_app, hdrop_app]; iexact Hsuf''

/-- Region-abstraction wrapper around `live_typed_slice_pts_split_at_mut` preserving an arbitrary
    outer backward continuation `Back : List MrValue → IProp GF`. -/
theorem live_typed_slice_pts_split_at_mut_back [BIFUpdate (IProp GF)]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (vals : List MrValue) (elem : Ty) (elemSz : Size) (elemAl : Align) (k : Nat)
    (Back : List MrValue → IProp GF)
    (hwf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : k ≤ vals.length) :
    ⊢@{IProp GF}
      live_typed_slice_pts T env p (.own 1) vals elem -∗
      (∀ vals', live_typed_slice_pts T env p (.own 1) vals' elem -∗ |={⊤}=> Back vals') -∗
      live_typed_slice_pts T env (sliceOffset p Size.ZERO (Int.ofNat k)) (.own 1) (vals.take k) elem ∗
      live_typed_slice_pts T env
        (sliceOffset p ⟨k * elemSz.raw⟩ (Int.ofNat (vals.length - k))) (.own 1) (vals.drop k) elem ∗
      (∀ (vals₁ vals₂ : List MrValue),
        RegionAbs
          iprop(live_typed_slice_pts T env (sliceOffset p Size.ZERO (Int.ofNat k)) (.own 1) vals₁ elem ∗
                live_typed_slice_pts T env
                  (sliceOffset p ⟨k * elemSz.raw⟩ (Int.ofNat (vals.length - k))) (.own 1) vals₂ elem)
          (Back (vals₁ ++ vals₂))) := by
  iintro Hs Hback
  icases live_typed_slice_pts_split_at_mut env p vals elem elemSz elemAl k hwf helay hk $$ Hs with
    ⟨Hpre, Hsuf, Hwand⟩
  isplitl [Hpre]; · iexact Hpre
  isplitl [Hsuf]; · iexact Hsuf
  unfold RegionAbs
  iintro %vals₁ %vals₂ Hpair
  ihave Hw := Hwand $$ %vals₁ %vals₂
  ihave Hrest := regionAbsPure_end $$ Hw Hpair
  iapply Hback $$ %(vals₁ ++ vals₂) Hrest

/-- `mutRefHandle` specialization of `live_typed_slice_pts_split_at_mut_back` over
    `Loc = MrPlace`, `V = List MrValue`. -/
theorem live_typed_slice_pts_split_at_mut_handle [BIFUpdate (IProp GF)]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (vals : List MrValue) (elem : Ty) (elemSz : Size) (elemAl : Align) (k : Nat)
    (Back : List MrValue → IProp GF)
    (hwf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : k ≤ vals.length) :
    ⊢@{IProp GF}
      mutRefHandle (fun pl vs => live_typed_slice_pts T env pl (.own 1) vs elem) p vals Back -∗
      live_typed_slice_pts T env (sliceOffset p Size.ZERO (Int.ofNat k)) (.own 1) (vals.take k) elem ∗
      live_typed_slice_pts T env
        (sliceOffset p ⟨k * elemSz.raw⟩ (Int.ofNat (vals.length - k))) (.own 1) (vals.drop k) elem ∗
      (∀ (vals₁ vals₂ : List MrValue),
        RegionAbs
          iprop(live_typed_slice_pts T env (sliceOffset p Size.ZERO (Int.ofNat k)) (.own 1) vals₁ elem ∗
                live_typed_slice_pts T env
                  (sliceOffset p ⟨k * elemSz.raw⟩ (Int.ofNat (vals.length - k))) (.own 1) vals₂ elem)
          (Back (vals₁ ++ vals₂))) := by
  unfold mutRefHandle
  iintro ⟨Hs, Hback⟩
  iapply live_typed_slice_pts_split_at_mut_back env p vals elem elemSz elemAl k Back hwf helay hk $$ Hs Hback

end LiveSliceSplitAtMut

end LLBC
