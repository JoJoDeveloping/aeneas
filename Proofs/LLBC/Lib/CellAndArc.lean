/-
  Reusable Semantic Library for Thread-Pinned `MyCell<T>` and Heap-Allocated Atomic `MyArc<T>`
  (`LLBC/Lib/CellAndArc.lean`).

  Open-`GF`, 100% independent of `MiniRust/Poly/`.

  Implements:
  - Section 1: Real `MyCell<T>` (`!Sync` thread-pinned interior mutability via `NaCInv` +
      `ExclAuth` logical cell value + `live_place_pts`, with `cell_alloc_share`, `cell_unshare`,
      `cell_get_acc`, `cell_get_wp`, `cell_set_acc`, `cell_set_wp`, `cell_alias_same_demo`,
      `cell_alias_diff_demo`).
  - Section 2: Real Heap-Allocated Atomic `MyArc<T>` Ghost-State & Invariant Library
      (`ArcLibGS GF`, `ArcInnerLayout`, `arcInv`, `arcHandle`, `arcCredit`, fractional share
      vault recovering full `live_place_pts` on last drop).
  - Section 3: Reusable `MyArc<T>` Operational Lift Lemmas (`arc_new_alloc`, `arc_clone_acc`,
      `arc_clone_step`, `arc_deref_read`, `arc_deref_load_wp`, `arc_drop_acc`, `arc_drop_step`,
      `arc_drop_step_uninit`), plus `MyCell<MyArc<T>>` composition (`cell_myarc_compose_demo`).
-/
import Proofs.LLBC.GhostState
import Proofs.LLBC.LivePlaceWP

local stepindex Nat

namespace LLBC.Lib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.LLBC

private theorem later_exists_fupd {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {α : Sort _} {E : CoPset} {Φ : α → IProp GF} :
    (▷ ∃ a : α, Φ a) ⊢@{IProp GF} |={E}=> ∃ a : α, ▷ Φ a :=
  BI.Entails.trans (BI.Entails.trans BI.later_exists_false fupd_intro) fupd_except0

/-! ## Section 1: Thread-Pinned `!Sync` Interior Mutability (`MyCell<T>`) -/

section MyCell

/-- Ghost functor for `MyCell<T>` logical value tracking (`ExclAuth` over `MrValue`). -/
abbrev CellValF : OFunctorPre :=
  constOF (ExclAuth.ExclAuthUR (A := DiscreteO MrValue))

/-- Open Iris functor class for `MyCell<T>`. -/
class CellLibGS (GF : BundledGFunctors) where
  cellValElem : ElemG GF CellValF

attribute [reducible, instance] CellLibGS.cellValElem

/-- Combined ghost name for a shared `MyCell<T>` (`NaCInv` name + `ExclAuth` value name). -/
structure CellName where
  cinv : GName
  val  : GName
  deriving DecidableEq, Inhabited

/-- Thread-local non-atomic invariant pool permission (`na_own`). -/
abbrev na_own {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [LLBCBaseGS GF]
    (pool : NaInvPoolName) (F : CoPset) : IProp GF :=
  NonAtomicInvariant.own pool F

section CellTokens

variable {GF : BundledGFunctors} [C : CellLibGS GF]

/-- Authoritative cell value token (held inside the thread-pinned `NaCInv`). -/
def cellGhost (γ : GName) (v : MrValue) : IProp GF :=
  iOwn (E := C.cellValElem) γ (ExclAuth.auth (DiscreteO.mk v))

/-- Fragmental logical cell value token (owned by the thread using `&MyCell<T>`). -/
def cellVal (γ : GName) (v : MrValue) : IProp GF :=
  iOwn (E := C.cellValElem) γ (ExclAuth.frag (DiscreteO.mk v))

instance instTimelessCellGhost (γ : GName) (v : MrValue) :
    Timeless (PROP := IProp GF) (cellGhost γ v) := by
  unfold cellGhost; infer_instance

instance instTimelessCellVal (γ : GName) (v : MrValue) :
    Timeless (PROP := IProp GF) (cellVal γ v) := by
  unfold cellVal; infer_instance

theorem cell_val_alloc (v : MrValue) :
    ⊢@{IProp GF} |==> ∃ γ : GName, cellGhost (GF := GF) γ v ∗ cellVal γ v := by
  unfold cellGhost cellVal
  have hv : ✓ ((ExclAuth.auth (DiscreteO.mk v) : ExclAuth.ExclAuthUR (A := DiscreteO MrValue)) •
      ExclAuth.frag (DiscreteO.mk v)) := ExclAuth.valid
  imod iOwn_alloc (E := C.cellValElem) _ hv with ⟨%γ, Hown⟩
  imodintro
  iexists γ
  icases iOwn_op.mp $$ Hown with ⟨Ha, Hf⟩
  iframe

theorem cell_ghost_agree {γ : GName} {v₁ v₂ : MrValue} :
    ⊢@{IProp GF} cellGhost (GF := GF) γ v₁ -∗ cellVal γ v₂ -∗ ⌜v₁ = v₂⌝ := by
  unfold cellGhost cellVal
  iintro Ha Hf
  icombine Ha Hf as H
  ihave %hv := iOwn_cmraValid $$ H
  ipureintro
  exact DiscreteO.eqv_inj (ExclAuth.agree hv)

theorem cell_ghost_update {γ : GName} {v₁ v₂ : MrValue} (v' : MrValue) :
    ⊢@{IProp GF} cellGhost (GF := GF) γ v₁ -∗ cellVal γ v₂ ==∗
      cellGhost γ v' ∗ cellVal γ v' := by
  unfold cellGhost cellVal
  iintro Ha Hf
  have hupd :
      ((ExclAuth.auth (DiscreteO.mk v₁) : CellValF.ap (IProp GF)) •
        ExclAuth.frag (DiscreteO.mk v₂)) ~~>
      ((ExclAuth.auth (DiscreteO.mk v') : CellValF.ap (IProp GF)) •
        ExclAuth.frag (DiscreteO.mk v')) :=
    ExclAuth.update
  imod (iOwn_update_op (E := C.cellValElem) hupd) $$ [Ha Hf] with H'
  · iframe
  imodintro
  icases iOwn_op.mp $$ H' with ⟨Ha', Hf'⟩
  iframe

end CellTokens

section CellInvariantAndOps

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
variable [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [C : CellLibGS GF]

/-- Thread-pinned `NaCInv` body for `&MyCell<T>`: owns physical `live_place_pts ... (.own 1) v ty`,
    value predicate `P v`, and authoritative `cellGhost γ_val v`. -/
def cellInv (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF] [CellLibGS GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (γ_val : GName)
    (P : MrValue → IProp GF := fun _ => iprop(emp)) : IProp GF :=
  iprop(∃ v : MrValue,
    live_place_pts T env p (.own 1) v ty ∗
    P v ∗
    cellGhost γ_val v)

instance instTimelessCellInv (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (γ_val : GName)
    (P : MrValue → IProp GF) [∀ v, Timeless (PROP := IProp GF) (P v)] :
    Timeless (PROP := IProp GF) (cellInv T env p ty γ_val P) := by
  unfold cellInv; infer_instance

/-- Thread-pinned, duplicable (fractional `q`) shared handle `&MyCell<T>` over `NaCInv`.
    Not `Sync`: opening it requires the thread's `na_own pool F`. -/
def cellShr (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [CellLibGS GF]
    (pool : NaInvPoolName) (N : Namespace) (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (ty : Ty) (γ : CellName) (q : Qp)
    (P : MrValue → IProp GF := fun _ => iprop(emp)) : IProp GF :=
  iprop(NaCInv.na_cinv pool N γ.cinv (cellInv T env p ty γ.val P) ∗
        NaCInv.own γ.cinv q)

instance instFractionalCellShr (pool : NaInvPoolName) (N : Namespace)
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (γ : CellName)
    (P : MrValue → IProp GF) :
    Fractional (PROP := IProp GF) (fun q => cellShr T pool N env p ty γ q P) where
  fractional q₁ q₂ := by
    unfold cellShr
    isplit
    · iintro ⟨#Hinv, Hown⟩
      icases (NaCInv.instFractionalOwn (GF := GF) γ.cinv).fractional q₁ q₂ |>.mp $$ Hown with
        ⟨Ho1, Ho2⟩
      isplitl [Ho1]
      · isplitr; · iexact Hinv
        iexact Ho1
      · isplitr; · iexact Hinv
        iexact Ho2
    · iintro ⟨⟨#Hinv, Ho1⟩, ⟨_, Ho2⟩⟩
      isplitr; · iexact Hinv
      iapply (NaCInv.instFractionalOwn (GF := GF) γ.cinv).fractional q₁ q₂ |>.mpr
      iframe Ho1 Ho2

instance instAsFractionalCellShr {ioΦ ioq} (pool : NaInvPoolName) (N : Namespace)
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (γ : CellName) (q : Qp)
    (P : MrValue → IProp GF) :
    AsFractional (PROP := IProp GF) (cellShr T pool N env p ty γ q P) ioΦ
      (fun r => cellShr T pool N env p ty γ r P) ioq q :=
  fractional_as_fractional (Φ := fun r => cellShr T pool N env p ty γ r P) q

theorem cellShr_half (pool : NaInvPoolName) (N : Namespace)
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (γ : CellName) (q : Qp)
    (P : MrValue → IProp GF := fun _ => iprop(emp)) :
    cellShr T pool N env p ty γ q P ⊣⊢@{IProp GF}
      cellShr T pool N env p ty γ q.half P ∗
      cellShr T pool N env p ty γ q.half P := by
  have h := (instFractionalCellShr pool N env p ty γ P).fractional q.half q.half
  rw [Qp.half_add_half] at h
  exact h

/-- Share unique `live_place_pts T env p (.own 1) v₀ ty ∗ P v₀` into a thread-pinned
    `cellShr T pool N env p ty γ 1 P` plus the exclusive logical value token `cellVal γ.val v₀`. -/
theorem cell_alloc_share (pool : NaInvPoolName) (N : Namespace)
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (v₀ : MrValue)
    (P : MrValue → IProp GF := fun _ => iprop(emp)) {E : CoPset} :
    live_place_pts T env p (.own 1) v₀ ty ∗ P v₀ ⊢@{IProp GF}
      |={E}=> ∃ γ : CellName,
        cellShr T pool N env p ty γ 1 P ∗ cellVal γ.val v₀ := by
  iintro ⟨Hpts, HP⟩
  imod cell_val_alloc (GF := GF) v₀ with ⟨%γ_val, Hghost, Hval⟩
  imod NaCInv.alloc (p := pool) (E := E) (N := N)
      (P := cellInv T env p ty γ_val P) $$ [Hpts HP Hghost] with ⟨%γ_cinv, #Hcinv, Hown⟩
  · inext
    unfold cellInv
    iexists v₀
    iframe Hpts HP Hghost
  imodintro
  iexists ⟨γ_cinv, γ_val⟩
  unfold cellShr
  iframe Hcinv Hown Hval

/-- Convenience `cell_alloc_share` for `P := fun _ => emp` directly from `live_place_pts`. -/
theorem cell_alloc_share_emp (pool : NaInvPoolName) (N : Namespace)
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (v₀ : MrValue) {E : CoPset} :
    live_place_pts T env p (.own 1) v₀ ty ⊢@{IProp GF}
      |={E}=> ∃ γ : CellName,
        cellShr T pool N env p ty γ 1 ∗ cellVal γ.val v₀ := by
  iintro Hpts
  iapply (cell_alloc_share pool N env p ty v₀ (fun _ => iprop(emp)))
  isplitl [Hpts]; · iexact Hpts
  itrivial

omit [LLBCBaseGS GF] in
private theorem cell_inv_open {E : CoPset}
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (γ_val : GName)
    (P : MrValue → IProp GF) :
    ▷ cellInv T env p ty γ_val P ⊢@{IProp GF}
      |={E}=> ∃ v' : MrValue,
        live_place_pts T env p (.own 1) v' ty ∗ ▷ P v' ∗ cellGhost γ_val v' := by
  unfold cellInv
  iintro Hbody
  imod (later_exists_fupd (E := E)) $$ Hbody with ⟨%v', Hbody1⟩
  icases BI.later_sep.mp $$ Hbody1 with ⟨Hpts_later, Hrest_later⟩
  icases BI.later_sep.mp $$ Hrest_later with ⟨HP_later, Hghost_later⟩
  imod Hpts_later with Hpts
  imod Hghost_later with Hghost
  imodintro
  iexists v'
  iframe Hpts HP_later Hghost

omit [LLBCBaseGS GF] in
private theorem cell_inv_close
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (γ_val : GName)
    (P : MrValue → IProp GF) (v : MrValue) :
    ⊢@{IProp GF}
      live_place_pts T env p (.own 1) v ty -∗
      ▷ P v -∗
      cellGhost γ_val v -∗
      ▷ cellInv T env p ty γ_val P := by
  iintro Hpts HP Hghost
  have h1 : iprop(live_place_pts T env p (.own 1) v ty ∗ P v ∗ cellGhost γ_val v) ⊢
      cellInv T env p ty γ_val P := by
    unfold cellInv
    iintro H; iexists v; iexact H
  iapply (BI.later_mono h1)
  iapply BI.later_sep.mpr
  isplitl [Hpts]
  · iapply BI.later_intro; iexact Hpts
  iapply BI.later_sep.mpr
  isplitl [HP]
  · iexact HP
  · iapply BI.later_intro; iexact Hghost

/-- Cancel a full `cellShr T pool N env p ty γ 1 P` and `cellVal γ.val v` back into
    unique `live_place_pts T env p (.own 1) v ty ∗ ▷ P v`. -/
theorem cell_unshare (pool : NaInvPoolName) (N : Namespace)
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (γ : CellName) (v : MrValue)
    (P : MrValue → IProp GF := fun _ => iprop(emp))
    {E : CoPset} (hNE : ↑N ⊆ E) :
    cellShr T pool N env p ty γ 1 P ∗ cellVal γ.val v ⊢@{IProp GF}
      |={E}=> live_place_pts T env p (.own 1) v ty ∗ ▷ P v := by
  unfold cellShr
  iintro ⟨⟨#Hcinv, Hown⟩, Hval⟩
  imod NaCInv.cancel (p := pool) (E := E) (N := N) (γ := γ.cinv)
      (P := cellInv T env p ty γ.val P) hNE $$ Hcinv Hown with Hbody
  imod (cell_inv_open (E := E) env p ty γ.val P) $$ Hbody with ⟨%v', Hpts, HP, Hghost⟩
  icases cell_ghost_agree $$ Hghost Hval with %heq
  subst heq
  imodintro
  iframe Hpts HP

/-- Timeless convenience corollary of `cell_unshare` stripping `▷` from `P v`. -/
theorem cell_unshare_timeless (pool : NaInvPoolName) (N : Namespace)
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (γ : CellName) (v : MrValue)
    (P : MrValue → IProp GF := fun _ => iprop(emp))
    [Timeless (PROP := IProp GF) (P v)]
    {E : CoPset} (hNE : ↑N ⊆ E) :
    cellShr T pool N env p ty γ 1 P ∗ cellVal γ.val v ⊢@{IProp GF}
      |={E}=> live_place_pts T env p (.own 1) v ty ∗ P v := by
  iintro H
  imod (cell_unshare pool N env p ty γ v P hNE) $$ H with ⟨Hpts, >HP⟩
  imodintro
  iframe Hpts HP

/-- Open `cellShr` using `na_own pool F` to access `live_place_pts T env p (.own 1) v ty`
    for reading `v`, preserving `cellVal γ.val v` and returning `na_own pool F` on close. -/
theorem cell_get_acc (pool : NaInvPoolName) (N : Namespace)
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (γ : CellName) (q : Qp)
    (v : MrValue) (P : MrValue → IProp GF := fun _ => iprop(emp))
    {E F : CoPset} (hNE : ↑N ⊆ E) (hNF : ↑N ⊆ F) :
    cellShr T pool N env p ty γ q P ∗ cellVal γ.val v ∗ na_own (GF := GF) pool F ⊢@{IProp GF}
      |={E}=>
        live_place_pts T env p (.own 1) v ty ∗
        ▷ P v ∗
        na_own (GF := GF) pool (F \ ↑N) ∗
        (live_place_pts T env p (.own 1) v ty ∗ ▷ P v ∗ na_own (GF := GF) pool (F \ ↑N) ={E}=∗
          cellShr T pool N env p ty γ q P ∗ cellVal γ.val v ∗ na_own (GF := GF) pool F) := by
  unfold cellShr
  iintro ⟨⟨#Hcinv, Hown⟩, Hval, Hpool⟩
  imod NaCInv.acc (p := pool) (E := E) (F := F) (N := N) (γ := γ.cinv) (q := q)
      (P := cellInv T env p ty γ.val P) hNE hNF $$ Hcinv Hown Hpool with
    ⟨Hbody, Hpool_diff, Hclose⟩
  imod (cell_inv_open (E := E) env p ty γ.val P) $$ Hbody with ⟨%v', Hpts, HP, Hghost⟩
  icases cell_ghost_agree $$ Hghost Hval with %heq
  rcases heq with rfl
  imodintro
  isplitl [Hpts]; · iexact Hpts
  isplitl [HP]; · iexact HP
  isplitl [Hpool_diff]; · iexact Hpool_diff
  iintro ⟨Hpts', HP', Hpool_diff'⟩
  imod Hclose $$ [Hpts' HP' Hghost Hpool_diff'] with ⟨Hown', Hpool'⟩
  · isplitr [Hpool_diff']
    · iapply (cell_inv_close env p ty γ.val P v') $$ Hpts' HP' Hghost
    · iexact Hpool_diff'
  imodintro
  isplitl [Hown']
  · isplitr; · iexact Hcinv
    iexact Hown'
  iframe Hval Hpool'

/-- Open `cellShr` using `na_own pool F` to mutate `live_place_pts T env p (.own 1) v ty`
    to any new value `v'` (satisfying `▷ P v'`), updating `cellVal γ.val v` to `cellVal γ.val v'`
    and returning `na_own pool F` on close. -/
theorem cell_set_acc (pool : NaInvPoolName) (N : Namespace)
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (γ : CellName) (q : Qp)
    (v : MrValue) (P : MrValue → IProp GF := fun _ => iprop(emp))
    {E F : CoPset} (hNE : ↑N ⊆ E) (hNF : ↑N ⊆ F) :
    cellShr T pool N env p ty γ q P ∗ cellVal γ.val v ∗ na_own (GF := GF) pool F ⊢@{IProp GF}
      |={E}=>
        live_place_pts T env p (.own 1) v ty ∗
        ▷ P v ∗
        na_own (GF := GF) pool (F \ ↑N) ∗
        (∀ v' : MrValue,
          live_place_pts T env p (.own 1) v' ty ∗ ▷ P v' ∗ na_own (GF := GF) pool (F \ ↑N) ={E}=∗
          cellShr T pool N env p ty γ q P ∗ cellVal γ.val v' ∗ na_own (GF := GF) pool F) := by
  unfold cellShr
  iintro ⟨⟨#Hcinv, Hown⟩, Hval, Hpool⟩
  imod NaCInv.acc (p := pool) (E := E) (F := F) (N := N) (γ := γ.cinv) (q := q)
      (P := cellInv T env p ty γ.val P) hNE hNF $$ Hcinv Hown Hpool with
    ⟨Hbody, Hpool_diff, Hclose⟩
  imod (cell_inv_open (E := E) env p ty γ.val P) $$ Hbody with ⟨%v', Hpts, HP, Hghost⟩
  icases cell_ghost_agree $$ Hghost Hval with %heq
  subst heq
  imodintro
  isplitl [Hpts]; · iexact Hpts
  isplitl [HP]; · iexact HP
  isplitl [Hpool_diff]; · iexact Hpool_diff
  iintro %v_new ⟨Hpts', HP', Hpool_diff'⟩
  imod cell_ghost_update v_new $$ Hghost Hval with ⟨Hghost', Hval'⟩
  imod Hclose $$ [Hpts' HP' Hghost' Hpool_diff'] with ⟨Hown', Hpool'⟩
  · isplitr [Hpool_diff']
    · iapply (cell_inv_close env p ty γ.val P v_new) $$ Hpts' HP' Hghost'
    · iexact Hpool_diff'
  imodintro
  isplitl [Hown']
  · isplitr; · iexact Hcinv
    iexact Hown'
  iframe Hval' Hpool'

/-- Operational WP rule for `MyCell::get` (`env.placeLoadLang p ty`) on a shared `&MyCell<T>`
    when `ty.hasNoSafePtrs = true`. -/
theorem cell_get_wp [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (pool : NaInvPoolName) (N : Namespace)
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (γ : CellName) (q : Qp)
    (v : MrValue) (P : MrValue → IProp GF := fun _ => iprop(emp))
    {F : CoPset} (hNF : ↑N ⊆ F)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    cellShr T pool N env p ty γ q P ∗ cellVal γ.val v ∗ na_own (GF := GF) pool F ⊢
      WPi (embedLangStep tid (env.placeLoadLang p ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = v⌝ ∗ cellShr T pool N env p ty γ q P ∗
          cellVal γ.val v ∗ na_own (GF := GF) pool F }} := by
  iintro H
  imod (cell_get_acc pool N env p ty γ q v P CoPset.subseteq_top hNF) $$ H with
    ⟨Hpts, HP, Hpool_diff, Hclose⟩
  ihave Hwp := iwp_placeLoad_noSafePtrs_live SpawnOblig TermPost tid env p (.own 1) v ty hwf hno $$ Hpts
  iapply wpi_fupd
  iapply (wpi_wand (PROP := IProp GF)) $$ Hwp
  iintro %res ⟨%hres, Hpts'⟩
  imod Hclose $$ [Hpts' HP Hpool_diff] with ⟨Hshr, Hval, Hpool⟩
  · iframe Hpts' HP Hpool_diff
  imodintro
  isplitr; · ipureintro; exact hres
  iframe Hshr Hval Hpool

/-- Operational WP rule for `MyCell::set` (`env.placeStoreLang p v' ty`) on a shared `&MyCell<T>`,
    returning the previous value's `▷ P v` in the postcondition. -/
theorem cell_set_wp (hwide : Target.WidePtrWf T)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (pool : NaInvPoolName) (N : Namespace)
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (γ : CellName) (q : Qp)
    (v v' : MrValue) (P : MrValue → IProp GF := fun _ => iprop(emp))
    {F : CoPset} (hNF : ↑N ⊆ F) (hwf : ty.Wf T env.prog) :
    val_valid T env v' ty ∗ P v' ∗
      cellShr T pool N env p ty γ q P ∗ cellVal γ.val v ∗ na_own (GF := GF) pool F ⊢
      WPi (embedLangStep tid (env.placeStoreLang p v' ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => iprop(▷ P v ∗ cellShr T pool N env p ty γ q P ∗
          cellVal γ.val v' ∗ na_own (GF := GF) pool F) }} := by
  iintro ⟨Hv', HP', H⟩
  imod (cell_set_acc pool N env p ty γ q v P CoPset.subseteq_top hNF) $$ H with
    ⟨Hpts, HP_old, Hpool_diff, Hclose⟩
  ihave Hwp := iwp_placeStore_live hwide SpawnOblig TermPost tid env p v v' ty hwf $$ [Hv' Hpts]
  · iframe Hv' Hpts
  iapply wpi_fupd
  iapply (wpi_wand (PROP := IProp GF)) $$ Hwp
  iintro %u Hpts'; cases u
  imod Hclose $$ %v' [Hpts' HP' Hpool_diff] with Hrest
  · isplitl [Hpts']; · iexact Hpts'
    isplitr [Hpool_diff]; · inext; iexact HP'
    iexact Hpool_diff
  imodintro
  iframe HP_old Hrest

/-- Shared-aliasing demo (`cell_alias_test(&c, &c) == 20`):
    Two aliased `&MyCell<u64>` handles sharing the same `γ` observe `x.set(10); y.set(20); x.get() == 20`. -/
theorem cell_alias_same_demo (hwide : Target.WidePtrWf T)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (pool : NaInvPoolName) (N : Namespace)
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (γ : CellName)
    (q₁ q₂ : Qp) (v₀ : MrValue) {F : CoPset} (hNF : ↑N ⊆ F)
    (hwf : Ty.Wf T env.prog (.Int ⟨.Unsigned, Size.fromBytesConst 8⟩))
    (h10 : IntType.canRepresent ⟨.Unsigned, Size.fromBytesConst 8⟩ 10 = true)
    (h20 : IntType.canRepresent ⟨.Unsigned, Size.fromBytesConst 8⟩ 20 = true) :
    let u64Ty := Ty.Int ⟨.Unsigned, Size.fromBytesConst 8⟩
    cellShr T pool N env p u64Ty γ q₁ ∗
      cellShr T pool N env p u64Ty γ q₂ ∗
      cellVal γ.val v₀ ∗
      na_own (GF := GF) pool F ⊢
      WPi (embedLangStep tid
        (env.placeStoreLang p (.Int 10) u64Ty >>= fun () =>
         env.placeStoreLang p (.Int 20) u64Ty >>= fun () =>
         env.placeLoadLang p u64Ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = .Int 20⌝ ∗
          cellShr T pool N env p u64Ty γ q₁ ∗
          cellShr T pool N env p u64Ty γ q₂ ∗
          cellVal γ.val (.Int 20) ∗
          na_own (GF := GF) pool F }} := by
  intro u64Ty
  iintro ⟨Hshr₁, Hshr₂, Hval, Hpool⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤
    (env.placeStoreLang p (.Int 10) u64Ty))
  ihave Hwp1 := cell_set_wp hwide SpawnOblig NoErrPost tid pool N env p u64Ty γ q₁ v₀ (.Int 10)
    (fun _ => iprop(emp)) hNF hwf $$ [Hshr₁ Hval Hpool]
  · isplitr; · unfold val_valid; ipureintro; exact h10
    isplitr; · itrivial
    iframe Hshr₁ Hval Hpool
  iapply wpi_wand $$ Hwp1
  iintro %u ⟨_, Hshr₁', Hval10, Hpool1⟩; cases u
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤
    (env.placeStoreLang p (.Int 20) u64Ty))
  ihave Hwp2 := cell_set_wp hwide SpawnOblig NoErrPost tid pool N env p u64Ty γ q₂ (.Int 10) (.Int 20)
    (fun _ => iprop(emp)) hNF hwf $$ [Hshr₂ Hval10 Hpool1]
  · isplitr; · unfold val_valid; ipureintro; exact h20
    isplitr; · itrivial
    iframe Hshr₂ Hval10 Hpool1
  iapply wpi_wand $$ Hwp2
  iintro %u ⟨_, Hshr₂', Hval20, Hpool2⟩; cases u
  ihave Hwp3 := cell_get_wp SpawnOblig TermPost tid pool N env p u64Ty γ q₁ (.Int 20)
    (fun _ => iprop(emp)) hNF hwf (by simp [u64Ty, Ty.hasNoSafePtrs]) $$ [Hshr₁' Hval20 Hpool2]
  · iframe Hshr₁' Hval20 Hpool2
  iapply wpi_wand $$ Hwp3
  iintro %res ⟨%hres, Hshr₁'', Hval20', Hpool3⟩
  isplitr; · ipureintro; exact hres
  iframe Hshr₁'' Hshr₂' Hval20' Hpool3

/-- Disjoint-cell demo (`cell_alias_test(&a, &b) == 10`):
    Two disjoint `&MyCell<u64>` handles with distinct `(γ₁, γ₂)` observe `x.set(10); y.set(20); x.get() == 10`. -/
theorem cell_alias_diff_demo (hwide : Target.WidePtrWf T)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (pool : NaInvPoolName) (N₁ N₂ : Namespace)
    (env : GlobalEnv (BasicMem T)) (p₁ p₂ : MrPlace) (γ₁ γ₂ : CellName)
    (q₁ q₂ : Qp) (v₁ v₂ : MrValue) {F : CoPset}
    (hNF₁ : ↑N₁ ⊆ F) (hNF₂ : ↑N₂ ⊆ F)
    (hwf : Ty.Wf T env.prog (.Int ⟨.Unsigned, Size.fromBytesConst 8⟩))
    (h10 : IntType.canRepresent ⟨.Unsigned, Size.fromBytesConst 8⟩ 10 = true)
    (h20 : IntType.canRepresent ⟨.Unsigned, Size.fromBytesConst 8⟩ 20 = true) :
    let u64Ty := Ty.Int ⟨.Unsigned, Size.fromBytesConst 8⟩
    cellShr T pool N₁ env p₁ u64Ty γ₁ q₁ ∗
      cellShr T pool N₂ env p₂ u64Ty γ₂ q₂ ∗
      cellVal γ₁.val v₁ ∗
      cellVal γ₂.val v₂ ∗
      na_own (GF := GF) pool F ⊢
      WPi (embedLangStep tid
        (env.placeStoreLang p₁ (.Int 10) u64Ty >>= fun () =>
         env.placeStoreLang p₂ (.Int 20) u64Ty >>= fun () =>
         env.placeLoadLang p₁ u64Ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = .Int 10⌝ ∗
          cellShr T pool N₁ env p₁ u64Ty γ₁ q₁ ∗
          cellShr T pool N₂ env p₂ u64Ty γ₂ q₂ ∗
          cellVal γ₁.val (.Int 10) ∗
          cellVal γ₂.val (.Int 20) ∗
          na_own (GF := GF) pool F }} := by
  intro u64Ty
  iintro ⟨Hshr₁, Hshr₂, Hval₁, Hval₂, Hpool⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤
    (env.placeStoreLang p₁ (.Int 10) u64Ty))
  ihave Hwp1 := cell_set_wp hwide SpawnOblig NoErrPost tid pool N₁ env p₁ u64Ty γ₁ q₁ v₁ (.Int 10)
    (fun _ => iprop(emp)) hNF₁ hwf $$ [Hshr₁ Hval₁ Hpool]
  · isplitr; · unfold val_valid; ipureintro; exact h10
    isplitr; · itrivial
    iframe Hshr₁ Hval₁ Hpool
  iapply wpi_wand $$ Hwp1
  iintro %u ⟨_, Hshr₁', Hval₁', Hpool1⟩; cases u
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤
    (env.placeStoreLang p₂ (.Int 20) u64Ty))
  ihave Hwp2 := cell_set_wp hwide SpawnOblig NoErrPost tid pool N₂ env p₂ u64Ty γ₂ q₂ v₂ (.Int 20)
    (fun _ => iprop(emp)) hNF₂ hwf $$ [Hshr₂ Hval₂ Hpool1]
  · isplitr; · unfold val_valid; ipureintro; exact h20
    isplitr; · itrivial
    iframe Hshr₂ Hval₂ Hpool1
  iapply wpi_wand $$ Hwp2
  iintro %u ⟨_, Hshr₂', Hval₂', Hpool2⟩; cases u
  ihave Hwp3 := cell_get_wp SpawnOblig TermPost tid pool N₁ env p₁ u64Ty γ₁ q₁ (.Int 10)
    (fun _ => iprop(emp)) hNF₁ hwf (by simp [u64Ty, Ty.hasNoSafePtrs]) $$ [Hshr₁' Hval₁' Hpool2]
  · iframe Hshr₁' Hval₁' Hpool2
  iapply wpi_wand $$ Hwp3
  iintro %res ⟨%hres, Hshr₁'', Hval₁'', Hpool3⟩
  isplitr; · ipureintro; exact hres
  iframe Hshr₁'' Hshr₂' Hval₁'' Hval₂' Hpool3

end CellInvariantAndOps

end MyCell

/-! ## Section 2: Real Heap-Allocated Atomic `MyArc<T>` Ghost-State & Invariant Library -/

section MyArcGhost

/-- Positive natural number for live `MyArc` refcounts (`n > 0`). -/
@[ext]
structure PosNat where
  val : Nat
  pos : 0 < val
  deriving DecidableEq

instance : COFE PosNat := COFE.ofDiscrete _
instance : OFE.Discrete PosNat := ⟨fun h => h⟩
instance (x : PosNat) : OFE.DiscreteE x := ⟨fun h => h⟩

@[instance_reducible]
def PosNat.cmraData : CMRAData PosNat where
  pcore _ := none
  op x y := ⟨x.val + y.val, Nat.add_pos_left x.pos y.val⟩
  ValidN _ _ := True
  Valid _ := True
  op_ne.ne _ _ _ h := by cases h; rfl
  pcore_ne _ h := by cases h
  validN_ne _ := id
  valid_iff_validN := .symm (forall_const _)
  validN_succ := id
  validN_op_left _ := trivial
  assoc {x y z} := by cases x; cases y; cases z; simp [Nat.add_assoc]
  comm {x y} := by cases x; cases y; simp [Nat.add_comm]
  pcore_op_left h := by cases h
  pcore_idem h := by cases h
  extend {n x y1 y2} _ h := ⟨y1, y2, h, .rfl, .rfl⟩
  pcore_op_mono h := by cases h

instance : CMRA PosNat := ofCMRAData PosNat.cmraData
instance : ORA.Discrete PosNat where
  discrete_valid := id
  discrete_ord h := h

/-- Additive natural number for `MyArc` bounded clone-capacity credits. -/
@[ext]
structure ArcNat where
  val : Nat
  deriving DecidableEq, Inhabited

instance : COFE ArcNat := COFE.ofDiscrete _
instance : OFE.Discrete ArcNat := ⟨fun h => h⟩
instance (x : ArcNat) : OFE.DiscreteE x := ⟨fun h => h⟩

instance : CMRA ArcNat :=
  CMRA.ofDiscreteTotal (fun _ => ⟨0⟩) (fun x y => ⟨x.val + y.val⟩) (fun _ => True)
    (fun x y z => by cases x; cases y; cases z; simp [Nat.add_assoc])
    (fun x y => by cases x; cases y; simp [Nat.add_comm])
    (fun x => by cases x; simp [Nat.zero_add])
    (fun _ => rfl)
    (fun _ _ _ => trivial)
    (fun _ _ => ⟨⟨0⟩, rfl⟩)

instance : UCMRA ArcNat := UORA.ofUCMRAData {
  unit := ⟨0⟩
  unit_valid := trivial
  unit_left_id := fun {x} => by cases x with | mk v => exact congrArg ArcNat.mk (Nat.zero_add v)
  pcore_unit := rfl
}

instance : ORA.Discrete ArcNat where
  discrete_valid := id
  discrete_ord h := h

private abbrev ArcCountAuth := Auth (Option (PosNat × Qp))
private abbrev ArcCapAuth   := Auth ArcNat

private abbrev posOne : PosNat := ⟨1, Nat.zero_lt_one⟩
private abbrev posTwo : PosNat := ⟨2, by decide⟩

/-- Combined ghost functor for `MyArc<T>`:
    1. `Auth (Option (PosNat × Qp))`: live refcount `n > 0` + live fractional data share `q_live`
       (or `none` once deallocated), paired with per-handle `◯ (some (⟨1, _⟩, q))`.
    2. `Auth ArcNat`: persistent ceiling `●{.discard} cap` and clone-capacity fragments `◯ k`.
    3. `Option (Agree (DiscreteO MrValue))`: immutable `data : T` value agreement. -/
abbrev ArcGhostF : OFunctorPre :=
  constOF (Prod ArcCountAuth (Prod ArcCapAuth (Option (Agree (DiscreteO MrValue)))))

/-- Open Iris functor class for `MyArc<T>`. -/
class ArcLibGS (GF : BundledGFunctors) where
  arcElem : ElemG GF ArcGhostF

attribute [reducible, instance] ArcLibGS.arcElem

section ArcTokens

variable {GF : BundledGFunctors} [A : ArcLibGS GF]

private def arcAuthElem (n : PosNat) (q_live : Qp) : ArcGhostF.ap (IProp GF) :=
  ((Auth.auth (.own 1) (some (n, q_live)) : ArcCountAuth), (UORA.unit : ArcCapAuth), none)

private def arcZeroElem : ArcGhostF.ap (IProp GF) :=
  ((Auth.auth (.own 1) none : ArcCountAuth), (UORA.unit : ArcCapAuth), none)

private def arcFragElem (q : Qp) : ArcGhostF.ap (IProp GF) :=
  ((Auth.frag (some (posOne, q)) : ArcCountAuth), (UORA.unit : ArcCapAuth), none)

private def arcCapMaxElem (cap : Nat) : ArcGhostF.ap (IProp GF) :=
  ((UORA.unit : ArcCountAuth), (Auth.auth .discard ⟨cap⟩ : ArcCapAuth), none)

private def arcCapFragElem (k : Nat) : ArcGhostF.ap (IProp GF) :=
  ((UORA.unit : ArcCountAuth), (Auth.frag ⟨k⟩ : ArcCapAuth), none)

private def arcValElem (v : MrValue) : ArcGhostF.ap (IProp GF) :=
  ((UORA.unit : ArcCountAuth), (UORA.unit : ArcCapAuth), some (toAgree (DiscreteO.mk v)))

/-- Authoritative live state token inside `arcInv`: exact refcount `n > 0` and live handle share `q_live`. -/
def arcAuthPos (γ : GName) (n : PosNat) (q_live : Qp) : IProp GF :=
  iOwn (E := A.arcElem) γ (arcAuthElem n q_live)

/-- Authoritative deallocated state token inside `arcInv` (`n = 0`). -/
def arcAuthZero (γ : GName) : IProp GF :=
  iOwn (E := A.arcElem) γ arcZeroElem

/-- Per-handle fragment token proving `n ≥ 1` and owning fractional share `q` of `q_live`. -/
def arcFrag (γ : GName) (q : Qp) : IProp GF :=
  iOwn (E := A.arcElem) γ (arcFragElem q)

/-- Persistent upper-bound token on total concurrent `MyArc` refcounts (`≤ cap`). -/
def arcCapMax (γ : GName) (cap : Nat) : IProp GF :=
  iOwn (E := A.arcElem) γ (arcCapMaxElem cap)

/-- Clone-capacity fragment (`k` remaining clone credits, or `n` used inside `arcInv`). -/
def arcCredit (γ : GName) (k : Nat) : IProp GF :=
  iOwn (E := A.arcElem) γ (arcCapFragElem k)

/-- Persistent value-agreement token fixing the immutable `data : T` value of `MyArc<T>`. -/
def arcValAgree (γ : GName) (v : MrValue) : IProp GF :=
  iOwn (E := A.arcElem) γ (arcValElem v)

instance instTimelessArcAuthPos (γ : GName) (n : PosNat) (q : Qp) :
    Timeless (PROP := IProp GF) (arcAuthPos γ n q) := by
  unfold arcAuthPos; infer_instance

instance instTimelessArcAuthZero (γ : GName) :
    Timeless (PROP := IProp GF) (arcAuthZero γ) := by
  unfold arcAuthZero; infer_instance

instance instTimelessArcFrag (γ : GName) (q : Qp) :
    Timeless (PROP := IProp GF) (arcFrag γ q) := by
  unfold arcFrag; infer_instance

instance instTimelessArcCapMax (γ : GName) (cap : Nat) :
    Timeless (PROP := IProp GF) (arcCapMax γ cap) := by
  unfold arcCapMax; infer_instance

instance instPersistentArcCapMax (γ : GName) (cap : Nat) :
    Persistent (PROP := IProp GF) (arcCapMax γ cap) := by
  unfold arcCapMax arcCapMaxElem; infer_instance

instance instTimelessArcCredit (γ : GName) (k : Nat) :
    Timeless (PROP := IProp GF) (arcCredit γ k) := by
  unfold arcCredit; infer_instance

instance instTimelessArcValAgree (γ : GName) (v : MrValue) :
    Timeless (PROP := IProp GF) (arcValAgree γ v) := by
  unfold arcValAgree; infer_instance

instance instPersistentArcValAgree (γ : GName) (v : MrValue) :
    Persistent (PROP := IProp GF) (arcValAgree γ v) := by
  unfold arcValAgree arcValElem; infer_instance

theorem arcValAgree_agree {γ : GName} {v₁ v₂ : MrValue} :
    ⊢@{IProp GF} arcValAgree (GF := GF) γ v₁ -∗ arcValAgree γ v₂ -∗ ⌜v₁ = v₂⌝ := by
  unfold arcValAgree arcValElem
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := iOwn_cmraValid $$ H
  ipureintro
  have hv3 : ✓ (toAgree (DiscreteO.mk v₁) • toAgree (DiscreteO.mk v₂)) := hv.2.2
  exact DiscreteO.eqv_inj (toAgree_op_valid_iff_eq.mp hv3)

private theorem posNat_op_val (a b : PosNat) : (a • b).val = a.val + b.val := rfl

theorem arcCredit_op (γ : GName) (k₁ k₂ : Nat) :
    arcCredit (GF := GF) γ (k₁ + k₂) ⊣⊢@{IProp GF}
      arcCredit γ k₁ ∗ arcCredit γ k₂ := by
  unfold arcCredit arcCapFragElem
  have hunit1 : (UORA.unit : ArcCountAuth) = (UORA.unit : ArcCountAuth) • (UORA.unit : ArcCountAuth) :=
    UORA.unit_left_id.symm
  have hcap_op : (Auth.frag (⟨k₁ + k₂⟩ : ArcNat) : ArcCapAuth) =
      (Auth.frag (⟨k₁⟩ : ArcNat) : ArcCapAuth) • (Auth.frag (⟨k₂⟩ : ArcNat) : ArcCapAuth) := by
    have hadd : (⟨k₁ + k₂⟩ : ArcNat) = (⟨k₁⟩ : ArcNat) • (⟨k₂⟩ : ArcNat) := rfl
    rw [hadd, Auth.frag_op]
  have hunit3 : (none : Option (Agree (DiscreteO MrValue))) =
      (none : Option (Agree (DiscreteO MrValue))) • (none : Option (Agree (DiscreteO MrValue))) := rfl
  have heq :
      (((UORA.unit : ArcCountAuth), (Auth.frag (⟨k₁ + k₂⟩ : ArcNat) : ArcCapAuth),
          (none : Option (Agree (DiscreteO MrValue)))) : ArcGhostF.ap (IProp GF)) =
      ((UORA.unit : ArcCountAuth), (Auth.frag (⟨k₁⟩ : ArcNat) : ArcCapAuth),
          (none : Option (Agree (DiscreteO MrValue)))) •
      ((UORA.unit : ArcCountAuth), (Auth.frag (⟨k₂⟩ : ArcNat) : ArcCapAuth),
          (none : Option (Agree (DiscreteO MrValue)))) :=
    Prod.ext hunit1 (Prod.ext hcap_op hunit3)
  rw [heq]
  exact iOwn_op

theorem arcCap_valid {γ : GName} {cap k : Nat} :
    ⊢@{IProp GF} arcCapMax (GF := GF) γ cap -∗ arcCredit γ k -∗ ⌜k ≤ cap⌝ := by
  unfold arcCapMax arcCredit arcCapMaxElem arcCapFragElem
  iintro Hmax Hfrag
  icombine Hmax Hfrag as H
  ihave %hv := iOwn_cmraValid $$ H
  ipureintro
  have hv2 : ✓ ((Auth.auth .discard (⟨cap⟩ : ArcNat) : ArcCapAuth) • Auth.frag (⟨k⟩ : ArcNat)) := hv.2.1
  rcases Auth.both_dfrac_valid_discrete_frame.mp hv2 with ⟨_, ⟨c, hc⟩, _⟩
  rcases hc with ⟨d, hd⟩
  have hd_val : cap = (k + c.val) + d.val := congrArg ArcNat.val hd
  omega

theorem arcAuthZero_frag_false {γ : GName} {q : Qp} :
    ⊢@{IProp GF} arcAuthZero (GF := GF) γ -∗ arcFrag γ q -∗ False := by
  unfold arcAuthZero arcFrag arcZeroElem arcFragElem
  iintro Hz Hf
  icombine Hz Hf as H
  ihave %hv := iOwn_cmraValid $$ H
  iexfalso
  ipureintro
  have hv1 : ✓ ((Auth.auth (.own 1) (none : Option (PosNat × Qp)) : ArcCountAuth) •
      Auth.frag (some (posOne, q))) := hv.1
  rcases Auth.auth_both_valid_discrete.mp hv1 with ⟨⟨c, hc⟩, _⟩
  cases c <;> cases hc

private theorem option_posNat_qp_local_clone (n : PosNat) (q_live q : Qp) :
    (some (n, q_live), some (posOne, q)) ~l~>
      (some (⟨n.val + 1, Nat.succ_pos n.val⟩, q_live), some (posTwo, q)) := by
  intro _ mz hv hn
  have hv_pair : ✓ (n, q_live) := hv
  have hqv : q_live.val ≤ 1 := hv_pair.2
  replace hn : some (n, q_live) = some (posOne, q) •? mz := OFE.discrete hn
  cases mz with
  | none =>
    cases hn
    exact ⟨⟨trivial, hqv⟩, OFE.Dist.of_eq rfl⟩
  | some z =>
    cases z with
    | none =>
      cases hn
      exact ⟨⟨trivial, hqv⟩, OFE.Dist.of_eq rfl⟩
    | some c =>
      cases hn
      refine ⟨⟨trivial, hqv⟩, OFE.Dist.of_eq (congrArg some (Prod.ext ?_ rfl))⟩
      ext
      change (posOne.val + c.1.val) + 1 = posTwo.val + c.1.val
      have hp1 : posOne.val = 1 := rfl
      have hp2 : posTwo.val = 2 := rfl
      omega

theorem arc_clone_upd {γ : GName} {n : PosNat} {q_live q : Qp} :
    ⊢@{IProp GF} arcAuthPos (GF := GF) γ n q_live -∗ arcFrag γ q ==∗
      arcAuthPos γ ⟨n.val + 1, Nat.succ_pos n.val⟩ q_live ∗
      arcFrag γ q.half ∗ arcFrag γ q.half := by
  unfold arcAuthPos arcFrag
  iintro Ha Hf
  have hupd1 :
      ((Auth.auth (.own 1) (some (n, q_live)) : ArcCountAuth) •
        (Auth.frag (some (posOne, q)) : ArcCountAuth)) ~~>
      ((Auth.auth (.own 1) (some (⟨n.val + 1, Nat.succ_pos n.val⟩, q_live)) : ArcCountAuth) •
        (Auth.frag (some (posTwo, q)) : ArcCountAuth)) :=
    Auth.auth_update (option_posNat_qp_local_clone n q_live q)
  have hunit2 : (UORA.unit : ArcCapAuth) = (UORA.unit : ArcCapAuth) • (UORA.unit : ArcCapAuth) :=
    UORA.unit_left_id.symm
  have hunit3 : (none : Option (Agree (DiscreteO MrValue))) =
      (none : Option (Agree (DiscreteO MrValue))) • (none : Option (Agree (DiscreteO MrValue))) := rfl
  have hupd :
      (arcAuthElem (GF := GF) n q_live • arcFragElem (GF := GF) q) ~~>
      (arcAuthElem (GF := GF) ⟨n.val + 1, Nat.succ_pos n.val⟩ q_live •
        ((Auth.frag (some (posTwo, q)) : ArcCountAuth), (UORA.unit : ArcCapAuth), none)) :=
    Update.prod _ hupd1 (Update.prod _ .id .id)
  imod (iOwn_update_op (E := A.arcElem) (γ := γ) hupd) $$ [Ha Hf] with H'
  · iframe
  imodintro
  icases iOwn_op.mp $$ H' with ⟨Ha', Hf2⟩
  have hfrag_split_first :
      (Auth.frag (some (posTwo, q)) : ArcCountAuth) =
      (Auth.frag (some (posOne, q.half)) : ArcCountAuth) •
        (Auth.frag (some (posOne, q.half)) : ArcCountAuth) := by
    have hop : (some (posTwo, q) : Option (PosNat × Qp)) =
        some (posOne, q.half) • some (posOne, q.half) := by
      refine congrArg some (Prod.ext ?_ (Qp.half_add_half q).symm)
      ext; rfl
    rw [hop, Auth.frag_op]
  have hfrag_split :
      (((Auth.frag (some (posTwo, q)) : ArcCountAuth), (UORA.unit : ArcCapAuth),
          (none : Option (Agree (DiscreteO MrValue)))) : ArcGhostF.ap (IProp GF)) =
      arcFragElem (GF := GF) q.half • arcFragElem (GF := GF) q.half :=
    Prod.ext hfrag_split_first (Prod.ext hunit2 hunit3)
  rw [hfrag_split]
  icases iOwn_op.mp $$ Hf2 with ⟨Hf_a, Hf_b⟩
  iframe

theorem arc_drop_gt1_upd {γ : GName} {n : PosNat} {q_live q_h : Qp} (hgt : 1 < n.val) :
    ⊢@{IProp GF} arcAuthPos (GF := GF) γ n q_live -∗ arcFrag γ q_h ==∗
      ∃ q_rem : Qp, ⌜q_live = q_h + q_rem⌝ ∗
        arcAuthPos γ ⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩ q_rem := by
  unfold arcAuthPos arcFrag
  iintro Ha Hf
  icombine Ha Hf as Hcomb
  ihave %hv := iOwn_cmraValid $$ Hcomb
  have hv1 : ✓ ((Auth.auth (.own 1) (some (n, q_live)) : ArcCountAuth) •
      (Auth.frag (some (posOne, q_h)) : ArcCountAuth)) := hv.1
  have ⟨⟨c, hc⟩, hv_auth⟩ := Auth.auth_both_valid_discrete.mp hv1
  have hq_rem : ∃ q_rem : Qp, q_live = q_h + q_rem := by
    cases c with
    | none =>
      cases hc
      have hp1 : posOne.val = 1 := rfl
      omega
    | some p =>
      cases hc
      exact ⟨p.2, rfl⟩
  obtain ⟨q_rem, hq_eq⟩ := hq_rem
  have hloc :
      (some (n, q_live), some (posOne, q_h)) ~l~>
        (some (⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩, q_rem), (none : Option (PosNat × Qp))) := by
    intro _ mz _ hn
    replace hn : some (n, q_live) = some (posOne, q_h) •? mz := OFE.discrete hn
    have hqv : q_rem.val ≤ 1 := by
      have hqv' : q_live.val ≤ 1 := hv_auth.2
      rw [hq_eq] at hqv'
      have := q_h.2; have := q_rem.2
      grind
    have hp1 : posOne.val = 1 := rfl
    cases mz with
    | none =>
      cases hn; omega
    | some z =>
      cases z with
      | none =>
        cases hn; omega
      | some p =>
        cases hn
        refine ⟨⟨trivial, hqv⟩, OFE.Dist.of_eq (congrArg some (Prod.ext ?_ ?_))⟩
        · ext; change (posOne.val + p.1.val) - 1 = p.1.val; omega
        · exact Subtype.ext (Rat.add_left_cancel q_h.val (congrArg Subtype.val hq_eq.symm))
  have hupd1 :
      ((Auth.auth (.own 1) (some (n, q_live)) : ArcCountAuth) •
        (Auth.frag (some (posOne, q_h)) : ArcCountAuth)) ~~>
      (Auth.auth (.own 1) (some (⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩, q_rem)) : ArcCountAuth) :=
    Auth.auth_update_dealloc hloc
  have hupd2 : ((UORA.unit : ArcCapAuth) • (UORA.unit : ArcCapAuth)) ~~> (UORA.unit : ArcCapAuth) := by
    rw [UORA.unit_left_id]
  have hupd :
      (arcAuthElem (GF := GF) n q_live • arcFragElem (GF := GF) q_h) ~~>
      arcAuthElem (GF := GF) ⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩ q_rem :=
    Update.prod _ hupd1 (Update.prod _ hupd2 .id)
  imod (iOwn_update (E := A.arcElem) (γ := γ) hupd) $$ Hcomb with Ha'
  imodintro
  iexists q_rem
  isplitr; · ipureintro; exact hq_eq
  iexact Ha'

theorem arc_drop_eq1_upd {γ : GName} {n : PosNat} {q_live q_h : Qp} (heq1 : n.val = 1) :
    ⊢@{IProp GF} arcAuthPos (GF := GF) γ n q_live -∗ arcFrag γ q_h ==∗
      ⌜q_h = q_live⌝ ∗ arcAuthZero γ := by
  unfold arcAuthPos arcFrag arcAuthZero
  iintro Ha Hf
  icombine Ha Hf as Hcomb
  ihave %hv := iOwn_cmraValid $$ Hcomb
  have hv1 : ✓ ((Auth.auth (.own 1) (some (n, q_live)) : ArcCountAuth) •
      (Auth.frag (some (posOne, q_h)) : ArcCountAuth)) := hv.1
  have ⟨⟨c, hc⟩, _⟩ := Auth.auth_both_valid_discrete.mp hv1
  have hp1 : posOne.val = 1 := rfl
  have hq_eq : q_h = q_live := by
    cases c with
    | none => cases hc; rfl
    | some p => cases hc; have := p.1.pos; change (posOne.val + p.1.val) = 1 at heq1; omega
  have hloc :
      (some (n, q_live), some (posOne, q_h)) ~l~>
        ((none : Option (PosNat × Qp)), (none : Option (PosNat × Qp))) := by
    intro _ mz _ hn
    replace hn : some (n, q_live) = some (posOne, q_h) •? mz := OFE.discrete hn
    cases mz with
    | none => exact ⟨trivial, OFE.Dist.of_eq rfl⟩
    | some z =>
      cases z with
      | none => exact ⟨trivial, OFE.Dist.of_eq rfl⟩
      | some p =>
        cases hn
        have := p.1.pos
        change (posOne.val + p.1.val) = 1 at heq1
        omega
  have hupd1 :
      ((Auth.auth (.own 1) (some (n, q_live)) : ArcCountAuth) •
        (Auth.frag (some (posOne, q_h)) : ArcCountAuth)) ~~>
      (Auth.auth (.own 1) (none : Option (PosNat × Qp)) : ArcCountAuth) :=
    Auth.auth_update_dealloc hloc
  have hupd2 : ((UORA.unit : ArcCapAuth) • (UORA.unit : ArcCapAuth)) ~~> (UORA.unit : ArcCapAuth) := by
    rw [UORA.unit_left_id]
  have hupd :
      (arcAuthElem (GF := GF) n q_live • arcFragElem (GF := GF) q_h) ~~>
      arcZeroElem (GF := GF) :=
    Update.prod _ hupd1 (Update.prod _ hupd2 .id)
  imod (iOwn_update (E := A.arcElem) (γ := γ) hupd) $$ Hcomb with Hz
  imodintro
  isplitr; · ipureintro; exact hq_eq
  iexact Hz

theorem arc_ghost_alloc (cap : Nat) (hcap : 1 ≤ cap) (v : MrValue) :
    ⊢@{IProp GF} |==> ∃ γ : GName,
      arcAuthPos (GF := GF) γ posOne 1 ∗
      arcFrag γ 1 ∗
      arcCapMax γ cap ∗
      arcCredit γ 1 ∗
      arcCredit γ (cap - 1) ∗
      arcValAgree γ v := by
  let a1 : ArcCountAuth :=
    (Auth.auth (.own 1) (some (posOne, (1 : Qp))) : ArcCountAuth) •
    (Auth.frag (some (posOne, (1 : Qp))) : ArcCountAuth)
  let a2 : ArcCapAuth :=
    (Auth.auth .discard (⟨cap⟩ : ArcNat) : ArcCapAuth) • (Auth.frag (⟨cap⟩ : ArcNat) : ArcCapAuth)
  let a3 : Option (Agree (DiscreteO MrValue)) :=
    some (toAgree (DiscreteO.mk v))
  let part1 : ArcGhostF.ap (IProp GF) :=
    Op.op (arcAuthElem (GF := GF) posOne 1) (arcFragElem (GF := GF) 1)
  let part2b : ArcGhostF.ap (IProp GF) :=
    Op.op (arcCapFragElem (GF := GF) 1) (arcCapFragElem (GF := GF) (cap - 1))
  let part2 : ArcGhostF.ap (IProp GF) :=
    Op.op (arcCapMaxElem (GF := GF) cap) part2b
  let init : ArcGhostF.ap (IProp GF) :=
    Op.op (Op.op part1 part2) (arcValElem (GF := GF) v)
  have hcap_eq : cap = 1 + (cap - 1) := by omega
  have heq : init = (a1, a2, a3) := by
    have hur1 (x : ArcCountAuth) : x • UORA.unit = x := by rw [Op.comm, UORA.unit_left_id]
    have hur2 (x : ArcCapAuth) : x • UORA.unit = x := by rw [Op.comm, UORA.unit_left_id]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change a1 • (((UORA.unit : ArcCountAuth) • ((UORA.unit : ArcCountAuth) • (UORA.unit : ArcCountAuth))) •
            (UORA.unit : ArcCountAuth)) = a1
      rw [UORA.unit_left_id, UORA.unit_left_id, hur1, hur1]
    · change (((UORA.unit : ArcCapAuth) • (UORA.unit : ArcCapAuth)) •
          ((Auth.auth .discard (⟨cap⟩ : ArcNat) : ArcCapAuth) •
            ((Auth.frag (⟨1⟩ : ArcNat) : ArcCapAuth) • (Auth.frag (⟨cap - 1⟩ : ArcNat) : ArcCapAuth)))) •
          (UORA.unit : ArcCapAuth) = a2
      rw [UORA.unit_left_id, UORA.unit_left_id, hur2]
      have hsplit : (⟨cap⟩ : ArcNat) = (⟨1⟩ : ArcNat) • (⟨cap - 1⟩ : ArcNat) := by
        ext; exact hcap_eq
      rw [← Auth.frag_op, ← hsplit]
  have hv1 : ✓ a1 := Auth.auth_both_valid_2 ⟨trivial, Qp.valid_one⟩ (ORA.inc_refl _)
  have hv2 : ✓ a2 := Auth.auth_both_dfrac_valid_2 DFrac.valid_discard trivial (ORA.inc_refl _)
  have hv3 : ✓ a3 := Agree.toAgree_valid
  have hv : ✓ init := by rw [heq]; exact ⟨hv1, hv2, hv3⟩
  imod iOwn_alloc (E := A.arcElem) init hv with ⟨%γ, Hown⟩
  icases iOwn_op.mp $$ Hown with ⟨H12, Hval⟩
  icases iOwn_op.mp $$ H12 with ⟨H1, H2⟩
  icases iOwn_op.mp $$ H1 with ⟨Hauth, Hfrag⟩
  icases iOwn_op.mp $$ H2 with ⟨Hmax, Hcred⟩
  icases iOwn_op.mp $$ Hcred with ⟨Hcred1, HcredRest⟩
  imodintro
  iexists γ
  unfold arcAuthPos arcFrag arcCapMax arcCredit arcValAgree
  iframe Hauth Hfrag Hmax Hcred1 HcredRest Hval

end ArcTokens

section ArcLayoutAndInvariant

/-- Generic layout descriptor for `struct ArcInner<T> { count: AtomicUsize, data: T }`,
    supporting either field ordering chosen by `rustc` (`#[repr(Rust)]`). -/
structure ArcInnerLayout (T : Type) [Target T] where
  sizedFields : List (Offset × Ty)
  headLay     : TupleHeadLayout
  countIdx    : Nat
  dataIdx     : Nat
  countOff    : Offset
  dataOff     : Offset
  dataTy      : Ty
  hLen        : sizedFields.length = 2
  hIdxNe      : countIdx ≠ dataIdx
  hCountIdx   : sizedFields[countIdx]? = some (countOff, Ty.Int (IntType.usizeTy T))
  hDataIdx    : sizedFields[dataIdx]? = some (dataOff, dataTy)

namespace ArcInnerLayout

variable {T : Type} [Target T]

def innerTy (L : ArcInnerLayout T) : Ty := Ty.Tuple L.sizedFields L.headLay none

def innerSize (L : ArcInnerLayout T) : Size := L.headLay.headSizeAndAlign.1

def innerAlign (L : ArcInnerLayout T) : Align := L.headLay.headSizeAndAlign.2

def innerPlace (_L : ArcInnerLayout T) (ptr : ThinPointer (BasicProvenance Unit)) : MrPlace :=
  { ptr := ptr.widen none, aligned := true }

def countPtr (L : ArcInnerLayout T) (ptr : ThinPointer (BasicProvenance Unit)) :
    ThinPointer (BasicProvenance Unit) :=
  { addr := ptr.addr + L.countOff.bytes, provenance := ptr.provenance }

def countPlace (L : ArcInnerLayout T) (ptr : ThinPointer (BasicProvenance Unit)) : MrPlace :=
  placeOffset (L.innerPlace ptr) L.countOff

def dataPlace (L : ArcInnerLayout T) (ptr : ThinPointer (BasicProvenance Unit)) : MrPlace :=
  placeOffset (L.innerPlace ptr) L.dataOff

theorem countPlace_eq (L : ArcInnerLayout T) (ptr : ThinPointer (BasicProvenance Unit)) :
    L.countPlace ptr = { ptr := (L.countPtr ptr).widen none, aligned := true } := by
  rfl

theorem fields_cases (L : ArcInnerLayout T) :
    (L.countIdx = 0 ∧ L.dataIdx = 1 ∧
      L.sizedFields = [(L.countOff, Ty.Int (IntType.usizeTy T)), (L.dataOff, L.dataTy)]) ∨
    (L.countIdx = 1 ∧ L.dataIdx = 0 ∧
      L.sizedFields = [(L.dataOff, L.dataTy), (L.countOff, Ty.Int (IntType.usizeTy T))]) := by
  have hlen := L.hLen
  have hci : L.countIdx < 2 := by
    have := (List.getElem?_eq_some_iff.mp L.hCountIdx).1; omega
  have hdi : L.dataIdx < 2 := by
    have := (List.getElem?_eq_some_iff.mp L.hDataIdx).1; omega
  rcases hsf : L.sizedFields with _ | ⟨f0, _ | ⟨f1, _ | _⟩⟩
  · simp [hsf] at hlen
  · simp [hsf] at hlen
  · by_cases hc : L.countIdx = 0
    · have hd : L.dataIdx = 1 := by have := L.hIdxNe; omega
      left
      have hf0 : f0 = (L.countOff, Ty.Int (IntType.usizeTy T)) := by
        have h := L.hCountIdx; simp [hsf, hc] at h; exact h
      have hf1 : f1 = (L.dataOff, L.dataTy) := by
        have h := L.hDataIdx; simp [hsf, hd] at h; exact h
      subst hf0; subst hf1
      exact ⟨hc, hd, rfl⟩
    · have hc1 : L.countIdx = 1 := by omega
      have hd0 : L.dataIdx = 0 := by have := L.hIdxNe; omega
      right
      have hf0 : f0 = (L.dataOff, L.dataTy) := by
        have h := L.hDataIdx; simp [hsf, hd0] at h; exact h
      have hf1 : f1 = (L.countOff, Ty.Int (IntType.usizeTy T)) := by
        have h := L.hCountIdx; simp [hsf, hc1] at h; exact h
      subst hf0; subst hf1
      exact ⟨hc1, hd0, rfl⟩
  · simp [hsf] at hlen

end ArcInnerLayout

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
variable [InvGS_gen hlc GF] [BasicMemGS T GF] [A : ArcLibGS GF]

/-- Timeless core of the live branch (`n > 0`) of `arcInvBody`. -/
def arcInvLiveCore (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T)
    (id : AllocId) (γ : GName)
    (n : PosNat) (q_live : Qp) (q_vault? : Option Qp) (v : MrValue) : IProp GF :=
  let innerPlace := L.innerPlace ptr
  let countPlace := L.countPlace ptr
  let dataPlace  := L.dataPlace ptr
  let usizeTy    := Ty.Int (IntType.usizeTy T)
  iprop(
    ⌜(IntType.usizeTy T).canRepresent (Int.ofNat n.val) = true ∧
      match q_vault? with
      | none => q_live = 1
      | some qv => q_live + qv = 1⌝ ∗
    arcAuthPos γ n q_live ∗
    arcCredit γ n.val ∗
    arcValAgree γ v ∗
    live_place_pts T env countPlace (.own 1) (.Int (Int.ofNat n.val)) usizeTy ∗
    stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
    place_meta T innerPlace L.innerTy id Size.ZERO ∗
    ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
      ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
        live_slice_pts (T := T) id g.1 (.own 1) pad_bs) ∗
    (match q_vault? with
     | none => emp
     | some qv => live_place_pts T env dataPlace (.own qv) v L.dataTy))

instance instTimelessArcInvLiveCore (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T)
    (id : AllocId) (γ : GName)
    (n : PosNat) (q_live : Qp) (q_vault? : Option Qp) (v : MrValue) :
    Timeless (PROP := IProp GF) (arcInvLiveCore env ptr L id γ n q_live q_vault? v) := by
  unfold arcInvLiveCore
  cases q_vault? <;> infer_instance

/-- Body of the `MyArc<T>` shared invariant at heap address `ptr` (`id`, `innerSize`, `innerAlign`).
    When `n > 0`, holds `arcInvLiveCore` and `P v`.
    When `n = 0` (after last drop), transitions permanently to `arcAuthZero γ`. -/
def arcInvBody (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T)
    (id : AllocId) (γ : GName) (P : MrValue → IProp GF) : IProp GF :=
  iprop(
    (∃ (n : PosNat) (q_live : Qp) (q_vault? : Option Qp) (v : MrValue),
      arcInvLiveCore env ptr L id γ n q_live q_vault? v ∗ P v)
    ∨
    arcAuthZero γ
  )

/-- Persistent Iris invariant for a `MyArc<T>` allocation. -/
def arcInv (N : Namespace) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T)
    (id : AllocId) (cap : Nat) (γ : GName) (P : MrValue → IProp GF) : IProp GF :=
  iprop(⌜ptr.provenance = some (id, ()) ∧
      L.innerTy.Wf T env.prog ∧
      (∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
        fal.isAligned (ptr.addr + f.1.bytes) = true) ∧
      (IntType.usizeTy T).canRepresent (Int.ofNat cap) = true⌝ ∗
    arcCapMax γ cap ∗
    inv N (arcInvBody env ptr L id γ P))

instance instPersistentArcInv (N : Namespace) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T)
    (id : AllocId) (cap : Nat) (γ : GName) (P : MrValue → IProp GF) :
    Persistent (PROP := IProp GF) (arcInv N env ptr L id cap γ P) := by
  unfold arcInv; infer_instance

/-- Owned `MyArc<T>` handle carrying share `q` of `data : T` (`live_place_pts ... (.own q) v L.dataTy`)
    for lock-free concurrent `&T` reads, plus `arcFrag γ q` proving `n ≥ 1` and `arcValAgree γ v`. -/
def arcHandle (N : Namespace) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T)
    (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue)
    (P : MrValue → IProp GF) : IProp GF :=
  iprop(arcInv N env ptr L id cap γ P ∗
    arcFrag γ q ∗
    arcValAgree γ v ∗
    live_place_pts T env (L.dataPlace ptr) (.own q) v L.dataTy)

end ArcLayoutAndInvariant

end MyArcGhost

/-! ## Section 3: Reusable `MyArc<T>` Operational Lift Lemmas

Operationally sound semantic rules for:
- `arc_new_alloc` / `arc_new_alloc_fields` (initializing the atomic refcount invariant over a heap `stackSlotTok`),
- `arc_deref_read` / `arc_deref_load_wp` (zero-invariant-opening concurrent `&T` access via fractional `live_place_pts`),
- `arc_clone_step` (`AtomicFetchAndOp .Add` bumping `n → n + 1` and splitting fractional data ownership),
- `arc_drop_step` (`AtomicFetchAndOp .Sub` decrementing `n → n - 1`, depositing fractional share when `prev > 1`, or recovering full `stackSlotTok` + `live_place_pts_uninit` on `prev = 1` for `Deallocate`). -/

section MyArcOperations

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
variable [InvGS_gen hlc GF] [BasicMemGS T GF] [A : ArcLibGS GF]

private theorem usize_canRepresent_mono_nat {m cap : Nat}
    (hcap : (IntType.usizeTy T).canRepresent (Int.ofNat cap) = true) (hm : m ≤ cap) :
    (IntType.usizeTy T).canRepresent (Int.ofNat m) = true := by
  rw [canRepresent_iff_bounds] at hcap ⊢
  obtain ⟨hpos, _, hlt⟩ := hcap
  have hle_int : Int.ofNat m ≤ Int.ofNat cap := Int.ofNat_le.mpr hm
  refine ⟨hpos, ?_, by omega⟩
  simp [IntType.usizeTy, intTypeBounds]

omit A in
theorem stackSlotTok_place_meta_agree
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T)
    (id id2 : AllocId) (off : Offset) (sz : Size) (al : Align)
    (hprov : ptr.provenance = some (id, ())) :
    ⊢@{IProp GF}
      stackSlotTok T id .Heap ptr.addr sz al -∗
      place_meta T (L.innerPlace ptr) L.innerTy id2 off -∗
      ⌜id2 = id ∧ off = Size.ZERO⌝ := by
  iintro Hslot Hmeta
  icases stackSlotTok_extract_info id .Heap ptr.addr sz al $$ Hslot with ⟨_, #Hinfo1⟩
  unfold place_meta
  icases Hmeta with ⟨%kind2, %ba2, %asz2, %aal2, %fsz2, %fal2, %hp, #Hinfo2⟩
  have hprov2 : ptr.provenance = some (id2, ()) := hp.2.1
  have hid : id2 = id := by
    rw [hprov] at hprov2
    cases hprov2
    rfl
  subst hid
  ihave %heq := alloc_info_agree $$ Hinfo1 Hinfo2
  obtain ⟨_, hba, _, _⟩ := heq
  have hoff_bytes : off.bytes = 0 := by
    have hsub : off.bytes = ptr.addr - ba2 := hp.2.2.1
    rw [← hba] at hsub
    omega
  have hoff : off = Size.ZERO := by
    cases off with | mk r =>
    simp [Size.bytes, Size.ZERO] at hoff_bytes ⊢
    exact hoff_bytes
  ipureintro
  exact ⟨rfl, hoff⟩

private theorem arcInvLiveCore_unpack
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (L : ArcInnerLayout T) (id : AllocId) (γ : GName)
    (n : PosNat) (q_live : Qp) (q_vault? : Option Qp) (v : MrValue) :
    arcInvLiveCore env ptr L id γ n q_live q_vault? v ⊢@{IProp GF}
      ⌜(IntType.usizeTy T).canRepresent (Int.ofNat n.val) = true ∧
        match q_vault? with
        | none => q_live = 1
        | some qv => q_live + qv = 1⌝ ∗
      arcAuthPos γ n q_live ∗
      arcCredit γ n.val ∗
      arcValAgree γ v ∗
      live_place_pts T env (L.countPlace ptr) (.own 1) (.Int (Int.ofNat n.val)) (.Int (IntType.usizeTy T)) ∗
      stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
      place_meta T (L.innerPlace ptr) L.innerTy id Size.ZERO ∗
      ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
        ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id g.1 (.own 1) pad_bs) ∗
      (match q_vault? with
       | none => emp
       | some qv => live_place_pts T env (L.dataPlace ptr) (.own qv) v L.dataTy) := by
  unfold arcInvLiveCore
  iintro H; iexact H

private theorem arc_inv_open_live {E : CoPset}
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (L : ArcInnerLayout T) (id : AllocId) (γ : GName) (P : MrValue → IProp GF)
    (q_h : Qp) :
    ⊢@{IProp GF} ▷ arcInvBody env ptr L id γ P -∗ arcFrag γ q_h ={E}=∗
      ∃ (n : PosNat) (q_live : Qp) (q_vault? : Option Qp) (v : MrValue),
        arcInvLiveCore env ptr L id γ n q_live q_vault? v ∗
        ▷ P v ∗
        arcFrag γ q_h := by
  unfold arcInvBody
  iintro Hbody Hfrag
  ihave Hor := BI.later_or.mp $$ Hbody
  icases Hor with (Hlive | Hzero)
  · imod (later_exists_fupd (E := E)) $$ Hlive with ⟨%n, Hlive1⟩
    imod (later_exists_fupd (E := E)) $$ Hlive1 with ⟨%q_live, Hlive2⟩
    imod (later_exists_fupd (E := E)) $$ Hlive2 with ⟨%q_vault?, Hlive3⟩
    imod (later_exists_fupd (E := E)) $$ Hlive3 with ⟨%v, Hlive4⟩
    icases BI.later_sep.mp $$ Hlive4 with ⟨Hcore_later, HP⟩
    imod Hcore_later with Hcore
    imodintro
    iexists n, q_live, q_vault?, v
    iframe Hcore HP Hfrag
  · imod Hzero with Hzero
    iexfalso
    iapply arcAuthZero_frag_false $$ Hzero Hfrag

private theorem arc_inv_close_live
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (L : ArcInnerLayout T) (id : AllocId) (γ : GName) (P : MrValue → IProp GF)
    (n : PosNat) (q_live : Qp) (q_vault? : Option Qp) (v : MrValue) :
    ⊢@{IProp GF}
      arcInvLiveCore env ptr L id γ n q_live q_vault? v -∗
      ▷ P v -∗
      ▷ arcInvBody env ptr L id γ P := by
  iintro Hcore HP
  have h1 : iprop(arcInvLiveCore env ptr L id γ n q_live q_vault? v ∗ P v) ⊢
      arcInvBody env ptr L id γ P := by
    unfold arcInvBody
    iintro H
    ileft
    iexists n, q_live, q_vault?, v
    iexact H
  iapply (BI.later_mono h1)
  iapply BI.later_sep.mpr
  isplitl [Hcore]
  · iapply BI.later_intro; iexact Hcore
  · iexact HP

/-- Allocate `arcInv` and initial `arcHandle` (share `1`) directly from pre-split `ArcInner`
    components (`stackSlotTok`, `place_meta`, `countPlace := 1`, `dataPlace := v`, padding, `P v`). -/
theorem arc_new_alloc_fields (N : Namespace) (E : CoPset)
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (L : ArcInnerLayout T) (id : AllocId) (cap : Nat)
    (v : MrValue) (P : MrValue → IProp GF)
    (hcap : 1 ≤ cap)
    (hcapRep : (IntType.usizeTy T).canRepresent (Int.ofNat cap) = true)
    (hprov : ptr.provenance = some (id, ()))
    (hwf : L.innerTy.Wf T env.prog)
    (haligned : ∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (ptr.addr + f.1.bytes) = true) :
    ⊢@{IProp GF}
      stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign -∗
      place_meta T (L.innerPlace ptr) L.innerTy id Size.ZERO -∗
      live_place_pts T env (L.countPlace ptr) (.own 1) (.Int 1) (.Int (IntType.usizeTy T)) -∗
      live_place_pts T env (L.dataPlace ptr) (.own 1) v L.dataTy -∗
      ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
        ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id g.1 (.own 1) pad_bs) -∗
      P v ={E}=∗
      ∃ γ : GName, arcHandle N env ptr L id cap γ 1 v P ∗ arcCredit γ (cap - 1) := by
  iintro Hslot Hmeta Hcnt Hdata Hpad HP
  have h1Rep : (IntType.usizeTy T).canRepresent (Int.ofNat 1) = true :=
    usize_canRepresent_mono_nat hcapRep hcap
  imod (arc_ghost_alloc (GF := GF) cap hcap v) with
    ⟨%γ, Hauth, Hfrag, #Hmax, Hcred1, HcredRest, #Hval⟩
  have hcore :
      iprop(arcAuthPos (GF := GF) γ posOne 1 ∗ arcCredit γ 1 ∗ arcValAgree γ v ∗
        live_place_pts T env (L.countPlace ptr) (.own 1) (.Int 1) (.Int (IntType.usizeTy T)) ∗
        stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
        place_meta T (L.innerPlace ptr) L.innerTy id Size.ZERO ∗
        ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
          ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id g.1 (.own 1) pad_bs) ∗
        P v) ⊢
      ▷ arcInvBody env ptr L id γ P := by
    iintro ⟨Ha, Hc1, Hv, Hcnt', Hsl, Hmt, Hpd, Hp⟩
    iapply BI.later_intro
    unfold arcInvBody
    ileft
    iexists posOne, 1, none, v
    isplitr [Hp]
    · unfold arcInvLiveCore
      isplitr
      · ipureintro; exact ⟨h1Rep, rfl⟩
      · iframe Ha Hc1 Hv Hcnt' Hsl Hmt Hpd
    · iexact Hp
  imod (inv_alloc N E (arcInvBody env ptr L id γ P)) $$ [Hauth Hcred1 Hcnt Hslot Hmeta Hpad HP] with #Hinv
  · iapply hcore
    iframe Hauth Hcred1 Hval Hcnt Hslot Hmeta Hpad HP
  imodintro
  iexists γ
  unfold arcHandle arcInv
  isplitr [HcredRest]
  · isplitr [Hfrag Hdata]
    · isplitr; · ipureintro; exact ⟨hprov, hwf, haligned, hcapRep⟩
      iframe Hmax Hinv
    · iframe Hfrag Hval Hdata
  · iexact HcredRest

/-- Allocate `arcInv` and initial `arcHandle` (share `1`) from whole-tuple `live_place_pts`
    over a freshly `Allocate`d heap slot (`stackSlotTok T id .Heap`). -/
theorem arc_new_alloc (N : Namespace) (E : CoPset)
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (L : ArcInnerLayout T) (id : AllocId) (cap : Nat)
    (vals : List MrValue) (v : MrValue) (P : MrValue → IProp GF)
    (hcap : 1 ≤ cap)
    (hcapRep : (IntType.usizeTy T).canRepresent (Int.ofNat cap) = true)
    (hprov : ptr.provenance = some (id, ()))
    (hwf : L.innerTy.Wf T env.prog)
    (haligned : ∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (ptr.addr + f.1.bytes) = true)
    (hcntVal : vals[L.countIdx]? = some (.Int 1))
    (hdataVal : vals[L.dataIdx]? = some v) :
    ⊢@{IProp GF}
      stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign -∗
      live_place_pts T env (L.innerPlace ptr) (.own 1) (.Tuple vals) L.innerTy -∗
      P v ={E}=∗
      ∃ γ : GName, arcHandle N env ptr L id cap γ 1 v P ∗ arcCredit γ (cap - 1) := by
  iintro Hslot Htup HP
  have haligned' : ∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned ((L.innerPlace ptr).ptr.thin_pointer.addr + f.1.bytes) = true := haligned
  have hsplit :
      live_place_pts T env (L.innerPlace ptr) (.own 1) (.Tuple vals) L.innerTy ⊣⊢@{IProp GF} _ :=
    live_place_pts_tuple_split env (L.innerPlace ptr) (.own 1) vals L.sizedFields L.headLay
      hwf haligned'
  icases hsplit.mp $$ Htup with ⟨%id2, %off, #Hmeta, %hlen, Hfields, Hpad⟩
  ihave #Hmeta' := (show place_meta T (L.innerPlace ptr) (Ty.Tuple L.sizedFields L.headLay none) id2 off ⊢@{IProp GF}
      place_meta T (L.innerPlace ptr) L.innerTy id2 off from .rfl) $$ Hmeta
  ihave %hid_off := stackSlotTok_place_meta_agree ptr L id id2 off L.innerSize L.innerAlign hprov
    $$ Hslot Hmeta'
  rcases hid_off with ⟨hid_eq, hoff_eq⟩
  subst id2; subst hoff_eq
  have hpad' :
      ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
        ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨Size.ZERO.bytesNat + g.1.bytesNat⟩ (.own 1) pad_bs) ⊢@{IProp GF}
      ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
        ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id g.1 (.own 1) pad_bs) := by
    simp only [Size.ZERO, Size.bytesNat, Nat.zero_add]
    exact .rfl
  have hfields_pair :
      ([∗list] f; v ∈ L.sizedFields; vals,
        live_place_pts T env (placeOffset (L.innerPlace ptr) f.1) (.own 1) v f.2) ⊢@{IProp GF}
      live_place_pts T env (L.countPlace ptr) (.own 1) (.Int 1) (.Int (IntType.usizeTy T)) ∗
      live_place_pts T env (L.dataPlace ptr) (.own 1) v L.dataTy := by
    have hlen2 : vals.length = 2 := by rw [hlen, L.hLen]
    rcases vals with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · simp at hlen2
    · simp at hlen2
    · rcases L.fields_cases with ⟨hc0, hd1, hsf⟩ | ⟨hc1, hd0, hsf⟩
      · have hv0 : v0 = .Int 1 := by simp [hc0] at hcntVal; exact hcntVal
        have hv1 : v1 = v := by simp [hd1] at hdataVal; exact hdataVal
        subst hv0; subst hv1
        rw [hsf]
        iintro Hfs
        icases BigSepL2.bigSepL2_cons.mp $$ Hfs with ⟨Hc, Hfs1⟩
        icases BigSepL2.bigSepL2_cons.mp $$ Hfs1 with ⟨Hd, _⟩
        dsimp only [ArcInnerLayout.countPlace, ArcInnerLayout.dataPlace]
        iframe Hc Hd
      · have hv0 : v0 = v := by simp [hd0] at hdataVal; exact hdataVal
        have hv1 : v1 = .Int 1 := by simp [hc1] at hcntVal; exact hcntVal
        subst hv0; subst hv1
        rw [hsf]
        iintro Hfs
        icases BigSepL2.bigSepL2_cons.mp $$ Hfs with ⟨Hd, Hfs1⟩
        icases BigSepL2.bigSepL2_cons.mp $$ Hfs1 with ⟨Hc, _⟩
        dsimp only [ArcInnerLayout.countPlace, ArcInnerLayout.dataPlace]
        iframe Hc Hd
    · simp at hlen2
  ihave ⟨Hcnt, Hdata⟩ := hfields_pair $$ Hfields
  ihave Hpad'' := hpad' $$ Hpad
  iapply (arc_new_alloc_fields N E env ptr L id cap v P hcap hcapRep hprov hwf haligned)
    $$ Hslot Hmeta' Hcnt Hdata Hpad'' HP

/-- Lock-free `MyArc<T>::deref` accessor: directly yields fractional `live_place_pts` for
    `data : T` without opening `arcInv`, together with a wand restoring `arcHandle`. -/
theorem arc_deref_read (N : Namespace) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T)
    (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue)
    (P : MrValue → IProp GF) :
    arcHandle N env ptr L id cap γ q v P ⊢@{IProp GF}
      live_place_pts T env (L.dataPlace ptr) (.own q) v L.dataTy ∗
      (live_place_pts T env (L.dataPlace ptr) (.own q) v L.dataTy -∗
        arcHandle N env ptr L id cap γ q v P) := by
  unfold arcHandle
  iintro ⟨#Hinv, Hfrag, #Hval, Hdata⟩
  isplitl [Hdata]; · iexact Hdata
  iintro Hdata'
  iframe Hinv Hfrag Hval Hdata'

/-- Operational WP rule for loading a `hasNoSafePtrs` `MyArc<T>` payload via `deref`
    with zero invariant opening, preserving `arcHandle`. -/
theorem arc_deref_load_wp [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (N : Namespace) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (L : ArcInnerLayout T)
    (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue)
    (P : MrValue → IProp GF)
    (hwf : L.dataTy.Wf T env.prog) (hno : L.dataTy.hasNoSafePtrs = true) :
    arcHandle N env ptr L id cap γ q v P ⊢
      WPi (embedLangStep tid (env.placeLoadLang (L.dataPlace ptr) L.dataTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = v⌝ ∗ arcHandle N env ptr L id cap γ q v P }} := by
  iintro Hhandle
  icases arc_deref_read N env ptr L id cap γ q v P $$ Hhandle with ⟨Hdata, Hrestore⟩
  ihave Hwp := iwp_placeLoad_noSafePtrs_live SpawnOblig TermPost tid env
    (L.dataPlace ptr) (.own q) v L.dataTy hwf hno $$ Hdata
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, Hdata'⟩
  isplitr; · ipureintro; exact hres
  iapply Hrestore $$ Hdata'

/-- Mask-opening atomic accessor for `MyArc<T>::clone` (`AtomicFetchAndOp .Add` with `+1`),
    usable with `iwp_evalIntrinsic_atomicFetchAdd_live`, `lcfg_atomic_fetch_add`, and `AtomicSpecialWP`. -/
theorem arc_clone_acc {Ms : CoPset}
    (N : Namespace) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit))
    (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue)
    (P : MrValue → IProp GF)
    (HNE : ↑N ⊆ Ms) :
    arcHandle N env ptr L id cap γ q v P ∗ arcCredit γ 1 ⊢@{IProp GF}
      |={Ms, Ms \ ↑N}=> ∃ oldCount : Nat,
        ⌜1 ≤ oldCount ∧ oldCount + 1 ≤ cap ∧
          (IntType.usizeTy T).canRepresent (Int.ofNat oldCount) = true ∧
          (IntType.usizeTy T).canRepresent (Int.ofNat (oldCount + 1)) = true⌝ ∗
        live_place_pts T env (L.countPlace ptr) (.own 1) (.Int (Int.ofNat oldCount))
          (.Int (IntType.usizeTy T)) ∗
        (live_place_pts T env (L.countPlace ptr) (.own 1) (.Int (Int.ofNat (oldCount + 1)))
            (.Int (IntType.usizeTy T)) ={Ms \ ↑N, Ms}=∗
          arcHandle N env ptr L id cap γ q.half v P ∗
          arcHandle N env ptr L id cap γ q.half v P) := by
  unfold arcHandle arcInv
  iintro ⟨⟨#Hinv_full, Hfrag, #Hval, Hdata⟩, Hcred1⟩
  icases Hinv_full with ⟨%hmeta_inv, #HmaxCap, #Hinv⟩
  have ⟨_, _, _, hcapRep⟩ := hmeta_inv
  imod inv_acc HNE $$ Hinv with ⟨Hbody, Hclose⟩
  imod (arc_inv_open_live env ptr L id γ P q) $$ Hbody Hfrag with
    ⟨%n, %q_live, %q_vault?, %v_inv, Hcore, HP, Hfrag'⟩
  icases (arcInvLiveCore_unpack env ptr L id γ n q_live q_vault? v_inv) $$ Hcore with
    ⟨⟨%hnRep, %hq_match⟩, Hauth, HcredN, #HvalInv, Hcnt, Hslot, Hmeta, Hpad, Hvault⟩
  ihave %hv_eq := arcValAgree_agree $$ HvalInv Hval
  subst hv_eq
  icombine HcredN Hcred1 as Hcred_sum
  icases (arcCredit_op (GF := GF) γ n.val 1).mpr $$ Hcred_sum with Hcred_succ
  ihave %hle_cap := arcCap_valid $$ HmaxCap Hcred_succ
  have hsuccRep : (IntType.usizeTy T).canRepresent (Int.ofNat (n.val + 1)) = true :=
    usize_canRepresent_mono_nat hcapRep hle_cap
  imod (arc_clone_upd (GF := GF) (n := n) (q_live := q_live) (q := q)) $$ Hauth Hfrag' with
    ⟨Hauth', HfragA, HfragB⟩
  imodintro
  iexists n.val
  isplitr; · ipureintro; exact ⟨n.pos, hle_cap, hnRep, hsuccRep⟩
  isplitl [Hcnt]; · iexact Hcnt
  iintro Hcnt'
  imod Hclose $$ [Hauth' Hcred_succ Hcnt' Hslot Hmeta Hpad Hvault HP] with Hdone
  · iapply (arc_inv_close_live env ptr L id γ P ⟨n.val + 1, Nat.succ_pos n.val⟩ q_live q_vault? v_inv)
      $$ [Hauth' Hcred_succ Hcnt' Hslot Hmeta Hpad Hvault] HP
    unfold arcInvLiveCore
    isplitr; · ipureintro; exact ⟨hsuccRep, hq_match⟩
    iframe Hauth' Hcred_succ HvalInv Hcnt' Hslot Hmeta Hpad Hvault
  imodintro
  have hq_split : q = q.half + q.half := (Qp.half_add_half q).symm
  have hsplit_data := live_place_pts_split (GF := GF) env (L.dataPlace ptr) q.half q.half v_inv L.dataTy
  rw [← hq_split] at hsplit_data
  icases hsplit_data $$ Hdata with ⟨HdataA, HdataB⟩
  isplitl [HfragA HdataA]
  · isplitr [HfragA HdataA]
    · isplitr; · ipureintro; exact hmeta_inv
      iframe HmaxCap Hinv
    · iframe HfragA Hval HdataA
  · isplitr [HfragB HdataB]
    · isplitr; · ipureintro; exact hmeta_inv
      iframe HmaxCap Hinv
    · iframe HfragB Hval HdataB

/-- Operational WP rule for `MyArc<T>::clone` (`AtomicFetchAndOp .Add` with `+1` on `count`):
    atomically opens `arcInv`, increments refcount `n → n + 1` within `cap`, splits fractional
    data share `q → q.half + q.half`, and returns two independent `arcHandle`s. -/
theorem arc_clone_step [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T))
    (N : Namespace) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue)
    (P : MrValue → IProp GF)
    (size : Size) (tyAlign atomicAlign : Align)
    (HNE : ↑N ⊆ Ms)
    (hlay : (Ty.Int (IntType.usizeTy T)).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned (L.countPtr ptr).addr = true) :
    arcHandle N env ptr L id cap γ q v P ∗ arcCredit γ 1 ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env (.AtomicFetchAndOp .Add)
          [(.Ptr ((L.countPtr ptr).widen none), ptrTy), (.Int 1, .Int (IntType.usizeTy T))]
          (.Int (IntType.usizeTy T))).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ∃ oldCount : Nat,
          ⌜res = (.Int (Int.ofNat oldCount), self) ∧ 1 ≤ oldCount ∧ oldCount + 1 ≤ cap ∧
            (IntType.usizeTy T).canRepresent (Int.ofNat oldCount) = true⌝ ∗
          arcHandle N env ptr L id cap γ q.half v P ∗
          arcHandle N env ptr L id cap γ q.half v P }} := by
  iintro H
  iapply (iwp_evalIntrinsic_atomicFetchAdd_live SpawnOblig TermPost tid self env
    (L.countPtr ptr) ptrTy (IntType.usizeTy T) 1 size tyAlign atomicAlign hlay hab hmax hal)
  iexists (Ms \ ↑N)
  imod (arc_clone_acc N env ptr L id cap γ q v P HNE) $$ H with
    ⟨%oldCount, %hbounds, Hcnt, Hclose⟩
  obtain ⟨hle1, hle_cap, hnRep, hsuccRep⟩ := hbounds
  have heq_int : Int.ofNat oldCount + 1 = Int.ofNat (oldCount + 1) := by
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
  imodintro
  iexists (Int.ofNat oldCount)
  isplitr; · ipureintro; rw [heq_int]; exact hsuccRep
  rw [← L.countPlace_eq ptr]
  isplitl [Hcnt]; · iexact Hcnt
  iintro Hcnt'
  ihave Hcnt'' := (show live_place_pts T env (L.countPlace ptr) (.own 1)
      (.Int (Int.ofNat oldCount + 1)) (.Int (IntType.usizeTy T)) ⊢@{IProp GF}
      live_place_pts T env (L.countPlace ptr) (.own 1)
      (.Int (Int.ofNat (oldCount + 1))) (.Int (IntType.usizeTy T)) from by rw [heq_int]) $$ Hcnt'
  imod Hclose $$ Hcnt'' with ⟨Ha, Hb⟩
  imodintro
  iexists oldCount
  isplitr; · ipureintro; exact ⟨rfl, hle1, hle_cap, hnRep⟩
  iframe Ha Hb

/-- Mask-opening atomic accessor for `MyArc<T>::drop` (`AtomicFetchAndOp .Sub` with `-1`):
    - If `prev > 1`, atomically decrements refcount, vaults fractional data share `q`, and returns `arcCredit γ 1`.
    - If `prev = 1` (last reference), transitions `arcInv` to `arcAuthZero`, recombines `q` with
      all vaulted shares, and returns `stackSlotTok`, the initialized whole `L.innerTy` tuple
      (with `count = 0` and `data = v`), and `▷ P v`, ready for `Drop` glue or `to_uninit` + `Deallocate`. -/
theorem arc_drop_acc {Ms : CoPset}
    (N : Namespace) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit))
    (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue)
    (P : MrValue → IProp GF)
    (HNE : ↑N ⊆ Ms) :
    arcHandle N env ptr L id cap γ q v P ⊢@{IProp GF}
      |={Ms, Ms \ ↑N}=> ∃ prev : Nat,
        ⌜1 ≤ prev ∧ prev ≤ cap ∧
          (IntType.usizeTy T).canRepresent (Int.ofNat prev) = true ∧
          (IntType.usizeTy T).canRepresent (Int.ofNat (prev - 1)) = true⌝ ∗
        live_place_pts T env (L.countPlace ptr) (.own 1) (.Int (Int.ofNat prev))
          (.Int (IntType.usizeTy T)) ∗
        (live_place_pts T env (L.countPlace ptr) (.own 1) (.Int (Int.ofNat (prev - 1)))
            (.Int (IntType.usizeTy T)) ={Ms \ ↑N, Ms}=∗
          if prev = 1 then
            stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
            live_place_pts T env (L.innerPlace ptr) (.own 1)
              (.Tuple (if L.countIdx = 0 then [.Int 0, v] else [v, .Int 0])) L.innerTy ∗
            ▷ P v
          else
            arcCredit γ 1) := by
  unfold arcHandle arcInv
  iintro ⟨#Hinv_full, Hfrag, #Hval, Hdata⟩
  icases Hinv_full with ⟨%hmeta_inv, #HmaxCap, #Hinv⟩
  obtain ⟨_, hwf, haligned, _⟩ := hmeta_inv
  imod inv_acc HNE $$ Hinv with ⟨Hbody, Hclose⟩
  imod (arc_inv_open_live env ptr L id γ P q) $$ Hbody Hfrag with
    ⟨%n, %q_live, %q_vault?, %v_inv, Hcore, HP, Hfrag'⟩
  icases (arcInvLiveCore_unpack env ptr L id γ n q_live q_vault? v_inv) $$ Hcore with
    ⟨⟨%hnRep, %hq_match⟩, Hauth, HcredN, #HvalInv, Hcnt, Hslot, Hmeta, Hpad, Hvault⟩
  ihave %hv_eq := arcValAgree_agree $$ HvalInv Hval
  subst hv_eq
  ihave %hle_cap := arcCap_valid $$ HmaxCap HcredN
  have hpredRep : (IntType.usizeTy T).canRepresent (Int.ofNat (n.val - 1)) = true :=
    usize_canRepresent_mono_nat hnRep (Nat.sub_le n.val 1)
  imodintro
  iexists n.val
  isplitr; · ipureintro; exact ⟨n.pos, hle_cap, hnRep, hpredRep⟩
  isplitl [Hcnt]; · iexact Hcnt
  iintro Hcnt'
  by_cases hgt : 1 < n.val
  · have hneq1 : n.val ≠ 1 := by omega
    imod (arc_drop_gt1_upd (GF := GF) (n := n) (q_live := q_live) (q_h := q) hgt) $$
      Hauth Hfrag' with ⟨%q_rem, %hq_split, Hauth'⟩
    have hn_decomp : n.val = (n.val - 1) + 1 := by omega
    have hcred_split := (arcCredit_op (GF := GF) γ (n.val - 1) 1).mp
    rw [← hn_decomp] at hcred_split
    icases hcred_split $$ HcredN with ⟨Hcred_pred, Hcred1⟩
    cases q_vault? with
    | none =>
      have hq_rem_match : q_rem + q = 1 := by
        have hql1 : q_live = 1 := hq_match
        rw [hq_split] at hql1
        exact Subtype.ext (by have := congrArg Subtype.val hql1; grind)
      imod Hclose $$ [Hauth' Hcred_pred Hcnt' Hslot Hmeta Hpad Hdata HP] with Hdone
      · iapply (arc_inv_close_live env ptr L id γ P ⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩
          q_rem (some q) v_inv) $$ [Hauth' Hcred_pred Hcnt' Hslot Hmeta Hpad Hdata] HP
        unfold arcInvLiveCore
        isplitr; · ipureintro; exact ⟨hpredRep, hq_rem_match⟩
        iframe Hauth' Hcred_pred HvalInv Hcnt' Hslot Hmeta Hpad Hdata
      imodintro
      simp only [hneq1, ↓reduceIte]
      iexact Hcred1
    | some qv =>
      have hq_rem_match : q_rem + (q + qv) = 1 := by
        have hqlv : q_live + qv = 1 := hq_match
        rw [hq_split] at hqlv
        exact Subtype.ext (by have := congrArg Subtype.val hqlv; grind)
      icases live_place_pts_combine env (L.dataPlace ptr) (.own q) (.own qv) v_inv v_inv L.dataTy
        $$ Hdata Hvault with ⟨Hdata_comb, _⟩
      have hdq_eq : (DFrac.own q • DFrac.own qv) = DFrac.own (q + qv) := rfl
      ihave Hdata_comb' := (show live_place_pts T env (L.dataPlace ptr) (DFrac.own q • DFrac.own qv) v_inv L.dataTy ⊢@{IProp GF}
          live_place_pts T env (L.dataPlace ptr) (.own (q + qv)) v_inv L.dataTy from by rw [hdq_eq]) $$ Hdata_comb
      imod Hclose $$ [Hauth' Hcred_pred Hcnt' Hslot Hmeta Hpad Hdata_comb' HP] with Hdone
      · iapply (arc_inv_close_live env ptr L id γ P ⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩
          q_rem (some (q + qv)) v_inv) $$ [Hauth' Hcred_pred Hcnt' Hslot Hmeta Hpad Hdata_comb'] HP
        unfold arcInvLiveCore
        isplitr; · ipureintro; exact ⟨hpredRep, hq_rem_match⟩
        iframe Hauth' Hcred_pred HvalInv Hcnt' Hslot Hmeta Hpad Hdata_comb'
      imodintro
      simp only [hneq1, ↓reduceIte]
      iexact Hcred1
  · have heq1 : n.val = 1 := by have := n.pos; omega
    imod (arc_drop_eq1_upd (GF := GF) (n := n) (q_live := q_live) (q_h := q) heq1) $$
      Hauth Hfrag' with ⟨%hq_eq_live, Hz⟩
    have hz_body : arcAuthZero (GF := GF) γ ⊢ arcInvBody env ptr L id γ P := by
      unfold arcInvBody
      iintro Hz'; iright; iexact Hz'
    imod Hclose $$ [Hz] with Hdone
    · iapply (BI.later_mono hz_body)
      iapply BI.later_intro
      iexact Hz
    imodintro
    have hvault_combine : ∀ (q_v? : Option Qp),
        (⌜match q_v? with | none => q_live = 1 | some qv => q_live + qv = 1⌝ ∗
          ⌜q = q_live⌝ ∗
          live_place_pts T env (L.dataPlace ptr) (.own q) v_inv L.dataTy ∗
          (match q_v? with
           | none => emp
           | some qv => live_place_pts T env (L.dataPlace ptr) (.own qv) v_inv L.dataTy)) ⊢@{IProp GF}
        live_place_pts T env (L.dataPlace ptr) (.own 1) v_inv L.dataTy := by
      intro q_v?
      cases q_v? with
      | none =>
        iintro ⟨%hqm, %hqeq, Hd, _⟩
        have hq1 : q = 1 := by rw [hqeq]; exact hqm
        rw [hq1]; iexact Hd
      | some qv =>
        iintro ⟨%hqm, %hqeq, Hd, Hv⟩
        have hq1 : q + qv = 1 := by rw [hqeq]; exact hqm
        icases live_place_pts_combine env (L.dataPlace ptr) (.own q) (.own qv) v_inv v_inv L.dataTy
          $$ Hd Hv with ⟨Hcomb, _⟩
        have hdq_eq : (DFrac.own q • DFrac.own qv) = DFrac.own (q + qv) := rfl
        have hcomb_ent :
            live_place_pts T env (L.dataPlace ptr) (DFrac.own q • DFrac.own qv) v_inv L.dataTy ⊢@{IProp GF}
            live_place_pts T env (L.dataPlace ptr) (.own 1) v_inv L.dataTy := by
          rw [hdq_eq, hq1]
        iapply hcomb_ent; iexact Hcomb
    ihave Hdata_full := (hvault_combine q_vault?) $$ [Hdata Hvault]
    · isplitr; · ipureintro; exact hq_match
      isplitr; · ipureintro; exact hq_eq_live
      iframe Hdata Hvault
    have h0 : n.val - 1 = 0 := by omega
    ihave Hcnt0 := (show live_place_pts T env (L.countPlace ptr) (.own 1)
        (.Int (Int.ofNat (n.val - 1))) (.Int (IntType.usizeTy T)) ⊢@{IProp GF}
        live_place_pts T env (L.countPlace ptr) (.own 1) (.Int 0) (.Int (IntType.usizeTy T))
        from by rw [h0]; exact .rfl) $$ Hcnt'
    have haligned' : ∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
        fal.isAligned ((L.innerPlace ptr).ptr.thin_pointer.addr + f.1.bytes) = true := haligned
    have hpad_shift :
        ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
          ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id g.1 (.own 1) pad_bs) ⊢@{IProp GF}
        ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
          ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨Size.ZERO.bytesNat + g.1.bytesNat⟩ (.own 1) pad_bs) := by
      simp only [Size.ZERO, Size.bytesNat, Nat.zero_add]
      exact .rfl
    let vals := if L.countIdx = 0 then [.Int 0, v_inv] else [v_inv, .Int 0]
    have hlen_vals : vals.length = L.sizedFields.length := by
      rcases L.fields_cases with ⟨hc0, _, hsf⟩ | ⟨hc1, _, hsf⟩
      · simp [vals, hc0, hsf]
      · simp [vals, hc1, hsf]
    have hfields_tup :
        live_place_pts T env (L.countPlace ptr) (.own 1) (.Int 0) (.Int (IntType.usizeTy T)) ∗
        live_place_pts T env (L.dataPlace ptr) (.own 1) v_inv L.dataTy ⊢@{IProp GF}
        ([∗list] f; x ∈ L.sizedFields; vals,
          live_place_pts T env (placeOffset (L.innerPlace ptr) f.1) (.own 1) x f.2) := by
      iintro ⟨Hc, Hd⟩
      rcases L.fields_cases with ⟨hc0, _, hsf⟩ | ⟨hc1, _, hsf⟩
      · simp only [vals, hc0, ↓reduceIte]
        rw [hsf]
        iapply BigSepL2.bigSepL2_cons.mpr
        isplitl [Hc]; · dsimp only [ArcInnerLayout.countPlace]; iexact Hc
        iapply BigSepL2.bigSepL2_cons.mpr
        isplitl [Hd]; · dsimp only [ArcInnerLayout.dataPlace]; iexact Hd
        iapply BigSepL2.bigSepL2_nil.mpr
        iempintro
      · simp only [vals, hc1, (by decide : (1 = 0) = False), ↓reduceIte]
        rw [hsf]
        iapply BigSepL2.bigSepL2_cons.mpr
        isplitl [Hd]; · dsimp only [ArcInnerLayout.dataPlace]; iexact Hd
        iapply BigSepL2.bigSepL2_cons.mpr
        isplitl [Hc]; · dsimp only [ArcInnerLayout.countPlace]; iexact Hc
        iapply BigSepL2.bigSepL2_nil.mpr
        iempintro
    simp only [heq1, ↓reduceIte]
    isplitl [Hslot]; · iexact Hslot
    isplitr [HP]
    · unfold ArcInnerLayout.innerTy
      iapply (live_place_pts_tuple_split env (L.innerPlace ptr) (.own 1) vals
          L.sizedFields L.headLay hwf haligned').mpr
      iexists id, Size.ZERO
      isplitl [Hmeta]; · iexact Hmeta
      isplitr; · ipureintro; exact hlen_vals
      isplitl [Hcnt0 Hdata_full]
      · iapply hfields_tup; iframe Hcnt0 Hdata_full
      · iapply hpad_shift; iexact Hpad
    · iexact HP

/-- Operational WP rule for `MyArc<T>::drop` (`AtomicFetchAndOp .Sub` with `-1` on `count`):
    - If `prev > 1`, atomically decrements refcount, deposits fractional data share `q` into
      the invariant vault, and returns `arcCredit γ 1`.
    - If `prev = 1` (last reference), atomically transitions `arcInv` to `arcAuthZero`,
      recombines `q` with all vaulted shares to recover FULL initialized `live_place_pts` over the
      entire `ArcInner` tuple (with `count = 0`, `data = v`) together with `stackSlotTok T id .Heap`
      and `▷ P v`, ready for `Drop` glue or `arc_drop_step_uninit`. -/
theorem arc_drop_step [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T))
    (N : Namespace) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue)
    (P : MrValue → IProp GF)
    (size : Size) (tyAlign atomicAlign : Align)
    (HNE : ↑N ⊆ Ms)
    (hlay : (Ty.Int (IntType.usizeTy T)).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned (L.countPtr ptr).addr = true) :
    arcHandle N env ptr L id cap γ q v P ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env (.AtomicFetchAndOp .Sub)
          [(.Ptr ((L.countPtr ptr).widen none), ptrTy), (.Int 1, .Int (IntType.usizeTy T))]
          (.Int (IntType.usizeTy T))).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ∃ prev : Nat,
          ⌜res = (.Int (Int.ofNat prev), self) ∧ 1 ≤ prev ∧ prev ≤ cap ∧
            (IntType.usizeTy T).canRepresent (Int.ofNat prev) = true⌝ ∗
          if prev = 1 then
            stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
            live_place_pts T env (L.innerPlace ptr) (.own 1)
              (.Tuple (if L.countIdx = 0 then [.Int 0, v] else [v, .Int 0])) L.innerTy ∗
            ▷ P v
          else
            arcCredit γ 1 }} := by
  iintro H
  iapply (iwp_evalIntrinsic_atomicFetchSub_live SpawnOblig TermPost tid self env
    (L.countPtr ptr) ptrTy (IntType.usizeTy T) 1 size tyAlign atomicAlign hlay hab hmax hal)
  iexists (Ms \ ↑N)
  imod (arc_drop_acc N env ptr L id cap γ q v P HNE) $$ H with
    ⟨%prev, %hbounds, Hcnt, Hclose⟩
  obtain ⟨hle1, hle_cap, hnRep, hpredRep⟩ := hbounds
  have heq_int : Int.ofNat prev - 1 = Int.ofNat (prev - 1) := (Int.ofNat_sub hle1).symm
  imodintro
  iexists (Int.ofNat prev)
  isplitr; · ipureintro; rw [heq_int]; exact hpredRep
  rw [← L.countPlace_eq ptr]
  isplitl [Hcnt]; · iexact Hcnt
  iintro Hcnt'
  ihave Hcnt'' := (show live_place_pts T env (L.countPlace ptr) (.own 1)
      (.Int (Int.ofNat prev - 1)) (.Int (IntType.usizeTy T)) ⊢@{IProp GF}
      live_place_pts T env (L.countPlace ptr) (.own 1)
      (.Int (Int.ofNat (prev - 1))) (.Int (IntType.usizeTy T)) from by rw [heq_int]) $$ Hcnt'
  imod Hclose $$ Hcnt'' with Hres
  imodintro
  iexists prev
  isplitr; · ipureintro; exact ⟨rfl, hle1, hle_cap, hnRep⟩
  iexact Hres

/-- Convenience wrapper around `arc_drop_step` that weakens the recovered `L.innerTy` tuple on
    `prev = 1` to `live_place_pts_uninit` for callers going straight to `Deallocate` without `Drop` glue. -/
theorem arc_drop_step_uninit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T))
    (N : Namespace) (env : GlobalEnv (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (ptrTy : Ty)
    (L : ArcInnerLayout T) (id : AllocId) (cap : Nat) (γ : GName) (q : Qp) (v : MrValue)
    (P : MrValue → IProp GF)
    (size : Size) (tyAlign atomicAlign : Align)
    (HNE : ↑N ⊆ Ms)
    (hlay : (Ty.Int (IntType.usizeTy T)).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T))
    (hal : atomicAlign.isAligned (L.countPtr ptr).addr = true) :
    arcHandle N env ptr L id cap γ q v P ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env (.AtomicFetchAndOp .Sub)
          [(.Ptr ((L.countPtr ptr).widen none), ptrTy), (.Int 1, .Int (IntType.usizeTy T))]
          (.Int (IntType.usizeTy T))).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ∃ prev : Nat,
          ⌜res = (.Int (Int.ofNat prev), self) ∧ 1 ≤ prev ∧ prev ≤ cap ∧
            (IntType.usizeTy T).canRepresent (Int.ofNat prev) = true⌝ ∗
          if prev = 1 then
            stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
            live_place_pts_uninit T env (L.innerPlace ptr) (.own 1) L.innerTy ∗
            ▷ P v
          else
            arcCredit γ 1 }} := by
  iintro H
  ihave Hwp := arc_drop_step SpawnOblig TermPost tid self N env ptr ptrTy L id cap γ q v P
    size tyAlign atomicAlign HNE hlay hab hmax hal $$ H
  iapply (wpi_wand (PROP := IProp GF)) $$ Hwp
  iintro %res ⟨%prev, %hp, Hpost⟩
  iexists prev
  isplitr; · ipureintro; exact hp
  have hpost_ent :
      (if prev = 1 then
        stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
        live_place_pts T env (L.innerPlace ptr) (.own 1)
          (.Tuple (if L.countIdx = 0 then [.Int 0, v] else [v, .Int 0])) L.innerTy ∗
        ▷ P v
      else arcCredit γ 1) ⊢@{IProp GF}
      (if prev = 1 then
        stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
        live_place_pts_uninit T env (L.innerPlace ptr) (.own 1) L.innerTy ∗
        ▷ P v
      else arcCredit γ 1) := by
    by_cases h1 : prev = 1
    · simp only [h1, ↓reduceIte]
      iintro ⟨Hslot, Htup, HP⟩
      isplitl [Hslot]; · iexact Hslot
      isplitr [HP]
      · iapply (live_place_pts_to_uninit env (L.innerPlace ptr) (.own 1) _ L.innerTy) $$ Htup
      · iexact HP
    · simp only [h1, ↓reduceIte]
      exact .rfl
  iapply hpost_ent $$ Hpost

end MyArcOperations

section MyCellOfMyArcDemo

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
variable [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [CellLibGS GF] [ArcLibGS GF]

/-- Composition sanity theorem for `MyCell<MyArc<T>>`: `cell_set_wp` and `cell_unshare`
    compose with `arcHandle` (which contains `inv`, hence is NOT `Timeless`) without any
    `Timeless` assumption on `Q`, returning `▷` over the displaced and unshared `arcHandle`s. -/
theorem cell_myarc_compose_demo (hwide : Target.WidePtrWf T)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (pool : NaInvPoolName) (N_cell N_arc : Namespace)
    (env : GlobalEnv (BasicMem T)) (p_cell : MrPlace) (ptrTy : Ty)
    (L : ArcInnerLayout T) (cap : Nat) (v_arc : MrValue) (Q : MrValue → IProp GF)
    (γ_cell : CellName) (ptr₁ ptr₂ : ThinPointer (BasicProvenance Unit))
    (id₂ : AllocId) (γ₂ : GName) (q₂ : Qp)
    {F : CoPset} (hNF : ↑N_cell ⊆ F) (hwf : ptrTy.Wf T env.prog) :
    let arcPred : MrValue → IProp GF := fun val => iprop(
      ∃ (ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId) (γ : GName) (q : Qp),
        ⌜val = .Ptr (ptr.widen none)⌝ ∗ arcHandle N_arc env ptr L id cap γ q v_arc Q)
    val_valid T env (.Ptr (ptr₂.widen none)) ptrTy ∗
      arcHandle N_arc env ptr₂ L id₂ cap γ₂ q₂ v_arc Q ∗
      cellShr T pool N_cell env p_cell ptrTy γ_cell 1 arcPred ∗
      cellVal γ_cell.val (.Ptr (ptr₁.widen none)) ∗
      na_own (GF := GF) pool F ⊢
      WPi (embedLangStep tid (env.placeStoreLang p_cell (.Ptr (ptr₂.widen none)) ptrTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => iprop(
          ▷ arcPred (.Ptr (ptr₁.widen none)) ∗
          (|={⊤}=> live_place_pts T env p_cell (.own 1) (.Ptr (ptr₂.widen none)) ptrTy ∗
            ▷ arcPred (.Ptr (ptr₂.widen none))) ∗
          na_own (GF := GF) pool F) }} := by
  intro arcPred
  iintro ⟨Hv2, Harc2, Hshr, Hval, Hpool⟩
  ihave Hwp := cell_set_wp hwide SpawnOblig TermPost tid pool N_cell env p_cell ptrTy γ_cell 1
    (.Ptr (ptr₁.widen none)) (.Ptr (ptr₂.widen none)) arcPred hNF hwf $$ [Hv2 Harc2 Hshr Hval Hpool]
  · isplitl [Hv2]; · iexact Hv2
    isplitl [Harc2]
    · dsimp only [arcPred]
      iexists ptr₂, id₂, γ₂, q₂
      isplitr; · ipureintro; rfl
      iexact Harc2
    · iframe Hshr Hval Hpool
  iapply (wpi_wand (PROP := IProp GF)) $$ Hwp
  iintro %u ⟨Hold, Hshr', Hval', Hpool'⟩; cases u
  isplitl [Hold]; · iexact Hold
  isplitr [Hpool']
  · iapply (cell_unshare pool N_cell env p_cell ptrTy γ_cell
      (.Ptr (ptr₂.widen none)) arcPred CoPset.subseteq_top)
    iframe Hshr' Hval'
  · iexact Hpool'

end MyCellOfMyArcDemo

end LLBC.Lib
