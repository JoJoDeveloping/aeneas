/-
  Instantiation-Independent Ghost State Foundation for LLBC over MiniRust (`LLBC/GhostState.lean`).

  Implements:
  - Section 1: Synchronization Namespaces (`syncN`, `pcellN`, `unsyncN`, `libSyncN`, `chanN`)
  - Section 2: Instantiation-Independent Ghost Functors (`LLBCBasePreG`, `LLBCBaseGS`,
      `LLBCThreadId`, `extendLLBCGF`, `LLBCGF`, `extendLLBCGF_extra`)
  - Section 3: Persistent Wide-Place Loan Addresses (`loanAddrTok`, `ℓ ↦addr p`)
  - Section 4: Byte-Level VerusBelt `UnsafeCell` (`PCellF`, `pcellAuth`, `pcellFrag`, `pcellPark`,
      `P_pcell`, `pcellInv`, `pcellCheckedOut`, `pcell_share`/`unshare`/`checkout`/`checkin`/`atomic_acc`)
  - Section 5: Lossless Proportional `alloc_alive` Splitting (`scaleDFrac`, `qp_nat_inv`,
      `alloc_alive_split_n`, `live_byte_pts`, `live_slice_pts`, `live_place_pts_raw`,
      `live_place_pts_uninit`, `live_place_pts`)
-/
import Proofs.LLBC.NaCInv
import Proofs.LLBC.LLBCVal
import Proofs.LLBC.Holes
import Proofs.MiniRust.Iris.MachineAdequacy
import Iris.Instances.Lib.CInvariants
import Iris.Instances.Lib.GhostMap
import Iris.Algebra.Lib.ExclAuth
import Iris.Algebra.Frac
import Iris.BI.Lib.Fractional

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris

/-! ## Section 1: Synchronization Namespaces -/

/-- Root namespace for internal synchronization invariants (`pcellN`, `unsyncN`, `libSyncN`, `chanN`). -/
def syncN : Namespace := nroot .@ "sync"

/-- Sub-namespace for `UnsafeCell` 2-state swap invariants `P_pcell`. -/
def pcellN : Namespace := syncN .@ "pcell"

/-- Sub-namespace for `!Sync` thread-pinned `NaCInv` / `NonAtomicInvariant` invariants. -/
def unsyncN : Namespace := syncN .@ "unsync"

/-- Sub-namespace for `Sync` cross-thread library invariants (`AtomicI32`, `Mutex`, `Rc` sync spine). -/
def libSyncN : Namespace := syncN .@ "lib"

/-- Sub-namespace for thread-join / scoped-thread channel invariants (`JoinHandle`, `scope`). -/
def chanN : Namespace := syncN .@ "chan"

theorem pcellN_sub_syncN : (↑pcellN : CoPset) ⊆ (↑syncN : CoPset) := nclose_subseteq _ _
theorem unsyncN_sub_syncN : (↑unsyncN : CoPset) ⊆ (↑syncN : CoPset) := nclose_subseteq _ _
theorem libSyncN_sub_syncN : (↑libSyncN : CoPset) ⊆ (↑syncN : CoPset) := nclose_subseteq _ _
theorem chanN_sub_syncN : (↑chanN : CoPset) ⊆ (↑syncN : CoPset) := nclose_subseteq _ _

theorem pcellN_cid_sub_pcellN (cid : CellId) : (↑(pcellN .@ cid) : CoPset) ⊆ (↑pcellN : CoPset) :=
  nclose_subseteq _ _

theorem pcellN_cid_sub_syncN (cid : CellId) : (↑(pcellN .@ cid) : CoPset) ⊆ (↑syncN : CoPset) :=
  CoPset.subseteq_trans (pcellN_cid_sub_pcellN cid) pcellN_sub_syncN

theorem pcellN_disj_unsyncN : pcellN ## unsyncN := ndot_ne_disjoint syncN (by decide)
theorem pcellN_disj_libSyncN : pcellN ## libSyncN := ndot_ne_disjoint syncN (by decide)
theorem pcellN_disj_chanN : pcellN ## chanN := ndot_ne_disjoint syncN (by decide)
theorem unsyncN_disj_libSyncN : unsyncN ## libSyncN := ndot_ne_disjoint syncN (by decide)
theorem unsyncN_disj_chanN : unsyncN ## chanN := ndot_ne_disjoint syncN (by decide)
theorem libSyncN_disj_chanN : libSyncN ## chanN := ndot_ne_disjoint syncN (by decide)

theorem unsyncN_disj_pcellN : unsyncN ## pcellN := LawfulSet.disjoint_comm.mp pcellN_disj_unsyncN
theorem libSyncN_disj_pcellN : libSyncN ## pcellN := LawfulSet.disjoint_comm.mp pcellN_disj_libSyncN
theorem chanN_disj_pcellN : chanN ## pcellN := LawfulSet.disjoint_comm.mp pcellN_disj_chanN
theorem libSyncN_disj_unsyncN : libSyncN ## unsyncN := LawfulSet.disjoint_comm.mp unsyncN_disj_libSyncN
theorem chanN_disj_unsyncN : chanN ## unsyncN := LawfulSet.disjoint_comm.mp unsyncN_disj_chanN
theorem chanN_disj_libSyncN : chanN ## libSyncN := LawfulSet.disjoint_comm.mp libSyncN_disj_chanN

/-! ## Section 2: Instantiation-Independent Ghost Functors (`LLBCBasePreG`, `extendLLBCGF`, `LLBCGF`) -/

/-- Frame-local ghost slot value storing a polymorphic type ID (`Nat`) and layout-free `LLBCVal`. -/
structure GhostSlotVal where
  pty : Nat
  val : LLBCVal
  deriving Inhabited

/-- Total order on `RtLoc` for `Std.ExtTreeMap` ghost maps. -/
def RtLoc.compare : RtLoc → RtLoc → Ordering
  | .alloc a, .alloc b => Ord.compare a.id b.id
  | .alloc _, .anon _ => .lt
  | .anon _, .alloc _ => .gt
  | .anon u1, .anon u2 => Ord.compare u1 u2

instance : Ord RtLoc := ⟨RtLoc.compare⟩

instance : Std.TransOrd RtLoc where
  eq_swap {x y} := by
    cases x with
    | alloc a =>
      cases y with
      | alloc b =>
        change Ord.compare a.id b.id = (Ord.compare b.id a.id).swap
        exact Std.OrientedCmp.eq_swap (cmp := Ord.compare)
      | anon _ => rfl
    | anon u1 =>
      cases y with
      | alloc _ => rfl
      | anon u2 =>
        change Ord.compare u1 u2 = (Ord.compare u2 u1).swap
        exact Std.OrientedCmp.eq_swap (cmp := Ord.compare)
  isLE_trans {x y z} hxy hyz := by
    cases x with
    | alloc a =>
      cases y with
      | alloc b =>
        cases z with
        | alloc c =>
          change (Ord.compare a.id b.id).isLE = true at hxy
          change (Ord.compare b.id c.id).isLE = true at hyz
          change (Ord.compare a.id c.id).isLE = true
          exact Std.TransCmp.isLE_trans (cmp := Ord.compare) hxy hyz
        | anon _ => rfl
      | anon _ =>
        cases z with
        | alloc _ => cases hyz
        | anon _ => rfl
    | anon u1 =>
      cases y with
      | alloc _ => cases hxy
      | anon u2 =>
        cases z with
        | alloc _ => cases hyz
        | anon u3 =>
          change (Ord.compare u1 u2).isLE = true at hxy
          change (Ord.compare u2 u3).isLE = true at hyz
          change (Ord.compare u1 u3).isLE = true
          exact Std.TransCmp.isLE_trans (cmp := Ord.compare) hxy hyz

instance : Std.LawfulEqOrd RtLoc where
  eq_of_compare {x y} h := by
    cases x with
    | alloc a =>
      cases y with
      | alloc b =>
        change Ord.compare a.id b.id = .eq at h
        have hid : a.id = b.id := Std.LawfulEqOrd.eq_of_compare h
        cases a; cases b; simp at hid; subst hid; rfl
      | anon _ => cases h
    | anon u1 =>
      cases y with
      | alloc _ => cases h
      | anon u2 =>
        change Ord.compare u1 u2 = .eq at h
        have hu : u1 = u2 := Std.LawfulEqOrd.eq_of_compare h
        subst hu; rfl

/-- Finite map over runtime locations `RtLoc`. -/
abbrev RtLocMap (V : Type _) := Std.ExtTreeMap RtLoc V compare

/-- Frame-local ghost map functor over `RtLoc ↦ GhostSlotVal`. -/
abbrev FrameMapF : OFunctorPre :=
  constOF (HeapView RtLoc (Agree (DiscreteO GhostSlotVal)) RtLocMap)

/-- Persistent loan-address agreement functor (`ℓ ↦addr p` with wide `MrPlace`). -/
abbrev LoanAddrF : OFunctorPre :=
  constOF (Agree (DiscreteO MrPlace))

/-- VerusBelt `UnsafeCell` ghost functor:
    `ExclAuthUR (Option (List ByteVal))` paired with `Option (Qp × Agree Qp)` for checkout parking. -/
abbrev PCellF : OFunctorPre :=
  ProdOF
    (ExclAuth.ExclAuthURF (constOF (Option (DiscreteO (List ByteVal)))))
    (constOF (Option (Prod Qp (Agree (DiscreteO Qp)))))

/-- Instantiation-independent ghost state bundle for LLBC over `MiniRust`.
    Orthogonal to `InvGS_gen`, `BasicMemGS`, `OutputGS`, `ThreadStatusGS`, and `ParLockGS`. -/
class LLBCBasePreG (GF : BundledGFunctors) where
  frameMapG    : GhostMapG GF RtLoc GhostSlotVal RtLocMap
  loanAddrElem : ElemG GF LoanAddrF
  pcellElem    : ElemG GF PCellF
  naCInvG      : NaCInv.NaCInvG GF
  cinvG        : CInvG GF

attribute [reducible, instance] LLBCBasePreG.frameMapG
attribute [reducible, instance] LLBCBasePreG.loanAddrElem
attribute [reducible, instance] LLBCBasePreG.pcellElem
attribute [reducible, instance] LLBCBasePreG.naCInvG
attribute [reducible, instance] LLBCBasePreG.cinvG

/-- Alias for `LLBCBasePreG` once initialized. -/
abbrev LLBCBaseGS := LLBCBasePreG

/-- Instantiation-free thread identifier carrying the thread's non-atomic invariant pool name. -/
structure LLBCThreadId where
  naPool : NaInvPoolName

/-- Extensible `BundledGFunctors` extending `MiniRustParGF` (`0..17`) with LLBC functors
    on slots `18..23`, and delegating slots `24 + k` to user-supplied `extra k`. -/
noncomputable def extendLLBCGF (extra : Nat → GFunctor) : BundledGFunctors :=
  extendMiniRustParGF fun k =>
    match k with
    | 0 => ⟨FrameMapF⟩
    | 1 => ⟨LoanAddrF⟩
    | 2 => ⟨PCellF⟩
    | 3 => ⟨NaInvF⟩
    | 4 => ⟨NaCInv.NaCInvF⟩
    | 5 => ⟨CInvF⟩
    | k + 6 => extra k

/-- Canonical closed `BundledGFunctors` bundle for LLBC over `MiniRust`. -/
noncomputable def LLBCGF : BundledGFunctors :=
  extendLLBCGF fun _ => ⟨constOF Unit⟩

/-- Build an `ElemG (extendLLBCGF extra) F` instance for user functor slot `24 + k`. -/
@[instance_reducible]
def extendLLBCGF_extra (extra : Nat → GFunctor) (k : Nat)
    {F : OFunctorPre} [RFunctorContractive F] [RFunctorAffine F]
    (h : extra k = ⟨F⟩) :
    ElemG (extendLLBCGF extra) F where
  τ := 24 + k
  transp := by
    have hnot : ¬ (24 + k < 18) := by omega
    have hsub : 24 + k - 18 = k + 6 := by omega
    simp [extendLLBCGF, extendMiniRustParGF, hnot, hsub, h]

instance {extra : Nat → GFunctor} : WsatGpreS (extendLLBCGF extra) :=
  inferInstanceAs (WsatGpreS (extendMiniRustParGF _))

instance {extra : Nat → GFunctor} : LcGpreS (extendLLBCGF extra) :=
  inferInstanceAs (LcGpreS (extendMiniRustParGF _))

instance {extra : Nat → GFunctor} : InvGpreS (extendLLBCGF extra) :=
  inferInstanceAs (InvGpreS (extendMiniRustParGF _))

instance {extra : Nat → GFunctor} : BasicMemPreG (extendLLBCGF extra) :=
  inferInstanceAs (BasicMemPreG (extendMiniRustParGF _))

instance {extra : Nat → GFunctor} : TokenG (extendLLBCGF extra) :=
  inferInstanceAs (TokenG (extendMiniRustParGF _))

instance {extra : Nat → GFunctor} : OutputPreG (extendLLBCGF extra) :=
  inferInstanceAs (OutputPreG (extendMiniRustParGF _))

instance {extra : Nat → GFunctor} : ThreadStatusPreG (extendLLBCGF extra) :=
  inferInstanceAs (ThreadStatusPreG (extendMiniRustParGF _))

instance {extra : Nat → GFunctor} : ParLockPreG (extendLLBCGF extra) :=
  inferInstanceAs (ParLockPreG (extendMiniRustParGF _))

instance {extra : Nat → GFunctor} : LLBCBasePreG (extendLLBCGF extra) where
  frameMapG := { elem := { τ := 18, transp := by unfold extendLLBCGF extendMiniRustParGF; rfl } }
  loanAddrElem := { τ := 19, transp := by unfold extendLLBCGF extendMiniRustParGF; rfl }
  pcellElem := { τ := 20, transp := by unfold extendLLBCGF extendMiniRustParGF; rfl }
  naCInvG := {
    inv := { τ := 21, transp := by unfold extendLLBCGF extendMiniRustParGF; rfl }
    slot := { τ := 22, transp := by unfold extendLLBCGF extendMiniRustParGF; rfl }
  }
  cinvG := { inv := { τ := 23, transp := by unfold extendLLBCGF extendMiniRustParGF; rfl } }

section FrameMap

variable {GF : BundledGFunctors} [B : LLBCBasePreG GF]

/-- Authoritative frame-local ghost map `γ ↪●MAP m` over `RtLoc ↦ GhostSlotVal`. -/
abbrev frameMapAuth (γ : GName) (m : RtLocMap GhostSlotVal) : IProp GF :=
  ghost_map_auth (GF := GF) (H := RtLocMap) γ (.own 1) m

/-- Fractional frame-local ghost slot token `γ ↪◯MAP[loc]{dq} v`. -/
abbrev frameMapFrag (γ : GName) (loc : RtLoc) (dq : DFrac) (v : GhostSlotVal) : IProp GF :=
  ghost_map_elem (GF := GF) (H := RtLocMap) γ dq loc v

/-- Allocate an empty frame ghost map. -/
theorem frameMap_alloc :
    ⊢@{IProp GF} |==> ∃ γ : GName, frameMapAuth (GF := GF) γ (∅ : RtLocMap GhostSlotVal) :=
  ghost_map_alloc_empty

/-- Insert a fresh location `loc` into a frame ghost map, obtaining full fragment ownership. -/
theorem frameMap_insert {γ : GName} {m : RtLocMap GhostSlotVal} (loc : RtLoc) (v : GhostSlotVal)
    (hnone : Iris.Std.get? m loc = none) :
    ⊢@{IProp GF} frameMapAuth (GF := GF) γ m ==∗
      frameMapAuth (GF := GF) γ (Iris.Std.insert m loc v) ∗
      frameMapFrag (GF := GF) γ loc (.own 1) v :=
  ghost_map_insert loc v hnone

/-- Delete a location `loc` from a frame ghost map using its full fragment ownership. -/
theorem frameMap_delete {γ : GName} {m : RtLocMap GhostSlotVal} (loc : RtLoc) (v : GhostSlotVal) :
    ⊢@{IProp GF} frameMapAuth (GF := GF) γ m -∗
      frameMapFrag (GF := GF) γ loc (.own 1) v ==∗
      frameMapAuth (GF := GF) γ (Iris.Std.delete m loc) :=
  ghost_map_delete loc v

/-- Update a location `loc` in a frame ghost map using its full fragment ownership. -/
theorem frameMap_update {γ : GName} {m : RtLocMap GhostSlotVal} {loc : RtLoc} {v : GhostSlotVal}
    (w : GhostSlotVal) :
    ⊢@{IProp GF} frameMapAuth (GF := GF) γ m -∗
      frameMapFrag (GF := GF) γ loc (.own 1) v ==∗
      frameMapAuth (GF := GF) γ (Iris.Std.insert m loc w) ∗
      frameMapFrag (GF := GF) γ loc (.own 1) w :=
  ghost_map_update w

/-- Look up a location's slot value from `frameMapAuth` and any `frameMapFrag`. -/
theorem frameMap_lookup {γ : GName} {m : RtLocMap GhostSlotVal} {loc : RtLoc} {dq : DFrac}
    {v : GhostSlotVal} :
    ⊢@{IProp GF} frameMapAuth (GF := GF) γ m -∗
      frameMapFrag (GF := GF) γ loc dq v -∗
      ⌜Iris.Std.get? m loc = some v⌝ :=
  ghost_map_lookup

/-- Two fragments for the same location agree on their stored `GhostSlotVal`. -/
theorem frameMap_frag_agree {γ : GName} {loc : RtLoc} {dq1 dq2 : DFrac}
    {v1 v2 : GhostSlotVal} :
    ⊢@{IProp GF} frameMapFrag (GF := GF) γ loc dq1 v1 -∗
      frameMapFrag (GF := GF) γ loc dq2 v2 -∗
      ⌜v1 = v2⌝ := by
  iintro H1 H2
  iapply (ghost_map_elem_agree (GF := GF) (H := RtLocMap) γ loc dq1 dq2 v1 v2)
  iframe H1 H2

theorem frameMap_frag_split {γ : GName} {loc : RtLoc} {q1 q2 : Qp} {v : GhostSlotVal} :
    frameMapFrag (GF := GF) γ loc (.own (q1 + q2)) v ⊣⊢@{IProp GF}
      frameMapFrag (GF := GF) γ loc (.own q1) v ∗
      frameMapFrag (GF := GF) γ loc (.own q2) v :=
  (ghost_map_elem_fractional (GF := GF) (H := RtLocMap) γ loc v).fractional q1 q2

theorem frameMap_frag_combine {γ : GName} {loc : RtLoc} {dq1 dq2 : DFrac}
    {v1 v2 : GhostSlotVal} :
    ⊢@{IProp GF} frameMapFrag (GF := GF) γ loc dq1 v1 -∗
      frameMapFrag (GF := GF) γ loc dq2 v2 -∗
      frameMapFrag (GF := GF) γ loc (dq1 • dq2) v1 ∗ ⌜v1 = v2⌝ :=
  ghost_map_elem_combine γ loc dq1 dq2 v1 v2

end FrameMap

/-! ## Section 3: Persistent Wide-Place Loan Addresses (`ℓ ↦addr p`) -/

section LoanAddr

variable {GF : BundledGFunctors} [B : LLBCBasePreG GF]

/-- **Persistent loan address token** `ℓ ↦addr p`:
    witnesses that loan `ℓ : LLBC.Loan` is permanently located at MiniRust place `p : MrPlace`. -/
def loanAddrTok (ℓ : Loan) (p : MrPlace) : IProp GF :=
  iOwn (E := B.loanAddrElem) ℓ (toAgree (DiscreteO.mk p))

notation:50 ℓ:50 " ↦addr " p:50 => loanAddrTok ℓ p

instance instTimelessLoanAddrTok (ℓ : Loan) (p : MrPlace) :
    Timeless (PROP := IProp GF) (ℓ ↦addr p) := by
  unfold loanAddrTok; infer_instance

instance instPersistentLoanAddrTok (ℓ : Loan) (p : MrPlace) :
    Persistent (PROP := IProp GF) (ℓ ↦addr p) := by
  unfold loanAddrTok; infer_instance

theorem loanAddrTok_alloc (p : MrPlace) :
    ⊢@{IProp GF} |==> ∃ ℓ : Loan, ℓ ↦addr p :=
  iOwn_alloc (E := B.loanAddrElem) (toAgree (DiscreteO.mk p)) Agree.toAgree_valid

theorem loanAddrTok_alloc_cofinite (L : List Loan) (p : MrPlace) :
    ⊢@{IProp GF} |==> ∃ ℓ : Loan, ⌜ℓ ∉ L⌝ ∗ (ℓ ↦addr p) :=
  iOwn_alloc_cofinite (E := B.loanAddrElem) (toAgree (DiscreteO.mk p)) L Agree.toAgree_valid

theorem loanAddrTok_agree {ℓ : Loan} {p₁ p₂ : MrPlace} :
    (ℓ ↦addr p₁) ∗ (ℓ ↦addr p₂) ⊢@{IProp GF} ⌜p₁ = p₂⌝ := by
  unfold loanAddrTok
  iintro ⟨H1, H2⟩
  icombine H1 H2 as H
  ihave %hv := iOwn_cmraValid $$ H
  ipureintro
  exact DiscreteO.eqv_inj (toAgree_op_valid_iff_eq.mp hv)

theorem loanAddrTok_agree_wand {ℓ : Loan} {p₁ p₂ : MrPlace} :
    ⊢@{IProp GF} (ℓ ↦addr p₁) -∗ (ℓ ↦addr p₂) -∗ ⌜p₁ = p₂⌝ := by
  iintro H1 H2; iapply loanAddrTok_agree; iframe H1 H2

end LoanAddr

/-! ## Section 4: Byte-Level VerusBelt `PCell` Tokens & `P_pcell` -/

section PCellTokens

variable {GF : BundledGFunctors} [B : LLBCBasePreG GF]

private def optBytesEncode (st : Option (List ByteVal)) : Option (DiscreteO (List ByteVal)) :=
  st.map DiscreteO.mk

private theorem optBytesEncode_inj {st₁ st₂ : Option (List ByteVal)}
    (h : optBytesEncode st₁ = optBytesEncode st₂) : st₁ = st₂ := by
  cases st₁ <;> cases st₂ <;> simp [optBytesEncode] at h ⊢
  exact h

/-- Authoritative `PCell` byte-slice state token. -/
def pcellAuth (cid : CellId) (st : Option (List ByteVal)) : IProp GF :=
  iOwn (E := B.pcellElem) cid (ExclAuth.auth (optBytesEncode st), none)

/-- Fragment `PCell` byte-slice state token. -/
def pcellFrag (cid : CellId) (st : Option (List ByteVal)) : IProp GF :=
  iOwn (E := B.pcellElem) cid (ExclAuth.frag (optBytesEncode st), none)

/-- Parking agreement token for `P_pcell` checkout/checkin. -/
def pcellPark (cid : CellId) (q_f q_p : Qp) : IProp GF :=
  iOwn (E := B.pcellElem) cid (UORA.unit, some (q_f, toAgree (DiscreteO.mk q_p)))

instance instTimelessPCellAuth (cid : CellId) (st : Option (List ByteVal)) :
    Timeless (PROP := IProp GF) (pcellAuth cid st) := by
  unfold pcellAuth; infer_instance

instance instTimelessPCellFrag (cid : CellId) (st : Option (List ByteVal)) :
    Timeless (PROP := IProp GF) (pcellFrag cid st) := by
  unfold pcellFrag; infer_instance

instance instTimelessPCellPark (cid : CellId) (q_f q_p : Qp) :
    Timeless (PROP := IProp GF) (pcellPark cid q_f q_p) := by
  unfold pcellPark; infer_instance

theorem pcellAuth_frag_agree {cid : CellId} {st₁ st₂ : Option (List ByteVal)} :
    ⊢@{IProp GF} pcellAuth cid st₁ -∗ pcellFrag cid st₂ -∗ ⌜st₁ = st₂⌝ := by
  unfold pcellAuth pcellFrag
  iintro Ha Hf
  icombine Ha Hf as H
  ihave %hv := iOwn_cmraValid $$ H
  ipureintro
  have h1 : ✓ ((ExclAuth.auth (optBytesEncode st₁) : ExclAuth.ExclAuthR) •
      ExclAuth.frag (optBytesEncode st₂)) := hv.1
  exact optBytesEncode_inj (ExclAuth.agree h1)

theorem pcellAuth_excl {cid : CellId} {st₁ st₂ : Option (List ByteVal)} :
    ⊢@{IProp GF} pcellAuth cid st₁ -∗ pcellAuth cid st₂ -∗ False := by
  unfold pcellAuth
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := iOwn_cmraValid $$ H
  iexfalso
  ipureintro
  exact (ExclAuth.auth_op_valid (A := Option (DiscreteO (List ByteVal)))).mp hv.1

theorem pcellFrag_excl {cid : CellId} {st₁ st₂ : Option (List ByteVal)} :
    ⊢@{IProp GF} pcellFrag cid st₁ -∗ pcellFrag cid st₂ -∗ False := by
  unfold pcellFrag
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := iOwn_cmraValid $$ H
  iexfalso
  ipureintro
  exact (ExclAuth.frag_op_valid (A := Option (DiscreteO (List ByteVal)))).mp hv.1

theorem pcellAuth_frag_update {cid : CellId} {st₁ st₂ : Option (List ByteVal)}
    (st' : Option (List ByteVal)) :
    ⊢@{IProp GF} pcellAuth cid st₁ -∗ pcellFrag cid st₂ ==∗
      pcellAuth cid st' ∗ pcellFrag cid st' := by
  unfold pcellAuth pcellFrag
  iintro Ha Hf
  have hupd_auth :
      ((ExclAuth.auth (optBytesEncode st₁) : ExclAuth.ExclAuthUR (A := Option (DiscreteO (List ByteVal)))) •
        ExclAuth.frag (optBytesEncode st₂)) ~~>
      ((ExclAuth.auth (optBytesEncode st') : ExclAuth.ExclAuthUR (A := Option (DiscreteO (List ByteVal)))) •
        ExclAuth.frag (optBytesEncode st')) :=
    ExclAuth.update
  have hupd :
      (((ExclAuth.auth (optBytesEncode st₁) : ExclAuth.ExclAuthUR (A := Option (DiscreteO (List ByteVal)))),
          (none : Option (Prod Qp (Agree (DiscreteO Qp))))) •
       (ExclAuth.frag (optBytesEncode st₂), none) : PCellF.ap (IProp GF)) ~~>
      ((ExclAuth.auth (optBytesEncode st'), none) •
       (ExclAuth.frag (optBytesEncode st'), none) : PCellF.ap (IProp GF)) :=
    Update.prod _ hupd_auth .id
  imod iOwn_update_op hupd $$ [Ha Hf] with H'
  · iframe Ha Hf
  imodintro
  icases iOwn_op.mp $$ H' with ⟨Ha', Hf'⟩
  iframe Ha' Hf'

theorem pcellPark_valid {cid : CellId} {q_f1 q_f2 q_p1 q_p2 : Qp} :
    ⊢@{IProp GF} pcellPark cid q_f1 q_p1 -∗ pcellPark cid q_f2 q_p2 -∗
      ⌜(q_f1 + q_f2).val ≤ 1 ∧ q_p1 = q_p2⌝ := by
  unfold pcellPark
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := iOwn_cmraValid $$ H
  ipureintro
  have hv2 := hv.2
  exact ⟨hv2.1, DiscreteO.eqv_inj (toAgree_op_valid_iff_eq.mp hv2.2)⟩

theorem pcellPark_agree {cid : CellId} {q_f1 q_f2 q_p1 q_p2 : Qp} :
    ⊢@{IProp GF} pcellPark cid q_f1 q_p1 -∗ pcellPark cid q_f2 q_p2 -∗ ⌜q_p1 = q_p2⌝ := by
  iintro H1 H2
  icases pcellPark_valid $$ H1 H2 with ⟨-, $⟩

theorem pcellPark_one_l {cid : CellId} {q_f q_p1 q_p2 : Qp} :
    ⊢@{IProp GF} pcellPark cid 1 q_p1 -∗ pcellPark cid q_f q_p2 -∗ False := by
  iintro H1 H2
  icases pcellPark_valid $$ H1 H2 with ⟨%hle, -⟩
  exact absurd hle (by have := q_f.2; have : (1 : Qp).val = 1 := rfl; grind)

theorem pcellPark_combine {cid : CellId} {q_f1 q_f2 q_p : Qp} :
    pcellPark (GF := GF) cid q_f1 q_p ∗ pcellPark cid q_f2 q_p ⊢
      pcellPark cid (q_f1 + q_f2) q_p := by
  unfold pcellPark
  have hunit : (UORA.unit : ExclAuth.ExclAuthUR (A := Option (DiscreteO (List ByteVal)))) =
      (UORA.unit : ExclAuth.ExclAuthUR (A := Option (DiscreteO (List ByteVal)))) • UORA.unit :=
    UORA.unit_left_id.symm
  have heq :
      ((UORA.unit, some (q_f1 + q_f2, toAgree (DiscreteO.mk q_p))) : PCellF.ap (IProp GF)) =
      ((UORA.unit, some (q_f1, toAgree (DiscreteO.mk q_p))) : PCellF.ap (IProp GF)) •
      ((UORA.unit, some (q_f2, toAgree (DiscreteO.mk q_p))) : PCellF.ap (IProp GF)) :=
    Prod.ext hunit (congrArg some (Prod.ext rfl Agree.idemp.symm))
  rw [heq]
  exact iOwn_op.mpr

instance instFractionalPCellPark (cid : CellId) (q_p : Qp) :
    Fractional (PROP := IProp GF) (fun q_f => pcellPark cid q_f q_p) where
  fractional p q := by
    refine ⟨?_, pcellPark_combine⟩
    unfold pcellPark
    have hunit : (UORA.unit : ExclAuth.ExclAuthUR (A := Option (DiscreteO (List ByteVal)))) =
        (UORA.unit : ExclAuth.ExclAuthUR (A := Option (DiscreteO (List ByteVal)))) • UORA.unit :=
      UORA.unit_left_id.symm
    have heq :
        ((UORA.unit, some (p + q, toAgree (DiscreteO.mk q_p))) : PCellF.ap (IProp GF)) =
        ((UORA.unit, some (p, toAgree (DiscreteO.mk q_p))) : PCellF.ap (IProp GF)) •
        ((UORA.unit, some (q, toAgree (DiscreteO.mk q_p))) : PCellF.ap (IProp GF)) :=
      Prod.ext hunit (congrArg some (Prod.ext rfl Agree.idemp.symm))
    rw [heq]
    exact iOwn_op.mp

instance instAsFractionalPCellPark {ioΦ ioq} (cid : CellId) (q_f q_p : Qp) :
    AsFractional (PROP := IProp GF) (pcellPark cid q_f q_p) ioΦ
      (fun q => pcellPark cid q q_p) ioq q_f :=
  fractional_as_fractional (Φ := fun q => pcellPark cid q q_p) q_f

theorem pcellPark_update {cid : CellId} {q_old q_new : Qp} :
    ⊢@{IProp GF} pcellPark cid 1 q_old ==∗
      pcellPark cid (1 : Qp).half q_new ∗ pcellPark cid (1 : Qp).half q_new := by
  unfold pcellPark
  iintro Hpark
  have hupd_inner : ((1 : Qp), toAgree (DiscreteO.mk q_old)) ~~>
      ((1 : Qp), toAgree (DiscreteO.mk q_new)) := by
    refine Update.discrete.mpr fun mz hv => ?_
    match mz with
    | none => exact ⟨Qp.valid_one, Agree.toAgree_valid⟩
    | some z =>
      have hv1 : ✓ ((1 : Qp) • z.1) := hv.1
      exact absurd hv1.validN (Exclusive.exclusive0_l z.1)
  have hupd :
      ((UORA.unit, some ((1 : Qp), toAgree (DiscreteO.mk q_old))) : PCellF.ap (IProp GF)) ~~>
      ((UORA.unit, some ((1 : Qp), toAgree (DiscreteO.mk q_new))) : PCellF.ap (IProp GF)) :=
    Update.prod _ .id (.option _ _ hupd_inner)
  imod iOwn_update hupd $$ Hpark with Hpark'
  have hunit : (UORA.unit : ExclAuth.ExclAuthUR (A := Option (DiscreteO (List ByteVal)))) =
      (UORA.unit : ExclAuth.ExclAuthUR (A := Option (DiscreteO (List ByteVal)))) • UORA.unit :=
    UORA.unit_left_id.symm
  have heq :
      ((UORA.unit, some ((1 : Qp), toAgree (DiscreteO.mk q_new))) : PCellF.ap (IProp GF)) =
      ((UORA.unit, some ((1 : Qp).half, toAgree (DiscreteO.mk q_new))) : PCellF.ap (IProp GF)) •
      ((UORA.unit, some ((1 : Qp).half, toAgree (DiscreteO.mk q_new))) : PCellF.ap (IProp GF)) :=
    Prod.ext hunit (congrArg some (Prod.ext (Qp.half_add_half 1).symm Agree.idemp.symm))
  rw [heq]
  imodintro
  icases iOwn_op.mp $$ Hpark' with ⟨H1, H2⟩
  iframe

/-- Allocate a fresh `CellId` with `pcellAuth cid (some bs) ∗ pcellFrag cid (some bs) ∗ pcellPark cid 1 1`. -/
theorem pcell_alloc (bs : List ByteVal) :
    ⊢@{IProp GF} |==> ∃ cid : CellId,
      pcellAuth cid (some bs) ∗ pcellFrag cid (some bs) ∗ pcellPark cid 1 1 := by
  let a_auth : PCellF.ap (IProp GF) := (ExclAuth.auth (optBytesEncode (some bs)), none)
  let a_frag : PCellF.ap (IProp GF) := (ExclAuth.frag (optBytesEncode (some bs)), none)
  let a_park : PCellF.ap (IProp GF) := (UORA.unit, some ((1 : Qp), toAgree (DiscreteO.mk (1 : Qp))))
  have hv_auth : ✓ ((a_auth.1 • a_frag.1) • a_park.1) := by
    have hunit_eq :
        ((a_auth.1 • a_frag.1) • a_park.1) =
        ((ExclAuth.auth (optBytesEncode (some bs)) : ExclAuth.ExclAuthUR (A := Option (DiscreteO (List ByteVal)))) •
          ExclAuth.frag (optBytesEncode (some bs))) := by
      change ((ExclAuth.auth (optBytesEncode (some bs)) : ExclAuth.ExclAuthUR (A := Option (DiscreteO (List ByteVal)))) •
          ExclAuth.frag (optBytesEncode (some bs))) • UORA.unit = _
      rw [ORA.comm]
      exact UORA.unit_left_id
    rw [hunit_eq]
    exact ExclAuth.valid
  have hv : ✓ ((a_auth • a_frag) • a_park) :=
    ⟨hv_auth, ⟨Qp.valid_one, Agree.toAgree_valid⟩⟩
  imod iOwn_alloc (E := B.pcellElem) ((a_auth • a_frag) • a_park) hv with ⟨%cid, Hown⟩
  imodintro
  iexists cid
  unfold pcellAuth pcellFrag pcellPark
  icases iOwn_op.mp $$ Hown with ⟨Haf, Hpark⟩
  icases iOwn_op.mp $$ Haf with ⟨Ha, Hf⟩
  iframe Ha Hf Hpark

end PCellTokens

section PCellInvariant

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
variable [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBasePreG GF]

/-- 2-state VerusBelt physical swap invariant for `&UnsafeCell<T>` on raw byte slice `(id, off, len)`:
    ZERO `alloc_alive` inside `P_pcell`!
    - Left (idle): holds `alloc_slice_pts id off (.own 1) bs ∗ pcellAuth cid (some bs) ∗ (∃ q_idle, pcellPark cid 1 q_idle)`
    - Right (checked out): holds `pcellAuth cid none ∗ pcellFrag cid none ∗ cinv_own γ_sh q_p ∗ pcellPark cid 1.half q_p`. -/
def P_pcell (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF] [LLBCBasePreG GF]
    (id : AllocId) (off : Offset) (len : Nat) (cid : CellId) (γ_sh : GName) : IProp GF :=
  iprop(
    (∃ bs : List ByteVal, ⌜bs.length = len⌝ ∗
      MiniRust.Iris.alloc_slice_pts (T := T) id off (.own 1) bs ∗
      pcellAuth cid (some bs) ∗
      (∃ q_idle, pcellPark cid 1 q_idle)) ∨
    (∃ q_p : Qp,
      pcellAuth cid none ∗
      pcellFrag cid none ∗
      CancelableInvariant.own γ_sh q_p ∗
      pcellPark cid (1 : Qp).half q_p)
  )

/-- Cancelable invariant wrapping `P_pcell` at namespace `pcellN .@ cid`. -/
def pcellInv (T : Type) [Target T] {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBasePreG GF]
    (id : AllocId) (off : Offset) (len : Nat) (cid : CellId) (γ_sh : GName) : IProp GF :=
  CancelableInvariant.cinv (pcellN .@ cid) γ_sh (P_pcell T id off len cid γ_sh)

/-- Witness returned by `pcell_checkout` enabling 0-step checkin back into `P_pcell`. -/
def pcellCheckedOut {GF : BundledGFunctors} [LLBCBasePreG GF]
    (cid : CellId) (γ_sh : GName) (q : Qp) : IProp GF :=
  iprop(pcellPark cid (1 : Qp).half q.half ∗ CancelableInvariant.own γ_sh q.half)

instance instTimelessP_pcell (id : AllocId) (off : Offset) (len : Nat) (cid : CellId) (γ_sh : GName) :
    Timeless (PROP := IProp GF) (P_pcell T id off len cid γ_sh) := by
  unfold P_pcell
  infer_instance

instance instPersistentPcellInv (id : AllocId) (off : Offset) (len : Nat) (cid : CellId) (γ_sh : GName) :
    Persistent (PROP := IProp GF) (pcellInv (hlc := hlc) T id off len cid γ_sh) := by
  unfold pcellInv
  infer_instance

instance instTimelessPCellCheckedOut (cid : CellId) (γ_sh : GName) (q : Qp) :
    Timeless (PROP := IProp GF) (pcellCheckedOut (GF := GF) cid γ_sh q) := by
  unfold pcellCheckedOut
  infer_instance

theorem pcellInv_persistent (id : AllocId) (off : Offset) (len : Nat) (cid : CellId) (γ_sh : GName) :
    ⊢@{IProp GF} pcellInv (hlc := hlc) T id off len cid γ_sh -∗
      □ pcellInv (hlc := hlc) T id off len cid γ_sh := by
  iintro #H; iexact H

/-- Share an owned byte slice into a cancelable invariant `pcellInv T id off len cid γ_sh`
    at ANY mask `E`. -/
theorem pcell_share {E : CoPset} {id : AllocId} {off : Offset} {len : Nat} {cid : CellId}
    {bs : List ByteVal} :
    ⊢@{IProp GF} MiniRust.Iris.alloc_slice_pts (T := T) id off (.own 1) bs -∗
      ⌜bs.length = len⌝ -∗
      pcellAuth cid (some bs) -∗
      (∃ q_idle, pcellPark cid 1 q_idle) ={E}=∗
      ∃ γ_sh, pcellInv (hlc := hlc) T id off len cid γ_sh ∗ CancelableInvariant.own γ_sh 1 := by
  iintro Hsl %hlen Hauth ⟨%q_idle, Hpark⟩
  imod CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E (pcellN .@ cid)
    with ⟨%γ_sh, _, Hown, Halloc⟩
  imod Halloc $$ %(P_pcell T id off len cid γ_sh) [Hsl Hauth Hpark] with Hcinv
  · inext
    unfold P_pcell
    ileft
    iexists bs
    iframe Hsl Hauth
    isplitr; · ipureintro; exact hlen
    iexists q_idle; iexact Hpark
  imodintro
  iexists γ_sh
  unfold pcellInv
  iframe Hcinv Hown

/-- Unshare `pcellInv` in 0 steps at `↑(pcellN .@ cid) ⊆ E` using full `CancelableInvariant.own γ_sh 1`. -/
theorem pcell_unshare_at {E : CoPset} {id : AllocId} {off : Offset} {len : Nat}
    {cid : CellId} {γ_sh : GName} (hsub : ↑(pcellN .@ cid) ⊆ E) :
    ⊢@{IProp GF} pcellInv (hlc := hlc) T id off len cid γ_sh -∗
      CancelableInvariant.own γ_sh 1 ={E}=∗
      ∃ bs : List ByteVal, ⌜bs.length = len⌝ ∗
        MiniRust.Iris.alloc_slice_pts (T := T) id off (.own 1) bs ∗
        pcellAuth cid (some bs) ∗
        (∃ q_idle, pcellPark cid 1 q_idle) := by
  unfold pcellInv
  iintro #Hcinv Hown1
  imod CancelableInvariant.acc_strong E (pcellN .@ cid) γ_sh 1 (P_pcell T id off len cid γ_sh) hsub
    $$ Hcinv Hown1 with ⟨HP, Hown1, Hclose⟩
  iunfold P_pcell at HP
  icases HP with (>⟨%bs, %hlen, Hsl, Hauth, ⟨%q_idle, Hpark⟩⟩ | >⟨%q_p, -, -, Hown_p, -⟩)
  · imod Hclose $$ %(E \ ↑(pcellN .@ cid)) [Hown1] with -
    · iright; iexact Hown1
    rw [LawfulSet.subset_union_diff hsub]
    imodintro
    iexists bs
    iframe Hsl Hauth
    isplitr; · ipureintro; exact hlen
    iexists q_idle; iexact Hpark
  · iexfalso
    iapply CancelableInvariant.own_one_l $$ Hown1 Hown_p

/-- Unshare `pcellInv` in 0 steps under `↑syncN ⊆ E`. -/
theorem pcell_unshare {E : CoPset} {id : AllocId} {off : Offset} {len : Nat}
    {cid : CellId} {γ_sh : GName} (hsub : ↑syncN ⊆ E) :
    ⊢@{IProp GF} pcellInv (hlc := hlc) T id off len cid γ_sh -∗
      CancelableInvariant.own γ_sh 1 ={E}=∗
      ∃ bs : List ByteVal, ⌜bs.length = len⌝ ∗
        MiniRust.Iris.alloc_slice_pts (T := T) id off (.own 1) bs ∗
        pcellAuth cid (some bs) ∗
        (∃ q_idle, pcellPark cid 1 q_idle) :=
  pcell_unshare_at (CoPset.subseteq_trans (pcellN_cid_sub_syncN cid) hsub)

/-- 0-step physical checkout from `P_pcell`: consumes `CancelableInvariant.own γ_sh q` and
    `pcellFrag cid (some bs)`, moves `pcellFrag cid none` into `P_pcell`'s Right branch,
    and hands out `alloc_slice_pts id off (.own 1) bs ∗ pcellCheckedOut cid γ_sh q`. -/
theorem pcell_checkout {E : CoPset} {id : AllocId} {off : Offset} {len : Nat}
    {cid : CellId} {γ_sh : GName} {q : Qp} {bs : List ByteVal}
    (hsub : ↑(pcellN .@ cid) ⊆ E) :
    ⊢@{IProp GF} pcellInv (hlc := hlc) T id off len cid γ_sh -∗
      CancelableInvariant.own γ_sh q -∗
      pcellFrag cid (some bs) ={E}=∗
      ⌜bs.length = len⌝ ∗
        MiniRust.Iris.alloc_slice_pts (T := T) id off (.own 1) bs ∗
        pcellCheckedOut cid γ_sh q := by
  unfold pcellInv
  iintro #Hcinv Hown Hfrag
  icases (Fractional.fractional (Φ := fun p => CancelableInvariant.own (GF := GF) γ_sh p) q.half q.half).mp
    $$ [Hown] with ⟨Hown_inv, Hown_keep⟩
  · rw [Qp.half_add_half]; iexact Hown
  imod CancelableInvariant.acc hsub $$ Hcinv Hown_inv with ⟨HP, Hown_inv, Hclose⟩
  iunfold P_pcell at HP
  icases HP with (>⟨%bs₀, %hlen, Hsl, Hauth, ⟨%q_idle, Hpark⟩⟩ | >⟨%q_p, Hauth_none, -, -, -⟩)
  · icases pcellAuth_frag_agree $$ Hauth Hfrag with %heq
    injection heq with heq_bs
    subst heq_bs
    imod pcellAuth_frag_update none $$ Hauth Hfrag with ⟨Hauth', Hfrag'⟩
    imod pcellPark_update (q_new := q.half) $$ Hpark with ⟨Hpark_inv, Hpark_keep⟩
    imod Hclose $$ [Hauth' Hfrag' Hown_inv Hpark_inv] with -
    · inext
      unfold P_pcell
      iright
      iexists q.half
      iframe Hauth' Hfrag' Hown_inv Hpark_inv
    imodintro
    isplitr; · ipureintro; exact hlen
    isplitl [Hsl]; · iexact Hsl
    unfold pcellCheckedOut
    iframe Hpark_keep Hown_keep
  · iexfalso
    icases pcellAuth_frag_agree $$ Hauth_none Hfrag with %hbad
    cases hbad

/-- 0-step physical checkin back into `P_pcell`: consumes `alloc_slice_pts id off (.own 1) bs'`
    and `pcellCheckedOut cid γ_sh q`, restores `pcellFrag cid (some bs') ∗ CancelableInvariant.own γ_sh q`. -/
theorem pcell_checkin {E : CoPset} {id : AllocId} {off : Offset} {len : Nat}
    {cid : CellId} {γ_sh : GName} {q : Qp} {bs' : List ByteVal}
    (hsub : ↑(pcellN .@ cid) ⊆ E) :
    ⊢@{IProp GF} pcellInv (hlc := hlc) T id off len cid γ_sh -∗
      ⌜bs'.length = len⌝ -∗
      MiniRust.Iris.alloc_slice_pts (T := T) id off (.own 1) bs' -∗
      pcellCheckedOut cid γ_sh q ={E}=∗
      pcellFrag cid (some bs') ∗ CancelableInvariant.own γ_sh q := by
  unfold pcellInv pcellCheckedOut
  iintro #Hcinv %hlen Hsl ⟨Hpark_keep, Hown_keep⟩
  imod CancelableInvariant.acc hsub $$ Hcinv Hown_keep with ⟨HP, Hown_keep, Hclose⟩
  iunfold P_pcell at HP
  icases HP with (>⟨%bs₀, -, -, -, ⟨%q_idle, Hpark_bad⟩⟩ | >⟨%q_p, Hauth_none, Hfrag_none, Hown_inv, Hpark_inv⟩)
  · iexfalso
    iapply pcellPark_one_l $$ Hpark_bad Hpark_keep
  · icases pcellPark_agree $$ Hpark_inv Hpark_keep with %hq_eq
    subst hq_eq
    ihave Hpark_full : pcellPark (GF := GF) cid 1 q.half $$ [Hpark_inv Hpark_keep]
    · have hcomb := pcellPark_combine (GF := GF) (cid := cid)
        (q_f1 := (1 : Qp).half) (q_f2 := (1 : Qp).half) (q_p := q.half)
      rw [Qp.half_add_half] at hcomb
      iapply hcomb; iframe
    imod pcellAuth_frag_update (some bs') $$ Hauth_none Hfrag_none with ⟨Hauth', Hfrag'⟩
    imod Hclose $$ [Hsl Hauth' Hpark_full] with -
    · inext
      unfold P_pcell
      ileft
      iexists bs'
      iframe Hsl Hauth'
      isplitr; · ipureintro; exact hlen
      iexists q.half; iexact Hpark_full
    imodintro
    iframe Hfrag'
    have hcombine :
        CancelableInvariant.own (GF := GF) γ_sh q.half ∗
          CancelableInvariant.own (GF := GF) γ_sh q.half ⊢
        CancelableInvariant.own (GF := GF) γ_sh q := by
      conv => rhs; rw [← Qp.half_add_half q]
      exact (Fractional.fractional (Φ := fun p => CancelableInvariant.own (GF := GF) γ_sh p) q.half q.half).mpr
    iapply hcombine
    iframe Hown_inv Hown_keep

/-- 1-step atomic accessor on `P_pcell`: opens `pcellInv` around a single atomic operation on `alloc_slice_pts`. -/
theorem pcell_atomic_acc {E : CoPset} {id : AllocId} {off : Offset} {len : Nat}
    {cid : CellId} {γ_sh : GName} {q : Qp} {bs : List ByteVal}
    (hsub : ↑(pcellN .@ cid) ⊆ E) :
    ⊢@{IProp GF} pcellInv (hlc := hlc) T id off len cid γ_sh -∗
      CancelableInvariant.own γ_sh q -∗
      pcellFrag cid (some bs) ={E, E \ ↑(pcellN .@ cid)}=∗
      ⌜bs.length = len⌝ ∗ MiniRust.Iris.alloc_slice_pts (T := T) id off (.own 1) bs ∗
      (∀ bs' : List ByteVal, ⌜bs'.length = len⌝ -∗
        MiniRust.Iris.alloc_slice_pts (T := T) id off (.own 1) bs'
        ={E \ ↑(pcellN .@ cid), E}=∗
        pcellFrag cid (some bs') ∗ CancelableInvariant.own γ_sh q) := by
  unfold pcellInv
  iintro #Hcinv Hown Hfrag
  imod CancelableInvariant.acc hsub $$ Hcinv Hown with ⟨HP, Hown, Hclose⟩
  iunfold P_pcell at HP
  icases HP with (>⟨%bs₀, %hlen, Hsl, Hauth, ⟨%q_idle, Hpark⟩⟩ | >⟨%q_p, Hauth_none, -, -, -⟩)
  · icases pcellAuth_frag_agree $$ Hauth Hfrag with %heq
    injection heq with heq_bs
    subst heq_bs
    imodintro
    isplitr; · ipureintro; exact hlen
    iframe Hsl
    iintro %bs' %hlen' Hsl'
    imod pcellAuth_frag_update (some bs') $$ Hauth Hfrag with ⟨Hauth', Hfrag'⟩
    imod Hclose $$ [Hsl' Hauth' Hpark] with -
    · inext
      unfold P_pcell
      ileft
      iexists bs'
      iframe Hsl' Hauth'
      isplitr; · ipureintro; exact hlen'
      iexists q_idle; iexact Hpark
    imodintro
    iframe Hfrag' Hown
  · iexfalso
    icases pcellAuth_frag_agree $$ Hauth_none Hfrag with %hbad
    cases hbad

end PCellInvariant

/-! ## Section 5: Lossless Proportional `alloc_alive` Splitting (`scaleDFrac`, `live_byte_pts`, `live_slice_pts`, `live_place_pts`) -/

section QpScaleHelpers

/-- Multiplication on positive rationals `Qp`. -/
def qpMul (x y : Qp) : Qp := ⟨x.val * y.val, Rat.mul_pos x.2 y.2⟩

instance instHMulQp : HMul Qp Qp Qp := ⟨qpMul⟩

@[simp, grind =] theorem qp_val_mul (x y : Qp) : (x * y).val = x.val * y.val := rfl

theorem qp_mul_one (x : Qp) : x * (1 : Qp) = x := by
  ext; simp [Qp.val_one]

theorem qp_one_mul (x : Qp) : (1 : Qp) * x = x := by
  ext; simp [Qp.val_one]

theorem qp_mul_assoc (x y z : Qp) : (x * y) * z = x * (y * z) := by
  ext; simp [Rat.mul_assoc]

theorem qp_add_mul (x y z : Qp) : (x + y) * z = x * z + y * z := by
  ext; simp [Rat.add_mul]

theorem qp_mul_add (x y z : Qp) : x * (y + z) = x * y + x * z := by
  ext; simp [Rat.mul_add]

/-- The fraction `1 / n` as a `Qp` for `n > 0`. -/
def qp_nat_inv (n : Nat) (hn : n > 0) : Qp :=
  ⟨(1 : Rat) / (n : Rat), Rat.div_pos (by decide) (by exact_mod_cast hn)⟩

@[simp] theorem qp_nat_inv_val (n : Nat) (hn : n > 0) :
    (qp_nat_inv n hn).val = (1 : Rat) / (n : Rat) := rfl

@[simp] theorem qp_nat_inv_one (h : 1 > 0 := by omega) : qp_nat_inv 1 h = 1 := by
  ext
  simp only [qp_nat_inv_val, Qp.val_one]
  change (1 : Rat) / 1 = 1
  rw [Rat.div_def, Rat.one_mul, Rat.inv_eq_of_mul_eq_one (Rat.one_mul 1)]

/-- Total `1 / n` helper returning `1` when `n = 0` so `Timeless`/`Persistent` synthesize cleanly. -/
def qp_nat_inv_default (n : Nat) : Qp :=
  if h : n > 0 then qp_nat_inv n h else 1

@[simp] theorem qp_nat_inv_default_pos (n : Nat) (hn : n > 0) :
    qp_nat_inv_default n = qp_nat_inv n hn :=
  dite_eq_left_of_eq_true (eq_true hn)

/-- Multiply a `Qp` by a positive natural `n > 0`. -/
def qpMulNat (n : Nat) (_hn : n > 0) (k : Qp) : Qp :=
  ⟨(n : Rat) * k.val, Rat.mul_pos (by exact_mod_cast _hn) k.2⟩

@[simp] theorem qpMulNat_val (n : Nat) (hn : n > 0) (k : Qp) :
    (qpMulNat n hn k).val = (n : Rat) * k.val := rfl

theorem qpMulNat_one (h : 1 > 0 := by omega) (k : Qp) : qpMulNat 1 h k = k := by
  ext; simp

theorem qpMulNat_succ (n : Nat) (hn : n > 0) (k : Qp) :
    qpMulNat (n + 1) (Nat.succ_pos n) k = k + qpMulNat n hn k := by
  ext
  simp only [qpMulNat_val, Qp.val_add]
  have hcast : ((n + 1 : Nat) : Rat) = 1 + (n : Rat) := by
    rw [show n + 1 = 1 + n from Nat.add_comm n 1]
    exact Rat.natCast_add 1 n
  rw [hcast, Rat.add_mul, Rat.one_mul]

theorem qpMulNat_mul (n : Nat) (hn : n > 0) (q k : Qp) :
    q * qpMulNat n hn k = qpMulNat n hn (q * k) := by
  ext
  simp only [qp_val_mul, qpMulNat_val]
  rw [← Rat.mul_assoc, Rat.mul_comm q.val (n : Rat), Rat.mul_assoc]

theorem qpMulNat_qp_nat_inv (n : Nat) (hn : n > 0) :
    qpMulNat n hn (qp_nat_inv n hn) = 1 := by
  ext
  simp only [qpMulNat_val, qp_nat_inv_val, Qp.val_one]
  have hne : (n : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [Rat.mul_div_cancel_left hne]

/-- Scale a `DFrac` proportionally by `k : Qp`. -/
def scaleDFrac (dq : DFrac) (k : Qp) : DFrac :=
  match dq with
  | .own q => .own (q * k)
  | .discard => .discard
  | .ownDiscard q => .ownDiscard (q * k)

@[simp] theorem scaleDFrac_own (q k : Qp) : scaleDFrac (.own q) k = .own (q * k) := rfl
@[simp] theorem scaleDFrac_discard (k : Qp) : scaleDFrac .discard k = .discard := rfl
@[simp] theorem scaleDFrac_ownDiscard (q k : Qp) :
    scaleDFrac (.ownDiscard q) k = .ownDiscard (q * k) := rfl

theorem scaleDFrac_op (dq1 dq2 : DFrac) (k : Qp) :
    scaleDFrac (dq1 • dq2) k = scaleDFrac dq1 k • scaleDFrac dq2 k := by
  cases dq1 <;> cases dq2 <;>
    simp [scaleDFrac, ORA.op, DFrac.op, qp_add_mul]

theorem scaleDFrac_add_right (dq : DFrac) (k1 k2 : Qp) :
    scaleDFrac dq (k1 + k2) = scaleDFrac dq k1 • scaleDFrac dq k2 := by
  cases dq <;>
    simp [scaleDFrac, ORA.op, DFrac.op, qp_mul_add]

theorem scaleDFrac_own_add (q1 q2 k : Qp) :
    scaleDFrac (.own (q1 + q2)) k = scaleDFrac (.own q1) k • scaleDFrac (.own q2) k :=
  scaleDFrac_op (.own q1) (.own q2) k

theorem scaleDFrac_one (dq : DFrac) : scaleDFrac dq 1 = dq := by
  cases dq <;> simp [scaleDFrac, qp_mul_one]

theorem scaleDFrac_mul (dq : DFrac) (k1 k2 : Qp) :
    scaleDFrac (scaleDFrac dq k1) k2 = scaleDFrac dq (k1 * k2) := by
  cases dq <;> simp [scaleDFrac, qp_mul_assoc]

theorem scaleDFrac_ownDiscard_eq_op (q k : Qp) :
    scaleDFrac (.ownDiscard q) k = scaleDFrac (.own q) k • (.discard : DFrac) := rfl

end QpScaleHelpers

section LivePointsTo

variable {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]

private theorem alloc_slice_pts_cons_eq (id : AllocId) (off : Offset) (dq : DFrac)
    (b : ByteVal) (bs : List ByteVal) :
    (alloc_slice_pts (T := T) id off dq (b :: bs) : IProp GF) =
      iprop(byte_pts (T := T) id off dq b ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + 1⟩ dq bs) := rfl

theorem alloc_alive_op_iff (id : AllocId) (kind : AllocationKind) (sz : Size)
    (dq1 dq2 : DFrac) :
    alloc_alive (T := T) id kind sz (dq1 • dq2) ⊣⊢@{IProp GF}
      alloc_alive (T := T) id kind sz dq1 ∗ alloc_alive (T := T) id kind sz dq2 := by
  refine .trans ?_ iOwn_op
  unfold alloc_alive ghost_map_elem
  refine BIBase.BiEntails.of_eq (congrArg (iOwn (E := GhostMapG.elem) G.freeName) ?_)
  rw [← HeapView.frag_op_eqv, Agree.idemp]

theorem byte_pts_op_iff (id : AllocId) (off : Offset) (dq1 dq2 : DFrac) (b : ByteVal) :
    byte_pts (T := T) id off (dq1 • dq2) b ⊣⊢@{IProp GF}
      byte_pts (T := T) id off dq1 b ∗ byte_pts (T := T) id off dq2 b := by
  refine .trans ?_ iOwn_op
  unfold byte_pts ghost_map_elem
  refine BIBase.BiEntails.of_eq (congrArg (iOwn (E := GhostMapG.elem) G.bytesName) ?_)
  rw [← HeapView.frag_op_eqv, Agree.idemp]

/-- Proportional splitting and recombination of `alloc_alive` across `n > 0` identical copies. -/
theorem alloc_alive_replicate_iff (id : AllocId) (kind : AllocationKind) (sz : Size)
    (dq : DFrac) (k : Qp) :
    ∀ (n : Nat) (hn : n > 0),
      alloc_alive (T := T) id kind sz (scaleDFrac dq (qpMulNat n hn k)) ⊣⊢@{IProp GF}
        [∗list] _x ∈ List.replicate n (), alloc_alive (T := T) id kind sz (scaleDFrac dq k)
  | 0, hn => absurd hn (Nat.lt_irrefl 0)
  | 1, _ => by
    rw [List.replicate_one, qpMulNat_one]
    exact (BigSepL.bigSepL_singleton (PROP := IProp GF)
      (Φ := fun _ _ => alloc_alive (T := T) id kind sz (scaleDFrac dq k))).symm
  | n + 2, _ => by
    have hn1 : n + 1 > 0 := Nat.succ_pos n
    have ih := alloc_alive_replicate_iff id kind sz dq k (n + 1) hn1
    rw [qpMulNat_succ (n + 1) hn1 k, scaleDFrac_add_right, List.replicate_succ]
    refine (alloc_alive_op_iff (T := T) id kind sz (scaleDFrac dq k)
      (scaleDFrac dq (qpMulNat (n + 1) hn1 k))).trans ?_
    refine .trans ?_ BigSepL.bigSepL_cons.symm
    isplit
    · iintro ⟨H1, H2⟩; isplitl [H1]; · iexact H1
      iapply ih.mp; iexact H2
    · iintro ⟨H1, H2⟩; isplitl [H1]; · iexact H1
      iapply ih.mpr; iexact H2

/-- Lossless proportional splitting and recombination of `alloc_alive` into `n > 0` equal shares `1/n`. -/
theorem alloc_alive_split_n (id : AllocId) (kind : AllocationKind) (sz : Size)
    (dq : DFrac) (n : Nat) (hn : n > 0) :
    alloc_alive (T := T) id kind sz dq ⊣⊢@{IProp GF}
      [∗list] _x ∈ List.replicate n (),
        alloc_alive (T := T) id kind sz (scaleDFrac dq (qp_nat_inv n hn)) := by
  have h := alloc_alive_replicate_iff (T := T) (GF := GF) id kind sz dq (qp_nat_inv n hn) n hn
  rw [qpMulNat_qp_nat_inv n hn, scaleDFrac_one] at h
  exact h

/-! ### Live Byte & Slice Points-To (`live_byte_pts`, `live_slice_pts`) -/

/-- Live byte points-to: bundles `alloc_info`, `byte_pts`, and a proportional `1 / alloc_sz`
    share of `alloc_alive` (requiring `alloc_sz.bytesNat > 0`). -/
def live_byte_pts (T : Type) {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac) (b : ByteVal) : IProp GF :=
  iprop(∃ kind, ∃ baseAddr, ∃ sz, ∃ al,
    ⌜sz.bytesNat > 0⌝ ∗
    alloc_info (T := T) id kind baseAddr sz al ∗
    byte_pts (T := T) id off dq b ∗
    alloc_alive (T := T) id kind sz (scaleDFrac dq (qp_nat_inv_default sz.bytesNat)))

instance instTimelessLiveBytePts (id : AllocId) (off : Offset) (dq : DFrac) (b : ByteVal) :
    Timeless (PROP := IProp GF) (live_byte_pts (T := T) id off dq b) := by
  unfold live_byte_pts; infer_instance

instance instPersistentLiveBytePts (id : AllocId) (off : Offset) (b : ByteVal) :
    Persistent (PROP := IProp GF) (live_byte_pts (T := T) id off .discard b) := by
  unfold live_byte_pts
  simp only [scaleDFrac_discard]
  infer_instance

theorem live_byte_pts_split_dfrac (id : AllocId) (off : Offset) (dq1 dq2 : DFrac) (b : ByteVal) :
    live_byte_pts (T := T) id off (dq1 • dq2) b ⊣⊢@{IProp GF}
      live_byte_pts (T := T) id off dq1 b ∗ live_byte_pts (T := T) id off dq2 b := by
  unfold live_byte_pts
  isplit
  · iintro ⟨%k, %ba, %sz, %al, %hpos, #Hi, Hb, Hal⟩
    ihave ⟨Hb1, Hb2⟩ := (byte_pts_op_iff (T := T) id off dq1 dq2 b).mp $$ Hb
    rw [scaleDFrac_op]
    ihave ⟨Hal1, Hal2⟩ := (alloc_alive_op_iff (T := T) id k sz
      (scaleDFrac dq1 (qp_nat_inv_default sz.bytesNat))
      (scaleDFrac dq2 (qp_nat_inv_default sz.bytesNat))).mp $$ Hal
    isplitl [Hb1 Hal1]
    · iexists k, ba, sz, al
      isplitr; · ipureintro; exact hpos
      iframe Hi Hb1 Hal1
    · iexists k, ba, sz, al
      isplitr; · ipureintro; exact hpos
      iframe Hi Hb2 Hal2
  · iintro ⟨⟨%k1, %ba1, %sz1, %al1, %hpos1, #Hi1, Hb1, Hal1⟩,
      ⟨%k2, %ba2, %sz2, %al2, _, #Hi2, Hb2, Hal2⟩⟩
    ihave %heq := alloc_info_agree (T := T) id k1 k2 ba1 ba2 sz1 sz2 al1 al2 $$ Hi1 Hi2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    iexists k1, ba1, sz1, al1
    isplitr; · ipureintro; exact hpos1
    isplitr; · iexact Hi1
    isplitl [Hb1 Hb2]
    · iapply (byte_pts_op_iff (T := T) id off dq1 dq2 b).mpr; iframe Hb1 Hb2
    · rw [scaleDFrac_op]
      iapply (alloc_alive_op_iff (T := T) id k1 sz1
        (scaleDFrac dq1 (qp_nat_inv_default sz1.bytesNat))
        (scaleDFrac dq2 (qp_nat_inv_default sz1.bytesNat))).mpr
      iframe Hal1 Hal2

theorem live_byte_pts_split (id : AllocId) (off : Offset) (q1 q2 : Qp) (b : ByteVal) :
    live_byte_pts (T := T) id off (.own (q1 + q2)) b ⊣⊢@{IProp GF}
      live_byte_pts (T := T) id off (.own q1) b ∗
      live_byte_pts (T := T) id off (.own q2) b :=
  live_byte_pts_split_dfrac id off (.own q1) (.own q2) b

theorem live_byte_pts_combine (id : AllocId) (off : Offset) (dq1 dq2 : DFrac) (b1 b2 : ByteVal) :
    ⊢@{IProp GF} live_byte_pts (T := T) id off dq1 b1 -∗
      live_byte_pts (T := T) id off dq2 b2 -∗
      live_byte_pts (T := T) id off (dq1 • dq2) b1 ∗ ⌜b1 = b2⌝ := by
  unfold live_byte_pts
  iintro ⟨%k1, %ba1, %sz1, %al1, %hpos1, #Hi1, Hb1, Hal1⟩
    ⟨%k2, %ba2, %sz2, %al2, _, #Hi2, Hb2, Hal2⟩
  ihave %heq := alloc_info_agree (T := T) id k1 k2 ba1 ba2 sz1 sz2 al1 al2 $$ Hi1 Hi2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  icombine Hb1 Hb2 gives ⟨%_, %hbeq⟩
  subst hbeq
  icombine Hb1 Hb2 as Hb
  isplitl [Hb Hal1 Hal2]
  · iexists k1, ba1, sz1, al1
    isplitr; · ipureintro; exact hpos1
    isplitr; · iexact Hi1
    isplitl [Hb]; · iexact Hb
    rw [scaleDFrac_op]
    iapply (alloc_alive_op_iff (T := T) id k1 sz1
      (scaleDFrac dq1 (qp_nat_inv_default sz1.bytesNat))
      (scaleDFrac dq2 (qp_nat_inv_default sz1.bytesNat))).mpr
    iframe Hal1 Hal2
  · ipureintro; rfl

theorem live_byte_pts_agree (id : AllocId) (off : Offset) (dq1 dq2 : DFrac) (b1 b2 : ByteVal) :
    ⊢@{IProp GF} live_byte_pts (T := T) id off dq1 b1 -∗
      live_byte_pts (T := T) id off dq2 b2 -∗ ⌜b1 = b2⌝ := by
  iintro H1 H2
  icases live_byte_pts_combine id off dq1 dq2 b1 b2 $$ H1 H2 with ⟨_, $⟩

theorem live_byte_pts_persist (id : AllocId) (off : Offset) (dq : DFrac) (b : ByteVal) :
    ⊢@{IProp GF} live_byte_pts (T := T) id off dq b ==∗
      live_byte_pts (T := T) id off .discard b := by
  unfold live_byte_pts
  iintro ⟨%k, %ba, %sz, %al, %hpos, #Hi, Hb, Hal⟩
  imod byte_pts_persist (T := T) id off dq b $$ Hb with Hb'
  imod alloc_alive_persist (T := T) id k sz (scaleDFrac dq (qp_nat_inv_default sz.bytesNat)) $$ Hal with Hal'
  imodintro
  iexists k, ba, sz, al
  isplitr; · ipureintro; exact hpos
  rw [scaleDFrac_discard]
  iframe Hi Hb' Hal'

/-- Live byte-slice points-to: each byte `b` in `bs` carries `live_byte_pts`
    with a `1 / alloc_sz` proportional share of `alloc_alive`. -/
def live_slice_pts (T : Type) {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal) : IProp GF :=
  iprop([∗list] i ↦ b ∈ bs, live_byte_pts (T := T) id ⟨off.bytesNat + i⟩ dq b)

instance instTimelessLiveSlicePts (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal) :
    Timeless (PROP := IProp GF) (live_slice_pts (T := T) id off dq bs) := by
  unfold live_slice_pts; infer_instance

instance instPersistentLiveSlicePts (id : AllocId) (off : Offset) (bs : List ByteVal) :
    Persistent (PROP := IProp GF) (live_slice_pts (T := T) id off .discard bs) := by
  unfold live_slice_pts; infer_instance

theorem live_slice_pts_nil (id : AllocId) (off : Offset) (dq : DFrac) :
    live_slice_pts (T := T) id off dq [] ⊣⊢@{IProp GF} emp := by
  unfold live_slice_pts
  exact BigSepL.bigSepL_nil

theorem live_slice_pts_cons (id : AllocId) (off : Offset) (dq : DFrac) (b : ByteVal)
    (bs : List ByteVal) :
    live_slice_pts (T := T) id off dq (b :: bs) ⊣⊢@{IProp GF}
      live_byte_pts (T := T) id off dq b ∗
      live_slice_pts (T := T) id ⟨off.bytesNat + 1⟩ dq bs := by
  unfold live_slice_pts
  refine BigSepL.bigSepL_cons.trans ?_
  have h0 : ({ raw := off.bytesNat + 0 } : Offset) = off := by cases off; rfl
  rw [h0]
  have htl : ([∗list] i ↦ x ∈ bs, live_byte_pts (T := T) (GF := GF) id ⟨off.bytesNat + (i + 1)⟩ dq x) =
      ([∗list] i ↦ x ∈ bs, live_byte_pts (T := T) (GF := GF) id
        ⟨({ raw := off.bytesNat + 1 } : Offset).bytesNat + i⟩ dq x) := by
    refine BigSepL.bigSepL_eq_of_forall_eq fun {k x} => ?_
    congr 1; simp [Size.bytesNat]; omega
  rw [htl]
  exact .rfl

theorem live_slice_pts_append (id : AllocId) (off : Offset) (dq : DFrac)
    (bs1 bs2 : List ByteVal) :
    live_slice_pts (T := T) id off dq (bs1 ++ bs2) ⊣⊢@{IProp GF}
      live_slice_pts (T := T) id off dq bs1 ∗
      live_slice_pts (T := T) id ⟨off.bytesNat + bs1.length⟩ dq bs2 := by
  unfold live_slice_pts
  refine BigSepL.bigSepL_append.trans ?_
  have htl : ([∗list] k ↦ x ∈ bs2, live_byte_pts (T := T) (GF := GF) id ⟨off.bytesNat + (k + bs1.length)⟩ dq x) =
      ([∗list] k ↦ x ∈ bs2, live_byte_pts (T := T) (GF := GF) id
        ⟨({ raw := off.bytesNat + bs1.length } : Offset).bytesNat + k⟩ dq x) := by
    refine BigSepL.bigSepL_eq_of_forall_eq fun {k x} => ?_
    congr 1; simp [Size.bytesNat]; omega
  rw [htl]
  exact .rfl

theorem live_slice_pts_split_dfrac (id : AllocId) (off : Offset) (dq1 dq2 : DFrac)
    (bs : List ByteVal) :
    live_slice_pts (T := T) id off (dq1 • dq2) bs ⊣⊢@{IProp GF}
      live_slice_pts (T := T) id off dq1 bs ∗
      live_slice_pts (T := T) id off dq2 bs := by
  induction bs generalizing off with
  | nil =>
    isplit
    · iintro _; isplitl [] <;> (iapply (live_slice_pts_nil id off _).mpr; itrivial)
    · iintro ⟨_, _⟩; iapply (live_slice_pts_nil id off _).mpr; itrivial
  | cons b bs ih =>
    have ih' := ih ⟨off.bytesNat + 1⟩
    have hb := live_byte_pts_split_dfrac (T := T) (GF := GF) id off dq1 dq2 b
    isplit
    · iintro H
      icases (live_slice_pts_cons id off (dq1 • dq2) b bs).mp $$ H with ⟨Hb, Hbs⟩
      icases hb.mp $$ Hb with ⟨Hb1, Hb2⟩
      icases ih'.mp $$ Hbs with ⟨Hbs1, Hbs2⟩
      isplitl [Hb1 Hbs1]
      · iapply (live_slice_pts_cons id off dq1 b bs).mpr; iframe Hb1 Hbs1
      · iapply (live_slice_pts_cons id off dq2 b bs).mpr; iframe Hb2 Hbs2
    · iintro ⟨H1, H2⟩
      icases (live_slice_pts_cons id off dq1 b bs).mp $$ H1 with ⟨Hb1, Hbs1⟩
      icases (live_slice_pts_cons id off dq2 b bs).mp $$ H2 with ⟨Hb2, Hbs2⟩
      iapply (live_slice_pts_cons id off (dq1 • dq2) b bs).mpr
      isplitl [Hb1 Hb2]
      · iapply hb.mpr; iframe Hb1 Hb2
      · iapply ih'.mpr; iframe Hbs1 Hbs2

theorem live_slice_pts_split (id : AllocId) (off : Offset) (q1 q2 : Qp) (bs : List ByteVal) :
    live_slice_pts (T := T) id off (.own (q1 + q2)) bs ⊣⊢@{IProp GF}
      live_slice_pts (T := T) id off (.own q1) bs ∗
      live_slice_pts (T := T) id off (.own q2) bs :=
  live_slice_pts_split_dfrac id off (.own q1) (.own q2) bs

theorem live_slice_pts_combine (id : AllocId) (off : Offset) (dq1 dq2 : DFrac)
    (bs1 bs2 : List ByteVal) (hlen : bs1.length = bs2.length) :
    ⊢@{IProp GF} live_slice_pts (T := T) id off dq1 bs1 -∗
      live_slice_pts (T := T) id off dq2 bs2 -∗
      live_slice_pts (T := T) id off (dq1 • dq2) bs1 ∗ ⌜bs1 = bs2⌝ := by
  induction bs1 generalizing off bs2 with
  | nil =>
    cases bs2 with
    | nil =>
      iintro _ _
      isplitr
      · iapply (live_slice_pts_nil id off (dq1 • dq2)).mpr; itrivial
      · ipureintro; rfl
    | cons _ _ => simp at hlen
  | cons b1 bs1 ih =>
    cases bs2 with
    | nil => simp at hlen
    | cons b2 bs2 =>
      iintro H1 H2
      icases (live_slice_pts_cons id off dq1 b1 bs1).mp $$ H1 with ⟨Hb1, Hbs1⟩
      icases (live_slice_pts_cons id off dq2 b2 bs2).mp $$ H2 with ⟨Hb2, Hbs2⟩
      ihave ⟨Hb, %hbeq⟩ := live_byte_pts_combine id off dq1 dq2 b1 b2 $$ Hb1 Hb2
      ihave ⟨Hbs, %hbseq⟩ := ih ⟨off.bytesNat + 1⟩ bs2 (by simpa using hlen) $$ Hbs1 Hbs2
      subst hbeq; subst hbseq
      isplitl [Hb Hbs]
      · iapply (live_slice_pts_cons id off (dq1 • dq2) b1 bs1).mpr; iframe Hb Hbs
      · ipureintro; rfl

theorem live_slice_pts_agree (id : AllocId) (off : Offset) (dq1 dq2 : DFrac)
    (bs1 bs2 : List ByteVal) (hlen : bs1.length = bs2.length) :
    ⊢@{IProp GF} live_slice_pts (T := T) id off dq1 bs1 -∗
      live_slice_pts (T := T) id off dq2 bs2 -∗ ⌜bs1 = bs2⌝ := by
  iintro H1 H2
  icases live_slice_pts_combine id off dq1 dq2 bs1 bs2 hlen $$ H1 H2 with ⟨_, $⟩

theorem live_slice_pts_persist (id : AllocId) (off : Offset) (dq : DFrac)
    (bs : List ByteVal) :
    ⊢@{IProp GF} live_slice_pts (T := T) id off dq bs ==∗
      live_slice_pts (T := T) id off .discard bs := by
  induction bs generalizing off with
  | nil =>
    iintro _
    imodintro
    iapply (live_slice_pts_nil id off .discard).mpr
    itrivial
  | cons b bs ih =>
    iintro H
    icases (live_slice_pts_cons id off dq b bs).mp $$ H with ⟨Hb, Hbs⟩
    imod live_byte_pts_persist id off dq b $$ Hb with Hb'
    imod ih ⟨off.bytesNat + 1⟩ $$ Hbs with Hbs'
    imodintro
    iapply (live_slice_pts_cons id off .discard b bs).mpr
    iframe Hb' Hbs'

private theorem bigSepL_const_iff_replicate {P : IProp GF} :
    ∀ (bs : List ByteVal),
      ([∗list] _x ∈ bs, P) ⊣⊢@{IProp GF} [∗list] _x ∈ List.replicate bs.length (), P
  | [] => .rfl
  | _ :: bs => by
    rw [List.length_cons, List.replicate_succ]
    refine BigSepL.bigSepL_cons.trans ?_
    refine .trans ?_ BigSepL.bigSepL_cons.symm
    isplit
    · iintro ⟨H1, H2⟩; isplitl [H1]; · iexact H1
      iapply (bigSepL_const_iff_replicate bs).mp; iexact H2
    · iintro ⟨H1, H2⟩; isplitl [H1]; · iexact H1
      iapply (bigSepL_const_iff_replicate bs).mpr; iexact H2

private theorem live_slice_pts_split_given_info (id : AllocId) (off : Offset) (dq : DFrac)
    (kind : AllocationKind) (baseAddr : Address) (sz : Size) (al : Align) (hsz : sz.bytesNat > 0) :
    ∀ (bs : List ByteVal),
      ⊢@{IProp GF} alloc_info (T := T) id kind baseAddr sz al -∗
        live_slice_pts (T := T) id off dq bs -∗
        alloc_slice_pts (T := T) id off dq bs ∗
          [∗list] _x ∈ bs, alloc_alive (T := T) id kind sz (scaleDFrac dq (qp_nat_inv sz.bytesNat hsz))
  | [] => by
    iintro _ _
    unfold alloc_slice_pts
    isplitr; · itrivial
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
    itrivial
  | b :: bs => by
    iintro #Hinfo Hsl
    icases (live_slice_pts_cons id off dq b bs).mp $$ Hsl with ⟨Hb, Hrest⟩
    iunfold live_byte_pts at Hb
    icases Hb with ⟨%k', %ba', %sz', %al', %hsz', #Hi', Hb_raw, Hal'⟩
    ihave %heq := alloc_info_agree (T := T) id kind k' baseAddr ba' sz sz' al al' $$ Hinfo Hi'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    ihave ⟨Hsl_rest, Hal_rest⟩ :=
      live_slice_pts_split_given_info id ⟨off.bytesNat + 1⟩ dq kind baseAddr sz al hsz bs $$
        Hinfo Hrest
    isplitl [Hb_raw Hsl_rest]
    · rw [alloc_slice_pts_cons_eq]; iframe Hb_raw Hsl_rest
    · iapply BigSepL.bigSepL_cons.mpr
      rw [← qp_nat_inv_default_pos sz.bytesNat hsz]
      iframe Hal' Hal_rest

private theorem live_slice_pts_combine_given_info (id : AllocId) (off : Offset) (dq : DFrac)
    (kind : AllocationKind) (baseAddr : Address) (sz : Size) (al : Align) (hsz : sz.bytesNat > 0) :
    ∀ (bs : List ByteVal),
      ⊢@{IProp GF} alloc_info (T := T) id kind baseAddr sz al -∗
        alloc_slice_pts (T := T) id off dq bs -∗
        ([∗list] _x ∈ bs, alloc_alive (T := T) id kind sz (scaleDFrac dq (qp_nat_inv sz.bytesNat hsz))) -∗
        live_slice_pts (T := T) id off dq bs
  | [] => by
    iintro _ _ _
    iapply (live_slice_pts_nil id off dq).mpr
    itrivial
  | b :: bs => by
    iintro #Hinfo Hslice Hal
    iunfold alloc_slice_pts at Hslice
    icases Hslice with ⟨Hb_raw, Hsl_rest⟩
    icases BigSepL.bigSepL_cons.mp $$ Hal with ⟨Hal0, Hal_rest⟩
    ihave Hrest :=
      live_slice_pts_combine_given_info id ⟨off.bytesNat + 1⟩ dq kind baseAddr sz al hsz bs $$
        Hinfo Hsl_rest Hal_rest
    iapply (live_slice_pts_cons id off dq b bs).mpr
    isplitr [Hrest]
    · unfold live_byte_pts
      iexists kind, baseAddr, sz, al
      isplitr; · ipureintro; exact hsz
      rw [qp_nat_inv_default_pos sz.bytesNat hsz]
      iframe Hinfo Hb_raw Hal0
    · iexact Hrest

/-- Split/recombine a non-empty `live_slice_pts` into raw `alloc_slice_pts` + proportional `alloc_alive`
    (e.g., so `UnsafeCell` keeps 100% of `alloc_alive` outside `P_pcell`). -/
theorem live_slice_pts_to_raw_and_alive (id : AllocId) (off : Offset) (dq : DFrac)
    (bs : List ByteVal) (hlen : bs.length > 0) :
    live_slice_pts (T := T) id off dq bs ⊣⊢@{IProp GF}
      ∃ kind, ∃ baseAddr, ∃ sz, ∃ al,
        ⌜sz.bytesNat > 0⌝ ∗
        alloc_info (T := T) id kind baseAddr sz al ∗
        alloc_slice_pts (T := T) id off dq bs ∗
        alloc_alive (T := T) id kind sz
          (scaleDFrac dq (qpMulNat bs.length hlen (qp_nat_inv_default sz.bytesNat))) := by
  cases bs with
  | nil => simp at hlen
  | cons b0 rest =>
    isplit
    · iintro Hsl
      icases (live_slice_pts_cons id off dq b0 rest).mp $$ Hsl with ⟨Hb0, Hrest⟩
      iunfold live_byte_pts at Hb0
      icases Hb0 with ⟨%k, %ba, %sz, %al, %hsz, #Hi, Hb0_raw, Hal0⟩
      ihave ⟨Hsl_rest, Hal_rest⟩ :=
        live_slice_pts_split_given_info id ⟨off.bytesNat + 1⟩ dq k ba sz al hsz rest $$
          Hi Hrest
      ihave Hslice : alloc_slice_pts (T := T) id off dq (b0 :: rest) $$ [Hb0_raw Hsl_rest]
      · rw [alloc_slice_pts_cons_eq]; iframe Hb0_raw Hsl_rest
      ihave Hal_list : ([∗list] _x ∈ (b0 :: rest),
          alloc_alive (T := T) id k sz (scaleDFrac dq (qp_nat_inv sz.bytesNat hsz))) $$ [Hal0 Hal_rest]
      · iapply BigSepL.bigSepL_cons.mpr
        rw [← qp_nat_inv_default_pos sz.bytesNat hsz]
        iframe Hal0 Hal_rest
      ihave Hal_rep := (bigSepL_const_iff_replicate (b0 :: rest)).mp $$ Hal_list
      ihave Hal_comb := (alloc_alive_replicate_iff (T := T) id k sz dq
        (qp_nat_inv sz.bytesNat hsz) (b0 :: rest).length hlen).mpr $$ Hal_rep
      iexists k, ba, sz, al
      isplitr; · ipureintro; exact hsz
      rw [qp_nat_inv_default_pos sz.bytesNat hsz]
      iframe Hi Hslice Hal_comb
    · iintro ⟨%k, %ba, %sz, %al, %hsz, #Hi, Hslice, Hal_comb⟩
      ihave Hal_rep : ([∗list] _x ∈ List.replicate (b0 :: rest).length (),
          alloc_alive (T := T) id k sz (scaleDFrac dq (qp_nat_inv sz.bytesNat hsz))) $$ [Hal_comb]
      · iapply (alloc_alive_replicate_iff (T := T) id k sz dq
          (qp_nat_inv sz.bytesNat hsz) (b0 :: rest).length hlen).mp
        rw [← qp_nat_inv_default_pos sz.bytesNat hsz]
        iexact Hal_comb
      ihave Hal_list := (bigSepL_const_iff_replicate (b0 :: rest)).mpr $$ Hal_rep
      iapply live_slice_pts_combine_given_info id off dq k ba sz al hsz (b0 :: rest) $$
        Hi Hslice Hal_list

/-- Whole-allocation equivalence: `alloc_info ∗ alloc_alive dq ∗ alloc_slice_pts id 0 dq bs`
    is equivalent to `alloc_info ∗ live_slice_pts id 0 dq bs` when `bs.length = sz.bytesNat > 0`. -/
theorem live_slice_pts_of_whole_alloc (id : AllocId) (kind : AllocationKind)
    (baseAddr : Address) (sz : Size) (al : Align) (dq : DFrac) (bs : List ByteVal)
    (hlen : bs.length = sz.bytesNat) (hpos : sz.bytesNat > 0) :
    alloc_info (T := T) id kind baseAddr sz al ∗
      alloc_alive (T := T) id kind sz dq ∗
      alloc_slice_pts (T := T) id Size.ZERO dq bs ⊣⊢@{IProp GF}
    alloc_info (T := T) id kind baseAddr sz al ∗
      live_slice_pts (T := T) id Size.ZERO dq bs := by
  have hlen_pos : bs.length > 0 := hlen ▸ hpos
  isplit
  · iintro ⟨#Hi, Hal, Hsl⟩
    isplitr; · iexact Hi
    iapply (live_slice_pts_to_raw_and_alive id Size.ZERO dq bs hlen_pos).mpr
    iexists kind, baseAddr, sz, al
    isplitr; · ipureintro; exact hpos
    isplitr; · iexact Hi
    isplitl [Hsl]; · iexact Hsl
    rw [qp_nat_inv_default_pos sz.bytesNat hpos]
    have hq : qpMulNat bs.length hlen_pos (qp_nat_inv sz.bytesNat hpos) = 1 := by
      have heq : qpMulNat bs.length hlen_pos (qp_nat_inv sz.bytesNat hpos) =
          qpMulNat sz.bytesNat hpos (qp_nat_inv sz.bytesNat hpos) := by
        ext; simp [qpMulNat_val, hlen]
      rw [heq, qpMulNat_qp_nat_inv]
    rw [hq, scaleDFrac_one]
    iexact Hal
  · iintro ⟨#Hi, Hlive⟩
    icases (live_slice_pts_to_raw_and_alive id Size.ZERO dq bs hlen_pos).mp $$ Hlive with
      ⟨%k', %ba', %sz', %al', %hsz', #Hi', Hsl, Hal⟩
    ihave %heq := alloc_info_agree (T := T) id kind k' baseAddr ba' sz sz' al al' $$ Hi Hi'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hq : qpMulNat bs.length hlen_pos (qp_nat_inv_default sz.bytesNat) = 1 := by
      rw [qp_nat_inv_default_pos sz.bytesNat hsz']
      have heq' : qpMulNat bs.length hlen_pos (qp_nat_inv sz.bytesNat hsz') =
          qpMulNat sz.bytesNat hsz' (qp_nat_inv sz.bytesNat hsz') := by
        ext; simp [qpMulNat_val, hlen]
      rw [heq', qpMulNat_qp_nat_inv]
    have hal_eq : scaleDFrac dq (qpMulNat bs.length hlen_pos (qp_nat_inv_default sz.bytesNat)) = dq := by
      rw [hq, scaleDFrac_one]
    isplitr; · iexact Hi
    isplitl [Hal]
    · rw [hal_eq]; iexact Hal
    · iexact Hsl

/-- Accessor extracting `alloc_info` and proportional `alloc_alive` from a non-empty `live_slice_pts`
    (e.g., for `iwp_checkPtrDerefLang_alive`), returning a wand to restore `live_slice_pts`. -/
theorem live_slice_pts_extract_alive (id : AllocId) (off : Offset) (dq : DFrac)
    (bs : List ByteVal) (hlen : bs.length > 0) :
    live_slice_pts (T := T) id off dq bs ⊢@{IProp GF}
      ∃ kind, ∃ baseAddr, ∃ sz, ∃ al,
        ⌜sz.bytesNat > 0⌝ ∗
        alloc_info (T := T) id kind baseAddr sz al ∗
        alloc_alive (T := T) id kind sz
          (scaleDFrac dq (qpMulNat bs.length hlen (qp_nat_inv_default sz.bytesNat))) ∗
        (alloc_alive (T := T) id kind sz
          (scaleDFrac dq (qpMulNat bs.length hlen (qp_nat_inv_default sz.bytesNat))) -∗
          live_slice_pts (T := T) id off dq bs) := by
  iintro Hlive
  icases (live_slice_pts_to_raw_and_alive id off dq bs hlen).mp $$ Hlive with
    ⟨%k, %ba, %sz, %al, %hsz, #Hi, Hsl, Hal⟩
  iexists k, ba, sz, al
  isplitr; · ipureintro; exact hsz
  isplitr; · iexact Hi
  isplitl [Hal]; · iexact Hal
  iintro Hal'
  iapply (live_slice_pts_to_raw_and_alive id off dq bs hlen).mpr
  iexists k, ba, sz, al
  isplitr; · ipureintro; exact hsz
  iframe Hi Hsl Hal'

/-- Forget `alloc_alive` from `live_slice_pts`, leaving raw `alloc_slice_pts`. -/
theorem live_slice_pts_to_raw (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal) :
    live_slice_pts (T := T) id off dq bs ⊢@{IProp GF}
      alloc_slice_pts (T := T) id off dq bs := by
  induction bs generalizing off with
  | nil =>
    iintro _
    unfold alloc_slice_pts; itrivial
  | cons b bs ih =>
    iintro H
    icases (live_slice_pts_cons id off dq b bs).mp $$ H with ⟨Hb, Hrest⟩
    iunfold live_byte_pts at Hb
    icases Hb with ⟨%k, %ba, %sz, %al, _, _, Hb_raw, _⟩
    ihave Hsl := ih ⟨off.bytesNat + 1⟩ $$ Hrest
    rw [alloc_slice_pts_cons_eq]
    iframe Hb_raw Hsl

end LivePointsTo

section LivePlacePointsTo

variable {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]

/-! ### Live Place Points-To (`live_place_pts_raw`, `live_place_pts_uninit`, `live_place_pts`) -/

/-- Live raw place points-to: identical to `place_pts_raw` but using `live_slice_pts` instead of
    `alloc_slice_pts` (automatically reducing to `place_pts_raw` for ZSTs where `bs = []`). -/
def live_place_pts_raw (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (_env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (ty : Ty) : IProp GF :=
  iprop(∃ id, ∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al, ∃ off, ∃ size, ∃ align,
    ⌜p.aligned = true ∧
      p.ptr.thin_pointer.provenance = some (id, ()) ∧
      off.bytes = p.ptr.thin_pointer.addr - base_addr ∧
      ty.layout? T = some (.Sized size align) ∧
      ty.layout T = .ret (.Sized size align) ∧
      align.isAligned p.ptr.thin_pointer.addr = true ∧
      bs.length = size.bytesNat⌝ ∗
    alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
    live_slice_pts (T := T) id off dq bs)

/-- Live uninitialized place points-to. -/
def live_place_pts_uninit (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (ty : Ty) : IProp GF :=
  iprop(∃ bs, live_place_pts_raw T env p dq bs ty)

/-- Live typed place points-to. -/
def live_place_pts (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (v : MrValue) (ty : Ty) : IProp GF :=
  iprop(∃ bs, ⌜OptionT.run (ty.decode T bs) = ITree.ret (some v)⌝ ∗
    live_place_pts_raw T env p dq bs ty ∗ val_valid T env v ty)

instance instTimelessLivePlacePtsRaw (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (bs : SpecList ByteVal) (ty : Ty) :
    Timeless (PROP := IProp GF) (live_place_pts_raw T env p dq bs ty) := by
  unfold live_place_pts_raw; infer_instance

instance instPersistentLivePlacePtsRaw (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (bs : SpecList ByteVal) (ty : Ty) :
    Persistent (PROP := IProp GF) (live_place_pts_raw T env p .discard bs ty) := by
  unfold live_place_pts_raw; infer_instance

instance instTimelessLivePlacePtsUninit (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (ty : Ty) :
    Timeless (PROP := IProp GF) (live_place_pts_uninit T env p dq ty) := by
  unfold live_place_pts_uninit; infer_instance

instance instPersistentLivePlacePtsUninit (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (ty : Ty) :
    Persistent (PROP := IProp GF) (live_place_pts_uninit T env p .discard ty) := by
  unfold live_place_pts_uninit; infer_instance

instance instTimelessLivePlacePts (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (v : MrValue) (ty : Ty) :
    Timeless (PROP := IProp GF) (live_place_pts T env p dq v ty) := by
  unfold live_place_pts; infer_instance

instance instPersistentLivePlacePts (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (v : MrValue) (ty : Ty) :
    Persistent (PROP := IProp GF) (live_place_pts T env p .discard v ty) := by
  unfold live_place_pts; infer_instance

theorem live_place_pts_of_decode (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (v : MrValue) (bs : SpecList ByteVal) (ty : Ty)
    (hdec : OptionT.run (ty.decode T bs) = ITree.ret (some v)) :
    ⊢@{IProp GF} live_place_pts_raw T env p dq bs ty -∗
      val_valid T env v ty -∗
      live_place_pts T env p dq v ty := by
  unfold live_place_pts
  iintro Hraw Hv
  iexists bs
  isplitr; · ipureintro; exact hdec
  iframe Hraw Hv

private instance : LawfulBEq AllocId where
  eq_of_beq {a b} h := by
    cases a with | mk x => cases b with | mk y =>
    change (x == y) = true at h
    simp only [beq_iff_eq] at h; subst h; rfl
  rfl {a} := by cases a with | mk x => change (x == x) = true; simp

theorem live_place_pts_of_encode (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (v : MrValue) (bs : SpecList ByteVal) (ty : Ty)
    (hwf : ty.Wf T env.prog) (henc : ty.encode T v = .ret bs) :
    ⊢@{IProp GF} live_place_pts_raw T env p dq bs ty -∗
      val_valid T env v ty -∗
      live_place_pts T env p dq v ty := by
  iintro Hraw Hv
  ihave ⟨%hval, Hv'⟩ := val_valid_imp_ValueValid T env v ty $$ Hv
  have hdec := _root_.MiniRust.Ty.decode_encode_roundtrip_ret (T := T) (Prov := BasicProvenance Unit)
    env.prog ty v bs hwf hval (by rw [henc]; rfl)
  iapply live_place_pts_of_decode env p dq v bs ty hdec $$ Hraw Hv'

theorem live_place_pts_to_uninit (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (v : MrValue) (ty : Ty) :
    ⊢@{IProp GF} live_place_pts T env p dq v ty -∗
      live_place_pts_uninit T env p dq ty := by
  unfold live_place_pts live_place_pts_uninit
  iintro ⟨%bs, _, Hraw, _⟩
  iexists bs; iexact Hraw

theorem live_place_pts_decode (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (v : MrValue) (ty : Ty) :
    ⊢@{IProp GF} live_place_pts T env p dq v ty -∗
      ∃ bs, ⌜OptionT.run (ty.decode T bs) = ITree.ret (some v)⌝ ∗
        live_place_pts_raw T env p dq bs ty ∗ val_valid T env v ty := by
  unfold live_place_pts
  iintro ⟨%bs, %hdec, Hraw, Hv⟩
  iexists bs
  isplitr; · ipureintro; exact hdec
  iframe Hraw Hv

theorem live_place_pts_raw_split_dfrac (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (bs : SpecList ByteVal) (ty : Ty) :
    live_place_pts_raw T env p (dq1 • dq2) bs ty ⊣⊢@{IProp GF}
      live_place_pts_raw T env p dq1 bs ty ∗ live_place_pts_raw T env p dq2 bs ty := by
  unfold live_place_pts_raw
  isplit
  · iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hinfo, Hslice⟩
    ihave ⟨Hs1, Hs2⟩ := (live_slice_pts_split_dfrac id off dq1 dq2 bs).mp $$ Hslice
    isplitl [Hs1]
    · iexists id, kind, ba, asz, aal, off, sz, al
      isplitr; · ipureintro; exact hp
      iframe Hinfo Hs1
    · iexists id, kind, ba, asz, aal, off, sz, al
      isplitr; · ipureintro; exact hp
      iframe Hinfo Hs2
  · iintro ⟨H1, H2⟩
    icases H1 with ⟨%id1, %k1, %ba1, %asz1, %aal1, %off1, %sz1, %al1, %hp1, #Hi1, Hs1⟩
    icases H2 with ⟨%id2, %k2, %ba2, %asz2, %aal2, %off2, %sz2, %al2, %hp2, #Hi2, Hs2⟩
    have hid : id1 = id2 := by
      have h1 := hp1.2.1; have h2 := hp2.2.1; rw [h1] at h2; cases h2; rfl
    subst hid
    ihave %hieq := alloc_info_agree (T := T) id1 k1 k2 ba1 ba2 asz1 asz2 aal1 aal2 $$ Hi1 Hi2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hieq
    have hoff : off1 = off2 := by
      have h1 : off1.bytes = p.ptr.thin_pointer.addr - ba1 := hp1.2.2.1
      have h2 : off2.bytes = p.ptr.thin_pointer.addr - ba1 := hp2.2.2.1
      cases off1 with | mk r1 => cases off2 with | mk r2 =>
      change (r1 : Int) = p.ptr.thin_pointer.addr - ba1 at h1
      change (r2 : Int) = p.ptr.thin_pointer.addr - ba1 at h2
      congr; omega
    subst hoff
    iexists id1, k1, ba1, asz1, aal1, off1, sz1, al1
    isplitr; · ipureintro; exact hp1
    isplitr; · iexact Hi1
    iapply (live_slice_pts_split_dfrac id1 off1 dq1 dq2 bs).mpr
    iframe Hs1 Hs2

theorem live_place_pts_raw_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (q1 q2 : Qp)
    (bs : SpecList ByteVal) (ty : Ty) :
    live_place_pts_raw T env p (.own (q1 + q2)) bs ty ⊣⊢@{IProp GF}
      live_place_pts_raw T env p (.own q1) bs ty ∗
      live_place_pts_raw T env p (.own q2) bs ty :=
  live_place_pts_raw_split_dfrac env p (.own q1) (.own q2) bs ty

theorem live_place_pts_raw_combine (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (bs1 bs2 : SpecList ByteVal) (ty : Ty) :
    ⊢@{IProp GF} live_place_pts_raw T env p dq1 bs1 ty -∗
      live_place_pts_raw T env p dq2 bs2 ty -∗
      live_place_pts_raw T env p (dq1 • dq2) bs1 ty ∗ ⌜bs1 = bs2⌝ := by
  unfold live_place_pts_raw
  iintro ⟨%id1, %k1, %ba1, %asz1, %aal1, %off1, %sz1, %al1, %hp1, #Hi1, Hs1⟩
    ⟨%id2, %k2, %ba2, %asz2, %aal2, %off2, %sz2, %al2, %hp2, #Hi2, Hs2⟩
  have hid : id1 = id2 := by
    have h1 := hp1.2.1; have h2 := hp2.2.1; rw [h1] at h2; cases h2; rfl
  subst hid
  ihave %hieq := alloc_info_agree (T := T) id1 k1 k2 ba1 ba2 asz1 asz2 aal1 aal2 $$ Hi1 Hi2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hieq
  have hoff : off1 = off2 := by
    have h1 : off1.bytes = p.ptr.thin_pointer.addr - ba1 := hp1.2.2.1
    have h2 : off2.bytes = p.ptr.thin_pointer.addr - ba1 := hp2.2.2.1
    cases off1 with | mk r1 => cases off2 with | mk r2 =>
    change (r1 : Int) = p.ptr.thin_pointer.addr - ba1 at h1
    change (r2 : Int) = p.ptr.thin_pointer.addr - ba1 at h2
    congr; omega
  subst hoff
  have hlen : bs1.length = bs2.length := by
    have hs1 : ty.layout? T = some (.Sized sz1 al1) := hp1.2.2.2.1
    have hs2 : ty.layout? T = some (.Sized sz2 al2) := hp2.2.2.2.1
    have hb1 : bs1.length = sz1.bytesNat := hp1.2.2.2.2.2.2
    have hb2 : bs2.length = sz2.bytesNat := hp2.2.2.2.2.2.2
    rw [hs1] at hs2; cases hs2
    rw [hb1, hb2]
  ihave ⟨Hsl, %hbs⟩ := live_slice_pts_combine id1 off1 dq1 dq2 bs1 bs2 hlen $$ Hs1 Hs2
  isplitl [Hsl]
  · iexists id1, k1, ba1, asz1, aal1, off1, sz1, al1
    isplitr; · ipureintro; exact hp1
    iframe Hi1 Hsl
  · ipureintro; exact hbs

theorem live_place_pts_raw_agree (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (bs1 bs2 : SpecList ByteVal) (ty : Ty) :
    ⊢@{IProp GF} live_place_pts_raw T env p dq1 bs1 ty -∗
      live_place_pts_raw T env p dq2 bs2 ty -∗ ⌜bs1 = bs2⌝ := by
  iintro H1 H2
  icases live_place_pts_raw_combine env p dq1 dq2 bs1 bs2 ty $$ H1 H2 with ⟨_, $⟩

theorem live_place_pts_raw_persist (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (ty : Ty) :
    ⊢@{IProp GF} live_place_pts_raw T env p dq bs ty ==∗
      live_place_pts_raw T env p .discard bs ty := by
  unfold live_place_pts_raw
  iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hinfo, Hslice⟩
  imod live_slice_pts_persist id off dq bs $$ Hslice with Hslice'
  imodintro
  iexists id, kind, ba, asz, aal, off, sz, al
  isplitr; · ipureintro; exact hp
  iframe Hinfo Hslice'

theorem live_place_pts_persist (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (v : MrValue) (ty : Ty) :
    ⊢@{IProp GF} live_place_pts T env p dq v ty ==∗
      live_place_pts T env p .discard v ty := by
  unfold live_place_pts
  iintro ⟨%bs, %hdec, Hraw, Hv⟩
  imod live_place_pts_raw_persist env p dq bs ty $$ Hraw with Hraw'
  imodintro
  iexists bs
  isplitr; · ipureintro; exact hdec
  iframe Hraw' Hv

theorem live_place_pts_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (q1 q2 : Qp)
    (v : MrValue) (ty : Ty) :
    ⊢@{IProp GF} live_place_pts T env p (.own (q1 + q2)) v ty -∗
      live_place_pts T env p (.own q1) v ty ∗ live_place_pts T env p (.own q2) v ty := by
  unfold live_place_pts
  iintro ⟨%bs, %hdec, Hraw, Hv⟩
  ihave ⟨Hr1, Hr2⟩ := (live_place_pts_raw_split env p q1 q2 bs ty).mp $$ Hraw
  ihave ⟨Hv1, Hv2⟩ := val_valid_dup T env v ty $$ Hv
  isplitl [Hr1 Hv1]
  · iexists bs; isplitr; · ipureintro; exact hdec
    iframe Hr1 Hv1
  · iexists bs; isplitr; · ipureintro; exact hdec
    iframe Hr2 Hv2

theorem live_place_pts_combine (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (v1 v2 : MrValue) (ty : Ty) :
    ⊢@{IProp GF} live_place_pts T env p dq1 v1 ty -∗
      live_place_pts T env p dq2 v2 ty -∗
      live_place_pts T env p (dq1 • dq2) v1 ty ∗ ⌜v1 = v2⌝ := by
  iintro H1 H2
  icases live_place_pts_decode env p dq1 v1 ty $$ H1 with ⟨%bs1, %hdec1, Hraw1, Hv1⟩
  icases live_place_pts_decode env p dq2 v2 ty $$ H2 with ⟨%bs2, %hdec2, Hraw2, _⟩
  ihave ⟨Hraw, %hbs⟩ := live_place_pts_raw_combine env p dq1 dq2 bs1 bs2 ty $$ Hraw1 Hraw2
  have hv : v1 = v2 := by
    subst hbs; rw [hdec1] at hdec2; injection hdec2 with hsome; exact Option.some.inj hsome
  isplitl [Hraw Hv1]
  · unfold live_place_pts
    iexists bs1
    isplitr; · ipureintro; exact hdec1
    iframe Hraw Hv1
  · ipureintro; exact hv

theorem live_place_pts_split_dfrac (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (v : MrValue) (ty : Ty) :
    live_place_pts T env p (dq1 • dq2) v ty ⊣⊢@{IProp GF}
      live_place_pts T env p dq1 v ty ∗ live_place_pts T env p dq2 v ty := by
  isplit
  · unfold live_place_pts
    iintro ⟨%bs, %hdec, Hraw, Hv⟩
    ihave ⟨Hr1, Hr2⟩ := (live_place_pts_raw_split_dfrac env p dq1 dq2 bs ty).mp $$ Hraw
    ihave ⟨Hv1, Hv2⟩ := val_valid_dup T env v ty $$ Hv
    isplitl [Hr1 Hv1]
    · iexists bs; isplitr; · ipureintro; exact hdec
      iframe Hr1 Hv1
    · iexists bs; isplitr; · ipureintro; exact hdec
      iframe Hr2 Hv2
  · iintro ⟨H1, H2⟩
    icases live_place_pts_combine env p dq1 dq2 v v ty $$ H1 H2 with ⟨H, _⟩
    iexact H

theorem live_place_pts_split_iff (env : GlobalEnv (BasicMem T)) (p : MrPlace) (q1 q2 : Qp)
    (v : MrValue) (ty : Ty) :
    live_place_pts T env p (.own (q1 + q2)) v ty ⊣⊢@{IProp GF}
      live_place_pts T env p (.own q1) v ty ∗ live_place_pts T env p (.own q2) v ty := by
  isplit
  · exact live_place_pts_split env p q1 q2 v ty
  · iintro ⟨H1, H2⟩
    have hdq : DFrac.own q1 • DFrac.own q2 = DFrac.own (q1 + q2) := rfl
    rw [← hdq]
    icases live_place_pts_combine env p (.own q1) (.own q2) v v ty $$ H1 H2 with ⟨H, _⟩
    iexact H

theorem live_place_pts_agree (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (v1 v2 : MrValue) (ty : Ty) :
    ⊢@{IProp GF} live_place_pts T env p dq1 v1 ty -∗
      live_place_pts T env p dq2 v2 ty -∗ ⌜v1 = v2⌝ := by
  iintro H1 H2
  icases live_place_pts_combine env p dq1 dq2 v1 v2 ty $$ H1 H2 with ⟨_, $⟩

/-- For ZSTs (`sz.bytesNat = 0`), `live_place_pts_raw` is equivalent to `place_pts_raw`. -/
theorem live_place_pts_raw_zst (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (ty : Ty) (sz : Size) (al : Align)
    (hlay : ty.layout? T = some (.Sized sz al)) (hz : sz.bytesNat = 0) :
    live_place_pts_raw T env p dq bs ty ⊣⊢@{IProp GF} place_pts_raw T env p dq bs ty := by
  isplit
  · unfold live_place_pts_raw place_pts_raw
    iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hi, Hsl⟩
    have hlen0 : bs.length = 0 := by
      have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1
      rw [hp.2.2.2.2.2.2, hz]
    have hbs : bs = [] := List.length_eq_zero_iff.mp hlen0
    subst hbs
    iexists id, kind, ba, asz, aal, off, sz', al'
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hi
    unfold alloc_slice_pts; itrivial
  · unfold live_place_pts_raw place_pts_raw
    iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hi, _⟩
    have hlen0 : bs.length = 0 := by
      have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1
      rw [hp.2.2.2.2.2.2, hz]
    have hbs : bs = [] := List.length_eq_zero_iff.mp hlen0
    subst hbs
    iexists id, kind, ba, asz, aal, off, sz', al'
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hi
    iapply (live_slice_pts_nil id off dq).mpr; itrivial

/-- For ZSTs (`sz.bytesNat = 0`), `live_place_pts` is equivalent to `place_pts`. -/
theorem live_place_pts_zst (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (v : MrValue) (ty : Ty) (sz : Size) (al : Align)
    (hlay : ty.layout? T = some (.Sized sz al)) (hz : sz.bytesNat = 0) :
    live_place_pts T env p dq v ty ⊣⊢@{IProp GF} place_pts T env p dq v ty := by
  unfold live_place_pts place_pts
  isplit
  · iintro ⟨%bs, %hdec, Hraw, Hv⟩
    iexists bs; isplitr; · ipureintro; exact hdec
    isplitl [Hraw]
    · iapply (live_place_pts_raw_zst env p dq bs ty sz al hlay hz).mp; iexact Hraw
    · iexact Hv
  · iintro ⟨%bs, %hdec, Hraw, Hv⟩
    iexists bs; isplitr; · ipureintro; exact hdec
    isplitl [Hraw]
    · iapply (live_place_pts_raw_zst env p dq bs ty sz al hlay hz).mpr; iexact Hraw
    · iexact Hv

/-- Split/recombine non-ZST `live_place_pts_raw` into raw `place_pts_raw` and proportional `alloc_alive`. -/
theorem live_place_pts_raw_to_raw_and_alive (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (bs : SpecList ByteVal) (ty : Ty)
    (sz : Size) (al : Align) (hlay : ty.layout? T = some (.Sized sz al))
    (hpos : sz.bytesNat > 0) :
    live_place_pts_raw T env p dq bs ty ⊣⊢@{IProp GF}
      ∃ id, ∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al,
        ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧ alloc_sz.bytesNat > 0⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        place_pts_raw T env p dq bs ty ∗
        alloc_alive (T := T) id kind alloc_sz
          (scaleDFrac dq (qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) := by
  isplit
  · unfold live_place_pts_raw place_pts_raw
    iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hi, Hlive⟩
    have hsz_eq : sz' = sz := by
      have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1; rfl
    rcases hsz_eq with rfl
    have hlen_eq : bs.length = sz'.bytesNat := hp.2.2.2.2.2.2
    have hlen_pos : bs.length > 0 := hlen_eq ▸ hpos
    icases (live_slice_pts_to_raw_and_alive id off dq bs hlen_pos).mp $$ Hlive with
      ⟨%k', %ba', %asz', %aal', %hasz', #Hi', Hsl, Hal⟩
    ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hq_eq : qpMulNat bs.length hlen_pos (qp_nat_inv_default asz.bytesNat) =
        qpMulNat sz'.bytesNat hpos (qp_nat_inv_default asz.bytesNat) := by
      ext; simp [qpMulNat_val, hlen_eq]
    iexists id, kind, ba, asz, aal
    isplitr; · ipureintro; exact ⟨hp.2.1, hasz'⟩
    isplitr; · iexact Hi
    isplitl [Hsl]
    · iexists id, kind, ba, asz, aal, off, sz', al'
      isplitr; · ipureintro; exact hp
      iframe Hi Hsl
    · rw [← hq_eq]; iexact Hal
  · unfold live_place_pts_raw place_pts_raw
    iintro ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hasz⟩, #Hi, Hraw, Hal⟩
    icases Hraw with ⟨%id', %k', %ba', %asz', %aal', %off, %sz', %al', %hp, #Hi', Hsl⟩
    have hid : id = id' := by
      have h1 := hp.2.1; rw [hprov] at h1; cases h1; rfl
    rcases hid with rfl
    ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hsz_eq : sz' = sz := by
      have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1; rfl
    rcases hsz_eq with rfl
    have hlen_eq : bs.length = sz'.bytesNat := hp.2.2.2.2.2.2
    have hlen_pos : bs.length > 0 := hlen_eq ▸ hpos
    have hq_eq : qpMulNat sz'.bytesNat hpos (qp_nat_inv_default asz.bytesNat) =
        qpMulNat bs.length hlen_pos (qp_nat_inv_default asz.bytesNat) := by
      ext; simp [qpMulNat_val, hlen_eq]
    iexists id, kind, ba, asz, aal, off, sz', al'
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hi
    iapply (live_slice_pts_to_raw_and_alive id off dq bs hlen_pos).mpr
    iexists kind, ba, asz, aal
    isplitr; · ipureintro; exact hasz
    rw [← hq_eq]
    iframe Hi Hsl Hal

/-- Split/recombine non-ZST `live_place_pts` into `place_pts` and proportional `alloc_alive`. -/
theorem live_place_pts_to_raw_and_alive (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : MrValue) (ty : Ty)
    (sz : Size) (al : Align) (hlay : ty.layout? T = some (.Sized sz al))
    (hpos : sz.bytesNat > 0) :
    live_place_pts T env p dq v ty ⊣⊢@{IProp GF}
      ∃ id, ∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al,
        ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧ alloc_sz.bytesNat > 0⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        place_pts T env p dq v ty ∗
        alloc_alive (T := T) id kind alloc_sz
          (scaleDFrac dq (qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) := by
  unfold live_place_pts place_pts
  isplit
  · iintro ⟨%bs, %hdec, Hraw, Hv⟩
    icases (live_place_pts_raw_to_raw_and_alive env p dq bs ty sz al hlay hpos).mp $$ Hraw with
      ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hraw', Hal⟩
    iexists id, kind, ba, asz, aal
    isplitr; · ipureintro; exact hpa
    isplitr; · iexact Hi
    isplitl [Hraw' Hv]
    · iexists bs; isplitr; · ipureintro; exact hdec
      iframe Hraw' Hv
    · iexact Hal
  · iintro ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, ⟨%bs, %hdec, Hraw', Hv⟩, Hal⟩
    iexists bs
    isplitr; · ipureintro; exact hdec
    isplitl [Hraw' Hal]
    · iapply (live_place_pts_raw_to_raw_and_alive env p dq bs ty sz al hlay hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact hpa
      iframe Hi Hraw' Hal
    · iexact Hv

/-- Forget `alloc_alive` from `live_place_pts_raw`, leaving `place_pts_raw`. -/
theorem live_place_pts_raw_to_place_pts_raw (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (bs : SpecList ByteVal) (ty : Ty) :
    live_place_pts_raw T env p dq bs ty ⊢@{IProp GF} place_pts_raw T env p dq bs ty := by
  unfold live_place_pts_raw place_pts_raw
  iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hi, Hlive⟩
  ihave Hsl := live_slice_pts_to_raw id off dq bs $$ Hlive
  iexists id, kind, ba, asz, aal, off, sz, al
  isplitr; · ipureintro; exact hp
  iframe Hi Hsl

/-- Forget `alloc_alive` from `live_place_pts`, leaving `place_pts`. -/
theorem live_place_pts_to_place_pts (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : MrValue) (ty : Ty) :
    live_place_pts T env p dq v ty ⊢@{IProp GF} place_pts T env p dq v ty := by
  unfold live_place_pts place_pts
  iintro ⟨%bs, %hdec, Hraw, Hv⟩
  ihave Hraw' := live_place_pts_raw_to_place_pts_raw env p dq bs ty $$ Hraw
  iexists bs
  isplitr; · ipureintro; exact hdec
  iframe Hraw' Hv

end LivePlacePointsTo

end LLBC
