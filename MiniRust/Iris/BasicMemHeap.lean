import Iris
import MiniRustSpec.Mem.Basic
import MiniRustSpec.Lang.LangStep
import MiniRust.Meta.EnumWf
import MiniRust.Iris.ITreeWP

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.Iris.Algebra _root_.Auth _root_.Iris.ORA _root_.Iris.COFE _root_.Iris.Std.LawfulSet
open Specr MiniRust

namespace MiniRust.Iris

section KeyInstances

abbrev ByteKey := Int × Nat
abbrev AllocKey := Int

instance : Std.TransOrd (Int × Nat) where
  eq_swap {x y} := by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    change (match compare x1 y1 with | .eq => compare x2 y2 | o => o) =
      (match compare y1 x1 with | .eq => compare y2 x2 | o => o).swap
    rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := x1) (b := y1)]
    cases compare y1 x1 with
    | lt => rfl
    | gt => rfl
    | eq => exact Std.OrientedCmp.eq_swap (cmp := compare)
  isLE_trans {x y z} hxy hyz := by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
    change Ordering.isLE (match compare x1 y1 with | .eq => compare x2 y2 | o => o) = true at hxy
    change Ordering.isLE (match compare y1 z1 with | .eq => compare y2 z2 | o => o) = true at hyz
    change Ordering.isLE (match compare x1 z1 with | .eq => compare x2 z2 | o => o) = true
    cases h1 : compare x1 y1 <;> rw [h1] at hxy <;>
    cases h2 : compare y1 z1 <;> rw [h2] at hyz
    · rw [Std.TransCmp.lt_trans (cmp := compare) h1 h2]; rfl
    · rw [Std.TransCmp.lt_of_lt_of_eq (cmp := compare) h1 h2]; rfl
    · cases hyz
    · rw [Std.TransCmp.lt_of_eq_of_lt (cmp := compare) h1 h2]; rfl
    · rw [Std.TransCmp.eq_trans (cmp := compare) h1 h2]
      exact Std.TransCmp.isLE_trans (cmp := compare) hxy hyz
    · cases hyz
    · cases hxy
    · cases hxy
    · cases hxy

instance : Std.LawfulEqOrd (Int × Nat) where
  eq_of_compare {x y} h := by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    change (match compare x1 y1 with | .eq => compare x2 y2 | o => o) = .eq at h
    cases h1 : compare x1 y1 <;> rw [h1] at h
    · cases h
    · exact Prod.ext (Std.LawfulEqOrd.eq_of_compare h1) (Std.LawfulEqOrd.eq_of_compare h)
    · cases h

end KeyInstances

section GhostState

abbrev ByteMap (V : Type _) := Std.ExtTreeMap ByteKey V compare
abbrev AllocMap (V : Type _) := Std.ExtTreeMap AllocKey V compare

abbrev ByteVal := AbstractByte (BasicProvenance Unit)
abbrev InfoVal := AllocationKind × Address × Size × Align
abbrev FreeVal := Option (AllocationKind × Size)

/-- Ghost ticket payload recording an in-flight non-atomic memory access's owned byte slice. -/
structure AccessTicket where
  id : AllocId
  off : Offset
  dq : DFrac
  bs : List ByteVal
  ty : AccessType

abbrev TicketMap (V : Type _) := Std.ExtTreeMap Nat V compare

class BasicMemPreG (GF : BundledGFunctors) where
  bytesG : GhostMapG GF ByteKey ByteVal ByteMap
  infoG : GhostMapG GF AllocKey InfoVal AllocMap
  freeG : GhostMapG GF AllocKey FreeVal AllocMap
  expG : GhostMapG GF AllocKey Unit AllocMap
  ticketsG : GhostMapG GF AccessId AccessTicket TicketMap

attribute [reducible, instance] BasicMemPreG.bytesG
attribute [reducible, instance] BasicMemPreG.infoG
attribute [reducible, instance] BasicMemPreG.freeG
attribute [reducible, instance] BasicMemPreG.expG
attribute [reducible, instance] BasicMemPreG.ticketsG

class BasicMemGS (T : outParam Type) (GF : BundledGFunctors) extends BasicMemPreG GF where
  bytesName : GName
  infoName : GName
  freeName : GName
  expName : GName
  ticketsName : GName

noncomputable def MiniRustGF : BundledGFunctors := fun n =>
  match n with
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨AuthURF (constOF Credit)⟩
  | 4 => ⟨constOF (HeapView ByteKey (Agree (_root_.Iris.DiscreteO ByteVal)) ByteMap)⟩
  | 5 => ⟨constOF (HeapView AllocKey (Agree (_root_.Iris.DiscreteO InfoVal)) AllocMap)⟩
  | 6 => ⟨constOF (HeapView AllocKey (Agree (_root_.Iris.DiscreteO FreeVal)) AllocMap)⟩
  | 7 => ⟨constOF (HeapView AllocKey (Agree (_root_.Iris.DiscreteO Unit)) AllocMap)⟩
  | 8 => ⟨constOF (HeapView DynWrite (Agree (_root_.Iris.DiscreteO String)) OutputMapF)⟩
  | 9 => ⟨constOF (HeapView AccessId (Agree (_root_.Iris.DiscreteO AccessTicket)) TicketMap)⟩
  | _ => ⟨constOF Unit⟩

instance : WsatGpreS MiniRustGF where
  inv := { τ := 0, transp := by unfold MiniRustGF; rfl }
  enabled := { τ := 1, transp := by unfold MiniRustGF; rfl }
  disabled := { τ := 2, transp := by unfold MiniRustGF; rfl }

instance : LcGpreS MiniRustGF where
  lc_elem := { τ := 3, transp := by unfold MiniRustGF; rfl }

instance : InvGpreS MiniRustGF where
  toWsatGpreS := inferInstance
  toLcGpreS := inferInstance

instance : BasicMemPreG MiniRustGF where
  bytesG := { elem := { τ := 4, transp := by unfold MiniRustGF; rfl } }
  infoG := { elem := { τ := 5, transp := by unfold MiniRustGF; rfl } }
  freeG := { elem := { τ := 6, transp := by unfold MiniRustGF; rfl } }
  expG := { elem := { τ := 7, transp := by unfold MiniRustGF; rfl } }
  ticketsG := { elem := { τ := 9, transp := by unfold MiniRustGF; rfl } }

instance : OutputPreG MiniRustGF where
  elem := { τ := 8, transp := by unfold MiniRustGF; rfl }

section PointsToDefs

variable {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]

def byte_pts (id : AllocId) (off : Offset) (dq : DFrac) (b : ByteVal) : IProp GF :=
  G.bytesName ↪◯MAP[(id.id, off.raw)]{dq} b

def alloc_slice_pts (id : AllocId) (off : Offset) (dq : DFrac) : List ByteVal → IProp GF
  | [] => iprop(emp)
  | b :: bs => iprop(byte_pts id off dq b ∗ alloc_slice_pts id ⟨off.bytesNat + 1⟩ dq bs)

def alloc_info (id : AllocId) (kind : AllocationKind) (addr : Address)
    (size : Size) (align : Align) : IProp GF :=
  G.infoName ↪◯MAP[id.id]{.discard} (kind, addr, size, align)

def alloc_alive (id : AllocId) (kind : AllocationKind) (size : Size) (dq : DFrac := .own 1) : IProp GF :=
  G.freeName ↪◯MAP[id.id]{dq} some (kind, size)

def is_exposed (prov : BasicProvenance Unit) : IProp GF :=
  G.expName ↪◯MAP[prov.1.id]{.discard} ()

def access_ticket (tok : AccessId) (e : AccessTicket) : IProp GF :=
  G.ticketsName ↪◯MAP[tok] e

end PointsToDefs

section PointsToLemmas

variable {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]

instance (id : AllocId) (off : Offset) (dq : DFrac) (b : ByteVal) :
    Timeless (PROP := IProp GF) (byte_pts (T := T) id off dq b) := by
  unfold byte_pts; infer_instance

instance (id : AllocId) (off : Offset) (b : ByteVal) :
    Persistent (PROP := IProp GF) (byte_pts (T := T) id off .discard b) := by
  unfold byte_pts; infer_instance

instance byte_pts_fractional (id : AllocId) (off : Offset) (b : ByteVal) :
    Fractional (PROP := IProp GF) (fun q => byte_pts (T := T) id off (.own q) b) where
  fractional p q := by
    unfold byte_pts
    exact (ghost_map_elem_fractional G.bytesName (id.id, off.raw) b).fractional p q

instance {ioΦ : _} {ioq : _} (id : AllocId) (off : Offset) (q : Qp) (b : ByteVal) :
    AsFractional (PROP := IProp GF) (byte_pts (T := T) id off (.own q) b)
      ioΦ (fun q => byte_pts (T := T) id off (.own q) b) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := inferInstance

instance (id : AllocId) (off : Offset) (dq1 dq2 : DFrac) (b1 b2 : ByteVal) :
    CombineSepGives (PROP := IProp GF)
      (byte_pts (T := T) id off dq1 b1) (byte_pts (T := T) id off dq2 b2)
      iprop(⌜✓ (dq1 • dq2) ∧ b1 = b2⌝) := by
  unfold byte_pts; infer_instance

instance (id : AllocId) (off : Offset) (dq1 dq2 : DFrac) (b1 b2 : ByteVal) :
    CombineSepAs (PROP := IProp GF)
      (byte_pts (T := T) id off dq1 b1) (byte_pts (T := T) id off dq2 b2)
      (byte_pts (T := T) id off (dq1 • dq2) b1) := by
  unfold byte_pts; infer_instance

instance (id : AllocId) (kind : AllocationKind) (addr : Address) (size : Size) (align : Align) :
    Persistent (PROP := IProp GF) (alloc_info (T := T) id kind addr size align) := by
  unfold alloc_info; infer_instance

instance (id : AllocId) (kind : AllocationKind) (addr : Address) (size : Size) (align : Align) :
    Timeless (PROP := IProp GF) (alloc_info (T := T) id kind addr size align) := by
  unfold alloc_info; infer_instance

instance (id : AllocId) (kind : AllocationKind) (size : Size) (dq : DFrac) :
    Timeless (PROP := IProp GF) (alloc_alive (T := T) id kind size dq) := by
  unfold alloc_alive; infer_instance

instance (id : AllocId) (kind : AllocationKind) (size : Size) :
    Persistent (PROP := IProp GF) (alloc_alive (T := T) id kind size .discard) := by
  unfold alloc_alive; infer_instance

instance alloc_alive_fractional (id : AllocId) (kind : AllocationKind) (size : Size) :
    Fractional (PROP := IProp GF) (fun q => alloc_alive (T := T) id kind size (.own q)) where
  fractional p q := by
    unfold alloc_alive
    exact (ghost_map_elem_fractional G.freeName id.id (some (kind, size))).fractional p q

instance {ioΦ : _} {ioq : _} (id : AllocId) (kind : AllocationKind) (size : Size) (q : Qp) :
    AsFractional (PROP := IProp GF) (alloc_alive (T := T) id kind size (.own q))
      ioΦ (fun q => alloc_alive (T := T) id kind size (.own q)) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := inferInstance

instance (id : AllocId) (kind : AllocationKind) (size : Size) (dq1 dq2 : DFrac) :
    CombineSepGives (PROP := IProp GF)
      (alloc_alive (T := T) id kind size dq1) (alloc_alive (T := T) id kind size dq2)
      iprop(⌜✓ (dq1 • dq2)⌝) where
  combine_sep_gives := by
    unfold alloc_alive
    iintro ⟨H1, H2⟩
    icombine H1 H2 gives ⟨%hv, _⟩
    imodintro; ipureintro; exact hv

instance (id : AllocId) (kind : AllocationKind) (size : Size) (dq1 dq2 : DFrac) :
    CombineSepAs (PROP := IProp GF)
      (alloc_alive (T := T) id kind size dq1) (alloc_alive (T := T) id kind size dq2)
      (alloc_alive (T := T) id kind size (dq1 • dq2)) := by
  unfold alloc_alive; infer_instance

theorem alloc_alive_split (id : AllocId) (kind : AllocationKind) (size : Size) (q1 q2 : Qp) :
    (alloc_alive (T := T) id kind size (.own (q1 + q2)) : IProp GF) ⊣⊢
      alloc_alive (T := T) id kind size (.own q1) ∗ alloc_alive (T := T) id kind size (.own q2) :=
  (alloc_alive_fractional id kind size).fractional q1 q2

theorem alloc_alive_agree (id : AllocId) (k1 k2 : AllocationKind) (s1 s2 : Size) (dq1 dq2 : DFrac) :
    ⊢@{IProp GF} alloc_alive (T := T) id k1 s1 dq1 -∗
      alloc_alive (T := T) id k2 s2 dq2 -∗
      ⌜k1 = k2 ∧ s1 = s2⌝ := by
  unfold alloc_alive
  iintro H1 H2
  icombine H1 H2 gives ⟨%_, %heq⟩
  injection heq with heq'
  cases heq'
  ipureintro; exact ⟨rfl, rfl⟩

theorem alloc_alive_persist (id : AllocId) (kind : AllocationKind) (size : Size) (dq : DFrac) :
    ⊢@{IProp GF} alloc_alive (T := T) id kind size dq ==∗
      alloc_alive (T := T) id kind size .discard := by
  unfold alloc_alive
  exact ghost_map_elem_persist G.freeName id.id dq (some (kind, size))

instance (p : BasicProvenance Unit) :
    Persistent (PROP := IProp GF) (is_exposed (T := T) p) := by
  unfold is_exposed; infer_instance

instance (p : BasicProvenance Unit) :
    Timeless (PROP := IProp GF) (is_exposed (T := T) p) := by
  unfold is_exposed; infer_instance

instance (tok : AccessId) (e : AccessTicket) :
    Timeless (PROP := IProp GF) (access_ticket (T := T) tok e) := by
  unfold access_ticket; infer_instance

theorem alloc_slice_pts_extract_byte (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal)
    (k : Nat) (hk1 : off.bytesNat ≤ k) (hk2 : k < off.bytesNat + bs.length) :
    alloc_slice_pts (T := T) id off dq bs ⊢@{IProp GF}
      byte_pts (T := T) id ⟨k⟩ dq (bs[k - off.bytesNat]'(by omega)) := by
  induction bs generalizing off with
  | nil => simp at hk2; omega
  | cons b bs ih =>
    unfold alloc_slice_pts
    by_cases heq : k = off.bytesNat
    · subst heq
      have hoff : (⟨off.bytesNat⟩ : Offset) = off := by cases off; rfl
      rw [hoff]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      iintro ⟨Hb, _⟩; iexact Hb
    · have hk1' : ({ raw := off.bytesNat + 1 } : Offset).bytesNat ≤ k := by
        change off.bytesNat + 1 ≤ k; omega
      have hk2' : k < ({ raw := off.bytesNat + 1 } : Offset).bytesNat + bs.length := by
        simp only [List.length_cons] at hk2; change k < (off.bytesNat + 1) + bs.length; omega
      have hsub : k - off.bytesNat = (k - (off.bytesNat + 1)) + 1 := by omega
      have hih := ih ⟨off.bytesNat + 1⟩ hk1' hk2'
      iintro ⟨_, Hbs⟩
      ihave Hb := hih $$ Hbs
      have hget_eq : (b :: bs)[k - off.bytesNat]'(by omega) =
          bs[k - ({ raw := off.bytesNat + 1 } : Offset).bytesNat]'(by omega) := by
        simp only [hsub, List.getElem_cons_succ]; rfl
      rw [hget_eq]
      iexact Hb

private theorem not_valid_own_one_op {dq : DFrac} (hv : ✓ (DFrac.own 1 • dq)) : False := by
  have hlt : (1 : Qp).val < 1 := DFrac.valid_own_op hv
  exact (by decide : ¬ ((1 : Rat) < 1)) hlt

private theorem byte_pts_not_both_own_one (id : AllocId) (off : Offset)
    (dq1 dq2 : DFrac) (b1 b2 : ByteVal) (h : dq1 = .own 1 ∨ dq2 = .own 1) :
    iprop(byte_pts (T := T) id off dq1 b1 ∗ byte_pts (T := T) id off dq2 b2) ⊢@{IProp GF} False := by
  rcases h with rfl | rfl
  · iintro ⟨H1, H2⟩
    icombine H1 H2 gives ⟨%hv, _⟩
    exact False.elim (not_valid_own_one_op hv)
  · iintro ⟨H1, H2⟩
    icombine H2 H1 gives ⟨%hv, _⟩
    exact False.elim (not_valid_own_one_op hv)

private theorem entails_pure_keep {P : IProp GF} {φ : Prop}
    (h : P ⊢ ⌜φ⌝) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  (BI.and_intro h .rfl).trans <| BI.imp_elim <| BI.pure_elim' fun hφ =>
    BI.imp_intro <| BI.and_elim_r.trans (by
      iintro HP
      isplitr
      · ipureintro; exact hφ
      · iexact HP)

theorem byte_pts_persist (id : AllocId) (off : Offset) (dq : DFrac) (b : ByteVal) :
    ⊢@{IProp GF} byte_pts (T := T) id off dq b ==∗ byte_pts (T := T) id off .discard b := by
  unfold byte_pts
  exact ghost_map_elem_persist G.bytesName (id.id, off.raw) dq b

theorem alloc_info_agree (id : AllocId) (k1 k2 : AllocationKind) (a1 a2 : Address)
    (s1 s2 : Size) (al1 al2 : Align) :
    ⊢@{IProp GF} alloc_info (T := T) id k1 a1 s1 al1 -∗
      alloc_info (T := T) id k2 a2 s2 al2 -∗
      ⌜k1 = k2 ∧ a1 = a2 ∧ s1 = s2 ∧ al1 = al2⌝ := by
  unfold alloc_info
  iintro H1 H2
  icombine H1 H2 gives ⟨%_, %heq⟩
  cases heq
  ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩

instance alloc_slice_pts_timeless (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal) :
    Timeless (PROP := IProp GF) (alloc_slice_pts (T := T) id off dq bs) := by
  induction bs generalizing off with
  | nil => unfold alloc_slice_pts; infer_instance
  | cons b bs ih =>
    unfold alloc_slice_pts
    have := ih ⟨off.bytesNat + 1⟩
    infer_instance

instance alloc_slice_pts_persistent (id : AllocId) (off : Offset) (bs : List ByteVal) :
    Persistent (PROP := IProp GF) (alloc_slice_pts (T := T) id off .discard bs) := by
  induction bs generalizing off with
  | nil => unfold alloc_slice_pts; infer_instance
  | cons b bs ih =>
    unfold alloc_slice_pts
    have := ih ⟨off.bytesNat + 1⟩
    infer_instance

instance alloc_slice_pts_fractional (id : AllocId) (off : Offset) (bs : List ByteVal) :
    Fractional (PROP := IProp GF) (fun q => alloc_slice_pts (T := T) id off (.own q) bs) where
  fractional p q := by
    induction bs generalizing off with
    | nil =>
      unfold alloc_slice_pts
      isplit
      · iintro H; isplitl [H]; iexact H; itrivial
      · iintro ⟨H1, _⟩; iexact H1
    | cons b bs ih =>
      unfold alloc_slice_pts
      have ih' := ih ⟨off.bytesNat + 1⟩
      have hfb := (byte_pts_fractional (T := T) (GF := GF) id off b).fractional p q
      isplit
      · iintro ⟨Hb, Hbs⟩
        ihave ⟨Hb1, Hb2⟩ := hfb.mp $$ Hb
        ihave ⟨Hbs1, Hbs2⟩ := ih'.mp $$ Hbs
        isplitl [Hb1 Hbs1] <;> iframe
      · iintro ⟨⟨Hb1, Hbs1⟩, ⟨Hb2, Hbs2⟩⟩
        isplitl [Hb1 Hb2]
        · iapply hfb.mpr; iframe
        · iapply ih'.mpr; iframe

instance {ioΦ : _} {ioq : _} (id : AllocId) (off : Offset) (q : Qp) (bs : List ByteVal) :
    AsFractional (PROP := IProp GF) (alloc_slice_pts (T := T) id off (.own q) bs)
      ioΦ (fun q => alloc_slice_pts (T := T) id off (.own q) bs) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := inferInstance

theorem alloc_slice_pts_split (id : AllocId) (off : Offset) (q1 q2 : Qp) (bs : List ByteVal) :
    (alloc_slice_pts (T := T) id off (.own (q1 + q2)) bs : IProp GF) ⊣⊢
      alloc_slice_pts (T := T) id off (.own q1) bs ∗ alloc_slice_pts (T := T) id off (.own q2) bs :=
  (alloc_slice_pts_fractional id off bs).fractional q1 q2

theorem alloc_slice_pts_combine (id : AllocId) (off : Offset) (dq1 dq2 : DFrac)
    (bs1 bs2 : List ByteVal) (hlen : bs1.length = bs2.length) :
    ⊢@{IProp GF} alloc_slice_pts (T := T) id off dq1 bs1 -∗
      alloc_slice_pts (T := T) id off dq2 bs2 -∗
      alloc_slice_pts (T := T) id off (dq1 • dq2) bs1 ∗ ⌜bs1 = bs2⌝ := by
  induction bs1 generalizing off bs2 with
  | nil =>
    cases bs2 with
    | nil =>
      unfold alloc_slice_pts
      iintro _ _
      isplit
      · itrivial
      · ipureintro; rfl
    | cons _ _ => simp at hlen
  | cons b1 bs1 ih =>
    cases bs2 with
    | nil => simp at hlen
    | cons b2 bs2 =>
      unfold alloc_slice_pts
      have ih' := ih ⟨off.bytesNat + 1⟩ bs2 (by simpa using hlen)
      iintro ⟨Hb1, Hbs1⟩ ⟨Hb2, Hbs2⟩
      icombine Hb1 Hb2 gives ⟨%_, %hb_eq⟩
      icombine Hb1 Hb2 as Hb
      ihave ⟨Hbs, %hbs_eq⟩ := ih' $$ Hbs1 Hbs2
      subst hb_eq; subst hbs_eq
      isplitl [Hb Hbs]; iframe; ipureintro; rfl

theorem alloc_slice_pts_agree (id : AllocId) (off : Offset) (dq1 dq2 : DFrac)
    (bs1 bs2 : List ByteVal) (hlen : bs1.length = bs2.length) :
    ⊢@{IProp GF} alloc_slice_pts (T := T) id off dq1 bs1 -∗
      alloc_slice_pts (T := T) id off dq2 bs2 -∗ ⌜bs1 = bs2⌝ := by
  iintro H1 H2
  ihave ⟨_, $⟩ := alloc_slice_pts_combine (T := T) id off dq1 dq2 bs1 bs2 hlen $$ H1 H2

theorem alloc_slice_pts_persist (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal) :
    ⊢@{IProp GF} alloc_slice_pts (T := T) id off dq bs ==∗
      alloc_slice_pts (T := T) id off .discard bs := by
  induction bs generalizing off with
  | nil => unfold alloc_slice_pts; iintro $
  | cons b bs ih =>
    unfold alloc_slice_pts
    iintro ⟨Hb, Hbs⟩
    imod byte_pts_persist (T := T) id off dq b $$ Hb with Hb
    imod ih ⟨off.bytesNat + 1⟩ $$ Hbs with Hbs
    imodintro; iframe

theorem alloc_slice_pts_append (id : AllocId) (off : Offset) (dq : DFrac) (bs1 bs2 : List ByteVal) :
    (alloc_slice_pts (T := T) id off dq (bs1 ++ bs2) : IProp GF) ⊣⊢
      alloc_slice_pts (T := T) id off dq bs1 ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + bs1.length⟩ dq bs2 := by
  induction bs1 generalizing off with
  | nil =>
    unfold alloc_slice_pts; simp only [List.nil_append, List.length_nil, Nat.add_zero]
    have hoff : (⟨off.bytesNat⟩ : Offset) = off := by cases off; rfl
    rw [hoff]
    isplit
    · iintro H; isplitl []; itrivial; iexact H
    · iintro ⟨_, H⟩; iexact H
  | cons b bs1 ih =>
    simp only [List.cons_append, List.length_cons]
    have hlhs : (alloc_slice_pts (T := T) id off dq (b :: (bs1 ++ bs2)) : IProp GF) =
        iprop(byte_pts id off dq b ∗ alloc_slice_pts id ⟨off.bytesNat + 1⟩ dq (bs1 ++ bs2)) := rfl
    have hrhs : (alloc_slice_pts (T := T) id off dq (b :: bs1) : IProp GF) =
        iprop(byte_pts id off dq b ∗ alloc_slice_pts id ⟨off.bytesNat + 1⟩ dq bs1) := rfl
    rw [hlhs, hrhs]
    have ih' := ih ⟨off.bytesNat + 1⟩
    have hoff : (⟨({ raw := off.bytesNat + 1 } : Offset).bytesNat + bs1.length⟩ : Offset) =
        ⟨off.bytesNat + (bs1.length + 1)⟩ := by simp [Size.bytesNat]; omega
    rw [hoff] at ih'
    isplit
    · iintro ⟨Hb, Hrest⟩
      ihave ⟨H1, H2⟩ := ih'.mp $$ Hrest
      isplitl [Hb H1]; iframe; iexact H2
    · iintro ⟨⟨Hb, H1⟩, H2⟩
      isplitl [Hb]; iexact Hb; iapply ih'.mpr; iframe

end PointsToLemmas

end GhostState

section AuthMaps

def insertSliceBytes (id : AllocKey) : Nat → List ByteVal → ByteMap ByteVal → ByteMap ByteVal
  | _, [], m => m
  | off, b :: bs, m => insertSliceBytes id (off + 1) bs (Iris.Std.insert m (id, off) b)

def deleteSliceBytes (id : AllocKey) (startOff : Nat) : Nat → ByteMap ByteVal → ByteMap ByteVal
  | 0, m => m
  | n + 1, m => deleteSliceBytes id (startOff + 1) n (Iris.Std.delete m (id, startOff))

theorem insertSliceBytes_get? (id : AllocKey) :
    ∀ (startOff : Nat) (bs : List ByteVal) (m : ByteMap ByteVal) (k : ByteKey),
      Iris.Std.get? (insertSliceBytes id startOff bs m) k =
        if h : k.1 = id ∧ startOff ≤ k.2 ∧ k.2 < startOff + bs.length then
          some (bs[k.2 - startOff]'(by omega))
        else Iris.Std.get? m k
  | startOff, [], m, k => by
    unfold insertSliceBytes; simp only [List.length_nil]
    split <;> first | omega | rfl
  | startOff, b :: bs, m, k => by
    unfold insertSliceBytes
    rw [insertSliceBytes_get? id (startOff + 1) bs _ k]
    simp only [List.length_cons]
    split <;> split
    · rename_i h1 h2
      congr 1
      have hsub : k.2 - startOff = (k.2 - (startOff + 1)) + 1 := by omega
      simp only [hsub, List.getElem_cons_succ]
    · exfalso; omega
    · rename_i h1 h2
      have hk : k = (id, startOff) := Prod.ext h2.1 (by omega)
      subst hk; simp only [LawfulPartialMap.get?_insert_eq, Nat.sub_self, List.getElem_cons_zero]
    · rename_i h1 h2
      by_cases hk : k = (id, startOff)
      · subst hk; exfalso; apply h2; simp
      · exact LawfulPartialMap.get?_insert_ne (M := ByteMap) (Ne.symm hk)

theorem deleteSliceBytes_get? (id : AllocKey) :
    ∀ (startOff len : Nat) (m : ByteMap ByteVal) (k : ByteKey),
      Iris.Std.get? (deleteSliceBytes id startOff len m) k =
        if k.1 = id ∧ startOff ≤ k.2 ∧ k.2 < startOff + len then none else Iris.Std.get? m k
  | startOff, 0, m, k => by
    unfold deleteSliceBytes; split <;> first | omega | rfl
  | startOff, n + 1, m, k => by
    unfold deleteSliceBytes
    rw [deleteSliceBytes_get? id (startOff + 1) n _ k]
    split <;> split
    · rfl
    · rename_i h1 h2; exfalso; omega
    · rename_i h1 h2
      have hk : k = (id, startOff) := Prod.ext h2.1 (by omega)
      subst hk; simp [LawfulPartialMap.get?_delete_eq]
    · rename_i h1 h2
      by_cases hk : k = (id, startOff)
      · subst hk; exfalso; apply h2; omega
      · exact LawfulPartialMap.get?_delete_ne (Ne.symm hk)

section GhostSliceLemmas

variable {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]

theorem bytes_lookup_slice (m : ByteMap ByteVal) (id : AllocId) (off : Offset)
    (dq : DFrac) (bs : List ByteVal) :
    ⊢@{IProp GF} (G.bytesName ↪●MAP m) -∗ alloc_slice_pts (T := T) id off dq bs -∗
      ⌜∀ i (hi : i < bs.length), Iris.Std.get? m (id.id, off.raw + i) = some (bs[i]'hi)⌝ := by
  induction bs generalizing off with
  | nil =>
    iintro _ _; ipureintro; intro i hi; cases hi
  | cons b bs ih =>
    unfold alloc_slice_pts byte_pts
    iintro Hauth ⟨Hb, Hbs⟩
    have ih' := ih ⟨off.bytesNat + 1⟩
    ihave %h0 := ghost_map_lookup $$ Hauth Hb
    ihave %hrest := ih' $$ Hauth Hbs
    ipureintro
    intro i hi
    cases i with
    | zero => simpa using h0
    | succ k =>
      have hk : k < bs.length := by simpa using hi
      have h1 := hrest k hk
      simpa [Size.bytesNat, Nat.add_assoc, Nat.add_comm 1 k] using h1

theorem bytes_insert_slice (id : AllocId) (startOff : Nat) (bs : List ByteVal) :
    ∀ (m : ByteMap ByteVal),
      (∀ i, i < bs.length → Iris.Std.get? m (id.id, startOff + i) = none) →
      ⊢@{IProp GF} (G.bytesName ↪●MAP m) ==∗
        (G.bytesName ↪●MAP insertSliceBytes id.id startOff bs m) ∗
        alloc_slice_pts (T := T) id ⟨startOff⟩ (.own 1) bs := by
  induction bs generalizing startOff with
  | nil =>
    intro m _
    unfold insertSliceBytes alloc_slice_pts
    iintro Hauth; imodintro; isplitl [Hauth]; iexact Hauth; itrivial
  | cons b bs ih =>
    intro m hnone
    have h0 : Iris.Std.get? m (id.id, startOff) = none := by
      simpa using hnone 0 (by simp)
    have hrest : ∀ i, i < bs.length →
        Iris.Std.get? (Iris.Std.insert m (id.id, startOff) b) (id.id, startOff + 1 + i) = none := by
      intro i hi
      have hne : (id.id, startOff) ≠ (id.id, startOff + 1 + i) := by
        intro h; injection h with _ h2; omega
      rw [LawfulPartialMap.get?_insert_ne hne]
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hnone (i + 1) (by simp; omega)
    have hrhs : (alloc_slice_pts (T := T) id ⟨startOff⟩ (.own 1) (b :: bs) : IProp GF) =
        iprop((G.bytesName ↪◯MAP[(id.id, startOff)] b) ∗
          alloc_slice_pts (T := T) id ⟨startOff + 1⟩ (.own 1) bs) := rfl
    have hins : insertSliceBytes id.id startOff (b :: bs) m =
        insertSliceBytes id.id (startOff + 1) bs (Iris.Std.insert m (id.id, startOff) b) := rfl
    rw [hrhs, hins]
    iintro Hauth
    imod ghost_map_insert (id.id, startOff) b h0 $$ Hauth with ⟨Hauth', Hb⟩
    imod ih (startOff + 1) (Iris.Std.insert m (id.id, startOff) b) hrest $$ Hauth' with ⟨Hauth'', Hbs⟩
    imodintro
    isplitl [Hauth'']
    · iexact Hauth''
    · isplitl [Hb]; iexact Hb; iexact Hbs

theorem bytes_update_slice (id : AllocId) :
    ∀ (startOff : Nat) (old_bs new_bs : List ByteVal) (m : ByteMap ByteVal),
      old_bs.length = new_bs.length →
      ⊢@{IProp GF} (G.bytesName ↪●MAP m) -∗
        alloc_slice_pts (T := T) id ⟨startOff⟩ (.own 1) old_bs ==∗
        (G.bytesName ↪●MAP insertSliceBytes id.id startOff new_bs m) ∗
        alloc_slice_pts (T := T) id ⟨startOff⟩ (.own 1) new_bs := by
  intro startOff old_bs new_bs m hlen
  induction old_bs generalizing startOff new_bs m with
  | nil =>
    cases new_bs with
    | nil =>
      unfold insertSliceBytes alloc_slice_pts
      iintro Hauth _; imodintro; isplitl [Hauth]; iexact Hauth; itrivial
    | cons _ _ => simp at hlen
  | cons ob obs ih =>
    cases new_bs with
    | nil => simp at hlen
    | cons nb nbs =>
      have hlhs : (alloc_slice_pts (T := T) id ⟨startOff⟩ (.own 1) (ob :: obs) : IProp GF) =
          iprop((G.bytesName ↪◯MAP[(id.id, startOff)] ob) ∗
            alloc_slice_pts (T := T) id ⟨startOff + 1⟩ (.own 1) obs) := rfl
      have hrhs : (alloc_slice_pts (T := T) id ⟨startOff⟩ (.own 1) (nb :: nbs) : IProp GF) =
          iprop((G.bytesName ↪◯MAP[(id.id, startOff)] nb) ∗
            alloc_slice_pts (T := T) id ⟨startOff + 1⟩ (.own 1) nbs) := rfl
      have hins : insertSliceBytes id.id startOff (nb :: nbs) m =
          insertSliceBytes id.id (startOff + 1) nbs (Iris.Std.insert m (id.id, startOff) nb) := rfl
      rw [hlhs, hrhs, hins]
      iintro Hauth ⟨Hob, Hobs⟩
      imod ghost_map_update (γ := G.bytesName) nb $$ Hauth Hob with ⟨Hauth', Hnb⟩
      imod ih (startOff + 1) nbs (Iris.Std.insert m (id.id, startOff) nb) (by simpa using hlen) $$
        Hauth' Hobs with ⟨Hauth'', Hnbs⟩
      imodintro
      isplitl [Hauth'']; iexact Hauth''
      isplitl [Hnb]; iexact Hnb; iexact Hnbs

theorem bytes_delete_slice (id : AllocId) :
    ∀ (startOff : Nat) (bs : List ByteVal) (m : ByteMap ByteVal),
      ⊢@{IProp GF} (G.bytesName ↪●MAP m) -∗
        alloc_slice_pts (T := T) id ⟨startOff⟩ (.own 1) bs ==∗
        (G.bytesName ↪●MAP deleteSliceBytes id.id startOff bs.length m) := by
  intro startOff bs m
  induction bs generalizing startOff m with
  | nil =>
    unfold deleteSliceBytes alloc_slice_pts
    iintro Hauth _; imodintro; iexact Hauth
  | cons b bs ih =>
    have hlhs : (alloc_slice_pts (T := T) id ⟨startOff⟩ (.own 1) (b :: bs) : IProp GF) =
        iprop((G.bytesName ↪◯MAP[(id.id, startOff)] b) ∗
          alloc_slice_pts (T := T) id ⟨startOff + 1⟩ (.own 1) bs) := rfl
    have hdel : deleteSliceBytes id.id startOff (b :: bs).length m =
        deleteSliceBytes id.id (startOff + 1) bs.length (Iris.Std.delete m (id.id, startOff)) := rfl
    rw [hlhs, hdel]
    iintro Hauth ⟨Hb, Hbs⟩
    imod ghost_map_delete (γ := G.bytesName) (id.id, startOff) b $$ Hauth Hb with Hauth'
    iapply ih (startOff + 1) (Iris.Std.delete m (id.id, startOff)) $$ Hauth' Hbs

end GhostSliceLemmas

def allocsBytesMapAux : Nat → List (Allocation Unit Unit) → ByteMap ByteVal
  | _, [] => ∅
  | n, a :: rest =>
    let mrest := allocsBytesMapAux (n + 1) rest
    if a.live then insertSliceBytes (n : Int) 0 a.data mrest else mrest

def allocsBytesMap (allocs : List (Allocation Unit Unit)) : ByteMap ByteVal :=
  allocsBytesMapAux 0 allocs

def allocsInfoMapAux : Nat → List (Allocation Unit Unit) → AllocMap InfoVal
  | _, [] => ∅
  | n, a :: rest =>
    Iris.Std.insert (allocsInfoMapAux (n + 1) rest) (n : Int) (a.kind, a.addr, a.size, a.align)

def allocsInfoMap (allocs : List (Allocation Unit Unit)) : AllocMap InfoVal :=
  allocsInfoMapAux 0 allocs

def allocsFreeMapAux : Nat → List (Allocation Unit Unit) → AllocMap FreeVal
  | _, [] => ∅
  | n, a :: rest =>
    Iris.Std.insert (allocsFreeMapAux (n + 1) rest) (n : Int)
      (if a.live then some (a.kind, a.size) else none)

def allocsFreeMap (allocs : List (Allocation Unit Unit)) : AllocMap FreeVal :=
  allocsFreeMapAux 0 allocs

def exposedMapList : List (BasicProvenance Unit) → AllocMap Unit
  | [] => ∅
  | p :: rest => Iris.Std.insert (exposedMapList rest) p.1.id ()

def exposedMap (s : SpecSet (BasicProvenance Unit)) : AllocMap Unit :=
  exposedMapList s.elements

theorem allocsBytesMapAux_get? :
    ∀ (base : Nat) (allocs : List (Allocation Unit Unit)) (k : ByteKey),
      Iris.Std.get? (allocsBytesMapAux base allocs) k =
        if h : (base : Int) ≤ k.1 ∧ k.1.toNat - base < allocs.length then
          let a := allocs[k.1.toNat - base]'h.2
          if ha : a.live ∧ k.2 < a.data.length then some (a.data[k.2]'ha.2) else none
        else none
  | base, [], ⟨k1, k2⟩ => by simp [allocsBytesMapAux, LawfulPartialMap.get?_empty]
  | base, a :: rest, ⟨k1, k2⟩ => by
    unfold allocsBytesMapAux
    have ih := allocsBytesMapAux_get? (base + 1) rest (k1, k2)
    dsimp only at ih ⊢
    by_cases hlt : k1 < (base : Int)
    · have hnot1 : ¬ ((base + 1 : Nat) : Int) ≤ k1 := by omega
      have hnot0 : ¬ (base : Int) ≤ k1 := by omega
      have hnot_sl : ¬ (k1 = (base : Int) ∧ 0 ≤ k2 ∧ k2 < 0 + a.data.length) := fun h => by omega
      cases a.live <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [ih]; simp only [hnot1, hnot0, _root_.false_and, ↓reduceDIte]
      · rw [insertSliceBytes_get?, ih]; simp only [hnot_sl, hnot1, hnot0, _root_.false_and, ↓reduceDIte]
    · by_cases heq : k1 = (base : Int)
      · subst heq
        have hnot1 : ¬ ((base + 1 : Nat) : Int) ≤ (base : Int) := by omega
        have hin0 : (base : Int) ≤ (base : Int) ∧ ((base : Int)).toNat - base < (a :: rest).length := by
          simp
        cases hlive : a.live <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [ih]; simp only [hnot1, _root_.false_and, ↓reduceDIte, hin0, Int.toNat_natCast,
            Nat.sub_self, List.getElem_cons_zero, hlive, Bool.false_eq_true, _root_.false_and]
          split <;> first | omega | rfl
        · rw [insertSliceBytes_get?, ih]
          simp only [hnot1, _root_.false_and, ↓reduceDIte, hin0, Int.toNat_natCast, Nat.sub_self,
            List.getElem_cons_zero, hlive, Nat.zero_le, Nat.zero_add, _root_.true_and, Nat.sub_zero]
          split <;> split <;> first | omega | rfl
      · have hgt : (base : Int) < k1 := by omega
        have hge1 : ((base + 1 : Nat) : Int) ≤ k1 := by omega
        have hge0 : (base : Int) ≤ k1 := by omega
        have hsub : k1.toNat - base = (k1.toNat - (base + 1)) + 1 := by omega
        have hnot_sl : ¬ (k1 = (base : Int) ∧ 0 ≤ k2 ∧ k2 < 0 + a.data.length) := fun h => heq h.1
        have heq_main : Iris.Std.get? (allocsBytesMapAux (base + 1) rest) (k1, k2) =
            if h : (base : Int) ≤ k1 ∧ k1.toNat - base < (a :: rest).length then
              let a_1 := (a :: rest)[k1.toNat - base]'h.2
              if ha : a_1.live = true ∧ k2 < a_1.data.length then some (a_1.data[k2]'ha.2) else none
            else none := by
          rw [ih]
          by_cases hlen : k1.toNat - (base + 1) < rest.length
          · have h1 : ((base + 1 : Nat) : Int) ≤ k1 ∧ k1.toNat - (base + 1) < rest.length := ⟨hge1, hlen⟩
            have h2 : (base : Int) ≤ k1 ∧ k1.toNat - base < (a :: rest).length := ⟨hge0, by simp; omega⟩
            rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
            simp only [hsub, List.getElem_cons_succ]
          · have h1 : ¬ (((base + 1 : Nat) : Int) ≤ k1 ∧ k1.toNat - (base + 1) < rest.length) :=
              fun x => hlen x.2
            have h2 : ¬ ((base : Int) ≤ k1 ∧ k1.toNat - base < (a :: rest).length) :=
              fun x => by simp at x; omega
            rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
        cases a.live <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact heq_main
        · rw [insertSliceBytes_get?]; simp only [hnot_sl, ↓reduceDIte]; exact heq_main

theorem allocsBytesMap_get? (allocs : List (Allocation Unit Unit)) (k : ByteKey) :
    Iris.Std.get? (allocsBytesMap allocs) k =
      if h : (0 : Int) ≤ k.1 ∧ k.1.toNat < allocs.length then
        let a := allocs[k.1.toNat]'h.2
        if ha : a.live ∧ k.2 < a.data.length then some (a.data[k.2]'ha.2) else none
      else none := by
  simpa [allocsBytesMap] using allocsBytesMapAux_get? 0 allocs k

theorem allocsInfoMapAux_get? :
    ∀ (base : Nat) (allocs : List (Allocation Unit Unit)) (k : Int),
      Iris.Std.get? (allocsInfoMapAux base allocs) k =
        if h : (base : Int) ≤ k ∧ k.toNat - base < allocs.length then
          let a := allocs[k.toNat - base]'h.2
          some (a.kind, a.addr, a.size, a.align)
        else none
  | base, [], k => by simp [allocsInfoMapAux, LawfulPartialMap.get?_empty]
  | base, a :: rest, k => by
    unfold allocsInfoMapAux
    by_cases heq : k = (base : Int)
    · subst heq; simp [LawfulPartialMap.get?_insert_eq]
    · rw [LawfulPartialMap.get?_insert_ne (M := AllocMap) (Ne.symm heq),
        allocsInfoMapAux_get? (base + 1) rest k]
      by_cases hlt : k < (base : Int)
      · have hnot1 : ¬ ((base + 1 : Nat) : Int) ≤ k := by omega
        have hnot0 : ¬ (base : Int) ≤ k := by omega
        rw [dite_eq_right_of_eq_false (eq_false (fun h => hnot1 h.1)),
          dite_eq_right_of_eq_false (eq_false (fun h => hnot0 h.1))]
      · have hgt : (base : Int) < k := by
          exact Decidable.byContradiction fun hng => heq (by omega)
        have hge1 : ((base + 1 : Nat) : Int) ≤ k := by omega
        have hge0 : (base : Int) ≤ k := by omega
        have hsub : k.toNat - base = (k.toNat - (base + 1)) + 1 := by omega
        by_cases hlen : k.toNat - (base + 1) < rest.length
        · have h1 : ((base + 1 : Nat) : Int) ≤ k ∧ k.toNat - (base + 1) < rest.length := ⟨hge1, hlen⟩
          have h2 : (base : Int) ≤ k ∧ k.toNat - base < (a :: rest).length := ⟨hge0, by simp; omega⟩
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
          simp only [hsub, List.getElem_cons_succ]
        · have h1 : ¬ (((base + 1 : Nat) : Int) ≤ k ∧ k.toNat - (base + 1) < rest.length) := fun x => hlen x.2
          have h2 : ¬ ((base : Int) ≤ k ∧ k.toNat - base < (a :: rest).length) := fun ⟨_, hx⟩ => by simp at hx; omega
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

theorem allocsInfoMap_get? (allocs : List (Allocation Unit Unit)) (k : Int) :
    Iris.Std.get? (allocsInfoMap allocs) k =
      if h : (0 : Int) ≤ k ∧ k.toNat < allocs.length then
        let a := allocs[k.toNat]'h.2
        some (a.kind, a.addr, a.size, a.align)
      else none := by
  simpa [allocsInfoMap] using allocsInfoMapAux_get? 0 allocs k

theorem allocsFreeMapAux_get? :
    ∀ (base : Nat) (allocs : List (Allocation Unit Unit)) (k : Int),
      Iris.Std.get? (allocsFreeMapAux base allocs) k =
        if h : (base : Int) ≤ k ∧ k.toNat - base < allocs.length then
          let a := allocs[k.toNat - base]'h.2
          some (if a.live then some (a.kind, a.size) else none)
        else none
  | base, [], k => by simp [allocsFreeMapAux, LawfulPartialMap.get?_empty]
  | base, a :: rest, k => by
    unfold allocsFreeMapAux
    by_cases heq : k = (base : Int)
    · subst heq; simp [LawfulPartialMap.get?_insert_eq]
    · rw [LawfulPartialMap.get?_insert_ne (M := AllocMap) (Ne.symm heq),
        allocsFreeMapAux_get? (base + 1) rest k]
      by_cases hlt : k < (base : Int)
      · have hnot1 : ¬ ((base + 1 : Nat) : Int) ≤ k := by omega
        have hnot0 : ¬ (base : Int) ≤ k := by omega
        rw [dite_eq_right_of_eq_false (eq_false (fun h => hnot1 h.1)),
          dite_eq_right_of_eq_false (eq_false (fun h => hnot0 h.1))]
      · have hgt : (base : Int) < k := by
          exact Decidable.byContradiction fun hng => heq (by omega)
        have hge1 : ((base + 1 : Nat) : Int) ≤ k := by omega
        have hge0 : (base : Int) ≤ k := by omega
        have hsub : k.toNat - base = (k.toNat - (base + 1)) + 1 := by omega
        by_cases hlen : k.toNat - (base + 1) < rest.length
        · have h1 : ((base + 1 : Nat) : Int) ≤ k ∧ k.toNat - (base + 1) < rest.length := ⟨hge1, hlen⟩
          have h2 : (base : Int) ≤ k ∧ k.toNat - base < (a :: rest).length := ⟨hge0, by simp; omega⟩
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
          simp only [hsub, List.getElem_cons_succ]
        · have h1 : ¬ (((base + 1 : Nat) : Int) ≤ k ∧ k.toNat - (base + 1) < rest.length) := fun x => hlen x.2
          have h2 : ¬ ((base : Int) ≤ k ∧ k.toNat - base < (a :: rest).length) := fun ⟨_, hx⟩ => by simp at hx; omega
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

theorem allocsFreeMap_get? (allocs : List (Allocation Unit Unit)) (k : Int) :
    Iris.Std.get? (allocsFreeMap allocs) k =
      if h : (0 : Int) ≤ k ∧ k.toNat < allocs.length then
        let a := allocs[k.toNat]'h.2
        some (if a.live then some (a.kind, a.size) else none)
      else none := by
  simpa [allocsFreeMap] using allocsFreeMapAux_get? 0 allocs k

theorem exposedMapList_get? :
    ∀ (ps : List (BasicProvenance Unit)) (k : AllocKey),
      Iris.Std.get? (exposedMapList ps) k =
        if ps.any (fun p => p.1.id == k) then some () else none
  | [], k => by simp [exposedMapList, LawfulPartialMap.get?_empty]
  | p :: rest, k => by
    unfold exposedMapList
    by_cases heq : k = p.1.id
    · subst heq; simp [LawfulPartialMap.get?_insert_eq]
    · have hb : (p.1.id == k) = false := beq_false_of_ne (Ne.symm heq)
      simp only [LawfulPartialMap.get?_insert_ne (M := AllocMap) (Ne.symm heq),
        exposedMapList_get? rest k, List.any_cons, hb, Bool.false_or]

private theorem allocId_compare_eq (a b : AllocId) : compare a b = compare a.id b.id := by
  cases a with | mk x =>
  cases b with | mk y =>
  change (compare x y).then .eq = compare x y
  cases compare x y <;> rfl

theorem exposedMap_get? (s : SpecSet (BasicProvenance Unit)) (k : AllocKey) :
    Iris.Std.get? (exposedMap s) k =
      if s.contains ({ id := k }, ()) then some () else none := by
  unfold exposedMap SpecSet.contains
  rw [exposedMapList_get?]
  congr 1
  simp only [eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨p, hm, hb⟩
    refine ⟨p, hm, ?_⟩
    have hid : p.1.id = k := beq_iff_eq.mp hb
    rcases p with ⟨⟨pid⟩, u⟩
    simp at hid; subst hid
    have h1 : compare (⟨pid⟩ : AllocId) ⟨pid⟩ = .eq := by
      rw [allocId_compare_eq]; exact Std.ReflCmp.compare_self
    have h2 : compare u () = .eq := by cases u; rfl
    change (compareLex (compareOn Prod.fst) (compareOn Prod.snd) ((⟨pid⟩ : AllocId), u) ((⟨pid⟩ : AllocId), ()) == .eq) = true
    simp [compareLex, compareOn, h1, h2]
  · rintro ⟨p, hm, hb⟩
    refine ⟨p, hm, ?_⟩
    have hc : compare p ({ id := k }, ()) = .eq := beq_iff_eq.mp hb
    rcases p with ⟨⟨pid⟩, _⟩
    change (compareLex (compareOn Prod.fst) (compareOn Prod.snd) ((⟨pid⟩ : AllocId), ()) ((⟨k⟩ : AllocId), ())) = .eq at hc
    simp only [compareLex, compareOn, allocId_compare_eq] at hc
    cases h : compare pid k <;> rw [h] at hc
    · cases hc
    · have := Std.LawfulEqOrd.eq_of_compare h; simp [this]
    · cases hc

theorem allocsBytesMap_push (allocs : List (Allocation Unit Unit)) (newA : Allocation Unit Unit)
    (hlive : newA.live = true) :
    allocsBytesMap (allocs ++ [newA]) =
      insertSliceBytes (allocs.length : Int) 0 newA.data (allocsBytesMap allocs) := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro ⟨k1, k2⟩
  rw [allocsBytesMap_get?, insertSliceBytes_get?, allocsBytesMap_get?]
  simp only [List.length_append, List.length_singleton, Nat.zero_le, _root_.true_and, Nat.sub_zero,
    Nat.zero_add]
  by_cases heq : k1 = (allocs.length : Int)
  · subst heq
    have h1 : (0 : Int) ≤ (allocs.length : Int) ∧ ((allocs.length : Int)).toNat < allocs.length + 1 := by simp
    have h2 : ¬ ((0 : Int) ≤ (allocs.length : Int) ∧ ((allocs.length : Int)).toNat < allocs.length) := by simp
    simp only [h1, ↓reduceDIte, Int.toNat_natCast, List.getElem_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem_cons_zero, hlive, _root_.true_and,
      Nat.lt_irrefl, ↓reduceDIte]
    split
    · split <;> rfl
    · omega
  · have hnot_sl : ¬ (k1 = (allocs.length : Int) ∧ k2 < newA.data.length) := fun h => heq h.1
    rw [dite_eq_right_of_eq_false (eq_false hnot_sl)]
    by_cases hlt : (0 : Int) ≤ k1 ∧ k1.toNat < allocs.length
    · have hlt' : (0 : Int) ≤ k1 ∧ k1.toNat < allocs.length + 1 := ⟨hlt.1, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hlt'), dite_eq_left_of_eq_true (eq_true hlt)]
      simp only [List.getElem_append_left hlt.2]
    · have hlt' : ¬ ((0 : Int) ≤ k1 ∧ k1.toNat < allocs.length + 1) := by
        intro ⟨h0, h1⟩; apply hlt; exact ⟨h0, by omega⟩
      rw [dite_eq_right_of_eq_false (eq_false hlt'), dite_eq_right_of_eq_false (eq_false hlt)]

theorem allocsInfoMap_push (allocs : List (Allocation Unit Unit)) (newA : Allocation Unit Unit) :
    allocsInfoMap (allocs ++ [newA]) =
      Iris.Std.insert (allocsInfoMap allocs) (allocs.length : Int)
        (newA.kind, newA.addr, newA.size, newA.align) := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro (k : Int)
  rw [allocsInfoMap_get?]
  by_cases heq : k = (allocs.length : Int)
  · rw [heq, LawfulPartialMap.get?_insert_eq]
    · have h1 : (0 : Int) ≤ (allocs.length : Int) ∧ ((allocs.length : Int)).toNat < (allocs ++ [newA]).length := by
        simp
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      simp [List.getElem_append_right (Nat.le_refl _)]
    · rfl
  · rw [LawfulPartialMap.get?_insert_ne (M := AllocMap) (Ne.symm heq), allocsInfoMap_get?]
    by_cases hlt : (0 : Int) ≤ k ∧ k.toNat < allocs.length
    · have hlt' : (0 : Int) ≤ k ∧ k.toNat < (allocs ++ [newA]).length := by simp; omega
      rw [dite_eq_left_of_eq_true (eq_true hlt'), dite_eq_left_of_eq_true (eq_true hlt)]
      simp only [List.getElem_append_left hlt.2]
    · have hlt' : ¬ ((0 : Int) ≤ k ∧ k.toNat < (allocs ++ [newA]).length) := by
        simp only [List.length_append, List.length_singleton]
        intro ⟨h0, h1⟩; apply hlt; exact ⟨h0, by omega⟩
      rw [dite_eq_right_of_eq_false (eq_false hlt'), dite_eq_right_of_eq_false (eq_false hlt)]

theorem allocsFreeMap_push (allocs : List (Allocation Unit Unit)) (newA : Allocation Unit Unit)
    (hlive : newA.live = true) :
    allocsFreeMap (allocs ++ [newA]) =
      Iris.Std.insert (allocsFreeMap allocs) (allocs.length : Int) (some (newA.kind, newA.size)) := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro (k : Int)
  rw [allocsFreeMap_get?]
  by_cases heq : k = (allocs.length : Int)
  · rw [heq, LawfulPartialMap.get?_insert_eq]
    · have h1 : (0 : Int) ≤ (allocs.length : Int) ∧ ((allocs.length : Int)).toNat < (allocs ++ [newA]).length := by
        simp
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      simp [List.getElem_append_right (Nat.le_refl _), hlive]
    · rfl
  · rw [LawfulPartialMap.get?_insert_ne (M := AllocMap) (Ne.symm heq), allocsFreeMap_get?]
    by_cases hlt : (0 : Int) ≤ k ∧ k.toNat < allocs.length
    · have hlt' : (0 : Int) ≤ k ∧ k.toNat < (allocs ++ [newA]).length := by simp; omega
      rw [dite_eq_left_of_eq_true (eq_true hlt'), dite_eq_left_of_eq_true (eq_true hlt)]
      simp only [List.getElem_append_left hlt.2]
    · have hlt' : ¬ ((0 : Int) ≤ k ∧ k.toNat < (allocs ++ [newA]).length) := by
        simp only [List.length_append, List.length_singleton]
        intro ⟨h0, h1⟩; apply hlt; exact ⟨h0, by omega⟩
      rw [dite_eq_right_of_eq_false (eq_false hlt'), dite_eq_right_of_eq_false (eq_false hlt)]

private theorem allocsBytesMap_set_ne (allocs : List (Allocation Unit Unit)) (i : Nat)
    (newA : Allocation Unit Unit) (k1 : Int) (k2 : Nat) (hne : k1 ≠ (i : Int)) :
    Iris.Std.get? (allocsBytesMap (allocs.set i newA)) (k1, k2) =
      Iris.Std.get? (allocsBytesMap allocs) (k1, k2) := by
  rw [allocsBytesMap_get?, allocsBytesMap_get?]
  simp only [List.length_set]
  by_cases hlt : (0 : Int) ≤ k1 ∧ k1.toNat < allocs.length
  · have hni : i ≠ k1.toNat := fun h => hne (by omega)
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    have hR : (if h : 0 ≤ k1 ∧ k1.toNat < allocs.length then
        if h_1 : allocs[k1.toNat].live = true ∧ k2 < List.length allocs[k1.toNat].data then
          some allocs[k1.toNat].data[k2] else none else none) =
        if h_1 : allocs[k1.toNat].live = true ∧ k2 < List.length allocs[k1.toNat].data then
          some allocs[k1.toNat].data[k2] else none :=
      dite_eq_left_of_eq_true (eq_true hlt)
    rw [hR]; simp only [List.getElem_set_ne hni]
  · rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_right_of_eq_false (eq_false hlt)]

theorem allocsBytesMap_set_store (allocs : List (Allocation Unit Unit)) (i : Nat)
    (hi : i < allocs.length) (hlive : (allocs[i]'hi).live = true)
    (off : Int) (bs data' : List ByteVal)
    (hw : SpecList.writeSubsliceAtIndexM (allocs[i]'hi).data off bs = .ret data') :
    allocsBytesMap (allocs.set i { allocs[i]'hi with data := data' }) =
      insertSliceBytes (i : Int) off.toNat bs (allocsBytesMap allocs) := by
  have ⟨_, hbound, hdata', hlen'⟩ := _root_.MiniRust.writeSubsliceAtIndexM_spec _ _ _ _ hw
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro ⟨k1, k2⟩
  by_cases heq : k1 = (i : Int)
  · subst heq
    have hL : Iris.Std.get? (allocsBytesMap (allocs.set i { allocs[i]'hi with data := data' })) ((i : Int), k2) =
        if h : k2 < data'.length then some (data'[k2]'h) else none := by
      rw [allocsBytesMap_get?]
      have hidx : (0 : Int) ≤ (i : Int) ∧ Int.toNat (i : Int) < (allocs.set i { allocs[i]'hi with data := data' }).length := by
        simp [hi]
      rw [dite_eq_left_of_eq_true (eq_true hidx)]
      simp only [Int.toNat_natCast, List.getElem_set_self, hlive, _root_.true_and]
    have hR : Iris.Std.get? (insertSliceBytes (i : Int) off.toNat bs (allocsBytesMap allocs)) ((i : Int), k2) =
        if h : off.toNat ≤ k2 ∧ k2 < off.toNat + bs.length then some (bs[k2 - off.toNat]'(by omega))
        else if h2 : k2 < allocs[i].data.length then some (allocs[i].data[k2]'h2) else none := by
      rw [insertSliceBytes_get?, allocsBytesMap_get?]
      dsimp only
      split
      · rename_i hs; rw [dite_eq_left_of_eq_true (eq_true hs.2)]
      · rename_i hs
        have hidx : (0 : Int) ≤ (i : Int) ∧ Int.toNat (i : Int) < allocs.length := by simp [hi]
        rw [dite_eq_right_of_eq_false (eq_false (fun h => hs ⟨rfl, h⟩))]
        rw [dite_eq_left_of_eq_true (eq_true hidx)]
        simp only [Int.toNat_natCast, hlive, _root_.true_and]
    rw [hL, hR]
    by_cases hsl : off.toNat ≤ k2 ∧ k2 < off.toNat + bs.length
    · have hk2 : k2 < data'.length := by omega
      rw [dite_eq_left_of_eq_true (eq_true hk2), dite_eq_left_of_eq_true (eq_true hsl)]
      congr 1; simp only [hdata']
      have hk1 : (allocs[i].data.take off.toNat).length = off.toNat := by simp [List.length_take]; omega
      rw [List.getElem_append_left (by simp [List.length_append, hk1]; omega),
        List.getElem_append_right (by omega)]
      simp only [hk1]
    · rw [dite_eq_right_of_eq_false (eq_false hsl)]
      by_cases hk2 : k2 < allocs[i].data.length
      · have hk2' : k2 < data'.length := hlen' ▸ hk2
        rw [dite_eq_left_of_eq_true (eq_true hk2'), dite_eq_left_of_eq_true (eq_true hk2)]
        congr 1; simp only [hdata']
        have hk1 : (allocs[i].data.take off.toNat).length = off.toNat := by simp [List.length_take]; omega
        by_cases hlt : k2 < off.toNat
        · rw [List.getElem_append_left (by simp [List.length_append, hk1]; omega),
            List.getElem_append_left (by omega), List.getElem_take]
        · rw [List.getElem_append_right (by simp [List.length_append, hk1]; omega)]
          simp only [List.length_append, hk1, List.getElem_drop]; congr 1; omega
      · have hk2' : ¬ k2 < data'.length := by omega
        rw [dite_eq_right_of_eq_false (eq_false hk2'), dite_eq_right_of_eq_false (eq_false hk2)]
  · have hnot : ¬ (k1 = (i : Int) ∧ off.toNat ≤ k2 ∧ k2 < off.toNat + bs.length) := fun h => heq h.1
    rw [allocsBytesMap_set_ne allocs i _ k1 k2 heq, insertSliceBytes_get?]
    dsimp only
    rw [dite_eq_right_of_eq_false (eq_false hnot)]

theorem allocsBytesMap_set_dealloc (allocs : List (Allocation Unit Unit)) (i : Nat)
    (hi : i < allocs.length) (newA : Allocation Unit Unit) (hn : newA.live = false) :
    allocsBytesMap (allocs.set i newA) =
      deleteSliceBytes (i : Int) 0 (allocs[i]'hi).data.length (allocsBytesMap allocs) := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro ⟨k1, k2⟩
  by_cases heq : k1 = (i : Int)
  · subst heq
    have hL : Iris.Std.get? (allocsBytesMap (allocs.set i newA)) ((i : Int), k2) = none := by
      rw [allocsBytesMap_get?]
      have hidx : (0 : Int) ≤ (i : Int) ∧ Int.toNat (i : Int) < (allocs.set i newA).length := by simp [hi]
      rw [dite_eq_left_of_eq_true (eq_true hidx)]
      simp only [Int.toNat_natCast, List.getElem_set_self, hn, Bool.false_eq_true, false_and, ↓reduceDIte]
    have hR : Iris.Std.get? (deleteSliceBytes (i : Int) 0 allocs[i].data.length (allocsBytesMap allocs)) ((i : Int), k2) = none := by
      rw [deleteSliceBytes_get?, allocsBytesMap_get?]
      dsimp only
      by_cases hk2 : k2 < allocs[i].data.length
      · simp [hk2]
      · rw [ite_eq_right (fun h => absurd h.2.2 (by omega))]
        have hidx : (0 : Int) ≤ (i : Int) ∧ Int.toNat (i : Int) < allocs.length := by simp [hi]
        rw [dite_eq_left_of_eq_true (eq_true hidx)]
        exact dite_eq_right_of_eq_false (eq_false fun h => hk2 h.2)
    rw [hL, hR]
  · have hnot : ¬ (k1 = (i : Int) ∧ 0 ≤ k2 ∧ k2 < 0 + allocs[i].data.length) := fun h => heq h.1
    rw [allocsBytesMap_set_ne allocs i newA k1 k2 heq, deleteSliceBytes_get?]
    dsimp only
    exact (ite_eq_right (fun h => absurd h hnot)).symm

theorem allocsInfoMap_set_preserved (allocs : List (Allocation Unit Unit)) (i : Nat)
    (hi : i < allocs.length) (newA : Allocation Unit Unit)
    (hk : newA.kind = (allocs[i]'hi).kind) (ha : newA.addr = (allocs[i]'hi).addr)
    (hs : newA.size = (allocs[i]'hi).size) (hal : newA.align = (allocs[i]'hi).align) :
    allocsInfoMap (allocs.set i newA) = allocsInfoMap allocs := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro (k : Int)
  rw [allocsInfoMap_get?, allocsInfoMap_get?]
  simp only [List.length_set]
  by_cases hlt : (0 : Int) ≤ k ∧ k.toNat < allocs.length
  · rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt)]
    by_cases heq : i = k.toNat
    · subst heq; simp only [List.getElem_set_self, hk, ha, hs, hal]
    · simp only [List.getElem_set_ne heq]
  · rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_right_of_eq_false (eq_false hlt)]

theorem allocsFreeMap_set_preserved (allocs : List (Allocation Unit Unit)) (i : Nat)
    (hi : i < allocs.length) (newA : Allocation Unit Unit)
    (hl : newA.live = (allocs[i]'hi).live)
    (hk : newA.kind = (allocs[i]'hi).kind) (hs : newA.size = (allocs[i]'hi).size) :
    allocsFreeMap (allocs.set i newA) = allocsFreeMap allocs := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro (k : Int)
  rw [allocsFreeMap_get?, allocsFreeMap_get?]
  simp only [List.length_set]
  by_cases hlt : (0 : Int) ≤ k ∧ k.toNat < allocs.length
  · rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt)]
    by_cases heq : i = k.toNat
    · subst heq; simp only [List.getElem_set_self, hl, hk, hs]
    · simp only [List.getElem_set_ne heq]
  · rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_right_of_eq_false (eq_false hlt)]

theorem allocsFreeMap_set_dealloc (allocs : List (Allocation Unit Unit)) (i : Nat)
    (hi : i < allocs.length) (newA : Allocation Unit Unit) (hn : newA.live = false) :
    allocsFreeMap (allocs.set i newA) =
      Iris.Std.insert (allocsFreeMap allocs) (i : Int) none := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro (k : Int)
  rw [allocsFreeMap_get?]
  simp only [List.length_set]
  by_cases heq : k = (i : Int)
  · rw [heq, LawfulPartialMap.get?_insert_eq]
    · have h1 : (0 : Int) ≤ (i : Int) ∧ ((i : Int)).toNat < allocs.length := by simp [hi]
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      simp only [Int.toNat_natCast, List.getElem_set_self, hn, Bool.false_eq_true, ↓reduceIte]
    · rfl
  · rw [LawfulPartialMap.get?_insert_ne (M := AllocMap) (Ne.symm heq), allocsFreeMap_get?]
    by_cases hlt : (0 : Int) ≤ k ∧ k.toNat < allocs.length
    · have hne : i ≠ k.toNat := fun h => heq (by omega)
      rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt)]
      simp only [List.getElem_set_ne hne]
    · rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_right_of_eq_false (eq_false hlt)]

private theorem basicProv_compare_eq_iff (x y : BasicProvenance Unit) :
    compare x y = .eq ↔ x = y := by
  rcases x with ⟨⟨xid⟩, ⟨⟩⟩; rcases y with ⟨⟨yid⟩, ⟨⟩⟩
  have hcmp : compare (({ id := xid } : AllocId), ()) ({ id := yid }, ()) = compare xid yid := by
    change compareLex (compareOn Prod.fst) (compareOn Prod.snd) ((⟨xid⟩ : AllocId), ()) ((⟨yid⟩ : AllocId), ()) = compare xid yid
    simp only [compareLex, compareOn, allocId_compare_eq]
    cases compare xid yid <;> rfl
  rw [hcmp]
  constructor
  · intro h; have := Std.LawfulEqOrd.eq_of_compare h; subst this; rfl
  · intro h; cases h; exact Std.ReflCmp.compare_self

private theorem basicProv_beq_eq_decide (x y : BasicProvenance Unit) :
    (compare x y == Ordering.eq) = decide (x = y) := by
  by_cases h : x = y
  · subst h
    have heq : compare x x = .eq := (basicProv_compare_eq_iff x x).mpr rfl
    simp [heq]
  · have hne : compare x y ≠ .eq := fun hc => h ((basicProv_compare_eq_iff x y).mp hc)
    have hb : (compare x y == Ordering.eq) = false := by
      cases hc : compare x y <;> simp_all
    simp [hb, h]

private theorem specSet_contains_insert (s : SpecSet (BasicProvenance Unit))
    (x y : BasicProvenance Unit) :
    (s.insert x).contains y = (s.contains y || decide (x = y)) := by
  rcases s with ⟨l⟩
  induction l with
  | nil =>
    change ([x]).any (fun e => compare e y == .eq) = decide (x = y)
    simp only [List.any_cons, List.any_nil, Bool.or_false, basicProv_beq_eq_decide]
  | cons e rest ih =>
    change (List.any (match compare x e with
      | .lt => x :: e :: rest
      | .eq => e :: rest
      | .gt => e :: (SpecSet.insert ⟨rest⟩ x).elements)
      (fun z => compare z y == .eq)) =
      (List.any (e :: rest) (fun z => compare z y == .eq) || decide (x = y))
    cases hc : compare x e with
    | lt =>
      simp only [List.any_cons, basicProv_beq_eq_decide]
      cases decide (x = y) <;> cases decide (e = y) <;> cases rest.any (fun z => decide (z = y)) <;> rfl
    | eq =>
      have he := (basicProv_compare_eq_iff x e).1 hc; subst he
      simp only [List.any_cons, basicProv_beq_eq_decide]
      cases decide (x = y) <;> cases rest.any (fun z => decide (z = y)) <;> rfl
    | gt =>
      change Bool.or (compare e y == .eq) ((SpecSet.mk rest |>.insert x).contains y) =
        Bool.or (Bool.or (compare e y == .eq) (SpecSet.mk rest |>.contains y)) (decide (x = y))
      rw [ih]; cases (compare e y == .eq) <;> cases (SpecSet.mk rest |>.contains y) <;> cases decide (x = y) <;> rfl

theorem exposedMap_expose (s : SpecSet (BasicProvenance Unit)) (p : BasicProvenance Unit) :
    exposedMap (s.insert p) = Iris.Std.insert (exposedMap s) p.1.id () := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro (k : Int)
  rw [exposedMap_get?, specSet_contains_insert]
  rcases p with ⟨⟨pid⟩, ⟨⟩⟩
  by_cases heq : k = pid
  · subst heq; rw [LawfulPartialMap.get?_insert_eq]; simp; rfl
  · have hne : (({ id := pid } : AllocId), ()) ≠ ({ id := k }, ()) := fun h => heq (by injection h with h1; injection h1; omega)
    rw [LawfulPartialMap.get?_insert_ne (M := AllocMap) (Ne.symm heq), exposedMap_get?]
    simp [hne]

end AuthMaps

section SpecListHelpers

private theorem specList_indexAtM_eq_ret {α : Type} (l : List α) (i : Int)
    (h0 : 0 ≤ i) (hi : i.toNat < l.length) :
    SpecList.indexAtM l i = .ret (l[i.toNat]'hi) := by
  unfold SpecList.indexAtM assertM
  have hb : decide (i ≥ 0) = true := decide_eq_true (by omega)
  simp only [hb, ↓reduceIte, pure_bind]
  have hget : l[i.toNat]? = some (l[i.toNat]'hi) := List.getElem?_eq_getElem hi
  rw [hget]; rfl

private theorem specList_setM_eq_ret {α : Type} (l : List α) (i : Int) (v : α)
    (h0 : 0 ≤ i) (hi : i.toNat < l.length) :
    SpecList.setM l i v = .ret (l.set i.toNat v) := by
  unfold SpecList.setM SpecList.mutateAtM
  rw [specList_indexAtM_eq_ret l i h0 hi]
  rfl

end SpecListHelpers

section StateInterp

/-- Well-formedness invariant on all allocations in `BasicMemory`. -/
def BasicMemWf (T : Type) [Target T] (mem : BasicMemory T Unit Unit) : Prop :=
  ∀ (i : Nat) (hi : i < mem.allocations.length),
    let a := mem.allocations[i]'hi
    0 < a.addr ∧ a.align.isAligned a.addr = true ∧
    0 ≤ a.size.bytes ∧ a.data.length = a.size.bytesNat ∧
    SpecInt.inBounds (a.addr + a.size.bytes) .Unsigned (Target.ptrSize T) = true

/-- Correspondence between physical in-flight `active_accesses` and the ghost `tickets` map. -/
def ActiveAccessesMatch (allocs : List (Allocation Unit Unit))
    (active : List (AccessId × Access)) (nextId : AccessId)
    (tickets : TicketMap AccessTicket) : Prop :=
  (∀ tok acc, (tok, acc) ∈ active →
    ∃ e : AccessTicket,
      Iris.Std.get? tickets tok = some e ∧
      acc.ty = e.ty ∧
      acc.atomicity = .None ∧
      acc.alloc_id = e.id ∧
      0 ≤ e.id.id ∧
      ∃ (hlt : e.id.id.toNat < allocs.length),
        acc.addr = (allocs[e.id.id.toNat]'hlt).addr + e.off.bytes ∧
        acc.len.bytesNat = e.bs.length ∧
        e.bs.length > 0) ∧
  (∀ tok e, Iris.Std.get? tickets tok = some e →
    tok < nextId ∧ ∃ acc, (tok, acc) ∈ active)

/-- Ownership parked in `basicMemInterp` for each in-flight non-atomic access ticket. -/
def ticketOwned (T : Type) {GF : BundledGFunctors} [BasicMemGS T GF]
    (e : AccessTicket) : IProp GF :=
  iprop(⌜(e.ty = .Store → e.dq = .own 1) ∧ e.bs.length > 0⌝ ∗
    alloc_slice_pts (T := T) e.id e.off e.dq e.bs)

/-- Iris state interpretation linking physical `SharedMem (BasicMem T)` to the 5 ghost maps
(bytes, allocation metadata, liveness, exposed provenances, and active non-atomic access tickets). -/
def basicMemInterp (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) : IProp GF :=
  let allocs := shared.mem.memory.allocations
  iprop(⌜BasicMemWf T shared.mem.memory⌝ ∗
    (G.bytesName ↪●MAP allocsBytesMap allocs) ∗
    (G.infoName ↪●MAP allocsInfoMap allocs) ∗
    (G.freeName ↪●MAP allocsFreeMap allocs) ∗
    (G.expName ↪●MAP exposedMap shared.intptrcast.exposed) ∗
    ([∗map] k ↦ v ∈ exposedMap shared.intptrcast.exposed, G.expName ↪◯MAP[k]{.discard} v) ∗
    (∃ tickets : TicketMap AccessTicket,
      ⌜ActiveAccessesMatch allocs shared.mem.active_accesses shared.mem.next_access_id tickets⌝ ∗
      (G.ticketsName ↪●MAP tickets) ∗
      ([∗map] _tok ↦ e ∈ tickets, ticketOwned T e)))

theorem basicMemInterp_init (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemPreG GF] :
    ⊢@{IProp GF} |==> ∃ G : BasicMemGS T GF,
      basicMemInterp (G := G) T ⟨ConcurrentMemory.new (), IntPtrCast.new⟩ := by
  imod (ghost_map_alloc_empty (GF := GF) (K := ByteKey) (V := ByteVal)) with ⟨%γbytes, Hbytes⟩
  imod (ghost_map_alloc_empty (GF := GF) (K := AllocKey) (V := AllocationKind × Address × Size × Align))
    with ⟨%γinfo, Hinfo⟩
  imod (ghost_map_alloc_empty (GF := GF) (K := AllocKey) (V := Option (AllocationKind × Size)))
    with ⟨%γfree, Hfree⟩
  imod (ghost_map_alloc_empty (GF := GF) (K := AllocKey) (V := Unit)) with ⟨%γexp, Hexp⟩
  imod (ghost_map_alloc_empty (GF := GF) (K := AccessId) (V := AccessTicket)) with ⟨%γtickets, Htickets⟩
  imodintro
  let G : BasicMemGS T GF := ⟨γbytes, γinfo, γfree, γexp, γtickets⟩
  iexists G
  unfold basicMemInterp
  have hwf : BasicMemWf T (ConcurrentMemory.new () : ConcurrentMemory (BasicMem T)).memory := by
    intro i hi; cases hi
  have hmatch : ActiveAccessesMatch [] [] 0 (∅ : TicketMap AccessTicket) := by
    constructor
    · intro _ _ h; cases h
    · intro tok _ h; rw [LawfulPartialMap.get?_empty] at h; cases h
  have hb : allocsBytesMap ([] : List (Allocation Unit Unit)) = ∅ := rfl
  have hi : allocsInfoMap ([] : List (Allocation Unit Unit)) = ∅ := rfl
  have hf : allocsFreeMap ([] : List (Allocation Unit Unit)) = ∅ := rfl
  have he : exposedMap IntPtrCast.new.exposed = ∅ := rfl
  dsimp only [ConcurrentMemory.new, Memory.new, BasicMemory.new, SpecList.empty, G]
  rw [hb, hi, hf, he]
  isplitr
  · ipureintro; exact hwf
  isplitl [Hbytes]; · iexact Hbytes
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Hfree]; · iexact Hfree
  isplitl [Hexp]; · iexact Hexp
  isplitr [Htickets]
  · iapply (BigSepM.bigSepM_eqv_empty (m := (∅ : AllocMap Unit)) rfl).mpr
    itrivial
  · iexists (∅ : TicketMap AccessTicket)
    isplitr
    · ipureintro; exact hmatch
    isplitl [Htickets]; · iexact Htickets
    iapply (BigSepM.bigSepM_eqv_empty (m := (∅ : TicketMap AccessTicket)) rfl).mpr
    itrivial

end StateInterp

section StepLemmas

private theorem activeAccessesMatch_push_alloc {allocs : List (Allocation Unit Unit)}
    {active : List (AccessId × Access)} {nextId : AccessId} {tickets : TicketMap AccessTicket}
    (hm : ActiveAccessesMatch allocs active nextId tickets) (newA : Allocation Unit Unit) :
    ActiveAccessesMatch (allocs ++ [newA]) active nextId tickets := by
  refine ⟨fun tok acc hmem => ?_, hm.2⟩
  obtain ⟨e, hget, hty, hat, hid, h0, hlt, haddr, hlen, hpos⟩ := hm.1 tok acc hmem
  have hlt' : e.id.id.toNat < (allocs ++ [newA]).length := by simp; omega
  refine ⟨e, hget, hty, hat, hid, h0, hlt', ?_, hlen, hpos⟩
  rw [List.getElem_append_left hlt]; exact haddr

private theorem activeAccessesMatch_set_alloc {allocs : List (Allocation Unit Unit)}
    {active : List (AccessId × Access)} {nextId : AccessId} {tickets : TicketMap AccessTicket}
    (hm : ActiveAccessesMatch allocs active nextId tickets) (j : Nat) (hj : j < allocs.length)
    (newA : Allocation Unit Unit) (haddr_eq : newA.addr = (allocs[j]'hj).addr) :
    ActiveAccessesMatch (allocs.set j newA) active nextId tickets := by
  refine ⟨fun tok acc hmem => ?_, hm.2⟩
  obtain ⟨e, hget, hty, hat, hid, h0, hlt, haddr, hlen, hpos⟩ := hm.1 tok acc hmem
  have hlt' : e.id.id.toNat < (allocs.set j newA).length := by simp [hlt]
  refine ⟨e, hget, hty, hat, hid, h0, hlt', ?_, hlen, hpos⟩
  by_cases heq : j = e.id.id.toNat
  · subst heq; rw [List.getElem_set_self, haddr_eq]; exact haddr
  · rw [List.getElem_set_ne heq]; exact haddr

private theorem activeAccessesMatch_push_access {allocs : List (Allocation Unit Unit)}
    {active : SpecList (AccessId × Access)} {nextId : AccessId} {tickets : TicketMap AccessTicket}
    (hm : ActiveAccessesMatch allocs active nextId tickets)
    (acc : Access) (e : AccessTicket)
    (hty : acc.ty = e.ty) (hat : acc.atomicity = .None) (hid : acc.alloc_id = e.id)
    (h0 : 0 ≤ e.id.id) (hlt : e.id.id.toNat < allocs.length)
    (haddr : acc.addr = (allocs[e.id.id.toNat]'hlt).addr + e.off.bytes)
    (hlen : acc.len.bytesNat = e.bs.length) (hpos : e.bs.length > 0) :
    ActiveAccessesMatch allocs (active.push (nextId, acc)) (nextId + 1)
      (Iris.Std.insert tickets nextId e) := by
  constructor
  · intro tok acc' hmem
    simp only [SpecList.push, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with hold | ⟨rfl, rfl⟩
    · obtain ⟨e', hget, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm.1 tok acc' hold
      have hlt_tok : tok < nextId := (hm.2 tok e' hget).1
      have hne : nextId ≠ tok := Nat.ne_of_gt hlt_tok
      exact ⟨e', by rw [LawfulPartialMap.get?_insert_ne hne]; exact hget, h1, h2, h3, h4, h5, h6, h7, h8⟩
    · exact ⟨e, LawfulPartialMap.get?_insert_eq rfl, hty, hat, hid, h0, hlt, haddr, hlen, hpos⟩
  · intro tok e' hget
    by_cases heq : nextId = tok
    · subst heq
      exact ⟨Nat.lt_succ_self _, acc, by simp [SpecList.push]⟩
    · rw [LawfulPartialMap.get?_insert_ne heq] at hget
      obtain ⟨hlt_tok, acc', hmem'⟩ := hm.2 tok e' hget
      exact ⟨Nat.lt_succ_of_lt hlt_tok, acc', by simp [SpecList.push, hmem']⟩

private theorem activeAccessesMatch_end_access {allocs : List (Allocation Unit Unit)}
    {active : List (AccessId × Access)} {nextId : AccessId} {tickets : TicketMap AccessTicket}
    (hm : ActiveAccessesMatch allocs active nextId tickets) (tok0 : AccessId) :
    ActiveAccessesMatch allocs (active.filter (fun (id, _) => id != tok0)) nextId
      (Iris.Std.delete tickets tok0) := by
  constructor
  · intro tok acc hmem
    rw [List.mem_filter] at hmem
    obtain ⟨hmem_old, hne_b⟩ := hmem
    have hne : tok0 ≠ tok := by
      simp only [bne_iff_ne, ne_eq] at hne_b; exact Ne.symm hne_b
    obtain ⟨e, hget, hrest⟩ := hm.1 tok acc hmem_old
    exact ⟨e, by rw [LawfulPartialMap.get?_delete_ne hne]; exact hget, hrest⟩
  · intro tok e hget
    by_cases heq : tok0 = tok
    · subst heq; rw [LawfulPartialMap.get?_delete_eq rfl] at hget; cases hget
    · rw [LawfulPartialMap.get?_delete_ne heq] at hget
      obtain ⟨hlt_tok, acc, hmem⟩ := hm.2 tok e hget
      refine ⟨hlt_tok, acc, List.mem_filter.mpr ⟨hmem, ?_⟩⟩
      simp only [bne_iff_ne, ne_eq]; exact Ne.symm heq

private theorem access_races_implies {a b : Access} (h : a.races b = true) :
    (a.ty = .Store ∨ b.ty = .Store) ∧
    a.alloc_id = b.alloc_id ∧
    a.len.bytesNat > 0 ∧
    b.len.bytesNat > 0 ∧
    a.addr + a.len.bytes > b.addr ∧
    b.addr + b.len.bytes > a.addr := by
  unfold Access.races at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i hty _ hid hzero
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hnz_a : a.len.bytesNat > 0 := by
    unfold Size.bytesNat
    cases ha : a.len.raw with
    | zero => exfalso; apply hzero; simp [Size.isZero, ha]
    | succ n => exact Nat.succ_pos n
  have hnz_b : b.len.bytesNat > 0 := by
    unfold Size.bytesNat
    cases hb : b.len.raw with
    | zero => exfalso; apply hzero; simp [Size.isZero, hb]
    | succ n => exact Nat.succ_pos n
  refine ⟨?_, ?_, hnz_a, hnz_b, h.1, h.2⟩
  · cases hat : a.ty <;> cases hbt : b.ty
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp [hat, hbt] at hty; cases hty
  · cases haid : a.alloc_id with | mk ia =>
    cases hbid : b.alloc_id with | mk ib =>
    rw [haid, hbid] at hid
    have heq : ia = ib := by
      cases Decidable.em (ia = ib) with
      | inl h' => exact h'
      | inr hne =>
        exfalso; apply hid
        change (!(ia == ib)) = true
        simp [hne]
    subst heq; rfl

private theorem no_race_active_accesses_aux {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (allocs : List (Allocation Unit Unit)) (active : List (AccessId × Access))
    (nextId : AccessId) (tickets : TicketMap AccessTicket)
    (hm : ActiveAccessesMatch allocs active nextId tickets)
    (ty : AccessType) (atom : Atomicity) (id : AllocId) (base_addr ptr_addr : Address)
    (off : Offset) (len : Size) (dq : DFrac) (bs : List ByteVal)
    (hlt : id.id.toNat < allocs.length) (haddr : (allocs[id.id.toNat]'hlt).addr = base_addr)
    (hoff : off.bytes = ptr_addr - base_addr) (hlen : len.bytesNat = bs.length)
    (htype : ty = .Store → dq = .own 1) :
    iprop(([∗map] _tok ↦ e ∈ tickets, ticketOwned T e) ∗ alloc_slice_pts (T := T) id off dq bs) ⊢@{IProp GF}
      ⌜active.any (fun (_, other) =>
        ({ ty := ty, atomicity := atom, alloc_id := id, addr := ptr_addr, len := len } : Access).races other) = false⌝ := by
  by_cases hany : active.any (fun (_, other) =>
      ({ ty := ty, atomicity := atom, alloc_id := id, addr := ptr_addr, len := len } : Access).races other) = true
  · rw [List.any_eq_true] at hany
    obtain ⟨⟨tok, other⟩, hmem, hrace⟩ := hany
    obtain ⟨hstore, hid_eq, hnz_a, _, h1, h2⟩ := access_races_implies hrace
    obtain ⟨e, hget, he_ty, _, he_id, _, he_lt, he_addr, he_len, he_pos⟩ := hm.1 tok other hmem
    have hid_e : e.id = id := by rw [← he_id, ← hid_eq]
    have he_addr' : other.addr = base_addr + e.off.bytes := by
      have : (allocs[e.id.id.toNat]'he_lt).addr = base_addr := by
        simp only [hid_e]; exact haddr
      rw [he_addr, this]
    have hptr : ptr_addr = base_addr + off.bytes := by
      rw [hoff, Int.add_comm, Int.sub_add_cancel]
    have hlen_raw : len.raw = bs.length := hlen
    have holen_raw : other.len.raw = e.bs.length := he_len
    have hbs_pos : bs.length > 0 := by rw [← hlen]; exact hnz_a
    have hov1 : off.bytesNat + bs.length > e.off.bytesNat := by
      have h1' : base_addr + ((off.raw + bs.length : Nat) : Int) > base_addr + (e.off.raw : Int) := by
        have := h1
        rw [hptr, he_addr'] at this
        simp only [Size.bytes, hlen_raw, Int.natCast_add, Int.add_assoc] at this ⊢
        exact this
      have h1'' : ((e.off.raw : Nat) : Int) < ((off.raw + bs.length : Nat) : Int) :=
        Int.lt_of_add_lt_add_left h1'
      exact Int.ofNat_lt.mp h1''
    have hov2 : e.off.bytesNat + e.bs.length > off.bytesNat := by
      have h2' : base_addr + ((e.off.raw + e.bs.length : Nat) : Int) > base_addr + (off.raw : Int) := by
        have := h2
        rw [hptr, he_addr'] at this
        simp only [Size.bytes, holen_raw, Int.natCast_add, Int.add_assoc] at this ⊢
        exact this
      have h2'' : ((off.raw : Nat) : Int) < ((e.off.raw + e.bs.length : Nat) : Int) :=
        Int.lt_of_add_lt_add_left h2'
      exact Int.ofNat_lt.mp h2''
    let k := max off.bytesNat e.off.bytesNat
    have hk1a : off.bytesNat ≤ k := Nat.le_max_left _ _
    have hk2a : k < off.bytesNat + bs.length := Nat.max_lt.mpr ⟨by omega, hov1⟩
    have hk1b : e.off.bytesNat ≤ k := Nat.le_max_right _ _
    have hk2b : k < e.off.bytesNat + e.bs.length := Nat.max_lt.mpr ⟨hov2, by omega⟩
    iintro ⟨Hmap, Hslice⟩
    ihave Htok := (BigSepM.bigSepM_delete (Φ := fun _ e => ticketOwned T e) hget).mp $$ Hmap
    unfold ticketOwned
    icases Htok with ⟨⟨⟨%he_st, _⟩, He_slice⟩, _⟩
    ihave Hb1 := alloc_slice_pts_extract_byte (T := T) id off dq bs k hk1a hk2a $$ Hslice
    have hex2 : alloc_slice_pts (T := T) e.id e.off e.dq e.bs ⊢@{IProp GF}
        byte_pts (T := T) id ⟨k⟩ e.dq (e.bs[k - e.off.bytesNat]'(by omega)) := by
      rw [hid_e]; exact alloc_slice_pts_extract_byte (T := T) id e.off e.dq e.bs k hk1b hk2b
    ihave Hb2 := hex2 $$ He_slice
    have hown : dq = .own 1 ∨ e.dq = .own 1 := by
      rcases hstore with hty_st | hot_st
      · exact Or.inl (htype hty_st)
      · exact Or.inr (he_st (by rw [← he_ty, hot_st]))
    iexfalso
    iapply (byte_pts_not_both_own_one (T := T) id ⟨k⟩ dq e.dq _ _ hown)
    isplitl [Hb1]; · iexact Hb1
    iexact Hb2
  · iintro _; ipureintro; exact Bool.eq_false_iff.mpr hany

private theorem no_race_dealloc_aux {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (allocs : List (Allocation Unit Unit)) (active : List (AccessId × Access))
    (nextId : AccessId) (tickets : TicketMap AccessTicket)
    (hm : ActiveAccessesMatch allocs active nextId tickets)
    (id : AllocId) (bs : List ByteVal)
    (hlt : id.id.toNat < allocs.length) (hdata_len : (allocs[id.id.toNat]'hlt).data.length = bs.length) :
    iprop((G.bytesName ↪●MAP allocsBytesMap allocs) ∗
      ([∗map] _tok ↦ e ∈ tickets, ticketOwned T e) ∗
      alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) bs) ⊢@{IProp GF}
      ⌜active.any (fun (_, other) => other.alloc_id == id) = false⌝ := by
  by_cases hany : active.any (fun (_, other) => other.alloc_id == id) = true
  · rw [List.any_eq_true] at hany
    obtain ⟨⟨tok, other⟩, hmem, hid_b⟩ := hany
    have hid_eq : other.alloc_id = id := by
      dsimp only at hid_b
      cases ho : other.alloc_id with | mk ia =>
      cases hi : id with | mk ib =>
      rw [ho, hi] at hid_b
      have : ia = ib := beq_iff_eq.mp hid_b
      subst this; rfl
    obtain ⟨e, hget, _, _, he_id, _, _, _, _, he_pos⟩ := hm.1 tok other hmem
    have hid_e : e.id = id := by rw [← he_id, hid_eq]
    iintro ⟨Hbytes, Hmap, Hslice⟩
    ihave Htok := (BigSepM.bigSepM_delete (Φ := fun _ e => ticketOwned T e) hget).mp $$ Hmap
    unfold ticketOwned
    icases Htok with ⟨⟨_, He_slice⟩, _⟩
    ihave %hlk := bytes_lookup_slice (allocsBytesMap allocs) e.id e.off e.dq e.bs $$ Hbytes He_slice
    have h0_get := hlk 0 he_pos
    rw [allocsBytesMap_get?] at h0_get
    have hoff_lt : e.off.bytesNat < bs.length := by
      split at h0_get
      · dsimp only at h0_get
        split at h0_get
        · rename_i h_1
          have h2 := h_1.2
          simp only [hid_e, Nat.add_zero] at h2
          change e.off.raw < bs.length
          omega
        · cases h0_get
      · cases h0_get
    ihave Hb1 := alloc_slice_pts_extract_byte (T := T) id ⟨0⟩ (.own 1) bs e.off.bytesNat
      (Nat.zero_le _) (by change e.off.bytesNat < 0 + bs.length; omega) $$ Hslice
    have hex2 : alloc_slice_pts (T := T) e.id e.off e.dq e.bs ⊢@{IProp GF}
        byte_pts (T := T) id ⟨e.off.bytesNat⟩ e.dq (e.bs[e.off.bytesNat - e.off.bytesNat]'(by omega)) := by
      rw [hid_e]; exact alloc_slice_pts_extract_byte (T := T) id e.off e.dq e.bs e.off.bytesNat (Nat.le_refl _) (by omega)
    ihave Hb2 := hex2 $$ He_slice
    iexfalso
    iapply (byte_pts_not_both_own_one (T := T) id ⟨e.off.bytesNat⟩ (.own 1) e.dq _ _ (Or.inl rfl))
    isplitl [Hb1]; · iexact Hb1
    iexact Hb2
  · iintro _; ipureintro; exact Bool.eq_false_iff.mpr hany

theorem basicMem_alloc_step (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (kind : AllocationKind) (size : Size) (align : Align)
    (addr : Address) (hpos : 0 < addr) (hal : align.isAligned addr = true)
    (hinb : SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true) :
    let newA : Allocation Unit Unit := {
      data := List.replicate size.bytesNat .Uninit, addr := addr,
      align := align, kind := kind, live := true, extra := () };
    let mem' : ConcurrentMemory (BasicMem T) := {
      shared.mem with memory := { allocations := shared.mem.memory.allocations.push newA } };
    ⊢@{IProp GF} basicMemInterp T shared ==∗
      basicMemInterp T { shared with mem := mem' } ∗
      alloc_info (T := T) ⟨shared.mem.memory.allocations.length⟩ kind addr size align ∗
      alloc_alive (T := T) ⟨shared.mem.memory.allocations.length⟩ kind size (.own 1) ∗
      alloc_slice_pts (T := T) ⟨shared.mem.memory.allocations.length⟩ ⟨0⟩ (.own 1)
        (List.replicate size.bytesNat .Uninit) := by
  intro newA mem'
  unfold basicMemInterp
  iintro ⟨%hwf, Hbytes, Hinfo, Hfree, Hexp, HexpM, %tickets, %hmatch, Htickets, HticketsM⟩
  let allocs := shared.mem.memory.allocations
  let id : AllocId := ⟨allocs.length⟩
  have hwf' : BasicMemWf T mem'.memory := by
    intro j hj
    change j < (allocs ++ [newA]).length at hj
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < allocs.length
    · have hget : (allocs ++ [newA])[j]'(by omega) = allocs[j]'hlt := List.getElem_append_left hlt
      have hwj := hwf j hlt
      dsimp only [mem', SpecList.push]
      rw [hget]; exact hwj
    · have heq : j = allocs.length := by omega
      subst heq
      have hj' : allocs.length < (allocs ++ [newA]).length := by simp
      have hget : (allocs ++ [newA])[allocs.length]'hj' = newA := by
        rw [@List.getElem_append_right _ allocs [newA] allocs.length (Nat.le_refl _) hj']
        simp
      have hsz_eq : newA.size = size := by
        unfold Allocation.size; simp [newA, Size.bytesNat]
      dsimp only [mem', SpecList.push]
      rw [hget, hsz_eq]
      exact ⟨hpos, hal, Int.natCast_nonneg size.raw, List.length_replicate, hinb⟩
  have hb_none : ∀ i, i < newA.data.length →
      Iris.Std.get? (allocsBytesMap allocs) (id.id, 0 + i) = none := by
    intro i _; rw [allocsBytesMap_get?]
    have hnot : ¬ ((0 : Int) ≤ id.id ∧ id.id.toNat < allocs.length) := fun h => by
      have : id.id.toNat = allocs.length := Int.toNat_natCast allocs.length
      omega
    exact dite_eq_right_of_eq_false (eq_false hnot)
  have hi_none : Iris.Std.get? (allocsInfoMap allocs) id.id = none := by
    rw [allocsInfoMap_get?]
    have hnot : ¬ ((0 : Int) ≤ id.id ∧ id.id.toNat < allocs.length) := fun h => by
      have : id.id.toNat = allocs.length := Int.toNat_natCast allocs.length
      omega
    exact dite_eq_right_of_eq_false (eq_false hnot)
  have hf_none : Iris.Std.get? (allocsFreeMap allocs) id.id = none := by
    rw [allocsFreeMap_get?]
    have hnot : ¬ ((0 : Int) ≤ id.id ∧ id.id.toNat < allocs.length) := fun h => by
      have : id.id.toNat = allocs.length := Int.toNat_natCast allocs.length
      omega
    exact dite_eq_right_of_eq_false (eq_false hnot)
  imod bytes_insert_slice (T := T) id 0 newA.data (allocsBytesMap allocs) hb_none $$ Hbytes with ⟨Hbytes', Hslice⟩
  imod ghost_map_insert_persist (γ := G.infoName) (m := allocsInfoMap allocs) id.id (kind, addr, size, align) hi_none $$ Hinfo with ⟨Hinfo', HinfoF⟩
  imod ghost_map_insert (γ := G.freeName) (m := allocsFreeMap allocs) id.id (some (kind, size)) hf_none $$ Hfree with ⟨Hfree', HfreeF⟩
  imodintro
  have hsz_newA : newA.size = size := by
    unfold Allocation.size; simp [newA, Size.bytesNat]
  have hpush_b : allocsBytesMap (allocs ++ [newA]) = insertSliceBytes id.id 0 newA.data (allocsBytesMap allocs) :=
    allocsBytesMap_push allocs newA rfl
  have hpush_i : allocsInfoMap (allocs ++ [newA]) = Iris.Std.insert (allocsInfoMap allocs) id.id (kind, addr, size, align) := by
    simpa [id, newA, hsz_newA] using allocsInfoMap_push allocs newA
  have hpush_f : allocsFreeMap (allocs ++ [newA]) = Iris.Std.insert (allocsFreeMap allocs) id.id (some (kind, size)) := by
    simpa [id, newA, hsz_newA] using allocsFreeMap_push allocs newA rfl
  dsimp only [mem', SpecList.push]
  rw [hpush_b, hpush_i, hpush_f]
  unfold alloc_info alloc_alive
  have hlen_rep : newA.data = List.replicate size.bytesNat .Uninit := rfl
  rw [← hlen_rep]
  isplitl [Hbytes' Hinfo' Hfree' Hexp HexpM Htickets HticketsM]
  · isplitr; · ipureintro; exact hwf'
    isplitl [Hbytes']; · iexact Hbytes'
    isplitl [Hinfo']; · iexact Hinfo'
    isplitl [Hfree']; · iexact Hfree'
    isplitl [Hexp]; · iexact Hexp
    isplitl [HexpM]; · iexact HexpM
    iexists tickets
    isplitr; · ipureintro; exact activeAccessesMatch_push_alloc hmatch newA
    isplitl [Htickets]; · iexact Htickets
    iexact HticketsM
  isplitl [HinfoF]; · iexact HinfoF
  isplitl [HfreeF]; · iexact HfreeF
  iexact Hslice

theorem basicMem_expose_step (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit)) :
    ⊢@{IProp GF} basicMemInterp T shared ==∗
      basicMemInterp T { shared with intptrcast := shared.intptrcast.expose ptr } ∗
      match ptr.provenance with
      | some p => is_exposed (T := T) p
      | none => emp := by
  unfold IntPtrCast.expose
  cases hprov : ptr.provenance with
  | none =>
    iintro H; imodintro; isplitl [H]; iexact H; itrivial
  | some p =>
    unfold basicMemInterp
    iintro ⟨%hwf, Hbytes, Hinfo, Hfree, Hexp, HexpM, Htickets⟩
    dsimp only
    cases hget : Iris.Std.get? (exposedMap shared.intptrcast.exposed) p.1.id with
    | none =>
      imod ghost_map_insert_persist (γ := G.expName) (m := exposedMap shared.intptrcast.exposed)
        p.1.id () hget $$ Hexp with ⟨Hexp', #Hp⟩
      imodintro
      rw [exposedMap_expose]
      isplitl [Hbytes Hinfo Hfree Hexp' HexpM Htickets]
      · isplitr; · ipureintro; exact hwf
        isplitl [Hbytes]; · iexact Hbytes
        isplitl [Hinfo]; · iexact Hinfo
        isplitl [Hfree]; · iexact Hfree
        isplitl [Hexp']; · iexact Hexp'
        isplitl [HexpM]
        · iapply (BigSepM.bigSepM_insert (Φ := fun k v => G.expName ↪◯MAP[k]{.discard} v) hget).mpr
          isplitr; · iexact Hp
          iexact HexpM
        iexact Htickets
      unfold is_exposed; iexact Hp
    | some u =>
      cases u
      have heq_m : exposedMap (shared.intptrcast.exposed.insert p) = exposedMap shared.intptrcast.exposed := by
        rw [exposedMap_expose]
        apply LawfulPartialMap.equiv_iff_eq.mp
        intro k
        by_cases hk : k = p.1.id
        · subst hk; rw [LawfulPartialMap.get?_insert_eq, hget]; rfl
        · exact LawfulPartialMap.get?_insert_ne (M := AllocMap) (Ne.symm hk)
      rw [heq_m]
      icases (BigSepM.bigSepM_delete (Φ := fun k v => G.expName ↪◯MAP[k]{.discard} v) hget).mp $$ HexpM with ⟨#Hp, Hrest⟩
      imodintro
      isplitl [Hbytes Hinfo Hfree Hexp Hrest Htickets]
      · isplitr; · ipureintro; exact hwf
        isplitl [Hbytes]; · iexact Hbytes
        isplitl [Hinfo]; · iexact Hinfo
        isplitl [Hfree]; · iexact Hfree
        isplitl [Hexp]; · iexact Hexp
        isplitl [Hrest]
        · iapply (BigSepM.bigSepM_delete (Φ := fun k v => G.expName ↪◯MAP[k]{.discard} v) hget).mpr
          isplitr; · iexact Hp
          iexact Hrest
        iexact Htickets
      unfold is_exposed; iexact Hp

theorem basicMem_exposed_lookup (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (p : BasicProvenance Unit) :
    ⊢@{IProp GF} basicMemInterp T shared -∗ is_exposed (T := T) p -∗
      ⌜shared.intptrcast.exposed.contains p = true⌝ := by
  unfold basicMemInterp is_exposed
  iintro ⟨_, _, _, _, Hexp, _, _⟩ Hp
  ihave %hlk := ghost_map_lookup $$ Hexp Hp
  ipureintro
  rw [exposedMap_get?] at hlk
  rcases p with ⟨⟨pid⟩, ⟨⟩⟩
  by_cases hc : shared.intptrcast.exposed.contains ({ id := pid }, ()) = true
  · exact hc
  · rw [ite_eq_right (fun h => absurd h hc)] at hlk; cases hlk

private theorem list_drop_take_eq {α : Type} (l bs : List α) (start : Nat)
    (hlen : start + bs.length ≤ l.length)
    (helem : ∀ (j : Nat) (hj : j < bs.length), l[start + j]'(by omega) = bs[j]'hj) :
    (l.drop start).take bs.length = bs := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro j _ hj2
    simp only [List.getElem_take, List.getElem_drop]
    exact helem j hj2

theorem basicMem_lookup_alive (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (id : AllocId) (kind : AllocationKind) (sz : Size)
    (dq : DFrac) :
    ⊢@{IProp GF} basicMemInterp T shared -∗
      alloc_alive (T := T) id kind sz dq -∗
      ⌜0 ≤ id.id ∧ ∃ (hlt : id.id.toNat < shared.mem.memory.allocations.length),
        let a := shared.mem.memory.allocations[id.id.toNat]'hlt
        a.live = true ∧ a.kind = kind ∧ a.size = sz⌝ := by
  unfold basicMemInterp alloc_alive
  iintro ⟨_, _, _, Hfree, _, _, _⟩ Hfrag
  ihave %hlk := ghost_map_lookup $$ Hfree Hfrag
  ipureintro
  rw [allocsFreeMap_get?] at hlk
  split at hlk
  · rename_i hbounds
    refine ⟨hbounds.1, hbounds.2, ?_⟩
    dsimp only at hlk
    cases hlive : shared.mem.memory.allocations[id.id.toNat].live
    · simp [hlive] at hlk
    · simp only [hlive, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlk
      exact ⟨hlive, hlk.1, hlk.2⟩
  · cases hlk

theorem basicMem_lookup_info (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (id : AllocId) (kind : AllocationKind)
    (base_addr : Address) (alloc_sz : Size) (alloc_al : Align) :
    ⊢@{IProp GF} basicMemInterp T shared -∗
      alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
      ⌜0 ≤ id.id ∧ ∃ (hlt : id.id.toNat < shared.mem.memory.allocations.length),
        let a := shared.mem.memory.allocations[id.id.toNat]'hlt
        a.kind = kind ∧ a.addr = base_addr ∧ a.size = alloc_sz ∧ a.align = alloc_al⌝ := by
  unfold basicMemInterp alloc_info
  iintro ⟨_, _, Hinfo, _, _, _, _⟩ Hfrag
  ihave %hlk := ghost_map_lookup $$ Hinfo Hfrag
  ipureintro
  rw [allocsInfoMap_get?] at hlk
  split at hlk
  · rename_i hbounds
    simp only [Option.some.injEq, Prod.mk.injEq] at hlk
    exact ⟨hbounds.1, hbounds.2, hlk.1, hlk.2.1, hlk.2.2.1, hlk.2.2.2⟩
  · cases hlk

theorem basicMem_lookup_slice (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (id : AllocId) (kind : AllocationKind)
    (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (off : Offset) (dq : DFrac) (bs : List ByteVal) (hne : bs ≠ []) :
    ⊢@{IProp GF} basicMemInterp T shared -∗
      alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
      alloc_slice_pts (T := T) id off dq bs -∗
      ⌜0 ≤ id.id ∧ ∃ (hlt : id.id.toNat < shared.mem.memory.allocations.length),
        let a := shared.mem.memory.allocations[id.id.toNat]'hlt
        a.live = true ∧ a.kind = kind ∧ a.addr = base_addr ∧ a.size = alloc_sz ∧ a.align = alloc_al ∧
        off.bytesNat + bs.length ≤ a.data.length ∧
        (a.data.drop off.bytesNat).take bs.length = bs⌝ := by
  iintro Hinterp Hinfo Hslice
  ihave %hinfo := basicMem_lookup_info T shared id kind base_addr alloc_sz alloc_al $$ Hinterp Hinfo
  unfold basicMemInterp
  icases Hinterp with ⟨_, Hbytes, _, _, _, _, _⟩
  ihave %hbs := bytes_lookup_slice (allocsBytesMap shared.mem.memory.allocations) id off dq bs $$ Hbytes Hslice
  ipureintro
  obtain ⟨h0, hlt, hk, ha, hsz, hal⟩ := hinfo
  have hpos : 0 < bs.length := by
    cases bs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hlast := hbs (bs.length - 1) (Nat.sub_lt hpos Nat.one_pos)
  rw [allocsBytesMap_get?] at hlast
  split at hlast
  · dsimp only at hlast
    split at hlast
    · rename_i hoff_last
      have hlen_bound : off.bytesNat + bs.length ≤ (shared.mem.memory.allocations[id.id.toNat]'hlt).data.length := by
        have : off.raw + (bs.length - 1) < (shared.mem.memory.allocations[id.id.toNat]'hlt).data.length := hoff_last.2
        change off.raw + bs.length ≤ _
        omega
      refine ⟨h0, hlt, hoff_last.1, hk, ha, hsz, hal, hlen_bound, ?_⟩
      refine list_drop_take_eq _ bs off.bytesNat hlen_bound fun j hj => ?_
      have hj_get := hbs j hj
      rw [allocsBytesMap_get?] at hj_get
      split at hj_get
      · dsimp only at hj_get
        split at hj_get
        · exact Option.some.inj hj_get
        · cases hj_get
      · exact absurd (And.intro h0 hlt) ‹_›
    · cases hlast
  · exact absurd (And.intro h0 hlt) ‹_›

theorem basicMem_deref_zero (T : Type) [Target T] (shared : SharedMem (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (hz : len.isZero = true) :
    (shared.mem.memory.checkPtr ptr len).run = .ret (.ok none) ∧
    shared.mem.isDereferenceable ptr len = .ret true := by
  change (shared.mem.memory.checkPtr ptr len).run = .ret (.ok none) ∧
    shared.mem.memory.isDereferenceable ptr len = .ret true
  unfold BasicMemory.isDereferenceable BasicMemory.checkPtr
  simp [hz]; constructor <;> rfl

theorem basicMem_deref_alive_step (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit)) (len : Size)
    (id : AllocId) (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (dq : DFrac)
    (hprov : ptr.provenance = some (id, ()))
    (hge : 0 ≤ ptr.addr - base_addr)
    (hle : (ptr.addr - base_addr) + len.bytes ≤ alloc_sz.bytes) :
    ⊢@{IProp GF} basicMemInterp T shared -∗
      alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
      alloc_alive (T := T) id kind alloc_sz dq -∗
      ⌜shared.mem.isDereferenceable ptr len = .ret true ∧
        (shared.mem.dereferenceable ptr len).run = .ret (.ok ())⌝ := by
  iintro Hinterp Hinfo Halive
  ihave %ha := basicMem_lookup_alive T shared id kind alloc_sz dq $$ Hinterp Halive
  ihave %hi := basicMem_lookup_info T shared id kind base_addr alloc_sz alloc_al $$ Hinterp Hinfo
  ipureintro
  obtain ⟨h0, hlt, hlive, _, hsz⟩ := ha
  obtain ⟨_, _, _, haddr, _, _⟩ := hi
  have hcp_of : ∀ opt, (shared.mem.memory.checkPtr ptr len).run = .ret (.ok opt) →
      shared.mem.isDereferenceable ptr len = .ret true ∧
      (shared.mem.dereferenceable ptr len).run = .ret (.ok ()) := by
    intro opt hcp
    constructor
    · change shared.mem.memory.isDereferenceable ptr len = .ret true
      rw [← BasicMemory.isOk_dereferenceable]
      unfold ResultPanicM.isOk ResultM.isOk
      simp only [Bind.bind, ExceptT.bind, ExceptT.run, Pure.pure, ExceptT.pure, ITree.pure]
      change ITree.bind (ExceptT.mk (ITree.bind (shared.mem.memory.checkPtr ptr len).run _)) _ = _
      rw [hcp]; rfl
    · unfold ConcurrentMemory.dereferenceable Memory.dereferenceable
      dsimp only [ExceptT.run]
      change ITree.bind (shared.mem.memory.checkPtr ptr len).run _ = _
      rw [hcp]; rfl
  by_cases hz : len.isZero = true
  · exact hcp_of none (basicMem_deref_zero T shared ptr len hz).1
  · have hnz : len.isZero = false := Bool.eq_false_iff.mpr hz
    have hidx := specList_indexAtM_eq_ret shared.mem.memory.allocations id.id h0 hlt
    have hsub : ptr.addr - (shared.mem.memory.allocations[id.id.toNat]'hlt).addr = ptr.addr - base_addr := by
      rw [haddr]
    have hbnd : Bool.or (decide (ptr.addr - (shared.mem.memory.allocations[id.id.toNat]'hlt).addr < 0))
        (decide (ptr.addr - (shared.mem.memory.allocations[id.id.toNat]'hlt).addr + len.bytes >
        (shared.mem.memory.allocations[id.id.toNat]'hlt).size.bytes)) = false := by
      rw [hsub, hsz]
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨Int.not_lt.mpr hge, Int.not_lt.mpr hle⟩
    have hfrom : Size.fromBytes (ptr.addr - (shared.mem.memory.allocations[id.id.toNat]'hlt).addr) =
        some ⟨(ptr.addr - base_addr).toNat⟩ := by
      rw [hsub]; unfold Size.fromBytes; simp [Int.not_lt.mpr hge]
    have hcp_ok : (shared.mem.memory.checkPtr ptr len).run =
        .ret (.ok (some (id, (), ⟨(ptr.addr - base_addr).toNat⟩))) := by
      unfold BasicMemory.checkPtr
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, hprov,
        liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
        Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, ITree.pure]
      rw [hidx]; simp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont,
        hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbnd, hfrom, Option.unwrapM]; rfl
    exact hcp_of _ hcp_ok

private theorem list_set_eq_self {α : Type} (l : List α) (i : Nat) {a : α}
    (h : l[i]? = some a) : l.set i a = l := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp at h; subst h; rfl
    | succ k => simp only [List.getElem?_cons_succ] at h; exact congrArg (x :: ·) (ih k h)

theorem basicMem_deref_step (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit)) (len : Size)
    (id : AllocId) (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (off : Offset) (dq : DFrac) (bs : List ByteVal)
    (hprov : ptr.provenance = some (id, ())) (hoff : off.bytes = ptr.addr - base_addr)
    (hlen : len.bytesNat = bs.length) (hne : bs ≠ []) :
    ⊢@{IProp GF} basicMemInterp T shared -∗
      alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
      alloc_slice_pts (T := T) id off dq bs -∗
      ⌜(shared.mem.memory.checkPtr ptr len).run = .ret (.ok (some (id, (), off))) ∧
        shared.mem.isDereferenceable ptr len = .ret true⌝ := by
  iintro Hinterp Hinfo Hslice
  ihave %hl := basicMem_lookup_slice T shared id kind base_addr alloc_sz alloc_al off dq bs hne $$ Hinterp Hinfo Hslice
  ipureintro
  obtain ⟨h0, hlt, hlive, _, haddr, _, _, hbound, _⟩ := hl
  have hpos : 0 < len.raw := by
    have : 0 < bs.length := by cases bs with | nil => exact absurd rfl hne | cons _ _ => simp
    change 0 < bs.length at this; rw [← hlen] at this; exact this
  have hnz : len.isZero = false := by unfold Size.isZero; simp; omega
  have hidx := specList_indexAtM_eq_ret shared.mem.memory.allocations id.id h0 hlt
  have hsub : ptr.addr - (shared.mem.memory.allocations[id.id.toNat]'hlt).addr = off.bytes := by
    rw [haddr, ← hoff]
  have hbound' : off.raw + len.raw ≤ (shared.mem.memory.allocations[id.id.toNat]'hlt).data.length := by
    unfold Size.bytesNat at hbound hlen; omega
  have hbnd : Bool.or (decide (ptr.addr - (shared.mem.memory.allocations[id.id.toNat]'hlt).addr < 0))
      (decide (ptr.addr - (shared.mem.memory.allocations[id.id.toNat]'hlt).addr + len.bytes >
      (shared.mem.memory.allocations[id.id.toNat]'hlt).size.bytes)) = false := by
    rw [hsub]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    change ¬ ((off.raw : Int) < 0) ∧
      ¬ ((off.raw : Int) + (len.raw : Int) > ((shared.mem.memory.allocations[id.id.toNat]'hlt).data.length : Int))
    constructor <;> omega
  have hfrom : Size.fromBytes (ptr.addr - (shared.mem.memory.allocations[id.id.toNat]'hlt).addr) = some off := by
    rw [hsub]; unfold Size.fromBytes Size.bytes
    have hge : ¬ (↑off.raw < (0 : Int)) := by omega
    simp [hge, Int.toNat_natCast]
  have hcp_ok : (shared.mem.memory.checkPtr ptr len).run = .ret (.ok (some (id, (), off))) := by
    unfold BasicMemory.checkPtr
    simp only [hnz, Bool.false_eq_true, ↓reduceIte, hprov,
      liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
      Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, ITree.pure]
    rw [hidx]; simp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont,
      hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbnd, hfrom, Option.unwrapM]; rfl
  constructor
  · exact hcp_ok
  · change shared.mem.memory.isDereferenceable ptr len = .ret true
    rw [← BasicMemory.isOk_dereferenceable]
    unfold ResultPanicM.isOk ResultM.isOk
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, Pure.pure, ExceptT.pure, ITree.pure]
    change ITree.bind (ExceptT.mk (ITree.bind (shared.mem.memory.checkPtr ptr len).run _)) _ = _
    rw [hcp_ok]; rfl

private theorem basicMem_phys_load_ok (T : Type) [Target T]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (len : Size) (align : Align) (id : AllocId) (off : Offset) (bs : List ByteVal)
    (hal : align.isAligned ptr.addr = true)
    (h0 : 0 ≤ id.id) (hlt : id.id.toNat < shared.mem.memory.allocations.length)
    (hbound : off.bytesNat + bs.length ≤ (shared.mem.memory.allocations[id.id.toNat]'hlt).data.length)
    (hslice : ((shared.mem.memory.allocations[id.id.toNat]'hlt).data.drop off.bytesNat).take bs.length = bs)
    (hlen : len.bytesNat = bs.length)
    (hcp : (shared.mem.memory.checkPtr ptr len).run = .ret (.ok (some (id, (), off)))) :
    (shared.mem.memory.load ptr len align (fun () () _ => pure ())).run =
      .ret (.ok (bs, shared.mem.memory)) := by
  have hbound' : off.bytesNat + len.bytesNat ≤ (shared.mem.memory.allocations[id.id.toNat]'hlt).data.length := by
    unfold Size.bytesNat at *; omega
  have hidx := specList_indexAtM_eq_ret shared.mem.memory.allocations id.id h0 hlt
  have hsub := _root_.MiniRust.subsliceWithLengthM_eq_ret
    (shared.mem.memory.allocations[id.id.toNat]'hlt).data off.bytes len.bytes
    (Int.natCast_nonneg off.raw) (Int.natCast_nonneg len.raw)
    (by simpa [Size.bytesNat, Size.bytes] using hbound')
  have hset := specList_setM_eq_ret shared.mem.memory.allocations id.id
    { shared.mem.memory.allocations[id.id.toNat]'hlt with extra := () } h0 hlt
  have hset_eq : shared.mem.memory.allocations.set id.id.toNat
      { shared.mem.memory.allocations[id.id.toNat]'hlt with extra := () } =
      shared.mem.memory.allocations :=
    list_set_eq_self _ _ (List.getElem?_eq_getElem hlt)
  have hnot_al : (!align.isAligned ptr.addr) = false := by simp [hal]
  unfold BasicMemory.load
  simp only [hnot_al, Bool.false_eq_true, ↓reduceIte,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure,
    ITree.pure, ITree.bind]
  change ITree.bind (shared.mem.memory.checkPtr ptr len).run _ = _
  rw [hcp]; simp only [ITree.bind, ExceptT.bindCont]
  rw [hidx]; simp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont]
  rw [hsub]; simp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont]
  rw [hset]; simp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont]
  rw [hset_eq]
  have hslice_eq : List.take len.bytesNat (List.drop off.bytesNat (shared.mem.memory.allocations[id.id.toNat]'hlt).data) = bs := by
    unfold Size.bytesNat at hlen ⊢; rw [hlen]; exact hslice
  have hoff_nat : off.bytes.toNat = off.bytesNat := Int.toNat_natCast off.raw
  have hlen_nat : len.bytes.toNat = len.bytesNat := Int.toNat_natCast len.raw
  rw [hoff_nat, hlen_nat, hslice_eq]

theorem basicMem_atomicLoad_zero (T : Type) [Target T] (shared : SharedMem (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (hal : align.isAligned ptr.addr = true) (hz : len.isZero = true) :
    (shared.mem.atomicLoad ptr len align).run = .ret (.ok ([], shared.mem)) := by
  unfold ConcurrentMemory.atomicLoad Memory.load
  dsimp only [instMemoryBasicMemOfTarget]
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, Pure.pure, ExceptT.pure, ITree.pure]
  change ITree.bind (shared.mem.memory.load ptr len align (fun () () _ => pure ())).run _ = _
  have hnot_al : (!align.isAligned ptr.addr) = false := by simp [hal]
  unfold BasicMemory.load BasicMemory.checkPtr
  simp only [hnot_al, hz, ↓reduceIte, Bool.false_eq_true,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure,
    ITree.pure, ITree.bind]

theorem basicMem_load_zero (T : Type) [Target T] (shared : SharedMem (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align) (atomicity : Atomicity)
    (hal : align.isAligned ptr.addr = true) (hz : len.isZero = true) :
    (shared.mem.load ptr len align atomicity).run = .ret (.ok ([], shared.mem)) :=
  basicMem_atomicLoad_zero T shared ptr len align hal hz

theorem basicMem_beginNaLoad_zero (T : Type) [Target T] (shared : SharedMem (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (hal : align.isAligned ptr.addr = true) (hz : len.isZero = true) :
    (shared.mem.beginNaLoad ptr len align).run = .ret (.ok ([], none, shared.mem)) := by
  unfold ConcurrentMemory.beginNaLoad Memory.load
  dsimp only [instMemoryBasicMemOfTarget]
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, Pure.pure, ExceptT.pure, ITree.pure]
  change ITree.bind (shared.mem.memory.load ptr len align (fun () () _ => pure ())).run _ = _
  have hnot_al : (!align.isAligned ptr.addr) = false := by simp [hal]
  unfold BasicMemory.load BasicMemory.checkPtr
  simp only [hnot_al, hz, ↓reduceIte, Bool.false_eq_true,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure,
    ITree.pure, ITree.bind]

theorem basicMem_atomicLoad_step (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (len : Size) (align : Align)
    (id : AllocId) (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (off : Offset) (dq : DFrac) (bs : List ByteVal)
    (hal : align.isAligned ptr.addr = true) (hprov : ptr.provenance = some (id, ()))
    (hoff : off.bytes = ptr.addr - base_addr) (hlen : len.bytesNat = bs.length) (hne : bs ≠ []) :
    ⊢@{IProp GF} basicMemInterp T shared -∗
      alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
      alloc_slice_pts (T := T) id off dq bs -∗
      ⌜(shared.mem.atomicLoad ptr len align).run = .ret (.ok (bs, shared.mem))⌝ ∗
        basicMemInterp T shared ∗
        alloc_slice_pts (T := T) id off dq bs := by
  iintro Hinterp Hinfo Hslice
  ihave %hderef := basicMem_deref_step T shared ptr len id kind base_addr alloc_sz alloc_al off dq bs hprov hoff hlen hne $$ Hinterp Hinfo Hslice
  ihave %hl := basicMem_lookup_slice T shared id kind base_addr alloc_sz alloc_al off dq bs hne $$ Hinterp Hinfo Hslice
  obtain ⟨h0, hlt, _, _, haddr, _, _, hbound, hslice⟩ := hl
  unfold basicMemInterp
  icases Hinterp with ⟨%hwf, Hbytes, HinfoA, Hfree, Hexp, HexpM, %tickets, %hmatch, Htickets, HticketsM⟩
  icases (entails_pure_keep (no_race_active_accesses_aux (T := T)
      shared.mem.memory.allocations shared.mem.active_accesses shared.mem.next_access_id tickets
      hmatch .Load .Atomic id base_addr ptr.addr off len dq bs hlt haddr hoff hlen
      (fun h => by cases h))) $$ [HticketsM Hslice] with ⟨%hnorace, HticketsM, Hslice⟩
  · isplitl [HticketsM]; · iexact HticketsM
    iexact Hslice
  isplitr
  · ipureintro
    have hmem_load := basicMem_phys_load_ok T shared ptr len align id off bs hal h0 hlt hbound hslice hlen hderef.1
    have hnz : len.isZero = false := by
      unfold Size.isZero; unfold Size.bytesNat at hlen
      rw [Bool.eq_false_iff]; simp only [ne_eq, beq_iff_eq]
      intro h; rw [h] at hlen; exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
    unfold ConcurrentMemory.atomicLoad Memory.load
    dsimp only [instMemoryBasicMemOfTarget]
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, Pure.pure, ExceptT.pure, ITree.pure]
    change ITree.bind (shared.mem.memory.load ptr len align (fun () () _ => pure ())).run _ = _
    rw [hmem_load]
    simp only [ITree.bind, ExceptT.bindCont, hnz, Bool.false_eq_true, ↓reduceIte, hprov,
      Memory.allocId, hnorace]
    rfl
  · isplitl [Hbytes HinfoA Hfree Hexp HexpM Htickets HticketsM]
    · isplitr; · ipureintro; exact hwf
      isplitl [Hbytes]; · iexact Hbytes
      isplitl [HinfoA]; · iexact HinfoA
      isplitl [Hfree]; · iexact Hfree
      isplitl [Hexp]; · iexact Hexp
      isplitl [HexpM]; · iexact HexpM
      iexists tickets
      isplitr; · ipureintro; exact hmatch
      isplitl [Htickets]; · iexact Htickets
      iexact HticketsM
    · iexact Hslice

theorem basicMem_load_step (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (len : Size) (align : Align) (atomicity : Atomicity)
    (id : AllocId) (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (off : Offset) (dq : DFrac) (bs : List ByteVal)
    (hal : align.isAligned ptr.addr = true) (hprov : ptr.provenance = some (id, ()))
    (hoff : off.bytes = ptr.addr - base_addr) (hlen : len.bytesNat = bs.length) (hne : bs ≠ []) :
    ⊢@{IProp GF} basicMemInterp T shared -∗
      alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
      alloc_slice_pts (T := T) id off dq bs -∗
      ⌜(shared.mem.load ptr len align atomicity).run = .ret (.ok (bs, shared.mem))⌝ ∗
        basicMemInterp T shared ∗
        alloc_slice_pts (T := T) id off dq bs :=
  basicMem_atomicLoad_step T shared ptr len align id kind base_addr alloc_sz alloc_al off dq bs hal hprov hoff hlen hne

theorem basicMem_beginNaLoad_step (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (len : Size) (align : Align)
    (id : AllocId) (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (off : Offset) (dq : DFrac) (bs : List ByteVal)
    (hal : align.isAligned ptr.addr = true) (hprov : ptr.provenance = some (id, ()))
    (hoff : off.bytes = ptr.addr - base_addr) (hlen : len.bytesNat = bs.length) (hne : bs ≠ []) :
    let tok := shared.mem.next_access_id;
    let acc : Access := { ty := .Load, atomicity := .None, alloc_id := id, addr := ptr.addr, len := len };
    let mem' : ConcurrentMemory (BasicMem T) := {
      memory := shared.mem.memory
      active_accesses := shared.mem.active_accesses.push (tok, acc)
      next_access_id := tok + 1
    };
    ⊢@{IProp GF} basicMemInterp T shared -∗
      alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
      alloc_slice_pts (T := T) id off dq bs ==∗
      ⌜(shared.mem.beginNaLoad ptr len align).run = .ret (.ok (bs, some tok, mem'))⌝ ∗
        basicMemInterp T { shared with mem := mem' } ∗
        access_ticket (T := T) tok (AccessTicket.mk id off dq bs .Load) := by
  intro tok acc mem'
  iintro Hinterp Hinfo Hslice
  ihave %hderef := basicMem_deref_step T shared ptr len id kind base_addr alloc_sz alloc_al off dq bs hprov hoff hlen hne $$ Hinterp Hinfo Hslice
  ihave %hl := basicMem_lookup_slice T shared id kind base_addr alloc_sz alloc_al off dq bs hne $$ Hinterp Hinfo Hslice
  obtain ⟨h0, hlt, _, _, haddr, _, _, hbound, hslice⟩ := hl
  unfold basicMemInterp
  icases Hinterp with ⟨%hwf, Hbytes, HinfoA, Hfree, Hexp, HexpM, %tickets, %hmatch, Htickets, HticketsM⟩
  icases (entails_pure_keep (no_race_active_accesses_aux (T := T)
      shared.mem.memory.allocations shared.mem.active_accesses shared.mem.next_access_id tickets
      hmatch .Load .None id base_addr ptr.addr off len dq bs hlt haddr hoff hlen
      (fun h => nomatch h))) $$ [HticketsM Hslice] with ⟨%hnorace, HticketsM, Hslice⟩
  · isplitl [HticketsM]; · iexact HticketsM
    iexact Hslice
  have hnone : Iris.Std.get? tickets tok = none := by
    cases hg : Iris.Std.get? tickets tok with
    | none => rfl
    | some e => exact absurd (hmatch.2 tok e hg).1 (Nat.lt_irrefl _)
  let eNew : AccessTicket := ⟨id, off, dq, bs, .Load⟩
  imod ghost_map_insert (γ := G.ticketsName) (m := tickets) tok eNew hnone $$ Htickets with ⟨Htickets', Htok⟩
  imodintro
  have hpos : bs.length > 0 := by cases bs with | nil => exact absurd rfl hne | cons _ _ => simp
  isplitr
  · ipureintro
    have hmem_load := basicMem_phys_load_ok T shared ptr len align id off bs hal h0 hlt hbound hslice hlen hderef.1
    have hnz : len.isZero = false := by
      unfold Size.isZero; unfold Size.bytesNat at hlen
      rw [Bool.eq_false_iff]; simp only [ne_eq, beq_iff_eq]
      intro h; rw [h] at hlen; exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
    unfold ConcurrentMemory.beginNaLoad Memory.load
    dsimp only [instMemoryBasicMemOfTarget]
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, Pure.pure, ExceptT.pure, ITree.pure]
    change ITree.bind (shared.mem.memory.load ptr len align (fun () () _ => pure ())).run _ = _
    rw [hmem_load]
    simp only [ITree.bind, ExceptT.bindCont, hnz, Bool.false_eq_true, ↓reduceIte, hprov,
      Memory.allocId, hnorace]
    rfl
  · isplitl [Hbytes HinfoA Hfree Hexp HexpM Htickets' HticketsM Hslice]
    · dsimp only [mem']
      isplitr; · ipureintro; exact hwf
      isplitl [Hbytes]; · iexact Hbytes
      isplitl [HinfoA]; · iexact HinfoA
      isplitl [Hfree]; · iexact Hfree
      isplitl [Hexp]; · iexact Hexp
      isplitl [HexpM]; · iexact HexpM
      iexists (Iris.Std.insert tickets tok eNew)
      isplitr
      · ipureintro
        exact activeAccessesMatch_push_access hmatch acc eNew rfl rfl rfl h0 hlt
          (by dsimp only [acc, eNew]; rw [haddr, hoff, Int.add_comm, Int.sub_add_cancel]) hlen hpos
      isplitl [Htickets']; · iexact Htickets'
      iapply (BigSepM.bigSepM_insert (Φ := fun _ e => ticketOwned T e) hnone).mpr
      isplitl [Hslice]
      · unfold ticketOwned; dsimp only [eNew]
        isplitr; · ipureintro; exact ⟨(fun h => by cases h), hpos⟩
        iexact Hslice
      · iexact HticketsM
    · unfold access_ticket; iexact Htok

theorem basicMem_atomicStore_zero (T : Type) [Target T] (shared : SharedMem (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (align : Align)
    (hal : align.isAligned ptr.addr = true) :
    (shared.mem.atomicStore ptr [] align).run = .ret (.ok shared.mem) := by
  have hsz : Size.fromBytes (SpecList.len ([] : SpecList ByteVal)) = some ⟨0⟩ := rfl
  unfold ConcurrentMemory.atomicStore Memory.store
  dsimp only [instMemoryBasicMemOfTarget]
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, ITree.pure]
  rw [hsz]
  simp only [Option.unwrapM]
  change ITree.bind (shared.mem.memory.store ptr [] align (fun () () _ => pure ())).run _ = _
  have hnot_al : (!align.isAligned ptr.addr) = false := by simp [hal]
  unfold BasicMemory.store BasicMemory.checkPtr Size.isZero
  simp only [hnot_al, Bool.false_eq_true, ↓reduceIte,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure,
    ITree.pure, ITree.bind, hsz, Option.unwrapM]
  rfl

theorem basicMem_store_zero (T : Type) [Target T] (shared : SharedMem (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (align : Align) (atomicity : Atomicity)
    (hal : align.isAligned ptr.addr = true) :
    (shared.mem.store ptr [] align atomicity).run = .ret (.ok shared.mem) :=
  basicMem_atomicStore_zero T shared ptr align hal

theorem basicMem_beginNaStore_zero (T : Type) [Target T] (shared : SharedMem (BasicMem T))
    (ptr : ThinPointer (BasicProvenance Unit)) (align : Align)
    (hal : align.isAligned ptr.addr = true) :
    (shared.mem.beginNaStore ptr [] align).run = .ret (.ok (none, shared.mem)) := by
  have hsz : Size.fromBytes (SpecList.len ([] : SpecList ByteVal)) = some ⟨0⟩ := rfl
  unfold ConcurrentMemory.beginNaStore Memory.store
  dsimp only [instMemoryBasicMemOfTarget]
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
    Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, ITree.pure]
  rw [hsz]
  simp only [Option.unwrapM]
  change ITree.bind (shared.mem.memory.store ptr [] align (fun () () _ => pure ())).run _ = _
  have hnot_al : (!align.isAligned ptr.addr) = false := by simp [hal]
  unfold BasicMemory.store BasicMemory.checkPtr Size.isZero
  simp only [hnot_al, Bool.false_eq_true, ↓reduceIte,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure,
    ITree.pure, ITree.bind, hsz, Option.unwrapM]
  rfl

theorem basicMem_atomicStore_step (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (new_bs : List ByteVal) (align : Align)
    (id : AllocId) (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (off : Offset) (old_bs : List ByteVal)
    (hal : align.isAligned ptr.addr = true) (hprov : ptr.provenance = some (id, ()))
    (hoff : off.bytes = ptr.addr - base_addr) (hlen : new_bs.length = old_bs.length) (hne : new_bs ≠ []) :
    ⊢@{IProp GF} basicMemInterp T shared -∗
      alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
      alloc_slice_pts (T := T) id off (.own 1) old_bs ==∗
      ∃ mem' : ConcurrentMemory (BasicMem T),
        ⌜(shared.mem.atomicStore ptr new_bs align).run = .ret (.ok mem')⌝ ∗
        basicMemInterp T { shared with mem := mem' } ∗
        alloc_slice_pts (T := T) id off (.own 1) new_bs := by
  have hoff_mk : off = ⟨off.bytesNat⟩ := by cases off; rfl
  rw [hoff_mk] at *
  iintro Hinterp Hinfo Hslice
  have hne_old : old_bs ≠ [] := by intro h; rw [h, List.length_nil] at hlen; exact hne (List.eq_nil_of_length_eq_zero hlen)
  let len : Size := ⟨new_bs.length⟩
  have hlen_old : len.bytesNat = old_bs.length := hlen
  have hoff_bytes : ({ raw := off.bytesNat } : Offset).bytes = off.bytes := by cases off; rfl
  ihave %hderef := basicMem_deref_step T shared ptr len id kind base_addr alloc_sz alloc_al ⟨off.bytesNat⟩ (.own 1) old_bs hprov hoff hlen_old hne_old $$ Hinterp Hinfo Hslice
  ihave %hl := basicMem_lookup_slice T shared id kind base_addr alloc_sz alloc_al ⟨off.bytesNat⟩ (.own 1) old_bs hne_old $$ Hinterp Hinfo Hslice
  obtain ⟨h0, hlt, hlive, _, haddr, _, _, hbound, _⟩ := hl
  have hbound' : off.bytes.toNat + new_bs.length ≤ (shared.mem.memory.allocations[id.id.toNat]'hlt).data.length := by
    have : off.bytes.toNat = off.bytesNat := Int.toNat_natCast off.raw
    rw [this, hlen]; exact hbound
  have hw := _root_.MiniRust.writeSubsliceAtIndexM_eq_ret
    (shared.mem.memory.allocations[id.id.toNat]'hlt).data new_bs off.bytes (Int.natCast_nonneg off.raw) hbound'
  let data' := (shared.mem.memory.allocations[id.id.toNat]'hlt).data.take off.bytes.toNat ++ new_bs ++
    (shared.mem.memory.allocations[id.id.toNat]'hlt).data.drop (off.bytes.toNat + new_bs.length)
  have hlen_data' : data'.length = (shared.mem.memory.allocations[id.id.toNat]'hlt).data.length := by
    have ⟨_, _, _, hl'⟩ := _root_.MiniRust.writeSubsliceAtIndexM_spec _ _ _ _ hw; exact hl'
  let newA : Allocation Unit Unit := { shared.mem.memory.allocations[id.id.toNat]'hlt with data := data' }
  let allocs' := shared.mem.memory.allocations.set id.id.toNat newA
  let mem' : ConcurrentMemory (BasicMem T) := {
    shared.mem with memory := { allocations := allocs' } }
  unfold basicMemInterp
  icases Hinterp with ⟨%hwf, Hbytes, HinfoA, Hfree, Hexp, HexpM, %tickets, %hmatch, Htickets, HticketsM⟩
  icases (entails_pure_keep (no_race_active_accesses_aux (T := T)
      shared.mem.memory.allocations shared.mem.active_accesses shared.mem.next_access_id tickets
      hmatch .Store .Atomic id base_addr ptr.addr ⟨off.bytesNat⟩ len (.own 1) old_bs hlt haddr hoff hlen_old
      (fun _ => rfl))) $$ [HticketsM Hslice] with ⟨%hnorace, HticketsM, Hslice⟩
  · isplitl [HticketsM]; · iexact HticketsM
    iexact Hslice
  imod bytes_update_slice (T := T) id off.bytesNat old_bs new_bs (allocsBytesMap shared.mem.memory.allocations) hlen.symm $$ Hbytes Hslice with ⟨Hbytes', Hslice'⟩
  imodintro
  iexists mem'
  isplitr
  · ipureintro
    have hsz : Size.fromBytes (SpecList.len new_bs) = some len := by
      unfold Size.fromBytes SpecList.len
      have hge : ¬ ((new_bs.length : Int) < 0) := by omega
      simp [hge, Int.toNat_natCast]; rfl
    have hidx := specList_indexAtM_eq_ret shared.mem.memory.allocations id.id h0 hlt
    have hset := specList_setM_eq_ret shared.mem.memory.allocations id.id newA h0 hlt
    have hw' : (shared.mem.memory.allocations[id.id.toNat]'hlt).data.writeSubsliceAtIndexM
        ({ raw := off.bytesNat } : Offset).bytes new_bs = .ret data' := by
      rw [hoff_bytes]; exact hw
    have hmem_store : (shared.mem.memory.store ptr new_bs align (fun () () _ => pure ())).run =
        .ret (.ok { allocations := allocs' }) := by
      have hnot_al : (!align.isAligned ptr.addr) = false := by simp [hal]
      unfold BasicMemory.store
      simp only [hnot_al, Bool.false_eq_true, ↓reduceIte, hsz, Option.unwrapM,
        liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure,
        ITree.pure, ITree.bind]
      change ITree.bind (shared.mem.memory.checkPtr ptr len).run _ = _
      rw [hderef.1]; simp only [ITree.bind, ExceptT.bindCont]
      rw [hidx]; simp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont]
      rw [hw']; simp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont]
      rw [hset]; simp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont]
      rfl
    have hnz : len.isZero = false := by
      unfold Size.isZero; rw [Bool.eq_false_iff]; simp only [ne_eq, beq_iff_eq]
      intro h; exact hne (List.eq_nil_of_length_eq_zero h)
    unfold ConcurrentMemory.atomicStore Memory.store
    dsimp only [instMemoryBasicMemOfTarget]
    simp only [hsz, Option.unwrapM, liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
      Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, ITree.pure, ITree.bind]
    change ITree.bind (shared.mem.memory.store ptr new_bs align (fun () () _ => pure ())).run _ = _
    rw [hmem_store]
    simp only [ITree.bind, ExceptT.bindCont, hnz, Bool.false_eq_true, ↓reduceIte, hprov,
      Memory.allocId, hnorace]
    rfl
  have hwf' : BasicMemWf T mem'.memory := by
    intro j hj
    dsimp only [mem', allocs'] at hj ⊢
    rw [List.length_set] at hj
    by_cases heq : j = id.id.toNat
    · subst heq; rw [List.getElem_set_self]
      have hwj := hwf id.id.toNat hlt
      have hsz_eq : newA.size = (shared.mem.memory.allocations[id.id.toNat]'hlt).size := by
        unfold Allocation.size; simp [newA, hlen_data']
      dsimp only [newA] at hsz_eq ⊢; rw [hsz_eq]
      exact ⟨hwj.1, hwj.2.1, Int.natCast_nonneg _, hlen_data'.symm ▸ hwj.2.2.2.1, hwj.2.2.2.2⟩
    · rw [List.getElem_set_ne (Ne.symm heq)]; exact hwf j hj
  have hstore_b : allocsBytesMap allocs' = insertSliceBytes id.id off.bytesNat new_bs (allocsBytesMap shared.mem.memory.allocations) := by
    have h1 := allocsBytesMap_set_store shared.mem.memory.allocations id.id.toNat hlt hlive off.bytes new_bs data' hw
    have hmax : (id.id.toNat : Int) = id.id := Int.toNat_of_nonneg h0
    have hnat : off.bytes.toNat = off.bytesNat := Int.toNat_natCast off.raw
    rw [hmax, hnat] at h1
    exact h1
  have hstore_i : allocsInfoMap allocs' = allocsInfoMap shared.mem.memory.allocations :=
    allocsInfoMap_set_preserved _ _ hlt newA rfl rfl (by unfold Allocation.size; simp [newA, hlen_data']) rfl
  have hstore_f : allocsFreeMap allocs' = allocsFreeMap shared.mem.memory.allocations :=
    allocsFreeMap_set_preserved _ _ hlt newA rfl rfl (by unfold Allocation.size; simp [newA, hlen_data'])
  isplitl [Hbytes' HinfoA Hfree Hexp HexpM Htickets HticketsM]
  · dsimp only [mem']; rw [hstore_b, hstore_i, hstore_f]
    isplitr; · ipureintro; exact hwf'
    isplitl [Hbytes']; · iexact Hbytes'
    isplitl [HinfoA]; · iexact HinfoA
    isplitl [Hfree]; · iexact Hfree
    isplitl [Hexp]; · iexact Hexp
    isplitl [HexpM]; · iexact HexpM
    iexists tickets
    isplitr; · ipureintro; exact activeAccessesMatch_set_alloc hmatch id.id.toNat hlt newA rfl
    isplitl [Htickets]; · iexact Htickets
    iexact HticketsM
  iexact Hslice'

theorem basicMem_store_step (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (new_bs : List ByteVal) (align : Align) (atomicity : Atomicity)
    (id : AllocId) (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (off : Offset) (old_bs : List ByteVal)
    (hal : align.isAligned ptr.addr = true) (hprov : ptr.provenance = some (id, ()))
    (hoff : off.bytes = ptr.addr - base_addr) (hlen : new_bs.length = old_bs.length) (hne : new_bs ≠ []) :
    ⊢@{IProp GF} basicMemInterp T shared -∗
      alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
      alloc_slice_pts (T := T) id off (.own 1) old_bs ==∗
      ∃ mem' : ConcurrentMemory (BasicMem T),
        ⌜(shared.mem.store ptr new_bs align atomicity).run = .ret (.ok mem')⌝ ∗
        basicMemInterp T { shared with mem := mem' } ∗
        alloc_slice_pts (T := T) id off (.own 1) new_bs :=
  basicMem_atomicStore_step T shared ptr new_bs align id kind base_addr alloc_sz alloc_al off old_bs hal hprov hoff hlen hne

theorem basicMem_beginNaStore_step (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (new_bs : List ByteVal) (align : Align)
    (id : AllocId) (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (off : Offset) (old_bs : List ByteVal)
    (hal : align.isAligned ptr.addr = true) (hprov : ptr.provenance = some (id, ()))
    (hoff : off.bytes = ptr.addr - base_addr) (hlen : new_bs.length = old_bs.length) (hne : new_bs ≠ []) :
    ⊢@{IProp GF} basicMemInterp T shared -∗
      alloc_info (T := T) id kind base_addr alloc_sz alloc_al -∗
      alloc_slice_pts (T := T) id off (.own 1) old_bs ==∗
      ∃ (tok : AccessId) (mem' : ConcurrentMemory (BasicMem T)),
        ⌜(shared.mem.beginNaStore ptr new_bs align).run = .ret (.ok (some tok, mem'))⌝ ∗
        basicMemInterp T { shared with mem := mem' } ∗
        access_ticket (T := T) tok ⟨id, off, .own 1, new_bs, .Store⟩ := by
  have hoff_mk : off = ⟨off.bytesNat⟩ := by cases off; rfl
  rw [hoff_mk] at *
  iintro Hinterp Hinfo Hslice
  have hne_old : old_bs ≠ [] := by intro h; rw [h, List.length_nil] at hlen; exact hne (List.eq_nil_of_length_eq_zero hlen)
  let len : Size := ⟨new_bs.length⟩
  have hlen_old : len.bytesNat = old_bs.length := hlen
  have hoff_bytes : ({ raw := off.bytesNat } : Offset).bytes = off.bytes := by cases off; rfl
  ihave %hderef := basicMem_deref_step T shared ptr len id kind base_addr alloc_sz alloc_al ⟨off.bytesNat⟩ (.own 1) old_bs hprov hoff hlen_old hne_old $$ Hinterp Hinfo Hslice
  ihave %hl := basicMem_lookup_slice T shared id kind base_addr alloc_sz alloc_al ⟨off.bytesNat⟩ (.own 1) old_bs hne_old $$ Hinterp Hinfo Hslice
  obtain ⟨h0, hlt, hlive, _, haddr, _, _, hbound, _⟩ := hl
  have hbound' : off.bytes.toNat + new_bs.length ≤ (shared.mem.memory.allocations[id.id.toNat]'hlt).data.length := by
    have : off.bytes.toNat = off.bytesNat := Int.toNat_natCast off.raw
    rw [this, hlen]; exact hbound
  have hw := _root_.MiniRust.writeSubsliceAtIndexM_eq_ret
    (shared.mem.memory.allocations[id.id.toNat]'hlt).data new_bs off.bytes (Int.natCast_nonneg off.raw) hbound'
  let data' := (shared.mem.memory.allocations[id.id.toNat]'hlt).data.take off.bytes.toNat ++ new_bs ++
    (shared.mem.memory.allocations[id.id.toNat]'hlt).data.drop (off.bytes.toNat + new_bs.length)
  have hlen_data' : data'.length = (shared.mem.memory.allocations[id.id.toNat]'hlt).data.length := by
    have ⟨_, _, _, hl'⟩ := _root_.MiniRust.writeSubsliceAtIndexM_spec _ _ _ _ hw; exact hl'
  let newA : Allocation Unit Unit := { shared.mem.memory.allocations[id.id.toNat]'hlt with data := data' }
  let allocs' := shared.mem.memory.allocations.set id.id.toNat newA
  let tok := shared.mem.next_access_id
  let acc : Access := { ty := .Store, atomicity := .None, alloc_id := id, addr := ptr.addr, len := len }
  let mem' : ConcurrentMemory (BasicMem T) := {
    memory := { allocations := allocs' }
    active_accesses := shared.mem.active_accesses.push (tok, acc)
    next_access_id := tok + 1
  }
  unfold basicMemInterp
  icases Hinterp with ⟨%hwf, Hbytes, HinfoA, Hfree, Hexp, HexpM, %tickets, %hmatch, Htickets, HticketsM⟩
  icases (entails_pure_keep (no_race_active_accesses_aux (T := T)
      shared.mem.memory.allocations shared.mem.active_accesses shared.mem.next_access_id tickets
      hmatch .Store .None id base_addr ptr.addr ⟨off.bytesNat⟩ len (.own 1) old_bs hlt haddr hoff hlen_old
      (fun _ => rfl))) $$ [HticketsM Hslice] with ⟨%hnorace, HticketsM, Hslice⟩
  · isplitl [HticketsM]; · iexact HticketsM
    iexact Hslice
  have hnone : Iris.Std.get? tickets tok = none := by
    cases hg : Iris.Std.get? tickets tok with
    | none => rfl
    | some e => exact absurd (hmatch.2 tok e hg).1 (Nat.lt_irrefl _)
  let eNew : AccessTicket := ⟨id, ⟨off.bytesNat⟩, .own 1, new_bs, .Store⟩
  imod bytes_update_slice (T := T) id off.bytesNat old_bs new_bs (allocsBytesMap shared.mem.memory.allocations) hlen.symm $$ Hbytes Hslice with ⟨Hbytes', Hslice'⟩
  imod ghost_map_insert (γ := G.ticketsName) (m := tickets) tok eNew hnone $$ Htickets with ⟨Htickets', Htok⟩
  imodintro
  iexists tok; iexists mem'
  have hpos : new_bs.length > 0 := by cases new_bs with | nil => exact absurd rfl hne | cons _ _ => simp
  isplitr
  · ipureintro
    have hsz : Size.fromBytes (SpecList.len new_bs) = some len := by
      unfold Size.fromBytes SpecList.len
      have hge : ¬ ((new_bs.length : Int) < 0) := by omega
      simp [hge, Int.toNat_natCast]; rfl
    have hidx := specList_indexAtM_eq_ret shared.mem.memory.allocations id.id h0 hlt
    have hset := specList_setM_eq_ret shared.mem.memory.allocations id.id newA h0 hlt
    have hw' : (shared.mem.memory.allocations[id.id.toNat]'hlt).data.writeSubsliceAtIndexM
        ({ raw := off.bytesNat } : Offset).bytes new_bs = .ret data' := by
      rw [hoff_bytes]; exact hw
    have hmem_store : (shared.mem.memory.store ptr new_bs align (fun () () _ => pure ())).run =
        .ret (.ok { allocations := allocs' }) := by
      have hnot_al : (!align.isAligned ptr.addr) = false := by simp [hal]
      unfold BasicMemory.store
      simp only [hnot_al, Bool.false_eq_true, ↓reduceIte, hsz, Option.unwrapM,
        liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure,
        ITree.pure, ITree.bind]
      change ITree.bind (shared.mem.memory.checkPtr ptr len).run _ = _
      rw [hderef.1]; simp only [ITree.bind, ExceptT.bindCont]
      rw [hidx]; simp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont]
      rw [hw']; simp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont]
      rw [hset]; simp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont]
      rfl
    have hnz : len.isZero = false := by
      unfold Size.isZero; rw [Bool.eq_false_iff]; simp only [ne_eq, beq_iff_eq]
      intro h; exact hne (List.eq_nil_of_length_eq_zero h)
    unfold ConcurrentMemory.beginNaStore Memory.store
    dsimp only [instMemoryBasicMemOfTarget]
    simp only [hsz, Option.unwrapM, liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
      Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, ITree.pure, ITree.bind]
    change ITree.bind (shared.mem.memory.store ptr new_bs align (fun () () _ => pure ())).run _ = _
    rw [hmem_store]
    simp only [ITree.bind, ExceptT.bindCont, hnz, Bool.false_eq_true, ↓reduceIte, hprov,
      Memory.allocId, hnorace]
    rfl
  have hwf' : BasicMemWf T mem'.memory := by
    intro j hj
    dsimp only [mem', allocs'] at hj ⊢
    rw [List.length_set] at hj
    by_cases heq : j = id.id.toNat
    · subst heq; rw [List.getElem_set_self]
      have hwj := hwf id.id.toNat hlt
      have hsz_eq : newA.size = (shared.mem.memory.allocations[id.id.toNat]'hlt).size := by
        unfold Allocation.size; simp [newA, hlen_data']
      dsimp only [newA] at hsz_eq ⊢; rw [hsz_eq]
      exact ⟨hwj.1, hwj.2.1, Int.natCast_nonneg _, hlen_data'.symm ▸ hwj.2.2.2.1, hwj.2.2.2.2⟩
    · rw [List.getElem_set_ne (Ne.symm heq)]; exact hwf j hj
  have hstore_b : allocsBytesMap allocs' = insertSliceBytes id.id off.bytesNat new_bs (allocsBytesMap shared.mem.memory.allocations) := by
    have h1 := allocsBytesMap_set_store shared.mem.memory.allocations id.id.toNat hlt hlive off.bytes new_bs data' hw
    have hmax : (id.id.toNat : Int) = id.id := Int.toNat_of_nonneg h0
    have hnat : off.bytes.toNat = off.bytesNat := Int.toNat_natCast off.raw
    rw [hmax, hnat] at h1
    exact h1
  have hstore_i : allocsInfoMap allocs' = allocsInfoMap shared.mem.memory.allocations :=
    allocsInfoMap_set_preserved _ _ hlt newA rfl rfl (by unfold Allocation.size; simp [newA, hlen_data']) rfl
  have hstore_f : allocsFreeMap allocs' = allocsFreeMap shared.mem.memory.allocations :=
    allocsFreeMap_set_preserved _ _ hlt newA rfl rfl (by unfold Allocation.size; simp [newA, hlen_data'])
  isplitl [Hbytes' HinfoA Hfree Hexp HexpM Htickets' HticketsM Hslice']
  · dsimp only [mem']; rw [hstore_b, hstore_i, hstore_f]
    isplitr; · ipureintro; exact hwf'
    isplitl [Hbytes']; · iexact Hbytes'
    isplitl [HinfoA]; · iexact HinfoA
    isplitl [Hfree]; · iexact Hfree
    isplitl [Hexp]; · iexact Hexp
    isplitl [HexpM]; · iexact HexpM
    iexists (Iris.Std.insert tickets tok eNew)
    isplitr
    · ipureintro
      have hm1 := activeAccessesMatch_set_alloc hmatch id.id.toNat hlt newA rfl
      have hlt' : id.id.toNat < allocs'.length := by simp [allocs', hlt]
      have haddr' : (allocs'[id.id.toNat]'hlt').addr = base_addr := by
        simp [allocs', newA, haddr]
      exact activeAccessesMatch_push_access hm1 acc eNew rfl rfl rfl h0 hlt'
        (by dsimp only [acc, eNew]; rw [haddr', hoff_bytes, hoff, Int.add_comm, Int.sub_add_cancel]) rfl hpos
    isplitl [Htickets']; · iexact Htickets'
    iapply (BigSepM.bigSepM_insert (Φ := fun _ e => ticketOwned T e) hnone).mpr
    isplitl [Hslice']
    · unfold ticketOwned; dsimp only [eNew]
      isplitr; · ipureintro; exact ⟨fun _ => rfl, hpos⟩
      iexact Hslice'
    · iexact HticketsM
  unfold access_ticket; iexact Htok

theorem basicMem_endAccess_step (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (tok : AccessId) (e : AccessTicket) :
    ⊢@{IProp GF} basicMemInterp T shared -∗
      access_ticket (T := T) tok e ==∗
      ∃ mem' : ConcurrentMemory (BasicMem T),
        ⌜(shared.mem.endAccess tok).run = .ret (.ok mem')⌝ ∗
        basicMemInterp T { shared with mem := mem' } ∗
        alloc_slice_pts (T := T) e.id e.off e.dq e.bs := by
  unfold basicMemInterp access_ticket
  iintro ⟨%hwf, Hbytes, HinfoA, Hfree, Hexp, HexpM, %tickets, %hmatch, Htickets, HticketsM⟩ Htok
  ihave %hget := ghost_map_lookup $$ Htickets Htok
  obtain ⟨_, acc, hmem⟩ := hmatch.2 tok e hget
  imod ghost_map_delete (γ := G.ticketsName) tok e $$ Htickets Htok with Htickets'
  ihave Hdel := (BigSepM.bigSepM_delete (Φ := fun _ e => ticketOwned T e) hget).mp $$ HticketsM
  unfold ticketOwned
  icases Hdel with ⟨⟨_, Hslice⟩, HticketsM'⟩
  imodintro
  let mem' : ConcurrentMemory (BasicMem T) := {
    shared.mem with active_accesses := shared.mem.active_accesses.filter (fun (id, _) => id != tok)
  }
  iexists mem'
  isplitr
  · ipureintro
    have hany : shared.mem.active_accesses.any (fun (id, _) => id == tok) = true := by
      rw [List.any_eq_true]
      exact ⟨(tok, acc), hmem, by simp⟩
    unfold ConcurrentMemory.endAccess
    simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  isplitl [Hbytes HinfoA Hfree Hexp HexpM Htickets' HticketsM']
  · dsimp only [mem']
    isplitr; · ipureintro; exact hwf
    isplitl [Hbytes]; · iexact Hbytes
    isplitl [HinfoA]; · iexact HinfoA
    isplitl [Hfree]; · iexact Hfree
    isplitl [Hexp]; · iexact Hexp
    isplitl [HexpM]; · iexact HexpM
    iexists (Iris.Std.delete tickets tok)
    isplitr; · ipureintro; exact activeAccessesMatch_end_access hmatch tok
    isplitl [Htickets']; · iexact Htickets'
    iexact HticketsM'
  iexact Hslice

theorem basicMem_dealloc_step (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (shared : SharedMem (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (kind : AllocationKind) (size : Size) (align : Align)
    (id : AllocId) (bs : List ByteVal)
    (hprov : ptr.provenance = some (id, ())) (hbs : bs.length = size.bytesNat) :
    ⊢@{IProp GF} basicMemInterp T shared -∗
      alloc_info (T := T) id kind ptr.addr size align -∗
      alloc_alive (T := T) id kind size (.own 1) -∗
      alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) bs ==∗
      ∃ mem' : ConcurrentMemory (BasicMem T),
        ⌜(shared.mem.deallocate ptr kind size align).run = .ret (.ok mem')⌝ ∗
        basicMemInterp T { shared with mem := mem' } := by
  iintro Hinterp Hinfo HfreeF Hslice
  ihave %hfi := basicMem_lookup_alive T shared id kind size (.own 1) $$ Hinterp HfreeF
  ihave %hii := basicMem_lookup_info T shared id kind ptr.addr size align $$ Hinterp Hinfo
  obtain ⟨h0, hlt, hlive, hkind, hsz⟩ := hfi
  obtain ⟨_, _, _, haddr, _, hal⟩ := hii
  have hdata_len : (shared.mem.memory.allocations[id.id.toNat]'hlt).data.length = bs.length := by
    have hsb : (shared.mem.memory.allocations[id.id.toNat]'hlt).size.raw = size.raw := congrArg Size.raw hsz
    change (shared.mem.memory.allocations[id.id.toNat]'hlt).data.length = size.raw at hsb
    change bs.length = size.raw at hbs
    omega
  let newA : Allocation Unit Unit := { shared.mem.memory.allocations[id.id.toNat]'hlt with live := false }
  let allocs' := shared.mem.memory.allocations.set id.id.toNat newA
  let mem' : ConcurrentMemory (BasicMem T) := { shared.mem with memory := { allocations := allocs' } }
  unfold basicMemInterp alloc_alive
  icases Hinterp with ⟨%hwf, Hbytes, HinfoA, Hfree, Hexp, HexpM, %tickets, %hmatch, Htickets, HticketsM⟩
  icases (entails_pure_keep (no_race_dealloc_aux (T := T)
      shared.mem.memory.allocations shared.mem.active_accesses shared.mem.next_access_id tickets
      hmatch id bs hlt hdata_len)) $$ [Hbytes HticketsM Hslice] with ⟨%hnorace, Hbytes, HticketsM, Hslice⟩
  · isplitl [Hbytes]; · iexact Hbytes
    isplitl [HticketsM]; · iexact HticketsM
    iexact Hslice
  imod bytes_delete_slice (T := T) id 0 bs (allocsBytesMap shared.mem.memory.allocations) $$ Hbytes Hslice with Hbytes'
  imod ghost_map_update (γ := G.freeName) (m := allocsFreeMap shared.mem.memory.allocations)
    (k := id.id) (v := some (kind, size)) (w := none) $$ Hfree HfreeF with ⟨Hfree', _⟩
  imodintro
  iexists mem'
  isplitr
  · ipureintro
    have hidx := specList_indexAtM_eq_ret shared.mem.memory.allocations id.id h0 hlt
    have hset := specList_setM_eq_ret shared.mem.memory.allocations id.id newA h0 hlt
    have hmem_dealloc : (shared.mem.memory.deallocate ptr kind size align (fun () () => pure ())).run =
        .ret (.ok { allocations := allocs' }) := by
      have hn_live : (!((shared.mem.memory.allocations[id.id.toNat]'hlt).live)) = false := by simp [hlive]
      have hne_addr : (ptr.addr != (shared.mem.memory.allocations[id.id.toNat]'hlt).addr) = false := by simp [haddr]
      have hne_kind : (kind != (shared.mem.memory.allocations[id.id.toNat]'hlt).kind) = false := by
        rw [hkind]; cases kind <;> rfl
      have hne_size : (size != (shared.mem.memory.allocations[id.id.toNat]'hlt).size) = false := by
        rw [hsz]; cases size with | mk r => change (!(r == r)) = false; simp
      have hne_al : (align != (shared.mem.memory.allocations[id.id.toNat]'hlt).align) = false := by
        rw [hal]; cases align with | mk l => change (!(l == l)) = false; simp
      unfold BasicMemory.deallocate
      simp only [hprov, liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
        Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, ITree.pure]
      rw [hidx]; simp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont,
        hn_live, hne_addr, hne_kind, hne_size, hne_al, Bool.false_eq_true, ↓reduceIte]
      rw [hset]; simp only [Function.comp, ITree.pure, ITree.bind, ExceptT.bindCont]
      rfl
    unfold ConcurrentMemory.deallocate
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, Pure.pure, ExceptT.pure, ITree.pure]
    change ITree.bind (shared.mem.memory.deallocate ptr kind size align (fun () () => pure ())).run _ = _
    rw [hmem_dealloc]
    simp only [ITree.bind, ExceptT.bindCont, hprov, Memory.allocId, hnorace, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hwf' : BasicMemWf T mem'.memory := by
    intro j hj
    dsimp only [mem', allocs'] at hj ⊢
    rw [List.length_set] at hj
    by_cases heq : j = id.id.toNat
    · subst heq; rw [List.getElem_set_self]
      have hwj := hwf id.id.toNat hlt
      simpa [newA, Allocation.size] using hwj
    · rw [List.getElem_set_ne (Ne.symm heq)]; exact hwf j hj
  have hd_b : allocsBytesMap allocs' = deleteSliceBytes id.id 0 bs.length (allocsBytesMap shared.mem.memory.allocations) := by
    have h1 := allocsBytesMap_set_dealloc shared.mem.memory.allocations id.id.toNat hlt newA rfl
    have hmax : (id.id.toNat : Int) = id.id := Int.toNat_of_nonneg h0
    rw [hmax, hdata_len] at h1; exact h1
  have hd_i : allocsInfoMap allocs' = allocsInfoMap shared.mem.memory.allocations :=
    allocsInfoMap_set_preserved _ _ hlt newA rfl rfl (by unfold Allocation.size; rfl) rfl
  have hd_f : allocsFreeMap allocs' = Iris.Std.insert (allocsFreeMap shared.mem.memory.allocations) id.id none := by
    have h1 := allocsFreeMap_set_dealloc shared.mem.memory.allocations id.id.toNat hlt newA rfl
    have hmax : (id.id.toNat : Int) = id.id := Int.toNat_of_nonneg h0
    rw [hmax] at h1; exact h1
  dsimp only [mem']; rw [hd_b, hd_i, hd_f]
  isplitr; · ipureintro; exact hwf'
  isplitl [Hbytes']; · iexact Hbytes'
  isplitl [HinfoA]; · iexact HinfoA
  isplitl [Hfree']; · iexact Hfree'
  isplitl [Hexp]; · iexact Hexp
  isplitl [HexpM]; · iexact HexpM
  iexists tickets
  isplitr; · ipureintro; exact activeAccessesMatch_set_alloc hmatch id.id.toNat hlt newA rfl
  isplitl [Htickets]; · iexact Htickets
  iexact HticketsM

private theorem leakCheck_loop_cases {T : Type} (allocs : List (Allocation Unit Unit)) :
    (BasicMemory.leakCheck (T := T) ⟨allocs⟩).run = .ret (.ok ()) ∨
    (BasicMemory.leakCheck (T := T) ⟨allocs⟩).run = .ret (.error .MemoryLeak) := by
  induction allocs with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    cases hlive : a.live
    · have h : (BasicMemory.leakCheck (T := T) ⟨a :: xs⟩).run =
          (BasicMemory.leakCheck (T := T) ⟨xs⟩).run := by
        unfold BasicMemory.leakCheck; simp only [forIn, List.forIn'_cons, hlive]; rfl
      rwa [h]
    · cases hkind : a.kind
      case Heap =>
        refine Or.inr ?_
        unfold BasicMemory.leakCheck; simp only [forIn, List.forIn'_cons, hlive, hkind]; rfl
      all_goals
        have h : (BasicMemory.leakCheck (T := T) ⟨a :: xs⟩).run =
            (BasicMemory.leakCheck (T := T) ⟨xs⟩).run := by
          unfold BasicMemory.leakCheck; simp only [forIn, List.forIn'_cons, hlive, hkind]; rfl
        rwa [h]

theorem basicMem_leakCheck_cases (T : Type) [Target T] (shared : SharedMem (BasicMem T)) :
    (shared.mem.leakCheck).run = .ret (.ok ()) ∨
    (shared.mem.leakCheck).run = .ret (.error .MemoryLeak) :=
  leakCheck_loop_cases shared.mem.memory.allocations

private theorem leakCheck_loop_ok {T : Type} :
    ∀ (allocs : List (Allocation Unit Unit)),
      (∀ a ∈ allocs, a.live = true → a.kind ≠ .Heap) →
      (BasicMemory.leakCheck (T := T) ⟨allocs⟩).run = .ret (.ok ())
  | [], _ => rfl
  | a :: xs, hno => by
    cases hlive : a.live
    · have h : (BasicMemory.leakCheck (T := T) ⟨a :: xs⟩).run =
          (BasicMemory.leakCheck (T := T) ⟨xs⟩).run := by
        unfold BasicMemory.leakCheck; simp only [forIn, List.forIn'_cons, hlive]; rfl
      rw [h]; exact leakCheck_loop_ok xs (fun x hx => hno x (List.mem_cons_of_mem _ hx))
    · have hne : a.kind ≠ .Heap := hno a List.mem_cons_self hlive
      have h : (BasicMemory.leakCheck (T := T) ⟨a :: xs⟩).run =
          (BasicMemory.leakCheck (T := T) ⟨xs⟩).run := by
        cases hkind : a.kind
        case Heap => exact absurd hkind hne
        all_goals (unfold BasicMemory.leakCheck; simp only [forIn, List.forIn'_cons, hlive, hkind]; rfl)
      rw [h]; exact leakCheck_loop_ok xs (fun x hx => hno x (List.mem_cons_of_mem _ hx))

theorem basicMem_leakCheck_ok_step (T : Type) [Target T] (shared : SharedMem (BasicMem T))
    (hno : ∀ a ∈ shared.mem.memory.allocations, a.live = true → a.kind ≠ .Heap) :
    (shared.mem.leakCheck).run = .ret (.ok ()) :=
  leakCheck_loop_ok shared.mem.memory.allocations hno

end StepLemmas

section ValueValidity

private theorem qp_half_add (q : Qp) : q.half + q.half = q := by
  apply Subtype.ext; simp [Qp.half]; grind

private theorem byte_pts_split_ownDiscard {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (q : Qp) (b : ByteVal) :
    (byte_pts (T := T) id off (.ownDiscard q) b : IProp GF) ⊢
      byte_pts (T := T) id off (.ownDiscard q) b ∗ byte_pts (T := T) id off .discard b := by
  unfold byte_pts _root_.Iris.ghost_map_elem
  refine .trans ?_ iOwn_op.mp
  refine BI.BIBase.BiEntails.mp (BI.BIBase.BiEntails.of_eq (PROP := IProp GF) ?_)
  have hop : (DFrac.ownDiscard q • DFrac.discard) = DFrac.ownDiscard q := rfl
  refine .trans ?_ (congrArg (_root_.Iris.iOwn G.bytesName)
    (_root_.HeapView.frag_op_eqv (H := ByteMap) (dp := .ownDiscard q) (dq := .discard)))
  refine congrArg (_root_.Iris.iOwn G.bytesName) (congrArg (_root_.HeapView.Frag (id.id, off.raw) (.ownDiscard q)) ?_)
  exact _root_.Iris.Agree.idemp.symm

theorem alloc_slice_pts_dup_dfrac {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal) :
    ⊢@{IProp GF} alloc_slice_pts (T := T) id off dq bs -∗
      ∃ dq1, ∃ dq2, alloc_slice_pts (T := T) id off dq1 bs ∗ alloc_slice_pts (T := T) id off dq2 bs := by
  cases dq with
  | own q =>
    iintro H
    iexists (.own q.half); iexists (.own q.half)
    have hs := (alloc_slice_pts_split (T := T) (GF := GF) id off q.half q.half bs).mp
    rw [qp_half_add] at hs
    iapply hs $$ H
  | discard =>
    iintro #H
    iexists .discard; iexists .discard
    isplitr <;> iexact H
  | ownDiscard q =>
    have hsplit : ∀ (off : Offset),
        (alloc_slice_pts (T := T) id off (.ownDiscard q) bs : IProp GF) ⊢
          alloc_slice_pts (T := T) id off (.ownDiscard q) bs ∗
          alloc_slice_pts (T := T) id off .discard bs := by
      induction bs with
      | nil => intro o; unfold alloc_slice_pts; iintro $
      | cons b bs ih =>
        intro o; unfold alloc_slice_pts
        iintro ⟨Hb, Hbs⟩
        ihave ⟨Hb1, Hb2⟩ := byte_pts_split_ownDiscard id o q b $$ Hb
        ihave ⟨Hbs1, Hbs2⟩ := ih ⟨o.bytesNat + 1⟩ $$ Hbs
        isplitl [Hb1 Hbs1] <;> iframe
    iintro H
    iexists (.ownDiscard q); iexists .discard
    iapply (hsplit off) $$ H

def ptr_valid (T : Type) [Target T] {GF : BundledGFunctors} [_G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType) : IProp GF :=
  iprop(⌜SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
    ⌜match ptr_ty.metaKind, ptr.metadata with
      | .None, none => True
      | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
      | .VTablePointer trait_name, some (.VTablePointer vptr) =>
        SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
        ∃ vt, (env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
      | _, _ => False⌝ ∗
    (match ptr_ty.safePointee with
     | some pointee =>
       ∃ size, ∃ align,
         ⌜env.computeSize pointee.layout ptr.metadata = .ret size ∧
           env.computeAlign pointee.layout ptr.metadata = .ret align ∧
           SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
           ptr.thin_pointer.addr ≠ 0 ∧
           align.isAligned ptr.thin_pointer.addr = true ∧
           pointee.inhabited = true⌝
     | none =>
       match ptr_ty with
       | .VTablePtr trait_name =>
         ⌜∃ vt, (env.vtableFromPtr ptr.thin_pointer).run = .ret (.ok vt) ∧ vt.trait_name = trait_name⌝
       | .FnPtr => ⌜ptr.thin_pointer.addr ≠ 0⌝
       | _ => emp))

instance ptr_valid_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType) :
    Persistent (PROP := IProp GF) (ptr_valid T env ptr ptr_ty) := by
  unfold ptr_valid
  cases ptr_ty.safePointee <;> cases ptr_ty <;> infer_instance

instance ptr_valid_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType) :
    Timeless (PROP := IProp GF) (ptr_valid T env ptr ptr_ty) := by
  unfold ptr_valid
  cases ptr_ty.safePointee <;> cases ptr_ty <;> infer_instance

mutual
  def val_valid (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T)) (val : Value (BasicProvenance Unit)) : Ty → IProp GF
    | .Int int_ty => match val with | .Int i => iprop(⌜int_ty.canRepresent i = true⌝) | _ => iprop(⌜False⌝)
    | .Bool => match val with | .Bool _ => iprop(emp) | _ => iprop(⌜False⌝)
    | .Ptr ptr_ty => match val with | .Ptr ptr => ptr_valid T env ptr ptr_ty | _ => iprop(⌜False⌝)
    | .PatternedPrim innerTy pat =>
      iprop(val_valid T env val innerTy ∗
        ⌜match val, pat with
          | .Int i, .PatternedInt niches => niches.any (fun (s, e) => s ≤ i && i < e) = false
          | .Ptr ptr, .PatternedPtrNonNull => ptr.thin_pointer.addr ≠ 0
          | _, _ => False⌝)
    | .Tuple sized_fields _ none =>
      match val with
      | .Tuple vals => iprop(⌜SpecList.len vals = SpecList.len sized_fields⌝ ∗ tuple_fields_valid T env vals sized_fields)
      | _ => iprop(⌜False⌝)
    | .Tuple _ _ (some _) => iprop(⌜False⌝)
    | .Array elem count =>
      match val with
      | .Tuple vals => iprop(⌜SpecList.len vals = count⌝ ∗ array_elems_valid T env elem vals)
      | _ => iprop(⌜False⌝)
    | .Union _ chunks _ _ =>
      match val with
      | .Union chunk_data =>
        iprop(⌜chunk_data.length = chunks.length ∧
          ∀ p ∈ chunk_data.zip chunks, SpecList.len p.1 = p.2.2.bytes⌝)
      | _ => iprop(⌜False⌝)
    | .Enum variants _ _ _ _ =>
      match val with
      | .Variant discriminant data =>
        match hvar : variants.get discriminant with
        | none => iprop(⌜False⌝)
        | some ⟨vty, _⟩ =>
          have _hlt := SpecMap.get_sizeOf_lt variants discriminant hvar
          val_valid T env data vty
      | _ => iprop(⌜False⌝)
    | .Slice _ | .TraitObject _ => iprop(⌜False⌝)
  termination_by ty => (sizeOf ty, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  def tuple_fields_valid (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T)) :
      List (Value (BasicProvenance Unit)) → List (Offset × Ty) → IProp GF
    | [], [] => iprop(emp)
    | v :: vs, (_, fty) :: rest => iprop(val_valid T env v fty ∗ tuple_fields_valid T env vs rest)
    | _, _ => iprop(⌜False⌝)
  termination_by _ fields => (sizeOf fields, 0)
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  def array_elems_valid (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T)) (elem : Ty) : List (Value (BasicProvenance Unit)) → IProp GF
    | [] => iprop(emp)
    | v :: vs => iprop(val_valid T env v elem ∗ array_elems_valid T env elem vs)
  termination_by vals => (sizeOf elem, sizeOf vals)
  decreasing_by
    all_goals (apply Prod.Lex.right; simp_wf; omega)
end

theorem ptr_valid_dup (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType) :
    ⊢@{IProp GF} ptr_valid T env ptr ptr_ty -∗
      ptr_valid T env ptr ptr_ty ∗ ptr_valid T env ptr ptr_ty := by
  iintro #H; isplitr <;> iexact H

mutual
  private theorem val_valid_persistent_aux (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T)) (val : Value (BasicProvenance Unit)) :
      ∀ (ty : Ty), Persistent (PROP := IProp GF) (val_valid T env val ty)
    | .Int _ | .Bool | .Ptr _ | .Tuple _ _ (some _) | .Union _ _ _ _ | .Slice _ | .TraitObject _ => by
      cases val <;> unfold val_valid <;> infer_instance
    | .PatternedPrim innerTy pat => by
      haveI : Persistent (PROP := IProp GF) (val_valid T env val innerTy) :=
        val_valid_persistent_aux T env val innerTy
      unfold val_valid; infer_instance
    | .Tuple sized_fields _ none => by
      cases val with
      | Tuple vals =>
        haveI : Persistent (PROP := IProp GF) (tuple_fields_valid T env vals sized_fields) :=
          tuple_fields_valid_persistent_aux T env vals sized_fields
        unfold val_valid; infer_instance
      | _ => unfold val_valid; infer_instance
    | .Array elem count => by
      cases val with
      | Tuple vals =>
        haveI : Persistent (PROP := IProp GF) (array_elems_valid T env elem vals) :=
          array_elems_valid_persistent_aux T env elem vals
        unfold val_valid; infer_instance
      | _ => unfold val_valid; infer_instance
    | .Enum variants _ _ _ _ => by
      cases val with
      | Variant d data =>
        simp only [val_valid]
        cases hvar : variants.get d with
        | none => infer_instance
        | some var =>
          rcases var with ⟨vty, _⟩
          have _hlt : sizeOf vty < sizeOf variants := by
            have h0 := SpecMap.get_sizeOf_lt variants d hvar
            simp only [Variant.mk.sizeOf_spec] at h0; omega
          exact val_valid_persistent_aux T env data vty
      | _ => simp only [val_valid]; infer_instance
  termination_by ty => (sizeOf ty, 0)
  decreasing_by all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  private theorem tuple_fields_valid_persistent_aux (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T)) :
      ∀ (vals : List (Value (BasicProvenance Unit))) (fields : List (Offset × Ty)),
        Persistent (PROP := IProp GF) (tuple_fields_valid T env vals fields)
    | [], [] | [], _ :: _ | _ :: _, [] => by unfold tuple_fields_valid; infer_instance
    | v :: vs, (_, fty) :: rest => by
      haveI : Persistent (PROP := IProp GF) (val_valid T env v fty) := val_valid_persistent_aux T env v fty
      haveI : Persistent (PROP := IProp GF) (tuple_fields_valid T env vs rest) :=
        tuple_fields_valid_persistent_aux T env vs rest
      unfold tuple_fields_valid; infer_instance
  termination_by _ fields => (sizeOf fields, 0)
  decreasing_by all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  private theorem array_elems_valid_persistent_aux (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T)) (elem : Ty) :
      ∀ (vals : List (Value (BasicProvenance Unit))),
        Persistent (PROP := IProp GF) (array_elems_valid T env elem vals)
    | [] => by unfold array_elems_valid; infer_instance
    | v :: vs => by
      haveI : Persistent (PROP := IProp GF) (val_valid T env v elem) := val_valid_persistent_aux T env v elem
      haveI : Persistent (PROP := IProp GF) (array_elems_valid T env elem vs) :=
        array_elems_valid_persistent_aux T env elem vs
      unfold array_elems_valid; infer_instance
  termination_by vals => (sizeOf elem, sizeOf vals)
  decreasing_by all_goals (apply Prod.Lex.right; simp_wf; omega)
end

instance val_valid_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (val : Value (BasicProvenance Unit)) (ty : Ty) :
    Persistent (PROP := IProp GF) (val_valid T env val ty) :=
  val_valid_persistent_aux T env val ty

instance tuple_fields_valid_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (vals : List (Value (BasicProvenance Unit))) (fields : List (Offset × Ty)) :
    Persistent (PROP := IProp GF) (tuple_fields_valid T env vals fields) :=
  tuple_fields_valid_persistent_aux T env vals fields

instance array_elems_valid_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (elem : Ty) (vals : List (Value (BasicProvenance Unit))) :
    Persistent (PROP := IProp GF) (array_elems_valid T env elem vals) :=
  array_elems_valid_persistent_aux T env elem vals

mutual
  private theorem val_valid_timeless_aux (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T)) (val : Value (BasicProvenance Unit)) :
      ∀ (ty : Ty), Timeless (PROP := IProp GF) (val_valid T env val ty)
    | .Int _ | .Bool | .Ptr _ | .Tuple _ _ (some _) | .Union _ _ _ _ | .Slice _ | .TraitObject _ => by
      cases val <;> unfold val_valid <;> infer_instance
    | .PatternedPrim innerTy pat => by
      haveI : Timeless (PROP := IProp GF) (val_valid T env val innerTy) :=
        val_valid_timeless_aux T env val innerTy
      unfold val_valid; infer_instance
    | .Tuple sized_fields _ none => by
      cases val with
      | Tuple vals =>
        haveI : Timeless (PROP := IProp GF) (tuple_fields_valid T env vals sized_fields) :=
          tuple_fields_valid_timeless_aux T env vals sized_fields
        unfold val_valid; infer_instance
      | _ => unfold val_valid; infer_instance
    | .Array elem count => by
      cases val with
      | Tuple vals =>
        haveI : Timeless (PROP := IProp GF) (array_elems_valid T env elem vals) :=
          array_elems_valid_timeless_aux T env elem vals
        unfold val_valid; infer_instance
      | _ => unfold val_valid; infer_instance
    | .Enum variants _ _ _ _ => by
      cases val with
      | Variant d data =>
        simp only [val_valid]
        cases hvar : variants.get d with
        | none => infer_instance
        | some var =>
          rcases var with ⟨vty, _⟩
          have _hlt : sizeOf vty < sizeOf variants := by
            have h0 := SpecMap.get_sizeOf_lt variants d hvar
            simp only [Variant.mk.sizeOf_spec] at h0; omega
          exact val_valid_timeless_aux T env data vty
      | _ => simp only [val_valid]; infer_instance
  termination_by ty => (sizeOf ty, 0)
  decreasing_by all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  private theorem tuple_fields_valid_timeless_aux (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T)) :
      ∀ (vals : List (Value (BasicProvenance Unit))) (fields : List (Offset × Ty)),
        Timeless (PROP := IProp GF) (tuple_fields_valid T env vals fields)
    | [], [] | [], _ :: _ | _ :: _, [] => by unfold tuple_fields_valid; infer_instance
    | v :: vs, (_, fty) :: rest => by
      haveI : Timeless (PROP := IProp GF) (val_valid T env v fty) := val_valid_timeless_aux T env v fty
      haveI : Timeless (PROP := IProp GF) (tuple_fields_valid T env vs rest) :=
        tuple_fields_valid_timeless_aux T env vs rest
      unfold tuple_fields_valid; infer_instance
  termination_by _ fields => (sizeOf fields, 0)
  decreasing_by all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  private theorem array_elems_valid_timeless_aux (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T)) (elem : Ty) :
      ∀ (vals : List (Value (BasicProvenance Unit))),
        Timeless (PROP := IProp GF) (array_elems_valid T env elem vals)
    | [] => by unfold array_elems_valid; infer_instance
    | v :: vs => by
      haveI : Timeless (PROP := IProp GF) (val_valid T env v elem) := val_valid_timeless_aux T env v elem
      haveI : Timeless (PROP := IProp GF) (array_elems_valid T env elem vs) :=
        array_elems_valid_timeless_aux T env elem vs
      unfold array_elems_valid; infer_instance
  termination_by vals => (sizeOf elem, sizeOf vals)
  decreasing_by all_goals (apply Prod.Lex.right; simp_wf; omega)
end

instance val_valid_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (val : Value (BasicProvenance Unit)) (ty : Ty) :
    Timeless (PROP := IProp GF) (val_valid T env val ty) :=
  val_valid_timeless_aux T env val ty

instance tuple_fields_valid_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (vals : List (Value (BasicProvenance Unit))) (fields : List (Offset × Ty)) :
    Timeless (PROP := IProp GF) (tuple_fields_valid T env vals fields) :=
  tuple_fields_valid_timeless_aux T env vals fields

instance array_elems_valid_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (elem : Ty) (vals : List (Value (BasicProvenance Unit))) :
    Timeless (PROP := IProp GF) (array_elems_valid T env elem vals) :=
  array_elems_valid_timeless_aux T env elem vals

mutual
  theorem val_valid_dup (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T)) (v : Value (BasicProvenance Unit)) :
      ∀ (ty : Ty), ⊢@{IProp GF} val_valid T env v ty -∗
        val_valid T env v ty ∗ val_valid T env v ty
    | .Int _ => by cases v <;> simp only [val_valid] <;> (iintro %h; isplitr <;> ipureintro <;> exact h)
    | .Bool => by
      cases v <;> simp only [val_valid]
      case Bool => iintro _; isplitr <;> itrivial
      all_goals (iintro %h; cases h)
    | .Ptr ptr_ty => by
      cases v <;> simp only [val_valid]
      case Ptr ptr => exact ptr_valid_dup T env ptr ptr_ty
      all_goals (iintro %h; cases h)
    | .PatternedPrim innerTy pat => by
      unfold val_valid
      iintro ⟨Hv, %hp⟩
      ihave ⟨H1, H2⟩ := val_valid_dup T env v innerTy $$ Hv
      isplitl [H1]
      · isplitl [H1]; { iexact H1 }; ipureintro; exact hp
      · isplitl [H2]; { iexact H2 }; ipureintro; exact hp
    | .Tuple sized_fields _ none => by
      cases v <;> simp only [val_valid]
      case Tuple vals =>
        iintro ⟨%hlen, Hfs⟩
        ihave ⟨H1, H2⟩ := tuple_fields_valid_dup T env vals sized_fields $$ Hfs
        isplitl [H1]
        · isplitr; { ipureintro; exact hlen }; iexact H1
        · isplitr; { ipureintro; exact hlen }; iexact H2
      all_goals (iintro %h; cases h)
    | .Tuple _ _ (some _) => by simp only [val_valid]; iintro %h; cases h
    | .Array elem count => by
      cases v <;> simp only [val_valid]
      case Tuple vals =>
        iintro ⟨%hlen, Hes⟩
        ihave ⟨H1, H2⟩ := array_elems_valid_dup T env elem vals $$ Hes
        isplitl [H1]
        · isplitr; { ipureintro; exact hlen }; iexact H1
        · isplitr; { ipureintro; exact hlen }; iexact H2
      all_goals (iintro %h; cases h)
    | .Union _ _ _ _ => by
      cases v <;> simp only [val_valid]
      case Union => iintro %h; isplitr <;> ipureintro <;> exact h
      all_goals (iintro %h; cases h)
    | .Enum variants _ _ _ _ => by
      cases v <;> simp only [val_valid]
      case Variant d data =>
        cases hvar : variants.get d with
        | none => iintro %h; cases h
        | some var =>
          rcases var with ⟨vty, _⟩
          have _hlt : sizeOf vty < sizeOf variants := by
            have h0 := SpecMap.get_sizeOf_lt variants d hvar
            simp only [Variant.mk.sizeOf_spec] at h0; omega
          exact val_valid_dup T env data vty
      all_goals (iintro %h; cases h)
    | .Slice _ | .TraitObject _ => by simp only [val_valid]; iintro %h; cases h
  termination_by ty => (sizeOf ty, 0)
  decreasing_by
    all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  theorem tuple_fields_valid_dup (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T)) :
      ∀ (vals : List (Value (BasicProvenance Unit))) (fields : List (Offset × Ty)),
        ⊢@{IProp GF} tuple_fields_valid T env vals fields -∗
          tuple_fields_valid T env vals fields ∗ tuple_fields_valid T env vals fields
    | [], [] => by simp only [tuple_fields_valid]; iintro _; isplitr <;> itrivial
    | v :: vs, (_, fty) :: rest => by
      simp only [tuple_fields_valid]
      iintro ⟨Hv, Hrest⟩
      ihave ⟨Hv1, Hv2⟩ := val_valid_dup T env v fty $$ Hv
      ihave ⟨Hr1, Hr2⟩ := tuple_fields_valid_dup T env vs rest $$ Hrest
      isplitl [Hv1 Hr1]
      · isplitl [Hv1]; { iexact Hv1 }; iexact Hr1
      · isplitl [Hv2]; { iexact Hv2 }; iexact Hr2
    | [], _ :: _ => by simp only [tuple_fields_valid]; iintro %h; cases h
    | _ :: _, [] => by simp only [tuple_fields_valid]; iintro %h; cases h
  termination_by _ fields => (sizeOf fields, 0)
  decreasing_by
    all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  theorem array_elems_valid_dup (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T)) (elem : Ty) :
      ∀ (vals : List (Value (BasicProvenance Unit))),
        ⊢@{IProp GF} array_elems_valid T env elem vals -∗
          array_elems_valid T env elem vals ∗ array_elems_valid T env elem vals
    | [] => by simp only [array_elems_valid]; iintro _; isplitr <;> itrivial
    | v :: vs => by
      simp only [array_elems_valid]
      iintro ⟨Hv, Hrest⟩
      ihave ⟨Hv1, Hv2⟩ := val_valid_dup T env v elem $$ Hv
      ihave ⟨Hr1, Hr2⟩ := array_elems_valid_dup T env elem vs $$ Hrest
      isplitl [Hv1 Hr1]
      · isplitl [Hv1]; { iexact Hv1 }; iexact Hr1
      · isplitl [Hv2]; { iexact Hv2 }; iexact Hr2
  termination_by vals => (sizeOf elem, sizeOf vals)
  decreasing_by all_goals (apply Prod.Lex.right; simp_wf; omega)
end

mutual
  theorem val_valid_ValueValid (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T)) (v : Value (BasicProvenance Unit)) :
      ∀ (ty : Ty), ⊢@{IProp GF} val_valid T env v ty -∗ ⌜ValueValid T env.prog v ty⌝
    | .Int _ => by cases v <;> simp only [val_valid, ValueValid] <;> (iintro %h; ipureintro; exact h)
    | .Bool => by
      cases v <;> simp only [val_valid, ValueValid]
      case Bool => iintro _; ipureintro; trivial
      all_goals (iintro %h; cases h)
    | .Ptr ptr_ty => by
      cases v with
      | Ptr ptr =>
        simp only [val_valid, ptr_valid]
        cases hsp : ptr_ty.safePointee with
        | none =>
          cases hpt : ptr_ty with
          | Ref _ _ | Box _ => rw [hpt] at hsp; cases hsp
          | FnPtr =>
            iintro ⟨%h1, %h2, %hne⟩
            ipureintro; unfold ValueValid
            simp only [PtrType.safePointee, PtrType.metaKind] at h2 ⊢
            refine ⟨h1, ?_, hne⟩
            cases hm : ptr.metadata <;> rw [hm] at h2 <;> exact h2
          | Raw mk =>
            iintro ⟨%h1, %h2, _⟩
            ipureintro; unfold ValueValid
            dsimp only [PtrType.safePointee]
            refine ⟨h1, ?_, trivial⟩
            cases mk <;> cases hm : ptr.metadata <;> rw [hm] at h2 <;> try exact h2
            all_goals (rename_i pm; cases pm <;> first | exact h2 | exact h2.1 | exact False.elim h2)
          | VTablePtr _ =>
            iintro ⟨%h1, %h2, _⟩
            ipureintro; unfold ValueValid
            dsimp only [PtrType.safePointee]
            refine ⟨h1, ?_, trivial⟩
            cases hm : ptr.metadata <;> rw [hm] at h2 <;> try exact h2
            all_goals (rename_i pm; cases pm <;> first | exact h2 | exact h2.1 | exact False.elim h2)
        | some pointee =>
          iintro ⟨%h1, %h2, %sz, %al, %hsizes⟩
          ipureintro; unfold ValueValid
          rw [hsp]; dsimp only
          refine ⟨h1, ?_, hsizes.2.2.2.1, hsizes.2.2.2.2.2⟩
          cases hmk : ptr_ty.metaKind <;> cases hm : ptr.metadata <;> rw [hmk, hm] at h2 <;>
            try exact h2
          all_goals (rename_i pm; cases pm <;> first | exact h2 | exact h2.1 | exact False.elim h2)
      | _ => cases ptr_ty <;> simp only [val_valid, ValueValid] <;> (iintro %h; cases h)
    | .PatternedPrim innerTy pat => by
      unfold val_valid
      iintro ⟨Hv, %hp⟩
      ihave %hv := val_valid_ValueValid T env v innerTy $$ Hv
      ipureintro
      cases v <;> cases pat <;> simp only [ValueValid] <;> first | exact ⟨hv, hp⟩ | exact False.elim hp
    | .Tuple sized_fields _ none => by
      cases v with
      | Tuple vals =>
        simp only [val_valid, ValueValid]
        iintro ⟨_, Hfs⟩
        ihave %h := tuple_fields_valid_ValueValid T env vals sized_fields $$ Hfs
        ipureintro; exact h
      | _ => simp only [val_valid, ValueValid]; iintro %h; cases h
    | .Tuple _ _ (some _) => by cases v <;> simp only [val_valid, ValueValid] <;> (iintro %h; cases h)
    | .Array elem count => by
      cases v with
      | Tuple vals =>
        simp only [val_valid, ValueValid]
        iintro ⟨%hc, Hes⟩
        ihave %hes := array_elems_valid_ValueValid T env elem vals $$ Hes
        ipureintro; exact ⟨hc, hes⟩
      | _ => simp only [val_valid, ValueValid]; iintro %h; cases h
    | .Union _ _ _ _ => by cases v <;> simp only [val_valid, ValueValid] <;> (iintro %h; ipureintro; exact h)
    | .Enum variants _ _ _ _ => by
      cases v with
      | Variant d data =>
        simp only [val_valid, ValueValid]
        cases hvar : variants.get d with
        | none => iintro %h; cases h
        | some var =>
          rcases var with ⟨vty, _⟩
          have _hlt : sizeOf vty < sizeOf variants := by
            have h0 := SpecMap.get_sizeOf_lt variants d hvar
            simp only [Variant.mk.sizeOf_spec] at h0; omega
          exact val_valid_ValueValid T env data vty
      | _ => simp only [val_valid, ValueValid]; iintro %h; cases h
    | .Slice _ | .TraitObject _ => by cases v <;> simp only [val_valid, ValueValid] <;> (iintro %h; cases h)
  termination_by ty => (sizeOf ty, 0)
  decreasing_by all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  theorem tuple_fields_valid_ValueValid (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T)) :
      ∀ (vals : List (Value (BasicProvenance Unit))) (fields : List (Offset × Ty)),
        ⊢@{IProp GF} tuple_fields_valid T env vals fields -∗
          ⌜TupleFieldsValid T env.prog vals fields⌝
    | [], [] => by simp only [tuple_fields_valid, TupleFieldsValid]; iintro _; ipureintro; trivial
    | v :: vs, (_, fty) :: rest => by
      simp only [tuple_fields_valid, TupleFieldsValid]
      iintro ⟨Hv, Hrest⟩
      ihave %hv := val_valid_ValueValid T env v fty $$ Hv
      ihave %hr := tuple_fields_valid_ValueValid T env vs rest $$ Hrest
      ipureintro; exact ⟨hv, hr⟩
    | [], _ :: _ | _ :: _, [] => by
      simp only [tuple_fields_valid, TupleFieldsValid]; iintro %h; cases h
  termination_by _ fields => (sizeOf fields, 0)
  decreasing_by all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  theorem array_elems_valid_ValueValid (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
      (env : GlobalEnv (BasicMem T)) (elem : Ty) :
      ∀ (vals : List (Value (BasicProvenance Unit))),
        ⊢@{IProp GF} array_elems_valid T env elem vals -∗
          ⌜ArrayElemsValid T env.prog elem vals⌝
    | [] => by simp only [array_elems_valid, ArrayElemsValid]; iintro _; ipureintro; trivial
    | v :: vs => by
      simp only [array_elems_valid, ArrayElemsValid]
      iintro ⟨Hv, Hrest⟩
      ihave %hv := val_valid_ValueValid T env v elem $$ Hv
      ihave %hr := array_elems_valid_ValueValid T env elem vs $$ Hrest
      ipureintro; exact ⟨hv, hr⟩
  termination_by vals => (sizeOf elem, sizeOf vals)
  decreasing_by all_goals (apply Prod.Lex.right; simp_wf; omega)
end

theorem val_valid_imp_ValueValid (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (v : Value (BasicProvenance Unit)) (ty : Ty) :
    ⊢@{IProp GF} val_valid T env v ty -∗ ⌜ValueValid T env.prog v ty⌝ ∗ val_valid T env v ty := by
  iintro Hv
  ihave ⟨H1, H2⟩ := val_valid_dup T env v ty $$ Hv
  ihave %hv := val_valid_ValueValid T env v ty $$ H1
  isplitr; { ipureintro; exact hv }; iexact H2

end ValueValidity

section PlacePointsTo

def place_pts_raw (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (_env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) : IProp GF :=
  iprop(∃ id, ∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al, ∃ off, ∃ size, ∃ align,
    ⌜p.aligned = true ∧
      p.ptr.thin_pointer.provenance = some (id, ()) ∧
      off.bytes = p.ptr.thin_pointer.addr - base_addr ∧
      ty.layout? T = some (.Sized size align) ∧
      ty.layout T = .ret (.Sized size align) ∧
      align.isAligned p.ptr.thin_pointer.addr = true ∧
      bs.length = size.bytesNat⌝ ∗
    alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
    alloc_slice_pts (T := T) id off dq bs)

def place_pts_uninit (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (ty : Ty) : IProp GF :=
  iprop(∃ bs, place_pts_raw T env p dq bs ty)

def place_pts (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) : IProp GF :=
  iprop(∃ bs, ⌜ty.encode T v = .ret bs⌝ ∗ place_pts_raw T env p dq bs ty ∗ val_valid T env v ty)

theorem place_pts_raw_split (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (q1 q2 : Qp)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    place_pts_raw T env p (.own (q1 + q2)) bs ty ⊣⊢@{IProp GF}
      place_pts_raw T env p (.own q1) bs ty ∗ place_pts_raw T env p (.own q2) bs ty := by
  unfold place_pts_raw
  isplit
  · iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hinfo, Hslice⟩
    ihave ⟨Hs1, Hs2⟩ := (alloc_slice_pts_split (T := T) id off q1 q2 bs).mp $$ Hslice
    isplitl [Hs1]
    · iexists id; iexists kind; iexists ba; iexists asz; iexists aal; iexists off; iexists sz; iexists al
      isplitr; { ipureintro; exact hp }; isplitr; { iexact Hinfo }; iexact Hs1
    · iexists id; iexists kind; iexists ba; iexists asz; iexists aal; iexists off; iexists sz; iexists al
      isplitr; { ipureintro; exact hp }; isplitr; { iexact Hinfo }; iexact Hs2
  · iintro ⟨H1, H2⟩
    icases H1 with ⟨%id1, %k1, %ba1, %asz1, %aal1, %off1, %sz1, %al1, %hp1, #Hi1, Hs1⟩
    icases H2 with ⟨%id2, %k2, %ba2, %asz2, %aal2, %off2, %sz2, %al2, %hp2, #Hi2, Hs2⟩
    have hid : id1 = id2 := by
      have h1 := hp1.2.1; have h2 := hp2.2.1; rw [h1] at h2; cases h2; rfl
    subst hid
    ihave %hieq := alloc_info_agree (T := T) id1 k1 k2 ba1 ba2 asz1 asz2 aal1 aal2 $$ Hi1 Hi2
    obtain ⟨hk, hba, hasz, haal⟩ := hieq
    subst hk; subst hba; subst hasz; subst haal
    have hoff : off1 = off2 := by
      have h1 : off1.bytes = p.ptr.thin_pointer.addr - ba1 := hp1.2.2.1
      have h2 : off2.bytes = p.ptr.thin_pointer.addr - ba1 := hp2.2.2.1
      cases off1 with | mk r1 => cases off2 with | mk r2 =>
      change (r1 : Int) = p.ptr.thin_pointer.addr - ba1 at h1
      change (r2 : Int) = p.ptr.thin_pointer.addr - ba1 at h2
      congr; omega
    subst hoff
    iexists id1; iexists k1; iexists ba1; iexists asz1; iexists aal1; iexists off1; iexists sz1; iexists al1
    isplitr; { ipureintro; exact hp1 }; isplitr; { iexact Hi1 }
    iapply (alloc_slice_pts_split (T := T) id1 off1 q1 q2 bs).mpr
    isplitl [Hs1]; { iexact Hs1 }; iexact Hs2

theorem place_pts_raw_agree (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (bs1 bs2 : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    ⊢@{IProp GF} place_pts_raw T env p dq1 bs1 ty -∗
      place_pts_raw T env p dq2 bs2 ty -∗ ⌜bs1 = bs2⌝ := by
  unfold place_pts_raw
  iintro ⟨%id1, %k1, %ba1, %asz1, %aal1, %off1, %sz1, %al1, %hp1, #Hi1, Hs1⟩
    ⟨%id2, %k2, %ba2, %asz2, %aal2, %off2, %sz2, %al2, %hp2, #Hi2, Hs2⟩
  have hid : id1 = id2 := by
    have h1 := hp1.2.1; have h2 := hp2.2.1; rw [h1] at h2; cases h2; rfl
  subst hid
  ihave %hieq := alloc_info_agree (T := T) id1 k1 k2 ba1 ba2 asz1 asz2 aal1 aal2 $$ Hi1 Hi2
  obtain ⟨_, hba, _, _⟩ := hieq
  subst hba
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
  iapply alloc_slice_pts_agree (T := T) id1 off1 dq1 dq2 bs1 bs2 hlen $$ Hs1 Hs2

theorem place_pts_raw_persist (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    ⊢@{IProp GF} place_pts_raw T env p dq bs ty ==∗ place_pts_raw T env p .discard bs ty := by
  unfold place_pts_raw
  iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hinfo, Hslice⟩
  imod alloc_slice_pts_persist (T := T) id off dq bs $$ Hslice with Hslice'
  imodintro
  iexists id; iexists kind; iexists ba; iexists asz; iexists aal; iexists off; iexists sz; iexists al
  isplitr; { ipureintro; exact hp }; isplitr; { iexact Hinfo }; iexact Hslice'

theorem place_pts_split (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (q1 q2 : Qp)
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    ⊢@{IProp GF} place_pts T env p (.own (q1 + q2)) v ty -∗
      place_pts T env p (.own q1) v ty ∗ place_pts T env p (.own q2) v ty := by
  unfold place_pts
  iintro ⟨%bs, %henc, Hraw, Hv⟩
  ihave ⟨Hr1, Hr2⟩ := (place_pts_raw_split T env p q1 q2 bs ty).mp $$ Hraw
  ihave ⟨Hv1, Hv2⟩ := val_valid_dup T env v ty $$ Hv
  isplitl [Hr1 Hv1]
  · iexists bs; isplitr; { ipureintro; exact henc }; isplitl [Hr1]; { iexact Hr1 }; iexact Hv1
  · iexists bs; isplitr; { ipureintro; exact henc }; isplitl [Hr2]; { iexact Hr2 }; iexact Hv2

private instance : LawfulBEq AllocId where
  eq_of_beq {a b} h := by
    cases a with | mk x => cases b with | mk y =>
    change (x == y) = true at h
    simp only [beq_iff_eq] at h; subst h; rfl
  rfl {a} := by cases a with | mk x => change (x == x) = true; simp

theorem place_pts_decode (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) (hwf : ty.Wf T env.prog) :
    ⊢@{IProp GF} place_pts T env p dq v ty -∗
      ∃ bs, ⌜ty.encode T v = .ret bs ∧
        OptionT.run (ty.decode T bs) = ITree.ret (some v)⌝ ∗
        place_pts_raw T env p dq bs ty ∗ val_valid T env v ty := by
  unfold place_pts
  iintro ⟨%bs, %henc, Hraw, Hv⟩
  ihave ⟨%hval, Hv'⟩ := val_valid_imp_ValueValid T env v ty $$ Hv
  have hdec := _root_.MiniRust.Ty.decode_encode_roundtrip_ret (T := T) (Prov := BasicProvenance Unit)
    env.prog ty v bs hwf hval (by rw [henc]; rfl)
  iexists bs
  isplitr; { ipureintro; exact ⟨henc, hdec⟩ }
  isplitl [Hraw]; { iexact Hraw }
  iexact Hv'

theorem place_pts_agree (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (v1 v2 : Value (BasicProvenance Unit)) (ty : Ty) (hwf : ty.Wf T env.prog) :
    ⊢@{IProp GF} place_pts T env p dq1 v1 ty -∗ place_pts T env p dq2 v2 ty -∗ ⌜v1 = v2⌝ := by
  iintro Hp1 Hp2
  icases place_pts_decode T env p dq1 v1 ty hwf $$ Hp1 with ⟨%bs1, ⟨%henc1, %hdec1⟩, Hraw1, _⟩
  icases place_pts_decode T env p dq2 v2 ty hwf $$ Hp2 with ⟨%bs2, ⟨%henc2, %hdec2⟩, Hraw2, _⟩
  ihave %hbs := place_pts_raw_agree T env p dq1 dq2 bs1 bs2 ty $$ Hraw1 Hraw2
  ipureintro
  subst hbs
  rw [hdec1] at hdec2
  injection hdec2 with hsome
  exact Option.some.inj hsome

end PlacePointsTo

section LogicalHandlers

abbrev BasicMemReq := MemReq (BasicProvenance Unit) Unit
abbrev BasicMemOp (T : Type) [Target T] := MemCastSig (BasicMem T)

def basicMem_store_spec (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (bytes : SpecList (AbstractByte (BasicProvenance Unit)))
    (align : Align) (Φ : Unit → IProp GF) : IProp GF :=
  iprop(⌜align.isAligned ptr.addr = true⌝ ∗
    ((⌜bytes = []⌝ ∗ Φ ()) ∨
     (⌜bytes ≠ []⌝ ∗ ∃ id, ∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al, ∃ off, ∃ old_bs,
       ⌜ptr.provenance = some (id, ()) ∧ off.bytes = ptr.addr - base_addr ∧
         old_bs.length = bytes.length⌝ ∗
       alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
       alloc_slice_pts (T := T) id off (.own 1) old_bs ∗
       (alloc_slice_pts (T := T) id off (.own 1) bytes -∗ Φ ()))))

def basicMem_load_spec (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) : IProp GF :=
  iprop(⌜align.isAligned ptr.addr = true⌝ ∗
    ((⌜len.isZero = true⌝ ∗ Φ []) ∨
     (⌜len.isZero = false⌝ ∗ ∃ id, ∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al, ∃ off, ∃ dq, ∃ bs,
       ⌜ptr.provenance = some (id, ()) ∧ off.bytes = ptr.addr - base_addr ∧
         bs.length = len.bytesNat⌝ ∗
       alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
       alloc_slice_pts (T := T) id off dq bs ∗
       (alloc_slice_pts (T := T) id off dq bs -∗ Φ bs))))

def basicMem_atomicRmw_spec (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (f : SpecList (AbstractByte (BasicProvenance Unit)) →
      ResultPanicM (Option (SpecList (AbstractByte (BasicProvenance Unit)))))
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) : IProp GF :=
  iprop(⌜align.isAligned ptr.addr = true ∧ len.isZero = false⌝ ∗
    ∃ (E : CoPset), |={⊤, E}=>
      ∃ id, ∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al, ∃ off, ∃ dq, ∃ old_bs, ∃ nextOpt,
        ⌜ptr.provenance = some (id, ()) ∧ off.bytes = ptr.addr - base_addr ∧
          old_bs.length = len.bytesNat ∧
          (f old_bs).run = .ret (.ok nextOpt) ∧
          match nextOpt with
          | none => True
          | some new_bs => dq = .own 1 ∧ new_bs.length = old_bs.length⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        alloc_slice_pts (T := T) id off dq old_bs ∗
        (alloc_slice_pts (T := T) id off dq (nextOpt.getD old_bs) ={E, ⊤}=∗ Φ old_bs))

private theorem basicMem_store_mono (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (bytes : SpecList (AbstractByte (BasicProvenance Unit)))
    (align : Align) (Φ Ψ : Unit → IProp GF) :
    ⊢@{IProp GF} (∀ r, Φ r -∗ Ψ r) -∗
      basicMem_store_spec T ptr bytes align Φ -∗ basicMem_store_spec T ptr bytes align Ψ := by
  unfold basicMem_store_spec
  iintro Hw ⟨%hal, Hdisj⟩
  isplitr; { ipureintro; exact hal }
  icases Hdisj with (Hempty | Hnon)
  · icases Hempty with ⟨%he, Hφ⟩
    ileft; isplitr; { ipureintro; exact he }
    ispecialize Hw $$ %()
    iapply Hw $$ Hφ
  · icases Hnon with ⟨%hne, %id, %kind, %ba, %asz, %aal, %off, %obs, %hp, #Hi, Hs, Hk⟩
    iright; isplitr; { ipureintro; exact hne }
    iexists id; iexists kind; iexists ba; iexists asz; iexists aal; iexists off; iexists obs
    isplitr; { ipureintro; exact hp }
    isplitr; { iexact Hi }
    isplitl [Hs]; { iexact Hs }
    iintro Hbs
    ispecialize Hw $$ %()
    iapply Hw $$ (Hk $$ Hbs)

private theorem basicMem_store_ne (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (bytes : SpecList (AbstractByte (BasicProvenance Unit)))
    (align : Align) {n : Nat} {Φ Ψ : Unit → IProp GF} (h : ∀ r, Φ r ≡{n}≡ Ψ r) :
    basicMem_store_spec T ptr bytes align Φ ≡{n}≡ basicMem_store_spec T ptr bytes align Ψ := by
  unfold basicMem_store_spec
  refine sep_ne.ne .rfl (or_ne.ne (sep_ne.ne .rfl (h ())) ?_)
  refine sep_ne.ne .rfl (exists_ne fun _ => exists_ne fun _ => exists_ne fun _ =>
    exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => ?_)
  exact sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl (wand_ne.ne .rfl (h ()))))

private theorem basicMem_load_mono (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (Φ Ψ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) :
    ⊢@{IProp GF} (∀ r, Φ r -∗ Ψ r) -∗
      basicMem_load_spec T ptr len align Φ -∗ basicMem_load_spec T ptr len align Ψ := by
  unfold basicMem_load_spec
  iintro Hw ⟨%hal, Hdisj⟩
  isplitr; { ipureintro; exact hal }
  icases Hdisj with (Hz | Hnz)
  · icases Hz with ⟨%hz, Hφ⟩
    ileft; isplitr; { ipureintro; exact hz }
    ispecialize Hw $$ %([]); iapply Hw $$ Hφ
  · icases Hnz with ⟨%hnz, %id, %k, %ba, %asz, %aal, %off, %dq, %bs, %hp, #Hi, Hs, Hk⟩
    iright; isplitr; { ipureintro; exact hnz }
    iexists id; iexists k; iexists ba; iexists asz; iexists aal; iexists off; iexists dq; iexists bs
    isplitr; { ipureintro; exact hp }; isplitr; { iexact Hi }; isplitl [Hs]; { iexact Hs }
    iintro Hs'; ispecialize Hw $$ %bs; iapply Hw $$ (Hk $$ Hs')

private theorem basicMem_load_ne (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    {n : Nat} {Φ Ψ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF}
    (h : ∀ r, Φ r ≡{n}≡ Ψ r) :
    basicMem_load_spec T ptr len align Φ ≡{n}≡ basicMem_load_spec T ptr len align Ψ := by
  unfold basicMem_load_spec
  refine sep_ne.ne .rfl (or_ne.ne (sep_ne.ne .rfl (h [])) ?_)
  refine sep_ne.ne .rfl (exists_ne fun _ => exists_ne fun _ => exists_ne fun _ =>
    exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => exists_ne fun bs => ?_)
  exact sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl (wand_ne.ne .rfl (h bs))))

private theorem basicMem_atomicRmw_mono (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (f : SpecList (AbstractByte (BasicProvenance Unit)) →
      ResultPanicM (Option (SpecList (AbstractByte (BasicProvenance Unit)))))
    (Φ Ψ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF) :
    ⊢@{IProp GF} (∀ r, Φ r -∗ Ψ r) -∗
      basicMem_atomicRmw_spec T ptr len align f Φ -∗ basicMem_atomicRmw_spec T ptr len align f Ψ := by
  unfold basicMem_atomicRmw_spec
  iintro Hw ⟨%hp, %E, Hopen⟩
  isplitr; { ipureintro; exact hp }
  iexists E
  imod Hopen with ⟨%id, %k, %ba, %asz, %aal, %off, %dq, %obs, %nextOpt, %hcond, #Hi, Hs, Hk⟩
  imodintro
  iexists id, k, ba, asz, aal, off, dq, obs, nextOpt
  isplitr; { ipureintro; exact hcond }
  isplitr; { iexact Hi }
  isplitl [Hs]; { iexact Hs }
  iintro Hs'
  imod Hk $$ Hs' with Hφ
  imodintro
  ispecialize Hw $$ %obs
  iapply Hw $$ Hφ

private theorem basicMem_atomicRmw_ne (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (f : SpecList (AbstractByte (BasicProvenance Unit)) →
      ResultPanicM (Option (SpecList (AbstractByte (BasicProvenance Unit)))))
    {n : Nat} {Φ Ψ : SpecList (AbstractByte (BasicProvenance Unit)) → IProp GF}
    (h : ∀ r, Φ r ≡{n}≡ Ψ r) :
    basicMem_atomicRmw_spec T ptr len align f Φ ≡{n}≡ basicMem_atomicRmw_spec T ptr len align f Ψ := by
  unfold basicMem_atomicRmw_spec
  refine sep_ne.ne .rfl (exists_ne fun E => BIFUpdate.ne.ne ?_)
  refine exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => exists_ne fun _ =>
    exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => exists_ne fun obs =>
    exists_ne fun _ => ?_
  exact sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl (wand_ne.ne .rfl (BIFUpdate.ne.ne (h obs)))))

def basicMem_handle (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF]
    (LeakPost : IProp GF := iprop(True)) :
    (q : (MemCastSig (BasicMem T)).Req) →
    ((MemCastSig (BasicMem T)).Resp q → IProp GF) → IProp GF
  | .inl (.allocate kind size align), Φ =>
    iprop(⌜Target.validSize T size = true⌝ ∗
      ∀ id, ∀ addr,
        ⌜addr > 0 ∧ align.isAligned addr = true ∧
          SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ -∗
        alloc_info (T := T) id kind addr size align -∗
        alloc_alive (T := T) id kind size (.own 1) -∗
        alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit) -∗
        Φ { addr := addr, provenance := some (id, ()) })
  | .inl (.deallocate ptr kind size align), Φ =>
    iprop(∃ id, ∃ bs,
      ⌜ptr.provenance = some (id, ()) ∧ bs.length = size.bytesNat⌝ ∗
      alloc_info (T := T) id kind ptr.addr size align ∗
      alloc_alive (T := T) id kind size (.own 1) ∗
      alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) bs ∗
      Φ ())
  | .inl (.store ptr bytes align .None), Φ => basicMem_store_spec T ptr bytes align Φ
  | .inl (.store ptr bytes align .Atomic), Φ =>
    iprop(∃ (E : CoPset), |={⊤, E}=> basicMem_store_spec T ptr bytes align (fun () => iprop(|={E, ⊤}=> Φ ())))
  | .inl (.storeUnwrap ptr bytes align .None), Φ => basicMem_store_spec T ptr bytes align Φ
  | .inl (.storeUnwrap ptr bytes align .Atomic), Φ =>
    iprop(∃ (E : CoPset), |={⊤, E}=> basicMem_store_spec T ptr bytes align (fun () => iprop(|={E, ⊤}=> Φ ())))
  | .inl (.load ptr len align .None), Φ => basicMem_load_spec T ptr len align Φ
  | .inl (.load ptr len align .Atomic), Φ =>
    iprop(∃ (E : CoPset), |={⊤, E}=> basicMem_load_spec T ptr len align (fun bs => iprop(|={E, ⊤}=> Φ bs)))
  | .inl (.atomicRmw ptr len align f), Φ => basicMem_atomicRmw_spec T ptr len align f Φ
  | .inl (.isDereferenceable ptr len), Φ =>
    iprop((⌜len.isZero = true⌝ ∗ Φ true) ∨
      (⌜len.isZero = false ∧ ptr.provenance = none⌝ ∗ Φ false) ∨
      (⌜len.isZero = false⌝ ∗ ∃ id, ∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al,
        ⌜ptr.provenance = some (id, ())⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        ((∃ dq,
            ⌜0 ≤ ptr.addr - base_addr ∧
              (ptr.addr - base_addr) + len.bytes ≤ alloc_sz.bytes⌝ ∗
            alloc_alive (T := T) id kind alloc_sz dq ∗
            (alloc_alive (T := T) id kind alloc_sz dq -∗ Φ true)) ∨
         (∀ ok, ⌜ok = true → 0 ≤ ptr.addr - base_addr ∧
           ptr.addr - base_addr + len.bytes ≤ alloc_sz.bytes⌝ -∗ Φ ok))))
  | .inl (.dereferenceable ptr len), Φ =>
    iprop((⌜len.isZero = true⌝ ∗ Φ ()) ∨
      (⌜len.isZero = false⌝ ∗ ∃ id, ∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al, ∃ dq,
        ⌜ptr.provenance = some (id, ()) ∧
          0 ≤ ptr.addr - base_addr ∧
          (ptr.addr - base_addr) + len.bytes ≤ alloc_sz.bytes⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        alloc_alive (T := T) id kind alloc_sz dq ∗
        (alloc_alive (T := T) id kind alloc_sz dq -∗ Φ ())))
  | .inl (.retagPtr _ ptr _ _ _ _), Φ => Φ (ptr, ())
  | .inl (.endCall _), Φ => Φ ()
  | .inl .leakCheck, Φ => iprop(Φ () ∧ LeakPost)
  | .inr (.expose ptr), Φ =>
    match ptr.provenance with
    | none => Φ ()
    | some p => iprop(is_exposed (T := T) p -∗ Φ ())
  | .inr (.int2ptr addr), Φ =>
    iprop(Φ { addr := addr, provenance := none } ∨
      (∃ p, is_exposed (T := T) p ∗ (is_exposed (T := T) p -∗ Φ { addr := addr, provenance := some p })))

def basicMem_iHandler (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF]
    (LeakPost : IProp GF := iprop(True)) :
    iHandler (MemCastSig (BasicMem T)) GF where
  handle := basicMem_handle T LeakPost
  mono := by
    intro q Φ Ψ
    rcases q with (mq | cq)
    · cases mq with
      | allocate kind size align =>
        dsimp only [basicMem_handle]
        iintro Hw ⟨%hv, Hk⟩
        isplitr; { ipureintro; exact hv }
        iintro %id %addr %hp Hi Hf Hs
        ispecialize Hw $$ %{ addr := addr, provenance := some (id, ()) }
        iapply Hw $$ (Hk $$ %id %addr %hp Hi Hf Hs)
      | deallocate ptr kind size align =>
        dsimp only [basicMem_handle]
        iintro Hw ⟨%id, %bs, %hp, #Hi, Hf, Hs, Hφ⟩
        iexists id; iexists bs
        isplitr; { ipureintro; exact hp }
        isplitr; { iexact Hi }
        isplitl [Hf]; { iexact Hf }
        isplitl [Hs]; { iexact Hs }
        ispecialize Hw $$ %()
        iapply Hw $$ Hφ
      | store ptr bytes align atomicity =>
        cases atomicity with
        | None => exact basicMem_store_mono T ptr bytes align Φ Ψ
        | Atomic =>
          dsimp only [basicMem_handle]
          iintro Hw ⟨%E, Hopen⟩
          iexists E
          imod Hopen with Hs
          imodintro
          iapply (basicMem_store_mono T ptr bytes align _ _) $$ [Hw] Hs
          iintro %r Hupd
          imod Hupd with Hφ
          imodintro
          ispecialize Hw $$ %r
          iapply Hw $$ Hφ
      | storeUnwrap ptr bytes align atomicity =>
        cases atomicity with
        | None => exact basicMem_store_mono T ptr bytes align Φ Ψ
        | Atomic =>
          dsimp only [basicMem_handle]
          iintro Hw ⟨%E, Hopen⟩
          iexists E
          imod Hopen with Hs
          imodintro
          iapply (basicMem_store_mono T ptr bytes align _ _) $$ [Hw] Hs
          iintro %r Hupd
          imod Hupd with Hφ
          imodintro
          ispecialize Hw $$ %r
          iapply Hw $$ Hφ
      | load ptr len align atomicity =>
        cases atomicity with
        | None => exact basicMem_load_mono T ptr len align Φ Ψ
        | Atomic =>
          dsimp only [basicMem_handle]
          iintro Hw ⟨%E, Hopen⟩
          iexists E
          imod Hopen with Hl
          imodintro
          iapply (basicMem_load_mono T ptr len align _ _) $$ [Hw] Hl
          iintro %bs Hupd
          imod Hupd with Hφ
          imodintro
          ispecialize Hw $$ %bs
          iapply Hw $$ Hφ
      | atomicRmw ptr len align f =>
        exact basicMem_atomicRmw_mono T ptr len align f Φ Ψ
      | isDereferenceable ptr len =>
        dsimp only [basicMem_handle]
        iintro Hw Hdisj
        icases Hdisj with (Hz | Hrem)
        · icases Hz with ⟨%hz, Hφ⟩
          ileft; isplitr; { ipureintro; exact hz }
          ispecialize Hw $$ %true; iapply Hw $$ Hφ
        · iright; icases Hrem with (Hnone | Hprov)
          · icases Hnone with ⟨%hn, Hφ⟩
            ileft; isplitr; { ipureintro; exact hn }
            ispecialize Hw $$ %false; iapply Hw $$ Hφ
          · icases Hprov with ⟨%hnz, %id, %k, %ba, %asz, %aal, %hp, #Hi, Hcase⟩
            iright; isplitr; { ipureintro; exact hnz }
            iexists id; iexists k; iexists ba; iexists asz; iexists aal
            isplitr; { ipureintro; exact hp }; isplitr; { iexact Hi }
            icases Hcase with (Hs | Hpure)
            · icases Hs with ⟨%dq, %hbp, Hal, Hk⟩
              ileft; iexists dq
              isplitr; { ipureintro; exact hbp }; isplitl [Hal]; { iexact Hal }
              iintro Hal'; ispecialize Hw $$ %true; iapply Hw $$ (Hk $$ Hal')
            · iright; iintro %ok %hok
              ispecialize Hw $$ %ok; iapply Hw $$ (Hpure $$ %ok %hok)
      | dereferenceable ptr len =>
        dsimp only [basicMem_handle]
        iintro Hw Hdisj
        icases Hdisj with (Hz | Hnz)
        · icases Hz with ⟨%hz, Hφ⟩
          ileft; isplitr; { ipureintro; exact hz }
          ispecialize Hw $$ %(); iapply Hw $$ Hφ
        · icases Hnz with ⟨%hnz, %id, %k, %ba, %asz, %aal, %dq, %hp, #Hi, Hal, Hk⟩
          iright; isplitr; { ipureintro; exact hnz }
          iexists id; iexists k; iexists ba; iexists asz; iexists aal; iexists dq
          isplitr; { ipureintro; exact hp }; isplitr; { iexact Hi }; isplitl [Hal]; { iexact Hal }
          iintro Hal'; ispecialize Hw $$ %(); iapply Hw $$ (Hk $$ Hal')
      | retagPtr _ ptr _ _ _ _ =>
        dsimp only [basicMem_handle]; iintro Hw Hφ; ispecialize Hw $$ %(ptr, ()); iapply Hw $$ Hφ
      | endCall _ =>
        dsimp only [basicMem_handle]; iintro Hw Hφ; ispecialize Hw $$ %(); iapply Hw $$ Hφ
      | leakCheck =>
        dsimp only [basicMem_handle]
        iintro Hw Hconj
        isplit
        · ispecialize Hw $$ %()
          iapply Hw
          iapply BI.and_elim_l $$ Hconj
        · iapply BI.and_elim_r $$ Hconj
    · cases cq with
      | expose ptr =>
        dsimp only [basicMem_handle]
        cases ptr.provenance with
        | none => iintro Hw Hφ; ispecialize Hw $$ %(); iapply Hw $$ Hφ
        | some p => iintro Hw Hk Hp; ispecialize Hw $$ %(); iapply Hw $$ (Hk $$ Hp)
      | int2ptr addr =>
        dsimp only [basicMem_handle]
        iintro Hw Hdisj
        icases Hdisj with (Hn | Hp)
        · ileft; ispecialize Hw $$ %{ addr := addr, provenance := none }; iapply Hw $$ Hn
        · icases Hp with ⟨%p, #Hexp, Hk⟩
          iright; iexists p; isplitr; { iexact Hexp }
          iintro Hp'; ispecialize Hw $$ %{ addr := addr, provenance := some p }; iapply Hw $$ (Hk $$ Hp')
  handle_ne := by
    intro q n Φ Ψ h
    rcases q with (mq | cq)
    · cases mq with
      | allocate _ _ _ =>
        refine sep_ne.ne .rfl (forall_ne fun id => forall_ne fun addr => ?_)
        exact wand_ne.ne .rfl (wand_ne.ne .rfl (wand_ne.ne .rfl (wand_ne.ne .rfl (h _))))
      | deallocate _ _ _ _ =>
        refine exists_ne fun _ => exists_ne fun _ =>
          sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl (h ()))))
      | store ptr bytes align atomicity =>
        cases atomicity with
        | None => exact basicMem_store_ne T ptr bytes align h
        | Atomic =>
          exact exists_ne fun E => BIFUpdate.ne.ne (basicMem_store_ne T ptr bytes align fun r => BIFUpdate.ne.ne (h r))
      | storeUnwrap ptr bytes align atomicity =>
        cases atomicity with
        | None => exact basicMem_store_ne T ptr bytes align h
        | Atomic =>
          exact exists_ne fun E => BIFUpdate.ne.ne (basicMem_store_ne T ptr bytes align fun r => BIFUpdate.ne.ne (h r))
      | load ptr len align atomicity =>
        cases atomicity with
        | None => exact basicMem_load_ne T ptr len align h
        | Atomic =>
          exact exists_ne fun E => BIFUpdate.ne.ne (basicMem_load_ne T ptr len align fun r => BIFUpdate.ne.ne (h r))
      | atomicRmw ptr len align f => exact basicMem_atomicRmw_ne T ptr len align f h
      | isDereferenceable _ _ =>
        refine or_ne.ne (sep_ne.ne .rfl (h true)) (or_ne.ne (sep_ne.ne .rfl (h false)) ?_)
        refine sep_ne.ne .rfl (exists_ne fun _ => exists_ne fun _ => exists_ne fun _ =>
          exists_ne fun _ => exists_ne fun _ => sep_ne.ne .rfl (sep_ne.ne .rfl (or_ne.ne ?_ ?_)))
        · refine exists_ne fun _ => ?_
          exact sep_ne.ne .rfl (sep_ne.ne .rfl (wand_ne.ne .rfl (h true)))
        · exact forall_ne fun ok => wand_ne.ne .rfl (h ok)
      | dereferenceable _ _ =>
        refine or_ne.ne (sep_ne.ne .rfl (h ())) (sep_ne.ne .rfl (exists_ne fun _ => exists_ne fun _ =>
          exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => exists_ne fun _ =>
          sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl (wand_ne.ne .rfl (h ()))))))
      | retagPtr _ ptr _ _ _ _ => exact h (ptr, ())
      | endCall _ => exact h ()
      | leakCheck => exact and_ne.ne (h ()) .rfl
    · cases cq with
      | expose ptr =>
        dsimp only [basicMem_handle]
        cases ptr.provenance with
        | none => exact h ()
        | some _ => exact wand_ne.ne .rfl (h ())
      | int2ptr addr =>
        exact or_ne.ne (h _) (exists_ne fun p => sep_ne.ne .rfl (wand_ne.ne .rfl (h _)))

def lang_iHandler (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF := iprop(True)) :
    iHandler (LangStepSig (BasicMem T)) GF :=
  iHandler.sum
    (iHandler.sum (base_iHandler (BasicProvenance Unit)) H_conc)
    (basicMem_iHandler T LeakPost)

def raceMem_beginNaStore_spec (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (bytes : SpecList (AbstractByte (BasicProvenance Unit)))
    (align : Align) (Φ : Option AccessId → IProp GF) : IProp GF :=
  iprop(⌜align.isAligned ptr.addr = true⌝ ∗
    ((⌜bytes = []⌝ ∗ Φ none) ∨
     (⌜bytes ≠ []⌝ ∗ ∃ id, ∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al, ∃ off, ∃ old_bs,
       ⌜ptr.provenance = some (id, ()) ∧ off.bytes = ptr.addr - base_addr ∧
         old_bs.length = bytes.length⌝ ∗
       alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
       alloc_slice_pts (T := T) id off (.own 1) old_bs ∗
       (∀ tok, access_ticket (T := T) tok ⟨id, off, .own 1, bytes, .Store⟩ -∗ Φ (some tok)))))

def raceMem_beginNaLoad_spec (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) (align : Align)
    (Φ : SpecList (AbstractByte (BasicProvenance Unit)) × Option AccessId → IProp GF) : IProp GF :=
  iprop(⌜align.isAligned ptr.addr = true⌝ ∗
    ((⌜len.isZero = true⌝ ∗ Φ ([], none)) ∨
     (⌜len.isZero = false⌝ ∗ ∃ id, ∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al, ∃ off, ∃ dq, ∃ bs,
       ⌜ptr.provenance = some (id, ()) ∧ off.bytes = ptr.addr - base_addr ∧
         bs.length = len.bytesNat⌝ ∗
       alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
       alloc_slice_pts (T := T) id off dq bs ∗
       (∀ tok, access_ticket (T := T) tok ⟨id, off, dq, bs, .Load⟩ -∗ Φ (bs, some tok)))))

private theorem raceMem_beginNaStore_mono (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (bytes : SpecList (AbstractByte (BasicProvenance Unit)))
    (align : Align) (Φ Ψ : Option AccessId → IProp GF) :
    ⊢@{IProp GF} (∀ r, Φ r -∗ Ψ r) -∗
      raceMem_beginNaStore_spec T ptr bytes align Φ -∗ raceMem_beginNaStore_spec T ptr bytes align Ψ := by
  unfold raceMem_beginNaStore_spec
  iintro Hw ⟨%hal, Hdisj⟩
  isplitr; { ipureintro; exact hal }
  icases Hdisj with (Hempty | Hnon)
  · icases Hempty with ⟨%he, Hφ⟩
    ileft; isplitr; { ipureintro; exact he }
    ispecialize Hw $$ %none; iapply Hw $$ Hφ
  · icases Hnon with ⟨%hne, %id, %kind, %ba, %asz, %aal, %off, %obs, %hp, #Hi, Hs, Hk⟩
    iright; isplitr; { ipureintro; exact hne }
    iexists id, kind, ba, asz, aal, off, obs
    isplitr; { ipureintro; exact hp }
    isplitr; { iexact Hi }
    isplitl [Hs]; { iexact Hs }
    iintro %tok Htok
    ispecialize Hw $$ %(some tok)
    iapply Hw $$ (Hk $$ %tok Htok)

private theorem raceMem_beginNaStore_ne (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (bytes : SpecList (AbstractByte (BasicProvenance Unit)))
    (align : Align) {n : Nat} {Φ Ψ : Option AccessId → IProp GF} (h : ∀ r, Φ r ≡{n}≡ Ψ r) :
    raceMem_beginNaStore_spec T ptr bytes align Φ ≡{n}≡ raceMem_beginNaStore_spec T ptr bytes align Ψ := by
  unfold raceMem_beginNaStore_spec
  refine sep_ne.ne .rfl (or_ne.ne (sep_ne.ne .rfl (h none)) ?_)
  refine sep_ne.ne .rfl (exists_ne fun _ => exists_ne fun _ => exists_ne fun _ =>
    exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => ?_)
  exact sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl (forall_ne fun tok => wand_ne.ne .rfl (h (some tok)))))

def raceMem_handle (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF]
    (LeakPost : IProp GF := iprop(True)) :
    (q : (RaceMemCastSig (BasicMem T)).Req) →
    ((RaceMemCastSig (BasicMem T)).Resp q → IProp GF) → IProp GF
  | .inl (.beginNaStore ptr bytes align), Φ => raceMem_beginNaStore_spec T ptr bytes align Φ
  | .inl (.beginNaStoreUnwrap ptr bytes align), Φ => raceMem_beginNaStore_spec T ptr bytes align Φ
  | .inl (.beginNaLoad ptr len align), Φ => raceMem_beginNaLoad_spec T ptr len align Φ
  | .inl (.endAccess tok), Φ =>
    iprop(∃ e : AccessTicket, access_ticket (T := T) tok e ∗
      (alloc_slice_pts (T := T) e.id e.off e.dq e.bs -∗ Φ ()))
  | .inl (.base mq), Φ => basicMem_handle T LeakPost (.inl mq) Φ
  | .inr cq, Φ => basicMem_handle T LeakPost (.inr cq) Φ

def raceMem_iHandler (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF]
    (LeakPost : IProp GF := iprop(True)) :
    iHandler (RaceMemCastSig (BasicMem T)) GF where
  handle := raceMem_handle T LeakPost
  mono := by
    intro q Φ Ψ
    rcases q with (rq | cq)
    · cases rq with
      | beginNaStore ptr bytes align => exact raceMem_beginNaStore_mono T ptr bytes align Φ Ψ
      | beginNaStoreUnwrap ptr bytes align => exact raceMem_beginNaStore_mono T ptr bytes align Φ Ψ
      | beginNaLoad ptr len align =>
        dsimp only [raceMem_handle, raceMem_beginNaLoad_spec]
        iintro Hw ⟨%hal, Hdisj⟩
        isplitr; { ipureintro; exact hal }
        icases Hdisj with (Hz | Hnz)
        · icases Hz with ⟨%hz, Hφ⟩
          ileft; isplitr; { ipureintro; exact hz }
          ispecialize Hw $$ %([], none); iapply Hw $$ Hφ
        · icases Hnz with ⟨%hnz, %id, %k, %ba, %asz, %aal, %off, %dq, %bs, %hp, #Hi, Hs, Hk⟩
          iright; isplitr; { ipureintro; exact hnz }
          iexists id, k, ba, asz, aal, off, dq, bs
          isplitr; { ipureintro; exact hp }; isplitr; { iexact Hi }; isplitl [Hs]; { iexact Hs }
          iintro %tok Htok; ispecialize Hw $$ %(bs, some tok); iapply Hw $$ (Hk $$ %tok Htok)
      | endAccess tok =>
        dsimp only [raceMem_handle]
        iintro Hw ⟨%e, Htok, Hk⟩
        iexists e; isplitl [Htok]; { iexact Htok }
        iintro Hs; ispecialize Hw $$ %(); iapply Hw $$ (Hk $$ Hs)
      | base mq => exact (basicMem_iHandler T LeakPost).mono (.inl mq) Φ Ψ
    · exact (basicMem_iHandler T LeakPost).mono (.inr cq) Φ Ψ
  handle_ne := by
    intro q n Φ Ψ h
    rcases q with (rq | cq)
    · cases rq with
      | beginNaStore ptr bytes align => exact raceMem_beginNaStore_ne T ptr bytes align h
      | beginNaStoreUnwrap ptr bytes align => exact raceMem_beginNaStore_ne T ptr bytes align h
      | beginNaLoad _ _ _ =>
        refine sep_ne.ne .rfl (or_ne.ne (sep_ne.ne .rfl (h ([], none))) ?_)
        refine sep_ne.ne .rfl (exists_ne fun _ => exists_ne fun _ => exists_ne fun _ =>
          exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => exists_ne fun _ => exists_ne fun bs => ?_)
        exact sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl (forall_ne fun tok => wand_ne.ne .rfl (h (bs, some tok)))))
      | endAccess _ =>
        exact exists_ne fun _ => sep_ne.ne .rfl (wand_ne.ne .rfl (h ()))
      | base mq => exact (basicMem_iHandler T LeakPost).handle_ne (.inl mq) h
    · exact (basicMem_iHandler T LeakPost).handle_ne (.inr cq) h

def raceLang_iHandler (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [G : BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF := iprop(True)) :
    iHandler (RaceLangSig (BasicMem T)) GF :=
  iHandler.sum
    (iHandler.sum (base_iHandler (BasicProvenance Unit)) (raceConc_iHandler H_conc))
    (raceMem_iHandler T LeakPost)

end LogicalHandlers

end MiniRust.Iris
