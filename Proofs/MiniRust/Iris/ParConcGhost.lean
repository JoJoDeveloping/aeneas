import Proofs.MiniRust.Iris.ITreeBase
import MiniRustSpec.Lang.LangStep

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.ORA
  Specr MiniRust

/-- Ghost-map functor over `Nat` keys (used by thread-status and lock ghost maps). -/
abbrev SeqLockMapF (V : Type _) := Std.ExtTreeMap Nat V compare

section MapHelpers

private def natListToMapAux {α : Type} (i : Nat) : List α → SeqLockMapF α
  | [] => ∅
  | x :: rest => Iris.Std.insert (natListToMapAux (i + 1) rest) i x

def natListToMap {α : Type} (l : List α) : SeqLockMapF α :=
  natListToMapAux 0 l

private theorem natListToMapAux_get? {α : Type} (k : Nat) :
    ∀ (i : Nat) (l : List α),
      Iris.Std.get? (natListToMapAux i l) k =
        if _ : i ≤ k then l[k - i]? else none
  | _, [] => by
    simp [natListToMapAux, Iris.Std.LawfulPartialMap.get?_empty]
  | i, x :: rest => by
    have ih := natListToMapAux_get? k (i + 1) rest
    dsimp only [natListToMapAux]
    by_cases hki : i = k
    · subst hki
      rw [Iris.Std.LawfulPartialMap.get?_insert_eq rfl]
      simp
    · rw [Iris.Std.LawfulPartialMap.get?_insert_ne hki, ih]
      by_cases hik : i ≤ k
      · have hik1 : i + 1 ≤ k := by omega
        have hsub : k - i = (k - (i + 1)) + 1 := by omega
        simp [hik, hik1, hsub]
      · have hik1 : ¬ i + 1 ≤ k := by omega
        simp [hik, hik1]

theorem natListToMap_get? {α : Type} (l : List α) (k : Nat) :
    Iris.Std.get? (natListToMap l) k = l[k]? := by
  simpa [natListToMap] using natListToMapAux_get? k 0 l

theorem natListToMap_insert_push {α : Type} (l : List α) (v : α) :
    Iris.Std.insert (natListToMap l) l.length v = natListToMap (l ++ [v]) := by
  apply Iris.Std.LawfulPartialMap.equiv_iff_eq.mp
  intro k
  by_cases hk : l.length = k
  · subst hk
    rw [Iris.Std.LawfulPartialMap.get?_insert_eq rfl, natListToMap_get?]
    simp
  · rw [Iris.Std.LawfulPartialMap.get?_insert_ne hk, natListToMap_get?, natListToMap_get?]
    by_cases hlt : k < l.length
    · simp [List.getElem?_append_left hlt]
    · have hgt : l.length < k := by omega
      simp [List.getElem?_eq_none (Nat.le_of_lt hgt),
        List.getElem?_append_right (Nat.le_of_lt hgt), show k - l.length ≠ 0 by omega]

theorem natListToMap_insert_set {α : Type} (l : List α) (k : Nat) (v : α) (hklt : k < l.length) :
    Iris.Std.insert (natListToMap l) k v = natListToMap (l.set k v) := by
  apply Iris.Std.LawfulPartialMap.equiv_iff_eq.mp
  intro j
  by_cases hkj : k = j
  · subst hkj
    rw [Iris.Std.LawfulPartialMap.get?_insert_eq rfl, natListToMap_get?]
    simp [hklt]
  · rw [Iris.Std.LawfulPartialMap.get?_insert_ne hkj, natListToMap_get?, natListToMap_get?]
    exact (List.getElem?_set_ne hkj).symm

end MapHelpers

/-! ## 1. Thread Status Ghost Map (`ThreadStatusPreG` / `ThreadStatusGS`) -/

section ThreadStatusSection

inductive ThreadStatus
  | Running
  | Terminated
  deriving Repr, BEq, DecidableEq

class ThreadStatusPreG (GF : BundledGFunctors) where
  status_pre : GhostMapG GF Nat ThreadStatus SeqLockMapF
  count_pre : GhostMapG GF Nat Nat SeqLockMapF

class ThreadStatusGS (GF : BundledGFunctors) extends ThreadStatusPreG GF where
  thread_status_name : GName
  thread_count_name : GName

private def thread_count_auth {GF : BundledGFunctors} [G : ThreadStatusGS GF]
    (n : Nat) : IProp GF :=
  @ghost_map_auth SeqLockMapF Nat GF Nat _ G.count_pre G.thread_count_name (.own 1)
    (Iris.Std.insert (∅ : SeqLockMapF Nat) 0 n)

def thread_count {GF : BundledGFunctors} [G : ThreadStatusGS GF]
    (n : Nat) : IProp GF :=
  @ghost_map_elem SeqLockMapF Nat GF Nat _ G.count_pre G.thread_count_name (.own 1) 0 n

instance thread_count_timeless {GF : BundledGFunctors} [G : ThreadStatusGS GF] (n : Nat) :
    Timeless (thread_count (GF := GF) n) := by
  unfold thread_count
  letI := G.count_pre
  infer_instance

def thread_status_auth {GF : BundledGFunctors} [G : ThreadStatusGS GF]
    (sts : List ThreadStatus) : IProp GF :=
  iprop(@ghost_map_auth SeqLockMapF Nat GF ThreadStatus _ G.status_pre G.thread_status_name (.own 1)
      (natListToMap sts) ∗
    thread_count_auth sts.length)

def thread_status {GF : BundledGFunctors} [G : ThreadStatusGS GF]
    (tid : Nat) (dq : DFrac) (st : ThreadStatus) : IProp GF :=
  @ghost_map_elem SeqLockMapF Nat GF ThreadStatus _ G.status_pre G.thread_status_name dq tid st

def thread_terminated {GF : BundledGFunctors} [ThreadStatusGS GF] (tid : Nat) : IProp GF :=
  thread_status tid .discard .Terminated

instance thread_terminated_persistent {GF : BundledGFunctors} [ThreadStatusGS GF] (tid : Nat) :
    Persistent (thread_terminated (GF := GF) tid) := by
  unfold thread_terminated thread_status
  letI := ‹ThreadStatusGS GF›.status_pre
  infer_instance

instance thread_status_timeless {GF : BundledGFunctors} [ThreadStatusGS GF]
    (tid : Nat) (dq : DFrac) (st : ThreadStatus) :
    Timeless (thread_status (GF := GF) tid dq st) := by
  unfold thread_status
  letI := ‹ThreadStatusGS GF›.status_pre
  infer_instance

theorem thread_status_init {GF : BundledGFunctors} [hpre : ThreadStatusPreG GF] :
    ⊢@{IProp GF} |==> ∃ (G : ThreadStatusGS GF),
      @thread_status_auth GF G [.Running] ∗
      @thread_status GF G 0 (.own 1) .Running ∗
      @thread_count GF G 1 := by
  istart
  imod (@ghost_map_alloc_empty GF Nat ThreadStatus SeqLockMapF _ hpre.status_pre _)
    with ⟨%γs, Hauth⟩
  imod (@ghost_map_insert GF Nat ThreadStatus SeqLockMapF _ hpre.status_pre γs
    _ 0 ThreadStatus.Running (get?_empty 0)) $$ Hauth with ⟨Hauth, H0⟩
  imod (@ghost_map_alloc_empty GF Nat Nat SeqLockMapF _ hpre.count_pre _)
    with ⟨%γc, Hcauth⟩
  imod (@ghost_map_insert GF Nat Nat SeqLockMapF _ hpre.count_pre γc
    _ 0 1 (get?_empty 0)) $$ Hcauth with ⟨Hcauth, Hc⟩
  have hmap : natListToMap [ThreadStatus.Running] =
      Iris.Std.insert (∅ : SeqLockMapF ThreadStatus) 0 ThreadStatus.Running := by
    apply Iris.Std.LawfulPartialMap.equiv_iff_eq.mp
    intro k
    by_cases hk : k = 0
    · subst hk; rw [natListToMap_get?, get?_insert_eq rfl]; rfl
    · rw [natListToMap_get?, get?_insert_ne (Ne.symm hk), get?_empty]
      cases k with
      | zero => exact absurd rfl hk
      | succ _ => rfl
  let inst : ThreadStatusGS GF :=
    { status_pre := hpre.status_pre
      count_pre := hpre.count_pre
      thread_status_name := γs
      thread_count_name := γc }
  iexists inst
  imodintro
  unfold thread_status_auth thread_count_auth thread_status thread_count
  rw [hmap]
  isplitl [Hauth Hcauth]
  · isplitl [Hauth] <;> iassumption
  · isplitl [H0] <;> iassumption

theorem thread_status_spawn {GF : BundledGFunctors} [G : ThreadStatusGS GF]
    (sts : List ThreadStatus) (n : Nat) :
    ⊢@{IProp GF} thread_status_auth sts -∗ thread_count n ==∗
      ⌜sts.length = n⌝ ∗
      thread_status_auth (sts ++ [.Running]) ∗
      thread_count (n + 1) ∗
      thread_status n (.own (Qp.half 1)) .Running ∗
      thread_status n (.own (Qp.half 1)) .Running := by
  unfold thread_status_auth thread_count_auth thread_status thread_count
  iintro ⟨Hauth, Hcauth⟩ Hc
  ihave %hclook := (@ghost_map_lookup GF Nat Nat SeqLockMapF _ G.count_pre G.thread_count_name
    (.own 1) _ 0 (.own 1) n) $$ Hcauth Hc
  rw [get?_insert_eq rfl] at hclook
  have hlen : sts.length = n := Option.some.inj hclook
  subst hlen
  have hnone : Iris.Std.get? (natListToMap sts) sts.length = none := by
    rw [natListToMap_get?]
    exact List.getElem?_eq_none (Nat.le_refl _)
  imod (@ghost_map_insert GF Nat ThreadStatus SeqLockMapF _ G.status_pre G.thread_status_name
    _ sts.length .Running hnone) $$ Hauth with ⟨Hauth', Hfrag⟩
  imod (@ghost_map_update GF Nat Nat SeqLockMapF _ G.count_pre G.thread_count_name
    _ 0 _ (sts.length + 1)) $$ Hcauth Hc with ⟨Hcauth', Hc'⟩
  imodintro
  have hcmap : Iris.Std.insert (Iris.Std.insert (∅ : SeqLockMapF Nat) 0 sts.length) 0 (sts.length + 1) =
      Iris.Std.insert (∅ : SeqLockMapF Nat) 0 (sts ++ [ThreadStatus.Running]).length := by
    apply Iris.Std.LawfulPartialMap.equiv_iff_eq.mp
    intro k
    by_cases hk : 0 = k
    · subst hk; rw [get?_insert_eq rfl, get?_insert_eq rfl]; simp
    · rw [get?_insert_ne hk, get?_insert_ne hk, get?_insert_ne hk]
  rw [natListToMap_insert_push, hcmap]
  isplitr; · ipureintro; rfl
  isplitl [Hauth' Hcauth']
  · isplitl [Hauth'] <;> iassumption
  isplitl [Hc']; · iexact Hc'
  have hsplit := (letI := G.status_pre;
    (ghost_map_elem_fractional (GF := GF) (H := SeqLockMapF)
      G.thread_status_name sts.length ThreadStatus.Running).fractional (Qp.half 1) (Qp.half 1))
  rw [Qp.half_add_half] at hsplit
  iapply hsplit.mp
  iexact Hfrag

theorem thread_status_finish {GF : BundledGFunctors} [G : ThreadStatusGS GF]
    (sts : List ThreadStatus) (tid : Nat) :
    ⊢@{IProp GF} thread_status_auth sts -∗
      thread_status tid (.own (Qp.half 1)) .Running -∗
      thread_status tid (.own (Qp.half 1)) .Running ==∗
      ⌜tid < sts.length ∧ sts[tid]? = some .Running⌝ ∗
      thread_status_auth (sts.set tid .Terminated) ∗
      thread_terminated tid := by
  unfold thread_status_auth thread_status thread_terminated
  iintro ⟨Hauth, Hcauth⟩ H1 H2
  have hsplit := (letI := G.status_pre;
    (ghost_map_elem_fractional (GF := GF) (H := SeqLockMapF)
      G.thread_status_name tid ThreadStatus.Running).fractional (Qp.half 1) (Qp.half 1))
  rw [Qp.half_add_half] at hsplit
  ihave Hfull : iprop(@ghost_map_elem SeqLockMapF Nat GF ThreadStatus _ G.status_pre
      G.thread_status_name (.own 1) tid ThreadStatus.Running) $$ [H1 H2]
  · iapply hsplit.mpr; isplitl [H1] <;> iassumption
  ihave %hlook := (@ghost_map_lookup GF Nat ThreadStatus SeqLockMapF _ G.status_pre
    G.thread_status_name (.own 1) (natListToMap sts) tid (.own 1) ThreadStatus.Running) $$ Hauth Hfull
  rw [natListToMap_get?] at hlook
  have hlt : tid < sts.length := by
    by_cases h : tid < sts.length
    · exact h
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hlook
      cases hlook
  imod (@ghost_map_update GF Nat ThreadStatus SeqLockMapF _ G.status_pre G.thread_status_name
    _ tid _ .Terminated) $$ Hauth Hfull with ⟨Hauth', Hfrag'⟩
  imod (letI := G.status_pre;
    ghost_map_elem_persist G.thread_status_name tid (.own 1) .Terminated) $$ Hfrag' with Hperm
  imodintro
  rw [← natListToMap_insert_set sts tid .Terminated hlt, List.length_set]
  isplitr; · ipureintro; exact ⟨hlt, hlook⟩
  isplitl [Hauth' Hcauth]
  · isplitl [Hauth'] <;> iassumption
  · unfold thread_status; iexact Hperm

theorem thread_status_agree {GF : BundledGFunctors} [G : ThreadStatusGS GF]
    (tid : Nat) (dq1 dq2 : DFrac) (s1 s2 : ThreadStatus) :
    ⊢@{IProp GF} thread_status tid dq1 s1 -∗ thread_status tid dq2 s2 -∗ ⌜s1 = s2⌝ := by
  unfold thread_status
  iintro H1 H2
  ihave %heq := (letI := G.status_pre;
    ghost_map_elem_agree G.thread_status_name tid dq1 dq2 s1 s2) $$ [H1 H2]
  · isplitl [H1] <;> iassumption
  ipureintro; exact heq

theorem thread_status_lookup {GF : BundledGFunctors} [G : ThreadStatusGS GF]
    (sts : List ThreadStatus) (tid : Nat) (dq : DFrac) (st : ThreadStatus) :
    ⊢@{IProp GF} thread_status_auth sts -∗ thread_status tid dq st -∗
      ⌜tid < sts.length ∧ sts[tid]? = some st⌝ := by
  unfold thread_status_auth thread_status
  iintro ⟨Hauth, _⟩ Hfrag
  ihave %hlook := (@ghost_map_lookup GF Nat ThreadStatus SeqLockMapF _ G.status_pre
    G.thread_status_name (.own 1) (natListToMap sts) tid dq st) $$ Hauth Hfrag
  rw [natListToMap_get?] at hlook
  ipureintro
  refine ⟨?_, hlook⟩
  by_cases h : tid < sts.length
  · exact h
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hlook
    cases hlook

end ThreadStatusSection

/-! ## 2. Multi-Threaded Lock Ghost State (`ParLockPreG` / `ParLockGS`) -/

section ParLockSection

class ParLockPreG (GF : BundledGFunctors) where
  phys_lock_pre : GhostMapG GF Nat LockState SeqLockMapF
  logical_lock_pre : GhostMapG GF Nat LockState SeqLockMapF
  woken_tok_pre : GhostMapG GF Nat (Option ThreadId) SeqLockMapF
  owner_tok_pre : GhostMapG GF Nat (Option ThreadId) SeqLockMapF
  lock_count_pre : GhostMapG GF Nat Nat SeqLockMapF

class ParLockGS (GF : BundledGFunctors) extends ParLockPreG GF where
  phys_lock_name : GName
  logical_lock_name : GName
  woken_tok_name : GName
  owner_tok_name : GName
  lock_count_name : GName

private def parLockCountAuth {GF : BundledGFunctors} [G : ParLockGS GF]
    (n : Nat) : IProp GF :=
  @ghost_map_auth SeqLockMapF Nat GF Nat _ G.lock_count_pre G.lock_count_name (.own 1)
    (Iris.Std.insert (∅ : SeqLockMapF Nat) 0 n)

def par_lock_count {GF : BundledGFunctors} [G : ParLockGS GF]
    (n : Nat) : IProp GF :=
  @ghost_map_elem SeqLockMapF Nat GF Nat _ G.lock_count_pre G.lock_count_name (.own 1) 0 n

instance par_lock_count_timeless {GF : BundledGFunctors} [G : ParLockGS GF] (n : Nat) :
    Timeless (par_lock_count (GF := GF) n) := by
  unfold par_lock_count
  letI := G.lock_count_pre
  infer_instance

private def parPhysAuth {GF : BundledGFunctors} [G : ParLockGS GF]
    (m : SeqLockMapF LockState) : IProp GF :=
  @ghost_map_auth SeqLockMapF Nat GF LockState _ G.phys_lock_pre G.phys_lock_name (.own 1) m

private def parPhysElem {GF : BundledGFunctors} [G : ParLockGS GF]
    (lid : Nat) (st : LockState) : IProp GF :=
  @ghost_map_elem SeqLockMapF Nat GF LockState _ G.phys_lock_pre G.phys_lock_name (.own 1) lid st

private def parLogAuth {GF : BundledGFunctors} [G : ParLockGS GF]
    (m : SeqLockMapF LockState) : IProp GF :=
  @ghost_map_auth SeqLockMapF Nat GF LockState _ G.logical_lock_pre G.logical_lock_name (.own 1) m

private def parWokenAuth {GF : BundledGFunctors} [G : ParLockGS GF]
    (m : SeqLockMapF (Option ThreadId)) : IProp GF :=
  @ghost_map_auth SeqLockMapF Nat GF (Option ThreadId) _ G.woken_tok_pre G.woken_tok_name (.own 1) m

private def parWokenElem {GF : BundledGFunctors} [G : ParLockGS GF]
    (lid : Nat) (v : Option ThreadId) : IProp GF :=
  @ghost_map_elem SeqLockMapF Nat GF (Option ThreadId) _ G.woken_tok_pre G.woken_tok_name (.own 1) lid v

private def parOwnerAuth {GF : BundledGFunctors} [G : ParLockGS GF]
    (m : SeqLockMapF (Option ThreadId)) : IProp GF :=
  @ghost_map_auth SeqLockMapF Nat GF (Option ThreadId) _ G.owner_tok_pre G.owner_tok_name (.own 1) m

private def parOwnerElem {GF : BundledGFunctors} [G : ParLockGS GF]
    (lid : Nat) (v : Option ThreadId) : IProp GF :=
  @ghost_map_elem SeqLockMapF Nat GF (Option ThreadId) _ G.owner_tok_pre G.owner_tok_name (.own 1) lid v

def par_lock_logical {GF : BundledGFunctors} [G : ParLockGS GF]
    (lid : Nat) (st : LockState) : IProp GF :=
  @ghost_map_elem SeqLockMapF Nat GF LockState _ G.logical_lock_pre G.logical_lock_name (.own 1) lid st

def par_lock_inv {GF : BundledGFunctors} [ParLockGS GF]
    (lid : Nat) (R : IProp GF) : IProp GF :=
  iprop((∃ owner, par_lock_logical lid (.LockedBy owner)) ∨
    (par_lock_logical lid .Unlocked ∗ R))

def is_par_lock {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [ParLockGS GF]
    (N : Namespace) (lid : Nat) (R : IProp GF) : IProp GF :=
  inv N (par_lock_inv lid R)

instance is_par_lock_persistent {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [ParLockGS GF]
    (N : Namespace) (lid : Nat) (R : IProp GF) :
    Persistent (is_par_lock N lid R) := by
  unfold is_par_lock
  infer_instance

def par_lock_woken {GF : BundledGFunctors} [ParLockGS GF]
    (lid : Nat) (tid : ThreadId) : IProp GF :=
  parWokenElem lid (some tid)

def par_lock_owner {GF : BundledGFunctors} [ParLockGS GF]
    (lid : Nat) (tid : ThreadId) : IProp GF :=
  parOwnerElem lid (some tid)

instance par_lock_logical_timeless {GF : BundledGFunctors} [ParLockGS GF] (lid : Nat) (st : LockState) :
    Timeless (par_lock_logical (GF := GF) lid st) := by
  unfold par_lock_logical
  infer_instance

instance par_lock_woken_timeless {GF : BundledGFunctors} [ParLockGS GF] (lid : Nat) (tid : ThreadId) :
    Timeless (par_lock_woken (GF := GF) lid tid) := by
  unfold par_lock_woken parWokenElem
  infer_instance

instance par_lock_owner_timeless {GF : BundledGFunctors} [ParLockGS GF] (lid : Nat) (tid : ThreadId) :
    Timeless (par_lock_owner (GF := GF) lid tid) := by
  unfold par_lock_owner parOwnerElem
  infer_instance

def ParLockCoherent (physLocks : SpecList LockState)
    (logicalMap : SeqLockMapF LockState)
    (wokenMap ownerMap : SeqLockMapF (Option ThreadId)) : Prop :=
  ∀ lid : Nat,
    (physLocks.length ≤ lid →
      Iris.Std.get? logicalMap lid = none ∧
      Iris.Std.get? wokenMap lid = none ∧
      Iris.Std.get? ownerMap lid = none) ∧
    (physLocks[lid]? = some .Unlocked →
      Iris.Std.get? logicalMap lid = some .Unlocked ∧
      Iris.Std.get? wokenMap lid = some none ∧
      Iris.Std.get? ownerMap lid = some none) ∧
    (∀ tid : ThreadId, physLocks[lid]? = some (.LockedBy tid) →
      (Iris.Std.get? logicalMap lid = some .Unlocked ∧
       Iris.Std.get? wokenMap lid = some (some tid) ∧
       Iris.Std.get? ownerMap lid = some none) ∨
      (Iris.Std.get? logicalMap lid = some (.LockedBy tid) ∧
       Iris.Std.get? wokenMap lid = some none ∧
       Iris.Std.get? ownerMap lid = some (some tid)))

private def parLockSlot {GF : BundledGFunctors} [ParLockGS GF]
    (lid : Nat) (phys : LockState) (logicalMap : SeqLockMapF LockState) : IProp GF :=
  iprop(parPhysElem lid phys ∗
    match phys with
    | .Unlocked =>
      iprop(parWokenElem lid none ∗ parOwnerElem lid none)
    | .LockedBy _ =>
      match Iris.Std.get? logicalMap lid with
      | some .Unlocked => parOwnerElem lid none
      | some (.LockedBy _) => parWokenElem lid none
      | none => iprop(False))

private def parLockSlots {GF : BundledGFunctors} [ParLockGS GF]
    (logicalMap : SeqLockMapF LockState) (i : Nat) : List LockState → IProp GF
  | [] => iprop(emp)
  | phys :: rest => iprop(parLockSlot i phys logicalMap ∗ parLockSlots logicalMap (i + 1) rest)

private theorem parLockSlots_congr {GF : BundledGFunctors} [ParLockGS GF]
    {m₁ m₂ : SeqLockMapF LockState} :
    ∀ (i : Nat) (l : List LockState),
      (∀ k, i ≤ k → k < i + l.length → Iris.Std.get? m₁ k = Iris.Std.get? m₂ k) →
      parLockSlots (GF := GF) m₁ i l = parLockSlots (GF := GF) m₂ i l
  | _, [], _ => rfl
  | i, phys :: rest, h => by
    have hhead : parLockSlot (GF := GF) i phys m₁ = parLockSlot (GF := GF) i phys m₂ := by
      cases phys with
      | Unlocked => rfl
      | LockedBy _ =>
        simp [parLockSlot, h i (Nat.le_refl i) (by simp only [List.length_cons]; omega)]
    have htail := parLockSlots_congr (GF := GF) (i + 1) rest
      (fun k hk1 hk2 => h k (by omega) (by simp only [List.length_cons] at hk2 ⊢; omega))
    unfold parLockSlots
    rw [hhead, htail]

private theorem parLockSlots_push {GF : BundledGFunctors} [ParLockGS GF]
    (logicalMap : SeqLockMapF LockState) (l : List LockState) (v : LockState) (i : Nat) :
    parLockSlots (GF := GF) logicalMap i (l ++ [v]) ⊣⊢
      parLockSlots (GF := GF) logicalMap i l ∗ parLockSlot (i + l.length) v logicalMap := by
  induction l generalizing i with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero, parLockSlots]
    exact sep_emp.trans emp_sep.symm
  | cons phys rest ih =>
    simp only [List.cons_append, List.length_cons, parLockSlots]
    have hih := ih (i + 1)
    rw [show i + (rest.length + 1) = (i + 1) + rest.length by omega]
    isplit
    · iintro ⟨H0, Hrest⟩
      ihave ⟨H1, Hlast⟩ := hih.mp $$ Hrest
      isplitl [H0 H1]
      · isplitl [H0] <;> iassumption
      · iexact Hlast
    · iintro ⟨⟨H0, H1⟩, Hlast⟩
      isplitl [H0]; · iexact H0
      iapply hih.mpr
      isplitl [H1] <;> iassumption

private theorem parLockSlots_split {GF : BundledGFunctors} [ParLockGS GF]
    (logicalMap : SeqLockMapF LockState) :
    ∀ (i lid : Nat) (l : List LockState) (_hi : i ≤ lid) (hlen : lid - i < l.length),
      parLockSlots (GF := GF) logicalMap i l ⊣⊢
        parLockSlot lid (l[lid - i]'hlen) logicalMap ∗
        (∀ phys' log', parLockSlot lid phys' log' -∗
          ⌜∀ k, k ≠ lid → Iris.Std.get? log' k = Iris.Std.get? logicalMap k⌝ -∗
          parLockSlots (GF := GF) log' i (l.set (lid - i) phys'))
  | i, lid, [], _hi, hlen => by simp at hlen
  | i, lid, phys :: rest, _hi, hlen => by
    by_cases heq : i = lid
    · subst heq
      simp only [Nat.sub_self, List.getElem_cons_zero, List.set_cons_zero, parLockSlots]
      isplit
      · iintro ⟨H0, Hrest⟩
        isplitl [H0]; · iexact H0
        iintro %phys' %log' Hnew %hk
        have hcongr := parLockSlots_congr (GF := GF) (i + 1) rest (m₁ := logicalMap) (m₂ := log')
          (fun k hk1 _ => (hk k (by omega)).symm)
        rw [← hcongr]
        isplitl [Hnew] <;> iassumption
      · iintro ⟨H0, Hback⟩
        have heq_refl : ∀ k, k ≠ i → Iris.Std.get? logicalMap k = Iris.Std.get? logicalMap k :=
          fun _ _ => rfl
        ispecialize Hback $$ %phys %logicalMap H0 %heq_refl
        iexact Hback
    · have hi1 : i + 1 ≤ lid := by omega
      have hsub : lid - i = (lid - (i + 1)) + 1 := by omega
      have hlen' : lid - (i + 1) < rest.length := by
        simp only [List.length_cons] at hlen; omega
      have ih := parLockSlots_split (GF := GF) logicalMap (i + 1) lid rest hi1 hlen'
      isplit
      · dsimp only [parLockSlots]
        iintro ⟨H0, Hrest⟩
        simp only [List.getElem_cons_succ, hsub] at ih ⊢
        ihave ⟨Hslot, Hback⟩ := ih.mp $$ Hrest
        isplitl [Hslot]; · iexact Hslot
        iintro %phys' %log' Hnew %hk
        have hhead : parLockSlot (GF := GF) i phys log' = parLockSlot (GF := GF) i phys logicalMap := by
          cases phys with
          | Unlocked => rfl
          | LockedBy _ => simp [parLockSlot, hk i heq]
        dsimp only [parLockSlots, List.set_cons_succ]
        rw [hhead]
        isplitl [H0]; · iexact H0
        iapply Hback $$ Hnew %hk
      · simp only [List.getElem_cons_succ, hsub]
        iintro ⟨Hslot, Hback⟩
        have heq_refl : ∀ k, k ≠ lid → Iris.Std.get? logicalMap k = Iris.Std.get? logicalMap k :=
          fun _ _ => rfl
        ihave Hres := Hback $$ %(rest[lid - (i + 1)]'hlen') %logicalMap Hslot %heq_refl
        have heq_set : parLockSlots (GF := GF) logicalMap i
            ((phys :: rest).set (lid - (i + 1) + 1) (rest[lid - (i + 1)]'hlen')) =
            parLockSlots (GF := GF) logicalMap i (phys :: rest) := by
          rw [List.set_cons_succ, List.set_getElem_self]
        rw [← heq_set]
        iexact Hres

def par_lock_interp {GF : BundledGFunctors} [ParLockGS GF]
    (physLocks : SpecList LockState) : IProp GF :=
  iprop(∃ (logicalMap : SeqLockMapF LockState) (wokenMap ownerMap : SeqLockMapF (Option ThreadId)),
    ⌜ParLockCoherent physLocks logicalMap wokenMap ownerMap⌝ ∗
    parPhysAuth (natListToMap physLocks) ∗
    parLogAuth logicalMap ∗
    parWokenAuth wokenMap ∗
    parOwnerAuth ownerMap ∗
    parLockCountAuth physLocks.length ∗
    parLockSlots logicalMap 0 physLocks)

private theorem parLockCoherent_create (physLocks : SpecList LockState)
    {logicalMap : SeqLockMapF LockState} {wokenMap ownerMap : SeqLockMapF (Option ThreadId)}
    (hcoh : ParLockCoherent physLocks logicalMap wokenMap ownerMap) :
    let lid := physLocks.length
    ParLockCoherent (SpecList.push physLocks .Unlocked)
      (Iris.Std.insert logicalMap lid .Unlocked)
      (Iris.Std.insert wokenMap lid none)
      (Iris.Std.insert ownerMap lid none) := by
  intro lid k
  have hk := hcoh k
  by_cases heq : lid = k
  · subst heq
    refine ⟨fun h => by simp [SpecList.push] at h; omega, fun _ => ?_, fun tid h => ?_⟩
    · simp [get?_insert_eq rfl]
    · dsimp only [SpecList.push] at h
      rw [List.getElem?_append_right (Nat.le_refl _)] at h
      simp at h
  · have hneq : k ≠ lid := Ne.symm heq
    rw [get?_insert_ne heq, get?_insert_ne heq, get?_insert_ne heq]
    refine ⟨fun h => hk.1 (by simp [SpecList.push] at h; omega), fun h => ?_, fun tid h => ?_⟩
    · apply hk.2.1
      by_cases hlt : k < physLocks.length
      · simpa [SpecList.push, List.getElem?_append_left hlt] using h
      · have hgt : physLocks.length < k := by omega
        dsimp only [SpecList.push] at h
        rw [List.getElem?_append_right (Nat.le_of_lt hgt),
          List.getElem?_eq_none (by simp only [List.length_singleton]; omega)] at h
        cases h
    · apply hk.2.2 tid
      by_cases hlt : k < physLocks.length
      · simpa [SpecList.push, List.getElem?_append_left hlt] using h
      · have hgt : physLocks.length < k := by omega
        dsimp only [SpecList.push] at h
        rw [List.getElem?_append_right (Nat.le_of_lt hgt),
          List.getElem?_eq_none (by simp only [List.length_singleton]; omega)] at h
        cases h

private theorem parLockCoherent_set {physLocks : SpecList LockState}
    {logicalMap : SeqLockMapF LockState} {wokenMap ownerMap : SeqLockMapF (Option ThreadId)}
    (hcoh : ParLockCoherent physLocks logicalMap wokenMap ownerMap)
    {lid : Nat} (hlt : lid < physLocks.length) (phys' log' : LockState) (wok' own' : Option ThreadId)
    (hslot : (phys' = .Unlocked → log' = .Unlocked ∧ wok' = none ∧ own' = none) ∧
      (∀ tid : ThreadId, phys' = .LockedBy tid →
        (log' = .Unlocked ∧ wok' = some tid ∧ own' = none) ∨
        (log' = .LockedBy tid ∧ wok' = none ∧ own' = some tid))) :
    ParLockCoherent (physLocks.set lid phys')
      (Iris.Std.insert logicalMap lid log')
      (Iris.Std.insert wokenMap lid wok')
      (Iris.Std.insert ownerMap lid own') := by
  intro k
  by_cases heq : lid = k
  · subst heq
    refine ⟨fun h => by simp at h; omega, fun h => ?_, fun tid h => ?_⟩
    · simp [hlt] at h; subst h
      simpa [get?_insert_eq rfl] using hslot.1 rfl
    · simp [hlt] at h; subst h
      simpa [get?_insert_eq rfl] using hslot.2 tid rfl
  · have hk := hcoh k
    rw [get?_insert_ne heq, get?_insert_ne heq, get?_insert_ne heq,
      List.length_set, List.getElem?_set_ne heq]
    exact hk

theorem par_lock_init {GF : BundledGFunctors} [hpre : ParLockPreG GF] :
    ⊢@{IProp GF} |==> ∃ (G : ParLockGS GF),
      @par_lock_interp GF G [] ∗ @par_lock_count GF G 0 := by
  istart
  imod (@ghost_map_alloc_empty GF Nat LockState SeqLockMapF _ hpre.phys_lock_pre _) with ⟨%γp, Hp⟩
  imod (@ghost_map_alloc_empty GF Nat LockState SeqLockMapF _ hpre.logical_lock_pre _) with ⟨%γl, Hl⟩
  imod (@ghost_map_alloc_empty GF Nat (Option ThreadId) SeqLockMapF _ hpre.woken_tok_pre _) with ⟨%γw, Hw⟩
  imod (@ghost_map_alloc_empty GF Nat (Option ThreadId) SeqLockMapF _ hpre.owner_tok_pre _) with ⟨%γo, Ho⟩
  imod (@ghost_map_alloc_empty GF Nat Nat SeqLockMapF _ hpre.lock_count_pre _) with ⟨%γc, Hca⟩
  imod (@ghost_map_insert GF Nat Nat SeqLockMapF _ hpre.lock_count_pre γc
    _ 0 0 (get?_empty 0)) $$ Hca with ⟨Hca, Hc⟩
  let inst : ParLockGS GF :=
    { phys_lock_pre := hpre.phys_lock_pre
      logical_lock_pre := hpre.logical_lock_pre
      woken_tok_pre := hpre.woken_tok_pre
      owner_tok_pre := hpre.owner_tok_pre
      lock_count_pre := hpre.lock_count_pre
      phys_lock_name := γp
      logical_lock_name := γl
      woken_tok_name := γw
      owner_tok_name := γo
      lock_count_name := γc }
  iexists inst
  imodintro
  unfold par_lock_interp parPhysAuth parLogAuth parWokenAuth parOwnerAuth parLockCountAuth
    par_lock_count parLockSlots natListToMap natListToMapAux
  isplitr [Hc]
  · iexists ∅, ∅, ∅
    isplitr
    · ipureintro
      intro k
      refine ⟨fun _ => ⟨get?_empty k, get?_empty k, get?_empty k⟩, fun h => by simp at h,
        fun _ h => by simp at h⟩
    · isplitl [Hp]; · iexact Hp
      isplitl [Hl]; · iexact Hl
      isplitl [Hw]; · iexact Hw
      isplitl [Ho]; · iexact Ho
      isplitl [Hca]; · iexact Hca
      itrivial
  · iexact Hc

theorem par_lock_create {GF : BundledGFunctors} [G : ParLockGS GF]
    (physLocks : SpecList LockState) (n : Nat) :
    ⊢@{IProp GF} par_lock_interp physLocks -∗ par_lock_count n ==∗
      ⌜physLocks.length = n⌝ ∗
      par_lock_interp (SpecList.push physLocks .Unlocked) ∗
      par_lock_count (n + 1) ∗
      par_lock_logical n .Unlocked := by
  unfold par_lock_interp parPhysAuth parLogAuth parWokenAuth parOwnerAuth parLockCountAuth
    par_lock_count par_lock_logical
  iintro ⟨%logicalMap, %wokenMap, %ownerMap, %hcoh, Hphys, Hlog, Hwok, Hown, Hca, Hslots⟩ Hc
  ihave %hclook := (@ghost_map_lookup GF Nat Nat SeqLockMapF _ G.lock_count_pre G.lock_count_name
    (.own 1) _ 0 (.own 1) n) $$ Hca Hc
  rw [get?_insert_eq rfl] at hclook
  have hlen : physLocks.length = n := Option.some.inj hclook
  subst hlen
  have hnone := (hcoh physLocks.length).1 (Nat.le_refl _)
  have hpnone : Iris.Std.get? (natListToMap physLocks) physLocks.length = none := by
    rw [natListToMap_get?]; exact List.getElem?_eq_none (Nat.le_refl _)
  imod (@ghost_map_insert GF Nat LockState SeqLockMapF _ G.phys_lock_pre G.phys_lock_name
    _ physLocks.length .Unlocked hpnone) $$ Hphys with ⟨Hphys', HphysFrag⟩
  imod (@ghost_map_insert GF Nat LockState SeqLockMapF _ G.logical_lock_pre G.logical_lock_name
    _ physLocks.length .Unlocked hnone.1) $$ Hlog with ⟨Hlog', HlogFrag⟩
  imod (@ghost_map_insert GF Nat (Option ThreadId) SeqLockMapF _ G.woken_tok_pre G.woken_tok_name
    _ physLocks.length none hnone.2.1) $$ Hwok with ⟨Hwok', HwokNone⟩
  imod (@ghost_map_insert GF Nat (Option ThreadId) SeqLockMapF _ G.owner_tok_pre G.owner_tok_name
    _ physLocks.length none hnone.2.2) $$ Hown with ⟨Hown', HownNone⟩
  imod (@ghost_map_update GF Nat Nat SeqLockMapF _ G.lock_count_pre G.lock_count_name
    _ 0 _ (physLocks.length + 1)) $$ Hca Hc with ⟨Hca', Hc'⟩
  imodintro
  have hcmap : Iris.Std.insert (Iris.Std.insert (∅ : SeqLockMapF Nat) 0 physLocks.length) 0
      (physLocks.length + 1) =
      Iris.Std.insert (∅ : SeqLockMapF Nat) 0 (physLocks ++ [LockState.Unlocked]).length := by
    apply Iris.Std.LawfulPartialMap.equiv_iff_eq.mp
    intro k
    by_cases hk : 0 = k
    · subst hk; rw [get?_insert_eq rfl, get?_insert_eq rfl]; simp
    · rw [get?_insert_ne hk, get?_insert_ne hk, get?_insert_ne hk]
  dsimp only [SpecList.push]
  rw [natListToMap_insert_push, hcmap]
  isplitr; · ipureintro; rfl
  isplitr [Hc' HlogFrag]
  · let logMap' := Iris.Std.insert logicalMap physLocks.length .Unlocked
    iexists logMap', (Iris.Std.insert wokenMap physLocks.length none),
      (Iris.Std.insert ownerMap physLocks.length none)
    isplitr; · ipureintro; exact parLockCoherent_create physLocks hcoh
    isplitl [Hphys']; · iexact Hphys'
    isplitl [Hlog']; · iexact Hlog'
    isplitl [Hwok']; · iexact Hwok'
    isplitl [Hown']; · iexact Hown'
    isplitl [Hca']; · iexact Hca'
    have hcongr := parLockSlots_congr (GF := GF) 0 physLocks (m₁ := logicalMap) (m₂ := logMap')
      (fun k _ hlt => (get?_insert_ne (by omega)).symm)
    iapply (parLockSlots_push (GF := GF) logMap' physLocks .Unlocked 0).mpr
    rw [← hcongr]
    isplitl [Hslots]; · iexact Hslots
    simp only [Nat.zero_add, parLockSlot, parPhysElem, parWokenElem, parOwnerElem]
    isplitl [HphysFrag]; · iexact HphysFrag
    isplitl [HwokNone] <;> iassumption
  · isplitl [Hc'] <;> iassumption

theorem par_lock_acquire_unlocked {GF : BundledGFunctors} [G : ParLockGS GF]
    (physLocks : SpecList LockState) (lid : Nat) (tid : ThreadId)
    (hget : physLocks[lid]? = some .Unlocked) :
    ⊢@{IProp GF} par_lock_interp physLocks ==∗
      par_lock_interp (physLocks.set lid (.LockedBy tid)) ∗
      par_lock_woken lid tid := by
  have hlt : lid < physLocks.length := by
    by_cases h : lid < physLocks.length
    · exact h
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget; cases hget
  have helem : physLocks[lid] = .Unlocked := by
    rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
  unfold par_lock_interp parPhysAuth parLogAuth parWokenAuth parOwnerAuth
    par_lock_woken parWokenElem
  iintro ⟨%logicalMap, %wokenMap, %ownerMap, %hcoh, Hphys, Hlog, Hwok, Hown, Hca, Hslots⟩
  have hslot_coh := (hcoh lid).2.1 hget
  have hsplit := (parLockSlots_split (GF := GF) logicalMap 0 lid physLocks (Nat.zero_le lid) (by simpa)).mp
  simp only [Nat.sub_zero, helem, parLockSlot, parPhysElem, parWokenElem, parOwnerElem] at hsplit
  ihave ⟨⟨HphysFrag, HwokNone, HownNone⟩, Hback⟩ := hsplit $$ Hslots
  imod (@ghost_map_update GF Nat LockState SeqLockMapF _ G.phys_lock_pre G.phys_lock_name
    _ lid _ (.LockedBy tid)) $$ Hphys HphysFrag with ⟨Hphys', HphysFrag'⟩
  imod (@ghost_map_update GF Nat (Option ThreadId) SeqLockMapF _ G.woken_tok_pre G.woken_tok_name
    _ lid _ (some tid)) $$ Hwok HwokNone with ⟨Hwok', HwokSome⟩
  imodintro
  rw [natListToMap_insert_set physLocks lid (.LockedBy tid) hlt]
  isplitr [HwokSome]
  · iexists logicalMap, (Iris.Std.insert wokenMap lid (some tid)), ownerMap
    isplitr
    · ipureintro
      have heq_w : Iris.Std.insert logicalMap lid .Unlocked = logicalMap := by
        apply Iris.Std.LawfulPartialMap.equiv_iff_eq.mp
        intro k
        by_cases hk : lid = k
        · subst hk; rw [get?_insert_eq rfl, hslot_coh.1]
        · exact get?_insert_ne hk
      have heq_o : Iris.Std.insert ownerMap lid none = ownerMap := by
        apply Iris.Std.LawfulPartialMap.equiv_iff_eq.mp
        intro k
        by_cases hk : lid = k
        · subst hk; rw [get?_insert_eq rfl, hslot_coh.2.2]
        · exact get?_insert_ne hk
      rw [← heq_w, ← heq_o]
      exact parLockCoherent_set hcoh hlt (.LockedBy tid) .Unlocked (some tid) none
        ⟨(fun h => by cases h), (fun t ht => by cases ht; exact Or.inl ⟨rfl, rfl, rfl⟩)⟩
    isplitl [Hphys']; · iexact Hphys'
    isplitl [Hlog]; · iexact Hlog
    isplitl [Hwok']; · iexact Hwok'
    isplitl [Hown]; · iexact Hown
    isplitl [Hca]; · rw [List.length_set]; iexact Hca
    have heq_refl : ∀ k, k ≠ lid → Iris.Std.get? logicalMap k = Iris.Std.get? logicalMap k :=
      fun _ _ => rfl
    ihave Hslots' := Hback $$ %(.LockedBy tid) %logicalMap [HphysFrag' HownNone] %heq_refl
    · dsimp only [parLockSlot, parPhysElem, parOwnerElem]
      rw [hslot_coh.1]
      isplitl [HphysFrag'] <;> iassumption
    iexact Hslots'
  · iexact HwokSome

theorem par_lock_woken_logical_unlocked {GF : BundledGFunctors} [G : ParLockGS GF]
    (physLocks : SpecList LockState) (lid : Nat) (tid : ThreadId) (st : LockState) :
    ⊢@{IProp GF} par_lock_interp physLocks -∗
      par_lock_woken lid tid -∗
      par_lock_logical lid st -∗
      ⌜st = .Unlocked ∧ lid < physLocks.length ∧ physLocks[lid]? = some (.LockedBy tid)⌝ := by
  unfold par_lock_interp parWokenAuth parLogAuth par_lock_woken parWokenElem par_lock_logical
  iintro ⟨%logicalMap, %wokenMap, %ownerMap, %hcoh, Hphys, Hlog, Hwok, Hown, Hca, Hslots⟩ Hwoken HlogFrag
  ihave %hwok := (@ghost_map_lookup GF Nat (Option ThreadId) SeqLockMapF _ G.woken_tok_pre
    G.woken_tok_name (.own 1) wokenMap lid (.own 1) (some tid)) $$ Hwok Hwoken
  ihave %hlog := (@ghost_map_lookup GF Nat LockState SeqLockMapF _ G.logical_lock_pre
    G.logical_lock_name (.own 1) logicalMap lid (.own 1) st) $$ Hlog HlogFrag
  ipureintro
  have hk := hcoh lid
  have hlt : lid < physLocks.length := by
    by_cases h : lid < physLocks.length
    · exact h
    · rw [(hk.1 (Nat.le_of_not_lt h)).2.1] at hwok; cases hwok
  have hphys_some : ∃ p, physLocks[lid]? = some p := ⟨physLocks[lid]'hlt, List.getElem?_eq_getElem hlt⟩
  rcases hphys_some with ⟨p, hp⟩
  cases p with
  | Unlocked =>
    rw [(hk.2.1 hp).2.1] at hwok; cases hwok
  | LockedBy tid' =>
    rcases hk.2.2 tid' hp with ⟨hl, hw, _⟩ | ⟨_, hw, _⟩
    · rw [hw] at hwok; cases hwok
      rw [hl] at hlog; cases hlog
      exact ⟨rfl, hlt, hp⟩
    · rw [hw] at hwok; cases hwok

theorem par_lock_claim {GF : BundledGFunctors} [G : ParLockGS GF]
    (physLocks : SpecList LockState) (lid : Nat) (tid : ThreadId) :
    ⊢@{IProp GF} par_lock_interp physLocks -∗
      par_lock_woken lid tid -∗
      par_lock_logical lid .Unlocked ==∗
      par_lock_interp physLocks ∗
      par_lock_owner lid tid ∗
      par_lock_logical lid (.LockedBy tid) := by
  unfold par_lock_interp parPhysAuth parLogAuth parWokenAuth parOwnerAuth
    par_lock_woken parWokenElem par_lock_owner parOwnerElem par_lock_logical
  iintro ⟨%logicalMap, %wokenMap, %ownerMap, %hcoh, Hphys, Hlog, Hwok, Hown, Hca, Hslots⟩ Hwoken HlogFrag
  ihave %hwok := (@ghost_map_lookup GF Nat (Option ThreadId) SeqLockMapF _ G.woken_tok_pre
    G.woken_tok_name (.own 1) wokenMap lid (.own 1) (some tid)) $$ Hwok Hwoken
  have hk := hcoh lid
  have hlt : lid < physLocks.length := by
    by_cases h : lid < physLocks.length
    · exact h
    · rw [(hk.1 (Nat.le_of_not_lt h)).2.1] at hwok; cases hwok
  have hphys_tid : physLocks[lid]? = some (.LockedBy tid) := by
    cases hp : physLocks[lid]? with
    | none => rw [List.getElem?_eq_getElem hlt] at hp; cases hp
    | some p =>
      cases p with
      | Unlocked => rw [(hk.2.1 hp).2.1] at hwok; cases hwok
      | LockedBy tid' =>
        rcases hk.2.2 tid' hp with ⟨_, hw, _⟩ | ⟨_, hw, _⟩
        · rw [hw] at hwok; cases hwok; rfl
        · rw [hw] at hwok; cases hwok
  have hcase : Iris.Std.get? logicalMap lid = some .Unlocked ∧
      Iris.Std.get? wokenMap lid = some (some tid) ∧ Iris.Std.get? ownerMap lid = some none := by
    rcases hk.2.2 tid hphys_tid with h | ⟨_, hw, _⟩
    · exact h
    · rw [hw] at hwok; cases hwok
  have helem : physLocks[lid] = .LockedBy tid := by
    rw [List.getElem?_eq_getElem hlt] at hphys_tid; exact Option.some.inj hphys_tid
  have hsplit := (parLockSlots_split (GF := GF) logicalMap 0 lid physLocks (Nat.zero_le lid) (by simpa)).mp
  simp only [Nat.sub_zero, helem, parLockSlot, hcase.1, parPhysElem, parOwnerElem] at hsplit
  ihave ⟨⟨HphysFrag, HownNone⟩, Hback⟩ := hsplit $$ Hslots
  imod (@ghost_map_update GF Nat (Option ThreadId) SeqLockMapF _ G.woken_tok_pre G.woken_tok_name
    _ lid _ none) $$ Hwok Hwoken with ⟨Hwok', HwokNone⟩
  imod (@ghost_map_update GF Nat (Option ThreadId) SeqLockMapF _ G.owner_tok_pre G.owner_tok_name
    _ lid _ (some tid)) $$ Hown HownNone with ⟨Hown', HownSome⟩
  imod (@ghost_map_update GF Nat LockState SeqLockMapF _ G.logical_lock_pre G.logical_lock_name
    _ lid _ (.LockedBy tid)) $$ Hlog HlogFrag with ⟨Hlog', HlogFrag'⟩
  imodintro
  isplitr [HownSome HlogFrag']
  · let logMap' := Iris.Std.insert logicalMap lid (.LockedBy tid)
    have heq_phys : physLocks.set lid (.LockedBy tid) = physLocks := by
      rw [← helem]; exact List.set_getElem_self hlt
    iexists logMap', (Iris.Std.insert wokenMap lid none), (Iris.Std.insert ownerMap lid (some tid))
    isplitr
    · ipureintro
      have hset := parLockCoherent_set hcoh hlt (.LockedBy tid) (.LockedBy tid) none (some tid)
        ⟨(fun h => by cases h), (fun t ht => by cases ht; exact Or.inr ⟨rfl, rfl, rfl⟩)⟩
      rwa [heq_phys] at hset
    isplitl [Hphys]; · iexact Hphys
    isplitl [Hlog']; · iexact Hlog'
    isplitl [Hwok']; · iexact Hwok'
    isplitl [Hown']; · iexact Hown'
    isplitl [Hca]; · iexact Hca
    have hdiff : ∀ k, k ≠ lid → Iris.Std.get? logMap' k = Iris.Std.get? logicalMap k :=
      fun k hne => get?_insert_ne (Ne.symm hne)
    ihave Hslots' := Hback $$ %(.LockedBy tid) %logMap' [HphysFrag HwokNone] %hdiff
    · dsimp only [parLockSlot, parPhysElem, parWokenElem]
      rw [show Iris.Std.get? logMap' lid = some (.LockedBy tid) from get?_insert_eq rfl]
      isplitl [HphysFrag] <;> iassumption
    have hslots_eq : parLockSlots (GF := GF) logMap' 0 (physLocks.set lid (.LockedBy tid)) =
        parLockSlots (GF := GF) logMap' 0 physLocks :=
      congrArg (parLockSlots (GF := GF) logMap' 0) heq_phys
    rw [← hslots_eq]
    iexact Hslots'
  · isplitl [HownSome] <;> iassumption

theorem par_lock_owner_logical_locked {GF : BundledGFunctors} [G : ParLockGS GF]
    (physLocks : SpecList LockState) (lid : Nat) (tid : ThreadId) (st : LockState) :
    ⊢@{IProp GF} par_lock_interp physLocks -∗
      par_lock_owner lid tid -∗
      par_lock_logical lid st -∗
      ⌜st = .LockedBy tid ∧ lid < physLocks.length ∧ physLocks[lid]? = some (.LockedBy tid)⌝ := by
  unfold par_lock_interp parOwnerAuth parLogAuth par_lock_owner parOwnerElem par_lock_logical
  iintro ⟨%logicalMap, %wokenMap, %ownerMap, %hcoh, Hphys, Hlog, Hwok, Hown, Hca, Hslots⟩ HownFrag HlogFrag
  ihave %hown := (@ghost_map_lookup GF Nat (Option ThreadId) SeqLockMapF _ G.owner_tok_pre
    G.owner_tok_name (.own 1) ownerMap lid (.own 1) (some tid)) $$ Hown HownFrag
  ihave %hlog := (@ghost_map_lookup GF Nat LockState SeqLockMapF _ G.logical_lock_pre
    G.logical_lock_name (.own 1) logicalMap lid (.own 1) st) $$ Hlog HlogFrag
  ipureintro
  have hk := hcoh lid
  have hlt : lid < physLocks.length := by
    by_cases h : lid < physLocks.length
    · exact h
    · rw [(hk.1 (Nat.le_of_not_lt h)).2.2] at hown; cases hown
  have hphys_some : ∃ p, physLocks[lid]? = some p := ⟨physLocks[lid]'hlt, List.getElem?_eq_getElem hlt⟩
  rcases hphys_some with ⟨p, hp⟩
  cases p with
  | Unlocked =>
    rw [(hk.2.1 hp).2.2] at hown; cases hown
  | LockedBy tid' =>
    rcases hk.2.2 tid' hp with ⟨_, _, ho⟩ | ⟨hl, _, ho⟩
    · rw [ho] at hown; cases hown
    · rw [ho] at hown; cases hown
      rw [hl] at hlog; cases hlog
      exact ⟨rfl, hlt, hp⟩

theorem par_lock_release_uncontended {GF : BundledGFunctors} [G : ParLockGS GF]
    (physLocks : SpecList LockState) (lid : Nat) (tid : ThreadId) :
    ⊢@{IProp GF} par_lock_interp physLocks -∗
      par_lock_owner lid tid -∗
      par_lock_logical lid (.LockedBy tid) ==∗
      ⌜lid < physLocks.length ∧ physLocks[lid]? = some (.LockedBy tid)⌝ ∗
      par_lock_interp (physLocks.set lid .Unlocked) ∗
      par_lock_logical lid .Unlocked := by
  unfold par_lock_interp parPhysAuth parLogAuth parWokenAuth parOwnerAuth
    par_lock_owner parOwnerElem par_lock_logical
  iintro ⟨%logicalMap, %wokenMap, %ownerMap, %hcoh, Hphys, Hlog, Hwok, Hown, Hca, Hslots⟩ HownFrag HlogFrag
  ihave %hown := (@ghost_map_lookup GF Nat (Option ThreadId) SeqLockMapF _ G.owner_tok_pre
    G.owner_tok_name (.own 1) ownerMap lid (.own 1) (some tid)) $$ Hown HownFrag
  have hk := hcoh lid
  have hlt : lid < physLocks.length := by
    by_cases h : lid < physLocks.length
    · exact h
    · rw [(hk.1 (Nat.le_of_not_lt h)).2.2] at hown; cases hown
  have hphys_tid : physLocks[lid]? = some (.LockedBy tid) := by
    cases hp : physLocks[lid]? with
    | none => rw [List.getElem?_eq_getElem hlt] at hp; cases hp
    | some p =>
      cases p with
      | Unlocked => rw [(hk.2.1 hp).2.2] at hown; cases hown
      | LockedBy tid' =>
        rcases hk.2.2 tid' hp with ⟨_, _, ho⟩ | ⟨_, _, ho⟩
        · rw [ho] at hown; cases hown
        · rw [ho] at hown; cases hown; rfl
  have hcase : Iris.Std.get? logicalMap lid = some (.LockedBy tid) ∧
      Iris.Std.get? wokenMap lid = some none ∧ Iris.Std.get? ownerMap lid = some (some tid) := by
    rcases hk.2.2 tid hphys_tid with ⟨_, _, ho⟩ | h
    · rw [ho] at hown; cases hown
    · exact h
  have helem : physLocks[lid] = .LockedBy tid := by
    rw [List.getElem?_eq_getElem hlt] at hphys_tid; exact Option.some.inj hphys_tid
  have hsplit := (parLockSlots_split (GF := GF) logicalMap 0 lid physLocks (Nat.zero_le lid) (by simpa)).mp
  simp only [Nat.sub_zero, helem, parLockSlot, hcase.1, parPhysElem, parOwnerElem] at hsplit
  ihave ⟨⟨HphysFrag, HwokNone⟩, Hback⟩ := hsplit $$ Hslots
  imod (@ghost_map_update GF Nat LockState SeqLockMapF _ G.phys_lock_pre G.phys_lock_name
    _ lid _ .Unlocked) $$ Hphys HphysFrag with ⟨Hphys', HphysFrag'⟩
  imod (@ghost_map_update GF Nat (Option ThreadId) SeqLockMapF _ G.owner_tok_pre G.owner_tok_name
    _ lid _ none) $$ Hown HownFrag with ⟨Hown', HownNone⟩
  imod (@ghost_map_update GF Nat LockState SeqLockMapF _ G.logical_lock_pre G.logical_lock_name
    _ lid _ .Unlocked) $$ Hlog HlogFrag with ⟨Hlog', HlogFrag'⟩
  imodintro
  rw [natListToMap_insert_set physLocks lid .Unlocked hlt]
  isplitr; · ipureintro; exact ⟨hlt, hphys_tid⟩
  isplitr [HlogFrag']
  · let logMap' := Iris.Std.insert logicalMap lid .Unlocked
    iexists logMap', wokenMap, (Iris.Std.insert ownerMap lid none)
    isplitr
    · ipureintro
      have heq_w : Iris.Std.insert wokenMap lid none = wokenMap := by
        apply Iris.Std.LawfulPartialMap.equiv_iff_eq.mp
        intro k
        by_cases hk' : lid = k
        · subst hk'; rw [get?_insert_eq rfl, hcase.2.1]
        · exact get?_insert_ne hk'
      rw [← heq_w]
      exact parLockCoherent_set hcoh hlt .Unlocked .Unlocked none none
        ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ h => (by cases h)⟩
    isplitl [Hphys']; · iexact Hphys'
    isplitl [Hlog']; · iexact Hlog'
    isplitl [Hwok]; · iexact Hwok
    isplitl [Hown']; · iexact Hown'
    isplitl [Hca]; · rw [List.length_set]; iexact Hca
    have hdiff : ∀ k, k ≠ lid → Iris.Std.get? logMap' k = Iris.Std.get? logicalMap k :=
      fun k hne => get?_insert_ne (Ne.symm hne)
    ihave Hslots' := Hback $$ %.Unlocked %logMap' [HphysFrag' HwokNone HownNone] %hdiff
    · dsimp only [parLockSlot, parPhysElem, parWokenElem, parOwnerElem]
      isplitl [HphysFrag']; · iexact HphysFrag'
      isplitl [HwokNone] <;> iassumption
    iexact Hslots'
  · iexact HlogFrag'

theorem par_lock_release_contended {GF : BundledGFunctors} [G : ParLockGS GF]
    (physLocks : SpecList LockState) (lid : Nat) (tid acq : ThreadId) :
    ⊢@{IProp GF} par_lock_interp physLocks -∗
      par_lock_owner lid tid -∗
      par_lock_logical lid (.LockedBy tid) ==∗
      ⌜lid < physLocks.length ∧ physLocks[lid]? = some (.LockedBy tid)⌝ ∗
      par_lock_interp (physLocks.set lid (.LockedBy acq)) ∗
      par_lock_woken lid acq ∗
      par_lock_logical lid .Unlocked := by
  unfold par_lock_interp parPhysAuth parLogAuth parWokenAuth parOwnerAuth
    par_lock_owner parOwnerElem par_lock_woken parWokenElem par_lock_logical
  iintro ⟨%logicalMap, %wokenMap, %ownerMap, %hcoh, Hphys, Hlog, Hwok, Hown, Hca, Hslots⟩ HownFrag HlogFrag
  ihave %hown := (@ghost_map_lookup GF Nat (Option ThreadId) SeqLockMapF _ G.owner_tok_pre
    G.owner_tok_name (.own 1) ownerMap lid (.own 1) (some tid)) $$ Hown HownFrag
  have hk := hcoh lid
  have hlt : lid < physLocks.length := by
    by_cases h : lid < physLocks.length
    · exact h
    · rw [(hk.1 (Nat.le_of_not_lt h)).2.2] at hown; cases hown
  have hphys_tid : physLocks[lid]? = some (.LockedBy tid) := by
    cases hp : physLocks[lid]? with
    | none => rw [List.getElem?_eq_getElem hlt] at hp; cases hp
    | some p =>
      cases p with
      | Unlocked => rw [(hk.2.1 hp).2.2] at hown; cases hown
      | LockedBy tid' =>
        rcases hk.2.2 tid' hp with ⟨_, _, ho⟩ | ⟨_, _, ho⟩
        · rw [ho] at hown; cases hown
        · rw [ho] at hown; cases hown; rfl
  have hcase : Iris.Std.get? logicalMap lid = some (.LockedBy tid) ∧
      Iris.Std.get? wokenMap lid = some none ∧ Iris.Std.get? ownerMap lid = some (some tid) := by
    rcases hk.2.2 tid hphys_tid with ⟨_, _, ho⟩ | h
    · rw [ho] at hown; cases hown
    · exact h
  have helem : physLocks[lid] = .LockedBy tid := by
    rw [List.getElem?_eq_getElem hlt] at hphys_tid; exact Option.some.inj hphys_tid
  have hsplit := (parLockSlots_split (GF := GF) logicalMap 0 lid physLocks (Nat.zero_le lid) (by simpa)).mp
  simp only [Nat.sub_zero, helem, parLockSlot, hcase.1, parPhysElem, parWokenElem] at hsplit
  ihave ⟨⟨HphysFrag, HwokNone⟩, Hback⟩ := hsplit $$ Hslots
  imod (@ghost_map_update GF Nat LockState SeqLockMapF _ G.phys_lock_pre G.phys_lock_name
    _ lid _ (.LockedBy acq)) $$ Hphys HphysFrag with ⟨Hphys', HphysFrag'⟩
  imod (@ghost_map_update GF Nat (Option ThreadId) SeqLockMapF _ G.owner_tok_pre G.owner_tok_name
    _ lid _ none) $$ Hown HownFrag with ⟨Hown', HownNone⟩
  imod (@ghost_map_update GF Nat (Option ThreadId) SeqLockMapF _ G.woken_tok_pre G.woken_tok_name
    _ lid _ (some acq)) $$ Hwok HwokNone with ⟨Hwok', HwokSome⟩
  imod (@ghost_map_update GF Nat LockState SeqLockMapF _ G.logical_lock_pre G.logical_lock_name
    _ lid _ .Unlocked) $$ Hlog HlogFrag with ⟨Hlog', HlogFrag'⟩
  imodintro
  rw [natListToMap_insert_set physLocks lid (.LockedBy acq) hlt]
  isplitr; · ipureintro; exact ⟨hlt, hphys_tid⟩
  isplitr [HwokSome HlogFrag']
  · let logMap' := Iris.Std.insert logicalMap lid .Unlocked
    iexists logMap', (Iris.Std.insert wokenMap lid (some acq)), (Iris.Std.insert ownerMap lid none)
    isplitr
    · ipureintro
      exact parLockCoherent_set hcoh hlt (.LockedBy acq) .Unlocked (some acq) none
        ⟨(fun h => by cases h), (fun t ht => by cases ht; exact Or.inl ⟨rfl, rfl, rfl⟩)⟩
    isplitl [Hphys']; · iexact Hphys'
    isplitl [Hlog']; · iexact Hlog'
    isplitl [Hwok']; · iexact Hwok'
    isplitl [Hown']; · iexact Hown'
    isplitl [Hca]; · rw [List.length_set]; iexact Hca
    have hdiff : ∀ k, k ≠ lid → Iris.Std.get? logMap' k = Iris.Std.get? logicalMap k :=
      fun k hne => get?_insert_ne (Ne.symm hne)
    ihave Hslots' := Hback $$ %(.LockedBy acq) %logMap' [HphysFrag' HownNone] %hdiff
    · dsimp only [parLockSlot, parPhysElem, parOwnerElem]
      rw [show Iris.Std.get? logMap' lid = some .Unlocked from get?_insert_eq rfl]
      isplitl [HphysFrag'] <;> iassumption
    iexact Hslots'
  · isplitl [HwokSome] <;> iassumption

theorem par_lock_logical_lookup {GF : BundledGFunctors} [G : ParLockGS GF]
    (physLocks : SpecList LockState) (lid : Nat) (st : LockState) :
    ⊢@{IProp GF} par_lock_interp physLocks -∗
      par_lock_logical lid st -∗
      ⌜lid < physLocks.length ∧
        (∀ owner, st = .LockedBy owner → physLocks[lid]? = some (.LockedBy owner))⌝ ∗
      par_lock_interp physLocks ∗ par_lock_logical lid st := by
  unfold par_lock_interp parLogAuth par_lock_logical
  iintro ⟨%logicalMap, %wokenMap, %ownerMap, %hcoh, Hphys, Hlog, Hwok, Hown, Hca, Hslots⟩ HlogFrag
  ihave %hlog := (@ghost_map_lookup GF Nat LockState SeqLockMapF _ G.logical_lock_pre
    G.logical_lock_name (.own 1) logicalMap lid (.own 1) st) $$ Hlog HlogFrag
  have hk := hcoh lid
  have hlt : lid < physLocks.length := by
    by_cases h : lid < physLocks.length
    · exact h
    · rw [(hk.1 (Nat.le_of_not_lt h)).1] at hlog; cases hlog
  have hmatch : ∀ owner, st = .LockedBy owner → physLocks[lid]? = some (.LockedBy owner) := by
    intro owner hst
    subst hst
    cases hp : physLocks[lid]? with
    | none => rw [List.getElem?_eq_getElem hlt] at hp; cases hp
    | some p =>
      cases p with
      | Unlocked => rw [(hk.2.1 hp).1] at hlog; cases hlog
      | LockedBy tid' =>
        rcases hk.2.2 tid' hp with ⟨hl, _, _⟩ | ⟨hl, _, _⟩
        · rw [hl] at hlog; cases hlog
        · rw [hl] at hlog; cases hlog; rfl
  isplit
  · ipureintro; exact ⟨hlt, hmatch⟩
  · isplitr [HlogFrag]
    · iexists logicalMap, wokenMap, ownerMap
      isplitr; · ipureintro; exact hcoh
      isplitl [Hphys]; · iexact Hphys
      isplitl [Hlog]; · iexact Hlog
      isplitl [Hwok]; · iexact Hwok
      isplitl [Hown]; · iexact Hown
      isplitl [Hca]; · iexact Hca
      iexact Hslots
    · iexact HlogFrag

theorem par_lock_owner_lookup {GF : BundledGFunctors} [G : ParLockGS GF]
    (physLocks : SpecList LockState) (lid : Nat) (tid : ThreadId) :
    ⊢@{IProp GF} par_lock_interp physLocks -∗
      par_lock_owner lid tid -∗
      ⌜lid < physLocks.length ∧ physLocks[lid]? = some (.LockedBy tid)⌝ ∗
      par_lock_interp physLocks ∗ par_lock_owner lid tid := by
  unfold par_lock_interp parOwnerAuth par_lock_owner parOwnerElem
  iintro ⟨%logicalMap, %wokenMap, %ownerMap, %hcoh, Hphys, Hlog, Hwok, Hown, Hca, Hslots⟩ HownFrag
  ihave %hown := (@ghost_map_lookup GF Nat (Option ThreadId) SeqLockMapF _ G.owner_tok_pre
    G.owner_tok_name (.own 1) ownerMap lid (.own 1) (some tid)) $$ Hown HownFrag
  have hk := hcoh lid
  have hlt : lid < physLocks.length := by
    by_cases h : lid < physLocks.length
    · exact h
    · rw [(hk.1 (Nat.le_of_not_lt h)).2.2] at hown; cases hown
  have hp : physLocks[lid]? = some (.LockedBy tid) := by
    cases hp' : physLocks[lid]? with
    | none => rw [List.getElem?_eq_getElem hlt] at hp'; cases hp'
    | some p =>
      cases p with
      | Unlocked => rw [(hk.2.1 hp').2.2] at hown; cases hown
      | LockedBy tid' =>
        rcases hk.2.2 tid' hp' with ⟨_, _, ho⟩ | ⟨_, _, ho⟩
        · rw [ho] at hown; cases hown
        · rw [ho] at hown; cases hown; rfl
  isplit
  · ipureintro; exact ⟨hlt, hp⟩
  · isplitr [HownFrag]
    · iexists logicalMap, wokenMap, ownerMap
      isplitr; · ipureintro; exact hcoh
      isplitl [Hphys]; · iexact Hphys
      isplitl [Hlog]; · iexact Hlog
      isplitl [Hwok]; · iexact Hwok
      isplitl [Hown]; · iexact Hown
      isplitl [Hca]; · iexact Hca
      iexact Hslots
    · iexact HownFrag

end ParLockSection

end MiniRust.Iris
