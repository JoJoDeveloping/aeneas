import MiniRust.Iris.ITreeWP
import MiniRustSpec.Lang.LangStep

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std Specr MiniRust

section SeqNoLockConc

/-- Predicate asserting a `SchedulerPool M` has a single enabled thread `0` as active thread. -/
def singleThreadPool {M : Type} [Memory M] (pool : SchedulerPool M) : Prop :=
  ∃ t p, pool.threads = [t] ∧ pool.pending = [p] ∧ t.state = .Enabled ∧ pool.active_thread = 0

/-- State interpretation for lock-free single-thread execution in `IProp GF`. -/
def seqNoLockConc_state_interp {M : Type} [Memory M] {GF : BundledGFunctors}
    (pool : SchedulerPool M) : IProp GF :=
  iprop(⌜singleThreadPool pool⌝)

/-- Logical concurrency handler for sequential single-thread programs without lock
acquire/release (`lockCreate` supported; `spawn`, `join`, `lockAcquire`, `lockRelease`,
`finishBottomFrame` forbidden). -/
def seqNoLockConc_iHandler (M : Type) [Memory M] {GF : BundledGFunctors} :
    iHandler (ConcSig M) GF where
  handle
    | .lockCreate, Φ => iprop(∀ lid, Φ lid)
    | _, _ => iprop(False)
  mono := by
    intro q Φ Ψ
    cases q with
    | lockCreate =>
      iintro Hw Hφ %lid
      iapply Hw $$ (Hφ $$ %lid)
    | spawn _ | join _ | lockAcquire _ | lockRelease _ | finishBottomFrame =>
      iintro _ %Hf
      exfalso; exact Hf
  handle_ne := by
    intro q n Φ Ψ h
    cases q with
    | lockCreate => exact forall_ne fun lid => h lid
    | spawn _ | join _ | lockAcquire _ | lockRelease _ | finishBottomFrame => exact .rfl

private theorem handleConcReq_lockCreate {M : Type} [inst : Memory M]
    (pool : SchedulerPool M) :
    (SchedulerPool.handleConcReq pool .lockCreate).run =
      .ret (.ok (SpecList.len pool.locks,
        { pool with locks := SpecList.push pool.locks .Unlocked })) := by
  unfold SchedulerPool.handleConcReq
  rfl

theorem seqNoLockConc_handler_sound {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [OutputGS GF]
    (TermPost : TerminationInfo → IProp GF) :
    StatefulHandlerSound
      (seqNoLockConc_state_interp (M := M) (GF := GF))
      SchedulerPool.handleConcReq
      (seqNoLockConc_iHandler M)
      (base_iHandler inst.Provenance)
      TermPost := by
  intro pool q Φ
  cases q with
  | lockCreate =>
    erw [handleConcReq_lockCreate pool]
    dsimp only [seqNoLockConc_state_interp, seqNoLockConc_iHandler, iwp_itree]
    iintro ⟨%hp, Hφ⟩
    imodintro
    isplitr [Hφ]
    · ipureintro; exact hp
    · iapply (forall_elim (Ψ := Φ) (SpecList.len pool.locks))
      iexact Hφ
  | spawn _ | join _ | lockAcquire _ | lockRelease _ | finishBottomFrame =>
    dsimp only [seqNoLockConc_iHandler]
    iintro ⟨_, %Hf⟩
    exfalso; exact Hf

end SeqNoLockConc

section SeqLockGhost

abbrev SeqLockMapF : Type _ → Type _ := fun V => Std.ExtTreeMap Nat V compare

/-- Pre-ghost-state bundle for Iris-Lean sequential lock ghost map and lock tokens. -/
class SeqLockPreG (GF : BundledGFunctors) where
  lock_map_pre : GhostMapG GF Nat LockState SeqLockMapF
  lock_tok_pre : TokenG GF

attribute [reducible, instance] SeqLockPreG.lock_map_pre SeqLockPreG.lock_tok_pre

/-- Allocated ghost-state bundle holding the authoritative `GhostMap` name `lock_name`. -/
class SeqLockGS (GF : BundledGFunctors) extends SeqLockPreG GF where
  lock_name : GName

def lockListToMapAux (i : Nat) : List LockState → SeqLockMapF LockState
  | [] => ∅
  | st :: rest => Iris.Std.insert (lockListToMapAux (i + 1) rest) i st

def lockListToMap (locks : SpecList LockState) : SeqLockMapF LockState :=
  lockListToMapAux 0 locks

private theorem lockListToMapAux_get? (k : Nat) :
    ∀ (i : Nat) (l : List LockState),
      Iris.Std.get? (lockListToMapAux i l) k =
        if _ : i ≤ k then l[k - i]? else none
  | _, [] => by
    simp [lockListToMapAux, Iris.Std.LawfulPartialMap.get?_empty]
  | i, st :: rest => by
    have ih := lockListToMapAux_get? k (i + 1) rest
    dsimp only [lockListToMapAux]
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

theorem lockListToMap_get? (locks : SpecList LockState) (k : Nat) :
    Iris.Std.get? (lockListToMap locks) k = locks[k]? := by
  simpa [lockListToMap] using lockListToMapAux_get? k 0 locks

private theorem lockListToMap_insert_push (locks : SpecList LockState) :
    Iris.Std.insert (lockListToMap locks) locks.length .Unlocked =
      lockListToMap (SpecList.push locks .Unlocked) := by
  apply Iris.Std.LawfulPartialMap.equiv_iff_eq.mp
  intro k
  by_cases hk : locks.length = k
  · subst hk
    rw [Iris.Std.LawfulPartialMap.get?_insert_eq rfl, lockListToMap_get?]
    simp [SpecList.push]
  · rw [Iris.Std.LawfulPartialMap.get?_insert_ne hk, lockListToMap_get?, lockListToMap_get?]
    by_cases hlt : k < locks.length
    · simp [SpecList.push, List.getElem?_append_left hlt]
    · have hgt : locks.length < k := by omega
      simp [SpecList.push, List.getElem?_eq_none (Nat.le_of_lt hgt),
        List.getElem?_append_right (Nat.le_of_lt hgt), show k - locks.length ≠ 0 by omega]

private theorem lockListToMap_insert_set (locks : SpecList LockState)
    (k : Nat) (st' : LockState) (hklt : k < locks.length) :
    Iris.Std.insert (lockListToMap locks) k st' =
      lockListToMap (locks.set k st') := by
  apply Iris.Std.LawfulPartialMap.equiv_iff_eq.mp
  intro j
  by_cases hkj : k = j
  · subst hkj
    rw [Iris.Std.LawfulPartialMap.get?_insert_eq rfl, lockListToMap_get?]
    simp [hklt]
  · rw [Iris.Std.LawfulPartialMap.get?_insert_ne hkj, lockListToMap_get?, lockListToMap_get?]
    exact (List.getElem?_set_ne hkj).symm

/-- Authoritative lock-table ghost state in `IProp GF`. -/
def lockAuth {GF : BundledGFunctors} [SeqLockGS GF]
    (locks : SpecList LockState) : IProp GF :=
  iprop((SeqLockGS.lock_name (GF := GF)) ↪●MAP (lockListToMap locks))

/-- Exclusive per-lock ghost entry in `IProp GF`. -/
def lockEntry {GF : BundledGFunctors} [SeqLockGS GF]
    (lid : LockId) (st : LockState) : IProp GF :=
  iprop(⌜0 ≤ lid⌝ ∗ (SeqLockGS.lock_name (GF := GF)) ↪◯MAP[lid.toNat] st)

instance instTimelessLockEntry {GF : BundledGFunctors} [SeqLockGS GF]
    (lid : LockId) (st : LockState) : Timeless (lockEntry (GF := GF) lid st) := by
  unfold lockEntry
  infer_instance

theorem lockAuth_init {GF : BundledGFunctors} [hpre : SeqLockPreG GF] :
    ⊢@{IProp GF} |==> ∃ (_ : SeqLockGS GF), lockAuth (GF := GF) [] := by
  imod (ghost_map_alloc_empty (GF := GF) (H := SeqLockMapF) (K := Nat) (V := LockState)) with ⟨%γ, Hauth⟩
  imodintro
  iexists { lock_map_pre := hpre.lock_map_pre, lock_tok_pre := hpre.lock_tok_pre, lock_name := γ }
  unfold lockAuth lockListToMap lockListToMapAux
  iexact Hauth

theorem lockAuth_alloc {GF : BundledGFunctors} [SeqLockGS GF] (locks : SpecList LockState) :
    lockAuth (GF := GF) locks ⊢
      iprop(|==> (lockAuth (SpecList.push locks .Unlocked) ∗
        lockEntry (SpecList.len locks) .Unlocked)) := by
  unfold lockAuth lockEntry
  iintro Hauth
  have hnone : Iris.Std.get? (lockListToMap locks) locks.length = none := by
    rw [lockListToMap_get?]
    exact List.getElem?_eq_none (Nat.le_refl _)
  imod (ghost_map_insert (γ := SeqLockGS.lock_name (GF := GF)) locks.length .Unlocked hnone) $$ Hauth
    with ⟨Hauth', Hentry⟩
  imodintro
  rw [lockListToMap_insert_push]
  isplitl [Hauth']; iexact Hauth'
  isplit
  · ipureintro; exact Int.natCast_nonneg locks.length
  · simp only [SpecList.len, Int.ofNat_eq_natCast, Int.toNat_natCast]; iexact Hentry

theorem lockAuth_lookup {GF : BundledGFunctors} [SeqLockGS GF]
    (locks : SpecList LockState) (lid : LockId) (st : LockState) :
    lockAuth (GF := GF) locks ∗ lockEntry lid st ⊢
      ⌜SpecList.get? locks lid = some st⌝ ∗ (lockAuth locks ∗ lockEntry lid st) := by
  unfold lockAuth lockEntry
  iintro ⟨Hauth, %h0, Hentry⟩
  ihave %hget := ghost_map_lookup $$ Hauth Hentry
  rw [lockListToMap_get?] at hget
  isplit
  · ipureintro
    simp [SpecList.get?, Int.not_lt.mpr h0, hget]
  · isplitl [Hauth]; iexact Hauth
    isplit; · ipureintro; exact h0
    · iexact Hentry

theorem lockAuth_update {GF : BundledGFunctors} [SeqLockGS GF]
    (locks : SpecList LockState) (lid : LockId) (st st' : LockState) :
    lockAuth (GF := GF) locks ∗ lockEntry lid st ⊢
      iprop(|==> (lockAuth (locks.set lid.toNat st') ∗ lockEntry lid st')) := by
  unfold lockAuth lockEntry
  iintro ⟨Hauth, %h0, Hentry⟩
  ihave %hget := ghost_map_lookup $$ Hauth Hentry
  rw [lockListToMap_get?] at hget
  have hlt : lid.toNat < locks.length := (List.getElem?_eq_some_iff.mp hget).1
  imod (ghost_map_update (γ := SeqLockGS.lock_name (GF := GF)) st') $$ Hauth Hentry
    with ⟨Hauth', Hentry'⟩
  imodintro
  rw [lockListToMap_insert_set locks lid.toNat st' hlt]
  isplitl [Hauth']; iexact Hauth'
  isplit; · ipureintro; exact h0
  · iexact Hentry'

end SeqLockGhost

section SeqConcHandlers

private theorem mutateAtM_const_eq_of_get? {T : Type} {l : SpecList T} {i : Int} {old new : T}
    (hget : SpecList.get? l i = some old) :
    SpecList.mutateAtM (m := PanicM) l i (fun _ => pure ((), new)) = pure ((), l.set i.toNat new) := by
  unfold SpecList.get? at hget
  split at hget
  · cases hget
  · rename_i hnotlt
    have hi : i ≥ 0 := Int.not_lt.mp hnotlt
    have hget_opt : l[i.toNat]? = some old := hget
    unfold SpecList.mutateAtM SpecList.indexAtM assertM
    simp only [hi, decide_true, ↓reduceIte, Bind.bind, ITree.bind, Pure.pure, ITree.pure,
      liftM, MonadLiftT.monadLift]
    rw [hget_opt]
    rfl

private theorem handleConcReq_lockAcquire_unlocked {M : Type} [inst : Memory M]
    (pool : SchedulerPool M) (lockId : LockId)
    (hget : SpecList.get? pool.locks lockId = some .Unlocked) :
    (SchedulerPool.handleConcReq pool (.lockAcquire lockId)).run =
      .ret (.ok (true, { pool with locks := pool.locks.set lockId.toNat (.LockedBy pool.active_thread) })) := by
  unfold SchedulerPool.handleConcReq
  simp only [hget, Bind.bind, ExceptT.bind, ExceptT.lift, Functor.map,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift]
  change ITree.bind (ITree.liftPanic (ExceptT.run (ExceptT.mk (ITree.bind
    (SpecList.mutateAtM (m := PanicM) pool.locks lockId (fun _ => pure ((), .LockedBy pool.active_thread)))
    (ITree.pure ∘ Except.ok))))) _ = _
  rw [mutateAtM_const_eq_of_get? hget]
  rfl

private theorem handleConcReq_lockAcquire_locked {M : Type} [inst : Memory M]
    (pool : SchedulerPool M) (lockId : LockId) (owner : ThreadId)
    (hget : SpecList.get? pool.locks lockId = some (.LockedBy owner)) :
    (SchedulerPool.handleConcReq pool (.lockAcquire lockId)).run = .ret (.ok (false, pool)) := by
  unfold SchedulerPool.handleConcReq
  simp only [hget, Pure.pure, ExceptT.pure]; rfl

private theorem handleConcReq_lockRelease_uncontended {M : Type} [inst : Memory M]
    (pool : SchedulerPool M) (lockId : LockId)
    (hget : SpecList.get? pool.locks lockId = some (.LockedBy pool.active_thread))
    (huncont : pool.threads.any (fun thread => thread.state == .BlockedOnLock lockId) = false) :
    (SchedulerPool.handleConcReq pool (.lockRelease lockId)).run =
      .ret (.ok ((), { pool with locks := pool.locks.set lockId.toNat .Unlocked })) := by
  unfold SchedulerPool.handleConcReq
  simp only [hget, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, huncont,
    Bind.bind, ExceptT.bind, ExceptT.lift, Functor.map,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift]
  change ITree.bind (ITree.liftPanic (ExceptT.run (ExceptT.mk (ITree.bind
    (SpecList.mutateAtM (m := PanicM) pool.locks lockId (fun _ => pure ((), .Unlocked)))
    (ITree.pure ∘ Except.ok))))) _ = _
  rw [mutateAtM_const_eq_of_get? hget]
  rfl

/-- Exclusive token certifying ownership of lock `γ`. -/
def locked {GF : BundledGFunctors} [SeqLockGS GF] (γ : GName) : IProp GF :=
  token γ

/-- Impredicative lock invariant protecting user resource `R : IProp GF`. -/
def lock_inv {GF : BundledGFunctors} [SeqLockGS GF]
    (γ : GName) (lid : LockId) (R : IProp GF) : IProp GF :=
  iprop(∃ b : Bool,
    match b with
    | true => lockEntry lid (.LockedBy 0)
    | false => lockEntry lid .Unlocked ∗ token γ ∗ R)

/-- Persistent impredicative lock assertion `inv N (lock_inv γ lid R)`. -/
def is_lock {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [SeqLockGS GF]
    (N : Namespace) (γ : GName) (lid : LockId) (R : IProp GF) : IProp GF :=
  inv N (lock_inv γ lid R)

instance instPersistentIsLock {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [SeqLockGS GF]
    (N : Namespace) (γ : GName) (lid : LockId) (R : IProp GF) :
    Persistent (is_lock N γ lid R) := by
  unfold is_lock
  infer_instance

/-- State interpretation for single-thread + uncontended lock programs (`[SeqLockGS GF]`). -/
def seqConc_state_interp {M : Type} [Memory M] {GF : BundledGFunctors} [SeqLockGS GF]
    (pool : SchedulerPool M) : IProp GF :=
  iprop(⌜singleThreadPool pool⌝ ∗ lockAuth pool.locks)

/-- Logical concurrency handler for single-thread + uncontended lock programs (`lockCreate`,
`lockAcquire`, `lockRelease` using atomic-triple style `∃ E, |={⊤, E}=> ...` so callers may open
impredicative `inv N` invariants around lock operations; forbids `spawn`, `join`, `finishBottomFrame`). -/
def seqConc_iHandler (M : Type) [Memory M]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [SeqLockGS GF] :
    iHandler (ConcSig M) GF where
  handle
    | .lockCreate, Φ => iprop(∀ lid, lockEntry lid .Unlocked -∗ Φ lid)
    | .lockAcquire lockId, Φ =>
      iprop(∃ (E : CoPset), |={⊤, E}=> ∃ (st : LockState),
        lockEntry lockId st ∗
          match st with
          | .Unlocked => lockEntry lockId (.LockedBy 0) ={E, ⊤}=∗ Φ true
          | .LockedBy _ => lockEntry lockId st ={E, ⊤}=∗ Φ false)
    | .lockRelease lockId, Φ =>
      iprop(∃ (E : CoPset), |={⊤, E}=>
        lockEntry lockId (.LockedBy 0) ∗ (lockEntry lockId .Unlocked ={E, ⊤}=∗ Φ ()))
    | .spawn _, _ | .join _, _ | .finishBottomFrame, _ => iprop(False)
  mono := by
    intro q Φ Ψ
    cases q with
    | lockCreate =>
      iintro Hw Hφ %lid Hentry
      iapply wand_elim_left
      isplitr [Hentry Hφ]
      · iapply (forall_elim (Ψ := fun x => iprop(Φ x -∗ Ψ x)) lid)
        iexact Hw
      · iapply wand_elim_right
        isplitl [Hentry]; iexact Hentry
        iapply (forall_elim (Ψ := fun x => iprop(lockEntry x .Unlocked -∗ Φ x)) lid)
        iexact Hφ
    | lockAcquire lockId =>
      iintro Hw ⟨%E, Hopen⟩
      iexists E
      imod Hopen with ⟨%st, Hentry, Hk⟩
      imodintro
      iexists st
      isplitl [Hentry]; iexact Hentry
      cases st with
      | Unlocked =>
        iintro Hentry'
        imod Hk $$ Hentry' with Hφ
        imodintro
        iapply wand_elim_right
        isplitl [Hφ]; iexact Hφ
        iapply (forall_elim (Ψ := fun r => iprop(Φ r -∗ Ψ r)) true)
        iexact Hw
      | LockedBy _ =>
        iintro Hentry'
        imod Hk $$ Hentry' with Hφ
        imodintro
        iapply wand_elim_right
        isplitl [Hφ]; iexact Hφ
        iapply (forall_elim (Ψ := fun r => iprop(Φ r -∗ Ψ r)) false)
        iexact Hw
    | lockRelease lockId =>
      iintro Hw ⟨%E, Hopen⟩
      iexists E
      imod Hopen with ⟨Hentry, Hk⟩
      imodintro
      isplitl [Hentry]; iexact Hentry
      iintro Hentry'
      imod Hk $$ Hentry' with Hφ
      imodintro
      iapply wand_elim_right
      isplitl [Hφ]; iexact Hφ
      iapply (forall_elim (Ψ := fun r => iprop(Φ r -∗ Ψ r)) ())
      iexact Hw
    | spawn _ | join _ | finishBottomFrame =>
      iintro _ %Hf
      exfalso; exact Hf
  handle_ne := by
    intro q n Φ Ψ h
    cases q with
    | lockCreate => exact forall_ne fun lid => wand_ne.ne .rfl (h lid)
    | lockAcquire lockId =>
      refine exists_ne fun E => BIFUpdate.ne.ne (exists_ne fun st => sep_ne.ne .rfl ?_)
      cases st with
      | Unlocked => exact wand_ne.ne .rfl (BIFUpdate.ne.ne (h true))
      | LockedBy _ => exact wand_ne.ne .rfl (BIFUpdate.ne.ne (h false))
    | lockRelease lockId =>
      exact exists_ne fun E => BIFUpdate.ne.ne (sep_ne.ne .rfl (wand_ne.ne .rfl (BIFUpdate.ne.ne (h ()))))
    | spawn _ | join _ | finishBottomFrame => exact .rfl

theorem seqConc_handler_sound {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [SeqLockGS GF] [OutputGS GF]
    (TermPost : TerminationInfo → IProp GF) :
    StatefulHandlerSound
      (seqConc_state_interp (M := M) (GF := GF))
      SchedulerPool.handleConcReq
      (seqConc_iHandler M)
      (base_iHandler inst.Provenance)
      TermPost := by
  intro pool q Φ
  cases q with
  | lockCreate =>
    erw [handleConcReq_lockCreate pool]
    dsimp only [seqConc_state_interp, seqConc_iHandler, iwp_itree]
    iintro ⟨⟨%hp, Hauth⟩, Hφ⟩
    imod (lockAuth_alloc pool.locks) $$ Hauth with ⟨Hauth', Hentry⟩
    imodintro
    isplitr [Hentry Hφ]
    · isplit
      · ipureintro; exact hp
      · iexact Hauth'
    · iapply wand_elim_right
      isplitl [Hentry]; iexact Hentry
      iapply (forall_elim (Ψ := fun x => iprop(lockEntry x .Unlocked -∗ Φ x)) (SpecList.len pool.locks))
      iexact Hφ
  | lockAcquire lockId =>
    dsimp only [seqConc_state_interp, seqConc_iHandler]
    iintro ⟨⟨%hp, Hauth⟩, %E, Hopen⟩
    iapply fupd_iwp_itree
    imod Hopen with ⟨%st, Hentry, Hwand⟩
    icases (lockAuth_lookup pool.locks lockId st) $$ [$Hauth $Hentry] with ⟨%hget, Hauth, Hentry⟩
    cases st with
    | Unlocked =>
      erw [handleConcReq_lockAcquire_unlocked pool lockId hget]
      dsimp only [iwp_itree]
      imod (lockAuth_update pool.locks lockId .Unlocked (.LockedBy 0)) $$ [$Hauth $Hentry]
        with ⟨Hauth', Hentry'⟩
      imod Hwand $$ Hentry' with Hφ
      imodintro; imodintro
      obtain ⟨t, p, hth, hpend, hst, hact⟩ := hp
      rw [hact]
      have hp' : singleThreadPool
          ⟨pool.threads, pool.pending, 0, pool.locks.set lockId.toNat (.LockedBy 0)⟩ :=
        ⟨t, p, hth, hpend, hst, rfl⟩
      isplitl [Hauth']
      · isplit
        · ipureintro; exact hp'
        · iexact Hauth'
      · iexact Hφ
    | LockedBy owner =>
      erw [handleConcReq_lockAcquire_locked pool lockId owner hget]
      dsimp only [iwp_itree]
      imod Hwand $$ Hentry with Hφ
      imodintro; imodintro
      isplitl [Hauth]
      · isplit
        · ipureintro; exact hp
        · iexact Hauth
      · iexact Hφ
  | lockRelease lockId =>
    dsimp only [seqConc_state_interp, seqConc_iHandler]
    iintro ⟨⟨%hp, Hauth⟩, %E, Hopen⟩
    iapply fupd_iwp_itree
    imod Hopen with ⟨Hentry, Hwand⟩
    icases (lockAuth_lookup pool.locks lockId (.LockedBy 0)) $$ [$Hauth $Hentry]
      with ⟨%hget, Hauth, Hentry⟩
    obtain ⟨t, p, hth, hpend, hst, hact⟩ := hp
    have huncont : pool.threads.any (fun thread => thread.state == .BlockedOnLock lockId) = false := by
      simp [hth, hst]; rfl
    erw [handleConcReq_lockRelease_uncontended pool lockId (by rw [hact]; exact hget) huncont]
    dsimp only [iwp_itree]
    imod (lockAuth_update pool.locks lockId (.LockedBy 0) .Unlocked) $$ [$Hauth $Hentry]
      with ⟨Hauth', Hentry'⟩
    imod Hwand $$ Hentry' with Hφ
    imodintro; imodintro
    isplitl [Hauth']
    · isplit
      · ipureintro; exact ⟨t, p, hth, hpend, hst, hact⟩
      · iexact Hauth'
    · iexact Hφ
  | spawn _ | join _ | finishBottomFrame =>
    dsimp only [seqConc_iHandler]
    iintro ⟨_, %Hf⟩
    exfalso; exact Hf

private theorem later_exists_bool {PROP : Type _} [BI PROP] (P : Bool → PROP) :
    iprop(▷ (∃ b : Bool, P b)) ⊢ iprop(▷ P true ∨ ▷ P false) :=
  (later_mono (exists_elim fun b => match b with
    | true => or_intro_l
    | false => or_intro_r)).trans later_or.mp

private theorem later_lock_inv_or {GF : BundledGFunctors} [SeqLockGS GF]
    (γ : GName) (lid : LockId) (R : IProp GF) :
    iprop(▷ lock_inv γ lid R) ⊢
      iprop(▷ lockEntry lid (.LockedBy 0) ∨ ▷ (lockEntry lid .Unlocked ∗ token γ ∗ R)) := by
  unfold lock_inv
  exact later_exists_bool _

/-- Derived Iris-Lean WP rule for `lockCreate`: consumes initial protected resource `R` and
allocates a persistent `is_lock N γ lid R` invariant. -/
theorem iwp_itree_lockCreate {M : Type} [Memory M]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [SeqLockGS GF]
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (R : IProp GF)
    (Φ : LockId → IProp GF) :
    R -∗
      (∀ γ lid, is_lock N γ lid R -∗ Φ lid) -∗
      iwp_itree (seqConc_iHandler M) TermPost
        (ExceptT.lift (ITree.trigger (E := ConcSig M) .lockCreate)).run Φ := by
  iintro HR Hk
  dsimp only [ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, ITree.trigger, ITree.bind,
    ITree.pure, Function.comp, iwp_itree, seqConc_iHandler]
  imodintro
  iintro %lid Hentry
  imod (token_alloc (GF := GF)) with ⟨%γ, Htok⟩
  imod (inv_alloc N ⊤ (lock_inv γ lid R)) $$ [HR Hentry Htok] with #Hlock
  · inext
    unfold lock_inv
    iexists false
    isplitl [Hentry]; iexact Hentry
    isplitl [Htok]; iexact Htok
    iexact HR
  imodintro
  unfold is_lock
  iapply (wand_elim_right (P := iprop(inv N (lock_inv γ lid R))))
  isplitl [Hlock]; iexact Hlock
  iapply (forall_elim (Ψ := fun lid' => iprop(inv N (lock_inv γ lid' R) -∗ Φ lid')) lid)
  iapply (forall_elim (Ψ := fun γ' => iprop(∀ lid', inv N (lock_inv γ' lid' R) -∗ Φ lid')) γ)
  iexact Hk

/-- Derived Iris-Lean WP rule for `lockAcquire`: opens `is_lock N γ lid R`, returns
`locked γ ∗ ▷ R` when acquired (`true`), or `emp` when already locked (`false`). -/
theorem iwp_itree_lockAcquire {M : Type} [Memory M]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [SeqLockGS GF]
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (γ : GName) (lid : LockId) (R : IProp GF)
    (Φ : Bool → IProp GF) :
    is_lock N γ lid R -∗
      (∀ b : Bool, (match b with | true => locked γ ∗ ▷ R | false => emp) -∗ Φ b) -∗
      iwp_itree (seqConc_iHandler M) TermPost
        (ExceptT.lift (ITree.trigger (E := ConcSig M) (.lockAcquire lid))).run Φ := by
  unfold is_lock
  iintro #Hlock Hk
  dsimp only [ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, ITree.trigger, ITree.bind,
    ITree.pure, Function.comp, iwp_itree, seqConc_iHandler]
  imodintro
  iexists (⊤ \ ↑N)
  have hsub : ↑N ⊆ (⊤ : CoPset) := fun _ _ => CoPset.mem_full
  imod (inv_acc (E := ⊤) hsub) $$ Hlock with ⟨Hinv, Hclose⟩
  icases (later_lock_inv_or γ lid R) $$ Hinv with (Htrue | Hfalse)
  · icases Htrue with >Hentry
    imodintro
    iexists (.LockedBy 0)
    isplitl [Hentry]; iexact Hentry
    iintro Hentry'
    imod Hclose $$ [Hentry'] with _
    · inext; unfold lock_inv; iexists true; iexact Hentry'
    imodintro; imodintro
    iapply (wand_elim_right (P := iprop(emp)))
    isplitl []
    · itrivial
    · iapply (forall_elim
        (Ψ := fun b => iprop((match b with | true => locked γ ∗ ▷ R | false => emp) -∗ Φ b)) false)
      iexact Hk
  · icases Hfalse with ⟨>Hentry, >Htok, HR⟩
    imodintro
    iexists .Unlocked
    isplitl [Hentry]; iexact Hentry
    iintro Hentry'
    imod Hclose $$ [Hentry'] with _
    · inext; unfold lock_inv; iexists true; iexact Hentry'
    imodintro; imodintro
    iapply (wand_elim_right (P := iprop(locked γ ∗ ▷ R)))
    isplitl [Htok HR]
    · unfold locked; isplitl [Htok]; iexact Htok; iexact HR
    · iapply (forall_elim
        (Ψ := fun b => iprop((match b with | true => locked γ ∗ ▷ R | false => emp) -∗ Φ b)) true)
      iexact Hk

/-- Derived Iris-Lean WP rule for `lockAcquire` when `R` is `Timeless` (strips `▷`). -/
theorem iwp_itree_lockAcquire_timeless {M : Type} [Memory M]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [SeqLockGS GF]
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (γ : GName) (lid : LockId) (R : IProp GF) [Timeless R]
    (Φ : Bool → IProp GF) :
    is_lock N γ lid R -∗
      (∀ b : Bool, (match b with | true => locked γ ∗ R | false => emp) -∗ Φ b) -∗
      iwp_itree (seqConc_iHandler M) TermPost
        (ExceptT.lift (ITree.trigger (E := ConcSig M) (.lockAcquire lid))).run Φ := by
  iintro #Hlock Hk
  iapply (iwp_itree_fupd (seqConc_iHandler M) TermPost
    (ExceptT.lift (ITree.trigger (E := ConcSig M) (.lockAcquire lid))).run Φ)
  iapply (iwp_itree_lockAcquire (M := M) TermPost N γ lid R
    (fun b : (ConcSig M).Resp (.lockAcquire lid) => iprop(|={⊤}=> Φ b))) $$ Hlock
  iintro %b
  cases b with
  | false =>
    iintro Hb
    imodintro
    iapply (wand_elim_right (P := iprop(emp)))
    isplitl [Hb]; iexact Hb
    iapply (forall_elim
      (Ψ := fun b => iprop((match b with | true => locked γ ∗ R | false => emp) -∗ Φ b)) false)
    iexact Hk
  | true =>
    iintro ⟨Htok, >HR⟩
    imodintro
    iapply (wand_elim_right (P := iprop(locked γ ∗ R)))
    isplitl [Htok HR]; isplitl [Htok]; iexact Htok; iexact HR
    iapply (forall_elim
      (Ψ := fun b => iprop((match b with | true => locked γ ∗ R | false => emp) -∗ Φ b)) true)
    iexact Hk

/-- Derived Iris-Lean WP rule for `lockRelease`: consumes `locked γ ∗ ▷ R` and re-establishes
the unlocked invariant. -/
theorem iwp_itree_lockRelease {M : Type} [Memory M]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [SeqLockGS GF]
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (γ : GName) (lid : LockId) (R : IProp GF)
    (Φ : Unit → IProp GF) :
    is_lock N γ lid R -∗
      locked γ -∗ ▷ R -∗ Φ () -∗
      iwp_itree (seqConc_iHandler M) TermPost
        (ExceptT.lift (ITree.trigger (E := ConcSig M) (.lockRelease lid))).run Φ := by
  unfold is_lock locked
  iintro #Hlock Htok HR Hφ
  dsimp only [ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, ITree.trigger, ITree.bind,
    ITree.pure, Function.comp, iwp_itree, seqConc_iHandler]
  imodintro
  iexists (⊤ \ ↑N)
  have hsub : ↑N ⊆ (⊤ : CoPset) := fun _ _ => CoPset.mem_full
  imod (inv_acc (E := ⊤) hsub) $$ Hlock with ⟨Hinv, Hclose⟩
  icases (later_lock_inv_or γ lid R) $$ Hinv with (Htrue | Hfalse)
  · icases Htrue with >Hentry
    imodintro
    isplitl [Hentry]; iexact Hentry
    iintro Hentry'
    imod Hclose $$ [Hentry' Htok HR] with _
    · inext; unfold lock_inv; iexists false
      isplitl [Hentry']; iexact Hentry'
      isplitl [Htok]; iexact Htok
      iexact HR
    imodintro; imodintro
    iexact Hφ
  · icases Hfalse with ⟨_, >Htok', _⟩
    iexfalso
    iapply (token_exclusive γ)
    isplitl [Htok]; iexact Htok; iexact Htok'

end SeqConcHandlers

section StepBridge

private theorem itree_bind_except_eq_bindCont {E : EffectSig} {α β : Type}
    (t : ITree E (Except TerminationInfo α)) (f : α → ITree E (Except TerminationInfo β)) :
    (t >>= fun
      | .ok a => f a
      | .error info => .ret (.error info)) =
      ITree.bind t (ExceptT.bindCont fun a => ExceptT.mk (f a)) := by
  change ITree.bind t _ = ITree.bind t _
  congr 1; funext x; cases x <;> rfl

/-- Single-pass soundness of `stepUntilYield` in `IProp GF`: interprets both `RaceMemCastSig M`
against `state_interp` and `ConcSig M` against `conc_interp`, stopping at the first `.yield`
with its step-fupd continuation preserved for the next scheduler step. -/
theorem iwp_stepUntilYield {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [OutputGS GF]
    {state_interp : SharedMem M → IProp GF}
    {conc_interp : SchedulerPool M → IProp GF}
    {H_conc : iHandler (ConcSig M) GF}
    {H_raceMem : iHandler (RaceMemCastSig M) GF}
    {TermPost : TerminationInfo → IProp GF}
    (hMemSound : StatefulHandlerSound state_interp SharedMem.handleRaceMemCastReq
      H_raceMem (base_iHandler inst.Provenance) TermPost)
    (hConcSound : StatefulHandlerSound conc_interp SchedulerPool.handleConcReq
      H_conc (base_iHandler inst.Provenance) TermPost)
    (tr : PendingStep M) (shared : SharedMem M) (pool : SchedulerPool M)
    (Φ : Thread M → IProp GF) :
    iprop(conc_interp pool ∗ state_interp shared ∗
      iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem)
        TermPost tr Φ) ⊢
      iwp_itree (base_iHandler inst.Provenance) TermPost
        (stepUntilYield tr shared pool)
        (fun (outcome, shared', pool') =>
          iprop(conc_interp pool' ∗ state_interp shared' ∗
            match outcome with
            | .inl th => Φ th
            | .inr k' =>
              |={⊤,∅}=> ▷ |={∅,⊤}=>
                iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem)
                  TermPost k' Φ)) := by
  induction tr generalizing shared pool with
  | ret res =>
    cases res with
    | ok th =>
      dsimp only [stepUntilYield, iwp_itree]
      iintro ⟨Hconc, Hmem, >Hφ⟩
      imodintro
      isplitl [Hconc]; · iexact Hconc
      isplitl [Hmem]; · iexact Hmem
      iexact Hφ
    | error info =>
      dsimp only [stepUntilYield, iwp_itree]
      iintro ⟨_, _, >Ht⟩
      imodintro; iexact Ht
  | vis q k ih =>
    rcases q with (⟨bq | rcq⟩ | rq)
    · change iprop(conc_interp pool ∗ state_interp shared ∗
          |={⊤}=> (base_iHandler inst.Provenance).handle bq
            (fun r => iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ)) ⊢
        iprop(|={⊤}=> (base_iHandler inst.Provenance).handle bq
          (fun r => iwp_itree (base_iHandler inst.Provenance) TermPost (stepUntilYield (k r) shared pool) _))
      iintro ⟨Hconc, Hmem, >Hbq⟩
      imodintro
      iapply (base_iHandler inst.Provenance).mono $$ [Hconc Hmem] Hbq
      iintro %r Hk
      iapply (ih r shared pool)
      isplitl [Hconc]; · iexact Hconc
      isplitl [Hmem]; · iexact Hmem
      iexact Hk
    · cases rcq with
      | yield =>
        change iprop(conc_interp pool ∗ state_interp shared ∗
            |={⊤}=> |={⊤,∅}=> ▷ |={∅,⊤}=>
              iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k ()) Φ) ⊢
          iprop(|={⊤}=> conc_interp pool ∗ state_interp shared ∗
            |={⊤,∅}=> ▷ |={∅,⊤}=>
              iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k ()) Φ)
        iintro ⟨Hconc, Hmem, >Hupd⟩
        imodintro
        isplitl [Hconc]; · iexact Hconc
        isplitl [Hmem]; · iexact Hmem
        iexact Hupd
      | base cq =>
        have hsu : stepUntilYield (.vis (.inl (.inr (.base cq))) k) shared pool =
            ITree.bind (pool.handleConcReq cq).run
              (ExceptT.bindCont fun (resp, pool') => ExceptT.mk (stepUntilYield (k resp) shared pool')) := by
          erw [stepUntilYield.eq_def]
          dsimp only
          change ITree.bind (pool.handleConcReq cq).run _ = ITree.bind (pool.handleConcReq cq).run _
          congr 1; funext x; cases x <;> rfl
        erw [hsu]
        change iprop(conc_interp pool ∗ state_interp shared ∗
            |={⊤}=> H_conc.handle cq
              (fun r => iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ)) ⊢ _
        iintro ⟨Hconc, Hmem, Hcq⟩
        iapply fupd_iwp_itree
        imod Hcq
        imodintro
        iapply iwp_itree_bind_raw
        let Ψ : (ConcSig M).Resp cq × SchedulerPool M → IProp GF :=
          fun (r, s') => iprop(conc_interp s' ∗
            iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ)
        have hcs : conc_interp pool ∗ H_conc.handle cq
            (fun r => iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ) ⊢
            iwp_itree (base_iHandler inst.Provenance) TermPost (pool.handleConcReq cq).run Ψ :=
          hConcSound pool cq _
        ihave Hstep := hcs $$ [Hconc Hcq]
        · isplitl [Hconc]; · iexact Hconc
          iexact Hcq
        ihave Hfr := iwp_itree_frame_r (base_iHandler inst.Provenance) TermPost
          (pool.handleConcReq cq).run Ψ (state_interp shared) $$ Hmem Hstep
        iapply iwp_itree_mono $$ Hfr
        intro (resp, pool')
        dsimp only [Ψ, ExceptT.run, ExceptT.mk]
        iintro ⟨⟨Hconc', Hk⟩, Hmem'⟩
        iapply (ih resp shared pool')
        isplitl [Hconc']; · iexact Hconc'
        isplitl [Hmem']; · iexact Hmem'
        iexact Hk
    · have hsu : stepUntilYield (.vis (.inr rq) k) shared pool =
          ITree.bind (shared.handleRaceMemCastReq rq).run
            (ExceptT.bindCont fun (resp, shared') => ExceptT.mk (stepUntilYield (k resp) shared' pool)) := by
        erw [stepUntilYield.eq_def]
        dsimp only
        change ITree.bind (shared.handleRaceMemCastReq rq).run _ = ITree.bind (shared.handleRaceMemCastReq rq).run _
        congr 1; funext x; cases x <;> rfl
      erw [hsu]
      change iprop(conc_interp pool ∗ state_interp shared ∗
          |={⊤}=> H_raceMem.handle rq
            (fun r => iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem) TermPost (k r) Φ)) ⊢ _
      iintro ⟨Hconc, Hmem, Hrq⟩
      iapply fupd_iwp_itree
      imod Hrq
      imodintro
      iapply iwp_itree_bind_raw
      ihave Hstep := hMemSound shared rq _ $$ [Hmem Hrq]
      · isplitl [Hmem]; · iexact Hmem
        iexact Hrq
      ihave Hfr := iwp_itree_frame_r (base_iHandler inst.Provenance) TermPost
        (shared.handleRaceMemCastReq rq).run _ (conc_interp pool) $$ Hconc Hstep
      iapply iwp_itree_mono $$ Hfr
      intro (resp, shared')
      dsimp only [ExceptT.run, ExceptT.mk]
      iintro ⟨⟨Hmem', Hk⟩, Hconc'⟩
      iapply (ih resp shared' pool)
      isplitl [Hconc']; · iexact Hconc'
      isplitl [Hmem']; · iexact Hmem'
      iexact Hk

/-- One-step monotone body for coinductive single-thread `Thread.stepLang` execution in Iris-Lean. -/
def iwpThreadPre {M : Type} [inst : Memory M] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig M) GF)
    (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (env : GlobalEnv M)
    (Φ : DiscreteO (Thread M) → IProp GF) :
    DiscreteO (Thread M) → IProp GF
  | ⟨t⟩ =>
    iwp_itree (((base_iHandler inst.Provenance).sum H_conc).sum H_mem)
      TermPost (t.stepLang env).run
      (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ Φ ⟨t'⟩)))

instance instBIMonoPredIwpThreadPre {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig M) GF)
    (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (env : GlobalEnv M) :
    BIMonoPred (iwpThreadPre H_conc H_mem TermPost env) where
  mono_pred {Φ Ψ} _ _ := by
    iintro #Hwand %s Hpre
    dsimp only [iwpThreadPre] at *
    iapply iwp_itree_wand $$ [] Hpre
    iintro %t' Hupd
    imodintro
    iapply step_fupd_wand $$ Hupd
    iintro ⟨%hst, Hφ⟩
    isplit; · ipureintro; exact hst
    iapply Hwand $$ Hφ
  mono_pred_ne := ⟨fun _ _ _ h => by rw [h]; exact .rfl⟩

/-- Coinductive single-thread Iris-Lean execution predicate over `Thread.stepLang`. -/
def iwp_thread_steps {M : Type} [inst : Memory M] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig M) GF)
    (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (env : GlobalEnv M)
    (t : Thread M) : IProp GF :=
  bi_greatest_fixpoint (iwpThreadPre H_conc H_mem TermPost env) ⟨t⟩

theorem iwp_thread_steps_unfold {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig M) GF)
    (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (env : GlobalEnv M) (t : Thread M) :
    iwp_thread_steps H_conc H_mem TermPost env t ⊢
      iwp_itree (((base_iHandler inst.Provenance).sum H_conc).sum H_mem)
        TermPost (t.stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
          (⌜t'.state = .Enabled⌝ ∗ iwp_thread_steps H_conc H_mem TermPost env t'))) :=
  greatest_fixpoint_unfold_mp (iwpThreadPre H_conc H_mem TermPost env)

theorem iwp_thread_steps_fold {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig M) GF)
    (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (env : GlobalEnv M) (t : Thread M) :
    iwp_itree (((base_iHandler inst.Provenance).sum H_conc).sum H_mem)
      TermPost (t.stepLang env).run
      (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
        (⌜t'.state = .Enabled⌝ ∗ iwp_thread_steps H_conc H_mem TermPost env t'))) ⊢
      iwp_thread_steps H_conc H_mem TermPost env t :=
  greatest_fixpoint_unfold_mpr (iwpThreadPre H_conc H_mem TermPost env)

theorem iwp_thread_steps_coind_entails {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig M) GF)
    (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (env : GlobalEnv M) (Inv : Thread M → IProp GF)
    (hInv : ∀ t, Inv t ⊢
      iwp_itree (((base_iHandler inst.Provenance).sum H_conc).sum H_mem)
        TermPost (t.stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ Inv t'))))
    (t : Thread M) :
    Inv t ⊢ iwp_thread_steps H_conc H_mem TermPost env t := by
  iintro HI
  unfold iwp_thread_steps
  iapply greatest_fixpoint_coiter (F := iwpThreadPre H_conc H_mem TermPost env)
    (Φ := fun x : DiscreteO (Thread M) => Inv x.car)
  · iintro !> %x Hx
    dsimp only [iwpThreadPre]
    iapply hInv $$ Hx
  · iexact HI

private theorem pick_single_thread_zero {M : Type} [Memory M]
    {t : Thread M} {x : Int}
    (hx : (match SpecList.get? [t] x with
      | some thread => thread.state == .Enabled
      | none => false) = true) : x = 0 := by
  by_cases hneg : x < 0
  · simp [SpecList.get?, hneg] at hx
  · have h0 : 0 ≤ x := Int.not_lt.mp hneg
    simp only [SpecList.get?, hneg, ↓reduceIte] at hx
    cases hx_nat : x.toNat with
    | zero => omega
    | succ n => rw [hx_nat] at hx; simp at hx

private def rebuildMachine {M : Type} [Memory M]
    (env : GlobalEnv M)
    (res : (Thread M ⊕ PendingStep M) × SharedMem M × SchedulerPool M) : Machine M :=
  let (outcome, shared1, pool1) := res
  let (threads', pending') := match outcome with
    | .inl thread1 =>
      (pool1.threads.set pool1.active_thread.toNat thread1,
       pool1.pending.set pool1.active_thread.toNat none)
    | .inr k' =>
      (pool1.threads,
       pool1.pending.set pool1.active_thread.toNat (some k'))
  { prog := env.prog
    mem := shared1.mem
    intptrcast := shared1.intptrcast
    threads := threads'
    pending := pending'
    active_thread := pool1.active_thread
    locks := pool1.locks
    global_ptrs := env.global_ptrs
    fn_ptrs := env.fn_ptrs
    vtable_ptrs := env.vtable_ptrs
    stdout := env.stdout
    stderr := env.stderr }

private theorem step_single_thread_run {M : Type} [inst : Memory M]
    (m : Machine M) (t : Thread M)
    (hth : m.threads = [t]) (hst : t.state = .Enabled) :
    let distr : IntDistribution := { start := 0, «end» := 1, divisor := 1 }
    let pred : Int → Bool := fun id =>
      match SpecList.get? [t] id with
      | some thread => thread.state == .Enabled
      | none => false
    (m.step).run =
      .vis (.pick .int (some distr) pred) (fun x =>
        (do
          let self1 : Machine M := { m with active_thread := x.val }
          let env := self1.toGlobalEnv
          let shared0 : SharedMem M := { mem := self1.mem, intptrcast := self1.intptrcast }
          let pool0 := self1.toSchedulerPool
          let pendOpt' ← liftM (SpecList.indexAtM self1.pending x.val)
          let tr' : PendingStep M ← match pendOpt' with
            | some k => pure k
            | none => do
              let thread0 ← liftM (SpecList.indexAtM self1.threads x.val)
              pure (expandNonAtomic (thread0.stepLang env).run)
          let res ← ExceptT.mk (stepUntilYield tr' shared0 pool0)
          return rebuildMachine env res).run) := by
  unfold Machine.step
  rw [hth]
  have hany : ([t].any fun thread => thread.state == ThreadState.Enabled) = true := by
    simp [List.any, hst]; rfl
  simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [pickInt, ExceptT.bind, ExceptT.bindCont, ExceptT.lift, ExceptT.run, ExceptT.mk,
    Bind.bind, Monad.toBind, liftM, MonadLiftT.monadLift, MonadLift.monadLift, Functor.map,
    ITree.liftPanic, ITree.bind, ITree.pure, Function.comp, SpecList.len, rebuildMachine]
  rfl

private theorem step_single_thread_zero_eq {M : Type} [inst : Memory M]
    (m : Machine M) (t : Thread M) (pendOpt : Option (PendingStep M))
    (hth : m.threads = [t]) (hpend : m.pending = [pendOpt]) (hact : m.active_thread = 0) :
    let self1 : Machine M := { m with active_thread := 0 }
    let env := self1.toGlobalEnv
    let shared0 : SharedMem M := { mem := self1.mem, intptrcast := self1.intptrcast }
    let pool0 := self1.toSchedulerPool
    let tr : PendingStep M := match pendOpt with
      | some k => k
      | none => expandNonAtomic (t.stepLang m.toGlobalEnv).run
    (do
      let pendOpt' ← liftM (SpecList.indexAtM self1.pending 0)
      let tr' : PendingStep M ← match pendOpt' with
        | some k => pure k
        | none => do
          let thread0 ← liftM (SpecList.indexAtM self1.threads 0)
          pure (expandNonAtomic (thread0.stepLang env).run)
      let res ← ExceptT.mk (stepUntilYield tr' shared0 pool0)
      return rebuildMachine env res).run =
      (ExceptT.mk (stepUntilYield tr ⟨m.mem, m.intptrcast⟩ m.toSchedulerPool) >>=
        fun res => Pure.pure (rebuildMachine m.toGlobalEnv res)).run := by
  have hpidx : SpecList.indexAtM m.pending 0 = ITree.ret pendOpt := by
    rw [hpend]; rfl
  have htidx : SpecList.indexAtM m.threads 0 = ITree.ret t := by
    rw [hth]; rfl
  have hpool : ({ m with active_thread := 0 } : Machine M).toSchedulerPool = m.toSchedulerPool := by
    unfold Machine.toSchedulerPool; simp [hact]
  have henv : ({ m with active_thread := 0 } : Machine M).toGlobalEnv = m.toGlobalEnv := rfl
  dsimp only
  rw [hpool, henv]
  have hp0 : (liftM (SpecList.indexAtM m.pending 0) : NdResultM inst.Provenance (Option (PendingStep M))) =
      Pure.pure pendOpt := by rw [hpidx]; rfl
  have ht0 : (liftM (SpecList.indexAtM m.threads 0) : NdResultM inst.Provenance (Thread M)) =
      Pure.pure t := by rw [htidx]; rfl
  change (do
      let pendOpt' ← (liftM (SpecList.indexAtM m.pending 0) : NdResultM inst.Provenance _)
      let tr' : PendingStep M ← match pendOpt' with
        | some k => pure k
        | none => do
          let thread0 ← (liftM (SpecList.indexAtM m.threads 0) : NdResultM inst.Provenance _)
          pure (expandNonAtomic (thread0.stepLang m.toGlobalEnv).run)
      let res ← ExceptT.mk (stepUntilYield tr' ⟨m.mem, m.intptrcast⟩ m.toSchedulerPool)
      return rebuildMachine m.toGlobalEnv res).run = _
  rw [hp0, pure_bind]
  cases pendOpt with
  | some k => rfl
  | none =>
    dsimp only
    rw [ht0, pure_bind]
    rfl

private theorem iwp_itree_pick_base {Prov α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF]
    (TermPost : TerminationInfo → IProp GF)
    (dom : ChoiceType Prov) (distr : Option dom.Distr) (pred : dom.Carrier → Bool)
    (k : { x : dom.Carrier // pred x = true } → SpecTree Prov (Except TerminationInfo α))
    (Φ : α → IProp GF) :
    iwp_itree (base_iHandler Prov) TermPost (.vis (.pick dom distr pred) k) Φ =
      iprop(|={⊤}=> ∀ x, iwp_itree (base_iHandler Prov) TermPost (k x) Φ) := rfl

/-- Generic single-thread `Machine.step` bridge in Iris-Lean: given sound handlers
`H_raceMem` and `H_conc` plus split-step expansion lifting `hExpand`, lifts
`iwp_thread_steps H_conc H_mem TermPost env t₀` to coinductive machine
`iwp_steps (base_iHandler inst.Provenance) TermPost (fun s => (Machine.step s).run) m₀`. -/
theorem step_single_thread_iwp_bridge {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [OutputGS GF]
    (env : GlobalEnv M)
    (state_interp : SharedMem M → IProp GF)
    (H_conc : iHandler (ConcSig M) GF)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (hRaceMemSound : StatefulHandlerSound state_interp SharedMem.handleRaceMemCastReq
      H_raceMem (base_iHandler inst.Provenance) TermPost)
    (hExpand : ∀ (t : ITree (LangStepSig M) (Except TerminationInfo (Thread M)))
        (Φ : Thread M → IProp GF),
      iwp_itree (((base_iHandler inst.Provenance).sum H_conc).sum H_mem) TermPost t Φ ⊢
        iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem)
          TermPost (expandNonAtomic t) Φ)
    (conc_interp : SchedulerPool M → IProp GF)
    (hConcSound : StatefulHandlerSound conc_interp SchedulerPool.handleConcReq
      H_conc (base_iHandler inst.Provenance) TermPost)
    (hSingle : ∀ pool, conc_interp pool ⊢
      ⌜∃ t p, pool.threads = [t] ∧ pool.pending = [p] ∧ t.state = .Enabled ∧ pool.active_thread = 0⌝ ∗
        conc_interp pool)
    (hUpdatePool : ∀ pool t' p' th pNew,
      pool.threads = [t'] → pool.pending = [p'] → pool.active_thread = 0 → th.state = .Enabled →
      conc_interp pool ⊢ conc_interp { pool with threads := [th], pending := [pNew] })
    (m₀ : Machine M) (t₀ : Thread M)
    (henv₀ : m₀.toGlobalEnv = env) (hth₀ : m₀.threads = [t₀]) (hpend₀ : m₀.pending = [none])
    (hst₀ : t₀.state = .Enabled) (hact₀ : m₀.active_thread = 0) :
    conc_interp m₀.toSchedulerPool ∗ state_interp ⟨m₀.mem, m₀.intptrcast⟩ ∗
      iwp_thread_steps H_conc H_mem TermPost env t₀ ⊢
      iwp_steps (base_iHandler inst.Provenance) TermPost
        (fun s => (Machine.step s).run) m₀ := by
  let Φ_th : Thread M → IProp GF := fun t' =>
    iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ iwp_thread_steps H_conc H_mem TermPost env t'))
  let MachInv : Machine M → IProp GF := fun m =>
    iprop(∃ t pendOpt,
      ⌜m.toGlobalEnv = env ∧ m.threads = [t] ∧ m.pending = [pendOpt] ∧
        t.state = .Enabled ∧ m.active_thread = 0⌝ ∗
      conc_interp m.toSchedulerPool ∗ state_interp ⟨m.mem, m.intptrcast⟩ ∗
      match pendOpt with
      | none => iwp_thread_steps H_conc H_mem TermPost env t
      | some k =>
        iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem)
          TermPost k Φ_th)
  refine Entails.trans ?_ (iwp_steps_coind_entails (base_iHandler inst.Provenance) TermPost
    (fun s => (Machine.step s).run) MachInv (fun m => ?_) m₀)
  · dsimp only [MachInv]
    iintro ⟨Hconc, Hmem, Hth⟩
    iexists t₀, none
    isplit; · ipureintro; exact ⟨henv₀, hth₀, hpend₀, hst₀, hact₀⟩
    isplitl [Hconc]; · iexact Hconc
    isplitl [Hmem]; · iexact Hmem
    iexact Hth
  · iintro ⟨%t, %pendOpt, ⟨%henv, %hth, %hpend, %hst, %hact⟩, Hconc, Hmem, Hbody⟩
    rw [step_single_thread_run m t hth hst]
    erw [iwp_itree_pick_base]
    imodintro
    iintro %x
    have hx0 : x.val = 0 := pick_single_thread_zero x.property
    rw [hx0, step_single_thread_zero_eq m t pendOpt hth hpend hact, henv]
    have hstep_run :
        ∀ (tr : PendingStep M),
          conc_interp m.toSchedulerPool ∗ state_interp ⟨m.mem, m.intptrcast⟩ ∗
            iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem)
              TermPost tr Φ_th ⊢
          iwp_itree (base_iHandler inst.Provenance) TermPost
            (ExceptT.mk (stepUntilYield tr ⟨m.mem, m.intptrcast⟩ m.toSchedulerPool) >>=
              fun res => Pure.pure (rebuildMachine env res)).run
            (fun m' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> MachInv m')) := by
      intro tr
      iintro ⟨Hconc', Hmem', Htr⟩
      iapply (iwp_itree_bind (base_iHandler inst.Provenance) TermPost
        (ExceptT.mk (stepUntilYield tr ⟨m.mem, m.intptrcast⟩ m.toSchedulerPool))
        (fun res => Pure.pure (rebuildMachine env res))
        (fun m' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> MachInv m')))
      ihave Hstep := iwp_stepUntilYield hRaceMemSound hConcSound tr
        ⟨m.mem, m.intptrcast⟩ m.toSchedulerPool Φ_th $$ [Hconc' Hmem' Htr]
      · isplitl [Hconc']; · iexact Hconc'
        isplitl [Hmem']; · iexact Hmem'
        iexact Htr
      dsimp only [ExceptT.run, ExceptT.mk]
      iapply iwp_itree_mono $$ Hstep
      intro ⟨outcome, shared1, pool1⟩
      dsimp only [Pure.pure, ExceptT.pure, ExceptT.run, ExceptT.mk, ITree.pure, iwp_itree]
      iintro ⟨Hconc1, Hmem1, Hres⟩
      imodintro
      icases (hSingle pool1) $$ Hconc1 with ⟨⟨%t', %p', %hpth, %hppend, %ht'st, %hpact⟩, Hconc1⟩
      cases outcome with
      | inl t1 =>
        let m3 := rebuildMachine env (.inl t1, shared1, pool1)
        have hm3_env : m3.toGlobalEnv = env := rfl
        have hm3_act : m3.active_thread = 0 := by simp [m3, rebuildMachine, hpact]
        have hm3_th : m3.threads = [t1] := by simp [m3, rebuildMachine, hpth, hpact]
        have hm3_pend : m3.pending = [none] := by simp [m3, rebuildMachine, hppend, hpact]
        have hm3_pool : m3.toSchedulerPool = { pool1 with threads := [t1], pending := [none] } := by
          simp [m3, rebuildMachine, Machine.toSchedulerPool, hpth, hppend, hpact]
        have hm3_shared : (⟨m3.mem, m3.intptrcast⟩ : SharedMem M) = shared1 := by
          cases shared1; rfl
        ihave Hupd' : iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
            ((conc_interp pool1 ∗ state_interp shared1) ∗
              (⌜t1.state = .Enabled⌝ ∗ iwp_thread_steps H_conc H_mem TermPost env t1))) $$ [Hconc1 Hmem1 Hres]
        · iapply step_fupd_frame_left
          isplitr [Hres]
          · isplitl [Hconc1]; · iexact Hconc1
            iexact Hmem1
          · iexact Hres
        iapply step_fupd_wand $$ Hupd'
        iintro ⟨⟨Hconc1, Hmem1⟩, %ht1, Hth1⟩
        have hconc3 : conc_interp pool1 ⊢ conc_interp m3.toSchedulerPool := by
          rw [hm3_pool]
          exact hUpdatePool pool1 t' p' t1 none hpth hppend hpact ht1
        have hmem3 : state_interp shared1 ⊢ state_interp ⟨m3.mem, m3.intptrcast⟩ := by
          rw [hm3_shared]
        ihave Hconc3 := hconc3 $$ Hconc1
        ihave Hmem3 := hmem3 $$ Hmem1
        dsimp only [MachInv]
        iexists t1, none
        isplit; · ipureintro; exact ⟨hm3_env, hm3_th, hm3_pend, ht1, hm3_act⟩
        isplitl [Hconc3]; · iexact Hconc3
        isplitl [Hmem3]; · iexact Hmem3
        iexact Hth1
      | inr k' =>
        let m3 := rebuildMachine env (.inr k', shared1, pool1)
        have hm3_env : m3.toGlobalEnv = env := rfl
        have hm3_act : m3.active_thread = 0 := by simp [m3, rebuildMachine, hpact]
        have hm3_th : m3.threads = [t'] := by simp [m3, rebuildMachine, hpth]
        have hm3_pend : m3.pending = [some k'] := by simp [m3, rebuildMachine, hppend, hpact]
        have hm3_pool : m3.toSchedulerPool = { pool1 with threads := [t'], pending := [some k'] } := by
          simp [m3, rebuildMachine, Machine.toSchedulerPool, hpth, hppend, hpact]
        have hm3_shared : (⟨m3.mem, m3.intptrcast⟩ : SharedMem M) = shared1 := by
          cases shared1; rfl
        ihave Hupd' : iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
            ((conc_interp pool1 ∗ state_interp shared1) ∗
              iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler H_conc)).sum H_raceMem)
                TermPost k' Φ_th)) $$ [Hconc1 Hmem1 Hres]
        · iapply step_fupd_frame_left
          isplitr [Hres]
          · isplitl [Hconc1]; · iexact Hconc1
            iexact Hmem1
          · iexact Hres
        iapply step_fupd_wand $$ Hupd'
        iintro ⟨⟨Hconc1, Hmem1⟩, Hk'⟩
        have hconc3 : conc_interp pool1 ⊢ conc_interp m3.toSchedulerPool := by
          rw [hm3_pool]
          exact hUpdatePool pool1 t' p' t' (some k') hpth hppend hpact ht'st
        have hmem3 : state_interp shared1 ⊢ state_interp ⟨m3.mem, m3.intptrcast⟩ := by
          rw [hm3_shared]
        ihave Hconc3 := hconc3 $$ Hconc1
        ihave Hmem3 := hmem3 $$ Hmem1
        dsimp only [MachInv]
        iexists t', some k'
        isplit; · ipureintro; exact ⟨hm3_env, hm3_th, hm3_pend, ht'st, hm3_act⟩
        isplitl [Hconc3]; · iexact Hconc3
        isplitl [Hmem3]; · iexact Hmem3
        iexact Hk'
    cases pendOpt with
    | some k =>
      iapply (hstep_run k)
      isplitl [Hconc]; · iexact Hconc
      isplitl [Hmem]; · iexact Hmem
      iexact Hbody
    | none =>
      iapply (hstep_run (expandNonAtomic (t.stepLang env).run))
      isplitl [Hconc]; · iexact Hconc
      isplitl [Hmem]; · iexact Hmem
      iapply (hExpand (t.stepLang env).run Φ_th)
      iapply (iwp_thread_steps_unfold H_conc H_mem TermPost env t)
      iexact Hbody

/-- Specialized `Machine.step` single-thread Iris-Lean bridge for lock-free
concurrency (`seqNoLockConc_iHandler M`). -/
theorem seqNoLockConc_step_iwp_bridge {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [OutputGS GF]
    (env : GlobalEnv M)
    (state_interp : SharedMem M → IProp GF)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (hRaceMemSound : StatefulHandlerSound state_interp SharedMem.handleRaceMemCastReq
      H_raceMem (base_iHandler inst.Provenance) TermPost)
    (hExpand : ∀ (t : ITree (LangStepSig M) (Except TerminationInfo (Thread M)))
        (Φ : Thread M → IProp GF),
      iwp_itree (((base_iHandler inst.Provenance).sum (seqNoLockConc_iHandler M)).sum H_mem) TermPost t Φ ⊢
        iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler (seqNoLockConc_iHandler M))).sum H_raceMem)
          TermPost (expandNonAtomic t) Φ)
    (m₀ : Machine M) (t₀ : Thread M)
    (henv₀ : m₀.toGlobalEnv = env) (hth₀ : m₀.threads = [t₀]) (hpend₀ : m₀.pending = [none])
    (hst₀ : t₀.state = .Enabled) (hact₀ : m₀.active_thread = 0) :
    state_interp ⟨m₀.mem, m₀.intptrcast⟩ ∗
      iwp_thread_steps (seqNoLockConc_iHandler M) H_mem TermPost env t₀ ⊢
      iwp_steps (base_iHandler inst.Provenance) TermPost
        (fun s => (Machine.step s).run) m₀ := by
  have hbridge := step_single_thread_iwp_bridge env state_interp
    (seqNoLockConc_iHandler M) H_mem H_raceMem TermPost hRaceMemSound hExpand
    seqNoLockConc_state_interp (seqNoLockConc_handler_sound TermPost)
    (fun pool => by
      dsimp only [seqNoLockConc_state_interp]
      iintro %hp
      rcases hp with ⟨t, p, hth, hpend, hst, hact⟩
      isplit
      · ipureintro; exact ⟨t, p, hth, hpend, hst, hact⟩
      · ipureintro; exact ⟨t, p, hth, hpend, hst, hact⟩)
    (fun pool _ _ th pNew _ _ hact hst => by
      dsimp only [seqNoLockConc_state_interp]
      iintro _
      ipureintro
      exact ⟨th, pNew, rfl, rfl, hst, hact⟩)
    m₀ t₀ henv₀ hth₀ hpend₀ hst₀ hact₀
  iintro ⟨Hmem, Hth⟩
  iapply hbridge
  isplitr [Hmem Hth]
  · dsimp only [seqNoLockConc_state_interp]
    ipureintro
    exact ⟨t₀, none, hth₀, hpend₀, hst₀, hact₀⟩
  · isplitl [Hmem]; · iexact Hmem
    iexact Hth

/-- Specialized `Machine.step` single-thread Iris-Lean bridge for programs using
`seqConc_iHandler M` (`[SeqLockGS GF]`, with impredicative `is_lock` invariants). -/
theorem seqConc_step_iwp_bridge {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [SeqLockGS GF] [OutputGS GF]
    (env : GlobalEnv M)
    (state_interp : SharedMem M → IProp GF)
    (H_mem : iHandler (MemCastSig M) GF)
    (H_raceMem : iHandler (RaceMemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (hRaceMemSound : StatefulHandlerSound state_interp SharedMem.handleRaceMemCastReq
      H_raceMem (base_iHandler inst.Provenance) TermPost)
    (hExpand : ∀ (t : ITree (LangStepSig M) (Except TerminationInfo (Thread M)))
        (Φ : Thread M → IProp GF),
      iwp_itree (((base_iHandler inst.Provenance).sum (seqConc_iHandler M)).sum H_mem) TermPost t Φ ⊢
        iwp_itree (((base_iHandler inst.Provenance).sum (raceConc_iHandler (seqConc_iHandler M))).sum H_raceMem)
          TermPost (expandNonAtomic t) Φ)
    (m₀ : Machine M) (t₀ : Thread M)
    (henv₀ : m₀.toGlobalEnv = env) (hth₀ : m₀.threads = [t₀]) (hpend₀ : m₀.pending = [none])
    (hst₀ : t₀.state = .Enabled) (hact₀ : m₀.active_thread = 0) :
    seqConc_state_interp m₀.toSchedulerPool ∗ state_interp ⟨m₀.mem, m₀.intptrcast⟩ ∗
      iwp_thread_steps (seqConc_iHandler M) H_mem TermPost env t₀ ⊢
      iwp_steps (base_iHandler inst.Provenance) TermPost
        (fun s => (Machine.step s).run) m₀ := by
  refine step_single_thread_iwp_bridge env state_interp
    (seqConc_iHandler M) H_mem H_raceMem TermPost hRaceMemSound hExpand
    seqConc_state_interp (seqConc_handler_sound TermPost)
    (fun pool => by
      dsimp only [seqConc_state_interp]
      iintro ⟨%hp, Hauth⟩
      rcases hp with ⟨t, p, hth, hpend, hst, hact⟩
      isplit
      · ipureintro; exact ⟨t, p, hth, hpend, hst, hact⟩
      · isplit
        · ipureintro; exact ⟨t, p, hth, hpend, hst, hact⟩
        · iexact Hauth)
    (fun pool _ _ th pNew _ _ hact hst => by
      dsimp only [seqConc_state_interp]
      iintro ⟨_, Hauth⟩
      isplit
      · ipureintro; exact ⟨th, pNew, rfl, rfl, hst, hact⟩
      · iexact Hauth)
    m₀ t₀ henv₀ hth₀ hpend₀ hst₀ hact₀

end StepBridge

/-- Termination predicate allowing `.MachineStop`, `.MemoryLeak`, and `.Deadlock`
for multi-threaded affine separation logic. -/
def TermOkModLeakAndDeadlockPred : TerminationInfo → Prop
  | .MachineStop | .MemoryLeak | .Deadlock => True
  | _ => False

/-- Pure Iris termination postcondition allowing `.MachineStop`, `.MemoryLeak`, and `.Deadlock`. -/
def TermOkModLeakAndDeadlockPost {GF : BundledGFunctors} (info : TerminationInfo) : IProp GF :=
  iprop(⌜TermOkModLeakAndDeadlockPred info⌝)

end MiniRust.Iris
